#!/usr/bin/env python3
"""La couche de VERDICT des collisions d'index twin-pairs (#26364, tranche T7).

L'organe `scripts/notebook_tools/check_twin_index_collisions.py` lit les
révisions avec git, affiche le rapport et rend le code de sortie du processus.
Ce module ne lit RIEN : il reçoit des registres, des listes de collisions ou
des revendications DÉJÀ lues et rend les structures de décision.

Ce que ce module décide
-----------------------
* la règle de collision inter-révisions (`find_conflicts`) ;
* les inversions ordinal/date de tout-haut (`attestation_date`,
  `top_ordinal_inversions`, `ordinal_order_inversions`,
  `ordinal_date_inversion_reasons`) ;
* la classification sémantique ON-MAIN / MULTI-PR
  (`classify_ordinal_collisions`) et le geste de correction
  (`ordinal_correction_gist`) ;
* le verdict de la porte (`gate_verdict`, `exit_code`) ;
* les verdicts OPEN-PR (`open_pr_reasons`) ;
* les raisons portées par l'arbre de fusion (`merged_gate_reasons`).

Ce qui reste dans l'organe
--------------------------
Les effets : l'appel à git (`registry_of_ref`, `registry_of_worktree`,
`merge_tree_sha`), la lecture du fichier de revendications (`--open-claims`),
l'affichage et le code de sortie du processus.

La pureté du module
-------------------
Aucune lecture de fichier, aucun appel réseau, aucune écriture, aucune lecture
de l'horloge, aucune journalisation, aucun `print`, aucun `sys.exit`.
`exit_code` calcule le contrat de sortie (0 ou 1) sans jamais terminer le
processus : c'est l'organe qui rend ce code au shell.

`open_pr_reasons` s'appuie sur `collisions_by_ordinal` du module
`twin_open_claims`, qui est pure elle aussi (elle ne fait que lire des
structures déjà lues). La flèche est à sens unique : l'organe importe ce
module, ce module n'importe jamais l'organe.
"""

from __future__ import annotations

import re
from typing import Optional

from jumeaux.twin_open_claims import collisions_by_ordinal


def find_conflicts(refs: dict) -> dict:
    """Applique la regle de collision a `{ref: {paire: {index: [noms]}}}`.

    Rend `{"cross_ref": [...], "intra_ref": [...]}`. Fonction pure : c'est elle
    que les tests exercent, sans git.
    """
    cross: list = []
    intra: list = []
    if not refs:
        return {"cross_ref": cross, "intra_ref": intra}
    pairs = sorted({p for reg in refs.values() for p in reg})
    for pair in pairs:
        idxs = sorted({i for reg in refs.values() for i in reg.get(pair, {})})
        for idx in idxs:
            by_ref = {r: set(refs[r].get(pair, {}).get(idx, ())) for r in refs}
            union: set = set()
            for names in by_ref.values():
                union |= names
            if len(union) < 2:
                continue
            covering = sorted(r for r, names in by_ref.items() if names >= union)
            if covering:
                intra.append({"pair": pair, "index": idx,
                              "refs": covering, "names": sorted(union)})
            else:
                cross.append({
                    "pair": pair, "index": idx,
                    "by_ref": {r: sorted(n)
                               for r, n in sorted(by_ref.items()) if n}})
    return {"cross_ref": cross, "intra_ref": intra}


# --- #26795 : l'inversion ordinal/date de TOUT-HAUT d'une paire -------------
#
# L'audit de parite (`check_twin_parity.py`) charge les attestations d'une
# paire par `sorted(d.glob("*.yaml"))` -- donc par ORDINAL croissant -- et
# `_latest_audit` renvoie le DERNIER enregistrement. Le registre lu par
# l'audit est donc : le dernier enregistrement du fichier d'ordinal LE PLUS
# HAUT.
#
# Consequence directe : si l'ordinal le plus haut n'est pas le plus RECENT,
# l'audit compare le carnet a un `content_sha` perime et declare un DRIFT
# que rien ne justifie. C'est exactement ce qu'a produit #26381 : le commit
# `5c5894dcd5d` avait renumerote l'attestation du 13/11 en `0044`, AU-DESSUS
# de la rebaseline du 15/11 (`0043`) ; l'audit lisait `0044` et concluait au
# DRIFT alors que le contenu etait correct.
#
# L'INVARIANT UTILE n'est pas « tout ordinal suit l'ordre des dates » : cet
# invariant-la est viole 410 fois dans 158 paires sur `origin/main` (mesure
# du 15/11/2026 par l'organe lui-meme, sur `origin/main` = 75a559fd8fe56 ;
# le compte bouge avec `main`, la dette est la meme) -- c'est la dette
# historique du
# registre, et une porte qui le condamnerait condamnerait la flotte.
# L'invariant qui compte, et que la porte garde, est plus étroit :
#
#     L'ATTESTATION LA PLUS RECENTE DE LA PAIRE DOIT PORTER L'ORDINAL LE
#     PLUS HAUT.
#
# C'est la condition exacte pour que l'audit lise une attestation a jour.
# Mesure sur `origin/main` (227 paires, 3 963 attestations lues, par
# l'organe lui-meme, 15/11/2026) : **0 violation** -- le controle negatif
# de l'issue (`origin/main` passe) tient sans amenagement.
ATTEST_NAME_RE = re.compile(r"^(\d+)-(\d{4}-\d{2}-\d{2})-.+\.yaml$")


def attestation_date(name: str) -> Optional[str]:
    """Date d'attestation portee par le NOM du fichier, ou None.

    Le nom est `<ordinal>-<date>-<lane>.yaml` : la date est donc lisible
    sans I/O de contenu, ce qui permet de juger un ARBRE (base, tete,
    arbre de fusion) sans checkout.
    """
    m = ATTEST_NAME_RE.match(name)
    return m.group(2) if m else None


def top_ordinal_inversions(reg: dict) -> list[dict]:
    """Paires dont l'ordinal le plus HAUT n'est pas le plus recent.

    Fonction pure : prend le registre `{paire: {index: [noms]}}` et rend
    la liste des paires en infraction.

    Regles de lecture :
      * l'ordinal le plus haut d'une paire peut porter PLUSIEURS noms
        (deux lanes au meme index) : c'est deja une collision d'index, et
        la date retenue est alors la plus recente de ces noms -- une paire
        dont le haut porte la date la plus recente n'est PAS en infraction ;
      * un nom dont la date n'est pas lisible ne dit rien : il est ignore,
        et une paire ou AUCUNE date n'est lisible n'est jamais signalee
        (« je n'ai pas pu lire » n'est pas « c'est faux »).
    """
    out: list = []
    for pair in sorted(reg):
        indexes = reg[pair]
        if not indexes:
            continue
        top_index = max(indexes)
        top_names = list(indexes[top_index])
        top_dates = [d for d in (attestation_date(n) for n in top_names) if d]
        if not top_dates:
            continue
        top_date = max(top_dates)
        dated: list = []
        for idx, names in indexes.items():
            for n in names:
                d = attestation_date(n)
                if d:
                    dated.append((d, idx, n))
        if not dated:
            continue
        recent_date, _recent_index, _recent_name = max(dated)
        if top_date < recent_date:
            out.append({
                "pair": pair,
                "index": top_index,
                "top_names": sorted(top_names),
                "top_date": top_date,
                "recent_date": recent_date,
                "recent_names": sorted(n for d, _i, n in dated
                                       if d == recent_date),
            })
    return out


def ordinal_order_inversions(reg: dict) -> list[dict]:
    """Toutes les inversions d'ordre date/ordinal d'une paire (INFORMATIF).

    L'invariant « l'ordinal le plus HAUT est le plus recent » (voir
    `top_ordinal_inversions`) est le seul que l'audit de parite depende.
    L'invariant plus large « tout ordinal suit l'ordre des dates » est
    viole 410 fois dans 158 paires sur `origin/main` (mesure du 15/11/2026
    par l'organe lui-meme, sur `origin/main` = 75a559fd8fe56) :
    c'est la dette historique du registre, et il ne peut PAS devenir une
    porte -- une porte condamnerait la flotte sur une dette qu'aucun organe
    ne lit.

    Cette fonction rend ce.deuxieme invariant pour qu'il soit
    **REPRODUCTIBLE avec l'organe lui-meme** (le recensement demande par
    l'issue #26795) et non par un script a part. Elle n'est JAMAIS
    bloquante : elle decrit, elle ne refuse pas.
    """
    out: list = []
    for pair in sorted(reg):
        indexes = reg[pair]
        if len(indexes) < 2:
            continue
        dated: list = []
        for idx, names in indexes.items():
            for n in names:
                d = attestation_date(n)
                if d:
                    dated.append((int(idx) if str(idx).isdigit() else idx,
                                  d, n, idx))
        dated.sort(key=lambda t: (str(t[0]), t[2]))
        for i in range(1, len(dated)):
            prev, cur = dated[i - 1], dated[i]
            if cur[1] < prev[1]:
                out.append({
                    "pair": pair,
                    # l'index d'origine (zero-padded comme dans le registre),
                    # pas sa valeur numerique : le rapport doit citer le nom
                    # de fichier que le lecteur trouvera sur le disque.
                    "index": str(cur[3]),
                    "higher_index": str(prev[3]),
                    "higher_name": prev[2],
                    "higher_date": prev[1],
                    "name": cur[2],
                    "date": cur[1],
                })
    return out


def ordinal_date_inversion_reasons(base_reg: dict, other_reg: dict) -> list:
    """Inversions de TOUT-HAUT INTRODUITES par `other_reg`.

    Une inversion **heritee de la base** ne bloque pas : la PR qui la
    REPAIRE doit passer (meme contrat que les doublons d'index, #23208).
    Seule une inversion que la PR INTRODUIT -- une paire qui etait saine
    dans la base et ne l'est plus dans la tete -- est refusee.

    Fonction pure : prend les deux registres deja lus.
    """
    base_keys = {(v["pair"], v["index"])
                 for v in top_ordinal_inversions(base_reg)}
    out: list = []
    for v in top_ordinal_inversions(other_reg):
        if (v["pair"], v["index"]) in base_keys:
            continue
        out.append({
            "kind": "ordinal_date_inversion",
            "pair": v["pair"],
            "index": v["index"],
            "names": list(v["top_names"]),
            "top_date": v["top_date"],
            "recent_date": v["recent_date"],
            "recent_names": list(v["recent_names"]),
            "gist": (
                "l'ordinal le plus HAUT de la paire '%s' (%s, date %s) est "
                "plus ANCIEN que l'attestation la plus recente (%s, date %s). "
                "L'audit de parite lit l'ordinal le plus haut : il compare "
                "donc le carnet a une attestation perimee et rend un DRIFT "
                "que rien ne justifie. Le geste : renumeroter "
                "l'attestation la plus RECENTE (%s) AU-DESSUS de l'ordinal le "
                "plus haut de la paire, par `git mv` PUR (aucun contenu a "
                "toucher, aucune re-execution) ; ou rebaseliner la paire : "
                "`python scripts/notebook_tools/check_twin_parity.py --update "
                "--pair \"%s\" --by <lane>`."
                % (v["pair"], ", ".join(v["top_names"]), v["top_date"],
                   ", ".join(v["recent_names"]), v["recent_date"],
                   ", ".join(v["recent_names"]), v["pair"])
            ),
        })
    return out


# --- #18683 : classification semantique des collisions inter-revisions -------
# Le verdict de l'organe est binaire (`cross_ref` = collisions inter-revisions,
# peu importe combien de PRs sont impliquees). L'issue #18683 demande une
# **classification semantique** directement utilisable par un humain au merge
# gate :
#
#   ON-MAIN   la base porte deja l'index et une tete le RE-porte -> main
#                 passera au rouge des le premier merge. C'est un refus : le
#                 merge rendrait le garde CI definitif
#                 `test_audit_index_unique_and_no_identical_duplicates_per_pair`
#                 DRIFT-INTRO sur une autre PR qui n'a rien demande.
#                 Renumeroter la tete AVANT merge.
#   MULTI-PR  la base NE porte PAS l'index, mais deux ou plusieurs tetes
#                 differentes le portent. La premiere mergee gagne, la
#                 seconde renumerote. Avertissement, pas refus : c'est de
#                 la concurrence de lanes, pas une dette heritee.
#
# La classification regarde quelles refs apparaissent dans `by_ref` :
# si args.base est dans by_ref, c'est ON-MAIN ; sinon c'est MULTI-PR.
# Ce contrat est isole du subprocess git -- la fonction prend la liste
# `cross_ref` deja classee et la base_ref, et rend la meme liste avec un
# champ `verdict` supplementaire. Pure, testable, independante de git.
def classify_ordinal_collisions(cross_ref, *, base_ref):
    """Re-classe chaque `cross_ref` en `ON-MAIN` (refus) ou `MULTI-PR`
    (avertissement), selon que `base_ref` apparait dans `by_ref`.

    Predicat distinct du `--in-tree` intra-revision : la `intra_ref`
    (doublon dans la meme revision) releve du garde CI, pas de ce script
    (cf. docstring lignes 35-38).
    """
    out = []
    for c in cross_ref:
        verdict = "ON-MAIN" if base_ref in c.get("by_ref", {}) else "MULTI-PR"
        out.append({**c, "verdict": verdict})
    return out


def ordinal_correction_gist(pair, index, *, by_ref, base_ref):
    """Geste de correction nomme dans l'issue #18683, isole pour les tests.

    ON-MAIN : la tete doit renumeroter SON fichier vers le premier index
              libre (max(main)+1), par `git mv` PUR (aucune re-execution,
              aucun contenu a toucher -- la contiguite n'est pas testee,
              cf check_twin_index_collisions.py docstring l. 49-51).
    MULTI-PR : la derniere tete mergee doit renumeroter ; la premiere
              mergee passe.
    """
    if base_ref in by_ref:
        return (f"renumeroter la tete vers le premier index libre de '{pair}' "
                f"(max sur base + 1) par `git mv` PUR : "
                f"`git mv scripts/notebook_tools/twin_pairs.d/{pair}/"
                f"{index}-*.yaml scripts/notebook_tools/twin_pairs.d/{pair}/"
                f"<next>-2026-10-01-myia-ai-01-CoursIA-2.yaml` "
                "puis committer.")
    return (f"la premiere tete mergee de '{pair}' index {index} gagne ; "
            f"la seconde renumerote apres merge. Le geste est le meme qu'ON-MAIN "
            f"(git mv PUR) une fois l'ordre de merge connu.")


# --- mode PORTE (#23208) : la PR ne doit pas INTRODUIRE de collision ---------
# Le mode `--gate` est le predicat d'une PORTE CI bloquante : il ne demande
# pas « le registre est-il propre ? » (question sans base de comparaison), mais
# « cette PR aggrave-t-elle l'etat ? » -- seule question qui peut etre posee a
# une PR sans condamner la flotte.
#
# Ce qui BLOQUE :
#   * une collision inter-revisions (`cross_ref`) : deux revisions portent le
#     meme (paire, index) sous deux noms differents -> le MERGE cree deux
#     fichiers au meme index. Aucune revision ne couvrait l'union, donc ni la
#     base ni la tete ne portait la dette telle quelle : elle est introduite.
#   * un doublon intra-revision (`intra_ref`) que la BASE ne porte pas : la
#     tete ajoute un second nom pour un index deja pris -> `main` rougira au
#     merge sur le garde CI d'unicite.
#
# Ce qui ne BLOQUE PAS : un doublon HERITE de la base (`on_base`), que la PR
# ne fait qu'aggraver ou repare. Bloquer la pour ce motif condamnerait toute
# PR touchant le registre tant que la base porte la dette -- et la PR qui la
# REPARE (le renumerotage) doit passer.
def gate_verdict(cross: list, intra: list, *, base_ref: str) -> dict:
    """Verdict du mode PORTE. Pure : prend les listes deja classees.

    Rend `{"fail": bool, "reasons": [...]}`. Chaque raison porte le couple
    (paire, index), les noms en jeu et le geste de correction -- un garde qui
    dit QUOI est en cause vaut mieux qu'un garde qui dit « collision ».
    """
    reasons: list = []
    for c in cross:
        by_ref = c.get("by_ref", {})
        verdict = "ON-MAIN" if base_ref in by_ref else "MULTI-PR"
        reasons.append({
            "kind": "cross_ref",
            "pair": c["pair"],
            "index": c["index"],
            "verdict": verdict,
            "names": sorted({n for names in by_ref.values() for n in names}),
            "gist": ordinal_correction_gist(
                c["pair"], c["index"], by_ref=by_ref, base_ref=base_ref),
        })
    for c in intra:
        if base_ref in c.get("refs", []):
            # Dette de la base : la PR ne l'introduit pas. La PR qui la repare
            # doit passer, et une PR qui ne la touche pas n'est pas concernee.
            # Le sort de la dette appartient a la PR de rebaseline dediee.
            continue
        reasons.append({
            "kind": "intra_ref",
            "pair": c["pair"],
            "index": c["index"],
            "names": list(c.get("names", [])),
            "gist": (
                "renumeroter le fichier de la tete vers le premier index libre "
                "de la paire par `git mv` PUR (aucun contenu a toucher, "
                "aucune re-execution) : l'index %s est deja pris par %s"
                % (c["index"], ", ".join(c.get("names", [])))
            ),
        })
    return {"fail": bool(reasons), "reasons": reasons}


def exit_code(cross: list, intra: list, *, in_tree: bool) -> int:
    """Contrat de sortie, isole de l'affichage pour etre testable sans git.

    Une collision inter-revisions bloque TOUJOURS : c'est le merge qui la
    creerait, et aucun autre organe ne la voit. Un doublon intra-revision n'est
    bloquant que sur demande explicite (`--in-tree`) : il est deja le predicat
    du garde CI, et le compter deux fois ferait rougir deux organes pour un
    defaut.
    """
    if cross:
        return 1
    if intra and in_tree:
        return 1
    return 0


# --- verdicts OPEN-PR : l'ordinal revendique par une AUTRE PR ouverte -------
# La porte de base juge une PR contre SA base au push, et l'arbre de fusion
# ( `--merged`, cf. `merged_gate_reasons`) repond a « que portera `main` apres
# ce merge ? ». Ni l'un ni l'autre ne voit ce qui n'est pas encore merge :
# deux PRs qui prennent le meme ordinal pendant que ni l'une ni l'autre
# n'est mergee passent donc TOUTES LES DEUX, et la collision n'apparait
# qu'apres coup -- sur `main`, en rouge fleet-wide.
#
# Mesure fondatrice (#22299) : au push de #24010 (2026-11-01/02), sa base ne
# portait pas encore les ordinals `0024`-`0027` apportes par #23832 -- encore
# OUVERTE -- : la porte a rendu un VERT. Les deux PRs sont passees ; `main` a
# recu trois doublons (`0024`, `0025`, `0026`) que #24518 a dus renumeroter
# deux jours plus tard.
#
# Ce verdict porte sur ce que l'API sait et que le git ne sait pas encore : les
# ordinals REVENDIQUES par les PRs ouvertes. Il est BLOQUANT -- l'ordinal se
# renumerote avant le merge, pas apres -- et son geste est le meme `git mv`
# PUR que les autres verdicts.
def open_pr_reasons(claims_by_pr: dict, *, head_pr: int | None) -> list[dict]:
    """Verdicts OPEN-PR : un ordinal revendique par CETTE PR et par une autre.

    Pure : prend les revendications `{pr: [claims]}` et le numero de la PR
    interrogee. Sans `head_pr`, aucune raison n'est produite : une collision
    entre deux PRs qui ne sont pas celle-ci ne se decide pas ici (chacune la
    verra a son tour, a son propre push).
    """
    if head_pr is None:
        return []
    out: list[dict] = []
    for c in collisions_by_ordinal(claims_by_pr or {}):
        if int(head_pr) not in [int(p) for p in c["prs"]]:
            continue
        autres = [p for p in c["prs"] if int(p) != int(head_pr)]
        out.append({
            "kind": "open_pr",
            "pair": c["pair"],
            "index": c["index"],
            "names": list(c["names"]),
            "prs": list(c["prs"]),
            "gist": (
                "l'ordinal %s de la paire '%s' est deja revendique par la PR "
                "#%s, ENCORE OUVERTE : renumeroter VOTRE fichier vers le "
                "premier index libre de la paire par `git mv` PUR (aucun "
                "contenu a toucher, aucune re-execution). Attendre le merge "
                "ferait porter la collision par `main`."
                % (c["index"], c["pair"], ", #".join(str(p) for p in autres))
            ),
        })
    return out


def merged_gate_reasons(base_reg: dict, merged_reg: dict) -> list:
    """Raisons portees par l'ARBRE DE FUSION : ce que le MERGE rend visible.

    Fonction pure : prend les deux registres deja lus. Le registre de
    l'arbre de fusion dit ce que `main` portera **apres** le merge -- la
    seule revision qui repond a « `main` sera-t-il rouge apres ce merge ? ».
    Le registre de la base dit ce que `main` porte **avant**.

    Un doublon de l'arbre de fusion ne bloque que s'il n'existait PAS dans la
    base sous les memes noms :
      * dette de la base, inchangee par le merge -> la PR la REPAIRE, elle
        doit passer (une PR de renumerotation ne peut pas etre bloquee par
        la dette qu'elle supprime) ;
      * un nom que le merge AJOUTE a un index deja double, ou un index que
        le merge rend double -> le MERGE INTRODUIT la collision, elle bloque.

    Le predicat est donc : `len(noms fusion) >= 2` ET `noms fusion - noms
    base` non vide.
    """
    reasons: list = []
    for pair in sorted(set(merged_reg) | set(base_reg)):
        base_pair = base_reg.get(pair, {})
        merged_pair = merged_reg.get(pair, {})
        for index in sorted(merged_pair):
            names = set(merged_pair[index])
            if len(names) < 2:
                continue
            added = names - set(base_pair.get(index, ()))
            if not added:
                # Dette de la base, inchangee : le merge ne l'aggrave pas.
                continue
            reasons.append({
                "kind": "merged_ref",
                "pair": pair,
                "index": index,
                "names": sorted(names),
                "added": sorted(added),
                "gist": (
                    "l'arbre de fusion porte deux noms a l'index %s dans "
                    "'%s' (%s) : le MERGE rend `main` rouge sur le garde "
                    "d'unicite. Renumeroter le fichier que la tete ajoute "
                    "(%s) vers le premier index libre de la paire par "
                    "`git mv` PUR (aucun contenu a toucher, aucune "
                    "re-execution)."
                    % (index, pair, ", ".join(sorted(names)),
                       ", ".join(sorted(added)))
                ),
            })
    return reasons
