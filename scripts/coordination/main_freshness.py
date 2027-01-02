#!/usr/bin/env python3
"""Garde de fraicheur du tirage : un main local a jour, des organes a leur version d'origin/main.

Pourquoi cet organe existe
--------------------------
Mesures du 2026-11-14 (mandat mainteneur : « les doubles, les peremptions,
doivent donner lieu a des reparations d'organes qui n'ont pas su prevenir les
collisions ») :

* une lane a tire le tapis sur un clone dont le `main` local avait 605
  commits de retard sur `origin/main`, et en a conclu « sature, tout est
  livre » -- faux : ce qui est livre se lit sur `origin/main` ;
* une autre lane a vu le picker l'avertir que son script differait
  d'`origin/main` ([PICKER PERIME], #25522) et a continue : un
  avertissement n'arrete personne.

Trois etats, pas deux (invariant I4 de #28114, mandat du 22/11 : « degrade,
jamais bloque »). Avant de rendre des grains, l'organe de tirage mesure
l'ecart entre le `main` local et `origin/main` (`git fetch origin main`, puis
`git rev-list --count main..origin/main`) et rend l'un des trois etats :

* **FRAIS** : l'ecart est nul et les modules du tirage sont conformes a
  `origin/main` (la mesure compare l'arbre de travail a l'`origin/main`
  fraichement fetche, quel que soit le nom de la branche courante) ;
* **DEGRADE** : l'etat est mesure et imparfait -- le tirage rend sa file
  **avec un avertissement** ;
* **REFUSE** : l'etat n'a pas PU etre mesure (fetch rate, ref illisible) --
  une mesure ratee ne se publie jamais comme un vert, et on ne sert rien sur
  un etat inconnu.

Sont DEGRADE : l'ecart entre le `main` local et `origin/main`, et la
divergence d'un module du tirage d'`origin/main`. Sont REFUSE : la mesure
impossible seule.

Mesures du 22/11 qui ont fixe ces etats (#28114, defaillance 1) : `main`
local en retard de **2** commits -> `TIRAGE REFUSE [MAIN_PERIME]` et sortie
4 ; po-2028:CoursIA-2, a **123** commits de retard, n'a plus eu de picker du
tout. Un `main` qui bouge en permanence (30 fusions par jour) ne peut pas
etre un motif de blocage : c'est l'ETAT du depot qui est degrade, pas la
capacite du tirage.

Pourquoi la degradation est sure -- **sauf sous `ORGANE_DIVERGENT`**. Deux
causes, deux garanties, et l'une des deux ne garantit rien :

* **MAIN_PERIME** : le `main` local est en retard, mais le tirage ne lit que
  `origin/main`. L'ancre du tirage (le curseur de rotation) vit HORS du
  depot, dans l'etat local de la machine, et les donnees lues par le tirage
  sont live (GitHub), pas lues dans un fichier du depot. Le code execute est
  verifie identique a `origin/main` par la mesure de divergence des organes
  -- laquelle ne signale rien tant qu'aucun module du tirage ne diverge. Ce
  qui avait produit « sature, tout est livre » le 14/11 n'est plus possible
  par ce chemin.
* **ORGANE_DIVERGENT** : **la degradation n'est PAS sure** -- un module du
  tirage differe d'`origin/main`, donc **le code execute n'est PAS identique
  a `origin/main`** : c'est la version LOCALE qui sert, pas la version
  publiee. La file est malgre tout servie (invariant I4 : degrade, jamais
  bloque) et l'avertissement stderr le dit ; le remede est de remettre ces
  modules a leur version d'`origin/main`, puis de rejouer le tirage.
  (Formulation revue le 23/11 04:20Z sur #28114 : le paragraphe affirmait
  l'identite du code execute sous cette cause, ce qui etait faux.)

Le clone qui n'est pas sur `main` se mesure quand meme : les references
candidates sont `refs/heads/main` quand elle existe (un worktree partage les
refs du depot) puis `HEAD`, l'ecart retenu est le plus petit des deux, et le
verdict nomme la reference qui l'a donne. Un worktree cree depuis un
`origin/main` frais passe donc, meme si le `main` partage du clone principal
est en retard : le tirage ne lit qu'`origin/main`, et ce qu'il execute passe
par la mesure de divergence des organes -- qui peut la signaler
(`ORGANE_DIVERGENT`), sans bloquer le tirage.

`--allow-stale` passe outre, explicitement : le depassement est dit dans la
sortie JSON (`outre_passe: true`). C'est la voie de la lane qui developpe
l'organe de tirage lui-meme, pas une echappatoire silencieuse.

Le refus n'imprime PAS la commande de repli vers l'ancien picker : il ferait
rejouer le meme incident sous un organe qui, lui, se contente d'avertir. Le
remede est la mise a jour du clone.

Usage
-----
    python scripts/coordination/main_freshness.py [--repo <depot>] [--allow-stale] [--json]

Codes de sortie du standalone : 0 = frais ou degrade ; 1 = refus (mesure
impossible).
Cable dans tapis_rapide.py en tete du point d'entree : le REFUS s'y rend par
le code de sortie 4 (distinct du 3 « lecture incomplete », qui pointe le
repli -- ici le repli serait le contournement) ; la DEGRADATION laisse le
tirage se faire et s'annonce sur stderr (`TIRAGE DEGRADE [...]`) et dans le
rapport JSON (`fraicheur.degrade`).
"""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
from collections.abc import Callable
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from coordination import tapis_borne  # noqa: E402

#: Les organes du chemin de tirage : tout module dont le contenu change le
#: grain servi doit correspondre a `origin/main`, sinon le tirage est refuse
#: (`ORGANE_DIVERGENT`).
#:
#: La liste est **verifiee**, pas declaree : la fermeture d'import **statique**
#: des points d entree du tirage (la voie rapide, la voie legere, la prise en
#: charge, le tapis lourd) doit y etre incluse, et le tableau des modules de
#: `docs/reference/tapis-rapide.md` aussi. Un module du tirage entre dans
#: cette liste **avec** sa premiere livraison (la prescription du document) ;
#: l y entrer separement, plus tard, est un trou de la garde -- et le trou
#: se voit : la PR qui livre le module porte son propre rouge.
#:
#: Organe : `scripts/tests/test_main_freshness_organes.py`.
ORGANES = (
    # La LECTURE : le volume, le cache, la selection, la lecture ciblee,
    # le fil complet -- un module lu change la fenetre servie.
    # 07/12 (#30742) : `delivery_grammar.py` (la grammaire des marqueurs de
    # livraison) et `fil_tronque.py` (la troncature marquee du fil) entrent
    # ici avec leur premiere livraison -- le rouge de la PR qui les livre
    # est voulu.
    "scripts/coordination/delivery_grammar.py",
    "scripts/coordination/fil_tronque.py",
    "scripts/coordination/gh_bulk.py",
    "scripts/coordination/gh_bulk_echeance.py",
    "scripts/coordination/gh_bulk_prs.py",
    "scripts/coordination/gh_cache.py",
    "scripts/coordination/gh_cache_fichier.py",
    "scripts/coordination/gh_issues.py",
    "scripts/coordination/gh_lecture.py",
    "scripts/coordination/gh_prs_cache.py",
    "scripts/coordination/gh_recherche.py",
    "scripts/coordination/gh_run.py",
    "scripts/coordination/gh_selection.py",
    "scripts/coordination/gh_snapshot.py",

    # Le CHEMIN DU TIRAGE : classement, rotation, fenetre, qualification,
    # service, reprise, occupation, etats et tranche -- tous modifient le
    # grain servi, donc tous doivent correspondre a origin/main.
    # La grammaire des marqueurs de claim n'y entre PLUS depuis le 30/11
    # (#27726) : la seule regle du tirage qui lisait la clause `paths:` d'une
    # remise (RELACHEE) est retiree. `claim_grammar.py` reste dans le depot
    # comme le jumeau byte-exact de la grammaire de `check_lane_claim.py`
    # (garde d'equivalence, `scripts/tests/test_claim_grammar.py`), mais il ne
    # pese plus sur le grain servi.
    # Le predicat du plafond hebdomadaire des EPICs (#30488) y entre avec sa
    # premiere livraison : il decide l'ecart `PLAFOND`, donc le grain servi.
    "scripts/coordination/plafond_epic.py",
    "scripts/coordination/tapis_acceptance.py",
    "scripts/coordination/tapis_age.py",
    "scripts/coordination/tapis_ancre.py",
    # 01/01 (#29540) : le lecteur de l'etat de presence des entrees non
    # couvertes change le motif de livraison, donc la selection du grain.
    "scripts/coordination/tapis_artefact.py",
    "scripts/coordination/tapis_assiette.py",
    "scripts/coordination/tapis_attente.py",
    "scripts/coordination/tapis_avance.py",
    "scripts/coordination/tapis_avantages.py",
    "scripts/coordination/tapis_blocs.py",
    "scripts/coordination/tapis_borne.py",
    "scripts/coordination/tapis_cap_livraisons.py",
    "scripts/coordination/tapis_canon.py",
    "scripts/coordination/tapis_citations.py",
    "scripts/coordination/tapis_citations_merges.py",
    "scripts/coordination/tapis_cle.py",
    "scripts/coordination/tapis_composition.py",
    "scripts/coordination/tapis_compte.py",
    # `tapis_cumul.py` (cumul des preuves des livraisons) entre dans le
    # chemin du tirage : il pese sur le grain servi, donc il doit
    # correspondre a origin/main comme les autres modules du tirage.
    "scripts/coordination/tapis_cumul.py",
    "scripts/coordination/tapis_dernier_grain.py",
    "scripts/coordination/tapis_diff.py",
    "scripts/coordination/tapis_ecarts_fond.py",
    "scripts/coordination/tapis_entrelace.py",
    "scripts/coordination/tapis_equilibre.py",
    "scripts/coordination/tapis_etat.py",
    "scripts/coordination/tapis_etat_commit.py",
    "scripts/coordination/tapis_etat_issue.py",
    "scripts/coordination/tapis_etat_schema.py",
    "scripts/coordination/tapis_fenetre.py",
    "scripts/coordination/tapis_fil_complet.py",
    "scripts/coordination/tapis_hors_flotte.py",
    # 31/12 (#35810) : `tapis_hors_marqueur.py` lit le perimetre declare
    # HORS de la ligne du marqueur : un module du chemin du tirage entre
    # dans la liste avec sa premiere livraison.
    "scripts/coordination/tapis_hors_marqueur.py",
    # `tapis_joker.py` (la mesure d'un joker a un seul fichier suivi) entre
    # dans le chemin du tirage avec sa premiere livraison : il pese sur la
    # preuve par le diff, donc il doit correspondre a origin/main comme les
    # autres modules du tirage.
    "scripts/coordination/tapis_joker.py",
    "scripts/coordination/tapis_labels.py",
    "scripts/coordination/tapis_leger.py",
    "scripts/coordination/tapis_leger_fenetre.py",
    "scripts/coordination/tapis_leger_rapport.py",
    "scripts/coordination/tapis_leger_texte.py",
    "scripts/coordination/tapis_leger_texte_occupation.py",
    "scripts/coordination/tapis_lisibles.py",
    "scripts/coordination/tapis_livree.py",
    "scripts/coordination/tapis_lot.py",
    "scripts/coordination/tapis_marqueurs.py",
    "scripts/coordination/tapis_nature.py",
    "scripts/coordination/tapis_non_tente.py",
    "scripts/coordination/tapis_occupation.py",
    "scripts/coordination/tapis_occupation_base.py",
    "scripts/coordination/tapis_occupation_rapport.py",
    "scripts/coordination/tapis_occupation_reintroduction.py",
    "scripts/coordination/tapis_origami.py",
    "scripts/coordination/tapis_perimetre.py",
    "scripts/coordination/tapis_position.py",
    "scripts/coordination/tapis_preuve.py",
    "scripts/coordination/tapis_preuves.py",
    "scripts/coordination/tapis_prise_en_charge.py",
    "scripts/coordination/tapis_public.py",
    "scripts/coordination/tapis_qualification.py",
    "scripts/coordination/tapis_qualification_fil.py",
    "scripts/coordination/tapis_rapide.py",
    "scripts/coordination/tapis_rapide_parents.py",
    # 31/12 (#35792) : `tapis_renommages.py` applique le registre des
    # renommages a la preuve de livraison, des deux cotes de la comparaison.
    "scripts/coordination/tapis_renommages.py",
    "scripts/coordination/tapis_repartie.py",
    "scripts/coordination/tapis_repli.py",
    "scripts/coordination/tapis_repli_cache.py",
    "scripts/coordination/tapis_repli_cause.py",
    "scripts/coordination/tapis_reprise_livree.py",
    "scripts/coordination/tapis_retry.py",
    "scripts/coordination/tapis_reverif.py",
    "scripts/coordination/tapis_rotation.py",
    "scripts/coordination/tapis_sature.py",
    "scripts/coordination/tapis_seance.py",
    "scripts/coordination/tapis_service.py",
    "scripts/coordination/tapis_service_secours.py",
    "scripts/coordination/tapis_tete.py",
    "scripts/coordination/tapis_tranche.py",
    "scripts/coordination/tapis_tri_service.py",
    "scripts/coordination/tapis_universel.py",
    "scripts/coordination/tapis_universel_rapport.py",
    "scripts/coordination/tapis_verdict.py",
    "scripts/coordination/tapis_visites.py",
    "scripts/coordination/tapis_voie_leger.py",

    # Les PERIPHERIES du tirage : le parcage, la journalisation, les
    # campagnes gelees, la jambe « worktrees nommes » (#23500 remede 2), la
    # garde elle-meme et le tapis lourd.
    "scripts/coordination/frozen_campaigns.py",
    "scripts/coordination/main_freshness.py",
    "scripts/coordination/named_worktrees.py",
    "scripts/coordination/origami_parking.py",
    "scripts/coordination/tirage_journal.py",
    "scripts/pick_idle_grain.py",

    # Les modules du chemin du tirage arrives dans la liste **avec** leur
    # premiere livraison (doctrine de `docs/reference/tapis-rapide.md`) :
    #  - `requalify_merged_exclusions.py` : fusionne sur `main` (#27297) sans
    #    avoir ete declare -- le trou etait **silencieux** et laissait le
    #    module servir des grains sous un contrat perime (#27242) ;
    #  - `tapis_doctrine_livraison.py` : module neuf de la doctrine de
    #    livraison (PR #33316), declare avec sa premiere livraison.
    "scripts/coordination/requalify_merged_exclusions.py",
    "scripts/coordination/tapis_doctrine_livraison.py",
)

FETCH_TIMEOUT_S = 120

#: Les conditions DURES : elles seules refusent le tirage. Une mesure ratee
#: ne se publie jamais comme un vert, et on ne sert rien sur un etat inconnu.
RAISONS_DURES = frozenset({"MESURE_IMPOSSIBLE"})

#: Les conditions DEGRADABLES (invariant I4 de #28114) : l'etat est mesure et
#: imparfait -- le tirage rend sa file, avec un avertissement.
RAISONS_DEGRADABLES = frozenset({"MAIN_PERIME", "ORGANE_DIVERGENT",
                                 "FRAICHEUR_BORNEE"})

#: Runner injectable : argv + timeout -> (rc, stdout, stderr), tous strippes.
Run = Callable[[list[str], int], tuple[int, str, str]]


def run_defaut(argv: list[str], timeout: int) -> tuple[int, str, str]:
    """Lance une commande bornee ; rend (rc, stdout, stderr) stripes."""
    try:
        out = subprocess.run(argv, capture_output=True, text=True, encoding="utf-8",
                             errors="replace", timeout=timeout, check=False)
    except subprocess.TimeoutExpired:
        return 124, "", f"timeout apres {timeout} s : {' '.join(argv[:4])}"
    except OSError as exc:
        return 127, "", f"commande introuvable : {exc}"
    return out.returncode, out.stdout.strip(), out.stderr.strip()


def _run_borne(run, argv: list[str], cap: float, echeance: float | None):
    """L'appel git, borne par la commande : (rc, out, err, borne).

    `borne` dit si c'est NOTRE borne qui a coupe l'appel, et non une panne du
    depot : la distinction change le verdict -- une mesure IMPOSSIBLE refuse
    le tirage (invariant I4), une mesure coupee par le BUDGET le degrade (la
    freshness ne se mesure plus, mais le tirage rend sa file).
    """
    timeout = tapis_borne.timeout_borne(cap, echeance)
    if timeout <= 0:
        return 124, "", "budget de commande epuise", True
    rc, out, err = run(argv, timeout)
    return rc, out, err, (rc == 124 and timeout < int(cap))


def _premiere_ligne(err: str) -> str:
    """Premiere ligne d'un stderr git, bornee : c'est elle qui nomme la panne."""
    return err.splitlines()[0][:160] if err else "(sans message)"


def mesurer(depot: str | Path, organes: tuple[str, ...] = ORGANES,
            run: Run = run_defaut, echeance: float | None = None) -> dict:
    """La mesure brute : ecart main..origin/main et organes divergents.

    Rend un dict toujours serialisable. `cause` non nul = mesure impossible :
    l'appelant refuse, il ne_vert JAMAIS une mesure qu'il n'a pas pu prendre
    (meme doctrine que session_hygiene.check_fetch).
    """
    depot = Path(depot)
    # La garde de fraicheur prend SA PART du budget de la commande : elle ne
    # peut pas affamer le tirage (mesure du 25/11 : 35 s sur ce depot).
    echeance = tapis_borne.part(echeance, tapis_borne.FRAICHEUR_S)
    m: dict = {"depot": str(depot), "branche": None, "ref_mesure": None,
               "ecart": None, "organes_divergents": [], "cause": None,
               "borne": False}
    git = ["git", "-C", str(depot)]

    # `--no-recurse-submodules` : la mesure ne porte que sur le main du depot.
    # Sans lui, `fetch.recurseSubmodules` (defaut on-demand) enchaine la
    # recuperation des sous-modules : mesure du 28/11 sur ai-01, 83,6 s de
    # recursion pour 8,2 s de fetch, et le tirage sortait DEGRADE a chaque
    # passe (budget de commande epuise).
    rc, _, err, borne = _run_borne(run, [*git, "fetch", "-q", "--no-recurse-submodules",
                                         "origin", "main"],
                                   FETCH_TIMEOUT_S, echeance)
    if rc != 0:
        if borne:
            m["cause"] = ("budget de commande epuise : la fraicheur n'a pas "
                          "pu etre mesuree")
            m["borne"] = True
        else:
            m["cause"] = (f"git fetch origin main a echoue (rc={rc}, {_premiere_ligne(err)}) : "
                          "la fraicheur ne peut pas etre mesuree")
        return m

    rc, out, _ = _run_borne(run, [*git, "rev-parse", "--abbrev-ref", "HEAD"],
                           30, echeance)[:3]
    if rc == 0:
        m["branche"] = out or "(detache)"

    # References candidates : le main LOCAL (un worktree partage les refs du
    # depot, la branche courante n'y change rien) PUIS le HEAD qui execute.
    # Le tirage ne lit qu'origin/main ; ce qu'il execute est couvert par
    # ORGANE_DIVERGENT. Un worktree cree depuis un origin/main frais est donc
    # a jour meme quand le main partage du clone principal est en retard :
    # retenir le plus petit ecart, et nommer la reference qui l'a donne
    # (mesure du 15/11 : une lane refusee a 381 commits depuis un worktree
    # frais, sans pouvoir toucher le checkout partage).
    rc, out, _ = _run_borne(run, [*git, "rev-parse", "--verify", "-q",
                                    "refs/heads/main"], 30, echeance)[:3]
    candidates = (["refs/heads/main"] if rc == 0 and out else []) + ["HEAD"]
    meilleur: tuple[int, str] | None = None
    for ref in candidates:
        rc, out, err, borne = _run_borne(
            run, [*git, "rev-list", "--count", f"{ref}..origin/main"], 60, echeance)
        if rc != 0 or not out.strip().isdigit():
            m["ref_mesure"] = ref
            if borne:
                m["cause"] = ("budget de commande epuise : l'ecart de "
                              f"{ref} n'a pas pu etre mesure")
                m["borne"] = True
            else:
                m["cause"] = (f"rev-list --count {ref}..origin/main illisible "
                              f"(rc={rc}, {_premiere_ligne(err) or out[:80]})")
            return m
        ecart = int(out.strip())
        if meilleur is None or ecart < meilleur[0]:
            meilleur = (ecart, ref)
        if ecart == 0:
            break
    m["ecart"], m["ref_mesure"] = meilleur

    rc, out, err, borne = _run_borne(
        run, [*git, "diff", "--name-only", "origin/main", "--", *organes], 60, echeance)
    if rc != 0:
        if borne:
            m["cause"] = ("budget de commande epuise : les organes divergents "
                          "n'ont pas pu etre compares")
            m["borne"] = True
        else:
            m["cause"] = (f"diff origin/main -- <organes du tirage> illisible "
                          f"(rc={rc}, {_premiere_ligne(err)})")
        return m
    m["organes_divergents"] = [l.strip() for l in out.splitlines() if l.strip()]
    return m


def garder(depot: str | Path, allow_stale: bool = False,
           organes: tuple[str, ...] = ORGANES, run: Run | None = None,
           echeance: float | None = None) -> dict:
    """Le verdict de garde : trois etats, `raisons` nomment le remede.

    * `refuse` : l'etat n'a pas pu etre mesure -- le tirage s'arrete ;
    * `degrade` : l'etat est mesure et imparfait -- le tirage rend sa file
      avec un avertissement (invariant I4 de #28114) ;
    * `ok` : rien a signaler.

    `outre_passe` est vrai quand un etat imparfait a ete mesure ET que
    `allow_stale` l'a explicitement accepte : le depassement se lit dans la
    sortie JSON, il ne se prend pas en silence.
    """
    if run is None:
        # Sous pytest, la garde ne touche ni reseau ni depot reel : les tests
        # qui la veulent lui injectent un `run` ou posent MAIN_FRESHNESS_FORCE
        # (memes coutures que le journal de tirage de pick_idle_grain.py).
        if "PYTEST_CURRENT_TEST" in os.environ and not os.environ.get("MAIN_FRESHNESS_FORCE"):
            return {"ok": True, "refuse": False, "degrade": False,
                    "outre_passe": False, "raisons": [], "raisons_dures": [],
                    "raisons_degradees": [], "passe": "pytest"}
        run = run_defaut
    m = mesurer(depot, organes=organes, run=run, echeance=echeance)
    raisons: list[dict] = []
    if m["cause"]:
        if m.get("borne"):
            raisons.append({"code": "FRAICHEUR_BORNEE", "motif": m["cause"],
                            "remede": ("rejouer le tirage ; elargir --budget-s si "
                                      "le reseau est lent")})
        else:
            raisons.append({"code": "MESURE_IMPOSSIBLE", "motif": m["cause"],
                            "remede": "retablir le fetch (reseau, credential) puis relancer"})
    else:
        if m["ecart"]:
            remede = ("git pull --ff-only" if m["branche"] == "main" else
                      "revenir sur main puis `git pull --ff-only` ; un worktree se "
                      "recree depuis un origin/main a jour")
            raisons.append({"code": "MAIN_PERIME",
                            "motif": (f"le main local est en retard de {m['ecart']} "
                                      "commit(s) sur origin/main"),
                            "remede": remede})
        if m["organes_divergents"]:
            raisons.append({"code": "ORGANE_DIVERGENT",
                            "motif": ("module(s) du tirage differents d'origin/main : "
                                      + ", ".join(m["organes_divergents"])),
                            "remede": ("remettre ces fichiers a leur version d'origin/main "
                                       "puis rejouer le tirage")})
    dures = [r for r in raisons if r["code"] in RAISONS_DURES]
    degradees = [r for r in raisons if r["code"] in RAISONS_DEGRADABLES]
    return {**m, "ok": not raisons, "allow_stale": bool(allow_stale),
            "refuse": bool(dures and not allow_stale),
            "degrade": bool(degradees) and not dures,
            "outre_passe": bool(raisons and allow_stale),
            "raisons": raisons,
            "raisons_dures": dures,
            "raisons_degradees": degradees}


def garder_et_dire(depot: str | Path, allow_stale: bool = False,
                   echeance: float | None = None) -> dict:
    """La garde et son rendu pour le tapis : le verdict tel quel, imprime.

    Le refus va sur ses deux canaux -- chaque raison sur stderr avec son
    remede, le verdict complet en JSON sur stdout -- et l'appelant (le point
    d'entree du tapis) rend le code 4, distinct du 3 « lecture incomplete » ;
    aucun des deux ne renvoie au tapis lourd (#26926). Un
    outrepasse `--allow-stale` se dit sur stderr : il ne se prend pas en
    silence. Le tapis attache ensuite le verdict au rapport JSON (`fraicheur`).

    La DEGRADATION (invariant I4 de #28114) ne s'ecrit que sur stderr :
    stdout porte le RAPPORT du tirage, qui doit rester du JSON parseable.
    Le verdict complet voyage dans le rapport (`fraicheur`).
    """
    v = garder(depot, allow_stale=allow_stale, echeance=echeance)
    if v["refuse"]:
        for r in v["raisons"]:
            print(f"TIRAGE REFUSE [{r['code']}] : {r['motif']} -- remede : {r['remede']}",
                  file=sys.stderr)
        sys.stdout.buffer.write((json.dumps(v, ensure_ascii=False, indent=1)
                                 + "\n").encode("utf-8"))
    elif v.get("degrade"):
        for r in v["raisons_degradees"]:
            print(f"TIRAGE DEGRADE [{r['code']}] : {r['motif']} -- remede : {r['remede']}",
                  file=sys.stderr)
        if any(r["code"] == "ORGANE_DIVERGENT" for r in v["raisons_degradees"]):
            # La degradation n'est PAS sure sous cette cause : le code execute
            # n'est pas identique a origin/main. Il faut le dire sur stderr,
            # la ou la lane lit l'avertissement (revue de #28137, 23/11).
            print("ATTENTION [ORGANE_DIVERGENT] : le code execute n'est PAS "
                  "identique a origin/main -- la file servie est produite par "
                  "une version locale du chemin du tirage, differente de la "
                  "version publiee ; remettre ces modules a leur version "
                  "d'origin/main puis rejouer le tirage.", file=sys.stderr)
        print("TIRAGE DEGRADE : la file est servie sur un etat perime "
              "(invariant I4 de #28114) ; le verdict complet est dans le "
              "rapport (fraicheur).", file=sys.stderr)
    if v.get("outre_passe"):
        print("TIRAGE SUR UN ETAT PERIME (--allow-stale) : "
              + " ; ".join(r["motif"] for r in v["raisons"]), file=sys.stderr)
    return v


def _texte(v: dict) -> str:
    if v.get("passe") == "pytest":
        return "garde inactive sous pytest (MAIN_FRESHNESS_FORCE pour la forcer)"
    lignes = [f"fraicheur -- depot {v.get('depot')} -- branche {v.get('branche')} "
              + f"-- reference mesuree {v.get('ref_mesure')}"]
    if v.get("cause"):
        lignes.append(f"MESURE IMPOSSIBLE : {v['cause']}")
    if v.get("ecart") is not None:
        lignes.append(f"ecart main..origin/main : {v['ecart']} commit(s)")
    for r in v.get("raisons") or []:
        lignes.append(f"[{r['code']}] {r['motif']}")
        lignes.append(f"  remede : {r['remede']}")
    if v.get("refuse"):
        lignes.append("REFUS : l'etat n'a pas pu etre mesure ; le tirage s'arrete.")
    elif v.get("degrade"):
        lignes.append("DEGRADE : le tirage rend sa file, avec cet avertissement "
                      "(invariant I4 de #28114).")
    if v.get("outre_passe"):
        lignes.append("OUTRE-PASSE par --allow-stale : le tirage rend des grains "
                      + "sur un etat perime, en connaissance de cause.")
    if v.get("ok") and not v.get("raisons"):
        lignes.append("OK : clone frais, organes conformes a origin/main.")
    return "\n".join(lignes)


def main(argv: list[str] | None = None) -> int:
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(encoding="utf-8", errors="replace")
    ap = argparse.ArgumentParser(
        description="Garde de fraicheur du tirage : degrade sur un main local "
                    "en retard ou un organe divergent d'origin/main ; refuse "
                    "seulement si la mesure est impossible.")
    ap.add_argument("--repo", default=".", help="depot a mesurer (defaut : cwd)")
    ap.add_argument("--allow-stale", action="store_true",
                    help="outre-passer le refus, explicitement (dit dans le JSON)")
    ap.add_argument("--json", action="store_true", help="sortie structuree")
    args = ap.parse_args(argv)
    v = garder(Path(args.repo), allow_stale=args.allow_stale)
    out = json.dumps(v, ensure_ascii=False, indent=1) if args.json else _texte(v)
    sys.stdout.buffer.write((out + "\n").encode("utf-8"))
    return 1 if v["refuse"] else 0


if __name__ == "__main__":
    sys.exit(main())
