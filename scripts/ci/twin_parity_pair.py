#!/usr/bin/env python3
"""La DECISION de parite d'une paire de carnets jumeaux (#26364, tranche T7).

`scripts/notebook_tools/check_twin_parity.py` parle a git : il lit les
git blob SHA des carnets (`git ls-tree`) et, pour les paires dont l'audit
enregistre une empreinte metadata-immune (`git show` + `json.loads`). Ce
module ne parle a PERSONNE : il calcule un VERDICT a partir de donnees
recues en parametre, et rend une decision que l'organe applique.

Ce qui se DECIDE ici
---------------------
* le STATUT d'une paire -- `OK`, `DRIFT`, `NUMBERING-DRIFT` ou `MISSING` --
  et sa FRONTIERE : `MISSING` l'emporte sur `NUMBERING-DRIFT`, qui
  l'emporte sur `DRIFT` ;
* le NUMERO DE BASE d'un jumeau (le premier groupe de chiffres de son chemin
  DECLARE) et la DIVERGENCE de numerotation (#12933), avec sa voie
  DOCUMENTEE (`numbering_exception`) qui laisse la paire en `OK` ;
* la REGLE de comparaison des empreintes (#9399 volet c) : les
  `content_*_sha` (metadata-immunes) quand l'audit les porte, sinon les git
  blob SHA (legacy) ;
* la PORTE des empreintes de contenu : lesquelles l'organe doit MESURER --
  la flotte legacy ne paie ainsi ni un `git show` ni un `json.loads` par
  carnet ;
* les COTES en drift (`drift_sides`, #23020) et l'absence de REFERENCE
  (`no_baseline`) ;
* la FORME des messages (`details`) et la FORME du verdict rendu (les cles
  et leur ordre).

Un organe propose, il ne fait pas autorite : ce module ne rend AUCUN code de
sortie et ne dit PAS quel carnet est absent de git. `check_pair` reste le
seul a mesurer les empreintes (git) et a appliquer le verdict.
"""
from __future__ import annotations

import dataclasses
import re


# --- le numero de base d'un jumeau (EPIC #12933) ----------------------------


def _twin_base_number(rel_path: str) -> str | None:
    """Numero de base d'un jumeau depuis son chemin DECLARE (EPIC #12933).

    Premier groupe de chiffres du basename. Convention du depot : deux jumeaux
    d'une meme paire partagent ce numero (App-N / SW-N / <Prefixe>-N) ; le
    suffixe lettre minuscule qui peut suivre (ex. App-10b) designe un compagnon
    legitime (3e notebook de la serie) et n'EST PAS extrait -- seule la partie
    numerique compte, un compagnon 10b cote C# face a un 10 cote Python n'est
    donc PAS une derive de numerotation.

    Retourne None si le basename n'a aucun chiffre (on ne compare pas ce qu'on
    ne peut pas numeroter). Evalue le chemin tel que DECLARE dans le registre,
    pas le disque : un renommage unilateral reste visible meme si les deux
    fichiers existent par ailleurs.
    """
    base = str(rel_path).replace("\\", "/").rsplit("/", 1)[-1]
    m = re.search(r"\d+", base)
    return m.group(0) if m else None


# --- la regle de comparaison des empreintes (#9399 volet c) ------------------


def _cmp_pair_shas(d: dict) -> tuple:
    """SHAs de comparaison (no-op / drift) extraits d'un enregistrement d'audit.

    Prefer les `content_*_sha` (metadata-immunes, #9399 volet c) quand l'audit
    les porte ; sinon retombe sur les `python_sha`/`csharp_sha` (git blob SHA,
    legacy pre-content_sha). Centralise la regle de preference afin que
    `_shas_match` (no-op au --update) et `verify_pair` (DRIFT au --check)
    appliquent la MEME definition de « rien n'a change ». Paire Python+Rust
    (#27098) : sans empreinte C# dans l'enregistrement, le second element est
    `None` -- c'est au rust de jouer ce role la.
    """
    cp = d.get("content_python_sha")
    cc = d.get("content_csharp_sha")
    if cp is not None and (cc is not None or d.get("csharp_sha") is None):
        return cp, cc
    return d.get("python_sha"), d.get("csharp_sha")


# --- la porte des empreintes de contenu --------------------------------------


@dataclasses.dataclass(frozen=True)
class Empreintes:
    """Les six empreintes COURANTES d'une paire, mesurees par l'organe.

    `blob_*` : le git blob SHA du carnet a la ref demandee (`None` si le
    carnet est absent de git a cette ref).

    `contenu_*` : le SHA-256 metadata-immune du carnet (#9399 volet c).
    `None` signifie soit « non mesure » (la porte de la comparaison de
    contenu est fermee), soit « le carnet est illisible a cette ref » -- c'est
    la porte, lue sur l'enregistrement d'audit, qui distingue les deux.
    """
    blob_python: str | None
    blob_csharp: str | None
    blob_rust: str | None
    contenu_python: str | None
    contenu_csharp: str | None
    contenu_rust: str | None


def porte_empreinte_contenu(audit: dict, cotes: tuple) -> tuple[bool, bool, bool]:
    """Quelles empreintes de CONTENU l'organe doit MESURER pour cette paire.

    Les trois drapeaux sont, dans l'ordre : le cote Python, le cote C#, le
    cote Rust.

    * `contenu_python` : l'audit porte-t-il une `content_python_sha` ET
      (le cote C# n'est pas declare OU l'audit porte une
      `content_csharp_sha`) ? Sans cela, la comparaison retomberait sur les
      git blob SHA pour un seul cote -- et un tampon de metadata
      (`metadata.cost`) serait lu comme une derive.
    * `contenu_csharp` : le drapeau Python ET le cote C# est declare.
    * `contenu_rust` : le cote Rust est declare ET l'audit porte une
      `content_rust_sha`.

    La PORTE est une decision, pas une mesure : elle se lit sur
    l'enregistrement d'audit, jamais sur le disque. L'organe ne lance un
    `git show` que pour ce que la porte ouvre -- la flotte legacy (aucune
    `content_*_sha` enregistree) ne paie ainsi ni un `git show` ni un
    `json.loads` par carnet.
    """
    py, cs, ru = cotes
    contenu = (audit.get("content_python_sha") is not None
               and (cs is None or audit.get("content_csharp_sha") is not None))
    return (
        contenu,
        contenu and bool(cs),
        bool(ru) and audit.get("content_rust_sha") is not None,
    )


# --- le verdict d'une paire ---------------------------------------------------


def verdict_paire(
    pair: dict,
    audit: dict,
    cotes: tuple,
    empreintes: Empreintes,
) -> dict:
    """Le verdict d'une paire, et sa forme exacte.

    `pair` : l'entree du registre (nom, famille, `numbering_exception`...).
    `audit` : le dernier enregistrement d'audit de la paire.
    `cotes` : les cotes DECLAREES `(python, csharp, rust)` ; un cote non
    declare vaut `None` et n'est jamais evalue.
    `empreintes` : les six empreintes COURANTES mesurees par l'organe.

    Rend le dictionnaire du verdict : `status`, `drift_sides`,
    `no_baseline`, les SHA courants et enregistres, et les `details` -- les
    messages, dans l'ordre ou l'organe les affiche.
    """
    py, cs, ru = cotes
    name = pair.get("name", "?")
    rec_py = audit.get("python_sha")
    rec_cs = audit.get("csharp_sha")
    rec_ru = audit.get("rust_sha")

    # La porte est RELUE sur l'audit, ici comme dans l'organe : les deux
    # doivent tomber sur la meme reponse, sinon l'organe mesurerait une
    # empreinte que le verdict ignore (ou l'inverse).
    use_content, _use_content_cs, use_content_ru = porte_empreinte_contenu(audit, cotes)

    cur_py = empreintes.blob_python
    cur_cs = empreintes.blob_csharp
    cur_ru = empreintes.blob_rust
    cur_cpy = empreintes.contenu_python
    cur_ccs = empreintes.contenu_csharp
    cur_cru = empreintes.contenu_rust

    details = []
    status = "OK"
    # #23020 : ensemble des COTES en drift a cette ref. Le `status` agrege ne
    # dit pas QUEL jumeau a bouge -- c'est ce qui faisait classer "pre-existant"
    # un drift AJOUTE par la PR sur l'AUTRE jumeau.
    drift_sides: set[str] = set()
    py_drift = False
    cs_drift = False
    ru_drift = False
    no_baseline = False

    if cur_py is None:
        details.append(f"Python MANQUANT dans git : {py}")
        status = "MISSING"
        drift_sides.add("python")
    # Un cote NON DECLARE n'est jamais MANQUANT : seuls les cotes declares comptent.
    if cs and cur_cs is None:
        details.append(f"C# MANQUANT dans git : {cs}")
        status = "MISSING"
        drift_sides.add("csharp")
    if ru and cur_ru is None:
        details.append(f"Rust MANQUANT dans git : {ru}")
        status = "MISSING"
        drift_sides.add("rust")

    # Verdict NUMBERING-DRIFT (EPIC #12933) : numeros de base distincts entre
    # les jumeaux DECLARES. Evalue AVANT la comparaison de SHAs : si la
    # numerotation a diverge, la paire est cassee a un niveau plus fondamental
    # que l'empreinte de contenu -- realigner les numeros (rename) changera de
    # toute facon les chemins et rendra la comparaison SHA courante caduque.
    # MISSING garde la priorite (fichier absent = le cas le plus severe ; le
    # detail de numerotation reste alors seulement informatif, non emis).
    num_py = _twin_base_number(py)
    num_cs = _twin_base_number(cs) if cs else None
    if status == "OK" and num_py is not None and num_cs is not None and num_py != num_cs:
        ne_raw = pair.get("numbering_exception")
        ne = ne_raw.strip() if isinstance(ne_raw, str) else ""
        if ne:
            details.append(
                f"Numerotation divergente documentee : python base={num_py} vs "
                f"csharp base={num_cs} -- exception : {ne}"
            )
        else:
            details.append(
                f"Numero de base divergent : python={num_py} ({py}) vs "
                f"csharp={num_cs} ({cs}) -- renommage unilateral (classe #5361) ou "
                f"declaration erronee. Realigner les numeros, OU documenter la "
                f"divergence via `numbering_exception: <raison>` dans l'entree du "
                f"registre (#12933)."
            )
            status = "NUMBERING-DRIFT"

    # Numbering du cote rust optionnel (#27098 organe 1) : meme principe
    # « parite des identifiants » que le bloc py/cs ci-dessus, aligne sur le
    # numero du jumeau PYTHON (reference du triplet). Bloc SEPARE pour ne pas
    # toucher aux messages py/cs que les tests pinnent -- le triplet partage le
    # meme numbering_exception que la paire.
    num_ru = _twin_base_number(ru) if ru else None
    if status == "OK" and ru and num_ru is not None and num_py is not None \
            and num_ru != num_py:
        ne_raw = pair.get("numbering_exception")
        ne = ne_raw.strip() if isinstance(ne_raw, str) else ""
        if ne:
            details.append(
                f"Numerotation divergente documentee : rust base={num_ru} vs "
                f"python base={num_py} -- exception : {ne}"
            )
        else:
            details.append(
                f"Numero de base divergent : rust={num_ru} ({ru}) vs "
                f"python={num_py} ({py}) -- renommage unilateral (classe #5361) "
                "ou declaration erronee. Realigner les numeros, OU documenter la "
                "divergence via `numbering_exception: <raison>` dans l'entree du "
                "registre (#12933)."
            )
            status = "NUMBERING-DRIFT"

    if status != "MISSING":
        # Verdict DRIFT : preferer les content_*_sha (metadata-immunes) quand
        # l'audit les enregistre ; sinon retomber sur les git blob SHA (legacy).
        # Un tampon metadata.cost seul -> content inchange -> PAS de DRIFT
        # (faux positif). Un fix de prose / re-exec -> content change -> DRIFT
        # (vrai positif, critere d'acceptation ai-01 #9399).
        #
        # #23020 (review du 2026-11-02, point 1) : la comparaison des SHAs est
        # evaluee AUSSI sous NUMBERING-DRIFT. Le garde `status == "OK"`
        # d'avant laissait `drift_sides` VIDE sur ce chemin : une PR qui
        # introduisait un drift de contenu sous couvert d'une divergence de
        # numerotation etait alors classee "pre-existant" (gate VERT), parce
        # que l'ensemble vide est contenu dans n'importe quel ensemble. Le
        # statut AGREGE reste NUMBERING-DRIFT (la numerotation est un niveau
        # plus fondamental que l'empreinte) -- ce qui change, c'est que les
        # COTES en drift sont desormais populatees, et le verdict per-pair
        # peut les comparer.
        rec_cpy, rec_ccs = _cmp_pair_shas(audit)
        if use_content:
            py_drift = (cur_cpy is not None and cur_cpy != rec_cpy)
            # #31112 : un cote NON DECLARE n'est jamais evalue (cf. le bloc
            # MISSING ci-dessus). Une empreinte d'audit residuelle sur ce cote
            # ne fabrique donc pas de drift : sans cette porte, `cur_ccs`
            # valait None et le message ci-dessous levait un TypeError.
            cs_drift = (cs is not None and cur_ccs is not None
                        and cur_ccs != rec_ccs)
            no_baseline = (cur_cpy is None or (cs is not None and cur_ccs is None))
            if py_drift:
                details.append(f"Python a drift (content) : {str(rec_cpy)[:8]} -> {cur_cpy[:8]}")
            if cs_drift:
                details.append(f"C# a drift (content) : {str(rec_ccs)[:8]} -> {cur_ccs[:8]}")
        else:
            py_drift = (rec_py is not None and cur_py != rec_py)
            # #31112 : meme porte que la branche contenu. Le cas mesure par la
            # revue de #30940 : paire Python+Rust sans C# declare, dont l'audit
            # (anterieur au mode contenu) porte encore un `csharp_sha`. Sans la
            # porte `cs is not None`, `cs_drift` devenait vrai pour un cote
            # absent et `cur_cs[:8]` levait `TypeError: 'NoneType' ...`.
            cs_drift = (cs is not None and rec_cs is not None
                        and cur_cs is not None and cur_cs != rec_cs)
            no_baseline = (rec_py is None or (cs is not None and rec_cs is None))
            if py_drift:
                details.append(f"Python a drift : {rec_py[:8]} -> {cur_py[:8]}")
            if cs_drift:
                details.append(f"C# a drift : {rec_cs[:8]} -> {cur_cs[:8]}")
        if no_baseline:
            details.append("Pas de last_audit_sha enregistre (--update requis)")
        # Cote rust optionnel (#27098 organe 1) : DRIFT sur le cote Rust, meme
        # semantique que py/cs -- content_rust_sha (metadata-immune) quand
        # l'audit l'enregistre, sinon le git blob SHA. Un cote rust DECLARE
        # sans empreinte attestee est un no_baseline rust : declarer le
        # troisieme jumeau sans l'attester dans le meme geste laisserait le
        # triplet hors discipline d'audit (cf update_pair, qui enregistre les
        # deux empreintes quand la paire porte la cle).
        if ru:
            if use_content_ru:
                ru_drift = (cur_cru is not None
                            and cur_cru != audit.get("content_rust_sha"))
                if cur_cru is None:
                    # Meme regle que py/cs (ci-dessus) : une empreinte de
                    # contenu COURANTE indisponible n'est jamais un OK. Le
                    # carnet rust est suivi mais illisible a cette ref ; sans
                    # ce garde, le verdict disait OK la ou verify_recorded_sha
                    # dit deja MISMATCH. Le geste n'est pas --update mais de
                    # rendre le carnet lisible (restaurer, re-executer).
                    no_baseline = True
                    details.append(
                        f"Empreinte de contenu Rust indisponible : {ru} "
                        "(suivi mais illisible a cette ref)")
            else:
                ru_drift = (rec_ru is not None and cur_ru != rec_ru)
            if ru_drift:
                drift_sides.add("rust")
                if use_content_ru:
                    details.append(
                        f"Rust a drift (content) : "
                        f"{str(audit.get('content_rust_sha'))[:8]} -> {cur_cru[:8]}")
                else:
                    details.append(f"Rust a drift : {rec_ru[:8]} -> {cur_ru[:8]}")
            if rec_ru is None and audit.get("content_rust_sha") is None:
                details.append("Pas de rust_sha enregistre (--update requis)")
                no_baseline = True
        if py_drift:
            drift_sides.add("python")
        if cs_drift:
            drift_sides.add("csharp")
        if ru_drift:
            drift_sides.add("rust")
        if status == "OK" and (py_drift or cs_drift or ru_drift or no_baseline):
            status = "DRIFT"

    return {
        "name": name,
        "family": pair.get("family", "?"),
        "python": py,
        "csharp": cs,
        "rust": ru,
        "parity_level": pair.get("parity_level", "?"),
        "bridge_verdict": pair.get("bridge_verdict"),
        "status": status,
        "drift_sides": sorted(drift_sides),
        # #23020 : la paire n'a AUCUNE reference (audit absent ou sans sha
        # enregistre). Differencie du drift : un ensemble de cotes vide n'est
        # PAS la preuve qu'aucun jumeau n'a bouge -- c'est l'absence de
        # reference, que la PR peut elle-meme introduire (voir le garde
        # `no_baseline` de `_classify_per_pair`).
        "no_baseline": no_baseline,
        "current_python_sha": cur_py,
        "current_csharp_sha": cur_cs,
        "current_rust_sha": cur_ru,
        "current_content_python_sha": cur_cpy,
        "current_content_csharp_sha": cur_ccs,
        "current_content_rust_sha": cur_cru,
        "recorded_python_sha": rec_py,
        "recorded_csharp_sha": rec_cs,
        "recorded_rust_sha": rec_ru,
        "last_audit_date": audit.get("date"),
        "last_audit_by": audit.get("by"),
        "details": details,
    }
