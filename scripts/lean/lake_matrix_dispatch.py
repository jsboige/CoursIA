#!/usr/bin/env python3
"""Dispatch des lakes Lean vers la matrice CI (#13751, sous-item workflows).

Consomme le manifeste ``scripts/lean/ci_lakes.json`` et la liste des
fichiers changes d'un evenement push/pull_request, et rend l'ensemble
``include`` de la matrice a executer :

  - un fichier qui matche les ``paths`` d'un lake -> ce lake ;
  - un fichier de GATE_SELF_COVER (le workflow lui-meme, le reusable
    lean-build.yml, le composite, ce script, le manifeste) -> TOUS les
    lakes : un changement du gate doit lancer le gate (lecon #8712 --
    les workflows definissant la CI sont les seuls fichiers qu'elle ne
    verifiait jamais ; la forme matricielle herite de l'obligation) ;
  - une jambe suspendue au manifeste (cle ``ci-leg``, voir plus bas) ->
    JAMAIS dispatchee, dans les deux cas : le dispatcher la saute et
    l'ecrit au resume de la matrice, avec son tracker (``skipped``) ;
  - une cle ``lake-cache`` du manifeste qui ne vaut pas exactement la
    chaine ``"true"`` -> REFUS (sortie 2, avant toute matrice) : la
    politique de quota #27727 se lit sur une valeur exacte, jamais sur
    une approximation (voir plus bas).

Sortie : JSON ``{"any": bool, "include": [entrees de manifeste],
"skipped": [jambes sautees]}`` sur stdout, ou ecriture directe du fichier
outputs GitHub via ``--outputs-file`` (cles ``any``, ``lake-set`` et
``suspended-legs``) -- chaque jambe sautee y est aussi une annotation
``::warning::`` sur stdout, et ``--summary-file`` recoit le resume
Markdown. Pur et testable : aucun acces reseau, aucun appel gh, fnmatch
uniquement.
"""

from __future__ import annotations

import argparse
import fnmatch
import json
import re
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
DEFAULT_MANIFEST = REPO_ROOT / "scripts" / "lean" / "ci_lakes.json"

# Un changement du gate lance le gate pour TOUS les lakes du manifeste
# (self-cover, lecon #8712 : le dispatcher supprime `lean-<lake>.yml`
# de la liste -- c'est ce fichier qui le remplace).
GATE_SELF_COVER = [
    ".github/workflows/lean-ci-matrix.yml",
    ".github/workflows/lean-build.yml",
    ".github/actions/lean-build/action.yml",
    # Jambe B.3 matricielle (#17336) : le composite d'axiomes et le script
    # partage qu'il invoque sont des fichiers du gate -- un changement de la
    # regle d'axiomes doit relancer le gate (meme lecon #8712).
    ".github/actions/lean-axiom/action.yml",
    "scripts/lean/axiom_check_step.py",
    "scripts/lean/ci_lakes.json",
    "scripts/lean/lake_matrix_dispatch.py",
    # Le lecteur de fichiers modifies EST la detection : un changement
    # de la detection change la liste des lakes battus (#22065).
    "scripts/lean/lean_matrix_changed_files.py",
    "scripts/ci/check_lake_matrix_paths.py",
]


# --------------------------------------------------------------------------
# Suspension d'une jambe CI (#28095, tracker #29362)
# --------------------------------------------------------------------------
#
# Un lac dont la construction depend d'une dependance amont plus lourde
# que le plafond du runner peut suspendre SA JAMBE : la cle
# ``"ci-leg": "suspended-until-cached"`` sur son entree de manifeste
# declare que ce lac n'est pas dispatche.
#
# PERIMETRE (decision du coordinateur du 08/12 sur #29362, apres la mesure
# du 07/12) : une jambe suspendue n'est JAMAIS dispatchee -- ni par le
# deploiement self-cover du gate (workflow, composite, ce script,
# manifeste), ni par une PR qui touche le lac, son lakefile ou ses
# `.lean`. Sous le perimetre du 29/11, la PR qui introduisait le lac
# suspendu le touchait et gardait sa jambe : sans cache, cette jambe
# reconstruisait l'amont depuis les sources et etait coupee a
# `timeout-minutes`, sans verdict, et le bot la relancait (run 47949240317
# sur #29472) -- une boucle qui ne mesurait rien. La jambe suspendue
# n'est jamais remplacee par un `continue-on-error`.
#
# CE QUE CELA COUTE, ECRIT : tant que le cache du rev epingle n'existe
# pas, ce lac n'est compile nulle part dans la matrice ; le trou porte
# le nom et l'echeance de son tracker. C'est pourquoi le dispatcher ne
# saute JAMAIS en silence : chaque jambe sautee est rendue dans
# ``skipped`` avec son tracker, ecrite au resume du job (annotation
# `::warning::` + resume d'etape) -- un build qui n'a pas eu lieu ne se
# lit pas comme un fait (lecon #21999).
#
# Le lac reste DECLARE au manifeste : `undeclared_lakes()` continue de le
# voir, et une PR qui touche sa racine n'est jamais signalee comme "lake
# non declare" -- ce serait un rouge de fausse cause.
#
# LA SUSPENSION NOMME SON TRACKER (fail-CLOSED) : la cle
# ``"ci-leg-tracker": "#29465"`` dit quelle issue porte la levee. Une
# suspension sans tracker est une jambe que plus personne ne reveillera :
# le dispatcher la REFUSE (sortie 2, avant toute matrice) plutot que de
# sauter un lac en silence -- ni jambe relancee a 300 min, ni trou muet.

SUSPENDED_LEG_KEY = "ci-leg"
SUSPENDED_LEG_VALUE = "suspended-until-cached"
SUSPENDED_LEG_TRACKER_KEY = "ci-leg-tracker"


def leg_suspended(entry: dict) -> bool:
    """La jambe CI de ce lac est-elle declaree suspendue au manifeste ?"""
    return str(entry.get(SUSPENDED_LEG_KEY) or "") == SUSPENDED_LEG_VALUE


def leg_tracker(entry: dict) -> str:
    """L'issue qui porte la levee de la suspension (vide si absente)."""
    return str(entry.get(SUSPENDED_LEG_TRACKER_KEY) or "").strip()


def untracked_suspensions(manifest: dict) -> list[str]:
    """Lacs dont la suspension ne nomme pas un tracker ``#<numero>``."""
    return [str(e.get("lake") or "?")
            for e in manifest.get("lakes") or []
            if leg_suspended(e)
            and not re.fullmatch(r"#\d+", leg_tracker(e))]


# --------------------------------------------------------------------------
# Politique de quota du cache Actions (#27727)
# --------------------------------------------------------------------------
#
# Le quota Actions (10 Go) est plus petit que l'ensemble de travail des
# lacs : a l'echelle du quota, la purge LRU de GitHub evicte des archives
# encore utilisees, et chaque eviction se paie en `Cache not found` puis
# en reconstruction a froid (mesure fondatrice sur l'issue #27727).
#
# La cle ``"lake-cache": "true"`` declare donc, lac par lac, quels lacs
# demandent leur archive ``.lake`` au cache Actions. Sans la cle, le lac
# ne la demande ni ne l'ecrit : la restauration est sautee dans le
# composite ``lean-build`` et la sauvegarde dans le job appelant. La cle
# passe telle quelle dans la matrice -- l'entree du manifeste est rendue
# entiere -- sous ``matrix.lake-cache``.
#
# LA VALEUR EST EXACTE (fail-CLOSED) : le composite ne restaure que sur
# la chaine ``"true"``. Une valeur approximative (``"True"``, un booleen,
# ``"yes"``, ``"false"``) serait un lac declare en cache puis jamais
# servi, sans qu'aucun rouge ne le signale. Le dispatcher la REFUSE
# (sortie 2, avant toute matrice) plutot que de lancer un run qui ne
# mesure pas ce qu'il pretend mesurer.

LAKE_CACHE_KEY = "lake-cache"
LAKE_CACHE_VALUE = "true"


def lake_cached(entry: dict) -> bool:
    """Ce lac demande-t-il son archive ``.lake`` au cache Actions ?"""
    return entry.get(LAKE_CACHE_KEY) == LAKE_CACHE_VALUE


def invalid_cache_flags(manifest: dict) -> list[str]:
    """Lacs dont la cle ``lake-cache`` ne vaut pas exactement ``"true"``."""
    return [str(e.get("lake") or "?")
            for e in manifest.get("lakes") or []
            if LAKE_CACHE_KEY in e and not lake_cached(e)]


def lake_touched(entry: dict, changed: list[str]) -> bool:
    """Le diff touche-t-il ce lac ? (un de ses ``paths`` matche un fichier)"""
    for pattern in entry.get("paths") or []:
        if any(fnmatch.fnmatch(f, pattern) for f in changed):
            return True
    return False


def _refuse_invalid_manifest(manifest: dict) -> None:
    """Gardes fail-CLOSED du manifeste : REFUS avant toute matrice."""
    untracked = untracked_suspensions(manifest)
    if untracked:
        raise ValueError(
            "suspension de jambe sans tracker valide "
            f"({SUSPENDED_LEG_TRACKER_KEY} attendu, forme #<numero>) : "
            + ", ".join(untracked))
    bad_cache_flags = invalid_cache_flags(manifest)
    if bad_cache_flags:
        raise ValueError(
            f"cle {LAKE_CACHE_KEY} invalide "
            f"(valeur attendue : la chaine \"{LAKE_CACHE_VALUE}\") : "
            + ", ".join(bad_cache_flags))


def designated_lakes(changed: list[str], manifest: dict) -> list[dict]:
    """Entrees que les regles de selection designent, SUSPENSION COMPRISE.

    Self-cover -> tous les lakes du manifeste ; sinon -> ceux dont un
    ``paths`` matche le diff. La matrice en est tiree par retrait des
    jambes suspendues (``changed_lakes``) ; les jambes sautees sont
    exactement les entrees suspendues de cet ensemble (``skipped_legs``).
    """
    lakes = manifest["lakes"]
    if any(f in GATE_SELF_COVER for f in changed):
        # Self-cover : TOUS les lakes du manifeste.
        return list(lakes)
    selected: dict[str, dict] = {}
    for entry in lakes:
        if lake_touched(entry, changed):
            selected[entry["lake"]] = entry
    # Ordre stable = ordre du manifeste (determinisme des check-runs).
    return [e for e in lakes if e["lake"] in selected]


def changed_lakes(changed: list[str], manifest: dict) -> list[dict]:
    """Les jambes que la matrice execute : les lacs designes MOINS les
    jambes suspendues -- dans les deux regimes de selection."""
    _refuse_invalid_manifest(manifest)
    return [e for e in designated_lakes(changed, manifest)
            if not leg_suspended(e)]


def skipped_legs(changed: list[str], manifest: dict) -> list[dict]:
    """Jambes suspendues que le dispatcher saute pour cet evenement.

    Rendues dans l'ordre du manifeste, chacune avec son tracker et le
    fait que le diff la designe par ses ``paths`` (``touched`` : faux
    quand seul le self-cover la designait).
    """
    _refuse_invalid_manifest(manifest)
    return [skipped_leg(e, lake_touched(e, changed))
            for e in designated_lakes(changed, manifest)
            if leg_suspended(e)]


def skipped_leg(entry: dict, touched: bool) -> dict:
    """Ligne de resume d'une jambe sautee."""
    return {
        "lake": str(entry.get("lake") or "?"),
        "project-path": entry.get("project-path"),
        "display-name": entry.get("display-name"),
        SUSPENDED_LEG_KEY: SUSPENDED_LEG_VALUE,
        SUSPENDED_LEG_TRACKER_KEY: leg_tracker(entry),
        "touched": bool(touched),
    }


def skipped_annotation(leg: dict) -> str:
    """Annotation de workflow d'une jambe sautee (une ligne, ASCII)."""
    return (
        "::warning::jambe CI sautee : "
        f"({leg.get('display-name') or leg['lake']}) -- "
        f"{SUSPENDED_LEG_KEY}: {leg[SUSPENDED_LEG_KEY]}, tracker "
        f"{leg[SUSPENDED_LEG_TRACKER_KEY]} ; ce lac n'est compile nulle "
        "part dans ce run")


def skipped_summary_markdown(skipped: list[dict]) -> str:
    """Resume Markdown des jambes sautees (``GITHUB_STEP_SUMMARY``)."""
    lignes = [
        "## Lean CI -- jambes sautees",
        "",
        "Une jambe sautee n'est pas un build reussi : ces lacs ne sont "
        "compiles nulle part dans ce run. La suspension se leve par son "
        "tracker.",
        "",
        "| Lac | Jambe | Tracker | Touche par le diff |",
        "| --- | --- | --- | --- |",
    ]
    for leg in skipped:
        lignes.append(
            "| `{lake}` | `{valeur}` | {tracker} | {touche} |".format(
                lake=leg.get("display-name") or leg["lake"],
                valeur=leg[SUSPENDED_LEG_KEY],
                tracker=leg[SUSPENDED_LEG_TRACKER_KEY],
                touche="oui" if leg["touched"] else "non"))
    return "\n".join(lignes) + "\n"


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--manifest", type=Path, default=DEFAULT_MANIFEST)
    ap.add_argument("--changed-file", type=Path, default=None,
                    help="fichier contenant un chemin change par ligne "
                         "(defaut : stdin)")
    ap.add_argument("--outputs-file", type=Path, default=None,
                    help="ecrire les outputs GitHub (any, lake-set, "
                         "suspended-legs) dans ce fichier au lieu du JSON "
                         "stdout")
    ap.add_argument("--summary-file", type=Path, default=None,
                    help="ajouter a ce fichier (GITHUB_STEP_SUMMARY) le "
                         "resume Markdown des jambes sautees ; rien n'est "
                         "ecrit quand aucune ne l'est")
    args = ap.parse_args(argv)

    manifest = json.loads(args.manifest.read_text(encoding="utf-8"))
    if args.changed_file is not None:
        changed = [l.strip() for l in
                   args.changed_file.read_text(encoding="utf-8").splitlines()
                   if l.strip()]
    else:
        changed = [l.strip() for l in sys.stdin if l.strip()]

    try:
        include = changed_lakes(changed, manifest)
        skipped = skipped_legs(changed, manifest)
    except ValueError as exc:
        print(f"lake-matrix REFUSE : {exc}", file=sys.stderr)
        return 2
    result = {"any": bool(include), "include": include, "skipped": skipped}

    if args.outputs_file is not None:
        lines = [
            f"any={'true' if result['any'] else 'false'}",
            "lake-set=" + json.dumps({"include": include}, separators=(",", ":")),
            "suspended-legs=" + json.dumps(skipped, separators=(",", ":")),
        ]
        args.outputs_file.write_text("\n".join(lines) + "\n", encoding="utf-8")
        for leg in skipped:
            print(skipped_annotation(leg))
    else:
        json.dump(result, sys.stdout, indent=1, ensure_ascii=False)
        sys.stdout.write("\n")
    if skipped and args.summary_file is not None:
        with args.summary_file.open("a", encoding="utf-8") as fh:
            fh.write(skipped_summary_markdown(skipped))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
