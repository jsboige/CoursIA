#!/usr/bin/env python3
"""Garde de fraicheur du census Pyodide (issue #27617).

Le rapport ``docs/reference/pyodide-eligibilite.md`` et son fichier de refus
``docs/reference/pyodide-refus.tsv`` portent l'en-tete « genere par ... ne pas
editer a la main », mais rien ne verifiait qu'ils etaient encore a jour : la
prochaine evolution de ``main`` les ferait deriver en silence -- exactement le
motif que #2651 combat pour le catalogue.

La regeneration est **hors reseau et deterministe** depuis #27583 : le lock
Pyodide et le cache des sondes PyPI sont commites, donc l'organe rejoue la
regeneration dans un repertoire temporaire et compare les sorties aux fichiers
commites. Un ecart -> exit 1.

L'organe ne modifie rien du depot : il ecrit dans un temporaire et compare.

Usage :

    python scripts/ci/check_pyodide_census_fresh.py
    python scripts/ci/check_pyodide_census_fresh.py --json
    python scripts/ci/check_pyodide_census_fresh.py --base origin/main
    python scripts/ci/check_pyodide_census_fresh.py --base origin/main --advisory

**Attribution (#28841).** Une derive n'est imputable a la PR que si la PR a
touche une entree du census -- un carnet, le generateur, le lock, le cache, ou
les deux fichiers du census eux-memes. Sans `--base`, l'organe garde son
verdict absolu (fail-closed). Avec `--base`, une derive que la PR n'a pas
causee passe en avertissement : elle appartient a `main`, et le geste de
regeneration est nomme au lieu d'etre exige de la PR. La mecanique et ses
bornes : `scripts/ci/freshness_attribution.py`.

**Mode `--advisory` (#28841 tranche 2).** Le census est la propriete du bot de
regeneration (`derived-pages-cron.yml`, PR de livraison
`chore/derived-pages-refresh-pending`) : les PR de feature ne le regenerent
plus. Dans ce mode l'organe **nomme** la derive -- annotation `::notice`, avec
le proprietaire nomme -- et sort **toujours 0** : il ne peut pas rougir la PR.
Le mode par defaut reste fail-closed : c'est lui que le cron interroge comme
post-condition, avant de pousser l'arbre regenere.
"""
from __future__ import annotations

import argparse
import difflib
import json
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from freshness_attribution import (  # noqa: E402
    attribuer,
    echapper,
    entrees_touchees,
    fichiers_propres,
    message,
    texte_utf8,
)

REPO_ROOT = Path(__file__).resolve().parents[2]

GENERATEUR = Path("scripts") / "notebook_tools" / "pyodide_eligibility.py"
STDLIB_CIBLE = GENERATEUR.with_name("pyodide_target_stdlib.py")
RAPPORT = Path("docs") / "reference" / "pyodide-eligibilite.md"
REFUS = Path("docs") / "reference" / "pyodide-refus.tsv"
LOCK = Path("docs") / "reference" / "pyodide-lock.json"
CACHE = Path("docs") / "reference" / "pyodide-wheel-cache.json"

# Entrees du census : ce dont le generateur derive son contenu, plus la page
# elle-meme (une page reecrite a la main est un geste de la PR, pas un retard
# de la base).
MOTIFS_ENTREE: tuple[str, ...] = (
    "*.ipynb",
    str(GENERATEUR).replace("\\", "/"),
    STDLIB_CIBLE.as_posix(),
    str(RAPPORT).replace("\\", "/"),
    str(REFUS).replace("\\", "/"),
    str(LOCK).replace("\\", "/"),
    str(CACHE).replace("\\", "/"),
)

GESTE = ("python scripts/notebook_tools/pyodide_eligibility.py --format md "
         "--out docs/reference/pyodide-eligibilite.md "
         "--refus-out docs/reference/pyodide-refus.tsv "
         "--pyodide-lock docs/reference/pyodide-lock.json "
         "--wheel-cache docs/reference/pyodide-wheel-cache.json")

# Les deux fichiers que le bot regenere : une PR qui les ecrit n'est pas la
# proprietaire du census.
MOTIFS_CENSUS: tuple[str, ...] = (
    str(RAPPORT).replace("\\", "/"),
    str(REFUS).replace("\\", "/"),
)

# Qui regenere le census, et sur quelle branche.
PROPRIETAIRE = ("le bot de regeneration (workflow `derived-pages-cron.yml`, PR de "
                "livraison `chore/derived-pages-refresh-pending`)")

NON_BLOQUANT = ("Ce job est advisory : il ne bloque pas la PR, et aucune "
                "regeneration n'est attendue sur cette branche.")


# `echapper` vit dans le module partage `freshness_attribution.py` : le
# detecteur Lean des pages derivees en a le meme besoin (#30822).
__all__ = ["echapper", "main", "notices", "verifier"]


def notices(verdict: dict, attribution: dict | None,
            fichiers: list[str] | None) -> list[tuple[str, str]]:
    """Ce que le detecteur advisory annonce -- jamais un rouge.

    Trois familles, de la plus specifique a la plus generale :

    * la PR **ecrit** les deux fichiers du census : elle n'est pas la
      proprietaire, et le bot les reecrit sur `main` ;
    * la PR touche des **entrees** (carnets, generateur, lock, cache) : le
      census derive de ce qu'elle a change ;
    * la derive est **heritee** de `main`, ou **non attribuable** : meme
      proprietaire, meme geste, sans pretendre a une attribution.

    Une liste vide signifie : rien a signaler.
    """
    if verdict.get("ok"):
        return []

    rc = verdict.get("regeneration_rc")
    if rc is None:
        return [(
            "Census Pyodide -- regeneration impossible",
            "Les artefacts du census sont absents du clone, ou la regeneration "
            "hors reseau n'a pas pu etre jouee : la derive n'est pas mesurable "
            "sur ce runner. %s La post-condition du cron (qui interroge le meme "
            "organe en mode fail-closed avant de pousser) reste, elle, "
            "bloquante." % NON_BLOQUANT,
        )]
    if rc != 0:
        return [(
            "Census Pyodide -- regeneration impossible",
            "Le generateur a rendu %s : la derive n'est pas mesurable sur ce "
            "runner. %s La post-condition du cron reste bloquante." % (rc, NON_BLOQUANT),
        )]

    ecrits = entrees_touchees(fichiers or [], MOTIFS_CENSUS)
    if ecrits:
        return [(
            "Census Pyodide -- ecrit par cette PR",
            "Cette PR ecrit %s. Ces deux fichiers sont la propriete de %s : depuis "
            "#28841 tranche 2, le census n'est plus regenere par les PR de feature. "
            "Retirez ces fichiers de la branche. %s"
            % (", ".join(ecrits), PROPRIETAIRE, NON_BLOQUANT),
        )]

    if attribution is None:
        return [(
            "Census Pyodide -- derive nommee",
            "La regeneration hors reseau ne reproduit pas les fichiers commites, et "
            "aucune base n'est donnee pour attribuer la derive. Le census est la "
            "propriete de %s : c'est lui qui le regenere sur `main`. %s"
            % (PROPRIETAIRE, NON_BLOQUANT),
        )]

    verdict_texte = attribution.get("verdict")
    if verdict_texte == "causee":
        corps = ("Le census derive des entrees que cette PR touche (%s). Le census "
                 "est la propriete de %s : c'est lui qui le regenere sur `main`. %s"
                 % (", ".join(attribution.get("fichiers_entree", [])[:10]),
                    PROPRIETAIRE, NON_BLOQUANT))
    elif verdict_texte == "heritee":
        corps = ("Le census derive herite de `main` : cette PR n'ecrit aucune entree "
                 "du census. Le census est la propriete de %s : c'est lui qui le "
                 "regenere sur `main`. %s" % (PROPRIETAIRE, NON_BLOQUANT))
    elif verdict_texte == "non_attribuable":
        corps = ("La derive du census n'a pas pu etre attribuee : la base n'a pas pu "
                 "etre lue dans ce clone. Le census est la propriete de %s : c'est lui "
                 "qui le regenere sur `main`. %s" % (PROPRIETAIRE, NON_BLOQUANT))
    else:
        return []
    return [("Census Pyodide -- derive nommee", corps)]



def regenerer(repo: Path, cible: Path) -> tuple[int, str]:
    """Rejoue la generation hors reseau dans ``cible`` (un temporaire).

    Les artefacts de reference (lock, cache des sondes) sont passes
    explicitement : la regeneration ne doit toucher ni au reseau ni au lock
    d'un depot.
    """
    cmd = [
        sys.executable,
        str(repo / GENERATEUR),
        "--format", "md",
        "--out", str(cible / RAPPORT.name),
        "--refus-out", str(cible / REFUS.name),
        "--pyodide-lock", str(repo / LOCK),
        "--wheel-cache", str(repo / CACHE),
    ]
    resultat = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8",
                               errors="replace", cwd=str(repo))
    return resultat.returncode, (resultat.stderr or "")[-2000:]


def comparer(commite: Path, regenere: Path) -> list[str]:
    """Lignes de diff entre le fichier commite et le fichier regenere."""
    if not regenere.exists():
        return [f"{regenere.name} : le generateur n'a rien produit"]
    a = commite.read_text(encoding="utf-8", errors="replace").splitlines()
    b = regenere.read_text(encoding="utf-8", errors="replace").splitlines()
    return list(difflib.unified_diff(a, b, fromfile=f"commite/{commite.name}",
                                     tofile=f"regenere/{regenere.name}", lineterm=""))


def verifier(repo: Path) -> dict:
    """Verdict : les artefacts commites sont-ils ceux que la regeneration produit ?"""
    manquants = [str(p) for p in (LOCK, CACHE, RAPPORT, REFUS)
                 if not (repo / p).exists()]
    if manquants:
        return {"ok": False, "ecarts": [f"fichier manquant : {p}" for p in manquants],
                "regeneration_rc": None, "sortie": ""}
    with tempfile.TemporaryDirectory(prefix="pyodide-census-") as tmp:
        cible = Path(tmp)
        rc, sortie = regenerer(repo, cible)
        ecarts: list[str] = []
        if rc != 0:
            ecarts.append(f"le generateur a rendu {rc}")
        for fichier in (RAPPORT, REFUS):
            ecarts.extend(comparer(repo / fichier, cible / fichier.name))
        return {"ok": not ecarts, "ecarts": ecarts, "regeneration_rc": rc, "sortie": sortie}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", default=str(REPO_ROOT),
                        help="racine du depot (defaut : auto)")
    parser.add_argument("--base", default=None,
                        help="reference de base : active l'attribution (#28841). "
                             "Absente -> verdict absolu, comme avant.")
    parser.add_argument("--advisory", action="store_true",
                        help="mode detecteur : nomme la derive (annotation "
                             "`::notice`) et sort toujours 0. Le job appelant "
                             "porte `advisory` dans son nom, donc pr_gate.py le "
                             "classe hors du lot bloquant (regle 6).")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    repo = Path(args.repo).resolve()
    verdict = verifier(repo)

    attribution = None
    fichiers = None
    if args.base is not None:
        fichiers = fichiers_propres(repo, args.base)
        attribution = attribuer(not verdict["ok"], fichiers, MOTIFS_ENTREE)
        verdict["attribution"] = attribution
        verdict["base"] = args.base

    if args.json:
        print(texte_utf8(json.dumps(verdict, indent=1, ensure_ascii=False)))

    if args.advisory:
        # Mode detecteur (#28841 tranche 2) : la derive est NOMMEE, jamais
        # bloquee. Le proprietaire du census (le bot) est nomme dans
        # l'annotation, et le geste (regenerer sur `main`) lui est renvoye.
        for titre, corps in notices(verdict, attribution, fichiers):
            print("::notice title=%s::%s" % (echapper(titre), echapper(corps)))
        if verdict["ok"]:
            print("census Pyodide : a jour (regeneration hors reseau identique aux "
                  "fichiers commites)")
        return 0

    if not args.json:
        if verdict["ok"]:
            print("census Pyodide : a jour (regeneration hors reseau identique aux "
                  "fichiers commites)")
        else:
            print("census Pyodide : PERIME — la regeneration ne reproduit pas les "
                  "fichiers commites", file=sys.stderr)
            for ligne in verdict["ecarts"][:60]:
                print(ligne, file=sys.stderr)
            if len(verdict["ecarts"]) > 60:
                print(f"... ({len(verdict['ecarts']) - 60} lignes de plus)", file=sys.stderr)
            if verdict["sortie"]:
                print(verdict["sortie"], file=sys.stderr)
            if attribution is not None:
                print(message(attribution["verdict"], GESTE), file=sys.stderr)
                if attribution["fichiers_entree"]:
                    print("   entrees touchees : %s"
                          % ", ".join(attribution["fichiers_entree"][:10]),
                          file=sys.stderr)
    if attribution is not None:
        return 0 if not attribution["bloquant"] else 1
    return 0 if verdict["ok"] else 1



if __name__ == "__main__":
    raise SystemExit(main())
