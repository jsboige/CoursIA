"""check_series_finish.py -- verifie qu'une serie respecte les criteres de finition.

Criteres (cf docs/reference/finition-de-serie.md, valide mainteneur 2026-10-05) :

1. **Objectifs de serie** : le README de la serie a une section `## Objectifs d'apprentissage`
   (ou `## Competences`, en titre strict -- pas une phrase en prose).
2. **Blocs de fin de carnet** : chaque carnet du chemin principal a 3 blocs markdown
   en TITRE de niveau 2 ou 3 (H2/H3) :
   - `## A retenir`
   - `## Verifiez votre comprehension`
   - `## Pour aller plus loin`
3. **Capstone** : signale dans le README si pas applicable (phrase "Pas de capstone").

Le chemin principal est defini recursivement (cf finition-de-serie.md :
"l'ensemble de ses carnets, sous-dossiers compris"). En sont exclus
`_archive`, `_output`, `.ipynb_checkpoints`, et tout suffixe de fichier
`*_output.ipynb` (cf issue #19478 -- sinon un fichier isole `X_output.ipynb`
hors dossier `_output` est comptabilise comme carnet de la serie).

Usage :
    python scripts/notebook_tools/check_series_finish.py --series ML
    python scripts/notebook_tools/check_series_finish.py --series ML --json
    python scripts/notebook_tools/check_series_finish.py --series ML --report

Codes de sortie :
    0 : serie finie (tous criteres remplis)
    1 : serie non finie (au moins 1 carnet manque un bloc, ou README sans Objectifs)
    2 : erreur (serie inconnue, JSON mal forme, etc.)
"""
import argparse
import collections
import glob
import json
import os
import re
import sys
from pathlib import Path


SERIES_ROOT = "MyIA.AI.Notebooks"
ARCHIVE_FRAGMENT = "_archive"
OUTPUT_FRAGMENT = "_output"
CHECKPOINT_FRAGMENT = ".ipynb_checkpoints"

# Patterns des 3 blocs (regex tolerant aux accents et a la casse)
# IMPORTANT : `#{2,3}` strict -- un H1 (`#`) ne compte pas (le doc dit H2)
# Chaque bloc a DEUX jeux de patterns :
#   - canonique : titres du tableau de la doc (sortie "canonique")
#   - variante  : titres voisins reconnus (sortie "variante"), ex. "Points cles a retenir"
# La distinction permet de repartir le travail (renommer vs ecrire, cf #19297 revue).
CANONICAL_BLOCK_PATTERNS = {
    "a_retenir": re.compile(r"^#{2,3}\s*(à retenir|a retenir|key takeaways?)\s*$", re.IGNORECASE),
    "verifiez": re.compile(
        r"^#{2,3}\s*(vérifiez votre compréhension|verifiez votre comprehension|"
        r"check your understanding|questions? de comprehension|auto-?évaluation|auto-?evaluation)\s*$",
        re.IGNORECASE,
    ),
    "aller_plus_loin": re.compile(
        r"^#{2,3}\s*(pour aller plus loin|going further|further reading)\s*$", re.IGNORECASE
    ),
}
VARIANT_BLOCK_PATTERNS = {
    # Titres voisins les plus frequents du depot (cf #19297 doc, comptage 14%/1%/18%).
    # On accepte titre strict (sans numérotation) pour eviter les faux positifs.
    "a_retenir": re.compile(
        r"^#{2,3}\s*(points? cl[ée]s?( à retenir)?|ce qu(?:[il']|['’]il)? faut retenir|"
        r"r[ée]sum[ée]|takeaways?|summary|conclusion|"
        r"l[ée]sons? à retenir|key points?)\s*$",
        re.IGNORECASE,
    ),
    "verifiez": re.compile(
        r"^#{2,3}\s*(questions?|exercices?|"
        r"auto-?test|self-?test|quiz|"
        r"questions? de comp[ré]hension|"
        r"v[ée]rifiez vous|vous|check yourself)\s*$",
        re.IGNORECASE,
    ),
    "aller_plus_loin": re.compile(
        r"^#{2,3}\s*(aller plus loin|"
        r"pour approfondir|"
        r"lectures? compl[ée]mentaires?|"
        r"further reading|"
        r"see also|"
        r"r[ée]f[ée]rences?|"
        r"bibliograph(y|ie))\s*$",
        re.IGNORECASE,
    ),
}

# README : titre strict `## Objectifs` ou `## Competences` (H2 ou H3 uniquement)
README_OBJECTIFS = re.compile(r"^#{2,3}\s*(objectifs?( d['’]apprentissage)?|compétences|competences|learning objectives)\s*$", re.IGNORECASE)
# Capstone "pas applicable" : `\b` autour de `n/a` pour eviter de matcher "analyse"
# (leçon revue coord 05/10 — `n/?a` sans word boundary attrapait `na` dans chaque README).
README_CAPSTONE_NONE = re.compile(
    r"(pas de capstone|aucun capstone|no capstone|pas de projet de synthèse|"
    r"no capstone project|does not apply|non applicable|\bn\s*/?\s*a\b)",
    re.IGNORECASE,
)


def list_series_notebooks(series: str) -> list[str]:
    """Liste les .ipynb du chemin principal d'une série.

    Doc finition-de-serie.md : "Le chemin principal d'une série est l'ensemble
    de ses carnets, sous-dossiers compris. En sont exclus `_archive`,
    `_output`, ainsi que les dossiers que le README de la série écarte nommément.
    Il ne se définit pas par une profondeur de dossier."

    On applique donc : récursivité complète, exclusion des seuls fragments
    archive / output / checkpoints (par **segment** de chemin) **et** du
    suffixe de fichier `*_output.ipynb` (cf issue #19478 -- sans cela,
    un fichier isole `X_output.ipynb` hors dossier `_output` est
    comptabilise comme carnet de la serie).
    """
    from pathlib import Path
    root = Path(SERIES_ROOT) / series
    if not root.is_dir():
        return []
    notebooks = []
    excluded_segments = (ARCHIVE_FRAGMENT, OUTPUT_FRAGMENT, CHECKPOINT_FRAGMENT)
    for p in root.rglob("*.ipynb"):
        rel = p.relative_to(root).as_posix()
        segments = rel.split("/")
        if any(frag in segments for frag in excluded_segments):
            continue
        # Exclusion par suffixe de fichier (cf #19478) : un `X_output.ipynb`
        # isole hors dossier `_output` n'est pas un carnet de la serie.
        # Le matching est strict (`_output.ipynb` en suffixe exact), pas un
        # sous-match (`_output` au milieu) -- `_output_archive.ipynb` est
        # deja capture par l'exclusion par segment.
        if p.name.endswith("_output.ipynb"):
            continue
        notebooks.append(str(p))
    return sorted(notebooks)


def check_notebook_blocks(path: str) -> dict:
    """Verifie la presence des 3 blocs H2/H3 dans un carnet (markdown cells uniquement).

    Retourne :
    - "canonique" : dict {bloc: bool} -- titres du tableau de la doc
    - "variante"  : dict {bloc: bool} -- titres voisins reconnus
    - "missing"    : liste des blocs absents (canonique False)
    - "renommer"   : liste des blocs presents comme variante mais pas canonique
    - "ecrire"     : alias de "missing" (un bloc absent = a ecrire)
    """
    try:
        with open(path, encoding="utf-8") as fh:
            nb = json.load(fh)
    except Exception as e:
        return {
            "path": path, "error": f"json_load: {e}",
            "canonique": {}, "variante": {}, "missing": ["__error__"],
            "renommer": [], "ecrire": ["__error__"],
        }
    canonique = {key: False for key in CANONICAL_BLOCK_PATTERNS}
    variante = {key: False for key in VARIANT_BLOCK_PATTERNS}
    for cell in nb.get("cells", []):
        if cell.get("cell_type") != "markdown":
            continue
        src = "".join(cell.get("source", []))
        for line in src.splitlines():
            stripped = line.strip()
            for key, pat in CANONICAL_BLOCK_PATTERNS.items():
                if pat.match(stripped):
                    canonique[key] = True
            for key, pat in VARIANT_BLOCK_PATTERNS.items():
                if pat.match(stripped):
                    variante[key] = True
    missing = [k for k, v in canonique.items() if not v]
    renommer = [k for k, v in variante.items() if v and not canonique[k]]
    return {
        "path": path,
        "canonique": canonique,
        "variante": variante,
        "missing": missing,
        "renommer": renommer,
        "ecrire": missing,
    }


def check_readme(series: str) -> dict:
    """Verifie la presence de `## Objectifs` ou `## Competences` dans le README de la serie."""
    from pathlib import Path
    readme = Path(SERIES_ROOT) / series / "README.md"
    if not readme.exists():
        return {"path": str(readme), "exists": False, "objectifs": False, "capstone_phrase": None}
    try:
        text = readme.read_text(encoding="utf-8")
    except Exception as e:
        return {"path": str(readme), "exists": True, "objectifs": False, "error": f"read: {e}"}
    objectifs = False
    capstone_phrase = None
    for line in text.splitlines():
        if README_OBJECTIFS.match(line.strip()):
            objectifs = True
        m = README_CAPSTONE_NONE.search(line)
        if m and capstone_phrase is None:
            capstone_phrase = m.group(0)
    return {"path": str(readme), "exists": True, "objectifs": objectifs, "capstone_phrase": capstone_phrase}


def normalize_series_path(series: str) -> str | None:
    """Normalise un nom de serie (ou de **sous-serie**) confine sous SERIES_ROOT.

    Rend la forme normalisee (separateurs `/`, segments joints par `/`), ou
    `None` si le nom sort de `SERIES_ROOT` ou n'est pas un nom de chemin.

    Une sous-serie `A/B` est un dossier REEL du depot -- le depot en compte
    (`MyIA.AI.Notebooks/CaseStudies/Diagnostic-Medical`, ...). L'organe les
    refusait tous, faute de pouvoir les nommer : la verification de finition
    etait donc structurellement impossible sur une sous-serie.

    Le confinement est la condition : un nom accepte ne peut designer qu'un
    dossier SOUS `SERIES_ROOT`. Sont donc refuses :

    - un chemin absolu (`/etc`, `C:/x`) ou portant une lettre de lecteur ;
    - un segment vide (`A//B`) ;
    - un segment `.` ou `..` (remontee d'arborescence) ;
    - un segment cache (`.git`, `.ipynb_checkpoints`).

    Le controle est refait sur le chemin **resolu** (voir `run_check`) : la
    normalisation retire les formes textuelles, pas les liens symboliques.
    """
    if not series or not isinstance(series, str):
        return None
    candidat = series.strip().replace("\\", "/")
    if candidat.startswith("/") or ":" in candidat:
        return None
    segments = candidat.split("/")
    if any(seg in ("", ".", "..") for seg in segments):
        return None
    if any(seg.startswith(".") for seg in segments):
        return None
    return "/".join(segments)


def _confine_sous_series_root(series: str) -> bool:
    """Verifie que le chemin resolu de la serie reste SOUS `SERIES_ROOT`.

    Defense en profondeur : la normalisation refuse deja `..` et les chemins
    absolus, mais un lien symbolique dans l'arbre pourrait faire pointer la
    cible hors de `SERIES_ROOT`. On le mesure sur le chemin resolu.
    """
    try:
        racine = Path(SERIES_ROOT).resolve()
        cible = (racine / series).resolve()
    except OSError:
        return False
    return racine == cible or racine in cible.parents


def run_check(series: str) -> dict:
    """Orchestre la verification d'une serie et retourne un dict verdict."""
    normalise = normalize_series_path(series)
    if normalise is None or not _confine_sous_series_root(normalise):
        return {"series": series, "error": "invalid_series_name", "finished": False, "rc": 2}
    series = normalise
    if not os.path.isdir(os.path.join(SERIES_ROOT, series)):
        return {"series": series, "error": "series_not_found", "finished": False, "rc": 2}
    notebooks = list_series_notebooks(series)
    carnet_results = [check_notebook_blocks(p) for p in notebooks]
    readme_result = check_readme(series)
    carnets_with_missing = [r for r in carnet_results if r.get("missing")]
    carnet_total = len(notebooks)
    carnet_finis = sum(1 for r in carnet_results if not r.get("missing"))
    finished = (
        readme_result.get("objectifs", False)
        and len(carnets_with_missing) == 0
        and carnet_total > 0
    )
    # Distribution canonique / variante (permet de repartir le travail)
    variant_total = sum(
        1 for r in carnet_results for k, v in r.get("variante", {}).items() if v and not r["canonique"][k]
    )
    return {
        "series": series,
        "rc": 0 if finished else 1,
        "finished": finished,
        "readme": readme_result,
        "carnet_total": carnet_total,
        "carnet_finis": carnet_finis,
        "carnets_manquants": [
            {"path": r["path"], "missing": r["missing"], "renommer": r.get("renommer", [])}
            for r in carnets_with_missing
        ],
        "renommer_total": variant_total,  # nb de blocs presents comme variante (a renommer)
        "ecrire_total": sum(len(r.get("missing", [])) for r in carnet_results),  # nb de blocs absents (a ecrire)
    }


def render_text(verdict: dict) -> str:
    """Rendu texte humain pour le mode --report."""
    if verdict.get("error"):
        return f"ERREUR: {verdict['error']} (serie={verdict.get('series')})"
    out = []
    out.append(f"Serie : {verdict['series']}")
    out.append(f"Verdict : {'FINIE' if verdict['finished'] else 'NON FINIE'} (rc={verdict['rc']})")
    out.append(f"README : {verdict['readme']['path']}")
    out.append(f"  - existe : {verdict['readme']['exists']}")
    out.append(f"  - section Objectifs : {verdict['readme']['objectifs']}")
    if verdict["readme"].get("capstone_phrase"):
        out.append(f"  - phrase capstone : {verdict['readme']['capstone_phrase']}")
    out.append(f"Carnets : {verdict['carnet_finis']}/{verdict['carnet_total']} ont les 3 blocs canoniques")
    out.append(f"Distribution travail restant :")
    out.append(f"  - a renommer (titre voisin) : {verdict.get('renommer_total', 0)}")
    out.append(f"  - a ecrire (canonique absent) : {verdict.get('ecrire_total', 0)}")
    if verdict["carnets_manquants"]:
        out.append("Carnets non finis (au moins 1 bloc canonique absent) :")
        for cm in verdict["carnets_manquants"][:20]:
            rel = cm["path"].replace(os.sep, "/")
            parts = [f"manque {cm['missing']}"]
            if cm.get("renommer"):
                parts.append(f"renommer {cm['renommer']}")
            out.append(f"  - {rel} : {' / '.join(parts)}")
        if len(verdict["carnets_manquants"]) > 20:
            out.append(f"  ... et {len(verdict['carnets_manquants']) - 20} autres")
    return "\n".join(out)


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("--series", required=True, help="Nom de la serie (sous-dossier de MyIA.AI.Notebooks/)")
    p.add_argument("--json", action="store_true", help="Sortie JSON")
    p.add_argument("--report", action="store_true", help="Sortie rapport texte")
    args = p.parse_args(argv)

    verdict = run_check(args.series)
    if args.json and not args.report:
        print(json.dumps(verdict, ensure_ascii=False, indent=2))
    else:
        print(render_text(verdict))
    return verdict["rc"]


if __name__ == "__main__":
    sys.exit(main())
