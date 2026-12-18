#!/usr/bin/env python3
"""
check_cost_metadata.py — Vérificateur cohérence matrice de coût `cost:`.

Issue #8056 (P1) — matrice coût/ressource par notebook.

Forme CANONIQUE (design-gate c.866) : `nb.metadata['cost']` (JSON, invisible au
rendu markdown). La cellule markdown `---YAML---` est LÉGACY, RETIREE du mandat
(markdown-it promeut le bloc `---` en setext-H2 supersize = guard #8352 ERROR).
Ce vérificateur lit `metadata['cost']` D'ABORD, retombe sur le scan cellule
`---...---` en backward-compat pendant la migration de masse (ordre non-bloquant).

But : extraire pour un notebook :
  - La matrice `cost:` — depuis `nb.metadata['cost']` (canonical) ou, à défaut,
    le bloc YAML `---...---` d'une cellule markdown (legacy fallback)
  - Les usages réels : appels API, .cuda(), HF_TOKEN, QuantBook, etc.
  - Signaler les :
      (1) gpu_required: false mais cellule code lance torch.cuda / tensorflow GPU
      (2) api_usd_est: 0.0 mais cellule appelle openai.ChatCompletion / anthropic / mistral
      (3) external_account: none mais cellule demande HF_TOKEN / OPENAI_API_KEY
      (4) free_alternative pointe vers un notebook inexistant
      (5) Notebook QC sans qc_cloud validator
      (6) Notebook GPU sans sk_visual validator
      (7) QuantBook détecté sans estimation qcc_tokens_est (#8376)
      (8) api_cost_breakdown dont la somme != api_usd_est (design-gate #8056)
      (9) validator affirmant une exécution alors que des cellules code
          non vides portent execution_count: null

Litmus anti-LIGHT : ce script EXTRACT, il ne DÉCIDE pas. Le verdict final
= revue humaine/agent compétent. Cf docs/notebook-metadata/cost-matrix.md.

Mode flotte (c.58)
------------------
Jusqu'ici le vérificateur ne prenait QU'UN notebook positionnel : les neuf
litmus étaient donc appliqués un notebook à la fois, à la main, par quiconque y
pensait. Personne n'avait jamais agrégé le résultat sur la flotte — de sorte
que le compte réel de findings (86 au moment de l'écriture, sur 6 patterns)
n'était connu de personne, et qu'un litmus vert (le 9, #8790) ne pouvait pas
être distingué d'un litmus jamais exécuté. `--all` / `--family` ferment cet
écart : même prédicat, marcheur canonique `notebook_walk` (#8650), sortie
agrégée par pattern ET recensement par validator.

Ce que ce mode ne fait PAS, délibérément :
  - pas de `--check` / exit non nul sur findings, et aucun câblage CI. Les 86
    findings sont PRÉ-EXISTANTS : un gate posé dessus serait rouge à l'arrivée,
    donc ignoré dès le premier jour (décision « ne se câble pas sur rouge
    pré-existant », cf organe Slides #8817). L'ordre est : agréger, résorber,
    PUIS gater — pas l'inverse.
  - pas de correction automatique : ce script EXTRACT (litmus anti-LIGHT
    ci-dessus). Résorber un pattern est un grain de substance séparé.

Usage :
  python scripts/audit/check_cost_metadata.py <notebook>.ipynb [--out <fichier.yml>]
  python scripts/audit/check_cost_metadata.py --all                # toute la flotte
  python scripts/audit/check_cost_metadata.py --family QuantConnect # une famille
  python scripts/audit/check_cost_metadata.py --all --json         # sortie machine

Exit codes :
  0 — audit produit (findings ou non : la sortie est advisory)
  1 — erreur (notebook introuvable, famille inexistante, lecture impossible)

Couche d'analyse pure (#26364, tranche T7)
------------------------------------------
Les patterns, les detecteurs, les neuf litmus, le parseur de frontmatter
LÉGACY, l'agrégation de flotte et le rapport humain vivent dans le module
PUR scripts/audit/cost_metadata_analyse.py ; cet organe les réimporte et
réexpose leurs noms. L'organe MESURE (lecture nbformat, existence des
free_alternative, parcours de la flotte) et rend les codes de sortie ; le
module DÉCIDE.
"""


import argparse
import json
import sys
from pathlib import Path

import nbformat

# La couche d'ANALYSE (patterns, détecteurs, litmus 1-9, agrégation, rapport)
# vit dans le module PUR cost_metadata_analyse.py. L'organe l'importe et
# réexpose ses noms : le comportement observable est inchangé.
_AUDIT_DIR = str(Path(__file__).resolve().parent)
if _AUDIT_DIR not in sys.path:
    sys.path.insert(0, _AUDIT_DIR)
from cost_metadata_analyse import (  # noqa: E402,F401
    API_PATTERNS,
    GPU_PATTERNS,
    _TRIPLE_QUOTED_RE,
    TOKEN_PATTERNS,
    aggregate_observations,
    analyse_notebook,
    detect_api_usage,
    detect_gpu_usage,
    detect_quantbook_usage,
    detect_token_usage,
    format_fleet_report,
    parse_cost_frontmatter,
    strip_commented_lines,
)


def check_notebook(notebook_path: Path, repo_root: Path) -> dict:
    """Audit complet d'un notebook.

    L'organe MESURE : il ouvre et lit le fichier par nbformat, et répond à la
    seule question de filesystem (existence d'un `free_alternative` sous la
    racine du dépôt, en double base). Le module PUR `analyse_notebook` rend le
    verdict et les findings — comportement observable inchangé.
    """
    with notebook_path.open('r', encoding='utf-8') as f:
        nb = nbformat.read(f, as_version=4)
    return analyse_notebook(
        nb,
        str(notebook_path),
        alternative_exists=lambda *parts: repo_root.joinpath(*parts).exists(),
    )


# === Mode flotte (c.58) ===

NOTEBOOKS_DIRNAME = 'MyIA.AI.Notebooks'


def _iter_fleet(repo_root: Path, family=None):
    """Énumère les notebooks pédagogiques via le marcheur canonique (#8650).

    Import différé : le mode notebook-unique n'a aucune raison de dépendre de
    `scripts/notebook_tools/`, et les tests chargent ce module par
    `spec_from_file_location` (un import de package cassé au niveau module
    ferait tomber toute la suite, pas seulement le mode flotte).
    """
    walk_dir = Path(__file__).resolve().parent.parent / 'notebook_tools'
    if str(walk_dir) not in sys.path:
        sys.path.insert(0, str(walk_dir))
    from notebook_walk import iter_notebooks  # noqa: PLC0415 (import différé, cf docstring)

    yield from iter_notebooks(repo_root / NOTEBOOKS_DIRNAME, family=family)


def aggregate_fleet(notebook_paths, repo_root: Path) -> dict:
    """Applique `check_notebook` à chaque chemin et agrège le résultat.

    Retourne : scanned, errors, `validators` (recensement — combien de notebooks
    déclarent chaque validator), `patterns` (combien de findings par pattern),
    et `notebooks` (le détail, notebooks sans finding exclus).

    Un notebook illisible est compté dans `errors` et n'interrompt pas la
    marche : un audit de flotte qui s'arrête au premier .ipynb corrompu ne
    mesure rien (cf `ESGF-2026/.../research.ipynb`, gitignored et non
    parsable). L'erreur reste VISIBLE dans le rapport — elle n'est pas avalée.

    L'organe MESURE (résolution du chemin relatif, lecture du notebook, capture
    de l'exception) puis confie l'agrégation des comptes au module PUR
    `aggregate_observations`.
    """
    observations = []
    for nb_path in notebook_paths:
        try:
            rel = nb_path.resolve().relative_to(repo_root.resolve()).as_posix()
        except (ValueError, OSError):
            rel = str(nb_path).replace('\\', '/')
        try:
            result = check_notebook(nb_path, repo_root)
        except Exception as exc:  # noqa: BLE001 — un notebook cassé ne stoppe pas l'audit
            observations.append((rel, None, exc))
            continue
        observations.append((rel, result, None))
    return aggregate_observations(observations)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('notebook', type=Path, nargs='?',
                        help='Chemin du .ipynb à auditer (défaut si ni --all ni --family)')
    parser.add_argument('--all', action='store_true',
                        help='Auditer toute la flotte pédagogique (MyIA.AI.Notebooks/)')
    parser.add_argument('--family',
                        help='Auditer une famille (ex: QuantConnect, Probas) — implique le mode flotte')
    parser.add_argument('--json', action='store_true',
                        help='Sortie JSON machine-readable (détail complet des findings)')
    parser.add_argument('--out', type=Path, help='Fichier de sortie (default: stdout)')
    parser.add_argument('--repo-root', type=Path, default=Path('.'),
                        help='Racine du repo (pour résoudre free_alternative)')
    args = parser.parse_args()

    fleet = args.all or bool(args.family)
    if fleet and args.notebook:
        print("ERROR: <notebook> et --all/--family sont exclusifs", file=sys.stderr)
        return 1
    if not fleet and not args.notebook:
        print("ERROR: fournir un notebook, ou --all / --family <nom>", file=sys.stderr)
        return 1

    if fleet:
        return _run_fleet(args)

    if not args.notebook.exists():
        print(f"ERROR: notebook {args.notebook} introuvable", file=sys.stderr)
        return 1

    try:
        result = check_notebook(args.notebook, args.repo_root)
    except Exception as e:
        print(f"ERROR: {e}", file=sys.stderr)
        return 1

    if args.json:
        return _emit(json.dumps(result, ensure_ascii=False, indent=2, default=str), args.out)

    # Sortie YAML
    lines = [
        f"notebook: {result['notebook']}",
        f"cost_meta_found: {result['cost_meta_found']}",
        f"cost_source: {result['cost_source']!r}",
        f"uses_gpu: {result['uses_gpu']}",
        f"api_used: {result['api_used']}",
        f"tokens_required: {result['tokens_required']}",
        f"uses_quantbook: {result['uses_quantbook']}",
        "cost_meta:",
    ]
    for k, v in (result['cost_meta'] or {}).items():
        lines.append(f"  {k}: {v!r}")
    lines.append("findings:")
    for f in result['findings']:
        lines.append(f"  - pattern: {f['pattern']}")
        lines.append(f"    severity: {f['severity']}")
        lines.append(f"    detail: {f['detail']!r}")

    return _emit('\n'.join(lines), args.out)


def _emit(output: str, out_path) -> int:
    if out_path:
        out_path.write_text(output, encoding='utf-8')
        print(f"Audit écrit: {out_path}")
    else:
        print(output)
    return 0


def _run_fleet(args) -> int:
    repo_root = args.repo_root
    if args.family:
        family_dir = repo_root / NOTEBOOKS_DIRNAME / args.family
        if not family_dir.is_dir():
            print(f"ERROR: famille introuvable: {family_dir}", file=sys.stderr)
            return 1

    agg = aggregate_fleet(_iter_fleet(repo_root, family=args.family), repo_root)
    if args.json:
        return _emit(json.dumps(agg, ensure_ascii=False, indent=2, default=str), args.out)
    return _emit(format_fleet_report(agg), args.out)


if __name__ == '__main__':
    sys.exit(main())
