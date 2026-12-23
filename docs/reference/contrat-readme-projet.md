# Contrat de forme des README de projet

Page de contrat de l'organe `scripts/notebook_tools/check_readme_project_form.py` (décision du mainteneur sur l'issue #3973, 2026-12-18). Elle fixe le périmètre, les deux règles mesurées, les motifs acceptés, les commandes de mesure et la limite de l'organe.

## Périmètre

Un dossier de projet QuantConnect porte le plus souvent la paire `quantbook.ipynb` + `research.ipynb` : deux rôles, pas une progression numérotée. Il n'est pas une série et n'a pas de « Parcours principal » à mettre en forme.

La frontière est un prédicat de chemin étroit, `scripts/notebook_tools/readme_project_scope.py`, partagé par les deux organes :

- `is_project_readme(path)` et `is_project_folder(folder)` reconnaissent les README et dossiers sous `MyIA.AI.Notebooks/QuantConnect/projects/<dossier>/` et sous `MyIA.AI.Notebooks/QuantConnect/partner-course-quant-trading/examples/<dossier>/`, à toute profondeur sous ces dossiers ;
- `check_readme_project_form.py` mesure ces README de projet ;
- `check_readme_series_form.py` importe le même prédicat et écarte ces dossiers de son recensement, de son delta et de son entrée `--paths`.

Restent hors périmètre : l'index `MyIA.AI.Notebooks/QuantConnect/projects/README.md` (catalogue des projets, pas un README de projet), les traductions (`README.en.md`, `README.fr.md`) et le reste de `MyIA.AI.Notebooks/QuantConnect/`.

## Règle P1 — marqueurs de section

Un README de projet est conforme lorsque au moins trois des cinq marqueurs de section suivants sont présents. Chaque motif cherche un titre Markdown (niveau 1 à 6) et ignore la casse ; les variantes françaises et anglaises sont listées.

| Marqueur | Motif accepté |
|---|---|
| description | `^#{1,6}\s+(Description|Présentation|Objectifs?|Overview|Vue d'ensemble|Résumé)\b` |
| exécution | `^#{1,6}\s+(Comment exécuter|How to Run|Exécution|Lancer|Utilisation|Getting Started)\b` |
| inventaire | `^#{1,6}\s+(Fichiers|Files|Contenu|Structure|Arborescence)\b` |
| sources | `^#{1,6}\s+(Références|References|Sources|Liens)\b` |
| mesures | `^#{1,6}\s+(Métriques de backtest|Backtest Metrics|Performance|Résultats|Mesures?)\b` |

Les noms de marqueurs rendus par l'organe sont `description`, `execution`, `inventaire`, `sources` et `mesures`.

## Règle P2 — invariant de couverture

Chaque carnet présent directement dans le dossier du README — sans descendre dans les sous-dossiers — doit être cité par le README, par son nom de fichier ou par un lien relatif. Un carnet non cité est un écart `uncovered`, même si la règle P1 est satisfaite. Les carnets rangés dans un sous-dossier ne sont pas exigés.

## Commandes de mesure

`--base-ref` est obligatoire : le code de sortie ne sanctionne que les écarts introduits depuis cette base, le backlog préexistant reste inerte.

```bash
# Recensement sur un commit : delta vide par construction, aucun écart sanctionné.
python3 scripts/notebook_tools/check_readme_project_form.py --base-ref origin/main --head-ref origin/main --json

# Delta d'une PR : code de sortie 1 si un écart est introduit.
python3 scripts/notebook_tools/check_readme_project_form.py --base-ref origin/main

# Restreindre à un dossier ou à un README de projet.
python3 scripts/notebook_tools/check_readme_project_form.py --base-ref origin/main --paths MyIA.AI.Notebooks/QuantConnect/projects/AllWeather

# Recensement des séries, où les dossiers de projet ne figurent plus.
python3 scripts/notebook_tools/check_readme_series_form.py --base-ref origin/main --head-ref origin/main --json
```

La sortie JSON porte `results` (chaque README inspecté avec `path`, `conforming`, `missing` et `uncovered`) et `delta` (écarts introduits, chacun avec sa liste `introduced`). Le code de sortie vaut `1` dès qu'un delta est non vide, `0` sinon, `2` en cas d'erreur d'exécution. Les tests des deux organes et du prédicat :

```bash
python3 -m pytest scripts/notebook_tools/tests/test_check_readme_project_form.py scripts/notebook_tools/tests/test_check_readme_series_form.py -q
```

## Limite

L'organe mesure et signale ; il ne répare pas le résidu préexistant. Un README de projet non conforme au moment de la mesure reste compté dans le recensement, mais ne fait échouer aucune PR tant qu'aucun écart nouveau n'est introduit. Les compteurs ne sont pas écrits dans cette page : ils sont la sortie des commandes ci-dessus, pas une prose à resynchroniser.
