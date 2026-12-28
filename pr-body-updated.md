Grain: DEEP/research-code — lane myia-po-2026:CoursIA-2 — prev: DEEP/notebook-dotnet #32219

## Objet
Densifie la taxonomie Tweety avec des notions effectivement enseignées dans les cellules citées : format DIMACS CNF, TBox, fonction d’incision, enracinement épistémique et argumentation déductive quantitative.

## Vérification
- `python scripts/notebook_tools/curriculum_taxonomy.py --all` : 11 taxonomies valides ; Tweety compte 26 concepts.
- `python -m pytest scripts/notebook_tools/tests/test_curriculum_taxonomy.py scripts/notebook_tools/tests/test_curriculum_taxonomy_coverage.py -q` : 16 tests réussis.
- `python scripts/curriculum/generate_prereq_map.py --check` : `À JOUR` sur l’arbre committé de la PR.
- Régénération avec `python scripts/curriculum/generate_prereq_map.py` après fusion de `origin/main` : le graphe compte 1 720 arêtes toutes séries, 0 référence non résolue sur 2 355, 77 ponts de notion inter-séries et 20 séries. La page dérivée inclut donc la taxonomie Tweety et les ajouts SciencesCalcul de #32370.
- Les cinq citations nouvelles pointent vers des cellules pédagogiques lues ; elles utilisent quatre cellules distinctes. Les notions « fonction d’incision » et « enracinement épistémique » s’appuient toutes deux sur Tweety-04, cellule `5bd4c0d4`.
- Le concept 26 dépend du concept ASPIC+ (16), qui fournit le cadre d’argumentation structurée mobilisé pour introduire l’argumentation déductive. DeLP et ABA sont présentés comme autres formalismes en contraste dans la cellule ; ils ne sont pas des prérequis cumulatifs de la méthode définie.

## Portée et résiduel
Cette tranche répond à la cible de densité de #26646 : 26 concepts cités dans les cinq carnets déclarés (5, 5, 5, 6, 5). Elle ne traite pas la cible séparée de vocabulaire partagé : les concepts Tweety restent sans ponts ajoutés par cette PR. Les autres carnets du périmètre plus large de la série ne sont pas déclarés dans cette taxonomie.

La première revue a signalé un rouge du garde `curriculum-prereq-staleness-guard`. Le fichier généré `docs/curriculum/prerequis.qmd` est maintenant inclus dans cette PR. Le rouge provenait du delta de six arêtes Tweety (1 441 → 1 447 avant mise à jour de `main`) ; après fusion de `origin/main`, la page a été régénérée depuis les taxonomies committées réunies, puis `--check` a rendu `À JOUR`. Le bloc de couverture mesuré sur disque est celui généré sur l’arbre complet.

Le contrôle local de densité de la première revue restait neutre parce que `rdflib` manquait dans l’environnement CI. Ce point n’est pas présenté comme mesuré par la CI ; le correctif correspondant (#32374) était encore ouvert lors de cette revue.

See #26646

🤖 Generated with [Claude Code](https://claude.com/claude-code)
