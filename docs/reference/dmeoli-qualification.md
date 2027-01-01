# Qualification des travaux de dmeoli — systèmes experts, incertitude, best-first

> REFERENCE — [#30951](https://github.com/jsboige/CoursIA/issues/30951) — dernière révision 2026-12-22

Consigne dans le dépôt les qualifications publiées en commentaires de l'issue entre le 2026-12-08 et le 2026-12-13 ([tableau d'origine](https://github.com/jsboige/CoursIA/issues/30951#issuecomment-7658700033)). Les exécutions et mesures viennent de ces **relevés datés et n'ont pas été rejouées**. Le 2026-12-22 ont été relus : les fichiers `LICENSE` et `.gitmodules` amont aux révisions citées (`raw.githubusercontent.com`), ainsi que les sources et sorties committées des carnets liés, sans ré-exécution. Ce n'est pas un avis juridique.

## Tableau des pistes

| Projet et révision | Concepts | Carnets et organes CoursIA | Licence | Réserves sur les données et composants | Décision |
| --- | --- | --- | --- | --- | --- |
| [FuzzyCLIPS](https://github.com/dmeoli/FuzzyCLIPS) `94e94933a83efd1628f8245fa0209eb17b53e8e5` | appartenance floue, centroïde, inférence de Mamdani, en CLIPS standard | [CLIPS-01](../../MyIA.AI.Notebooks/SymbolicAI/Clips/CLIPS-01-Regles-Exactes-Versus-Appartenance-Floue-Python.ipynb) (#31476, PR #31598) ; [`fuzzy.clp`](../../MyIA.AI.Notebooks/SymbolicAI/Clips/fuzzy.clp) | MIT (`LICENSE` racine) | le README attribue les algorithmes à R. Orchard / NRC Canada ; les droits du sous-module `rorchard/FuzzyCLIPS` ne sont pas établis (non téléchargé, non utilisé) | **Intégrée** : conserver le carnet livré ; examiner à part toute autre dépendance |
| [BeerEX](https://github.com/dmeoli/BeerEX) `0e17e1336672596b363819da5f59ea12c8bb9a1d` | système expert CLIPS, facteurs de certitude, appartenances trapézoïdales, explications | aucun carnet dédié ; concepts couverts par CLIPS-01 et CLIPS-02 | MIT (`LICENSE` racine) ; FuzzyCLIPS en sous-module séparé | plages de données attribuées à CraftBeer : la licence du code ne donne pas le droit de les réutiliser | **Référence d'architecture** ; données écartées |
| [PESAD](https://github.com/dmeoli/PESAD) `107d99db6bbcdb7d9a829c452acb09b62b918f95` | diagnostic sous incertitude en Prolog, plusieurs t-normes, certitude de règle multipliée par celle de l'antécédent | [CLIPS-02](../../MyIA.AI.Notebooks/SymbolicAI/Clips/CLIPS-02-Facteurs-De-Certitude-Python.ipynb) traite les facteurs de certitude sur un cas synthétique (#31693, PR #31769) | MIT (`LICENSE` racine) | base dérivée du DSM-5-TR selon le README : droits des critères et enjeux cliniques non couverts par la licence du code | **Référence d'architecture** ; critères et domaine médical écartés |
| [PBeFS](https://github.com/dmeoli/PBeFS) `0cf38fb91c9e9a7dc53f8849cf091f4f29fd2b32` (exploration) et `fffa2f3d6c3afdea83af341e0f2673a8ee0a2d40` (carnet) | recherche best-first, A*, IDA*, variantes parallèles | [App-27](../../MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/App-27-8Puzzle-PBeFS-vs-Astar-Python.ipynb) (#31474, PR #31588) ; [Search-03](../../MyIA.AI.Notebooks/Search/Part1-Foundations/Search-03-Informed-Python.ipynb) pour l'A* et ses hypothèses | LGPL-3 (`LICENSE`, aux deux révisions) ; dépendance ADS `3e687e1eccd7ad7ff564aeb5b2216e8b7356031c` sous Boost Software License 1.0 | obligations LGPL à qualifier selon la forme de distribution ; autres composants tiers non qualifiés | **Comparaison intégrée** ; variantes parallèles suivies dans #31949, aucun gain affirmé |


Les autres composants utilisés par les carnets sont `clipspy` 1.0.6 (BSD-3) et les méta-règles de certitude de l'exemple WINEX de CLIPS 6.4.2 (domaine public), licences reprises du [README de la série CLIPS](../../MyIA.AI.Notebooks/SymbolicAI/Clips/README.md) et non revérifiées à la source.

Point à traiter : la copie de `fuzzy.clp` dans le dépôt porte « Author: Donato Meoli » et « License: MIT », mais ni la ligne de copyright ni le texte de permission que la licence MIT demande de conserver avec les copies.

## Pistes et usages écartés

- Données CraftBeer de BeerEX : non copiées, droits à établir.
- Critères diagnostiques de PESAD et tout conseil médical : non reproduits ; les démonstrations portent sur des domaines synthétiques non médicaux.
- Moteur natif FuzzyCLIPS : non utilisé.
- Les applications complètes BeerEX et PESAD n'ont pas été exécutées.

## Preuves d'exécution

### Règles exactes, certitude et appartenance

Sorties committées des carnets (lues, non rejouées) :

- **CLIPS-01** : la règle `niveau >= 90` reste muette à 89 et s'active à 90 ; l'appartenance vaut 0,625 à 75 et 0 à 105 ; le centroïde vaut 80. La valeur 0,625 n'est pas une probabilité.
- **CLIPS-02** : trace de 14 déclenchements ; 79,20 contre 76,00 entre les deux diagnostics, retrouvés par un recalcul hors moteur ; un contre-exemple synthétique montre l'écart avec les probabilités.

Trois sémantiques distinctes : la règle exacte décide d'un seuil, le facteur de certitude cumule une croyance selon une convention, l'appartenance floue mesure un degré d'adhésion à un ensemble. BeerEX relie certitude et poids par une convention propre à son implémentation, pas par une identité.

Première expérience FuzzyCLIPS (2026-12-08, Windows, Python 3.13) : l'avertissement CLIPS `ENVRNMNT8 Environment data not fully deallocated` apparaît aussi sans FuzzyCLIPS, avec `clipspy` 1.0.6, une assertion suivie de `reset()` ; cause non établie, reproduction minimale dans CLIPS-01.

### PBeFS contre l'A* du dépôt

App-27, sorties committées (lues, non rejouées), départ `(7,2,4,5,0,6,8,3,1)`, but commun `(0,1,2,3,4,5,6,7,8)` :

| Recherche | Coût | Développés | Générés |
| --- | ---: | ---: | ---: |
| A* du dépôt, Manhattan | 26 | 3977 | 10547 |
| PBeFS A*, `h1` (tuiles mal placées) | 26 | 31936 | 86447 |
| PBeFS A*, `h2` (Manhattan) | 26 | 1489 | 2470 |
| PBeFS A* pondéré, `w = 1,6` | 28 | 1866 | 3112 |
| A* du dépôt, score de séquence (non admissible) | 28 | 83 | 220 |

Seuls les coûts se comparent : les conventions de comptage et de départage des deux moteurs diffèrent. Le but d'origine de Search-03 (case vide en bas à droite) donne 20 coups depuis le même départ : sans but aligné, les longueurs ne se comparent pas non plus. Les témoins à 28 coups illustrent qu'une heuristique non admissible ou pondérée perd la garantie d'optimalité.

Exploration antérieure (2026-12-08, Windows, révision `0cf38fb`, structures `std`, séquentiel) : A* de PBeFS et Dijkstra de NetworkX donnent 418 km (Arad-Bucharest) et 910 km (Lugoj-Neamt) sur les **mêmes** données routières ; l'implémentation est indépendante, pas les données.

## Sous-grains et suites

| Sous-grain | Périmètre | Livraison |
| --- | --- | --- |
| [#31476](https://github.com/jsboige/CoursIA/issues/31476) | règle exacte contre appartenance floue | PR #31598, CLIPS-01 |
| [#31693](https://github.com/jsboige/CoursIA/issues/31693) | facteurs de certitude | PR #31769, CLIPS-02 |
| [#31474](https://github.com/jsboige/CoursIA/issues/31474) | 8-puzzle, PBeFS contre A* | PR #31588, App-27 |
| [#31949](https://github.com/jsboige/CoursIA/issues/31949) | comparaison parallèle PBeFS | livrée par les PR #34111 et #34377, App-27 section 9 |

Séries liées : [#26081](https://github.com/jsboige/CoursIA/issues/26081), [#26078](https://github.com/jsboige/CoursIA/issues/26078), [#28904](https://github.com/jsboige/CoursIA/issues/28904).
