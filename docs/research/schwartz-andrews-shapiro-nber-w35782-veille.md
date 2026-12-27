# Un « data editor » à base de LLM passe au crible 4 452 packages de réplication — note de veille

> Document de veille — veine **V4** de l'issue [#20428](https://github.com/jsboige/CoursIA/issues/20428) (distillation Matthew Schwartz / BootLoops), sœur de #19741 dans le thème *Physics with AI*. Source lue en entier ; **aucun carnet n'est ouvert par cette note** (règle de livraison de l'issue : « pas de carnet forcé »).
>
> Lane `myia-po-2027:CoursIA`, rédigé le 2026-12-06.

## 1. La source, et ce qu'elle vaut

**Référence.** Matthew Schwartz, Isaiah Andrews et Jesse M. Shapiro, *An LLM Workflow That Reproduces, Improves, and Extends Published Economics Research*, NBER Working Paper 35782, septembre 2026 (DOI 10.3386/w35782), 14 pages. © 2026 Matthew Schwartz, Isaiah Andrews et Jesse M. Shapiro.

**Copie archivée** (identité vérifiée en première page : titre, trois auteurs, « Working Paper 35782 », « September 2026 ») : `G:\Mon Drive\MyIA\IA\Bibliographie IA\MachineLearning\Interpretability, Evaluation and Reproducibility\2026 - Schwartz Andrews Shapiro - An LLM Workflow That Reproduces, Improves, and Extends Published Economics Research (NBER Working Paper 35782, September 2026).pdf`.

**Statut, à lire avant tout chiffre.**

- C'est un *working paper* : la page de garde dit qu'il n'a pas été évalué par les pairs et qu'il est diffusé pour discussion.
- Le travail est en cours : « les valeurs rapportées sont celles de cette version », le calcul est « largement achevé » pour les valeurs imprimées dans les articles, moins pour celles des annexes (§1).
- Les auteurs déclarent que des LLM ont servi dans l'analyse et la rédaction, et que Schwartz a travaillé pour ce projet comme prestataire d'Anthropic, dont les résultats n'engagent pas la société (page de garde).

**Ce que j'ai lu, et ce que je n'ai pas lu.** Le papier : en entier, 14 pages. Le dépôt public du flux de travail (§5) : le `README.md` et la `NOTICE` en entier, et de `WORKFLOW.md` le plan seulement — un document long, dont le corps n'a pas été lu. Je n'ai exécuté aucun des outils et je n'ai pas rejoué le flux sur quelque package que ce soit : les chiffres de la section 3 sont **ce que le papier rapporte**, pas des mesures du dépôt.

## 2. Ce que fait le flux de travail

**Le corpus** (§2.1). Tous les packages de réplication disponibles des articles publiés en 2000 ou après dans les cinq revues générales d'économie les mieux classées selon RePEc : *Econometrica* (2004–2026), *Quarterly Journal of Economics* (2009–2026), *American Economic Review* (2000–2026), *Journal of Political Economy* (2005–2026), *Review of Economic Studies* (2002–2026). Soit 4 452 packages, chacun accompagné de l'article et de son annexe en ligne s'il y en a une.

**Quatre étapes**, chacune avec ses contrôles (§2.3–2.5).

| Étape | Ce que fait le flux | Contrôles imposés |
|---|---|---|
| Reproduction | Lit la documentation du package pour savoir quels calculs sont déclarés non reproductibles (données confidentielles manquantes) ; recalcule les autres dans une bibliothèque open source ; note chaque valeur qui diffère de la valeur publiée | Une seconde passe par un agent LLM **adverse**, dont le but est de renverser l'écart ; quand une licence du logiciel d'origine est disponible, nouvel exécution dans ce logiciel |
| Sensibilité | Pour les estimations dont les observations sont supposées indépendantes, trouve par approximation linéaire les 5 unités les plus influentes, les retire une à une et recalcule | — |
| Amélioration | *Réimplémentation* : même algorithme, plus rapide (vectorisation, compilation). *Reformulation* : autre algorithme, issu de faits mathématiques connus | Réimplémentation : algorithme inchangé et sortie identique à une tolérance de l'ordre de l'arrondi flottant. Reformulation : fidélité testée numériquement à l'intention du calcul publié (calcul en haute précision, ou instance plus petite) |
| Extension | Demande si un résultat supplémentaire peut être énoncé sans hypothèse substantive nouvelle | Deux agents adverses : l'un cherche une hypothèse non dite, l'autre soutient que l'extension est inutile |

Deux analyses de fidélité numérique découlent de l'amélioration (§2.4) : porter la précision d'une intégrale ou d'une simulation au moins dix fois plus loin, et relancer dix fois un optimiseur depuis des points de départ différents.

## 3. Les résultats, chiffre par chiffre

Toutes les valeurs ci-dessous sont lues dans le papier ; la colonne de droite dit où.

| Résultat | Valeur rapportée | Où |
|---|---|---|
| Packages audités | 4 452 | résumé, §2.1 |
| Calculs tous déclarés non reproductibles : reproduction non tentée | 12,4 % | figure 2 |
| Reproduction tentée | 87,6 % | figure 2 |
| Intégralement reproduits, à la précision imprimée | 11,2 % | figure 2 |
| Non intégralement reproduits | 76,4 % | figure 2 |
| Écart signalé dans l'article ou son annexe | 3 460 articles | résumé |
| Premier écart : résumé / introduction / corps / annexe | 3,1 % / 12,9 % / 54,0 % / 6,4 % | figure 2 |
| Première divergence portant sur le dernier chiffre imprimé (arrondi ou troncature possible) | 35,6 % des écarts de calcul | figure 3 (N = 3 166) |
| Première divergence portant sur le premier chiffre significatif, ou avant | 24,9 % | figure 3 |
| Analyse de sensibilité conduite | 1 908 articles | §1, figure 4 |
| Une seule unité retirée change une estimation publiée de plus de 100 % | 963 articles, dont 512 où la valeur publiée a au moins deux chiffres significatifs | §1, §3.1 |
| Amélioration tentée | 1 781 articles | §3.2 |
| Réimplémentation trouvée / plus rapide d'un facteur supérieur à 10 | 1 535 / 252 articles | §1 |
| Reformulation trouvue / gain de performance supérieur à un facteur 10 | 1 324 / 308 articles | §1 |
| Temps de calcul réduit de plus d'un facteur 10 (toutes améliorations) | 496 articles | résumé, §3.2 |
| Précision accrue au moins dix fois : valeur publiée changée de plus de 100 % | 5,6 % des 808 articles tracés (tentée sur 897) | figure 6a |
| Dix points de départ différents : valeur publiée changée de plus de 100 % | 6,3 % des 511 articles tracés (tentée sur 516) | figure 6b |
| Extension proposée | 923 articles sur 4 418 criblés | résumé, §3.3, figure 7 |
| Dont : nouveau calcul contre-factuel / incertitude quantifiée là où elle ne l'était pas | 143 / 367 (le reste, 413 par différence, ajoute une analyse de sensibilité) | §3.3, figure 7 |

**Un contrôle de cohérence que j'ai fait moi-même.** Le résumé dit 3 460 articles avec un écart. La figure 2 donne 76,4 % de non reproduits intégralement et 1,3 % d'écarts apparents entre code ou journaux et texte : sur 4 452 packages, cela fait 3 401 + 58 = 3 459. Les deux lectures s'accordent à un article près, l'écart de un étant imputable aux arrondis des pourcentages.

**Trois exemples nommés par le papier** (§3.2–3.3), utiles parce qu'ils montrent la nature des gains :

- Lee (2026) : des intervalles de confiance par bootstrap sur 1 000 réplications, chacune traitée dans une boucle. Le flux observe que chaque réplication n'entre dans le résultat que par des moyennes, et remplace la boucle par un produit matriciel. Il rejoue exactement les tirages aléatoires grainés du code d'origine et rend les intervalles publiés exactement, environ **440 fois** plus vite.
- Akcigit et al. (2025) : sept paramètres calibrés sur sept moments par minimisation numérique. Le flux résout le problème en forme fermée et certifie par arithmétique par intervalles que la solution est une racine locale unique. Elle reproduit tous les chiffres imprimés et s'évalue environ **24 000 fois** plus vite.
- Carrera et al. (2022) : une perte de bien-être de **18,69 dollars** par personne, publiée sans incertitude. Le flux en dérive par bootstrap un intervalle à 95 % de **12,75 à 23,99 dollars**.

## 4. L'évaluation des articles par des LLM (§4)

Sur 100 articles, dix agents neufs de chacun de deux modèles lisent l'article dans trois conditions : seul, avec son package, avec le package et le code de reproduction. Trois jugements sont demandés (interprétation, mise en œuvre, reproduction).

- Donner accès à la reproduction fait classer **plus** d'articles comme corrects par les deux modèles.
- La reproduction est jugée « reproduite avec des différences mineures » dans 83,1 % et 83,6 % des notes.
- L'accord sur la reproduction est élevé : 88,6 % et 89,1 % des articles. L'accord progresse sur l'interprétation quand la reproduction est fournie, pas sur la mise en œuvre.

Les auteurs précisent que ce flux ne vise pas à évaluer la recherche : cette section est un compte rendu d'expérience. L'accord de la figure 8b est une **attente** — la part d'articles sur laquelle trois sessions tirées au hasard parmi les dix donnent la même note —, pas une observation directe.

## 5. Le dépôt public du flux de travail

Mesuré le 2026-12-06 par l'API GitHub.

- `MetaEconomics/AIDataEditorWorkflow` : licence **MIT**, créé le 2026-12-01, un seul commit (« Initial release », `3ca2fa765dc7`). Le `README.md` dit que le livrable est `WORKFLOW.md`, écrit pour un opérateur LLM : phase par phase, ce qu'il faut exécuter, enregistrer, et à quoi ressemble la sortie. Les phases vont de 0 (dossier de cas) à 7 (le dossier d'audit : registre des valeurs vérifiées et des temps mesurés, fiche). La phase 5 s'intitule « contrôles négatifs — la passe doit pouvoir échouer ».
- Les outils annoncés : exécution des cellules d'un carnet sans Jupyter (`tools/nbrun`), bibliothèque de comparaison pour Python, R, MATLAB/Octave et Stata (`tools/verify`), environnement R épinglé à une date d'instantané CRAN, registre validé par un outil.
- **Avertissement du `README`** : le flux exécute le code des autres, rien ne le met en bac à sable ; il doit tourner dans un conteneur ou une machine virtuelle sans secret.
- Le `README` annonce un dépôt compagnon, `MetaEconomics/AIDataEditorDatabase`, qui porterait les dossiers produits. Je ne l'ai pas inspecté.

## 6. Résonances avec notre dépôt — mesurées, et ce que cette note n'en fait pas

| Geste du papier | Ce qui existe ici | Écart |
|---|---|---|
| Reproduction à partir du package, sortie comparée à la valeur imprimée | Sorties commitées et réexécutées (C.2), garde `.pre-commit-config.yaml:173` (« H.3 — refuse un-executed notebooks ») | Rien ici ne compare une valeur **imprimée dans la prose** à la valeur recalculée sous une tolérance justifiée. L'organe voisin, `scripts/notebook_tools/check_prose_quantitative_claims.py`, fait autre chose : il refuse les compteurs d'artefacts écrits à la main dans la prose (« calculé = légitime, prose = interdit ») |
| Seconde passe adverse sur chaque écart | La revue (section B du précis) ; lecture croisée `docs/harness/bootloops-protocols-crossread.md`, qui porte l'écart E1 sur le contrôle négatif | Déjà lu, non adopté : l'adoption d'un protocole ajoute une obligation et demande le sign-off du mainteneur |
| « La passe doit pouvoir échouer » | Le carnet `Physique/Integrales/Integrales-01` tient une liste de contrôles dits « mordants » | C'est une pratique par carnet, pas une phase nommée du flux de travail |
| Réimplémentation contre reformulation | Anti-régression (section D du précis) : remplacer une implémentation demande un diagnostic | Leur critère est plus fin : la réimplémentation prouve l'identité à l'arrondi, la reformulation prouve la fidélité à l'intention |

**Deux pistes, nommées et non ouvertes.** Elles n'engagent rien ; chacune serait un grain à part, si le mainteneur les veut.

1. **Le balayage d'influence** (retirer une observation et mesurer le déplacement d'une estimation) sur un jeu de données public : c'est un carnet borné, à critère de succès net, dans l'esprit des problèmes « à vérification mécanique ».
2. **Comparer l'exécution sans Jupyter de leur outil `nbrun` à notre `scripts/notebook_tools/batch_reexecute.py`** : une lecture, pas une adoption.

**Ce que le corpus ne dit pas de notre dépôt.** Les pourcentages de la section 3 décrivent cinq revues d'économie ; aucun ne transpose à des carnets pédagogiques. Ce que le papier apporte ici est une méthode et deux distinctions (réimplémentation contre reformulation ; écarts d'arrondi contre les autres), pas un ordre de grandeur.

## Pour citer cette note

Schwartz, Andrews et Shapiro (2026), NBER Working Paper 35782 — lecture intégrale et note de veille, `docs/research/schwartz-andrews-shapiro-nber-w35782-veille.md` (CoursIA, #20428 veine V4). Le papier n'est pas dans le dépôt : il est au gisement, au chemin de la section 1.
