# AI Engine — un réglage tient-il après ouverture de la page ?

[↑ AI Engine pour WordPress](../README.md) · [Plateformes conversationnelles](../../README.md) · [Instance jetable](../instance-jetable/README.md)

Le script active un module. Il relit le réglage, constate qu’il est actif et termine avec succès. Une personne ouvre ensuite la page des réglages pour vérifier le travail. Elle ne touche à rien. Le même script relit la même option et la trouve désactivée. **À quel moment l’observation est-elle devenue une intervention ?**

Ce parcours de tests fonctionnels s’adresse aux personnes qui automatisent l’administration d’un site ou qui doivent expliquer pourquoi une recette réussit alors que le réglage disparaît. Il suffit de savoir lire du Python et d’avoir suivi [Présenter AI Engine par son API](../03-Functional/03-5-Multi-Provider/presenter-ai-engine-par-son-api.ipynb). Le carnet introduit Playwright au moment où le navigateur devient, à son tour, un acteur de l’expérience.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Les sorties enregistrées suffisent pour conduire l’enquête.

- **Découvrir** · Suivez la valeur témoin dans le [parcours principal](#parcours-principal--licence). Essayez de prédire le dernier relevé avant de le lire.
- **Approfondir** · Reconstituez [la chronologie des deux écritures](#autour-de-01--deux-écritures-sans-un-clic) et déterminez ce que les horodatages permettent d’affirmer.
- **Explorer** · Cherchez [comment tester un résultat intermittent](#pour-aller-plus-loin--recherche) lorsque les requêtes aboutissent toutes.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Parcours QA — ce que l’API ne voit pas](00-Parcours-QA-AI-Engine.ipynb) | Suivre un réglage depuis l’écriture par le script jusqu’à la relecture après ouverture de la page. | Intégration, administration, test | [Chronologie](#autour-de-01--deux-écritures-sans-un-clic) · [Audit du rendu](../06-Securite-et-Methode/auditer-la-conformite-visuelle.ipynb) |

Sur les 19 indicateurs `module_*` que l’API expose au premier relevé, sept sont actifs. Le témoin `module_workspace` vaut `False`. Le script le passe à `True`, puis la relecture confirme le changement. À cet instant précis, un test limité à l’API répond correctement à sa question. La suite va en poser une autre. Le réglage reste-t-il actif **une fois l’interface chargée** ?

## Approfondissements — Licence avancée

### Autour de 01 — Deux écritures sans un clic

À l’ouverture de la page de réglages, Playwright relève deux demandes de mise à jour. La première reprend la valeur du serveur, la suivante la contredit. Lors d’un essai chronométré, le carnet enregistre les événements suivants, en prenant le premier envoi pour origine des temps.

| Temps écoulé | Événement observé dans le navigateur | Valeur portée par la requête |
|---|---|---|
| 0 ms | Premier envoi | `True` |
| 69 ms | Second envoi | `False` |
| 201 ms | Réponse HTTP 200 au premier envoi | `True` |
| 203 ms | Réponse HTTP 200 au second envoi | `False` |

Le fait décisif est visible avant la première réponse. **Le second envoi est déjà parti.** Les deux requêtes sont donc en cours au même moment. Les deux millisecondes qui séparent les réponses décrivent ce que reçoit le navigateur. Pour savoir quelle valeur a persisté sur le serveur, il faut la relire. Le carnet retrouve `False`.

[Brancher plusieurs fournisseurs par l’API](../03-Functional/03-5-Multi-Provider/brancher-plusieurs-providers-par-l-api.ipynb) explique pourquoi une telle concurrence peut coûter davantage qu’un seul réglage. La route `settings/update` reçoit un ensemble d’options. Si deux versions de cet ensemble se succèdent, la dernière écriture peut effacer des changements survenus entre-temps. En élargissant la comparaison au contenu des requêtes, on voit le second envoi désactiver cinq indicateurs, dont celui de l’espace de travail.

### Que faut-il remettre en état ?

La dernière cellule confronte l’état courant aux six modules que le [script d’initialisation](../instance-jetable/seed-valmont.php) demande d’activer. Quatre manquent à l’appel. Après correction, le carnet vérifie que les six sont actifs. Le relevé du début comptait les modules actifs parmi **tous** les indicateurs exposés. Le contrôle final porte sur **les six attendus**. Une réussite de six sur six laisse donc ouverte la question de l’identité complète entre l’état final et la photographie initiale.

## Installation et prérequis — tous niveaux

Pour reproduire les observations, utilisez exclusivement l’[instance jetable Maison Valmont](../instance-jetable/README.md). Le carnet modifie réellement sa configuration. Préparez le fichier local `instance-jetable/.env` à partir du [modèle fourni](../instance-jetable/.env.example). Dans un environnement Python 3.10 ou ultérieur, depuis ce dossier, lancez les commandes suivantes.

```bash
python -m pip install jupyterlab ipykernel requests python-dotenv playwright
python -m playwright install chromium
jupyter lab 00-Parcours-QA-AI-Engine.ipynb
```

Exécutez les cellules dans l’ordre jusqu’à la vérification finale. Si vous interrompez la manipulation, vérifiez l’état de référence avant de recommencer. Le carnet confie le pilotage synchrone de Chromium à un fil dédié pour cohabiter avec la boucle asynchrone de Jupyter. Aucun modèle de langage ni processeur graphique n’intervient.

### Périmètre publiable — vérifications avant contribution

Conservez uniquement les observations du corpus synthétique. Vérifiez avec `git check-ignore -v ../instance-jetable/.env` que la configuration locale reste exclue de Git. Relisez les sources et les sorties avant publication pour écarter toute adresse privée, tout identifiant, toute clé ou capture d’une installation réelle. Si une sortie contient une donnée sensible, corrigez les conditions de l’expérience et régénérez-la. Les [règles de publication](../06-Securite-et-Methode/README.md#pas-de-secret-dans-les-supports) s’appliquent à l’ensemble du parcours.

## Pour aller plus loin — Recherche

Le navigateur défait le réglage lors des cinq répétitions enregistrées. C’est une fréquence observée sur cette instance. Une série aussi courte pourrait très bien ne jamais montrer l’autre issue d’une course. Les exercices invitent à accompagner la fréquence d’un intervalle de confiance, à relever quelles autres pages de l’instance d’exercice écrivent dès leur ouverture et à concevoir un test sensible aux défaillances intermittentes.

Pour commencer, consignez séparément la valeur écrite, la valeur relue avant l’ouverture, celle relue après et la chronologie. Un écart présent dès la première relecture aurait-il la même explication ? La méthode rejoint l’étude [Quand la vérification est verte et le système est cassé](../../../../../docs/reference/verification-verte-systeme-casse.md). Le [parcours de conformité visuelle](../06-Securite-et-Methode/README.md) poursuit l’enquête sur une page qui peut répondre correctement tout en restant difficile à lire.

## Ressources — tous niveaux

- Le [tour de la plateforme](../00-Tour-Plateforme/README.md) situe les écrans. Le [parcours par l’API](../03-Functional/README.md) donne le point de vue du script.
- La [documentation Playwright pour Python](https://playwright.dev/python/) décrit les événements de requête et de réponse.
- Les [tests de bout en bout pour Open WebUI](../../Open-WebUI/Playwright-OWUI/README.md) permettent de comparer les stratégies de vérification des deux interfaces.
