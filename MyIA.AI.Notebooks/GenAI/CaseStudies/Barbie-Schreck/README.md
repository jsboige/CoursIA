# Barbie-Schreck — qui donne le signal de fin du duel ?

[↑ Études de cas](../README.md) · [La cuisine en équipe →](../Recipe-Maker/README.md) · [↑ GenAI](../../README.md)

Le sort a choisi « Chanson ». Barbie et l’Âne de Shrek doivent défendre deux façons de voir le monde sur le même air. Au bout de quatre répliques, le rideau tombe. L’Arbitre, pourtant prêt à distribuer les notes, n’a pas prononcé un mot.

Pour expliquer cette fin, il faut lire le programme qui donne la parole. Les instructions fixent le ton de chaque personnage. La composition du groupe détermine qui peut répondre. Une règle de quelques lignes suffit ensuite à couper court au débat, quelle que soit la qualité des vers.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Pour suivre le dialogue, retrouvez [les places dans le groupe](#une-consigne-commune-deux-voix). Pour comprendre ce que voit le générateur d’images, suivez [une réplique jusqu’au rideau](#de-la-réplique-au-rideau). Pour évaluer le duel, commencez par [une fausse capitulation](#je-ne-capitule-pas).

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Duel verbal sous contrainte](CaseStudy-01-barbie-schreck-Python.ipynb) | Distinguer les instructions des agents, les outils dont chacun dispose et les décisions que prend la boucle de dialogue. | Licence | [La règle d’arrêt](#quatre-répliques-pour-cinq-messages) |

La [version anglaise](CaseStudy-01-barbie-schreck-Python_en.ipynb) explique les mêmes étapes. Elle conserve le code, les répliques en français et les illustrations de la même exécution.

### Une consigne commune, deux voix

La première décision précède toute prise de parole. `random.choice` sélectionne la rime, le théâtre ou la chanson. Le carnet insère ensuite la même consigne dans les instructions de deux `ChatCompletionAgent`. À l’optimisme élégant de Barbie répond l’humour absurde de l’Âne.

L’exemple guidé enrichit le choix des styles. Pourquoi le duel conserve-t-il sa chanson ? La première contrainte est déjà tirée et l’exemple range les nouvelles propositions dans une liste distincte. Pour comparer deux styles, fixez le choix avant de construire les agents, puis gardez la même amorce.

### Quatre répliques pour cinq messages

Repérez la création de `AgentGroupChat` dans `run_debate`. Seuls Barbie et l’Âne figurent dans `agents`. Pour entendre l’Arbitre créé plus haut, il faudrait l’inviter ici.

| Moment | Historique du groupe | Répliques conservées dans `repliques_du_duel` |
|---|---|---|
| Le lecteur donne le départ | L’amorce seule | Aucune |
| Chaque personnage a répondu une fois | Trois messages | Deux |
| Chacun a répondu une seconde fois | Cinq messages | Quatre |

`DebateTerminationStrategy` compare la longueur de l’historique à cinq. Le dernier échange atteint ce seuil. Les exercices disposent des quatre répliques recueillies par la boucle. Cette différence compte dès qu’on cherche à calculer la proportion des réponses qui respectent une règle.

### De la réplique au rideau

Chaque personnage possède son propre noyau Semantic Kernel. Seul celui de l’Âne reçoit le plugin `image_gen`. C’est la boucle qui décide de s’en servir. Quand elle reconnaît le nom `Ane_Shrek`, elle appelle `decrire_scene_visuelle` puis transmet la description à `generate_image`.

Dans le journal, la première description place l’Âne dans une flaque, la tête tournée vers les coulisses. Dans la seconde, il trottine devant un rideau sombre. Cette étape traduit une intention en gestes et en décor pour éviter que le générateur inscrive la réplique dans l’image. Les deux illustrations enregistrées permettent de comparer le résultat à la description. Le carnet ne mesure ni la fidélité de la scène ni la musicalité du texte.

## Approfondissements — Pratique

### Je ne capitule pas

La variante `SurrenderTerminationStrategy` cherche notamment le fragment `capitul` dans le dernier message. Essayez de prédire sa réponse avant le plafond de dix messages.

| Dernière réplique | Arrêt | Ce que dit le personnage |
|---|---|---|
| « Je continue. » | Non | Il poursuit le duel. |
| « Je ne capitule pas. » | Oui | Il refuse de céder. |
| « Tu capitules ? » | Oui | Il interroge son adversaire. |

La variante redéfinit `should_terminate` directement et ne filtre pas le locuteur. Pour reconnaître un abandon, il faudrait attribuer la décision à son auteur et tenir compte de la négation. Dans le dialogue enregistré, la neuvième réplique ne contient aucun déclencheur. Avec l’amorce, le groupe vient d’atteindre son plafond.

### Que vaut la note de l’Arbitre ?

Les exercices restent à compléter. Commencez par une propriété que le code peut vérifier, comme la présence d’un mot, et prévoyez le cas d’une liste vide. Faites ensuite entrer l’Arbitre et extrayez ses notes sur dix. Si le plafond reste inchangé, chacune de ses interventions prend une place dans l’historique. Décidez quelles voix entrent dans le calcul avant de comparer les résultats.

Le dernier exercice revient sur les capitulations ambiguës. Dans [Fort Boyard](../Fort-Boyard/README.md), une question qui contient le bon mot peut suffire à gagner. Le même test de présence prend ainsi deux sens très différents selon la règle du jeu.

## Prérequis et installation

Pour relancer le duel, prévoyez un environnement Python avec prise en charge de `await` dans les cellules. Le [cours sur Semantic Kernel](../../SemanticKernel/README.md) présente les stratégies de groupe.

```bash
python -m pip install jupyter semantic-kernel python-dotenv ipython
```

Suivez le [guide de configuration](../../00-GenAI-Environment/README.md) pour renseigner `OPENAI_API_KEY`, `OPENAI_CHAT_MODEL_ID` et l’accès à ComfyUI dans `GenAI/.env`. Le [client partagé](../../shared/helpers/comfyui_client.py) charge le [workflow Qwen-Image 2.1](../../../../scripts/genai-stack/workflows/qwen_image_2_1/qwen_image_2_1_text2image.json) avant le duel. Une erreur à cette étape peut interrompre la préparation. Une fois la partie lancée, la boucle intercepte une erreur d’illustration et rend la parole aux agents.

L’étude est adaptée d’une [production étudiante](../README.md#généalogie-et-provenance).
