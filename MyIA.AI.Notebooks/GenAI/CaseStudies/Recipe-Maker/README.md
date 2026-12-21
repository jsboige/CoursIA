# De la demande au PDF — la recette a-t-elle gardé ses contraintes ?

[↑ Études de cas](../README.md) · [← Le duel verbal](../Barbie-Schreck/README.md) · [La consultation simulée →](../Medical-Chatbot/README.md)

La demande tient en une phrase. Il faut une recette végétarienne pour six personnes, sans champignons ni produits laitiers. À la fin du dialogue, un agent annonce que le PDF est prêt. Où chercheriez-vous la preuve que la recette tient parole ?

Commencez par le document. Il indique bien six couverts et un régime végétarien. Remontez maintenant du fichier à la liste d’ingrédients, puis de la liste à la demande. À chaque étape, une information peut disparaître alors que tous les messages annoncent un succès.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Pour suivre le travail des agents, partez de [l’état partagé](#une-recette-à-plusieurs-mains). Si vous connaissez déjà Semantic Kernel, examinez [le moment où la conversation s’arrête](#quand-le-fichier-existe). Pour évaluer le résultat, comparez [les contraintes](#des-mots-et-des-catégories) aux [contrôles de relecture](#ce-que-la-relecture-retrouve).

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 02 | [Composer et vérifier une recette](CaseStudy-02-receipe_maker-Python.ipynb) | Suivre une demande à travers les fonctions des agents, distinguer une intention d’un fichier produit et comparer le texte extrait à l’état attendu. | Licence | [La relecture du PDF](#ce-que-la-relecture-retrouve) |

La [version anglaise](CaseStudy-02-receipe_maker-Python_en.ipynb) traduit les explications. Le code et les sorties conservées, dont le dialogue en français, sont communs aux deux versions.

### Une recette à plusieurs mains

L’objet `RecipeState` garde les informations que les agents doivent retrouver d’un tour à l’autre. Avant de lire la conversation, notez les champs que chaque intervention devrait modifier. Vérifiez ensuite ce que les fonctions enregistrent.

| Rôle | Information reçue | Trace à examiner |
|---|---|---|
| `InputCollector` | Demande des convives | Régime, exclusions et nombre de personnes |
| `RecipeGenerator` | Contraintes déjà recueillies | Ingrédients, étapes, durée et disponibilité de la recette |
| `PDFGenerator` | Recette structurée | Chemin du fichier dans `pdf_path` |

Dans la démonstration automatisée, le premier agent reformule les exclusions. Son message est utile pour la personne qui lit la conversation. Pour le générateur suivant, l’information durable est celle qui a été inscrite dans l’objet partagé. L’exemple guidé `ExtendedRecipeState` permet d’observer cette différence en essayant une difficulté invalide après avoir enregistré une valeur admissible.

### Quand le fichier existe

Au moment où `ready_to_generate` devient vrai, le dernier agent a encore du travail. Arrêter la conversation ici reviendrait à lui retirer son tour de parole. La stratégie `ReadyTerminationStrategy` attend donc une valeur dans `pdf_path`. Le groupe dispose aussi d’une limite de douze itérations.

Plus bas, le carnet prévoit une seconde voie. Si le chemin est encore vide, la cellule d’export appelle directement le même module de création du PDF. Elle vérifie ensuite la présence du fichier sur le disque. Pour savoir si l’agent a accompli sa tâche, il faut ainsi regarder **quand le chemin a été renseigné**. Le seul fichier final ne permet pas de départager les deux voies.

## Approfondissements — Pratique

### Des mots et des catégories

L’exemple guidé de validation prend un état incohérent contenant des champignons, puis un état corrigé. La fonction `valider_contraintes` retrouve le mot exclu dans la première liste et ne remonte plus d’erreur dans la seconde. Elle vérifie également le nombre de convives, la durée de cuisson et le régime déclaré.

Essayez mentalement une variante. Le régime reste végétarien et la liste d’exclusions contient « produits laitiers ». Un ingrédient nommé « fromage » passe ce contrôle. La fonction recherche les expressions exclues dans le texte et sa liste propre au régime végétarien n’écarte pas le fromage. Il faudrait une correspondance entre catégorie et ingrédients pour interpréter l’exclusion comme le ferait un convive.

La validation est présentée séparément après la conversation. Il reste à décider où la rendre obligatoire et à quel agent renvoyer les erreurs avant l’export.

### À quelle recette appartiennent les calories ?

Le calcul nutritionnel porte sur un autre exemple, pour **quatre personnes**. Le plugin part d’un barème approximatif pour 100 g, puis ajuste la contribution de chaque ingrédient à la quantité indiquée.

| Ingrédient | Quantité | Énergie pour 100 g | Contribution estimée |
|---|---:|---:|---:|
| Poulet | 200 g | 165 kcal | 330 kcal |
| Riz | 300 g | 130 kcal | 390 kcal |
| Carottes | 100 g | 41 kcal | 41 kcal |
| Pois chiches | 200 g | 164 kcal | 328 kcal |

La somme de ces contributions atteint 1 089 kcal, soit 272 kcal par portion après arrondi.

L’estimateur cherche une quantité en grammes et un nom connu dans chaque entrée. Une courgette indiquée à l’unité ou une cuillère d’huile peut rester hors du calcul. L’exercice d’audit invite à relever ces omissions avant de discuter le total. Les 272 kcal ne décrivent donc pas la recette végétarienne du PDF.

### Ce que la relecture retrouve

Dans la sortie enregistrée, `recette_generee.pdf` pèse 2 621 octets. La bibliothèque `pypdf` en extrait 1 121 caractères. On y retrouve le riz, les pois chiches, les étapes et un temps de cuisson de 25 minutes. Le contrôle automatique porte sur le régime, les ingrédients et les étapes.

Pour une étape, le test accepte le texte normalisé ou une correspondance plus souple. Au moins 40 % des mots doivent être présents dans le document et les deux derniers mots doivent s’y retrouver ensemble. Ce choix tolère les retours à la ligne. Il laisse aussi passer des substitutions. « Faire cuire le riz à feu doux » et « Faire cuire les légumes à feu doux » partagent assez de mots et la même fin.

Les exercices sur le budget par personne, l’audit de la liste et la réparation de l’état restent à compléter. Le message `Erreurs restantes : []` apparaît déjà dans le squelette du dernier. Un test probant commence par un état invalide, vérifie l’erreur attendue, puis s’assure que la réparation respecte les autres contraintes.

## Installation

Dans l’environnement Python du carnet, installez les dépendances de conversation et de traitement du document.

```bash
python -m pip install jupyter openai semantic-kernel python-dotenv pydantic reportlab pypdf
```

Le [guide de configuration](../../00-GenAI-Environment/README.md) explique comment renseigner `OPENAI_API_KEY`. Le carnet lit `OPENAI_CHAT_MODEL` pour choisir le modèle. La conversation utilise un service distant et l’export nécessite un répertoire accessible en écriture. Les sorties enregistrées suffisent pour étudier le cas sans appel au service.

Cette [étude issue d’un projet étudiant de janvier 2026](../README.md#généalogie-et-provenance) prolonge le [cours sur Semantic Kernel](../../SemanticKernel/README.md). La [consultation simulée](../Medical-Chatbot/README.md) reprend la même question sous un autre angle. Que vaut une réponse rassurante quand une fonction n’a pas reconnu son entrée ?
