# Analyser les ventes avec Roo — Quel produit s’est le mieux vendu ?

[↑ Assistant professionnel](../README.md) · [Préparer une présentation →](../demo-2-presentation/README.md)

La personne qui prépare les expéditions et celle qui tient les comptes vous posent la même question. « Quel produit s’est le mieux vendu ? » L’une voudrait connaître le nombre d’articles à prévoir. L’autre cherche la principale source de chiffre d’affaires. Si vous rendez le même nom aux deux, comment leur montrer que vous avez bien fait les deux calculs ?

Dans cette démonstration, vous allez confier à Roo l’écriture d’un script, mettre son résultat à l’épreuve, puis rédiger un rapport que quelqu’un d’autre pourra vérifier. Gardez une trace de vos choix. Le jour où le nom du produit changera, c’est elle qui permettra de savoir si les ventes ont évolué ou si vous avez changé de question.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour explorer**, ouvrez le CSV et retrouvez ce que racontent les premières observations.
- **Pour réaliser la démonstration**, préparez votre dossier, écrivez le script avec Roo et remettez-le à une autre personne avec votre rapport.
- **Pour contrôler le résultat**, construisez un petit exemple où les classements doivent diverger, puis comparez votre travail au corrigé.

## Parcours principal — Découverte

| Étape | Support | Ce qu'on y apprend | Résultat attendu |
|---|---|---|---|
| Décrire | [Données de ventes](ressources/exemple-donnees-ventes.csv) | Identifier la période, le lieu et le produit auxquels un montant se rapporte. | Une phrase qui explique une observation. |
| Calculer | [Guide d’analyse](ressources/guide-analyse-donnees.md) | Choisir le regroupement et l’unité qui conviennent à la question. | Un script et deux classements. |
| Interpréter | [Guide de dialogue avec Roo](docs/guide-agent.md) | Distinguer une proposition d’explication du résultat effectivement calculé. | Un rapport accompagné de sa commande de reproduction. |

### Lire avant de regrouper

Dans le Nord, au premier trimestre 2023, `Produit1` représente 125 000 € pour 500 unités. La division donne 250 € par unité sur cet ensemble. Quelle colonne vous permettrait de dire combien un client a dépensé en moyenne ? Cherchez en particulier si le fichier indique combien de commandes ont été passées.

Avant de demander du code, écrivez les questions auxquelles vous comptez répondre. Voici une première demande possible.

> Lis l’en-tête et décris la première observation avec ses unités. Dresse la liste des périodes et des produits présents. Je voudrais aussi connaître le mois le plus fort. Indique ce qui te permettrait de le déterminer. Attends que nous ayons choisi les regroupements avant d’écrire le script.

Comparez la réponse au fichier. Le [guide de dialogue](docs/guide-agent.md) illustre la manière de conduire un échange. Ses exemples de réponses évoquent notamment douze produits. Relevez les valeurs distinctes de `Produit` dans votre fichier pour établir votre propre inventaire.

### Donner un sens à la moyenne

Demandez ensuite à Roo de préparer `analyse_ventes.py` ou `analyse_ventes.ps1`. Précisez que le script doit accepter le chemin du CSV et convertir les montants et les quantités en nombres avant tout calcul. Faites-lui afficher le total, la moyenne et la médiane de `Ventes`. Complétez la phrase « En moyenne, les ventes s’élèvent à … euros par … » avant de reprendre ce résultat dans votre rapport.

Pour chaque produit, additionnez séparément `Ventes` et `Unites`. Triez les résultats selon chacune des deux sommes. Regroupez enfin le chiffre d’affaires par `Trimestre`. Si vous souhaitez un graphique, conservez l’ordre chronologique et reprenez le libellé de la période sur l’axe horizontal. Que faudrait-il demander à la personne qui a extrait ces données pour passer à un graphique mensuel ?

## Installation — Préparer une copie de travail

Créez un répertoire de travail dans votre éditeur, puis copiez-y le dossier [ressources](ressources/). Ouvrez cette copie avec Roo Code. Choisissez Python 3 ou PowerShell et demandez une solution utilisant les outils fournis avec le langage. Enregistrez le script à côté de `ressources/`. Si vous avez choisi Python et un argument de chemin, voici la commande que votre programme doit accepter depuis ce répertoire.

```bash
python analyse_ventes.py ressources/exemple-donnees-ventes.csv
```

Le script est à créer pendant l’atelier. Laissez le CSV d’origine intact. Si votre programme écrit un tableau ou une figure, indiquez où les retrouver et comment les produire à nouveau.

## Approfondissements — Mettre le classement à l’épreuve

Si les deux classements désignent le même produit, une erreur peut passer inaperçue. Copiez le texte suivant dans un **autre fichier**, `temoin.csv`. Il s’agit de ventes fictives conçues pour tester votre programme.

```csv
Trimestre,Region,Categorie,Produit,Ventes,Unites,Cout,Marketing
2024-Q1,Nord,A,Atlas,90,3,40,5
2024-Q1,Sud,A,Atlas,60,2,30,4
2024-Q1,Nord,B,Brise,120,8,50,6
```

Avant de lancer le script, faites le calcul de tête. Brise détient la vente la plus élevée sur une seule observation et arrive en tête en volume. En réunissant le Nord et le Sud, Atlas atteint **150 € pour cinq unités** et prend la tête en chiffre d’affaires. Si votre programme place Brise en tête des deux colonnes, cherchez à quel moment il trie les ventes et à quel moment il les additionne.

Revenez au CSV de départ. Additionnez les montants du classement par produit, puis ceux du tableau par trimestre. Comparez chaque somme au total général calculé directement sur le CSV complet avant tout regroupement. Ce rapprochement peut révéler un groupe oublié. À lui seul, il laisserait passer une observation déjà dupliquée dans le fichier source.

## Pour aller plus loin — Recherche

Remettez votre script et `rapport_analyse.md` à un collègue avec le fichier d’entrée. Demandez-lui de reproduire un chiffre du rapport et de retrouver la question à laquelle il répond. Pour chaque explication proposée par Roo, ajoutez une observation qui aiderait à la vérifier. Par exemple, si les fêtes expliquaient un pic de fin d’année, que vous apprendrait une série couvrant plusieurs mois de décembre ?

Lisez ensuite le [corrigé](../../Corrections/03-assistant-pro/demo-1-analyse/README.md). Comparez d’abord les regroupements, puis les montants. Identifiez enfin ce que vous avez dû calculer en plus pour pouvoir commenter la moyenne et la médiane.

## Ressources — Tous niveaux

- [Rapport proposé dans le corrigé](../../Corrections/03-assistant-pro/demo-1-analyse/rapport_analyse.md)
- [Une autre enquête sur des ventes mensuelles](../analyse-donnees/README.md), pour étudier l’effet d’un changement de périmètre sur la tendance.
- [Présenter un résultat à un comité](../presentations/README.md), pour choisir la comparaison que le graphique devra rendre visible.
