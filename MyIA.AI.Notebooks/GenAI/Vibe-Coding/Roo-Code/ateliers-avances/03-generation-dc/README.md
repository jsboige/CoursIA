# Atelier 3 : Génération de Dossiers de Compétences (DC) sur Mesure

[↑ Roo Code](../../README.md) · [← Lire le marché](../02-analyse-marche/README.md) · [Examiner le corrigé →](../../Corrections/ateliers-avances/03-generation-dc/README.md)

« Écrire les requêtes de l’observatoire » devient « concevoir en autonomie les requêtes SQL du relevé mensuel ». La seconde phrase répond mieux à la fiche de poste. Mais d’où viennent le langage, la fréquence et le degré d’autonomie ?

Vous allez préparer un dossier de compétences avec Roo en vous appuyant sur deux textes courts. La mission aide à choisir ce qu’il est utile de raconter. Pour chacune des précisions que vous conserverez, il faudra retrouver une trace dans le profil.

## 1. Contexte et Objectif

La capacité à présenter un profil de consultant qui correspond parfaitement aux attentes d'un client est un avantage concurrentiel majeur. Cet atelier se concentre sur la **génération d'un Dossier de Compétences (DC) personnalisé** en combinant les informations d'un consultant avec les exigences d'une fiche de poste spécifique.

L'objectif est d'apprendre à préparer et structurer des données pour ensuite utiliser un modèle de langage (LLM) afin de générer un DC pertinent et sur mesure. Cet exercice met l'accent sur la préparation des données en amont de l'interaction avec le LLM.

## 2. Description de l'Exercice

Votre mission consiste à utiliser deux sources de données pour préparer la génération d'un DC :

1.  **Choisir un profil de consultant :**
    *   Le fichier [`Base consultants.csv`](../data_metier_csv/Base%20consultants.csv) contient une liste de profils de consultants avec leurs compétences et expériences.
    *   Vous devrez sélectionner **un** consultant dans cette base.

2.  **Choisir une fiche de poste :**
    *   Le fichier [`Fiches de poste client.csv`](../data_metier_csv/Fiches%20de%20poste%20client.csv) décrit les besoins et les attendus pour différents postes chez nos clients.
    *   Vous devrez sélectionner **une** fiche de poste pertinente.

3.  **Préparer les données pour le LLM :**
    *   L'objectif final est de fournir au LLM le profil du consultant et la fiche de poste afin qu'il génère un DC qui met en valeur les compétences du consultant en réponse aux besoins du client.

## 3. Le Script d'Aide à la Préparation

Le script [`preparer_donnees.py`](preparer_donnees.py) charge les deux CSV avec pandas (`Nom` et `Poste` pour la base consultants, `Titre` pour les fiches de poste), demande le consultant puis la fiche de poste, et affiche les deux sélections. La base consultants contient 55 profils, les fiches de poste 40 offres : le choix se fait par le **numéro de ligne** (à partir de 0) ou par le **nom** du consultant / le **titre** de la fiche.

### Exemple reproductible avec des données fictives

Dans un dossier de travail séparé, copiez le script dans `03-generation-dc/` et créez les deux fichiers ci-dessous dans le dossier voisin `data_metier_csv/`, sans modifier les CSV du dépôt.

`Base consultants.csv` :

```csv
Nom,Poste,Expériences clés,Compétences
A,Études,Requêtes sur une base,Python et Agile
```

`Fiches de poste client.csv` :

```csv
Titre,Description brute,Secteur,Compétences clés
Observatoire,Analyser avec Python,Data,Python et SQL
```

Avec pandas installé, lancez `python 03-generation-dc/preparer_donnees.py` depuis ce dossier de travail. Saisissez `0` pour choisir la première ligne de la base consultants et `0` pour la première fiche de poste (la numérotation des lignes commence à 0). La sortie affiche notamment `Requêtes sur une base` et `Observatoire`.

Fournissez les deux sélections au LLM en distinguant les expériences attestées des compétences demandées. Par exemple, la fiche demande SQL, mais le profil ne précise pas le langage utilisé pour les requêtes : le dossier ne doit pas présenter une expérience SQL comme acquise.

## 4. Livrables Attendus

-   Une **discussion avec un LLM** où vous lui fournissez le profil et la fiche de poste, et où vous l'amenez à générer un DC de qualité.
-   Le **Dossier de Compétences final** généré par le LLM, au format Markdown.

Bonne génération !

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour travailler la rédaction**, partez des deux fiches fictives de la section Installation.
- **Pour essayer le préparateur**, distinguez l’index du profil de l’identifiant du poste.
- **Pour relire le dossier**, remontez de chaque phrase au champ qui la justifie.

## Parcours principal — Découverte

| Étape | Support | Ce qu'on y apprend | Document produit |
|---|---|---|---|
| Choisir les faits | [Exercice de comparaison](../01-matching-cv/README.md) | Distinguer une expérience rapportée d’une compétence demandée. | Deux extraits annotés. |
| Préparer les entrées | [Programme de sélection](preparer_donnees.py) | Identifier les colonnes attendues et vérifier la paire affichée. | Un profil et une fiche de poste. |
| Rédiger | [Guide de conversation avec Roo](../../01-decouverte/demo-1-conversation/README.md) | Donner une limite précise à la reformulation. | Un premier dossier Markdown. |
| Relire | [Exemple du corrigé](../../Corrections/ateliers-avances/03-generation-dc/dossier_competences_genere.md) | Examiner ce qui fonde une affirmation dans chaque rubrique. | Le dossier révisé et le dialogue de travail. |

### Mettre la mission et le profil sur deux colonnes

La mission demande d’analyser des relevés avec Python et SQL. Le profil mentionne Python et une expérience de rédaction de requêtes. En regard de SQL, inscrivez la question que vous poseriez pour savoir comment ces requêtes ont été écrites.

> Prépare un dossier Markdown pour cette mission fictive. Commence par un court résumé, associe chaque besoin à un extrait du profil, puis développe une expérience pertinente. Regroupe les précisions manquantes sous forme de questions. N’attribue au profil aucun outil sur la seule foi de la fiche de poste.

Relisez d’abord les verbes. « Participer », « concevoir » et « piloter » donnent des images différentes du travail accompli. Faites justifier tout changement de responsabilité suggéré par le brouillon.

## Approfondissements — Reprendre une phrase après vérification

Dans le brouillon, surlignez les outils, les durées, les résultats chiffrés et les marques d’autonomie. Pour chacun, notez en marge l’extrait d’origine. Retirez les coordonnées et toute information inutile avant de partager un exemple ou une conversation.

Ajoutez ensuite à l’expérience fictive la précision « requêtes écrites en SQL ». Demandez une nouvelle version. Quelles phrases pouvez-vous désormais garder ? Pourquoi la périodicité mensuelle et l’autonomie restent-elles à confirmer ?

Livrez le dossier révisé et la discussion sur les fiches fictives. Faites apparaître au moins une correction dont le lecteur puisse retrouver la raison.

## Pour aller plus loin — Recherche

Essayez deux consignes sur la même paire de fiches. L’une demande directement le dossier, l’autre exige d’abord une table de citations. Comparez les précisions injustifiées et les expériences utiles oubliées. Laquelle des deux méthodes facilite le travail de relecture ?

## Ressources — Tous niveaux

- [Comparer une sélection manuelle et une production par lots](../../Corrections/ateliers-avances/03-generation-dc/README.md)
- [Contrôler une synthèse à partir des passages sources](../../05-projets-avances/analyse-documents/README.md)
