# Atelier 3 : Génération de Dossiers de Compétences (DC) sur Mesure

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

Le script [`preparer_donnees.py`](preparer_donnees.py) charge les deux CSV avec pandas, demande un indice de ligne pour le consultant et un identifiant pour la fiche de poste, puis affiche les deux sélections. Les CSV fournis servent à l'exercice de sélection, mais ne sont pas directement compatibles avec le script : la base contient `Nom` et `Poste` au lieu de `Nom du consultant` et `Titre du profil`, et les fiches contiennent `Titre` sans les colonnes `ID de la fiche` et `Titre du poste`. Le script s'arrête sur une `KeyError` avant la sélection.

### Exemple reproductible avec des données fictives

Dans un dossier de travail séparé, copiez le script dans `03-generation-dc/` et créez les deux fichiers ci-dessous dans le dossier voisin `data_metier_csv/`, sans modifier les CSV du dépôt.

`Base consultants.csv` :

```csv
Nom du consultant,Titre du profil,Expériences clés,Compétences
A,Études,Requêtes sur une base,Python et Agile
```

`Fiches de poste client.csv` :

```csv
ID de la fiche,Titre du poste,Description brute,Compétences clés
17,Observatoire,Analyser avec Python,Python et SQL
```

Avec pandas installé, lancez `python 03-generation-dc/preparer_donnees.py` depuis ce dossier de travail. Saisissez `0` pour choisir la première ligne et `17` pour la fiche. La sortie affiche notamment `Requêtes sur une base` et `Observatoire`.

Fournissez les deux sélections au LLM en distinguant les expériences attestées des compétences demandées. Par exemple, la fiche demande SQL, mais le profil ne précise pas le langage utilisé pour les requêtes : le dossier ne doit pas présenter une expérience SQL comme acquise.

## 4. Livrables Attendus

-   Une **discussion avec un LLM** où vous lui fournissez le profil et la fiche de poste, et où vous l'amenez à générer un DC de qualité.
-   Le **Dossier de Compétences final** généré par le LLM, au format Markdown.

Bonne génération !