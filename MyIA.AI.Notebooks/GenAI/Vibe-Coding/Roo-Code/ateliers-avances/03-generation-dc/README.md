# Rédiger un dossier de compétences — Jusqu’où peut-on préciser une expérience ?

[↑ Roo Code](../../README.md) · [← Lire le marché](../02-analyse-marche/README.md) · [Examiner le corrigé →](../../Corrections/ateliers-avances/03-generation-dc/README.md)

« Écrire les requêtes de l’observatoire » devient « concevoir en autonomie les requêtes SQL du relevé mensuel ». La seconde phrase répond mieux à la fiche de poste. Mais d’où viennent le langage, la fréquence et le degré d’autonomie ?

Vous allez préparer un dossier de compétences avec Roo en vous appuyant sur deux textes courts. La mission aide à choisir ce qu’il est utile de raconter. Pour chacune des précisions que vous conserverez, il faudra retrouver une trace dans le profil.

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

## Installation — Préparer deux petits fichiers compatibles

Le [fichier de profils](../data_metier_csv/Base%20consultants.csv) utilise `Nom` et `Poste`. Le préparateur cherche `Nom du consultant` et `Titre du profil`. De même, les [fiches de poste](../data_metier_csv/Fiches%20de%20poste%20client.csv) ont un champ `Titre`, tandis que le script attend `ID de la fiche` et `Titre du poste`. Avec les en-têtes fournis, pandas signale une erreur `KeyError` dès l’affichage des profils.

Pour faire l’essai sans toucher aux originaux, créez un répertoire vide contenant deux dossiers voisins. Placez une copie de `preparer_donnees.py` dans `03-generation-dc/` et enregistrez les deux fichiers UTF-8 suivants dans `data_metier_csv/`.

**Base consultants.csv**

```csv
Nom du consultant,Titre du profil,Expériences clés,Compétences
A,Études,Requêtes sur une base,Python et Agile
```

**Fiches de poste client.csv**

```csv
ID de la fiche,Titre du poste,Description brute,Compétences clés
17,Observatoire,Analyser avec Python,Python et SQL
```

Depuis le répertoire d’essai, avec Python et pandas, lancez la commande suivante.

```bash
python 03-generation-dc/preparer_donnees.py
```

Saisissez `0` pour sélectionner la première ligne des profils, puis `17` pour retrouver la fiche de l’observatoire. Le script affiche les deux lignes complètes et s’arrête. Vous pouvez maintenant donner les extraits fictifs à Roo et conserver le dossier dans un fichier Markdown distinct.

## Approfondissements — Reprendre une phrase après vérification

Dans le brouillon, surlignez les outils, les durées, les résultats chiffrés et les marques d’autonomie. Pour chacun, notez en marge l’extrait d’origine. Retirez les coordonnées et toute information inutile avant de partager un exemple ou une conversation.

Ajoutez ensuite à l’expérience fictive la précision « requêtes écrites en SQL ». Demandez une nouvelle version. Quelles phrases pouvez-vous désormais garder ? Pourquoi la périodicité mensuelle et l’autonomie restent-elles à confirmer ?

Livrez le dossier révisé et la discussion sur les fiches fictives. Faites apparaître au moins une correction dont le lecteur puisse retrouver la raison.

## Pour aller plus loin — Recherche

Essayez deux consignes sur la même paire de fiches. L’une demande directement le dossier, l’autre exige d’abord une table de citations. Comparez les précisions injustifiées et les expériences utiles oubliées. Laquelle des deux méthodes facilite le travail de relecture ?

## Ressources — Tous niveaux

- [Comparer une sélection manuelle et une production par lots](../../Corrections/ateliers-avances/03-generation-dc/README.md)
- [Contrôler une synthèse à partir des passages sources](../../05-projets-avances/analyse-documents/README.md)
