# Gestion de fichiers avec Quickfiles — Quelle occurrence garder ?

[← Orchestration des tâches](../README.md) · [Exemples Quickfiles](exemples-quickfiles.md) · [Scripts multiplateformes →](../scripts-multiplateforme/README.md)

La conférence change de salle. Votre recherche retrouve « salle A » dans le programme, l’invitation et le compte rendu de l’an dernier. Si vous remplacez partout A par B, vos visiteurs trouveront la bonne porte. Les archives, elles, raconteront un événement qui n’a jamais eu lieu.

Avec Roo et les outils Quickfiles, vous allez préparer une modification portant sur plusieurs fichiers. Pour savoir si l’opération a réussi, vous aurez besoin de retrouver **une occurrence de l’ancien texte** après la correction.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour découvrir les commandes**, préparez [trois documents d’essai](#installation--trois-fichiers-jetables) et parcourez [la liste des opérations](#parcours-principal--découverte).
- **Pour éprouver un changement**, [prévoyez la différence](#approfondissements--vérifier-ce-qui-doit-rester) avant de toucher au texte.
- **Pour préparer une migration**, examinez [le cas des documents plus longs](#pour-aller-plus-loin--recherche) et cherchez ce qui pourrait échapper à la relecture.

## Parcours principal — Découverte

Quickfiles est un serveur d’outils présenté dans ce module. Un client compatible peut lui adresser des requêtes au moyen du protocole MCP. Le [recueil d’exemples](exemples-quickfiles.md) donne les noms et les arguments employés dans les exercices. Avant d’envoyer une requête, comparez-les aux opérations que votre installation expose réellement.

| Étape | Outil illustré | Ce qu'on y apprend |
|---|---|---|
| Délimiter le dossier | `list_directory_contents` | Vérifier les chemins et les extensions concernés |
| Repérer les titres | `extract_markdown_structure` | Distinguer une invitation d’un document historique |
| Chercher en contexte | `search_in_files` | Lire la ligne qui précède une occurrence |
| Comparer les documents | `read_multiple_files` | Vérifier le sens d’une mention dans chaque fichier |
| Préparer un remplacement | `search_and_replace` | Examiner les différences proposées avant écriture |
| Appliquer des corrections distinctes | `edit_multiple_files` | Adapter chaque changement à la phrase qui le contient |

Le recueil illustre aussi `delete_files`. Une suppression n’a aucune place dans cet exercice. L’archive est précisément le document qui vous permettra de juger la portée de l’intervention.

### Demander un inventaire avant toute modification

> Dans le seul dossier `atelier-docs`, liste les fichiers Markdown. Pour chacun, relève son premier titre et les lignes contenant « salle A ». Classe les mentions selon qu’elles concernent l’événement à venir ou une édition passée. Rends le tableau sans modifier les fichiers.

Le mode Orchestrator peut confier le relevé des mentions et la lecture des titres à deux tâches différentes. Rapprochez les réponses par chemin de fichier. Une liste de trois occurrences sans leur provenance vous obligerait à reprendre la lecture depuis le début.

### Lire les arguments d’une recherche

Voici une adaptation des arguments de `search_in_files` dans le guide. Elle demande une recherche littérale et une ligne de contexte. Le client fournit séparément le nom de l’outil et le serveur auquel la demande est destinée.

```json
{
  "paths": [
    "atelier-docs"
  ],
  "pattern": "salle A",
  "use_regex": false,
  "context_lines": 1,
  "file_pattern": "*.md"
}
```

Trois fichiers devraient ressortir. Sur des documents aussi courts, la ligne qui précède l’expression est le titre. Dans le fichier d’archives, la mention « Édition passée » donne une bonne raison de conserver le texte. Si votre résultat ne montre que les lignes trouvées, ouvrez les fichiers concernés avant de décider.

## Installation — Trois fichiers jetables

Travaillez dans un répertoire neuf. Pour créer les exemples à la main, recopiez les titres et les phrases du bloc ci-dessous dans les trois fichiers indiqués. Avec Python 3, vous pouvez aussi enregistrer ce bloc dans `preparer.py` et lancer `python preparer.py` depuis ce répertoire.

```python
from pathlib import Path

dossier = Path("atelier-docs")
dossier.mkdir()
for nom, contenu in {
    "programme.md": "# Programme\nAccueil en salle A\n",
    "invitation.md": "# Invitation\nRendez-vous en salle A\n",
    "archives.md": "# Édition passée\nLieu du précédent atelier, salle A\n",
}.items():
    (dossier / nom).write_text(contenu, encoding="utf-8")
```

Le programme s’arrête si `atelier-docs` existe déjà. Vous pouvez faire toute la comparaison dans un éditeur de texte. Pour utiliser Quickfiles dans Roo Code, il vous faut en plus un serveur configuré, autorisé à lire le seul dossier d’essai. Ce répertoire de cours fournit des exemples de requêtes. Le serveur et sa configuration dépendent de votre environnement.

## Approfondissements — Vérifier ce qui doit rester

Sur le papier, écrivez les trois lignes que vous souhaitez relire après le changement.

| Document | Phrase attendue |
|---|---|
| `programme.md` | Accueil en salle B |
| `invitation.md` | Rendez-vous en salle B |
| `archives.md` | Lieu du précédent atelier, salle A |

Dans le recueil, cherchez l’exemple de remplacement d’imports avec `"preview": true`. Si le serveur propose cette option, demandez la prévisualisation d’un remplacement de `salle A` par `salle B` dans les deux fichiers actifs nommément désignés. Vérifiez que le serveur accepte la sélection par fichier et confirmez que le contenu sur disque est encore intact. À défaut de prévisualisation, examinez les modifications proposées dans l’éditeur sur une copie de travail.

Si vous retrouvez l’archive dans les fichiers à modifier, arrêtez-vous à l’aperçu. Resserrez la sélection. Appliquez ensuite les deux modifications prévues aux seuls documents d’essai. Relisez chaque fichier, y compris les titres. Une nouvelle recherche doit retrouver deux mentions de `salle B` et une de `salle A`.

Ces deux totaux suffisent-ils ? Imaginez que la salle ait changé dans le programme et dans l’archive, mais que l’invitation soit restée intacte. Vous obtiendriez les mêmes nombres. Le tableau des phrases attendues permet de détecter cette erreur.

## Pour aller plus loin — Recherche

Dans une documentation plus longue, un titre peut servir de lien depuis un autre fichier. Servez-vous de l’extraction de structure pour repérer les titres, puis recherchez les références avant de les renommer. Si l’outil coupe une réponse volumineuse, notez les plages effectivement lues et demandez les passages manquants. Vérifiez les fichiers binaires avec un outil adapté à leur format.

Pour la [tâche 4](../taches-demo.md), proposez une structure de dossiers, une règle de nommage et une politique de versions et d’archives. Montrez comment un nouvel arrivant retrouverait le programme courant sans risque de diffuser celui de l’année précédente.

## Ressources — Tous niveaux

- [Exemples Quickfiles](exemples-quickfiles.md) pour passer du relevé de mentions à la mise à jour de plusieurs documents.
- [Planification d’un événement](../demo-1-planification/README.md) pour retrouver les décisions dont dépendent les fichiers à corriger.
- [Scripts multiplateformes](../scripts-multiplateforme/README.md) pour contrôler les effets d’un classement sur les fichiers eux-mêmes.
