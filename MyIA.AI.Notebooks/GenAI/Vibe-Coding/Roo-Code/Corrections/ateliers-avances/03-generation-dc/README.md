# Corrigé du dossier de compétences — Six demandes, combien de fichiers ?

[↑ Roo Code](../../../README.md) · [Retrouver l’énoncé](../../../ateliers-avances/03-generation-dc/README.md) · [← Vérifier les résultats d’une analyse](../02-analyse-marche/README.md)

Deux profils fictifs et trois missions donnent six paires à examiner. La console pourrait annoncer six succès alors que le dossier de sortie ne contient que quatre fichiers distincts. Pour comprendre comment cela peut arriver, il suffit d’un point d’exclamation.

L’[atelier](../../../ateliers-avances/03-generation-dc/README.md) vous a fait relire les affirmations d’un dossier. Le corrigé change d’échelle. Vous devez pouvoir rattacher chaque texte à la bonne paire de fiches, y compris si le programme reprend un travail interrompu.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour relire un dossier**, examinez l’exemple en Markdown et recherchez les pièces nécessaires pour le vérifier.
- **Pour comprendre le traitement par lots**, construisez les noms de fichiers avant toute génération.
- **Pour contrôler une reprise**, comptez séparément les paires demandées, les fichiers préexistants et les textes écrits pendant l’essai.

## Parcours principal — Découverte

| Étape | Support | Ce qu'on y apprend | Point de contrôle |
|---|---|---|---|
| Sélectionner une paire | [Préparateur](preparer_donnees.py) | Distinguer une sélection dans le terminal d’un appel au modèle. | Les deux lignes retenues. |
| Examiner un texte | [Exemple de dossier](dossier_competences_genere.md) | Retrouver la place des exigences et des expériences. | Les affirmations dont la source manque. |
| Prévoir les sorties | [Plan](plan.md) et [générateur](generation_dc.py) | Suivre la formation des paires et leur répartition en lots. | Un nom de fichier par paire. |
| Reprendre le travail | [Fonction de génération](generation_dc.py) | Interpréter le retour de la fonction quand le fichier existe. | Les pièces à relire avant de réutiliser un résultat. |

### Lire un dossier avant de lancer une série

Dans l’exemple, choisissez une phrase du résumé et cherchez comment le tableau d’adéquation et les expériences la précisent. Le même fait répété dans plusieurs rubriques reste une seule affirmation. Pour le contrôler, il faudrait retrouver la fiche source et la consigne de rédaction. Le texte livré seul ne permet pas de reconstituer cet échange.

### Six paires pour quatre noms de fichier

Le générateur associe chaque profil à chaque poste et distribue les paires par lots de 25. Essayez avec A et B pour les profils et « Études », « SQL », « SQL! » pour les titres de poste. Les six paires tiennent dans un seul lot.

La fonction `slugify` passe le texte en minuscules, remplace les espaces par des traits de soulignement et enlève certains signes. Pour A, les deux derniers titres conduisent au même nom, `DC_a_pour_sql.md`. La même collision se produit pour B. Vous n’avez donc que quatre chemins distincts.

## Installation — Vérifier les chemins hors ligne

Ce petit essai reprend la règle de nommage du [générateur](generation_dc.py). Il utilise uniquement Python, sans appel au modèle ni écriture de fichier.

```python
from collections import Counter
from itertools import product

def slugify(texte):
    texte = texte.lower().replace(" ", "_")
    return "".join(c for c in texte if c.isalnum() or c in "_-")

paires = list(product(["A", "B"], ["Études", "SQL", "SQL!"]))
noms = Counter(
    f"DC_{slugify(profil)}_pour_{slugify(poste)}.md"
    for profil, poste in paires
)
assert len(paires) == 6 and len(noms) == 4
print([nom for nom, nombre in noms.items() if nombre > 1])
```

Pour une sélection interactive, suivez [l’essai de l’énoncé](../../../ateliers-avances/03-generation-dc/README.md). Le préparateur cherche ses CSV dans `../data_metier_csv/` à partir du script. Le générateur part du répertoire courant et vise `ateliers/data_metier_csv/`. Il lit notamment `Nom`, `Poste` et `Titre`, qui diffèrent des en-têtes attendus par le préparateur.

Pour une génération réelle, il faudrait aussi vérifier les dépendances, le service de conversation configuré et la destination des données. Le plan et le programme décrivent des configurations différentes. Les fichiers produits vont sous `corriges/03-generation-dc/output/` à partir du répertoire de lancement.

## Approfondissements — Relire le compteur de succès

Si le chemin existe déjà, `generer_un_dc` renvoie ce chemin sans écrire de texte. Après les appels concurrents, le programme compte chaque retour différent de `None` comme un succès. Imaginez les quatre fichiers déjà présents avant la reprise. Quel nombre la console annonce-t-elle pour les six demandes ? Combien de textes nouveaux avez-vous obtenus ?

Sur un dossier vide, deux appels concurrents peuvent aussi constater l’absence du même fichier avant la première écriture. Préparez une liste des destinations uniques avant de lancer le lot. Gardez pour chaque paire des identifiants stables, la version des pièces et un état qui distingue création, réutilisation et erreur.

## Pour aller plus loin — Recherche

Modifiez la description d’une mission sans toucher à son titre. Comment décider si un ancien dossier peut encore servir ? Proposez un essai qui distingue un texte devenu périmé, une collision de noms et une reprise légitime.

## Ressources — Tous niveaux

- [Profils et fiches du dossier commun](../../../ateliers-avances/data_metier_csv/)
- [Comparer les identifiants employés par deux méthodes de recherche](../01-matching-cv/README.md)
- [Contrôler l’ordre des actions d’une automatisation](../../../05-projets-avances/integration-outils/README.md)
