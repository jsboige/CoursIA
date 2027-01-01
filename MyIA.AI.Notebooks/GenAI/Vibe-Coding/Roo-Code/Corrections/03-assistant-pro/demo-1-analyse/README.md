# Demo 1: Analyse de Données Scriptée et Reproductible

[← Énoncé de la démonstration](../../../03-assistant-pro/demo-1-analyse/README.md) · [Données](ressources/exemple-donnees-ventes.csv) · [Rapport](rapport_analyse.md)

Vous avez trouvé la meilleure période de vente. Son chiffre d’affaires atteint 1 582 000 €. Il vous reste à inscrire le nom du mois dans le rapport. Ouvrez la première colonne du fichier. Que faudrait-il savoir de plus pour choisir entre octobre, novembre et décembre ?

C’est une des réponses que l’on attend d’une analyse reproductible. Les totaux doivent résister à une seconde exécution, mais l’analyste doit aussi pouvoir expliquer pourquoi une question apparemment simple reste ouverte. Ce dossier vous permet de reprendre le travail depuis le [script PowerShell](generer_analyse.ps1) et de relire le rapport à la lumière du calcul.

Cette démo vous guide dans l'utilisation de Roo pour effectuer une analyse de données reproductible en créant un script d'analyse et un rapport basé sur ses résultats.

## Objectif

Apprendre à utiliser Roo pour :
- **Créer un script d'analyse** (Python ou PowerShell) pour traiter un ensemble de données.
- **Générer des résultats** (fichiers CSV, graphiques) à partir du script.
- **Rédiger un rapport d'analyse** (`rapport_analyse.md`) qui interprète les résultats produits par le script.

## Contexte

Vous êtes analyste de données. Votre mission est d'analyser le fichier `ressources/exemple-donnees-ventes.csv` pour en extraire des informations clés. Votre analyse doit être **reproductible**, ce qui signifie que n'importe quel membre de votre équipe doit pouvoir exécuter votre script et obtenir les mêmes résultats.

## Instructions

### Étape 1 : Création du Script d'Analyse

1.  **Créez un nouveau fichier** pour votre script (par exemple, `analyse_ventes.py` ou `analyse_ventes.ps1`).
2.  **Demandez à Roo de vous aider à écrire le code** pour :
    *   Charger le fichier `ressources/exemple-donnees-ventes.csv`.
    *   Calculer des statistiques descriptives de base (moyenne, médiane, total des ventes).
    *   Identifier le produit le plus vendu en unités, puis le produit au chiffre d'affaires le plus élevé.
    *   Identifier le trimestre avec le chiffre d'affaires le plus élevé : le CSV fournit `Trimestre`, pas de date ni de mois.
    *   *Optionnel :* Générer un graphique des ventes par trimestre et le sauvegarder en tant qu'image. Pour reprendre l'exercice par mois, utilisez un autre fichier qui donne au moins le mois de chaque vente.
3.  Assurez-vous que votre script **affiche clairement les résultats** dans la console ou les sauvegarde dans un fichier texte.

### Étape 2 : Rédaction du Rapport d'Analyse

1.  **Exécutez votre script** et copiez les résultats qu'il génère.
2.  **Créez un fichier `rapport_analyse.md`**.
3.  Dans ce rapport, **présentez les résultats obtenus** à l'étape précédente.
4.  **Demandez à Roo de vous aider à interpréter ces résultats** et à rédiger des conclusions claires et concises. Le rapport doit expliquer ce que signifient les chiffres (par exemple, "Le produit X est le plus performant, ce qui suggère une forte demande client pour cette catégorie.").

## Livrables Attendus

1.  **Le script d'analyse** (ex: `analyse_ventes.py`).
2.  **Le rapport d'analyse** (`rapport_analyse.md`) contenant l'interprétation des résultats générés par le script.

## Fonctionnalités Mises en Avant

-   **Génération de code**: Utiliser l'IA pour écrire des scripts d'analyse fonctionnels.
-   **Analyse de données reproductible**: Créer des solutions qui peuvent être vérifiées et réutilisées.
-   **Interprétation assistée par IA**: Transformer des données brutes en insights métier pertinents.
-   **Génération de rapports**: Structurer une analyse dans un document clair et professionnel.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour comparer vos résultats**, ouvrez le [parcours](#parcours-principal--découverte) après avoir essayé de résoudre l’exercice.
- **Pour refaire les calculs**, préparez [une copie du corrigé](#installation--retrouver-le-fichier-de-ventes), puis comparez PowerShell et [le contrôle en Python](#approfondissements--une-seconde-lecture-des-chiffres).
- **Pour discuter les conclusions**, retenez [une recommandation du rapport](#pour-aller-plus-loin--recherche) et cherchez les données qui permettraient de la défendre.

## Parcours principal — Découverte

Une ligne du CSV rassemble les résultats d’un produit pour une région et un trimestre. La première associe `Produit1` au Nord sur `2023-Q1`. La colonne `Ventes` indique 125 000, tandis que `Unites` indique 500. Décider quelle colonne additionner est déjà une façon de répondre à la question « quel produit se vend le mieux ? ».

| Étape | Observation à vérifier | Ce qu'on y apprend |
|---|---|---|
| Identifier la période | De `2023-Q1` à `2024-Q1` | Formuler une conclusion à la précision du calendrier fourni |
| Lire le total | 7 443 000 € et 27 057 unités | Séparer le chiffre d’affaires du volume vendu |
| Regrouper par produit | `Produit1` atteint 2 740 000 € et 10 960 unités | Vérifier les deux classements avant de désigner un premier |
| Changer de regroupement | Le total général reste identique | Détecter un oubli ou un double comptage |
| Rédiger | Associer une phrase à un résultat | Distinguer une période record de son explication |

### Un résultat que l’on peut défendre

Dans la troisième section du [rapport](rapport_analyse.md), le quatrième trimestre 2023 arrive en tête des cinq trimestres observés, avec 1 582 000 € et 5 755 unités. Le trimestre suivant atteint 1 523 000 €. Il existe plusieurs façons de répartir les 1 582 000 € entre les trois derniers mois de 2023. Un octobre exceptionnel et un décembre exceptionnel pourraient donner exactement le même total.

Demandez à Roo de proposer deux répartitions qui illustrent ce point. Inscrivez-les à part sous la mention « hypothèses ». Même en connaissant le meilleur mois de ce trimestre, il vous manquerait les totaux mensuels des quatre autres trimestres pour désigner le meilleur mois de toute la période.

### Lire le calcul avant la conclusion

Le script importe le CSV, convertit les montants et les quantités en nombres, puis calcule les sommes par produit, trimestre, région et catégorie. Il écrit ses tableaux dans la console. Le fichier `rapport_analyse.md` est une interprétation rédigée séparément. Une nouvelle exécution du script ne mettra pas ses paragraphes à jour.

## Installation — Retrouver le fichier de ventes

Copiez `generer_analyse.ps1` et le dossier `ressources/` dans un répertoire d’essai neuf. Le script fourni cherche le CSV sous un ancien chemin qui commence par `ateliers/demo-roo-code/`. Dans **votre copie du script**, remplacez la ligne qui définit `$dataPath` par celle-ci.

```powershell
$dataPath = Join-Path $PSScriptRoot 'ressources/exemple-donnees-ventes.csv'
```

`$PSScriptRoot` désigne le répertoire du script. Le chemin du CSV reste donc valable si vous lancez le fichier depuis un autre répertoire. Depuis le dossier d’essai, avec PowerShell 7 installé, exécutez la copie après relecture.

```powershell
pwsh -NoProfile -File ./generer_analyse.ps1
```

Suivant la configuration régionale de la machine, une même somme peut s’afficher avec des séparateurs différents. Comparez les valeurs et leurs unités. Si vous préférez Python, le calcul suivant lit directement le même CSV.

## Approfondissements — Une seconde lecture des chiffres

L’énoncé demande aussi une moyenne et une médiane. Le script PowerShell s’en tient aux sommes. Voici un contrôle indépendant qui complète ces deux indicateurs. Enregistrez-le dans `controle.py` à côté de `ressources/` et lancez `python controle.py` depuis ce dossier. La bibliothèque standard de Python 3 suffit.

```python
import csv
from collections import Counter
from statistics import mean, median

with open("ressources/exemple-donnees-ventes.csv", encoding="utf-8-sig", newline="") as f:
    lignes = list(csv.DictReader(f))

ventes = [int(ligne["Ventes"]) for ligne in lignes]
print(len(ventes), sum(ventes), mean(ventes), median(ventes))
print(sum(int(ligne["Unites"]) for ligne in lignes))

for cle in ("Produit", "Trimestre", "Region", "Categorie"):
    totaux = Counter()
    for ligne in lignes:
        totaux[ligne[cle]] += int(ligne["Ventes"])
    assert sum(totaux.values()) == sum(ventes)
    print(cle, totaux.most_common(1)[0])
```

Sur l’ensemble du fichier, la moyenne atteint **74 430 € par ligne**. La médiane est **71 500 €**. Le fichier regroupe déjà les ventes. Pour parler de panier moyen, il faudrait connaître le nombre de transactions, ce que le nombre d’unités ne donne pas.

Vérifiez les deux derniers regroupements dans le rapport. Le Nord arrive en tête avec 1 783 000 €. La catégorie A représente 4 937 000 €. Ces sommes se recouvrent en partie, puisque les ventes de la catégorie A réalisées dans le Nord contribuent aux deux tableaux. Si vous les additionniez, quelles lignes compteriez-vous deux fois ?

## Pour aller plus loin — Recherche

Le rapport évoque les fêtes ou des promotions pour expliquer le quatrième trimestre. Il propose également de développer la région Centre. Confiez à Roo une relecture ciblée.

> Pour chacune de ces propositions, retrouve le résultat observé, formule une autre explication compatible avec les mêmes chiffres et indique quelle donnée départagerait les deux explications. Laisse les tableaux inchangés.

Une série couvrant plusieurs fins d’année aiderait à étudier la saisonnalité. Un calendrier des opérations commerciales aiderait à examiner l’hypothèse des promotions. Le potentiel de la région Centre demanderait aussi de connaître la taille du marché accessible. Son chiffre d’affaires plus faible ne suffit pas à le mesurer.

Livrez votre script, sa commande d’exécution et un rapport court. Si vous ajoutez un graphique, choisissez un point par trimestre et conservez les libellés de période. Terminez par une question pour laquelle vous demanderiez un autre fichier.

## Ressources — Tous niveaux

- [Rapport d’analyse](rapport_analyse.md) et [script d’origine](generer_analyse.ps1) pour remonter de l’interprétation au calcul.
- [Guide d’analyse des données](../../../03-assistant-pro/demo-1-analyse/ressources/guide-analyse-donnees.md) pour concevoir un contrôle complémentaire.
- [Analyse des ventes par date](../../../03-assistant-pro/analyse-donnees/README.md) pour étudier un autre CSV où les catégories observées changent selon le mois.
