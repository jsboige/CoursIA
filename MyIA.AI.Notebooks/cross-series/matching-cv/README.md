# Rapprocher des profils et des postes — qui reste sans affectation ?

[↑ Ateliers transversaux](../README.md) · [Exercice initial](../../GenAI/Vibe-Coding/Roo-Code/ateliers-avances/01-matching-cv/README.md) · [Théorie des jeux](../../GameTheory/README.md)

Deux postes, deux profils. Le poste X demande SQL, Python et Linux. Le poste Y demande R et Git. A maîtrise les cinq compétences, B connaît SQL et Python. Pour X, le premier choix semble évident. **Si A prend X, qui peut encore occuper Y ?**

L’application permet de séparer trois questions. Comment mesure-t-on la proximité entre un profil et un poste ? Comment décide-t-on des affectations quand plusieurs postes convoitent la même personne ? Comment décrire les écarts entre les groupes que cette règle retient ?

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Commencez par [calculer les quatre scores](#compter-les-compétences-communes). Pour essayer le jeu du cours sans clé, [lancez le rapport local](#mesurer-qui-est-retenu). Pour étudier l’effet de la règle de décision, [comparez les deux affectations sémantiques](#changer-de-règle-à-proximités-fixées).

## Compter les compétences communes

| Couple | Compétences communes | Score | Ce qu'on y apprend |
|---|---|---|---|
| A et X | SQL, Python, Linux | 3 | Ce couple arrive en tête et mobilise les deux partenaires. |
| A et Y | R, Git | 2 | Y perd son seul profil compatible dès le premier choix. |
| B et X | SQL, Python | 2 | B aurait pu occuper X si A avait pris Y. |
| B et Y | Aucune | 0 | Le programme écarte ce couple. |

Ce tableau détaille l'exemple présenté en tête de cette page : les deux postes X et Y et les deux profils A et B.

Le [calcul simple](app/simple_matching.py) sépare les compétences sur les virgules, retire les espaces aux extrémités et passe en minuscules. Il compte les éléments communs aux deux ensembles. Il n’apprend aucun poids et ne reconnaît aucun synonyme.

Le programme parcourt les scores positifs par ordre décroissant. À égalité, il trie par identifiant de poste puis de profil. Il accepte un couple si les deux partenaires sont encore libres. Ce choix **glouton** donne ici une seule affectation de score 3. En réservant A pour Y, on obtiendrait deux affectations et un total de 4. Quelle grandeur voudriez-vous maximiser avant de choisir une méthode ?

## Mesurer qui est retenu

Depuis ce dossier, avec Python et `pandas`, lancez le [rapport d’équité](scripts/fairness_report.py) sur les [profils](data/consultants.csv) et les [postes](data/fiches_de_poste.csv) du cours.

```bash
python scripts/fairness_report.py
```

La [mesure du 3 décembre 2026](docs/FAIRNESS.md) retient 27 profils sur 55 pour 40 postes avec la seule règle simple. Le rapport divise le plus faible taux de sélection par le plus élevé parmi les groupes d’au moins cinq personnes. Par ancienneté, on passe de 14 sur 33 à 6 sur 9, soit un rapport de **0,636**. Par localisation, il vaut **0,865**. Seul le premier passe sous le seuil d’alerte de 0,8.

Regardez les intervalles de confiance à 95 % et les effectifs avant d’interpréter l’écart. Deux graphies d’un même niveau d’expérience séparent artificiellement deux profils des onze autres. Le [module de calcul](app/fairness.py) montre l’effet du regroupement. Des compétences déclarées peuvent être corrélées à l’expérience ou à la localisation même si ces deux attributs sont absents du score. Les ratios seuls ne suffisent à établir ni l’équité ni une discrimination.

Pour refaire cet audit pas à pas, avec les intervalles de confiance et trois exercices, ouvrez le carnet [Matching-CV-01-Équité-Sous-Groupes-Python](Matching-CV-01-Equite-Sous-Groupes-Python.ipynb) · [jumeau C#](Matching-CV-01-Equite-Sous-Groupes-CSharp.ipynb). Le parcours métier qui l’encadre est [Matching RH équitable](../../../docs/curriculum/matching-rh.md).

## Approfondissements — Licence et Master

### Changer de règle à proximités fixées

Dans les deux modes sémantiques, le [moteur de recherche](app/matching.py) représente les descriptions par des vecteurs `text-embedding-3-small` d’OpenAI, obtenus par Semantic Kernel et conservés par ChromaDB, puis demande jusqu’à cinq profils voisins par poste. Le mode « meilleur score » applique ensuite le choix glouton. Le mode « stable » ordonne les préférences des deux côtés d’après les scores et donne à chaque poste une place : il s’appuie sur la variante Hospital-Resident de l’algorithme de Gale-Shapley, fournie par la bibliothèque `matching`. Essayez de changer le côté qui propose.

Dans une affectation stable, aucun couple admissible ne préférerait se former au détriment de ses affectations actuelles. La propriété porte sur les préférences reconstruites et les couples que la recherche a conservés. Une paire écartée en amont échappe à cette vérification. Revenez au petit exemple et demandez-vous si le couple A et X pourrait remettre en cause la solution de total 4.

### Lancer et diagnostiquer l’application

Après la [présentation du projet](docs/INTRODUCTION.md), suivez le [guide de démarrage](docs/GETTING_STARTED.md) pour créer un environnement virtuel. Copiez [le modèle de configuration](.env.example) dans `.env` et **renseignez `VENV_PYTHON_PATH`** avec le chemin absolu de son interpréteur. Les lanceurs attendent cette variable. La clé `OPENAI_API_KEY` de la voie sémantique s'y renseigne aussi : `main.py` la lit dans ce fichier `.env` (`load_dotenv`), jamais en dur dans le code. Les [dépendances de l’application](requirements.txt) incluent les bibliothèques sémantiques même pour ouvrir l’interface en mode simple.

| Étape | Bash | PowerShell |
|---|---|---|
| Installer | [install_deps.sh](scripts/install_deps.sh) | [install_deps.ps1](scripts/install_deps.ps1) |
| Ouvrir le serveur local | [run_app.sh](scripts/run_app.sh) | [run_app.ps1](scripts/run_app.ps1) |
| Tester les calculs | [run_unit_tests.sh](scripts/run_unit_tests.sh) | [run_unit_tests.ps1](scripts/run_unit_tests.ps1) |
| Tester le parcours dans le navigateur | [run_e2e_tests.sh](scripts/run_e2e_tests.sh) | [run_e2e_tests.ps1](scripts/run_e2e_tests.ps1) |
| Actualiser l’environnement | [update_venv.sh](scripts/update_venv.sh) | [update_venv.ps1](scripts/update_venv.ps1) |

Dans [l’interface locale](http://127.0.0.1:5000/), utilisez les données proposées ou fournissez les deux CSV ensemble. Travaillez sur des exemples fictifs. La [voie sémantique](main.py) exige une clé de service, `OPENAI_API_KEY`, même si le cache existe déjà. Les nouvelles descriptions peuvent quitter votre machine et le stockage local persiste sous `data/chroma_memory`. Gardez les clés hors du dépôt.

Si le tableau est vide, consultez le journal. Une erreur de lecture peut produire le même écran qu’une absence de correspondance. Si les scores apparaissent sans les libellés, comparez les textes utilisés pour construire les identifiants. Chaque identifiant dépend du texte entier encodé en UTF-8. L’indexation écrit « Compétences » et la restitution « Competences » pour les profils comme pour les postes. Pour les profils, « Expérience » perd aussi son accent. Sur deux couples fictifs, on peut ainsi perdre les quatre libellés, même avec des scores fournis à l’avance.

Pour prolonger l’exercice, reliez [l’architecture](docs/ARCHITECTURE.md) aux [algorithmes](docs/ALGORITHMS.md) et au [protocole de test](docs/TESTING.md). Les [tests de l’audit](tests/unit/test_fairness.py) permettent de faire varier les effectifs sans interroger un service.

L’application prolonge l’exercice initial cité en tête de page, l’atelier `01-matching-cv`. Elle a été développée sous orchestration Roo, dont la trace n’a pas été conservée.
