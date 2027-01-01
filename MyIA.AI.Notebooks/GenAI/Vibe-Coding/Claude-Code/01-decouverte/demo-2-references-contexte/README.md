# Demo 2 - Références et Contexte

[← Première session](../demo-1-premiere-session/README.md) · [Découverte](../README.md) · [Orchestration de tâches →](../../02-orchestration-taches/README.md)

## Objectif

Maîtriser les @-mentions pour référencer des fichiers et comprendre le fichier CLAUDE.md comme mémoire de projet. Imaginez avoir annoncé à un binôme que les tests passent et que les fiches utilisateur peuvent être montrées ; le programme s'arrête pourtant avant le premier nom. Les fichiers auraient-ils permis d'éviter cette promesse ? Distinguez deux décisions : quelles pièces montrer dans la conversation actuelle, et quelle consigne garder dans le projet pour la personne qui reprend demain.

## Durée estimée

**Environ 50 minutes**

Pour mener l'enquête sans assistant, partez du projet Python et prédisez les résultats des deux commandes avant de les lancer. Pour pratiquer les références, comparez les demandes sur une copie ; pour une séance en binôme, gardez le dernier quart d'heure pour tester la passation dans une nouvelle conversation.

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

## Prérequis

- Demo 1 complétée
- Claude Code fonctionnel
- Un projet de test (fourni dans les ressources)

## Concepts clés

### @-mentions

Les @-mentions permettent d'inclure du contexte dans votre conversation avec Claude :

| Syntaxe | Description | Exemple |
|---------|-------------|---------|
| `@fichier.py` | Inclut le contenu d'un fichier | `@main.py Analyse ce code` |
| `@dossier/` | Inclut la structure d'un dossier | `@src/ Quelle est l'architecture ?` |
| `@*.py` | Pattern matching | `@tests/*.py Liste les tests` |

### CLAUDE.md

Le fichier `CLAUDE.md` est la "mémoire projet" de Claude Code. Il contient :

- Description du projet
- Stack technique
- Conventions de code
- Commandes utiles
- Instructions spécifiques pour Claude

## Étapes

### Étape 1 : Préparer le projet de test (5 min)

Copiez le projet exemple depuis `ressources/projet-exemple/` vers votre workspace :

```bash
cp -r ressources/projet-exemple/ mon-projet/
cd mon-projet/
```

Le projet contient :
```
mon-projet/
├── src/
│   ├── main.py
│   └── utils.py
├── tests/
│   └── test_utils.py
├── requirements.txt
└── README.md
```

Les tests appellent les utilitaires, mais ne démarrent pas le programme. Comparez leurs imports avec ceux de `src/main.py` : ce dernier attend un module `models.user` absent des fichiers fournis. Le but de la démo est de repérer cet écart à partir du contexte, sans inventer ni créer le fichier manquant.

Dans `src/utils.py`, `format_name` applique `capitalize()` au prénom et `upper()` au nom ; `calculate_age` soustrait l'année de naissance de l'année courante et refuse une année future. Ces comportements des fonctions peuvent être vérifiés sans construire d'utilisateur.

Installer au hasard un paquet nommé `models` pourrait masquer l'origine du problème ; vérifiez plutôt le répertoire de travail et les modules effectivement accessibles.

Si vos résultats diffèrent, comparez les chemins de recherche de Python et le contenu du dossier de votre copie avant de conclure.

Avant de lancer ces commandes, prédisez ce que chacune vérifie et le résultat que vous attendez. Dans un environnement Python isolé, installez les dépendances de la copie avec `python -m pip install -r requirements.txt` depuis sa racine. Le fichier indique pytest, Black et Flake8 ; aucune clé de modèle n'est nécessaire pour ces essais locaux.

Sur une copie et depuis sa racine, lancez séparément `python -m pytest -q tests/` puis `python src/main.py` : notez les commandes, le dossier et leurs résultats distincts. Dans la copie fournie, les tests des utilitaires passent et le lancement s'arrête sur l'import de `models.user` ; comparez ces résultats attendus à vos observations. Le programme utilise notamment l'attribut `is_active`, mais cet usage ne suffit pas à déduire la valeur par défaut d'un nouvel utilisateur. Avant d'annoncer que la démonstration fonctionne, distinguez les tests réussis du lancement effectivement vérifié.

Conservez les sorties des essais à côté de la note de passation, en retirant toute donnée sensible avant de la partager.

Le [carnet Vibe-03](../../notebooks/Vibe-03-Claude-CLI-References-Python.ipynb) examine un autre projet, consacré aux statistiques et aux rapports. Repérez dans ses sorties une lecture tronquée et une proposition de consignes en attente de validation ; transposez la démarche au projet utilisateurs en vérifiant les chemins de votre copie.

Dans ce second projet, confrontez [le programme principal](../../notebooks/examples/sample_project/main.py), [les calculs](../../notebooks/examples/sample_project/utils.py) et [leurs tests](../../notebooks/examples/sample_project/tests/test_utils.py) : ces derniers couvrent notamment une liste vide, un élément et la médiane de quatre valeurs. Observez aussi les cellules qui lisent directement des fichiers pour construire une demande, puis comparez les consignes proposées à l'[exemple de fichier de projet](../../notebooks/examples/CLAUDE.md).

### Étape 2 : Utiliser les @-mentions (15 min)

Après la [première session](../demo-1-premiere-session/README.md), réservez les fichiers de la copie à cet exercice et placez-vous à sa racine. Avant chaque envoi, vérifiez la référence sélectionnée ; pour cette première lecture, demandez de limiter l'analyse aux pièces citées et de ne pas modifier les fichiers.

Lancez Claude Code dans le dossier du projet :

```bash
cd mon-projet/
claude
```

#### Exercice 2.1 : Référencer un fichier

```
@src/main.py Explique ce que fait ce fichier.
```

#### Exercice 2.2 : Référencer un dossier

```
@src/ Décris l'architecture de ce projet.
```

#### Exercice 2.3 : Références multiples

```
@src/utils.py @tests/test_utils.py Les tests couvrent-ils toutes les fonctions ?
```

#### Exercice 2.4 : Pattern matching

```
@src/**/*.py Quelles classes sont définies dans les fichiers fournis, et quelles classes le code importe-t-il ? Cite les chemins et distingue les deux cas.
```

#### Préparer une passation vérifiable

Avant l'envoi, vérifiez le chemin sélectionné après la saisie de chaque `@` ; si une référence manque, contrôlez d'abord le répertoire courant et la casse. Demandez une lecture sans modification, limitée aux fichiers cités pour cette première passe.

Demandez d'abord une conclusion fondée uniquement sur `@src/utils.py` et `@tests/test_utils.py`, puis élargissez à `@src/main.py` et à l'arborescence. Notez quelle nouvelle pièce change la conclusion et ce que les tests autorisent réellement à annoncer : faites préciser un exemple de ce que peut annoncer une exécution réussie des tests, et la partie de la démonstration qui reste à vérifier. Pour chaque dépendance locale, faites citer où sa définition a été cherchée. Le programme utilise notamment `User` et son attribut `is_active` pour afficher « Oui » ou « Non » ; cherchez `src/models/user.py` dans votre copie avant de conclure que la classe existe. La présence de `validate_email` dans les utilitaires ne prouve pas non plus qu'une adresse est validée à la création d'un utilisateur. Si une classe complète est proposée, repérez les choix inventés et discutez-les avant toute réparation.

Dans la copie, comparez par exemple ces demandes : « Lis @src/utils.py et @tests/test_utils.py. Donne un comportement testé par fonction et un cas sur lequel ces tests ne disent rien. » Puis : « Ajoute @src/main.py à ton analyse. Quel import supplémentaire faut-il résoudre avant de pouvoir afficher la première fiche ? Vérifie la présence du fichier correspondant et cite la ligne qui motive ta conclusion. Ne crée aucun fichier. » Consignez séparément le comportement lu dans le code, le résultat de vos essais et les choix à faire pour compléter le projet.

Dans votre copie, une consigne de passation peut demander de présenter séparément les résultats des tests et ceux du démarrage, avec commande, dossier et résultat observé. Si un essai n'a pas été effectué, indiquez-le ; demandez un accord avant de créer le module manquant. Le gabarit peut montrer une arborescence différente : ne recopiez pas un dossier de modèles sans vérifier sa présence dans votre copie. Ouvrez ensuite une nouvelle conversation et demandez une note fondée sur les fichiers, sans exécuter de commande ni modifier le projet ; vérifiez si les consignes distinguent résultats observés et attendus. Si une consigne reste ambiguë, rectifiez le `CLAUDE.md` de la copie puis vérifiez à nouveau la passation.

Par exemple, dans le `CLAUDE.md` de votre copie :

```markdown
## Préparer une démonstration

Présente séparément les résultats des tests et ceux du lancement.
Pour chaque essai, indique la commande, le dossier de départ et le résultat observé.
Si une commande reste à lancer, précise-le.
Demande mon accord avant de créer un module manquant.
```

Dans la nouvelle conversation, demandez : « Que puis-je montrer demain ? Prépare une note à partir des fichiers, sans exécuter de commande ni modifier le projet. » Comparez la réponse aux sorties réellement conservées et vérifiez quelles instructions de passation ont été prises en compte.

Pour prolonger l'enquête, relevez dans les tests le cas d'une année de naissance future pour `calculate_age` : que prouve-t-il sans créer d'utilisateur ? Puis formulez une nouvelle règle pour `validate_email` : refuser `a@b.` mais continuer à accepter `a@b.c`. Le contrôle actuel cherche un point dans le domaine ; pour cet exercice, exigez au moins un caractère après le dernier point. Avant de modifier quoi que ce soit, demandez un contre-exemple et un témoin ; comparez les tests proposés avec les comportements actuels.

En binôme, confiez le même problème à deux groupes. Donnez au premier le code et la règle ; demandez en plus au second de proposer un exemple qui doit changer et un autre qui doit rester accepté avant toute modification. Comparez les tests, puis inversez les rôles pour discuter de l'effet des consignes.

Avant correction, prédisez puis vérifiez les deux premiers cas depuis la racine de la copie :

```bash
python -c "from src.utils import validate_email; print(validate_email('a@b'), validate_email('a@b.'))"
```

La copie fournie affiche `False True`. Vérifiez aussi que `a@b.c` est accepté. Les tests proposés détecteraient-ils une correction trop large qui refuserait les deux adresses contenant un point ? Discutez aussi de ce que la comparaison permet, ou non, d'attribuer aux consignes.

### Étape 3 : Générer CLAUDE.md (10 min)

#### Génération automatique

Dans votre session Claude Code :

```
/init
```

Claude analyse votre projet et génère un fichier `CLAUDE.md` initial.

#### Examiner le résultat

Ouvrez le fichier `CLAUDE.md` généré et observez :
- La structure du fichier
- Les informations détectées automatiquement
- Les sections proposées

Vous pouvez aussi partir du [gabarit fourni](ressources/template-claude-md.md) au lieu de `/init`. Dans les deux cas, choisissez les informations et consignes durables utiles aux prochaines sessions, plutôt que de conserver sans distinction les détails transitoires. Examinez chaque rubrique à la lumière des fichiers de votre copie et des résultats réellement observés. Corrigez toute affirmation présentant l'affichage des fiches comme opérationnel tant que le module manquant n'a pas été fourni et le démarrage vérifié.

### Étape 4 : Personnaliser CLAUDE.md (15 min)

Modifiez le fichier `CLAUDE.md` pour l'enrichir. L'exemple ci-dessous propose des choix de version et de conventions : vérifiez-les dans votre copie ou décidez explicitement de les adopter ; ne les présentez pas comme des faits déjà établis :

````markdown
# Mon Projet — Gestion d’utilisateurs

## Description
Projet Python de démonstration. Les tests vérifient les utilitaires ; le point d’entrée ne peut pas démarrer tant que le module `models.user` manque.

## Stack technique
- Python 3.11
- Framework : Aucun (scripts utilitaires)
- Tests : pytest
- Linting : black, flake8

## Structure du projet
```
src/
├── main.py      # Point d'entrée
└── utils.py     # Fonctions utilitaires
```

## Conventions de code

### Nommage
- Classes : PascalCase
- Fonctions : snake_case
- Constantes : UPPER_SNAKE_CASE

### Documentation
- Docstrings format Google
- Type hints obligatoires

### Tests
- Un fichier de test par module
- Nommage : `test_<module>.py`

## Commandes utiles

```bash
# Lancer les tests
pytest

# Formater le code
black src/

# Vérifier le linting
flake8 src/
```

## Instructions pour Claude

Quand tu génères du code pour ce projet :
1. Utilise toujours des type hints
2. Ajoute des docstrings Google-style
3. Crée les tests correspondants
4. Respecte la structure existante
````

### Étape 5 : Tester le contexte (5 min)

Après avoir personnalisé CLAUDE.md, testez que Claude utilise bien ce contexte :

```
Ajoute une fonction validate_password() dans utils.py
```

Observez que Claude :
- Utilise les type hints (comme indiqué)
- Ajoute une docstring Google-style
- Respecte les conventions de nommage

## Exercice pratique

### Mission

Créez un fichier `CLAUDE.md` complet pour un projet de votre choix (réel ou fictif).

### Cahier des charges

Votre CLAUDE.md doit contenir :

1. **Description** : But du projet en 2-3 phrases
2. **Stack** : Langages, frameworks, outils
3. **Structure** : Arborescence des dossiers
4. **Conventions** : Nommage, documentation, tests
5. **Commandes** : Build, test, déploiement
6. **Instructions Claude** : Directives spécifiques

### Livrable

Fichier `CLAUDE.md` dans votre workspace.

## Points clés à retenir

1. **@-mentions** : Moyen rapide d'inclure du contexte
   - `@fichier` pour un fichier
   - `@dossier/` pour une structure
   - Combinables dans une même requête

2. **CLAUDE.md** : Mémoire persistante du projet
   - Généré avec `/init`
   - À personnaliser selon vos besoins
   - Lu automatiquement par Claude Code

3. **Hiérarchie** : Claude Code lit les CLAUDE.md de :
   - `~/.claude/CLAUDE.md` (global)
   - `./CLAUDE.md` (projet)
   - `./src/CLAUDE.md` (sous-dossier)

## Dépannage

### Les @-mentions ne fonctionnent pas

- Vérifiez que le fichier/dossier existe
- Utilisez des chemins relatifs au dossier courant
- Vérifiez les permissions de lecture

### CLAUDE.md n'est pas pris en compte

- Vérifiez que vous êtes dans le bon dossier
- Le fichier doit s'appeler exactement `CLAUDE.md`
- Relancez Claude Code après modification

## Ressources

- [Projet exemple](ressources/projet-exemple/)
- [Template CLAUDE.md](ressources/template-claude-md.md)
- [Documentation officielle](https://docs.anthropic.com/en/docs/claude-code/memory)
- [Mémoire et instructions de projet en français](https://code.claude.com/docs/fr/memory)
- [Guide de séance](docs/guide-agent.md) pour répartir la lecture et choisir les fichiers à inclure dans la conversation.
- [Exploration avec un agent](../../02-orchestration-taches/demo-1-agent-explore/README.md) pour prolonger l'enquête sur les imports.

---

**Prochaine étape** : [Atelier 02 - Orchestration de Tâches](../../02-orchestration-taches/)
