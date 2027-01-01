# Demo 3 - Recherche Web

[← Mode Plan](../demo-2-agent-plan/README.md) · [Orchestration des tâches](../README.md) · [Assistant développeur →](../../03-assistant-developpeur/README.md)

Un conseil recommande `python -m pytest` pour résoudre un import. Distinguez un module présent mais introuvable d'un fichier réellement absent avant d'appliquer ce conseil.

Pour découvrir les outils, commencez par une recherche et l'ouverture d'une page. Pour approfondir un problème concret, confrontez ensuite le conseil sur pytest à l'essai local. Pour préparer une veille collective, privilégiez le rapport sourcé et ses limites.

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

## Objectif

Utiliser les outils WebSearch et WebFetch pour intégrer des informations externes dans votre workflow de développement.

## Durée estimée

**30 minutes**

## Concepts

### Outils de recherche web

Claude Code dispose de deux outils pour accéder au web :

| Outil | Description | Usage |
|-------|-------------|-------|
| **WebSearch** | Recherche sur le web | Trouver des informations, docs, actualités |
| **WebFetch** | Récupérer une page | Lire le contenu d'une URL spécifique lorsqu'elle est accessible |

### Cas d'usage

- **Documentation** : Trouver la doc officielle d'une bibliothèque
- **Comparaison** : Comparer des technologies
- **Veille** : Se tenir à jour sur les nouveautés
- **Débogage** : Chercher des solutions à des erreurs
- **Bonnes pratiques** : Trouver les recommandations actuelles

## Étapes

### Étape 1 : Recherche simple (5 min)

Lancez Claude Code et testez une recherche basique :

```
Recherche les meilleures pratiques pour sécuriser une API REST en 2026
```

Observez :
- Les sources citées
- La synthèse des informations
- Les recommandations concrètes

### Étape 2 : Recherche de documentation (10 min)

#### Trouver une documentation

```
Recherche la documentation officielle de FastAPI pour les dépendances (Depends)
```

#### Récupérer une page spécifique

```
Récupère et résume cette page : https://fastapi.tiangolo.com/tutorial/dependencies/
```

#### Extraire des exemples

```
Depuis la documentation FastAPI, montre-moi 3 exemples d'utilisation de Depends
pour l'injection de dépendances
```

Pour chaque exemple, expliquez où la fonction de dépendance est déclarée et ce que reçoit la route. Distinguez l'exemple effectivement lu de votre adaptation ; relevez les versions de Python et de FastAPI si les annotations diffèrent. Par exemple, imaginez plusieurs routes qui acceptent les mêmes paramètres de pagination et cherchez comment partager leur traitement.

#### Confronter un conseil à un essai local

Dans le [projet d'exemple](../../01-decouverte/demo-2-references-contexte/ressources/projet-exemple/README.md), comparez les imports des [tests](../../01-decouverte/demo-2-references-contexte/ressources/projet-exemple/tests/test_utils.py) à ceux du [programme principal](../../01-decouverte/demo-2-references-contexte/ressources/projet-exemple/src/main.py). Cherchez dans la documentation de pytest ce que change l'invocation `python -m pytest` pour le chemin de recherche des modules, puis confrontez l'explication à l'inventaire des sources : trouver `src.utils` pour les tests ne crée pas le module `models.user` absent demandé par le programme principal.

Consultez la [page officielle de pytest sur son invocation](https://docs.pytest.org/en/stable/how-to/usage.html) et retrouvez le passage sur `sys.path` : `python -m pytest` ajoute le répertoire courant au chemin de recherche, mais ne crée pas un module absent. Demandez le titre de la section et la version concernée ; l'adresse `stable` peut changer, donc notez aussi le jour de consultation. Puis demandez ce que ce passage permet de conclure lorsqu'un module demandé est absent du dossier : distinguez ce que dit la documentation de ce que vous apprenez en inventoriant les fichiers du projet.

Depuis la racine d'une copie du projet, avec pytest installé, comparez `python -m pytest -q tests/` et `python src/main.py`. Dans l'environnement isolé utilisé pour l'atelier, les tests des utilitaires passent alors que le lancement échoue sur le module `models` absent. Notez vos propres résultats avant de conclure.

Vérifiez les appels d'outils visibles et consultez les pages citées : une réponse ne prouve pas qu'une page a été lue. Si les outils web sont indisponibles, utilisez le navigateur et distinguez les passages lus des pages inaccessibles. Avant toute recherche externe, remplacez chemins personnels, identifiants, clés et extraits privés par un exemple minimal fictif.

Pour la recherche assistée, ouvrez `claude` avec [Claude Code configuré](../../docs/INSTALLATION-CLAUDE-CODE.md) depuis un dossier de démonstration. La disponibilité des outils web dépend de la configuration, des permissions et de l'accès au réseau.

Pour comparer des performances, fixez d'abord la base, la requête, le volume de données et le nombre de connexions ; relevez versions et conditions inconnues. Recherchez aussi le pilote et le nombre de requêtes utilisés, puis indiquez les écarts avec votre propre cas. Le débit et le temps de réponse au 95e percentile répondent à des questions différentes : sans conditions comparables, décrivez plutôt une expérience à mener. Une fonctionnalité requise et vérifiable peut également guider le choix.

### Étape 3 : Comparaison technologique (10 min)

#### Demander une comparaison

```
Recherche et compare SQLAlchemy vs Tortoise-ORM pour une application FastAPI :
- Performance
- Facilité d'utilisation
- Support async
- Communauté et maintenance
```

#### Approfondir un point

```
Recherche des benchmarks récents comparant les performances de SQLAlchemy 2.0
en mode async vs Tortoise-ORM
```

### Étape 4 : Veille et actualités (5 min)

#### Nouveautés technologiques

```
Quelles sont les nouveautés majeures de Python 3.13 ?
Recherche les annonces officielles.
```

#### Tendances

```
Recherche les tendances 2026 pour les architectures backend Python.
Quels frameworks et patterns émergent ?
```

## Exercice pratique

### Mission

Réalisez une veille technologique sur un sujet de votre choix et produisez un rapport.

### Étapes

1. Choisissez un sujet (suggestion : "Tests en Python 2026")

2. Recherchez les informations :
   ```
   Recherche les meilleures bibliothèques de test Python en 2026.
   Compare pytest, unittest, et les nouvelles options.
   ```

3. Approfondissez :
   ```
   Récupère la documentation de pytest sur les fixtures avancées
   ```

4. Synthétisez :
   ```
   Génère un rapport de veille technologique sur les tests Python
   incluant : état de l'art, recommandations, et ressources.
   ```

Pour rendre cette veille vérifiable, choisissez une question précise : comment préparer des données partagées sans qu'un test modifie l'état initial d'un autre ? Menez trois recherches complémentaires : comparez les [fixtures pytest](https://docs.pytest.org/en/stable/how-to/fixtures.html) et la préparation des tests avec [unittest](https://docs.python.org/3/library/unittest.html), puis recherchez un exemple reproductible de partage accidentel d'état. Distinguez les passages lus directement des essais réalisés localement. Indiquez les versions, les incertitudes et la condition qui ferait changer votre recommandation.

### Livrable

Fichier `veille-techno.md` avec :
- Résumé des recherches
- Sources utilisées
- Recommandations
- Liens utiles

Pour chaque affirmation importante, rattachez le passage source à l'essai effectué et à son résultat ; signalez les désaccords et les points non vérifiés. Indiquez aussi le besoin concret et les contraintes qui motivent la recommandation. Pour chaque source, conservez le lien direct, la date de consultation et, lorsqu'elles sont connues, la version ou la date de publication. Lisez les instructions des pages avant de reprendre une commande ; le rapport doit permettre à une autre personne de vérifier la recommandation.

Les [tâches de l'atelier](../taches-demo.md) proposent d'autres sujets de veille et un exercice de migration ; le [guide de séance](docs/guide-agent.md) fournit une trame de présentation à adapter aux sources réellement consultées. L'[atelier Assistant développeur](../../03-assistant-developpeur/README.md) applique cette vérification à la lecture des changements de code.

## Bonnes pratiques

### Formuler des recherches efficaces

**Moins efficace :**
```
Recherche Python
```

**Plus efficace :**
```
Recherche les meilleures pratiques de gestion d'erreurs en Python 3.12+
pour les applications de production
```

### Vérifier les sources

Toujours demander :
```
Quelles sont tes sources pour ces informations ?
```

### Dater les informations

```
Recherche les changements dans Django depuis la version 4.0 jusqu'à aujourd'hui
```

### Combiner recherche et contexte projet

```
@src/models.py Recherche comment migrer ce code SQLAlchemy vers la syntaxe 2.0
```

## Exemples de prompts

### Documentation

```
Recherche la documentation de [bibliothèque] pour [fonctionnalité].
Montre-moi un exemple d'utilisation.
```

### Débogage

```
Je rencontre cette erreur : [message d'erreur]
Recherche les causes possibles et solutions.
```

### Comparaison

```
Compare [option1] et [option2] pour [cas d'usage].
Inclus : performance, facilité d'utilisation, communauté.
```

### Veille

```
Quelles sont les nouveautés de [technologie] en [année] ?
Quels changements impactent [type de projet] ?
```

### Bonnes pratiques

```
Recherche les recommandations [OWASP/Google/etc.] pour [sujet]
applicables à [contexte].
```

## Limitations

- **Informations datées** : Les résultats peuvent contenir des infos obsolètes
- **Qualité variable** : Toutes les sources ne sont pas fiables
- **Disponibilité** : Certains sites peuvent être inaccessibles
- **Langue** : Meilleurs résultats en anglais pour les sujets techniques

## Points clés à retenir

1. **WebSearch** pour découvrir, **WebFetch** pour approfondir

2. **Soyez spécifique** dans vos recherches

3. **Vérifiez les sources** et les dates

4. **Combinez** avec le contexte de votre projet

5. **Synthétisez** les informations en documentation

---

**Prochaine étape** : [Atelier 03 - Assistant Développeur](../../03-assistant-developpeur/)
