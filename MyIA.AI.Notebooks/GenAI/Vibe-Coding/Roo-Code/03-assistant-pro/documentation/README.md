# 📚 Utilisation de Roo pour générer de la documentation technique

## Introduction

Ce guide vous montre comment utiliser Roo pour créer et maintenir une documentation technique de qualité professionnelle. Une bonne documentation est essentielle pour l'adoption, l'utilisation et la maintenance des produits techniques. Roo peut vous aider à créer différents types de documentation adaptés à divers publics et besoins.

## Types de documentation technique

### 1. Documentation d'API
- Référence des endpoints et méthodes
- Spécifications des paramètres et formats de données
- Exemples de requêtes et réponses
- Gestion des erreurs et codes de statut

### 2. Guides utilisateurs
- Instructions pas à pas
- Tutoriels pour les cas d'usage courants
- FAQ et résolution de problèmes
- Bonnes pratiques et conseils

### 3. Documentation technique interne
- Architecture et conception du système
- Diagrammes et flux de données
- Procédures de déploiement et configuration
- Normes de codage et conventions

### 4. Documentation de maintenance
- Procédures de dépannage
- Journaux de modifications et versions
- Processus de sauvegarde et récupération
- Monitoring et alertes

## Comment utiliser Roo pour la documentation

### 1. Préparation et planification

Avant de commencer, définissez clairement:
- Le public cible (développeurs, utilisateurs finaux, administrateurs système)
- L'objectif de la documentation (apprendre, référence, résolution de problèmes)
- Le niveau de détail requis
- Le format souhaité (Markdown, HTML, PDF, etc.)

### 2. Exemples de requêtes efficaces

```
"Génère une documentation d'API RESTful pour notre service de gestion d'utilisateurs 
avec les endpoints de création, lecture, mise à jour et suppression."
```

```
"Crée un guide utilisateur pas à pas pour l'installation et la configuration 
de notre application sur Windows et Linux."
```

```
"Rédige une documentation technique expliquant l'architecture de notre système 
de microservices, avec un diagramme de flux de données."
```

### 3. Bonnes pratiques pour les requêtes

- Fournissez des informations techniques précises
- Spécifiez le format et la structure souhaités
- Indiquez le niveau de détail et le ton appropriés
- Mentionnez les conventions de documentation existantes à respecter

### 4. Itération et amélioration

Pour une documentation optimale:
- Commencez par une structure générale
- Affinez chaque section avec des requêtes spécifiques
- Demandez à Roo de simplifier les explications complexes
- Utilisez Roo pour générer des exemples pertinents

## Exemples pratiques

Consultez les fichiers [exemple-api.md](exemple-api.md) et [exemple-guide.md](exemple-guide.md) dans ce répertoire pour des exemples concrets de documentation technique générée avec l'aide de Roo.

## Parcours guidé : relire une référence d'API avant de la publier

Vous préparez la liste des tâches en attente de priorité 4. La requête est précise. La réponse rappelle même les filtres appliqués. Son premier élément est pourtant une tâche en cours de priorité 3.

Un lecteur pressé risque de copier cet exemple dans son application, puis de chercher longtemps ce qu’il a mal compris. Vous allez apprendre à confier la rédaction d’une référence à Roo et à la relire comme le ferait ce lecteur. Le même travail vous servira ensuite pour un guide utilisateur et une procédure de maintenance.

### Parcours principal — Découverte

| Lecteur | Question de départ | Ce qu'on y apprend |
|---|---|---|
| Développeur | Quels objets cette requête peut-elle renvoyer ? | Vérifier les exemples contre la description des paramètres |
| Utilisateur | Comment retrouver la tâche que je viens de créer ? | Écrire une procédure avec un résultat visible |
| Équipe technique | Où sont appliqués les filtres ? | Décrire la responsabilité d’un composant et ses dépendances |
| Équipe de maintenance | Que vérifier si un filtre semble ignoré ? | Relier un symptôme à une observation reproductible |

#### Du paramètre à la réponse

Ouvrez la section « Récupérer toutes vos tâches » de [l’exemple d’API](exemple-api.md). Recopiez les conditions de sélection de la requête complète, puis cachez la partie `filters_applied` de la réponse. Pouvez-vous retrouver les tâches admissibles en regardant uniquement leurs champs ?

La requête demande un statut `pending`, une priorité égale à 4 et une échéance antérieure au 1er juin 2025 à minuit UTC. Les paramètres `page` et `limit` concernent la pagination. Une ligne doit satisfaire les trois conditions de sélection pour pouvoir figurer sur cette page.

| Tâche affichée | Statut | Priorité | Échéance en UTC |
|---|---|---:|---|
| `t-98765` | `in_progress` | 3 | 25 mai à 18 h |
| `t-98766` | `pending` | 4 | 20 mai à 18 h |

Les deux dates conviennent. Seule la deuxième ligne satisfait aussi les conditions de statut et de priorité. La contradiction se trouve déjà dans le document. Il faudrait une réponse observée sur un service réel pour conclure à un défaut de filtrage dans le logiciel.

#### Refaire le trajet avec les mots du lecteur

Dans [l’exemple de guide utilisateur](exemple-guide.md), lisez les sections 3.1 et 3.2. L’utilisateur crée une tâche, indique son titre et retrouve le résultat dans une vue filtrée. Le guide propose quatre libellés de priorité. L’exemple d’API accepte des nombres de 1 à 5. Rien dans ces deux modèles fictifs ne garantit qu’ils décrivent le même produit. Quelle table de correspondance devriez-vous obtenir avant de traduire « Haute » par une valeur numérique ?

### Installation — Une vérification hors ligne

Copiez `exemple-api.md` dans un répertoire d’essai. Enregistrez le bloc ci-dessous dans `verifier.py` à côté du document. Depuis ce répertoire, lancez `python verifier.py` avec Python 3.11 ou plus récent. La bibliothèque standard suffit.

Le programme examine un exemple déjà écrit. Il n’envoie aucune requête et ne demande aucun identifiant. Les adresses, les captures et les exemples d’accès des documents servent à illustrer une rédaction. Si vous utilisez Roo Code, ouvrez seulement les fichiers d’essai dans VS Code.

### Approfondissements — Retrouver la ligne incompatible

Le programme extrait les paramètres de la ligne `GET`, puis lit le premier objet JSON qui suit cette ligne. Ce choix suppose que le document a gardé sa mise en page. Les conditions sont calculées à partir de la requête, indépendamment des filtres que la réponse dit avoir appliqués.

```python
import json
from datetime import datetime
from pathlib import Path
from urllib.parse import parse_qs, urlsplit

texte = Path("exemple-api.md").read_text(encoding="utf-8-sig")
ligne = next(s for s in texte.splitlines() if s.startswith("GET /tasks?status="))
filtres = parse_qs(urlsplit(ligne.split()[1]).query)
suite = texte.split(ligne, 1)[1]
reponse, _ = json.JSONDecoder().raw_decode(suite[suite.index("{"):])
limite = datetime.fromisoformat(filtres["due_before"][0])

for tache in reponse["tasks"]:
    controles = {
        "statut": tache["status"] == filtres["status"][0],
        "priorité": tache["priority"] == int(filtres["priority"][0]),
        "date": datetime.fromisoformat(tache["due_date"]) < limite,
    }
    print(tache["id"], [nom for nom, ok in controles.items() if not ok])
```

```text
t-98765 ['statut', 'priorité']
t-98766 []
```

Demandez maintenant une correction limitée à votre copie.

> Conserve la requête et propose une réponse cohérente sur un petit jeu fictif entièrement décrit. Pour chaque tâche retenue, indique pourquoi elle respecte les filtres. Ajuste la pagination en fonction de ce jeu et explique ce que tu as supposé.

Si vous partez des deux seules tâches affichées comme jeu complet, une unique tâche répond aux critères. En revanche, la page d’origine annonce 42 éléments au total. À partir du seul extrait, vous ne pouvez pas corriger le total d’une collection plus vaste. Précisez le périmètre de votre nouvel exemple, puis relancez le contrôle.

#### Que devient un champ omis ?

Dans « Mettre à jour une tâche », la requête `PUT` ne fournit que le statut et le pourcentage d’avancement. Le texte annonce que les autres champs resteront intacts. Or la sémantique usuelle de `PUT` est celle d’un remplacement de la représentation de la ressource. Sur un projet réel, vérifiez le contrat et les tests avant de documenter une mise à jour partielle. Relevez le titre avant l’opération et contrôlez ce qu’il devient après une requête qui l’omet.

### Pour aller plus loin — Recherche

Pour la [tâche 3](../taches-demo.md), choisissez un public, une opération et la version du logiciel visé. Faites rédiger le chemin le plus court vers un résultat vérifiable. Demandez ensuite à une personne qui ne connaît pas le produit de suivre le guide, en relevant la première étape où elle doit deviner quoi faire.

Ajoutez une courte procédure de diagnostic. Comment distinguer une ressource absente, signalée par `404` dans le modèle, d’une limite de requêtes atteinte, signalée par `429` ? Où le lecteur trouve-t-il le délai avant un nouvel essai ? Pour la documentation interne, rattachez cette vérification au composant concerné et indiquez qui maintient l’exemple quand le contrat évolue.

## Bonnes pratiques pour la documentation technique

### Structure et organisation
- Utilisez une hiérarchie claire de titres et sous-titres
- Incluez une table des matières pour les documents longs
- Regroupez les informations connexes
- Suivez une progression logique (du simple au complexe)

### Clarté et précision
- Utilisez un langage simple et direct
- Définissez les termes techniques à leur première utilisation
- Soyez cohérent dans la terminologie
- Évitez le jargon inutile

### Éléments visuels
- Incluez des diagrammes pour illustrer les concepts complexes
- Utilisez des captures d'écran annotées pour les interfaces
- Ajoutez des tableaux pour comparer des options ou paramètres
- Intégrez des exemples de code formatés correctement

### Maintenance
- Datez et versionnez votre documentation
- Prévoyez un processus de mise à jour régulière
- Incluez des informations de contact pour les questions
- Collectez et intégrez les retours des utilisateurs

## Formats et outils complémentaires

Roo peut vous aider à préparer du contenu pour différents formats de documentation:

- **Markdown**: Documentation pour GitHub, GitLab, ou autres systèmes basés sur Markdown
- **OpenAPI/Swagger**: Spécifications d'API standardisées
- **JSDoc/JavaDoc**: Documentation de code intégrée
- **Read the Docs**: Documentation technique complète et hébergée
- **Wiki d'entreprise**: Documentation collaborative interne

## Ressources additionnelles

- [Google Developer Documentation Style Guide](https://developers.google.com/style)
- [Write the Docs - Documentation Guide](https://www.writethedocs.org/guide/)
- [The Divio Documentation System](https://documentation.divio.com/)
- [OpenAPI Specification](https://swagger.io/specification/)
- [Spécification OpenAPI](https://spec.openapis.org/oas/latest.html) et [sémantique de PUT](https://www.rfc-editor.org/rfc/rfc9110.html#section-9.3.4) pour confronter la description du service aux conventions du protocole.
