# Documentation technique — Une tâche en cours dans la liste d’attente

[← Assistance professionnelle](../README.md) · [Exemple d’API](exemple-api.md) · [Exemple de guide](exemple-guide.md)

Vous préparez la liste des tâches en attente de priorité 4. La requête est précise. La réponse rappelle même les filtres appliqués. Son premier élément est pourtant une tâche en cours de priorité 3.

Un lecteur pressé risque de copier cet exemple dans son application, puis de chercher longtemps ce qu’il a mal compris. Vous allez apprendre à confier la rédaction d’une référence à Roo et à la relire comme le ferait ce lecteur. Le même travail vous servira ensuite pour un guide utilisateur et une procédure de maintenance.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour explorer les deux modèles**, lisez le [parcours](#parcours-principal--découverte) avec la requête et la réponse côte à côte.
- **Pour contrôler l’exemple avec Python**, suivez [l’installation](#installation--une-vérification-hors-ligne), puis [testez chaque condition](#approfondissements--retrouver-la-ligne-incompatible).
- **Pour écrire votre propre guide**, choisissez [une tâche à faire essayer](#pour-aller-plus-loin--recherche) par un autre lecteur.

## Parcours principal — Découverte

| Lecteur | Question de départ | Ce qu'on y apprend |
|---|---|---|
| Développeur | Quels objets cette requête peut-elle renvoyer ? | Vérifier les exemples contre la description des paramètres |
| Utilisateur | Comment retrouver la tâche que je viens de créer ? | Écrire une procédure avec un résultat visible |
| Équipe technique | Où sont appliqués les filtres ? | Décrire la responsabilité d’un composant et ses dépendances |
| Équipe de maintenance | Que vérifier si un filtre semble ignoré ? | Relier un symptôme à une observation reproductible |

### Du paramètre à la réponse

Ouvrez la section « Récupérer toutes vos tâches » de [l’exemple d’API](exemple-api.md). Recopiez les conditions de sélection de la requête complète, puis cachez la partie `filters_applied` de la réponse. Pouvez-vous retrouver les tâches admissibles en regardant uniquement leurs champs ?

La requête demande un statut `pending`, une priorité égale à 4 et une échéance antérieure au 1er juin 2025 à minuit UTC. Les paramètres `page` et `limit` concernent la pagination. Une ligne doit satisfaire les trois conditions de sélection pour pouvoir figurer sur cette page.

| Tâche affichée | Statut | Priorité | Échéance en UTC |
|---|---|---:|---|
| `t-98765` | `in_progress` | 3 | 25 mai à 18 h |
| `t-98766` | `pending` | 4 | 20 mai à 18 h |

Les deux dates conviennent. Seule la deuxième ligne satisfait aussi les conditions de statut et de priorité. La contradiction se trouve déjà dans le document. Il faudrait une réponse observée sur un service réel pour conclure à un défaut de filtrage dans le logiciel.

### Refaire le trajet avec les mots du lecteur

Dans [l’exemple de guide utilisateur](exemple-guide.md), lisez les sections 3.1 et 3.2. L’utilisateur crée une tâche, indique son titre et retrouve le résultat dans une vue filtrée. Le guide propose quatre libellés de priorité. L’exemple d’API accepte des nombres de 1 à 5. Rien dans ces deux modèles fictifs ne garantit qu’ils décrivent le même produit. Quelle table de correspondance devriez-vous obtenir avant de traduire « Haute » par une valeur numérique ?

## Installation — Une vérification hors ligne

Copiez `exemple-api.md` dans un répertoire d’essai. Enregistrez le bloc ci-dessous dans `verifier.py` à côté du document. Depuis ce répertoire, lancez `python verifier.py` avec Python 3.11 ou plus récent. La bibliothèque standard suffit.

Le programme examine un exemple déjà écrit. Il n’envoie aucune requête et ne demande aucun identifiant. Les adresses, les captures et les exemples d’accès des documents servent à illustrer une rédaction. Si vous utilisez Roo Code, ouvrez seulement les fichiers d’essai dans VS Code.

## Approfondissements — Retrouver la ligne incompatible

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

### Que devient un champ omis ?

Dans « Mettre à jour une tâche », la requête `PUT` ne fournit que le statut et le pourcentage d’avancement. Le texte annonce que les autres champs resteront intacts. Or la sémantique usuelle de `PUT` est celle d’un remplacement de la représentation de la ressource. Sur un projet réel, vérifiez le contrat et les tests avant de documenter une mise à jour partielle. Relevez le titre avant l’opération et contrôlez ce qu’il devient après une requête qui l’omet.

## Pour aller plus loin — Recherche

Pour la [tâche 3](../taches-demo.md), choisissez un public, une opération et la version du logiciel visé. Faites rédiger le chemin le plus court vers un résultat vérifiable. Demandez ensuite à une personne qui ne connaît pas le produit de suivre le guide, en relevant la première étape où elle doit deviner quoi faire.

Ajoutez une courte procédure de diagnostic. Comment distinguer une ressource absente, signalée par `404` dans le modèle, d’une limite de requêtes atteinte, signalée par `429` ? Où le lecteur trouve-t-il le délai avant un nouvel essai ? Pour la documentation interne, rattachez cette vérification au composant concerné et indiquez qui maintient l’exemple quand le contrat évolue.

## Ressources — Tous niveaux

- [Exemple de référence d’API](exemple-api.md) pour consulter les opérations, les erreurs, la pagination et les limites de débit.
- [Exemple de guide utilisateur](exemple-guide.md) pour examiner les parcours, les raccourcis et les étapes de dépannage.
- [Spécification OpenAPI](https://spec.openapis.org/oas/latest.html) et [sémantique de PUT](https://www.rfc-editor.org/rfc/rfc9110.html#section-9.3.4) pour confronter la description du service aux conventions du protocole.
- [Write the Docs](https://www.writethedocs.org/guide/) pour organiser la relecture et la maintenance d’une documentation.
