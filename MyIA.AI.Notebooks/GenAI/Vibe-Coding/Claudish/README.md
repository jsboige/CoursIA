# Claudish — quel modèle répond à l'assistant de code ?

[← Vibe-Coding](../README.md) · [Claude Code en ligne de commande](../Claude-Code/notebooks/README.md) · [Guide du proxy](docs/Claudish-Proxy.md)

Le client Python connaît six modèles. Le service interrogé dans le carnet en annonce cinq. Auquel a-t-on posé la question ? Dans cette exécution, aucun n'a produit de réponse. Le client a pu consulter le catalogue, puis il a interrompu la demande de génération faute de configuration d'accès.

Il y a là de quoi comprendre le rôle d'un proxy. Le programme qui prépare la question connaît un nom et un format de message. Claudish reçoit cette demande, résout le nom selon la configuration en vigueur, traduit le message pour le moteur retenu et présente le résultat sous la forme attendue par le client. Pour interpréter une réponse, il faut pouvoir retrouver les décisions prises en chemin.

Ce parcours s'adresse aux personnes qui relient un assistant de code à un service de modèles. Quelques notions de HTTP, la lecture d'un dictionnaire Python et la distinction entre une requête et sa réponse suffisent. Les exemples et les tests se consultent sans compte.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). On peut suivre la demande depuis le carnet, depuis le code du client ou depuis les règles de routage.

- **Découvrir** — comparez le catalogue intégré au client et la liste renvoyée par le service.
- **Approfondir** — retrouvez les blocs de texte qui composent une réponse, puis les fragments qui arrivent au fil de sa génération.
- **Chercher** — concevez une comparaison où l'on sait quel moteur a réellement traité chaque question.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Interroger Claudish depuis Python](notebooks/Vibe-01-claude-code-via-claudish-Python.ipynb) | Distinguer une liste locale, une réponse de découverte et une génération autorisée. | Intégration de services | [Lire le client](#autour-de-01) · [Suivre le routage](#du-rôle-au-moteur) |

## Approfondissements — Licence avancée

### Autour de 01

Ouvrez le [client Python](notebooks/helpers/claudish_client.py) à côté du carnet. Sa liste de noms connus est écrite dans le fichier. La fonction `list_models`, elle, demande au service son propre catalogue. Chacune peut évoluer indépendamment de l'autre. Avant de conclure qu'un modèle manque, comparez les noms et vérifiez à quel service et à quelle date correspond la réponse.

Le carnet tente ensuite d'obtenir une explication en une phrase du format de messages utilisé par le client. La trace s'arrête avant la génération. Pour suivre la suite du traitement, les [tests du client](notebooks/helpers/test_claudish_client.py) fournissent les réponses d'un service simulé. La fonction `chat` parcourt les blocs de la réponse JSON et réunit les blocs textuels. Dans `stream_chat`, le client reçoit des événements successifs et livre le texte par fragments. Le moment où l'on peut commencer à lire et celui où l'on dispose de la réponse entière deviennent deux mesures distinctes.

Les exercices prolongent la lecture. Conservez d'abord l'objet JSON complet pour repérer les informations perdues lors de l'extraction du texte. Posez ensuite la même question à plusieurs modèles, puis classez les erreurs HTTP. Les valeurs `None` affichées pour ce dernier exercice indiquent que la fonction reste à compléter.

### Du rôle au moteur

Supposons que l'on confie à un assistant une recherche de fichiers et à un autre la revue d'une modification délicate. On peut affecter un modèle à chaque rôle et garder le même format de requête dans les deux programmes. Dans le [guide de routage](docs/Claudish-Proxy.md), le profil actif associe un nom demandé à un modèle prévu et, selon les cas, à une liste ordonnée de remplaçants.

Cette distinction compte quand un modèle devient indisponible. Le guide décrit une notification de substitution dans le texte pour l'interface `/v1/messages` et dans un en-tête pour `/v1/chat/completions`. Un programme qui n'enregistre que le texte final risque donc de perdre une partie de l'explication. Dans une comparaison de modèles, gardez la notification avec le résultat et classez à part les réponses dont l'origine reste incertaine.

### Du poste de travail au service central

Le guide décrit également des relais locaux qui transmettent les demandes à un service central. Selon la configuration, un relais peut prendre en charge le routage pendant une indisponibilité, puis revenir au service central après plusieurs contrôles de santé. Ce changement de trajet concerne l'acheminement de la demande. Le remplacement d'un modèle concerne son traitement. Une réponse arrivée à temps ne permet à elle seule de reconstituer ni l'un ni l'autre.

## Installation — tous niveaux

Ouvrez le carnet depuis [son répertoire](notebooks/) dans Jupyter avec Python 3 et `httpx`. Pour étudier le client hors ligne, installez aussi `pytest` et lancez depuis le répertoire de ce README les tests du client et du module de déclaration des besoins.

```bash
python -m pytest -q notebooks/helpers
```

Pour une génération réelle, utilisez une instance à laquelle vous avez accès. Le [gabarit de configuration](configs/claudish.env.secrets.example) recense les réglages et le [guide](docs/Claudish-Proxy.md) précise ceux que lit chaque client. Le client Python résout l'adresse du service au moment de l'appel. Vérifiez la configuration du processus qui exécute le carnet et gardez les valeurs d'accès hors du code, des journaux et des sorties partagées.

## Pour aller plus loin — Recherche

Pour comparer deux rôles sur une revue de code, conservez la même modification, les mêmes tests et les mêmes critères de réussite. Relevez séparément le temps avant le premier fragment, le temps total et le résultat des tests. Si une substitution survient, à quelle question répond la mesure ? Pour évaluer le service tel que le perçoit le développeur, elle compte. Pour comparer les moteurs eux-mêmes, elle change le groupe auquel rattacher la réponse.

La [note sur la négociation des capacités](docs/MCP-Capability-Negotiation.md) pose la question en sens inverse. Un assistant qui approche de sa limite de contexte peut-il indiquer ce dont il aura besoin pour continuer ? Le [module de déclaration](notebooks/helpers/claudish_needs.py) et [ses tests](notebooks/helpers/test_claudish_needs.py) permettent d'étudier le vocabulaire accepté et son activation. On peut valider une déclaration localement sans savoir si un service donné en tiendra compte.

## Ressources — tous niveaux

- [Claude Code](../Claude-Code/) et [Roo Code](../Roo-Code/) — retrouver les réglages du côté des assistants.
- [Claw Systems](../Claw-Systems/) — examiner ce qui change quand le client poursuit une tâche de façon autonome.
- [Projet Claudish](https://claudish.com), [code source](https://github.com/MadAppGang/claudish) et [version décrite dans le guide](https://github.com/jsboige/claudish) — vérifier quelles fonctions sont disponibles dans la version utilisée.
