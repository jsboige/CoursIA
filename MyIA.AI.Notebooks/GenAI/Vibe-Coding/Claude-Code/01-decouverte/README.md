# Atelier 01 - Découverte de Claude Code

## Objectifs pédagogiques

À la fin de cet atelier, vous serez capable de :

- Installer et configurer Claude Code (CLI et Extension VS Code)
- Lancer une session interactive et poser des questions efficaces
- Utiliser les @-mentions pour référencer fichiers et dossiers
- Comprendre et personnaliser le fichier CLAUDE.md
- Choisir le bon modèle selon vos besoins (sonnet, opus, haiku)

## Prérequis

- VS Code installé
- Node.js installé si vous choisissez l'installation par npm
- Compte OpenRouter avec clé API
- Terminal accessible (PowerShell, bash, zsh)

La configuration OpenRouter et l'installation par npm correspondent au parcours proposé ici, pas aux seules possibilités : consultez le [guide d'installation](../docs/INSTALLATION-CLAUDE-CODE.md) pour les options disponibles. Un accès à un modèle est nécessaire pour dialoguer ; les essais Python locaux peuvent être effectués sans cet accès.

La voie native ne nécessite pas Node.js, contrairement à npm. Vérifiez la commande installée avec `claude --version` et `claude --help`. Dans une session interactive ouverte avec `claude`, utilisez `/help` et `/status` pour consulter les commandes et la configuration. Si vous choisissez OpenRouter, suivez le [guide de configuration](../docs/OPENROUTER_SETUP.md).

## Durée estimée

**2 à 3 heures**

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) : sans installation, les sorties enregistrées des carnets permettent de reconnaître une conversation reprise ; avec un accès, suivez les démonstrations dans l'ordre ; pour animer la séance, faites évaluer la passation par un binôme avant toute modification.

## Structure de l'atelier

| Demo | Titre | Durée | Description |
|------|-------|-------|-------------|
| 1 | [Première Session](demo-1-premiere-session/) | 45 min | Installation, configuration et première interaction |
| 2 | [Références et Contexte](demo-2-references-contexte/) | 45 min | @-mentions, CLAUDE.md et gestion du contexte |

Dans la première démonstration, comparez une question isolée avec un dialogue repris sur les mêmes données ; dans la seconde, essayez une consigne de projet dans une nouvelle conversation.

## Démos

### Demo 1 - Première Session

**Objectif** : Installer Claude Code et réaliser votre première interaction.

Vous apprendrez à :
- Installer Claude Code CLI via npm
- Configurer OpenRouter pour l'accès multi-modèles
- Lancer une session interactive
- Poser des questions efficaces
- Utiliser les commandes de base (`/help`, `/status`)

**Livrable** : Fichier `mes-premieres-questions.md` avec 5 questions progressives.

### Demo 2 - Références et Contexte

**Objectif** : Maîtriser les références de fichiers et le contexte projet.

Vous apprendrez à :
- Utiliser les @-mentions (`@fichier.py`, `@dossier/`)
- Générer un fichier CLAUDE.md avec `/init`
- Personnaliser CLAUDE.md pour votre projet
- Comprendre la hiérarchie des fichiers de configuration

**Livrable** : CLAUDE.md personnalisé pour un projet exemple.

## Expérimenter la reprise et la passation

Avant d'ouvrir le terminal, écrivez le résultat attendu pour `[31, 12, 31, 7]` et demandez-vous quelle structure Python représente des éléments ordonnés pouvant se répéter. Dans une session, donnez la liste `[31, 12, 31, 7]` et précisez que l'ordre d'apparition doit être conservé. Quittez puis, dans le même dossier, reprenez avec `claude -c` et demandez comment supprimer les doublons de cette même liste : vérifiez que le code proposé donne `[31, 12, 7]`. Comparez avec une conversation neuve recevant la consigne complète ; une liste déjà triée ne permettrait pas de détecter une solution qui trie par erreur. Gardez le même modèle pour comparer les sessions et notez séparément le rappel des données, le respect de l'ordre et le résultat de l'exécution. Consignez la question, le passage utile de la réponse et votre vérification dans `mes-premieres-questions.md`, sans identifiant de session ni secret. Les carnets [Vibe-01](../notebooks/Vibe-01-Claude-CLI-Bases-Python.ipynb) et [Vibe-02](../notebooks/Vibe-02-Claude-CLI-Sessions-Python.ipynb) donnent des exemples de requête et de reprise.

Dans une première conversation, demandez aussi à Claude comment représenter en Python des éléments ordonnés qui peuvent se répéter. Après la reprise, vérifiez séparément si sa réponse rappelle bien les nombres transmis et si le code conserve leur ordre. Comparez avec l'entrée déjà triée `[7, 12, 31, 31]` : elle ne départage pas une déduplication stable d'une solution qui trie. Pour comparer deux modèles accessibles, donnez à chacun la même consigne complète dans une conversation neuve ; sinon l'un pourrait profiter d'un contexte absent chez l'autre.

Pour préparer une passation, examinez le [projet exemple](demo-2-references-contexte/ressources/projet-exemple/README.md) : les tests des utilitaires et le lancement du programme ne prouvent pas la même chose. Les tests fournis réussissent, mais le lancement rencontre un import `models.user` absent du projet. Dans une copie et un environnement Python isolé, consignez dans le fichier `CLAUDE.md` à la racine de la copie les commandes exécutées, leur dossier et leur résultat ; demandez ensuite à un binôme de rendre compte de ce qui fonctionne avant de proposer une modification, puis de décider si la démonstration est prête. Comparez avec le [gabarit](demo-2-references-contexte/ressources/template-claude-md.md).

Avant une requête à un modèle, vérifiez sa destination et son coût ; retirez clés et identifiants de session des extraits partagés. Les essais du projet Python peuvent aussi être réalisés sans appel à un modèle.

Distinguez ce qui doit rester dans l'échange, ce que les fichiers permettent de retrouver et ce qui mérite une consigne durable. Par exemple : « Quand tu prépares une démonstration, sépare les résultats des tests et ceux du lancement. Indique pour chaque commande si elle a été exécutée et dans quel dossier. » Comparez votre règle au gabarit ou au brouillon proposé par `/init` ; votre binôme peut-il retrouver ce qui a réellement été exécuté et ce qui reste à vérifier ?

Pour préciser la passation, faites d'abord lire `@tests/test_utils.py` et identifier la partie exercée, puis ajoutez `@src/main.py` : quelle information manquait pour prévoir le démarrage ? Dans une nouvelle conversation, vérifiez que la consigne inscrite dans le projet permet de produire une note distinguant les résultats observés de ce qui reste à essayer.

Le carnet Vibe-01 montre une requête ponctuelle ; Vibe-02 conserve des reprises sur les collections Python. Dans l'[atelier d'exploration](../02-orchestration-taches/demo-1-agent-explore/README.md), décidez ensuite quelles pièces transmettre à un autre agent pour rendre son rapport vérifiable.

## Commandes essentielles

```bash
# Lancer une session interactive
claude

# Query ponctuelle (sans session)
claude -p "ta question ici"

# Continuer la dernière session
claude -c

# Changer de modèle
claude --model opus
claude --model sonnet
claude --model haiku

```

Dans la session interactive ouverte avec `claude`, saisissez `/help` pour l'aide, `/status` pour l'état de la configuration et `/init` pour générer un brouillon de `CLAUDE.md`.

## Concepts clés

### Modèles disponibles

| Modèle | Caractéristiques | Usage recommandé |
|--------|------------------|------------------|
| **Sonnet** | Équilibré, rapide | Usage quotidien, tâches variées |
| **Opus** | Plus puissant, réfléchi | Tâches complexes, architecture |
| **Haiku** | Très rapide, économique | Tâches simples, questions rapides |

### @-mentions

Les @-mentions permettent d'inclure du contexte dans votre conversation :

```
@fichier.py          → Inclut le contenu du fichier
@src/                → Inclut la structure du dossier
@package.json        → Inclut le fichier de config
```

### CLAUDE.md

Le fichier CLAUDE.md est la "mémoire projet" de Claude Code :

```markdown
# Mon Projet

## Stack technique
- Python 3.11
- FastAPI
- PostgreSQL

## Conventions
- Docstrings Google-style
- Tests avec pytest

## Commandes utiles
- `make test` : Lancer les tests
- `make dev` : Serveur de développement
```

## Ressources

- [Guide d'installation complet](../docs/INSTALLATION-CLAUDE-CODE.md)
- [Cheat-Sheet](../docs/CHEAT-SHEET.md)
- [Documentation officielle](https://docs.anthropic.com/en/docs/claude-code)
- [Questions proposées](demo-1-premiere-session/ressources/exemples-questions.md) pour compléter le journal, et [tâches de l'atelier](taches-demo.md) pour d'autres sujets d'exercice.

## Exercices bonus

1. **Explorer les modèles** : Posez la même question avec les 3 modèles et comparez les réponses
2. **CLAUDE.md avancé** : Ajoutez des sections pour les conventions de code et les commandes personnalisées
3. **Multi-fichiers** : Utilisez plusieurs @-mentions dans une même question

## Checklist de validation

- [ ] Claude Code CLI installé et fonctionnel
- [ ] OpenRouter configuré correctement
- [ ] Extension VS Code installée
- [ ] Première session interactive réussie
- [ ] @-mentions maîtrisées
- [ ] CLAUDE.md généré et personnalisé

---

**Prochaine étape** : [Atelier 02 - Orchestration de Tâches](../02-orchestration-taches/)
