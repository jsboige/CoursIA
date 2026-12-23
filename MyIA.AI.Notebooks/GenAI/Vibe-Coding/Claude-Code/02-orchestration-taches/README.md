# Atelier 02 — Orchestration de tâches avec Claude Code

[← Découverte](../01-decouverte/README.md) · [Claude Code](../README.md) · [Assistant développeur →](../03-assistant-developpeur/README.md)

Cet atelier présente la délégation de tâches dans Claude Code. Vous utilisez Explore pour cartographier un projet, le mode Plan pour préparer une modification et les outils de recherche web pour vérifier une recommandation technique. Vous apprenez à réunir ces résultats dans un plan que le développeur suivant peut contrôler.

Les tests passent. Au premier lancement, le programme s’arrête sur un import. Un collègue vous conseille de lancer les tests autrement. Avant de lui répondre, pourriez-vous montrer sur le même dessin le chemin suivi par les tests et celui que prend le programme ?

Dans le [petit projet Python de l’atelier précédent](../01-decouverte/demo-2-references-contexte/ressources/projet-exemple/README.md), il suffit de quelques fichiers pour faire cette enquête. C’est aussi un bon terrain pour apprendre à déléguer. Quand vous confiez une recherche à un agent, **quelle pièce de sa réponse pourrez-vous donner à la personne qui poursuivra le travail** ? Pour comprendre l’échec du lancement, votre collègue aura besoin de la carte des imports, des commandes essayées et de la documentation qui explique comment Python cherche un module.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour découvrir**, dessinez les chemins d’import en suivant [la première enquête](#démo-1--cartographier-les-dépendances-avec-explore). Vous pouvez le faire hors ligne.
- **Pour pratiquer**, consacrez deux à trois heures aux démonstrations et à la relecture des documents produits. Gardez une copie du projet dans son état initial.
- **Pour animer la séance**, faites circuler les cartes et les plans sans les conversations qui les ont produits. Demandez à chaque groupe de retrouver un fait et de contester une hypothèse.

## Objectifs pédagogiques

- Utiliser l'agent Explore pour naviguer et comprendre une base de code
- Utiliser l'agent Plan pour concevoir des solutions structurées
- Effectuer des recherches web avec WebSearch et WebFetch
- Synthétiser des informations de sources multiples
- Comprendre comment Claude Code délègue aux sous-agents

## Prérequis

- Atelier 01 complété
- Claude Code fonctionnel
- Connexion internet (pour la recherche web)

## Durée estimée

**2 à 3 heures**

## Parcours principal — Structure de l’atelier

| # | Démonstration et durée | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Explore](demo-1-agent-explore/README.md) · 40 min | Délimiter une recherche et justifier chaque relation du diagramme par une lecture du code. | Découverte | [Cartographier les dépendances avec Explore](#démo-1--cartographier-les-dépendances-avec-explore) |
| 02 | [Mode Plan](demo-2-agent-plan/README.md) · 40 min | Transformer une décision sur un formulaire en un changement minimal accompagné de tests. | Licence | [Planifier la validation du formulaire](#démo-2--planifier-la-validation-du-formulaire) |
| 03 | [Recherche web](demo-3-recherche-web/README.md) · 30 min | Retrouver la portée d’un conseil technique dans sa documentation et l’éprouver dans le projet. | Licence | [Vérifier dans la documentation le chemin des imports Python](#démo-3--vérifier-dans-la-documentation-le-chemin-des-imports-python) |

## Concepts clés

### Agents intégrés de Claude Code

Selon la version et la configuration, Claude Code peut déléguer une partie du travail à des sous-agents. Les formulations du tableau sont des demandes possibles. Vérifiez dans le déroulé de la session quelle délégation a effectivement eu lieu.

| Agent | Fonction | Invocation |
|-------|----------|------------|
| **Explore** | Explorer et comprendre une base de code | Automatique ou "explore le projet" |
| **Plan** | Planifier des implémentations | Automatique ou "planifie comment..." |
| **General-purpose** | Tâches variées | Délégation selon la configuration |

### Outils de recherche

| Outil | Description | Usage |
|-------|-------------|-------|
| **Glob** | Recherche de fichiers par motif | `*.py`, `src/**/*.ts` |
| **Grep** | Recherche de contenu | Texte, regex |
| **WebSearch** | Recherche web | Documentation, actualités |
| **WebFetch** | Récupérer une page web | Contenu spécifique |

## Approfondissements — Démos et exercices

### Démo 1 — Cartographier les dépendances avec Explore

Relevez les composants principaux, leurs dépendances et les conventions de nommage. Conservez un exemple de chaque convention dans la documentation de l’architecture.

Le [programme principal](../01-decouverte/demo-2-references-contexte/ressources/projet-exemple/src/main.py) a besoin de fonctions de présentation et d’une classe `User`. Les [tests](../01-decouverte/demo-2-references-contexte/ressources/projet-exemple/tests/test_utils.py) importent directement des fonctions de `src.utils`. Sur la carte, les chemins se rejoignent dans le fichier des utilitaires. Un seul passe par `models.user`. L’import figure bien dans le programme, mais le module manque au dossier livré.

Demandez à Explore de produire la carte avec une liste des fichiers effectivement lus. Pour vérifier une flèche, retrouvez son origine avec `Grep`, repérez les fichiers candidats avec `Glob` et lisez la définition avec `Read`. Une flèche en pointillé peut alors exprimer une information précise. On sait qui demande `User` et on cherche encore qui le fournit.

**Exemple de demande pour la carte**

```text
Explore ce projet et explique-moi son architecture
```

### Démo 2 — Planifier la validation du formulaire

Précisez le besoin et estimez la complexité du changement à partir des fichiers touchés, des interactions à vérifier et des tests à écrire.

Dans le projet qui vient d’être cartographié, [`validate_email`](../01-decouverte/demo-2-references-contexte/ressources/projet-exemple/src/utils.py) refuse `a@b` et accepte `a@b.`. Cette observation pose une autre question. Que demande le formulaire ? Pour l’exercice, convenez de refuser un domaine terminé par un point. Pour vérifier que le plan est assez précis, demandez à un autre groupe de prédire le résultat des tests avant d’ouvrir l’éditeur.

> Décris le test qui échouera d’abord, celui qui doit continuer à passer et les fichiers à modifier. Laisse la question du démarrage dans une entrée distincte.

L’adresse `a@b.c` sert de témoin. Si le changement la fait rejeter, le formulaire a perdu une possibilité que vous vouliez conserver. La carte vous aide aussi à écarter du plan une réparation de `models.user` qui mérite sa propre enquête.

**Variante de planification pour le cache de fiches**

```text
Planifie comment ajouter une fonctionnalité de cache à ce projet
```

### Démo 3 — Vérifier dans la documentation le chemin des imports Python

La recherche web permet de comparer des approches et de suivre les évolutions d’une bibliothèque. Pour résoudre un problème concret, commencez par relever les versions auxquelles s’applique chaque recommandation.

Revenez au conseil de départ. Avec `WebSearch`, cherchez la page consacrée au lancement de pytest. Avec `WebFetch` ou votre navigateur, ouvrez [la documentation de la commande](https://docs.pytest.org/en/stable/how-to/usage.html). Relevez le passage sur `sys.path`. L’invocation par `python -m` ajoute le répertoire courant au chemin de recherche. Elle peut donc rendre un fichier existant accessible. Dans la copie fournie, où trouverait-elle la classe absente ?

Depuis la racine du projet d’exemple, avec pytest installé, comparez les deux observations.

```bash
python -m pytest -q tests/
python src/main.py
```

Dans un environnement isolé, les tests des utilitaires réussissent et le démarrage échoue sur `models`. La page explique le mécanisme de recherche de Python. La carte explique pourquoi ces résultats sont compatibles.

**Variante de recherche sur les recommandations de sécurité**

```text
Recherche les meilleures pratiques pour l'authentification JWT en 2026
```

## Installation — Préparer la délégation

Après la [découverte](../01-decouverte/README.md), ouvrez le projet dans [Claude Code configuré](../docs/INSTALLATION-CLAUDE-CODE.md). Consultez `claude --help` puis essayez `claude --permission-mode plan`. Le mode de la session encadre les actions autorisées. Le sous-agent Plan peut contribuer à la conception. Vérifiez dans le déroulé de la session quelles délégations ont eu lieu et quelles pages ont été consultées. L’accès au modèle et au web dépend de votre configuration.

## Points clés

### Quand choisir Explore, Grep ou Glob ?

| Approche | Avantages | Quand utiliser |
|----------|-----------|----------------|
| Agent Explore | Vue d’ensemble à vérifier sur les fichiers cités | Découverte, compréhension globale |
| Grep/Glob direct | Rapide, ciblé | Recherche précise connue |

### Quand planifier avant de modifier le code ?

| Mode | Avantages | Quand utiliser |
|------|-----------|----------------|
| Plan | Réflexion, validation, vision globale | Tâches complexes, architecture |
| Direct | Rapide, itératif | Tâches simples, corrections |

## Bonnes pratiques

1. **Explorez avant de coder** · Comprenez le contexte existant.
2. **Planifiez les tâches complexes** · Évitez les impasses.
3. **Vérifiez les sources web** · Les informations peuvent être datées.
4. **Combinez les approches** · Explore → Plan → Implémente.

## Commandes essentielles

Depuis le terminal du projet, lancez la session.

```bash
claude --permission-mode plan
```

Les blocs d’invites s’adressent à Claude Code. Les demandes de cache, d’API REST, de comparaison entre bibliothèques et de veille sur JWT sont des variantes de l’atelier. Rattachez les réponses à des versions et à des sources datées.

```text
Explore ce projet et crée une documentation d'architecture
```

```text
Planifie l'ajout d'une API REST à ce projet
```

```text
Recherche les différences entre FastAPI et Flask en 2026
```

```text
Récupère et résume la documentation de pytest sur les fixtures
```

## Checklist de validation

- [ ] J’ai demandé une exploration et relié une dépendance aux fichiers lus.
- [ ] Je peux retrouver une référence par une recherche ciblée sans reprendre toute l’exploration.
- [ ] Mon plan nomme les fichiers, la complexité attendue et deux tests du formulaire.
- [ ] J’ai distingué la recherche WebSearch de la consultation WebFetch et consigné les sources ou l’indisponibilité des outils.
- [ ] Ma synthèse relie la carte locale et la documentation à une observation vérifiable.

## Pour aller plus loin — Évaluer la fraîcheur des données du cache

Les [tâches de démonstration](taches-demo.md) étendent l’enquête à une application web. Planifiez un cache pour des fiches utilisateur, puis imposez que deux processus lisent la même fiche après une modification. Quel essai distinguerait une réponse rapide d’une réponse encore valable ? Confrontez le plan aux sources d’une veille technique. Conservez avec chaque recommandation la version étudiée et l’observation qui vous ferait changer d’avis.

## Ressources — Tous niveaux

Le [carnet Vibe-04](../notebooks/Vibe-04-Claude-CLI-Agents-Python.ipynb) illustre la recherche de symboles dans un autre programme. Comparez sa simulation aux appels visibles dans votre session et à la [documentation des sous-agents](https://code.claude.com/docs/en/sub-agents). Dans [l’atelier suivant](../03-assistant-developpeur/README.md), c’est une modification réelle que votre collègue devra pouvoir relire.

- [Guide des sous-agents](../docs/CONCEPTS-AVANCES.md#subagents-sous-agents)
- [Exécuter des agents en parallèle](https://code.claude.com/docs/en/agents) pour comparer les travaux que vous pouvez lancer simultanément et ceux qui dépendent d’un résultat précédent.
- [Bonnes pratiques de Claude Code](https://www.anthropic.com/engineering/claude-code-best-practices)
