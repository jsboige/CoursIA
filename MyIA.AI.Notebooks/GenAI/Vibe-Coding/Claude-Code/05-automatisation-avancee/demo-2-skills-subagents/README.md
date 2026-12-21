# Skills et sous-agents — La dispersion qui disparaît

[← Commandes personnalisées](../demo-1-slash-commands/README.md) · [Automatisation avancée](../README.md) · [MCP et hooks →](../demo-3-mcp-hooks/README.md)

Un collègue propose de calculer l’écart-type en un seul passage sur les données. Le code est court et donne le bon résultat sur 0, 1 et 2. Vous ajoutez un milliard à chaque mesure. Les trois valeurs sont toujours espacées d’une unité. Le programme annonce pourtant une dispersion nulle.

Quelle consigne de revue aurait fait apparaître ce problème avant d’accepter la modification ? En **60 minutes**, vous allez écrire cette consigne dans un *skill*, une compétence réutilisable de Claude Code. Vous confierez ensuite une seconde lecture à un sous-agent. L’intérêt de deux lectures se mesure ici à la qualité de l’expérience qui permet de les départager.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour explorer le phénomène**, exécutez [le petit calcul](#parcours-principal--découverte) avec Python et confrontez-le à la sortie du carnet.
- **Pour construire votre première compétence**, préparez [le projet d’essai](#installation--une-compétence-locale), puis testez la consigne sur deux fichiers très différents.
- **Pour organiser une revue à plusieurs**, regardez [ce que reçoit chaque lecteur](#approfondissements--une-seconde-lecture-indépendante) et cherchez quelles observations pourraient contredire sa conclusion.

## Parcours principal — Découverte

| Étape | Essai | Ce qu'on y apprend |
|---|---|---|
| Revue Python · 15 min | Déplacer les trois mesures de la même quantité | Formuler une propriété qui doit rester vraie |
| Compétence locale · 15 min | Invoquer la même instruction sur deux fichiers | Délimiter les cas auxquels la consigne s’applique |
| Sous-agent · 15 min | Confier le calcul de référence à un second lecteur | Choisir le contexte qui lui sera nécessaire |
| Synthèse · 15 min | Comparer les prédictions aux sorties | Arbitrer entre lisibilité, coût et exactitude |

Dans un dossier d’essai, créez `mesures.py` avec cet extrait inspiré du [carnet Vibe-04](../../notebooks/Vibe-04-Claude-CLI-Agents-Python.ipynb). Pour cette expérience, la série contient toujours au moins une valeur.

```python
from math import sqrt


def dispersion(valeurs):
    total = carres = 0.0
    for x in valeurs:
        total += x
        carres += x * x
    n = len(valeurs)
    moyenne = total / n
    return sqrt(max(0.0, carres / n - moyenne * moyenne))


for debut in (0.0, 1e9):
    serie = [debut, debut + 1, debut + 2]
    print(f"{dispersion(serie):.4f}")
```

Avant de lancer `python mesures.py`, dessinez les trois positions autour de leur moyenne. Dans chaque cas, les écarts valent −1, 0 et 1. Leurs carrés ont pour moyenne deux tiers. L’écart-type de population, sa racine carrée, vaut environ **0,8165 dans les deux cas**.

Sur le second jeu de données, la fonction peut afficher `0.0000`. Pour obtenir une quantité de l’ordre de l’unité, elle soustrait deux nombres proches de dix à la puissance dix-huit. À cette échelle, les flottants employés par Python ne représentent plus chaque entier. Les arrondis ont effacé l’information recherchée avant même que `sqrt` entre en jeu. Le `max` protège contre une racine d’un nombre négatif. Comment pourrait-il restituer les chiffres perdus ?

Dans Vibe-04, le calcul qui commence par la moyenne puis parcourt les valeurs une deuxième fois donne `0.8165` sur la série décalée. La formule ci-dessus y donne zéro. Une troisième méthode, qui actualise progressivement la moyenne et la somme des carrés des écarts, retrouve `0.8165` en un passage. La contrainte de parcours unique laisse donc encore un choix d’algorithme.

## Installation — Une compétence locale

Python 3 suffit pour exécuter le calcul. Pour essayer la compétence, utilisez [Claude Code configuré](../../docs/INSTALLATION-CLAUDE-CODE.md) dans votre projet d’essai. Consultez `claude --version` et la [référence des skills](https://code.claude.com/docs/en/skills). Le mode sûr décrit dans le [guide des carnets](../../notebooks/README.md) désactive notamment les skills. Conservez ce mode pour les expériences qui exigent un environnement isolé des personnalisations.

Créez à la racine du projet le dossier `.claude/skills/revue-calcul/` puis, à l’intérieur, un fichier `SKILL.md` contenant ce texte.

```markdown
---
name: revue-calcul
description: Relire le calcul de dispersion d'une série numérique en Python.
disable-model-invocation: true
---

Lis le fichier demandé sans le modifier.
Identifie la quantité à préserver et cite la ligne qui la met en jeu.
Propose deux séries non vides qui ne diffèrent que par une translation.
Précise le résultat attendu à la main avant de proposer un test.
Sépare les résultats observés des prédictions.
Si le fichier ne calcule aucune dispersion, signale-le et arrête la revue.
```

L’en-tête YAML nomme la compétence et en décrit la portée. L’option `disable-model-invocation` réserve ici l’initiative à l’utilisateur. Le corps du fichier donne une méthode de travail. Vous pouvez l’enrichir plus tard d’un dossier `examples/` contenant les cas qui ont permis d’affiner la consigne.

Ouvrez une session à la racine du projet. Vérifiez la présence de la compétence dans le menu des commandes. Lancez `/revue-calcul mesures.py` avec des permissions limitées à la lecture. Cherchez une prédiction chiffrée et un renvoi à la soustraction dans le code. Puis créez `bonjour.py` contenant seulement `print("Bonjour")` et lancez `/revue-calcul bonjour.py`. Cette fois, la réponse utile est brève. Il n’y a aucune dispersion à examiner.

Que savez-vous à ce stade ? Le nom est visible, vous avez explicitement lancé la compétence et vous pouvez juger le respect de son périmètre. Pour savoir si un autre contexte de travail a été ouvert, il faut une observation supplémentaire.

## Approfondissements — Une seconde lecture indépendante

Un sous-agent démarre avec son propre contexte. La conversation qui précède et le contenu du skill déjà invoqué peuvent manquer à son raisonnement. Énoncez ce qu’il doit faire sans lui dicter votre diagnostic.

> Confie à un sous-agent Explore la lecture seule de `mesures.py`. Demande-lui de calculer l’écart-type de population attendu pour chacune des deux séries, de repérer une source d’erreur possible et de proposer une vérification indépendante. Rapporte son raisonnement et les lignes qu’il cite.

Inspectez l’activité de la session. Si elle montre un appel de sous-agent, relevez la mission transmise et le résultat retourné. Si la session principale répond seule, notez que la délégation reste à vérifier. De même, `--permission-mode plan` règle les permissions de la session. Pour identifier l’intervention d’un sous-agent Plan, cherchez l’appel correspondant.

Vibe-04 permet de pratiquer cette lecture des traces. Vous y trouverez des réponses d’exploration et de planification, des rôles simulés par des consignes et une section où l’exécution parallèle reste désactivée. Plus loin, sur une autre fonction, `normalize_data`, une relance indépendante de pytest affiche **19 réussites** et un code de retour nul. Le carnet peut aussi reconstruire le fichier de tests à partir de la réponse textuelle si le fichier manque. La sortie de pytest permet-elle de savoir qui a écrit le fichier ? Que dit-elle de la justesse de notre formule de dispersion ?

### Passer de la revue au choix d’une modification

Confiez à un lecteur la comparaison des coûts de calcul et à un autre la conception d’un test de non-régression. Rassemblez leurs conclusions dans un court rapport. Pour chaque changement proposé, précisez le bénéfice attendu, la propriété à préserver et l’essai qui tranchera. Si votre application lit les mesures dans un flux impossible à rejouer, la méthode en deux passages pourrait être exacte et pourtant inapplicable.

## Pour aller plus loin — Recherche

Construisez une compétence de conception d’API. Pour une ressource de votre projet, regroupez dans `templates/` un modèle de route, un schéma de données et un exemple de réponse d’erreur. Vérifiez chaque chemin depuis `SKILL.md`. Si le projet emploie FastAPI, remontez d’une route à son service et assurez-vous que les imports du modèle existent vraiment. Où situer la règle de pagination pour que deux routes indépendantes restent cohérentes ?

Pour l’exercice final, choisissez une compétence de revue, de génération de tests, de documentation ou d’aide à la migration. Livrez les instructions, un exemple pertinent, un contre-exemple et vos observations. Pour une revue plus large, incluez dans le rapport les questions de qualité, de protection des données, de performance et de tests qui affectent réellement votre projet.

## Ressources — Tous niveaux

- [Tâches 2, 3 et 6](../taches-demo.md) pour passer du lecteur de code au rédacteur de tests et comparer les rôles.
- [Référence des sous-agents](https://code.claude.com/docs/en/sub-agents) pour vérifier les outils, le contexte et les possibilités de délégation de votre version.
- [MCP et hooks](../demo-3-mcp-hooks/README.md) pour suivre séparément l’appel d’un outil et l’action déclenchée à son retour.
