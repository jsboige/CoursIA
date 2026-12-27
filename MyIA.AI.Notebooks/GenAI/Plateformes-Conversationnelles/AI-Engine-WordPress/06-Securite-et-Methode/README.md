# AI Engine — sécurité des supports et conformité visuelle

[↑ AI Engine pour WordPress](../README.md) · [Plateformes conversationnelles](../../README.md) · [Instance jetable](../instance-jetable/README.md)

Sur fond blanc, un titre doré peut donner son caractère à une page. Appliquez la même couleur au paragraphe qui suit. Le texte est toujours là, le lien fonctionne et le serveur répond normalement. Pourtant le lecteur doit maintenant faire un effort pour déchiffrer le message. **Quel test aurait pu prévenir la personne qui publie la page ?**

Le carnet transforme une charte graphique en règles que l’on peut confronter au rendu du navigateur. Les défauts ont été introduits à dessein dans des pages d’exercice. Comme on sait où ils se trouvent, on peut mesurer ce que détecte chaque contrôle. Cette démarche intéresse autant la personne qui relit un gabarit proposé par un assistant que celle qui écrit les tests. La lecture demande un peu de Python, de HTML et de CSS. Playwright s’apprend au fil de l’expérience.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Les résultats enregistrés permettent de suivre le raisonnement sans lancer de site.

- **Découvrir** · Lisez les [précautions de publication](#pas-de-secret-dans-les-supports), puis cherchez le défaut que laisse passer le premier test.
- **Approfondir** · Comparez les résultats de la [matrice de contrôle](#autour-de-01--lire-la-matrice-par-colonne).
- **Explorer** · Essayez de [mettre les détecteurs en défaut](#pour-aller-plus-loin--recherche) sur de nouvelles pages synthétiques.

## Pas de secret dans les supports

Un écran d’administration peut révéler un compte, un domaine, des extensions ou des contenus privés bien au-delà de la zone que l’on veut montrer. Pour les supports publics d’AI Engine et d’Open WebUI, gardez les adresses privées, identifiants, mots de passe et jetons dans la configuration locale exclue de Git. Seul le [modèle de configuration](../instance-jetable/.env.example) décrit les variables à renseigner. Vérifiez aussi les sorties des cellules avant de les partager.

Le [tour de la plateforme](../00-Tour-Plateforme/README.md) produit ses captures par script sur une installation jetable peuplée de données synthétiques. Ne publiez aucune capture d’une installation réelle, même retouchée. Pour décrire un usage réel, restez au niveau des rôles, des structures et des familles d’outils, sans noms, titres ni extraits privés. La [note de méthode du cas éditorial](../04-Cas-Usage-livresagites/livresagites-parcours.md#note-de-méthode--pourquoi-il-ny-a-aucune-capture) explique ce choix et [PRIVACY.md](../../../../../PRIVACY.md) précise les règles du dépôt.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Auditer la conformité visuelle](AIEngine-14-Auditer-la-conformite-visuelle-Python.ipynb) | Déclarer une charte, relever le style calculé dans Chromium et déterminer quels défauts échappent au test de structure. | Intégration, test, relecture éditoriale | [Matrice des résultats](#autour-de-01--lire-la-matrice-par-colonne) · [Parcours QA](../05-Playwright-AI-Engine/AIEngine-00-Parcours-QA-AI-Engine-Python.ipynb) |

Le protocole commence avec les pages du thème et leur ajoute des pages de démonstration, dont une référence et des variantes qui s’écartent chacune de la charte sur un point. Le premier contrôle demande une réponse HTTP 200, du texte et au moins un élément d’action. Les six pages le satisfont. Pour retrouver les défauts connus, le carnet interroge alors les couleurs, les fonds, les classes et l’opacité des éléments tels que Chromium les restitue après application des styles.

## Approfondissements — Licence avancée

### Autour de 01 — Lire la matrice par colonne

| Page de la maquette | Structure | Contraste | Couleurs surveillées | Apparence de bouton |
|---|---|---|---|---|
| Accueil | Conforme | Conforme | Conforme | Sans objet |
| Hello World | Conforme | Conforme | Conforme | Sans objet |
| Collection | Conforme | Conforme | Conforme | Conforme |
| Présentation | Conforme | **Échec** | Conforme | Sans objet |
| Nouveautés | Conforme | Conforme | **Échec** | Sans objet |
| Lettre | Conforme | Conforme | Conforme | **Échec** |

**Présentation.** Un paragraphe reprend le doré d’accent sur blanc. Le rapport de contraste calculé vaut **2,24**, en dessous des 4,5 exigés au niveau AA pour le texte courant. Le vert profond sur le même fond donne 9,72. Une couleur peut donc appartenir à la charte et rendre le texte difficile à lire. Le carnet cherche le rapport minimal parmi les textes relevés. Quand le fond est transparent, il remonte à la zone de contenu, puis à la page. Cette approximation ne couvre pas toutes les superpositions possibles.

**Nouveautés.** Cette fois le contraste des textes passe. Une couleur importée d’une palette générique apparaît pourtant dans le rendu. La colonne appelée `dominance` dans le carnet signale la présence d’au moins une couleur de la liste de surveillance, quelle que soit la surface occupée. Faites varier d’une unité le canal bleu de `#007bff`. La teinte voisine `#007bfe` échappe à cette comparaison exacte.

**Lettre.** Un lien d’abonnement est bien présent. Pour décider si l’action est reconnaissable, le carnet sélectionne les éléments d’après leurs libellés ou leurs classes. Il attend ensuite une balise `button` ou une classe de bouton connue, avec une opacité d’au moins 0,7. Le lien de la lettre échoue. La mention « Sans objet » des autres pages signifie qu’aucun appel à l’action ne répond au critère de sélection. Un lien ordinaire peut donc satisfaire le test de structure sans entrer dans cette dernière évaluation.

## Installation et prérequis — tous niveaux

Le carnet crée des pages publiques par l’API de WordPress. Utilisez exclusivement l’[instance jetable Maison Valmont](../instance-jetable/README.md) et son fichier local `instance-jetable/.env`. Depuis ce dossier, dans un environnement Python 3.10 ou plus récent, installez les outils puis ouvrez le carnet.

```bash
python -m pip install jupyterlab ipykernel requests python-dotenv playwright
python -m playwright install chromium
jupyter lab AIEngine-14-Auditer-la-conformite-visuelle-Python.ipynb
```

Le navigateur calcule le rendu sur processeur, sans appel à un modèle de langage. Pour travailler uniquement le calcul de contraste, la cellule qui définit `contraste_w3c` contient ses propres exemples et ne demande que la bibliothèque standard.

## Pour aller plus loin — Recherche

Commencez par un essai à l’aveugle. Une personne prépare une variante de la maquette et consigne le défaut introduit. Une autre écrit les règles avant de connaître cette variante. Pour chaque anomalie remontée, les exercices invitent à retrouver l’élément concerné et à produire un rapport par page. Ajoutez au bilan les défauts manqués et les fausses alertes. Quel verdict resterait défendable si le libellé d’un bouton changeait de langue ?

Cette séparation entre production et évaluation donne un usage concret à [Cadrer les agents](../../cadrer-les-agents.md). Quand un assistant propose une page, confiez les critères de publication à une référence indépendante de sa proposition. Le résultat de cet exercice couvre les propriétés effectivement mesurées. Il ne suffit à certifier ni l’accessibilité de tout un site ni la sécurité d’un assistant.

## Ressources — tous niveaux

- [WCAG 2.2](https://www.w3.org/TR/WCAG22/) donne le cadre normatif du contraste. La [documentation Playwright pour Python](https://playwright.dev/python/) explique comment relever les valeurs dans la page rendue.
- Le [cas d’usage éditorial](../04-Cas-Usage-livresagites/livresagites-parcours.md) permet de situer l’audit dans une chaîne de publication. [Mesurer la dérive d’un copilot](../03-Functional/03-1-Chatbots/AIEngine-09b-Mesurer-la-derive-d-un-Copilot-Python.ipynb) suit ce que deviennent les informations au fil des transformations.
- Le [parcours QA](../05-Playwright-AI-Engine/README.md) étudie un défaut qui dépend du moment où l’on observe. [Quand la vérification est verte et le système est cassé](../../../../../docs/reference/verification-verte-systeme-casse.md) rapproche ces situations.
