# 🔍 Recherche Web avec Roo

[← Recherche et synthèse](../demo-2-recherche/README.md) · [Orchestration des tâches](../README.md) · [Exercices](../taches-demo.md)

Vous cherchez le contraste minimal à respecter pour une date affichée sur la page d’inscription d’une conférence. Un premier résultat annonce 4,5 pour 1. Un deuxième indique 3 pour 1. Le troisième contient les deux nombres. Lequel transmettre à la personne chargée de la mise en page ?

Les trois outils présentés dans ce dossier permettent d’aborder des questions différentes. SearXNG aide à trouver les documents. Jinavigator en extrait le texte. Le navigateur vous permet de revenir à la page telle qu’elle se présente au lecteur. Vous allez suivre une même information à travers ces trois lectures, puis la confronter à un calcul.

## Introduction

Ce guide vous présente les différentes méthodes de recherche web disponibles dans Roo grâce aux Model Context Protocol (MCP). Ces outils permettent à Roo d'accéder à des informations en ligne actualisées et de les intégrer dans ses réponses.

> **Note d'intégration**: Les MCPs mentionnés dans ce document sont désormais organisés dans le dépôt principal selon la structure suivante:
> - **MCPs internes** (développés en interne): `mcps/internal/` (ex: jinavigator-server)
> - **MCPs externes** (intégrations avec des services tiers): `mcps/external/` (ex: searxng)

## Outils de recherche disponibles

Roo dispose de trois méthodes principales pour effectuer des recherches web :

1. **Navigateur intégré** : Permet à Roo de naviguer sur le web comme un utilisateur humain, en visualisant les pages et en interagissant avec elles.

2. **Jinavigator** (MCP interne): Convertit les pages web en format Markdown pour une meilleure analyse du contenu textuel, particulièrement utile pour les articles longs ou les documentations techniques.

3. **SearXNG** (MCP externe): Moteur de recherche méta qui agrège les résultats de plusieurs moteurs de recherche, offrant une vue d'ensemble des informations disponibles sur un sujet.

## Quand utiliser chaque outil ?

| Outil | Cas d'usage idéal | Avantages | Limitations |
|-------|-------------------|-----------|------------|
| **Navigateur intégré** | Sites interactifs, applications web, vérification visuelle | Voit exactement ce que vous voyez, peut interagir avec les éléments | Plus lent, consomme plus de ressources |
| **Jinavigator** | Articles longs, documentation, contenu principalement textuel | Extraction efficace du contenu, format structuré | Ne peut pas interagir avec les éléments dynamiques |
| **SearXNG** | Recherches générales, collecte d'informations variées | Rapide, résultats diversifiés | Moins précis pour l'analyse de pages spécifiques |

## Comment orchestrer ces outils ?

Le mode Orchestrator de Roo peut combiner ces différents outils de recherche pour obtenir les meilleurs résultats :

1. Utiliser **SearXNG** pour identifier les sources pertinentes
2. Employer **Jinavigator** pour extraire et analyser le contenu détaillé
3. Recourir au **Navigateur intégré** pour vérifier visuellement les informations ou interagir avec des éléments spécifiques

## Exemples d'utilisation

Consultez les guides spécifiques pour des exemples détaillés :

- [Utilisation du navigateur intégré](./navigateur-integre.md)
- [Extraction de contenu avec Jinavigator](./jinavigator.md)
- [Recherches avec SearXNG](./searxng.md)

## Bonnes pratiques

- Commencez par des requêtes précises pour obtenir des résultats pertinents
- Combinez plusieurs outils pour vérifier et enrichir les informations
- Utilisez le navigateur intégré avec parcimonie (consommation de ressources)
- Préférez Jinavigator pour l'analyse approfondie de contenus spécifiques
- Utilisez SearXNG pour les recherches générales et l'exploration initiale

## Intégration avec d'autres fonctionnalités

La recherche web peut être combinée avec d'autres capacités de Roo :
- Analyse de code après recherche de documentation
- Création de contenu basé sur des recherches
- Débogage avec référence à des solutions en ligne

## Installation et configuration

Pour utiliser ces outils de recherche web, vous devez installer et configurer les MCPs correspondants :

### Jinavigator (MCP interne)
```bash
# Depuis la racine du dépôt principal
cd mcps/internal/jinavigator-server
npm install
node ./dist/index.js
```

### SearXNG (MCP externe)
```bash
# Depuis la racine du dépôt principal
cd mcps/external/searxng
npm install
node ./dist/index.js
```

Pour plus de détails sur l'installation et la configuration des MCPs, consultez la documentation dans le dépôt principal.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour choisir un outil**, suivez le [parcours](#parcours-principal--découverte) en ouvrant les références à la main ou avec Roo.
- **Pour préparer une session**, vérifiez [les outils disponibles](#installation--les-outils-de-votre-session) et les paramètres de leurs appels.
- **Pour vérifier la décision**, [refaites la mesure](#approfondissements--du-texte-au-calcul) sur deux gris voisins.

## Parcours principal — Découverte

| Étape | Observation à garder | Ce qu'on y apprend |
|---|---|---|
| Repérage avec SearXNG | Titre, adresse, date et version du document | Reconnaître la source d’une réponse |
| Extraction avec Jinavigator | Intertitre, règle et exception qui suit | Délimiter un extrait sans changer sa portée |
| Vérification dans le navigateur | Emplacement de la règle dans la page d’origine | Distinguer une exigence de son commentaire |
| Application | Deux résultats calculés à partir des couleurs | Vérifier si une différence invisible à l’affichage compte pour la décision |

### Trouver le bon document

Essayez la requête `WCAG 2.2 1.4.3 contraste minimum texte`. Le [guide SearXNG](searxng.md) présente la recherche `searxng_web_search`, le choix de la langue, la pagination et le filtre temporel. Un filtre limité à la semaine vous aiderait-il à retrouver la version publiée en décembre 2024 ?

Cherchez ces deux documents dans les résultats ou ouvrez directement la [recommandation WCAG 2.2](https://www.w3.org/TR/2024/REC-WCAG22-20241212/) et la [fiche explicative du critère 1.4.3](https://www.w3.org/WAI/WCAG22/Understanding/contrast-minimum.html). Si vous connaissez déjà l’adresse, ouvrez-la directement ou essayez `web_url_read` lorsque votre serveur le propose. Notez le titre de la page réellement ouverte. Une liste de résultats peut renvoyer à plusieurs éditions du même document.

### Conserver la condition qui suit le nombre

Le [guide Jinavigator](jinavigator.md) propose de convertir une page en Markdown avec `convert_web_to_markdown`. Pour un texte long, `extract_markdown_outline` permet de repérer la section à extraire. Commencez par le titre *Contrast (Minimum)*. Cherchez ensuite le passage consacré au texte de grande taille, *Large Text*.

> Extrais le critère 1.4.3 en conservant son niveau, les sous-titres et les exceptions. Pour chaque seuil, indique le type de texte concerné. Repère aussi le lien qui donne la définition de « grande taille ».

Le premier seuil concerne ici le texte courant. La dérogation à 3 pour 1 concerne le texte de grande taille. Si vous arrêtez l’extraction juste après ce dernier chiffre, sa condition d’application risque de disparaître dans la synthèse. Ajustez la plage de lignes à la conversion que vous avez sous les yeux. Les numéros peuvent changer d’une extraction à l’autre.

### Revenir à la page d’origine

Ouvrez directement le [passage sur le contraste minimal](https://www.w3.org/TR/2024/REC-WCAG22-20241212/#contrast-minimum). Le navigateur conserve des indices qu’une extraction peut aplatir, comme l’imbrication d’une liste et la proximité entre un titre et son paragraphe. Suivez le lien vers la [définition de la taille du texte](https://www.w3.org/TR/2024/REC-WCAG22-20241212/#dfn-large-scale). Puis cherchez `4.499` dans la fiche explicative pour comprendre pourquoi l’arrondi importe.

Avec le [navigateur intégré](navigateur-integre.md), observez la page après chaque navigation ou défilement. Une coordonnée de clic relevée dans un exemple perd son sens dès que la fenêtre, le zoom ou la disposition change. Fermez la session d’essai après vérification.

## Installation — Les outils de votre session

Un navigateur ordinaire suffit pour comparer les deux documents publics. Le calcul ci-dessous utilise Python 3 sans bibliothèque supplémentaire.

Pour essayer la délégation, vérifiez dans votre installation de Roo Code quels serveurs MCP et quelles actions de navigation sont disponibles. MCP est le protocole de communication entre le client et les serveurs d’outils. Les guides voisins donnent des exemples de requêtes. Ce dossier ne distribue ni serveur de recherche ni service d’extraction. Comparez les noms et arguments des exemples avec les descriptions affichées par votre client avant d’autoriser un appel.

Le mode Orchestrator peut répartir la recherche, l’extraction et la relecture. Demandez à chaque étape de rendre l’adresse utilisée et le passage retenu. Limitez l’essai aux pages publiques. Une requête et une URL confiées à un service d’extraction peuvent quitter votre machine.

## Approfondissements — Du texte au calcul

Reprenez les définitions du [rapport de contraste](https://www.w3.org/TR/2024/REC-WCAG22-20241212/#dfn-contrast-ratio) et de la [luminance relative](https://www.w3.org/TR/2024/REC-WCAG22-20241212/#dfn-relative-luminance). Pour un gris neutre, les trois composantes sRGB sont égales. Après conversion en lumière linéaire, leur moyenne pondérée vaut donc la valeur d’une seule composante. Le blanc a une luminance de 1.

Enregistrez le code suivant dans `contraste.py` et lancez `python contraste.py`. Ici, `77` désigne la valeur hexadécimale d’une composante du gris `#777777`.

```python
def contraste_sur_blanc(gris):
    canal = int(gris, 16) / 255
    if canal <= 0.04045:
        luminance = canal / 12.92
    else:
        luminance = ((canal + 0.055) / 1.055) ** 2.4
    return 1.05 / (luminance + 0.05)


for gris in ("77", "76"):
    rapport = contraste_sur_blanc(gris)
    print("#" + gris * 3, f"{rapport:.4f}", f"{rapport:.1f}", rapport >= 4.5)
```

```text
#777777 4.4781 4.5 False
#767676 4.5422 4.5 True
```

Les deux couleurs donnent le même affichage à une décimale. La dernière colonne compare la valeur complète au seuil du texte courant. Pour retrouver ce résultat sur une page, vérifiez que le texte est opaque et que le fond est effectivement blanc. Une photographie en arrière-plan demanderait d’autres mesures.

## Pour aller plus loin — Recherche

Refaites l’enquête avec un lecteur chargé de défendre le seuil de 3 pour 1. Quelles informations sur la taille et la graisse du texte lui permettraient de soutenir sa position ? Conservez la requête, le passage avec son intertitre, le lien direct et votre conclusion. Si un outil manque, consignez comment vous avez obtenu l’information et ce que vous avez vérifié à la main.

## Ressources — Tous niveaux

- [SearXNG](searxng.md), [Jinavigator](jinavigator.md) et [navigateur intégré](navigateur-integre.md) pour consulter les exemples complets.
- [Méthodologie de recherche](../demo-2-recherche/ressources/methodologie-recherche.md) pour évaluer les sources avant la rédaction.
- [Synthèse et décision](../demo-2-recherche/README.md) pour rapporter l’essai à la page d’inscription.
