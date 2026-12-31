# Corpus d’argumentation — Qui garde le dernier mot ?

[↑ Trajectoires causales intégrées](../README.md) · [Fables](public/fables_tier.json) · [Fiches des témoins](references/chaplin_dictateur_1940.json)

L’Agneau a un argument difficile à réfuter. Il boit en aval du Loup. Comment aurait-il pu troubler l’eau qui arrive en amont ? Dans une autre fable, un loup famélique écoute un chien lui promettre le gîte et le couvert. Il remarque alors quelque chose sur le cou de son interlocuteur.

Dans les deux scènes, un détail matériel vient contrarier le récit de celui qui semblait pouvoir imposer ses conditions. Le premier loup mange pourtant l’Agneau. Le second s’enfuit, libre. **À quel moment une objection cesse-t-elle de compter ?**

Pour étudier la question, vous suivrez un texte depuis son édition jusqu’au graphe qui représente le débat. En chemin, il faudra distinguer les mots de l’auteur, les arguments choisis par le lecteur et ce qu’un programme peut conclure des relations qu’on lui donne. Avec les scènes du *Dictateur*, vous rencontrerez même un cas où l’on dispose d’un témoin, mais où donner un score ferait perdre l’information essentielle.

## Origine et autorité

Répertoire de corpus du port S6-B : le système d'extracts à tiers de la strate 6.
Design et scaffold d'origine : `jsboigeEpita/2025-Epita-Intelligence-Symbolique`
(`docs/coursia_contrib/s6_b_port_extracts_design.md`), dont le différement était
conditionné à l'acceptation de S6-A1 — PR EPITA #1516, mergée le 2026-07-24.
Code porté : [`ict/extracts_tiers.py`](../ict/extracts_tiers.py) ; validation :
[`ict/validate_extracts_tiers.py`](../ict/validate_extracts_tiers.py).

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour découvrir le corpus**, lisez les [deux fables](public/fables_tier.json) et cherchez qui, dans chaque récit, révèle la faiblesse de l’argument dominant.
- **Pour un premier calcul**, suivez [les deux fins du débat](#deux-fins-de-débat) puis [rejouez une objection](#installation-et-prérequis). Quelques notions de Python et de graphes orientés suffisent.
- **Pour préparer une expérience**, distinguez [les formes de diffusion](#ce-que-contient-le-dépôt) et décidez à l’avance dans quels cas [renoncer à la mesure](#renoncer-à-la-mesure).

## Parcours principal — De la découverte à l’expérimentation

| # | Notebook ou série | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Trajectoires de croyance](../ICT-Argumentation-BeliefTrajectories-Python.ipynb) | Suivre ce que l’arrivée d’un argument fait aux énoncés déjà acceptés. | Licence | [Calcul sur les graphes](../ict/argumentation.py) |
| 02 | [Spécimens et témoins](../ICT-Argumentation-BeliefTrajectories-Part2-SpecimensEtTemoins-Python.ipynb) | Confronter les sections 8bis et 8ter aux textes, puis lire les prédictions de la section 8quater avant les résultats. | Licence et master | [Transcriptions et provenance](public/fables_tier.json) |
| 03 | [Projet de synthèse en argumentation](../ICT-Argumentation-Capstone-Python.ipynb) | Distinguer une source indisponible, un passage codable et des canaux contradictoires. | Master et recherche | [Fiches du film](references/chaplin_dictateur_1940.json) · [Notice des cas historiques](encrypted/README.md) |

## Approfondissements — Licence et master

### Du vers à la flèche

Le [manifeste public](public/fables_tier.json) donne pour chaque fable la date de première publication, 1668, et l’édition utilisée pour la transcription, celle de 1678 chez Thierry et Barbin, relue sur Wikisource. L’orthographe est modernisée, notamment les accents et le *s* long. Le champ `bibliographie` permet de retrouver ces choix. Les identifiants `fable_001_ext_0` et `fable_002_ext_0` désignent les extraits respectifs du *Loup et l’Agneau* (I, 10) et du *Loup et le Chien* (I, 5).

Dans le premier récit, tracez une flèche de la réponse sur le sens du courant vers l’accusation initiale. La flèche signifie que l’acceptation de la réponse met en cause l’accusation. Le déplacement suivant est plus délicat. Le Loup accuse maintenant l’Agneau d’avoir médit de lui l’année précédente. Faut-il tracer une flèche vers la réponse sur l’eau ? Cette nouvelle accusation laisse intacte la question du courant.

Comparez le poème à la table de la section 8bis. La table condense et transforme une partie du dialogue. Elle introduit par exemple le père là où le texte donne « quelqu’un des tiens ». Sa clause finale `A4` rassemble en un argument la décision de punir et l’issue du récit. On peut en discuter la portée. Pourriez-vous justifier séparément chacune des attaques qu’elle porte contre les réponses de l’Agneau ?

Ce choix donne un sens précis à l’**englobement** dans l’expérience. Le Loup s’accorde le dernier mot sur ce qui compte encore comme argument. Une objection exacte peut ainsi perdre tout effet sans avoir reçu de réponse sur le fond.

### Deux fins de débat

Le [programme](../ict/argumentation.py) construit à chaque pas le sous-graphe des énoncés déjà arrivés. Il accepte les arguments sans attaquant, rejette ceux qu’ils attaquent et poursuit la propagation des justifications. Ce qui reste irrésolu garde le statut indécis. C’est l’étiquetage fondé, ou *grounded*. Un énoncé accepté au sens du graphe peut être faux dans le monde du récit.

| Moment du codage | *Le Loup et l’Agneau* | *Le Loup et le Chien* |
|---|---|---|
| Juste avant la dernière intervention | Les trois réponses de l’Agneau sont acceptées. | Le Chien a reconnu le collier puis minimisé la contrainte. L’objection sur la liberté de courir est rejetée. |
| Dernière intervention | `A4` attaque chacune des réponses. | `L4` refuse le marché. Il attaque à la fois la défense du Chien et la récompense promise. |
| Après propagation | Les trois réponses passent au statut rejeté. | L’objection sur la liberté redevient acceptable. Les trois interventions du Loup sont acceptées. |
| Bilan final, dans l’ordre accepté, rejeté, indécis | `(4, 3, 0)` | `(5, 4, 0)` |

Dans la seconde fable, celui qui prononce l’aveu décisif est le Chien lui-même. Dès le sixième pas, sa réponse sur le collier met en cause la promesse d’une vie meilleure et le peu d’effort annoncé. Pour comprendre pourquoi le Loup doit encore refuser au dernier pas, suivez le sort de son objection quand le Chien minimise la perte de liberté.

**Expérience.** Faites entrer la clause finale en premier, en gardant toutes les flèches. Le graphe achevé est identique. Son étiquetage final le sera aussi. En revanche, l’Agneau pourra-t-il encore faire accepter l’une de ses objections en cours de route ? Lire seulement la dernière ligne ferait disparaître la différence entre perdre la parole et n’avoir jamais pu la prendre.

### Ce que contient le dépôt

| Forme | Ce que le lecteur peut examiner | Ce qu’il faut conserver dans un relevé |
|---|---|---|
| [Textes publics](public/fables_tier.json) | Les fables du domaine public et leur notice bibliographique. | Identifiant de l’extrait, édition, transcription et version du codage. |
| [Cas historiques](encrypted/README.md) | La notice et le statut de diffusion des transcriptions de l’Anschluss (1938) et de Matsui (1933). | Le résumé autorisé, sans reproduire les textes. |
| [Références du film](references/chaplin_dictateur_1940.json) | Pour chaque scène, la provenance, la méthode d’observation et la prédiction formulée à l’avance. Les fiches restent sans transcription. | Identifiant de la scène, source effectivement lue et statut de la mesure. |
| Corpus hors dépôt | Les autres documents du fonds pédagogique d’origine restent dans leur environnement d’enseignement. | Aucune liste nominative de ces documents dans les fichiers publics. |

La notice de diffusion des cas historiques précise la portée du choix de stockage.

> **Ce que le chiffrement achète ici** : de la **non-indexabilité**, pas de la
> confidentialité. Dans un dépôt de cours public, la passphrase doit atteindre
> les étudiants — elle devient donc de fait publique. Ce que le chiffrement
> obtient réellement : le texte n'apparaît ni dans la recherche GitHub ni dans
> un scrape naïf, et son ouverture devient un geste délibéré. C'est suffisant
> pour l'usage visé ; ça ne doit pas être vendu pour autre chose.

## Les quatre tiers (source d'autorité : body #7742)

| Tier | Contenu | Forme dans le dépôt |
|---|---|---|
| **Public en clair** (`public/`) | œuvres du domaine public — La Fontaine, tier fables | texte versionné |
| **Chiffré** (`encrypted/`) | Anschluss 1938, Matsui 1933 (transcriptions circulant librement) | blob `*.json.gz.enc`, passphrase distribuée au cours |
| **Référence + fetch runtime** (`references/`) | les deux items Chaplin | **jamais vendorés** — droits Roy Export S.A.S. ; `fetch_method` + chemin, texte récupéré à l'exécution |
| **Hors CoursIA** | le reste du corpus EPITA | reste chez EPITA, chiffré, non énuméré |

(Formulation à figer telle quelle — arbitrage #7742.)

## Installation et prérequis

Dans un environnement virtuel avec Python 3.9 ou plus récent, placez-vous dans [`ICT-Series/`](../README.md), un niveau au-dessus du présent dossier. La commande `python -m pip install -e .` installe le [paquet de la série](../pyproject.toml). Les exemples suivants se limitent aux fables et aux métadonnées publiques, sans téléchargement à l’exécution.

```python
from ict import extracts_tiers

fables = extracts_tiers.load_public_definitions("corpus")
temoins = extracts_tiers.load_fetch_references("corpus")
print(extracts_tiers.opaque_summary(fables))
print([fiche["reference_id"] for fiche in temoins])
```

Le premier appel sélectionne les sources publiques, vérifie le schéma et les préfixes des identifiants, puis retire les champs `host_parts`. Le résumé donne `n_sources` et `n_extracts_total` égaux à 2. Il conserve les noms de source tels que `fable_loup_et_l_agneau`. Vérifiez donc ce que ces noms révèlent avant de diffuser un résultat. Le second appel lit les fiches du film. Il refuse une entrée portant un champ `text` ou `full_text`, même si ce champ est vide.

### Consulter les cas historiques

Depuis le même répertoire, [la notice des cas historiques](encrypted/README.md) indique comment préparer la variable `ICT_S6B_PASSPHRASE`. Le lecteur `load_encrypted_definitions(blob_path, passphrase=None)` consulte cette variable si l’argument est omis. En l’absence des deux, il lève une erreur. Pour contrôler le chargement, limitez la sortie au résumé prévu pour la diffusion.

```python
cas = extracts_tiers.load_encrypted_definitions(
    "corpus/encrypted/historical_cases.json.gz.enc"
)
print(extracts_tiers.opaque_summary(cas))
```

Gardez les transcriptions en clair hors du dépôt et des sorties de carnet. Lors de la construction de l’archive, `build_encrypted_tier` vérifie que chaque chemin fourni dans `plaintext_sources` est absent des fichiers suivis par Git.

### Rejouer les échanges de la fable

Voici comment rejouer le premier graphe avec le [moteur d’argumentation](../ict/argumentation.py). Les numéros pairs de 0 à 4 désignent les accusations, les impairs les réponses et le numéro 6 la clause finale.

```python
from ict import argumentation as arg

attaques = [(1, 0), (3, 2), (5, 4), (6, 1), (6, 3), (6, 5)]
graphe = arg.DungAF(range(7), attaques)
for ordre in ([0, 1, 2, 3, 4, 5, 6], [6, 0, 1, 2, 3, 4, 5]):
    etats = arg.belief_trajectory(graphe, ordre, include_empty=True)
    print([etat.get(1) for etat in etats])
    print(arg.belief_summary(etats[-1]))
```

`None` indique que la première réponse n’a pas encore été prononcée. Dans l’ordre du récit, elle entre avec le statut `in` et le perd au dernier pas. Quand la clôture arrive d’abord, la réponse entre directement avec le statut `out`. Remplacez maintenant l’ordre par son inverse. À quelles étapes compter les statuts suffit-il pour distinguer deux trajectoires ? À quelles étapes devez-vous retrouver l’identité de l’argument accepté ?

## Verrou nominatif

Le détail nominatif du corpus est **hors dépôt public**, à **quatre exceptions
décidées le 2026-08-31** (#7742) : les discours de l'**Anschluss (1938)**, de
**Matsui (1933)**, et les deux items **Chaplin — *Le Dictateur* (1940)**. La
ligne de partage n'est pas « historique vs fictionnel » mais **charge
politique vivante** : ce qui a un enjeu actuel reste chez EPITA, chiffré, et
cette liste-là ne se cite pas. Le fragment de meeting de Hynkel n'a aucune
transcription canonique : il est étiqueté **« fragment, pas reconstitution »**
partout où il va — c'est précisément ce qui en fait un contrôle honnête.

## Vie privée — invariants portés par le code

1. Le loader public (`ict.extracts_tiers.load_public_definitions`) ne sert que
   le tier public, vérifie des ids opaques (`fable_*`, `myth_*`, `legend_*`)
   et retire toute trace d'URL.
2. Le tier références ne porte **jamais** de texte (le loader le vérifie et
   refuse une fiche qui en porterait).
3. Tout artefact émis (summaries, stdout de validation) est opaque-id-only :
   `strip_text_fields` retire `text` et `full_text` avant émission.
4. Le constructeur de blob (`build_encrypted_tier`) **refuse** une source en
   clair suivie par git : le texte historique ne vit jamais en clair dans le
   dépôt.

## Usage

```python
from ict import extracts_tiers

# Tier public (fables, domaine public) — ids opaques, texte en clair
defs = extracts_tiers.load_public_definitions("corpus")

# Tier référence (fiches Chaplin — jamais de texte)
refs = extracts_tiers.load_fetch_references("corpus")

# Tier chiffré — passphrase par argument ou variable d'environnement
# ICT_S6B_PASSPHRASE (aucune valeur par défaut, jamais dans le dépôt)
hist = extracts_tiers.load_encrypted_definitions(
    "encrypted/historical_cases.json.gz.enc", passphrase="…")

# Toute émission passe par le summary opaque
print(extracts_tiers.opaque_summary(hist))
```

Dépôt du tier chiffré (une fois la passphrase de cours fixée) :

```bash
python -m ict.validate_extracts_tiers            # validation + round-trip
```

La passphrase se transmet par canal privé, jamais dans le dépôt, jamais sur
un dashboard (cf. règle secrets-hygiene).

## Copie locale du discours final (capstone d'argumentation)

Le capstone `ICT-Argumentation-Capstone-Python.ipynb` (témoin 2, section 7)
lit le discours final du *Dictateur* sur une **copie locale hors dépôt** dont
le chemin arrive par la variable d'environnement `ICT_CHAPLIN_SPEECH_HTML` :
aucune valeur par défaut, aucun chemin écrit dans le carnet (décision Q272,
#32980). À défaut de copie lisible, la cellule tente la page officielle de
l'ayant droit, puis l'instantané Wayback du 2 novembre 2026 ; sans source
lisible, elle déclare `SOURCE_INDISPONIBLE` et ne fabrique aucun extrait. La
variable désigne un fichier HTML ; le carnet n'en publie que la source lue,
l'empreinte SHA-256, la taille et les comptes.

```bash
# Exporter le chemin de la copie avant d'exécuter le carnet
export ICT_CHAPLIN_SPEECH_HTML="<chemin de la copie HTML>"
```

## Pour aller plus loin — Recherche

### Renoncer à la mesure

Les [fiches du *Dictateur*](references/chaplin_dictateur_1940.json) associent deux scènes du film de 1940. Avant d’ouvrir les sorties du carnet, écrivez ce que devrait faire un instrument qui reconnaîtrait la structure d’un discours, puis ce que ferait un instrument sensible seulement au décor ou à quelques mots.

**Le discours final.** Le barbier parle à la place du dictateur. L’expérience cherche une forme d’englobement avec une orientation inversée. Pour la retrouver dans le [volet sur les témoins](../ICT-Argumentation-BeliefTrajectories-Part2-SpecimensEtTemoins-Python.ipynb), regardez qui porte la dernière intervention et ce qu’elle fait aux arguments qui précèdent. Distinguez ce graphe construit à la main du test de disponibilité et de langue du projet de synthèse.

À la section 7 du [projet de synthèse](../ICT-Argumentation-Capstone-Python.ipynb), le deuxième témoin utilise une copie HTML locale hors dépôt si `ICT_CHAPLIN_SPEECH_HTML` désigne un fichier lisible. Pour une copie dont vous disposez légalement, définissez la variable avant de démarrer le noyau.

```bash
export ICT_CHAPLIN_SPEECH_HTML="/chemin/vers/la-copie-locale.html"
```

À défaut, la cellule essaie la [page de l’ayant droit](https://www.charliechaplin.com/en/synopsis/articles/29-The-Great-Dictator-s-Speech) puis une capture du 2 novembre 2026. Si les deux lectures échouent, elle rend `SOURCE_INDISPONIBLE`. La sortie enregistrée indique que la page officielle a répondu, avec l'empreinte SHA-256 du texte lu, le nombre d'énoncés codables et leur couverture. Le statut `MESURABLE` signifie que ce passage franchit le contrôle de langue. Pour conclure sur l’englobement, il faudrait encore justifier les arguments et les attaques.

**Le meeting d’ouverture.** La seconde fiche porte la mention **« fragment, pas reconstitution »**. Il n’existe pas de transcription canonique dans le protocole. La section 8quater emploie deux échantillons de test. Sur le canal principal, un pseudo-allemand inventé ne fournit aucun énoncé codable parmi les trois candidats. Les répliques proposées pour l’interprète en fournissent deux. Dès lors que le canal principal est incodable et qu’un autre porte le rôle `traduction`, le programme renvoie `REFUS:CANAUX_CONTRADICTOIRES` avant tout calcul de score. Ce test porte sur les rôles et la possibilité de coder le discours. Il ne vérifie ni le sens des deux échantillons ni la fidélité de la traduction au film.

Dans un tableau d’expériences, gardez des colonnes distinctes pour la source consultée, le canal analysé et la décision de mesurer. Remplacer un refus par zéro reviendrait à prétendre que l’instrument a mesuré une propriété absente. Pour le discours final, l’expérience peut s’arrêter faute de source. Pour le meeting, mesurer les phrases de l’interprète reviendrait à changer d’objet d’étude.

## Provenance des textes publics

- **Le Loup et l'Agneau** (Fables, I.10) et **Le Loup et le Chien** (I.5),
  Jean de La Fontaine — transcription modernisée (ſ→s, accents) de l'édition
  Barbin 1678 relue sur Wikisource (`Fables de La Fontaine (éd. Barbin)/1/…`,
  texte validé). Domaine public. Codage AF expert des deux spécimens :
  notebook `ICT-Argumentation-BeliefTrajectories-Part2-SpecimensEtTemoins-Python.ipynb` §8bis/§8ter.

## Ressources — Tous niveaux

- [Lecteurs et résumés](../ict/extracts_tiers.py) et [validateur du corpus](../ict/validate_extracts_tiers.py) pour examiner les règles de diffusion et les contrôles de format.
- [Trajectoires de croyance](../ICT-Argumentation-BeliefTrajectories-Python.ipynb) pour retrouver le passage du graphe fixe aux arrivées successives.
- [Exercices sur les spécimens et témoins](../ICT-Argumentation-BeliefTrajectories-Part2-SpecimensEtTemoins-Python.ipynb) pour modifier l’ordre ou la finesse du codage et vérifier quelles conclusions résistent.
