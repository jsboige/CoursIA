# Moteur de traduction de CoursIA

Ce document présente publiquement le moteur de traduction qui sert le corpus
`translations/` : ce qu'il fait, ses trois couches, les langues cibles et ce qui
le verrouille. Il ne produit aucune traduction et ne modifie ni les CSV ni le
moteur ; l'état mesuré du corpus vit dans [`translations/README.md`](../translations/README.md).

## Ce que fait le moteur

Le moteur traduit les cellules de notebooks pédagogiques depuis la source
française vers les langues cibles, en passant par des fichiers CSV de
synchronisation. Il est livré par [`scripts/translation/translate_csv.py`](../scripts/translation/translate_csv.py),
une copie adaptée de l'outil de traduction du jeu Argumentum
(`tools/dnn_i18n/translate_game_rules.py` du sous-module Argumentum). Le
détail du fork — mapping des schémas, choix retenus, leçons tirées — est
documenté dans
[`docs/translation/argumentum-fork-mapping.md`](translation/argumentum-fork-mapping.md).

Le moteur lit un CSV `translations/<famille>/<série>.csv`, traduit les cellules
dont la colonne cible `text_<lang>` est vide, puis réécrit le CSV avec la
colonne traduite et son empreinte `hash_<lang>` cohérente avec les couches
d'extraction et de synchronisation. Le modèle par défaut et les points de
terminaison se règlent par variable d'environnement ; les clés d'API ne
proviennent que de l'environnement.

## Les trois couches

| Couche | Script | Rôle |
|---|---|---|
| T1 — Extraction | `scripts/translation/extract_cells_to_csv.py` | Découpe chaque notebook en cellules et produit le CSV pivot `text_fr`, avec `cell_id` stable et empreinte par cellule. |
| T2 — Synchronisation | `scripts/translation/check_translation_sync.py` | Vérifie que les CSV suivent les notebooks sources et que les colonnes cibles portent des empreintes cohérentes. |
| T3 — Traduction | `scripts/translation/translate_csv.py` | Traduit les cellules des colonnes cibles vides et réécrit le CSV. C'est la couche verrouillée. |

La liste des familles et de séries couvertes se lit dans
[`translations/README.md`](../translations/README.md).

## Les sept langues cibles

L'univers des langues cibles est une source unique de vérité dans le code ;
chaque nombre ci-dessous se relit par la commande indiquée, sans valeur
recopiée ici.

```bash
# Univers des langues cibles (en plus du pivot fr)
grep -n 'TARGET_LANGS =' scripts/translation/check_perimeter.py

# Noms affichés par le moteur
sed -n '/^LANG_NAMES = {/,/^}/p' scripts/translation/translate_prompts.py
```

## Ce qui est verrouillé

- **Activation par variable d'environnement** : le moteur refuse d'appeler une
  API tant que `TRANSLATE_ENABLED` n'est pas activé (`1`/`true`/`yes`/`on`).
  C'est un triple verrou avec l'option `--apply` et la présence d'une clé
  d'API dans l'environnement.
- **Exécution à blanc par défaut** : sans `--apply`, le moteur imprime le plan
  de traduction (cellules à traduire par langue) sans appeler d'API et sans
  modifier aucun fichier.
- **Cap dur par passe** : `--max-cells` borne le nombre de traductions
  d'une exécution.

La levée du verrou relève d'une décision du mainteneur sur l'EPIC #1650 ;
aucune traduction n'est lancée par cette page.

## Fournisseur Anthropic et traitement par lot

Depuis #35372, la couche T3 sait aussi appeler l'API Anthropic
(`--provider anthropic`) : la clé est lue dans l'environnement seul
(`ANTHROPIC_API_KEY`), l'adresse de l'API est écrite en dur
(`https://api.anthropic.com`) et le modèle par défaut est `claude-haiku-5-5`.
Le triple verrou ci-dessus s'applique sans changement.

- **Traitement par lot** (`--batch submit`, puis `--batch status` et
  `--batch collect`) : l'API Batch facture la moitié du prix d'un appel
  unitaire. Le moteur dépose un lot, s'arrête, puis relève les résultats plus
  tard sans déposer un nouveau lot ; cette relève ne vérifie pas la facture du
  fournisseur. Une réponse n'est posée que si elle est entière et si sa ligne
  porte l'empreinte de source notée au dépôt. Les nouveaux états enregistrent
  aussi une empreinte exacte du texte source, pour détecter une modification
  sans mise à jour de son empreinte déclarée. Les états plus anciens ne peuvent
  pas détecter cette modification : leur source doit être vérifiée manuellement.
  Avant un nouveau dépôt, le moteur vérifie aussi que l'empreinte déclarée
  correspond au texte source normalisé ; les anciens dépôts ne bénéficient pas
  de ce contrôle préalable. Les nouveaux états enregistrent également l'empreinte
  du texte cible et de ses métadonnées : une modification
  depuis le dépôt empêche leur écrasement. Pour les anciens états sans cette
  empreinte, seule une cible vide ou une réponse déjà appliquée est acceptée.
  Pour une copie `verbatim`, une empreinte source absente combinée à une ancienne
  empreinte cible suspend la copie avant mutation des lignes verbatim : elle ne
  doit pas accréditer une provenance devenue inconnue. Pour un lot, cette
  incohérence est contrôlée avant la consultation distante ; elle doit être
  corrigée avant de relever le lot, déjà potentiellement facturé. Après écriture du CSV, le
  lot est marqué relevé même si certaines réponses ont été refusées ou écartées. Avant
  cela, elles sont conservées dans un fichier JSON unique `.batch-rejected-*`
  voisin de l'état du lot, dont le chemin est affiché. Son suffixe
  `.batch-state.json` bénéficie de l'exclusion Git existante ; il ne s'agit pas
  d'un fichier d'état de lot. Il contient les réponses, identités et motifs de
  refus : il doit être protégé comme le corpus d'origine et ne doit pas être
  ajouté de force à Git. L'archive est d'abord écrite et synchronisée sous un
  nom `.batch-pending-*`, puis renommée ; les deux noms portent le suffixe ignoré
  `.batch-state.json`. Si l'écriture ou le renommage échoue, le lot reste non
  relevé et le CSV n'est pas remplacé ; le fichier temporaire conservé peut être
  incomplet et doit être vérifié avant utilisation. La récupération sélective et
  la réapplication automatique ne sont pas implémentées : les lignes restent à
  traiter et une nouvelle soumission peut être facturée. Chaque reprise peut
  créer une copie supplémentaire. Le dépôt et la relève du lot ainsi que la passe
  unitaire sont suspendus avant consultation du fournisseur si les lignes contiennent
  des colonnes hors schéma : l'écriture à schéma fixe les supprimerait. La lecture
  refuse également les noms de colonnes dupliqués avant de perdre leurs valeurs.
  Elle utilise une analyse CSV stricte : une citation non fermée interrompt la
  lecture au lieu de fusionner silencieusement les lignes suivantes.
  La relève
  suspend aussi un CSV sans lignes : son
  en-tête ne peut pas être vérifié à partir des lignes lues. Pour protéger le
  CSV existant, la relève et la passe unitaire écrivent dans un fichier temporaire
  voisin avant de le remplacer. Si l'écriture ou le remplacement échoue, ce fichier
  est conservé et son chemin affiché ; il peut contenir des traductions et
  doit être traité comme le CSV d'origine. En passe unitaire, l'appel fournisseur
  effectué avant l'échec peut déjà être facturé.
- **Compteur de dépense** (`--max-cost-usd`) : chaque passe écrit les jetons et
  leur coût estimé dans un fichier JSON. Un compteur illisible suspend la passe.
  Le seuil est vérifié après chaque appel et avant un nouveau lot : un appel ou
  un lot entier peut le dépasser, ce n'est pas un plafond garanti.
- **Barème** : pour Haiku 5.5, 0,10 USD en entrée et 0,50 USD en sortie par
  million de jetons ; au-delà de 100 000 jetons d'entrée par requête, ces tarifs
  sont multipliés par cinq. Source : [tarifs Anthropic](https://platform.claude.com/docs/en/about-claude/pricing),
  relevé le 30 décembre 2026. `--price-in` et `--price-out` fixent chacun un
  tarif constant ; un autre modèle exige les deux tarifs explicites. Le cache
  écrit est estimé au tarif une heure ; l'estimation n'est pas une facture.
- **Coupures** : l'état d'intention du dépôt (`status: submitting`, sans
  `batch_id`) précède l'appel payant ; le lot entre dans `billed_batches` du
  compteur avant le compteur lui-même. Un arrêt ou une réponse perdue après
  l'envoi peut laisser une facturation incertaine ; une réconciliation manuelle
  peut être nécessaire avant toute nouvelle soumission.

L'état d'un lot (`<csv>.batch-state.json`) et le compteur
(`<csv>.spend.json`) s'écrivent à côté du CSV et sont ignorés par Git. Pour un
lot Haiku non comptabilisé, la relève avec compteur est suspendue si l'état ne
précise pas si chaque tarif provient du barème par défaut ou d'une valeur
personnalisée : cette origine ne peut pas être déduite des seuls montants.
Les tests de cette voie tournent sans réseau.

## Cellules de code

Avec `--include-code`, seules les cellules de carnets dont le nom se termine
par `-Python` sont temporairement admises ; C#, Rust, Lean et les familles
inconnues sont refusés avant dépôt, ainsi qu'à la relève d'un lot existant.
À la relève, une ligne correspondante de famille refusée suspend tout le lot,
notamment ses autres résultats ; l'état est conservé. Un ancien lot sans type
attesté pour une ligne correspondante est également suspendu : le type actuel
ne prouve pas celui du dépôt. Le suffixe est une déclaration, pas une
vérification du noyau du carnet.

La consigne demande de ne traduire que les commentaires et les chaînes
présentées. Avant écriture, un contrôle mécanique compare les arbres Python ;
il ne garantit ni la conservation du sens ni l'identification de toutes les
chaînes de données : les noms simples `print`, `display`, `print_html` et les
modules `logging` ou `warnings` peuvent être masqués ou redirigés. Les noms nus
comme `log(...)` et les méthodes sur des récepteurs arbitraires comme
`objet.log(...)` ne sont pas admis comme affichage ; cela rejette aussi certaines
traductions valides, notamment les méthodes d'un logger instancié. Les appels avec un argument `file=`
explicite ou un dépaquetage de mots-clés ne sont pas traduits. Les appels dans
un bloc `with` ou `async with` sont aussi exclus, même si le contexte ne redirige
rien ; une redirection établie ailleurs reste possible. Pour `write`, seuls les récepteurs syntaxiques
`sys.stdout` et `sys.stderr` sont admis, sans prouver que `sys` n'est pas
masqué. Une revue humaine des chaînes modifiées reste donc indispensable.
Dans les segments affichables, la suite des nombres doit rester identique ;
les segments contenant un symbole monétaire, `%` ou un caractère numérique
non décimal restent figés. Cette vérification syntaxique ne garantit pas la
conservation du sens. Les libellés de certaines figures matplotlib sont admis
lorsque les imports et les variables de figure sont repérés localement sans
réaffectation ; cela ne prouve pas leur type à l'exécution. Le budget de sortie
utilise deux caractères par jeton pour le code, contre quatre pour le texte,
avec les mêmes bornes en traitement unitaire et par lot. Les unités abrégées
`kg`, `mg`, `lb`, `oz`, `km`,
`cm`, `mm`, `mL`, `°C` et `°F` sont également conservées dans chaque segment,
y compris après interpolation ; leur présence dans une prose ordinaire peut
entraîner un refus abusif. La détection ignore la casse, mais une graphie
détectée doit rester identique ; cette liste est limitée et les autres unités,
notamment en toutes lettres, ne sont pas garanties. Une
vérification humaine reste nécessaire. La CLI du contrôle
permet aussi de comparer deux notebooks ou un CSV pivot ; son lexeur pour les
autres langages ne constitue pas une garantie sémantique.

## Renvois

- État mesuré du corpus : [`translations/README.md`](../translations/README.md)
- Mapping du fork Argumentum → CoursIA : [`docs/translation/argumentum-fork-mapping.md`](translation/argumentum-fork-mapping.md)
- Schéma détaillé des CSV : [`scripts/translation/README.md`](../scripts/translation/README.md)
- EPIC de traduction : [#1650](https://github.com/jsboige/CoursIA/issues/1650)
