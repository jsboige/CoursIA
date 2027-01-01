# Versions de bibliotheques chargees par les carnets

> REFERENCE — vivante — dernière révision 2026-12-28

Organe : `scripts/notebook_tools/check_lib_versions.py` — manifeste :
`scripts/notebook_tools/lib_versions_manifest.json` — issue : #23073.

## Pourquoi cet organe existe

Mandat du mainteneur (2026-10-28, a propos de #23047) : « Ca meritera un
organe pour stabiliser les versions d'API et de libs, car ce genre de
regressions sont parmis les plus terribles et incidieuses. C'est toute une
serie de notebook qui peut exploser. »

Le cas declencheur tenait en une cellule : `SymbolicAI/_archive/Tweety.ipynb`
(celle 6) reecrivait

```python
TWEETY_VERSION = "1.28"
BASE_URL = f"https://tweetyproject.org/builds/{TWEETY_VERSION}/"
```

alors que l'organe de serie (`SymbolicAI/Tweety/scripts/download_tweety_tools.py`,
l.54) fixe `TWEETY_VERSION = "1.30"` et telecharge depuis Maven Central
(l.57). Le chemin `tweetyproject.org/builds/<version>/` repond **404** depuis
#12789 — et le carnet archive s'est donc reexecute avec des JARs copies hors
du depot, que personne ne peut rejouer.

> **Le cas corpus a ete repare sur `main`** (#23047, commit `d5e44a0919d6`) :
> le carnet archive est desormais provisionne par l'organe de la serie. L'organe
> et son motif sont **conserves** — ils decrivent la *classe* de defaut
> (reclaration locale d'une version que la serie fixe + provisionnement hors de
> l'organe), pas un carnet particulier. Le controle positif du depot rejoue
> desormais cette classe sur une charge utile synthetique : un controle pose
> sur un corpus converge tomberait au sol sans que l'organe ait change.

Un carnet isole est un incident. Pour une bibliotheque partagee par une
serie, l'enjeu est autre : sans reference commune, chaque re-execution peut
charger une autre version, et la rupture d'API apparait carnet par carnet,
des mois plus tard, parfois en silence.

## Ce que l'organe mesure

Trois classes, sur les **cellules code** des carnets :

| classe | ce qui est releve |
|---|---|
| epinglage NuGet | `#r "nuget: IKVM, 8.15.0"` (la virgule peut suivre sans espace) |
| epinglage pip | une **commande** d'installation : `pip install x==1.2.3` (ou `%pip` / `!pip`). Une version citee dans un commentaire ou dans une chaine n'est pas un epinglage |
| version locale | un carnet qui **redeclare** un symbole que l'organe de serie possede (`TWEETY_VERSION = "1.28"`) |
| provisionnement etranger | une URL de telechargement hors de l'organe de serie (ici `tweetyproject.org/builds/`) |
| epinglage flottant | `#r "nuget: Google.OrTools"` ou `pip install mealpy` — la version n'est pas fixee (cf #23086) |
| version **chargeee** | la version reellement chargee, lue dans les **sorties commitees** (`torch 2.13.0+cu126`) — pour les bibliotheques qu'aucune cellule n'epingle (cf la section suivante) |
| fait de siège | la version du **poste qui a exécuté le carnet**, lue dans la bannière de sortie — pour les sièges déclarés au manifeste (cf « Verrou de siège d'exécution ») |

## Les deux modes, et pourquoi ils diffèrent

| mode | commande | ce qu'il dit |
|---|---|---|
| **recensement** | `python scripts/notebook_tools/check_lib_versions.py --census` | l'etat du depot : pour chaque bibliotheque, la version canonique et tous les epinglages rencontres, avec le classement de chaque ecart. Il **decrit**, il ne juge aucune PR — mais il **valide le manifeste avant de lire** (#29242) : sur un manifeste casse (allowlist sans motif, verrou de siege sans fait, identifiant manquant ou en double) il rend `rc 2` comme les gardes, son tableau restant affiche |
| **garde (delta)** | `python scripts/notebook_tools/check_lib_versions.py --changed origin/main...HEAD` | ce que la PR **introduit** : comparaison des epinglages base -> tete |
| **garde (etat)** | `... --state` ou des chemins explicites | l'etat brut d'un carnet : tout epinglage != canonique |

Le delta n'est pas un detail d'implementation, c'est la **semantique** de la
garde. Un epinglage deja present et non touche par la PR est une derive
historique : elle se traite par la convergence (l'issue la classe), pas par
un rouge sur une PR qui n'a rien fait de mal. Le provisionnement etranger,
lui, est signale **sur l'etat** : son dommage se produit a l'execution, pas a
l'edition.

## Le manifeste : une source par bibliotheque

Quand un organe de serie fixe deja la version, le manifeste **pointe** vers
lui (`canonical_source: "organ"`) et la valeur est lue a l'execution :

```json
{
  "id": "Tweety",
  "ecosystem": "tweety",
  "canonical_source": "organ",
  "organ_path": "MyIA.AI.Notebooks/SymbolicAI/Tweety/scripts/download_tweety_tools.py",
  "organ_symbol": "TWEETY_VERSION",
  "local_symbol": "TWEETY_VERSION"
}
```

Deux surfaces qui recopient la meme valeur finissent par divergir — c'est
exactement la regression que l'organe doit empecher. Pour NuGet et pip, la
version canonique est portee par le manifeste.

Chaque ecart declare porte une **decision** et son **motif ecrit**. Le
vocabulaire du classement (celui du recensement) est :

| classement | sens | ce que la lane doit en faire |
|---|---|---|
| `canonique` | la version fixee par le manifeste ou par l'organe de serie | rien : c'est la cible |
| `justified` | l'ecart est **motive** dans le depot (contrainte reelle de la serie) | rien : l'ecart est assume |
| `to_converge` | l'ecart n'a **aucun motif ecrit** dans le depot | converger le carnet vers la canonique |
| `a_classer` | l'ecart est **constate mais pas arbitre** : aucune decision n'est ecrite pour lui | l'arbitrage a lieu ; tant qu'il n'est pas arbitre, l'ecart reste visible |

Une divergence `justified` ne dispense pas d'une entree d'allowlist :
l'allowlist est ce qui eteint le constat, pour les carnets nommes, et elle
porte elle aussi un motif. Une entree d'allowlist **sans motif ecrit** est
refusee au chargement du manifeste : une allowlist sans motif n'est pas une
justification.

## Version **chargeee** : quand l'epinglage n'existe pas

Toutes les bibliotheques du manifeste ne sont pas epinglees dans le corpus.
`torch` et `numpy` en sont l'exemple : la serie RL declare `torch>=2.0` dans
son `requirements.txt`, jamais dans une cellule, et la version reellement
chargee ne se lit que dans les **sorties commitees**.

Une bibliotheque declaree `observe_outputs: true` (ecosysteme `observed`) est
donc relevee dans les sorties, et non dans les lignes d'epinglage :

```json
{
  "id": "torch",
  "ecosystem": "observed",
  "observe_outputs": true,
  "canonical_by_series": [
    { "series": "ML/ApprentissageParRenforcement", "canonical": "2.13.0" },
    {
      "series": "ML/Vision",
      "canonical_source": "artifact",
      "organ_path": "MyIA.AI.Notebooks/ML/Vision/requirements.txt"
    }
  ]
}
```

Deux mecanismes cohabitent :

- **`canonical_by_series`** — la version attendue peut differer d'une serie a
  l'autre. Le **prefixe le plus long** gagne
  (`ML/ApprentissageParRenforcement/PostTraining` decrit une sous-serie plus
  fine que `ML/ApprentissageParRenforcement`), et la frontiere d'un prefixe est un
  **segment** : `ML` ne couvre pas `ML.Net`. Une serie non couverte retombe
  sur la canonique unique de la bibliotheque.
- **`canonical_source: "artifact"`** — la version est lue dans un artefact de
  la serie au moment de l'execution (`torch==2.14.0` dans le `requirements.txt`
  de `ML/Vision`). Le manifeste **pointe**, il ne recopie pas. Un `>=` est
  lu comme un plancher.

Pour une bibliotheque **observee**, la canonique d'une serie est un
**plancher de convergence**, pas une version exacte : la serie tourne
legitimement sous plusieurs versions voisines (2.13 et 2.14 dans la serie RL,
2.13 a 2.14.1 dans `ML/Vision`), et elle converge vers le haut. Seul un
version **inferieure** au plancher est un recul ; une version superieure n'est
pas un defaut. C'est ce qui distingue cette semantique de celle des
epinglages, ou un ecart dans les deux sens est signale.

Le tag de construction local (`+cu126`) est **retire** avant la comparaison :
`2.14.0+cu126` est la meme release que `2.14.0`. Sans cette normalisation, le
comparateur de versions traiterait le suffixe `+` comme un marqueur de
pre-publication et classerait la quasi-totalite des carnets en recul.

La version relevee doit avoir **trois composantes numeriques** : la notation
scientifique (`2.22e-16`) et les metriques (`numpy=0.4014 | torch=0.4007`)
ne sont pas des versions.

Le recensement sort une section **« Carnets en dessous de la canonique de leur
serie »**, qui nomme le carnet, la serie, la version chargee et la canonique
applicable. C'est la liste que la convergence traite ; la garde de PR, elle,
ne signale que ce qu'une PR **introduit** (cf #23941 : un carnet re-execute
sous 2.9.0 alors que la base portait 2.14.0).

Les **decompils ne sont jamais recopies** dans le manifeste ni dans cette
page : le nombre de carnets par version, les epinglages flottants et le
classement de chaque ecart sont produits par le recensement, seul a jour sur
le corpus.

## Verrou de siège d'exécution (#29157)

Les classes ci-dessus lisent ce qu'une **cellule** écrit. Elles ne voient pas
le **poste** qui a exécuté le carnet. Un carnet C# exécuté par .NET Interactive
imprime pourtant, dans une cellule de sortie, une **bannière de siège** : des
segments `Libellé version` séparés par un tube, qui disent les versions du
poste qui a produit les sorties — runtime, interpréteur chargé par Python.NET,
bibliothèques. Aucune cellule ne les épingle. Une ré-exécution sur un autre
poste change donc cette bannière **et les nombres des sorties** sans qu'aucun
épinglage ne bouge : les gardes des épinglages ne voient rien, et les sorties
committées ne sont plus reproductibles.

Le manifeste porte pour cela une section `seats` : un siège par poste
d'exécution, les carnets qu'il verrouille, et les **faits** que leur bannière
doit porter.

```json
{
  "id": "<nom du siege>",
  "series": ["ML/PythonDonnees", "ML/Vision", "ML/DataScienceWithAgents"],
  "languages": ["C#"],
  "facts": [
    { "id": "numpy", "labels": ["NumPy"], "expected": "<version>" },
    { "id": "pythonnet", "labels": ["Python.NET"] }
  ]
}
```

### Ce qu'un siège couvre

- **Une ou plusieurs séries** (`series`), **bornées par le langage du kernel**
  (`languages`). `series` est une chaîne (un siège, une série) ou une liste
  de préfixes : l'éclatement de `DataScienceWithAgents` (#17417) a dispersé
  la série en sous-séries (`ML/PythonDonnees`, `ML/Vision`...) qui partagent
  le même poste .NET d'exécution — le siège déclare alors toutes ses
  sous-séries. Chaque préfixe s'applique à la frontière d'un segment, comme
  pour `canonical_by_series`.
  Une série peut mélanger les kernels, et des kernels différents s'exécutent
  sur des postes différents : les carnets Python d'une série .NET impriment
  eux aussi une bannière à tubes, avec les versions de leur propre
  environnement. Sans la borne de langage, le verrou du poste .NET ferait des
  constats sur le poste Python. `languages` vide couvre la série entière.
- Le langage se lit dans `metadata.kernelspec.language` (`C#`, `csharp` et
  `CSharp` disent le même) ; à défaut, dans le nom du kernel. Un carnet de la
  série qui ne déclare **aucun** langage est **hors de portée du verrou** : le
  recensement le nomme (`sans langage de kernel déclaré`), c'est à corriger.

### Comment la bannière se lit

- Une ligne de sortie est une bannière si elle contient le séparateur ` | `
  et au moins un libellé déclaré par un fait du siège.
- Dans chaque segment, **le libellé d'une version est le mot qui la précède
  immédiatement**. Un segment peut porter plusieurs faits :
  `Configuration 2.2 : Python 3.13.16` porte le fait `Python 3.13.16` ; un
  segment sans version (ligne de compilation, `packaged by …`) n'en porte
  aucun.
- Un libellé se compare **exactement**. `Python`, alias de `CPython`, ne lit
  jamais le segment `Python.NET`, qui est un autre fait.
- Une ligne de résultats à tubes (`écart = 1.738E-003 | …`) n'est pas une
  bannière : le mot collé au nombre est `=`.
- Le marqueur de construction local fait partie de la version lue : deux
  builds d'une même release sont deux versions, pour le siège. Les deux
  formes de marqueur sont lues (`+cpu`, `+cu128`, `-local`, `-rc1`) : un
  build local écrit avec un tiret est aussi un build.

### Ce que le verrou dit

- **Une égalité, pas un plancher.** Une version supérieure au verrou est un
  écart autant qu'une version inférieure : le poste de référence est une
  configuration, pas un minimum. La comparaison est celle des épinglages
  (composantes complétées : une version d'assembly à quatre composantes
  répond au verrou à trois).
- **Un fait est verrouillé là où il est observé.** Un carnet dont la bannière
  ne porte pas un fait n'échappe pas au verrou pour ceux qu'elle porte.
- Les segments qu'aucun fait ne désigne sont **rapportés par le recensement**
  (`hors verrou`), pas verrouillés : les déclarer est une décision, pas un
  effet de lecture.
- Un carnet du siège **sans bannière** est un **avis**, jamais un constat :
  la version du poste qui a produit ses sorties n'y est pas vérifiable.

### Où la valeur attendue vit

Chaque fait porte soit `expected`, soit seulement l'`id` d'une bibliothèque de
la section `libraries` : la version verrouillée est alors sa canonique,
**lue à l'exécution et jamais recopiée**. Un manifeste de siège est refusé au
chargement — rc 2, avant toute lecture de carnet — quand un fait n'a **aucune
valeur verrouillée**, quand il nomme une bibliothèque `observed` sans
`expected` (sa canonique est un plancher, pas un verrou), quand un `expected`
recopie la canonique d'une bibliothèque qui couvre déjà la série, quand deux
faits se partagent un libellé, ou quand un `expected` n'est pas une version.
Un verrou sans valeur ne verrouille rien : un vert le ferait croire.

### Ce que chaque mode en fait

| mode | siège |
|---|---|
| **recensement** | par siège : carnets couverts, langage, carnets sans bannière, carnets sans langage de kernel, versions lues par fait, segments hors verrou |
| **garde (état)** | `seat_drift` : toute version lue qui diffère du verrou |
| **garde (delta)** | `seat_drift` : seulement un écart que la PR **introduit** — le même fait, à la même version, n'était pas dans la base. `banner_removed` : un fait que la bannière de la base portait et que celle de la tête ne porte plus |

En mode delta, une dérive historique n'est **pas imputée à la PR** : le
recensement la rapporte, la convergence la traite. Une convergence vers le
verrou n'est pas un constat. Un carnet neuf est jugé sur son état.

### Ré-exécuter : la règle quand un écart est signalé

Un constat de siège dit une chose : **la sortie committée n'est pas celle du
poste de référence.** Trois sorties, jamais une quatrième.

1. **Ré-exécuter sur le poste de référence.** C'est la sortie normale : la
   bannière répond au verrou, et les nombres des sorties redeviennent
   reproductibles.
2. **Qualifier l'écart**, quand cette ré-exécution n'est pas possible dans le
   cycle. La sortie est alors dite **« exécutée hors du poste de référence »**
   dans le corps de la PR : une section `## Diagnostic derive`, cause **a**
   (environnement), qui nomme le carnet, le fait et l'écart — la convention
   C.4 des carnets. La forme mécanique de cette qualification est une entrée
   d'allowlist dont `library` est l'**id du fait**, avec sa version, les
   carnets nommés et le même motif : elle éteint le constat pour ces carnets,
   rien de plus. La qualification rend l'écart lisible ; elle ne le fait pas
   disparaître du recensement.
3. **Relever le verrou**, quand le poste de référence change durablement
   (mise à jour du runtime, nouvelle machine) : modifier la valeur **dans le
   manifeste**, avec son motif, puis ré-exécuter les carnets du siège sur ce
   poste.

**La sortie committée ne se réécrit jamais à la main** (secrets-hygiene,
règle 6). Une bannière éditée ferait passer le verrou en laissant les nombres
des sorties ceux de l'autre poste : c'est falsifier la preuve d'exécution.

La présence de cette section dans le corps de la PR est **vérifiée
mécaniquement** dès que l'organe reçoit ce corps (`--pr-body <fichier>`). Une
entrée d'allowlist qui couvre l'écart **n'éteint plus le constat** quand le
corps ne porte pas la section : le fait reste signalé, et sa raison dit que
l'allowlist ne le qualifie pas. La qualification lue à la review devient donc
un contrôle.

Sans `--pr-body`, l'entrée d'allowlist éteint le constat comme auparavant : le
drapeau est porté par l'appel qui dispose du corps — la garde de PR — et non
par les appels de recensement, qui ne l'ont pas. Un corps **illisible**
(fichier absent) rend `rc 2` en nommant l'erreur : ce n'est ni un acquittement
silencieux ni une absence de section.

## Le classement du corpus — il se lit dans l'organe, pas dans cette page

```bash
python scripts/notebook_tools/check_lib_versions.py --census
```

Le recensement sort la table de dispersion complete : pour chaque
bibliotheque du manifeste, sa version canonique, chaque version
epinglee rencontree, le nombre de carnets qui la portent, le classement de
l'ecart et son motif. Il sort aussi les **epinglages flottants**, qu'aucune
table recopie ne pourrait dire.

Deux usages :

- **diagnostiquer** une serie avant de la converger (quels carnets portent
  l'ecart, quel est son classement) ;
- **verifier** qu'une convergence a bien ete rendue : la ligne disparait de
  la table, elle ne se recopie pas ailleurs.

Le recensement **valide le manifeste avant de lire** : une entree d'allowlist
sans motif, un verrou de siege sans fait, un identifiant manquant ou en
double rendent `rc 2` et nomment leurs erreurs, au lieu de rendre `rc 0` sur
une table batie sur un corpus mal declare (#29242). Ce sont les erreurs de la
garde : une seule definition de « manifeste casse », partagee par les deux
modes, pour que le recensement ne puisse pas acquitter ce que la garde
refuse.

Ce qui est ecrit dans le manifeste, en revanche, ce sont les **motifs** :
pourquoi un ecart est justifie, pourquoi un autre doit converger. Un motif
qui contient un decompil (« presente sur N carnets ») est un decompil
copic qui perime au premier ajout de carnet ; il n'a pas sa place la.

Stock mesure le 2026-12-28 (`--census --json`, sur `main`) :

| classe | etat |
|---|---|
| epinglage divergent (version portee differente de la canonique) | **0** — les quatre bibliotheques du reliquat #27787 sont convergées : pythonnet 3.1.0, dotNetRDF 3.5.2, Microsoft.ML 5.0.0, CsvHelper 33.0.1 |
| epinglage flottant | 13 carnets (Google.OrTools 11, mealpy 2) |
| sous le plancher de serie | 2 carnets (torch 2.13.0 contre 2.14.0, serie `ML/Vision`) |
| divergence fantome | 0 |

Les 38 epinglages divergents du stock du 2026-11-22 ont donc tous atterri :
chaque serie a ete convergee par une montee d'epinglage suivie d'une
re-execution (un PR par serie, procedure decrite plus bas), et le recensement
ne les voit plus. L'`allowlist` du manifeste est vide : il ne reste aucun
ecart justifie. Les deux classes residuelles (flottant, sous plancher) sont
**distinctes** de la divergence et ne relevent pas de #27787.

Ce tableau est une **mesure datee**, pas une reference vivante. La reference
reste la commande :

```bash
python scripts/notebook_tools/check_lib_versions.py --census --json
```

Un motif qui contient un decompil est un decompil copie qui perime au premier
ajout de carnet ; la meme prudence vaut pour un tableau recopie dans cette
page : il se relit au moment ou il est cite, ou il ne se relit pas.

Chaque ecart porte desormais une **decision ecrite** au manifeste : le
recensement ne rend plus aucun `a_classer`. La convergence des carnets est
suivie par #27787 (un PR par serie, montee + re-execution).

Les series qui ont **converge** ne declarent plus aucun ecart : la SemanticWeb
sur dotNetRDF 3.5.2 (#23083 puis #27869), AutoML sur 0.23.0 (#23088) et
ML.Net sur Microsoft.ML 5.0.0 (#28011) — leurs entrees ont ete retirees du
manifeste le jour ou la convergence a atterri, pas avant (une divergence
declaree pour une version absente du corpus est un **fantome**, que l'organe
signale).

## Taux de faux positifs — mesure

32 PRs de carnets rejouees sur `main` (commits de premier rang, carnets
modifies, epinglages relus a la base et a la tete) :

| garde | constats produits | faux positifs |
|---|---|---|
| delta (base -> tete) | **0** | 0 |
| etat (comparaison brute) | **1** | 1 |

Le faux positif de la ligne « etat » est mesure : la PR `9364be282` modifie
`CSP-05-Optimization-CSharp.ipynb` sans toucher a son epinglage
`Google.OrTools 9.11.4210` (canonique 9.15.6755). Une garde fondee sur l'etat
l'aurait fait rougir a tort.

C'est cette mesure qui a fonde le demarrage **en advisory**. La promotion en
**bloquante** (#27762) s'appuie sur la meme mesure, relue : le risque alors
invoque — rougir une PR qui ne fait que retoucher un carnet legacy — ne se
realise pas sous la semantique delta (0 constat, 0 faux positif sur 32 PRs),
parce que la garde ne compare que les epinglages **touches** par la PR. Le
stock est par ailleurs arbitre (plus aucun `a_classer` au recensement du
2026-11-21, convergence suivie par #27787). La jambe est enregistree
bloquante dans `scripts/ci/fast_lane_registry.py` depuis cette date, et son
nom ne porte plus `advisory` : un `failure` publie tient le merge.

## Monter une version d'une bibliotheque en un seul geste

La procedure (issue #23073, point 4) :

1. **Un seul PR par serie.** On ne monte pas une bibliotheque dans six PRs
   repartis : la rupture d'API doit se voir sur toute la serie d'un coup.
2. **Monter le manifeste d'abord**, dans le meme PR que la premiere
   convergence. L'organe lit le manifeste du **tree courant** : un carnet
   qui pinne la nouvelle version et un manifeste monte ne produisent aucun
   constat.
3. **Re-executer les carnets de la serie** (regle C.2 : les sorties sont
   committes). Une version qui casse l'API le montre dans les sorties
   committes ; c'est la que se lisent les incompatibilites.
4. **Ecrire les incompatibilites dans le body de la PR** : cellule, appel,
   erreur. Une version qui casse trois carnets doit le dire en clair, pas
   le laisser deduire d'une sortie rouge.
5. **Ne pas toucher aux carnets hors serie** dans le meme PR : le perimetre
   d'une PR est un sujet (regle du depot). Le reste part sur le tapis.
6. **Si un carnet doit rester sur l'ancienne version** (contrainte reelle,
   dependance a une autre bibliotheque), l'ecart passe par une entree
   d'allowlist **avec son motif** — pas par un silence.

## Codes de sortie

| code | sens |
|---|---|
| **0** | aucun constat (ou recensement : il decrit, il ne juge) |
| **1** | constats : la PR introduce un ecart, ou l'etat lu porte un ecart |
| **2** | **incident** : l'organe n'a pas pu conclure |

Le rc 2 est la regle de la famille : un carnet illisible, un manifeste dont
une entree d'allowlist n'a pas de motif, un fait de siège sans valeur
verrouillée, un carnet hors du depot, une base
illisible. Aucun de ces cas ne doit produire un **vert silencieux** : le
silence se lirait comme « les carnets examinés sont alignes » alors que
l'organe n'a rien lu. Un incident n'est pas un verdict de la PR : il ne
bloque rien par lui-meme, il dit que la mesure est a refaire.

## Limites

- L'organe ne reexecute aucun carnet et ne compare pas deux notebooks.
- L'organe ne reconnait un epinglage pip que dans une **commande
  d'installation** (`pip install ...`, `%pip install ...`, `!pip install ...`),
  dans une cellule **code** : une version citee dans un commentaire ou dans
  une chaine n'est pas un epinglage, et une commande ecrite en markdown reste
  hors perimetre. Sur le corpus de reference, mealpy n'est donc **pas epingle
  du tout** : sa seule commande d'installation (`pip install mealpy numpy
  matplotlib`) est ecrite dans une cellule markdown, et les deux occurrences
  de 3.0.2 dans les cellules code sont de la prose (un `print` et un
  commentaire C#). L'entree de manifeste porte donc un **contrat
  d'environnement** (la version que `Config/PythonNetLoader.cs` doit
  exposer), pas une observation du corpus ; le suivi de l'installation est
  dans #23104.
- Une version suivie du point final d'une phrase (`... contre IKVM 8.14.0.`)
  n'est pas reconnue comme une mention : le jeton `8.14.0.` est ecarte pour
  ne pas matcher un prefixe de version. Consequence a reboucler (#23104).
- Les **binaires charges depuis un chemin hors du depot** ne sont pas
  detectes : c'est un ecart de dependance, pas d'epinglage. Le suivi est
  l'issue nommee dans le corps de la PR #23079.
- Les **replis indexes sur une version** (`Skipped ... API change`) sont
  signales par la lecture du carnet, pas par l'organe : le suivi est l'issue
  nommee dans le corps de la PR #23079.
- Il ne juge pas l'interpréteur **déclaré** dans le kernelspec d'un carnet :
  c'est le ressort de `check_kernel_drift.py`. L'interpréteur **chargé à
  l'exécution** n'est jugé que comme fait d'un siège, lu dans la bannière de
  sortie (cf « Verrou de siège d'exécution »).
- Le verrou de siège n'atteint un carnet que par sa bannière de sortie : un
  carnet du siège qui n'en imprime pas lui échappe, et le recensement le dit
  (`sans bannière de siege`).
- Mathlib et les lakes Lean restent a #4362 ; les sorties videes par un
  environnement absent restent a #21424.
- La comparaison de versions est **numerique segment par segment** (comme
  NuGet) : `9.11.4210 < 9.15.6755`, et `0.4.x < 0.23.0` (les versions `0.x`
  ne se comparent pas comme des decimaux).
- Une version pre-publique (`1.0.0-preview`) est **inferieure** a la version
  correspondante sans suffixe.

## Voir aussi

- #23073 — l'issue de cadrage (constat, table de dispersion, criteres).
- #29157 — le verrou de siège d'exécution : manifeste des versions attendues par les carnets .NET, organes et règle de ré-exécution.
- #29222 — suivi du verrou de siège : le contrôle mécanique de la section `## Diagnostic derive` dans le corps de la PR, porté par `--pr-body`.
- #23941 — le recul que l'organe laissait passer (RL-01c re-execute sous torch 2.9.0) : la cause est que torch n'etait pas au manifeste.
- #23047 — le cas declencheur (re-execution de l'archive Tweety).
- #12789 — le passage de `builds/` (404) vers Maven Central.
- #19673 — l'alignement IKVM 8.14.0 -> 8.15.0, incomplet sur six carnets.
- [procedures-recurrentes.md](procedures-recurrentes.md) — validation des carnets.
