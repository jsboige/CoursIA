---
paths: MyIA.AI.Notebooks/**/*.ipynb
---

# Renumerotation et reclassement de notebooks — `renum()` / `reclass()`

S'applique a **tout agent** qui envisage de renommer, renumeroter ou requalifier un notebook pedagogique, **et a tout reviewer** d'une PR `renum(...)` / `reclass(...)`. Source : convention d'accretion posee par le user, sign-off du 2026-09-04. Le geste avait ete re-derive a la main sur les **19** issues du corpus (seize tranchees, trois encore ouvertes) sans jamais etre ecrit ; c'est ce cout repete que cette regle ferme.

**Detail** (corpus des precedents, verdicts par famille, tables de mapping, residus) : [notebook-renumbering-detail.md](../../docs/reference/notebook-renumbering-detail.md).

## 1. Le fait qui gouverne : le canonique est ce qui n'a PAS de lettre

Convention de nommage : `<Prefixe>-<NN><lettre?>-<Titre>[-Part<N>]-<Noyau>[_<langue>].ipynb` — **la lettre est collee au numero**, sans separateur.

**Le suffixe de noyau est obligatoire et toujours dernier** (avant l'eventuel suffixe i18n) : `-Python`, `-CSharp`, `-Lean`, ou `-Lean-Python` pour un notebook Python qui pilote reellement Lean (sous-processus `lake`/`lean`, REPL, lecture d'un lake). Le titre ne repete ni le prefixe ni le noyau (`Lean-12b-Sensitivity-Theorem-Lean`, pas `Lean-12b-Lean-Sensitivity-Theorem-Lean`). Arbitrage du mainteneur du 2026-09-25 ; sequence de mise en conformite et partition par serie : #16231 ; outil de renommage et cliquet sur les noms ajoutes : #17784. Tout notebook **ajoute** suit deja cette grammaire.

```python
ID_IN_NAME_RE = re.compile(r"^(?P<pre>.+?)[-_](?P<num>\d{1,3})(?P<let>[a-z])?[-_]", re.I)
```

**Lire les numeros nus dans l'ordre EST le parcours canonique** — le speed-run du programme par les grands principes. Une lettre dit « ceci approfondit », jamais « ceci prolonge le survol ». Poser une lettre est donc un acte **pedagogique**, pas un acte de rangement : c'est declarer qu'un contenu sort du chemin principal.

Mesure du 2026-09-04 (`MyIA.AI.Notebooks/**/*.ipynb`, hors `_archive`/checkpoints/`.lake`) :

| | N |
|---|---:|
| Notebooks portant un identifiant | 814 |
| Familles | 34 |
| Branches numerotees | 494 |
| … **sans accretion = le speed-run canonique** | **411** |
| … accretees | 83 |

## 1bis. Le nom de fichier porte la technique, jamais un nom de modele (sign-off user 2026-11-17)

> « Nommer un notebook par un nom de modele, c'est la garantie de presenter du materiel obsolete au bout d'un an, et clairement pas la bonne facon de faire. En revanche, s'il y a une gradation pedagogique a ne pas ecraser, on peut garder les notebooks, il faut juste les repenser en termes de techniques plutot que de noms de modeles. »

**La forme exacte** est celle du canon en vigueur sur `main` (#16231, #31804) : `Prefixe-Serie-NN-Technique[-qualificatif]-Langue`. Le champ `Technique` **prend la place** du nom de modele. Il n'existe ni forme parallele ni « exception d'etude » : une seule regle.

**Le nom du modele reste dans le corps du carnet** — titre et introduction disent quel modele tourne ; c'est le **nom de fichier** qui cesse de le porter. C'est la distinction qui evite de perdre l'information : on renomme l'etiquette, pas le contenu.

**Trois cas deja tranches** (arbitrage du coordinateur du 2026-12-20, dans le fil de #27125) :

| Cas | Regle appliquee |
|---|---|
| `Image/05-History/05-2-DiscoDiffusion-CLIP-Guided-Diffusion` | le nom de fichier porte la **technique** (diffusion guidee par CLIP) ; le nom du modele reste dans le titre et l'introduction, ou il situe le carnet historiquement |
| `Texte/01_OpenAI_Intro` | **hors du perimetre** de la regle : la serie `GenAI/Texte` passe au canon par #32085, sans double livraison |
| `Vibe-01` a `Vibe-05-Claude-CLI` | l'**outil est le sujet** enseigne par la serie, pas un modele qui vieillit : le nom est conserve |

**Un jumeau porte le meme nom technique que son jumeau** (§7) : le nom du modele ne reapparait ni d'un cote ni de l'autre, et les deux fichiers portent le meme identifiant.

**Renommer n'est pas renumeroter.** Un carnet dont le nom porte un modele garde son numero (§3-§4) : changer le nom de fichier ne touche ni au parcours canonique, ni a la profondeur de branche, ni au tell « numero d'opportunite ». Le sweep des referents du §6 s'applique comme pour toute renum.

## 2. La convention se constate, elle ne se decrete pas : la base compte comme `a`

Sur les 83 branches accretees, **80 commencent a `b`**. La base sans lettre occupe donc la place de `a`, et la premiere accretion est `b`. Trois branches s'en ecartent — ce sont des **defauts**, pas des variantes :

| Branche | Ecart | Etat |
|---|---|---|
| `GameTheory-03` | base presente **et** premiere accretion `a` (`a`..`h`) | a normaliser en `b`..`i`, ou fusionner (cf §4) |
| `Lean-16` | **aucune base** — la branche Conway commence a `16a` (`a`..`j`) | pas d'entree canonique du tout : la branche entiere est hors speed-run |
| `Tweety-7` | **aucune base** (`a`, `b`) | idem, blast-radius reduit |

Un `renum()` ne cree jamais une quatrieme convention. Si la branche visee est l'une de ces trois, la traiter **dans la meme tranche** ou dire explicitement pourquoi on ne le fait pas.

## 3. Le verdict par defaut est « aucune renum » (HARD)

Quatre analyses de famille sous #5081 ont conclu **aucune renumerotation** : #5656 (GameTheory, arc 1..17 canonique + suffixes intentionnels), #5662 (Sudoku, arc 0..19 + twin C#/Python intentionnel), #5667 (Search, prefixe par famille intentionnel), #5669 (SemanticWeb, `SW-` + suffixe `b` canoniques). **Une numerotation qui *parait* opportuniste est le plus souvent un arc.**

Des trous dans la suite des numeros ne justifient **rien**. Le geste ne se declenche que sur l'un de ces quatre tells, **nomme dans l'issue** :

| Tell | Ce qui le prouve | Precedent |
|---|---|---|
| **Collision d'identifiant** | deux fichiers portent le meme `<prefixe>-<num><lettre>` | #13771 (deux `Search-17`, merges a 8 h 23 d'intervalle) |
| **Faux prerequis sequentiel** | la position implique un prerequis que le contenu dement | #13770 (`Part3` declare Search-3 en prerequis, donc ne suit pas CSP) |
| **Numero d'opportunite** | l'historique montre un numero choisi sur la disponibilite du slot | #13771 (concu 15, puis 17, puis 18) |
| **Transversal en position canonique** | outillage/debug/diagnostic occupant un slot du survol | #13753 (`Infer-6-Debugging`) |

Le tell se lit **dans le contenu et l'historique**, jamais dans le titre seul.

## 4. Norme de profondeur : `e`-`f` au maximum par branche

Une branche s'epaissit legitimement — c'est ainsi que les series grandissent. Ce qui ne va pas, c'est qu'elle **s'etende** : au-dela de `f`, les accretions doivent **fusionner en notebooks plus lourds** plutot que se multiplier en lettres.

Mesure du 2026-09-04 : **80 des 83 branches accretees tiennent la norme** (≤ 4 accretions). Exactement trois la depassent — c'est la surface entiere du chantier, pas une campagne :

| Branche | Lettres | Notebooks |
|---|---|---:|
| `ICT-15` | `b`..`l` | 12 |
| `Lean-16` | `a`..`j` | 10 |
| `GameTheory-03` | `a`..`h` | 9 |

Fusionner **n'est pas supprimer** : « Consolider != Archiver » s'applique integralement — chaque contenu absorbe est preserve et cite, ligne a ligne, dans le notebook cible.

## 4bis. Ajouter un notebook : la ligne `Slot:` (sign-off user 2026-10-04)

Toute PR qui **ajoute** un notebook numerote porte dans son body une ligne qui dit ou il se range :

- `Slot: palier <N> -- <motif>` : un nouveau numero canonique, quand le contenu ouvre un palier du survol ;
- `Slot: accretion de <N> (<lettre>)` : une lettre sous le notebook analogue, quand le contenu approfondit un palier existant (§1-§2, dans la limite de §4).

Le numero libre le plus haut pris par disponibilite est le tell « numero d'opportunite » du §3 (instance mesuree du 2026-10-04 : ICT-45, ramene en ICT-42b par #19153 ; ICT-43 et ICT-47 examines le meme jour sont restes en place sur argument de contenu). La ligne force la decision avant l'ecriture ; l'organe #19144 verifie apres coup profondeur, base de lettre et max+1 sur les noms ajoutes.

## 4ter. Descendre en sous-serie : le palier garde son numero (sign-off user 2026-11-15, Q191)

Quand une branche est trop epaisse pour se lire, l'autre sortie que la fusion du §4 est la **descente en sous-serie**. Elle obeit a trois conventions :

1. **La descente prend la forme des sous-series de sa serie** (mandat du mainteneur du 2026-12-14). Le dossier et ses membres se nomment comme les autres sous-series de la serie : la forme se **mesure** dans la serie, elle ne se prescrit pas — `GameTheory/Coalitions/` avec des `Coalitions-01-…` a cote d'un `Search/Part1-Foundations/` avec des `Search-01-…` coexistent sur `main`. Ce qui ne se discute pas : un **capstone** occupe a la racine le numero nu du palier ; il presente la sous-serie et en reprend les resultats. Une descente ne laisse donc **aucun trou** a la racine : une PR de descente livre le capstone, ou nomme avant le merge l'issue qui le portera (decision user du 2026-09-25). L'absence de numero dans le nom du repertoire ne dispense en rien de l'escalier.
2. **Dans le dossier, les membres portent la forme de la sous-serie** : ils gardent leur nom (`Search/Part1-Foundations/Search-01-…`) ou ils prennent le prefixe propre de la sous-serie et sa numerotation propre (`GameTheory/Coalitions/Coalitions-01-…`, `GameTheory/SocialChoice/ChoixSocial-01-…`). Dans les deux cas l'ancien numero devient un identifiant d'etape, declare dans le README du dossier par une table `etape -> carnet`. Le README de la serie mere et celui du dossier pointent l'un vers l'autre.
3. **Les carnets d'un meme objet forment un seul dossier**, en escaliers nommes derriere un capstone, plutot que plusieurs dossiers freres.

**Deux formes de sous-serie, deux places pour l'escalier** (mandat du mainteneur du 2026-12-02, precise le 2026-12-04, #29933) :

| | **Forme A : sous-domaine** | **Forme B : banc de recherche** |
|---|---|---|
| Ce qu'elle rassemble | un sous-domaine qui forme sa propre unite, aussi accessible et aussi important que la serie mere | une partie plus speculative, qui peut supposer davantage et n'est pas necessaire au parcours principal |
| Place de l'escalier dans la serie mere | **tot dans la numerotation principale**, au palier ou son sujet entre | un capstone en extension, **en fin** de numerotation, est acceptable |

La forme A est le cas general. Un capstone de fin de numerotation n'est donc un defaut que pour elle ; pour la forme B, il doit etre presente comme une extension du parcours principal, jamais comme une de ses etapes.

**Une sous-serie nee d'une descente garde le palier de la descente**, quelle que soit sa forme : son capstone reste au numero d'ou les carnets sont descendus (convention 1 ci-dessus), il n'est pas reenvoye a la fin. Les deux formes ne decident de la place de l'escalier que pour une sous-serie nee ex nihilo. La forme d'une sous-serie se lit dans ses carnets (public annonce, prerequis reels, besoin du parcours principal), pas dans une declaration de principe.

La numerotation est **la lecture d'un cheminement**. Deux consequences sur une serie dont la seconde moitie s'est remplie au fil des ajouts :

- un numero eleve pose « a la fin par defaut » est le tell « numero d'opportunite » du §3 : il redescend dans l'accretion du numero qui introduit son substrat, sa mesure ou son objet ;
- un carnet sans numero recoit une place : un numero du parcours, une accretion, ou une sous-serie derriere un capstone numerote.

Doctrine du mainteneur citee et instance ICT : [notebook-renumbering-detail.md §7](../../docs/reference/notebook-renumbering-detail.md#7-la-descente-en-sous-serie-et-la-doctrine-du-cheminement-2026-11-15). Les deux formes de sous-serie et la place de leur escalier : [notebook-renumbering-detail.md §8](../../docs/reference/notebook-renumbering-detail.md#8-deux-formes-de-sous-serie-et-deux-places-pour-un-escalier-2026-12-02). La forme du dossier et de ses membres, mesuree par serie : [notebook-renumbering-detail.md §9](../../docs/reference/notebook-renumbering-detail.md#9-la-forme-de-la-descente-se-lit-dans-la-serie-2026-12-14).

## 5. Protocole (HARD, l'ordre compte)

1. **Lire le contenu**, pas les titres. Un mapping derive de titres et de volumes est une hypothese : l'annoncer comme telle.
2. **Nommer le parent pedagogique et l'argument** : pourquoi ce notebook approfondit *ce* palier. Sans cet argument ecrit, pas de lettre.
3. **Garde de collision** — L898 (`git worktree list`, `gh pr list --search head:`, PRs ouvertes sur le **chemin**) **et** L1356 (`--state all` : une PR **mergee** en rider rend le grain deja livre).
4. **Gate de sequencement** : ne pas renommer un fichier pendant qu'une PR ouverte le touche. Le nommer dans l'issue (precedent #13771, gate sur #13576 et #12703).
5. **Table de mapping dans l'issue, avant la PR** — `actuel -> cible`, une ligne par fichier.
6. **`git mv`** : l'identite du fichier est preservee. **Aucun changement de contenu dans la meme PR** — un renommage et un enrichissement ne se relisent pas ensemble.
7. **Sweep des referents** — §6 ci-dessous.
8. **Catalogue non touche a la main** ([catalog-pr-hygiene.md](catalog-pr-hygiene.md)) : il appartient a l'automatisation.

## 6. Ce qu'une renum casse — et l'organe qui le rattrape

Le sweep n'est pas « chercher l'ancien nom ». Six surfaces cassent, chacune a son organe, et le sixieme se lance contre un clone du depot consommateur :

| Surface | Organe |
|---|---|
| Liens 404 dans les notebooks | `scripts/notebook_tools/check_notebook_navlinks.py` |
| Liens 404 dans la doc | `scripts/check_docs_links.py` |
| Accents perdus dans les cibles | `scripts/notebook_tools/detect_link_target_regression.py` |
| Rendu des liens de README de serie | `scripts/notebook_tools/check_notebook_link_render.py` |
| **Libelle qui ment sur sa cible** | `scripts/notebook_tools/check_link_label_agreement.py` — **sur `main` depuis la PR #14625** (#14624) |
| **Referents hors depot** | `scripts/notebook_tools/check_external_consumer_links.py --consumer <clone>` — hors CI, a lancer contre un clone du consommateur ; consommateur connu : le catalogue du depot projets etudiant `jsboigeEPF/2026-MSMIN5IN52-GenAI` (`docs/CATALOGUE.md`), qui cite les chemins `MyIA.AI.Notebooks/GenAI/**` (#15289) |

**La cinquieme est celle que le sweep rate**, et c'est la sequelle propre a la renumerotation : les quatre premiers organes verifient que la cible **existe**, aucun ne verifie que le **libelle dit la verite**. Un `[Search-12](.../Search-03b-....ipynb)` passe les quatre. Mesure du 2026-09-04 : **32 desaccords sur 2194 fichiers**, dont la sequelle directe de #13770.

**La sixieme sort du depot — son organe ne tourne donc pas en CI.** Le catalogue etudiant reference les notebooks par des liens absolus `github.com/jsboige/CoursIA/blob/main/...` ; aucun balayage du depot ne traverse la frontiere de depot, le vert d'un rollup ne dit donc rien de ces referents. Instance fondatrice : **#15289** — la renumerotation #15085 (zero-pad `GenAI/Texte` 1..9 -> 01..09) y casse **9 liens sur 7 chemins**, invisible au rollup vert. Seconde mesure, 2026-11-13 : 3 liens casses sur les 121 du meme catalogue, deux par la descente vers `GenAI/Audio/04-Applications/04-Voix/` (cible retrouvee par l'organe), un par la fusion de `10f` dans `10d` (#22525, cible disparue). Geste : avant toute renum sous `GenAI/**`, lancer `check_external_consumer_links.py --consumer <clone du depot consommateur> --ref <tete de la PR>` dans la meme tranche ; les cibles deplacees se reecrivent avec `--apply` dans le clone, les cibles disparues se tranchent a la main (mise a jour embarquee ou report coordonne, jamais un renommage muet des deux cotes).

Deux residus supplementaires se traitent dans la meme tranche : les cles orphelines de `pedagogy_density_baseline.json` (#13815) et la liste de rendu Quarto (#13931).

## 7. Twins C#/Python d'une meme serie — meme identifiant, suffixe de noyau seul

Deux notebooks jumeaux **d'une meme serie** (meme concept, deux implementations) portent le **meme identifiant** `Prefixe-num(lettre)` ; seul le suffixe de noyau les distingue (`-Python` / `-CSharp`). La variante C# ni ne decremente ni ne decale l'accretion : elle partage le slot de son jumeau Python. Des fichiers qui s'echangent leurs corrections (campagnes de parite #12208, retroportage #15461) ne peuvent pas porter deux accretions differentes.

Ratifie par #15486 (origine : review user de #15437). La convention etait deja dominante partout (GameTheory `02`-`17`, Search `02b`/`03b`-`03d`, SocialChoice) ; l'unique deviation mesuree — `GameTheory-02d-...-Csharp` — a ete corrigee par renommage avant merge (#15437, commit f74fd9864c : `02d` -> `02c`).

Le volet **inter-series** (meme concept dans deux series *differentes* partageant un identifiant) reste le chantier **#12933**, hors de la presente regle.

## 8. Ce que la regle ne couvre pas

- **Le padding zero** (`Search-3` vs `GameTheory-03`, ordre lexicographique casse) — chantier canonique **#16231**. L'ancien tracker #14545 est CLOSED et Search-only ; il ne porte plus le geste global.
- **La numerotation des en-tetes markdown *dans* un notebook** (`## 3.`) — [notebook-conventions.md](notebook-conventions.md).

## Voir aussi

- [notebook-renumbering-detail.md](../../docs/reference/notebook-renumbering-detail.md) — corpus des precedents, verdicts par famille, residus
- [notebook-conventions.md](notebook-conventions.md) — C.1/C.2/C.3, numerotation des en-tetes
- [catalog-pr-hygiene.md](catalog-pr-hygiene.md) — le catalogue appartient a l'automatisation
- [proactive-coordination.md](proactive-coordination.md) — L898 (garde de collision), L1356 (`--state all`)
- [verify-before-claiming.md](verify-before-claiming.md) — lire l'artefact et l'historique, pas le body date
- **#5081** — EPIC fondateur de l'analyse par famille · **#12375** — doctrine d'application · **#27125** — nommage par technique (§1bis) · **#13769**, **#13755**, **#14545** — chantiers ouverts
