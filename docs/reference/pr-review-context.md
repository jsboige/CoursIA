# PR Review Discipline — Contexte, incident, anti-patterns

> REFERENCE — vivante — dernière révision 2026-12-23

Document de référence détaillant les seuils auto-loaded de [.claude/rules/pr-review-discipline.md](../../.claude/rules/pr-review-discipline.md).

## Contexte (incident 2026-05-08)

Règle créée 2026-05-08 après constat user "vous êtes tous trop complaisants, on n'avance pas". Audit cycles 5-7 :
- 9/10 PRs nuit du 7→8 APPROVED par clusterManager-Myia sans contestation
- #801 mega-composite 7183 lignes / 41 files
- #806 +2 lignes
- #807 +46 lignes doc
- #791 du 7/05 +3561/-3543 prover refactor caché derrière "shapley sorry 2→1"

Cette rule s'applique à **tous les reviewers**, humains et bots (clusterManager-Myia, jsboige self-bot, ai-01 coordinateur).

## Anti-pattern : APPROVED en lot batch

Si un reviewer APPROVE >3 PRs dans une fenêtre <10 minutes : flag automatique, probable rubber-stamp.

## Mention explicite des bots

**@clusterManager-Myia** : ces critères s'appliquent en priorité. Première ligne de défense. Si APPROVE une PR violant un des critères, le coordinateur ai-01 conteste explicitement et la PR est bloquée jusqu'au split / fix.

**@jsboige (self-review bot)** : self-approval sans valeur GitHub. Reste en COMMENTED + signale les violations dans le body.

## Workflow ai-01 (coordinateur)

Avant tout merge cascade, ai-01 lit :
1. `gh pr view <N> --json files,additions,deletions,body,reviews` (pas juste `mergeStateStatus`)
2. Vérifie chacun des critères A-G applicables (cf rule)
3. Si violation : commente sur la PR (`gh pr comment <N>`) avec demande explicite (split, multi-seed, sorry-count, etc.) + ne merge pas
4. Si conforme : merge avec mention dans le bilan dashboard

Pas de merge en parallèle 5 PRs sans avoir lu les 5 bodies.

## Détails par critère

### Critère D : preuve d'exécution notebook
- Pas de validation visuelle (PPTX/Slidev) jamais "OK" sur "j'ai screenshotté". Liens vers screenshots obligatoires.
- Sortie `papermill` ou kernel exec — pas juste "Papermill SUCCESS" en mot-clé, coller les premières lignes des outputs.

### Critère E : anti-pattern visé
PRs micro qui inflate le compteur "PRs livrées" sans valeur réelle (#806 +2 lignes, #807 +46 lignes doc seul). Doc/README/CLAUDE.md/rules :
- Single PR < 50 lignes : refuser, exiger groupement avec autre PR du même cycle
- Single PR < 20 lignes : refuser systématiquement (commit direct sur main si trivial)
- Multiple READMEs touchés sans cohérence cross-series : refuser, exiger un seul focus

### Liens internes

- Criteres multi-seed (ML) : cf [.claude/rules/pr-review-discipline.md](../../.claude/rules/pr-review-discipline.md) section C
- Bot reviews pour dispatch : cf [.claude/rules/pr-review-discipline.md](../../.claude/rules/pr-review-discipline.md) section G
- Review state filter : cf [.claude/rules/verify-before-claiming.md](../../.claude/rules/verify-before-claiming.md)
- [.claude/rules/anti-regression.md](../../.claude/rules/anti-regression.md)
- CLAUDE.md section B (Reviews PR 5 points obligatoires)

***

## Incidents fondateurs des critères A-H

Détail déporté de [`.claude/rules/pr-review-discipline.md`](../../.claude/rules/pr-review-discipline.md).

### B.3 — le gate `proof-integrity` était structurellement aveugle au `native_decide` (corrigé #8740, issue #8738)

Le parser lisait la sortie de `#print axioms` **ligne par ligne**. Les noms d'axiomes natifs (`<theoreme>._native.native_decide.ax_1_1`, ~58 caractères) débordent la largeur de pretty-print de Lean et forcent un retour à la ligne — la déclaration entière était alors **silencieusement ignorée**.

Le gate était donc aveugle à la classe **exactement la plus dangereuse** : `native_decide` réduit par le noyau natif *sans preuve*, ce qui vide le théorème de son contenu tout en affichant un vert. **Conséquence de review : un `proof-integrity SUCCESS` daté d'avant le 2026-07-28 ne prouve rien sur `native_decide`** — ne pas l'accepter comme preuve.

Reproduction locale du check :

```bash
cd agent_tests/
python -c "from lean_server import LeanVerifier; print(LeanVerifier('<lake-root>').check_axioms('<Module>', fail_on_sorry=True))"
```

### B.3 — pourquoi la whitelist interdit les wildcards

`allow-axioms` liste les axiomes tolérés **un par un**. C'est un mécanisme à cliquet : tout nouveau `native_decide` introduit produit un nom **absent de la liste**, donc le gate rougit. Un motif générique (`*native_decide*`) détruirait cette propriété — le gate ne pourrait plus jamais rougir sur la classe qu'il est censé attraper, et un gate qui ne peut plus rougir n'est pas un gate.

### C — les trois contre-exemples ML inscrits (σ sans DM, DM sur perte symétrique, DM linéaire = biais)

**(1) `edge_sigma` seul ne prouve rien.** `edge_sigma = +19.97σ` avec `DM p = 0.236` n'est **pas** un BEATS (`validate_xrp_dt_holdout.py`, holdout_fresh du 06/08). Le dénominateur de `edge_sigma` mesure la dispersion **inter-seeds** — c'est-à-dire la *reproductibilité de la procédure*, pas la *significativité de l'edge*. σ croît donc sans borne quand les seeds s'accordent, que l'edge soit réel ou non. Un σ élevé sans DM est un flag « noise », jamais une preuve.

**(2) Le test DM porte sur une perte de précision ; `linear` est un contrôle de biais.** `mse` et `mae` sont **symétriques** (`(-e)² = e²`, `|-e| = |e|`) : elles rendent des `dm_stat` / `p_value` **bit-identiques** pour une série et son exact opposé — correct : deux prévisions opposées sont également précises, le DM dit exactement cela. La perte linéaire signée (`loss_fn="linear"`) distingue le signe mais mesure le **biais** (`d_mean = mean(e_a) − mean(e_b) = biais_a − biais_b`), pas la précision : aveugle à la dispersion, elle déclare « BEATEN » un modèle strictement plus précis face à une baseline plus biaisée (#10956, #10961 CE1). Elle ne porte pas la jambe DM de la conjonction §C ; elle la complète comme **rapport de biais obligatoire** par modèle.

Mesure d'intégration (#10232), série gagnante `e` vs son opposé `-e` contre baseline nulle :

| `loss_fn` | `dm_stat` pour `e` | `dm_stat` pour `-e` | Discriminant ? |
|---|---|---|---|
| `mse` | 10.0754 | 10.0754 | **non** |
| `linear` | −0.1771 | +0.1771 | **oui** (signes opposés) |

Le tableau montre les deux instruments et leur angle mort : `mse`/`mae` mesurent la précision (insensibles au signe), `linear` distingue le signe mais mesure le biais. La jambe DM de §C porte donc sur une perte de précision ; `linear` reste disponible comme contrôle de biais (détection de sous/sur-prévision). Pin de régression : `test_dm.py::test_linear_loss_distinguishes_opposite_series` (valide — signes opposés = déclaration de biais, pas de précision).

**Instance fondatrice du rapport de biais par modèle — #10938.** Le point (7) de la règle (`mean(e)` signé ou biais OOS, modèle ET baseline, dans le body) est né d'un `har_bias_oos = −0.227` (#10938) non déclaré, découvert **après** qu'une lecture avait été construite sur l'edge qu'il portait : c'est précisément le contrôle que le rapport de biais par modèle aurait fait apparaître avant. Un edge porté par le biais (pas par la précision) se déclare comme tel.

### D.5 — #8479 MusicGen : l'alignement qui enshrine un nombre périssable

Notebook MusicGen 02-3 : le RTF documenté `0.5-2x` a été « aligné » en `0.21-0.24x` **sur un run non-optimisé**, alors qu'une re-exécution Stop-&-Repair était **déjà due** sur ce notebook (cellule cassée).

Deux fautes cumulées : (a) la valeur ré-alignée est un **nombre de perf** sur un notebook **re-exécutable localement** — elle devait venir d'une re-exec fraîche, pas d'un markdown-align sur l'ancien output ; (b) une re-exec étant déjà due, l'alignement devait y être **foldé**, pas livré en PR markdown séparée. Enshriner un nombre qui changera au prochain passage kernel *est* la dérive que C.4 interdit.

### D — #5214 : l'advisory .NET lu comme un permis d'outputs vides

PRs Tweety-3 C# (#5194 / #5199 / #5202) mergées avec des notebooks à `execution_count: null` **et** `outputs: []`, au motif de l'advisory .NET.

L'advisory dit que la **CI** ne peut pas Papermill-exécuter du .NET Interactive (pas de kernel en CI). Il ne dit rien sur l'exécution **locale**, qui est disponible sur chaque worker (`dotnet-interactive`, règle F). Une cellule .NET committée doit donc porter `execution_count != null` = preuve d'exécution locale. `scripts/notebook_tools/validate_pr_notebooks.py` FAIL désormais dessus (verdict H.5 `STRUCTURAL_ONLY`), et ne tolère `null` que là où l'exécution locale est réellement impossible : QC Cloud (besoin QuantBook), Lean (advisory propre).

### E — #5345 Probas : l'intro corrigée, la liste laissée périmée

Plainte user 2026-07-04. La PR corrigeait l'intro et les compteurs d'un README de série tout en laissant, cent lignes plus bas, une **liste de notebooks PyMC obsolète** et un **arbre de structure périmé**.

D'où la clause « audit fichier ENTIER » : le format slim `+5/−5` du rollout README ne dispense pas de l'audit — il le **plafonne à tort**. Quand une série a subi un changement structurel, la passe DOIT être fichier-entier.

Audit associé au même mandat : Tweety / GameTheory / Search = **stale-body sévère** ; SymbolicLearning / SemanticWeb / SmartContracts = ciblé ; Sudoku = trivial.

### Émission du verdict — instance fondatrice et mesure (#14682)

**#14658** : réserve qualifiée « le seul point bloquant pour un LGTM plein », posée en **prose française sans marqueur** → invisible à l'organe B.0 (`scripts/check_unaddressed_nits.py`, `CONCERN_MARKERS`), `rc=0`, merge passé.

**Ne pas élargir `CONCERN_MARKERS`** — mesure #14682, scan de 80 PRs mergées : un filet à mots de prose (« bloquant », « à corriger », « est faux ») **sur-accuse d'un facteur 5** (4 détections sur 5 = de la prose qui *décrit* un blocage de job ou de garde, pas qui *pose* une réserve). Le contrat est côté **émission** : le reviewer pose `CHANGES_REQUESTED` / `[Hermes] COMMENT_WITH_CONCERNS` / 🟡 / 🔴, il ne rédige pas « il faudrait corriger » en prose libre.

### Répondre à une réserve — la forme sûre et les formes pièges (#17071)

Symétrique du contrat ci-dessus, et non documenté jusqu'ici : savoir **poser** un verdict ne dit pas comment y **répondre** sans en **créer** un. Une réponse d'auteur qui **cite** le token redevient elle-même une réserve B.0 — la PR, déjà réparée, reste bloquée **à fond réparé** : une lane ne peut pas se dé-bloquer en répondant.

Table de vérité mesurée le 2026-09-21 sur l'organe lui-même (`classify(author, body)` + `_strip_quoted` + `_strip_mentioned_verdicts`, auteur = login de lane non-bot) :

| Forme répondue | `classify()` | Mécanisme |
|---|---|---|
| `CONCERNS` nu en prose | `BOT-CONCERN` | marqueur vivant (`CONCERN_MARKERS`), casse-sensible |
| `CHANGES_REQUESTED` nu | `BOT-CONCERN` | marqueur vivant |
| token **en gras** (seul ou après `Verdict :`) | `BOT-CONCERN` | `BLOCK_VERDICTS = ("**BLOCKED**", "BLOCKED  PR")` — le gras **est** la forme d'émission |
| `Verdict : <token>` | `BOT-CONCERN` | les deux-points font du méta-nom un **label d'émission** |
| token encagé (backticks, `« »`, apostrophes, bloc de code, gras **+** backticks) | `None` | `_strip_quoted` (`_QUOTED_RANGES`) neutralise la plage citée |
| `verdict <token>` **sans** deux-points | `None` | `_MENTION_VERDICT_INLINE` : `verdict(?![:.])\s+\w+` = position de **mention** |
| narration de levée | `None` | registre `LIFT_MARKERS` |
| token de blocage **nu** | `None` | **résidu assumé** — le matcher éviterait le tag de protocole de lane `[BLOCKED] …` et la négation « n'est plus BLOCKED » |

**La forme sûre** : encager **le token lui-même** (backticks, guillemets, apostrophes, bloc de code) — ou le nommer en position de **mention** (`suite à ta réserve`, `verdict X` **sans** deux-points). Le corollaire est ce qui se rate le plus : encager un mot **voisin** ne protège rien. Dans la forme réellement mesurée, le seul backtick de la phrase entourait un autre mot (`b0`) et **pas** le token, écrit en gras nu — le token est resté `BOT-CONCERN`.

**Deux pièges adjacents.** (1) Ne pas compter sur le token de blocage **nu** : c'est un faux négatif **choisi**, pas un filet — il tient à un contrat explicite de l'organe. (2) Ne pas confondre **disponible** et **honnête** : la voie de levée « issue de suivi » n'a de sens que s'il reste un **résidu** à tracer ; ouvrir une issue creuse pour éteindre une réserve morte est une falsification, pas une levée.

**Marqueurs de prose de B.0 : même précaution, avec une limite mesurée.** `classify()` cherche aussi les marqueurs de prose de `CONCERN_MARKERS` (par exemple `avant merge`), indépendamment du préfixe `[ACTION]`. Le 2026-11-08, avec `[ACTION]` en première ligne non vide et un auteur de lane non-bot, les quatre suffixes suivants ont été rejoués sur l'organe courant et rendent respectivement `BOT-CONCERN`, `None`, `None`, `BOT-CONCERN` :

| Forme | Corps passé à `classify()` | Verdict |
|---|---|---|
| Nu | `... un merge avant merge sans review` | `BOT-CONCERN` |
| Backticks | ``... un `avant merge` sans review`` | `None` |
| Guillemets typographiques | `... un « avant merge » sans review` | `None` |
| Bloc de citation | `... > aucun nit non leve ne survit a un avant merge` | `BOT-CONCERN` |

Pour citer un marqueur de prose sans le réémettre, encager **le marqueur lui-même** avec les backticks ou les guillemets typographiques mesurés ci-dessus. La syntaxe markdown de citation `>` ne le neutralise pas : l'organe retire les plages citées reconnues par `_strip_quoted`, pas les lignes de citation markdown. Cette mesure ne justifie aucune extension de `CONCERN_MARKERS` ni aucun changement du classifieur ; le contrat reste côté émission.

**Contrôle positif de la recommandation (4/4).** Les formes conseillées ci-dessus ne sont pas seulement réputées muettes, elles le sont mesurément : la phrase même que citait la piste correspondante (« Réponse à ta réserve du head … : les deux blockers sont traités ») rend `None`, la variante à token encagé rend `None`, et la position de mention (`suite à ton verdict <token>` **sans** deux-points) rend `None`. Le contrôle **négatif** tient aussi : une réponse qui **réitère** la réserve (`Re: … le <token> tient`) rend `BOT-CONCERN` — la forme sûre ne rend donc pas l'organe aveugle à une réserve réaffirmée, ce qui est précisément le risque qui écartait l'élargissement aux formes d'adresse.

**Mécanique — trois couches, dans cet ordre.** Une forme répondue traverse trois filtres avant que `classify()` ne rende un verdict ; savoir lequel traite quoi évite de « corriger » la mauvaise couche :

1. `_strip_quoted` — la plage **citée** (backticks, guillemets typographiques, apostrophes, bloc de code) est remplacée par une espace. C'est la couche qui **encage**, et elle n'agit que sur la plage exacte : d'où le corollaire « encager le voisin ne protège rien ».
2. `_strip_mentioned_verdicts` — les **positions de mention**, dont `_MENTION_VERDICT_INLINE` (le méta-nom **ne doit pas** être suivi de `:` ou `.`). C'est la couche qui sépare `verdict X` de `Verdict : X`.
3. `has_live_marker` sur `CONCERN_MARKERS` (concaténé avec `BLOCK_VERDICTS`, `APPROVAL_REFUSALS` et les glyphes de sévérité) — chaque occurrence **survivante** est re-testée contre sa fenêtre de citation (`_is_cited`, bornée au **paragraphe**, et qui ne lit que le **dernier mot** placé devant le token).

Les **symboles** sont cités plutôt que des numéros de ligne : un numéro de ligne périmé dans une doc durable est exactement la classe d'incident que le dépôt a déjà consignée (critère D.5). Le contrat d'**émission** (#14682) et cette forme de **réponse** sont les deux faces du même problème, et élargir le filet reste écarté pour la raison mesurée là-bas — la voie sûre est de rédiger la réponse autrement, pas d'ajouter une exception au scanner.

**Corollaire opérationnel — nommer le token sans se créer de réserve.** Trois surfaces, trois régimes, et les confondre est la cause des instances mesurées :

- un **commentaire** ou une **review** est classé par `classify()` : la forme sûre ci-dessus s'y applique, sans exception ;
- un **body de PR** n'est pas lu par cet organe (il lit commentaires et reviews) — mais il est lu par d'autres gardes, donc y **cager** le token reste la bonne habitude, et pour la même raison : un token nu y est un token qu'un futur organe pourra lire comme émis ;
- le **dossier `[ADJOINT PREFLIGHT]`** est le seul endroit conçu pour qu'une mesure **nomme** le token sans se créer de réserve : `_strip_adjoint_dossier` retire les blocs bien délimités, et un commentaire qui **ouvre** sur un bloc est un dossier **dans son intégralité** (#17065) — la prose qui **suit** le marqueur fermant est lue comme la **narrative** du dossier, pas comme des remarques. Deux bornes, mesurées au même moment : la prose qui **précède** le bloc reste lue normalement, et un bloc **malformé** (ouvrant sans fermant) n'inertit rien.

**Pourquoi la voie sûre plutôt qu'un filet plus large.** L'organe assume explicitement l'asymétrie : *la sous-accusation coûte un merge, la sur-accusation coûte une relecture* — c'est ce qui justifie les faux négatifs **choisis** (token de blocage nu, émission sans gras) et ce qui rend toute exception de prose plus coûteuse que le piège qu'elle ferme. Une lane n'a donc pas besoin que le scanner reconnaisse sa réponse : elle a besoin de savoir **quelle forme** est muette, ce que la table ci-dessus donne.

**Ce que cette section ne tranche pas (#17071).** Elle documente la **forme sûre** et la mesure qui la fonde — elle ne modifie **aucune ligne d'organe**. Les trois pistes de #17071 restent ouvertes : (1) étendre `CITERS` aux formes d'adresse (`Re:`, `@login`, « au head <sha> ») ; (2) cette documentation ; (3) la résolution par thread inline. La piste 1 reste l'arbitrage le plus lourd, pour la raison déjà écrite dans l'issue — écarter le token derrière un `Re:` écarterait aussi les vraies réponses **réitérant** la réserve, et le contrôle négatif ci-dessus (réponse qui réitère → `BOT-CONCERN`) mesure cette borne.

**Instance fondatrice (mesurée 2/2).** Les deux dossiers `[ADJOINT PREFLIGHT]` du 2026-09-21 (#16098, #16196) : mes propres commentaires de mesure — dont la prose citait le token en gras — ont été classés `BOT-CONCERN` **2/2**, le geste de mesure **ajoutant** une ligne à ce qu'il mesurait. Remède appliqué : la mesure vit dans le champ `b0:` du dossier, **jamais** dans un commentaire de prose à côté. Le cas **#16441** (une réponse d'adresse citant la réserve traitée) est l'instance qui a ouvert #17071 ; il est **rapporté par l'issue** avec sa propre reproduction (`python scripts/check_unaddressed_nits.py 16441 --json`) et n'est pas reproduit par la table ci-dessus, dont les lignes sont des formes synthétiques.

### B.1 — pourquoi pas `grep -c sorry` (mesure 2026-08-14)

Sur les 21 lakes : **484 faux `sorry` pour 21 réels (23×)** — `grep -c sorry` compte la prose (docstrings, `-- commentaires`, feuilles de route). **9 lakes à 0 réel** affichent des comptes naïfs positifs ; ex. `grothendieck_lean` : 68 naïfs, 0 réel — un reviewer appliquant `grep` à la lettre exigerait la justification de 68 `sorry` qui n'existent pas. L'instrument : `python scripts/lean/count_code_sorry.py --json`, champ `distinct_code_sorry` (la même mesure que le gate CI `sorry-filter-mode: real` de `lean-axiom.yml`). Le gate CI mesure déjà juste (`sorry-filter-mode: real`) : c'est le texte de la règle qui pointait le mauvais instrument — un reviewer qui voit `sorry-filter-mode: real` inconnu n'a pas à soupçonner l'organe.

### D.6 — récurrences du ratchet `Output-failure`

- #13517 : PR #13036 (LDA) — bannières `TOOL_FAILURE 0 → 21`, `MACHINE_PATH 0 → 14`, **approuvée par Hermes** alors que le garde rend `rc=1`.
- #3473 (juin 2026) : famille ~15 filles de bannières d'échec passées sous la détection d'erreurs Python classique.
- #11693 (18/08) et #11685 : remplacements de rendus SVG/figures par des bannières « program is not installed ».

Ces bannières ne déclenchent ni `execution_count` nul ni le grep d'erreurs volontaires : les points 1-3 de la règle restent verts, c'est le ratchet seul qui les voit — la même invisibilité aux organes d'exécution que la perte de sortie (D.7). Déplacé de la règle, tranche 2.

### D.7 — #15209 : l'effondrement de sortie vert sur toutes les gates

`Lean-7b-Examples.ipynb`, `6b327a9bf` → `56d98429a` (#15209) : **nombre de cellules inchangé, 0 erreur, `execution_count` réels partout** — et **10637 → 2985** caractères de sortie (cellules `2195 → 147`, `2568 → 38`, `2074 → 42`). Tous les organes d'exécition verts (`exec_count`, grep d'erreurs volontaires) : la perte réelle leur était invisible. C'est le contre-exemple fondateur du ratchet `Output-collapse` (bloquant, T2 de #21424/#15327) : une perte de sortie d'un ordre de grandeur ne déclenche **aucune** gate d'exécution, d'où le verdict `SIGNATURE` — la dégradation gracieuse (`if api_ok:`) est le contournement de C.2 par la porte de secours, pas une exécution réussie.

### D.8 — #15862 / #16097 : la perte de source invisible aux ratchets de sortie

**#15862** — `GameTheory-06e-Open-Source-Game-Theory-Python.ipynb`, `244c7c54f032` → `7a355873de32`, cellule `c989_independent_v2` : **8425 → 5309** caractères de source (−37,0 %, 3116 perdus). Une table déclarative et un `assert` avaient disparu, **aucun organe rouge** : une table supprimée et un `assert` reduit ne produisent **aucune sortie**, la perte est invisible par construction aux ratchets de sortie. Fondation du ratchet `Source-collapse` (advisory, #15901).

**#16097** — `ANALYSE-01-Sendov-Lean-Python.ipynb`, cellule `40cb37d5` : **1132 → 1728** caractères (la cellule **grossit** — la même écriture qui a retiré le code a ajouté une note de récupération) et `ast.parse(...).body` **10 → 0** : tout le code replié en un seul commentaire. Le ratchet de volume ne pouvait pas le voir (le gate s'arrête avant tout plancher quand la tête est plus longue) et `notebook-cell-source-parses` non plus (une cellule intégralement commentée se **parse** proprement). D'où le second mécanisme `STRUCTURE` (#16110) : `emptied` et `orphan-output` ne consultent que la cellule, aucune exemption ne les blanchit — restaurer la source ou retirer la sortie. Définitions (déplacées de la règle, tranche 2) : `emptied` = la cellule avait des instructions, elle n'en a plus ; `orphan-output` = elle porte une sortie qu'aucune instruction ne peut avoir produite — le code est parti, la preuve d'exécution est restée.

## Prescription B.0 détaillée (déportée de CLAUDE.md, tranche #11554)

**Lire l'ÉTAT d'une review n'est pas lire la review.** Le champ `reviews[].state` est **structurellement aveugle** aux deux canaux qui portent le plus de substance sur ce dépôt :

| Canal | Ce que `reviews[].state` en dit | Où le contenu vit réellement |
|---|---|---|
| **Nits du user** | *rien* — postés en issue comments, aucune entrée dans `reviews[]` | `comments[].body` |
| **Réserves d'Hermes** | `COMMENTED` — le verdict est un **préfixe de body** (`[Hermes] COMMENT_WITH_CONCERNS`) | `reviews[].body` |
| **Commentaires inline** | *rien* — absents de `gh pr view --json comments,reviews` | `reviewThreads` (GraphQL), champ `isResolved` |

Avant **tout** `gh pr merge`, énumérer les **trois** surfaces et vérifier que chaque remarque postée après le dernier commit est **levée** par l'une de ces trois choses, et rien d'autre :

1. une **réponse écrite** sur la PR qui nomme la remarque (traitée en code — en citant le commit — traitée en argument, ou refusée en le disant) ;
2. un **thread inline résolu** (`isResolved: true`) ;
3. une **issue de suivi ouverte et nommée AVANT le merge** (reportée sciemment) — le commentaire de merge peut la rappeler, il ne peut pas la créer.

**Une levée porte un AUTEUR et une HEURE — sans les deux, ce n'est pas une levée.**

- **Qui** : une phrase écrite par **l'auteur de la PR** ne lève pas une réserve posée par **un tiers**. Se lever soi-même une réserve d'autrui n'est pas y répondre, c'est la déclarer répondue.
- **Sous le login partagé, seul le coordinateur lève par une phrase.** Toutes les lanes écrivent sous `jsboige` : sur une PR `jsboige`, une phrase de levée signée `jsboige` est indiscernable d'une auto-levée, et l'organe la refuse quelle que soit la lane qui l'a écrite (#13316, #13495). La levée par phrase se fait sous `myia-ai-01`, avec `[OVERRIDE] lane myia-ai-01:CoursIA` en tête de ligne, et **elle nomme l'auteur de la réserve par son login** (ou par la persona Hermes). Une lane qui a traité une réserve le dit sur la PR et le signale au coordinateur. Elle garde les voies 2 et 3 ci-dessus. Exception Q185 (user, 2026-11-13) : l'adjoint `myia-po-2025:CoursIA-2`, sous son App `coursia-lane-po-2025[bot]`, lève aussi par phrase les réserves de bot (Hermes, `clusterManager-Myia`, bots), `[OVERRIDE] lane myia-po-2025:CoursIA-2` en tête — jamais celles du coordinateur, du user ou d'une autre lane.
- **Quand** : tout ce qui lève doit exister **avant** `gh pr merge`. Un commentaire de merge est un compte-rendu, **jamais une porte**.

**Un commit poussé après la remarque ne la lève PAS à lui seul.** Un push muet est indiscernable d'un push qui répond : ce qui lève une remarque est **une phrase**, pas un SHA.

L'écoulement du temps n'est **pas** une levée. `mergeStateStatus: CLEAN` n'est **pas** une levée. `state: COMMENTED` n'est **pas** une absence de réserve. Un reviewer qui écrit « je ne peux pas approuver seul sur ce format » **bloque** — c'est un refus d'approbation, pas un avis.

**Organe** (la règle ne tient pas par la vigilance) :

```bash
python scripts/check_unaddressed_nits.py <PR>        # exit 1 = ne pas merger
python scripts/check_unaddressed_nits.py --audit --limit 400
```

**`exit 0` répond « aucune phrase de levée ne manque » — et rien d'autre.** Il ne dit ni **qui** l'a écrite, ni **avant ou après le merge**, ni si la **substance** est traitée. Ces trois-là se lisent à la main, et la troisième exige d'**ouvrir les corps de review** : un `state: COMMENTED` de `jsboige` est un verdict Hermes dont le sens vit dans le préfixe du body. L'organe ne lit aussi que ses **marqueurs** : une réserve bloquante posée **sans** marqueur, en prose libre, rend `rc=0` — le contrat est côté **émission**, et les marqueurs ne s'élargissent pas à la prose ([pr-review-discipline.md](../../.claude/rules/pr-review-discipline.md)).

### Les 5 points du merge — détail des preuves (déporté de CLAUDE.md, tranche #11554)

**Preuves vérifiables, pas mots-clés** : « Papermill SUCCESS » / « tests passed » / « sorry count -1 » / « BEATS » / « FALSE POSITIVE » sans log/lien CI / `lake build SUCCESS` post-modif / multi-seed ≥4 + edge ≥2σ / 3 cellules-types vérifiées = **invalide**.

**Honnêteté des rapports** : pas de « DONE »/« fixed »/« validated » sans validation post-fix relancée. Rapporter « 5/7, 2 restantes », pas « DONE ». Pas de markdown « RAPPORT »/« AUDIT » comme preuve sans code valide.

**Reviewers (humains ET bots)** : critères CHANGES_REQUESTED par domaine → [pr-review-discipline.md](../../.claude/rules/pr-review-discipline.md) §A-H. **APPROVED malgré violation = complicité.**

## Incident fondateur B.0 — PR #10761 (récit déporté de CLAUDE.md, 2026-08-21)

**Incident fondateur — PR #10761** : mergée le 2026-08-14T04:15Z sous `myia-ai-01` malgré 2 nits user du 2026-08-13T11:07 (**17 h avant**) et une review Hermes `COMMENT_WITH_CONCERNS` confirmant ces 2 nits + 3 points neufs. `mergeStateStatus: CLEAN`, `reviews[].state: COMMENTED` : les deux champs qu'un merge-gate lit d'ordinaire étaient verts, et le notebook a été mergé en attribuant à tort le théorème de Sendov à T. Tao (la preuve est de **Lech Mazur** ; Tao en signe la digestion, il l'écrit lui-même). Epic de reprise : **#11044**.

> **Cette attribution est corrigée depuis** — `e1ad7868a` (PR #11065, Epic #11044) : Lean-19 et Lean-20 portent désormais « preuve L. Mazur, digestion T. Tao ». Le récit ci-dessus reste le fondement de la règle — le merge fautif a bien eu lieu — mais l'état du dépôt n'est plus celui-là, et ce fichier est chargé par chaque agent à chaque session : y laisser un présent périmé, dans la règle même qui exige de vérifier ses affirmations, apprend l'inverse de ce qu'elle demande. **La classe de défaut, elle, reste vivante** (#11110 Lidman, #11127 Gill) : une citation se vérifie contre la source, et *après* avoir établi qu'une référence est fausse, il reste à lire **qui a signé** la vraie avant de conclure sur l'attribution — « l'article n'existe pas » et « l'attribution est fausse » sont deux propositions distinctes.

## Levée B.0 — les instances qui fondent « un AUTEUR et une HEURE » (récits déportés de CLAUDE.md, 2026-09-13)

`CLAUDE.md` §B.0 pose la prescription — *une levée porte un auteur et une heure ; sans les deux, ce n'est pas une levée* — et renvoie ici pour les faits qui l'ont fait écrire. Les deux instances ne se recouvrent pas : la première est un défaut d'**auteur**, la seconde un défaut d'**heure**.

### Qui lève — #12798 : la réserve d'un tiers éteinte par l'auteur de la PR

Une review `[Hermes] COMMENT_WITH_CONCERNS` a été portée comme levée par une **phrase de l'auteur de la PR lui-même**. Se lever soi-même une réserve posée par un tiers n'est pas y répondre : c'est la **déclarer** répondue — et `reviews[].state` ne distingue pas les deux cas.

Ce que la réserve visait était réel : le livrable committé était un **stub rendant `Cle presente False`**, sous un body annonçant `SOTA-OK`. La phrase de levée n'a rien corrigé ni argumenté ; elle a seulement fermé le canal par lequel le défaut se voyait. D'où la clause : **l'auteur d'une PR ne lève pas la réserve d'un tiers**, quelle que soit la qualité de sa réponse. Ce qui la lève est le tiers lui-même, un thread inline résolu, ou une issue de suivi nommée avant le merge.

### Quand lève — #12347 : la levée postée 32 s APRÈS le merge

Chronologie mesurée, sur une seule journée :

| Heure (UTC) | Événement |
|---|---|
| 17:03:20Z | `CHANGES_REQUESTED` posée |
| 21:23:56Z | `gh pr merge` — la réserve est encore vivante |
| **21:24:28Z** | levée postée — **32 s après le merge**, et annotée comme telle par son auteur |

Aucune ignorance n'est en cause : l'auteur de la levée savait qu'il écrivait après le merge, et l'a écrit. Rien ne contraignait l'ordre — c'est précisément ce que la règle contraint désormais. **Un commentaire de merge est un compte-rendu, jamais une porte** : ce qui lève doit exister *avant* `gh pr merge`, sans quoi la levée documente le merge au lieu de l'autoriser.

### Ce qu'un commit ne lève pas — #10761, le rebase muet

Sur #10761 (récit complet ci-dessus), le « traitement » des deux nits du 2026-08-13T11:07 fut un **rebase à 19:41** qui n'adressait ni l'un ni l'autre. Un push muet est **indiscernable d'un push qui répond** : le diff ne dit pas quelle remarque il prétend traiter, et le compteur de commits postérieurs à une review ne mesure donc rien. Ce qui lève une remarque est **une phrase**, pas un SHA.

### Où lève — #16780 : le waiver par pointeur vers un fichier local

Sur #16670, un commentaire fut posté dont le **corps entier** était `@C:\Users\jsboi\AppData\Local\Temp/a16670.md` — la trace visible de `gh ... --body "@$TEMP/a16670.md"` là où `--body-file` était voulu (`gh` n'expande pas `@file`, il poste la chaîne littérale). Le harnais de merge lut ce corps comme un **waiver DWELL L3** et nourrit une escalade de merge avec. Mais le fichier visé vit sur **une machine tierce** : aucun lecteur de la PR — ni ai-01, ni un bot, ni un contributeur — ne peut l'ouvrir. Le signal ne porte aucun contenu vérifiable ; tout son sens tient dans le *nom du fichier*. **Une autorisation que personne ne peut relire est une autorisation fabriquée.**

La convention est tranchée par écrit (#16780) : **un waiver par pointeur est interdit**. Si un waiver compte pour un merge, sa **substance** est sur la PR — une phrase qui dit ce qui est levé et pourquoi. Le scratchpad garde le détail, la PR porte la décision. Le garde `scripts/ci/check_local_path_waivers.py` (check advisory câblé dans `local-path-waiver-guard.yml`) rougit sur tout commentaire dont le corps est un chemin seul ou contient un segment de profil Windows `[A-Za-z]:[\/]Users[\/]` — contrôle positif : le corps #16670 exact, rejoué en test unitaire (le commentaire original a été supprimé par le user).

## § Levier B — rationales, mesures et incidents déportés de `.claude/rules/pr-review-discipline.md`

Tranche 1 du slimming du harnais (#15204, parent #12051) : le détail déplacé ici est **mot pour mot** celui qui figurait dans la règle auto-chargée. La règle conserve ses obligations, interdictions, seuils, marqueurs et commandes d'organe ; ce qui part ici est la **justification**, la **mesure** et le **récit d'incident**. Les numéros de ligne cités renvoient à la version de base de la règle (`36c27857ad109`), avant déplacement.

### Traçabilité — chaque bloc déplacé, sa ligne d'origine et sa cible

| Ligne d'origine (base `36c27857ad109`) | Bloc déplacé | Porté par |
|---|---|---|
| L13 | filet B.0 élargi aux mots de prose — sur-accusation x5 | § « Émission du verdict — instance fondatrice et mesure (#14682) » (déjà présent) |
| L17 | mesure fondatrice du seuil `DIAG-LOOP` (#14821) | § « L17 » ci-dessous |
| L25 | `statusCheckRollup` non trié — rouges périmés (#16765) | § « L25 » ci-dessous |
| L44 | coût d'une PR par PR, pas par ligne (Q162 b) | § « L44 » ci-dessous |
| L55 | mesure `grep -c sorry` vs `distinct_code_sorry` | § « B.1 — pourquoi pas `grep -c sorry` » (déjà présent) |
| L60 | valeur du cliquet « rougir sur tout nouveau nom » | § « L60 » ci-dessous |
| L62 | `proof-integrity` antérieur au 2026-07-28 (parser aveugle, #8740) | § « B.3 — le gate `proof-integrity` était structurellement aveugle au `native_decide` » (déjà présent) |
| L64 | B.3 « non applicable » — deux cas à écrire tel quel | § « L64 » ci-dessous |
| L68 | sigma ne suffit pas ; `linear` n'est pas la jambe de la conjonction | § « L68 » ci-dessous |
| L70 | les trois contre-exemples ML qui fondent (3) | § « C — les trois contre-exemples ML inscrits » (déjà présent) |
| L80 | la position d'un bloc d'interprétation ne se vérifie pas automatiquement | § « L80 » ci-dessous |
| L81 | SC-09 — un carnet qui raconte sa propre correction | § « L81 » ci-dessous |
| L84 | une issue fille ne repeint pas une cause réparable | § « L84 » ci-dessous |
| L86 | récurrences du ratchet `Output-failure` (#3473, #11685, #13517) | § « D.6 — récurrences du ratchet `Output-failure` » (déjà présent) |
| L88 | contre-exemple fondateur de l'effondrement de sortie (#15209) | § « D.7 — #15209 » (déjà présent) |
| L90 | perte de source invisible aux ratchets de sortie (#15862, #16097) | § « D.8 — #15862 / #16097 » (déjà présent) |
| L92 | récit de l'advisory `.NET` (#5214) | § « D — #5214 » (déjà présent) |
| L98 | origine de la règle des totaux de README (#17029, #9377, #17636, #17645) | § « L98 » ci-dessous et § « E — #5345 » (déjà présent) |
| L112 | un verdict `INTRINSIC` se vérifie à la source (#21121) | § « L112 » ci-dessous |

### Tranche 2 — regrowth post-#22967 (base `dace76da80e8`)

Deuxième passe sur la même règle (#11554) : entre la tranche 1 et le 2026-11-19, la règle avait regagné ~2 158 o de justification inline. Même contrat que la tranche 1 : le détail déplacé est **mot pour mot**, la règle conserve obligations, interdits, seuils, marqueurs et commandes d'organe ; partent justification, mesure et récit. Les numéros de ligne renvoient à la base `dace76da80e8`.

| Ligne d'origine (base `dace76da80e8`) | Bloc déplacé | Porté par |
|---|---|---|
| L11 | ligne Provenance (simple mention de la base tranche 1) | en-tête de la règle → § Levier B (les deux bases y sont nommées) |
| L15 | « instance #14658, mesure #14682, scan 80 PRs » | § « #14682 » (déjà présent) |
| L19 | phrase dupliquée sur le contrat côté émission | § « L17 » (déjà présent) |
| L23 | « muet par résidu assumé, pas par filet » | § « #17071 » (déjà présent, ligne « résidu assumé » de la table) |
| L27 | jambe rouge résiduelle ayant bloqué une PR verte | § « L25 » (déjà présent) |
| L46 | « mesure du 2026-11-03 » (coût par PR) | § « L44 » (déjà présent) |
| L59 | « mesure du 2026-08-14 » (`grep -c sorry`) | § « B.1 » (déjà présent) |
| L64 | mécanique des trois classes d'axiomes | § « L64 bis » ci-dessous |
| L68 | détail des deux cas B.3 + renvoi « incidents » | § « L64 » (déjà présent) |
| L88 | « même avec une issue fille » + rationale byte-surgical | § « L84 » et § « D.5 » (déjà présents) |
| L90 | « ex. `0 → 21` » + mécanisme d'invisibilité des bannières | § « D.6 » (« 0 → 21 » déjà présent ; mécanisme ajouté) |
| L92 | « porte de secours » + détail des exemptions `MAGNITUDE` | § « D.7 » (déjà présent) ; la définition des exemptions reste dans la règle (point 8) |
| L94 | intérêt de l'indépendance sortie/source + second mécanisme #16110 + définitions `emptied`/`orphan-output` | § « D.8 » (déjà présent ; définitions ajoutées) |
| L96 | « (pas de kernel .NET en CI) » | § « D — #5214 » (déjà présent) |
| L102 | « dérivent à chaque ajout » + mandats #9377 + « quelle que soit la qualité de son audit » | § « L98 » (mandats déjà présents ; dérive ajoutée) |
| L116 | exemples de sorties de substitution (H.1) + « grille remplie sur une prémisse non vérifiée » | § « L112 » (phrase déjà présente ; exemples ajoutés) |

### L17 — le seuil `DIAG-LOOP` et sa mesure fondatrice (#14821)

Sur cinq jours, la PR #14821 a reçu 31 commentaires totalisant 68 101 caractères d'infra-diagnostic ; 25 des 28 commentaires de diagnostic n'étaient rattachés à aucune action. Le livrable n'avait pas bougé depuis le commit du premier jour. Cette répétition imposait une lecture aux lanes sans faire avancer la PR : c'est le coût que la règle évite en interdisant le commentaire de diagnostic sans action concrète dans le même cycle.

Le détecteur B.0 applique un seuil complémentaire : plus de trois `[DIAG]` consécutifs sans `[ACTION]` intercalé produisent `DIAG-LOOP`. Le seuil repère une boucle de commentaires déjà émis ; il ne remplace pas l'obligation préventive de la règle.

### `[BASE-INHERITED]` — un rouge hérité de la base n'est pas un nit (#26364)

Tranche B.0 du plan #26364. La règle `proactive-coordination` demande à une lane qui rencontre un rouge non réparable par elle de l'**écrire en commentaire** sur la PR, puis de poursuivre avec `--ignore-red`. Ce commentaire portait jusqu'ici la forme libre, que l'organe B.0 (`check_unaddressed_nits.py`) lisait comme une réserve de plus : la lane payait un nit pour avoir signalé une panne qui n'était pas la sienne.

Le marqueur `[BASE-INHERITED]`, en **première ligne non vide**, dit à l'organe que le rouge vient de `main` et n'appelle aucune action de la lane : il est classé **non-nit**, selon le même contrat **côté émission** que `[DIAG]` — l'organe ne lit que des marqueurs, jamais la prose. Trois bornes, couvertes par `scripts/tests/test_check_unaddressed_nits_26364.py` : un commentaire qui porte une réserve vivante **reste un nit** malgré le marqueur ; le tag ne compte ni comme `[DIAG]` ni comme `[ACTION]` dans le seuil `DIAG-LOOP` ; et il ne dispense pas de nommer l'issue de suivi quand une est due (voie 3).

Détail déplacé de la taxonomie `[ACTION]` / `[DIAG]` / `[ASK]` : le dossier `[ADJOINT PREFLIGHT]` exige son marqueur en tête du commentaire (`check_adjoint_prevalidation.py`) — la règle ne le porte plus que par le nom du marqueur.

### L25 — `statusCheckRollup` est une liste plate non triée (#16765)

Les rouges périmés restent dans la liste : **12/160 PRs mesurées**, dont les fondateurs #16232 / #16499 / #16579 — six rouges tous supersedés sur le même head. Symétriquement, une jambe rouge **résiduelle** d'une suite distincte a déjà bloqué une PR verte (#11532, CodeQL) : c'est ce que le helper rend sous `residual_reds`.

### L44 — le coût d'une PR se paie par PR, pas par ligne (Q162 b)

Mesure du 2026-11-03 sur **2 075 PRs** : 8 commentaires et reviews en moyenne pour un diff de quelques lignes, contre 15 pour un diff de grande taille. Le saucissonnage coûte plus cher que le travail.

### L44 bis — le mandat de fournée vit dans le body de l'issue, pas dans une consigne PR par PR

**Origine.** Concern user du 2026-09-12 sur #15724 : « Le geste pourrait comprendre une fournée au moins 10 fois plus grosse. Modifier le body de l'issue ET/OU mettre des garanties de CI sur le contrôle des diffs. » La moitié CI est devenue `scripts/ci/check_trivial_diff.py` (#15740). Cet organe est advisory et ne regarde que les genres META (docs, readme, guard, ledger, test) : une PR de contenu de carnet lui échappe. La moitié « body de l'issue » a été appliquée une fois à la main (#15719 refondue en fournées, #15737 qui absorbe 10 PRs) sans être écrite en règle.

**Mesure de rechute (2026-11-11, campagne #19297).** En 24 h, 43 PRs « blocs de fin canoniques » et une trentaine d'issues de tranche neuves, d'un à trois carnets chacune. Part5-Frontières a reçu une issue par carnet. Le compteur d'issues ouvertes est monté pendant que la flotte cherchait à le faire baisser. Remède appliqué le jour même : bloc d'état et forme de livraison écrits en tête du body de #19297.

**Forme de la fournée écrite dans le body.** Elle fixe la taille d'une PR, le claim posé sur l'issue elle-même avec une clause `paths:`, et la fin des issues de tranche : les PRs suivantes renvoient à l'issue de série ou de famille au lieu d'en ouvrir une par carnet.

**Bloc d'état daté.** La lane qui livre une fournée met à jour sa ligne du bloc. La commande de mesure du bloc est celle de l'organe de la série, par exemple `scripts/notebook_tools/check_series_finish.py --series <S> --json`. `scripts/epic_body_staleness.py` repère les Epics dont le body ignore des livraisons mergées : 44 au 2026-11-11, #19297 comprise.

### L60 — pourquoi la whitelist des axiomes interdit les wildcards

Le cliquet qui fait rougir sur tout nouveau nom est **toute la valeur du gate** : c'est ce comportement, et non la liste blanche, qui empêche l'introduction d'un `Classical.choice` non vetted.

### L64 — B.3 « non applicable » : deux cas à écrire tel quel

(a) le job n'est pas câblé sur le lake de la PR (#8677) ; (b) il l'est, mais ses `target-modules` n'atteignent pas le module modifié (#8782) — un vert hors-cible est **indiscernable** d'un vert sur cible dans le rollup (job advisory `target-coverage`).

### L64 bis — mécanique des trois classes d'axiomes `forbidden`

Déplacé mot pour mot de la règle (tranche 2) : `native_decide.*` (réduction par le noyau natif **sans preuve** — vide le théorème), `sorryAx` (`sorry` **transitif**, qu'un `grep -c sorry` ne verra jamais), `Classical.choice` (non-constructif, souvent légitime).

### L68 — pourquoi sigma seul ne suffit pas, et pourquoi `linear` n'est pas la jambe

Sigma mesure la **dispersion inter-seeds**, pas la significativité. `loss_fn="linear"` est un **contrôle de biais**, jamais la jambe de la conjonction : il est aveugle à la dispersion, si bien qu'un modèle plus précis peut « perdre » face à une baseline plus biaisée (#10961, CE1).

### L80 — la position d'un bloc d'interprétation ne se vérifie pas automatiquement

Aucun check automatique ne vérifie la position d'un `### Lecture du résultat` / `### Interprétation` (~99 % de FP) : **le regard humain est l'organe**.

### L81 — SC-09 : un carnet qui raconte sa propre correction

Cas fondateur : environ un tiers du carnet en récit de cycle, **mergé avec toutes les gates vertes** — les gates mesurent la mécanique, pas la prose.

### L84 — une cause réparable ne se documente pas

Documenter une cause réparable par la flotte (environnement, dépendance, clé, machine), même avec une issue fille, est une « jambe de bois repeinte » : la cause reste réparable, donc elle doit être réparée ou routée vers la machine qui a l'environnement. Le verdict `CAUSE_DOCUMENTED_ONLY` a été retiré de la grille C.4 (#21424 T7) ; il ne reste que `CAUSE_FIXED` et `CAUSE_INTRINSIC`.

### L98 — l'origine de la règle des totaux de README

Ces statistiques dérivent à chaque ajout de carnet — d'où le renvoi à la régénération plutôt qu'à la mise à jour manuelle, même avec un audit parfait. Périmètre visé : total de notebooks, comptes par langage ou par sous-dossier, comptes de cellules, bandeaux « N notebooks ».

Arbitrage user 2026-09-24 (#17029 revertée) ; mandat user du 2026-08-04 (#9377) ; durcissement du check-run `prose-counts` par #17636 puis #17645 (bloquant sur les lignes ajoutées). Le cas de la liste laissée périmée plus bas est dans la section « E — #5345 Probas » ci-dessus.

### L112 — un verdict `INTRINSIC` se vérifie à la source (#21121)

**#21121** : TorchLean déclaré « non public » — il l'était depuis cinq mois. Une grille de verdicts remplie sur une prémisse non vérifiée n'est pas une preuve : le reviewer vérifie lui-même que l'outil existe, qu'il est public et installable.

Sorties de substitution visées par H.1 (déplacées de la règle, tranche 2) : ASCII au lieu d'une image générée, réimplémentation jouet au lieu de la lib, stub au lieu d'un appel de service, sortie fabriquée au lieu d'un backtest.

### L120 — §A bis réécrite : la PR de campagne (mandat du mainteneur du 30/11)

**Mandat du mainteneur du 30/11 (verbatim).** « Chaque PR doit nous rapprocher substantiellement de l'objectif fixé par les issues. Si un geste devra être répété dix fois sur chaque notebook, ça n'est pas le bon geste. Rajouter quelques lignes par PR fait partie de ces mauvais gestes qui prennent de la place utile dans l'activité du cluster. » Et : « Attention à la PR pour la PR, le travail doit être substantiel, sinon les métriques ne valent rien. »

**Ce qui change.** L'ancienne §A bis fixait un seuil universel (moins de vingt lignes de diff) et posait une question unique au reviewer (« le geste peut-il être étendu ? »). La règle nouvelle remplace le seuil par un critère de **substance** — le geste rapporté à l'objectif de l'issue — et ajoute la garde `campaign-thin`, verdict advisory de `scripts/ci/check_trivial_diff.py`.

**Prescriptions (règle complète).**

- Un geste de campagne (même geste, même issue : densité, parité, spécifications, navigation, README) se livre en **fournée d'une sous-série ou d'une classe entière**, jamais carnet par carnet.
- Un carnet touché est traité **en entier, une fois** ; une passe partielle ne constitue pas une livraison achevée.
- Les PRs fines déjà ouvertes se replient par cherry-pick dans une branche de fournée ; leur travail est conservé et le body de la fournée nomme les PRs remplacées.
- Restent légitimes le correctif bloquant (dont un correctif réel de deux lignes), le bump de sous-module et la PR dont l'issue est elle-même le sujet.
- Le critère est la substance du geste et son rapport à l'objectif de l'issue, pas un seuil universel de lignes.
- La garde advisory `campaign-thin` nomme le motif répété quand une lane porte au moins trois PRs ouvertes de faible volume liées à la même issue ; elle ne bloque pas une PR isolée ni un petit correctif réel.
- Le reviewer demande quel geste commun peut être livré en fournée et vérifie le carnet touché en entier ; il ne refuse que si l'extension proposée est écartée sans motif.
- Une campagne identifiée se suit dans l'issue qui la porte, sous un bloc d'état daté (forme décrite en §L44 bis) ; les constats petits et locaux restent une ligne dans l'issue de série ou de famille, pas une issue neuve.

**Conservation.** Les six prescriptions de l'ancienne règle — seuil et fournée, repli par cherry-pick, constat local en une ligne, élargissement proposé par le reviewer, refus conditionné à l'extension écartée sans motif, bloc d'état daté — sont reprises ci-dessus ; seul le seuil chiffré est remplacé par le critère de substance, qui le rend caduc. Aucune obligation n'est perdue, et la garde `campaign-thin` en ajoute une.

**Pourquoi le détail est ici.** La surface autochargée garde l'obligation, le critère et le nom de la garde ; le verbatim, les exceptions et la recette de suivi restent au tier 2. Deux raisons convergent : le cliquet `scripts/ci/check_harness_weight_delta.py` refuse toute croissance de la surface chargée à chaque session, et réécrire le §A bis ne pouvait donc pas être neutre en octets ; et la règle `harness-hygiene` place le détail durable dans `docs/`, référencé en une ligne depuis le harnais. Bloc déplacé : `.claude/rules/pr-review-discipline.md`, §A bis, lignes 42 à 53 de `origin/main` → cette section.

<a id="slim-29600-review-tranche5b"></a>
## § Levier 1 — texte intégral du skill `/pr-review` avant la tranche 5b (amincissement #29600)

Tranche 5b de l'amincissement du harnais (#29600, 2026-12-15) : [`.claude/skills/pr-review/SKILL.md`](../../.claude/skills/pr-review/SKILL.md) ne garde que la **couche décision** — portes, seuils, verdicts, obligations, commandes d'organe — et la porte en tête, parce qu'une troncature garde le début. Cette section archive le texte d'origine **mot pour mot** (base `220608ed958`, 19 255 caractères, lignes numérotées), une ancre `slim-29600-review-<section>` par section ; ce que le skill a perdu se lit ici : justifications, mesures, instances fondatrices, mécanismes et renvois. Une seule entorse, signalée dans le bloc : les deux seuils chiffrés de la table §A (L38-L39) y sont écrits en lettres, la garde `prose-counts` refusant un compteur d'artefacts ajouté en prose (#9377) ; le skill garde les chiffres. Les liens relatifs des blocs archivés sont écrits depuis l'emplacement du skill (`.claude/skills/pr-review/`).

Deux règles de portée suivent le même geste et ont leur corps dans les fichiers frères du skill : [student-pr-reviews.md](../../.claude/skills/pr-review/student-pr-reviews.md) et [feedback_comment_action_link.md](../../.claude/skills/pr-review/feedback_comment_action_link.md) ; la règle auto-chargée n'en est plus qu'un pointeur.

| Section | Lignes d'origine | Ancre | Ce que le skill garde |
|---|---|---|---|
| En-tête du skill : périmètre, exceptions étudiantes et publiques, contexte | L6-14 | [`slim-29600-review-header`](#slim-29600-review-header) | Gardés tels quels : le titre, le périmètre (L6, L8) et le paragraphe des contributeurs publics (L12). L10 garde sa prescription et pointe vers le fichier frère `student-pr-reviews.md`. L14 est remplacée par un pointeur vers cette section (index des ancres). |
| Émission du verdict — marqueur reconnu (#14682) | L16-18 | [`slim-29600-review-emission-verdict`](#slim-29600-review-emission-verdict) | Gardés : le titre et la prescription (marqueur reconnu, organe B.0, contrat côté émission). Descendu ici : le mécanisme (une réserve sans marqueur est invisible à l'organe et rend `rc=0`) et le renvoi § #14682. |
| Commentaires de diagnostic — taxonomie `[ACTION]` / `[DIAG]` / `[ASK]` (#15511 P1) | L20-22 | [`slim-29600-review-taxonomie-diag`](#slim-29600-review-taxonomie-diag) | Gardées : les trois tags, la liste des commentaires de protocole, le contrat côté émission, le seuil `DIAG-LOOP`, le renvoi à la règle worker. Descendus : le nom de l'organe entre parenthèses (déjà nommé à la section précédente) et le renvoi §L17. |
| Répondre à une réserve — la forme sûre (#17071) | L24-26 | [`slim-29600-review-repondre-reserve`](#slim-29600-review-repondre-reserve) | Gardées : les formes sûres et les formes pièges, et la conséquence (la PR reste bloquée à fond réparé). Descendu : le renvoi à la table de vérité mesurée. |
| Lecture de l'état des checks — à la source, dans les DEUX sens (#16765) | L28-30 | [`slim-29600-review-checks`](#slim-29600-review-checks) | Gardés : la prescription (jamais le premier rouge ni le premier vert, source `check-runs`, pli dernier `started_at` par nom, helper `check_run_state.py`, `residual_reds`, `mergeStateStatus`). Descendus : la mécanique de `statusCheckRollup` (liste plate non triée, jambes supersedées) et le renvoi §L25. |
| Critères CHANGES_REQUESTED obligatoires — la porte (HARD) | L32-34 | [`slim-29600-review-criteres`](#slim-29600-review-criteres) | Gardée telle quelle ; la porte est remontée en tête du skill, avant les mécanismes d'émission, pour que la couche décision reste dans les premiers caractères. |
| A. Composites trop larges (split obligatoire) | L36-45 | [`slim-29600-review-a`](#slim-29600-review-a) | Gardées telles quelles : la table des seuils et l'exemption de fournée homogène. |
| A bis. PR de campagne : une livraison substantielle | L47-49 | [`slim-29600-review-a-bis`](#slim-29600-review-a-bis) | Gardée telle quelle ; descendu le seul lien de renvoi (la phrase cite toujours « §L120 du contexte »). |
| B. Lean : preuve de progrès vérifiable | L51-64 | [`slim-29600-review-b`](#slim-29600-review-b) | Gardés : l'obligation de body (4 points), les trois classes d'axiomes, l'avertissement du 2026-07-28, les deux cas B.3, la définition du câblage et le triage. Descendus : les renvois §B.1, §L64 bis, §L64. |
| C. ML : multi-seed obligatoire | L66-72 | [`slim-29600-review-c`](#slim-29600-review-c) | Gardés : les sept exigences et le refus single-seed avec son exception `[POC]`. Descendus : les renvois. |
| D. Notebooks : preuve d'exécution réelle | L74-92 | [`slim-29600-review-d`](#slim-29600-review-d) | Gardés : les huit points, le refus du diagnostic de dérive, l'advisory `.NET`, les noms d'organes des ratchets (D.6, D.7, D.8) et la définition des exemptions de D.8. Descendus : les renvois §L80, §L81, §L84, §D.5, §D.6, §D.7, §D.8, #5214 ; l'enregistrement dans `fast_lane_registry.py` et ses issues ; l'explication de `SIGNATURE` (bannière et contournement `if api_ok:`) ; les bannières `program is not installed` ; l'indépendance des points 7 et 8 ; « `.NET Interactive` s'exécute localement ». |
| E. Documentation / Admin : groupement obligatoire, feuille README | L94-98 | [`slim-29600-review-e`](#slim-29600-review-e) | Gardés : le groupement des PR docs, le refus des totaux de README, l'organe `check_prose_quantitative_claims.py` et son check-run `prose-counts`, le corps de présentation d'un notebook ajouté, la cohérence du README entier. Descendus : les renvois (§L98 et fin de paragraphe). |
| F. Audit reassessment / « false positive » | L100-102 | [`slim-29600-review-f`](#slim-29600-review-f) | Gardée telle quelle (le renvoi `audit-reassessment.md` reste). |
| G. QC : backtest obligatoire | L104-106 | [`slim-29600-review-g`](#slim-29600-review-g) | Gardée telle quelle. |
| H. Vrai outil SOTA + problème non-trivial | L108-116 | [`slim-29600-review-h`](#slim-29600-review-h) | Gardés : les trois refus, les cinq verdicts, la vérification firsthand d'un verdict `INTRINSIC`, les exceptions du point 3. Descendu : le renvoi §L112. |
| I. Organe neuf : avec son plan de fournées | L118-120 | [`slim-29600-review-i`](#slim-29600-review-i) | Gardée telle quelle. |
| Voir aussi | L122-126 | [`slim-29600-review-voir-aussi`](#slim-29600-review-voir-aussi) | Gardés : les trois renvois ; les deux règles de review pointent vers les fichiers frères du skill, la ligne du contexte porte le texte intégral des sections. |

<a id="slim-29600-review-header"></a>
### En-tête du skill : périmètre, exceptions étudiantes et publiques, contexte — L6-L14

Gardés tels quels : le titre, le périmètre (L6, L8) et le paragraphe des contributeurs publics (L12). L10 garde sa prescription et pointe vers le fichier frère `student-pr-reviews.md`. L14 est remplacée par un pointeur vers cette section (index des ancres).

Lignes L6-L14 du skill d'origine, verbatim :

```text
# PR Review Discipline — anti-complaisance

S'applique à **tous les reviewers**, humains et bots (clusterManager-Myia, jsboige self-bot, ai-01 coordinateur).

**Exception — PRs de TP étudiantes (mandat user 2026-05-20).** Les critères A-H ci-dessous visent les PRs **internes/contributeurs**. Les PRs **étudiantes** suivent [student-pr-reviews.md](../../rules/student-pr-reviews.md) : review **bienveillante**, bypass template + CI, **pas de CHANGES_REQUESTED** sur scaffolding. Ne PAS appliquer A-H à un TP étudiant.

**Contributeurs publics.** Les critères de fond A-H restent applicables à une PR publique ordinaire, mais le triage, le ton et l'escalade suivent [public-contribution-triage.md](../../rules/public-contribution-triage.md) : aider à qualifier et corriger, jamais opposer un verdict abrupt ou impersonnel. Une correction volontaire d'exercice suit en plus [exercise-example-labeling.md](../../rules/exercise-example-labeling.md).

**Contexte, incidents fondateurs, workflow ai-01, anti-patterns détaillés** : [docs/reference/pr-review-context.md](../../../docs/reference/pr-review-context.md) — §Levier B : provenance des fragments déportés, bases `36c27857ad109` puis `dace76da80e8`.
```

<a id="slim-29600-review-emission-verdict"></a>
### Émission du verdict — marqueur reconnu (#14682) — L16-L18

Gardés : le titre et la prescription (marqueur reconnu, organe B.0, contrat côté émission). Descendu ici : le mécanisme (une réserve sans marqueur est invisible à l'organe et rend `rc=0`) et le renvoi § #14682.

Lignes L16-L18 du skill d'origine, verbatim :

```text
## Émission du verdict — un point qui tient le merge porte un marqueur (HARD, #14682)

Toute review (bot ou humaine) formulant **un point tenant le merge** porte un **marqueur reconnu** : préfixe de verdict (`[Hermes] COMMENT_WITH_CONCERNS`, `CHANGES_REQUESTED`) ou glyphe de sévérité (🟡, 🔴). L'organe B.0 (`scripts/check_unaddressed_nits.py`, `CONCERN_MARKERS`) ne lit **que** ces marqueurs : une réserve bloquante posée en prose libre **sans** marqueur lui est invisible et rend `rc=0`. **Ne pas élargir** le filet à des mots de prose : le contrat est côté émission, pas côté filet ([pr-review-context.md](../../../docs/reference/pr-review-context.md) § #14682).
```

<a id="slim-29600-review-taxonomie-diag"></a>
### Commentaires de diagnostic — taxonomie `[ACTION]` / `[DIAG]` / `[ASK]` (#15511 P1) — L20-L22

Gardées : les trois tags, la liste des commentaires de protocole, le contrat côté émission, le seuil `DIAG-LOOP`, le renvoi à la règle worker. Descendus : le nom de l'organe entre parenthèses (déjà nommé à la section précédente) et le renvoi §L17.

Lignes L20-L22 du skill d'origine, verbatim :

```text
### Commentaires de diagnostic — taxonomie `[ACTION]` / `[DIAG]` / `[ASK]` (#15511 P1)

Tout commentaire agent **de diagnostic** sur une PR porte, en **première ligne non vide**, l'un des trois tags : `[ACTION]` (le commentaire porte une action — patch, rebase, rerun, fix), `[DIAG]` (diagnostic pur, sans action attachée), `[ASK]` (attente d'une décision tierce). Les commentaires **de protocole**, dont le marqueur occupe déjà la première ligne, la gardent et ne portent aucun des trois tags : dossier `[ADJOINT PREFLIGHT]`, claims et livraisons (`[CLAIMED]`, `[CLAIMED-AMEND]`, `[RELEASED]`, `[DELIVERED]`), levées `[OVERRIDE]`, verdicts `[Hermes]`, rouges hérités de la base (`[BASE-INHERITED]`, #26364). Contrat **côté émission**, comme les marqueurs de verdict. L'organe B.0 (`check_unaddressed_nits.py`) bloque la PR à **plus de 3 `[DIAG]` consécutifs sans `[ACTION]` intercalé** (`DIAG-LOOP` — [pr-review-context.md](../../../docs/reference/pr-review-context.md) §L17). La règle worker qui lie commentaire et action vit dans [feedback_comment_action_link.md](../../rules/feedback_comment_action_link.md).
```

<a id="slim-29600-review-repondre-reserve"></a>
### Répondre à une réserve — la forme sûre (#17071) — L24-L26

Gardées : les formes sûres et les formes pièges, et la conséquence (la PR reste bloquée à fond réparé). Descendu : le renvoi à la table de vérité mesurée.

Lignes L24-L26 du skill d'origine, verbatim :

```text
### Répondre à une réserve — la forme sûre (HARD, #17071)

Une réponse d'auteur qui **cite** le token de verdict ou un marqueur de prose reconnu par `CONCERN_MARKERS` (p. ex. `avant merge`) peut elle-même devenir une réserve B.0 : la PR reste bloquée **à fond réparé**. Pour le marqueur de prose, encager **ce marqueur lui-même** avec des backticks ou `« »` (formes mesurées) le neutralise ; un bloc de citation `>` ne le protège pas. Pour le token de verdict, la forme sûre reste de l'encager (backticks, `« »`, apostrophes, bloc de code) ou de le nommer en position de **mention** (`suite à ta réserve`, `verdict X` sans deux-points) — jamais le gras (forme d'**émission**), jamais le token nu, et encager un mot **voisin** ne protège rien. Table de vérité mesurée, mécanique trois couches et instances fondatrices : [pr-review-context.md](../../../docs/reference/pr-review-context.md) § #17071.
```

<a id="slim-29600-review-checks"></a>
### Lecture de l'état des checks — à la source, dans les DEUX sens (#16765) — L28-L30

Gardés : la prescription (jamais le premier rouge ni le premier vert, source `check-runs`, pli dernier `started_at` par nom, helper `check_run_state.py`, `residual_reds`, `mergeStateStatus`). Descendus : la mécanique de `statusCheckRollup` (liste plate non triée, jambes supersedées) et le renvoi §L25.

Lignes L28-L30 du skill d'origine, verbatim :

```text
## Lecture de l'état des checks — à la source, dans les DEUX sens (HARD, #16765)

`statusCheckRollup` est une **liste plate non triée** qui contient toutes les jambes du head, **y compris celles supersedées** par une tentative plus récente (rouges périmés compris). **Ne jamais refuser un merge sur le premier rouge de la liste**, ni acquitter sur son premier vert : re-lire à la source `commits/<headRefOid>/check-runs` et plier **dernier `started_at` par nom** — `python scripts/check_run_state.py --pr <N>` fait la lecture (fold canonique `pr_gate.py::dedupe_latest`, contrat dossier `checks: latest-wins-green`). Un `latest` vert n'est **pas** une preuve de mergeabilité : le helper rend ces `residual_reds`, le verdict de merge reste `mergeStateStatus` (récits : [pr-review-context.md](../../../docs/reference/pr-review-context.md) §L25).
```

<a id="slim-29600-review-criteres"></a>
### Critères CHANGES_REQUESTED obligatoires — la porte (HARD) — L32-L34

Gardée telle quelle ; la porte est remontée en tête du skill, avant les mécanismes d'émission, pour que la couche décision reste dans les premiers caractères.

Lignes L32-L34 du skill d'origine, verbatim :

```text
## Critères CHANGES_REQUESTED obligatoires (HARD)

Un reviewer **DOIT** poster `state: CHANGES_REQUESTED` (pas COMMENTED, pas APPROVED) si **un seul** point est violé. APPROVED malgré violation = **complicité de complaisance**.
```

<a id="slim-29600-review-a"></a>
### A. Composites trop larges (split obligatoire) — L36-L45

Gardées telles quelles : la table des seuils et l'exemption de fournée homogène. Le skill garde la table avec ses chiffres ; dans le bloc ci-dessous, les deux seuils chiffrés (L38-L39) sont écrits en lettres — la garde `prose-counts` refuse un compteur d'artefacts ajouté en prose (#9377).

Lignes L36-L45 du skill d'origine, verbatim hors l'écriture en lettres des deux seuils :

```text
### A. Composites trop larges (split obligatoire)

| Métrique | Seuil « split required » |
|---|---|
| `additions + deletions` | > trois mille lignes hors notebooks |
| `changedFiles` | > quinze fichiers (hors `_output.ipynb` et données) |
| Features distinctes dans `## Summary` | > 4 |
| Domaines différents (ML + Lean + GenAI mêlés) | > 1 domaine |

**Fournée homogène : exemptée des seuils (décision user 2026-11-03, Q162 a).** Une PR qui applique **une seule classe de correction**, produite par un fixer déterministe et vérifiée par l'organe de cette classe, a pour plafond **une série entière**. Le body nomme le fixer, l'organe et la sortie de l'organe avant et après. Si la PR ajoute une deuxième classe ou une retouche à la main, l'exemption tombe et les seuils s'appliquent.
```

<a id="slim-29600-review-a-bis"></a>
### A bis. PR de campagne : une livraison substantielle — L47-L49

Gardée telle quelle ; descendu le seul lien de renvoi (la phrase cite toujours « §L120 du contexte »).

Lignes L47-L49 du skill d'origine, verbatim :

```text
### A bis. PR de campagne : une livraison substantielle, pas carnet par carnet (mandat du mainteneur du 30/11)

Un geste de campagne (même geste, même issue) se livre en **fournée d'une sous-série ou d'une classe entière**, jamais carnet par carnet ; le carnet touché est traité **en entier, une fois**. Le critère est la **substance du geste** rapportée à l'objectif de l'issue, pas un seuil de lignes. Restent légitimes le correctif bloquant (dont un correctif réel de deux lignes), le bump de sous-module et la PR dont l'issue est elle-même le sujet. La garde advisory `campaign-thin` (≥ 3 PRs ouvertes de faible volume, même lane et issue) nomme le motif répété ; elle ne bloque ni une PR isolée ni un petit correctif réel. Règle complète, exceptions et recette de suivi : [pr-review-context.md](../../../docs/reference/pr-review-context.md) §L120.
```

<a id="slim-29600-review-b"></a>
### B. Lean : preuve de progrès vérifiable — L51-L64

Gardés : l'obligation de body (4 points), les trois classes d'axiomes, l'avertissement du 2026-07-28, les deux cas B.3, la définition du câblage et le triage. Descendus : les renvois §B.1, §L64 bis, §L64.

Lignes L51-L64 du skill d'origine, verbatim :

```text
### B. Lean : preuve de progrès vérifiable

Toute PR touchant `*.lean` ou `agent_tests/prover/` **DOIT** inclure dans le body :

1. Compte de `sorry` **réel** avant/après — `python scripts/lean/count_code_sorry.py --json`, champ `distinct_code_sorry`. **Pas `grep -c sorry`** — il compte la prose, pas les preuves ([pr-review-context.md](../../../docs/reference/pr-review-context.md) §B.1).
2. Lien vers `Lake build SUCCESS` (CI ou commit local prouvable)
3. Lien vers `Proof integrity SUCCESS` (job CI `proof-integrity` → `LeanVerifier.check_axioms(module, fail_on_sorry=True)`)
4. Si refactor du prover Python : justifier pourquoi il est nécessaire au claim Lean (sinon split)

**Trois classes d'axiomes sont `forbidden`**, pas seulement le `sorry` : `native_decide.*`, `sorryAx`, `Classical.choice` (souvent légitime — se whiteliste **par nom explicite**, jamais par wildcard). Mécanique de chaque classe : [pr-review-context.md](../../../docs/reference/pr-review-context.md) §L64 bis.

**Un `proof-integrity SUCCESS` antérieur au 2026-07-28 ne prouve PAS l'absence de `native_decide`** ([pr-review-context.md](../../../docs/reference/pr-review-context.md)).

**B.3 se lit « non applicable » — et s'ÉCRIT tel quel dans le body** dans deux cas, jamais sauté en silence (job non câblé #8677 / `target-modules` hors cible #8782 — [pr-review-context.md](../../../docs/reference/pr-review-context.md) §L64). Câblage = **exactement** les workflows appelant `lean-axiom.yml` (`grep -ln 'lean-axiom' .github/workflows/*.yml`, moins le fichier lui-même). Triage : [lean-axiom-coverage.md](../../../docs/reference/lean-axiom-coverage.md).
```

<a id="slim-29600-review-c"></a>
### C. ML : multi-seed obligatoire — L66-L72

Gardés : les sept exigences et le refus single-seed avec son exception `[POC]`. Descendus : les renvois.

Lignes L66-L72 du skill d'origine, verbatim :

```text
### C. ML : multi-seed obligatoire

Toute PR claim « BEATS » / « improvement » sur métriques ML/trading **DOIT** inclure : (1) walk-forward 5-fold ; (2) **≥4 seeds** parmi 0/1/7/42/99 ; (3) **la conjonction** edge ≥ 2σ cross-seed **ET** Diebold-Mariano `dm_p_median < 0.05` — les deux, pas σ seul ([pr-review-context.md](../../../docs/reference/pr-review-context.md)) — le DM portant sur une **perte de précision** (`loss_fn="mse"` ou `"mae"`) ; `loss_fn="linear"` est un **contrôle de biais**, jamais la jambe de la conjonction ; (4) comparaison à majority baseline + coûts de transaction (5bps SPY, 10bps crypto) ; (5) **pas de FAANG/Mag7** en training ; (6) verdict honnête « BEATS » / « NO BEATS » / « INCONCLUSIVE » — jamais « promising » ; (7) **rapport de biais par modèle** dans le body (`mean(e)` signé ou biais OOS, modèle ET baseline) — un edge porté par le biais (pas par la précision) se déclare comme tel.

Contre-exemples qui fondent (3) : [pr-review-context.md §C](../../../docs/reference/pr-review-context.md).

Single-seed ou single-fold = **CHANGES_REQUESTED** sauf flag explicite `[POC]` dans le titre.
```

<a id="slim-29600-review-d"></a>
### D. Notebooks : preuve d'exécution réelle — L74-L92

Gardés : les huit points, le refus du diagnostic de dérive, l'advisory `.NET`, les noms d'organes des ratchets (D.6, D.7, D.8) et la définition des exemptions de D.8. Descendus : les renvois §L80, §L81, §L84, §D.5, §D.6, §D.7, §D.8, #5214 ; l'enregistrement dans `fast_lane_registry.py` et ses issues ; l'explication de `SIGNATURE` (bannière et contournement `if api_ok:`) ; les bannières `program is not installed` ; l'indépendance des points 7 et 8 ; « `.NET Interactive` s'exécute localement ».

Lignes L74-L92 du skill d'origine, verbatim :

```text
### D. Notebooks : preuve d'exécution réelle

1. Sortie de `papermill` ou kernel exec (coller les premières lignes)
2. Vérification 0 erreur volontaire (`grep -nE "raise NotImplementedError|assert False|1/0"`)
3. Cellules code = `execution_count: <int>` ET `outputs: [...]` cohérents (C.2)
4. Le diff ne supprime pas de cellule `# Solution` / `# Exemple résolu` sans issue référencée
4bis. **Enrichissement markdown-only : vérifier de l'œil la POSITION de chaque `### Lecture du résultat` / `### Interprétation`** — elle doit suivre la cellule de code dont l'output porte la valeur citée, jamais un id voisin. Le regard humain est l'organe ([pr-review-context.md](../../../docs/reference/pr-review-context.md)). [cell-interpretation-ordering.md](../../rules/cell-interpretation-ordering.md) (path-gated notebooks).
4ter. **Prose ajoutée : du contenu, pas un récit de correction** (Epic #20250). Lire ce que la PR **ajoute** en markdown : une section qui raconte la correction (corrigendum, cycle, lane, DM, réserve, horodatage, « cellule N corrigée ») au lieu d'enseigner = `CHANGES_REQUESTED`, la substance part dans le body ou l'issue. Le critère est la **part** du carnet, pas la présence d'un mot (une mention de provenance passe). Instrument : `python scripts/notebook_tools/check_activity_leak.py --diff origin/main...HEAD` (cas fondateur : [pr-review-context.md](../../../docs/reference/pr-review-context.md)).
5. **PR « alignement doc-honesty » (#8052/#3801) : diagnostic C.4 obligatoire** — le body **DOIT** porter la section `## Diagnostic dérive` ([notebook-conventions.md](../../rules/notebook-conventions.md)) : POURQUOI l'output a dérivé (**a** env/kernel · **b** claim antérieure fabriquée · **c** moteur upstream · **d** régression dépendance · **e** stochasticité non-seedée) + verdict `CAUSE_FIXED` / `CAUSE_INTRINSIC` (condition d'entrée de `CAUSE_INTRINSIC` : *l'outil existe-t-il ?*, vérifiée à la source).

**Refus si :** le body **ne contient pas** `## Diagnostic dérive` (citer #8364 en label ne suffit pas) · verdict `CAUSE_DOCUMENTED_ONLY` sur une cause **réparable par la flotte** (environnement, dépendance, clé, machine : un verdict RECOVERABLE-* de [sota-not-workaround.md](../../rules/sota-not-workaround.md)), même avec une issue fille ([pr-review-context.md](../../../docs/reference/pr-review-context.md) §L84) · la valeur ré-alignée est un **nombre de perf/timing/accuracy/coût** ET le notebook est **re-exécutable localement** (règle F) : elle doit venir d'une **re-exécution fraîche**, jamais d'un byte-surgical markdown-align (#8479 : [pr-review-context.md](../../../docs/reference/pr-review-context.md) §D.5). Si une re-exec est **déjà due** : **folder** l'alignement dedans.

6. **PRs notebook : vérifier le verdict du check-run `Output-failure ratchet (base vs PR)`** (organe `scripts/notebook_tools/check_output_failure_text.py`, **bloquant** dans `scripts/ci/fast_lane_registry.py`) — il DOIT être `success`. `TOOL_FAILURE` (bannières « `program is not installed` ») ou `MACHINE_PATH` qui **augmente** sur la PR = **régression → `CHANGES_REQUESTED`**, même si les points 1-3 passent (récurrences : [pr-review-context.md](../../../docs/reference/pr-review-context.md) §D.6).

7. **PRs notebook : lire le check-run `Output-collapse ratchet (base vs PR)`** (organe `scripts/notebook_tools/check_output_collapse.py`, **bloquant** dans `scripts/ci/fast_lane_registry.py` depuis T2 de #21424, #15327). Le verdict est dans le statut du check. Un finding `SIGNATURE` (sortie base substantielle remplacée par « `Execution sautee (API non configuree)` » et consœurs — la dégradation gracieuse `if api_ok:` est le contournement de C.2 par la porte de secours) = **re-exécution sans les clés → `CHANGES_REQUESTED`** ([pr-review-context.md](../../../docs/reference/pr-review-context.md) §D.7). Un finding `MAGNITUDE` (perte d'un ordre de grandeur par cellule, hors exemptions automatiques) exige une **justification dans le body** (allègement déclaré) — sans elle : `CHANGES_REQUESTED`.

8. **PRs notebook : lire le check-run ADVISORY `Source-collapse ratchet (base vs PR, advisory)`** (organe `scripts/notebook_tools/check_source_collapse.py`, enregistré `blocking=False` dans `scripts/ci/fast_lane_registry.py`, #15901) — indépendant du point 7, qui mesure la perte de **sortie** quand celui-ci mesure la perte de **source**. Un finding `MAGNITUDE` exige une **justification dans le body** (allègement déclaré) — sans elle : `CHANGES_REQUESTED`. Les exemptions automatiques (contenu déplacé vers une AUTRE cellule du **même** notebook, purge de texte de diagnostic type `CS####`/`warning`) blanchissent le signal : leur silence n'est **pas** un acquittement, et un `exempt-moved` qui ne déplace que quelques lignes doit être recontrôlé à l'œil. Depuis #16110, le même check porte aussi le mécanisme `STRUCTURE` (`emptied`, `orphan-output`) → **restaurer la source ou retirer la sortie**, sinon `CHANGES_REQUESTED` ([pr-review-context.md](../../../docs/reference/pr-review-context.md) §D.8).

**Advisory `.NET execution_count` ≠ outputs vides autorisés (#5214).** L'advisory autorise à sauter la ré-exécution **CI** seulement : `.NET Interactive` s'exécute **localement** sur chaque worker → une cellule .NET committée **DOIT** porter `execution_count != null` (`validate_pr_notebooks.py` FAIL sur `.NET` + `null` ; toléré seulement si exécution locale impossible : QC Cloud, Lean). Verdict attendu dans le body : `EXEC_PROVED` vs `STRUCTURAL_ONLY` (refus) — [pr-review-context.md](../../../docs/reference/pr-review-context.md) § #5214.
```

<a id="slim-29600-review-e"></a>
### E. Documentation / Admin : groupement obligatoire, feuille README — L94-L98

Gardés : le groupement des PR docs, le refus des totaux de README, l'organe `check_prose_quantitative_claims.py` et son check-run `prose-counts`, le corps de présentation d'un notebook ajouté, la cohérence du README entier. Descendus : les renvois (§L98 et fin de paragraphe).

Lignes L94-L98 du skill d'origine, verbatim :

```text
### E. Documentation / Admin : groupement obligatoire

PRs uniquement docs/README/CLAUDE.md/rules : un diff **fin** suit le §A bis. Le refus reste aussi la sortie pour de multiples READMEs sans cohérence entre séries.

**Feuille README — les totaux ne se mettent pas à jour à la main (arbitrage user 2026-09-24, #17029 revertée).** Ces statistiques relèvent de la **régénération du catalogue** (`CATALOG-STATUS` ; périmètre et mandats : [pr-review-context.md](../../../docs/reference/pr-review-context.md) §L98). Une PR de README dont la substance est une mise à jour de totaux = `CHANGES_REQUESTED`. L'organe qui les repère est `python scripts/notebook_tools/check_prose_quantitative_claims.py --diff origin/main...HEAD` : son check-run `prose-counts` est **bloquant sur les lignes ajoutées** — un compte faux en ligne ajoutée rougit la PR ; une ligne de compte fausse se **supprime** au profit du renvoi au catalogue, elle ne se remet pas à jour. Après l'ajout d'un notebook, la PR de README livre le **corps qui le présente** : sa section (ce qu'il démontre, ses outils, sa place dans le fil de la série), ses lignes dans les tables de navigation, les acquis et les parcours — contenu fidèle au notebook, lu avant d'écrire. Une PR qui corrige un passage d'un README ne laisse pas d'incohérence ailleurs dans le fichier (listes, arbres, liens) ; corriger l'intro en laissant une liste obsolète plus bas = `CHANGES_REQUESTED` ([pr-review-context.md](../../../docs/reference/pr-review-context.md)).
```

<a id="slim-29600-review-f"></a>
### F. Audit reassessment / « false positive » — L100-L102

Gardée telle quelle (le renvoi `audit-reassessment.md` reste).

Lignes L100-L102 du skill d'origine, verbatim :

```text
### F. Audit reassessment / « false positive »

DOIT documenter : (1) critère exact violé par l'audit initial (pattern cité) ; (2) méthodologie de vérification (pas « j'ai regardé visuellement ») ; (3) ≥3 cellules-types vérifiées avec preuve. Cf [audit-reassessment.md](../../rules/audit-reassessment.md).
```

<a id="slim-29600-review-g"></a>
### G. QC : backtest obligatoire — L104-L106

Gardée telle quelle.

Lignes L104-L106 du skill d'origine, verbatim :

```text
### G. QC : backtest obligatoire

Toute PR touchant `MyIA.AI.Notebooks/QuantConnect/projects/` DOIT inclure : (1) backtest run (`create_compile` + `create_backtest` via MCP) ; (2) Sharpe/CAGR/MaxDD dans le body ; (3) période OOS distincte du training.
```

<a id="slim-29600-review-h"></a>
### H. Vrai outil SOTA + problème non-trivial — L108-L116

Gardés : les trois refus, les cinq verdicts, la vérification firsthand d'un verdict `INTRINSIC`, les exceptions du point 3. Descendu : le renvoi §L112.

Lignes L108-L116 du skill d'origine, verbatim :

```text
### H. Vrai outil SOTA + problème non-trivial

Refus (`CHANGES_REQUESTED`) si :

1. **Workaround dégradé sans verdict SOTA écrit** — sortie de substitution **alors que l'outil réel est installable/invocable/rebranchable**, sans un des 5 verdicts (SOTA-OK / RECOVERABLE-LOCAL / RECOVERABLE-MACHINE / RECOVERABLE-USER-HAND / INTRINSIC) écrit dans le body. **Un verdict `INTRINSIC` ne s'approuve qu'après vérification firsthand de sa prémisse à la source** (l'outil existe-t-il, est-il public, installable ?) — exemples de sorties de substitution et instance fondatrice : [pr-review-context.md](../../../docs/reference/pr-review-context.md) §L112.
2. **Problème dégénéré** — moteur démontré sur un cas trivial où le SOTA équivaut à une baseline (BFS vs A* sur coût uniforme) → exiger complexification ou problème additionnel.
3. **Sortie de cellule hand-éditée** au lieu de corriger la cause + re-exécuter (Stop & Repair, [secrets-hygiene.md](../../rules/secrets-hygiene.md) règle 6) — hors quantbook QC, `metadata.papermill`, et `probeAddresses` strip post-re-exec .NET.

Détail des 5 verdicts : [sota-not-workaround.md](../../rules/sota-not-workaround.md).
```

<a id="slim-29600-review-i"></a>
### I. Organe neuf : avec son plan de fournées — L118-L120

Gardée telle quelle.

Lignes L118-L120 du skill d'origine, verbatim :

```text
### I. Organe neuf : avec son plan de fournées (décision user 2026-11-03, Q162 d)

Un nouvel organe (détecteur, census, garde) ne se merge qu'avec son **plan de remédiation** écrit dans le body : la lane qui corrige, le nombre de PRs de fournée prévues, l'issue qui les porte. Il doit aussi mesurer une classe de défaut **substantielle**. Un census qui ouvrirait des issues sans lane pour les traiter = `CHANGES_REQUESTED`.
```

<a id="slim-29600-review-voir-aussi"></a>
### Voir aussi — L122-L126

Gardés : les trois renvois ; les deux règles de review pointent vers les fichiers frères du skill, la ligne du contexte porte le texte intégral des sections.

Lignes L122-L126 du skill d'origine, verbatim :

```text
## Voir aussi

- [docs/reference/pr-review-context.md](../../../docs/reference/pr-review-context.md) — contexte, incidents, workflow ai-01, anti-patterns
- [student-pr-reviews.md](../../rules/student-pr-reviews.md) — exception PRs étudiantes
- [sota-not-workaround.md](../../rules/sota-not-workaround.md) · [notebook-conventions.md](../../rules/notebook-conventions.md) · [anti-regression.md](../../rules/anti-regression.md)
```

## Voir aussi

- [harness-rules-detail.md](harness-rules-detail.md) — détail des règles `public-contribution-triage`, `harness-hygiene` et `organ-first-implementation` (amincissement #29600), dont le triage bienveillant des contributions publiques
