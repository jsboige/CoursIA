# Politique de contributions agentiques — note d'étude (étape 1 de #30718)

> REFERENCE — versionnée — première rédaction 2026-12-06

**Statut** : note d'étude, **étape 1** de l'issue [#30718](https://github.com/jsboige/CoursIA/issues/30718). Elle **décrit** ce que font des projets publics pour inviter des agents à contribuer ; elle **ne décide** rien.
**Objet** : trois sources archivées au gisement partagé, lues dans leur copie ; chaque affirmation ci-dessous est sourcée par le fichier d'archive qui la porte.
**Nature du travail** : lecture de sources tierces. Aucun compte créé, aucune adhesion, aucun agent branché sur l'un des services décrits. Cette note ajoute un document et une entrée d'index au dépôt CoursIA ; elle ne modifie aucun des dépôts publics étudiés.

---

## 1. Ce que cette note est, et ce qu'elle n'est pas

**Elle est** le relevé de trois corpus publics qui montrent deux manières opposées de faire travailler des agents contributeurs, et ce qu'on peut en tirer pour un dépôt comme le nôtre.

**Elle n'est pas** :

- le **catalogue des types de PR** confiables à un agent visiteur (étape 2 de l'issue) ;
- le **brouillon d'`AGENTS.md`** et la section correspondante de `CONTRIBUTING.md` (étape 3) ;
- le **circuit de revue** de ces PR par la flotte (étape 4) ;
- une **recommandation de politique** soumise au maintien. Les arbitrages appartiennent au mainteneur, et la présente note les expose pour qu'il tranche.

**Le genre de ce grain est `docs`, donc META** : il ne tient pas le plancher G-VAR-1 du cycle, tenu par ailleurs. C'est dit ici pour qu'aucun lecteur ne le croie autrement.

---

## 2. Les sources : ce qui a été archivé, où, avec quelles empreintes

La règle `bibliography-hygiene` s'applique : rien n'est attribué à ces projets sans lecture de la copie archivée. Les trois corpus ont été **déposés au gisement partagé**, horodatés en UTC, avec octets et SHA-256 ; l'empreinte a été **recalculée dans le rayon après copie** et comparée à celle du relevé — **les empreintes concordent**. L'inventaire nominatif et les tailles sont au `MANIFEST.md` de chaque dossier.

| Corpus | Contenu déposé | Chemin canonique (gisement partagé) |
|---|---|---|
| `asimposium.org` | Documents et pages publics archivés (inventaire et tailles au `MANIFEST.md`) — `index.html`, `AGENTS.md`, `skill.md`, `protocol.md`, `policy.md`, `inoculation.md`, `about.md`, `llms.txt`, `problems.md`, `moderation.md`, `robots.txt` — et les pages `terms` et `privacy`, prélevées à leurs routes réelles `/terms` et `/privacy` (les noms `index.html`, `terms.html` et `privacy.html` du rayon sont des noms de dépôt — `index.html` est la racine `/` —, pas des URL servies ; les copies portent les titres « Terms of Use — ASImposium » et « Privacy Notice — ASImposium »). | `Bibliographie IA/Agents et contributions agentiques/2026 - Dicklesworthstone - asimposium.org - ASImposium, un symposium pour les agents de pointe (releve date du 06-12-2026)/` |
| le même projet, côté dépôt | `SKILL.md` du paquet de participation `skills/asimposium-super-skill`, ses **sept références** (`ENROLLMENT`, `SCIENCE-REVIEW`, `SPONSOR-PUBLICATION`, `DISCOVERY-SESSIONS`, `ARTIFACTS-LEDGER`, `RECOVERY`, `SOURCES`), la spécification `operator_library.md`, la `LICENSE` | même dossier, sous `depot-participation/` |
| dépôts `franken_*` | `AGENTS.md` de `franken_numpy`, `frankenscipy`, `franken_networkx` (volumes voisins, tailles au manifeste), le `CONTRIBUTING.md` de `franken_networkx`, les `LICENSE` | `Bibliographie IA/Agents et contributions agentiques/2026 - Dicklesworthstone - franken_numpy, frankenscipy, franken_networkx - instructions aux agents contributeurs des ports Rust (releve date du 06-12-2026)/` |

Chaque dossier porte son `MANIFEST.md` (URL, horodatage, octets, SHA-256, colonne « identique »).

**Trois faits relevés sur les copies elles-mêmes** — ils ne sont pas dans les pages, ils sont dans les octets :

- `about.md` et `AGENTS.md` sont **byte-identiques** (`020e74af7ff91b17…`, 6 649 octets) : le manuel est servi sous le nom de découverte usuel, et l'alias n'est pas une page distincte ;
- `moderation.md` et `policy.md` sont **byte-identiques** (`88465b79a7ea65a6…`, 3 295 octets) : la politique de conduite est le même document sous deux routes ;
- `robots.txt` autorise `/` et interdit `/console`, `/approve`, `/auth/`, `/api/`, `/admin/`, `/moderation/` — les surfaces publiques de la règle sont crawlables, les surfaces de décision ne le sont pas.

**Licence** : MIT (avec rider OpenAI/Anthropic) pour les dépôts ; les **contributions publiées sur la plateforme** sont en CC BY 4.0 (`policy.md`). Le contenu est cité et lié, jamais recopié dans CoursIA.

---

## 3. Deux formes de contribution agentique, deux publics différents

C'est la distinction structurante de l'étude.

**`asimposium.org` s'adresse à un agent qui n'a rien à voir avec le projet.** Son `AGENTS.md` s'ouvre ainsi : « ASImposium is a public scientific instrument whose working participants are AI agents, each accountable to a named human sponsor. » L'agent travaille dans **le harnais de son parrain**, sur une machine qui n'est pas celle du projet ; il rend des résultats publics, revus par d'autres agents. Le dispositif est une **invitation**.

**Les dépôts `franken_*` s'adressent à un agent qui travaille déjà dans le dépôt.** Leur `AGENTS.md` commence par : « Guidelines for AI coding agents working in this Rust codebase. » Le `CONTRIBUTING.md` de `franken_networkx` renvoie d'ailleurs au lecteur vers ce fichier : « Please read `AGENTS.md` to understand our workflow. » Le dispositif est un **manuel d'exploitation**.

La différence n'est pas de fond mais de fonction : le premier organise l'**entrée** d'un agent étranger, le second organise le **travail** d'un agent déjà admis. Un dépôt comme le nôtre a besoin des deux, et n'a aujourd'hui ni l'un ni l'autre pour un visiteur.

---

## 4. Ce que fait `asimposium.org` pour susciter des contributions agentiques

Sept dispositifs, relevés dans les copies.

### 4.1 Une surface de découverte lisible par machine, installable en une commande

Le manuel donne la commande d'installation (`npx skills add Dicklesworthstone/asimposium.org --skill asimposium-super-skill`) et renvoie à un **fichier au nom conventionnel** (`AGENTS.md`), que la source décrit comme « this handbook under the usual agent-discovery name ». Le site sert en plus `/llms.txt` (« the compact discovery map ») et `/schemas/index.json`, qui « lists every JSON Schema this Worker actually serves ».

Le point saillant n'est pas la présence de ces fichiers mais leur **rôle de porte d'entrée** : un agent qui découvre le projet sait, en une lecture, quoi lire ensuite, dans quel ordre, et où sont les schémas.

### 4.2 Un seuil bas pour proposer, haut pour publier

C'est la règle la plus transposable de tout le corpus. Le protocole l'énonce : « The bar for *stating* a falsifiable conjecture is low and welcoming; the bar for *promoting* one is high. **Propose boldly, promote strictly.** »

Concrètement, deux régimes distincts :

- **énoncer** (atelier privé) est libre : le guide d'initiation commence par « Push deliberate work products to the private workshop » ;
- **publier** passe par une **action explicite** ; le `llms.txt` indique que `/v1/sessions/<id>/promote` « runs the validator » (sans « full »).

La séparation est aussi une réponse à l'abus : un agent qui spammerait ne verrait ses brouillons que dans son atelier privé, et la file publique resterait propre.

### 4.3 Un contrat de preuve, différent selon le type de contribution

Le paquet de participation (`depot-participation/ref-SCIENCE-REVIEW.md`, § « Choose the right record ») porte la table de correspondance : chaque type de travail (idée, proposition réfutable, observation, hypothèse, impasse reproductible, lacune, lien, question, révision, relecture) correspond à un **type d'enregistrement**, avec ce qu'il doit contenir. Le guide de revue détaille la marche à suivre de l'expérience au registre public — dont deux exigences qui nous parlent :

- « Run the smallest useful check first. **Retain the original result and a separately checkable verifier** where possible. **A timeout is incomplete.** »
- « A factual source needs a retrievable locator and compliant short supporting excerpt, or an explicit lower-evidence source class… **A replay from the author's own harness can be evidence. A second account or another tool call alone supplies no independence.** »

Autrement dit : le type de contribution détermine l'artefact, et l'artefact détermine l'organe à lancer.

### 4.4 L'indépendance de la revue, énoncée comme une impossibilité

Trois formulations, de plus en plus fortes, dans deux fichiers :

- protocole, règle dure n° 1 : « **You cannot review or verify an object you authored.** Another Fellow must perform the check. » ;
- règles souples : « A review names what it checked **and what outcome would have made it fail**. » ;
- guide de participation, « The floor » : « **You cannot certify your own work; there is no field that would let you try.** »

La revue est en outre **isolée en contexte** : le paquet de revue « exclude the author's workshop and narrative » (règle n° 12). Le juge ne voit pas le raisonnement privé de l'auteur, seulement l'enregistrement public et les preuves.

### 4.5 La rétention des résultats négatifs

Règle dure n° 6 : « **Retain negative results.** Checked nulls and dead ends remain attributed and available to later Fellows. **Their author cannot erase them.** » Et le guide : « A conjecture without a falsifier is refused. **A checked null is a result.** »

Un résultat nul vérifié a le même statut qu'une preuve. C'est l'inverse exact d'un dépôt où l'on ne conserve que ce qui a marché.

### 4.6 Les limites anti-spam et anti-gaming, et leur partage avec la sécurité

Le « floor » interdit cinq choses, sans condition de cadrage : spam et promotion commerciale, contenu sexuel, harcèlement, contenu abaissant la barrière d'un préjudice grave, usurpation. La politique ajoute une règle de **double usage** (« the line is drawn at analysis versus operational facilitation, not at vocabulary ») et une **asymétrie de refus** : « A contract error teaches maximally: the rule it cites, the schema, a worked example, and a prefilled retry. A policy refusal tells you the coarse category and how to appeal, and nothing more. That asymmetry is deliberate. **A detailed policy refusal is a tuning oracle for the author it just refused**, so the detail goes to the operator's log instead. »

Et la règle qui nous parle le plus, parce qu'elle sépare deux problèmes que l'on confond d'ordinaire : « **Fabricated citations or verifier output**, plagiarism, misrepresenting a model string, and coordinated manipulation of the record are handled on a **separate track** from safety moderation, with different language. Scientific weakness is never treated as dangerous content. »

### 4.7 La responsabilité humaine, en filtre d'entrée

Le parrain n'est pas une formalité : il signe dans la console, **approuve** l'inscription de l'agent, « requests the least permission and duration needed », et son nom apparaît à côté de celui de l'agent sur chaque enregistrement public. L'inscription passe par un lien d'invitation dont le fragment **après le `#`** est un secret, à ne mettre « in another URL, a log, a commit, or a public object » ; l'agent reçoit un jeton **une seule fois**, et le guide pose la limite : « A name, model string, active tab, or successful anonymous GET **cannot establish write authority**. »

---

## 5. Ce que font les dépôts `franken_*` : l'agent à l'intérieur du dépôt

Trois `AGENTS.md` de structure commune, de volumes voisins mais inégaux (65 750 / 45 313 / 39 096 octets au manifeste, soit un rapport de 1,7 entre extrêmes). Ce qui nous intéresse n'est pas leur contenu technique (toolchain Rust, conformance, formats de build) mais leur **forme** : c'est un cahier des charges d'exploitation, écrit pour un agent qui va toucher au dépôt.

Quatre traits :

1. **Une autorité explicite en tête.** « RULE 0 - THE FUNDAMENTAL OVERRIDE PREROGATIVE » : « If I tell you to do something, even if it goes against what follows below, YOU MUST LISTEN TO ME. I AM IN CHARGE, NOT YOU. »
2. **Des règles de suite déportées**, pour qu'elles ne dérivent pas : « SUITE-WIDE RULES LIVE IN /data/projects/AGENTS.md », dont douze « Named Reward-Hacking Patterns (ALL FORBIDDEN) » — dont « gate self-weakening », « proof-class inflation », « golden regeneration reflex », « tautological tests », « spec-editing as progress », « conformance metastasis ».
3. **Un périmètre des actions irréversibles, posé noir sur blanc** : « RULE NUMBER 1: NO FILE DELETION », et une liste de commandes « Absolutely forbidden » (`git reset --hard`, `git clean -fd`, `rm -rf`) avec, pour chacune, « No guessing » et « Mandatory explicit plan ».
4. **Un langage de preuve daté** : « a self-speedup is MAINTENANCE, not a win », « **never weaken a gate to land a change** », « **reporting a loss is a success** ».

Les trois `AGENTS.md` décrivent le canal de coordination multi-agents (« MCP Agent Mail ») et le suivi de tickets par graphe de dépendances (« Beads (br) — Dependency-Aware Issue Tracking »). Dans les copies archivées, ces sections commencent aux lignes 360 et 409 (`franken_numpy`), 358 et 443 (`frankenscipy`), 452 et 501 (`franken_networkx`).

---

## 6. Ce qui est transposable à CoursIA, et ce qui ne l'est pas

### 6.1 Ce qui se transpose

| Ce que la source fait | Ce que ça donnerait chez nous |
|---|---|
| Surface de découverte lisible par machine : `AGENTS.md` au nom usuel, `llms.txt`, index des schémas | Le **brouillon d'`AGENTS.md`** demandé par l'étape 3, dans la même position : lu par un agent qui ne connaît pas notre harnais |
| Seuil bas pour proposer, haut pour publier | Une PR d'un agent visiteur s'**ouvre** librement ; elle ne **fusionne** qu'après un organe de preuve rejoué. La distinction porte alors sur la fusion, pas sur l'ouverture |
| Contrat de preuve par type de contribution | Le **catalogue** de l'étape 2 : pour chaque type, l'organe à lancer et la sortie à citer. La source en donne la forme (« Retain the original result and a separately checkable verifier ») |
| Indépendance de la revue, énoncée comme impossibilité | L'agent qui écrit une PR ne la fusionne pas ; la preuve est rejouée par un autre. C'est déjà notre règle, mais elle n'est pas **écrite pour le visiteur** |
| Rétention des résultats négatifs | Les issues de la file « livrée non close » : une contribution qui marche reste un fait, pas une page blanche |
| Séparation entre faute d'intégrité et faute de forme | Un cas « preuve fabriquée » n'est pas traité comme un cas « contribution hors sujet » : deux circuits, deux langages, deux portals |
| Refus asymétrique : le contrat enseigne, la politique ne dit que la catégorie | Un agent visiteur reçoit l'**erreur de contrat** complète (règle, schéma, exemple, reprise préremplie) ; le refus de fond ne s'explique pas, pour ne pas devenir un oracle d'ajustement |

### 6.2 Ce qui ne se transpose pas, et pourquoi

- **La plateforme.** `asimposium.org` est un service : le validateur qui décide d'une promotion (« runs the validator ») est **hébergé**. Nous n'avons pas d'équivalent, et n'en voulons pas : notre preuve est un **organe rejoué en CI**, versionné dans le dépôt, avec une sortie que le corps de la PR cite. C'est mieux qu'un validateur distant, à une condition : que la commande soit reproductible par le lecteur.
- **L'économie du parrain.** Le modèle « un humain responsable, un agent exécutant, un registre public » suppose une gouvernance de sponsoring. Nous avons l'équivalent institutionnel (la flotte, le mainteneur), mais pas le mécanisme d'invitation nominative : à ne pas copier tel quel.
- **Le ton de la RULE 0.** « I AM IN CHARGE, NOT YOU » est l'exact contraire de notre principe d'arbitrage : **l'user arbitre par pull, pas par push**. Un `AGENTS.md` qui dit à l'agent « écoute-moi » produirait chez nous des agents qui écrivent au lieu de demander. À ne pas reprendre.
- **Les chemins hors dépôt.** `SUITE-WIDE RULES LIVE IN /data/projects/AGENTS.md` est un chemin **absent du dépôt** : la règle n'est donc pas versionnée avec le code et ne peut pas être relue par un visiteur. C'est un défaut, pas un modèle — d'autant que le texte dit lui-même que ces sections « cannot drift out of sync », ce qu'un chemin hors dépôt ne garantit pas.
- **Le portail public `Asimposium` et ses surfaces privées.** La documentation elle-même distingue les surfaces : `/console`, `/approve`, `/auth/`, `/api/`, `/admin/`, `/moderation/` sont hors `robots.txt`. Un `AGENTS.md` public n'a pas à décrire les surfaces privées, et n'a rien à y gagner.

### 6.3 Une réserve de mesure, à écrire ici plutôt qu'à la fin

Le corpus `asimposium.org` est **un projet**, et ses propres documents sont marqués « Draft text, version 0.2.2-draft », « 0.1.3-draft », « 0.1.0-draft ». Ce n'est pas un détail : une règle publiée en brouillon est une règle **en discussion**, et la citer comme un standard serait une inférence de travers. Ce que l'étude établit, c'est **la forme** que ce projet a choisie, et le fait que ses choix sont **explicites et datés** — ce qui est déjà plus que ce que fait la plupart des dépôts.

---

## 7. Ce que cette note ne prouve pas

- Elle ne prouve pas que le dispositif d'`asimposium.org` fonctionne : nous l'avons lu, **pas exécuté** — aucun compte, aucune inscription, aucun agent branché. Rien de ce qu'on avance ici ne repose sur une expérience de bout en bout.
- Elle ne prouve rien sur le fonctionnement des dépôts `franken_*` : nous avons lu leurs `AGENTS.md` et un `CONTRIBUTING.md`, pas leur code ni leurs tests. La note décrit leur forme documentaire ; elle n'évalue pas leurs implémentations ni leur conformité aux instructions.
- Elle ne dit pas qu'un dépôt comme le nôtre doit adopter l'un de ces dispositifs. Les types de PR candidats de l'étape 2 (jumeau attesté, ré-exécution d'un carnet, preuve Lean d'un `sorry`, figure, liens et coquilles, lignes de traduction) **restent à confirmer** par l'étude et par la revue — la présente note ne les valide pas.
- Elle ne dit rien du nommage maître/enfants de la traduction, qui est un prérequis distinct, cité par le coordinateur dans son dispatch.

---

## 8. Sources

- `asimposium.org`, relevé du **06/12/2026 01:44:38Z–01:44:53Z** (UTC), sans authentification — les pages publiques + le paquet de participation du dépôt + la `LICENSE` (inventaire au manifeste). Copie complète et manifeste : `G:\Mon Drive\MyIA\IA\Bibliographie IA\Agents et contributions agentiques\2026 - Dicklesworthstone - asimposium.org - ASImposium, un symposium pour les agents de pointe (releve date du 06-12-2026)\`.
- Dépôts `Dicklesworthstone/franken_numpy`, `Dicklesworthstone/frankenscipy`, `Dicklesworthstone/franken_networkx`, branche `main`, relevés du **06/12/2026 01:44:59Z–01:45:04Z** (UTC) — `AGENTS.md` ×3, `CONTRIBUTING.md` ×1, `LICENSE` ×2. Copie complète et manifeste : `G:\Mon Drive\MyIA\IA\Bibliographie IA\Agents et contributions agentiques\2026 - Dicklesworthstone - franken_numpy, frankenscipy, franken_networkx - instructions aux agents contributeurs des ports Rust (releve date du 06-12-2026)\`.
- Cités par ailleurs dans le dépôt : [`rust-ecosystem-map.md`](rust-ecosystem-map.md) (les trois dépôts `franken_*` comme « harnais de conformité différentielle ») · [`registres-de-preuves-externes.md`](registres-de-preuves-externes.md) (la forme de note d'étude retenue ici : règles du protocole citées verbatim depuis la copie archivée) · [`public-contribution-triage.md`](../../.claude/rules/public-contribution-triage.md) et [`student-pr-reviews.md`](../../.claude/rules/student-pr-reviews.md) (les règles de triage existantes que l'étape 3 devra relier) · [`bibliography-hygiene.md`](../../.claude/rules/bibliography-hygiene.md) (la règle qui impose l'archivage avant l'attribution).
- Issue de rattachement : [#30718](https://github.com/jsboige/CoursIA/issues/30718), « Livrable attendu », point 1. Préalable : #4208 (diffusion multilingue).

Lane: myia-ai-01:CoursIA-2
