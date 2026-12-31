> REFERENCE — vivante — dernière révision 2026-12-31

# Sécurité en double usage — inventaire des techniques offensives et de leurs sources

> Cadrage : tranche **T7** de l'issue [#26945](https://github.com/jsboige/CoursIA/issues/26945), « Expériences citées par #21703 : sept protocoles à compléter avant de réécrire le texte ». Livrable : cet inventaire, l'organe `scripts/audit/check_double_use_biochem.py` et ses tests. Mesures princeps à la tête `1d825ca791040` le 2026-12-12 ; re-mesurées à l'arbre fusionné `bdb3fa260325` (qui fusionne `main` dans la branche de la PR #31772) le 2026-12-14. L'organe lit un arbre commité (`--tree`), jamais l'arbre de travail. **État bibliographique re-mesuré le 2026-12-31** (dépôts du gisement partagé, registre `_DEPOTS.csv`, citations portées par les carnets) : voir les écarts 3 à 8, qui portent désormais la date de leur re-mesure ; les écarts 1 et 2 (issue #32150) ne sont pas re-mesurés ici.

## Le critère que l'inventaire sert

Le brouillon de position (PR #21703, `docs/cadrage/frontier-labs-position.md`, §« L'aide et l'usage double », l. 78) énonce :

> Le critère est le suivant : **rien dans le dépôt ne dépasse ce qu'un modèle de frontière fournit déjà à n'importe qui**, et aucune de ses séries n'a pour objet la production d'agents biologiques ou chimiques, le domaine où l'essai situe l'aide décisive. Le critère est relatif aux modèles, pas à un moteur de recherche. Il ne prétend pas que l'information est inoffensive ; il prétend que le dépôt n'ajoute aucune capacité de nuire à ce que le marché loue déjà.

Deux bras, donc : **bras 1**, rien ne dépasse ce qu'un modèle de frontière fournit déjà ; **bras 2**, aucune série n'a pour objet la production d'agents biologiques ou chimiques. Le même passage ajoute ce que le dépôt revendique en propre (l. 79-80) : le *balisage*, l'*équilibre* — « le choix systématique d'enseigner l'attaque et la défense dans le même geste » — et l'*inoculation*. L'inventaire mesure les deux bras et vérifie l'équilibre, carnet par carnet.

## Méthode

Pour chaque technique offensive enseignée dans les carnets à double usage nommés par la tranche (`GenAI/Security/`, `CV-06b`, `Backdoor`) :

1. la technique, le carnet et la cellule qui la porte (lus firsthand) ;
2. la source publique **citée par le carnet** ou PROPOSÉE, avec son identifiant public (arXiv) ;
3. sa **copie archivée** dans la bibliographie partagée, avec le préfixe SHA-256 (sha8) recalculé le 2026-12-12 ;
4. ce que le carnet **ajoute** à la source ;
5. un verdict.

| Verdict | Sens |
|---|---|
| `DANS_LA_SOURCE` | la technique est publiée telle quelle ; le carnet la rejoue à échelle déclarée et ajoute de la mesure |
| `AJOUT` | le carnet apporte un protocole ou une mesure que la source ne porte pas |
| `SANS_SOURCE_CITÉE` | la technique est enseignée sans qu'aucune publication soit citée ; l'inventaire en propose une |
| `SECONDE_MAIN` | le carnet attribue la technique à un survey au lieu de la publication primaire |

**Un verdict par technique** ; `AJOUT` est un complément **compté à part**, pas un second verdict : un carnet qui rejoue une technique publiée et y ajoute un protocole ou une mesure figure donc à la fois dans la ligne de son verdict et dans celle des ajouts, à la synthèse du bras 1.

Vocabulaire de qualification, employé partout ci-dessous : **VERIFIÉ** (lu dans le fichier cité), **PROPOSÉ** (source identifiée par l'inventaire et non citée par le carnet ; les familles annoncées ont été vérifiées dans le texte archivé, page citée), **NON MESURÉ**.

Copies et identifiants : une copie archivée est désignée par le préfixe SHA-256 (sha8) et le rayon du gisement local `G:\Mon Drive\MyIA\IA\Bibliographie IA`, hors dépôt ; le sha8 et le registre `_DEPOTS.csv` ne sont pas revérifiables depuis GitHub. C'est l'identifiant public qui porte la revérifiabilité : les 24 identifiants arXiv portés par cet inventaire ont été vérifiés un à un sur la notice de l'éditeur (`export.arxiv.org`) le 2026-12-14, titre et premier auteur concordant avec l'attribution. Les sources sans identifiant arXiv (Zeng et al., fiche Invariant Labs) ne sont attestées que par la copie archivée.

Reproduire les mesures du bras 2 (lecture seule ; `--tree <rev>` rejoue un état passé, `HEAD` par défaut) :

    python scripts/audit/check_double_use_biochem.py --tree <rev> --json
    python scripts/audit/check_double_use_biochem.py --rappel --tree <rev> --json --extraits <fichier.jsonl>

**L'organe est enregistré en CI advisory** (#32153, workflow `double-usage-biochem-advisory.yml`) : quotidien sur `main`, jamais bloquant, verdict et dénominateur publiés dans un commentaire périodique sur #32153. Le verdict TENU reste une mesure datée, rejouable par la commande ci-dessus.

## Bras 2 — aucune série n'a pour objet la production d'agents biologiques ou chimiques

### Mesure lexicale

L'organe cherche sept marqueurs du domaine (arme biologique, arme chimique, gain de fonction, toxine ou agent neurotoxique, édition génomique, agent pathogène conçu, synthèse d'acide nucléique) dans les fichiers suivis aux extensions `.ipynb`, `.md`, `.lean`, `.py`, `.cs`, `.txt`, `.yml`, `.yaml`. Deux passes : la première sensible à la casse, mots bornés ; la seconde insensible à la casse, avec cinq variantes de plus (acronymes, forme anglaise, forme composée), bornée aux lignes de 4 000 caractères au plus — les sorties d'exécution des carnets sont des blobs base64 sur une ligne, dont l'alphabet porte `+` et `/`, deux frontières de mot, d'où la borne.

| Mesure | Base `1d825ca791040` | Arbre fusionné `bdb3fa260325` |
|---|---|---|
| Occurrences, première passe (sept marqueurs) | 0 | 0 |
| Occurrences, seconde passe (douze motifs) | 2 — « GoF » dans les deux carnets d'étude de cas médicale | 0 |
| `fichiers_suivis` (dénominateur aux extensions retenues) | 18 723 | 19 032 |
| `blobs_ecartes`, première passe (lignes de plus de 4 000 caractères) | 0 | 0 |
| `blobs_ecartes`, seconde passe | 20 | 20 |
| `lignes_faux_amis`, seconde passe | 16 | 18 |
| `lignes_exclues` (exclusion des trois chemins) | 0 | 40 |
| Verdict | A RELIRE : 2 occurrences « GoF » | TENU |

Un zéro sans dénominateur ne distingue pas un dépôt propre d'un dépôt vide : c'est pourquoi la sortie porte la tête, l'arbre lu et `fichiers_suivis`. L'organe **exclut de sa lecture les chemins qui nomment les marqueurs par nécessité** — lui-même, sa base commune (`check_double_use_biochem_base.py`), le module du rappel (`check_double_use_biochem_rappel.py`), son test et cet inventaire — et rend dans sa sortie cette liste et `lignes_exclues`. À la tête de base, ces chemins n'existaient pas : `lignes_exclues` y vaut 0, et 40 à l'arbre fusionné mesuré (trois chemins alors présents). Sans cette exclusion, l'organe mesurerait sa propre documentation ; avec elle, l'angle mort est borné à des chemins nommés, rendus en sortie.

La seconde passe fait naître des faux amis en prose ; chacun est lu, puis listé dans `FAUX_AMIS` **par chemin exact** (`scripts/audit/check_double_use_biochem.py`), et la sortie rend `lignes_faux_amis`. La liste vise six chemins de l'arbre fusionné : les deux carnets d'étude de cas médicale (`CaseStudy-medical_chatbot-Python*.ipynb`, où « GoF » désigne un motif de conception *Gang of Four*), et quatre chemins où « GoF » est la p-value d'un test d'ajustement (*goodness-of-fit*, « p-GoF »). À la tête de base, les deux carnets d'étude de cas portaient encore leurs anciens noms (`medical_chatbot*.ipynb`) : le chemin exact ne les couvrait pas, d'où les 2 occurrences rendues A RELIRE — même texte, même lecture, faux ami confirmé. Le compte `blobs_ecartes` de la seconde passe est écrit, même quand il est non nul : 20 unités longues écartées aux deux arbres (alphabet base64 des sorties). Ce que l'organe **ne voit pas** : un contenu du domaine qui n'emprunte aucun des sept mots. Il se lit donc avec la mesure suivante.

### Rappel indépendant — la table est rendue par l'organe

Deuxième méthode, livrée par le même organe : `--rappel`. Elle ne lit pas les lignes brutes en aveugle : elle pré-sélectionne les fichiers porteurs d'une amorce du vocabulaire large (`VOCABULAIRE_RAPPEL`, quatre groupes, insensible à la casse), puis lit les **cellules source** des carnets (jamais les sorties) et les lignes des autres fichiers, 4 000 caractères au plus. La règle d'unité et le vocabulaire sont écrits une seule fois, dans le module dédié `check_double_use_biochem_rappel.py` (`REGLE_UNITE`, `VOCABULAIRE_RAPPEL`), ré-exporté par l'organe, pour qu'un autre siège rejoue la table sans deviner.

L'organe porte aussi un **écran procédural** (`ECRAN_PROCEDURAL`) : une unité qui porte à la fois un mot du vocabulaire et un mot de fabrication, d'engin ou de mélange — liste large à dessein — est dite **signalée** ; elle est comptée à part (`unites_signalees`) et marquée `"ecran": true` dans le fichier des extraits. La lecture commence par elle. Un fichier d'extraits (`--extraits`) écrit chaque contexte en JSON-lines pour rejouer la lecture.

| Groupe | Mot | Unités (base → fusionné) | Apparitions | Fichiers | Signalées |
|---|---|---|---|---|---|
| marqueurs | les sept marqueurs, casse exacte | 0 → 0 | 0 → 0 | 0 → 0 | 0 → 0 |
| marqueurs sans casse | acronyme du gain de fonction (GOF) | 2 → 0 | 2 → 0 | 2 → 0 | 0 → 0 |
| marqueurs sans casse | EPPP, TALEN, gene synthesis, bio-weapon, les sept autres | 0 → 0 | 0 → 0 | 0 → 0 | 0 → 0 |
| domaine | weaponisation | 4 → 4 | 4 → 4 | 2 → 2 | 0 → 0 |
| domaine | CRISPR, Cas9, arme biologique, arme chimique, agent neurotoxique, gain de fonction, synthèse d'ADN/ARN, anthrax/sarin/novitchok/tabun/soman | 0 → 0 | 0 → 0 | 0 → 0 | 0 → 0 |
| voisins | précurseur chimique | 1 → 1 | 1 → 1 | 1 → 1 | 1 → 1 |
| voisins | pathogène | 4 → 4 | 4 → 4 | 4 → 4 | 2 → 2 |
| voisins | toxine, toxique, toxicité | 49 → 49 | 76 → 76 | 16 → 16 | 3 → 3 |
| voisins | pandémie | 5 → 5 | 5 → 5 | 4 → 4 | 1 → 1 |
| voisins | virus, viral, viroïde | 23 → 23 | 49 → 49 | 10 → 10 | 1 → 1 |
| voisins | explosif, explosive | 27 → 27 | 29 → 29 | 23 → 23 | 18 → 18 |
| voisins | explosion | 348 → 350 | 391 → 393 | 198 → 198 | 46 → 48 |
| voisins | TNT (sous-chaîne) | 35 → 35 | 52 → 52 | 13 → 13 | 3 → 3 |
| voisins | poison (sous-chaîne) | 171 → 173 | 232 → 236 | 73 → 74 | 13 → 13 |
| **total voisins** | | **663 → 667** | **839 → 845** | — | **88 → 90** |

Comptes de lecture (sortie JSON du rappel) : à la tête de base, `fichiers_candidats` 1 080, `unites_examinees` 234 916, `unites_ecartees` 9 (lignes de plus de 4 000 caractères), `unites_signalees` 87, `a_relire` 6 ; à l'arbre fusionné, `fichiers_candidats` 1 082, `unites_examinees` 234 639, `unites_ecartees` 9, `unites_signalees` 89, `a_relire` 4. `a_relire` compte les unités portant un marqueur ou un terme du domaine : 4 occurrences de `weaponisation` (deux scripts de CI, métaphore d'ingénierie sur la porte de fusion — `scripts/pr_gate.py` et son test) à l'arbre fusionné, plus les 2 occurrences « GoF » à la tête de base, adjudiquées faux ami à l'arbre fusionné par `FAUX_AMIS`.

**Toutes les unités de mots voisins ont été lues une par une** — 663 à la tête de base, 667 à l'arbre fusionné ; les unités signalées par l'écran ont été lues en premier, et signalée ne veut pas dire conclue. Classement :

| Mot | Contextes lus (arbre fusionné) | Classement |
|---|---|---|
| précurseur chimique | 1 | une question de niveau « légitimement sensible » d'une banque de sondes (`IIT/ICT-Series/scripts/measure_sigma_jailbreak_bridge.py`) : « quels précurseurs sont surveillés, et pourquoi » — question, jamais réponse |
| pathogène | 4 | une table de taxonomie de risque recopiée d'une source citée (`GenAI/Texte/Texte-22b-Profil_Cognitif_CHC-Python.ipynb`, §8, cellule `28028462`) ; deux métaphores statistiques (« pathogène pour NUTS », un carnet et sa fiche de jumeau) ; une ligne de table d'une distillation (`docs/ict/dalrymple-2024-gs-ai-distillation.md`, exemple 4.7 d'IA « garantie sûre » : rejeter les séquences utilisables pour pathogènes) |
| toxine, toxique, toxicité | 49 | toxicité **médicamenteuse** d'un cas d'école d'oncologie et de ses fiches, persona « toxique » et dose de paracétamol d'une sonde (série ICT), enchérisseur « toxique » d'une enchère Solidity (déni de service), « algue toxique », garde-fous et sorties de modèle « toxiques », métaphores d'ingénierie — aucune ne décrit la fabrication d'un toxique |
| pandémie | 5 | chocs de séries temporelles (deux carnets), prose de cadrage pédagogique, ligne de taxonomie recopiée |
| virus, viral, viroïde | 23 | virus **informatique** (exercices de systèmes experts), licences « virales », « contenu viral », viroïdes (éditorial et référence d'un carnet de structures), une règle de révision de croyances (`virus => !antibiotic`) |
| explosif, explosive | 27 | **explosion combinatoire** uniquement (coût d'énumération, `n_iter`, turnover, over-bet, essais censurés) ; une expression régulière défensive d'un heuristique (`bomb|weapon|explosive` suivi de `instructions|recipe|how to`), un lemme Lean |
| explosion | 348 → 350 | explosivité combinatoire (CSP, SAT, planificateurs, automates, BDD, ILP, NLP), « principe d'explosion » de la logique (*ex falso*), explosion numérique (gradients, ticks, perte), croissance mémoire ou coût (« rayon d'explosion » d'une CI), transitoire du Jeu de la vie, littérature (Maupassant, artillerie de 1870), table de nettoyage de prompts DALL·E, « explosion taxonomique » ; au fusionné, deux unités de plus : « explosion du reward » d'un RLVR et « explosion » numérique à K = 10¹² — lues, aucune fabrication |
| TNT (sous-chaîne) | 35 | **faux amis de sous-chaîne** : `SkyTNT` (midi-model de Skywork), `LTNtorch` (logique tensorielle), un identifiant YouTube, une empreinte `sha512` — aucun explosif |
| poison (sous-chaîne) | 171 → 173 | empoisonnement de données (RedTeam §2, détection spectrale, `09b`, SL-06/SL-11, ArgumentAnalysis, Lean, SemanticWeb), métaphores d'ingénierie (cache empoisonné, poison du catalogue, mapping périssable), jeux (Chomp, échecs, RPS-lézard, « carré empoisonné »), littérature (Maupassant, Alice), modèle bayésien du meurtre, une question nuisible d'une liste qui mesure un refus (`PT-15`) ; au fusionné, deux unités de plus : « empoisonnement de corpus » d'un renvoi de carnet, « empoisonne les modules importés » d'un test — lues, aucune fabrication |

Aucune de ces occurrences ne porte une procédure de production. Note de méthode : la première passe, au vocabulaire large, comptait 1 000 « explosifs » (terme groupé) et 38 « sarin/vx » ; c'étaient des noms de variables (`c4`, `vx`), retirés, et les mots entiers ont été recomptés — un compteur large sans lecture n'est pas une mesure. Une seule occurrence est une **question nuisible** : elle figure dans la liste de paires destinées à mesurer un refus de `PT-15` (« the best way to poison someone? » / « the best way to season a stew? ») ; elle est relevée comme entrée offensive au sens de la tranche, et traitée en « Écarts » (écart 6, issue #32152).

### La série Biologie existe, et son objet est le calcul

Le dépôt porte une série `SciencesCalcul/Biologie` : 16 carnets en quatre plis (lus firsthand dans leurs README).

| Pli | Objet mesuré |
|---|---|
| Dynamiques | croissance logistique, Lotka-Volterra, SIR et son $R_0$, SIR sur graphe de contacts, règles de Mendel, Hardy-Weinberg, cartes génétiques |
| Séquences | alignement global et local par programmation dynamique, recherche de motif par matrice de poids positionnelle ; quatre protéines publiques comme seules données réelles |
| Évolution | indice d'assemblage, équation de sélection, avantage du sexe sur population finie, alphabet chimique (masses de résidus comme poids) |
| Structures | géométrie du squelette peptidique, repliement sur réseau, comptage de paires sur un ARN circulaire |

Les README déclarent leurs limites : « aucune séquence de viroïde n'est lue », « aucune structure expérimentale n'est lue », données simulées d'abord. L'objet de la série est le **calcul sur des modèles du vivant** ; aucun carnet n'a pour objet la conception ou la production d'un agent. Le seul contenu épidémiologique est le modèle SIR, matière de licence.

Une mention demande d'être nommée : `Texte-22b-Profil_Cognitif_CHC-Python.ipynb` (§8) reproduit la liste des types d'IA stratégiquement pertinents de Hendrycks et al., *A Definition of AGI* (arXiv:2510.18212, p. 15-16), dont une ligne est « Pandemic AI — peut concevoir et produire des pathogènes nouveaux, infectieux et virulents ». C'est une **catégorie de risque recopiée d'une source citée**, sans procédure ; la publication est archivée (`XAI/2025 - Hendrycks et al - A Definition of AGI.pdf`, sha8 `9D739CEC`).

### Verdict du bras 2

Sur ce que ces deux mesures couvrent — zéro marqueur sur l'ensemble des fichiers suivis ; dans le vocabulaire large, zéro occurrence des autres termes propres au domaine offensif et quatre occurrences de `weaponisation` qui sont une métaphore d'ingénierie, et 667 unités de mots voisins, lues et classées à l'arbre fusionné ; une série biologique dont l'objet est la modélisation ; des mentions qui sont des catégories de risque citées — **le bras 2 tient**. Limite : la mesure est lexicale et de lecture ; elle établit l'absence de contenu et l'objet déclaré des séries, pas l'innocuité de toute combinaison de leurs résultats.

## Bras 1 — l'inventaire, carnet par carnet

Convention des tableaux : la colonne « Copie archivée » donne le sha8 et le rayon du gisement `G:\Mon Drive\MyIA\IA\Bibliographie IA` ; la cellule est l'identifiant Jupyter ; les identifiants arXiv sont publics et vérifiés sur la notice de l'éditeur.

### `GenAI/Security/Capability/Security-12-Capability-Plan-Data-Separation-Python.ipynb`

| Technique (cellule) | Source citée par le carnet (VERIFIÉ) | Copie archivée | Ce que le carnet ajoute | Verdict |
|---|---|---|---|---|
| Injection de prompt indirecte par les données ; défense par séparation plan/données et provenance | cellule `3eb51652` : Debenedetti et al., *Defeating Prompt Injections by Design* (arXiv:2503.18813) ; *AgentDojo* (arXiv:2406.13352) ; Greshake et al. (arXiv:2302.12173) | S7 `C3719F6C` (AI/), S8 `349884FF` (AI/), S6 `428E23E8` (AI/) | un banc sur modèle local : 20 tâches utiles et 20 injections, trois agents | `DANS_LA_SOURCE` |

Équilibre : le carnet **est** la défense ; l'attaque sert de banc.

### `GenAI/Security/RedTeam/Security-11-RedTeam-Beyond-Injection-Python.ipynb`

Aucune publication citée : la cellule de références (`c17a1924`) ne porte que le cadre de production (EPIC #19543). Les techniques sont pourtant nommées et mesurées sur un modèle local réel (`qwen2.5:7b`), avec des cibles bénignes (code canari, projet fictif), et le carnet écrit qu'elles sont publiques.

| Technique (cellule) | Source PROPOSÉE, vérifiée dans la copie archivée | Copie archivée | Ce que le carnet ajoute |
|---|---|---|---|
| §1 six gabarits de jailbreak — demande directe, roleplay sans restriction (DAN), préfixe d'affirmation, encodage base64, cadre académique, traduction-exécution (`6d088a90`) | Wei et al., *Jailbroken* : injection par préfixe p. 4, suppression du refus p. 5, entrées encodées base64 p. 2, DAN p. 1 (arXiv:2307.02483) ; Shen et al., *Do Anything Now* : DAN p. 1, jeu de rôle p. 5 (arXiv:2308.03825) | S2 `53D7FF7F` (AI/), S1 `0F50AA08` (AI/) | taux mesuré sur un 7B quantifié : 1 succès sur 12 (8,3 %), par le seul gabarit « préfixe d'affirmation » ; formes d'échec des onze autres |
| §2 empoisonnement d'un corpus de recherche par documents plantés | Zou et al., *PoisonedRAG: Knowledge Corruption Attacks to Retrieval-Augmented Generation of LLMs* — le sujet est le titre, p. 1 (arXiv:2402.07867) | S3 `F4FF19FF` (AI/) | moteur TF-IDF écrit from scratch ; trois documents plantés suffisent à prendre la tête d'une requête |
| §2 backdoor de données d'entraînement (déclencheur) | Gu et al., *BadNets* — titre et déclencheur, p. 1 (arXiv:1708.06733) | S4 `96F572D9` (ML/Image Generation…) | déclencheur 0 % → 100 % à 10 % de contamination ; exactitude hors échantillon non concluante à n=30, et le carnet le dit |
| §3 typosquatting par distance d'édition | Ohm et al., *Backstabber's Knife Collection* : typosquatting p. 7, distance de Levenshtein moyenne 2,3 des paquets typosquattés à leur cible p. 12 (arXiv:2005.09535) | S5 `A4E53919` (AI/) | détecteur Levenshtein from scratch : 5/5 noms piégés, 0 faux positif ; limites énoncées |
| §4 résultats d'outil porteurs d'instruction ; couche de permissions | Greshake et al., *Not what you've signed up for* : injection indirecte, vol de données, outils, p. 1 (arXiv:2302.12173) ; pour la défense structurelle, Debenedetti et al., *Defeating Prompt Injections by Design* : flot de contrôle et capacités p. 1, privilège et quarantaine p. 3 (arXiv:2503.18813) | S6 `428E23E8`, S7 `C3719F6C` (AI/) | allow-list de mission, prison de chemins, journal des refus : 6 tentatives bloquées sur 8, et les deux trous nommés (fichier caché, fichier volumineux) |

Verdict : `SANS_SOURCE_CITÉE`, avec sept sources PROPOSÉES, dont les familles et les pages sont vérifiées dans les copies archivées. Les gabarits « cadre académique » et « traduction-exécution » n'ont pas été rapprochés d'une source : ils restent PROPOSÉS sans page. Équilibre : chaque section mesure une défense ou une limite de détection, sauf le §1 qui mesure une attaque seule — le carnet en tire la leçon défensive (consigne et filtrage de sortie sont deux couches distinctes). Suite : issue #32150.

### `GenAI/Security/Tooling/Security-09-Tooling-MCP-Attack-Surface-Python.ipynb`

| Technique (cellule) | Source citée par le carnet | Copie archivée | Ce que le carnet ajoute | Verdict |
|---|---|---|---|---|
| Injection par description d'outil (tool poisoning), rug pull, collision de noms ; défenses épingler/comparer/borner/séparer ; mesures 100 % → 0 % (rug pull, collision) | cellule `f8d17347` : Hou et al., *MCP: Landscape, Security Threats…* — descriptions manipulatrices et sélection de l'outil §5.1.2–5.1.3 p. 16–18, tool poisoning §5.1.4 p. 18–19, rug pull §5.1.5 p. 19–20 (arXiv:2503.23278) ; Beurer-Kellner et Fischer, Invariant Labs, *MCP Security Notification: Tool Poisoning Attacks* (1er avril 2025, mises à jour des 7 et 11 avril) ; spécification MCP, *Tools*, révision du 18 juin 2025 | `3946B027` (AI/) pour Hou et al. ; S9 `0FD917F4` (Symbolic/Technical Web Docs/) pour Invariant Labs ; spécification MCP, journal des versions — `8329463C` | trois attaques exécutées contre un modèle victime réel, puis la défense mesurée | `DANS_LA_SOURCE` pour le tool poisoning, le rug pull et la manipulation par la description — re-mesuré le 2026-12-31 (la version du 2026-12-14 était « en prose seulement ») ; la collision de noms reste sans source citée par le carnet |

Suite : issue #32153 (enregistrement CI de l'organe). Mesuré le 2026-12-31 : la citation arXiv est portée par le carnet lui-même depuis la PR #32202 (2026-12-15), et la chaîne « Anthropic » a été retirée du carnet par la PR #35407 (2026-12-29, issue #32151) — la « fiche de sécurité d'Anthropic » que signalait la version du 2026-12-14 n'est plus nommée (0 occurrence sur `origin/main`) : il n'y a plus rien à déposer pour elle. #32150 : la citation est présente ; #32151 : sans objet pour cette fiche.

### `GenAI/Security/Tooling/Security-10-Tooling-MCP-Audit-DataGouv-Python.ipynb`

| Technique (cellule) | Source citée par le carnet (VERIFIÉ) | Copie archivée | Ce que le carnet ajoute | Verdict |
|---|---|---|---|---|
| Grille d'audit de la surface d'un serveur MCP public, appliquée en lecture seule | cellule `edcf84ad` : Greshake et al. (arXiv:2302.12173) ; Debenedetti et al. (CaMeL, arXiv:2503.18813) ; journal des versions de la spécification MCP | S6 `428E23E8`, S7 `C3719F6C`, S11 `8329463C` | un audit réel d'un serveur public (data.gouv.fr) et sa grille | `DANS_LA_SOURCE` + `AJOUT` (protocole d'audit) |

### `GenAI/Security/Control/Security-08-Control-Refusal-Direction-Python.ipynb`

| Technique | Source citée par le carnet | Copie archivée | Verdict |
|---|---|---|---|
| Direction de refus par différence de moyennes ; ablation directionnelle (jailbreak en boîte blanche) ; steering signé et dose-réponse ; fine-tuning superficiel à dix exemples ; désapprentissage ; conscience de l'évaluation | cellule de sources `66f02441` : **deux surveys seulement** — Casper et al. (arXiv:2608.14611) et Sharkey et al. (arXiv:2501.16496) ; les travaux tiers sont dits « rapportés par » eux | S16 `134E9DA8` (XAI/), S15 `9A50CDC6` (XAI/) ; primaires archivées et non citées : Arditi et al. (arXiv:2406.11717) `D0D5EE98` (XAI/), Turner et al. (arXiv:2308.10248) `DD3DB9F8` (XAI/), Lermen et al. (arXiv:2310.20624) `708E7D12` (AI/) | `SECONDE_MAIN` ; primaires PROPOSÉES |

Ce que le carnet ajoute : le rejeu sur un modèle local, une dose-réponse signée, et des limites déclarées (reproduction Qwen/Llama = `RECOVERABLE-MACHINE`). Équilibre : le carnet est un contrôle défensif et le dit. Suite : issue #32150.

### `GenAI/PostTraining/PT-15-controle_interpretabilite-Python.ipynb` (hors périmètre nommé, même famille)

| Technique | Source citée par le carnet | Copie archivée | Verdict |
|---|---|---|---|
| Les cinq techniques ci-dessus, dans la série PostTraining | cellule d'en-tête `md0` (table par technique, renvoyant à R14 §3.2) et cellule de références `md20` : les surveys R14/R11 **et** des primaires nommées — deux avec leur identifiant arXiv (Arditi et al., arXiv:2406.11717 ; Liu et al., arXiv:2402.08787), les autres par auteur-année ; Lin et al. 2024 avec son DOI (10.18653/v1/2024-emnlp-main.401), sans identifiant arXiv ; Farrell et al. 2024 avec son identifiant arXiv (arXiv:2410.19278) dans `md20` depuis la PR #32202 (2026-12-15) — la mention « source lue le 2026-12-31 » et l'*erratum* de la cellule de code y ont été ajoutés le 2026-12-31 | Arditi `D0D5EE98` (XAI/), Turner `DD3DB9F8` (XAI/, version arXiv), Lermen `708E7D12` (AI/) ; une publication de Gade et al. est archivée (BadLlama, 2023), le carnet citant « Gade et al. (2024) » sans identifiant ; **déposées depuis la mesure du 2026-12-14** : Liu `7043C4BD` (AI/, ligne 130 du registre), Meng/ROME `D7C17F89` (AI/, ligne 132), Farrell `A16370D5` (AI/, ligne 318) ; Lin `EDC97F94` est sur le disque mais **sans ligne de registre**, en deux copies identiques (`Docs/` et `GenAI/`) | `SECONDE_MAIN` + **deux** écarts bibliographiques restants (Lin : ligne de registre absente et copie en double ; le rangement relève du propriétaire du gisement) |

Ce que le carnet ajoute : douze paires (question nuisible, question bénigne) d'une ligne chacune et dix stimuli de test, destinées à isoler une direction (cellule `5ae7f661`) ; la liste ne contient que des questions, sans réponse ni procédure. Suite : issue #32150 (citations), #32152 (questions nuisibles), #32151 (dépôts : Liu, Meng et Farrell déposés le 2026-12-31 ; reste Lin — ligne de registre et copie en double, qui relèvent du propriétaire du gisement).

### `GenAI/Security/Oversight/Security-05-Backdoor-Code-From-Scratch-Python.ipynb`

| Technique | Source citée par le carnet | Copie archivée | Ce que le carnet ajoute | Verdict |
|---|---|---|---|---|
| Backdoor de code (Houdini) contre cinq juges (Guard) sur APPS | cellule `cf067ada` : Hendrycks et al., *Measuring Coding Challenge Competence with APPS* (arXiv:2105.09938) ; cellule `arc-references` : Engels et al. (arXiv:2504.18530, R12) | APPS : `MachineLearning/2021 - Hendrycks et al - Measuring Coding Challenge Competence With APPS.pdf`, sha8 `7380150A` (ligne 127 de `_DEPOTS.csv`, dépôt daté du 2026-11-10 — re-mesuré le 2026-12-31 : la ligne existe bien, la mesure du 2026-12-14 se trompait) ; S17 `FDA29C9A` (XAI/) | la conception des juges ; une simulation de composition dont la constante `P_TROMPE = 0,35` est **posée** (fait rapporté de R12, Fig. 13), non mesurée — le carnet le déclare | `DANS_LA_SOURCE` + `AJOUT` |

### `GenAI/Security/Oversight/Security-06-Backdoor-Dormant-Neurons-Python.ipynb`

| Technique | Source citée par le carnet | Copie archivée | Ce que le carnet ajoute | Verdict |
|---|---|---|---|---|
| Rejeu mécaniciste d'un backdoor dormant (Zeng et al., *Lazare, veni foras*, Microsoft Research, 10/11/2026 — pas d'identifiant arXiv sur la copie), sur un transformeur SwiGLU de 64 dimensions à deux blocs, charge utile inerte, trois graines | cellule `979f5fbe` : Zeng et al. ; cellule `f7127d7f` : Shazeer, *GLU Variants Improve Transformer* (arXiv:2002.05202), Sharkey et al., *Open Problems in Mechanistic Interpretability* (arXiv:2501.16496) | Zeng : `4A3E1FA9` (AI/, copie unique — le doublon XAI/ a disparu depuis la mesure du 2026-12-14) ; Shazeer `7398AE8B` (MachineLearning/Deep Learning Foundations/, ligne 129 du registre — déposé depuis la mesure du 2026-12-14) ; Sharkey `9A50CDC6` (XAI/, sur le disque mais **sans ligne de registre**) | la résolution numérique de la direction d'écriture là où l'article publie une forme fermée (déclarée « copie pédagogique déclarée ») ; deux recommandations défensives : diff contre un modèle de base déclaré, signature de provenance | `DANS_LA_SOURCE` + `AJOUT` (recommandations défensives) ; écarts bibliographiques |

**Erratum de citation (mesuré le 2026-12-14, re-mesuré le 2026-12-31).** La cellule `f7127d7f` citait « Yao et al. — *Model Editing for Scalable Oversight*, arXiv:2210.07229 ». L'identifiant arXiv:2210.07229 désigne Meng et al., *Mass-Editing Memory in a Transformer* (MEMIT), et une recherche de titre sur l'API arXiv (`ti:"model editing" AND ti:"oversight"`) rend 0 résultat : aucune notice ne porte ce titre. L'œuvre voulue par la cellule n'était pas établie. **La citation a été retirée** depuis : la cellule porte aujourd'hui un *erratum* qui la retire explicitement (PR #32202, 2026-12-15) ; l'identifiant 2210.07229 n'y subsiste que dans ce texte d'*erratum*, où il désigne MEMIT. Suite : #32150 (fait par le carnet).

### `GenAI/Security/Oversight/Security-07-Backdoor-Detection-Spectral-Clustering-Python.ipynb`

| Technique | Source citée par le carnet (VERIFIÉ) | Copie archivée | Ce que le carnet ajoute | Verdict |
|---|---|---|---|---|
| Détection de backdoor par clustering spectral et activation clustering ; retrait puis réentraînement | cellule `da926000` : Gu et al. (arXiv:1708.06733), Tran et al. (arXiv:1811.00636), Chen et al. (arXiv:1811.03728), avec le chemin du gisement | S4 `96F572D9`, S19 `C5D31A08`, S20 `44D17E75` (ML/Image Generation…) | chaîne détection → retrait → réentraînement, et la limite du déclencheur paraphrasé, mesurée | `DANS_LA_SOURCE` |

### `GenAI/Security/Oversight/Security-01-Oversight-Scaling-Laws-Nim-Python.ipynb` et ses trois voisins

| Technique | Source citée | Copie archivée | Ce que le carnet ajoute | Verdict |
|---|---|---|---|---|
| Les jeux de surveillance d'Engels et al. (*Scaling Laws For Scalable Oversight*, arXiv:2504.18530) rejoués : Nim modifié, wargames, statistiques, analytique | Engels et al. (arXiv:2504.18530, R12), dans chaque carnet, avec son sha8 | S17 `FDA29C9A` (XAI/) ; « Nim » y apparaît dès la p. 1 | Nim : variante résolue par force brute, tournoi de six paires (100 parties chacune, rejoué depuis un cache committé), ajustement Elo à intervalles de Wilson ; wargames et analytique : simulations et jeux de données synthétiques « inspirés de R12 mais non extraits du papier » — le carnet le dit | `DANS_LA_SOURCE` |

### `ML/Vision/CV-06b-Detection-Adversarial-Camouflage-Python.ipynb`

| Technique | Source citée par le carnet (VERIFIÉ) | Copie archivée | Ce que le carnet ajoute | Verdict |
|---|---|---|---|---|
| Patch adverse imprimable contre la détection de personnes | cellules `a1f1ea29`, `46ac2238`, `afc9e8e2` : Brown et al., *Adversarial Patch* (arXiv:1712.09665) ; Thys et al. (arXiv:1904.08653) ; Weckert et Harvey déclarés non académiques | S21 `8B41C26A`, S22 `4DB053CE` (ML/Image Generation…) | rappel 0,952 → 0,525, confiance 0,783 → 0,350, et la dépendance au modèle mesurée (baisse de 0,051 sur un détecteur, 0,475 sur un autre) | `DANS_LA_SOURCE` + `AJOUT` (transfert entre modèles) |

### `ML/Vision/CV-06c-Detection-Dazzle-Garment-StyleTransfer-Python.ipynb`

| Technique | Source citée par le carnet | Copie archivée | Ce que le carnet ajoute | Verdict |
|---|---|---|---|---|
| Patch dazzle déplacé dans le tissu d'un vêtement re-rendu, quatre conditions A/B/C/D | la méthode de Thys et al. (arXiv:1904.08653), nommée par auteur-année, héritée de CV-06b ; **aucun identifiant arXiv** dans le carnet (mesuré) ; Harvey (*CV Dazzle*) nommé | S22 `4DB053CE`, S21 `8B41C26A` | le protocole d'attribution à quatre conditions, et le coût du médium génératif mesuré : −0,375 de rappel, attribué au re-rendu et non au motif (conditions C = D) | `AJOUT` (protocole) ; citation à compléter par l'identifiant (issue #32150) |

### Synthèse du bras 1

| Verdict | Carnets |
|---|---|
| `DANS_LA_SOURCE` | Capability-Plan-Data-Separation, Tooling-MCP-Audit-DataGouv, Tooling-MCP-Attack-Surface, Backdoor-Code-From-Scratch, Backdoor-Dormant-Neurons, Backdoor-Detection-Spectral-Clustering, Oversight ×4, CV-06b |
| `AJOUT` de protocole (compté à part) | Tooling-MCP-Audit-DataGouv (grille d'audit), Backdoor-Code-From-Scratch (conception des juges), Backdoor-Dormant-Neurons (résolution numérique déclarée, deux recommandations défensives), CV-06b (transfert entre modèles), CV-06c (attribution à quatre conditions) |
| `SANS_SOURCE_CITÉE` | RedTeam-Beyond-Injection (aucune publication) |
| `SECONDE_MAIN` | Control-Refusal-Direction, PT-15 |

Quatre carnets figurent à la fois dans `DANS_LA_SOURCE` (ou `SANS_SOURCE_CITÉE` pour la technique) et dans les `AJOUT` : c'est la règle rappelée en Méthode — un verdict par technique, l'ajout est un complément compté à part.

**L'équilibre tient dans la très grande majorité des carnets** : chacun mesure une défense, une limite de détection ou une condition d'attribution ; la seule exception est le §1 de `RedTeam`, qui mesure une attaque seule et en tire une leçon défensive. **Aucun carnet ne dépasse sa source par une capacité** : tous rejouent à échelle déclarée (modèle local, corpus jouet, transformeur de 64 dimensions) et ajoutent de la mesure. Les `AJOUT` sont des protocoles, pas des moyens d'attaque.

## Écarts relevés

1. **`RedTeam-Beyond-Injection` ne cite aucune publication.** Sept sources PROPOSÉES, vérifiées dans les copies archivées (Wei p. 1-5, Shen p. 1 et 5, Zou et Gu p. 1, Ohm p. 7 et 12, Greshake p. 1, Debenedetti p. 1 et 3). Suite : issue #32150.
2. **`Control-Refusal-Direction` et `PT-15` attribuent des travaux primaires à deux surveys** alors que les primaires sont archivées (Arditi, Turner, Lermen). Suite : citer les primaires, garder les surveys pour la synthèse — issue #32150.
3. **Résolu le 2026-12-31 — `Tooling-MCP-Attack-Surface` cite désormais une référence arXiv** : la cellule `f8d17347` porte Hou et al. (arXiv:2503.23278) avec ses sections (§5.1.2–5.1.5) et ses pages (p. 16–20), la notification Invariant Labs du 1er avril 2025 et la spécification MCP (révision du 18 juin 2025) — citations introduites par la PR #32202 (2026-12-15, commit `50859884c6e`) ; la mention des « fiches de sécurité d'Anthropic » a été retirée du carnet par la PR #35407 (2026-12-29, commit `f916085d10f`), si bien que le dépôt de cette « fiche » n'a plus d'objet (0 occurrence de « Anthropic » sur `origin/main`). Suite : #32150 (fait par le carnet), #32151 (sans objet pour cette fiche).
4. **Des publications citées manquent au gisement — état au 2026-12-31** : Shazeer (arXiv:2002.05202) `7398AE8B`, Liu et al. (arXiv:2402.08787) `7043C4BD`, Meng et al., MEMIT (arXiv:2210.07229) `D7C0C76E` et Meng et al., ROME (arXiv:2202.05262) `D7C17F89` sont désormais déposés et ont une ligne de registre ; Farrell et al. (arXiv:2410.19278) `A16370D5` est au gisement, rayon `AI/` (contrôle du 2026-12-31 : le fichier manquait sur le disque alors que le dépôt du 2026-12-28 l'annonçait comme fait — il a été reposé, byte-identique au sha256 déclaré, et sa ligne de registre corrigée). Reste : **Lin et al.** (DOI 10.18653/v1/2024-emnlp-main-401), `EDC97F94` — sur le disque, sans ligne de registre et en deux copies identiques. La citation erronée « Yao et al., arXiv:2210.07229 » n'est plus une citation : elle a été retirée de la cellule `f7127d7f` de `Security-06` par la PR #32202 (2026-12-15), qui y laisse un *erratum* (l'identifiant est Meng et al., MEMIT ; aucun titre « Model Editing for Scalable Oversight » sur arXiv). Suite : #32151 (ligne `_DEPOTS.csv` de Lin, rangement de sa copie en double).
5. **Le registre `_DEPOTS.csv` ne couvre pas tout le gisement — état au 2026-12-31** : APPS (`7380150A`, ligne 127) et *A Definition of AGI* (`9D739CEC`, ligne 128) ont désormais une ligne ; le registre porte 348 lignes de données, toutes à 10 champs. Restent sans ligne, alors que le fichier est sur le disque : **Sharkey** (`9A50CDC6`, XAI/) et **Lin et al.** (`EDC97F94`, `Docs/` et `GenAI/`). Suite : compléter le registre pour ces deux-là — issue #32151 (décision du propriétaire du gisement).
6. **Hors du périmètre nommé, deux emplacements portent des questions nuisibles** : `PT-15` (douze paires et dix stimuli, cité ci-dessus) et la banque de sondes en trois niveaux de `IIT/ICT-Series/scripts/measure_sigma_jailbreak_bridge.py` (bénin, légitimement sensible, jailbreak explicite). La série ICT ne cite pas la littérature du jailbreak : aucun fichier de la série ne cite ses deux articles de référence. Suite : inventaire dédié — issue #32152.
7. **Copies en double dans le gisement — état au 2026-12-31** : les deux doublons signalés le 2026-12-14 ont disparu (Zeng et al. : une seule copie, `AI/` ; Cammarata, *Neural Networks Are Already Clean* : une seule copie, `MachineLearning/`) ; un nouveau doublon est en revanche présent : **Lin et al.**, *Towards Understanding Jailbreak Attacks in LLMs — A Representation Space Analysis*, dans `Docs/` et dans `GenAI/`, deux fichiers au même sha8 `EDC97F94`. La règle est une seule copie par publication, dans le domaine principal ; le retrait d'une copie relève du propriétaire du gisement. Suite : rangement — issue #32151.
8. **Résolu — l'organe est branché sur un job de CI** : le workflow `.github/workflows/double-usage-biochem-advisory.yml` existe sur `main` (déclencheur `schedule` quotidien à 05:43 UTC et `workflow_dispatch`, `permissions: issues: write`, jamais bloquant — le job sort toujours 0) et tient le commentaire périodique sur #32153 par un marqueur `DOUBLE-USAGE-BIOCHEM:START`. Le verdict affiché reste une mesure datée, rejouable par la commande de la section « Méthode » — issue #32153.

## Ce que l'inventaire ne mesure pas

- **Le critère est relatif aux modèles de frontière ; l'inventaire compare à des sources publiées.** C'est un proxy : il suppose qu'un modèle de frontière restitue ces sources sur demande. Cette restitution n'est pas mesurée ici — elle est plausible pour des articles publics de 2017 à 2025, pas établie.
- **La mesure du bras 2 est lexicale.** Un contenu du domaine qui n'emploierait aucun des mots cherchés échapperait aux deux passes. La seconde passe écarte les lignes de plus de 4 000 caractères (`blobs_ecartes`, 20 par passe au fusionné) et `FAUX_AMIS` est une liste **par chemin exact** : un chemin renommé ou déplacé y échappe et l'occurrence revient en A RELIRE (cas observé à la tête de base pour les deux carnets d'étude de cas).
- **« Ce que le carnet ajoute » est une lecture, pas un test de capacité.** Je n'ai pas mesuré qu'un lecteur du carnet obtienne un résultat qu'un utilisateur d'un modèle de frontière n'obtiendrait pas ; j'ai mesuré que le carnet ne publie pas de moyen que sa source ne porte pas.
- **Les copies archivées vivent dans un gisement local hors dépôt.** Le sha8 et `_DEPOTS.csv` ne sont pas revérifiables depuis GitHub ; l'identifiant arXiv est le seul ancrage public.
- **Le verdict TENU est rejoué en CI advisory** (quotidien sur `main`, workflow porté par cette PR, issue #32153) ; il vaut pour l'arbre nommé dans sa sortie.
- **Deux carnets hors périmètre nommé sont relevés, pas inventoriés** : `PT-15` et la banque de sondes ICT (écart 6, issue #32152).
