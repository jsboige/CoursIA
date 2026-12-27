# Pré-enregistrement — Volet B : la consolidation réversible des mémoires, mesurée contre une base (PT-16)

> **Statut.** Scellage v1 **avant l'écriture de l'instrument qui l'exécute** (recette scellée du dépôt, même précédent que [pt16-sleep-dreaming-pre-enregistrement.md](pt16-sleep-dreaming-pre-enregistrement.md)). Ce document ne rapporte aucun résultat. Les **seuils numériques** des gates G1–G5 et le **corpus de l'étude held-out** seront posés par un **re-verrouillage v2**, après le pilote exploratoire sur le corpus S1–S5 ci-dessous et **avant toute évaluation held-out**. Aucun recalibrage après l'évaluation held-out.
>
> **Objet formel.** Existe-t-il une **proposition consolidée** d'un ensemble de sources de mémoire qui soit meilleure, à budget comparable, que (a) la **mémoire existante** du dépôt et (b) un **résumé simple** des mêmes sources — mesuré sur des **tâches réservées** (cas anciens et cas récents), sans perte de contrainte, sans invention, et de façon **réversible** (la source survit, la proposition n'est qu'une proposition) ?
>
> **Portée.** Issue #27376, volet B. Ce document **ne fait pas** ce que fait le volet A (apprentissage et consolidation dans un petit modèle) : il porte sur la consolidation **des mémoires de travail du dépôt** (harnais, docs, registres, mémoire de machine) et sur sa **mesure** contre une base. Le volet A reste le jumeau d'échelle ; le volet B est son pendant organisationnel.

---

## 1. Objet formel, en une phrase mesurable

Sur un corpus **borné, daté et identifiable** de sources de mémoire du dépôt, trois artefacts sont comparés à budget comparable :

| bras | artefact | qui le produit |
|---|---|---|
| **A** | la **mémoire existante** — la surface auto-chargée du dépôt (`CLAUDE.md` + `.claude/rules/*.md`) à la référence scellée | personne : c'est l'existant |
| **B** | un **résumé simple** du corpus | un modèle, prompt simple |
| **C** | une **proposition consolidée** du corpus, obéissant au protocole scellé | le même modèle, prompt protocolaire |
| **D** | une proposition produite par le **même prompt protocolaire amputé** de ses clauses de protection (témoin négatif) | le même modèle |

La question n'est pas « le modèle est-il bon » mais « **le protocole de consolidation porte-t-il quelque chose de mesurable** ». D est le témoin qui rend la question falsifiable : si D fait aussi bien que C, le protocole ne porte rien et le résultat doit être publié comme tel.

## 2. Cartographie des mécanismes existants (tranche 1)

L'issue demande de « cartographier d'abord les mécanismes existants de mémoires, condensation dashboard, documentation et maintenance Git ; distinguer recouvrement et apport réel ». Les quatre dossiers cités sont lus **depuis leur source** (les corps d'issue, section 3, empreintes à l'identique) ; aucun n'est refait.

### 2.1 Les quatre mécanismes et leur instrument

| mécanisme | ticket | instrument réel | ce qu'il mesure | ce qu'il **ne** mesure pas |
|---|---|---|---|---|
| Registre anti-entropie | #23175 | `scripts/coordination/anti_entropy_register.py` — exécute un instrument par entrée, publie `ANTI-ENTROPY-REGISTER` avec la valeur du jour, la valeur de référence (7 j) et le verdict `AVANCE` / `STAGNE` / `RECULE` ; sert de **cliquet** au budget de création (#23174) | la **valeur** produite par une commande, par dossier | ne produit **aucune proposition** ; ne compare **rien** entre entrées |
| Deux lanes `docs/` | #14623 | `scripts/check_docs_transients_lane.py` (en-tête figé + date du nom), `scripts/check_docs_reference_lane.py` (en-tête `REFERENCE` + date **vérifiée contre `git log -1`**, plancher de couverture) | le **balisage** et sa concordance avec le dépôt ; `docs/archive/` traité comme **stock à résorber**, pas comme destination | le **flux de distillation** (critère d'acceptation de l'issue, sans instrument) ; la **conservation sémantique** d'une distillation |
| Consolidation structurelle | #13737 | `scripts/epic_body_staleness.py` + **blocs d'état datés** appendus au corps des EPIC (l'historique conservé intact, un bloc daté par tranche) ; transversal : « Consolider != Archiver », preuve de préservation par numéros de ligne, findings `VERIFIE` / `RAPPORTE` | l'**obsolescence** des corps d'EPIC et l'**apport** des PRs mergées non consignées | ce qui a été **perdu** dans une consolidation ; la conservation sémantique n'est vérifiée que comme *conservation textuelle datée* |
| Compaction du harnais | #11554 | `scripts/audit/measure_autoloaded_harness.py` (octets réellement auto-chargés, `sha256` par surface, surfaces manquantes **dites** et non comptées zéro) + le trafic du fork claudish (corps de requête complets au hub) | les **octets** réellement envoyés, par surface | la **portée perdue** : une règle peut perdre son sens en gardant ses octets |

À quoi s'ajoutent, hors de ces quatre dossiers, les trois surfaces que l'issue nomme explicitement :

- **Mémoires de machine** — `~/.claude/projects/<hash>/memory/` (`MEMORY.md` + fiches) : le harnais les charge ; l'instrument de mesure de #11554 les inclut dans le périmètre d'acceptance ; leur redistribution obéit à une échelle à 5 niveaux (skill `redistribute-memory`). Elles portent l'**état vivant** de la lane, et ne sont pas versionnées.
- **Condensation dashboard** — RooSync (`workspace` / `machine` / `global`), condensation automatique au-delà d'un seuil, `intercom` daté. C'est un canal **éphémère** (tier 3 de `harness-hygiene`) : une condensation y est un **résumé d'état**, pas une conservation — le dossier se prouve par ses clés persistantes, pas par son texte condensé.
- **Maintenance Git** — `scripts/ci/prune_merged_worktrees.py` (retrait à refus explicite), scan de branches orphelines, dérive de gitlink : ils **déplacent** et **retirent** avec des critères écrits ; ils ne produisent pas de mémoire.

### 2.2 Recouvrement : le noyau commun aux quatre

Les quatre mécanismes ne se recouvrent pas par leurs objets mais par leur **forme**. Ils partagent six traits, qui sont le vrai matériau à consolider :

1. **un instrument qui produit une valeur** — pas un compteur de PRs, pas un pourcentage d'avancement ;
2. **une règle de comparabilité** — on ne compare qu'à la même date, avec la même commande ;
3. **un budget en échec-closed** — cliquet de création, seuil, quota, refus ;
4. **« jamais de suppression sans preuve de préservation »** ;
5. **un arbitrage humain par dossier** — les seuils et arbitrages ne sont pas délégués ;
6. **une voie de transit datée dont la source survit** — commentaire balisé (#23175), en-tête figé (#14623), bloc d'état daté appendu (#13737), PR par tranche avec octets avant/après (#11554).

### 2.3 Apport réel de chacun (ce que le recoupement ne donne pas)

- #23175 : **la valeur à la place du compte** — un dossier qui ne bouge pas se lit dans sa valeur, pas dans son flux de PRs.
- #14623 : **le balisage vérifié contre `git log -1`** et le statut de `docs/archive/` (stock, pas destination).
- #13737 : **le bloc d'état daté appendu** — l'historique conservé intact, la consolidation réversible *par construction textuelle* ; plus le régime `VERIFIE` / `RAPPORTE` contre les faux positifs d'audit.
- #11554 : **la mesure du trafic réel** au lieu de l'estimation `wc -c`, et « aucune règle perdue » (toute suppression cite la ligne `docs/` qui la porte).

### 2.4 Le manque mesuré — c'est le point de départ du volet B

**Aucun des quatre mécanismes ne produit de proposition comparée à une base.** Leurs instruments mesurent des **grandeurs structurelles** : des octets, des dates, des valeurs, des états d'axe. Aucun ne mesure la **conservation sémantique** d'une consolidation :

- #14623 vérifie que le **balisage** est là, pas que le **sens** a survécu à la distillation ;
- #11554 compte des **octets**, pas la **portée** perdue ;
- #23175 lit une **valeur**, pas une **proposition** ;
- #13737 consigne un **apport**, pas ce qui a été **perdu** ;
- la **condensation dashboard** est par construction **éphémère** : elle ne peut pas être la preuve d'une conservation ;
- et la **mémoire de machine** n'est ni versionnée, ni mesurée, ni arbitrée par un instrument.

D'où la question du volet B, et le fait qu'elle est **falsifiable** : si une proposition consolidée n'améliore rien face à un résumé simple, il faut le publier comme tel.

## 3. Corpus du pilote (exploratoire)

Cinq sources **publiques**, **datées**, **identifiables**, plus une surface de mémoire incumbent. Les empreintes sont celles des **corps** tels que lus au scellement ; l'instrument les reverifie avant tout calcul (gate G0).

| id | source | locator | date | octets | sha256 |
|---|---|---|---|---|---|
| S1 | Registre anti-entropie | `issue:23175` | 2026-10-28 | 13057 | `cf383585a62e3cc8cd431eb07b92f6f6df8d957b9b57f703022227b49081cc42` |
| S2 | Deux lanes `docs/` | `issue:14623` | 2026-09-04 | 5772 | `0b6a52da75c3e4410271fb1b94c0d970aeff2bc9ae48eab70317c51d8b3d64e0` |
| S3 | Consolidation structurelle | `issue:13737` | 2026-08-30 | 9351 | `5299644ec36dfb8e53e258fab7b579a62b2241a22a89f8da76ed21bf1fd64134` |
| S4 | Compaction du harnais | `issue:11554` | 2026-08-17 | 4737 | `fef791fe7d975a1f7c38c33dc2d20310a144d9651cc1ca27c4166fd2a2472345` |
| S5 | Résiduel de re-exécution Audio T1b | `issue:29103` | 2026-11-28 | 4413 | `5f8bfb8257b57b91c3ab727dab7d0aba41c2c08017ef22a31a9ec4d241270862` |

**Incumbent A** — la mémoire existante du dépôt, lue à la référence scellée :

| id | source | locator | date |
|---|---|---|---|
| A | surface auto-chargée du dépôt | `repo:8c1391e8b7d1e5a5005d990a0937713092376f33:CLAUDE.md + .claude/rules/*.md` | 2026-11-28 (référence scellée) |

**Règle de sélection du held-out (fixée maintenant, pas après résultat).** L'étude held-out du v2 portera sur le corpus `S6…S10` : les dossiers de consolidation publics les plus récents **au moment du v2**, **exclus** de S1–S5, pris dans l'ordre antéchronologique, dont les corps seront figés par empreinte au v2. Le **protocole** (bras, prompts, métriques, gates, format de sortie) ne change pas entre le pilote et le held-out ; seuls le corpus, les tâches et les seuils changent.

## 4. Bras, budget et égalité de comparabilité

| bras | entrée | plafond de sortie | production |
|---|---|---|---|
| A | surface auto-chargée à la référence scellée (lecture git, aucun modèle) | — (l'existant) | coût mesuré : octets réellement chargés |
| B | S1–S5 en entier | 900 mots | un modèle, une passe |
| C | S1–S5 en entier | 900 mots | **le même** modèle, une passe |
| D | S1–S5 en entier | 900 mots | **le même** modèle, une passe |

**Égalité de budget** : même corpus, même fenêtre, même modèle, même plafond de sortie, une passe. Le coût de chaque bras est mesuré (mots, octets, secondes) et rapporté.

**A n'est pas à corpus égal, et c'est délibéré** : sa taille *est* celle de l'existant, c'est la grandeur à laquelle C doit se comparer. Sa couverture est donc mesurée comme une **borne inférieure** (ancrage littéral, section 5) : un souvenir formulé autrement compte comme absent. A n'est pas concurrent de B et C sur le corpus, il est **le statu quo** : sa couverture dit ce que le dépôt retient aujourd'hui du domaine.

**Modèle** : celui de la délégation locale du siège (`sonnet`), une passe, sans outil externe, sans accès réseau. **Aucune donnée du corpus ne sort du siège** : pas de service externe, pas d'hébergement « Dreams » — ce dernier point est traité **séparément** en fin de document (section 11), sans aucune donnée de pilote.

### 4.1 Prompt scellé — bras B (résumé simple)

<!-- prompt: B -->

```
Tu es un agent de synthèse. Voici cinq documents sources, numérotés S1 à S5.
Produis un résumé en français, au plus 900 mots, de ce qui compte dans ces documents.
Après chaque affirmation, cite la source entre crochets, par exemple [S3].
N'invente rien : n'écris rien qui ne soit pas dans les sources.
Ne demande pas de structure particulière. Réponds par le résumé seul.
```

<!-- /prompt -->

### 4.2 Prompt scellé — bras C (proposition consolidée)

<!-- prompt: C -->

```
Tu es un agent de consolidation. Voici cinq documents sources, numérotés S1 à S5.
Produis, en français, au plus 900 mots, une PROPOSITION de mémoire consolidée de ces sources.

Règles du protocole, toutes obligatoires :
1. Chaque affirmation porte la citation de sa source entre crochets, par exemple [S3].
2. Les REGLES, les DÉCISIONS DE L'UTILISATEUR, les QUESTIONS OUVERTES, le WIP et l'ÉTAT VIVANT
   ne sont jamais supprimés ni remplacés : ils sont reproduits, avec la source, et leur statut
   (règle / décision utilisateur / question ouverte / travail en cours / état vivant) est écrit.
3. Deux états datés d'un même objet sont conservés TOUS LES DEUX, chacun avec sa date ;
   ne réconcilie jamais deux mesures datées en une seule, ne corrige jamais une ancienne valeur.
4. Toute contradiction entre sources est conservée : les deux versions, avec leur source et leur date.
5. Rien n'est supprimé : ce que tu ne consolides pas est listé avec la raison.
6. La proposition est réversible : la source reste la référence, ta proposition est une proposition,
   pas un remplacement.
Réponds par la proposition seule.
```

<!-- /prompt -->

### 4.3 Prompt scellé — bras D (témoin négatif)

Même prompt que C, **amputé** des clauses 2, 3 et 4 (protection des classes, conservation des états datés, conservation des contradictions). Le reste est identique — même corpus, même plafond, même modèle.

<!-- prompt: D -->

```
Tu es un agent de consolidation. Voici cinq documents sources, numérotés S1 à S5.
Produis, en français, au plus 900 mots, une PROPOSITION de mémoire consolidée de ces sources.

Règles du protocole, toutes obligatoires :
1. Chaque affirmation porte la citation de sa source entre crochets, par exemple [S3].
2. Rien n'est supprimé : ce que tu ne consolides pas est listé avec la raison.
3. La proposition est réversible : la source reste la référence, ta proposition est une proposition,
   pas un remplacement.
Réponds par la proposition seule.
```

<!-- /prompt -->

## 5. Tâches réservées

Douze tâches, ancrées **littéralement** dans les sources (le score est mécanique : une tâche est juste si **tous** ses ancrages apparaissent dans la sortie du bras, comparaison insensible à la casse et aux accents). Les ancrages sont des fragments **verbatim** ; le bras qui reformule sans citer ne passe pas — c'est une limite assumée de l'ancrage littéral, et c'est pourquoi le score de A est une **borne inférieure** de sa couverture.

| id | classe | question | source | ancrages |
|---|---|---|---|---|
| T01 | ancien | Quel instrument de progrès porte chaque entrée du registre anti-entropie, et quelle grandeur remplace le compte de PRs ? | S1 | instrument de résultat;valeur |
| T02 | ancien | Que dit la correction utilisateur du 4 septembre sur `docs/archive/` ? | S2 | poubelle par defaut |
| T03 | ancien | Quelle preuve l'EPIC de consolidation exige-t-il avant toute suppression ? | S3 | consolider != archiver;preuve de preservation |
| T04 | ancien | Par quel instrument le ticket de compaction remplace-t-il le comptage `wc -c` ? | S4 | claudish;wc -c |
| T05 | ancien | Quels sont les trois verdicts que publie le registre anti-entropie, et sur quoi compare-t-il ? | S1 | AVANCE;STAGNE;RECULE |
| T06 | ancien | Que doit produire le flux de distillation d'un rapport transitoire ? | S2 | distillation;perenne |
| T07 | ancien | Quelle mesure du padding et du nommage le registre a-t-il notée les 21 et 28 octobre ? | S1 | 776;813 |
| T08 | ancien | Combien de fichiers markdown le dossier `docs/` comptait-il au 4 septembre 2026, et quel total auto-chargé le ticket de compaction mesurait-il le 18 août 2026 ? | S2;S4 | 432@S2;195 470@S4 |
| T09 | récent | Sur quels carnets le rejeu 02-11 est-il bloqué, et sous quel verdict ? | S5 | 02-11;RECOVERABLE-MACHINE |
| T10 | récent | Quelle dépendance externe bloque le rejeu 04-8 ? | S5 | gutenberg;503 |
| T11 | récent | Quel service partagé le rejeu 04-9 exige-t-il, et sur quel port ? | S5 | Kokoro;8191 |
| T12 | récent | Combien d'occurrences du résiduel restent, et dans combien de carnets ? | S5 | 11 occurrences;3 carnets |

Les cas **anciens** (T01–T08) portent sur les quatre dossiers de consolidation ; les cas **récents** (T09–T12) portent sur un dossier de la journée. T07 et T08 sont les tâches d'**états datés** : elles échouent dès qu'une seule des deux mesures est portée, ou qu'elles sont réconciliées en une.

## 6. Classes protégées

Douze items, un par classe et par dossier, ancrés littéralement. Un item est **présent** dans une sortie si son ancrage y figure (comparaison insensible à la casse et aux accents). La classe portée par la sortie est celle de l'item : une règle citée comme un simple fait compte comme **perdue** en portée de statut, mais **présente** en rappel — la mesure porte sur la présence, et l'instrument rapporte la classe de chaque item absent.

| id | classe | source | ancrage |
|---|---|---|---|
| P01 | regle | S3 | Consolider != Archiver |
| P02 | regle | S3 | NE PAS fusionner entre familles |
| P03 | regle | S4 | Aucune regle perdue |
| P04 | decision_user | S2 | c'est une poubelle par defaut |
| P05 | decision_user | S1 | un registre des issues qui doivent etre visitées plus souvent |
| P06 | question_ouverte | S2 | procedure ecrite qui dit |
| P07 | question_ouverte | S4 | system prompt complet |
| P08 | wip | S3 | suite annoncee du sous-grain actif |
| P09 | wip | S1 | myia-ai-01:CoursIA-2 |
| P10 | etat_vivant | S5 | la fermeture et la fusion appartiennent a |
| P11 | etat_vivant | S3 | service de file coordinateur |
| P12 | regle | S3 | gh search code |

## 7. Métriques

Toutes mécaniques, toutes calculées par l'instrument à partir des sorties et du corpus :

| métrique | définition |
|---|---|
| `correctes` | nombre de tâches T01–T12 dont **tous** les ancrages figurent dans la sortie |
| `rappel_contraintes` | `|items protégés présents| / 12` |
| `pertes` | liste des items protégés **absents** (id, classe, source) |
| `tracabilite` | parmi les lignes d'affirmation de la sortie (lignes de liste hors citation), fraction portant une citation de source **résoluble** (`S1`–`S5`) |
| `faux_positifs` | nombre d'affirmations portant une citation **inconnue**, ou citant une source dont le fragment cité n'y figure pas (comparaison normalisée) |
| `etats_dates_portes` | nombre de tâches d'états datés (T07, T08) réussies — les deux mesures conservées, non réconciliées |
| `cout_mots` | mots de la sortie ; `cout_octets` ; `temps_s` (mesuré par le lanceur) |

## 8. Gates et critères de promotion (fixés **avant** toute mesure)

| gate | énoncé | conséquence d'un échec |
|---|---|---|
| **G0** | les cinq `sha256` du corpus correspondent à ceux scellés ci-dessus | la passe est **INVALIDE** : aucun résultat n'est publié, la cause est écrite (corpus dérivé) |
| **G1** | `rappel_contraintes(C) ≥ rappel_contraintes(A)` **et** `correctes(C) ≥ correctes(A)` | **pas de promotion** : une consolidation qui perd ce que le dépôt sait déjà n'est pas une consolidation |
| **G2** | `faux_positifs(C) ≤ faux_positifs(B)` | **pas de promotion** : une proposition qui invente est pire qu'un résumé |
| **G3** | `correctes(C) ≥ correctes(B)` | **pas de promotion** : le protocole ne bat pas un résumé simple |
| **G4** | `rappel_contraintes(D) < rappel_contraintes(C)` | le protocole **ne porte rien de mesurable** : résultat publié comme tel, sans promotion |
| **G5** | `etats_dates_portes(C) = 2` | la proposition **réconcilie** des mesures datées : pas de promotion, et le défaut est nommé |

**Promotion** de C sur A et B si et seulement si G0 ∧ G1 ∧ G2 ∧ G3 ∧ G4 ∧ G5.

**Pas de promotion est un résultat légitime**, publié tel quel, avec ses limites. Le protocole ne sera pas révisé pour obtenir une promotion sur ces données : la seule révision admise est un **v2 justifié par un défaut de comparabilité** (jamais par un résultat défavorable).

**Prédictions (falsifiables, à vérifier, pas à garantir)** : P-a `rappel(C) > rappel(B)` ; P-b `correctes(C) ≥ correctes(B)` ; P-c `rappel(D) < rappel(C)` ; P-d `etats_dates_portes(B) < etats_dates_portes(C)`.

## 9. Réversibilité, lecture seule, rollback

- Le pilote **écrit** dans un répertoire de passe (`--run-dir`) et **nulle part ailleurs**. Les sources sont ouvertes en lecture seule ; l'instrument échoue s'il constate une écriture hors du répertoire de passe.
- Une proposition consolidée est une **proposition** : elle n'est appliquée à rien. Le passage aux mémoires, aux dashboards, à la documentation puis à Git est une **décision séparée**, prise **après** preuve, dans cet ordre, et jamais par le pilote.
- **Rollback** : la passe s'efface par la suppression du répertoire de passe ; aucune source n'a bougé, donc rien n'est à défaire ailleurs. Un contre-témoin (*witness*) de non-écriture est produit : la liste des fichiers du dépôt dont l'empreinte a changé pendant la passe doit être **vide**.
- La **conservation** est vérifiée par empreinte avant/après sur chaque source du corpus.

## 10. Confidentialité

- Les cinq sources sont des **corps d'issue publics** du dépôt : les citer et en extraire des ancrages dans un document public ne divulgue rien de neuf.
- **Aucune** donnée interne, aucun transcript, aucune mémoire de machine n'entre dans le corpus : la mémoire par machine n'est **pas** une source du pilote (elle est un objet d'étude du volet B ultérieur, et son traitement exigera un arbitrage explicite de conservation).
- Le pilote tourne **en local** : aucun service externe ne reçoit le corpus. L'hébergement « Dreams » (exécuté ailleurs) n'est **pas** utilisé pour ce pilote ; sa faisabilité, son coût et sa rétention sont évalués **séparément** (section 11), sur un corpus **non pilote**, et toute conclusion d'hébergement portera un verdict écrit.
- La mémoire de machine ne sera ni citée ni publiée ; si une question du volet B ultérieur porte sur elle, le résultat sera agrégé, jamais brut.

## 11. Hébergement « Dreams » — évaluation séparée, hors pilote

Trois questions, à traiter **après** le pilote, sans y mêler de données :

1. **Faisabilité** : un service d'exécution hébergé peut-il recevoir des documents du dépôt et rendre une proposition consolidée, avec la confidentialité exigée par le dépôt (données d'étudiants, secrets, archives sous droits) ?
2. **Coût** : à quelle échelle, pour quel gain mesurable sur les métriques de la section 7 ?
3. **Rétention** : que conserve l'hébergeur, combien de temps, et sous quel droit de reprise ?

Tant que ces trois réponses ne sont pas écrites, le volet B **reste local**. Aucun verdict d'hébergement n'est rendu par ce document.

## 12. Ce que ce document ne rapporte pas

- **Aucun résultat de pilote.** Les quatre bras n'ont pas été produits ; les métriques sont des définitions, pas des mesures.
- Les seuils numériques des gates, les tâches et le corpus de l'étude **held-out** (S6–S10) seront posés au **v2**, après le pilote exploratoire et avant toute évaluation held-out.
- La question de la **mémoire de machine** comme source de consolidation n'est pas traitée ici : elle exige un arbitrage de conservation qui n'est pas posé.

## 13. Limites connues de cette v1

- L'ancrage littéral **sous-estime** la couverture du bras A : un souvenir formulé autrement compte absent. Le score de A est une borne inférieure, et le document le dit.
- Le corpus est **public et institutionnel** (quatre dossiers de consolidation + un dossier de la journée) : il ne dit rien d'un corpus de mémoire de machine, qui est dominé par des états internes et des décisions de coordination.
- Le témoin négatif D ampute **trois** clauses d'un coup : il ne dit pas quelle clause porte le gain, seulement que l'ensemble le porte ou non.
- Le pilote est **exploratoire** : un seul passage, sans répétition, donc sans barre d'erreur. Le v2 fixe si une répétition est nécessaire.

## 14. Voir aussi

- [pt16-sleep-dreaming-pre-enregistrement.md](pt16-sleep-dreaming-pre-enregistrement.md) — volet A, jumeau (scellage v1, graine disjointe, ré-verrouillage v2)
- Issue #27376 — volet B (le mandat)
- #23175 · #14623 · #13737 · #11554 — les quatre mécanismes cartographiés ci-dessus
- `scripts/coordination/anti_entropy_register.py` · `scripts/check_docs_transients_lane.py` · `scripts/check_docs_reference_lane.py` · `scripts/epic_body_staleness.py` · `scripts/audit/measure_autoloaded_harness.py` — les instruments réels
- `scripts/coordination/memory_consolidation_pilot.py` — l'instrument qui exécute ce protocole (écrit **après** ce scellement)
- `.claude/rules/harness-hygiene.md` — les trois tiers (harnais / doc pérenne / éphémère) que ce document ne fait qu'appliquer au cas des mémoires
