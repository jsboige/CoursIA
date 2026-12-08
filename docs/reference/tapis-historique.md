# Le tapis : analyse de tout l'historique et proposition de consolidation

> REFERENCE — vivante — dernière révision 2026-12-07

Rédigé le 2026-11-30 par un sous-agent Opus de `myia-ai-01:CoursIA`, sur mandat du mainteneur du 30/11 (08:27Z). Mise en œuvre suivie par l'issue #29540.

**Pourquoi ce document existe** : le tapis a connu une vingtaine de versions, et chacune a corrigé le symptôme du jour sans relire les précédentes. Toute retouche du tapis commence par la lecture des sections A et B. Une PR qui change ce qui compte comme service, ou l'ordre de tirage, cite le mode d'échec qu'elle évite.

Convention de preuve, sur chaque affirmation :
- **VÉRIFIÉ** : commande, SHA, numéro de PR ou fichier:ligne cités ;
- **RAPPORTÉ** : tiré d'une fiche mémoire du coordinateur ou d'un commentaire, avec sa source ;
- **SUPPOSÉ** : hypothèse ou modèle.

Les mesures datent du 30/11. Elles ont été produites par des scripts de travail hors dépôt (extraction des PR fusionnées depuis le 20/10, des PR ouvertes, de l'arbre des issues et du Projet 73), dont le prototype `tapis_echeance.py`. Les chiffres valent pour cette date et ne se mettent pas à jour.

---

## 0. Ce qu'il faut retenir

1. **Le souhait n'a pas changé depuis juin.** Il tient en une phrase : servir chaque issue à intervalle régulier, en commençant par celle qui attend une PR depuis le plus longtemps, avec une légère priorité aux anciennes et à la consolidation, et sans monoculture.
2. **L'erreur qui revient n'est pas l'ordre, c'est la définition du « service ».** Neuf versions ont tour à tour compté comme service un commit qui cite l'issue, une PR qui la cite, un claim, la création d'une sous-issue, un marqueur, un fichier de tirage ou une référence croisée de la timeline. Le mainteneur a tranché le 18/11 : « le seul vrai marqueur, c'est la PR ». La même erreur est pourtant revenue le 28/11 (#29014) puis le 30/11 (#29509, premier commit). Cause : chaque nouveau module redéfinit le service chez lui, et aucun test ne fige la définition.
3. **La capacité suffit pour une visite hebdomadaire, c'est la répartition qui manque** (VÉRIFIÉ, section C) :
   - la flotte fusionne environ 116 PR effectives par jour ;
   - le pool compte 420 issues actives non retenues ;
   - une semaine demande environ 60 issues distinctes avancées par jour ;
   - or, sur les 7 derniers jours, 229 fusions sont tombées sur des issues déjà avancées dans la semaine, pendant que 85 issues étaient échues.
4. **La tête du tapis attend la coordination, pas les workers.** Sur les 40 premières issues de la file (prototype) :
   - 17 sont des EPIC à découper ;
   - 6 ont une PR ouverte à finir ;
   - 9 sont tenues par le claim d'une autre lane ;
   - 7 sont gelées par une remise de main de moins de 3 jours ;
   - une seule est libre pour un worker.

   Un tapis qui ne distribue que des grains de worker saute sa propre tête : les plus vieilles issues vieillissent indéfiniment.
5. **La proposition** : une seule clé, l'échéance (dernière PR effective fusionnée + cadence, ou date explicite du tampon). Tout ce qui arrive en tête est servi ou reçoit une action nommée, et l'anti-monoculture est un invariant de tirage, pas un poids. Le levier recommandé est un marqueur `[TAMPON]` sur l'issue, lisible et inscriptible par les trois sièges de coordination.

---

## A. Chronologie de toutes les versions

Colonne « Échec mesuré » : RAPPORTÉ sauf mention contraire ; la source est la fiche mémoire indiquée. Commits et PR : VÉRIFIÉS (`git log -1 <sha>`).

| Date | PR / commit | Règle de la version | Demande du mainteneur à l'origine | Échec mesuré |
|---|---|---|---|---|
| 26-28/06 | (avant le dépôt actuel du picker) | dispatch par le coordinateur, diversité « cosmétique » | diversité réelle, issues anciennes (fiches `diversity-backlog-aged-issues`, `feedback-dispatch-diversity-not-cosmetic-mermaid`) | monoculture Mermaid (#4212) ; le service était compté sur les références de commits |
| 20/07, 09/08 | — | « loterie de substance » au provisioning | ne pas tirer toujours les mêmes séries (`feedback-substance-lottery-provisioning`) | concentration des gardes CI le 20/07 |
| 14/08 | 13a25d22232 (#10853) | picker aléatoire à 3 urnes | défaire la troncature du pool | une loterie n'assure aucune régularité, et sa variance est structurelle |
| 20/08 | b6678d1765f (#11880) | le tirage devient la voie normale, avec un facteur de délaissement | servir les délaissées | le poids ne garantit rien ; le corps des EPIC devenu faux reste remonté (#11900) |
| 17-21/09 | — | audit du gisement | — | « la concentration vient du provisioning, pas du tirage » (`service-concentration-comes-from-provisioning-not-the-draw`) |
| 02/10 | 255cd0e7b1b (#18836) | **`--belt`** : servir par date de dernière visite, sans loterie ni refus | « un tapis roulant, pas une loterie » (`issue-service-is-a-conveyor-belt-not-a-lottery`) | 11 tests verts mais écart 0,0 j et même tête pour 3 lanes ; « visite » = dernière PR fusionnée **qui cite** l'issue (proxy n°1) |
| 04/10 | — | urne de clôture | « le tapis sert, l'urne ferme » (`the-belt-serves-but-the-urn-closes`) | 228 issues en urne le 04/10, 268 le 12/10 |
| 08/10 | 5332657ab11 (#19786) | plafond de service à 1/3 | équilibre validé par le mainteneur | le plafond est mesuré sur les **tirages**, pas sur les fusions |
| 12/10 | (#19147) | visite = max(fusion, dernier `[CLAIMED]`, création de sous-issue) | « la flotte ne produit plus... encore moins des vieilles issues » (journal 12/10) | proxy n°2 : un claim et la création d'une sous-issue rajeunissent la clé |
| 17/10 | 1853debe3fc (#19492) | tirage central par le coordinateur, `belt_queues record` | — | dépend d'ai-01 : sauté quand le coordinateur est saturé (21-22/11) |
| 25/10 | 4397b5351c7 (#22504) | classe consolidation et plafond hebdomadaire des EPIC | « nos issues de consolidation ne sont visitées que péniblement une fois par semaine » ; « plusieurs fois par semaine » (journal 25/10 12:03Z et 12:10Z) | 26/10 : passe de 12 min, 9 % du pool examiné (47/512), 8 consolidations exclues par « MERGEE < 90 j » (`consolidation-first-on-the-belt`) |
| 26-28/10 | 8f90d5920ca, b358e6d160c (#22639, #23185) | budget de création, garde de provenance | « plus de 2 minutes, un vrai défaut de conception » ; « machine à gaz trop lente » ; « traiter les issues dans l'ordre du tapis... prio consolidation » (26/10, 27/10, 28/10) | lenteur et filtres empilés |
| 07-08/11 | 3c98e79cb76 (#24826), bbe49010a5b (#25104) | claims lus en local ; bandit de récompense de fermeture et prior de consolidation | « contrôler (à nouveau) les prio du tapis » (07/11) | 16 PR sur 67 issues de la file assignée ; 0 consolidation sur 50 tirages ; famille `null` 50/50, bandit inerte (`belt-must-reward-closure-2026-11-07`) |
| 13/11 | 33e32bfb65b (#26372) | « tapis rapide » + `gh_bulk` | « plusieurs grains à chaque session... grande variété, légère priorité vieilles epics et consolidation » (13/11) | 382 s à froid, 53 candidats pour 8 servis, 42 % du temps passé sur les claims (`belt-thin-path-and-debt-mandate-2026-11-13`) |
| 15-16/11 | b09f1a0d267 (#26528), 0d4a459ebec (#26909) | parking des EPIC Origami, hors flotte | « le tapis met 5 minutes... plus de 10 fois » ; « **Toute issue doit être visitée au moins une fois avant qu'une autre le soit deux fois... Les issues récentes ne devraient pas recevoir plus de visites que les anciennes** » (16/11 08:09Z et 13:22Z) | 47 s mais 10 servables sur 409 ; les récentes reçoivent 1,1 visite à moins de 7 j contre 6,2 entre 30 et 90 j (`issue-visit-balancing-2026-11-16`) |
| 17/11 | 3aefe0e19e2 (#26952) | `tapis_equilibre` : le tour avant l'ancienneté | « plus de 20k loc de picker » (17/11) | 4 % servis (16/400) ; 140 PR sur 157 attendaient l'APPROVE (`production-collapse-diagnosis-2026-11-17`) |
| 18/11 | b83c2e59027 (#27225) | rotation universelle sur métadonnées | « **le seul vrai marqueur, c'est la PR** » ; « On ne veut plus d'issues orphelines » (18/11 22:58Z, 22:59Z) | — |
| 19/11 | — | — | #27338 « visitée 7 fois... tout l'inverse de ce que je veux » ; « **Si une issue hub reçoit dans une issue enfant une PR, ça compte également** » ; « visiter chaque issue et donc chaque Epic au moins une fois par semaine » ; « Ca c'est ton job » (19/11 14:57Z-15:57Z) | 8 PR sur #27338 le jour de sa création, dont 7 de la même lane |
| 20/11 | 4f2e4b96321 (#27593), 594360e8b70 (#27320) | `visit_coverage` ; « le classement distingue un grain d'une citation Git » | « toutes les issues sont visitées et avancées... tests unitaires et organes » (20/11) | **première correction** : une citation n'est plus un service. Mais le service devient le « grain » = marqueur nominatif, donc un claim (proxy n°3). `visit_coverage.avancee` compte `[DELIVERED]` ou un commit cité (VÉRIFIÉ, `scripts/coordination/visit_coverage.py:124-151`) |
| 21/11 | 078f97f3491 (#27242) | bascule : classement sur métadonnées, qualification sur fil complet | — | 29 servables sur 475, dont 28 EPIC ; le tirage central s'effondre (`supply-collapse-draws-and-leaves-2026-11-21`) |
| 22/11 | (#28114, #28115) | contrat I1-I7 : file sans fin, repli chronologique | « Bérésina » ; « piocher les issues anciennes prioritairement... Si ça ne fonctionne pas, alors on mettra les nouvelles issues en fin de tapis » (22/11) | 73 des 360 tirages tombaient sur des Rust en pause ; 80 tirés, 50 claims refusés ; 85 specs Rust en 3 jours (`origami-unfold-not-flood-2026-11-22`) |
| 23/11 | 6255bd92c73 (#28022), 85c08f39c90 (#27766), 9bbdb99d839 (#28137) | ordre d'âge ; pause `attend: #N` ; contrat I1-I7 en tests | — | le contrat couvre la vivacité et la vitesse, **pas l'équité** (VÉRIFIÉ : tests I1-I7, `scripts/tests/test_picker_contract_28114.py:183-530`) |
| 24/11 | 417030b149f, 9e99435ebec (#27902, #28096) | — | « issues en souffrance (issues sans PR récentes) » (24/11 22:42Z) | création tombée de 131-153 à 77 PR/jour ; 11 ports C# sur 12 gelés par la remise de main de moins de 3 j ; 5 livraisons sur 10 jugées « sur main » à tort (`dead-grains-and-release-freeze-starve-workers`) |
| 26-27/11 | 7ba0ebbbaf8 (#28345), fc5cae7280c (#28440) | qualification avant service ; « un échec d'outil ne gèle que la lane » | — | 26/11 : 558 ouvertes, 76 servables, 482 exclusions dures (#28768) |
| 28/11 | 631337575d4 (#29014) | **`tapis_simple`** : une seule règle d'ordre, la date du dernier grain | « près d'une PR par jour de tentative de modification du tapis » ; « un flag manuel qui confirme quand une issue a reçu un grain et doit repartir à la queue » ; « des champs de type date » ; « fréquences conservatrices... au-delà d'une semaine » (28/11 09:19Z, 09:34Z, 09:45Z) | proxy n°4 : un grain = `[CLAIMED]`, `[DELIVERED]`, `servi` manuel ou fichier `draw-*.json` (fiche `belt-simple-explicit-schedule-2026-11-28`, `.claude/skills/coordinate/SKILL.md:75-83`) ; 526 ouvertes, 91 candidates, 4 servies |
| 29/11 | 0e304330445 (#27393) | `tapis_cle` : « une voix par issue, la date de la dernière PR qui couvre » | — | **deuxième correction** : la clé redevient une PR (lien canonique, `scripts/coordination/tapis_cle.py:1-30`), mais seulement dans la voie lourde `tapis_rapide`. La voie simple de #29014 garde les claims. 167 tirages non avancés (32 %) |
| 30/11 | 69d37788e0b (#29509 v1) | dernière PR qui **référence** l'issue (`timelineItems CROSS_REFERENCED/CONNECTED`), les issues sans PR d'abord | « la plus vieille issue qui n'a pas reçu une PR, ça fait au moins 30 fois » (06:57Z) | proxy n°5 (références) et biais de récence : les 54 issues « sans PR » de tête dataient toutes du 27/11 ou après (résumé du cycle c0201) |
| 30/11 | 6ff4e2ca439 (#29509 v3, ouverte) | dernière PR effective **fusionnée** (`#N` au titre, `Closes/Fixes/Resolves/Part of #N`, `closingIssuesReferences`), sinon la création ; même jour : consolidation puis la plus ancienne ; retenue : le tampon | « dernière PR effective la plus ancienne... pas juste une référence calculée... à poids égal, les plus anciennes et la consolidation » (07:52Z) | la clé est conforme. Il manque : la garantie, l'anti-monoculture, le traitement des têtes bloquées, la propagation vers le hub, et un levier lisible par toute l'équipe |

**Volume** (VÉRIFIÉ) :
- les modules `scripts/coordination/tapis_*.py`, avec `belt_*`, `visit_coverage.py`, `pick_idle_grain.py`, et leurs fichiers de tests : les comptes se relisent par `ls` et `wc -l` sur ces chemins, et les commits par `git log --oneline` (comptes du 30/11 dans l'analyse de #29540) ;
- **aucun fichier supprimé** (`git log --diff-filter=D` sur ces chemins : vide).

---

## B. Catalogue des modes d'échec

| # | Mode d'échec | Occurrences datées | Invariant qui l'empêche |
|---|---|---|---|
| B1 | **Proxy de service** : compter comme service autre chose qu'une PR effective fusionnée | 28/06 (commits) · 02/10 (PR qui cite) · 12/10 (claim, création de sous-issue) · 20/11 (grain = marqueur) · 28/11 (claim, tirage, `servi`) · 30/11 (référence de timeline) · encore sur `main` : `visit_coverage.avancee` (`[DELIVERED]` ou commit) | **S1** : une seule fonction `pr_effective`, dans un seul module, importée par tous les organes, avec des tests négatifs (claim, tirage, mention, référence croisée, PR ouverte, `[DELIVERED]`, `[CLAIMED-AMEND]` et tampon ne rajeunissent jamais la clé) |
| B2 | **Biais de récence** : une bande « jamais servie » placée devant, ou des issues neuves servies en rafale | 16/11 (récentes vs anciennes) · 19/11 (#27338, 7 visites le jour de sa création) · 22/11 (Rust, 85 specs) · 30/11 v1 (54 têtes de moins de 3 j) | **S2** : une issue jamais servie vieillit depuis sa création comme les autres (échéance = création + cadence) ; aucune bande prioritaire « jamais servie » |
| B3 | **Filtres et poids empilés** qui vident le pool servable | 26/10 (9 % examiné) · 07/11 (bandit inerte) · 17/11 (4 % servi) · 21/11 (29/475) · 26/11 (76/558) · 28/11 (91 puis 4) | **S3** : aucune exclusion hors retenue explicite (tampon, pause) et urne ; une tête bloquée reçoit une action, jamais une exclusion |
| B4 | **Gel par remise de main** : RELACHEE gèle 3 j pour **toutes** les lanes | 24/11 (11/12 ports C#) · 30/11 (15/60 têtes, VÉRIFIÉ `claims60.json`) ; règle VÉRIFIÉE `scripts/coordination/tapis_attente.py:7-9` (« quelle que soit la lane ») — **règle RETIRÉE le 30/11 (#27726)** : une remise de main **sans** condition ne gèle plus rien (mesure : 5 issues réelles, `RELACHEE` avant, aucune écartée après) | **S4** : superseded — une remise de main sans condition ne gèle plus la flotte ; une remise **avec** `attend:` est une pause, sans délai |
| B5 | **Claims sans PR** qui tiennent la tête | 30/11 : sur les 60 premières, 33 claims d'une autre lane (`exit 2`), 19 autres refus, 6 libres (VÉRIFIÉ `claims60.json`) ; 30/11 : `ai-01:CoursIA-2` 28 claims pour 4 PR en 12 h (RAPPORTÉ, `claims-without-progress-relance-2026-11-30`) | **S5** : claim de plus de 2 cycles sans PR, relance au porteur ; un cycle plus tard sans réponse, levée par la coordination avec branche de reprise |
| B6 | **Monoculture nourrie hors tapis** : files profondes et lots d'APPROVE | 26/06 Mermaid · 20/07 gardes · 25/10 Serre · 07/11 Chaînes · 22/11 Rust · 28-30/11 #13410 : 17, 32 et 24 fusions effectives par jour, soit 11 %, 20 % et 32 % (VÉRIFIÉ `capacity.out`) | **S6** : aucune file profonde hors tirage, sauf flux déclaré et plafonné ; alarme de concentration sur les fusions |
| B7 | **Grains morts** servis aux workers : EPIC, harnais, livrés | 21/11 (28 EPIC sur 29 servables) · 24/11 · aujourd'hui 95 conteneurs sur 420 actives (VÉRIFIÉ) | **S7** : un conteneur échu va à l'adjoint (« découper une fille »), jamais dans la file d'un worker |
| B8 | **Lenteur** et budget de qualification | 26/10 (12 min) · 13/11 (382 s) · 16/11 (5 min, « plus de 10 fois ») | I6 (< 60 s), cache local, aucune lecture `gh` par item |
| B9 | **Dépendance au coordinateur** | 21-22/11, tirage central sauté | I3 : la file se calcule sans artefact d'ai-01 |
| B10 | **Accumulation sans retrait**, « édition myope » | aucun module supprimé sur la période, un volume qui ne fait que croître (VÉRIFIÉ, commandes du paragraphe « Volume ») ; « près d'une PR par jour » (28/11) | **S10** : chaque mandat devient un test de contrat nommé par sa date, dans un seul fichier ; une PR d'ordre montre le rejeu comparé ; une tranche de consolidation retire chaque module remplacé, avec preuve |
| B11 | **Couverture mesurée sur les tirages**, pas sur les fusions | 08/10 (plafond 1/3 sur tirages) · `visit_coverage` (marqueurs et commits) | **S1** appliqué aux métriques : la couverture ne lit que les PR effectives fusionnées |
| B12 | **Urne qui ne se vide pas** : label permanent | 228 (04/10) · 268 (12/10) · 211 (21/11) · 77 aujourd'hui (VÉRIFIÉ) ; **120 fusions effectives en 7 jours sur des issues `candidate-delivered`** (VÉRIFIÉ `capacity.out`, C.7) | **S12** : une fusion effective sur une issue de l'urne la renvoie au tapis, ou l'urne la ferme dans le cycle |
| B13 | **Levier illisible** : Projet 73 privé | 25 dates posées, aucune cadence (VÉRIFIÉ `p73.json`) ; jeton `myia-ai-01` : lecture impossible (RAPPORTÉ, sortie de #29509 « ILLISIBLE ») ; scope `project` présent sur le jeton `jsboige` d'ai-01 (VÉRIFIÉ `gh auth status`), inconnu sur po-2025 et po-2028 | **S13** : un seul levier, lisible et inscriptible par les trois sièges de coordination et par l'organe qui tire |
| B14 | **Tête qui attend un rôle et non un worker** | prototype du 30/11 : 39 des 40 premières demandent une action de coordination (section E) | **S14** : la tête est une file d'actions par rôle (worker, adjoint, revue, relance), pas une liste de grains de worker |

**Cause commune** (diagnostic SUPPOSÉ, appuyé par B1 et B10) : chaque version corrige le symptôme du jour dans un module neuf. Aucun test ne protège les mandats précédents. Le contrat I1-I7 du 22/11 protège la vivacité (I1-I4) et la vitesse (I6) ; il ne dit rien de l'équité : ni du « une fois avant deux » du 16/11, ni du « seul vrai marqueur, c'est la PR » du 18/11, ni du « l'enfant compte pour le hub » du 19/11, ni du « les anciennes d'abord » du 22/11. Ces quatre mandats ont donc pu se perdre sans qu'aucun test ne rougisse.

---

## C. Arithmétique de capacité

Source : script de capacité hors dépôt, sur les PR fusionnées depuis le 20/10 (VÉRIFIÉ). Une PR effective est une PR fusionnée qui cible au moins une issue : `#N` au titre, `Closes|Fixes|Resolves|Part of #N` au corps, ou `closingIssuesReferences`.

### C.1 Production par semaine

| Semaine | Fusions | Effectives | /jour | Issues distinctes avancées | dont encore ouvertes aujourd'hui |
|---|---|---|---|---|---|
| 02-08/11 | 876 | 816 | 117 | 492 | 97 |
| 09-15/11 | 1 088 | 967 | 138 | 539 | 135 |
| 16-22/11 | 727 | 671 | 96 | 500 | 153 |
| 23-29/11 | 868 | 810 | 116 | 590 | 244 |

Créations et fermetures d'issues par semaine (VÉRIFIÉ, recherche GitHub `created:`/`closed:`) : 262/388, 346/433, 483/387, 351/351. Le pool se renouvelle en environ 1,3 semaine : 192 des 440 actives ont moins de 7 jours.

### C.2 Concentration quotidienne

Part des citations effectives captée par les issues les plus servies du jour :

| | top 1 | top 3 | top 10 |
|---|---|---|---|
| Médiane sur 28 jours | 7 % | 15 % | 28 % |
| 28/11 (tête #13410 ×17) | 11 % | 19 % | 28 % |
| 29/11 (tête #13410 ×32) | 20 % | 25 % | 34 % |
| 30/11 jusqu'à 09:00Z (tête #13410 ×24) | 32 % | 37 % | 49 % |

Sur les dernières 24 h hors producteurs bonus : top 1 = 24 % (#13410 : 41 fusions).

Sur 28 jours, les têtes sont #13410 (119), #19297 (96), #3973 (82), #20250 (57) et #19451 (40).

### C.3 État du pool aujourd'hui

- **Composition** : 546 ouvertes, dont 77 en urne, 29 en pause et 20 retenues par tampon. Il reste **420 actives non retenues**, dont 95 conteneurs et 34 consolidations.
- **Avancées** (au moins une PR effective) : 211 en moins de 7 jours, 242 en moins de 14 jours, 266 en moins de 28 jours.
- **Échues** (échéance = dernière PR ou création + 7 j, dépassée) : **85**, dont 33 conteneurs. Retard médian 6 j, retard maximal 97 j (#11556, dernière PR #11565 le 18/08).
- **Jamais servies** :
  - 146 au total, d'âge médian 1 j : ce sont surtout des créations récentes ;
  - 17 ont 7 jours ou plus ;
  - la plus vieille a 87 j.
- **Âge et service** : PR effectives sur 28 j par tranche d'âge (actives) :

  | Âge de l'issue | Issues | PR effectives par issue | Issues touchées au moins une fois |
  |---|---|---|---|
  | 90 j et plus | 39 | 7,1 | 33 |
  | 30-89 j | 97 | 6,8 | 87 |
  | 7-29 j | 112 | 4,4 | 93 |
  | moins de 7 j | 192 | 0,5 | 66 |

  **En moyenne, les vieilles issues ne sont pas affamées.** La souffrance est concentrée sur une queue : les EPIC, les claims bloqués et les remises de main.
- **Répétitions** : sur 7 jours, 437 citations effectives sont tombées sur les actives, mais elles ne couvrent que 208 issues distinctes : **229 sont des répétitions**. 120 autres citations sont tombées sur des issues de l'urne, 322 sur des issues fermées depuis (ou sur des numéros de PR cités au titre).
- **Propagation enfant → parent** : elle ne change presque rien aujourd'hui (+2 issues avancées en 7 jours). Seules 20 issues ouvertes ont des sous-issues GitHub ; les PR d'EPIC citent déjà directement le hub par `Part of #N`.

### C.4 Période de revisite garantissable

- **Demande** : 420 actives non retenues, à avancer chacune une fois par semaine, soit **60 issues distinctes par jour**.
- **Offre mesurée** : environ 116 PR effectives par jour ; environ 104 issues distinctes par jour (médiane sur 28 j, toutes issues confondues) ; 500 à 590 issues distinctes par semaine.
- **Écart** : aujourd'hui, seules environ 30 issues actives distinctes sont avancées par jour (211 sur 7 jours). Les 229 répétitions hebdomadaires suffiraient, à elles seules, à couvrir les 85 échues plus de deux fois.

Simulation (modèle **SUPPOSÉ** : `tapis_echeance.py --simuler`, 50 créations et 50 fermetures par jour, service dans l'ordre de l'échéance, une part de la tête sautée chaque jour) :

| Avancées distinctes/jour | 0 % de tête bloquée | 30 % bloquée | 60 % bloquée |
|---|---|---|---|
| 40 | max 10 j | 16 j | 18 j |
| **63** | **6 j** | **10 j** | 15 j |
| 80 | 5 j | 10 j | 15 j |
| 104 | 4 j | 9 j | 14 j |

**Chiffre retenu** :
- **7 jours garantissables, à deux conditions** : au moins 63 issues échues distinctes avancées par jour, soit environ 55 % des PR effectives actuelles ; et au plus 30 % de la tête bloquée.
- Au-delà de 30 % de tête bloquée, la garantie tombe à 10-15 jours, **quelle que soit la production**. Le levier décisif n'est donc pas le volume mais le déblocage des têtes (claims, remises de main, EPIC à découper, PR à finir).
- Plancher théorique, avec un service parfaitement réparti : environ 4 jours (420/104).

---

## D. Le mécanisme consolidé

### D.1 Ce qui compte comme avancée (S1)

**Avancée = une PR effective fusionnée**, c'est-à-dire :
- `#N` dans le titre (forme `Type(portée,#N)`) ;
- `Closes`, `Fixes`, `Resolves` ou `Part of #N` dans le corps ;
- ou `closingIssuesReferences`.

Ce n'est pas une avancée : un claim, un tirage, une file profonde, une mention, une référence de timeline, une PR ouverte, un `[DELIVERED]`, un `[CLAIMED-AMEND]`, un tampon. Une PR sur une sous-issue avance aussi son parent (mandat du 19/11), et **seulement** lui.

Cas limite mesuré : `See #N`. 53 des 943 PR fusionnées depuis le 23/11 portent un `See #N` vers une issue ouverte qu'elles ne ciblent pas autrement (VÉRIFIÉ). La règle de #29509 ne le compte pas, alors que `git-workflow.md` en fait la forme de la livraison partielle. Voir la question G7.

Une seule implémentation : la fonction `cibles_de_pr` de #29509, sortie dans un module `service_effectif.py` et importée par le tapis, la couverture, l'organe des claims et `belt_queues`.

### D.2 La clé : l'échéance

```
base      = date de la dernière PR effective de l'issue ou d'une de ses filles, sinon la création
cadence   = celle du tampon, sinon 7 jours (moins de 7 seulement pour la consolidation)
échéance  = max(tampon.prochain, base + cadence)
retenue   = tampon.prochain dans le futur, label pause, ou attend: #N / Q<id> non levé
ordre     = échéance (jour) croissante ; même jour : consolidation, puis création la plus ancienne, puis numéro
```

- **Sans tampon**, cet ordre est **exactement** celui de #29509 v3 (cadence uniforme). La différence avec #29509 tient aux sections D.4 à D.6, pas à la clé.
- **« En souffrance »** = échéance dépassée.
- **Le tampon déplace l'échéance ; il ne compte jamais comme avancée.** C'est la différence avec le `servi` manuel de #29014, qui rajeunissait la clé.

### D.3 Le levier de fréquence (S13)

| Support | Lisible par tous | Inscriptible par les 3 sièges | Date et motif | Auteur et historique | Coût de lecture | Verdict |
|---|---|---|---|---|---|---|
| Label | oui | oui | non (binaire) | non | nul (liste d'issues) | insuffisant : ni date ni cadence |
| **Marqueur `[TAMPON]` dans le fil de l'issue** | oui, public | oui, dès aujourd'hui, sur tout siège | oui | oui (`createdAt` serveur, lane) | lecture des fils ; cache par `updatedAt` | **recommandé** |
| Champs du Projet 73 | non : privé, `myia-ai-01` ne lit pas | ai-01 oui (scope `project` VÉRIFIÉ) ; po-2025 et po-2028 non mesurés (scope par défaut de `gh` sans `project`, SUPPOSÉ) | oui | non (qui l'a posé, pourquoi ?) | 1 requête | à garder seulement si G1 = a |

**Forme proposée**, une ligne, même grammaire que les claims, le dernier `[TAMPON]` faisant foi :

```
[TAMPON] lane <machine:workspace> -- prochain: 2026-12-07 ; cadence: 7 ; motif: <une phrase>
[TAMPON] lane <machine:workspace> -- attend: #28765 ; motif: <une phrase>
[TAMPON] lane <machine:workspace> -- retire
```

**Qui pose le tampon** : seules les lanes `myia-ai-01:CoursIA`, `myia-po-2025:CoursIA-2` et `myia-po-2028:CoursIA-3` (liste blanche dans le parseur). Le `[TAMPON]` d'une autre lane est lu, signalé « non autorisé », et ignoré.

**Écriture par siège** : tous les sièges passent par `tapis_simple.py planifier`, qui poste le marqueur avec `gh issue comment N --body-file` (forme sûre de `gh-posting-hygiene.md`) puis relit le corps publié.
- ai-01 : jetons `myia-ai-01` ou `jsboige` ;
- adjoint po-2025 et secrétaire po-2028 : leur jeton de lane, déjà autorisé à commenter.

**Migration** : les 25 dates du Projet 73 deviennent 25 marqueurs. Le Projet cesse alors d'être un état ; on le supprime, ou il devient une vue régénérée (jamais deux listes). L'organe est `tapis_simple.py migrer --lane <siège>` : séchage par défaut, `--poser` pour poster, `--vider-projet` pour retirer ensuite la date du Projet, une fois le marqueur posé et relu. Une issue dont le fil porte déjà un tampon est passée : le marqueur fait foi sur le Projet. `--vider-projet` ne s'emploie que lorsque le tirage de `main` lit les tampons : avant cela, vider le Projet retire la retenue.

**Modulations** :
- **cadence longue** (14 ou 21 j), pour un EPIC lent ;
- **cadence courte**, à partir de 2 j, pour la consolidation et les sujets « sur le feu » : #28765 et sa famille de structuration, de renommage au canon et de sous-séries figées ;
- **date de reprise** (`prochain:`) ;
- **attente d'un événement** (`attend: #N`, levée à la fermeture de #N) ;
- **retrait** (`retire`).

### D.4 L'anti-monoculture comme invariant (S6)

1. **Une issue au plus une fois par tirage**, toutes lanes confondues.
2. **Tirage conservatif en échéance** : une issue avancée dans sa cadence n'est tirée que s'il ne reste plus aucune issue échue servable. C'est le « une fois avant deux » du 16/11, sans poids.
3. **Pas de file profonde hors tirage**, sauf un **flux déclaré**. Un flux est un tampon de type `flux: 15%` posé par ai-01, avec motif et échéance, pour la densité ou un marathon. La part qu'il occupe est mesurée sur les fusions.
4. **Alarme sur les fusions** (hors producteurs bonus `ai-01:vllm`, `po-2028:claudish`, `ai-01:nb-coder`), à chaque tirage :
   - top 1 > 10 % sur 24 h ;
   - top 10 > 40 % ;
   - ou famille (parent EPIC) > 20 %.

   En alarme, le tirage suivant exclut l'issue ou la famille fautive jusqu'au retour sous le seuil. L'exclusion porte sur le **tirage**, jamais sur la fusion d'une PR déjà faite.
5. **Cas chauds** (PR étudiantes, « battre le fer pendant qu'il est chaud », 28/11 09:19Z) : ai-01 les sert à la main par tampon `cadence: 1` à durée bornée. Ils restent visibles dans la ligne de couverture.

### D.5 Une tête bloquée reçoit une action, jamais un saut (S4, S5, S7, S14)

| Cas en tête | Action | Rôle | Échéance de l'action |
|---|---|---|---|
| Libre | grain dans la file d'une lane capable | tirage | ce tirage |
| PR ouverte qui cible l'issue | finir, rebaser, fusionner la PR | revue (ai-01 APPROVE, secrétaire pour les rouges) | 1 cycle |
| Claim d'une autre lane de moins de 2 cycles | rien : en service | — | — |
| Claim de plus de 2 cycles sans PR après le claim | relance au porteur : finaliser, ou pousser une branche de reprise + `[RELEASED]` | secrétaire (sortie de `claims_sans_avancee.py claims`) | 1 cycle, puis levée par la coordination ; la branche parquée est citée dans le grain de reprise |
| Remise de main de moins de 3 j | servable par toute **autre** lane ; la lane qui a rendu est gelée | tirage | ce tirage |
| Remise avec `attend:` | pause jusqu'à l'événement | — | événement |
| Conteneur sans fille avancée dans sa cadence | découper une fille mesurée (une tranche, ses chemins) | adjoint | 1 cycle |
| Issue de l'urne qui reçoit une fusion | statuer : fermer, ou retirer le label | adjoint (urne) | 1 cycle |

Note sur `claims_sans_avancee.py` (#29537) : il compte comme avancée une PR **créée** après le claim, ce qui est juste pour un claim. Sa première version comptait aussi un `[CLAIMED-AMEND]` ou un `[RELEASED]` postérieur de la même lane, un proxy relevé par cette analyse (mode B1) et retiré le 30/11 (commit `96a3e48b95d`).

### D.6 La composition des files profondes

- **File d'un worker** : K grains pris dans l'ordre de l'échéance parmi les cas « Libre », filtrés par capacité de la lane (GPU, Lean, vision, QC, .NET) sans pondération. K = production mesurée de la lane sur 2 cycles, entre 4 et 10 (VÉRIFIÉ C.6 : les lanes les plus productives font 80 à 100 fusions par semaine).
- **Claims au tirage** : seuls les 2 premiers grains d'une file sont réclamés au tirage. Les suivants sont des **réservations** inscrites dans `draw-*.json`, visibles sur le dashboard, qui expirent à 2 cycles sans PR. La règle 5 actuelle de `lane-claim-protocol.md` (tout réclamer au tirage) fabrique la tête bloquée mesurée en B5 : question G5.
- **Files d'actions** : l'adjoint reçoit les conteneurs échus et l'urne, le secrétaire les relances, ai-01 les PR ouvertes en tête de file.
- **Lanes nb_coder** : hors tapis (mandat du 28/11 16:11Z), elles gardent leur file de parité.

### D.7 Métriques de couverture et seuils

Calculées sur les seules PR effectives fusionnées, publiées en une ligne sur le dashboard à chaque tirage :

| Métrique | Aujourd'hui (VÉRIFIÉ) | Seuil orange | Seuil rouge |
|---|---|---|---|
| Actives échues | 85 / 420 (20 %) | > 10 % | > 20 % |
| Retard maximal | 97 j | > 7 j | > 14 j |
| Avancées en moins de 7 j | 211 / 420 (50 %) | < 80 % | < 60 % |
| Jamais servies depuis 7 j ou plus | 17 | > 5 | > 15 |
| Tête bloquée (60 premières, hors « en service ») | 52 / 60 (claims et remises, `claims60.json`) | > 20 % | > 30 % |
| Concentration 24 h hors bonus, top 1 / top 10 | 24 % / 38 % | > 10 % / > 40 % | > 20 % / > 50 % |
| Répétitions sur 7 j | 229 | > 50 % des citations sur actives | — |
| Tampons échus non relus | (à mesurer) | > 0 | — |

Un seuil rouge pendant deux tirages de suite donne une entrée `[WARN]` sur le dashboard de coordination, avec la liste par rôle. C'est le « ton job » du 19/11 rendu mesurable.

---

## E. Simulation sur le pool réel

Commande (prototype hors dépôt) : `tapis_echeance.py --tete 40 --simuler`. Entrées figées au 30/11 :
- cache `historique.json` de #29509 (remontée complète jusqu'au 15/05) ;
- `merged.json`, `open.json`, `tree.json`, `p73.json` (25 tampons) ;
- `claims60.json`, qui porte les verdicts de garde des 60 premières têtes de #29509.

Extrait de la sortie :

```
tapis echeance -- 546 ouvertes ; actives non retenues 420 ; tampons lus 25
  1 #11556 ech 08-25 retard 97 j  attente 104 j  base PR #11565  [worker*] relachee < 3 j par une autre lane
  2 #4427  ech 08-27 retard 95 j  -E-  base PR #11875            [adjoint] EPIC -> decouper une fille
  3 #18258 ech 10-05 retard 55 j  --J  base creation             [relance] claim d'une autre lane
  4 #1210  ech 10-24 retard 36 j  -E-                            [adjoint]
  5 #16144 ech 10-26 retard 34 j                                 [worker*] relachee < 3 j
  ...
 11 #7291  ech 11-07 retard 22 j                                 [revue] PR #29372 ouverte
 12 #17586 ech 11-07 retard 23 j                                 [worker] libre (garde FREE)
 19 #23499 ech 11-14 retard 15 j                                 [revue] PR #23506 ouverte
 20 #25066 ech 11-14 retard 15 j  -EJ                            [revue] PR #25250 ouverte
 ...
roles de la tete: {'worker*': 7, 'adjoint': 17, 'relance': 9, 'revue': 6, 'worker': 1}
couverture: actives_non_retenues 420, retenues 20, echues 85 (dont 33 conteneurs), retard max 97 j,
  retard median 6 j, avancees 7j 211 / 14j 242 / 28j 266, jamais servies >= 7 j : 17,
  concentration 24 h hors bonus : 152 fusions, top1 0.24, top3 0.30, top10 0.38 (#13410 x41),
  repetitions 7 j sur actives : 229
comparaison #29509 (tete 40) : communs 22
```

**Lecture** :
- **Même ordre que #29509, sauf les conteneurs.** Les 18 issues qui sortent de la tête de #29509 (#22469, #24224, #26885…) reculent toutes du rang 23-40 au rang 43-70 : elles cèdent la place aux 18 EPIC que #29509 range dans une liste à part. Aucune ne recule pour une autre raison.
- **La tête de #29509 n'est pas servable telle quelle.** #29509 sert la bonne tête mais la présente comme une liste de grains de worker. Le tirage du 30/11 l'a confirmé : 6 grains libres sur 60.
- **Rendement de la proposition** : en rendant servables les 7 remises de main (S4) et en relançant les 9 claims (S5), un worker dispose immédiatement de 8 têtes sur 40. Les 23 autres passent dans les files d'actions de l'adjoint (17) et de la revue (6), au lieu de vieillir.
- **Simulation** : voir C.4. La garantie hebdomadaire tient à 63 avancées distinctes par jour avec au plus 30 % de tête bloquée ; elle tombe à 15 jours quand 60 % de la tête est bloquée (modèle SUPPOSÉ).

---

## F. Plan de mise en œuvre, une PR par tranche

**Préalable** : faire aboutir #29509. Sa clé est conforme ; elle n'a aucun commentaire ni review au moment de la lecture (VÉRIFIÉ `pr29509.json`). C'est la base des tranches suivantes.

| Tranche | Contenu | Fichiers | Tests | Retraits |
|---|---|---|---|---|
| **T1** Service unique | sortir `cibles_de_pr`, `attente` et la tenue du cache de `tapis_simple.py` vers `scripts/coordination/service_effectif.py` ; propagation fille → parent ; `visit_coverage.avancee` et `claims_sans_avancee` l'importent | `service_effectif.py`, `tapis_simple.py`, `visit_coverage.py` | `test_tapis_mandats.py` : un test par mandat daté (16/11, 18/11, 19/11, 22/11, 30/11 07:52Z) et les tests négatifs de S1 | dans `visit_coverage.avancee` : la preuve `[DELIVERED]`/commit |
| **T2** Échéance et `[TAMPON]` | parseur du marqueur (grammaire de `claim_grammar`) ; clé échéance ; `planifier` poste le marqueur ; script de migration des 25 dates (dry-run d'abord, sortie postée) | `tapis_tampon.py`, `tapis_simple.py` | parseur : dernier marqueur gagnant, liste blanche des lanes, `retire`, `attend:` ; l'échéance sans tampon est identique à l'ordre de #29509 | lecture du Projet 73, si G1 = b |
| **T3** Anti-monoculture | une issue par tirage ; tirage conservatif ; flux déclarés ; alarme de concentration | `belt_queues.py` (`record`), `tapis_simple.py` | propriété : aucune issue non échue n'est tirée tant qu'il reste une échue servable ; l'alarme exclut l'issue du tirage suivant | — |
| **T4** Têtes bloquées | files d'actions par rôle ; **remise de main sans condition : plus aucun gel** (règle RELACHEE retirée le 30/11, #27726) ; une remise **avec** `attend:` est une pause ; `claims_sans_avancee` alimente la relance ; conteneurs à l'adjoint | `tapis_simple.py`, `tapis_attente.py`, `claims_sans_avancee.py` | une tête bloquée apparaît toujours, avec une action ; une pause ne gèle pas une autre lane | règle RELACHEE « quelle que soit la lane » |
| **T5** Ligne de couverture | métriques et seuils de D.7, `--dashboard-line` | `tapis_simple.py` ou `visit_coverage.py` (un seul des deux) | seuils sur fixture figée du 30/11 | ancienne ligne de `visit_coverage` si doublon |
| **T6** Harnais (merge à la main, sign-off) | `SKILL.md` 3.8 et phase 4 point 8 ; skills de l'adjoint et du secrétaire (pose du tampon, relances) ; `lane-claim-protocol.md` point 5 (G5) | `.claude/skills/coordinate/SKILL.md`, `.claude/skills/coordinate-adjoint/`, `.claude/skills/adjoint-secretary/`, `.claude/rules/lane-claim-protocol.md` | relecture humaine | anciennes mentions de `servi`, `jamais_servies`, claims comptés comme intervention |
| **T7** Consolidation | inventaire des modules `tapis_*`, de `belt_*` et du mode `--belt` de `pick_idle_grain.py` : chaque fonction est analysée, son point de chute cité (fichier:ligne) ou son abandon motivé ; puis archivage des modules hors de la fermeture d'import de la nouvelle voie | plusieurs PR (une par famille de modules) | tous les tests restants verts ; mesure de la fermeture d'import avant et après | **seulement après la preuve de préservation** (règle « Consolider ≠ Archiver ») |

**Ordre** : T1 → T2 → T3 → T4 → T5 en scripts (hors harnais, merge possible par `merge_ready` après APPROVE), puis T6 à la main, puis T7. Chaque PR d'ordre joint le rejeu comparé (tête 40 avant/après, et la ligne de couverture).

---

## G. Questions au mainteneur

Chaque question suit le format du registre : ce qui se passe, ce qui est demandé, ce qui arrive sans réponse, la recommandation.

**G1 — Où vit le tampon ?**
- *Ce qui se passe* : le Projet 73 porte 25 dates. Le jeton `myia-ai-01` ne le lit pas, et l'écriture depuis po-2025 et po-2028 n'est pas vérifiée.
- *Choix* :
  - (a) garder le Projet 73 : vous ajoutez `myia-ai-01` à son accès et nous vérifions le scope `project` sur les deux sièges ;
  - (b) un marqueur `[TAMPON]` sur l'issue, public, inscriptible par les trois sièges dès aujourd'hui ; les 25 dates sont migrées et le Projet cesse d'être un état.
- *Sans réponse* : le Projet reste le levier, mais seul ai-01 peut s'en servir.
- *Recommandation* : **b**.

**G2 — Cadence par défaut.**
- *Choix* :
  - (a) 7 jours pour toutes les issues, EPIC compris (via leurs filles) ; plus court seulement pour la consolidation, à partir de 2 jours ;
  - (b) 14 jours pour les EPIC.
- *Sans réponse* : a.
- *Recommandation* : **a**, conforme au « au-delà d'une semaine sauf consolidation » du 28/11.

**G3 — La densité (#13410) et les autres marathons.**
- *Ce qui se passe* : #13410 a pris de 20 à 32 % des fusions effectives les 29 et 30/11.
- *Choix* :
  - (a) une issue comme les autres, tirée une fois par cadence par ses filles ;
  - (b) un flux déclaré, plafonné à 15 % des fusions quotidiennes hors bonus ;
  - (c) sans plafond.
- *Sans réponse* : b.
- *Recommandation* : **b**.

**G4 — Remise de main.**
- *Choix* :
  - (a) garder le gel de 3 jours pour toutes les lanes ;
  - (b) ne geler que la lane qui a rendu, sauf remise avec `attend:`.
- *Ce qui est mesuré* : 15 des 60 têtes gelées au 30/11.
- *Sans réponse* : a, et le gel continue.
- *Recommandation* : **b**.

**G5 — Claims au tirage** (règle du harnais, sign-off requis).
- *Choix* :
  - (a) réclamer toute la file profonde au tirage, comme aujourd'hui ;
  - (b) réclamer les 2 premiers grains ; les suivants sont des réservations visibles qui expirent à 2 cycles sans PR.
- *Sans réponse* : a, et la tête reste bloquée (33 des 60 têtes tenues par un claim au 30/11).
- *Recommandation* : **b**.

**G6 — Issues de l'urne qui reçoivent encore des PR** (120 fusions en 7 jours).
- *Choix* :
  - (a) une fusion effective retire le label `candidate-delivered` et renvoie l'issue au tapis ;
  - (b) l'adjoint statue dans le cycle, fermeture ou retrait.
- *Sans réponse* : statu quo.
- *Recommandation* : **b**, avec a en repli au cycle suivant.

**G7 — `See #N` compte-t-il comme avancée ?**
- *Choix* :
  - (a) non : la PR porte `(portée,#N)` au titre ;
  - (b) oui, comme livraison partielle selon `git-workflow.md`.
- *Ce qui est mesuré* : 53 PR sur 943 seraient concernées.
- *Sans réponse* : a.
- *Recommandation* : **a**, en rappelant la convention de titre aux lanes.
