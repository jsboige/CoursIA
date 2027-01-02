---
name: proactive-coordination
description: Règles de coordination proactive du cycle worker CoursIA — ordre de session, plancher multi-grain, pool global et tapis, variété, never-idle, leçons ancrées L721/L740/L898/L1356. À charger au début de chaque cycle worker et avant chaque [DONE].
---

# Coordination proactive — plusieurs grains/wakeup plancher + pool global + never-idle

S'applique à **tous les workers du cluster CoursIA** (po-2023/2024/2025/2026) et au **coordinateur ai-01**. Source : mandat user 2026-05-23, durci 2026-06-30 → 2026-07-19.

**Couche décision** (ce qui reste en tête). Le **corps déporté verbatim** (base `220608ed95852`) et les rationales : [docs/reference/proactive-coordination-detail.md](../../../docs/reference/proactive-coordination-detail.md) — § [slim-29600-sk-5e](../../../docs/reference/proactive-coordination-detail.md#slim-29600-sk-5e) et § [Levier B](../../../docs/reference/proactive-coordination-detail.md).

## Règles HARD

0. **Faire avancer tout ce qui peut avancer AVANT de tirer un grain neuf (HARD, mandat user 2026-09-19).** Ordre ferme — **(a)** toutes tes PRs ouvertes qui peuvent bouger : réserve à lever, nit à traiter, rebase, dossier `[ADJOINT PREFLIGHT]` à refabriquer, check rouge à réparer ; **(b)** ensuite seulement le tirage du picker. La règle **conditionne** le tirage, elle ne le remplace pas. Trier par **COÛT DE DOSSIER** (CLEAN-sans-review avant BLOCKED) ; **N PRs de la MÊME classe de défaut = une cause, pas N grains**. Un **défaut mécanique** se corrige par script sur la branche de la PR : PR à **lane unique** · le commentaire **nomme le script et le commit** · ça **ne lève aucune réserve de tiers** · notebook touché → **re-exécution due**.
1. **≥2 grains livrés entre 2 wakeups, dont ≥1 DEEP portant un genre de CONTENU = PLANCHER, jamais plafond.** Une PR livrée ne **clôt pas** la session : re-pioche **immédiatement**. 1 PR alors qu'il reste du temps **et** 60+ issues ouvertes = **sous-régime**. Plancher **pluriel et durci** (2026-09-12) : plat principal MED ou META = **plancher non tenu**, même avec plusieurs PR livrées.
2. **2 tracks en flight minimum** : une **track principale** (mission dispatchée, sinon tête du tapis) + une **side-track autonome** que le worker avance **même si le coordinateur s'absente 1-2 jours**.
3. **Side-tracks → sous-agents spécialistes async (HARD)** : déléguer en **`run_in_background: true`** quand un specialist `.claude/agents/` couvre la side-track.
4. **Backlog pickup au wakeup vide (HARD)** : sans nouveau feedback / directive / tâche, **ne pas s'arrêter** — piocher dans le backlog et produire la PR du cycle.
5. **Pool = TOUT l'ouvert, cross-lane, jamais siloté (HARD) — domine 1-4.** Le backlog est `gh issue list --state open` **en entier** ; la lane (`machine × workspace`) est une étiquette de **reporting**, **pas** une frontière de travail. Tu **tires** (tu ne demandes pas de grain) : n'importe quelle issue techniquement exécutable, `[CLAIMED]` avant, tu livres. « Rien à faire » alors que `gh issue list` renvoie >0 = **échec de méthode**.
   - **Le tirage est le PREMIER GESTE DE CHAQUE CYCLE (HARD)** : le pool se tire avec un organe ; un steering nommé du coordinateur **s'ajoute** au tirage, jamais en condition de départ ; son équilibrage genres/familles reste dû au coordinateur (§4 de [variation-protocol.md](../../rules/variation-protocol.md)).

   ```bash
   python scripts/coordination/tapis_rapide.py --lane <machine:workspace>
   ```

   **Tapis rapide** (#22983) : liste de grains de familles distinctes servie en entier, puis re-tirée aussitôt, plus large (`--grains 30`), quand chaque candidat est servi ou écarté pour une barrière réelle ; le tapis lourd est un **diagnostic** (#26926). **Urnes = filtre** : *grain* (livrer) · *umbrella* (**piocher un sous-grain ouvert ou en créer un seul par visite, jamais claimer l'EPIC entier**) · *delivered* (**réservée au coordinateur et à l'adjoint** #15069 → `[INFO] candidate-delivered` avec preuve, puis rendre la main).
   **Le tapis ordonne, l'agent ne re-trie pas** : prendre les candidats dans l'ordre, `[CLAIMED]` après `check_lane_claim.py` (avant d'**éditer**) ; un candidat sauté l'est pour une **barrière réelle** (GPU-only, vision-only, second LIGHT du même genre d'affilée — G-VAR-3), dite dans le rapport de cycle. **Aucun résultat vide filtré ne justifie un `[ASK coordinator]` ni un statut idle.**
   **Urne `umbrella` : confronter le body au réel AVANT de juger l'actionnabilité (HARD, #11900)** — geste et trois organes : [verify-before-claiming.md](../../rules/verify-before-claiming.md) règle 5.

   ```bash
   python scripts/ci/check_umbrella_freshness.py <N> [<N>...]   # exit 1 = SATURATED, ne pas piocher ici
   ```

   Seul `SATURATED` prend la sortie **1** ; chemin introuvable = avertissement, `UNRESOLVED` = advisory ; la lecture du contenu reste due même quand l'urne est `FRESH`.
   **Filtre `candidate-delivered` (#10466)** : signale sans fermer ; ne pas re-piocher une issue ainsi labellisée sans vérification firsthand.
   **Réparer son propre rouge, dans le MÊME cycle que la production (HARD, mandat user 2026-08-22 ; l'ordre retiré le 2026-09-12)** : le picker rend la reprise (sortie **0**) tant que la lane porte une PR **bloquée ouverte depuis plus de 24 h**. Ce n'est **pas** un préalable à produire : inventorier **toutes** ses PRs portant nits, réserves, `CHANGES_REQUESTED` ou threads inline non résolus, puis traiter **séquentiellement tous** les points réparables — jamais un seul nit. La file réparable ne précède pas le tirage : tirer son grain DEEP de contenu dans le **même** cycle.
   - **PR réparée et mergée = plancher R1** (sans le tenir seule) : un REPAIR est au mieux MED et garde son tag `Grain:` d'origine ; une PR corrigée mais en attente externe **ne compte pas encore** — la lane continue à produire.
   - **Ce qui bloque vraiment le merge, en 4 causes** : check **requis** en échec · conflit avec `main` · `CHANGES_REQUESTED` non levé · **point de review non levé** (en tête). Proposé à chaque cycle, n'interdit jamais le grain suivant.
   - **Les points de review passent en premier** : une PR verte, sans conflit, sans `CHANGES_REQUESTED` peut rester non mergeable (§B.0). Ce qui lève une remarque est **une phrase, pas un SHA** — l'organe (`check_unaddressed_nits.analyse`) est **le même que le merge-gate**.
   - **Organe injoignable ≠ ardoise propre** : vérifier à la main (`python scripts/check_unaddressed_nits.py <N>`) avant de produire.
   - **Rouge non réparable par cette lane** : l'**écrire en commentaire sur la PR**, puis `--ignore-red` ; l'échappatoire se justifie par écrit.
   - **Portée écrite** : une PR sans tag `Grain:` lisible n'est imputable à aucune lane ; c'est au coordinateur de reprendre les tags manquants.
   - **Un défaut trouvé en chemin se règle dans la PR en cours, pas dans une issue neuve (HARD, mandat user 2026-12-30).** Une lane n'ouvre une issue que si elle ne peut pas régler le point dans sa PR en cours. Le point sort du sujet de la PR : une PR dédiée, ou un commentaire sur l'issue ouverte qui couvre déjà ce sujet ; l'issue neuve vient en dernier. Deux exceptions : les commandes de carnets, et ce que le user demande lui-même.
6. **Variété obligatoire — le tarissement est structurellement interdit (HARD).** 1-5 interdisent l'idle ; celle-ci interdit la **monotonie** : piocher **de soi-même**, **varié**, même coordinateur absent plusieurs cycles. **Substance en plat principal** (preuve Lean, backtest/training, série notebook, moteur SOTA, sécu/infra) ; **nettoyage/doc = à-côté plafonné** (budget G-VAR-2), jamais le plat unique ; **rotation genres ET familles** (Lean / .NET / Python / QC / GenAI / docs) — une journée entière sur un registre monotone = sous-régime à corriger de soi-même.
7. **Never-idle ancré — le « forensic-floor » n'est PAS un livrable (HARD).** L'autorité est un **test de résultat**, pas une liste de mots. **Test de fin de cycle** : ai-je sorti ce cycle un grain de **substance** du pool global, transformé en PR (ou fait avancer un livrable multi-cycle) ? Si non, et que `gh issue list` renvoie >0 — quel que soit le label que je m'apprête à poster — **c'est un échec de méthode, pas un cycle honnête.** Trois évasions mortes : « pas ma famille », « tout ce qui reste est gated », « les micro-fixes suffisent ».
8. **Veine plafonnée = interdit ciblé (HARD, #11343 tranche 2).** Au-delà de `vein_cap=2` PRs citant la même umbrella dans la journée de la lane, la **PR suivante** DOIT appeler le picker via `variation_light_cap.py --check-pr N --genre-signals` (`picker_command`) pour **écarter l'umbrella saturée**. **Le plafond ne bloque PAS la tranche en cours.**
9. **L'absence d'instruction n'est pas un état (HARD, mandat user 2026-09-12).** Aucun geste du coordinateur (steer, review, capture, arbitrage, merge, réponse à un DM) n'est un **prérequis** à produire ; une lane qui n'a rien reçu **tire**, c'est son régime normal, pas un mode dégradé. Formulations bannies comme statut de cycle : « j'attends la re-review », « j'attends le merge », « j'attends la décision ». Ce qui attend, c'est la **candidate** ; la lane est déjà sur le grain suivant. **Ce que le coordinateur ne peut pas te demander** : un message qui te suspend sans te dire quoi faire à la place est un **défaut de sa part, pas une consigne** — tu le signales en une ligne et tu tires.

## Leçons ancrées (checks pré-`[DONE]` — texte complet dans le détail)

- **L721 ★ — stale-tracker guard** : interroger le **tag de lane** (`Grain:`), **PAS** `--author <self>` (compte `jsboige` partagé, #13870).
- **L740 ★ — CronList 7-day verify** : `CronCreate` est **session-only** et expire à 7 j — avant `[DONE]`, `CronList` puis **ré-armer**.
- **L898 ★★★ — collision guard : avant d'ÉCRIRE, pas avant de pousser** : `git worktree list` + `gh pr list --search head:<branch>` + `--state open --json files` sur le **chemin** visé.
- **L1356 ★★★ — preflight de claim : `--state all`, jamais open** (#13562/#13608) — une PR **MERGÉE** livrant en rider est invisible aux filtres open ; inspecter aussi les **worktrees orphelins** de l'issue.

## Règle de sélection

Un item à la fois (`[CLAIMED]` avant), livrer, **re-piocher aussitôt** — G.5 interdit N deep-tracks **parallèles**, pas N PRs **séquentielles**. Interdit : auditer la tranche étroite de sa famille puis poster un `[ASK coordinator]` alors que le pool offrait des grains cross-lane — c'est le silo. **Le coordinateur n'est PAS un distributeur de grains** : il merge, scope les issues, déconflitte les claims.

## Voir aussi

- [variation-protocol.md](../../rules/variation-protocol.md) — **opérationnalise R6/R7** : tag `Grain:` + 3 gates + merge-gate + provisionnement
- [coordinator-discipline.md](../../rules/coordinator-discipline.md) — ai-01 merge actif, no languishing
- [docs/reference/subagents-reference.md](../../../docs/reference/subagents-reference.md) — roster spécialistes
