> RAPPORT — 2026-12-25 — résorption de docs/archive/, lot B : audits et états de la série QuantConnect (mai 2026) — figé

# Résorption de `docs/archive/` — lot B : audits et états de la série QuantConnect (mai 2026)

Deuxième tranche bornée de résorption de l'archive (issue #14623), après le [lot A](2026-12-22-resorption-archive-lot-a.md). Le contrat de sortie est celui de [`docs/transients/README.md`](README.md), section « Sortie d'archive (`docs/archive/`) » : trois voies (distillation, restauration, retrait), chacune appuyée sur une preuve citée. L'archive ne se réécrit pas — un fichier distillé **reste en place** ; la tranche ne supprime rien.

## Critère de sortie de la tranche

Chaque fichier du lot est lu **en entier**, reçoit un sort écrit avec sa preuve ; aucun contenu n'est supprimé ; l'original archivé reste en place ; les référents vivants sont vérifiés ; les organes (`check_docs_transients_lane.py --base origin/main`, `check_docs_reference_lane.py --base origin/main`) rendent CONFORME.

## Le lot

Lot B = quatre documents de la **racine** de `docs/archive/` qui sont des audits ou des instantanés d'état de la série QuantConnect, datés de mai 2026. Recherche des référents sur `origin/main` `204853dae9` (25/12 08:00Z) : `git grep -l` sur les quatre noms ne rend, hors des archives elles-mêmes et de `docs/archive/INDEX.md`, que deux lignes de `docs/reference/bot-review-harness.md` pour le quatrième.

| Fichier (lu en entier) | Lignes | Sort |
|---|---|---|
| `qc-broken-strategies-audit.md` | 188 | **distillé** — quatre leçons transverses ajoutées à `docs/qc/qc-pieges-mesures.md` (section « Stratégies cassées — quatre leçons d'un audit ») ; causes par stratégie déjà portées par les README vivants des projets |
| `qc-league-ece.md` | 111 | **mort** — campagne de mobilisation étudiante datée (fin 2025), aucun référent vivant |
| `qc-stabilization-phase2.md` | 121 | **mort** — taxonomie de labels plus portée (0 issue ouverte `pedagogical:broken-intentional`) |
| `stabilization-phase1-matrix.md` | 105 | **mort** — instantané de couverture catalogue au 2026-05-08 ; référent vivant conservé, donnée déjà portée par sa page |

## 1. `qc-broken-strategies-audit.md` — distillé

**Ce que le fichier porte** : l'analyse des causes racines de cinq stratégies QC Cloud mesurées BROKEN au 2026-05-08 (`PairsTrading`, `RL-DQN-Trading`, `TrendFilteredMeanReversion`, `ETF-Pairs-Researcher`, `HandsOn-Ex19-FinBERT-Sentiment`), puis quatre patrons transverses : (1) optimiser les paramètres ne répare pas une hypothèse fausse ; (2) valider le signal avant d'ajouter un cadre ; (3) un remplacement silencieux déguise une limite de plateforme ; (4) comparer à un témoin toujours investi — le coût des liquidités.

**Pourquoi distiller** : ces quatre leçons sont transposables à toute stratégie du dépôt et n'étaient portées par aucun document vivant (`git grep -l` sur « cash drag », « always-invested », « BROKEN_PEDAGOGICAL » hors archive : aucun résultat ; `docs/qc/qc-pieges-mesures.md` ne les contenait pas). En revanche, la cause racine de chaque stratégie nommée vit désormais dans le README de son projet, avec une mesure plus récente que l'audit : `PairsTrading/README.md` (« Cause racine : rupture structurelle de cointégration »), `ETF-Pairs/README.md` (Sharpe -0,568 une fois la règle exécutée), `TrendFilteredMeanReversion/README.md` (mesure QC et témoin SPY détenu en continu), `ML-FinBERT-Sentiment/README.md` (le modèle FinBERT tourne sur QC Cloud, sondes d'octobre 2026) et `RL-DQN-Trading/README.md` (DQN à MLPRegressor, v2.0.1). La section ajoutée cite ces README pour l'état courant.

**Preuve de distillation** : section « Stratégies cassées — quatre leçons d'un audit » ajoutée dans [`docs/qc/qc-pieges-mesures.md`](../qc/qc-pieges-mesures.md) (en-tête `REFERENCE` rafraîchi au 2026-12-25), qui cite l'original archivé et les README des projets. L'original `docs/archive/qc-broken-strategies-audit.md` reste en place.

## 2. `qc-league-ece.md` — mort

**Ce que le fichier porte** : un brouillon de message de mobilisation des étudiants ECE vers la plateforme « QuantConnect Strategies » (qui remplace la Quant League trimestrielle, Q4-2025 dernière édition), un guide rapide de publication, une liste de quatre groupes du Projet 2 avec des Sharpes non vérifiés (« A verifier »), et cinq actions en attente dont aucune trace de réalisation.

**Pourquoi mort** : c'est une campagne de communication datée de la fin 2025, sans référent vivant (`git grep` des noms de groupes et du sujet hors archive : aucun résultat dans la documentation ; `docs/qc/quantconnect.md` ne mentionne la Quant League que pour la formule « masterclass » de l'offre partenaire). Rien à distiller : aucune décision ni procédure durable n'y est écrite qui ne soit déjà dans `docs/qc/quantconnect.md` ou `MyIA.AI.Notebooks/QuantConnect/docs/qc_strategies_catalog.md`.

## 3. `qc-stabilization-phase2.md` — mort

**Ce que le fichier porte** : la taxonomie de labels de la phase 2 de stabilisation QC (`pedagogical:broken-intentional`, `pedagogical:broken-to-fix`, `NEEDS_IMPROVEMENT`, `HEALTHY`), l'arbre de décision de classement et les processus de promotion et de rétrogradation (mai 2026, statut Draft).

**Pourquoi mort** : la taxonomie n'est plus portée par les issues. Mesure du 25/12 : `gh issue list --label pedagogical:broken-intentional --state open` rend **0** issue ; `pedagogical:broken-to-fix` en rend **1**, l'EPIC #14446 (« Réancrer les séries dans leur contexte pédagogique »), sans rapport avec le classement des stratégies. Le statut d'une stratégie cassée se lit désormais dans le README de son projet (`Statut : BROKEN — contre-exemple pédagogique`) et dans `qc_strategies_catalog.md` (ALIVE / DEAD / SUPERSEDED) ; `docs/qc/qc-batch-methodology-playbook.md` porte les définitions opérationnelles en usage (« BROKEN empty », « BROKEN structurel »).

## 4. `stabilization-phase1-matrix.md` — mort

**Ce que le fichier porte** : un instantané du 2026-05-08 de la couverture du catalogue (453 carnets catalogués sur 1106, 41 %), la ventilation par famille et par maturité, les sept noyaux SymbolicAI, et une table d'issues connues dont « NanoClaw faux positifs 60-83 % — Resolved (#499) ».

**Pourquoi mort** : les chiffres de couverture sont un cliché daté, remplacé par le catalogue régénéré (`COURSE_CATALOG.generated.json/.md`) et les pages QC courantes. Son unique référent vivant, [`docs/reference/bot-review-harness.md`](../reference/bot-review-harness.md) l. 12 et 44, la cite comme pièce du seul fait encore valable — les 60-83 % de faux positifs NanoClaw, dont la page vivante énonce elle-même la mesure et le statut « Resolved » (issue #499). Le chemin cité reste exact et l'archive n'est pas modifiée : le référent est intact, rien à recâbler.

## Ce que la tranche change

- `docs/qc/qc-pieges-mesures.md` : section « Stratégies cassées — quatre leçons d'un audit » ajoutée ; date d'en-tête au 2026-12-25.
- `docs/README.md` et `_quarto.yml` : ce rapport, indexé et ajouté à la liste `render`.
- Aucune suppression, aucun déplacement dans `docs/archive/`.
