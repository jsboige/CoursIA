> RAPPORT — 2026-12-22 — résorption de docs/archive/, lot A : procédures et catalogues d'infrastructure — figé

# Résorption de `docs/archive/` — lot A : procédures et catalogues d'infrastructure

Grain 9 de la file du 22/12 de la lane `myia-po-2026:CoursIA` (issue #14623, claim `7934191521`). Première tranche bornée de résorption de l'archive. Le contrat de sortie est celui de [`docs/transients/README.md`](README.md), section « Sortie d'archive (`docs/archive/`) » : trois voies (distillation, restauration, retrait), chacune appuyée sur une preuve citée dans la PR. L'archive ne se réécrit pas — un fichier distillé **reste en place** ; la tranche ne supprime rien.

## Critère de sortie de la tranche

Chaque fichier du lot est lu **en entier**, reçoit un sort écrit avec sa preuve ; aucun contenu n'est supprimé ; l'original archivé reste en place ; les référents périmés sont recâblés ; les deux organes (`check_docs_transients_lane.py --base origin/main`, `check_docs_reference_lane.py --base origin/main`) rendent CONFORME.

## Le lot

Lot A = quatre documents de la **racine** de `docs/archive/` qui décrivent des procédures ou des mesures d'infrastructure datées (mai-juillet 2026). Recherche des référents sur `origin/main` `ed56edd068` (22/12 22:05Z) : `git grep -l` sur les quatre noms ne rend, hors des archives elles-mêmes et de `docs/archive/INDEX.md`, qu'une ligne de `docs/reference/scripts-reference.md` pour le deuxième (plus le script qu'elle cite, recâblé ci-dessous).

| Fichier (lu en entier) | Lignes | Sort |
|---|---|---|
| `submodule-lfs-bypass.md` | 162 | **distillé** dans `docs/reference/submodule-maintenance-detail.md` § 6 |
| `po2026-local-build-troubleshooting.md` | 106 | **absorbé** (procédure codifiée dans `scripts/lean/po2026_recover_build.py`) ; référents recâblés |
| `H7_P2_DOCKER_ERROR_CATALOG.md` | 176 | **mort** — mesure datée d'une image Docker qui a évolué |
| `REVERSE_PROXY_CIRCUIT.md` | 162 | **mort** — cliché daté d'une configuration de machine non versionnée |

## 1. `submodule-lfs-bypass.md` — distillé

**Ce que le fichier porte** : la procédure de matérialisation d'un sous-module LFS-lourd dans un worktree neuf **sans réseau** (leçon L510-L6, bump Argumentum `053257c7 → 7e72f3e5`, PR #6641, 2026-07-15). Six étapes : gitdir partagé copié sous `.git/worktrees/<nom>/modules/<sub_path>`, `core.worktree` re-bindé en chemin absolu, fichier `.git` du sous-module réécrit en absolu, puis `git checkout -- .`. Gain mesuré : ~40 s en local contre ≥ 5 min par `git submodule update --init` (timeout sur créneau cron).

**Pourquoi distiller** : la procédure est **transférable** (tout sous-module LFS-lourd : Argumentum, Lean `peters/`, `foundry-lib/`) et **absente des docs vivantes** — la recherche du motif `core.worktree` sous `docs/`, `.claude/` et `scripts/` ne rend, hors l'archive, que le message d'erreur d'`Agent` cité dans `docs/reference/subagent-launch-detail.md:37` et des scripts d'entretien sans rapport ; aucun document pérenne ne porte la procédure le 22/12.

**Preuve de distillation** : la section 6 « Worktree éphémère et sous-module LFS-lourd — matérialiser sans réseau » est ajoutée dans [`docs/reference/submodule-maintenance-detail.md`](../reference/submodule-maintenance-detail.md) (en-tête `REFERENCE` rafraîchi au 2026-12-22), qui cite l'original dans « Voir aussi ». L'original `docs/archive/submodule-lfs-bypass.md` reste en place.

## 2. `po2026-local-build-troubleshooting.md` — absorbé, référents recâblés

**Ce que le fichier porte** : les 4 modes d'échec du `lake build` local sur po-2026 (juillet 2026) et la recette de récupération B (`http.postBuffer` + clone `--depth 1` + `lake exe cache get` + `lake build`).

**Pourquoi absorbé** : la procédure est **codifiée** dans `scripts/lean/po2026_recover_build.py` (309 lignes, idempotent : cache-get + build), que `docs/reference/scripts-reference.md:342` cite déjà en renvoyant vers l'archive. Le contenu historique reste dans l'archive.

**Référents recâblés** : trois citations du script pointaient vers `docs/lean/` + `po2026-local-build-troubleshooting.md` (l'ancien emplacement, avant archivage), un chemin **absent de `main`** depuis le déplacement — `git show origin/main:` sur ce chemin rend exit 128 : en-tête du module (l. 5), `epilog` de l'argument parser (l. 251), message de succès (l. 302). Ils pointent maintenant vers `docs/archive/po2026-local-build-troubleshooting.md`. La baseline `scripts/tests/baseline_cited_paths.json` est régénérée par l'organe (`python scripts/ci/check_cited_paths.py --write-baseline` depuis un arbre complet — un worktree clairsemé rend une baseline tronquée, voir ci-dessous).

## 3. `H7_P2_DOCKER_ERROR_CATALOG.md` — mort

**Ce que le fichier porte** : le catalogue des 200 erreurs (72 racines, ~128 cascades) de 31 carnets QC jamais exécutés, relevées le 2026-05-13 sur l'image Docker de recherche `lean-cli` (dont « 5 titres seulement : SPY, QQQ, AAPL, GOOGL, IWM »).

**Pourquoi mort** : c'est une mesure **datée** d'une image qui a évolué. L'état vivant de la route A est dans [`docs/qc/quantbook-execution-routes.md`](../qc/quantbook-execution-routes.md) (REFERENCE, révision 2026-12-13) : couverture re-mesurée le 2026-10-23, « actions US journalières oui ; en crypto, seul BTCUSD journalier est présent (#22122) ». Aucun référent vivant ; rien à distiller qui ne soit déjà dit par la page vivante.

## 4. `REVERSE_PROXY_CIRCUIT.md` — mort

**Ce que le fichier porte** : la carte des ports et URL publiques des services Docker de po-2023 derrière le reverse proxy IIS (`*.myia.io`), arrêtée au 2026-05-14 (SHA `04d2d6b3`). Le fichier dit lui-même que la configuration IIS n'est **pas** dans le dépôt (« managed at the server level »).

**Pourquoi mort** : cliché daté d'une topologie de machine non versionnée ; plus de référent vivant. La description vivante des services et de leurs routes est [`docs/genai/genai-services.md`](../genai/genai-services.md) (ex. port 8188 l. 307, passerelle `tts-multi` port 8196 l. 520) et [`docs/genai/auth-flip-runbook.md`](../genai/auth-flip-runbook.md) pour le proxy IIS (exposition `tts-multi.myia.io`, l. 173 et 277).

## Ce que la tranche change

- `docs/reference/submodule-maintenance-detail.md` : section 6 ajoutée, date d'en-tête au 2026-12-22, lien vers l'archive dans « Voir aussi ».
- `scripts/lean/po2026_recover_build.py` : 3 chemins recâblés vers `docs/archive/`.
- `scripts/tests/baseline_cited_paths.json` : baseline régénérée (l'entrée du vieux chemin disparaît).
- Ce rapport, indexé dans [`docs/README.md`](../README.md) et dans `_quarto.yml` (liste `render`).

## Piège mesuré — régénérer la baseline depuis un worktree clairsemé

`check_cited_paths.py --write-baseline` scanne l'arbre de travail, pas HEAD : lancé dans un worktree clairsemé (`sparse-checkout set --cone docs scripts .claude`), il a rendu **123 jetons** au lieu de la baseline complète, et aurait fait passer du jour au lendemain des centaines de citations en « absentes » (le clair `--cone` ne matérialise ni `MyIA.AI.Notebooks/` ni `slides/`). La régénération se fait donc dans un **arbre complet** à `origin/main`, puis le fichier produit est copié dans le worktree de la branche.

## Ce que la tranche ne fait pas

Aucun fichier de `docs/archive/` n'est modifié ou supprimé. Reste du stock : le 22/12, `docs/archive/` porte 31 fichiers `.md` à sa racine et 327 fichiers au total — les lots suivants restent à désigner.

See #14623.
