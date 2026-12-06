# Banc d'essai des moteurs agentiques (`agent_engine_ab.py`)

Comparaison **A/B** de deux moteurs agentiques sur **le même scénario** et
**les mêmes MCP** : `sk-agent` (serveur stdio, appel batch `call_agent`) et
**Claude Code CLI** (headless, `claude -p --mcp-config`).

L'organe ne connaît ni le scénario, ni les MCP : tout passe par les
arguments. Il sert à répondre à une question précise — *« sur la même tâche,
avec les mêmes outils, quel moteur réussit, en combien de temps, à quel coût ? ».

## Ce que l'organe mesure

| Grandeur | Source | Remarque |
|---|---|---|
| Taux de réussite | marqueur de fin de scénario (`SCENARIO_OK`) | le **scénario** décide du marqueur ; c'est le seul contrat entre l'organe et le scénario |
| Artefact produit | vérificateur fourni par le scénario | le marqueur est un **auto-rapport** : sans vérificateur, l'organe ne mesure que lui, et le dit |
| Latence | horloge murale autour de l'appel | une latence par run, pas par tour |
| Jetons | `usage` de la réponse du moteur | noms de clés différents selon le moteur, d'où l'extraction best-effort |
| Coût | `total_cost_usd` (CLI) / absent (sk-agent local) | un moteur local n'a pas de coût monétaire |
| Modes d'échec | exception ou verdict de la réponse | un échec est **une donnée**, pas une erreur de l'organe |

## Vérification d'artefact

Un moteur qui écrit `SCENARIO_OK` **annonce** avoir fait ; il peut se tromper.
La vérification d'artefact confronte l'auto-rapport à ce qui existe
réellement (un document lisible, un courriel parti) — c'est le rôle du
témoin externe, mais **appelé par l'organe**, run par run, au lieu d'être
rejoué à la main après coup.

Le vérificateur est **le scénario** qui dit ce qu'est un artefact réussi : un
fichier Python (`--artifact-checker`) exposant `verify(record)` (synchrone)
ou `verify_async(record)` (coroutine), rendu sous la forme
`{"ok": bool, "detail": str}`.

| Cas | Ce que l'organe enregistre |
|---|---|
| aucun vérificateur fourni | `artifact_ok: null`, `measured: "auto-rapport seul"` ; la table affiche `n/a` et une ligne d'avertissement explicite |
| vérificateur `ok` | `artifact_ok: true`, le run reste réussi |
| vérificateur `ko` | `artifact_ok: false`, **le run échoue** même si le moteur a écrit `SCENARIO_OK` |
| vérificateur en erreur | `artifact_ok: false` (fail-closed) : on ne déclare pas un artefact produit quand la vérification n'a pas pu aboutir |

Le vérificateur ne dépend que du `run_id` du record : un lot déjà mesuré peut
donc être **re-vérifié** (`verify`) sans rejouer les moteurs.

## Usage

```bash
# 1. vérifier que le serveur MCP expose bien ses outils
python scripts/benchmarks/agent_engine_ab.py probe --mcp-config <cfg.json> --server sk-agent

# 2. moteur A : sk-agent
python scripts/benchmarks/agent_engine_ab.py run --engine sk-agent \
    --mcp-config <cfg.json> --prompt <scenario.md> \
    --runs 10 --prefix a1 --out <dir>/results/runs_A.jsonl

# 3. moteur B : Claude Code CLI
python scripts/benchmarks/agent_engine_ab.py run --engine claude-cli \
    --mcp-config <cfg.json> --prompt <scenario.md> \
    --runs 10 --prefix b1 --settings <settings.json> \
    --out <dir>/results/runs_B.jsonl

# 4. table de synthèse
python scripts/benchmarks/agent_engine_ab.py analyze <dir>/results/runs_*.jsonl

# 5. (optionnel) vérifier l'artefact réellement produit par chaque run
python scripts/benchmarks/agent_engine_ab.py run --engine claude-cli \
    --mcp-config <cfg.json> --prompt <scenario.md> \
    --runs 10 --prefix b1 --out <dir>/results/runs_B.jsonl \
    --artifact-checker scripts/benchmarks/checks/<verificateur>.py

# 6. re-vérifier un lot déjà mesuré (aucun moteur rejoué)
python scripts/benchmarks/agent_engine_ab.py verify \
    --artifact-checker scripts/benchmarks/checks/<verificateur>.py \
    --out <dir>/results/runs_B.verifie.jsonl <dir>/results/runs_B.jsonl
```

Le scénario `google_workspace` (#26967) est fourni avec son vérificateur
(`checks/google_workspace_scenario.py`) et son descripteur public
(`scenarios/google_workspace.scenario.json`). Le descripteur public ne contient
aucun compte ni identifiant Drive. Les valeurs sont injectées uniquement au
moment de l'exécution par variables d'environnement, et ne doivent jamais être
ajoutées au dépôt :

```powershell
$env:AGENT_ENGINE_MCP_CONFIG = '<chemin vers config MCP OAuth locale>'
$env:AGENT_ENGINE_GOOGLE_ACCOUNT = '<compte Google de test>'
$env:GOOGLE_TEST_FOLDER_ID = '<identifiant du dossier Drive de test>'
$env:GOOGLE_TEST_DOC_SUIVI_ID = '<identifiant du document de suivi>'
$env:GOOGLE_TEST_DOC_RETOURS_ID = '<identifiant du document de retours>'
python scripts/benchmarks/agent_engine_ab.py run --engine claude-cli `
    --mcp-config $env:AGENT_ENGINE_MCP_CONFIG `
    --prompt scripts/benchmarks/scenarios/google_workspace.email.md `
    --artifact-checker scripts/benchmarks/checks/google_workspace_scenario.py `
    --runs 10 --prefix b1 --out results/runs_B.jsonl
```

La configuration MCP et ces variables restent locales ; la configuration MCP
contient l'authentification OAuth et n'est jamais committée.

## Règles du protocole (mesures de terrain)

- **Le scénario se termine par un marqueur explicite** (`SCENARIO_OK`) :
  sans lui, l'organe ne peut pas distinguer un échec d'une réponse qui s'est
  arrêtée avant la fin.
- **Les runs d'un même moteur s'exécutent séquentiellement** s'ils écrivent
  dans le même support (un document partagé, par exemple) : deux runs
  parallèles y mélangent leurs marqueurs et le témoin externe ne peut plus
  attribuer les écritures.
- **Un témoin externe est plus fort que l'auto-rapport.** Le moteur qui
  déclare « j'ai écrit dans le document » peut se tromper ; relire le support
  (Drive, dépôt, base) est la mesure qui fait foi. Le témoin s'écrit par
  scénario, hors de cet organe, parce qu'il dépend du support — mais
  l'organe sait l'**appeler** (`--artifact-checker`) et le rejouer sur un lot
  déjà mesuré (`verify`).
- **Les préfixes de run sont distincts par moteur** (`a1`, `b1`…) : un même
  identifiant partagé entre moteurs rend le témoin externe ambigu.
- **L'authentification reste celle du serveur MCP** (OAuth local, variables
  d'environnement du fichier de configuration). Aucun jeton n'est passé en
  ligne de commande ni écrit par l'organe.

## Limites connues

- L'extraction des jetons est **best-effort** : un sk-agent qui ne rend pas
  son bloc `usage` produit `{}`, ce qui n'est pas la même chose que zéro jeton.
- Le marqueur mesure la **réussite déclarée**, pas la réussite vérifiée :
  sans `--artifact-checker`, l'organe ne mesure que l'auto-rapport, et la
  table de synthèse le dit.
- Les deux moteurs n'ont pas les mêmes capacités : le CLI rend un modèle et
  un coût par run, sk-agent rend des étapes. La table les compare sur les
  grandeurs communes (réussite, latence, jetons) et laisse le reste au
  compte-rendu.
- Le comparatif est **local à une machine et à une date** : il ne vaut que
  pour la configuration mesurée, pas pour « sk-agent en général ».
