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
| Taux de réussite | marqueur de fin de scénario (`SCENARIO_OK`) | le **scénario** décide du marqueur ; c'est le premier contrat entre l'organe et le scénario |
| Artefact produit | témoin d'artefact (voir ci-dessous) | le marqueur est un **auto-rapport** : sans témoin, l'organe ne mesure que lui, et le dit |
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

Ce témoin s'exprime de **deux façons**, qui sont deux expressions du *même*
contrat : le banc ne les distingue pas, et chacune rend le même couple
`{"ok": bool, "detail": str}`.

| Expression | Ce qu'elle demande | Pour qui |
|---|---|---|
| `--artifact-checker <fichier.py>` | un fichier Python exposant `verify(record)` (synchrone) ou `verify_async(record)` (coroutine) | un scénario dont l'artefact se vérifie par une logique qu'aucun motif générique ne décrit |
| `--expect <declaration.json>` | une **déclaration** : des motifs et des attentes, relus par le serveur | un scénario dont l'artefact se vérifie par des critères génériques (un fichier existe, son contenu contient telle section) |

Les deux sont **exclusives** : un run porte un seul verdict d'artefact, donc
un seul champ `artifact_ok` dans le record et une seule colonne « artefact »
dans la table.

| Cas | Ce que l'organe enregistre |
|---|---|
| aucun témoin fourni | `artifact_ok: null`, `measured: "auto-rapport seul"` ; la table affiche `n/a` et une ligne d'avertissement explicite |
| témoin `ok` | `artifact_ok: true`, le run reste réussi |
| témoin `ko` | `artifact_ok: false`, **le run échoue** même si le moteur a écrit `SCENARIO_OK` |
| témoin en erreur | `artifact_ok: false` (fail-closed) : on ne déclare pas un artefact produit quand la vérification n'a pas pu aboutir |

Le témoin ne dépend que du `run_id` du record : un lot déjà mesuré peut
donc être **re-vérifié** (`verify`) sans rejouer les moteurs.

### Le témoin déclaratif (`--expect`)

L'identifiant que l'agent annonce est extrait de **sa sortie**, puis **relu
par le serveur** : la parole de l'agent est une déclaration, jamais une
preuve.

```json
{
  "extract": {"doc_id": "SCENARIO_OK doc=([A-Za-z0-9_-]+)"},
  "checks": [
    {
      "id": "doc-annonce-trouve",
      "tool": "search_drive_files",
      "args": {"user_google_email": "<compte>", "query": "name contains '...'"},
      "expect": {"count": {"pattern": "^- Name: ", "at_least": 1}}
    },
    {
      "id": "doc-annonce-lisible",
      "tool": "get_drive_file_content",
      "args": {"user_google_email": "<compte>", "file_id": "{doc_id}"},
      "expect": {"text_all": ["section attendue"], "text_none": ["TODO"]}
    }
  ]
}
```

`extract` : expressions régulières appliquées à la sortie de l'agent ; le
groupe capturé devient une valeur nommée, utilisable dans les arguments sous
la forme `{nom}`. Une valeur non extraite fait **échouer** le check qui
l'utilise — l'absence de preuve n'est jamais un succès.

`expect` (facultatif) :

| Clé | Sens |
|---|---|
| `count` | `{"pattern": <motif>, "at_least": N, "at_most": M}` — nombre d'éléments trouvés dans la **sortie texte** de l'outil (un serveur MCP rend souvent du texte, pas du JSON : c'est le motif qui identifie un élément) |
| `text_all` / `text_any` / `text_none` | fragments de texte présents / alternatives / interdits |
| `json_equals` | chemin pointé → valeur attendue, pour les serveurs qui rendent du JSON |
| `ignore_case` | insensibilise à la casse pour les comparaisons de texte |

Le serveur qui relit l'artefact n'est pas nécessairement celui du moteur :
`--verify-mcp-config` et `--verify-server` le désignent.

L'organe `verify_scenario_artifact.py` s'emploie aussi seul, pour rejouer
une déclaration sur une sortie d'agent déjà enregistrée :

```bash
python scripts/benchmarks/verify_scenario_artifact.py \
    --mcp-config <cfg.json> --server google-workspace \
    --expect <declaration.json> --agent-output <sortie.txt>
```

Code de retour `0` si l'artefact est vérifié, `1` sinon.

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

# 5bis. (variante) vérifier l'artefact par une déclaration JSON
python scripts/benchmarks/agent_engine_ab.py run --engine claude-cli \
    --mcp-config <cfg.json> --prompt <scenario.md> \
    --runs 10 --prefix b1 --out <dir>/results/runs_B.jsonl \
    --expect <declaration.json> \
    --verify-mcp-config <cfg.json> --verify-server google-workspace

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

Sous macOS et Linux :

```bash
export AGENT_ENGINE_MCP_CONFIG='<chemin vers config MCP OAuth locale>'
export AGENT_ENGINE_GOOGLE_ACCOUNT='<compte Google de test>'
export GOOGLE_TEST_FOLDER_ID='<identifiant du dossier Drive de test>'
export GOOGLE_TEST_DOC_SUIVI_ID='<identifiant du document de suivi>'
export GOOGLE_TEST_DOC_RETOURS_ID='<identifiant du document de retours>'
python scripts/benchmarks/agent_engine_ab.py run --engine claude-cli \
    --mcp-config "$AGENT_ENGINE_MCP_CONFIG" \
    --prompt scripts/benchmarks/scenarios/google_workspace.email.md \
    --artifact-checker scripts/benchmarks/checks/google_workspace_scenario.py \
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
  l'organe sait l'**appeler** (`--artifact-checker` pour un code Python,
  `--expect` pour une déclaration) et le rejouer sur un lot déjà mesuré
  (`verify`).
- **Les préfixes de run sont distincts par moteur** (`a1`, `b1`…) : un même
  identifiant partagé entre moteurs rend le témoin externe ambigu.
- **L'authentification reste celle du serveur MCP** (OAuth local, variables
  d'environnement du fichier de configuration). Aucun jeton n'est passé en
  ligne de commande ni écrit par l'organe.

## Limites connues

- L'extraction des jetons est **best-effort** : un sk-agent qui ne rend pas
  son bloc `usage` produit `{}`, ce qui n'est pas la même chose que zéro jeton.
- Le marqueur mesure la **réussite déclarée**, pas la réussite vérifiée :
  sans témoin d'artefact, l'organe ne mesure que l'auto-rapport, et la
  table de synthèse le dit.
- Le témoin déclaratif (`--expect`) **lit la sortie de l'agent** pour y
  trouver l'identifiant annoncé : il dépend donc de ce que le moteur
  imprime, pas seulement du support. Un moteur qui n'annonce rien fait
  échouer le check — l'absence de preuve n'est pas un succès.
- Les deux moteurs n'ont pas les mêmes capacités : le CLI rend un modèle et
  un coût par run, sk-agent rend des étapes. La table les compare sur les
  grandeurs communes (réussite, latence, jetons) et laisse le reste au
  compte-rendu.
- Le comparatif est **local à une machine et à une date** : il ne vaut que
  pour la configuration mesurée, pas pour « sk-agent en général ».
