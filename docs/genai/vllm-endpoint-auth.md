# Contrat d'authentification vLLM — la clé propagée authentifie-t-elle l'endpoint ?

**Issue d'origine :** [#28498](https://github.com/jsboige/CoursIA/issues/28498) ·
**Organe :** `scripts/genai-stack/core/endpoint_auth.py` (CLI `genai.py auth check-endpoints`) ·
**Mesure du 2026-12-01 :** siege `myia-ai-01:CoursIA-2`.

## Le contrat

Les carnets GenAI lisent `VLLM_API_KEY` et pointent sur un endpoint vLLM. Quand l'un ou
l'autre manque, le carnet prend un **repli en dur** :

```python
vllm_base = os.environ.get('VLLM_BASE_URL') or "http://192.168.0.47:5002/v1"
```

Le contrat qui en découle : **la clé propagée doit authentifier l'endpoint que le repli
désigne**. Quand ce n'est pas le cas, chaque appel LLM renvoie `401` et le carnet ne le dit
pas — la dégradation est **silencieuse** (c'est ce que l'issue a constaté le 2026-11-25).

## Ce que l'organe mesure

`genai.py auth check-endpoints` répond à cette question, côté siège :

1. **Découverte** — les endpoints que les carnets désignent sont lus **dans les carnets
   eux-mêmes** (analyse syntaxique de l'arbre de l'AST, repli lexical pour les
   **cellules que l'analyse syntaxique refuse** dans la famille GenAI ; la part
   exacte et la date de la mesure sont tenues par l'organe, pas par ce document).
   Une liste recopiée dériverait au premier carnet corrigé.
2. **Sonde** — `GET <base>/models` avec la clé propagée, pour chaque cible.
3. **Verdict** — par cible : `COMPATIBLE` (2xx), `REFUSEE` (401/403), `INJOIGNABLE`
   (réseau), `AUTRE` (autre code HTTP).

La **clé n'est jamais affichée** : ni dans le rapport, ni dans la sortie JSON.

| Code de sortie | Sens |
|---|---|
| `0` | toutes les cibles sondées sont compatibles |
| `1` | au moins une cible **refuse** la clé — le 401 silencieux est confirmé |
| `2` | clé absente du `.env` — mesure impossible |
| `3` | au moins une cible **injoignable** — mesure impossible sur cette cible |

Un réseau tombé ne forge jamais un rouge (ni un vert) : il rend `3`, qui n'est pas un verdict.

## Mesure du 2026-12-01

Sur ce siège, `.env` GenAI = `MyIA.AI.Notebooks/GenAI/.env` (gitignoré, alimenté par
`render_envs.py`) : `VLLM_API_KEY` présente, **`VLLM_BASE_URL` absente** — d'où le repli en
dur dans les carnets.

**3 cibles** sur l'arbre réel (`python scripts/genai-stack/genai.py auth check-endpoints
--env-file <chemin>`, code de sortie **0**) :

| Cible | Carnets | Verdict |
|---|---|---|
| `http://127.0.0.1:5002/v1` | 1 (`Audio-03-05-MCP-Audio-Python`) | `COMPATIBLE` (HTTP 200, 2 modèles) — le vLLM **de ce siège** |
| `http://127.0.0.1:8001` | 1 (`_research/e2e_quant_validation`) | `AUTRE` (HTTP 404 — vLLM Z-Image, sans route `/models` OpenAI) |
| `http://192.168.0.47:5002/v1` | 9 (`Audio-03-3`, `Audio-04-6`, `Audio-04-1`, `09c`, `09d`, `Texte-10-Inference-LLM-Locale-Python`, `Texte-10b-Inference_Mechanics-Python`, `10c`, `Texte-24-Generative_Agents_MiniMonde-Python`) | `COMPATIBLE` (HTTP 200, 2 modèles) |

> Sortie rejouée sur l'arbre de la branche, le 2026-12-01 :
> `[COMPATIBLE] http://127.0.0.1:5002/v1 — HTTP 200, 2 modèle(s)` ·
> `[AUTRE] http://127.0.0.1:8001 — HTTP 404` ·
> `[COMPATIBLE] http://192.168.0.47:5002/v1 — HTTP 200, 2 modèle(s)`.

**Une mesure antérieure à 4 cibles était périmée** : le carnet `RAG-09-KernelMemory-Multimodal-Python`
ne désigne plus l'endpoint medium sur l'arbre courant (son repli a été renommé
`CLAUDISH_BASE_URL` sur `main`), donc l'organe ne le découvre plus — il ne le cherchait pas
aussi, il l'a constaté. C'est le comportement voulu : une liste recopiée aurait gardé une
cible morte, une découverte dans les carnets la suit.

**Le 401 du 2026-11-25 ne se reproduit pas aujourd'hui** : la clé propagée authentifie le
repli en dur. La mesure de l'issue datait de sa rédaction ; le rôle de la clé a changé
depuis. C'est pourquoi l'organe existe : la question « la clé authentifie-t-elle le repli ? »
se repose à chaque rotation de clé, au lieu d'être découverte par un carnet qui n'affiche
rien.

**Le `.env` est gitignoré** : un worktree neuf ne le porte pas. Le contrôle y rend alors
`clé absente — mesure impossible` (code **2**) et **ne forge aucun verdict** ; pour le
rejouer depuis un worktree, passer `--env-file <chemin>` ou lancer depuis le clone qui
porte le `.env`.

## Ce que l'organe ne fait pas

Il **ne change aucun carnet et ne touche aucun secret**. Les trois options de l'issue
restent au propriétaire de la pile (`ai-01:vllm`) et au propriétaire du routage des secrets
(`ai-01`) :

- **(a)** propager la clé du backend medium sous le nom que les carnets lisent ;
- **(b)** aligner le repli des carnets sur l'endpoint que la clé propagee authentifie —
  cela modifie des carnets et **impose une ré-exécution** (C.2) ;
- **(c)** documenter le contrat — c'est ce document.

Ce que l'organe apporte dans tous les cas : la question cesse d'être une hypothèse, elle
devient une **mesure rejouable** sur n'importe quel siège (`genai.py auth check-endpoints`).

## Témoins

`scripts/genai-stack/tests/test_genai_stack_endpoint_auth.py` — 14 témoins, sans réseau (la
sonde est injectée). Contre-épreuve par mutation : chaque règle a un témoin qui **tombe**
quand la règle tombe (découverte trop large, `VLLM_MORT` pris pour une cible, une base d'un
autre fournisseur prise pour une cible vLLM, un 401 classé compatible, une cible injoignable
classée compatible, une clé absente classée présente, une cible sans clé rendue
« injoignable » alors que la sonde n'a pas été exécutée).

## Voir aussi

- [#28498](https://github.com/jsboige/CoursIA/issues/28498) — la mesure d'origine et les trois options.
- [secrets-management.md](secrets-management.md) — `master.env` → `render_envs.py` → `.env` par famille.
- [genai-services.md](genai-services.md) — architecture des services GenAI.
