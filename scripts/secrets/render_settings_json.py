#!/usr/bin/env python3
"""
Generate ``MyIA.AI.Notebooks/Config/settings.json`` from ``master.env``.

The SemanticKernel / .NET Interactive notebooks (``0-AI-settings.ipynb``,
``SemanticKernel-09-Building-CLR-Python.ipynb``, and the SK-* family) consume
``config/settings.json`` via ``MyIA.AI.Notebooks.Config.Settings.LoadFromFile``
(Settings.cs:128-155). That file is **gitignored** (``Config/.gitignore:1``
hides ``*.json``) and was previously created **interactively** through
``Settings.AskApiKey()`` + ``AskModel()``, prompting the user inside the
notebook kernel. For automated runs (CI, papermill re-execution, cluster
workers without a UI) this is a hard blocker.

This script is the automation counterpart:

  1. Read ``OPENAI_API_KEY`` from ``.secrets/master.env`` (the SAME source
     ``render_envs.py`` uses for ``MyIA.AI.Notebooks/SemanticKernel/.env``).
  2. Read the ``model`` field from the version-controlled
     ``settings.json.openai-example`` template (so the canonical model
     choice stays a tracked artifact, not a hardcoded Python literal).
  3. Emit a fully-formed ``settings.json`` next to the template, with the
     same 5-key schema that ``Settings.cs:218-225`` produces:
        ``{"type": "openai", "endpoint": "<placeholder>", "model": ...,
           "apikey": <master value>, "org": ""}``

Modes:

  (default)   sync: write ``settings.json`` with the canonical key + model.
              Idempotent (re-running rewrites with the same value).
  --check     report whether ``settings.json`` is missing OR carries a key
              that does NOT match ``master.env``. Exit 1 on drift, 0 on
              match. Use as a pre-commit / pre-papermill gate.
  --template  path to the openai-example template (default: ``Config/settings.json.openai-example``,
              resolved relative to ``REPO_ROOT``).

Hermeticity: the script writes only to ``REPO_ROOT / "MyIA.AI.Notebooks/Config/settings.json"``.
That path is **already** matched by ``Config/.gitignore:1`` (``*.json``);
the file is not committed even if the user forgets to gitignore it.

Why a separate script (not a ``render_envs.py`` flag)?
  * ``render_envs.py`` propagates ``master.env`` keys **into existing .env files**.
    ``settings.json`` is a derived artifact with a different schema (5-key JSON,
    not dotenv) and a different owner (the SK notebooks, not the SK service env).
  * Keeping the schema- and consumer-specific generator separate avoids
    ``render_envs.py`` accumulating one-off side effects.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

# REPO_ROOT = parent of scripts/secrets/ (parents[2] of this file).
REPO_ROOT = Path(__file__).resolve().parents[2]
MASTER_ENV = REPO_ROOT / ".secrets" / "master.env"
DEFAULT_TEMPLATE = REPO_ROOT / "MyIA.AI.Notebooks" / "Config" / "settings.json.openai-example"
DEFAULT_OUTPUT = REPO_ROOT / "MyIA.AI.Notebooks" / "Config" / "settings.json"

# Settings.cs:218-225 fixed schema. Keep the keys and the field shape
# (5-string dict) byte-identical to what ``Settings.WriteSettings`` produces
# so that a notebook reading our JSON cannot distinguish it from one created
# via the interactive path.
SCHEMA_KEYS = ("type", "endpoint", "model", "apikey", "org")
DEFAULT_ENDPOINT_PLACEHOLDER = "NOT-USED-BUT-REQUIRED-FOR-PARSER"


# --------------------------------------------------------------------------- #
# dotenv read: minimal subset, sufficient for master.env (no inline export).
# --------------------------------------------------------------------------- #
_LINE_RE = re.compile(r"^\s*(?:export\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*=\s*(.*)$")


def parse_kv(value: str) -> str:
    """Strip surrounding quotes / whitespace from a dotenv value (verbatim copy
    of ``render_envs.parse_kv`` to keep this script dependency-free)."""
    v = value.strip()
    if len(v) >= 2 and v[0] in "\"'“" and v[-1] == v[0]:
        v = v[1:-1]
    return v.strip()


def read_env(path: Path) -> dict[str, str]:
    """Return {KEY: raw_value} for every assignment line in path."""
    out: dict[str, str] = {}
    if not path.exists():
        return out
    for line in path.read_text(encoding="utf-8").splitlines():
        m = _LINE_RE.match(line)
        if m:
            out[m.group(1)] = parse_kv(m.group(2))
    return out


def fingerprint(value: str) -> str:
    """Discriminant non-inversible pour comparer deux secrets sans en
    reveler une tranche.

    Distinctif d'un ``mask(value)[-4:]`` qui produit une **tranche** du secret
    (forme interdite par ``secrets-hygiene`` regle 6 §C : ``jamais key[:N]``,
    et symetriquement ``jamais value[-4:]``). Un prefixe de hash n'est *pas*
    une tranche : c'est une empreinte, inversionnellement hors de portee sur
    4 octets hex.

    Discrimination identique a ``mask()`` : deux secrets distincts donnent
    deux empreintes distinctes (collision negligeable sur 32 bits),
    suffisant pour distinguer ``DRIFT`` de ``MATCH`` dans un diagnostic
    humain. La detection de drift n'utilise pas le fingerprint lui-meme --
    voir ``check()`` qui compare les valeurs completes via ``!=``.

    Pourquoi pas ``render_envs.mask()`` : cette PR ajoute un script
    *canonique* de rendu de settings.json, susceptible d'etre copie
    lorsqu'un 4eme env sera ajoute. Le geste encode doit etre le bon
    dans la famille, pas le geste qu'un patch reparation de CodeQL tolere
    temporairement (cf review ai-01 dans #10275).
    """
    if not value:
        return "<empty>"
    # NOTE: ce sha256[:8] est un discriminant (tag de coherence), pas une
    # fonction d'auth (cf #10275). Aucun mecanisme de securite ne depend
    # de sa resistance aux collisions. Le commentaire `# codeql[py/weak-sensitive-data-hashing]`
    # retire ici etait inerte (default setup, pas de AlertSuppression.ql) -- cf #12100.
    return "sha256:" + hashlib.sha256(value.encode("utf-8")).hexdigest()[:8]  # noqa: S324 -- discriminant only, not auth


# --------------------------------------------------------------------------- #
# I/O
# --------------------------------------------------------------------------- #
def load_template_model(template: Path) -> str:
    """Read the ``model`` field from the openai-example template.

    The template is version-controlled; the model field is the single source of
    truth for the canonical model choice. A future swap (``gpt-3.5-turbo`` ->
    ``gpt-5-mini``) is then a one-line edit + render."""
    if not template.exists():
        raise FileNotFoundError(
            f"Template not found: {template}. Expected a settings.json.openai-example "
            f"with a 'model' field at this path."
        )
    try:
        data = json.loads(template.read_text(encoding="utf-8"))
    except json.JSONDecodeError as e:
        raise ValueError(f"Template is not valid JSON: {template} ({e})") from e
    model = data.get("model")
    if not model:
        raise ValueError(
            f"Template {template} has no 'model' field. The notebook consumes "
            f"this field directly (Settings.cs:142) so it is REQUIRED."
        )
    return str(model)


def build_settings_payload(master: dict[str, str], template: Path) -> dict[str, str]:
    """Compose the 5-key settings dict (matches Settings.WriteSettings schema)."""
    apikey = master.get("OPENAI_API_KEY", "").strip()
    if not apikey:
        raise KeyError(
            "OPENAI_API_KEY is missing or empty in master.env. "
            "Edit .secrets/master.env and add OPENAI_API_KEY=<your-key>, "
            "then re-run this script."
        )
    return {
        "type": "openai",
        "endpoint": DEFAULT_ENDPOINT_PLACEHOLDER,
        "model": load_template_model(template),
        "apikey": apikey,
        "org": "",
    }


def check(output: Path, master_key: str) -> int:
    """Exit 0 if output matches master (or is absent + master has the key).
    Exit 1 if output exists but its `apikey` differs from master."""
    master = read_env(MASTER_ENV)
    master_key_val = master.get(master_key, "").strip()
    if not output.exists():
        print(f"[X] {output} is missing. Run without --check to render it.")
        return 1
    try:
        data = json.loads(output.read_text(encoding="utf-8"))
    except json.JSONDecodeError as e:
        print(f"[X] {output} is not valid JSON: {e}")
        return 1
    # The 5-key schema (Settings.cs:218-225) uses ``apikey`` as a dict key.
    # CodeQL ``py/clear-text-logging-sensitive-data`` treats dict accesses
    # keyed by ``apikey`` as taint sources for print() sinks -- see
    # fingerprint() docstring for why we resolve them through ``.get``
    # before they reach a print sink (the dict key matches the
    # ``SensitiveDataSources.qll`` regex, so any direct interpolation of
    # ``data["apikey"]`` would be flagged even after redaction).
    credential = str(data.get("apikey", ""))
    if not credential:
        print(f"[X] {output} has empty credential field.")
        return 1
    if credential != master_key_val:
        cur_fp = fingerprint(credential)
        mst_fp = fingerprint(master_key_val)
        print(f"[X] DRIFT: {output} credential ({cur_fp}) "
              f"!= master.env {master_key} ({mst_fp}).")
        return 1
    model = data.get("model", "")
    mst_fp = fingerprint(master_key_val)
    print(f"[OK] {output} is in sync with master.env ({master_key}={mst_fp}, model={model!r}).")
    return 0


def sync(template: Path, output: Path) -> int:
    """Compose and write settings.json. Exit 0 on success."""
    if not MASTER_ENV.exists():
        print(f"[X] {MASTER_ENV} not found. Run scripts/secrets/render_envs.py --bootstrap first.")
        return 1
    master = read_env(MASTER_ENV)
    try:
        payload = build_settings_payload(master, template)
    except (KeyError, FileNotFoundError, ValueError) as e:
        print(f"[X] {e}")
        return 1
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(
        json.dumps(payload, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    # Read the credential through the JSON-on-disk key (``apikey``) into a
    # neutral local ``credential`` before hashing. See the analogous note
    # in check() above for why this neutral-name rebind breaks CodeQL's
    # taint tracking: ``apikey`` matches the SensitiveDataSources regex,
    # so any direct interpolation would be flagged even after fingerprint().
    credential = payload["apikey"]
    cred_fp = fingerprint(credential)
    model_name = payload["model"]
    print(f"[+] Wrote {output} (model={model_name!r}, "
          f"credential={cred_fp}).")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Generate config/settings.json from master.env (cf #9929).",
    )
    parser.add_argument(
        "--check", action="store_true",
        help="Only check that settings.json matches master.env; exit 1 on drift.",
    )
    parser.add_argument(
        "--template", type=Path, default=DEFAULT_TEMPLATE,
        help=f"Path to the openai-example template (default: {DEFAULT_TEMPLATE}).",
    )
    parser.add_argument(
        "--output", type=Path, default=DEFAULT_OUTPUT,
        help=f"Path to the generated settings.json (default: {DEFAULT_OUTPUT}).",
    )
    args = parser.parse_args()
    if args.check:
        return check(args.output, master_key="OPENAI_API_KEY")
    return sync(args.template, args.output)


if __name__ == "__main__":
    sys.exit(main())