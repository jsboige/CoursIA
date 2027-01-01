#!/usr/bin/env python3
"""Support des tests du fournisseur Anthropic du moteur T3 (#35372, étape 1).

Le préfixe ``_`` sort ce module de la collecte pytest : il ne porte aucun test,
seulement les fabriques et remplaçants partagés par
``test_anthropic_provider.py`` et ``test_translate_batch.py`` (même genre que
``scripts/tests/_bash_resolution.py``). Le dossier ne porte pas de
``__init__.py`` et ``pytest.ini`` fige ``--import-mode importlib`` : les tests
ajoutent leur dossier à ``sys.path`` avant de l'importer.

Aucune fonction d'ici n'atteint le réseau : ``urlopen`` est remplacé et les
appels au moteur sont stubbés par les tests.
"""
from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
TRANSLATION_DIR = HERE.parent
REPO_ROOT = HERE.parents[2]
sys.path.insert(0, str(TRANSLATION_DIR))

import anthropic_provider as ap  # noqa: E402
import translate_batch as tb  # noqa: E402
import translate_csv as t3  # noqa: E402

# Clé factice des tests : ce n'est une clé de rien du tout.
FAKE_KEY = "cle-de-test"

# Variables qui changent le comportement du vrai script : un test qui le lance
# en processus séparé ne les hérite jamais du poste.
CLI_ENV_OUT = ("TRANSLATE_ENABLED", "ANTHROPIC_API_KEY", "TRANSLATE_MODEL",
               "TRANSLATE_MODEL_ANTHROPIC")

# Consigne d'origine de translate_markdown (main avant #35372), épinglée ici.
SYSTEM_PROMPT = (
    "You are a professional translator for CoursIA, a French educational repository "
    "of AI notebooks (machine learning, symbolic AI, probabilistic programming). "
    "You translate pedagogical Markdown content from French.")


def user_prompt(lang_name, fr_text):
    """Message utilisateur d'origine de translate_markdown (main avant #35372)."""
    return (
        f"Translate the following French Markdown into {lang_name}.\n"
        "STRICT RULES:\n"
        "- Preserve ALL fenced code blocks (```...```), inline code (`...`), and math "
        "($...$, $$...$$) EXACTLY as-is. Never translate code or formulas — only the "
        "prose around them.\n"
        "- Preserve Markdown structure (headings #, lists -/*, links [text](url), "
        "blockquotes >, tables). Keep the same number and order of structural elements.\n"
        "- Keep proper nouns, library/API names, and identifiers consistent.\n"
        "- Write in the target language's native script (Cyrillic for Russian, CJK for "
        "Chinese, Arabic script for Arabic/Persian).\n"
        "- Return ONLY the translated Markdown. No explanation, no fences around the "
        "whole output, no preamble.\n\n"
        f"FRENCH MARKDOWN TO TRANSLATE:\n{fr_text}")


def never(message):
    """Fonction qui échoue : posée à la place d'un appel qui ne doit pas partir."""
    def _fail(*args, **kwargs):
        raise AssertionError(message)
    return _fail


def no_network(monkeypatch):
    """Corps de la fixture autouse : réseau refusé, clé d'environnement ôtée."""
    monkeypatch.setattr(ap.urllib.request, "urlopen",
                        never("réseau interdit : ce test devait remplacer urlopen"))
    monkeypatch.delenv("ANTHROPIC_API_KEY", raising=False)


def row(cell_id="c1", cell_type="markdown", text_fr="", **extra):
    """Ligne CSV minimale avec toutes les colonnes canoniques vides."""
    r = {col: "" for col in t3.CSV_COLUMNS}
    r.update(notebook="nb.ipynb", cell_id=cell_id, cell_type=cell_type,
             src_lang="fr", text_fr=text_fr)
    r.update(extra)
    return r


def write_csv(path, rows):
    path.parent.mkdir(parents=True, exist_ok=True)
    t3.write_csv(str(path), rows)
    return path


class FakeResponse:
    """Réponse HTTP minimale (contexte + read), corps en mémoire."""

    def __init__(self, body):
        self._body = body.encode("utf-8")

    def read(self):
        return self._body

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        return False


def fake_urlopen(monkeypatch, responses):
    """Remplace ``urlopen`` : enregistre (url, méthode, corps, en-têtes) et répond
    dans l'ordre de ``responses``."""
    calls = []

    def _open(req, timeout=240):
        calls.append({
            "url": req.full_url,
            "method": req.get_method(),
            "data": json.loads(req.data.decode("utf-8")) if req.data else None,
            "headers": {k.lower(): v for k, v in req.header_items()},
        })
        return FakeResponse(responses[len(calls) - 1])
    monkeypatch.setattr(ap.urllib.request, "urlopen", _open)
    return calls


def stub_anthropic(calls, usage=(100, 50), stop="end_turn", text=None):
    """Remplaçant de translate_markdown_anthropic (aucun réseau)."""
    def _fake(fr_text, target_lang, model=None, key=None, base_url=None, **kw):
        calls.append((target_lang, model, base_url))
        body = f"[{target_lang}] {fr_text}" if text is None else text
        return (body, 0.01,
                {"input_tokens": usage[0], "output_tokens": usage[1], "stop_reason": stop})
    return _fake


def no_sleep(monkeypatch):
    monkeypatch.setattr(t3.time, "sleep", lambda seconds: None)


def lot_request(idx, lang, cell_id, src_hash, notebook="nb.ipynb", cell_type="markdown"):
    """Entrée du fichier d'état d'un lot : la ligne visée au moment du dépôt."""
    return {"custom_id": f"c{idx}-{lang}", "idx": idx, "lang": lang,
            "notebook": notebook, "cell_id": cell_id, "src_hash": src_hash,
            "cell_type": cell_type}


def lot_state(requests, batch_id="lot_42"):
    """Fichier d'état d'un lot déposé et non relevé."""
    return {"batch_id": batch_id, "model": "m", "count": len(requests),
            "submitted_at": "2026-12-28T00:00:00Z", "price_in": 1.0, "price_out": 5.0,
            "collected": False, "requests": requests}


def ok_result(cid, text, inp=1_000_000, out=0, stop="end_turn"):
    """Ligne de résultat d'un lot : requête réussie."""
    return {"custom_id": cid, "result": {"type": "succeeded", "message": {
        "content": [{"type": "text", "text": text}], "stop_reason": stop,
        "usage": {"input_tokens": inp, "output_tokens": out}}}}


def ko_result(cid, error="overloaded_error"):
    """Ligne de résultat d'un lot : requête en échec."""
    return {"custom_id": cid, "result": {"type": "errored", "error": {"type": error}}}


def read(path):
    """Lit un fichier JSON."""
    return json.loads(Path(path).read_text(encoding="utf-8"))


def ended_lot(monkeypatch, lignes, reads=None):
    """Lot terminé : l'état se lit, les résultats sont ``lignes`` (aucun réseau)."""
    reads = [] if reads is None else reads
    monkeypatch.setattr(tb, "get_batch",
                        lambda bid, key, base_url=None: {"processing_status": "ended"})
    monkeypatch.setattr(tb, "fetch_batch_results",
                        lambda bid, key, base_url=None: reads.append(1) or lignes)
    return reads


def run_cli(argv, cwd, env_extra=None):
    """Lance le vrai script, sans gate ni clé, dans un processus séparé."""
    env = {k: v for k, v in os.environ.items() if k not in CLI_ENV_OUT}
    env.update(env_extra or {})
    env["PYTHONIOENCODING"] = "utf-8"
    return subprocess.run(
        [sys.executable, str(TRANSLATION_DIR / "translate_csv.py"), *argv],
        cwd=str(cwd), env=env, capture_output=True, text=True, encoding="utf-8", timeout=180)


def cli_argv(csv_path, *extra):
    """Arguments de ``translate_csv.main`` pour ce CSV."""
    return ["translate_csv.py", "--csv", str(csv_path), *extra]
