"""Tests du relais du verdict de la garde des liens du site (#35726, critere 7).

Le relais transporte un verdict (vert, rouge, annule) vers **un seul**
commentaire sur une issue de suivi, reecrit en place. Trois familles de
defauts sont verrouillees ici :

* le verdict deduit des ``outcome`` des etapes (une annulation n'est pas
  un vert) ;
* la forme du corps (marqueur toujours present, formule de fin toujours
  presente, liste des liens casses bornee) ;
* la relecture du corps **publie** (gh-posting-hygiene, regle 2) : un
  corps trop court, un corps qui se parse en JSON portant une cle
  ``body``, ou un corps different de celui envoye sont refuses.
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path
from types import SimpleNamespace

import pytest
import yaml

CI_DIR = Path(__file__).resolve().parents[1] / "ci"
SCRIPT = CI_DIR / "site_links_relay.py"
WORKFLOW = (Path(__file__).resolve().parents[2] / ".github" / "workflows"
            / "site-links-post-deploy.yml")

REPO = "owner/name"
ISSUE = 4242
RUN_URL = "https://github.com/owner/name/actions/runs/1"
STAMP = "2026-12-30T01:33:08Z"

#: Etat du site mesure le 2026-12-30 : 3258 liens extraits, 143 casses.
MEASURED_REPORT = {
    "checked": 3258,
    "ok": 3115,
    "broken": [{"url": f"https://example.test/b{i}", "status": 404,
                "source_pages": ["https://example.test/catalog"]}
               for i in range(143)],
    "raw_ipynb": [{"href": "a.ipynb", "source_page": "https://example.test/"}],
    "instrument_errors": [],
    "warnings": [],
    "extracted": 3258,
    "max_links": None,
}


def _load():
    sys.path.insert(0, str(CI_DIR))
    import site_links_relay as mod  # noqa: WPS433
    return mod


# ---------------------------------------------------------------------------
# 1. Verdict deduit des outcome des etapes
# ---------------------------------------------------------------------------


@pytest.mark.parametrize(("links", "lot", "expected"), [
    ("success", "success", "success"),
    ("failure", "success", "failure"),
    ("success", "failure", "failure"),
    ("cancelled", "success", "cancelled"),
    ("success", "cancelled", "cancelled"),
    ("cancelled", "failure", "cancelled"),   # l'annulation prime
    ("skipped", "skipped", "failure"),       # etape amont sautee : inconnu
    ("success", "skipped", "success"),
])
def test_verdict_of(links, lot, expected) -> None:
    mod = _load()
    assert mod.verdict_of(links, lot) == expected


# ---------------------------------------------------------------------------
# 2. Forme du corps
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("verdict", ["success", "failure", "cancelled"])
def test_body_keeps_marker_and_closing_formula_in_every_state(verdict) -> None:
    """Un etat courant, pas un mur : le marqueur et la fin ne changent jamais."""
    mod = _load()
    body = mod.build_body(verdict, MEASURED_REPORT, RUN_URL, STAMP, "success")
    assert body.startswith(mod.MARKER)
    assert "#35726" in body
    assert RUN_URL in body
    assert STAMP in body
    assert mod.MARKER not in body[len(mod.MARKER):]


def test_success_body_is_green_and_does_not_list_links() -> None:
    mod = _load()
    clean = dict(MEASURED_REPORT, broken=[], checked=3258, ok=3258)
    body = mod.build_body("success", clean, RUN_URL, STAMP, "success")
    assert "**Garde des liens du site publie : VERT**" in body
    assert "ECHEC" not in body and "ANNULE" not in body
    assert "**0 casse(s)** sur 3258 sonde(s)" in body
    assert "3258 liens extraits" in body


def test_failure_body_lists_broken_links_and_is_bounded() -> None:
    """Le rouge cite les liens casses, en nombre borne (le rapport a la totalite)."""
    mod = _load()
    body = mod.build_body("failure", MEASURED_REPORT, RUN_URL, STAMP, "success")
    assert "**Garde des liens du site publie : ECHEC**" in body
    assert f"**{len(MEASURED_REPORT['broken'])} casse(s)**" in body
    assert f"{mod.MAX_LISTED} premiers sur 143" in body
    listed = [line for line in body.splitlines()
              if line.startswith("- 404 ")]
    assert len(listed) == mod.MAX_LISTED
    assert "**1**" in body  # carnet .ipynb brut


def test_failure_body_relays_instrument_errors() -> None:
    """Une erreur d'instrument est relayee telle quelle : ce n'est pas un lien casse."""
    mod = _load()
    report = dict(MEASURED_REPORT, broken=[], checked=0, ok=0,
                  instrument_errors=["probe failed: https://x (timeout)"])
    body = mod.build_body("failure", report, RUN_URL, STAMP, "success")
    assert "  - instrument : probe failed: https://x (timeout)" in body
    assert "Liens casses" not in body


def test_cancelled_body_says_the_verdict_is_unknown() -> None:
    mod = _load()
    body = mod.build_body("cancelled", None, RUN_URL, STAMP, "cancelled")
    assert "RUN ANNULE" in body
    assert "verdict de ce run est inconnu" in body
    assert "**annule**" in body  # le lot, lui aussi


def test_body_without_report_says_the_verdict_is_unavailable() -> None:
    """Pas de rapport JSON : le corps le dit au lieu d'inventer un zero."""
    mod = _load()
    body = mod.build_body("failure", None, RUN_URL, STAMP, "success")
    assert "verdict indisponible" in body
    assert "0 casse(s)" not in body


def test_lot_outcome_is_worded() -> None:
    mod = _load()
    assert "- Lot JupyterLite : vert" in mod.build_body(
        "success", None, RUN_URL, STAMP, "success")
    assert "- Lot JupyterLite : **en echec**" in mod.build_body(
        "failure", None, RUN_URL, STAMP, "failure")


# ---------------------------------------------------------------------------
# 3. Relecture du corps publie (gh-posting-hygiene, regle 2)
# ---------------------------------------------------------------------------


def test_verify_published_accepts_the_sent_body() -> None:
    mod = _load()
    body = mod.build_body("success", MEASURED_REPORT, RUN_URL, STAMP, "success")
    assert mod.verify_published(body, body) == []
    # Les blancs de bord ne sont pas une difference de corps.
    assert mod.verify_published(body + "\n", body) == []


def test_verify_published_rejects_the_at_file_trap() -> None:
    """Controle negatif : `-f body=@f.md` poste litteralement `@f.md`."""
    mod = _load()
    sent = mod.build_body("success", MEASURED_REPORT, RUN_URL, STAMP, "success")
    problems = mod.verify_published("@.tmp/body.md", sent)
    assert len(problems) == 2
    assert any("trop court" in p for p in problems)
    assert all("cle `body`" not in p for p in problems)


def test_verify_published_rejects_the_json_body_trap() -> None:
    """Controle negatif : un corps LONG qui se parse en JSON portant `body`."""
    mod = _load()
    sent = mod.build_body("success", MEASURED_REPORT, RUN_URL, STAMP, "success")
    trapped = json.dumps({"body": sent})
    assert len(trapped) >= mod.MIN_BODY_LENGTH  # invisible pour la longueur
    problems = mod.verify_published(trapped, sent)
    assert any("cle `body`" in p for p in problems)
    assert not any("trop court" in p for p in problems)
    assert len(problems) == 2


def test_verify_published_rejects_an_unreadable_or_different_body() -> None:
    mod = _load()
    sent = mod.build_body("failure", MEASURED_REPORT, RUN_URL, STAMP, "success")
    assert mod.verify_published(None, sent) == ["corps publie illisible"]
    assert mod.verify_published(sent.replace("ECHEC", "VERT"), sent) == [
        "corps publie different du corps envoye"]


# ---------------------------------------------------------------------------
# 4. Ecriture : PATCH en place, puis relecture
# ---------------------------------------------------------------------------


class _FakeGh:
    """Double de `subprocess.run` pour les trois appels `gh api` du relais."""

    def __init__(self, comments: list, publishes: str | None = None) -> None:
        self.comments = comments
        #: corps que renvoie la relecture apres l'ecriture (defaut : envoye).
        self.publishes = publishes
        self.calls: list[list[str]] = []

    def __call__(self, cmd, **kwargs):
        self.calls.append(cmd)
        proc = SimpleNamespace(returncode=0, stdout="", stderr="", args=cmd)
        if "--paginate" in cmd:
            proc.stdout = json.dumps([self.comments])
        elif "PATCH" in cmd:
            written = cmd[cmd.index("-f") + 1][len("body="):]
            proc.stdout = json.dumps({"id": 777})
            self._publish(written)
        elif "POST" in cmd:
            written = cmd[cmd.index("-f") + 1][len("body="):]
            proc.stdout = json.dumps({"id": 778})
            self._publish(written)
        return proc

    def _publish(self, written: str) -> None:
        published = self.publishes if self.publishes is not None else written
        self.comments = [dict(entry, body=published)
                         if entry["id"] in (777, 778) else entry
                         for entry in self.comments]
        if not any(entry["id"] in (777, 778) for entry in self.comments):
            # Le POST cree le commentaire : la relecture doit le trouver.
            self.comments.append({"id": 778, "body": published,
                                  "user": {"login": "github-actions[bot]"}})


BOT_COMMENT = {
    "id": 777,
    "body": "<!-- site-links-post-deploy -->\nancien etat",
    "user": {"login": "github-actions[bot]"},
}


def test_relay_patches_the_bot_comment_in_place() -> None:
    """Un commentaire bot porte deja le marqueur : PATCH, jamais de second."""
    mod = _load()
    gh = _FakeGh([{"id": 1, "body": "commentaire humain",
                   "user": {"login": "someone"}}, BOT_COMMENT])
    body = mod.build_body("success", MEASURED_REPORT, RUN_URL, STAMP, "success")

    result = mod.relay(ISSUE, body, REPO, runner=gh)

    assert result["action"] == "patched"
    assert result["comment_id"] == 777
    assert result["problems"] == []
    writes = [c for c in gh.calls if "--method" in c]
    assert len(writes) == 1
    assert "PATCH" in writes[0]
    assert f"repos/{REPO}/issues/comments/777" in writes[0]
    # Le corps passe en VALEUR d'argument, jamais par `-f body=@fichier`.
    assert f"body={body}" in writes[0]
    assert all(not value.startswith("body=@") for value in writes[0])


def test_relay_creates_when_no_bot_comment_carries_the_marker() -> None:
    """Premier passage (ou marqueur cite seulement par un humain) : POST unique."""
    mod = _load()
    gh = _FakeGh([{"id": 1, "body": "un humain cite " + mod.MARKER,
                   "user": {"login": "someone"}}])
    body = mod.build_body("failure", None, RUN_URL, STAMP, "failure")

    result = mod.relay(ISSUE, body, REPO, runner=gh)

    assert result["action"] == "created"
    assert result["comment_id"] == 778
    assert result["problems"] == []
    writes = [c for c in gh.calls if "--method" in c]
    assert len(writes) == 1 and "POST" in writes[0]
    assert f"repos/{REPO}/issues/{ISSUE}/comments" in writes[0]


def test_relay_refuses_a_verdict_when_the_published_body_is_trapped() -> None:
    """Controle negatif : l'ecriture a reussi, le corps paru est le piege `@`."""
    mod = _load()
    gh = _FakeGh([BOT_COMMENT], publishes="@.tmp/body.md")
    body = mod.build_body("success", MEASURED_REPORT, RUN_URL, STAMP, "success")

    result = mod.relay(ISSUE, body, REPO, runner=gh)

    assert result["action"] == "patched"
    assert result["problems"]
    assert result["published_length"] == len("@.tmp/body.md")


# ---------------------------------------------------------------------------
# 5. CLI
# ---------------------------------------------------------------------------


def test_cli_help_returns_zero() -> None:
    proc = subprocess.run([sys.executable, str(SCRIPT), "--help"],
                          capture_output=True, text=True, encoding="utf-8",
                          errors="replace", timeout=60)
    assert proc.returncode == 0
    assert proc.stdout.strip()


def test_cli_dry_run_prints_the_body_and_writes_nothing(tmp_path, capsys) -> None:
    mod = _load()
    report = tmp_path / "site_links.json"
    report.write_text(json.dumps(MEASURED_REPORT), encoding="utf-8")
    gh = _FakeGh([BOT_COMMENT])

    rc = mod.main(["--issue", str(ISSUE), "--report", str(report),
                   "--links-outcome", "failure", "--lot-outcome", "success",
                   "--run-url", RUN_URL, "--stamp", STAMP, "--dry-run"],
                  runner=gh)

    assert rc == 0
    body = capsys.readouterr().out
    assert body.startswith(mod.MARKER)
    assert "ECHEC" in body
    assert gh.calls == []  # aucun appel reseau en dry-run


def test_cli_relays_and_returns_zero_on_a_clean_read_back(
        tmp_path, capsys) -> None:
    mod = _load()
    report = tmp_path / "site_links.json"
    report.write_text(json.dumps(MEASURED_REPORT), encoding="utf-8")
    gh = _FakeGh([BOT_COMMENT])

    rc = mod.main(["--issue", str(ISSUE), "--report", str(report),
                   "--links-outcome", "success", "--lot-outcome", "success",
                   "--run-url", RUN_URL, "--stamp", STAMP,
                   "--repo", REPO], runner=gh)

    assert rc == 0
    result = json.loads(capsys.readouterr().out)
    assert result["action"] == "patched"
    assert result["problems"] == []


def test_cli_returns_one_when_the_read_back_fails(tmp_path, capsys) -> None:
    """L'ecriture non constatee n'est pas un succes (doctrine #22758)."""
    mod = _load()
    gh = _FakeGh([BOT_COMMENT], publishes="@.tmp/body.md")

    rc = mod.main(["--issue", str(ISSUE), "--links-outcome", "failure",
                   "--lot-outcome", "success", "--run-url", RUN_URL,
                   "--stamp", STAMP, "--repo", REPO], runner=gh)

    assert rc == 1
    result = json.loads(capsys.readouterr().out)
    assert result["problems"]


def test_cli_unreadable_report_is_relayed_as_unavailable(
        tmp_path, capsys) -> None:
    """Un rapport illisible ne tue pas le relais : le corps le dit."""
    mod = _load()
    report = tmp_path / "site_links.json"
    report.write_text("{pas du json", encoding="utf-8")

    rc = mod.main(["--issue", str(ISSUE), "--report", str(report),
                   "--links-outcome", "failure", "--lot-outcome", "success",
                   "--dry-run"], runner=_FakeGh([BOT_COMMENT]))

    assert rc == 0
    out = capsys.readouterr()
    assert "rapport illisible" in out.err
    assert "verdict indisponible" in out.out


def test_cli_stamp_is_an_explicit_utc_instant(tmp_path, capsys) -> None:
    """Sans --stamp : l'horodatage est UTC explicite, jamais une heure locale."""
    mod = _load()
    mod.main(["--issue", str(ISSUE), "--links-outcome", "success",
              "--lot-outcome", "success", "--dry-run"],
             runner=_FakeGh([BOT_COMMENT]))
    body = capsys.readouterr().out
    import re
    stamps = re.findall(r"run du (\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ)", body)
    assert len(stamps) == 1


# ---------------------------------------------------------------------------
# 6. Le workflow porte bien le relais
# ---------------------------------------------------------------------------


def _steps() -> list[dict]:
    workflow = yaml.safe_load(WORKFLOW.read_text(encoding="utf-8"))
    return workflow["jobs"]["check"]["steps"]


def test_workflow_relays_on_every_outcome() -> None:
    """Le relais part aussi quand le garde est rouge : c'est le cas a relayer."""
    mod = _load()
    workflow = yaml.safe_load(WORKFLOW.read_text(encoding="utf-8"))
    relay_steps = [step for step in _steps()
                   if "site_links_relay.py" in (step.get("run") or "")]
    assert len(relay_steps) == 1
    assert relay_steps[0]["if"] == "always()"

    # Ecriture sur une issue : permission demandee, et seulement elle.
    assert workflow["permissions"] == {"contents": "read", "issues": "write"}

    # Une seule issue de suivi, la meme dans le workflow et le module.
    assert str(workflow["env"]["TRACKING_ISSUE"]) == str(mod.DEFAULT_TRACKING_ISSUE)
    assert f"--issue \"$TRACKING_ISSUE\"" in relay_steps[0]["run"]


def test_workflow_relays_the_report_the_guard_wrote() -> None:
    """Le rapport relu est celui que l'etape des liens a ecrit."""
    steps = _steps()
    links = [step for step in steps
             if "check_site_links.py" in (step.get("run") or "")]
    relay = [step for step in steps
             if "site_links_relay.py" in (step.get("run") or "")]
    assert len(links) == 1 and len(relay) == 1
    paths = []
    for step in (links[0], relay[0]):
        found = [token for token in step["run"].split()
                 if token.startswith('"$RUNNER_TEMP/')]
        assert len(found) == 1
        paths.append(found[0])
    assert paths[0] == paths[1]
    assert paths[0].endswith('.json"')
    assert "> " + paths[0] in links[0]["run"]
    assert "--report " + paths[1] in relay[0]["run"]

    # Le verdict se lit sur les outcome des deux gardes, pas sur leur stdout.
    assert "${{ steps.links.outcome }}" in relay[0]["run"]
    assert "${{ steps.lot.outcome }}" in relay[0]["run"]
    assert {links[0]["id"], [s for s in steps
                             if "check_jupyterlite_lot.py" in (s.get("run") or "")
                             ][0]["id"]} == {"links", "lot"}
