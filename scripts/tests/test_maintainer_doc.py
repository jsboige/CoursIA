"""Tests de l'organe du Google Doc du mainteneur (export, récolte, publication gardée).

Un contrôle positif par refus (faux DOCX, outil hors liste fermée, état sans
récolte, récolte antérieure à l'export ou à la publication, état illisible,
échec de l'outil Drive, appel qui lève, feuille sans section ni question,
configuration absente ou inconnue) plus les chemins nominaux simulés. Le
transport stdio de workspace-mcp est entièrement simulé :
aucun réseau, aucun processus, aucun identifiant réel.

Run: python -m pytest scripts/tests/test_maintainer_doc.py
"""
from __future__ import annotations

import ast
import importlib.util
import json
import re
import sys
import zipfile
from datetime import datetime, timedelta, timezone
from pathlib import Path
from xml.sax.saxutils import escape

import pytest

HERE = Path(__file__).resolve().parent
COORD_DIR = HERE.parent / "coordination"
REPO_ROOT = HERE.parents[1]
SCRIPT = COORD_DIR / "maintainer_doc.py"
CORE = COORD_DIR / "maintainer_doc_core.py"


def _load(name: str):
    spec = importlib.util.spec_from_file_location(name, COORD_DIR / f"{name}.py")
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


core = _load("maintainer_doc_core")
mod = _load("maintainer_doc")

W_NS = "http://schemas.openxmlformats.org/wordprocessingml/2006/main"
DOC_ID = "doc-synthetique-0001"
NBSP = " "
SHEET = (
    "# Feuille de réponse\n\n"
    "Intro hors section.\n\n"
    "## A — Première section\n\n"
    "Intro de la section.\n\n"
    "### 1. Première question\n\n"
    "*Dossier : ligne 1.*\n\n"
    "**Ta réponse** :\n\n"
    "---\n\n"
    "### Seconde question\n\n"
    "Corps sans ligne de réponse.\n\n"
    "## Z — Nouvelles questions\n\n"
    "### Troisième question\n\n"
    "**Ta réponse** :\n"
)


def _account() -> str:
    """Le compte du test, assemblé à l'exécution : aucune adresse en littéral ici."""
    return "compte" + chr(64) + "exemple.invalid"


def make_docx(path: Path, paragraphs: list[tuple[str | None, str]]) -> Path:
    """DOCX synthétique minimal : un zip et une partie `word/document.xml`."""
    body = []
    for style, text in paragraphs:
        ppr = f'<w:pPr><w:pStyle w:val="{style}"/></w:pPr>' if style else ""
        body.append(
            f"<w:p>{ppr}<w:r><w:t xml:space=\"preserve\">{escape(text)}</w:t></w:r></w:p>"
        )
    xml = (
        '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
        f'<w:document xmlns:w="{W_NS}"><w:body>{"".join(body)}</w:body></w:document>'
    )
    with zipfile.ZipFile(path, "w") as archive:
        archive.writestr("[Content_Types].xml", "<Types/>")
        archive.writestr("word/document.xml", xml)
    return path


def answered_docx(path: Path) -> Path:
    """Un Doc synthétique : trois fiches, deux réponses remplies, une vide."""
    path.parent.mkdir(parents=True, exist_ok=True)
    return make_docx(
        path,
        [
            (None, "Écris ton choix sur la ligne « Ta réponse » de la fiche."),
            (None, "Ta réponse : écrite avant toute fiche, sans destinataire"),
            ("Heading2", "A — Section"),
            ("Heading3", "Lane Q1 — Première question"),
            (None, "Réponse attendue : Lane Q1 — choix : a / b."),
            (None, "Ta réponse :" + NBSP + NBSP + "oui, choix a" + NBSP),
            (None, "↑ Section · ↑ Sommaire"),
            ("Heading3", "Lane Q2 — Seconde question"),
            (None, "Ta réponse : " + NBSP),
            (None, "↑ Section · ↑ Sommaire"),
            ("Heading2", "B — Section"),
            ("Heading3", "Lane Q3 — Troisième question"),
            (None, "Ta réponse : b"),
        ],
    )


def drained_docx(path: Path) -> Path:
    """Un Doc synthétique : deux fiches, deux réponses remplies, aucune orpheline.

    C'est l'état du Doc quand le mainteneur a répondu à tout : le registre
    peut alors être vidé sans rien perdre.
    """
    return make_docx(
        path,
        [
            (None, "Écris ton choix sur la ligne « Ta réponse » de la fiche."),
            ("Heading2", "A — Section"),
            ("Heading3", "Lane Q1 — Première question"),
            (None, "Ta réponse : a"),
            ("Heading3", "Lane Q2 — Seconde question"),
            (None, "Ta réponse : b"),
        ],
    )


class Clock:
    """Horloge réglable de l'organe : 10 s avancent à chaque lecture."""

    def __init__(self) -> None:
        self.moment = datetime(2026, 12, 15, 18, 0, 0, tzinfo=timezone.utc)

    def __call__(self) -> str:
        self.moment += timedelta(seconds=10)
        return self.moment.strftime("%Y-%m-%dT%H:%M:%SZ")


class FakeDrive:
    """Transport stdio simulé : enregistre les appels et rend une réponse programmée."""

    def __init__(self, text: str = "", is_error: bool = False) -> None:
        self.calls: list[tuple[str, dict]] = []
        self.result = mod.ToolResult(text=text, is_error=is_error)

    def __call__(self, tool: str, arguments: dict) -> mod.ToolResult:
        self.calls.append((tool, arguments))
        return self.result


@pytest.fixture
def env(tmp_path: Path) -> dict[str, str]:
    home = tmp_path / "home"
    home.mkdir()
    return {"HOME": str(home), "USERPROFILE": str(home),
            "LOCALAPPDATA": str(tmp_path / "local")}


@pytest.fixture
def cfg(tmp_path: Path) -> str:
    data = {
        "account": _account(),
        "doc_id": DOC_ID,
        "state_dir": str(tmp_path / "etat"),
        "mcp_json": str(tmp_path / "mcp.json"),
    }
    path = tmp_path / "config.json"
    path.write_text(json.dumps(data), encoding="utf-8")
    return str(path)


@pytest.fixture(autouse=True)
def _clock(monkeypatch) -> Clock:
    clock = Clock()
    monkeypatch.setattr(mod, "clock", clock)
    return clock


def _state(cfg: str, env: dict[str, str]) -> Path:
    return Path(json.loads(Path(cfg).read_text(encoding="utf-8"))["state_dir"]) / "state.json"


def _sheet(tmp_path: Path) -> str:
    path = tmp_path / "feuille.md"
    path.write_text(SHEET, encoding="utf-8")
    return str(path)


# --- récolte (fonctions pures) -------------------------------------------


def test_recolte_extrait_une_reponse_par_fiche_et_normalise_les_espaces(tmp_path):
    xml = core.docx_document(answered_docx(tmp_path / "a.docx").read_bytes())
    assert core.harvest_answers(xml) == [
        {"question": "Lane Q1 — Première question", "answer": "oui, choix a"},
        {"question": "Lane Q3 — Troisième question", "answer": "b"},
    ]


def test_preuve_de_recolte_compte_les_fiches_les_reponses_et_les_pertes(tmp_path):
    """La preuve mesure le Doc : fiches, réponses, ce qui n'est pas récolté."""
    xml = core.docx_document(answered_docx(tmp_path / "a.docx").read_bytes())
    assert core.doc_evidence(xml) == {
        "fiches": 3,
        "reponses": 3,
        "fiches_sans_reponse": 1,
        "reponses_non_recoltees": 1,
    }
    xml = core.docx_document(drained_docx(tmp_path / "b.docx").read_bytes())
    assert core.doc_evidence(xml) == {
        "fiches": 2,
        "reponses": 2,
        "fiches_sans_reponse": 0,
        "reponses_non_recoltees": 0,
    }


def _fake_docx(kind: str) -> bytes:
    import io

    if kind == "texte":
        return b"n est pas un zip"
    buffer = io.BytesIO()
    with zipfile.ZipFile(buffer, "w") as archive:
        if kind == "sans_document":
            archive.writestr("word/styles.xml", "<styles/>")
        else:
            archive.writestr("word/document.xml", "<w:document><w:body></w:p></w:document>")
    return buffer.getvalue()


@pytest.mark.parametrize("kind", ["texte", "sans_document", "xml_mal_forme"])
def test_recolte_refuse_ce_qui_n_est_pas_un_docx(kind):
    with pytest.raises(core.OrganError, match="pas un DOCX"):
        core.docx_document(_fake_docx(kind))


def test_diff_nouvelles_modifiees_disparues():
    previous = [{"question": "q1", "answer": "a"}, {"question": "q2", "answer": "b"}]
    current = [{"question": "q2", "answer": "c"}, {"question": "q3", "answer": "d"}]
    diff = core.diff_harvests(previous, current)
    assert diff["counts"] == {"previous": 2, "current": 2, "new": 1, "modified": 1,
                              "disappeared": 1}
    assert diff["new"] == [{"question": "q3", "answer": "d"}]
    assert diff["modified"] == [{"question": "q2", "previous": "b", "answer": "c"}]
    assert diff["disappeared"] == [{"question": "q1", "answer": "a"}]


def test_diff_de_deux_recoltes_identiques_est_vide():
    rows = [{"question": "q", "answer": "a"}]
    diff = core.diff_harvests(rows, list(rows))
    assert diff["counts"]["new"] == diff["counts"]["modified"] == 0
    assert diff["counts"]["disappeared"] == 0


def test_read_jsonl_refuse_une_ligne_qui_n_est_pas_une_entree(tmp_path):
    path = tmp_path / "h.jsonl"
    path.write_text('{"question": "q", "answer": "a"}\n\n{"question": "q"}\n', encoding="utf-8")
    with pytest.raises(mod.OrganError, match="entrée"):
        mod.read_jsonl(path)
    with pytest.raises(mod.OrganError, match="absente"):
        mod.read_jsonl(tmp_path / "absent.jsonl")


# --- feuille -> HTML -----------------------------------------------------


def test_rendu_une_ligne_ta_reponse_par_fiche_et_les_compteurs():
    page, counts = core.render_sheet_html(SHEET, "Repère <b> & cie")
    assert counts == {"sections": 2, "questions": 3}
    assert page.count(core.SHEET_ANSWER_HTML) == 3
    assert "<em>Repère &lt;b&gt; &amp; cie — 3 questions ouvertes.</em>" in page
    for ident in ("q-001", "q-002", "q-003", "s-01", "s-02", "sommaire"):
        assert f'id="{ident}"' in page
    assert "Intro hors section." not in page and "Intro de la section." in page


def test_rendu_un_titre_numerote_comme_un_titre():
    page, _ = core.render_sheet_html(SHEET)
    # L'échappement empêche la liste ordonnée ; le rendu n'en garde pas trace.
    assert '<h3 id="q-001">1. Première question</h3>' in page
    assert '<a href="#q-001">1. Première question</a>' in page
    assert "<ol>" in page and "<li>1. Première question" not in page


def test_en_tete_publie_n_invite_qu_a_ce_que_la_recolte_lit():
    # Un commentaire Google Docs n'est jamais récolté : l'en-tête ne l'invite pas.
    page, _ = core.render_sheet_html(SHEET)
    assert "écrire sur la ligne surlignée" in page
    assert "commentaire" not in page.lower()


# --- garde « récolter avant publier » ------------------------------------


@pytest.mark.parametrize(
    "state, motif",
    [
        ({}, "aucune récolte"),
        ({"last_export_at": "2026-12-15T18:00:00Z"}, "aucune récolte"),
        ({"last_export_at": "2026-12-15T18:00:00Z", "last_harvest_at": "2026-12-15T17:00:00Z"},
         "antérieure au dernier export"),
        ({"last_harvest_at": "2026-12-15T18:00:00Z", "last_publish_at": "2026-12-15T18:00:00Z"},
         "depuis le dernier écritage"),
        ({"last_harvest_at": "2026-12-15T18:00:00Z", "last_publish_at": "2026-12-15T19:00:00Z"},
         "depuis le dernier écritage"),
        # Une insertion de section est un écritage du Doc : la garde s'y applique.
        ({"last_harvest_at": "2026-12-15T18:00:00Z", "last_insert_section_at": "2026-12-15T19:00:00Z"},
         "depuis le dernier écritage"),
        ({"last_harvest_at": "2026-12-15T18:00:00"}, "illisible"),
        ({"last_harvest_at": "hier"}, "illisible"),
        ({"last_harvest_at": ["2026-12-15T18:00:00Z"]}, "illisible"),
    ],
)
def test_garde_refuse(state, motif):
    allowed, reason = mod.publish_verdict(state)
    assert allowed is False and motif in reason


def test_garde_autorise_une_recolte_posterieure_a_lexport_et_a_la_publication():
    state = {
        "last_export_at": "2026-12-15T18:00:00Z",
        "last_harvest_at": "2026-12-15T18:05:00Z",
        "last_publish_at": "2026-12-15T17:00:00Z",
    }
    assert mod.publish_verdict(state)[0] is True
    del state["last_publish_at"]
    assert mod.publish_verdict(state)[0] is True
    # Une récolte d'un export fait hors organe vaut récolte : pas d'export enregistré.
    assert mod.publish_verdict({"last_harvest_at": "2026-12-15T18:05:00Z"})[0] is True


def test_parse_utc_refuse_un_instant_naif():
    assert mod.parse_utc("2026-12-15T18:00:00Z") == datetime(2026, 12, 15, 18, tzinfo=timezone.utc)
    assert mod.parse_utc("2026-12-15T19:00:00+01:00") == datetime(
        2026, 12, 15, 18, tzinfo=timezone.utc
    )
    with pytest.raises(ValueError, match="naïf"):
        mod.parse_utc("2026-12-15T18:00:00")


# --- configuration locale ------------------------------------------------


def test_config_l_env_prend_la_main_sur_le_fichier_et_le_defaut_est_hors_depot(cfg, env):
    config = mod.load_config(cfg, env)
    assert config.doc_id == DOC_ID and config.account == _account()
    state_dir = json.loads(Path(cfg).read_text(encoding="utf-8"))["state_dir"]
    assert config.state_file == Path(state_dir, "state.json")
    env[mod.ENV_DOC_ID] = "doc-de-lenvironnement"
    assert mod.load_config(cfg, env).doc_id == "doc-de-lenvironnement"
    default = mod.default_config_path(env)
    assert default == Path(env["LOCALAPPDATA"]) / "CoursIA" / "maintainer_doc" / "config.json"
    assert REPO_ROOT.resolve() not in default.resolve().parents
    env[mod.ENV_CONFIG] = cfg
    assert mod.default_config_path(env) == Path(cfg)


def test_config_refuse_les_cles_inconnues_un_fichier_absent_ou_une_clef_absente(tmp_path, env):
    path = tmp_path / "c.json"
    path.write_text(json.dumps({"account": _account(), "doc_id": DOC_ID, "docid": "x"}),
                    encoding="utf-8")
    with pytest.raises(mod.OrganError, match="docid"):
        mod.load_config(str(path), env)
    with pytest.raises(mod.OrganError, match="absent"):
        mod.load_config(str(tmp_path / "absent.json"), env)
    path.write_text(json.dumps({"account": _account()}), encoding="utf-8")
    with pytest.raises(mod.OrganError) as caught:
        mod.load_config(str(path), env)
    assert mod.ENV_DOC_ID in str(caught.value) and _account() not in str(caught.value)
    env[mod.ENV_DOC_ID] = DOC_ID
    env[mod.ENV_ACCOUNT] = "pas-une-adresse"
    with pytest.raises(mod.OrganError, match="adresse"):
        mod.load_config(None, env)


# --- couche Drive : liste fermée, environnement, messages d'erreur -------


@pytest.mark.parametrize("outil", ["insert_doc_elements", "modify_doc_text",
                                   "find_and_replace_doc", "un_outil_inconnu", ""])
def test_liste_fermee_aucun_outil_hors_drive_n_est_appele(outil, cfg, env, tmp_path, monkeypatch):
    assert mod.ALLOWED_TOOLS == {mod.TOOL_EXPORT, mod.TOOL_PUBLISH}
    fake = FakeDrive()
    monkeypatch.setattr(mod, "TOOL_EXPORT", outil)
    rc = mod.main(["--config", cfg, "export", "--out", str(tmp_path / "o.docx")],
                  call_tool=fake, environ=env)
    assert rc == mod.EXIT_ERROR and fake.calls == [] and not _state(cfg, env).exists()


def test_environnement_du_serveur_le_client_personnel_prime(cfg, env, tmp_path):
    config = mod.load_config(cfg, env)
    Path(json.loads(Path(cfg).read_text(encoding="utf-8"))["mcp_json"]).write_text(
        json.dumps({"mcpServers": {"google-workspace": {
            "command": "lanceur", "args": ["serveur"],
            "env": {mod.ENV_CLIENT_ID: "partage-id", mod.ENV_CLIENT_SECRET: "partage-secret",
                    "AUTRE": "gardee"}}}}),
        encoding="utf-8",
    )
    avant = mod.mcp_environment(config, {"CHEMIN": "x", mod.ENV_CLIENT_ID: "courant-id"})
    assert avant["CHEMIN"] == "x" and avant["AUTRE"] == "gardee"
    assert avant[mod.ENV_CLIENT_ID] == "partage-id"
    clients = mod.oauth_clients_dir(env)
    clients.mkdir(parents=True)
    (clients / f"{_account()}.json").write_text(
        json.dumps(
            {"installed": {"client_id": "personnel-id", "client_secret": "personnel-secret"}}
        ),
        encoding="utf-8",
    )
    apres = mod.mcp_environment(config, {**env, "CHEMIN": "x"})
    assert apres[mod.ENV_CLIENT_ID] == "personnel-id"
    assert apres[mod.ENV_CLIENT_SECRET] == "personnel-secret"
    assert apres[mod.ENV_CLIENT_ID] != "partage-id" and apres["CHEMIN"] == "x"
    (clients / f"{_account()}.json").write_text(json.dumps({"web": {"client_id": "i"}}),
                                                encoding="utf-8")
    with pytest.raises(mod.OrganError, match="incomplet"):
        mod.mcp_environment(config, env)
    assert mod.mcp_server_entry(config)["command"] == "lanceur"


def test_erreur_drive_ne_revele_jamais_le_texte_de_l_outil():
    texte = ("**ACTION REQUIRED: Google Authentication Needed**\n"
             "Authorization URL: https://exemple.invalid/x?code=FAUX-JETON-123")
    erreur = mod._drive_failure(mod.ToolResult(text=texte, is_error=True))
    assert "consentement" in str(erreur) and "FAUX-JETON" not in str(erreur)
    erreur = mod._drive_failure(mod.ToolResult(text="refus: FAUX-JETON-123", is_error=True))
    assert "refusé l'appel" in str(erreur) and "FAUX-JETON" not in str(erreur)


# --- export --------------------------------------------------------------


def test_export_copie_le_docx_valide_et_inscrit_l_etat(cfg, env, tmp_path):
    source = answered_docx(tmp_path / "attaches" / "registre.docx")
    out = tmp_path / "out" / "export.docx"
    fake = FakeDrive(text=f"File downloaded successfully!\nFile: registre\n\n"
                          f"Saved to: {source}\n\nThe file has been saved to disk.")
    rc = mod.main(["--config", cfg, "export", "--out", str(out)], call_tool=fake, environ=env)
    assert rc == 0
    assert fake.calls[0][0] == mod.TOOL_EXPORT
    assert fake.calls[0][1] == {"file_id": DOC_ID, "export_format": "docx",
                                "user_google_email": _account()}
    assert out.read_bytes() == source.read_bytes()
    state = json.loads(_state(cfg, env).read_text(encoding="utf-8"))
    assert state["last_export_at"] == "2026-12-15T18:00:10Z"
    assert state["last_export_out"] == str(out) and state["history"][0]["action"] == "export"


def test_export_refuse_un_fichier_dont_le_contenu_n_est_pas_un_docx(cfg, env, tmp_path):
    faux = tmp_path / "faux.docx"
    faux.write_text("n est pas un zip", encoding="utf-8")
    fake = FakeDrive(text=f"File downloaded successfully!\nSaved to: {faux}")
    out = tmp_path / "export.docx"
    rc = mod.main(["--config", cfg, "export", "--out", str(out)], call_tool=fake, environ=env)
    assert rc == mod.EXIT_ERROR and not out.exists() and not _state(cfg, env).exists()
    fake.result = mod.ToolResult(text="File downloaded successfully!\n(aucun chemin)")
    rc = mod.main(["--config", cfg, "export", "--out", str(out)], call_tool=fake, environ=env)
    assert rc == mod.EXIT_ERROR and not _state(cfg, env).exists()


def test_export_arrete_sur_une_erreur_drive_sans_inscrire_d_etat(cfg, env, tmp_path, capsys):
    fake = FakeDrive(text="**ACTION REQUIRED: Google Authentication Needed**",
                     is_error=True)
    out = tmp_path / "export.docx"
    rc = mod.main(["--config", cfg, "export", "--out", str(out)], call_tool=fake, environ=env)
    assert rc == mod.EXIT_ERROR and not out.exists() and not _state(cfg, env).exists()
    assert "consentement" in capsys.readouterr().err


# --- récolte (CLI) -------------------------------------------------------


def test_harvest_ecrit_le_jsonl_et_rend_le_diff(cfg, env, tmp_path, capsys):
    docx = answered_docx(tmp_path / "a.docx")
    out = tmp_path / "h.jsonl"
    previous = tmp_path / "p.jsonl"
    mod.write_jsonl(previous, [{"question": "Lane Q1 — Première question", "answer": "avant"}])
    argv = ["harvest", str(docx), "--out", str(out), "--previous", str(previous), "--config", cfg]
    assert mod.main(argv, environ=env) == 0
    diff = json.loads(capsys.readouterr().out)
    assert diff["counts"] == {
        "previous": 1, "current": 2, "new": 1, "modified": 1, "disappeared": 0
    }
    rows = [json.loads(line) for line in out.read_text(encoding="utf-8").splitlines()]
    assert rows == [{"question": "Lane Q1 — Première question", "answer": "oui, choix a"},
                    {"question": "Lane Q3 — Troisième question", "answer": "b"}]
    diff_out = tmp_path / "diff.json"
    assert mod.main(argv + ["--diff-out", str(diff_out)], environ=env) == 0
    assert json.loads(capsys.readouterr().out) == {"out": str(out), "answers": 2}
    assert json.loads(diff_out.read_text(encoding="utf-8"))["counts"]["modified"] == 1
    state = json.loads(_state(cfg, env).read_text(encoding="utf-8"))
    assert state["last_harvest_answers"] == 2 and state["last_harvest_modified"] == 1


# --- publication (gardée) ------------------------------------------------


def test_publish_dry_run_ecrit_le_html_et_n_appelle_rien(cfg, env, tmp_path, capsys):
    sheet = _sheet(tmp_path)
    html_out = tmp_path / "apercu.html"
    argv = ["publish", "--sheet", sheet, "--dry-run", "--html-out", str(html_out), "--config", cfg]
    fake = FakeDrive()
    assert mod.main(argv, call_tool=fake, environ=env) == 0
    rapport = json.loads(capsys.readouterr().out)
    assert rapport["called"] is False and rapport["mode"] == "dry-run"
    assert rapport["questions"] == 3 and rapport["guard"]["allowed"] is False
    assert fake.calls == [] and not _state(cfg, env).exists()
    page = html_out.read_text(encoding="utf-8")
    assert page.count(core.SHEET_ANSWER_HTML) == 3
    assert f"<em>Mise à jour du 15/12 18:00Z — 3 questions ouvertes.</em>" in page


def test_publish_refuse_sans_recolte_puis_authorise_apres(cfg, env, tmp_path, capsys):
    sheet = _sheet(tmp_path)
    out = tmp_path / "export.docx"
    docx = answered_docx(tmp_path / "source.docx")
    drive = FakeDrive(
        text=f"File downloaded successfully!\nSaved to: {docx}\nOK\n"
             "Successfully updated file: registre"
    )
    publish = ["publish", "--sheet", sheet, "--config", cfg]
    rc = mod.main(["--config", cfg, "export", "--out", str(out)], call_tool=drive, environ=env)
    assert rc == 0
    appels = len(drive.calls)
    assert mod.main(publish, call_tool=drive, environ=env) == mod.EXIT_REFUSED
    assert len(drive.calls) == appels and "récolte" in capsys.readouterr().err
    assert mod.main(["harvest", str(out), "--out", str(tmp_path / "h.jsonl"), "--config", cfg],
                    environ=env) == 0
    capsys.readouterr()
    assert mod.main(publish, call_tool=drive, environ=env) == mod.EXIT_OK
    assert len(drive.calls) == appels + 1
    outil, arguments = drive.calls[-1]
    assert outil == mod.TOOL_PUBLISH and arguments["file_id"] == DOC_ID
    assert arguments["source_format"] == "html" and arguments["mode"] == "replace"
    assert arguments["user_google_email"] == _account() and "<html>" in arguments["content"]
    state = json.loads(_state(cfg, env).read_text(encoding="utf-8"))
    # Lancée à 18:00:40 ; l'instant inscrit est lu après le retour de l'appel.
    assert state["last_publish_at"] == "2026-12-15T18:00:50Z" and state["last_publish_ok"] is True
    assert json.loads(capsys.readouterr().out)["called"] is True
    assert mod.main(publish, call_tool=drive, environ=env) == mod.EXIT_REFUSED
    assert len(drive.calls) == appels + 1


def test_publish_force_passe_outre_la_garde(cfg, env, tmp_path):
    sheet = _sheet(tmp_path)
    fake = FakeDrive(text="Successfully updated file: registre")
    argv = ["publish", "--sheet", sheet, "--force", "--html-out",
            str(tmp_path / "a.html"), "--config", cfg]
    assert mod.main(argv, call_tool=fake, environ=env) == mod.EXIT_OK
    assert len(fake.calls) == 1
    state = json.loads(_state(cfg, env).read_text(encoding="utf-8"))
    assert state["last_publish_forced"] is True


def test_publish_en_echec_inscrit_la_tentative_et_sort_en_erreur(cfg, env, tmp_path, capsys):
    sheet = _sheet(tmp_path)
    state = {"last_export_at": "2026-12-15T10:00:00Z", "last_harvest_at": "2026-12-15T10:05:00Z"}
    _state(cfg, env).parent.mkdir(parents=True, exist_ok=True)
    _state(cfg, env).write_text(json.dumps(state), encoding="utf-8")
    fake = FakeDrive(text="refus", is_error=True)
    argv = ["publish", "--sheet", sheet, "--config", cfg]
    assert mod.main(argv, call_tool=fake, environ=env) == mod.EXIT_ERROR
    apres = json.loads(_state(cfg, env).read_text(encoding="utf-8"))
    assert apres["last_publish_ok"] is False and apres["last_publish_at"] == "2026-12-15T18:00:20Z"
    capsys.readouterr()
    assert mod.publish_verdict(apres)[0] is False  # une nouvelle récolte est exigée


def _etat_recolte_fraiche(cfg: str, env: dict[str, str]) -> None:
    """Un état local où la garde autorise : récolte postérieure au dernier export."""
    state = {"last_export_at": "2026-12-15T10:00:00Z", "last_harvest_at": "2026-12-15T10:05:00Z"}
    _state(cfg, env).parent.mkdir(parents=True, exist_ok=True)
    _state(cfg, env).write_text(json.dumps(state), encoding="utf-8")


@pytest.mark.parametrize("levee", [RuntimeError("serveur mort : FAUX-JETON-123"), KeyboardInterrupt()])
def test_publish_inscrit_la_tentative_quand_l_appel_leve_puis_relaye(levee, cfg, env, tmp_path):
    class Mort(FakeDrive):
        """Un transport qui lève au lieu de rendre une réponse."""

        def __call__(self, tool: str, arguments: dict) -> mod.ToolResult:
            self.calls.append((tool, arguments))
            raise levee

    _etat_recolte_fraiche(cfg, env)
    fake = Mort()
    argv = ["publish", "--sheet", _sheet(tmp_path), "--config", cfg]
    with pytest.raises(type(levee)):
        mod.main(argv, call_tool=fake, environ=env)
    assert len(fake.calls) == 1
    apres = json.loads(_state(cfg, env).read_text(encoding="utf-8"))
    evenement = apres["history"][-1]
    assert evenement["action"] == "publish" and evenement["ok"] is False
    assert evenement["error"] == type(levee).__name__ and evenement["forced"] is False
    assert apres["last_publish_at"] == evenement["at"] == "2026-12-15T18:00:20Z"
    assert "FAUX-JETON" not in _state(cfg, env).read_text(encoding="utf-8")  # jamais le texte
    assert mod.publish_verdict(apres)[0] is False  # une nouvelle récolte est exigée


@pytest.mark.parametrize(
    "feuille",
    [
        "",
        "# Feuille vide\n\nAucune section, aucune fiche.\n",
        "## A — Section sans fiche\n\nIntro de la section.\n",
        "## A — Première section\n\nIntro.\n\n## Z — Nouvelles questions\n",
    ],
)
def test_publish_refuse_une_feuille_sans_section_ni_question_avant_tout_appel(
    feuille, cfg, env, tmp_path, capsys
):
    path = tmp_path / "feuille.md"
    path.write_text(feuille, encoding="utf-8")
    _etat_recolte_fraiche(cfg, env)  # la garde autoriserait : le refus vient de la feuille
    fake = FakeDrive(text="Successfully updated file: registre")
    for options in ([], ["--force"], ["--dry-run"]):
        argv = ["publish", "--sheet", str(path), "--config", cfg, *options]
        assert mod.main(argv, call_tool=fake, environ=env) == mod.EXIT_ERROR
    assert fake.calls == []
    assert "registre vide" in capsys.readouterr().err
    apres = json.loads(_state(cfg, env).read_text(encoding="utf-8"))
    assert "last_publish_at" not in apres and "history" not in apres  # rien à inscrire


def _etat_avec_preuve(cfg: str, env: dict[str, str], preuve: dict[str, int]) -> None:
    """Un état local où la garde autorise, avec la preuve de la récolte."""
    state = {
        "last_export_at": "2026-12-15T10:00:00Z",
        "last_harvest_at": "2026-12-15T10:05:00Z",
        "last_harvest_evidence": preuve,
    }
    _state(cfg, env).parent.mkdir(parents=True, exist_ok=True)
    _state(cfg, env).write_text(json.dumps(state), encoding="utf-8")


def _feuille_videe(tmp_path: Path) -> str:
    """Une feuille de registre : des sections, plus aucune fiche."""
    path = tmp_path / "feuille-videe.md"
    path.write_text(
        "## A — Première section\n\nIntro.\n\n## Z — Nouvelles questions\n",
        encoding="utf-8",
    )
    return str(path)


def test_harvest_inscrit_la_preuve_de_la_recolte_dans_l_etat(cfg, env, tmp_path):
    docx = drained_docx(tmp_path / "a.docx")
    assert mod.main(["harvest", str(docx), "--out", str(tmp_path / "h.jsonl"),
                     "--config", cfg], environ=env) == 0
    state = json.loads(_state(cfg, env).read_text(encoding="utf-8"))
    assert state["last_harvest_evidence"] == {
        "fiches": 2,
        "reponses": 2,
        "fiches_sans_reponse": 0,
        "reponses_non_recoltees": 0,
    }


def test_publish_publie_un_registre_legitimement_vide(cfg, env, tmp_path, capsys):
    """Toutes les questions sont répondues : vider le registre ne perd rien."""
    export = tmp_path / "export.docx"
    source = drained_docx(tmp_path / "source.docx")
    drive = FakeDrive(
        text=f"File downloaded successfully!\nSaved to: {source}\nOK\n"
             "Successfully updated file: registre"
    )
    assert mod.main(["--config", cfg, "export", "--out", str(export)],
                    call_tool=drive, environ=env) == 0
    assert mod.main(["harvest", str(export), "--out", str(tmp_path / "h.jsonl"),
                     "--config", cfg], environ=env) == 0
    preuve = json.loads(_state(cfg, env).read_text(encoding="utf-8"))["last_harvest_evidence"]
    assert preuve == {"fiches": 2, "reponses": 2, "fiches_sans_reponse": 0,
                      "reponses_non_recoltees": 0}
    assert mod.main(["publish", "--sheet", _feuille_videe(tmp_path), "--config", cfg],
                    call_tool=drive, environ=env) == mod.EXIT_OK
    contenu = drive.calls[-1][1]["content"]
    assert "0 question ouverte." in contenu
    assert "questions ouvertes." not in contenu


@pytest.mark.parametrize(
    "preuve, motif",
    [
        ({"fiches": 2, "reponses": 3, "fiches_sans_reponse": 0,
          "reponses_non_recoltees": 1}, "perd 1 réponse(s)"),
        ({"fiches": 2, "reponses": 1, "fiches_sans_reponse": 1,
          "reponses_non_recoltees": 0}, "1 fiche(s) sans réponse"),
    ],
)
def test_publish_refuse_un_registre_vide_que_la_recolte_ne_sauvegarde_pas(
    preuve, motif, cfg, env, tmp_path, capsys
):
    """Une réponse non récoltée, une question encore ouverte : on ne publie pas."""
    _etat_avec_preuve(cfg, env, preuve)
    fake = FakeDrive(text="Successfully updated file: registre")
    argv = ["publish", "--sheet", _feuille_videe(tmp_path), "--config", cfg]
    for options in ([], ["--force"], ["--dry-run"]):
        assert mod.main(argv + options, call_tool=fake, environ=env) == mod.EXIT_ERROR
    assert fake.calls == []
    err = capsys.readouterr().err
    assert "registre vide" in err and motif in err


def test_publish_refuse_un_registre_vide_sans_preuve_de_recolte(cfg, env, tmp_path, capsys):
    """Une récolte qui n'inscrit pas de preuve ne vaut pas autorisation."""
    _etat_recolte_fraiche(cfg, env)
    fake = FakeDrive(text="Successfully updated file: registre")
    argv = ["publish", "--sheet", _feuille_videe(tmp_path), "--config", cfg]
    assert mod.main(argv, call_tool=fake, environ=env) == mod.EXIT_ERROR
    assert fake.calls == []
    assert "registre vide" in capsys.readouterr().err


def test_publish_refuse_une_feuille_sans_section_meme_avec_une_preuve(cfg, env, tmp_path, capsys):
    """Zéro section = feuille mal lue : le refus ne dépend pas de la preuve.

    La preuve de récolte autorise un registre légitimement vide ; elle ne
    rend pas publiable une feuille dont les titres `## ` n'ont pas été lus.
    """
    _etat_avec_preuve(cfg, env, {"fiches": 2, "reponses": 2, "fiches_sans_reponse": 0,
                                 "reponses_non_recoltees": 0})
    path = tmp_path / "feuille-sans-section.md"
    path.write_text("# Feuille vide\n\nAucune section, aucune fiche.\n", encoding="utf-8")
    fake = FakeDrive(text="Successfully updated file: registre")
    argv = ["publish", "--sheet", str(path), "--config", cfg]
    assert mod.main(argv, call_tool=fake, environ=env) == mod.EXIT_ERROR
    assert fake.calls == []
    err = capsys.readouterr().err
    assert "0 section(s)" in err
    assert "publier remplacerait le Doc par un registre vide" in err


def test_publish_lit_une_feuille_avec_bom_comme_sans_bom(cfg, env, tmp_path, capsys):
    # La feuille commence par `## ` : un BOM non retiré masquerait la première section.
    contenu = "## " + SHEET.partition("## ")[2]
    path = tmp_path / "bom.md"
    path.write_text(contenu, encoding="utf-8-sig")
    _etat_recolte_fraiche(cfg, env)
    fake = FakeDrive(text="Successfully updated file: registre")
    argv = ["publish", "--sheet", str(path), "--config", cfg]
    assert mod.main(argv, call_tool=fake, environ=env) == mod.EXIT_OK
    rapport = json.loads(capsys.readouterr().out)
    assert rapport["sections"] == 2 and rapport["questions"] == 3
    assert "Première section" in fake.calls[0][1]["content"]


def test_publish_inscrit_l_instant_de_l_effet_pas_celui_du_lancement(cfg, env, tmp_path, _clock):
    config = mod.load_config(cfg, env)

    class Lent(FakeDrive):
        """L'appel dure : pendant celui-ci, une récolte (d'un export antérieur) s'inscrit."""

        def __init__(self) -> None:
            super().__init__(text="Successfully updated file: registre")

        def __call__(self, tool: str, arguments: dict) -> mod.ToolResult:
            self.calls.append((tool, arguments))
            _clock.moment += timedelta(minutes=2)
            mod.record_event(config, "harvest", _clock())
            _clock.moment += timedelta(minutes=3)
            return self.result

    _etat_recolte_fraiche(cfg, env)
    fake = Lent()
    argv = ["publish", "--sheet", _sheet(tmp_path), "--config", cfg]
    assert mod.main(argv, call_tool=fake, environ=env) == mod.EXIT_OK
    apres = json.loads(_state(cfg, env).read_text(encoding="utf-8"))
    # Lancée à 18:00:10 ; récolte pendant l'appel à 18:02:20 ; l'appel rend la main
    # à 18:05:20 : l'instant inscrit est lu après ce retour, et il fait foi.
    assert apres["last_harvest_at"] == "2026-12-15T18:02:20Z"
    assert apres["last_publish_at"] == "2026-12-15T18:05:30Z"
    assert mod.publish_verdict(apres)[0] is False  # la récolte est antérieure à la publication


def test_status_ne_revele_aucune_valeur_de_configuration(cfg, env, capsys):
    assert mod.main(["status", "--config", cfg], environ=env) == 0
    texte = capsys.readouterr().out
    assert _account() not in texte and DOC_ID not in texte
    rapport = json.loads(texte)
    assert rapport["account_configured"] and rapport["doc_id_configured"]
    assert rapport["publish_guard"]["allowed"] is False


# --- insertion de section (fonctions pures) -------------------------------

SECTION_MD = (
    "## N — Section ajoutée\n\n"
    "Intro de la section ajoutée.\n\n"
    "*Dossier : ligne 1.*\n\n"
    "**Ta réponse** :\n"
)


def _docx_body(path: Path, paragraphs: list[tuple[str | None, str]]) -> str:
    """Le corps HTML du DOCX synthétique donné."""
    return core.document_body_html(core.docx_document(make_docx(path, paragraphs).read_bytes()))


def test_document_body_html_rend_les_titres_les_paragraphes_et_les_listes(tmp_path):
    body = _docx_body(tmp_path / "d.docx", [
        ("Heading1", "Titre"),
        (None, "Paragraphe"),
        ("ListParagraph", "Premier point"),
        ("ListParagraph", "Second point"),
        (None, "Après la liste"),
    ])
    assert "<h1>Titre</h1>" in body
    assert "<p>Paragraphe</p>" in body
    assert "<li>Premier point</li>" in body and "<li>Second point</li>" in body
    assert body.index("<p>Paragraphe</p>") < body.index("<ul>")
    assert body.index("</ul>") < body.index("<p>Après la liste</p>")


def test_document_body_html_echappe_le_texte_et_conserve_les_runs(tmp_path):
    body = _docx_body(tmp_path / "d.docx", [(None, "a < b & c")])
    assert "<p>a &lt; b &amp; c</p>" in body


def test_document_outline_ne_rend_que_les_titres(tmp_path):
    body = _docx_body(tmp_path / "d.docx", [
        ("Heading1", "Titre"),
        (None, "Texte"),
        ("Heading2", "Section"),
        ("Heading3", "Fiche"),
    ])
    assert core.document_outline(body) == ["Titre", "Section", "Fiche"]


def test_render_section_html_refuse_une_section_vide_ou_sans_titre():
    with pytest.raises(core.OrganError):
        core.render_section_html("   \n  ")
    with pytest.raises(core.OrganError):
        core.render_section_html("Du texte sans titre.\n")


def test_render_section_html_tire_le_titre_du_markdown_et_le_rend_insérable():
    html = core.render_section_html(SECTION_MD)
    assert "<h2 id=\"section-inseree\">N — Section ajoutée</h2>" in html
    assert "Intro de la section ajoutée." in html
    assert html.rstrip().endswith("<hr/>")


def test_render_section_html_accepte_un_titre_explicite():
    html = core.render_section_html("Du corps sans titre.\n", title="Titre forcé")
    assert "<h2 id=\"section-inseree\">Titre forcé</h2>" in html


def test_insert_section_html_preserve_le_document_autour_du_bloc():
    avant = "<html><body><p>Avant</p></body></html>"
    section = core.render_section_html(SECTION_MD)
    apres = core.insert_section_html(avant, section)
    assert apres.startswith("<html><body><p>Avant</p>")
    assert apres.endswith("</body></html>")
    assert "<!-- section-inseree: debut -->" in apres
    assert "<!-- section-inseree: fin -->" in apres
    assert apres.index("Avant") < apres.index("section-inseree: debut")
    assert apres.index("section-inseree: fin") < apres.index("</body>")


def test_insert_section_html_refuse_une_section_vide():
    with pytest.raises(core.OrganError):
        core.insert_section_html("<html><body></body></html>", "   ")


def test_split_inserted_sections_reconstitue_le_document_d_origine():
    avant = "<html><body><p>Avant</p></body></html>"
    section = core.render_section_html(SECTION_MD)
    apres = core.insert_section_html(avant, section)
    sans, blocs = core.split_inserted_sections(apres)
    assert len(blocs) == 1 and "Section ajoutée" in blocs[0]
    assert sans.replace("\n", "") == avant.replace("\n", "")


def test_split_inserted_sections_ne_cible_qu_un_document_sans_bloc():
    corps = "<html><body><p>Rien</p></body></html>"
    sans, blocs = core.split_inserted_sections(corps)
    assert blocs == [] and sans == corps


def test_section_presence_compare_le_texte_et_non_les_balises():
    avant = "<html><body><p>Avant</p></body></html>"
    section = core.render_section_html(SECTION_MD)
    apres = core.insert_section_html(avant, section)
    assert core.section_presence(apres, section) is True
    # Le DOCX ré-exporté ne porte pas les mêmes attributs : le texte suffit.
    reexporte = (
        "<html><body><h2>N — Section ajoutée</h2>"
        "<p>Intro de la section ajoutée.</p>"
        "<p><em>Dossier : ligne 1.</em></p>"
        "<p><strong>Ta réponse</strong> :</p></body></html>"
    )
    assert core.section_presence(reexporte, section) is True
    # Une insertion partielle (le titre sans le corps) n'est pas vérifiée.
    partiel = "<html><body><h2>N — Section ajoutée</h2></body></html>"
    assert core.section_presence(partiel, section) is False
    assert core.section_presence(reexporte, "<h2>Autre</h2>") is False


def test_count_section_occurrences_compte_le_titre_de_la_section():
    """L'unicité se mesure sur le titre : c'est lui qui identifie l'insertion."""
    section = core.render_section_html(SECTION_MD)
    vide = "<html><body><h2>A — Section</h2></body></html>"
    assert core.count_section_occurrences(vide, section) == 0
    une = "<html><body><h2>A — Section</h2><h2>N — Section ajoutée</h2></body></html>"
    assert core.count_section_occurrences(une, section) == 1
    deux = une.replace("</body>", "<h2>N — Section ajoutée</h2></body>")
    assert core.count_section_occurrences(deux, section) == 2
    # Une section sans titre ne se compte pas.
    assert core.count_section_occurrences(une, "<p>Sans titre</p>") == 0


def test_check_insert_preserves_document_accepte_l_insertion_et_refuse_la_perte():
    avant = ["Titre", "Section"]
    section = core.render_section_html(SECTION_MD)
    core.check_insert_preserves_document(avant, avant + ["N — Section ajoutée"], section)
    with pytest.raises(core.OrganError):
        core.check_insert_preserves_document(avant, ["Titre"], section)
    with pytest.raises(core.OrganError):
        core.check_insert_preserves_document(avant, avant + ["Autre"], section)


# --- insertion de section (CLI, transport simulé) -------------------------


def _section_file(tmp_path: Path) -> str:
    path = tmp_path / "section.md"
    path.write_text(SECTION_MD, encoding="utf-8")
    return str(path)


class DriveAvecDocx(FakeDrive):
    """Transport simulé qui rejoue l'aller-retour : le Doc publié est ré-exporté.

    Tant que rien n'a été publié, l'export rend le Doc d'origine ; la
    publication enregistre le contenu publié ; l'export qui suit rend un DOCX
    **reconstitué** depuis ce contenu, comme le ferait Google Docs. C'est ce
    qui permet d'éprouver la vérification d'après écriture pour de bon, et
    la garde de révision (le Doc doit être identique entre la lecture et le
    contrôle qui précède l'écriture).
    """

    def __init__(self, source: Path, workdir: Path) -> None:
        super().__init__(text="Successfully updated file: registre")
        self.source = source
        self.workdir = workdir
        self.exports = 0
        self.published = ""

    def __call__(self, tool: str, arguments: dict) -> mod.ToolResult:
        self.calls.append((tool, arguments))
        if tool == mod.TOOL_PUBLISH:
            self.published = arguments["content"]
            return self.result
        if tool == mod.TOOL_EXPORT:
            self.exports += 1
            if self.published:
                chemin = self.workdir / "reexporte.docx"
                _docx_depuis_html(chemin, self.published)
            else:
                chemin = self.source
            return mod.ToolResult(text=f"File downloaded successfully!\nSaved to: {chemin}")
        return self.result


def _docx_depuis_html(chemin: Path, body_html: str) -> Path:
    """Reconstitue un DOCX depuis un corps HTML (titres et paragraphes)."""
    paragraphs: list[tuple[str | None, str]] = []
    for match in re.finditer(
        r"<h([1-6])[^>]*>(.*?)</h\1>|<p[^>]*>(.*?)</p>|<li[^>]*>(.*?)</li>",
        body_html, re.DOTALL,
    ):
        niveau, titre, paragraphe, item = match.groups()
        if niveau:
            paragraphs.append((f"Heading{niveau}", _texte_de(titre)))
        elif paragraphe is not None:
            paragraphs.append((None, _texte_de(paragraphe)))
        elif item is not None:
            paragraphs.append(("ListParagraph", _texte_de(item)))
    return make_docx(chemin, paragraphs)


def _texte_de(markup: str) -> str:
    return re.sub(r"\s+", " ", re.sub(r"<[^>]+>", "", markup)).strip()


def test_insert_section_dry_run_sans_reseau_rend_la_fusion_depuis_un_docx_local(
        cfg, env, tmp_path, capsys):
    """Le dry-run n'appelle rien : sa base est le DOCX local fourni."""
    docx = answered_docx(tmp_path / "source.docx")
    fake = DriveAvecDocx(docx, tmp_path)
    html_out = tmp_path / "apercu.html"
    argv = ["insert-section", "--section", _section_file(tmp_path),
            "--dry-run", "--from-docx", str(docx),
            "--html-out", str(html_out), "--config", cfg]
    assert mod.main(argv, call_tool=fake, environ=env) == 0
    rapport = json.loads(capsys.readouterr().out)
    assert rapport["called"] is False and rapport["inserted"] is True
    assert rapport["network"] is False
    # Le Doc synthétique porte cinq titres (deux sections, trois fiches).
    assert rapport["sections_before"] == 5 and rapport["sections_after"] == 6
    # Aucun appel : le dry-run ne joint pas le réseau.
    assert fake.calls == []
    page = html_out.read_text(encoding="utf-8")
    assert "N — Section ajoutée" in page
    assert page.index("A — Section") < page.index("N — Section ajoutée")
    assert not _state(cfg, env).exists()


def test_insert_section_dry_run_refuse_sans_base_locale_et_n_appelle_rien(
        cfg, env, tmp_path, capsys):
    """Sans DOCX local ni export enregistré, le dry-run refuse au lieu d'appeler Drive."""
    fake = FakeDrive()
    argv = ["insert-section", "--section", _section_file(tmp_path),
            "--dry-run", "--config", cfg]
    assert mod.main(argv, call_tool=fake, environ=env) == mod.EXIT_REFUSED
    assert fake.calls == []
    assert "base locale" in capsys.readouterr().err


def test_insert_section_dry_run_utilise_le_dernier_export_local_sans_reseau(
        cfg, env, tmp_path, capsys):
    """Le dernier export enregistré est la base du dry-run : le réseau n'est pas joint."""
    source = answered_docx(tmp_path / "source.docx")
    out = tmp_path / "export.docx"
    fake = FakeDrive(text=f"File downloaded successfully!\nSaved to: {source}")
    assert mod.main(["--config", cfg, "export", "--out", str(out)],
                    call_tool=fake, environ=env) == 0
    capsys.readouterr()
    vide = FakeDrive()
    argv = ["insert-section", "--section", _section_file(tmp_path),
            "--dry-run", "--config", cfg]
    assert mod.main(argv, call_tool=vide, environ=env) == 0
    assert vide.calls == []
    rapport = json.loads(capsys.readouterr().out)
    assert rapport["base"] == str(out) and rapport["network"] is False


def test_insert_section_publie_le_doc_preserve_et_verifie_apres_ecriture(cfg, env, tmp_path, capsys):
    _etat_recolte_fraiche(cfg, env)  # la garde autorise : l'insertion s'écrit
    docx = answered_docx(tmp_path / "source.docx")
    fake = DriveAvecDocx(docx, tmp_path)
    argv = ["insert-section", "--section", _section_file(tmp_path),
            "--html-out", str(tmp_path / "apercu.html"), "--config", cfg]
    assert mod.main(argv, call_tool=fake, environ=env) == 0
    rapport = json.loads(capsys.readouterr().out)
    assert rapport["called"] is True and rapport["verified"] is True
    assert rapport["guard"]["allowed"] is True
    outils = [outil for outil, _ in fake.calls]
    # Export (lecture), relecture de révision, publication, export de contrôle.
    assert outils == [mod.TOOL_EXPORT, mod.TOOL_EXPORT, mod.TOOL_PUBLISH, mod.TOOL_EXPORT]
    _, arguments = fake.calls[2]
    assert arguments["file_id"] == DOC_ID and arguments["mode"] == "replace"
    assert arguments["source_format"] == "html"
    contenu = arguments["content"]
    # Le contenu existant est préservé : chaque section d'origine est encore là.
    for titre in ("A — Section", "Lane Q1 — Première question", "B — Section"):
        assert titre in contenu
    assert "N — Section ajoutée" in contenu
    state = json.loads(_state(cfg, env).read_text(encoding="utf-8"))
    evenement = state["history"][-1]
    # Deux événements : l'écriture, puis la vérification d'après écriture.
    assert [e["action"] for e in state["history"]][-2:] == [
        "insert_section", "insert_section_verified"
    ]
    assert evenement["action"] == "insert_section_verified" and evenement["verified"] is True
    assert state["last_insert_section_sections_before"] == 5
    assert state["last_insert_section_sections_after"] == 6
    assert state["last_insert_section_verified_at"]


def test_insert_section_refuse_tant_qu_une_recolte_ne_pas_suivre(cfg, env, tmp_path, capsys):
    """La republication écrase le Doc : la garde « récolter avant écrire » s'y applique."""
    docx = answered_docx(tmp_path / "source.docx")
    fake = DriveAvecDocx(docx, tmp_path)
    argv = ["insert-section", "--section", _section_file(tmp_path), "--config", cfg]
    assert mod.main(argv, call_tool=fake, environ=env) == mod.EXIT_REFUSED
    assert fake.calls == []
    assert "récolte" in capsys.readouterr().err
    assert not _state(cfg, env).exists()


def test_insert_section_force_passe_outre_la_garde_et_le_dit(cfg, env, tmp_path):
    docx = answered_docx(tmp_path / "source.docx")
    fake = DriveAvecDocx(docx, tmp_path)
    argv = ["insert-section", "--section", _section_file(tmp_path), "--force", "--config", cfg]
    assert mod.main(argv, call_tool=fake, environ=env) == mod.EXIT_OK
    state = json.loads(_state(cfg, env).read_text(encoding="utf-8"))
    assert state["last_insert_section_forced"] is True


def test_insert_section_refuse_un_doc_cible_avec_un_espace(cfg, env, tmp_path, capsys):
    fake = FakeDrive()
    argv = ["insert-section", "--section", _section_file(tmp_path), "--config", cfg]
    assert mod.main(argv + ["--doc-id", "doc avec espace"], call_tool=fake, environ=env) \
        == mod.EXIT_ERROR
    assert fake.calls == []
    assert "espace" in capsys.readouterr().err


def test_insert_section_refuse_une_section_illisible_ou_vide(cfg, env, tmp_path, capsys):
    fake = FakeDrive()
    argv = ["insert-section", "--section", str(tmp_path / "absent.md"), "--config", cfg]
    assert mod.main(argv, call_tool=fake, environ=env) == mod.EXIT_ERROR
    assert fake.calls == []
    vide = tmp_path / "vide.md"
    vide.write_text("   \n", encoding="utf-8")
    assert mod.main(["insert-section", "--section", str(vide), "--config", cfg],
                    call_tool=fake, environ=env) == mod.EXIT_ERROR
    assert fake.calls == []


def test_insert_section_echoue_sans_ecrire_si_le_doc_ne_se_verifie_pas(cfg, env, tmp_path, capsys):
    """Un export qui ne porte pas la section après écriture : rien n'est déclaré fait."""
    _etat_recolte_fraiche(cfg, env)
    docx = answered_docx(tmp_path / "source.docx")
    vide = tmp_path / "vide.docx"
    make_docx(vide, [(None, "Sans rapport")])

    class Compare(FakeDrive):
        """Les deux lectures rendent le Doc ; le contrôle d'après écriture non."""

        def __init__(self) -> None:
            super().__init__(text="Successfully updated file: registre")
            self.exports = 0

        def __call__(self, tool: str, arguments: dict) -> mod.ToolResult:
            self.calls.append((tool, arguments))
            if tool == mod.TOOL_EXPORT:
                self.exports += 1
                chemin = docx if self.exports <= 2 else vide
                return mod.ToolResult(text=f"File downloaded successfully!\nSaved to: {chemin}")
            return self.result

    fake = Compare()
    argv = ["insert-section", "--section", _section_file(tmp_path), "--config", cfg]
    assert mod.main(argv, call_tool=fake, environ=env) == mod.EXIT_ERROR
    assert "insertion non vérifiée" in capsys.readouterr().err
    state = json.loads(_state(cfg, env).read_text(encoding="utf-8"))
    assert state["last_insert_section_at"]
    assert state.get("last_insert_section_verified") is None


def test_insert_section_inscrit_l_echec_du_transport(cfg, env, tmp_path):
    """La publication refusée est inscrite : la tentative est tracée."""
    _etat_recolte_fraiche(cfg, env)
    docx = answered_docx(tmp_path / "source.docx")

    class Refus(DriveAvecDocx):
        def __call__(self, tool: str, arguments: dict) -> mod.ToolResult:
            if tool == mod.TOOL_PUBLISH:
                self.calls.append((tool, arguments))
                return mod.ToolResult(text="refus", is_error=True)
            return super().__call__(tool, arguments)

    fake = Refus(docx, tmp_path)
    argv = ["insert-section", "--section", _section_file(tmp_path), "--config", cfg]
    assert mod.main(argv, call_tool=fake, environ=env) == mod.EXIT_ERROR
    state = json.loads(_state(cfg, env).read_text(encoding="utf-8"))
    assert state["last_insert_section_ok"] is False
    assert state["history"][-1]["action"] == "insert_section"
    assert state.get("last_insert_section_verified_at") is None


def test_insert_section_refuse_l_export_si_le_transport_echoue(cfg, env, tmp_path):
    """Un export en échec : rien n'est écrit dans le Doc, rien n'est inscrit."""
    _etat_recolte_fraiche(cfg, env)
    fake = FakeDrive(text="**ACTION REQUIRED: Google Authentication Needed**",
                     is_error=True)
    argv = ["insert-section", "--section", _section_file(tmp_path), "--config", cfg]
    assert mod.main(argv, call_tool=fake, environ=env) == mod.EXIT_ERROR
    assert [outil for outil, _ in fake.calls] == [mod.TOOL_EXPORT]
    state = json.loads(_state(cfg, env).read_text(encoding="utf-8"))
    # L'export ayant échoué, aucun événement d'écriture n'est inscrit.
    assert "history" not in state and "last_insert_section_at" not in state


def test_insert_section_utilise_le_doc_id_de_la_configuration_sans_le_leaker(cfg, env, tmp_path, capsys):
    _etat_recolte_fraiche(cfg, env)
    docx = answered_docx(tmp_path / "source.docx")
    fake = DriveAvecDocx(docx, tmp_path)
    argv = ["insert-section", "--section", _section_file(tmp_path), "--config", cfg]
    assert mod.main(argv, call_tool=fake, environ=env) == 0
    for _, arguments in fake.calls:
        assert arguments["file_id"] == DOC_ID
    # Aucun identifiant de Doc ni de compte dans la sortie lisible.
    sortie = capsys.readouterr().out
    assert DOC_ID not in sortie and _account() not in sortie


def test_insert_section_refuse_une_section_deja_presente_et_n_ecrit_rien(
        cfg, env, tmp_path, capsys):
    """La section est déjà dans le Doc : l'insertion est refusée (idempotence)."""
    _etat_recolte_fraiche(cfg, env)
    docx = make_docx(tmp_path / "source.docx", [
        ("Heading2", "A — Section"),
        ("Heading2", "N — Section ajoutée"),
    ])
    fake = DriveAvecDocx(docx, tmp_path)
    argv = ["insert-section", "--section", _section_file(tmp_path), "--config", cfg]
    assert mod.main(argv, call_tool=fake, environ=env) == mod.EXIT_REFUSED
    assert "déjà présente" in capsys.readouterr().err
    # Seule la lecture a eu lieu : rien n'a été écrit dans le Doc.
    assert [outil for outil, _ in fake.calls] == [mod.TOOL_EXPORT]


def test_insert_section_allow_duplicate_accepte_la_section_deja_presente(
        cfg, env, tmp_path, capsys):
    """`--allow-duplicate` est explicite : la section est ajoutée une fois de plus."""
    _etat_recolte_fraiche(cfg, env)
    docx = make_docx(tmp_path / "source.docx", [
        ("Heading2", "A — Section"),
        ("Heading2", "N — Section ajoutée"),
    ])
    fake = DriveAvecDocx(docx, tmp_path)
    argv = ["insert-section", "--section", _section_file(tmp_path),
            "--allow-duplicate", "--config", cfg]
    assert mod.main(argv, call_tool=fake, environ=env) == 0
    rapport = json.loads(capsys.readouterr().out)
    assert rapport["occurrences_before"] == 1
    assert rapport["occurrences_after"] == 2
    assert rapport["verified"] is True


def test_insert_section_refuse_une_revision_perimee_sans_ecrire(
        cfg, env, tmp_path, capsys):
    """Le Doc change entre la lecture et l'écriture : rien n'est écrit."""
    _etat_recolte_fraiche(cfg, env)
    docx = answered_docx(tmp_path / "source.docx")
    modifie = make_docx(tmp_path / "modifie.docx", [
        ("Heading2", "A — Section modifiée par un tiers"),
    ])

    class Concurrent(FakeDrive):
        """Le Doc change entre la première lecture et le contrôle de révision."""

        def __init__(self) -> None:
            super().__init__(text="Successfully updated file: registre")
            self.exports = 0

        def __call__(self, tool: str, arguments: dict) -> mod.ToolResult:
            self.calls.append((tool, arguments))
            if tool == mod.TOOL_EXPORT:
                self.exports += 1
                chemin = docx if self.exports == 1 else modifie
                return mod.ToolResult(text=f"File downloaded successfully!\nSaved to: {chemin}")
            return self.result

    fake = Concurrent()
    argv = ["insert-section", "--section", _section_file(tmp_path), "--config", cfg]
    assert mod.main(argv, call_tool=fake, environ=env) == mod.EXIT_REFUSED
    assert "révision périmée" in capsys.readouterr().err
    assert mod.TOOL_PUBLISH not in [outil for outil, _ in fake.calls]


def test_insert_section_echoue_si_la_section_apparait_deux_fois_apres_ecriture(
        cfg, env, tmp_path, capsys):
    """L'unicité se vérifie : un export qui porte deux fois la section échoue."""
    _etat_recolte_fraiche(cfg, env)
    docx = answered_docx(tmp_path / "source.docx")
    double = make_docx(tmp_path / "double.docx", [
        ("Heading2", "A — Section"),
        ("Heading2", "N — Section ajoutée"),
        (None, "Intro de la section ajoutée."),
        ("ListParagraph", "Dossier : ligne 1."),
        (None, "Ta réponse :"),
        ("Heading2", "N — Section ajoutée"),
    ])

    class Doublon(DriveAvecDocx):
        """Le contrôle d'après écriture rend un Doc qui porte deux fois la section."""

        def __call__(self, tool: str, arguments: dict) -> mod.ToolResult:
            if tool == mod.TOOL_EXPORT:
                self.calls.append((tool, arguments))
                self.exports += 1
                chemin = self.source if self.exports <= 2 else double
                return mod.ToolResult(text=f"File downloaded successfully!\nSaved to: {chemin}")
            return super().__call__(tool, arguments)

    fake = Doublon(docx, tmp_path)
    argv = ["insert-section", "--section", _section_file(tmp_path), "--config", cfg]
    assert mod.main(argv, call_tool=fake, environ=env) == mod.EXIT_ERROR
    assert "2 fois" in capsys.readouterr().err
    state = json.loads(_state(cfg, env).read_text(encoding="utf-8"))
    assert state.get("last_insert_section_verified") is None


def test_insert_section_refuse_from_docx_hors_dry_run(cfg, env, tmp_path, capsys):
    """Une écriture relit le Doc courant : `--from-docx` n'y a pas sa place."""
    _etat_recolte_fraiche(cfg, env)
    docx = answered_docx(tmp_path / "source.docx")
    fake = DriveAvecDocx(docx, tmp_path)
    argv = ["insert-section", "--section", _section_file(tmp_path),
            "--from-docx", str(docx), "--config", cfg]
    assert mod.main(argv, call_tool=fake, environ=env) == mod.EXIT_ERROR
    assert fake.calls == []
    assert "dry-run" in capsys.readouterr().err


# --- aucune valeur sensible en littéral ----------------------------------


def _constantes(path: Path) -> list[str]:
    tree = ast.parse(path.read_text(encoding="utf-8"))
    return [node.value for node in ast.walk(tree)
            if isinstance(node, ast.Constant) and isinstance(node.value, str)]


def test_aucun_litteral_sensible_dans_le_code_les_tests_et_la_doc():
    mail = re.compile(r"[A-Za-z0-9._%+-]+" + chr(64) + r"[A-Za-z0-9.-]+[.][A-Za-z]{2,}")
    id_doc = re.compile(r"[A-Za-z0-9_-]{33,44}$")
    client = re.compile(r"[0-9]+-[a-z0-9]{5,}[.]apps[.]google" + "usercontent[.]com")
    secret = ("GOC" + "SPX-", "ya" + "29.", "AI" + "za", "-----" + "BEGIN", "sk" + "-live-")
    sources = [SCRIPT, CORE, Path(__file__)]
    valeurs = [v for path in sources for v in _constantes(path)]
    for valeur in valeurs:
        assert not mail.search(valeur), valeur
        assert not client.search(valeur), valeur
        assert not (id_doc.fullmatch(valeur) and any(c.isdigit() for c in valeur)), valeur
        assert not any(marqueur in valeur for marqueur in secret), valeur
    readme = (COORD_DIR / "README.md").read_text(encoding="utf-8")
    section = readme.split("## Organe `maintainer_doc`", 1)[1].split("\n## ", 1)[0]
    reference = REPO_ROOT / "docs" / "reference" / "scripts-reference.md"
    ligne = [l for l in reference.read_text(encoding="utf-8").splitlines()
             if "scripts/coordination/maintainer_doc.py" in l]
    for texte in [section, *ligne]:
        assert not mail.search(texte) and not client.search(texte)
        for mot in texte.split():
            assert not (id_doc.fullmatch(mot) and any(c.isdigit() for c in mot)), mot
