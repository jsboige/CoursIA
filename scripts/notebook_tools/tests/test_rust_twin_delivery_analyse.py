"""Tests de la couche d'analyse pure rust_twin_delivery_analyse.py (motif #26364).

Quatre familles :

* le COMPORTEMENT des fonctions pures : resolution des options (environnement
  recu en parametre), chemins d'une page, corps de PR et gardes post-POST, faits
  d'execution d'un carnet, messages et arguments de commit, lecture des reponses
  git et gh, commandes d'organes, rapport d'etat, marqueur ``[DELIVERED]`` ;
* les deux tests d'origine de la garde pre-POST et du modele de corps de PR,
  deplaces de ``test_rust_twin_delivery.py`` sans changer leurs assertions (la
  specification y est un module factice au lieu d'un ``spec.py`` charge) ;
* la PURETE du module, verifiee sur l'arbre syntaxique : aucun fichier, aucun
  processus, aucune horloge, aucun print, aucun acces a l'environnement global ;
* l'INTEGRITE de l'organe : il expose les noms deplaces (meme objet, l'import
  ne recree rien) et ne les redefinit pas.

Les tests de comportement ne touchent aucun disque et ne lancent aucun
processus : les carnets sont des dicts, la specification un ``SimpleNamespace``,
les options des ``DeliveryOpts`` sans chemin reel. Les controles de purete et
d'integrite lisent seulement le texte source des deux modules.
"""
from __future__ import annotations

import ast
import json
import sys
import types
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import rust_twin_delivery_analyse as analyse  # noqa: E402
import rust_twin_delivery as organe  # noqa: E402
import rust_twin_page_analyse as page  # noqa: E402

SOURCE_MODULE = Path(analyse.__file__)
SOURCE_ORGANE = Path(organe.__file__)

SERIES = "MyIA.AI.Notebooks/GameTheory/TestSeries"
STEM = "TestPage"
RS_REL = f"{SERIES}/{STEM}-Rust.ipynb"
PY_REL = f"{SERIES}/{STEM}-Python.ipynb"
PAIR_REL = "scripts/notebook_tools/twin_pairs.d/testpage-pair.yaml"
CONF_REL = "scripts/notebook_tools/rust_conformance.d/testpage.yaml"
ATT = "scripts/notebook_tools/twin_pairs.d/testpage-pair/0001-2026-12-19-test-lane-CoursIA.yaml"
LANE = "test-lane:CoursIA"
NT = "scripts/notebook_tools"

# Meme specification que ``spec_source`` de test_rust_twin_delivery.py, sans fichier ni import.
SPEC = dict(
    key="k", series=SERIES, stem=STEM, amorce="C:/nul/amorce.p1.ipynb",
    rust_label="", py_label="jumeau Python", py_nav_label="jumeau Rust", readme_label="Rust",
    pair_rel=PAIR_REL, pair_name="TestPage C#", conf_name="TestPage C#",
    conf_family="GameTheory/TestSeries", conf_rel=CONF_REL,
    commit_title="Add(gametheory,#999): jumeau Rust TestPage",
    one_line="Page de test du paquet rust-twin : une phrase assez descriptive.",
    what=["Un point de contenu.", "Un deuxieme point de contenu."],
    confront=["| 1 | Constantes identiques. |"],
    differences=["Ecart declare un : tirages non reproductibles, tolerance annoncee."],
    markdown_note="Une cellule markdown adaptee.",
    attestation_reason="Deterministe, tolerance declaree sur le tirage.",
    see=[],
)
MEASURES = [page.whole(1, "m1", "sortie entiere identique")]
# Module de specification factice : ce que la couche pure attend d'un spec.py charge.
MOD = types.SimpleNamespace(SPEC=SPEC, measures=lambda: MEASURES)

FONCTIONS_DEPLACEES = (
    "attestation_commit_args",
    "attestation_update_args",
    "basename",
    "body_looks_json",
    "body_mismatch",
    "chain_prev",
    "check_report_lines",
    "clean_tracked_lines",
    "comment_id",
    "commit1_files",
    "commit1_message",
    "coauthor_trailer",
    "default_py_note",
    "deliver_result",
    "delivered_item",
    "delivered_summary",
    "ensure_lane_trailer",
    "execution_call",
    "execution_duration",
    "execution_state",
    "execution_state_label",
    "final_control_commands",
    "fix_attestation_commit_args",
    "fix_attestation_reason",
    "fix_branch",
    "fix_organ_commands",
    "guard_marker_comment",
    "guard_pr_body",
    "marker_payload",
    "marker_ref",
    "measure_tolerance",
    "need",
    "page_paths",
    "parse_repo_slug",
    "pr_body",
    "pr_create_url",
    "pr_from_deliver",
    "pr_list_urls",
    "pr_number",
    "prepare_execution_lines",
    "prepare_organ_commands",
    "published_length",
    "resolve_branch",
    "resolve_issue",
    "resolve_lane",
    "resume_attestation_commit_args",
    "resume_attestation_reason",
    "see_text",
    "spec_line",
)
CLASSES_DEPLACEES = ("DeliveryOpts", "Stop")
FONCTIONS_IMPIRES = (
    "log", "tail", "git_out", "git_bytes", "short_rev", "repo_slug", "acquire_worktree", "mint_id",
    "prepare_page", "resume_page", "check_page", "chain", "fix_page", "marker_prepare", "marker_post",
    "main", "_factory", "_dispatch",
)


# ------------------------------------------------------------------ fixtures

def opts(**kw) -> analyse.DeliveryOpts:
    """Options d'une page, sans chemin reel (la couche pure n'y touche pas)."""
    base = dict(repo=None, worktree=None, branch="feature/999-k1-rust", lane=LANE, issue="999", key="k1",
                scratch=None)
    base.update(kw)
    return analyse.DeliveryOpts(**base)


def md_cell(src: str) -> dict:
    return {"cell_type": "markdown", "metadata": {}, "id": "md", "source": page.to_lines(src)}


def code_cell(src: str, outputs: list | None = None, exec_count: int | None = None,
              metadata: dict | None = None) -> dict:
    return {"cell_type": "code", "metadata": metadata or {}, "id": "code",
            "execution_count": exec_count, "outputs": outputs or [], "source": page.to_lines(src)}


def python_nb() -> dict:
    return {"cells": [
        md_cell("# Titre du carnet\n\n**Navigation** | [Index](../README.md)\n\nTexte d'intro.\n"),
        code_cell("print(42)", outputs=[{"output_type": "stream", "name": "stdout", "text": ["42\n"]}]),
        md_cell("Constat : la valeur est 42."),
    ], "metadata": {"kernelspec": {"name": "python3"}}, "nbformat": 4, "nbformat_minor": 5}


def amorce_nb() -> dict:
    return {"cells": [
        code_cell('println!("{}", 42);',
                  outputs=[{"output_type": "stream", "name": "stdout", "text": ["42\n"]}],
                  exec_count=1, metadata={"papermill": {"duration": 0.2}}),
    ], "metadata": {"kernelspec": {"display_name": "Rust", "language": "rust", "name": "rust"},
                    "language_info": {"name": "rust"}, "papermill": {"duration": 0.2, "version": "test"}},
        "nbformat": 4, "nbformat_minor": 5}


def executed_nb(duration: float | None = 3.2, *, error: bool = False, counted: bool = True) -> dict:
    """Carnet Rust tel que le worktree le porte apres execution (assemblage, puis papermill)."""
    nb = page.assemble(python_nb(), amorce_nb(), {})
    code = nb["cells"][1]
    if error:
        code["outputs"] = [{"output_type": "error", "ename": "E", "evalue": "panique", "traceback": []}]
    if not counted:
        code["execution_count"] = None
    if duration is not None:
        nb["metadata"]["papermill"] = {"duration": duration, "version": "1.2.3"}
    return nb


# ------------------------------------------------------------------ options

def test_need_leve_stop_avec_le_motif():
    assert analyse.need(True, "motif") is None
    with pytest.raises(analyse.Stop) as exc:
        analyse.need(False, "motif")
    assert str(exc.value) == "motif"


def test_resolve_lane_et_issue_option_cli_avant_environnement():
    assert analyse.resolve_lane("cli:ws", {"RUST_TWIN_LANE": "env:ws"}) == "cli:ws"
    assert analyse.resolve_lane(None, {"RUST_TWIN_LANE": "env:ws"}) == "env:ws"
    assert analyse.resolve_issue("12", {"RUST_TWIN_ISSUE": "34"}) == "12"
    assert analyse.resolve_issue(None, {"RUST_TWIN_ISSUE": "34"}) == "34"
    with pytest.raises(analyse.Stop, match="lane absente"):
        analyse.resolve_lane(None, {})
    with pytest.raises(analyse.Stop, match="lane absente"):
        analyse.resolve_lane(None, {"RUST_TWIN_LANE": ""})
    with pytest.raises(analyse.Stop, match="issue absente"):
        analyse.resolve_issue(None, {})


def test_resolve_branch():
    assert analyse.resolve_branch(None, "999", "k1") == "feature/999-k1-rust"
    assert analyse.resolve_branch("", "999", "k1") == "feature/999-k1-rust"
    assert analyse.resolve_branch("fix/testpage", "999", "k1") == "fix/testpage"


# ------------------------------------------------------------------ chemins et libelles

def test_basename():
    assert analyse.basename("a/b/c.ipynb") == "c.ipynb"
    assert analyse.basename("C:\\x\\y.yaml") == "y.yaml"
    assert analyse.basename("nom") == "nom"


def test_page_paths():
    paths = analyse.page_paths(SPEC, opts())
    assert paths == {
        "series": SERIES, "py_rel": PY_REL, "rs_rel": RS_REL,
        "att_dir": "scripts/notebook_tools/twin_pairs.d/testpage-pair",
        "lane_file": "test-lane-CoursIA", "scope_prefix": "#999",
    }
    scoped = analyse.page_paths(SPEC, opts(scope="gametheory"))
    assert scoped["scope_prefix"] == "gametheory,#999" and scoped["rs_rel"] == RS_REL
    # paire sans extension : le dossier d'attestations est le chemin de la paire
    assert analyse.page_paths(dict(SPEC, pair_rel="scripts/x/paire"), opts())["att_dir"] == "scripts/x/paire"


def test_see_text_et_notes():
    assert analyse.see_text(SPEC, "999") == "See #999"
    assert analyse.see_text(dict(SPEC, see=[3, 4]), "999") == "See #999, #3, #4"
    assert analyse.default_py_note(dict(SPEC, py_note="markdown seul")) == "markdown seul"
    assert "0 cellule de code" in analyse.default_py_note(SPEC)
    assert analyse.coauthor_trailer(None) == ""
    assert analyse.coauthor_trailer("A <a@x.test>") == "Co-Authored-By: A <a@x.test>\n"


def test_measure_tolerance():
    mes = [page.whole(1, "m1", "a"), page.whole(2, "m2", "b", tol=3), page.whole(3, "m3", "c", tol=0)]
    assert analyse.measure_tolerance(mes) == (3, 1, "dont 1 a tolerance declaree, les autres a tolerance 0")
    assert analyse.measure_tolerance([page.whole(1, "m1", "a")]) == (1, 0, "tolerance 0")
    assert analyse.measure_tolerance([]) == (0, 0, "tolerance 0")


def test_parse_repo_slug():
    assert analyse.parse_repo_slug("https://github.com/foo/bar.git") == "foo/bar"
    assert analyse.parse_repo_slug("https://github.com/foo/bar") == "foo/bar"
    assert analyse.parse_repo_slug("https://github.com/foo/bar/") == "foo/bar"
    assert analyse.parse_repo_slug("git@github.com:foo/bar.git") == "foo/bar"
    assert analyse.parse_repo_slug("file:///C:/tmp/origin.git") == "tmp/origin"
    with pytest.raises(analyse.Stop, match="origine illisible"):
        analyse.parse_repo_slug("origine-inconnue")


# ------------------------------------------------------------------ corps de PR et gardes (tests d'origine, deplaces)

def test_guard_pr_body():
    with pytest.raises(analyse.Stop):
        analyse.guard_pr_body("court")
    analyse.guard_pr_body("x" * 501)


def test_pr_body_modele():
    nb = executed_nb()
    counts = [1]
    body = analyse.pr_body(MOD, "DEEP/notebook-python #100", nb, counts, "0001-x.yaml", opts())
    assert "Grain: DEEP/notebook-python — lane " + LANE in body
    assert "See #999" in body
    assert "check_twin_parity.py" in body and "0 erreur, 3.2 s" in body
    assert "Co-Authored-By" not in body  # aucun litteral de credit
    assert body.count("```") == 0 and chr(0x1F916) not in body  # aucun emoji


def test_pr_body_compte_les_mesures_et_suit_la_spec():
    nb = executed_nb()
    body = analyse.pr_body(MOD, "DEEP/notebook-python #100", nb, [1, 2, 3], "0001-x.yaml", opts())
    assert "3 cellules, 1 de code (indices 1)." in body
    assert "Compteurs 1 a 3, sorties commitees." in body
    assert "Durees des blocs (s) : 0.2." in body
    assert "(papermill\n1.2.3)" in body  # version papermill du carnet execute
    assert "entree\n  `" + CONF_REL + "` (1 mesures, tolerance 0) ; attestation\n  0001" in body
    assert "`check_rust_conformance.py --entry testpage.yaml` : 1 mesures conformes" in body
    assert "- Un point de contenu.\n- Un deuxieme point de contenu.\n" in body
    assert "| 1 | Constantes identiques. |" in body
    assert "1. Ecart declare un : tirages non reproductibles, tolerance annoncee." in body
    mod = types.SimpleNamespace(SPEC=SPEC, measures=lambda: MEASURES + [page.whole(2, "m2", "b", tol=1)])
    assert "(2 mesures, dont 1 a tolerance declaree, les autres a tolerance 0)" in analyse.pr_body(
        mod, "p", nb, [1], "0001-x.yaml", opts())
    mod = types.SimpleNamespace(SPEC=SPEC, measures=lambda: MEASURES, EXTRA_ORGANS="- Organe supplementaire.\n\n")
    assert "- Organe supplementaire." in analyse.pr_body(mod, "p", nb, [1], "0001-x.yaml", opts())


def test_published_length_et_body_mismatch():
    assert analyse.published_length(None) == 0
    assert analyse.published_length("") == 0
    assert analyse.published_length("a\r\nb\r\n") == 4  # CRLF de l'API ramene a LF
    assert analyse.body_mismatch("abcdef", "abcdef") is None
    assert analyse.body_mismatch("abc\ndef", "abc\r\ndef") is None  # CRLF de l'API ramene a LF
    assert "8 caracteres pour 7 envoyes" in analyse.body_mismatch("abc\ndef", "abc\r\ndef\r\n")  # saut final en plus
    assert analyse.body_mismatch("abcdef", "abc") == "garde post-POST : corps publie 3 caracteres pour 6 envoyes"
    assert "0 caracteres pour 6 envoyes" in analyse.body_mismatch("abcdef", None)


def test_body_looks_json():
    assert analyse.body_looks_json('{"body": "x"}')
    assert analyse.body_looks_json('  {"body": "x"}')
    assert not analyse.body_looks_json("Grain: DEEP/notebook-python #1")
    assert not analyse.body_looks_json("")


# ------------------------------------------------------------------ faits d'execution

def test_execution_state_rend_les_faits_du_carnet_execute():
    state = analyse.execution_state(executed_nb())
    assert state == {"code_cells": 1, "counts": [1], "duration": 3.2, "durations": [0.2]}


def test_execution_state_refuse_une_sortie_d_erreur():
    with pytest.raises(analyse.Stop, match=r"execution : erreurs=1 compteurs=\[1\]"):
        analyse.execution_state(executed_nb(error=True))


def test_execution_state_refuse_une_cellule_sans_compteur():
    with pytest.raises(analyse.Stop, match=r"execution : erreurs=0 compteurs=\[None\]"):
        analyse.execution_state(executed_nb(counted=False))


def test_execution_state_refuse_un_carnet_non_execute():
    with pytest.raises(analyse.Stop, match="carnet non execute \\(metadata.papermill.duration absent\\)"):
        analyse.execution_state(executed_nb(None))
    with pytest.raises(analyse.Stop, match="carnet non execute"):
        analyse.execution_state({"cells": [md_cell("x")], "metadata": {}})  # duree absente, sans cellule de code


def test_execution_state_label():
    assert analyse.execution_state_label(None) == "absent"
    assert analyse.execution_state_label(executed_nb(None)) == "source (execution attendue)"
    assert analyse.execution_state_label(executed_nb()) == "execute"


def test_execution_duration():
    assert analyse.execution_duration(executed_nb()) == 3.2
    fallback = {"cells": [], "metadata": {"executionDuration": 7}}
    assert analyse.execution_duration(fallback) == 7
    assert analyse.execution_duration({"cells": [], "metadata": {}}) is None


def test_execution_call_et_lignes_d_attente():
    ligne = analyse.execution_call("D:\\wt\\S\\T-Rust.ipynb", 120)
    assert ligne == ("execute_notebook(input_path=D:/wt/S/T-Rust.ipynb, output_path=D:/wt/S/T-Rust.ipynb, "
                     "kernel_name='rust', mode='sync', timeout=120s)")
    lignes = analyse.prepare_execution_lines("D:/wt/T-Rust.ipynb", 120)
    assert len(lignes) == 3
    assert lignes[0] == "  execution attendue (geste du conducteur, via le MCP jupyter-papermill) :"
    assert lignes[1] == "    " + analyse.execution_call("D:/wt/T-Rust.ipynb", 120)
    assert "normalize_papermill_paths" in lignes[2]


def test_clean_tracked_lines():
    porcelain = " M a.ipynb\n?? b.out\nA  c.yaml\n"
    assert analyse.clean_tracked_lines(porcelain) == [" M a.ipynb", "A  c.yaml"]
    assert analyse.clean_tracked_lines("") == []


# ------------------------------------------------------------------ messages de commit

def test_commit1_message():
    nb = executed_nb()
    state = analyse.execution_state(nb)
    msg = analyse.commit1_message(MOD, opts(), nb, state)
    assert msg.startswith("Add(gametheory,#999): jumeau Rust TestPage\n\n")
    assert "Troisieme cote de la paire : TestPage-Rust.ipynb, kernel evcxr,\n" in msg
    assert "3 cellules (1 de code aux indices 1), execute de bout en bout\n" in msg
    assert "(0 erreur, 3.2 s ; durees des blocs 0.2 s).\n" in msg
    assert "rust_conformance.d a 1 mesures, tolerance 0." in msg
    assert "README de la serie : lien Rust." in msg
    assert msg.endswith("See #999\n\nLane: " + LANE + "\n")
    assert "Co-Authored-By" not in msg
    camp = analyse.commit1_message(MOD, opts(campaign="station 3c", coauthor="A <a@x.test>"), nb, state)
    assert "Troisieme cote de la paire (station 3c) : " in camp
    assert camp.endswith("Lane: " + LANE + "\nCo-Authored-By: A <a@x.test>\n")


def test_commit1_files():
    paths = analyse.page_paths(SPEC, opts())
    assert analyse.commit1_files(SPEC, paths) == [RS_REL, PY_REL, f"{SERIES}/README.md", PAIR_REL, CONF_REL]
    extra = dict(SPEC, extra_rel=["figs/a.png", "data/b.csv"])
    assert analyse.commit1_files(extra, paths)[-2:] == ["figs/a.png", "data/b.csv"]


def test_deliver_result():
    nb = executed_nb()
    res = analyse.deliver_result(opts(), nb, analyse.execution_state(nb), "aaa111", "bbb222", "id-42",
                                 "0001-x.yaml", 3, 1)
    assert res == {
        "key": "k1", "branch": "feature/999-k1-rust", "commits": ["aaa111", "bbb222"], "nb_id": "id-42",
        "duration": 3.2, "durations": [0.2], "measures": 3, "attestation": "0001-x.yaml", "pr": None,
        "cells": 3, "code_cells": 1, "tolerances": 1,
    }


def test_resume_attestation_reason():
    nb = executed_nb()
    raison = analyse.resume_attestation_reason(MOD, opts(campaign="station 3c"), nb, analyse.execution_state(nb))
    assert raison.startswith("Troisieme cote ajoutee a la paire (#999 (station 3c)) : TestPage-Rust.ipynb, "
                             "kernel evcxr, 3 cellules, 1 de code, execute de bout en bout (0 erreur). ")
    assert raison.endswith("Deterministe, tolerance declaree sur le tirage. Cote Python : "
                           + analyse.default_py_note(SPEC) + ". Cote C# inchange.")


def test_arguments_des_commits_d_attestation():
    args = analyse.attestation_commit_args(subject="S", detail="D", issue="999", lane=LANE, coauthor=None)
    assert args == ["-m", "S", "-m", "D", "-m", "See #999", "-m", "Lane: " + LANE]
    args = analyse.attestation_commit_args(subject="S", detail="D", issue="999", lane=LANE, coauthor="A")
    assert args[-2:] == ["-m", "Co-Authored-By: A"]
    resume = analyse.resume_attestation_commit_args(opts(coauthor="A <a@x.test>"), "gametheory,#999", "0001-x.yaml")
    assert resume[:2] == ["-m", "Chore(gametheory,#999): attestation de parite apres ajout du cote Rust (k1)"]
    assert resume[3] == ("Attestation 0001 (audit_kind measured) : blobs des cotes apres le commit "
                         "du jumeau Rust. --update en DERNIERE operation (cf #8957).")
    assert resume[4:] == ["-m", "See #999", "-m", "Lane: " + LANE, "-m", "Co-Authored-By: A <a@x.test>"]
    fix = analyse.fix_attestation_commit_args(opts(), "#999")
    assert fix[:2] == ["-m", "Chore(#999): attestation de parite rafraichie apres correctif markdown (k1)"]
    assert fix[3] == ("Attestation du jour rafraichie (audit_kind measured) : blobs des cotes apres le commit "
                      "du correctif. --update en DERNIERE operation (cf #8957).")
    assert fix[4:] == ["-m", "See #999", "-m", "Lane: " + LANE]


def test_attestation_update_args():
    assert analyse.attestation_update_args(NT, SPEC, LANE, "raison") == [
        NT + "/check_twin_parity.py", "--pair", "TestPage C#", "--update", "--by", LANE, "--reason", "raison",
        "--audit-kind", "measured"]


def test_fix_branch_et_ensure_lane_trailer():
    assert analyse.fix_branch(SPEC, opts()) == "feature/999-k1-rust"
    assert analyse.fix_branch(dict(SPEC, branch="fix/testpage"), opts()) == "fix/testpage"
    attendu = "Fix(#999): fences typees text\n\nLane: " + LANE + "\n"
    assert analyse.ensure_lane_trailer("Fix(#999): fences typees text\n", LANE) == attendu
    assert analyse.ensure_lane_trailer("Fix(#999): x\n\nLane: autre:ws\n", LANE) == \
        "Fix(#999): x\n\nLane: autre:ws\n\nLane: " + LANE + "\n"
    deja_la = "Fix(#999): x\n\nLane: " + LANE + "\n"
    assert analyse.ensure_lane_trailer(deja_la, LANE) == deja_la


def test_fix_attestation_reason():
    raison = analyse.fix_attestation_reason(MOD, opts(), "fences typees text, markdown seul")
    assert raison == ("Correctif markdown apres livraison (#999) : TestPage-Rust.ipynb, "
                      "fences typees text, markdown seul. Deterministe, tolerance declaree sur le tirage. "
                      "Cote Python : . Cote C# inchange.")
    notee = analyse.fix_attestation_reason(MOD, opts(), "retouches")
    assert analyse.fix_attestation_reason(types.SimpleNamespace(
        SPEC=dict(SPEC, py_note="markdown seul")), opts(), "retouches") == notee.replace(
            "Cote Python : .", "Cote Python : markdown seul.")


# ------------------------------------------------------------------ reponses git / gh

def test_pr_list_urls():
    stdout = json.dumps([{"number": 1, "url": "u1", "state": "OPEN"}, {"number": 0, "url": "u0"},
                         {"url": "u2"}])
    assert analyse.pr_list_urls(stdout) == ["u1"]
    assert analyse.pr_list_urls("[]") == []
    assert analyse.pr_list_urls("pas du json") == []


def test_pr_create_url_et_pr_number():
    stdout = "- Creating pull request for b\nhttps://example.test/foo/bar/pull/7\n\nCreated pull request #7\n"
    assert analyse.pr_create_url(stdout) == "https://example.test/foo/bar/pull/7"
    assert analyse.pr_create_url("pull/1\npull/2\n") == "pull/2"  # la derniere ligne qui porte l'URL
    with pytest.raises(analyse.Stop, match="URL de PR absente"):
        analyse.pr_create_url("aucune URL\n")
    assert analyse.pr_number("https://example.test/foo/bar/pull/421") == "421"


def test_pr_from_deliver_et_chain_prev():
    assert analyse.pr_from_deliver('{"pr": "u421"}') == "u421"
    assert analyse.pr_from_deliver('{"pr": null}') is None
    assert analyse.pr_from_deliver(None) is None
    assert analyse.chain_prev("DEEP", "https://example.test/foo/bar/pull/421") == "DEEP/notebook-python #421"


# ------------------------------------------------------------------ commandes d'organes

def test_prepare_organ_commands():
    cmds = dict(analyse.prepare_organ_commands(NT, SPEC))
    assert list(cmds) == ["contrat", "conformite", "navlinks_rust", "navlinks_python"]
    assert cmds["contrat"] == [NT + "/check_rust_notebook_contract.py", RS_REL]
    assert cmds["conformite"] == [NT + "/check_rust_conformance.py", "--entry", "testpage.yaml"]
    assert cmds["navlinks_rust"] == [NT + "/check_notebook_navlinks.py", "--include-untracked", RS_REL]
    assert cmds["navlinks_python"] == [NT + "/check_notebook_navlinks.py", "--include-untracked", PY_REL]


def test_final_control_commands():
    cmds = dict(analyse.final_control_commands(NT, SPEC))
    assert list(cmds) == ["parity", "squash", "conformite2"]
    assert cmds["parity"] == [NT + "/check_twin_parity.py", "--pair", "TestPage C#"]
    assert cmds["squash"] == [NT + "/check_twin_attestation_squash.py", "--base", "origin/main", "--head", "HEAD"]
    assert cmds["conformite2"] == [NT + "/check_rust_conformance.py", "--entry", "testpage.yaml"]
    fix = dict(analyse.final_control_commands(NT, SPEC, label_prefix="fix_"))
    assert list(fix) == ["fix_parity", "fix_squash", "fix_conformite2"]
    assert fix["fix_squash"] == cmds["squash"]


def test_fix_organ_commands():
    cmds = dict(analyse.fix_organ_commands(NT, SPEC, "C:/scratch/py_base.ipynb"))
    assert list(cmds) == ["fix_enrich_rust", "fix_enrich_python", "fix_contrat", "fix_conformite",
                          "fix_navlinks_rust", "fix_navlinks_python"]
    assert cmds["fix_enrich_rust"] == [NT + "/enrich_quality_ci.py", "--base", "NONE", "--head", RS_REL]
    assert cmds["fix_enrich_python"] == [NT + "/enrich_quality_ci.py", "--base", "C:/scratch/py_base.ipynb",
                                         "--head", PY_REL]
    assert cmds["fix_navlinks_python"] == [NT + "/check_notebook_navlinks.py", PY_REL]


def test_check_report_lines():
    lignes = analyse.check_report_lines(opts(), "W", "feature/999-k1-rust", 2, [], ["0001-x.yaml"], "execute", "u1")
    assert lignes == [
        "  worktree : W ; branche 'feature/999-k1-rust' ('feature/999-k1-rust' attendue)",
        "  commits depuis origin/main : 2 ; fichiers sales : 0",
        "  carnet Rust : execute ; attestations du jour : ['0001-x.yaml']",
        "  deliver.json : PR u1",
    ]
    lignes = analyse.check_report_lines(opts(), "W", "main", 0, [" M a"], [], "absent", None)
    assert lignes[:3] == [
        "  worktree : W ; branche 'main' ('feature/999-k1-rust' attendue)",
        "  commits depuis origin/main : 0 ; fichiers sales : 1",
        "  carnet Rust : absent ; attestations du jour : []",
    ]
    assert lignes[3:] == ["  deliver.json : aucun",
                          "  ATTENTION : le worktree n'est pas sur la branche de la page"]


# ------------------------------------------------------------------ marqueur [DELIVERED]

def test_spec_line():
    assert analyse.spec_line(None, {}) == (
        "Page de spec : aucune issue dédiée ; le contenu de la page (amorce, écarts de forme) est "
        "repris dans le corps de la PR.")
    assert analyse.spec_line(3, {}) == "Page de spec : #3."
    assert analyse.spec_line(3, {3: "404"}) == (
        "Page de spec : l'issue #3 ne se lit plus (404) ; cause non établie ; "
        "le contenu de la page est repris dans le corps de la PR.")
    assert analyse.spec_line(3, {4: "404"}) == "Page de spec : #3."  # illisible : seulement la sienne


def test_marker_ref():
    assert analyse.marker_ref("999", "k1") == "origin/feature/999-k1-rust"


def test_delivered_item_et_delivered_summary():
    files = [RS_REL, PY_REL, f"{SERIES}/README.md", PAIR_REL, CONF_REL, ATT]
    txt = "entries:\n  - id: m1\n    tolerance: 0.01\n  - id: m2\n    tolerance: 0\n  - id: m3\n    tolerance: 1e-09\n"
    item = analyse.delivered_item("k1", 421, 3, files, RS_REL, SPEC, executed_nb(3.24), 3.24, CONF_REL, txt, {},
                                  LANE, "S:/scratch")
    assert item["body"] == (
        f"[DELIVERED] lane {LANE} -- PR #421 -- paths: {', '.join(files)}\n\n"
        f"Page de la station livree : `{STEM}-Rust.ipynb`, PR #421.\n\n"
        f"- {SPEC['one_line']}\n"
        "- Exécution réelle sur le noyau `rust` (evcxr) : 1/1 cellules de code, 0 erreur, 3.2 s.\n"
        "- Conformité : 3 mesures Python contre Rust, dont 2 à tolérance déclarée (`testpage.yaml`) ; "
        f"attestation de parité `{ATT.rsplit('/', 1)[-1]}`.\n"
        "- Écarts de forme déclarés : 1 (registre de paire, `known_differences`).\n"
        "- Page de spec : #3.\n"
        f"- Markdown : {SPEC['markdown_note']}\n"
        "- Reste : revue et fusion (ai-01).\n"
    )
    assert {k: item[k] for k in item if k != "body"} == {
        "cle": "k1", "pr": 421, "files": files, "cells": 1, "errors": 0, "duration": 3.24, "measures": 3,
        "tolerances": 2, "differences": 1, "atts": [ATT], "scratch": "S:/scratch",
    }
    summary = analyse.delivered_summary(item)
    assert summary == ("k1 PR 421 : 6 fichiers, 1 cellules, 0 erreur, 3.2 s, 3 mesures (2 tol.), 1 ecarts, "
                       f"attestations ['{ATT.rsplit('/', 1)[-1]}']")
    # layout C# : la nature des mesures change ; spec perdue : libelles vides
    csharp = analyse.delivered_item("k1", 421, None, [RS_REL], RS_REL, dict(SPEC, layout="csharp"),
                                    executed_nb(1), 1, CONF_REL, "", {7: "404"}, LANE, "S")
    assert "3 mesures" not in csharp["body"]
    assert "- Conformité : 0 mesures de sortie, jumeau C# et carnet Python contre Rust, dont 0 à tolérance déclarée" \
        in csharp["body"]
    assert "attestation de parité ``." in csharp["body"] and csharp["atts"] == []
    perdu = analyse.delivered_item("k1", 1, None, [RS_REL], RS_REL, {}, executed_nb(1), 1, CONF_REL, "", {}, LANE, "S")
    # spec perdue : libelles vides, aucune difference declaree
    assert "- \n- Exécution réelle" in perdu["body"] and perdu["differences"] == 0
    assert "- Markdown : \n" in perdu["body"]
    assert "- Page de spec : aucune issue dédiée" in perdu["body"]


def test_marker_payload():
    charge = analyse.marker_payload("corps é\n")
    assert json.loads(charge) == {"body": "corps é\n"}
    assert "é" in charge  # ensure_ascii=False : le corps reste lisible dans la charge utile


def test_comment_id():
    assert analyse.comment_id('{"id": 77}') == 77  # identifiant tel que l'API le rend


def test_guard_marker_comment():
    sent = "[DELIVERED] lane x -- PR #1 -- paths: a\n\nCorps du marqueur."
    ok = {"ok_len": True, "ok_struct": True, "got_len": len(sent), "want_len": len(sent)}
    assert analyse.guard_marker_comment(sent, sent) == ok
    assert analyse.guard_marker_comment(sent, sent.replace("\n", "\r\n") + "\n") == ok  # relecture de l'API
    assert analyse.guard_marker_comment(sent, sent + "\n\n")["ok_len"]  # le saut final envoye ne compte pas
    v = analyse.guard_marker_comment(sent, sent[:-6])  # relecture tronquee
    assert v == {"ok_len": False, "ok_struct": True, "got_len": len(sent) - 6, "want_len": len(sent)}
    assert not analyse.guard_marker_comment(sent, '{"body": "x"}')["ok_struct"]
    assert not analyse.guard_marker_comment(sent, "[DELIVERED] lane x @D:/tmp/payload.json")["ok_struct"]
    assert not analyse.guard_marker_comment(sent, "[LIVRE] lane x")["ok_struct"]
    assert analyse.guard_marker_comment(sent, None) == {"ok_len": False, "ok_struct": False, "got_len": 0,
                                                        "want_len": len(sent)}


# --- purete : controle sur l'arbre syntaxique ------------------------------

MODULES_INTERDITS = {
    "os", "sys", "pathlib", "subprocess", "importlib", "shutil", "tempfile", "time", "datetime",
    "random", "logging", "socket", "urllib", "requests", "io", "builtins", "signal", "threading",
    "multiprocessing", "traceback", "argparse", "shlex",
}
MODULES_PERMIS = {"re", "json", "dataclasses", "typing", "rust_twin_page_analyse"}  # couche pure de la page
APPELS_INTERDITS = {
    "open", "print", "input", "eval", "exec", "compile", "__import__", "exit", "quit", "breakpoint",
}
ATTRIBUTS_INTERDITS = (
    "environ", "getenv", "system", "popen", "remove", "unlink", "write_text", "write_bytes",
    "read_text", "read_bytes", "argv", "stdout", "stderr", "exit", "listdir", "iterdir", "exists",
)


def _arbre_module():
    return ast.parse(SOURCE_MODULE.read_text(encoding="utf-8"))


def test_aucun_import_interdit_dans_le_module():
    for node in ast.walk(_arbre_module()):
        if isinstance(node, ast.Import):
            for alias in node.names:
                racine = alias.name.split(".")[0]
                assert racine in MODULES_PERMIS, alias.name
                assert racine not in MODULES_INTERDITS, alias.name
        if isinstance(node, ast.ImportFrom):
            racine = (node.module or "").split(".")[0]
            assert node.level == 0, "import relatif interdit"
            assert racine in MODULES_PERMIS | {"__future__"}, node.module


def test_aucun_appel_interdit_dans_le_module():
    for node in ast.walk(_arbre_module()):
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            assert node.func.id not in APPELS_INTERDITS, node.func.id


def test_le_module_n_ouvre_rien_et_n_a_pas_de_point_d_entree():
    arbre = _arbre_module()
    for node in ast.walk(arbre):
        assert not isinstance(node, ast.With), "bloc with (E/S) interdit"
        assert not isinstance(node, ast.AsyncWith), "bloc async with interdit"
        if isinstance(node, ast.Attribute):
            assert node.attr not in ATTRIBUTS_INTERDITS, node.attr
    for node in arbre.body:
        if isinstance(node, ast.If):
            assert not isinstance(node.test, ast.Compare), "garde __main__ interdite"


def test_le_module_ne_reference_aucune_horloge_ni_systeme():
    noms = {node.id for node in ast.walk(_arbre_module()) if isinstance(node, ast.Name)}
    for interdit in ("time", "datetime", "monotonic", "perf_counter", "now", "sys", "os", "Path", "date"):
        assert interdit not in noms


def test_l_environnement_n_entre_dans_le_module_que_par_parametre():
    arbre = _arbre_module()
    for nom in ("resolve_lane", "resolve_issue"):
        fn = next(n for n in arbre.body if isinstance(n, ast.FunctionDef) and n.name == nom)
        assert "environ" in {a.arg for a in fn.args.args}, nom
    for node in ast.walk(arbre):
        if isinstance(node, ast.Attribute):
            assert node.attr not in ("environ", "getenv"), "environnement global lu dans la couche pure"


# --- l'organe ne redefinit pas ce qui est deplace --------------------------

def _noms_toplevel(source: str) -> tuple[set[str], set[str], set[str]]:
    """(fonctions, classes, constantes assignees) de niveau module."""
    arbre = ast.parse(source)
    fonctions = {node.name for node in arbre.body if isinstance(node, ast.FunctionDef)}
    classes = {node.name for node in arbre.body if isinstance(node, ast.ClassDef)}
    constantes: set[str] = set()
    for node in arbre.body:
        if isinstance(node, ast.Assign):
            constantes.update(t.id for t in node.targets if isinstance(t, ast.Name))
    return fonctions, classes, constantes


def test_l_organe_ne_redefinit_rien_de_ce_qui_est_deplace():
    fonctions, classes, constantes = _noms_toplevel(SOURCE_ORGANE.read_text(encoding="utf-8"))
    deplaces = set(FONCTIONS_DEPLACEES + CLASSES_DEPLACEES)
    assert not deplaces & fonctions
    assert not deplaces & classes
    assert not deplaces & constantes


def test_l_organe_garde_ses_fonctions_impures():
    fonctions, classes, _ = _noms_toplevel(SOURCE_ORGANE.read_text(encoding="utf-8"))
    assert set(FONCTIONS_IMPIRES) <= fonctions, sorted(set(FONCTIONS_IMPIRES) - fonctions)
    assert {"CommandRunner", "LocalRunner", "OptsFactory"} <= classes


def test_le_module_pur_definit_exactement_les_fonctions_deplacees():
    fonctions, classes, _ = _noms_toplevel(SOURCE_MODULE.read_text(encoding="utf-8"))
    assert fonctions == set(FONCTIONS_DEPLACEES), sorted(fonctions ^ set(FONCTIONS_DEPLACEES))
    assert classes == set(CLASSES_DEPLACEES), sorted(classes ^ set(CLASSES_DEPLACEES))


def test_l_organe_importe_le_module_pur_et_expose_les_memes_objets():
    arbre = ast.parse(SOURCE_ORGANE.read_text(encoding="utf-8"))
    noms_importes: set[str] = set()
    for node in arbre.body:
        if isinstance(node, ast.ImportFrom) and node.module == "rust_twin_delivery_analyse":
            noms_importes.update(alias.name for alias in node.names)
    assert set(FONCTIONS_DEPLACEES + CLASSES_DEPLACEES) <= noms_importes
    for nom in FONCTIONS_DEPLACEES + CLASSES_DEPLACEES:
        assert hasattr(organe, nom), nom
        assert getattr(organe, nom) is getattr(analyse, nom), nom


def test_l_organe_garde_ses_noms_publics_de_session():
    for nom in ("LOG", "TODAY", "NT", "TOOLS_DIR", "REPO_ROOT", "Stop", "DeliveryOpts", "OptsFactory",
                "CommandRunner", "LocalRunner"):
        assert hasattr(organe, nom), nom
