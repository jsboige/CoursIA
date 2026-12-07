#!/usr/bin/env python3
"""Casse contre derive : les temoins du job bloquant (#30869).

Un `--check` non nul ne dit pas si la page a derive ou si le generateur
s'est casse : les deux rendent rc=1. Les temoins de ce fichier sont
falsifiables dans les deux sens : une derive simple doit rester `divergente`
(sinon le job bloquant rougirait toute page perimee), et un generateur qui
leve doit etre `casse` (sinon la PR mergerait verte avec un outil casse).

Ils vivent hors de `test_check_lean_derived_pages.py` pour une raison
mesuree : le cliquet de taille des scripts neufs
(`scripts/tests/test_script_size_ratchet.py`, plafond de 800 lignes). Les
communs du garde -- chargement du module, faux depot, resultats et lanceurs
synthetiques -- sont importes de ce fichier, jamais recopies.

Usage :
    python scripts/lean/tests/test_lean_derived_pages_casse.py
    python -m pytest scripts/lean/tests/test_lean_derived_pages_casse.py -q
"""

from __future__ import annotations

import contextlib
import io
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from test_check_lean_derived_pages import (  # noqa: E402
    GEN,
    GENERATEUR,
    LAKE,
    PAGE,
    _fake_repo,
    _resultat,
    _run_advisory,
    _run_main,
    mod,
)


# --- casse contre derive (#30869) -------------------------------------------
#
# Un `--check` non nul ne dit pas si la page a derive ou si le generateur
# s'est casse : les deux rendent rc=1. Les deux temoins ci-dessous sont
# falsifiables dans les deux sens : une derive simple doit rester `divergente`
# (sinon le job bloquant rougirait toute page perimee), et un generateur qui
# leve doit etre `casse` (sinon la PR mergerait verte avec un outil casse).

DERIVE = """import json, sys
if "--help" in sys.argv:
    print("--json  --check"); sys.exit(0)
if "--json" in sys.argv:
    print(json.dumps({"mesure": 1})); sys.exit(0)
print("PERIMEE : la page diverge"); sys.exit(1)
"""

CASSE = """import sys
if "--help" in sys.argv:
    print("--json  --check"); sys.exit(0)
raise RuntimeError("boum du generateur")
"""

CASSE_SANS_JSON = """import sys
if "--help" in sys.argv:
    print("--check"); sys.exit(0)
raise RuntimeError("boum sans mode machine")
"""


def _fake_repo_avec_script(tmp_path: Path, source: str) -> Path:
    """Depot temporaire dont le generateur suit un contrat scripte."""
    repo = tmp_path / "repo"
    repo.mkdir()
    gen = repo / GEN
    gen.parent.mkdir(parents=True, exist_ok=True)
    gen.write_text(source, encoding="utf-8")
    page = repo / PAGE
    page.parent.mkdir(parents=True, exist_ok=True)
    page.write_text("page de test\n", encoding="utf-8")
    return repo


def test_une_derive_reste_divergente_et_n_est_pas_une_casse(tmp_path):
    repo = _fake_repo_avec_script(tmp_path, DERIVE)
    got = mod._run_check(GEN, timeout=30, repo_root=repo)
    assert got["status"] == "divergente"
    assert got["casse"] is False
    assert got["drifted"] is True


def test_la_sonde_json_lit_la_mesure_meme_quand_la_page_derive(tmp_path):
    """La sonde ne juge pas la page : elle publie le modele. Un JSON lisible
    veut dire « la mesure est faite », donc la derive n'est pas une casse."""
    repo = _fake_repo_avec_script(tmp_path, DERIVE)
    mesure, detail = mod.sonde_mesure(
        GEN, repo / GEN, repo, timeout=30)
    assert mesure is True
    assert detail == ""


def test_un_generateur_qui_leve_est_une_casse_pas_une_derive(tmp_path):
    repo = _fake_repo_avec_script(tmp_path, CASSE)
    got = mod._run_check(GEN, timeout=30, repo_root=repo)
    assert got["status"] == "casse", (
        "un traceback classe `divergente` blanchirait la casse (#30869)")
    assert got["casse"] is True
    assert "boum" in got["detail"]


def test_un_generateur_sans_mode_json_est_casse_au_traceback(tmp_path):
    """Repli : un generateur qui n'annonce pas `--json` ne peut pas etre sonde
    par le mode machine -- un traceback reste un temoin suffisant."""
    repo = _fake_repo_avec_script(tmp_path, CASSE_SANS_JSON)
    got = mod._run_check(GEN, timeout=30, repo_root=repo)
    assert got["status"] == "casse"
    assert got["casse"] is True


def test_un_generateur_absent_compte_comme_une_casse(tmp_path):
    """Le generateur attendu a disparu : l'organe ne peut plus mesurer du tout.
    Ce n'est pas une derive de page."""
    repo = _fake_repo(tmp_path, rc=0, with_generator=False)
    got = mod._run_check(GEN, timeout=30, repo_root=repo)
    assert got["casse"] is True


def test_une_page_absente_n_est_pas_une_casse_de_generateur(tmp_path):
    repo = _fake_repo(tmp_path, rc=0, with_page=False)
    got = mod._run_check(GEN, timeout=30, repo_root=repo)
    assert got["casse"] is False


def _run_generateur_casse(argv, fichiers, results):
    """Lance `main()` dans le mode bloquant sur des fichiers synthetiques."""
    appeles = []
    saved_check, saved_fichiers = mod.check_all, mod.fichiers_propres

    def _check(timeout=900, repo_root=None):
        appeles.append(timeout)
        return results

    mod.check_all = _check
    mod.fichiers_propres = lambda repo, base: fichiers
    out, err = io.StringIO(), io.StringIO()
    try:
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            rc = mod.main(list(argv))
    finally:
        mod.check_all, mod.fichiers_propres = saved_check, saved_fichiers
    return rc, out.getvalue(), err.getvalue(), bool(appeles)


def test_une_casse_est_nommee_par_le_detecteur_sans_le_faire_rougir():
    """Le job advisory nomme la casse (elle a son job bloquant a cote), mais
    son contrat de sortie 0 ne bouge pas : il ne peut pas rougir."""
    casse = _resultat("casse")
    casse["casse"] = True
    rc, out, err, _ = _run_advisory(
        ["--advisory", "--base", "origin/main"], [GENERATEUR], [casse])
    assert rc == 0
    assert "casse" in out.lower()
    assert err == ""


def test_le_mode_bloquant_rougit_sur_la_casse():
    casse = _resultat("casse")
    casse["casse"] = True
    rc, out, err, _ = _run_generateur_casse(
        ["--generateur-casse", "--base", "origin/main"], [GENERATEUR], [casse])
    assert rc == 1, "une casse doit rougir le job bloquant"
    assert "::error" in out
    assert err == ""


def test_le_mode_bloquant_laisse_vert_une_derive_simple():
    """Le temoin symetrique : la derive reste advisory, elle ne doit jamais
    rougir ce job -- sinon les PR d'arbre Lean seraient bloquees de nouveau."""
    derive = _resultat("divergente")
    rc, out, err, _ = _run_generateur_casse(
        ["--generateur-casse", "--base", "origin/main"], [GENERATEUR], [derive])
    assert rc == 0
    assert "::error" not in out


def test_le_mode_bloquant_ne_paie_pas_la_mesure_sur_une_pr_d_entrees():
    """Une PR qui ne touche aucun generateur ne paie pas les 397 s."""
    rc, out, err, interroges = _run_generateur_casse(
        ["--generateur-casse", "--base", "origin/main"], [LAKE], [])
    assert rc == 0
    assert interroges is False, "aucune mesure ne doit etre lancee"


def test_le_mode_bloquant_mesure_quand_la_base_est_illisible():
    """Une panne de lecture ne doit pas blanchir une casse : on mesure."""
    casse = _resultat("casse")
    casse["casse"] = True
    rc, out, err, interroges = _run_generateur_casse(
        ["--generateur-casse", "--base", "origin/inexistante"], None, [casse])
    assert rc == 1
    assert interroges is True


def test_le_mode_bloquant_figure_dans_l_aide_que_le_workflow_sonde():
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        try:
            mod.main(["--help"])
        except SystemExit as exc:
            assert exc.code == 0
    assert "--generateur-casse" in out.getvalue()


def test_le_mode_json_expose_la_casse_au_niveau_racine():
    casse = _resultat("casse")
    casse["casse"] = True
    rc, out, err = _run_main(["--json"], [casse])
    assert rc == 1
    data = json.loads(out)
    assert data["casse"] is True
    assert data["casses"] == [GEN]
    assert data["bloquant"] is True
    assert "GENERATEUR CASSE" in err


def main() -> int:
    import inspect
    import tempfile

    failures = []
    tests = [v for k, v in sorted(globals().items()) if k.startswith("test_")]
    for test in tests:
        # Les tests qui demandent un `tmp_path` (fixture pytest) en recoivent un
        # equivalent dans le runner direct ; ceux qui n'en veulent pas sont
        # appeles tels quels.
        kwargs = {}
        if "tmp_path" in inspect.signature(test).parameters:
            kwargs["tmp_path"] = Path(tempfile.mkdtemp())
        try:
            test(**kwargs)
        except AssertionError as exc:
            failures.append((test.__name__, str(exc)))
            print("ECHEC %s : %s" % (test.__name__, exc))
        else:
            print("OK    %s" % test.__name__)
    print("")
    print("%d/%d tests passent." % (len(tests) - len(failures), len(tests)))
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
