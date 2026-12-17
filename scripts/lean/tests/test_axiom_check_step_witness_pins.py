"""Le step qui sonde les commandes temoins d'un lac (#29362).

`axiom_check_step.py` ne fait que deux choses de la pin : la lire dans
`AXIOM_DECLARATIONS` et la passer au moteur pour CHAQUE module cible ; le
moteur ne sonde que les pins que la source du module nomme
(`test_axiom_witness_declarations.py` couvre ce filtrage-la). Ce fichier fixe
donc le contrat du step :

  - avec des pins, chaque module recoit la liste complete et le log dit les
    deux parts (enumeration + commandes temoins), jamais un total ambigu ;
  - une pin qu'AUCUN module cible ne porte fait echouer la jambe -- une
    configuration morte ne se lit pas comme une pin active ;
  - un nom porte que `lean` ne resout pas fait echouer la jambe, et le log ne
    compte pas cet echec comme une mesure (ni « 0 probed », ni « non
    applicable ») ;
  - sans pin (ou un env blanc), le kwarg n'est JAMAIS passe : le contrat
    historique et la signature minimale des bancs existants restent intacts.

Le harnais est celui de `test_axiom_check_step_lake_vacuity.py` : le vrai
step tourne en sous-processus sur un GITHUB_WORKSPACE fabrique, avec un
`lean_server` stub -- aucun Lean dans la boucle. Le stub journalise ce que le
step lui a REELLEMENT passe.
"""

from __future__ import annotations

import os
import shutil
import subprocess
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[3]
STEP = REPO_ROOT / "scripts" / "lean" / "axiom_check_step.py"

_LEAN_SERVER_STUB = '''
import os


class LeanVerifier:
    """Verificateur factice : journalise l'appel, rend la forme du vrai."""

    def __init__(self):
        self.project_dir = None

    def check_axioms(self, module, whitelist=None, fail_on_sorry=False,
                     witness_declarations=None):
        n = int(os.environ.get("STUB_DECLS", "0"))
        reason = os.environ.get("STUB_EMPTY_REASON", "") or None
        carried = [d.strip() for d in
                   os.environ.get("STUB_WITNESS_CARRIED", "").split(",")
                   if d.strip()]
        log = os.environ.get("STUB_LOG", "")
        if log:
            with open(log, "a", encoding="utf-8") as fh:
                fh.write("%s\\t%s\\t%s\\n" % (
                    module, ",".join(witness_declarations or []),
                    ",".join(carried)))
        fail = os.environ.get("STUB_FAIL_MODULE", "")
        if fail and module == fail:
            # Forme du vrai moteur quand `lean --stdin` rend rc != 0
            # (lean_server.check_axioms, branche build_failed_returncode_*) :
            # rien n'est mesure, les noms portes restent dits.
            return {
                "declarations": [],
                "axioms": [],
                "forbidden": [],
                "has_sorry": False,
                "success": False,
                "error": "build_failed_returncode_1",
                "empty_reason": None,
                "raw_output": os.environ.get(
                    "STUB_FAIL_RAW", "error: unknown constant"),
                "witness_declarations": carried,
            }
        unmeasured = [d.strip() for d in
                      os.environ.get("STUB_WITNESS_UNMEASURED", "").split(",")
                      if d.strip()]
        if unmeasured:
            # Forme du vrai moteur quand une pin portee n'a laisse AUCUNE
            # ligne de verdict (garde R1, #29546) : la sonde a reussi (rc 0),
            # les axiomes sont mesures, la COUVERTURE est incomplete.
            measured = [d for d in carried if d not in unmeasured]
            return {
                "declarations": carried,
                "axioms": [],
                "forbidden": [],
                "has_sorry": False,
                "success": False,
                "error": (
                    "witness_pin_unmeasured: %d/%d pinned witness command(s) "
                    "carried by the file have no verdict in its output -- Lean "
                    "never executed them (unmeasured: %s)"
                    % (len(unmeasured), len(carried), ", ".join(unmeasured))
                ),
                "empty_reason": None,
                "raw_output": "",
                "witness_declarations": carried,
                "witness_measured": measured,
                "witness_unmeasured": unmeasured,
            }
        decls = [f"{module}.stubDecl{i}" for i in range(n)] + carried
        return {
            "declarations": decls,
            "axioms": [],
            "forbidden": [],
            "has_sorry": False,
            "success": True,
            "error": None,
            "empty_reason": None if decls else reason,
            "raw_output": "",
            "witness_declarations": carried,
            "witness_measured": carried,
        }
'''


def _build_workspace(root: Path) -> Path:
    agent_tests = root / "MyIA.AI.Notebooks" / "SymbolicAI" / "Lean" / "agent_tests"
    agent_tests.mkdir(parents=True)
    (agent_tests / "lean_server.py").write_text(
        _LEAN_SERVER_STUB, encoding="utf-8")
    lean_dir = root / "scripts" / "lean"
    lean_dir.mkdir(parents=True)
    for name in ("check_target_coverage.py", "allow_list.py"):
        shutil.copy2(REPO_ROOT / "scripts" / "lean" / name, lean_dir / name)
    lake = root / "MyIA.AI.Notebooks" / "fake_lake"
    lake.mkdir(parents=True)
    (lake / "Alpha.lean").write_text("-- stub\n", encoding="utf-8")
    (lake / "Alpha_en.lean").write_text("-- stub\n", encoding="utf-8")
    return root


def _run(root: Path, modules: str, pins: str = "", decls: int = 0,
         carried: str = "", empty_reason: str = "",
         fail_module: str = "", unmeasured: str = "") -> subprocess.CompletedProcess:
    log = root / "stub_calls.log"
    if log.exists():
        log.unlink()
    env = dict(os.environ)
    env.update({
        "GITHUB_WORKSPACE": str(root),
        "PROJECT_PATH": "MyIA.AI.Notebooks/fake_lake",
        "MODULES": modules,
        "DISPLAY_NAME": "fake_lake",
        "ALLOW": "",
        "FAIL_ON_SORRY": "true",
        "INCLUDE_I18N_SIBLINGS": "true",
        "AXIOM_DECLARATIONS": pins,
        "STUB_DECLS": str(decls),
        "STUB_WITNESS_CARRIED": carried,
        "STUB_EMPTY_REASON": empty_reason,
        "STUB_FAIL_MODULE": fail_module,
        "STUB_WITNESS_UNMEASURED": unmeasured,
        "STUB_LOG": str(log),
    })
    return subprocess.run(
        [sys.executable, str(STEP)],
        env=env, cwd=str(root), capture_output=True, text=True,
        encoding="utf-8", errors="replace",
    )


def _lines(out: str, prefix: str) -> list[str]:
    return [ln for ln in out.splitlines() if ln.startswith(prefix)]


def _calls(root: Path) -> list[list[str]]:
    log = root / "stub_calls.log"
    if not log.exists():
        return []
    return [ln.rstrip("\n").split("\t") for ln in
            log.read_text(encoding="utf-8").splitlines()]


PINS = "Pin.alpha,Pin.beta"


def test_les_commandes_temoins_sont_sondees_et_comptees(tmp_path: Path) -> None:
    """Un lac temoin (0 declaration, 2 commandes) : chaque module recoit les
    deux pins, le log dit les deux parts, et la NOTE de vacuite disparait --
    la porte a reellement execute quelque chose."""
    root = _build_workspace(tmp_path / "ws")
    proc = _run(root, "Alpha,Alpha_en", pins=PINS, carried=PINS)

    assert proc.returncode == 0, (
        f"rc={proc.returncode}\nstdout:\n{proc.stdout}\nstderr:\n{proc.stderr}")
    assert _lines(proc.stdout, "Pinned declarations (axiom-declarations): 2 ->")
    probed = _lines(
        proc.stdout,
        "  declarations: 2 probed (0 enumerated + 2 witness command(s) pinned)")
    assert len(probed) == 2, proc.stdout
    executed = _lines(
        proc.stdout,
        "  pinned witness commands (executed): Pin.alpha, Pin.beta")
    assert len(executed) == 2, proc.stdout
    assert not _lines(proc.stdout, "NOTE: lake-level vacuity by design"), proc.stdout
    assert "OK: no forbidden axioms" in proc.stdout

    calls = _calls(root)
    assert [c[0] for c in calls] == ["Alpha", "Alpha_en"], calls
    for module, received, _ in calls:
        assert received == PINS, (
            f"{module} n'a pas recu la liste complete des pins : {received}")


def test_une_pin_que_rien_ne_porte_fait_echouer_la_jambe(
        tmp_path: Path) -> None:
    """Configuration morte : le manifeste affirme garder une commande temoin
    qu'aucune source ne nomme. Rouge -- la NOTE de vacuite reste imprimee,
    mais elle ne doit plus se lire comme benigne a cote d'un FAIL."""
    root = _build_workspace(tmp_path / "ws")
    proc = _run(root, "Alpha,Alpha_en", pins=PINS, carried="",
                empty_reason="declaration_free_module")

    assert proc.returncode == 1, proc.stdout
    fail = _lines(
        proc.stdout,
        "FAIL: 2 pinned declaration(s) carried by NO target module")
    assert len(fail) == 1, proc.stdout
    assert "Pin.alpha" in fail[0] and "Pin.beta" in fail[0], fail[0]
    assert _lines(proc.stdout, "NOTE: lake-level vacuity by design"), (
        "la vacuite du lac doit rester dite : la pin inerte ne la masque pas")


def test_un_nom_epingle_qui_ne_resout_pas_fait_echouer_la_jambe(
    tmp_path: Path) -> None:
    """Un nom porte que `lean` ne resout pas (`unknown constant`) : la jambe
    est rouge, et le log ne compte pas l'echec comme une mesure -- ni « 0
    probed », ni « non applicable », ni un « source gap » qu'il n'est pas.
    Le jumeau qui resout, lui, reste lu comme une mesure."""
    root = _build_workspace(tmp_path / "ws")
    proc = _run(root, "Alpha,Alpha_en", pins=PINS, carried=PINS,
                fail_module="Alpha")

    assert proc.returncode == 1, proc.stdout
    assert _lines(
        proc.stdout,
        "  declarations: (non mesuré -- la sonde a échoué, "
        "2 pinned declaration(s) carried)"), proc.stdout
    assert _lines(proc.stdout,
                  "  decls: (non mesuré -- échec de build/lookup"), proc.stdout
    assert _lines(proc.stdout, "  error: build_failed_returncode_1"), proc.stdout
    assert any("unknown constant" in ln for ln in proc.stdout.splitlines()), (
        proc.stdout)
    assert not _lines(proc.stdout, "  declarations: 0 probed"), proc.stdout
    assert "non applicable" not in proc.stdout, proc.stdout
    assert not _lines(
        proc.stdout, "  FAIL: no declarations enumerated -- source gap"), (
        proc.stdout)
    assert len(_lines(proc.stdout, "  FAIL")) == 1, proc.stdout
    # Le jumeau qui resout reste une mesure : ses deux pins sont executees.
    assert len(_lines(
        proc.stdout,
        "  declarations: 2 probed (0 enumerated + 2 witness command(s) pinned)"
    )) == 1, proc.stdout
    assert not _lines(proc.stdout, "NOTE: lake-level vacuity by design"), (
        proc.stdout)


def test_une_pin_portee_mais_non_mesuree_fait_echouer_la_jambe(
        tmp_path: Path) -> None:
    """Garde R1 (#29546, reserve P3 de la revue NanoClaw) : une pin que la
    source porte mais que Lean n'a pas executee (un `#exit` au-dessus) est un
    TROU DE MESURE, pas une mesure. La jambe est rouge, le log distingue les
    portees des mesurees, et il ne dit PAS « rien mesure » : les axiomes ont
    ete lus, c'est la couverture qui est incomplete."""
    root = _build_workspace(tmp_path / "ws")
    proc = _run(root, "Alpha", pins=PINS, carried=PINS,
                unmeasured="Pin.alpha")

    assert proc.returncode == 1, proc.stdout
    assert _lines(
        proc.stdout,
        "  pinned witness commands (carried by the source, NOT measured): "
        "Pin.alpha"), proc.stdout
    assert _lines(
        proc.stdout,
        "  pinned witness commands (measured): Pin.beta"), proc.stdout
    assert _lines(
        proc.stdout,
        "  declarations: (mesure incomplète -- 1/2 pinned witness command(s) "
        "carried by the source without a verdict in the probe output)"
    ), proc.stdout
    assert _lines(proc.stdout, "  error: witness_pin_unmeasured"), proc.stdout
    # Les axiomes ont ete MESURES : le log ne doit pas les dire non mesures.
    assert not _lines(proc.stdout, "  axioms: (non mesuré"), proc.stdout
    assert len(_lines(proc.stdout, "  FAIL")) == 1, proc.stdout


def test_un_module_qui_enumere_garde_son_audit_et_gagne_sa_pin(
        tmp_path: Path) -> None:
    """Le cas mixte (mesure sur `sensitivity`/`kls`/`busybeaver`) : deux
    declarations enumerees + une commande temoin = trois noms sondes, aucune
    declaration perdue."""
    root = _build_workspace(tmp_path / "ws")
    proc = _run(root, "Alpha", pins="Pin.alpha", decls=2, carried="Pin.alpha")

    assert proc.returncode == 0, proc.stdout
    assert _lines(
        proc.stdout,
        "  declarations: 3 probed (2 enumerated + 1 witness command(s) pinned)")
    assert not _lines(proc.stdout, "NOTE: lake-level vacuity"), proc.stdout
    assert not _lines(proc.stdout, "FAIL"), proc.stdout


def test_sans_pin_aucun_kwarg_n_est_passe(tmp_path: Path) -> None:
    """Contrat historique : sans pin le moteur est appele exactement comme
    avant (aucun `witness_declarations`), et le log ne parle pas de pins."""
    root = _build_workspace(tmp_path / "ws")
    proc = _run(root, "Alpha,Alpha_en", decls=3)

    assert proc.returncode == 0, proc.stdout
    assert _lines(proc.stdout, "  declarations: 3 enumerated"), proc.stdout
    assert not _lines(proc.stdout, "Pinned declarations"), proc.stdout
    calls = _calls(root)
    assert len(calls) == 2, calls
    assert all(c[1] == "" for c in calls), (
        f"le kwarg a fuite sans pin : {calls}")


def test_un_env_blanc_equivaut_a_aucune_pin(tmp_path: Path) -> None:
    """`AXIOM_DECLARATIONS=' , '` (une entree de manifeste vide) ne doit pas
    fabriquer une pin nommee '' -- ni un kwarg."""
    root = _build_workspace(tmp_path / "ws")
    proc = _run(root, "Alpha", pins=" , ", decls=3)

    assert proc.returncode == 0, proc.stdout
    assert not _lines(proc.stdout, "Pinned declarations"), proc.stdout
    assert _lines(proc.stdout, "  declarations: 3 enumerated"), proc.stdout
    assert all(c[1] == "" for c in _calls(root)), _calls(root)
