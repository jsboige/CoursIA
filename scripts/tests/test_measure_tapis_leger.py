"""Tests de l'organe de mesure du tirage de la voie leger (#22983).

L'organe doit repondre a quatre questions, chacune verifiee ici SANS reseau :

1. comment deux sorties de tirage se comparent (horodatage et durees
   neutralises, le reste compare ligne a ligne) ;
2. comment les appels `gh` journalises sont comptes ;
3. quelles causes de degradation sont relevees sur stderr ;
4. que l'instrumentation posee dans l'enfant **compte un appel `gh` et
   seulement lui**, et ne casse pas l'appel qu'elle enveloppe.

Le point 4 est le temoin central : sans lui, « 0 appel gh » ne prouverait
rien (un instrument qui ne compte pas donne 0 aussi bien quand le tirage
n'appelle pas gh que quand l'instrument est muet).
"""

from __future__ import annotations

import importlib.util
import os
import pathlib
import shutil
import subprocess
import sys

REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
MODULE_PATH = REPO_ROOT / "scripts" / "ci" / "measure_tapis_leger.py"


def _load_module():
    spec = importlib.util.spec_from_file_location("measure_tapis_leger", MODULE_PATH)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules["measure_tapis_leger"] = module
    spec.loader.exec_module(module)
    return module


organ = _load_module()


def test_normalize_neutralise_horodatage_et_durees():
    a = organ.normalize_output("Tapis 2026-12-21T02:21:21Z -- selection 0.0 s")
    b = organ.normalize_output("Tapis 2026-12-21T03:44:05Z -- selection 12.5 s")
    assert a == b
    assert a == ["Tapis <TS> -- selection <DUR>"]


def test_normalize_laisse_passer_une_divergence_de_fond():
    a = organ.normalize_output("file de 2 grain(s)")
    b = organ.normalize_output("file de 16 grain(s)")
    assert a != b


def test_parse_gh_calls_ignore_les_lignes_vides():
    log = "1.0 | gh api repos/jsboige/CoursIA/issues\n\n2.0 | gh pr list\n"
    calls = organ.parse_gh_calls(log)
    assert len(calls) == 2
    assert "gh api" in calls[0]
    assert organ.parse_gh_calls("") == []


def test_degradation_causes_releve_les_deux_formes():
    stderr = (
        "TIRAGE DEGRADE [FRAICHEUR_BORNEE] : budget de commande epuise\n"
        "repli chronologique servi : cause=budget global de lecture epuise\n"
        "autre ligne sans importance\n"
    )
    causes = organ.degradation_causes(stderr)
    assert len(causes) == 2
    assert causes[0].startswith("TIRAGE DEGRADE")
    assert causes[1].startswith("repli chronologique servi")


def test_verdict_est_fail_closed():
    verts = [
        {"label": "passe1", "returncode": 0, "gh_calls": 0},
        {"label": "passe2", "returncode": 0, "gh_calls": 0},
    ]
    assert organ.verdict(verts, True)["tenu"] is True
    # un seul appel gh dans le tirage : le critere est rompu
    avec_appel = [dict(v) for v in verts]
    avec_appel[1]["gh_calls"] = 1
    verdict = organ.verdict(avec_appel, True)
    assert verdict["tenu"] is False
    assert verdict["criteres"]["tirage_sans_appel_gh"] is False
    # sorties divergentes : le critere « meme sortie » est rompu
    assert organ.verdict(verts, False)["tenu"] is False
    # un passage en echec : le critere « passages reussis » est rompu
    en_echec = [dict(v) for v in verts]
    en_echec[0]["returncode"] = 1
    verdict = organ.verdict(en_echec, True)
    assert verdict["tenu"] is False
    assert verdict["passages_en_echec"] == ["passe1"]
    # comparaison impossible (None) : fail-CLOSED, pas fail-OPEN
    assert organ.verdict(verts, None)["tenu"] is False


def _fake_gh(directory: pathlib.Path) -> tuple[pathlib.Path, list[str]]:
    """Cree un executable nomme `gh` qui affiche `42`, et ses arguments.

    Sous Windows, `cmd.exe` est copie (il ne depend que des DLL systeme, donc
    il se lance depuis n'importe quel repertoire) ; ailleurs, un lien vers
    `echo` fait le meme travail.
    """
    if sys.platform.startswith("win"):
        source = pathlib.Path(r"C:\Windows\System32\cmd.exe")
        if not source.exists():
            source = pathlib.Path(shutil.which("cmd") or "cmd.exe")
        cible = directory / "gh.exe"
        shutil.copyfile(source, cible)
        return cible, ["/c", "echo", "42"]
    cible = directory / "gh"
    cible.symlink_to("/bin/echo")
    return cible, ["42"]


def _child_env(tmp_path: pathlib.Path) -> tuple[pathlib.Path, pathlib.Path, dict]:
    child_dir = tmp_path / "child"
    child_dir.mkdir()
    (child_dir / "sitecustomize.py").write_text(organ._SITECUSTOMIZE, encoding="utf-8")
    log = tmp_path / "gh-calls.log"
    env = {
        "MESURE_GH_LOG": str(log),
        "PYTHONPATH": str(child_dir),
        "PATH": "/usr/bin:/bin",
        # Lue par le chargeur avant toute instruction Python : sans elle, un
        # interpreteur construit avec une libpython partagee, sans rpath (cas du
        # tool-cache des runners), rend 127 avant d'atteindre l'instrument.
        "LD_LIBRARY_PATH": os.environ.get("LD_LIBRARY_PATH", ""),
        "SYSTEMROOT": "C:\\Windows",
    }
    return child_dir, log, env


def test_instrumentation_compte_un_appel_gh_et_son_seul(tmp_path):
    """Le temoin central : l'instrument voit UN appel `gh`, et rien d'autre."""
    child_dir, log, env = _child_env(tmp_path)
    fake_gh, args = _fake_gh(tmp_path)

    enfant = (
        "import subprocess, sys\n"
        "subprocess.run([sys.argv[1], *sys.argv[2:]])\n"
        "subprocess.run([sys.executable, '-c', 'pass'])\n"
    )
    proc = subprocess.run(
        [sys.executable, "-c", enfant, str(fake_gh), *args],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        env=env,
        timeout=120,
    )
    assert proc.returncode == 0, proc.stderr
    calls = organ.parse_gh_calls(log.read_text(encoding="utf-8")) if log.exists() else []
    assert len(calls) == 1, calls
    assert "gh" in calls[0].lower()
    # l'appel non-gh n'est pas compte
    assert "pass" not in calls[0]


def test_instrumentation_ne_casse_pas_l_appel_enveloppe(tmp_path):
    """L'appel instrumente doit rendre la valeur de retour intacte."""
    child_dir, log, env = _child_env(tmp_path)
    fake_gh, args = _fake_gh(tmp_path)

    enfant = (
        "import subprocess, sys\n"
        "r = subprocess.run([sys.argv[1], *sys.argv[2:]], "
        "capture_output=True, text=True)\n"
        "print(r.returncode, r.stdout.strip())\n"
    )
    proc = subprocess.run(
        [sys.executable, "-c", enfant, str(fake_gh), *args],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        env=env,
        timeout=120,
    )
    assert proc.returncode == 0, proc.stderr
    assert proc.stdout.strip() == "0 42"
    calls = organ.parse_gh_calls(log.read_text(encoding="utf-8")) if log.exists() else []
    assert len(calls) == 1


def test_main_rend_un_json_complet(tmp_path, monkeypatch):
    """Le corps de l'organe : deux passages, un JSON, un verdict."""
    import json

    faux = [
        {"returncode": 0, "duration_s": 1.0, "stdout": "Tapis <TS>\n", "stderr": ""},
        {"returncode": 0, "duration_s": 1.0, "stdout": "Tapis <TS>\n", "stderr": ""},
    ]

    def fake_run_pass(*args, **kwargs):
        return faux.pop(0)

    monkeypatch.setattr(organ, "run_pass", fake_run_pass)
    out = tmp_path / "mesure.json"
    code = organ.main(["--lane", "myia-ai-01:CoursIA-2", "--out", str(out)])
    assert code == 0
    data = json.loads(out.read_text(encoding="utf-8"))
    assert data["sortie_identique_entre_deux_passages"] is True
    assert data["verdict"]["tenu"] is True
    assert data["verdict"]["appels_gh_total"] == 0
    assert len(data["runs"]) == 2
