"""Import de `pr_gate_missing` depuis un checkout REDUIT au sparse-checkout (#30300).

Le detecteur de gate absent (#10928) a gagne un module voisin,
``pr_gate_missing_texts`` : libelles et textes de remede, sortis du detecteur
pour qu'il tienne le plafond de taille des scripts. Le balayage horaire de
``pr-gate-stale-sweep.yml`` execute le detecteur depuis un checkout eparpille
qui ne materialise que les fichiers de son bloc ``sparse-checkout:``, et son
etape AVALE l'echec d'execution (``::warning::gate-absent sweep failed --
nothing labeled this pass``, puis ``exit 0``). Une ligne oublieuse ne rougit
donc rien : le job reste vert et plus rien n'est etiquete. Mesure du 2026-12-04
sur l'arbre eparpille sans cette ligne : ``ModuleNotFoundError: No module named
'pr_gate_missing_texts'``.

Ce test REPRODUIT la condition de la panne, sur l'idiome de
``test_candidate_delivered_sparse_import.py`` (#23762) : il copie dans un
repertoire temporaire EXACTEMENT les fichiers declares dans le sparse-checkout
du workflow, ni un de plus ni un de moins. Il n'y donne ensuite acces qu'a un
interprete en sous-processus, sans detour (``-E`` : pas de PYTHONPATH ; ``-s`` :
pas de site utilisateur ; ``-I`` pour la sonde : pas de repertoire courant).
L'isolat compte : dans le processus pytest, ``scripts/`` du depot peut deja etre
sur ``sys.path`` -- un import qui reussirait en retombant sur le module du depot
ne prouverait rien. Toute dependance nouvelle ajoutee au detecteur casse ce
test AVANT de casser le cron.

La liste des fichiers ne se recopie pas a la main : elle se LIT dans le
workflow, au sein du bloc ``sparse-checkout:``. Si le workflow gagne ou perd un
fichier, ce test le suit.

#32688 : un TROISIEME module voisin a rejoint le detecteur --
``pr_gate_skip_token``, la detection PURE du marqueur de saut de CI (sujet OU
corps du message de tete). Le meme contrat s'applique : une ligne oubliee dans
le sparse-checkout arrete la jambe gate-absent sur un ``ImportError`` lu comme
un simple warning.
"""

import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
WORKFLOW = REPO / ".github" / "workflows" / "pr-gate-stale-sweep.yml"
DETECTOR = "scripts/ci/pr_gate_missing.py"
TEXTS = "scripts/ci/pr_gate_missing_texts.py"
SKIP_TOKEN = "scripts/ci/pr_gate_skip_token.py"
CAUSES = "scripts/ci/pr_gate_missing_causes.py"
TIR = "scripts/ci/pr_gate_stale_sweep_tir.py"

# Temoin comportamental : un verdict vert POSTe (cree par l'API Checks) se
# classe en synthetic_gate, un verdict de job reel en has_gate. Les nombres
# sont ceux de la mesure fondatrice (#30051, #30100).
PROBE = """
import sys
sys.path.insert(0, sys.argv[1])
import pr_gate_missing as m
import pr_gate_missing_texts as t
posted = [{"name": t.GATE_NAME, "conclusion": "success",
           "details_url": "https://github.com/jsboige/CoursIA/runs/1",
           "external_id": ""}]
verdict, why = m.classify(m.classify_input(30051, "main", False, "jsboige", posted))
assert verdict == "synthetic_gate", (verdict, why)
real = dict(posted[0], details_url="https://github.com/jsboige/CoursIA/actions/runs/47024829448/job/144031097532")
assert m.classify(m.classify_input(30100, "main", False, "jsboige", [real]))[0] == "has_gate"
print(t.__file__)
"""


def sparse_checkout_files() -> list[str]:
    """Les chemins du bloc ``sparse-checkout:`` du workflow, lus a la source."""
    text = WORKFLOW.read_text(encoding="utf-8")
    match = re.search(
        r"^([ \t]*)sparse-checkout:\s*\|\s*\n((?:\1[ \t]+\S.*\n?)+)",
        text,
        re.MULTILINE,
    )
    assert match, "bloc sparse-checkout introuvable dans le workflow"
    indent = match.group(1) + "  "
    entries = []
    for line in match.group(2).splitlines():
        if line.startswith(indent) and line.strip():
            entries.append(line.strip())
    assert entries, "sparse-checkout vide"
    return entries


def _materialise(root: Path) -> list[str]:
    """Copie EXACTEMENT les fichiers declares, ni un de plus ni un de moins."""
    files = sparse_checkout_files()
    for rel in files:
        if rel.endswith(".py"):
            target = root / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(REPO / rel, target)
    return files


def _run(args: list[str], cwd: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, *args], cwd=cwd, capture_output=True,
        encoding="utf-8", errors="replace", timeout=180,
    )


def test_le_workflow_declare_les_modules_du_balayage() -> None:
    files = sparse_checkout_files()
    for required in (DETECTOR, CAUSES, TEXTS, SKIP_TOKEN, TIR):
        assert required in files, f"{required} absent du sparse-checkout"


def test_l_organe_demarre_depuis_le_seul_sparse_checkout() -> None:
    """L'invocation de l'etape du workflow, sans acces au reste du depot."""
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        files = _materialise(root)
        # Mode script : seul le dossier du script entre sur sys.path, comme
        # sous ``python3 scripts/ci/pr_gate_missing.py`` dans le workflow.
        proc = _run(["-E", "-s", "-B", str(root / DETECTOR), "--help"], tmp)
    assert len([f for f in files if f.endswith(".py")]) == 5, files
    assert proc.returncode == 0, proc.stderr[-600:]
    assert "usage:" in proc.stdout


def test_le_verdict_poste_se_classe_depuis_le_seul_sparse_checkout() -> None:
    """Le module de textes vient de l'arbre eparpille, pas du depot."""
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        _materialise(root)
        # Mode isole : ni PYTHONPATH, ni site utilisateur, ni repertoire
        # courant -- seul le chemin passe en argument est importable.
        proc = _run(["-I", "-B", "-c", PROBE, str(root / "scripts" / "ci")], tmp)
        origin = Path(proc.stdout.strip()).resolve() if proc.returncode == 0 else None
        resolved_root = root.resolve()
    assert proc.returncode == 0, proc.stderr[-600:]
    assert origin is not None and origin.is_relative_to(resolved_root), proc.stdout
