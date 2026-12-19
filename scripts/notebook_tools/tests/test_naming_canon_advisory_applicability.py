"""Le controle advisory naming-canon ne doit pas rougir quand l'outil manque.

Mesure fondatrice (2026-12-14) : le workflow `naming-canon-advisory.yml`
execute `python -m pytest scripts/notebook_tools/tests/test_naming_canon_ratchet.py -q`
sur la **tete de la PR**. L'outil et son fichier de test ont ete introduits
ensemble par #32040 (commit 93dc392c) ; toute PR dont la tete precede ce commit
ne les contient pas. Le checkout est alors valide (le sparse-checkout cone
`/scripts/notebook_tools/` inclut bien `tests/`), mais pytest sort en code 4
("file or directory not found") et le check passe au ROUGE sur des PR sans
rapport avec le nommage : huit PRs rouges en une heure de campus, toutes rouges
pour la meme raison.

Pour `pull_request`, GitHub Actions execute la version du workflow **de la
branche de base** : la correction ne produira son effet qu'une fois fusionnee
sur `main`, mais elle s'applique des la fusion a toute PR dont la tete est
anterieure a #32040.

Ces temoins lisent le TEXTE du workflow (la logique vit dans un bloc `run:` de
YAML) ; le controle negatif rejoue les memes predicats sur une copie a laquelle
la garde a ete retiree -- un predicat incapable de rougir ne prouve rien. Un
temoin fonctionnel rejoue, lui, la garde reelle dans un `bash` et verifie ses
sorties `GITHUB_OUTPUT`.
"""

from __future__ import annotations

import os
import shutil
import subprocess
import tempfile
from pathlib import Path

WORKFLOW = (
    Path(__file__).resolve().parents[3]
    / ".github"
    / "workflows"
    / "naming-canon-advisory.yml"
)

TOOL = "scripts/notebook_tools/check_naming_canon_ratchet.py"
TEST_FILE = "scripts/notebook_tools/tests/test_naming_canon_ratchet.py"

_APPLICABILITY_STEP = "      - name: Applicabilite"


def _workflow_text() -> str:
    return WORKFLOW.read_text(encoding="utf-8")


def _missing_guards(text: str) -> list[str]:
    """Predicats de la correction, rendus sous forme de liste de motifs absents."""
    missing: list[str] = []
    if "steps.applicability.outputs.test == 'true'" not in text:
        missing.append(
            "l'etape de test du cliquet n'est pas conditionnee par la presence du fichier de test"
        )
    if "steps.applicability.outputs.applicable == 'true'" not in text:
        missing.append(
            "l'etape de comparaison avec la base n'est pas conditionnee par la presence de l'outil"
        )
    if f'test_file="{TEST_FILE}"' not in text:
        missing.append("la garde ne verifie pas la presence du fichier de test")
    if f'tool="{TOOL}"' not in text:
        missing.append("la garde ne verifie pas la presence de l'outil")
    if "::notice::" not in text:
        missing.append("la garde ne motive pas le saut dans le journal du job")
    return missing


def _workflow_without_guard(text: str) -> str:
    """Reconstruit l'etat anterieur : etape de garde retiree, conditions levees."""
    kept: list[str] = []
    skipping = False
    for line in text.splitlines():
        if line.startswith(_APPLICABILITY_STEP):
            skipping = True
            continue
        if skipping:
            if line.startswith("      - ") and not line.startswith("        "):
                skipping = False
            else:
                continue
        kept.append(line)
    mutated = "\n".join(kept) + "\n"
    mutated = mutated.replace(
        "if: steps.applicability.outputs.test == 'true'", "if: true"
    )
    mutated = mutated.replace(
        "if: steps.applicability.outputs.applicable == 'true'", "if: true"
    )
    return mutated


def _guard_run_block(text: str) -> str:
    """Extrait le corps `run:` de l'etape de garde d'applicabilite.

    Le corps est lu ligne a ligne : un bloc YAML se termine sur la premiere
    ligne non vide qui n'est plus indentée au niveau du `run: |`. Un parcours
    par expression reguliere deborderait sur les etapes suivantes et
    livrerait a `bash` du texte qui n'est pas du shell.
    """
    lines = text.splitlines()
    start = None
    for index, line in enumerate(lines):
        if line.startswith(_APPLICABILITY_STEP):
            start = index
            break
    if start is None:
        raise AssertionError("l'etape de garde d'applicabilite est introuvable")
    body_start = None
    for index in range(start, len(lines)):
        if lines[index].strip() == "run: |":
            body_start = index + 1
            break
    if body_start is None:
        raise AssertionError("l'etape de garde d'applicabilite n'a pas de bloc `run: |`")
    collected: list[str] = []
    for line in lines[body_start:]:
        if line.strip() and not line.startswith(" " * 10):
            break
        collected.append(line[10:] if line.startswith(" " * 10) else line)
    return "\n".join(collected)


def test_le_controle_advisory_porte_une_garde_d_applicabilite() -> None:
    missing = _missing_guards(_workflow_text())
    assert not missing, "garde absente : " + "; ".join(missing)


def test_le_controle_negatif_detecte_la_suppression_de_la_garde() -> None:
    avant = _workflow_without_guard(_workflow_text())
    assert avant != _workflow_text(), "la reconstitution de l'etat anterieur n'a rien change"
    assert _missing_guards(avant), "le controle negatif ne detecte pas la suppression de la garde"
    try:
        _guard_run_block(avant)
    except AssertionError:
        return
    raise AssertionError("l'extraction de la garde doit echouer sur l'etat anterieur")


def test_le_test_du_cliquet_est_conserve() -> None:
    text = _workflow_text()
    assert (
        "python -m pytest scripts/notebook_tools/tests/test_naming_canon_ratchet.py -q" in text
    ), "le test du cliquet a disparu du workflow"
    assert "python scripts/notebook_tools/check_naming_canon_ratchet.py" in text, (
        "la comparaison avec la base a disparu du workflow"
    )


def test_la_garde_reelle_saut_sur_une_tete_sans_l_outil() -> None:
    """Temoin fonctionnel : la garde joue le role attendu sur une tete sans outil."""
    bash = shutil.which("bash")
    if bash is None:
        import pytest

        pytest.skip("bash absent de ce poste : le temoin fonctionnel ne peut pas etre rejoue")
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        output = root / "github_output.txt"
        output.write_text("", encoding="utf-8")
        env = dict(os.environ)
        # Un nom relatif : le chemin est resolu par le shell dans son repertoire
        # de travail, sans dependre du format de chemin de la plateforme hote.
        env["GITHUB_OUTPUT"] = "github_output.txt"
        completed = subprocess.run(
            [bash, "-c", _guard_run_block(_workflow_text())],
            cwd=str(root),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
        assert completed.returncode == 0, (
            "la garde doit conclure sans erreur sur une tete sans l'outil ; stderr="
            + completed.stderr
        )
        assert completed.stderr.strip() == "", (
            "la garde doit s'executer sans bruit ; stderr=" + completed.stderr
        )
        written = output.read_text(encoding="utf-8")
        assert "applicable=false" in written, (
            "la garde doit declarer le controle non applicable ; ecrit=" + written
        )
        assert "::notice::" in completed.stdout, (
            "la garde doit motiver le saut dans le journal du job ; stdout=" + completed.stdout
        )


def test_la_garde_reelle_Declare_le_controle_applicable_quand_l_outil_est_present() -> None:
    """Temoin fonctionnel : sur une tete qui porte l'outil, la garde ne coupe rien."""
    bash = shutil.which("bash")
    if bash is None:
        import pytest

        pytest.skip("bash absent de ce poste : le temoin fonctionnel ne peut pas etre rejoue")
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "scripts" / "notebook_tools" / "tests").mkdir(parents=True)
        (root / "scripts" / "notebook_tools" / "check_naming_canon_ratchet.py").write_text(
            "# outil\n", encoding="utf-8"
        )
        (root / "scripts" / "notebook_tools" / "tests" / "test_naming_canon_ratchet.py").write_text(
            "# test\n", encoding="utf-8"
        )
        output = root / "github_output.txt"
        output.write_text("", encoding="utf-8")
        env = dict(os.environ)
        env["GITHUB_OUTPUT"] = "github_output.txt"
        completed = subprocess.run(
            [bash, "-c", _guard_run_block(_workflow_text())],
            cwd=str(root),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
        assert completed.returncode == 0, completed.stderr
        written = output.read_text(encoding="utf-8")
        assert "applicable=true" in written, written
        assert "test=true" in written, written
