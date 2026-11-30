#!/usr/bin/env python3
"""Le lien vers la source Mathlib partagee cree son parent avant de le poser (#27727).

Tranche 2 du cache source Mathlib (#27826) : quand le staging partage est un
HIT verifie au rev du manifeste, le step « Use the shared Mathlib source »
remplace la copie par un lien ``ln -sfn`` dans ``.lake/packages``. Or ``lake``
ne cree ce repertoire qu'en restaurant l'archive ``.lake`` de CE lac : sur un
miss de cache -- le cas courant d'une PR -- il n'existe pas encore, et ``ln``
echoue faute de parent. Mesure du 2026-11-25 sur la tete ``3bcec87a55b`` :
trente jambes ``lean-matrix`` rouges d'un coup, toutes au meme step, et le
message ``ln: failed to create symbolic link '.lake/packages/mathlib'``
verifie sur quatre d'entre elles -- y compris sur des lacs que la PR ne
touchait pas.

Ce test pin le correctif et sa TRIPLICATION : le step vit en trois copies
(l'action composite et les deux workflows autonomes qui ne l'appellent pas).
Une copie oubliee rouvrirait le defaut sur la jambe qu'elle sert, et une
quatrieme copie hors ``.github`` echapperait au garde sans qu'on le voie.

Second defaut, meme famille (course 46202663452, 2026-11-28) : le step
« Drop Mathlib oleans before the cache save » vit lui aussi en copies, toutes
EN LIGNE, et elles ont derive de la composite. La composite est gardee par
``mathlib-rev`` (vide sans dependance Mathlib) ; les copies en ligne
copiaient ``.lake/packages/mathlib/.`` sans tester l'existence du repertoire.
Un lake SANS dependance Mathlib n'a pas ce repertoire, et le ``cp -a``
echouait : six jobs rouges, tous des lacs sans Mathlib, sur
``cp: cannot stat '.lake/packages/mathlib/.': No such file or directory``.
La seconde moitie de ce fichier execute reellement le bloc corrige, dans
chacun des etats que le composite peut laisser.
"""
import os
import re
import shutil
import subprocess
from pathlib import Path

import pytest
import yaml

REPO = Path(__file__).resolve().parents[2]
COPIES = (
    REPO / ".github" / "actions" / "lean-build" / "action.yml",
    REPO / ".github" / "workflows" / "lean-build.yml",
    REPO / ".github" / "workflows" / "lean-axiom.yml",
)
LINK = 'ln -sfn "$RUNNER_TEMP/mathlib-src" .lake/packages/mathlib'
MKDIR = "mkdir -p .lake/packages"
ANCHOR = 'WANT_REV="${{ steps.mathlib-rev.outputs.rev }}"'


def test_every_copy_creates_the_packages_dir_before_linking():
    for copy in COPIES:
        text = copy.read_text(encoding="utf-8")
        assert text.count(LINK) == 1, f"{copy}: le lien doit y etre exactement une fois"
        preamble = text[: text.index(LINK)]
        assert MKDIR in preamble, f"{copy}: parent absent avant le lien"
        assert preamble.rindex(MKDIR) > preamble.rindex(ANCHOR), (
            f"{copy}: le mkdir doit vivre dans le meme step que le lien"
        )


def test_no_fourth_copy_escapes_the_guard():
    found = set()
    for pattern in ("*.yml", "*.yaml"):
        for path in (REPO / ".github").rglob(pattern):
            if LINK in path.read_text(encoding="utf-8", errors="replace"):
                found.add(path)
    assert found == set(COPIES), sorted(str(path.relative_to(REPO)) for path in found)


# --- « Drop Mathlib oleans » : rien a faire quand Mathlib est absente -------

DROP_STEP = "Drop Mathlib oleans before the cache save"
WORKFLOWS = (
    REPO / ".github" / "workflows" / "lean-build.yml",
    REPO / ".github" / "workflows" / "lean-axiom.yml",
)
GARDE = "elif [ -d .lake/packages/mathlib ]; then"
MAIN = "refs/heads/main"
# Chemin du staging, RELATIF : le step ne le relie jamais a une racine, et
# un chemin relatif se lit pareil sous Git Bash (Windows) et sous Linux.
STAGING = Path("runner_temp") / "mathlib-src"
SOURCE = Path(".lake") / "packages" / "mathlib"
FICHIER = Path("Mathlib") / "Foo.lean"


def _scripts_drop() -> list[tuple[Path, str]]:
    """Une entree `(workflow, script)` par copie en ligne du step."""
    copies = []
    for workflow in WORKFLOWS:
        data = yaml.safe_load(workflow.read_text(encoding="utf-8"))
        for job in data["jobs"].values():
            for step in job.get("steps") or []:
                if step.get("name") == DROP_STEP:
                    copies.append((workflow, step["run"]))
    return copies


def _bash() -> str | None:
    """Un interprete POSIX pour executer le bloc : celui du PATH d'abord.

    Sous Windows, le ``bash`` du PATH est celui de Git ; le lanceur WSL
    (``System32\\bash.exe``) ne voit pas l'arbre de travail et est ecarte.
    """
    for candidat in (shutil.which("bash"), "/bin/bash", "/usr/bin/bash"):
        if candidat and "system32" not in candidat.lower() and Path(candidat).exists():
            return candidat
    return None


def _executer(
    script: str,
    lac: Path,
    ref: str,
    hit_partage: str,
) -> subprocess.CompletedProcess[str]:
    """Joue le script du step dans `lac`, expressions GitHub rendues."""
    valeurs = {
        "github.ref": ref,
        "steps.mathlib-src-cache.outputs.cache-hit": hit_partage,
        "steps.build.outputs.mathlib-src-cache-hit": hit_partage,
    }
    rendu = re.sub(
        r"\$\{\{\s*(.*?)\s*\}\}",
        lambda m: valeurs.get(m.group(1), ""),
        script,
    )
    env = dict(os.environ)
    env["RUNNER_TEMP"] = str(STAGING.parent)
    # Semantique d'un `run:` GitHub Actions sur Linux : une erreur echoue le step.
    return subprocess.run(
        [_bash(), "--noprofile", "--norc", "-eo", "pipefail", "-c", rendu],
        cwd=lac,
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=60,
    )


def _monter(cas: str, lac: Path) -> None:
    """Etat du lac AVANT le step, tel que le composite le laisse."""
    (lac / SOURCE).parent.mkdir(parents=True)
    if cas == "lien_partage":
        # HIT du cache partage : la source est un lien vers le staging, deja peuple.
        (lac / STAGING / FICHIER).parent.mkdir(parents=True)
        (lac / STAGING / FICHIER).write_text("x", encoding="utf-8")
        os.symlink(lac / STAGING, lac / SOURCE, target_is_directory=True)
    elif cas != "sans_mathlib":
        # MISS du cache partage : `lake` a depose une vraie copie de la source.
        (lac / SOURCE / FICHIER).parent.mkdir(parents=True)
        (lac / SOURCE / FICHIER).write_text("x", encoding="utf-8")


def test_le_step_drop_mathlib_vit_en_trois_copies_en_ligne():
    assert len(_scripts_drop()) == 3


def test_aucune_copie_du_step_drop_mathlib_nait_hors_des_deux_workflows():
    found = set()
    for pattern in ("*.yml", "*.yaml"):
        for path in (REPO / ".github").rglob(pattern):
            if DROP_STEP in path.read_text(encoding="utf-8", errors="replace"):
                found.add(path)
    assert found == set(WORKFLOWS), sorted(str(path.relative_to(REPO)) for path in found)


def test_chaque_copie_garde_le_bloc_par_l_existence_du_repertoire():
    for workflow, script in _scripts_drop():
        assert GARDE in script, f"{workflow}: garde absente"
        assert not re.search(r"(?m)^\s*else\s*$", script), (
            f"{workflow}: un `else` nu rejoue le defaut sur un lac sans Mathlib"
        )


# (cas, ref, hit du cache partage, la source reste, le staging est peuple)
CAS = [
    ("sans_mathlib", MAIN, "false", False, False),
    ("repertoire_main_miss_partage", MAIN, "false", False, True),
    ("repertoire_main_hit_partage", MAIN, "true", False, False),
    ("repertoire_pr", "refs/pull/1/merge", "false", False, False),
    ("lien_partage", MAIN, "true", False, True),
]


@pytest.mark.parametrize("nom_workflow", [w.name for w in WORKFLOWS])
@pytest.mark.parametrize("cas, ref, hit, source_reste, staging_peuple", CAS)
def test_drop_mathlib_execute(nom_workflow, cas, ref, hit, source_reste, staging_peuple, tmp_path):
    """Le bloc corrige ne echoue dans aucun etat et fait ce qu'il annonce.

    `source_reste` dit si `.lake/packages/mathlib` survit au step (il ne
    survit jamais) ; `staging_peuple` dit si le staging partagé porte la
    source apres le step.
    """
    if _bash() is None:
        pytest.skip("aucun interprete bash POSIX disponible")
    scripts = [script for w, script in _scripts_drop() if w.name == nom_workflow]
    assert scripts, nom_workflow
    for indice, script in enumerate(scripts):
        lac = tmp_path / f"{nom_workflow}.{cas}.{indice}"
        try:
            _monter(cas, lac)
        except (OSError, NotImplementedError):
            pytest.skip(f"lien symbolique non creatable sur ce poste ({cas})")

        resultat = _executer(script, lac, ref=ref, hit_partage=hit)

        assert resultat.returncode == 0, resultat.stderr
        assert "cannot stat" not in resultat.stderr
        assert os.path.lexists(lac / SOURCE) is source_reste
        assert (lac / STAGING / FICHIER).exists() is staging_peuple
