"""Contrat de l'organe « attestation jumelle decrivant l'arbre de fusion ».

Deux scenarios, en depot git synthetique (hermetique, aucun reseau) :

- le 23/11/2026 : une attestation prise sur la branche, puis le carnet change
  encore -- le sha atteste ne decrit plus ce que l'arbre de fusion porte, et
  le squash le fait atterrir sur `main` sans que personne ne l'ait vu ;
- le 27/11/2026 (#28892) : l'attestation est EXACTE pour la branche, et `main`
  modifie le meme carnet entre la base et le merge. Le cas Constructeur-01 est
  rejoue par `_cas_constructeur_01` : refuse avant la fusion (temoin rouge),
  fusionnable apres rafraichissement et re-attestation (temoin vert) ;
- le 14/12/2026 (#31988, rejoue depuis #31649) : `main` frappe les
  identifiants (`metadata.coursia.id`) des deux jumeaux pendant que la PR est
  ouverte. Les blobs divergent, le contenu non : `META-ONLY`, fusionnable SANS
  commit de la lane. Un vrai changement de contenu sur `main` reste
  `MISMATCH`.
"""
from __future__ import annotations

import importlib.util
import json
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(
    0, str(Path(__file__).resolve().parents[1])
)

from check_twin_attestation_squash import Unreadable, check  # noqa: E402
from check_twin_attestation_squash import main as organ_main  # noqa: E402
# Le gabarit de la commande de rebaseline a UNE source : l'organe de parite.
# Le temoin le compare a elle, jamais a une recopie. `_content_sha` est la
# fonction qui ECRIT `content_<cote>_sha` : l'attestation du depot synthetique
# est ecrite par elle, pas par une imitation.
from check_twin_parity import REBASELINE_TEMPLATE, _content_sha  # noqa: E402

REGISTRY = "scripts/notebook_tools/twin_pairs.d"
PAIR = "pair-x"
PY_PATH = "MyIA.AI.Notebooks/X/Pair-X-Python.ipynb"
CS_PATH = "MyIA.AI.Notebooks/X/Pair-X-CSharp.ipynb"


def _git(repo: Path, *args: str) -> str:
    proc = subprocess.run(
        ["git", "-C", str(repo), *args],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
        check=True,
    )
    return proc.stdout.strip()


def _write(repo: Path, path: str, text: str) -> None:
    target = repo / path
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(text, encoding="utf-8")


def _attestation(python_sha: str, csharp_sha: str, index: str = "0001") -> str:
    return (
        "date: '2026-11-23'\n"
        "by: test\n"
        f"python_sha: {python_sha}\n"
        f"csharp_sha: {csharp_sha}\n"
        "reason: >-\n"
        "  Attestation de test.\n"
    )


def _descriptor() -> str:
    return (
        "- name: \"Pair X\"\n"
        "  family: Test\n"
        f"  python: {PY_PATH}\n"
        f"  csharp: {CS_PATH}\n"
        "  parity_level: native-both\n"
    )


def _make_repo(tmp_path: Path) -> Path:
    repo = tmp_path / "repo"
    repo.mkdir()
    subprocess.run(["git", "init", "-b", "main"], cwd=repo, check=True,
                   capture_output=True)
    subprocess.run(["git", "config", "user.name", "Test"], cwd=repo, check=True)
    subprocess.run(["git", "config", "user.email", "test@example.invalid"],
                   cwd=repo, check=True)
    _write(repo, PY_PATH, "contenu python\n")
    _write(repo, CS_PATH, "contenu csharp\n")
    _write(repo, f"{REGISTRY}/{PAIR}.yaml", _descriptor())
    # Le registre reel porte `_schema.yaml` : la DOCUMENTATION du format.
    _write(repo, f"{REGISTRY}/_schema.yaml", "# schema du registre\n")
    python_sha = _git(repo, "hash-object", PY_PATH)
    csharp_sha = _git(repo, "hash-object", CS_PATH)
    _write(repo, f"{REGISTRY}/{PAIR}/0001-2026-11-23-test.yaml",
           _attestation(python_sha, csharp_sha))
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "base")
    return repo


def _branch_with_attestation(repo: Path, python_sha: str, csharp_sha: str,
                              index: str = "0002") -> None:
    _git(repo, "checkout", "-b", "feature")
    _write(repo, f"{REGISTRY}/{PAIR}/{index}-2026-11-23-test.yaml",
           _attestation(python_sha, csharp_sha))
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "attestation")


def test_attestation_conforme_rend_ok(tmp_path):
    repo = _make_repo(tmp_path)
    python_sha = _git(repo, "rev-parse", f"HEAD:{PY_PATH}")
    csharp_sha = _git(repo, "rev-parse", f"HEAD:{CS_PATH}")
    _branch_with_attestation(repo, python_sha, csharp_sha)
    report = check(repo, "main", "feature")
    assert report["verdict"] == "OK", report
    assert [p["pair"] for p in report["pairs"]] == [PAIR]


def test_attestation_perimee_rend_mismatch(tmp_path):
    """Le carnet bouge apres l'attestation : le sha atteste ne decrit plus ce
    que l'arbre de fusion porte -- c'est l'orphelin que le squash fait atterrir
    sur `main`."""
    repo = _make_repo(tmp_path)
    stale_python = _git(repo, "rev-parse", f"HEAD:{PY_PATH}")
    stale_csharp = _git(repo, "rev-parse", f"HEAD:{CS_PATH}")
    _git(repo, "checkout", "-b", "feature")
    _write(repo, PY_PATH, "contenu python modifie\n")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "carnet modifie")
    _write(repo, f"{REGISTRY}/{PAIR}/0002-2026-11-23-test.yaml",
           _attestation(stale_python, stale_csharp))
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "attestation perimee")
    report = check(repo, "main", "feature")
    assert report["verdict"] == "MISMATCH", report
    assert report["pairs"][0]["pair"] == PAIR
    assert any("python" in detail for detail in report["pairs"][0]["details"])
    assert report["reason"]


def test_registre_non_touche_ne_porte_aucune_paire(tmp_path):
    repo = _make_repo(tmp_path)
    _git(repo, "checkout", "-b", "feature")
    _write(repo, "MyIA.AI.Notebooks/X/autre.ipynb", "rien a voir\n")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "hors registre")
    report = check(repo, "main", "feature")
    assert report["verdict"] == "OK", report
    assert report["pairs"] == []


def test_lecture_impossible_leve_unreadable(tmp_path):
    repo = _make_repo(tmp_path)
    with pytest.raises(Unreadable):
        check(repo, "main", "ref-inexistant-1234")


def test_descripteur_touche_nomme_la_paire_sans_son_extension(tmp_path):
    """Le descripteur d'une paire est un FICHIER `twin_pairs.d/<slug>.yaml` ;
    son nom porte l'extension, il n'est pas le nom de la paire.

    Regression mesuree le 23/11 sur le balayage de flotte : le descripteur
    touche etait lu comme une paire nommee `<slug>.yaml`, dont le
    descripteur (`<slug>.yaml.yaml`) n'existait pas -- la garde rendait
    NODESC sur des PRs parfaitement conformes.
    """
    repo = _make_repo(tmp_path)
    _git(repo, "checkout", "-b", "feature")
    _write(repo, f"{REGISTRY}/{PAIR}.yaml",
           _descriptor() + "  known_differences:\n"
           "    - \"edition de prose\"\n")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "descripteur edite")
    report = check(repo, "main", "feature")
    assert report["verdict"] == "OK", report
    assert [p["pair"] for p in report["pairs"]] == [PAIR]


def test_attestation_perimee_vie_le_descripteur_touche(tmp_path):
    """Le defaut doit etre vu meme quand la PR ne touche que le descripteur."""
    repo = _make_repo(tmp_path)
    stale_python = _git(repo, "rev-parse", f"HEAD:{PY_PATH}")
    stale_csharp = _git(repo, "rev-parse", f"HEAD:{CS_PATH}")
    _git(repo, "checkout", "-b", "feature")
    _write(repo, PY_PATH, "contenu python modifie\n")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "carnet modifie")
    _write(repo, f"{REGISTRY}/{PAIR}.yaml",
           _descriptor() + "  known_differences:\n"
           "    - \"edition de prose\"\n")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "descripteur edite")
    _write(repo, f"{REGISTRY}/{PAIR}/0002-2026-11-23-test.yaml",
           _attestation(stale_python, stale_csharp))
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "attestation perimee")
    report = check(repo, "main", "feature")
    assert report["verdict"] == "MISMATCH", report
    assert report["pairs"][0]["pair"] == PAIR
    assert any("python" in detail for detail in report["pairs"][0]["details"])


def _rename_pair(repo: Path, new_slug: str) -> None:
    """Renomme la paire et re-atteste ses blobs aux nouveaux chemins."""
    _git(repo, "checkout", "-b", "feature")
    _git(repo, "mv", f"{REGISTRY}/{PAIR}.yaml", f"{REGISTRY}/{new_slug}.yaml")
    _git(repo, "mv", f"{REGISTRY}/{PAIR}", f"{REGISTRY}/{new_slug}")
    for old, new in ((PY_PATH, PY_PATH.replace("Pair-X", "Pair-Y")),
                     (CS_PATH, CS_PATH.replace("Pair-X", "Pair-Y"))):
        _git(repo, "mv", old, new)
    _write(repo, f"{REGISTRY}/{new_slug}.yaml",
           _descriptor().replace("Pair-X", "Pair-Y"))
    _write(repo, f"{REGISTRY}/{new_slug}/0002-2026-11-23-test.yaml",
           _attestation(
               _git(repo, "hash-object", PY_PATH.replace("Pair-X", "Pair-Y")),
               _git(repo, "hash-object", CS_PATH.replace("Pair-X", "Pair-Y"))))
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "carnets et registre renommes, paire re-attestee")


def test_descripteur_renomme_est_verifie_sous_son_nouveau_nom(tmp_path):
    """Regression #32003 : l'ancienne extremite du `git mv` ne porte aucune
    paire dans l'arbre de fusion ; la destination, elle, garde son audit."""
    repo = _make_repo(tmp_path)
    _rename_pair(repo, "pair-y")
    report = check(repo, "main", "feature")
    assert report["verdict"] == "OK", report
    assert [p["pair"] for p in report["pairs"]] == ["pair-y"]


def test_suppression_du_descripteur_reste_nodesc(tmp_path):
    repo = _make_repo(tmp_path)
    _git(repo, "checkout", "-b", "feature")
    _git(repo, "rm", f"{REGISTRY}/{PAIR}.yaml")
    _git(repo, "commit", "-m", "descripteur supprime")
    report = check(repo, "main", "feature")
    assert report["verdict"] == "NODESC", report


def test_le_schema_touche_avec_une_vraie_paire_ne_produit_pas_de_faux_nodesc(tmp_path):
    """Regression #28276 : `_schema.yaml` est de la DOCUMENTATION.

    La garde lisait `_schema.yaml` comme le descripteur d'UNE paire nommee
    `_schema` -- or ni son descripteur (`_schema.yaml.yaml`) ni son dossier
    d'attestations (`twin_pairs.d/_schema/`) n'existent : elle rendait
    NODESC sur une PR conforme (6 min 12 de mesure sur la passe de #28276).

    Le scenario touche le schema ET une vraie paire dont l'attestation est
    invalide : la garde doit nommer la VRAIE paire (MISMATCH) et ne jamais
    nommer `_schema`. Le refus d'une vraie attestation invalide subsiste.
    """
    repo = _make_repo(tmp_path)
    stale_python = _git(repo, "rev-parse", f"HEAD:{PY_PATH}")
    stale_csharp = _git(repo, "rev-parse", f"HEAD:{CS_PATH}")
    _git(repo, "checkout", "-b", "feature")
    _write(repo, PY_PATH, "contenu python modifie\n")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "carnet modifie")
    _write(repo, f"{REGISTRY}/_schema.yaml", "# schema modifie\n")
    _write(repo, f"{REGISTRY}/{PAIR}/0002-2026-11-26-test.yaml",
           _attestation(stale_python, stale_csharp))
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "schema et attestation perimee")
    report = check(repo, "main", "feature")
    assert [p["pair"] for p in report["pairs"]] == [PAIR], report
    assert report["verdict"] == "MISMATCH", report
    assert "_schema" not in report["reason"], report
    assert any("python" in detail for detail in report["pairs"][0]["details"])


def test_le_schema_touche_seul_ne_porte_aucune_paire(tmp_path):
    """Une PR qui ne touche que la documentation du registre ne porte aucune
    paire : le verdict est OK, et non NODESC sur une paire fantome."""
    repo = _make_repo(tmp_path)
    _git(repo, "checkout", "-b", "feature")
    _write(repo, f"{REGISTRY}/_schema.yaml", "# schema modifie\n")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "schema edite")
    report = check(repo, "main", "feature")
    assert report["verdict"] == "OK", report
    assert report["pairs"] == [], report


# --- Le cas fondateur du 27/11 (#28892) : attestation EXACTE de la branche ---
#
# #28532 atteste `python_sha 47311f41`, le blob que sa branche porte ; elle est
# conforme pour ce que la branche a fait. Mais #28520 a modifie le MEME carnet
# sur `main` entre la base et le merge : le squash pose un troisieme blob,
# `45868ebb`, que personne n'a atteste, et `main` rougit APRES la fusion.
#
# Ce qui distingue cette forme du temoin du 23/11 (`test_attestation_perimee_
# rend_mismatch`) : la l'attestation est VIEILLE pour la branche, ici elle est
# EXACTE pour la branche. Un check de PR joue sur l'ancien arbre de fusion et
# ne rejoue pas quand `main` avance : seule une porte jouee a l'instant du merge
# la voit.


def _cas_constructeur_01(tmp_path: Path) -> tuple[Path, str]:
    """Depot ou la branche porte une attestation EXACTE, et `main` a bouge.

    Rend (repo, sha du carnet Python tel que la BRANCHE le porte). Le carnet
    est modifie a deux endroits qui ne se chevauchent pas : la fusion reussit
    (pas de conflit), et son blob n'est ni celui de la branche ni celui de
    `main`.
    """
    repo = _make_repo(tmp_path)
    csharp_sha = _git(repo, "rev-parse", f"HEAD:{CS_PATH}")
    _git(repo, "checkout", "-b", "feature")
    _write(repo, PY_PATH, "contenu python\nliens de navigation ajoutes\n")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "carnet modifie sur la branche")
    branch_sha = _git(repo, "rev-parse", f"HEAD:{PY_PATH}")
    _write(repo, f"{REGISTRY}/{PAIR}/0002-2026-11-25-test.yaml",
           _attestation(branch_sha, csharp_sha))
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "attestation exacte pour la branche")
    # Pendant ce temps, `main` modifie le meme carnet, ailleurs.
    _git(repo, "checkout", "main")
    _write(repo, PY_PATH, "# titre corrige sur main\ncontenu python\n")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "carnet modifie sur main")
    _git(repo, "checkout", "feature")
    return repo, branch_sha


def _blob_dans_arbre(repo: Path, base: str, head: str, path: str) -> str:
    tree = _git(repo, "merge-tree", "--write-tree", base, head).splitlines()[0]
    return _git(repo, "rev-parse", f"{tree}:{path}")


def test_cas_constructeur_01_est_refuse_avant_la_fusion(tmp_path):
    """Cas fondateur rejoue : l'attestation est exacte pour la branche, `main`
    a modifie le meme carnet depuis la base. La fusion produirait un blob que
    personne n'a atteste -- l'organe le refuse AVANT le squash, et nomme le
    geste."""
    repo, branch_sha = _cas_constructeur_01(tmp_path)
    # La forme du cas, mesuree et non supposee : trois blobs distincts.
    main_sha = _git(repo, "rev-parse", f"main:{PY_PATH}")
    merged_sha = _blob_dans_arbre(repo, "main", "feature", PY_PATH)
    assert len({branch_sha, main_sha, merged_sha}) == 3

    report = check(repo, "main", "feature")
    assert report["verdict"] == "MISMATCH", report
    entry = report["pairs"][0]
    assert entry["pair"] == PAIR
    assert entry["attestation"] == (
        f"{REGISTRY}/{PAIR}/0002-2026-11-25-test.yaml"
    )
    assert entry["diverged"] == ["python"]
    assert entry["details"] == [
        f"python_sha atteste {branch_sha[:12]} / arbre de fusion "
        f"{merged_sha[:12]} ({PY_PATH})"
    ]
    assert report["remedy"] == (
        "rafraichir la branche sur main (gh pr update-branch), relire la "
        "parite sur le carnet fusionne, puis "
        + REBASELINE_TEMPLATE % PAIR
    )
    assert f'--pair "{PAIR}"' in report["remedy"]


def test_cas_constructeur_01_devient_fusionnable_apres_reattestation(tmp_path):
    """Temoin vert du cas fondateur : branche rafraichie, parite relue sur le
    carnet fusionne, attestation reprise sur SON blob -- l'organe rend OK, sans
    geste a nommer."""
    repo, _ = _cas_constructeur_01(tmp_path)
    _git(repo, "checkout", "feature")
    _git(repo, "merge", "--no-edit", "main")
    merged_sha = _git(repo, "rev-parse", f"HEAD:{PY_PATH}")
    csharp_sha = _git(repo, "rev-parse", f"HEAD:{CS_PATH}")
    _write(repo, f"{REGISTRY}/{PAIR}/0003-2026-11-27-test.yaml",
           _attestation(merged_sha, csharp_sha))
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "re-attestation sur le carnet fusionne")

    report = check(repo, "main", "feature")
    assert report["verdict"] == "OK", report
    assert report["reason"] == ""
    assert report["remedy"] == ""
    assert report["pairs"][0]["diverged"] == []
    # La re-attestation ne s'est pas contentee d'un ancien temoin vert : elle
    # decrit bien ce que `main` portera apres le squash.
    assert report["tree"] == _git(repo, "rev-parse", "HEAD^{tree}")


def test_une_attestation_conforme_ne_porte_aucun_remede(tmp_path):
    """Temoin vert : conforme = rien a nommer."""
    repo = _make_repo(tmp_path)
    python_sha = _git(repo, "rev-parse", f"HEAD:{PY_PATH}")
    csharp_sha = _git(repo, "rev-parse", f"HEAD:{CS_PATH}")
    _branch_with_attestation(repo, python_sha, csharp_sha)
    report = check(repo, "main", "feature")
    assert report["verdict"] == "OK", report
    assert report["remedy"] == ""


def test_un_defaut_qui_n_est_pas_un_ecart_de_blob_ne_nomme_rien(
        tmp_path):
    """Un cote atteste que le descripteur ne declare pas ne se repare pas par
    une re-attestation : nommer la commande enverrait la lane sur une fausse
    piste."""
    repo = _make_repo(tmp_path)
    python_sha = _git(repo, "rev-parse", f"HEAD:{PY_PATH}")
    _git(repo, "checkout", "-b", "feature")
    _write(repo, f"{REGISTRY}/{PAIR}/0002-2026-11-23-test.yaml",
           _attestation(python_sha, "c" * 40))
    _write(repo, f"{REGISTRY}/{PAIR}.yaml", _descriptor().replace(
        f"  csharp: {CS_PATH}\n", ""))
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "cote non declare")
    report = check(repo, "main", "feature")
    assert report["verdict"] == "MISMATCH", report
    assert report["pairs"][0]["diverged"] == []
    assert any("path non declare" in detail
               for detail in report["pairs"][0]["details"])
    assert report["remedy"] == ""


def test_un_nodesc_ne_porte_aucun_remede(tmp_path):
    repo = _make_repo(tmp_path)
    _git(repo, "checkout", "-b", "feature")
    _write(repo, f"{REGISTRY}/{PAIR}.yaml", "# descripteur illisible\n")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "descripteur casse")
    report = check(repo, "main", "feature")
    assert report["verdict"] == "NODESC", report
    assert report["remedy"] == ""
    assert REBASELINE_TEMPLATE % PAIR not in report["reason"]


def test_un_conflit_de_fusion_ne_porte_aucun_remede(tmp_path):
    """Meme forme que le cas fondateur, mais les deux cotes touchent la MEME
    ligne : l'arbre de fusion n'est pas definissable, aucun blob n'est
    comparable, aucune re-attestation n'y remedie."""
    repo = _make_repo(tmp_path)
    csharp_sha = _git(repo, "rev-parse", f"HEAD:{CS_PATH}")
    _git(repo, "checkout", "-b", "feature")
    _write(repo, PY_PATH, "contenu python modifie sur la branche\n")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "carnet modifie sur la branche")
    branch_sha = _git(repo, "rev-parse", f"HEAD:{PY_PATH}")
    _write(repo, f"{REGISTRY}/{PAIR}/0002-2026-11-25-test.yaml",
           _attestation(branch_sha, csharp_sha))
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "attestation exacte pour la branche")
    _git(repo, "checkout", "main")
    _write(repo, PY_PATH, "contenu python modifie sur main\n")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "carnet modifie sur main, meme ligne")
    _git(repo, "checkout", "feature")
    report = check(repo, "main", "feature")
    assert report["verdict"] == "CONFLICT", report
    assert report["remedy"] == ""


# --- La chaine complete : l'organe REEL juge par la porte REELLE --------------
#
# `merge_ready.twin_attestation_reason` (etape 5bis.ter) est la SEULE porte ou
# joue cet organe. Ce temoin fait partir pour de vrai ses deux commandes -- le
# fetch puis l'organe -- sur le cas fondateur rejoue : ce qui est prouve n'est
# pas « l'organe rend MISMATCH » ni « la porte lit un JSON », mais l'un PAR
# l'autre.

MERGE_READY_PATH = (
    Path(__file__).resolve().parents[2] / "coordination" / "merge_ready.py"
)


@pytest.fixture
def porte(monkeypatch):
    """La porte REELLE, chargee par importlib -- meme convention que
    `scripts/tests/test_merge_ready.py`."""
    spec = importlib.util.spec_from_file_location(
        "merge_ready_under_test", MERGE_READY_PATH
    )
    module = importlib.util.module_from_spec(spec)
    monkeypatch.setitem(sys.modules, "merge_ready_under_test", module)
    spec.loader.exec_module(module)
    return module


class _PorteReelle:
    """Runner de la porte 5bis.ter : ses DEUX commandes partent pour de vrai.

    Un seul ecart a la production, et il est de ceux qu'un runner represente :
    le depot que `git -C` vise est le depot SYNTHETIQUE. L'argv de l'organe,
    lui, est celui que la porte construit tel quel (chemin relatif au depot,
    cwd epingle) ; `--repo` lui dit seulement quel depot juger.
    """

    def __init__(self, porte, repo: Path) -> None:
        self._porte = porte
        self._repo = repo
        self.cmds: list[list[str]] = []

    def run(self, cmd: list[str], env: dict | None = None):
        c = list(cmd)
        if c[:1] == ["git"] and "-C" in c:
            i = c.index("-C")
            if c[i + 1] == str(self._porte.REPO_ROOT):
                c[i + 1] = str(self._repo)
        self.cmds.append(c)
        if len(c) > 1 and "check_twin_attestation_squash.py" in c[1]:
            c += ["--repo", str(self._repo)]
        proc = subprocess.run(
            c, cwd=self._porte.REPO_ROOT, capture_output=True, text=True,
            encoding="utf-8", errors="replace", timeout=120,
        )
        return self._porte.RunResult(
            proc.returncode, proc.stdout or "", proc.stderr or ""
        )


def _origine(tmp_path: Path, repo: Path, pr: int = 123) -> None:
    """Un `origin` local : `origin/main` et `pull/<pr>/head` deviennent
    lisibles par le fetch REEL de la porte."""
    origin = tmp_path / "origin.git"
    subprocess.run(
        ["git", "clone", "--quiet", "--bare", str(repo), str(origin)],
        check=True, capture_output=True,
    )
    _git(repo, "remote", "add", "origin", str(origin))
    _git(repo, "fetch", "--quiet", "origin")
    _git(repo, "push", "--quiet", "origin", f"feature:refs/pull/{pr}/head")


def _les_deux_commandes_de_la_porte(runner: _PorteReelle) -> tuple[int, int]:
    flat = [" ".join(c) for c in runner.cmds]
    fetch_at = next(
        i for i, f in enumerate(flat)
        if f.startswith("git ") and " fetch " in f
    )
    organ_at = next(
        i for i, f in enumerate(flat)
        if "check_twin_attestation_squash.py" in f
    )
    return fetch_at, organ_at


def test_la_porte_refuse_le_cas_constructeur_01_puis_l_accepte_reatteste(
        tmp_path, porte):
    """Cas fondateur rejoue de bout en bout (#28892) : attestation de branche,
    carnet modifie sur `main` depuis la base. La porte REFUSE, et son motif
    nomme la re-attestation ; branche rafraichie et re-attestee, elle passe."""
    repo, branch_sha = _cas_constructeur_01(tmp_path)
    _origine(tmp_path, repo)
    fichiers = [{"path": f"{REGISTRY}/{PAIR}/0002-2026-11-25-test.yaml"}]
    tete = _git(repo, "rev-parse", "feature")

    refuse = _PorteReelle(porte, repo)
    motif = porte.twin_attestation_reason(refuse, 123, tete, fichiers)

    assert motif is not None
    assert motif.startswith("twin-attestation-mismatch:")
    assert f"python_sha atteste {branch_sha[:12]} / arbre de fusion" in motif
    assert motif.endswith(
        " -- rafraichir la branche sur main (gh pr update-branch), relire la "
        "parite sur le carnet fusionne, puis "
        + REBASELINE_TEMPLATE % PAIR
    )
    # Le fetch PRECEDE l'organe, sur la tete de la PR : la base comparee est
    # celle de l'instant du merge, pas celle d'un check de PR.
    fetch_at, organ_at = _les_deux_commandes_de_la_porte(refuse)
    assert fetch_at < organ_at
    assert "pull/123/head" in " ".join(refuse.cmds[fetch_at])
    organ = refuse.cmds[organ_at]
    assert organ[organ.index("--base") + 1] == "origin/main"
    assert organ[organ.index("--head") + 1] == tete
    assert "--json" in organ

    # La lane fait ce que le motif dit : elle rafraichit, elle relit la parite
    # sur le carnet FUSIONNE, elle re-atteste son blob, elle pousse.
    blob_attendu = _blob_dans_arbre(repo, "origin/main", "feature", PY_PATH)
    _git(repo, "checkout", "feature")
    _git(repo, "merge", "--no-edit", "origin/main")
    assert _git(repo, "rev-parse", f"HEAD:{PY_PATH}") == blob_attendu
    csharp_sha = _git(repo, "rev-parse", f"HEAD:{CS_PATH}")
    _write(repo, f"{REGISTRY}/{PAIR}/0003-2026-11-27-test.yaml",
           _attestation(blob_attendu, csharp_sha))
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "re-attestation sur le carnet fusionne")
    _git(repo, "push", "--quiet", "origin", "HEAD:refs/pull/123/head")
    nouvelle_tete = _git(repo, "rev-parse", "HEAD")

    acceptee = _PorteReelle(porte, repo)
    assert porte.twin_attestation_reason(
        acceptee, 123, nouvelle_tete, fichiers
    ) is None


# --- La frappe d'identifiants sur `main` (#31988, rejoue depuis #31649) -------
#
# Mesure du 14/12 sur #31649 (attestation 0033, tete `7a0f0e14`, base
# `a95c7ea9`) : `main` a pose `metadata.coursia.id` sur les deux jumeaux de
# `dt-7-sequential` apres l'attestation de la PR. Les deux blobs attestes
# different de ceux de l'arbre de fusion ; les deux empreintes de contenu
# (`content_<cote>_sha`) sont identiques aux douze premiers caracteres pres.
# La PR etait refusee pour un carnet au contenu inchange, et le seul remede
# etait un commit qui re-armait le DWELL et perimait l'APPROVE.

def _carnet(cellules: list[str], identifiant: str | None = None) -> str:
    """Un carnet JSON : ses cellules, puis sa `metadata` de niveau carnet.

    `identifiant` est la cle `metadata.coursia.id` que la frappe d'identifiants
    pose (#31836, #31843) : c'est la SEULE chose qu'elle change. Les cles de
    format separent les cellules de `metadata` pour que la fusion d'une
    cellule ajoutee (branche) et d'une metadonnee posee (`main`) soit propre.
    """
    metadata: dict = {"coursia": {"id": identifiant}} if identifiant else {}
    return json.dumps(
        {"cells": [{"cell_type": "markdown", "source": [texte]}
                   for texte in cellules],
         "nbformat": 4, "nbformat_minor": 5, "metadata": metadata},
        indent=1, ensure_ascii=False,
    ) + "\n"


def _cas_31649(tmp_path: Path, avec_contenu: bool = True,
               contenu_main: bool = False) -> tuple[Path, str]:
    """Depot ou `main` frappe les identifiants APRES l'attestation de la branche.

    La branche enrichit son jumeau C#, puis l'atteste -- blobs ET empreintes de
    contenu, comme l'organe de parite les ecrit ; ensuite `main` pose
    `metadata.coursia.id` sur les deux carnets, sans toucher une cellule.
    Rend (depot, chemin de l'attestation de la branche).

    `avec_contenu=False` ecrit une attestation de forme legacy, sans empreinte.
    `contenu_main=True` fait aussi changer une cellule du carnet Python sur
    `main` : la classe #28892, un vrai changement de contenu.
    """
    repo = _make_repo(tmp_path)
    _write(repo, PY_PATH, _carnet(["# Titre", "Cellule python"]))
    _write(repo, CS_PATH, _carnet(["# Titre", "Cellule csharp"]))
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "carnets au format carnet")

    _git(repo, "checkout", "-b", "feature")
    _write(repo, CS_PATH, _carnet(["# Titre", "Cellule csharp", "Cellule ajoutee"]))
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "la branche enrichit son jumeau C#")
    lignes = [
        "date: '2026-12-12'", "by: test",
        f"python_sha: {_git(repo, 'rev-parse', f'HEAD:{PY_PATH}')}",
        f"csharp_sha: {_git(repo, 'rev-parse', f'HEAD:{CS_PATH}')}",
    ]
    if avec_contenu:
        for side, path in (("python", PY_PATH), ("csharp", CS_PATH)):
            lignes.append(f"content_{side}_sha: {_content_sha(repo, path, 'HEAD')}")
    attestation = f"{REGISTRY}/{PAIR}/0002-2026-12-12-test.yaml"
    _write(repo, attestation, "\n".join(lignes) + "\nreason: >-\n  Attestation de test.\n")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "attestation de la branche")

    _git(repo, "checkout", "main")
    python = "Cellule python modifiee sur main" if contenu_main else "Cellule python"
    _write(repo, PY_PATH, _carnet(["# Titre", python], "nb-pair-x-python"))
    _write(repo, CS_PATH, _carnet(["# Titre", "Cellule csharp"], "nb-pair-x-csharp"))
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "frappe d'identifiants sur main")
    _git(repo, "checkout", "feature")
    return repo, attestation


def test_frappe_d_identifiants_sur_main_est_meta_only_sans_remede(tmp_path, capsys):
    """Cas #31649 rejoue : les blobs divergent, le contenu non. L'organe rend
    `META-ONLY` et le code 0 -- aucun ecart a reparer, aucun geste a nommer."""
    repo, _ = _cas_31649(tmp_path)
    # La forme du cas, mesuree et non supposee : par cote, deux blobs
    # differents et UNE empreinte de contenu.
    arbre = _git(repo, "merge-tree", "--write-tree", "main", "feature").splitlines()[0]
    for path in (PY_PATH, CS_PATH):
        assert _git(repo, "rev-parse", f"feature:{path}") != _git(
            repo, "rev-parse", f"{arbre}:{path}")
        assert _content_sha(repo, path, "feature") == _content_sha(repo, path, arbre)

    report = check(repo, "main", "feature")
    assert report["verdict"] == "META-ONLY", report
    entry = report["pairs"][0]
    assert entry["attestation"] == (
        f"{REGISTRY}/{PAIR}/0002-2026-12-12-test.yaml"
    )
    assert entry["meta_only"] == ["csharp", "python"]
    assert entry["diverged"] == []
    assert len(entry["details"]) == 2
    assert all("contenu identique" in d for d in entry["details"])
    assert report["remedy"] == ""
    assert REBASELINE_TEMPLATE % PAIR not in report["reason"]

    assert organ_main(
        ["--base", "main", "--head", "feature", "--repo", str(repo)]
    ) == 0
    assert "verdict : META-ONLY" in capsys.readouterr().out


def test_la_porte_laisse_passer_la_frappe_sans_commit_de_la_lane(tmp_path, porte):
    """Critere de sortie de #31988, de bout en bout : apres une frappe
    d'identifiants sur `main`, la PR reste fusionnable par la porte REELLE, et
    la lane n'a rien committe -- sa branche n'a meme pas absorbe `main`."""
    repo, attestation = _cas_31649(tmp_path)
    _origine(tmp_path, repo)
    tete = _git(repo, "rev-parse", "feature")
    assert _git(repo, "rev-list", "--count", "feature..main") == "1"

    motif = porte.twin_attestation_reason(
        _PorteReelle(porte, repo), 123, tete, [{"path": attestation}]
    )
    assert motif is None
    # Aucun commit de lane : la tete n'a pas bouge, l'attestation decrit
    # toujours les blobs d'avant la frappe.
    assert _git(repo, "rev-parse", "feature") == tete
    assert "nb-pair-x-csharp" not in _git(repo, "show", f"feature:{CS_PATH}")


def test_un_vrai_changement_de_contenu_sur_main_reste_mismatch(tmp_path):
    """Temoin negatif (#28892) : `main` a aussi modifie une cellule du carnet
    Python. L'empreinte differe, donc ce cote reste `MISMATCH` ; l'autre cote,
    lui, est bien reconcilie ; et le defaut l'emporte sur le `META-ONLY`."""
    repo, _ = _cas_31649(tmp_path, contenu_main=True)
    report = check(repo, "main", "feature")
    assert report["verdict"] == "MISMATCH", report
    entry = report["pairs"][0]
    assert entry["diverged"] == ["python"]
    assert entry["meta_only"] == ["csharp"]
    assert report["remedy"] == (
        "rafraichir la branche sur main (gh pr update-branch), relire la "
        "parite sur le carnet fusionne, puis "
        + REBASELINE_TEMPLATE % PAIR
    )
    # Le detail du cote refuse nomme les DEUX empreintes : la lane voit que le
    # contenu a bouge, pas seulement le blob.
    (detail_python,) = [d for d in entry["details"] if d.startswith("python_sha")]
    assert "contenu atteste" in detail_python
    atteste, fusion = detail_python.split("contenu atteste ")[1].split(" / arbre de fusion ")
    assert atteste != fusion
    assert organ_main(
        ["--base", "main", "--head", "feature", "--repo", str(repo), "--json"]
    ) == 1


def test_une_attestation_sans_empreinte_de_contenu_reste_mismatch(tmp_path):
    """Fail-closed : une attestation de forme legacy ne prouve rien sur le
    contenu. L'ecart de blob reste un `MISMATCH`, avec son geste."""
    repo, _ = _cas_31649(tmp_path, avec_contenu=False)
    report = check(repo, "main", "feature")
    assert report["verdict"] == "MISMATCH", report
    entry = report["pairs"][0]
    assert entry["meta_only"] == []
    assert entry["diverged"] == ["csharp", "python"]
    assert report["remedy"]
    assert organ_main(
        ["--base", "main", "--head", "feature", "--repo", str(repo)]
    ) == 1


def test_un_carnet_illisible_de_l_arbre_de_fusion_reste_mismatch(tmp_path):
    """Fail-closed : une empreinte qu'on n'a pas pu mesurer n'est pas une
    empreinte egale. Le cote illisible reste `MISMATCH`, et son detail le dit."""
    repo, _ = _cas_31649(tmp_path)
    _git(repo, "checkout", "main")
    _write(repo, PY_PATH, "pas un carnet\n")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "carnet casse sur main")
    _git(repo, "checkout", "feature")

    report = check(repo, "main", "feature")
    assert report["verdict"] == "MISMATCH", report
    entry = report["pairs"][0]
    assert entry["diverged"] == ["python"]
    assert entry["meta_only"] == ["csharp"]
    (detail_python,) = [d for d in entry["details"] if d.startswith("python_sha")]
    assert "arbre de fusion illisible" in detail_python
