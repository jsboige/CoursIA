"""Tests for scripts/notebook_tools/fix_nav_chain_orphans.py — nav-chain orphan repair.

Why this test file exists
-------------------------
`check_notebook_nav_chain.py` REPORTS the orphans (members of a series with no
intra-series inbound). It repairs nothing: the class stayed alive on 66
notebooks / 12 series (#29329). The fixer closes it, but a fixer that guesses
the donor writes a link in the wrong place — and a wrong link is worse than a
missing one, because it teaches the reader a false relation.

So the fixtures here pin the DONOR RULES, in the order the tool applies them:
  1. jumeau      — the reference of the variant owns the missing variant link;
  2. reciproque  — an existing edge proves the intention, the return edge is
                   what is missing;
  3. chaine      — no twin, no proof: the nearest neighbour of the series.

Plus the LABEL rules (a label that lies about the direction is worse than a
neutral one), the CANONICAL guard (a non-canonical donor is refused rather
than rewritten), and the end-to-end effect: one line changed, zero orphan left.

One shape to keep in mind: the organ emits `orphan_entry` only when a series
has **more than one** member without intra-series inbound. Every fixture below
therefore carries TWO orphans — the one under test, and a companion that keeps
the series in the judged state.

The tree is synthetic (`tmp_path`); the real repository is never touched.
"""
import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import check_notebook_nav_chain as cnc  # noqa: E402
import fix_nav_chain_orphans as fix  # noqa: E402

SERIES = "MyIA.AI.Notebooks/Serie"


def _nb(nav: str, kernel: str = "python3"):
    """Notebook synthetique canonique : une cellule markdown de navigation."""
    return {
        "cells": [
            {"cell_type": "markdown", "source": [nav + "\n"], "metadata": {}},
            {"cell_type": "code", "source": ["print('x')\n"], "metadata": {},
             "execution_count": 1, "outputs": []},
        ],
        "metadata": {
            "kernelspec": {"display_name": "Python 3", "language": "python",
                           "name": kernel},
            "language_info": {"name": "python"},
        },
        "nbformat": 4, "nbformat_minor": 5,
    }


def _write(root: Path, rel: str, nav: str, kernel: str = "python3") -> Path:
    """Ecrit un carnet CANONIQUE (indent=1, ensure_ascii=False, LF final)."""
    path = root / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    payload = json.dumps(_nb(nav, kernel), ensure_ascii=False, indent=1) + "\n"
    path.write_bytes(payload.encode("utf-8"))
    return path


@pytest.fixture(autouse=True)
def _isolate_repo(tmp_path, monkeypatch):
    """`_rel()` lit REPO_ROOT a l'appel : le monkeypatch suffit.

    NOTEBOOKS_ROOT est calcule a l'import de l'organe ; il faut le rediriger
    aussi, sinon un `relative_to` sur un chemin de tmp_path leve ValueError.
    """
    monkeypatch.setattr(cnc, "REPO_ROOT", tmp_path)
    monkeypatch.setattr(cnc, "NOTEBOOKS_ROOT", tmp_path / "MyIA.AI.Notebooks")


def _tree(root: Path, names):
    """Ecrit une serie et renvoie la liste des carnets (chemins).

    `names` = [(nom, navigation), ...] ; un nom suffixe de `!` force le noyau
    `.net-csharp` (le jumeau C# d'un carnet Python).
    """
    paths = []
    for name, nav in names:
        kernel = ".net-csharp" if name.endswith("!") else "python3"
        paths.append(_write(root, f"{SERIES}/{name.rstrip('!')}.ipynb", nav, kernel))
    return paths


def _by_target(plan):
    return {r["target"]: r for r in plan["repairs"]}


class TestNotionKey:
    """La cle de notion = nom sans le suffixe de noyau final."""

    def test_suffix_is_stripped(self):
        assert fix.notion_key("Search-01-StateSpace-CSharp") == "Search-01-StateSpace"
        assert fix.notion_key("SL-09-LLM-SymbolicLearning-Python") == "SL-09-LLM-SymbolicLearning"

    def test_suffixless_name_is_its_own_key(self):
        assert fix.notion_key("Search-01-StateSpace") == "Search-01-StateSpace"

    def test_english_twin_shares_the_notion(self):
        # `_en` designe une langue, pas un noyau : c'est la MEME notion, donc
        # le jumeau, mais le libelle du lien sera `English →` (pas
        # "Version Python"), car la cible n'est pas un autre runtime.
        assert fix.notion_key("01-1-OpenAI-DALL-E-3_en") == "01-1-OpenAI-DALL-E-3"


class TestLanguageOf:
    """Le libelle de variante annonce le RUNTIME de la cible."""

    def test_python_kernelspec(self):
        assert fix.language_of(_nb("x")) == "Python"

    def test_dotnet_kernelspec(self):
        assert fix.language_of(_nb("x", kernel=".net-csharp")) == "C#"

    def test_unknown_kernel_is_empty(self):
        assert fix.language_of({"metadata": {}}) == ""


class TestFindNavAnchor:
    """La ligne de navigation se trouve ; tout le reste se refuse."""

    def test_navigation_line_is_preferred(self):
        assert fix.find_nav_anchor(_nb("**Navigation** : [Index](../README.md)")) == (0, 0)

    def test_table_row_is_refused(self):
        assert fix.find_nav_anchor(_nb("| [Index](../README.md) | [Autre](X.ipynb) |")) is None

    def test_no_navigation_at_all(self):
        assert fix.find_nav_anchor(_nb("Un texte sans lien.")) is None

    def test_blockquoted_navigation_line_is_accepted(self):
        """Mesure du 2026-11-29 : 8 carnets de GameTheory portent `> **Navigation**`."""
        nb = _nb("> **Navigation** : [<< 02c](X.ipynb) | [Index](README.md)")
        assert fix.find_nav_anchor(nb) == (0, 0)

    def test_prose_line_mentioning_navigation_is_refused(self):
        """Le cas Actuariat-03 : la cellule parle de navigation, la ligne est une
        phrase. Y ecrire un lien de chaine serait un corps de texte."""
        nb = _nb("Dans la sous-serie Actuariat, le cas porte sur la frequence seule ; "
                 "[Actuariat-02](Actuariat-02.ipynb) etend le panorama.")
        assert fix.find_nav_anchor(nb) is None

    def test_heading_navigation_is_refused(self):
        """`## Navigation` suivi de noms en CODE : la section porte des backticks,
        pas des liens -- un lien ecrit la serait isole."""
        nb = _nb("## Navigation\n\n- Predecesseur : `S01-A.ipynb`")
        assert fix.find_nav_anchor(nb) is None

    def test_navigation_marker_without_link_is_refused(self):
        """Une ligne de navigation sans lien n'est pas une liste de navigation."""
        nb = _nb("**Navigation**\n\n- Predecesseur : `S01-A.ipynb`")
        assert fix.find_nav_anchor(nb) is None


class TestCanonicalGuard:
    """Un donneur non canonique est refuse, jamais reecrit."""

    def test_canonical_notebook_passes(self, tmp_path):
        path = _write(tmp_path, f"{SERIES}/S01-A.ipynb", "**Navigation** : [Index](../README.md)")
        assert fix.writable_reason(path) == ""

    def test_non_canonical_notebook_is_refused(self, tmp_path):
        path = _write(tmp_path, f"{SERIES}/S01-A.ipynb", "**Navigation** : [Index](../README.md)")
        path.write_text(json.dumps(json.loads(path.read_text(encoding="utf-8")), indent=4),
                        encoding="utf-8")
        assert "non canonique" in fix.writable_reason(path)

    def test_donor_without_navigation_is_refused(self, tmp_path):
        path = _write(tmp_path, f"{SERIES}/S01-A.ipynb", "Un texte sans lien.")
        assert "sans cellule de navigation" in fix.writable_reason(path)


# Serie de reference : deux orphelines (S01-A-CSharp et S03-C), deux membres
# lies entre eux. Les orphelines sont ce que l'organe juge ; les deux autres
# sont les donneurs possibles.
CHAINED = [
    ("S01-A", "**Navigation** : [Index](../README.md) | [Suivant >>](S02-B.ipynb)"),
    ("S02-B", "**Navigation** : [<< Precedent](S01-A.ipynb) | [Index](../README.md)"),
    ("S01-A-CSharp!", "**Navigation** : [Index](../README.md)"),
    ("S03-C", "**Navigation** : [Index](../README.md)"),
]


class TestDonorRules:
    """Le donneur suit l'ordre : jumeau, reciproque, chaine."""

    def test_twin_owns_the_variant_link(self, tmp_path):
        """Un jumeau est prefere : le lien de variante lui APPARTIENT."""
        nbs = _tree(tmp_path, CHAINED)
        plan = fix.build_plan(nbs)
        repair = _by_target(plan)[f"{SERIES}/S01-A-CSharp.ipynb"]
        assert repair["donor"] == f"{SERIES}/S01-A.ipynb"
        assert repair["tier"] == "jumeau"
        assert repair["label"] == "Version C#"

    def test_reciprocal_edge_proves_the_intention(self, tmp_path):
        """Sans jumeau, l'arete existante prouve l'intention : l'arete retour manque."""
        nbs = _tree(tmp_path, [
            ("S01-A", "**Navigation** : [Index](../README.md) | [Suivant >>](S02-B.ipynb)"),
            ("S02-B", "**Navigation** : [<< Precedent](S01-A.ipynb) | [Index](../README.md)"),
            ("S03-C", "**Navigation** : [Version Python](S01-A.ipynb)"),
            ("S04-D", "**Navigation** : [Index](../README.md)"),
        ])
        plan = fix.build_plan(nbs)
        repair = _by_target(plan)[f"{SERIES}/S03-C.ipynb"]
        assert repair["donor"] == f"{SERIES}/S01-A.ipynb"
        assert repair["tier"] == "reciproque"

    def test_chain_donor_is_the_nearest_neighbour(self, tmp_path):
        """Ni jumeau ni arete reciproque : le predecesseur de la serie."""
        nbs = _tree(tmp_path, CHAINED)
        plan = fix.build_plan(nbs)
        repair = _by_target(plan)[f"{SERIES}/S03-C.ipynb"]
        assert repair["donor"] == f"{SERIES}/S02-B.ipynb"
        assert repair["tier"] == "chaine"
        # S02-B est le voisin IMMEDIAT de S03-C dans la serie, et precede la
        # cible : le lien ecrit chez S02-B EST donc le « suivant » de S02-B.
        assert repair["label"] == "Suivant >>"

    def test_label_names_the_target_when_the_direction_would_lie(self, tmp_path):
        """Un libelle de chaine vers un voisin non immediat serait faux."""
        nbs = _tree(tmp_path, [
            ("S01-A", "**Navigation** : [Index](../README.md) | [Suivant >>](S02-B.ipynb)"),
            ("S02-B", "**Navigation** : [<< Precedent](S01-A.ipynb) | [Index](../README.md)"),
            ("S03-C", "**Navigation** : [Index](../README.md)"),
            ("S04-D", "**Navigation** : [Index](../README.md)"),
        ])
        plan = fix.build_plan(nbs)
        targets = _by_target(plan)
        # S03-C : son donneur (S02-B) est bien son voisin immediat, et precede
        # la cible : le lien ecrit chez S02-B est le « suivant » de S02-B.
        assert targets[f"{SERIES}/S03-C.ipynb"]["label"] == "Suivant >>"
        # S04-D : son predecesseur immediat est S03-C, qui est lui-meme orpheline
        # mais sera repare dans ce plan (S02-B -> S03-C). La chaine est donc
        # S02-B -> S03-C -> S04-D, et le libelle du second maillon dit la
        # direction reelle.
        assert targets[f"{SERIES}/S04-D.ipynb"]["donor"] == f"{SERIES}/S03-C.ipynb"
        assert targets[f"{SERIES}/S04-D.ipynb"]["label"] == "Suivant >>"

    def test_english_twin_is_labelled_in_english(self, tmp_path):
        nbs = _tree(tmp_path, [
            ("S01-A", "**Navigation** : [Index](../README.md) | [Suivant >>](S02-B.ipynb)"),
            ("S02-B", "**Navigation** : [<< Precedent](S01-A.ipynb) | [Index](../README.md)"),
            ("S01-A_en", "**Navigation** : [Version Python](S01-A.ipynb)"),
            ("S03-C", "**Navigation** : [Index](../README.md)"),
        ])
        plan = fix.build_plan(nbs)
        repair = _by_target(plan)[f"{SERIES}/S01-A_en.ipynb"]
        assert repair["label"] == "English →"


class TestChainHardening:
    """Le tier `chaine` est le plus expose : ses conditions sont mesurees.

    Mesure du 2026-11-29 sur `origin/main` : les **16** propositions `chaine`
    du plan complet etaient **toutes** fausses. Chacune des conditions
    ci-dessous elimine une famille de ces fausses aretes.
    """

    def _series(self, tmp_path, names):
        return _tree(tmp_path, names)

    def test_orphan_without_ordinal_is_refused(self, tmp_path):
        """Sans ordinal, « le plus proche » n'a aucun sens."""
        nbs = self._series(tmp_path, [
            ("S01-A", "**Navigation** : [Index](../README.md) | [Suivant >>](S02-B.ipynb)"),
            ("S02-B", "**Navigation** : [<< Precedent](S01-A.ipynb) | [Index](../README.md)"),
            ("Modele-Sans-Ordinal", "**Navigation** : [Index](../README.md)"),
            ("S04-D", "**Navigation** : [Index](../README.md)"),
        ])
        plan = fix.build_plan(nbs)
        refusals = {r["orphan"]: r["reason"] for r in plan["non_reparable"]
                    if "orphan" in r}
        assert f"{SERIES}/Modele-Sans-Ordinal.ipynb" in refusals
        assert "ordinal" in refusals[f"{SERIES}/Modele-Sans-Ordinal.ipynb"]

    def test_donor_with_a_forward_link_is_refused(self, tmp_path):
        """Un donneur qui a deja son cran d'aval ne peut pas en porter un second."""
        nbs = self._series(tmp_path, [
            ("S01-A", "**Navigation** : [Index](../README.md) | [Suivant >>](S02-B.ipynb)"),
            ("S02-B", "**Navigation** : [<< Precedent](S01-A.ipynb) | [Index](../README.md)"),
            ("S03-C", "**Navigation** : [Index](../README.md) | [Suivant >>](../README.md)"),
            ("S04-D", "**Navigation** : [Index](../README.md)"),
        ])
        plan = fix.build_plan(nbs)
        targets = _by_target(plan)
        # S03-C : son predecesseur (S02-B) est libre -> il est recevable.
        assert f"{SERIES}/S03-C.ipynb" in targets
        # S04-D : son predecesseur immediat est S03-C, qui porte DEJA son
        # cran d'aval (ici vers le README de serie, hors serie) : on ne lui
        # en ajoute pas un second.
        assert f"{SERIES}/S04-D.ipynb" not in targets
        refusals = {r["target"]: r["refused"] for r in plan["non_reparable"]
                    if "refused" in r}
        assert "lien de chaine" in refusals[f"{SERIES}/S04-D.ipynb"]

    def test_distant_donor_is_not_used(self, tmp_path):
        """Le donneur est le predecesseur IMMEDIAT, pas le membre non-orphelin
        le plus proche : un membre s'intercalant rend le lien faux."""
        nbs = self._series(tmp_path, [
            ("S01-A", "**Navigation** : [Index](../README.md) | [Suivant >>](S02-B.ipynb)"),
            ("S02-B", "**Navigation** : [<< Precedent](S01-A.ipynb) | [Index](../README.md)"),
            ("S03-C", "**Navigation** : [Index](../README.md)"),
            ("S04-D", "**Navigation** : [Index](../README.md)"),
        ])
        plan = fix.build_plan(nbs)
        targets = _by_target(plan)
        assert targets[f"{SERIES}/S03-C.ipynb"]["donor"] == f"{SERIES}/S02-B.ipynb"
        assert targets[f"{SERIES}/S04-D.ipynb"]["donor"] == f"{SERIES}/S03-C.ipynb"

    def test_generated_artifact_is_refused(self, tmp_path):
        """Un gabarit ou une sortie `-output` n'a pas de place dans un fil."""
        nbs = self._series(tmp_path, [
            ("S01-A", "**Navigation** : [Index](../README.md) | [Suivant >>](S02-B.ipynb)"),
            ("S02-B", "**Navigation** : [<< Precedent](S01-A.ipynb) | [Index](../README.md)"),
            ("S03-output", "**Navigation** : [Index](../README.md)"),
            ("S04-D", "**Navigation** : [Index](../README.md)"),
        ])
        plan = fix.build_plan(nbs)
        refusals = {r["orphan"]: r["reason"] for r in plan["non_reparable"]
                    if "orphan" in r}
        assert "artefact" in refusals[f"{SERIES}/S03-output.ipynb"]


class TestRefusals:
    """Un refus est motive et publie ; il n'est jamais muet."""

    def test_donor_without_navigation_is_refused(self, tmp_path):
        nbs = _tree(tmp_path, [
            ("S01-A", "Un texte sans lien."),
            ("S02-B", "**Navigation** : [<< Precedent](S01-A.ipynb) | [Index](../README.md)"),
            ("S03-C", "**Navigation** : [Index](../README.md)"),
            ("S04-D", "**Navigation** : [Index](../README.md)"),
        ])
        plan = fix.build_plan(nbs)
        assert plan["repairs"] == []
        assert plan["non_reparable"]
        assert "navigation" in plan["non_reparable"][0]["reason"]


class TestApply:
    """L'ecriture est chirurgicale : UNE ligne changee, et l'orpheline disparait."""

    def test_one_line_changes_and_orphan_disappears(self, tmp_path, monkeypatch):
        nbs = _tree(tmp_path, CHAINED)
        donor = tmp_path / f"{SERIES}/S01-A.ipynb"
        before = donor.read_text(encoding="utf-8")
        monkeypatch.setattr(fix, "_iter_notebooks", lambda *a, **k: nbs)
        assert fix.main(["--apply", "--series", "Serie"]) == 0

        after = donor.read_text(encoding="utf-8")
        before_lines = before.splitlines()
        after_lines = after.splitlines()
        assert len(before_lines) == len(after_lines)
        diff = [i for i, (a, b) in enumerate(zip(before_lines, after_lines)) if a != b]
        assert len(diff) == 1
        assert "Version C#" in after_lines[diff[0]]
        # Le carnet reste canonique apres reecriture.
        raw = donor.read_bytes()
        assert fix._canonical(raw, json.loads(raw.decode("utf-8")))

        # Et les orphelines ont disparu de la vue de l'organe.
        inbound, outbound, series = cnc.build_graph(nbs)
        report = cnc.analyse(inbound, outbound, series)
        assert [f for f in report["findings"] if f["kind"] == "orphan_entry"] == []

    def test_no_code_cell_is_touched(self, tmp_path, monkeypatch):
        """Une edition markdown-only ne rend pas de re-execution C.2 due."""
        nbs = _tree(tmp_path, CHAINED)
        monkeypatch.setattr(fix, "_iter_notebooks", lambda *a, **k: nbs)
        fix.main(["--apply", "--series", "Serie"])
        nb = json.loads((tmp_path / f"{SERIES}/S01-A.ipynb").read_text(encoding="utf-8"))
        code = [c for c in nb["cells"] if c["cell_type"] == "code"][0]
        assert code["source"] == ["print('x')\n"]
        assert code["execution_count"] == 1

    def test_scan_writes_nothing(self, tmp_path, monkeypatch):
        nbs = _tree(tmp_path, CHAINED)
        donor = tmp_path / f"{SERIES}/S01-A.ipynb"
        before = donor.read_bytes()
        monkeypatch.setattr(fix, "_iter_notebooks", lambda *a, **k: nbs)
        assert fix.main(["--scan", "--series", "Serie"]) == 0
        assert donor.read_bytes() == before
