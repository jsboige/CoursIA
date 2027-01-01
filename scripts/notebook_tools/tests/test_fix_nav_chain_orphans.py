"""Tests for scripts/notebook_tools/reparation/fix_nav_chain_orphans.py — nav-chain orphan repair.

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
import reparation.fix_nav_chain_orphans as fix  # noqa: E402
import nav_chain_keys as keys  # noqa: E402
import nav_chain_plan as navplan  # noqa: E402

SERIES = "MyIA.AI.Notebooks/Serie"


def _nb(nav: str, kernel: str = "python3", language: str = "python"):
    """Notebook synthetique canonique : une cellule markdown de navigation."""
    return {
        "cells": [
            {"cell_type": "markdown", "source": [nav + "\n"], "metadata": {}},
            {"cell_type": "code", "source": ["print('x')\n"], "metadata": {},
             "execution_count": 1, "outputs": []},
        ],
        "metadata": {
            "kernelspec": {"display_name": "Python 3", "language": language,
                           "name": kernel},
            "language_info": {"name": language},
        },
        "nbformat": 4, "nbformat_minor": 5,
    }


def _write(root: Path, rel: str, nav: str, kernel: str = "python3",
           language: str = "python") -> Path:
    """Ecrit un carnet CANONIQUE (indent=1, ensure_ascii=False, LF final)."""
    path = root / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    payload = json.dumps(_nb(nav, kernel, language), ensure_ascii=False, indent=1) + "\n"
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
        assert keys.notion_key("Search-01-StateSpace-CSharp") == "Search-01-StateSpace"
        assert keys.notion_key("SL-09-LLM-SymbolicLearning-Python") == "SL-09-LLM-SymbolicLearning"

    def test_suffixless_name_is_its_own_key(self):
        assert keys.notion_key("Search-01-StateSpace") == "Search-01-StateSpace"

    def test_english_twin_shares_the_notion(self):
        # `_en` designe une langue, pas un noyau : c'est la MEME notion, donc
        # le jumeau, mais le libelle du lien sera `English →` (pas
        # "Version Python"), car la cible n'est pas un autre runtime.
        assert keys.notion_key("01-1-OpenAI-DALL-E-3_en") == "01-1-OpenAI-DALL-E-3"


class TestLanguageOf:
    """Le libelle de variante annonce le RUNTIME de la cible."""

    def test_python_kernelspec(self):
        assert keys.language_of(_nb("x")) == "Python"

    def test_dotnet_kernelspec(self):
        assert keys.language_of(_nb("x", kernel=".net-csharp")) == "C#"

    def test_unknown_kernel_is_empty(self):
        assert keys.language_of({"metadata": {}}) == ""


class TestFindNavAnchor:
    """La ligne de navigation se trouve ; tout le reste se refuse."""

    def test_navigation_line_is_preferred(self):
        assert keys.find_nav_anchor(_nb("**Navigation** : [Index](../README.md)")) == (0, 0)

    def test_table_row_is_refused(self):
        assert keys.find_nav_anchor(_nb("| [Index](../README.md) | [Autre](X.ipynb) |")) is None

    def test_no_navigation_at_all(self):
        assert keys.find_nav_anchor(_nb("Un texte sans lien.")) is None

    def test_blockquoted_navigation_line_is_accepted(self):
        """Mesure du 2026-11-29 : 8 carnets de GameTheory portent `> **Navigation**`."""
        nb = _nb("> **Navigation** : [<< 02c](X.ipynb) | [Index](README.md)")
        assert keys.find_nav_anchor(nb) == (0, 0)

    def test_prose_line_mentioning_navigation_is_refused(self):
        """Le cas Actuariat-03 : la cellule parle de navigation, la ligne est une
        phrase. Y ecrire un lien de chaine serait un corps de texte."""
        nb = _nb("Dans la sous-serie Actuariat, le cas porte sur la frequence seule ; "
                 "[Actuariat-02](Actuariat-02.ipynb) etend le panorama.")
        assert keys.find_nav_anchor(nb) is None

    def test_heading_navigation_is_refused(self):
        """`## Navigation` suivi de noms en CODE : la section porte des backticks,
        pas des liens -- un lien ecrit la serait isole."""
        nb = _nb("## Navigation\n\n- Predecesseur : `S01-A.ipynb`")
        assert keys.find_nav_anchor(nb) is None

    def test_navigation_marker_without_link_is_refused(self):
        """Une ligne de navigation sans lien n'est pas une liste de navigation."""
        nb = _nb("**Navigation**\n\n- Predecesseur : `S01-A.ipynb`")
        assert keys.find_nav_anchor(nb) is None


class TestCanonicalGuard:
    """Un donneur non canonique est refuse, jamais reecrit."""

    def test_canonical_notebook_passes(self, tmp_path):
        path = _write(tmp_path, f"{SERIES}/S01-A.ipynb", "**Navigation** : [Index](../README.md)")
        assert keys.writable_reason(path) == ""

    def test_non_canonical_notebook_is_refused(self, tmp_path):
        path = _write(tmp_path, f"{SERIES}/S01-A.ipynb", "**Navigation** : [Index](../README.md)")
        path.write_text(json.dumps(json.loads(path.read_text(encoding="utf-8")), indent=4),
                        encoding="utf-8")
        assert "non canonique" in keys.writable_reason(path)

    def test_donor_without_navigation_is_refused(self, tmp_path):
        path = _write(tmp_path, f"{SERIES}/S01-A.ipynb", "Un texte sans lien.")
        assert "sans cellule de navigation" in keys.writable_reason(path)


# Serie de reference : une chaine de quatre carnets, chacun lie au suivant.
# S01-A est l'ENTREE de la serie (aucun lien entrant) ; S02-B, S03-C et S04-D
# ont un lien entrant et peuvent donc porter le lien d'un donneur.
#
# La chaine est **a sens unique** : un chainage double (chaque carnet renvoie
# au precedent) ne laisse AUCUNE entree -- tous les membres ont un lien
# entrant -- et la serie ne serait plus jugee sur son orphan.
CHAIN = [
    ("S01-A", "**Navigation** : [Index](../README.md) | [Suivant >>](S02-B.ipynb)"),
    ("S02-B", "**Navigation** : [Suivant >>](S03-C.ipynb) | [Index](../README.md)"),
    ("S03-C", "**Navigation** : [Suivant >>](S04-D.ipynb) | [Index](../README.md)"),
    ("S04-D", "**Navigation** : [Index](../README.md)"),
]

# Une orpheline de plus, sans lien : c'est elle qui fait passer la serie au
# seuil de l'organe (`orphan_entry` n'est emis qu'au-dela d'UNE entree).
ISOLEE = ("S05-E", "**Navigation** : [Index](../README.md)")


class TestDonorRules:
    """Le donneur suit l'ordre : jumeau, reciproque, chaine."""

    def test_twin_owns_the_variant_link(self, tmp_path):
        """Un jumeau est prefere : le lien de variante lui APPARTIENT."""
        nbs = _tree(tmp_path, CHAIN + [
            ("S02-B-CSharp!", "**Navigation** : [Index](../README.md)")])
        plan = navplan.build_plan(nbs)
        repair = _by_target(plan)[f"{SERIES}/S02-B-CSharp.ipynb"]
        assert repair["donor"] == f"{SERIES}/S02-B.ipynb"
        assert repair["tier"] == "jumeau"
        assert repair["label"] == "Version C#"

    def test_reciprocal_edge_proves_the_intention(self, tmp_path):
        """Sans jumeau, l'arete existante prouve l'intention : l'arete retour manque."""
        nbs = _tree(tmp_path, CHAIN + [
            ("S05-E", "**Navigation** : [Version Python](S02-B.ipynb)")])
        plan = navplan.build_plan(nbs)
        repair = _by_target(plan)[f"{SERIES}/S05-E.ipynb"]
        assert repair["donor"] == f"{SERIES}/S02-B.ipynb"
        assert repair["tier"] == "reciproque"

    def test_a_mutual_edge_is_not_a_missing_return_edge(self, tmp_path):
        """L'orpheline nomme le donneur ET le donneur la nomme : l'arete retour
        existe deja, l'ecrire encore ajouterait un lien en double."""
        nbs = _tree(tmp_path, [
            ("S01-A", "**Navigation** : [Index](../README.md) | [Suivant >>](S02-B.ipynb)"),
            ("S02-B", "**Navigation** : [Version Python](S05-E.ipynb) | [Index](../README.md)"),
            ("S05-E", "**Navigation** : [Version Python](S02-B.ipynb)"),
        ])
        plan = navplan.build_plan(nbs)
        donors = {(r["target"], r["donor"]) for r in plan["repairs"]}
        assert (f"{SERIES}/S05-E.ipynb", f"{SERIES}/S02-B.ipynb") not in donors

    def test_label_names_the_target_when_the_direction_would_lie(self, tmp_path):
        """Un libelle de chaine vers un voisin non immediat serait faux : le
        libelle nomme alors la cible."""
        nbs = _tree(tmp_path, CHAIN)
        orphan = _write(tmp_path, f"{SERIES}/S06-F.ipynb",
                        "**Navigation** : [Index](../README.md)")
        # S06-F n'est ni le suivant ni le precedent de S02-B dans la serie.
        label = navplan._label(nbs[1], orphan, "chaine", nbs + [orphan])
        assert "Suivant" not in label
        assert "Precedent" not in label
        assert "S06-F" in label

    def test_english_twin_is_labelled_in_english(self, tmp_path):
        nbs = _tree(tmp_path, CHAIN + [
            ("S02-B_en", "**Navigation** : [Index](../README.md)")])
        plan = navplan.build_plan(nbs)
        repair = _by_target(plan)[f"{SERIES}/S02-B_en.ipynb"]
        assert repair["label"] == "English →"

    def test_english_donor_gets_a_neutral_label(self, tmp_path):
        """Le DONNEUR est la version anglaise : la cible est l'ORIGINAL, pas
        une variante de runtime. Un libelle `Version Python` ecrit sur un
        carnet anglais mentirait sur la relation -- le libelle neutre (le nom
        de la cible) est la seule forme honnete, et la seule deja dominante
        au depot (reserve Hermes du 2026-11-29)."""
        en = _write(tmp_path, f"{SERIES}/S02-B_en.ipynb",
                    "**Navigation** : [Index](../README.md)")
        fr = _write(tmp_path, f"{SERIES}/S02-B.ipynb",
                    "**Navigation** : [Index](../README.md)")
        label = navplan._label(en, fr, "jumeau", [en, fr])
        assert label == "S02-B"

    def test_english_donor_to_a_runtime_variant_keeps_the_version_label(self, tmp_path):
        """Le donneur anglais vers une VARIANTE de runtime de sa source : le
        libelle de runtime reste exact (`Version C#`)."""
        en = _write(tmp_path, f"{SERIES}/S02-B_en.ipynb",
                    "**Navigation** : [Index](../README.md)")
        cs = _write(tmp_path, f"{SERIES}/S02-B-CSharp.ipynb",
                    "**Navigation** : [Index](../README.md)",
                    kernel=".net-csharp", language="C#")
        label = navplan._label(en, cs, "jumeau", [en, cs])
        assert label == "Version C#"


class TestLetteredVariant:
    """Le jumeau a LETTRE d'accretion (`SL-01` / `SL-01b`).

    Mesure du 2026-11-29 (`origin/main`) : `SL-01b-LogicalLearning-Lean` se
    declare « jumeau natif » de `SL-01-LogicalLearning-Python` (cellule 0, lue
    firsthand) et lui renvoie deja le lien. Le lien qui manque est donc le
    lien de VARIANTE -- et non un cran de chaine : `SL-01` porte deja son
    cran d'aval (`SL-02`), et `SL-01b` est son jumeau Lean, pas le carnet
    suivant. Ecrire `Suivant >>` dans la ligne de navigation de `SL-01`
    apprendrait au lecteur une FAUSSE succession.
    """

    LETTRED = [
        ("SL-00-Entry-Python",
         "**Navigation** : [Index](../README.md) | [SL-01](SL-01-LogicalLearning-Python.ipynb)"),
        ("SL-01-LogicalLearning-Python",
         "**Navigation** : [Index](../README.md) | [EBL & RBL >>](SL-02-KnowledgeBasedLearning-Python.ipynb)"),
        ("SL-02-KnowledgeBasedLearning-Python",
         "**Navigation** : [Index](../README.md)"),
        ("SL-03-Isolated-Python", "**Navigation** : [Index](../README.md)"),
    ]

    def _series(self, tmp_path):
        nbs = _tree(tmp_path, self.LETTRED)
        lean = _write(
            tmp_path, f"{SERIES}/SL-01b-LogicalLearning-Lean.ipynb",
            "**Navigation** : [SL-01 - Logical Learning](SL-01-LogicalLearning-Python.ipynb)",
            kernel="lean4-wsl", language="lean")
        return nbs + [lean]

    def test_topic_key_ignores_the_accretion_letter(self):
        assert keys.topic_key("SL-01-LogicalLearning") == \
            keys.topic_key("SL-01b-LogicalLearning")

    def test_another_topic_keeps_its_own_key(self):
        assert keys.topic_key("SL-12-DifferentiableLogicGateNetworks") != \
            keys.topic_key("SL-12b-SpectralLogicSynthesis")

    def test_the_lettered_twin_owns_the_variant_link(self, tmp_path):
        nbs = self._series(tmp_path)
        plan = navplan.build_plan(nbs)
        repair = _by_target(plan)[f"{SERIES}/SL-01b-LogicalLearning-Lean.ipynb"]
        assert repair["donor"] == f"{SERIES}/SL-01-LogicalLearning-Python.ipynb"
        assert repair["tier"] == "jumeau"
        assert repair["label"] == "Version Lean"


class TestChaineTier:
    """Le tier `chaine` est le plus expose : ses conditions sont mesurees.

    Mesure du 2026-11-29 sur `origin/main` : les **16** propositions `chaine`
    du plan complet etaient **toutes** fausses. Chacune des conditions
    ci-dessous elimine une famille de ces fausses aretes.

    Le tier `chaine` est verifie **sur les helpers** et non de bout en bout :
    une orpheline purely `chaine` ne nomme aucun membre, sa couverture vaut
    1 (cul-de-sac) et elle est donc toujours la moins precieuse de sa serie
    -- le plan la sacrifie plutot que de la reparer. C'est un fait MESURE,
    pas une commodite de test : l exercising de bout en bout testerait autre
    chose que le tier.
    """

    def test_donor_is_the_immediate_predecessor(self, tmp_path):
        nbs = _tree(tmp_path, CHAIN)
        donor, tier, reason = navplan._chain_donor(nbs[3], [nbs[2]], nbs, set())
        assert donor == nbs[2]
        assert tier == "chaine"

    def test_orphan_without_ordinal_is_refused(self, tmp_path):
        """Sans ordinal, « le plus proche » n'a aucun sens."""
        nbs = _tree(tmp_path, CHAIN + [
            ("Modele-Sans-Ordinal", "**Navigation** : [Index](../README.md)")])
        donor, tier, reason = navplan._chain_donor(nbs[4], nbs[:3], nbs, set())
        assert donor is None
        assert "ordinal" in reason

    def test_generated_artifact_is_refused(self, tmp_path):
        """Un gabarit ou une sortie `-output` n'a pas de place dans un fil."""
        nbs = _tree(tmp_path, CHAIN + [
            ("S05-output", "**Navigation** : [Index](../README.md)")])
        donor, tier, reason = navplan._chain_donor(nbs[4], nbs[:3], nbs, set())
        assert donor is None
        assert "artefact" in reason

    def test_distant_donor_is_not_used(self, tmp_path):
        """Le donneur est le predecesseur IMMEDIAT, pas le membre non-orphelin
        le plus proche : un membre s'intercalant rend le lien faux."""
        nbs = _tree(tmp_path, CHAIN)
        # Pour S04-D, le predecesseur immediat est S03-C ; S01-A est plus loin.
        donor, tier, reason = navplan._chain_donor(nbs[3], [nbs[0]], nbs, set())
        assert donor is None
        assert "predecesseur immediat" in reason

    def test_repaired_predecessor_can_donate(self, tmp_path):
        """Si le predecesseur immediat est lui-meme orpheline mais qu'il a ete
        repare dans ce plan, il peut porter le lien."""
        nbs = _tree(tmp_path, CHAIN)
        donor, tier, reason = navplan._chain_donor(nbs[3], [], nbs, {nbs[2]})
        assert donor == nbs[2]
        assert tier == "chaine"

    def test_donor_with_a_forward_link_is_refused(self, tmp_path):
        """Un donneur qui a deja son cran d'aval ne peut pas en porter un second."""
        nbs = _tree(tmp_path, CHAIN)
        orphan = _write(tmp_path, f"{SERIES}/S05-E.ipynb",
                        "**Navigation** : [Index](../README.md)")
        # S03-C porte deja son cran d'aval (Suivant >> S04-D).
        entry = navplan._propose(nbs[2], orphan, "chaine", nbs)
        assert "lien de chaine" in entry["refused"]


class TestSurvivorAndGuard:
    """L'organe ne signale `orphan_entry` que si la serie a PLUS D'UNE entree.

    Une serie saine en a donc exactement UNE. Reparer TOUTES les orphelines
    ferait tomber la serie a zero entree : l'organe basculerait dans son mode
    « chaine bouclee » et declinerait des `unreachable` / `independent_chain`
    neufs. Le fixeur designe donc une orpheline **survivante** (celle qui
    devient l'entree) et ne la repare pas ; chaque arete est de plus
    **verifiee contre l'organe** avant d'etre retenue.
    """

    def test_two_repairable_orphans_keep_one_entry(self, tmp_path):
        """Deux orphelines reparables : une seule est reparee, l'autre reste
        l'entree. Le survivant est celui qui **atteint** la serie -- c'est
        l'entree, donc il doit la couvrir ; a couverture egale, on sacrifie
        la reparation la moins precieuse."""
        nbs = _tree(tmp_path, [
            # S01-A-CSharp recoit un lien de S02-B : ce n'est donc pas une
            # entree, et il peut porter le lien de variante manquant.
            ("S01-A-CSharp", "**Navigation** : [Index](../README.md)"),
            ("S01-A", "**Navigation** : [Index](../README.md) | [Suivant >>](S02-B.ipynb)"),
            ("S02-B", "**Navigation** : [Suivant >>](S03-C.ipynb) | [Version C#](S01-A-CSharp.ipynb)"),
            ("S03-C", "**Navigation** : [Index](../README.md)"),
            ("S04-D", "**Navigation** : [Index](../README.md)"),
        ])
        plan = navplan.build_plan(nbs)
        assert len(plan["survivors"]) == 1
        # S01-A atteint la serie (couverture 4), S04-D n'atteint rien
        # (couverture 1) : S01-A reste l'entree.
        assert plan["survivors"][0]["survivor"] == f"{SERIES}/S01-A.ipynb"
        targets = _by_target(plan)
        assert f"{SERIES}/S04-D.ipynb" in targets
        assert f"{SERIES}/S01-A.ipynb" not in targets

    def test_no_unreachable_after_apply(self, tmp_path, monkeypatch):
        """Applique le plan : aucune `unreachable` ni `independent_chain` ne
        doit apparaitre (la regression du mode « chaine bouclee »)."""
        nbs = _tree(tmp_path, CHAIN + [
            ("S02-B-CSharp!", "**Navigation** : [Index](../README.md)")])
        monkeypatch.setattr(fix, "_iter_notebooks", lambda *a, **k: nbs)
        fix.main(["--apply", "--series", "Serie"])
        inbound, outbound, series = cnc.build_graph(nbs)
        report = cnc.analyse(inbound, outbound, series)
        assert report["findings"] == []
        # Et l'orpheline n'est plus signalee : une seule entree restante.
        assert [f for f in report["findings"] if f["kind"] == "orphan_entry"] == []

    def test_the_guard_refuses_an_edge_that_disconnects_the_series(self, tmp_path):
        """Une arete qui eloigne la chaine de son entree fait apparaitre une
        `independent_chain` neuve : la garde la refuse, et les orphelines
        restent les entrees de la serie."""
        nbs = _tree(tmp_path, [
            ("S01-Z", "**Navigation** : [Index](../README.md)"),
            ("S02-A", "**Navigation** : [Suivant >>](S03-C.ipynb)"),
            ("S03-C", "**Navigation** : [Index](../README.md)"),
        ])
        plan = navplan.build_plan(nbs)
        # S02-A est l'entree qui ouvre S03-C ; la reparee (donneur S03-C)
        # laisserait la chaine {S02-A, S03-C} hors d'atteinte de l'entree
        # S01-Z : la garde refuse l'arete.
        assert plan["repairs"] == []
        motives = [r.get("reason", r.get("refused", ""))
                   for r in plan["non_reparable"]]
        assert any("independent_chain" in why for why in motives)


class TestRefusals:
    """Un refus est motive et publie ; il n'est jamais muet."""

    def test_donor_without_navigation_is_refused(self, tmp_path):
        nbs = _tree(tmp_path, [
            ("S01-A", "**Navigation** : [Index](../README.md) | [Suivant >>](S02-B.ipynb)"),
            ("S02-B", "Un texte sans lien."),
            ("S03-C", "**Navigation** : [Index](../README.md)"),
        ])
        plan = navplan.build_plan(nbs)
        assert plan["repairs"] == []
        assert plan["non_reparable"]
        reasons = [r.get("reason", r.get("refused", "")) for r in plan["non_reparable"]]
        assert any("navigation" in why for why in reasons)


class TestResidualGuard:
    """Le residu de la garde globale est PUBLIE, et `--apply` le refuse.

    La garde globale peut echouer : apres trois tours, le plan laisse derriere
    lui des findings NEUVS. Rendre ce plan quand meme (et l'appliquer)
    rendrait la garde contournable par epuisement du compteur de tours
    (reserve Hermes du 2026-11-29). Le residu est donc publie dans le plan,
    et `main` refuse d'ecrire tant qu'il n'est pas vide.
    """

    def test_build_plan_publishes_the_residual(self, tmp_path):
        nbs = _tree(tmp_path, CHAIN + [
            ("S02-B-CSharp!", "**Navigation** : [Index](../README.md)")])
        plan = navplan.build_plan(nbs)
        assert "residual" in plan
        assert plan["residual"] == []

    def test_apply_is_refused_when_the_residual_is_not_empty(self, tmp_path,
                                                              monkeypatch):
        nbs = _tree(tmp_path, CHAIN + [
            ("S02-B-CSharp!", "**Navigation** : [Index](../README.md)")])
        donor = tmp_path / f"{SERIES}/S02-B.ipynb"
        before = donor.read_bytes()
        monkeypatch.setattr(fix, "_iter_notebooks", lambda *a, **k: nbs)
        real_build = navplan.build_plan

        def _with_residual(notebooks, series_filter=None):
            plan = real_build(notebooks, series_filter=series_filter)
            plan["residual"] = ["unreachable [1]"]
            return plan

        monkeypatch.setattr(fix, "build_plan", _with_residual)
        assert fix.main(["--apply", "--series", "Serie"]) == 3
        # Aucune ecriture : le carnet donneur est byte-identique.
        assert donor.read_bytes() == before


class TestApply:
    """L'ecriture est chirurgicale : UNE ligne changee, et l'orpheline disparait."""

    def test_one_line_changes_and_orphan_disappears(self, tmp_path, monkeypatch):
        nbs = _tree(tmp_path, CHAIN + [
            ("S02-B-CSharp!", "**Navigation** : [Index](../README.md)")])
        donor = tmp_path / f"{SERIES}/S02-B.ipynb"
        before = donor.read_text(encoding="utf-8")
        monkeypatch.setattr(fix, "_iter_notebooks", lambda *a, **k: nbs)
        fix.main(["--apply", "--series", "Serie"])

        after = donor.read_text(encoding="utf-8")
        before_lines = before.splitlines()
        after_lines = after.splitlines()
        assert len(before_lines) == len(after_lines)
        diff = [i for i, (a, b) in enumerate(zip(before_lines, after_lines)) if a != b]
        assert len(diff) == 1
        assert "Version C#" in after_lines[diff[0]]
        # Le carnet reste canonique apres reecriture.
        raw = donor.read_bytes()
        assert keys._canonical(raw, json.loads(raw.decode("utf-8")))

        # Et les orphelines ont disparu de la vue de l'organe.
        inbound, outbound, series = cnc.build_graph(nbs)
        report = cnc.analyse(inbound, outbound, series)
        assert [f for f in report["findings"] if f["kind"] == "orphan_entry"] == []

    def test_no_code_cell_is_touched(self, tmp_path, monkeypatch):
        """Une edition markdown-only ne rend pas de re-execution C.2 due."""
        nbs = _tree(tmp_path, CHAIN + [
            ("S02-B-CSharp!", "**Navigation** : [Index](../README.md)")])
        monkeypatch.setattr(fix, "_iter_notebooks", lambda *a, **k: nbs)
        fix.main(["--apply", "--series", "Serie"])
        nb = json.loads((tmp_path / f"{SERIES}/S02-B.ipynb").read_text(encoding="utf-8"))
        code = [c for c in nb["cells"] if c["cell_type"] == "code"][0]
        assert code["source"] == ["print('x')\n"]
        assert code["execution_count"] == 1

    def test_scan_writes_nothing(self, tmp_path, monkeypatch):
        nbs = _tree(tmp_path, CHAIN + [
            ("S02-B-CSharp!", "**Navigation** : [Index](../README.md)")])
        donor = tmp_path / f"{SERIES}/S02-B.ipynb"
        before = donor.read_bytes()
        monkeypatch.setattr(fix, "_iter_notebooks", lambda *a, **k: nbs)
        assert fix.main(["--scan", "--series", "Serie"]) == 0
        assert donor.read_bytes() == before


class TestArtifactFilter:
    """Le plan et la verification apres ecriture partagent le perimetre du
    controle : les artefacts generes ne sont pas des crans de chaine (#33215).

    Sans le filtre, un artefact dans le dossier gonfle la serie et fait
    passer une entree unique au seuil de l'organe (deux membres sans
    arete entrante) : le plan refusait alors des cas que le controle
    ne signale pas. Le filtre ne doit pas avaler les vraies orphelines.
    """

    def test_single_entry_with_artifact_is_not_an_orphan(self, tmp_path):
        """L'entree unique (S01-A -> S02-B) reste seule apres filtrage :
        l'artefact, sans lien entrant, ne doit pas devenir une deuxieme
        entree et faire basculer la serie au seuil de l'organe."""
        nbs = _tree(tmp_path, [
            ("S01-A", "**Navigation** : [Index](../README.md) | [Suivant >>](S02-B.ipynb)"),
            ("S02-B", "**Navigation** : [Index](../README.md)"),
            ("S01-A-output-Python", "**Navigation** : [Index](../README.md)"),
        ])
        assert navplan.build_plan(nbs)["orphans"] == []
        assert fix._verify(nbs)["orphans_after"] == 0

    def test_real_orphans_survive_the_filter(self, tmp_path):
        """Controle negatif : S03-C, entree reelle sans lien entrant, reste
        signalee ; seul l'artefact est ecarte du decompte."""
        nbs = _tree(tmp_path, [
            ("S01-A", "**Navigation** : [Index](../README.md) | [Suivant >>](S02-B.ipynb)"),
            ("S02-B", "**Navigation** : [Index](../README.md)"),
            ("S03-C", "**Navigation** : [Index](../README.md)"),
            ("S03-C-output-Python", "**Navigation** : [Index](../README.md)"),
        ])
        plan = navplan.build_plan(nbs)
        assert sorted(plan["orphans"]) == [
            f"{SERIES}/S01-A.ipynb", f"{SERIES}/S03-C.ipynb"]
        assert fix._verify(nbs)["orphans_after"] == 2
