"""Tests de la COUPE DE DECISION des verdicts de la famille Wolfram
(#26364, tranche T7).

`scripts/hashlife/k_trajectory.py` faisait, dans `wolfram_verdict`,
`wolfram_cross_verdict`, `wolfram_class_verdict` et
`wolfram_4classes_cross_verdict`, la CONFRONTATION de ses MESURES : le
verdict de chaque trajectoire, le verdict final cross-regles, le verdict de
chaque classe et le verdict final cross-classes.

Cette confrontation vit desormais dans
`scripts/ci/k_trajectory_wolfram_verdict.py`, un module PUR : ni reseau,
ni disque, ni horloge, ni journal, ni import de l'organe, ni numpy. Ces
tests verrouillent : la PURETE du module (ARBRE SYNTAXTIQUE), chaque
VERDICT et ses messages au mot pres, la GARDE D'ECHELLE (SATURATED), les
CAS DEGENERES, le VERDICT PUBLIE dans les JSON commites (mesure reelle a
n_cells = 1024) et le RACCORD de lorgane -- compare a un TEMOIN qui rejoue,
ici, l'implementation d'avant l'extraction.

Run: python -m pytest scripts/tests/test_k_trajectory_wolfram_verdict.py
"""
from __future__ import annotations

import ast
import json
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
CI_DIR = REPO_ROOT / "scripts" / "ci"
HASHLIFE_DIR = REPO_ROOT / "scripts" / "hashlife"
MODULE_PATH = CI_DIR / "k_trajectory_wolfram_verdict.py"
ORGAN_PATH = HASHLIFE_DIR / "k_trajectory.py"
JSON_WOLFRAM = HASHLIFE_DIR / "wolfram_results.json"
JSON_4CLASSES = HASHLIFE_DIR / "wolfram_cross_classes_results.json"

for _chemin in (HASHLIFE_DIR, CI_DIR):
    if str(_chemin) not in sys.path:
        sys.path.insert(0, str(_chemin))

import k_trajectory_wolfram_verdict as wolfram_decision  # noqa: E402

#: Les libelles de verdict que la famille Wolfram publie, et qui ne doivent
#: PLUS se trouver dans l'organe (les autres familles -- KSF, blocks, seeds
#: -- gardent leurs propres libelles).
LIBELLES_MOVES = {
    "WOLFRAM-CHAOTIC-INCOMPRESSIBLE",
    "WOLFRAM-CHAOTIC-COMPRESSIBLE",
    "WOLFRAM-TURING-STRUCTURED-COMPRESSIBLE",
    "WOLFRAM-TURING-INCOMPRESSIBLE",
    "WOLFRAM-WEAK",
    "WOLFRAM-CROSS-DIMENSION-CONFIRMED",
    "WOLFRAM-CROSS-DIMENSION-REFUTED",
    "WOLFRAM-CROSS-DIMENSION-PARTIAL",
    "WOLFRAM-CROSS-DIMENSION-INCONCLUSIVE",
    "WOLFRAM-COLLAPSED",
    "WOLFRAM-WEAK-COLLAPSE",
    "WOLFRAM-ENTRENED",
    "WOLFRAM-4CLASSES-ALL-EXPECTED",
    "WOLFRAM-4CLASSES-I/II-INVERSE",
    "WOLFRAM-4CLASSES-III/IV-INVERSE",
    "WOLFRAM-4CLASSES-PARTIAL",
    "WOLFRAM-4CLASSES-INDETERMINATE",
    "WOLFRAM-4CLASSES-SATURATED",
}

#: Les messages publies, ecrits ici comme le module les rend -- le texte
#: d'un verdict est une DONNEE : il ne se reformate pas.
MSG_CHAOS_INCOMPRESSIBLE = (
    "WOLFRAM-CHAOTIC-INCOMPRESSIBLE (frac {frac:.3f} >= 0.98 -- le chaos "
    "classe III porte une entropie proche du maximum : aucune fenetre ne "
    "compresse ; le collapse LZ observe sur la soupe 2-D ne transfere pas au 1-D)"
)
MSG_CHAOS_COMPRESSIBLE = (
    "WOLFRAM-CHAOTIC-COMPRESSIBLE (frac {frac:.3f} <= 0.70 -- collapse LZ "
    "du chaos, discriminant soupe)"
)
MSG_WEAK = "WOLFRAM-WEAK (frac {frac:.3f} in (0.70, 0.98))"
MSG_TURING_STRUCTURED = (
    "WOLFRAM-TURING-STRUCTURED-COMPRESSIBLE (frac {frac:.3f} <= 0.70 -- la "
    "structure emergente de Rule 110 (fond periodique + particules) est "
    "reguliere, donc LZ-compressible ; l'instrument mesure la regularite, "
    "pas la Turing-completude)"
)
MSG_TURING_INCOMPRESSIBLE = (
    "WOLFRAM-TURING-INCOMPRESSIBLE (frac {frac:.3f} >= 0.98 -- "
    "auto-entretien LZ-confirme)"
)
MSG_FENETRE_UNIQUE = "INCONCLUSIVE (insufficient data points)"
MSG_SATURE_1D = (
    "WOLFRAM-SATURATED (n_cells={n_cells} : {content_bytes} octets/etat sous le "
    "plancher de cadrage zlib ~11 octets/fenetre ; Rule 30 et Rule 110 y sont "
    "identiques a l'octet pres, ratio {ratio:.3f} non concluant ; "
    "n_cells >= 512 requis)"
)
MSG_SATURE_CLASSES = (
    "WOLFRAM-SATURATED (n_cells={n_cells} < {min_n_cells} : la fenetre "
    "packee est sous le plancher de cadrage zlib, ratio {ratio:.3f} mesure le "
    "cadrage, pas le contenu)"
)
MSG_COLLAPSED = "WOLFRAM-COLLAPSED (ratio {ratio:.3f} < {fragile})"
MSG_WEAK_COLLAPSE = (
    "WOLFRAM-WEAK-COLLAPSE (ratio {ratio:.3f} in [{fragile},{entrened}))"
)
MSG_ENTRENED = "WOLFRAM-ENTRENED (ratio {ratio:.3f} >= {entrened})"
MSG_CLASS_CONFIRMED = "CLASS-{etiquette}-CONFIRMED ({brut})"
MSG_CLASS_REFUTED_COLLAPSE = (
    "CLASS-{etiquette}-REFUTED ({brut} -- {nom_classe} doit collapse sous LZ)"
)
MSG_CLASS_REFUTED_ENTROPIE = (
    "CLASS-{etiquette}-REFUTED ({brut} -- {nom_classe} doit avoir entropie "
    "partielle)"
)


def _mesure(
    trajectory: str,
    n: int,
    k: int,
    *,
    n_cells: int | None = None,
    raw: int | None = None,
) -> dict:
    """Une mesure brute, comme l'organe en publie une par fenetre."""
    mesure = {"trajectory": trajectory, "n": n, "W": 1 << n, "k_trajectory": k}
    if n_cells is not None:
        mesure["n_cells"] = n_cells
    if raw is not None:
        mesure["raw_packed_bytes"] = raw
    return mesure


def _couple(
    trajectory: str,
    k_first: int,
    k_last: int,
    *,
    n_cells: int | None = 1024,
    raw: int | None = 131072,
) -> list[dict]:
    """Deux fenetres d'une trajectoire : la plus petite et la plus grande."""
    return [
        _mesure(trajectory, 0, k_first, n_cells=n_cells, raw=raw),
        _mesure(trajectory, 6, k_last, n_cells=n_cells, raw=raw),
    ]


def _json(path: Path) -> dict:
    return json.loads(path.read_text(encoding="utf-8"))


def _organe():
    """L'organe, importe depuis le dossier hashlife."""
    import k_trajectory

    return k_trajectory


#: Les noms canoniques des trajectoires du corpus 4 classes.
R30 = "wolfram_R30_n1024_seed33"
R110 = "wolfram_R110_n1024_seed33"
R0 = "wolfram_R0_n1024_seed33"
R4 = "wolfram_R4_n1024_seed33"

#: Les CAS du verdict par trajectoire.
CAS_VERDICT = [
    pytest.param(R30, _couple(R30, 142336, 131248),
                 MSG_CHAOS_INCOMPRESSIBLE.format(frac=1.001),
                 id="chaos-incompressible"),
    pytest.param(R30, _couple(R30, 142336, 65536),
                 MSG_CHAOS_COMPRESSIBLE.format(frac=0.5),
                 id="chaos-compressible"),
    pytest.param(R30, _couple(R30, 142336, 100000),
                 MSG_WEAK.format(frac=0.763), id="chaos-intermediaire"),
    pytest.param(R110, _couple(R110, 98439, 56204),
                 MSG_TURING_STRUCTURED.format(frac=0.429),
                 id="turing-compressible"),
    pytest.param(R110, _couple(R110, 98439, 131248),
                 MSG_TURING_INCOMPRESSIBLE.format(frac=1.001),
                 id="turing-incompressible"),
    pytest.param(R110, _couple(R110, 98439, 100000),
                 MSG_WEAK.format(frac=0.763), id="turing-intermediaire"),
    pytest.param("wolfram_R90_n1024_seed33",
                 _couple("wolfram_R90_n1024_seed33", 142336, 100000),
                 "INCONCLUSIVE (regle inconnue, frac 0.763)", id="regle-inconnue"),
    pytest.param(R30, [_mesure(R30, 0, 1024, n_cells=1024, raw=131072)],
                 MSG_FENETRE_UNIQUE, id="fenetre-unique"),
    pytest.param(R30, _couple(R30, 1024, 1000, n_cells=None, raw=None),
                 "INCONCLUSIVE (metadonnees de cadrage absentes, ratio 0.977)",
                 id="metadonnees-absentes"),
    pytest.param(R30, _couple(R30, 1024, 1000, n_cells=1024, raw=0),
                 "INCONCLUSIVE (metadonnees de cadrage absentes, ratio 0.977)",
                 id="metadonnees-a-zero"),
    pytest.param("wolfram_R30_n64_seed33",
                 _couple("wolfram_R30_n64_seed33", 1026, 523, n_cells=64, raw=512),
                 MSG_SATURE_1D.format(n_cells=64, content_bytes=8, ratio=0.510),
                 id="sous-le-plancher"),
    pytest.param(R30, _couple(R30, 0, 1000),
                 MSG_CHAOS_COMPRESSIBLE.format(frac=0.008), id="k-premier-nul"),
]

#: Les CAS du verdict par classe.
CAS_CLASS_VERDICT = [
    pytest.param(R0, _couple(R0, 12415, 661),
                 MSG_CLASS_CONFIRMED.format(
                     etiquette="I",
                     brut=MSG_COLLAPSED.format(ratio=0.053, fragile=0.7)),
                 id="classe-I-collapse"),
    pytest.param(R4, _couple(R4, 114715, 2668),
                 MSG_CLASS_CONFIRMED.format(
                     etiquette="II",
                     brut=MSG_COLLAPSED.format(ratio=0.023, fragile=0.7)),
                 id="classe-II-collapse"),
    pytest.param(R30, _couple(R30, 142336, 131248),
                 MSG_CLASS_CONFIRMED.format(
                     etiquette="III",
                     brut=MSG_WEAK_COLLAPSE.format(ratio=0.922, fragile=0.7, entrened=0.95)),
                 id="classe-III-pas-de-collapse"),
    pytest.param(R110, _couple(R110, 98439, 56204),
                 MSG_CLASS_REFUTED_ENTROPIE.format(
                     etiquette="IV", nom_classe="Turing-complet",
                     brut=MSG_COLLAPSED.format(ratio=0.571, fragile=0.7)),
                 id="classe-IV-collapse"),
    pytest.param(R0, _couple(R0, 1000, 1000),
                 MSG_CLASS_REFUTED_COLLAPSE.format(
                     etiquette="I", nom_classe="uniforme",
                     brut=MSG_ENTRENED.format(ratio=1.000, entrened=0.95)),
                 id="classe-I-pas-de-collapse"),
    pytest.param(R4, _couple(R4, 1000, 1000),
                 MSG_CLASS_REFUTED_COLLAPSE.format(
                     etiquette="II", nom_classe="periodique",
                     brut=MSG_ENTRENED.format(ratio=1.000, entrened=0.95)),
                 id="classe-II-pas-de-collapse"),
    pytest.param(R30, _couple(R30, 1000, 100),
                 MSG_CLASS_REFUTED_ENTROPIE.format(
                     etiquette="III", nom_classe="chaotique",
                     brut=MSG_COLLAPSED.format(ratio=0.100, fragile=0.7)),
                 id="classe-III-collapse"),
    pytest.param("wolfram_R90_n1024_seed33",
                 _couple("wolfram_R90_n1024_seed33", 1000, 1000),
                 "INCONCLUSIVE (regle 90 hors 4 classes, ratio 1.000)",
                 id="regle-hors-nomenclature"),
    pytest.param("trajectoire_sans_regle",
                 _couple("trajectoire_sans_regle", 1000, 1000),
                 "INCONCLUSIVE (parse fail, ratio 1.000)", id="nom-illisible"),
    pytest.param("wolfram_R30_sans_taille",
                 _couple("wolfram_R30_sans_taille", 1000, 100),
                 MSG_CLASS_REFUTED_ENTROPIE.format(
                     etiquette="III", nom_classe="chaotique",
                     brut=MSG_COLLAPSED.format(ratio=0.100, fragile=0.7)),
                 id="nom-sans-taille"),
    pytest.param("wolfram_R30_n64_seed33",
                 _couple("wolfram_R30_n64_seed33", 1026, 523, n_cells=64, raw=512),
                 MSG_SATURE_CLASSES.format(n_cells=64, min_n_cells=512, ratio=0.510),
                 id="sous-le-plancher"),
    pytest.param(R30, [_mesure(R30, 0, 1024)], MSG_FENETRE_UNIQUE,
                 id="fenetre-unique"),
]

#: Les CAS du verdict final cross-regles.
CAS_CROSS_VERDICT = [
    pytest.param(
        {"R30": "WOLFRAM-CHAOTIC-INCOMPRESSIBLE (x)",
         "R110": "WOLFRAM-TURING-STRUCTURED-COMPRESSIBLE (x)"},
        "WOLFRAM-CROSS-DIMENSION-REFUTED", id="direction-inversee"),
    pytest.param(
        {"R30": "WOLFRAM-CHAOTIC-COMPRESSIBLE (x)",
         "R110": "WOLFRAM-TURING-INCOMPRESSIBLE (x)"},
        "WOLFRAM-CROSS-DIMENSION-CONFIRMED", id="direction-attendue"),
    pytest.param(
        {"R30": "WOLFRAM-CHAOTIC-COMPRESSIBLE (x)", "R110": "WOLFRAM-WEAK (x)"},
        "WOLFRAM-CROSS-DIMENSION-PARTIAL", id="une-seule-regle-discriminante"),
    pytest.param(
        {"R30": "WOLFRAM-SATURATED (x)",
         "R110": "WOLFRAM-TURING-STRUCTURED-COMPRESSIBLE (x)"},
        "WOLFRAM-CROSS-DIMENSION-INCONCLUSIVE", id="mesure-saturee"),
    pytest.param(
        {"R30": "WOLFRAM-WEAK (x)", "R110": "WOLFRAM-WEAK (x)"},
        "WOLFRAM-CROSS-DIMENSION-INCONCLUSIVE", id="aucune-regle-discriminante"),
    pytest.param({}, "WOLFRAM-CROSS-DIMENSION-INCONCLUSIVE", id="verdict-vide"),
]

#: Les CAS du verdict final cross-classes.
CAS_CROSS_CLASSES = [
    pytest.param(
        {R0: "CLASS-I-CONFIRMED (x)", R4: "CLASS-II-CONFIRMED (x)",
         R30: "CLASS-III-CONFIRMED (x)", R110: "CLASS-IV-CONFIRMED (x)"},
        "WOLFRAM-4CLASSES-ALL-EXPECTED (4/4 classes confirment)",
        id="toutes-confirment"),
    pytest.param(
        {R0: "CLASS-I-CONFIRMED (x)", R4: "CLASS-II-CONFIRMED (x)",
         R30: "CLASS-III-CONFIRMED (x)", R110: "CLASS-IV-REFUTED (x)"},
        "WOLFRAM-4CLASSES-III/IV-INVERSE (1/4 contredisent -- faux negatif sur entropie)",
        id="classe-III-IV-refutee"),
    pytest.param(
        {R0: "CLASS-I-REFUTED (x)", R4: "CLASS-II-CONFIRMED (x)",
         R30: "CLASS-III-CONFIRMED (x)", R110: "CLASS-IV-CONFIRMED (x)"},
        "WOLFRAM-4CLASSES-I/II-INVERSE (1/4 contredisent -- faux positif sur structure simple)",
        id="classe-I-II-refutee"),
    pytest.param(
        {R0: "CLASS-I-REFUTED (x)", R30: "CLASS-III-REFUTED (x)"},
        "WOLFRAM-4CLASSES-PARTIAL (0 confirm / 2 refute)",
        id="refutations-melangees"),
    pytest.param(
        {R30: "INCONCLUSIVE (insufficient data points)"},
        "WOLFRAM-4CLASSES-INDETERMINATE (donnees insuffisantes)",
        id="donnees-insuffisantes"),
    pytest.param({}, "WOLFRAM-4CLASSES-INDETERMINATE (donnees insuffisantes)",
                 id="verdict-vide"),
    pytest.param(
        {"wolfram_R0_n64_seed33": "WOLFRAM-SATURATED (x)",
         "wolfram_R4_n64_seed33": "WOLFRAM-SATURATED (x)",
         "wolfram_R30_n64_seed33": "WOLFRAM-SATURATED (x)",
         "wolfram_R110_n64_seed33": "WOLFRAM-SATURATED (x)"},
        "WOLFRAM-4CLASSES-SATURATED (4/4 classes sous le plancher de cadrage "
        "zlib -- aucune classification n'y est concluante)",
        id="toutes-saturees"),
]


# ---------------------------------------------------------------------------
# La PURETE du module
# ---------------------------------------------------------------------------

class TestPureteDuModule:
    """Le module ne parle a PERSONNE : il est lisible hors ligne."""

    def test_le_module_n_importe_rien_d_interdit(self):
        """Aucun import de l'organe, de numpy, ni d'un acces au monde."""
        arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
        modules_interdits = {
            "numpy", "k_trajectory", "ict", "os", "sys", "shutil", "pathlib",
            "time", "datetime", "subprocess", "urllib", "requests", "socket",
            "tempfile", "importlib", "pickle", "ctypes", "argparse", "json",
        }
        for noeud in ast.walk(arbre):
            if isinstance(noeud, ast.Import):
                for alias in noeud.names:
                    assert alias.name.split(".")[0] not in modules_interdits, (
                        f"le module de decision n'importe pas {alias.name}"
                    )
            elif isinstance(noeud, ast.ImportFrom):
                racine = (noeud.module or "").split(".")[0]
                assert racine not in modules_interdits, (
                    f"le module de decision n'importe pas {noeud.module}"
                )

    def test_le_module_n_appelle_ni_le_monde_ni_le_journal(self):
        """Ni lecture, ni ecriture, ni horloge, ni sortie standard, ni code
        de sortie : un module propose, il ne fait pas autorite."""
        arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
        appels_interdits = {
            "print", "open", "read_text", "write_text", "sleep", "input",
            "exec", "eval", "compile", "__import__", "now", "utcnow",
            "time", "monotonic", "getcwd", "mkdir", "system", "popen",
            "exit", "quit", "sys.exit",
        }
        for noeud in ast.walk(arbre):
            if isinstance(noeud, ast.Call):
                nom = ast.unparse(noeud.func)
                assert nom not in appels_interdits, (
                    f"le module de decision n'appelle pas {nom}()"
                )

    def test_le_module_ne_depend_d_aucun_module_du_depot(self):
        """Le module n'importe que le typage, jamais un module du depot."""
        arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
        imports = set()
        for noeud in ast.walk(arbre):
            if isinstance(noeud, ast.Import):
                imports.update(a.name for a in noeud.names)
            elif isinstance(noeud, ast.ImportFrom):
                imports.add(noeud.module or "")
        assert imports == {"__future__", "typing"}, (
            f"le module de decision n'importe que le typage : {imports}"
        )

    def test_le_module_expose_les_seuils_de_decision(self):
        """Les seuils sont PUBLIES par le module : la decision, pas l'organe."""
        assert wolfram_decision.MIN_N_CELLS == 512
        assert wolfram_decision.FRAC_COMPRESSIBLE == 0.70
        assert wolfram_decision.FRAC_INCOMPRESSIBLE == 0.98
        assert wolfram_decision.FRAGILE == 0.7
        assert wolfram_decision.ENTRENED == 0.95

    def test_le_module_expose_la_table_des_classes(self):
        """La table des classes canoniques est PUBLIEE par le module."""
        assert wolfram_decision.CLASS_MAP == {
            0: ("I", "uniforme"),
            4: ("II", "periodique"),
            30: ("III", "chaotique"),
            110: ("IV", "Turing-complet"),
        }

    def test_le_module_expose_les_quatre_verdicts(self):
        """La surface de decision est NOMMEE : quatre verdicts, rien de plus."""
        for nom in ("verdict", "cross_verdict", "class_verdict",
                    "four_classes_cross_verdict"):
            assert callable(getattr(wolfram_decision, nom)), (
                f"le module n'expose pas {nom}()"
            )


# ---------------------------------------------------------------------------
# Les VERDICTS
# ---------------------------------------------------------------------------

class TestVerdictParTrajectoire:
    """Chaque trajectoire a un verdict, et un seul."""

    @pytest.mark.parametrize("nom,mesures,attendu", CAS_VERDICT)
    def test_le_verdict_par_trajectoire(self, nom, mesures, attendu):
        """Chaque cas rend UN verdict : corpus mesure, regle hors
        nomenclature, fenetre unique, metadonnees absentes, zone saturee."""
        assert wolfram_decision.verdict(mesures) == {nom: attendu}

    def test_un_paysage_vide_donne_un_verdict_vide(self):
        assert wolfram_decision.verdict([]) == {}

    def test_le_verdict_suit_l_ordre_des_trajectoires(self):
        """Le verdict est publie dans l'ordre du paysage : une donnee."""
        mesures = _couple(R110, 98439, 56204) + _couple(R30, 142336, 131248)
        assert list(wolfram_decision.verdict(mesures)) == [R110, R30]


class TestVerdictCrossRegles:
    """La direction de la discrimination entre Rule 30 et Rule 110."""

    @pytest.mark.parametrize("wv,attendu", CAS_CROSS_VERDICT)
    def test_le_verdict_cross_regles(self, wv, attendu):
        """La direction mesuree (inversee) donne REFUTED ; la direction
        attendue donne CONFIRMED ; une zone saturee ne conclut rien."""
        assert wolfram_decision.cross_verdict(wv) == attendu


class TestVerdictParClasse:
    """La calibration des quatre classes canoniques sur le ratio LZ."""

    @pytest.mark.parametrize("nom,mesures,attendu", CAS_CLASS_VERDICT)
    def test_le_verdict_par_classe(self, nom, mesures, attendu):
        """Chaque cas rend UN verdict : les quatre classes, la regle hors
        nomenclature, le nom illisible, la zone saturee, la fenetre unique."""
        assert wolfram_decision.class_verdict(mesures) == {nom: attendu}


class TestVerdictCrossClasses:
    """L'accord ou le desaccord entre les classes attendues et mesurees."""

    @pytest.mark.parametrize("cv,attendu", CAS_CROSS_CLASSES)
    def test_le_verdict_cross_classes(self, cv, attendu):
        """ALL-EXPECTED, I/II-INVERSE, III/IV-INVERSE, PARTIAL,
        INDETERMINATE et SATURATED : chaque forme de verdict."""
        assert wolfram_decision.four_classes_cross_verdict(cv) == attendu


# ---------------------------------------------------------------------------
# Les VERDICTS PUBLIES dans les JSON commites
# ---------------------------------------------------------------------------

class TestVerdictPublieDansLesJsonCommittes:
    """Le verdict publie dans le depot est celui que le module refait."""

    def test_le_verdict_par_regle_est_celui_publie(self):
        """Le corpus REEL a n_cells = 1024 donne les verdicts publies."""
        commite = _json(JSON_WOLFRAM)
        v = wolfram_decision.verdict(commite["results"])
        assert (
            json.dumps(v, ensure_ascii=False)
            == json.dumps(commite["per_rule_verdicts"], ensure_ascii=False)
        )

    def test_le_verdict_cross_regles_est_celui_publie(self):
        commite = _json(JSON_WOLFRAM)
        v = wolfram_decision.verdict(commite["results"])
        assert wolfram_decision.cross_verdict(v) == commite["cross_verdict"]
        assert commite["cross_verdict"] == "WOLFRAM-CROSS-DIMENSION-REFUTED"

    def test_le_verdict_par_classe_est_celui_publie(self):
        """Le corpus REEL des quatre classes donne les verdicts publies."""
        commite = _json(JSON_4CLASSES)
        v = wolfram_decision.class_verdict(commite["results"])
        assert (
            json.dumps(v, ensure_ascii=False)
            == json.dumps(commite["per_class_verdicts"], ensure_ascii=False)
        )

    def test_le_verdict_cross_classes_est_celui_publie(self):
        commite = _json(JSON_4CLASSES)
        v = wolfram_decision.class_verdict(commite["results"])
        assert (
            wolfram_decision.four_classes_cross_verdict(v)
            == commite["cross_classes_verdict"]
        )

    def test_la_table_des_classes_publiee_est_celle_du_module(self):
        commite = _json(JSON_4CLASSES)
        publiee = {int(k): tuple(v) for k, v in commite["class_map"].items()}
        assert publiee == wolfram_decision.CLASS_MAP


# ---------------------------------------------------------------------------
# Le RACCORD avec l'organe
# ---------------------------------------------------------------------------

class TestRaccordAvecLOrgane:
    """L'organe appelle le module, et la decision n'y est plus."""

    def test_l_organe_appelle_le_module_de_decision(self):
        """Le module n'est pas un parallel : l'organe l'appelle."""
        source = ORGAN_PATH.read_text(encoding="utf-8")
        assert "import k_trajectory_wolfram_verdict as wolfram_decision" in source
        assert "wolfram_verdict = wolfram_decision.verdict" in source

    def test_les_alias_de_l_organe_sont_ceux_du_module(self):
        """Les quatre noms historiques de l'organe sont des POINTEURS vers
        le module pur -- l'organe n'a pas de decision qui lui soit propre."""
        organe = _organe()
        assert organe.wolfram_verdict is wolfram_decision.verdict
        assert organe.wolfram_cross_verdict is wolfram_decision.cross_verdict
        assert organe.wolfram_class_verdict is wolfram_decision.class_verdict
        assert (
            organe.wolfram_4classes_cross_verdict
            is wolfram_decision.four_classes_cross_verdict
        )

    def test_les_constantes_partagees_vautent_le_meme(self):
        """Le plancher d'echelle et la table des classes ont UNE source de
        verite : le module. L'organe les relit, il ne les redemande pas."""
        organe = _organe()
        assert organe.WOLFRAM_MIN_N_CELLS == wolfram_decision.MIN_N_CELLS
        assert organe.WOLFRAM_CLASS_MAP == wolfram_decision.CLASS_MAP

    def test_la_decision_n_est_plus_dans_l_organe(self):
        """Les libelles de verdict ont QUITTE l'organe : il ne decide plus.

        Le controle est fait sur l'ARBRE SYNTAXTIQUE (les constantes de
        chaine), pas sur le texte : la docstring peut nommer les verdicts
        que l'organe ne produit plus. Les AUTRES familles (KSF, blocks,
        seeds) gardent leurs propres libelles.
        """
        arbre = ast.parse(ORGAN_PATH.read_text(encoding="utf-8"))
        trouves = sorted({
            noeud.value
            for noeud in ast.walk(arbre)
            if isinstance(noeud, ast.Constant)
            and isinstance(noeud.value, str)
            and noeud.value in LIBELLES_MOVES
        })
        assert not trouves, (
            f"la decision est encore dans l'organe : {trouves}"
        )

    def test_la_mesure_est_restee_dans_l_organe(self):
        """L'organe garde la mesure : zlib, numpy et les trajectoires."""
        source = ORGAN_PATH.read_text(encoding="utf-8")
        assert "lz_compressed_length(" in source
        assert "measure_wolfram_trajectory(" in source
        assert "measure_wolfram_4classes(" in source

    def test_l_organe_et_le_module_donnent_le_meme_verdict(self):
        """Sur les corpus REELS, l'organe (qui delegue) et le module
        donnent le meme verdict, au mot et a la virgule pres."""
        commite = _json(JSON_WOLFRAM)
        organe = _organe()
        assert (
            json.dumps(organe.wolfram_verdict(commite["results"]), ensure_ascii=False)
            == json.dumps(wolfram_decision.verdict(commite["results"]),
                         ensure_ascii=False)
        )
        commite4 = _json(JSON_4CLASSES)
        assert (
            json.dumps(organe.wolfram_class_verdict(commite4["results"]),
                       ensure_ascii=False)
            == json.dumps(wolfram_decision.class_verdict(commite4["results"]),
                         ensure_ascii=False)
        )


# ---------------------------------------------------------------------------
# Le TEMOIN : le verdict de l'organe d'AVANT, recalcule ici
# ---------------------------------------------------------------------------

#: Les seuils, reditS par le temoin : il ne lit pas les constantes du
#: module (un temoin qui lit la decision du module n'en est pas un).
SEUIL_FRAC_COMPRESSIBLE = 0.70
SEUIL_FRAC_INCOMPRESSIBLE = 0.98
SEUIL_FRAGILE = 0.7
SEUIL_ENTRENED = 0.95
SEUIL_N_CELLS = 512
CLASSES = {
    0: ("I", "uniforme"),
    4: ("II", "periodique"),
    30: ("III", "chaotique"),
    110: ("IV", "Turing-complet"),
}


def _temoin_fenetres(
    results: list[dict],
) -> list[tuple[str, dict, dict, int]]:
    """Les fenetres premiere et derniere de chaque trajectoire.

    Le temoin ne TRIE pas la liste des mesures : il cherche le `n` minimal
    et le `n` maximal, puis prend la PREMIERE et la DERNIERE occurrence
    correspondante -- une autre route vers le meme choix que le tri du
    module. Le nombre de fenetres est rendu avec : une trajectoire mesuree
    une seule fois n'a pas de ratio.
    """
    groupes: dict[str, list[dict]] = {}
    for mesure in results:
        groupes.setdefault(mesure["trajectory"], []).append(mesure)
    fenetres = []
    for nom, mesures in groupes.items():
        n_min = min(m["n"] for m in mesures)
        n_max = max(m["n"] for m in mesures)
        premiere = next(m for m in mesures if m["n"] == n_min)
        derniere = [m for m in mesures if m["n"] == n_max][-1]
        fenetres.append((nom, premiere, derniere, len(mesures)))
    return fenetres


def _temoin_verdict(results: list[dict]) -> dict[str, str]:
    """Ce que l'ORGANE publiait AVANT l'extraction, recalcule ICI.

    Le calcul est repris de la fonction que l'organe portait lui-meme avant
    le deplacement : la fraction de compression a la fenetre maximale, la
    garde d'echelle sous 512 cellules, les quatre classes de verdict et
    leurs messages. Il est ecrit ici **independamment** du module : c'est
    un TEMOIN, pas un miroir.
    """
    verdicts: dict[str, str] = {}
    for nom, premiere, derniere, nb in _temoin_fenetres(results):
        if nb < 2:
            verdicts[nom] = "INCONCLUSIVE (insufficient data points)"
            continue
        k_premier = premiere["k_trajectory"]
        k_dernier = derniere["k_trajectory"]
        ratio = k_dernier / k_premier if k_premier > 0 else float("inf")
        n_cells = premiere.get("n_cells")
        raw = premiere.get("raw_packed_bytes")
        if not n_cells or not raw:
            verdicts[nom] = (
                f"INCONCLUSIVE (metadonnees de cadrage absentes, ratio {ratio:.3f})"
            )
            continue
        if n_cells < SEUIL_N_CELLS:
            verdicts[nom] = (
                f"WOLFRAM-SATURATED (n_cells={n_cells} : {(n_cells + 7) // 8} octets/etat sous le "
                f"plancher de cadrage zlib ~11 octets/fenetre ; Rule 30 et Rule 110 y sont "
                f"identiques a l'octet pres, ratio {ratio:.3f} non concluant ; n_cells >= 512 requis)"
            )
            continue
        frac = k_dernier / raw
        if "R30" in nom:
            if frac >= SEUIL_FRAC_INCOMPRESSIBLE:
                verdicts[nom] = (
                    f"WOLFRAM-CHAOTIC-INCOMPRESSIBLE (frac {frac:.3f} >= 0.98 -- le chaos "
                    "classe III porte une entropie proche du maximum : aucune fenetre ne "
                    "compresse ; le collapse LZ observe sur la soupe 2-D ne transfere pas au 1-D)"
                )
            elif frac <= SEUIL_FRAC_COMPRESSIBLE:
                verdicts[nom] = f"WOLFRAM-CHAOTIC-COMPRESSIBLE (frac {frac:.3f} <= 0.70 -- collapse LZ du chaos, discriminant soupe)"
            else:
                verdicts[nom] = f"WOLFRAM-WEAK (frac {frac:.3f} in (0.70, 0.98))"
        elif "R110" in nom:
            if frac <= SEUIL_FRAC_COMPRESSIBLE:
                verdicts[nom] = (
                    f"WOLFRAM-TURING-STRUCTURED-COMPRESSIBLE (frac {frac:.3f} <= 0.70 -- la "
                    "structure emergente de Rule 110 (fond periodique + particules) est "
                    "reguliere, donc LZ-compressible ; l'instrument mesure la regularite, "
                    "pas la Turing-completude)"
                )
            elif frac >= SEUIL_FRAC_INCOMPRESSIBLE:
                verdicts[nom] = f"WOLFRAM-TURING-INCOMPRESSIBLE (frac {frac:.3f} >= 0.98 -- auto-entretien LZ-confirme)"
            else:
                verdicts[nom] = f"WOLFRAM-WEAK (frac {frac:.3f} in (0.70, 0.98))"
        else:
            verdicts[nom] = f"INCONCLUSIVE (regle inconnue, frac {frac:.3f})"
    return verdicts


def _temoin_class_verdict(results: list[dict]) -> dict[str, str]:
    """Le verdict par classe, tel que l'organe le calculait AVANT."""
    verdicts: dict[str, str] = {}
    for nom, premiere, derniere, nb in _temoin_fenetres(results):
        if nb < 2:
            verdicts[nom] = "INCONCLUSIVE (insufficient data points)"
            continue
        k_premier = premiere["k_trajectory"]
        k_dernier = derniere["k_trajectory"]
        ratio = k_dernier / k_premier if k_premier > 0 else float("inf")
        try:
            regle = int(nom.split("_R")[1].split("_")[0])
        except (IndexError, ValueError):
            verdicts[nom] = f"INCONCLUSIVE (parse fail, ratio {ratio:.3f})"
            continue
        try:
            n_cells = int(nom.split("_n")[1].split("_")[0])
        except (IndexError, ValueError):
            n_cells = None
        if n_cells is not None and n_cells < SEUIL_N_CELLS:
            verdicts[nom] = (
                f"WOLFRAM-SATURATED (n_cells={n_cells} < {SEUIL_N_CELLS} : "
                f"la fenetre packee est sous le plancher de cadrage zlib, "
                f"ratio {ratio:.3f} mesure le cadrage, pas le contenu)"
            )
            continue
        classe = CLASSES.get(regle)
        if classe is None:
            verdicts[nom] = (
                f"INCONCLUSIVE (regle {regle} hors 4 classes, ratio {ratio:.3f})"
            )
            continue
        etiquette, nom_classe = classe
        if ratio < SEUIL_FRAGILE:
            brut = f"WOLFRAM-COLLAPSED (ratio {ratio:.3f} < {SEUIL_FRAGILE})"
        elif ratio < SEUIL_ENTRENED:
            brut = (
                f"WOLFRAM-WEAK-COLLAPSE (ratio {ratio:.3f} in "
                f"[{SEUIL_FRAGILE},{SEUIL_ENTRENED}))"
            )
        else:
            brut = f"WOLFRAM-ENTRENED (ratio {ratio:.3f} >= {SEUIL_ENTRENED})"
        if etiquette in ("I", "II"):
            if ratio < SEUIL_ENTRENED:
                verdicts[nom] = f"CLASS-{etiquette}-CONFIRMED ({brut})"
            else:
                verdicts[nom] = (
                    f"CLASS-{etiquette}-REFUTED ({brut} -- "
                    f"{nom_classe} doit collapse sous LZ)"
                )
        else:
            if ratio >= SEUIL_FRAGILE:
                verdicts[nom] = f"CLASS-{etiquette}-CONFIRMED ({brut})"
            else:
                verdicts[nom] = (
                    f"CLASS-{etiquette}-REFUTED ({brut} -- "
                    f"{nom_classe} doit avoir entropie partielle)"
                )
    return verdicts


class TestTemoinContreModule:
    """Le module contre le temoin : l'implementation d'AVANT, reecrite ici."""

    def test_le_verdict_du_module_est_celui_du_temoin(self):
        """Sur le corpus REEL mesure a n_cells = 1024, mot pour mot."""
        commite = _json(JSON_WOLFRAM)
        attendu = _temoin_verdict(commite["results"])
        obtenu = wolfram_decision.verdict(commite["results"])
        assert (
            json.dumps(obtenu, ensure_ascii=False)
            == json.dumps(attendu, ensure_ascii=False)
        )

    def test_le_verdict_par_classe_du_module_est_celui_du_temoin(self):
        commite = _json(JSON_4CLASSES)
        attendu = _temoin_class_verdict(commite["results"])
        obtenu = wolfram_decision.class_verdict(commite["results"])
        assert (
            json.dumps(obtenu, ensure_ascii=False)
            == json.dumps(attendu, ensure_ascii=False)
        )

    @pytest.mark.parametrize(
        "mesures",
        [cas.values[1] for cas in CAS_VERDICT],
        ids=[cas.id for cas in CAS_VERDICT],
    )
    def test_les_mesures_synthetiques_donnent_le_meme_verdict(self, mesures):
        """Les cas limites donnent le meme verdict des deux cotes."""
        attendu = _temoin_verdict(mesures)
        obtenu = wolfram_decision.verdict(mesures)
        assert (
            json.dumps(obtenu, ensure_ascii=False)
            == json.dumps(attendu, ensure_ascii=False)
        )

    @pytest.mark.parametrize(
        "mesures",
        [cas.values[1] for cas in CAS_CLASS_VERDICT],
        ids=[cas.id for cas in CAS_CLASS_VERDICT],
    )
    def test_les_mesures_synthetiques_donnent_le_meme_verdict_de_classe(
        self, mesures
    ):
        """Meme invariant sur la calibration des classes."""
        attendu = _temoin_class_verdict(mesures)
        obtenu = wolfram_decision.class_verdict(mesures)
        assert (
            json.dumps(obtenu, ensure_ascii=False)
            == json.dumps(attendu, ensure_ascii=False)
        )


if __name__ == "__main__":  # pragma: no cover
    sys.exit(pytest.main([__file__]))
