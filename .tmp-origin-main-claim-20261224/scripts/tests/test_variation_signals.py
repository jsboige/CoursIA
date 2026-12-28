#!/usr/bin/env python3
"""Tests unitaires du module PUR des signaux de variation (#26364, tranche T7).

`scripts/variation_signals.py` porte la COUPE DE MESURE des signaux
G-VAR-2/3 : la lecture du tag `Grain:`, la canonicalisation des genres, le
tally de la lane-journée, les séries de genres LIGHT, la corroboration par les
chemins du diff, les trois axes d'adjacence (veine / chaîne `prev:` / défaut
de lane) et le bilan des huit signaux.

Ce fichier vérifie trois choses :
1. le module est PUR -- il ne lit aucun fichier, n'appelle aucun réseau,
   n'écrit rien, ne rend aucun code de sortie et ne lit pas l'horloge ; le
   controle est fait sur son ARBRE SYNTAXTIQUE et son TEMOIN NEGATIF prouve
   que le controle VOIT un module sabote (un controle qui ne voit rien ne
   prouve rien) ;
2. l'organe `scripts/variation_light_cap.py` expose toujours les mêmes noms --
   le comportement observable ne doit changer en rien ;
3. chaque règle du module est verifiee sur ses cas nominaux, ses bords et ses
   entrées vides ou None.

Lancement : `python -m pytest scripts/tests/test_variation_signals.py`
"""
from __future__ import annotations

import ast
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import variation_light_cap as vlc  # noqa: E402
import variation_signals as signals  # noqa: E402

MODULE_PATH = Path(__file__).resolve().parents[1] / "variation_signals.py"
MODULE_SOURCE = MODULE_PATH.read_text(encoding="utf-8")

#: La lane de référence des scenarios synthetiques.
LANE = "myia-po-2025:CoursIA-2"


def _pr(number, tier="MED", genre="readme", lane=LANE, extra="", files=None):
    """Un PR fusionne de synthèse : tag `Grain:` + numéro + horodatage."""
    pr = {
        "number": number,
        "body": f"Grain: {tier}/{genre} -- lane {lane}\n" + extra,
        "mergedAt": f"2026-08-08T{number // 1000 % 100:02d}:00:00Z",
        "labels": [],
    }
    if files is not None:
        pr["files"] = files
    return pr


# ---------------------------------------------------------------------------
# La PURETE du module -- controle sur son ARBRE SYNTAXTIQUE
# ---------------------------------------------------------------------------

#: Les imports interdits : tout acces au monde (disque, réseau, horloge,
#: processus, journal). `re` et `grain_tag` (le lecteur partage, PUR) sont
#: les seuls autorises.
IMPORTS_INTERDITS = {
    "os", "sys", "subprocess", "socket", "urllib", "urllib3", "requests",
    "http", "time", "datetime", "pathlib", "shutil", "tempfile", "importlib",
    "pickle", "json", "argparse", "logging", "io", "csv", "sqlite3",
}

#: Les appels interdits : lecture, écriture, horloge, sortie, code de sortie.
APPELS_INTERDITS = {
    "print", "open", "input", "exec", "eval", "compile", "__import__",
    "exit", "quit", "getcwd", "system", "popen", "sleep", "now", "utcnow",
    "monotonic", "time", "read_text", "write_text", "read_bytes",
    "write_bytes", "mkdir", "unlink", "rmdir", "remove", "urlopen",
    "urlretrieve", "getenv", "environ", "time.time", "datetime.now",
    "datetime.utcnow", "os.getcwd", "os.environ", "os.getenv", "sys.exit",
    "subprocess.run", "os.system", "os.remove", "open_text",
}

#: Les attributs interdits : les portes d'E/S du module `pathlib`, lues ou
#: ecrites.
ATTRIBUTS_INTERDITS = {
    "read_text", "write_text", "read_bytes", "write_bytes", "unlink",
    "mkdir", "rmdir", "environ", "getenv", "cwd", "home",
}


def _violations_purete(source: str) -> list[str]:
    """Les violations de purete d'un SOURCE de module, listees.

    Le controle est fait sur l'ARBRE SYNTAXTIQUE, pas sur le texte : un appel
    interdit écrit autrement (`getattr(os, "getcwd")()`, alias) reste
    detectable, et un mot interdit cite dans une CHAINNE ne declenche rien.
    """
    violations: list[str] = []
    arbre = ast.parse(source)
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                if alias.name.split(".")[0] in IMPORTS_INTERDITS:
                    violations.append(f"import {alias.name}")
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            if racine in IMPORTS_INTERDITS:
                violations.append(f"from {noeud.module} import ...")
        elif isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            if nom in APPELS_INTERDITS:
                violations.append(f"appel {nom}()")
        elif isinstance(noeud, ast.Attribute):
            if noeud.attr in ATTRIBUTS_INTERDITS:
                violations.append(f"attribut .{noeud.attr}")
    return violations


class TestPureteDuModule:
    """Un module propose, il ne fait pas autorité : il ne parle a PERSONNE."""

    def test_le_module_ne_viole_pas_la_purete(self):
        """Le module réel ne contient aucune violation de purete."""
        violations = _violations_purete(MODULE_SOURCE)
        assert violations == [], (
            f"le module des signaux n'est pas pur : {violations}"
        )

    def test_le_module_n_importe_que_le_lecteur_partage(self):
        """Le module n'importe que `re` et le lecteur partage `grain_tag`."""
        arbre = ast.parse(MODULE_SOURCE)
        imports: set[str] = set()
        for noeud in ast.walk(arbre):
            if isinstance(noeud, ast.Import):
                imports.update(a.name for a in noeud.names)
            elif isinstance(noeud, ast.ImportFrom):
                imports.add(noeud.module or "")
        assert imports == {"__future__", "re", "grain_tag"}, (
            f"le module n'importe que le typage, `re` et le lecteur partage : "
            f"{imports}"
        )

    def test_le_module_n_importe_pas_l_organe(self):
        """Le module ne depend pas de l'organe : la fleche est a sens unique."""
        arbre = ast.parse(MODULE_SOURCE)
        for noeud in ast.walk(arbre):
            if isinstance(noeud, ast.ImportFrom):
                assert (noeud.module or "") != "variation_light_cap", (
                    "le module pur ne doit pas importer l'organe"
                )
            elif isinstance(noeud, ast.Import):
                for alias in noeud.names:
                    assert alias.name != "variation_light_cap", (
                        "le module pur ne doit pas importer l'organe"
                    )

    def test_le_temoin_negatif_detecte_un_import_interdit(self):
        """TEMOIN NEGATIF : un module qui importe `os` est vu comme impur."""
        sabotage = MODULE_SOURCE + "\n\nimport os\n"
        violations = _violations_purete(sabotage)
        assert violations, "le temoin n'a rien vu : le controle est AVEUGLE"
        assert "import os" in violations, violations

    def test_le_temoin_negatif_detecte_une_lecture_de_fichier(self):
        """TEMOIN NEGATIF : un module qui LIT un fichier est vu comme impur."""
        sabotage = (
            MODULE_SOURCE
            + "\n\ndef _sabotage():\n"
            + "    with open('fichier.txt', encoding='utf-8') as f:\n"
            + "        return f.read()\n"
        )
        violations = _violations_purete(sabotage)
        assert violations, "le temoin n'a rien vu : le controle est AVEUGLE"
        assert "appel open()" in violations, violations

    def test_le_temoin_negatif_detecte_une_horloge(self):
        """TEMOIN NEGATIF : un module qui LIT l'horloge est vu comme impur."""
        sabotage = (
            MODULE_SOURCE
            + "\n\nfrom datetime import datetime\n\n\n"
            + "def _sabotage():\n    return datetime.now()\n"
        )
        violations = _violations_purete(sabotage)
        assert violations, "le temoin n'a rien vu : le controle est AVEUGLE"
        assert any("datetime" in v for v in violations), violations

    def test_le_temoin_negatif_detecte_un_code_de_sortie(self):
        """TEMOIN NEGATIF : un module qui rend un code de sortie est impur."""
        sabotage = (
            MODULE_SOURCE
            + "\n\nimport sys\n\n\ndef _sabotage():\n    sys.exit(1)\n"
        )
        violations = _violations_purete(sabotage)
        assert violations, "le temoin n'a rien vu : le controle est AVEUGLE"
        assert any("sys" in v for v in violations), violations


# ---------------------------------------------------------------------------
# Les ALIAS : l'organe expose toujours les mêmes noms
# ---------------------------------------------------------------------------

#: Les noms PUBLICS de l'organe d'avant qui doivent rester accessibles.
NOMS_PUBLICS = [
    "parse_grain", "label_names", "extract_vein_key", "effective_tier",
    "light_budget", "canonicalize_genre", "genre_counts_light",
    "genre_resolves", "effective_genre", "lane_genre_tally", "genre_runs",
    "vein_runs", "prev_chain_runs", "prev_lane_mismatches",
    "run_exception_status", "compute_signals",
]

#: Les noms PRIVÉS que les tests existants consultent.
NOMS_PRIVES = ["_lane_of", "_candidate_record", "_pr_file_paths",
               "_genre_from_paths", "_GENRE_ALIASES"]


class TestAliasDeLOrgane:
    """L'organe ne décide plus, mais il EXPOSE toujours les mêmes noms."""

    def test_l_organe_expose_tous_les_noms_publiques(self):
        """Chaque nom deplace reste lisible depuis l'organe."""
        for nom in NOMS_PUBLICS:
            assert hasattr(vlc, nom), f"l'organe n'expose plus {nom}"
            assert callable(getattr(vlc, nom)), f"{nom} n'est pas appelable"

    def test_l_organe_expose_tous_les_noms_prives(self):
        """Les noms PRIVÉS restent accessibles (les tests les consultent)."""
        for nom in NOMS_PRIVES:
            assert hasattr(vlc, nom), f"l'organe n'expose plus {nom}"

    def test_les_alias_sont_des_pointeurs_vers_le_module(self):
        """Un alias est le MÊME objet : l'organe ne garde aucune copie."""
        for nom in NOMS_PUBLICS:
            assert getattr(vlc, nom) is getattr(signals, nom), (
                f"{nom} n'est pas un alias du module pur"
            )
        assert vlc._genre_from_paths is signals.genre_from_paths
        assert vlc._GENRE_ALIASES is signals.GENRE_ALIASES

    def test_les_constantes_de_la_nomenclature_sont_reprises(self):
        """La nomenclature et la table d'aliases sont RELUES du module."""
        assert vlc.GENRES is signals.GENRES
        assert vlc.LIGHT_GENRES == frozenset(
            {"docs", "readme", "guard", "ledger", "test"}
        )
        assert vlc.GENRE_UNKNOWN_KEY == "(genre-unknown)"


# ---------------------------------------------------------------------------
# La CANONICALISATION des genres
# ---------------------------------------------------------------------------

class TestCanonicalizeGenre:
    """`canonicalize_genre` : le mot qui compte pour G-VAR-2/3."""

    def test_les_genres_canoniques_sont_preserves_verbatim(self):
        """Un genre de l'énumération reste lui-même (typo comprise)."""
        for genre in signals.GENRES:
            assert signals.canonicalize_genre(genre) == genre

    def test_les_formes_hyphenpees_ne_sont_pas_decapitees(self):
        """`notebook-python` ne doit pas devenir `python` (#10102)."""
        assert signals.canonicalize_genre("notebook-python") == "notebook-python"
        assert signals.canonicalize_genre("notebook-dotnet") == "notebook-dotnet"

    def test_les_alias_de_la_table_sont_appliques(self):
        """La table d'aliases (#10020) est la source de vérité."""
        assert signals.canonicalize_genre("translation") == "docs"
        assert signals.canonicalize_genre("lean-ci") == "guard"
        assert signals.canonicalize_genre("cjk-ci") == "guard"
        assert signals.canonicalize_genre("audit-tooling") == "tooling"
        assert signals.canonicalize_genre("test-coverage") == "test"
        assert signals.canonicalize_genre("data") == "ledger"
        assert signals.canonicalize_genre("slidev") == "slides"

    def test_les_alias_longue_forme_sont_couverts(self):
        """#15897 : la forme longue `infrastructure` rejoint `infra`."""
        assert signals.canonicalize_genre("infrastructure") == "tooling"
        assert signals.canonicalize_genre("infra") == "tooling"
        assert signals.canonicalize_genre("infra-docker") == "tooling"

    def test_les_composes_se_reduisent_a_une_forme_known(self):
        """Un compose se reduit a un segment connu, jamais devine."""
        assert signals.canonicalize_genre("research-notebook-python") == "notebook-python"
        assert signals.canonicalize_genre("notebook-genai-python") == "notebook-python"
        assert signals.canonicalize_genre("pedagogy-prose") == "docs"
        assert signals.canonicalize_genre("lean-tooling") == "tooling"

    def test_la_queue_d_un_compose_inconnu_est_preservee(self):
        """#12158 : la queue est le candidat-genre, elle n'est pas sacrifiee."""
        # `genai-reexec` : `reexec` est hors-table -> le mot reste hors-table
        # (GENRE-UNKNOWN), il n'est jamais lave en un genre connu.
        canonique = signals.canonicalize_genre("genai-reexec")
        assert canonique == "reexec"
        assert not signals.genre_resolves("genai-reexec")

    def test_none_et_vide_donnent_none(self):
        """Une entree vide n'est pas un genre."""
        assert signals.canonicalize_genre(None) is None
        assert signals.canonicalize_genre("") is None
        assert signals.canonicalize_genre("   ") is None

    def test_la_casse_et_les_espaces_sont_negliges(self):
        """Le mot est normalise avant d'être canonise."""
        assert signals.canonicalize_genre("DOCS") == "docs"
        assert signals.canonicalize_genre("  Translation  ") == "docs"

    def test_un_mot_hors_table_est_rendu_verbatim(self):
        """Un mot inconnu reste le mot : il sera compte GENRE-UNKNOWN."""
        assert signals.canonicalize_genre("secrets") == "secrets"
        assert signals.genre_resolves("secrets") is False


# ---------------------------------------------------------------------------
# Le COMPTAGE LIGHT fail-CLOSED
# ---------------------------------------------------------------------------

class TestComptageLight:
    """`genre_counts_light` : fail-CLOSED, et sensible au tier (#13585)."""

    def test_un_genre_light_de_la_table_compte_light(self):
        """Les genres de la table LIGHT consomment le budget."""
        for genre in ("docs", "readme", "guard", "ledger", "test"):
            assert signals.genre_counts_light(genre) is True

    def test_un_genre_de_contenu_ne_compte_pas_light(self):
        """Un genre de contenu ne consomme pas le budget LIGHT."""
        for genre in ("lean", "qc", "genai", "notebook-python", "tooling"):
            assert signals.genre_counts_light(genre) is False

    def test_un_genre_hors_table_compte_light_fail_closed(self):
        """#13475 : un genre qu'on ne sait pas lire compte LIGHT."""
        assert signals.genre_counts_light("secrets") is True

    def test_un_genre_hors_table_porte_par_un_tier_median_ne_compte_pas(self):
        """#13585 : un MED/DEEP porte un mot hors-table sans requalifier."""
        assert signals.genre_counts_light("secrets", "MED") is False
        assert signals.genre_counts_light("secrets", "DEEP") is False

    def test_un_genre_hors_table_porte_par_un_tier_light_compte(self):
        """Un LIGHT porte toujours le mot hors-table comme LIGHT."""
        assert signals.genre_counts_light("secrets", "LIGHT") is True

    def test_none_ne_compte_pas(self):
        """Aucun genre lisible : rien n'est compte."""
        assert signals.genre_counts_light(None) is False
        assert signals.genre_counts_light("") is False

    def test_genre_resolves_dit_la_fermeture_de_l_enumeration(self):
        """`genre_resolves` : le mot est-il dans l'énumération fermée ?"""
        assert signals.genre_resolves("docs") is True
        assert signals.genre_resolves("secrets") is False
        assert signals.genre_resolves(None) is False


# ---------------------------------------------------------------------------
# La LECTURE du tag et de la requalification
# ---------------------------------------------------------------------------

class TestLectureDuTag:
    """Le tag `Grain:` et sa requalification par label."""

    def test_parse_grain_lit_le_tier_et_la_lane(self):
        """Le tag se lit, forme-tolérante (separateur et casse)."""
        assert signals.parse_grain(
            "Grain: LIGHT/guard -- lane myia-po-2023:CoursIA"
        ) == {"tier": "LIGHT", "lane": "myia-po-2023:CoursIA"}
        assert signals.parse_grain(
            "**Grain:** LIGHT/guard - lane myia-ai-01:CoursIA"
        ) == {"tier": "LIGHT", "lane": "myia-ai-01:CoursIA"}

    def test_parse_grain_sans_tag_donne_none(self):
        """Pas de tag, pas de lecture."""
        assert signals.parse_grain("no tag here") is None
        assert signals.parse_grain("") is None
        assert signals.parse_grain(None) is None  # type: ignore[arg-type]

    def test_parse_grain_sans_lane_donne_lane_none(self):
        """Un tag sans lane se lit quand même (la lane est structurelle)."""
        g = signals.parse_grain("Grain: LIGHT/guard -- no lane here")
        assert g == {"tier": "LIGHT", "lane": None}

    def test_effective_tier_suit_la_requalification(self):
        """#8970 : le label `grain-requalified:` l'emporte, dans les 2 sens."""
        assert signals.effective_tier(
            "Grain: LIGHT/guard -- lane x", ["grain-requalified:MED"]
        ) == "MED"
        assert signals.effective_tier(
            "Grain: DEEP/guard -- lane x", ["grain-requalified:LIGHT"]
        ) == "LIGHT"

    def test_effective_tier_sans_requalification_suit_le_tag(self):
        """Sans label, le tier déclare compte."""
        assert signals.effective_tier(
            "Grain: MED/guard -- lane x", []
        ) == "MED"
        assert signals.effective_tier("no tag", []) is None

    def test_label_names_accepte_les_deux_formes(self):
        """`gh --json labels` rend des chaines OU des objets `{name}`."""
        assert signals.label_names({"labels": ["a", "b"]}) == ["a", "b"]
        assert signals.label_names(
            {"labels": [{"name": "a"}, {"name": "b"}]}
        ) == ["a", "b"]
        assert signals.label_names({"labels": [{"color": "x"}]}) == []
        assert signals.label_names({}) == []

    def test_extract_vein_key_ignore_le_prev_et_le_soi(self):
        """La veine est l'issue TRAITEE, pas l'adjacence (`prev:`)."""
        pr = _pr(1, extra="Travaille #11343\nprev: MED/lean #99999\n")
        assert signals.extract_vein_key(pr) == 11343

    def test_extract_vein_key_sans_citation_donne_none(self):
        """Pas de citation, pas de veine : le signal est inactif."""
        assert signals.extract_vein_key(
            {"number": 1, "body": "Grain: MED/guard -- lane x"}
        ) is None
        assert signals.extract_vein_key({"number": 2, "body": ""}) is None

    def test_light_budget_applique_le_ratio(self):
        """Le budget est `max(1, n // 3)` : un plancher, puis une part par 3."""
        assert signals.light_budget(0) == 1
        assert signals.light_budget(1) == 1
        assert signals.light_budget(3) == 1
        assert signals.light_budget(4) == 1
        assert signals.light_budget(6) == 2
        assert signals.light_budget(16) == 5


# ---------------------------------------------------------------------------
# Le TALLY de la lane-journée et les SÉRIES de genres
# ---------------------------------------------------------------------------

class TestTallyEtSeries:
    """`lane_genre_tally` et `genre_runs` : la journée, vue par genre."""

    def test_le_tally_d_une_journee_vide(self):
        """Une journée sans grain : un denominateur de zero, un plancher de 1."""
        tally = signals.lane_genre_tally([], LANE)
        assert tally["lane_grains"] == 0
        assert tally["cap"] == 1
        assert tally["light_genre"] == 0
        assert tally["by_genre"] == {}

    def test_le_tally_compte_les_deux_numerateurs(self):
        """Le numerateur genre et le numerateur déclare sont distincts."""
        prs = [
            _pr(1, "MED", "readme"),
            _pr(2, "MED", "readme"),
            _pr(3, "LIGHT", "guard"),
            _pr(4, "MED", "secrets"),
            _pr(5, "DEEP", "lean"),
        ]
        tally = signals.lane_genre_tally(prs, LANE)
        assert tally["lane_grains"] == 5
        assert tally["light_declared"] == 1
        # readme x2 + guard x1 ; `secrets` (hors-table) ne compte pas
        # (tier MED porte, #13585).
        assert tally["light_genre"] == 3
        assert tally["cap"] == 1
        assert tally["by_genre"] == {"readme": 2, "guard": 1, "lean": 1}

    def test_le_tally_tene_le_registre_des_genres_inconnus(self):
        """Un mot hors-table est NOME, jamais melange à l'histogramme."""
        prs = [_pr(1, "MED", "readme"), _pr(2, "MED", "secrets")]
        tally = signals.lane_genre_tally(prs, LANE)
        assert tally["genre_unknown"] == 1
        assert tally["unknown_genres"] == {"secrets": 1}
        assert "secrets" not in tally["by_genre"]

    def test_le_tally_ignore_les_grains_d_une_autre_lane(self):
        """Le tally est par lane : une autre lane n'entre pas."""
        prs = [_pr(1, "MED", "readme"), _pr(2, "MED", "readme", lane="autre:CoursIA")]
        tally = signals.lane_genre_tally(prs, LANE)
        assert tally["lane_grains"] == 1

    def test_les_series_sont_des_suites_maximales(self):
        """Une série s'arrete sur un genre différent, pas sur le tier."""
        prs = [
            _pr(1, "MED", "readme"),
            _pr(2, "LIGHT", "readme"),
            _pr(3, "MED", "readme"),
            _pr(4, "MED", "guard"),
            _pr(5, "MED", "readme"),
        ]
        runs = signals.genre_runs(prs, LANE)
        assert [(r["genre"], r["count"]) for r in runs] == [
            ("readme", 3), ("guard", 1), ("readme", 1),
        ]
        assert runs[0]["numbers"] == [1, 2, 3]
        assert runs[0]["members"] == [
            {"number": 1, "tier": "MED"},
            {"number": 2, "tier": "LIGHT"},
            {"number": 3, "tier": "MED"},
        ]

    def test_les_genres_hors_table_sont_regroupes_sous_le_sentinelle(self):
        """#13475 : deux mots différents forment UNE série visible."""
        prs = [_pr(1, "LIGHT", "layout"), _pr(2, "LIGHT", "ict")]
        runs = signals.genre_runs(prs, LANE)
        assert len(runs) == 1
        assert runs[0]["genre"] == signals.GENRE_UNKNOWN_KEY
        assert runs[0]["count"] == 2

    def test_une_serie_vide_pour_une_lane_vide(self):
        """Aucune série sans grain."""
        assert signals.genre_runs([], LANE) == []


# ---------------------------------------------------------------------------
# La CORROBORATION par les chemins du diff
# ---------------------------------------------------------------------------

class TestGenreDepuisLesChemins:
    """`genre_from_paths` : l'heuristique n'arbitre que docs/readme."""

    def test_un_diff_de_code_s_abstient(self):
        """Un PR de code : l'heuristique ne peut pas trancher."""
        assert signals.genre_from_paths(["scripts/foo.py"]) is None
        assert signals.genre_from_paths(["README.md", "scripts/foo.py"]) is None

    def test_un_diff_md_sous_docs_est_docs(self):
        """La prose sous `docs/` (ou `.claude/`) est du travail `docs`."""
        assert signals.genre_from_paths(["docs/reference/x.md"]) == "docs"
        assert signals.genre_from_paths([".claude/rules/git-workflow.md"]) == "docs"

    def test_un_diff_md_uniquement_readme_est_readme(self):
        """Un diff 100% README est du travail `readme`."""
        assert signals.genre_from_paths(["README.md"]) == "readme"
        assert signals.genre_from_paths(["ML/README.md"]) == "readme"

    def test_un_ledger_canonique_s_abstient(self):
        """#13965 : un md sous `docs/ledgers/` ne vaut pas `docs`."""
        assert signals.genre_from_paths(
            ["docs/ledgers/12204-ict-chantier-1-a2.md"]
        ) is None

    def test_un_md_de_serie_s_abstient(self):
        """Un md isole ne se laisse pas classer."""
        assert signals.genre_from_paths(["MyIA.AI.Notebooks/ML/notes.md"]) is None

    def test_une_entree_vide_ou_none_donne_none(self):
        """Pas de chemins, pas de signal -- jamais un faux positif."""
        assert signals.genre_from_paths([]) is None
        assert signals.genre_from_paths(None) is None

    def test_les_antislashs_sont_normalises(self):
        """Un chemin Windows ne doit pas cacher le prefixe `docs/`."""
        assert signals.genre_from_paths(["docs\\reference\\x.md"]) == "docs"


# ---------------------------------------------------------------------------
# Les TROIS AXES d'adjacence et l'EXCEPTION #14357
# ---------------------------------------------------------------------------

class TestAxesDadjacence:
    """Veine, chaîne `prev:` et défaut de lane."""

    def test_la_veine_compte_les_citations_communes(self):
        """Deux PRs de la lane qui citent la même issue : une veine."""
        prs = [
            _pr(10001, extra="Travaille #12345\n"),
            _pr(10002, extra="Travaille #12345\n"),
        ]
        veines = signals.vein_runs(prs, LANE)
        assert veines == [{"vein_key": 12345, "count": 2, "numbers": [10001, 10002]}]

    def test_pas_de_veine_sans_citation_partagee(self):
        """Une citation unique n'est pas une veine."""
        prs = [_pr(10001, extra="Travaille #12345\n"), _pr(10002, extra="Autre #54321\n")]
        assert signals.vein_runs(prs, LANE) == []

    def test_la_chaine_compte_les_liens_prev_consecutifs(self):
        """Trois grains enchaines sur le même EPIC forment une chaîne."""
        prs = [
            _pr(20001, extra="Travaille #12345\nprev: MED/lean #20000\n"),
            _pr(20002, extra="Travaille #12345\nprev: MED/lean #20001\n"),
            _pr(20003, extra="Travaille #12345\nprev: MED/lean #20002\n"),
        ]
        chaines = signals.prev_chain_runs(prs, LANE)
        assert chaines == [{
            "vein_key": 12345, "count": 3,
            "numbers": [20001, 20002, 20003], "includes_candidate": False,
        }]

    def test_la_chaine_prend_le_candidat_ouvert_pour_dernier_lien(self):
        """Le candidat ouvert est le dernier lien de la marche."""
        prs = [
            _pr(20001, extra="Travaille #12345\nprev: MED/lean #20000\n"),
            _pr(20002, extra="Travaille #12345\nprev: MED/lean #20001\n"),
        ]
        candidat = {
            "number": 20003,
            "body": f"Grain: MED/lean -- lane {LANE}\nTravaille #12345\n"
                    "prev: MED/lean #20002\n",
        }
        chaines = signals.prev_chain_runs(prs, LANE, candidate=candidat)
        assert chaines[0]["count"] == 3
        assert chaines[0]["includes_candidate"] is True

    def test_le_defaut_de_lane_est_vu(self):
        """#13383 : un `prev:` qui cite une autre lane est un défaut."""
        prs = [
            _pr(30001, lane="A:CoursIA", extra="prev: MED/lean #30002\n"),
            _pr(30002, lane="B:CoursIA"),
        ]
        defauts = signals.prev_lane_mismatches(prs)
        assert defauts == [{
            "number": 30001, "lane": "A:CoursIA",
            "prev_number": 30002, "prev_lane": "B:CoursIA",
        }]

    def test_le_defaut_de_lane_est_sur_la_meme_lane(self):
        """Meme lane des deux cotes : aucun défaut."""
        prs = [
            _pr(30001, extra="prev: MED/lean #30002\n"),
            _pr(30002),
        ]
        assert signals.prev_lane_mismatches(prs) == []


class TestExceptionMecanique:
    """#14357 : l'exception qui leve une série de genres LIGHT."""

    def test_une_paire_disjointe_et_mediane_est_exemptée(self):
        """Second grain MED/DEEP et fichiers disjoints : l'exception leve."""
        serie = {
            "genre": "readme", "count": 2, "numbers": [1, 2],
            "members": [{"number": 1, "tier": "MED"}, {"number": 2, "tier": "MED"}],
        }
        statut = signals.run_exception_status(serie, {1: {"a.md"}, 2: {"b.md"}})
        assert statut is not None
        assert statut["all_qualify"] is True
        assert statut["pairs"][0]["files_overlap"] == []

    def test_une_paire_qui_se_recouvre_nexcute_pas(self):
        """Des fichiers partages : l'exception ne leve pas."""
        serie = {
            "genre": "readme", "count": 2, "numbers": [1, 2],
            "members": [{"number": 1, "tier": "MED"}, {"number": 2, "tier": "MED"}],
        }
        statut = signals.run_exception_status(serie, {1: {"a.md"}, 2: {"a.md"}})
        assert statut is not None
        assert statut["all_qualify"] is False
        assert statut["pairs"][0]["files_overlap"] == ["a.md"]

    def test_un_diff_illisible_ne_qualifie_pas(self):
        """Fail-CLOSED : « je n'ai pas lu » n'est jamais « disjoint »."""
        serie = {
            "genre": "readme", "count": 2, "numbers": [1, 2],
            "members": [{"number": 1, "tier": "MED"}, {"number": 2, "tier": "MED"}],
        }
        statut = signals.run_exception_status(serie, {1: {"a.md"}})
        assert statut is not None
        assert statut["all_qualify"] is False
        assert statut["pairs"][0]["files_known"] is False

    def test_une_serie_d_un_seul_grain_ne_donne_rien(self):
        """Moins de deux grains : rien a lever."""
        assert signals.run_exception_status(
            {"genre": "readme", "count": 1, "numbers": [1],
             "members": [{"number": 1, "tier": "MED"}]},
            {1: {"a.md"}},
        ) is None


class TestFichiersEmbarques:
    """La lecture PURE des diffs embarques dans les enregistrements."""

    def test_la_lecture_separe_les_illisibles(self):
        """Une clé `files` absente est ILLISIBLE, pas vide."""
        prs = [
            {"number": 1, "files": [{"path": "README.md"}]},
            {"number": 2, "files": ["a.py"]},
            {"number": 3},
        ]
        connus, illisibles = signals.embedded_files_by_pr(prs, {1, 2, 3})
        assert connus == {1: {"README.md"}, 2: {"a.py"}}
        assert illisibles == [3]

    def test_la_lecture_ignore_les_prs_demandes_absents(self):
        """Seuls les PRs demandes sont lus."""
        prs = [{"number": 1, "files": ["a.py"]}, {"number": 2, "files": ["b.py"]}]
        connus, illisibles = signals.embedded_files_by_pr(prs, {1})
        assert connus == {1: {"a.py"}}
        assert illisibles == []


# ---------------------------------------------------------------------------
# Le BILAN des signaux
# ---------------------------------------------------------------------------

class TestComputeSignals:
    """`compute_signals` : les huit signaux, et le bilan rendu."""

    def test_le_bilan_d_une_journee_vide(self):
        """Aucun grain : aucun signal, un budget plancher."""
        bilan = signals.compute_signals([], LANE)
        assert bilan["lane"] == LANE
        assert bilan["tally"]["lane_grains"] == 0
        assert bilan["signals"] == {
            "TIER-INFLATION": False,
            "GENRE-RUN": False,
            "CAP-EXCEEDED-BY-GENRE": False,
            "GENRE-MISMATCH": False,
            "VEIN-RUN": False,
            "PREV-CHAIN-RUN": False,
            "GENRE-UNKNOWN": False,
            "PREV-LANE-MISMATCH": False,
        }
        assert bilan["runs"] == []
        assert bilan["long_runs"] == []

    def test_le_tier_inflation_est_leve(self):
        """#10020 : le genre-LIGHT dépasse le déclare de plus d'un grain."""
        prs = [_pr(1, "MED", "readme"), _pr(2, "MED", "readme"), _pr(3, "MED", "readme")]
        bilan = signals.compute_signals(prs, LANE)
        assert bilan["signals"]["TIER-INFLATION"] is True
        assert bilan["signals"]["CAP-EXCEEDED-BY-GENRE"] is True
        assert bilan["signals"]["GENRE-RUN"] is True

    def test_le_genre_mismatch_oppose_le_genre_declare_aux_chemins(self):
        """Le genre déclare et le genre infere doivent s'accorder."""
        prs = [_pr(1, "MED", "readme")]
        bilan = signals.compute_signals(
            prs, LANE, candidate_genre="readme", candidate_files=["docs/x.md"]
        )
        assert bilan["signals"]["GENRE-MISMATCH"] is True
        assert bilan["inferred_genre_from_paths"] == "docs"
        assert bilan["candidate_genre_canonical"] == "readme"

    def test_le_genre_mismatch_reste_inactif_sans_fichiers(self):
        """Pas de chemins : pas de signal (une entree manquante n'est pas
        un faux positif)."""
        prs = [_pr(1, "MED", "readme")]
        bilan = signals.compute_signals(prs, LANE, candidate_genre="readme")
        assert bilan["signals"]["GENRE-MISMATCH"] is False
        assert bilan["inferred_genre_from_paths"] is None

    def test_le_genre_unknown_est_leve_et_nomme(self):
        """#12158 : un mot hors-table est signale ET nomme."""
        bilan = signals.compute_signals([], LANE, candidate_genre="secrets")
        assert bilan["signals"]["GENRE-UNKNOWN"] is True
        assert bilan["candidate_genre_unknown_word"] == "secrets"

    def test_le_candidat_content_ne_se_dit_pas_light(self):
        """#10341 : un candidat de contenu ne porte pas le motif."""
        bilan = signals.compute_signals([], LANE, candidate_genre="genai")
        assert bilan["candidate_is_light_genre"] is False
        bilan = signals.compute_signals([], LANE, candidate_genre="readme")
        assert bilan["candidate_is_light_genre"] is True

    def test_une_serie_exemptee_ne_viole_pas(self):
        """#14357 : la série levée sort des violations, pas des exemptes."""
        prs = [
            _pr(40001, "MED", "readme", files=[{"path": "a.md"}]),
            _pr(40002, "MED", "readme", files=[{"path": "b.md"}]),
        ]
        bilan = signals.compute_signals(prs, LANE)
        assert bilan["signals"]["GENRE-RUN"] is False
        assert len(bilan["exempt_runs"]) == 1
        assert bilan["long_runs"] == []

    def test_une_serie_non_exemptee_viole(self):
        """Des fichiers partages : la série reste une violation."""
        prs = [
            _pr(40001, "MED", "readme", files=[{"path": "a.md"}]),
            _pr(40002, "MED", "readme", files=[{"path": "a.md"}]),
        ]
        bilan = signals.compute_signals(prs, LANE)
        assert bilan["signals"]["GENRE-RUN"] is True
        assert len(bilan["long_runs"]) == 1
        assert bilan["long_runs"][0]["exception"]["all_qualify"] is False

    def test_les_signaux_restent_les_memes_par_l_organe(self):
        """L'organe rend le MÊME bilan que le module : rien n'a change."""
        prs = [_pr(1, "MED", "readme"), _pr(2, "MED", "readme")]
        assert vlc.compute_signals(prs, LANE) == signals.compute_signals(prs, LANE)
