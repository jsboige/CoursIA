#!/usr/bin/env python3
"""Tests du module PUR scripts/grain_tag_parse.py (#26364, tranche T7).

La couche de PARSING du tag de Grain est sortie de l'organe
scripts/grain_tag.py vers scripts/grain_tag_parse.py : un module pur qui
recoit du texte deja lu et rend des structures.

Ce fichier verifie trois choses :
1. le module est PUR -- controle sur son ARBRE SYNTAXTIQUE, avec des TEMOINS
   NEGATIFS qui prouvent que le controle voit un module sabote ;
2. l'organe expose toujours les memes noms, sans redefinir une fonction
   deplacee (test sur l'AST de l'organe, avec temoin negatif) ;
3. le comportement du module sur ses cas nominaux, ses bords et ses entrees
   vides ou None.

Lancement : python -m pytest scripts/tests/test_grain_tag_parse.py
"""
from __future__ import annotations

import ast
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import grain_tag as gt  # noqa: E402
import grain_tag_parse as parse  # noqa: E402

MODULE_PATH = Path(__file__).resolve().parents[1] / "grain_tag_parse.py"
ORGAN_PATH = Path(__file__).resolve().parents[1] / "grain_tag.py"
MODULE_SOURCE = MODULE_PATH.read_text(encoding="utf-8")
ORGAN_SOURCE = ORGAN_PATH.read_text(encoding="utf-8")

BT = chr(96)

#: Les fonctions deplacees de l'organe vers le module pur.
FONCTIONS_DEPLACEES = (
    "parse_short_header",
    "extract_lane",
    "mask_fenced_blocks",
    "find_close_keyword_pr_refs",
    "parse_prev",
    "find_prev_close_keywords",
    "lane_marker_residues",
    "_strip_title_hashes",
    "find_non_closing_refs",
    "parse_grain_tag",
    "mask_code_spans",
    "_blank_keeping_shape",
)

#: Les constantes (regex compilees comprises) deplacees avec les fonctions.
CONSTANTES_DEPLACEES = (
    "CLOSING_KEYWORDS", "CODE_SPAN_RE", "CLOSE_KW_REF_RE",
    "NON_CLOSING_REF_RE", "_NOISE", "_TITLE_HASH_WORDS", "_TITLE_LINE_RE",
    "_GRAIN_FULL_RE", "_LANE_RE", "_LANE_FALLBACK_RE", "_PREV_RE",
    "_PREV_NONE_RE", "_LANE_RESIDUE_BARE_DATE_RE", "_SHORT_HEADER_KEYS",
    "_SHORT_HEADER_RES",
)


# ---------------------------------------------------------------------------
# La PURETE du module -- controle sur l'ARBRE SYNTAXTIQUE
# ---------------------------------------------------------------------------

IMPORTS_AUTORISES = {"__future__", "re"}

APPELS_INTERDITS = {
    "print", "open", "input", "exec", "eval", "compile", "__import__",
    "exit", "quit", "getcwd", "system", "popen", "sleep", "now", "utcnow",
    "monotonic", "read_text", "write_text", "read_bytes", "write_bytes",
    "mkdir", "unlink", "rmdir", "remove", "urlopen", "urlretrieve",
    "getenv", "environ",
}

ATTRIBUTS_INTERDITS = {
    "read_text", "write_text", "read_bytes", "write_bytes", "unlink",
    "mkdir", "rmdir", "environ", "getenv", "cwd", "home",
}


def _violations_purete(source: str) -> list[str]:
    """Les violations de purete d'un SOURCE de module, listees.

    Le controle est fait sur l'ARBRE SYNTAXTIQUE : un appel interdit ecrit
    autrement reste detectable, et un mot interdit cite dans une chaine ne
    declenche rien.
    """
    violations: list[str] = []
    arbre = ast.parse(source)
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                if alias.name.split(".")[0] not in IMPORTS_AUTORISES:
                    violations.append(f"import {alias.name}")
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            if racine not in IMPORTS_AUTORISES:
                violations.append(f"from {noeud.module} import ...")
        elif isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            if nom in APPELS_INTERDITS:
                violations.append(f"appel {nom}()")
        elif isinstance(noeud, ast.Attribute):
            if noeud.attr in ATTRIBUTS_INTERDITS:
                violations.append(f"attribut .{noeud.attr}")
    return violations


def _definitions_organe(source: str) -> set[str]:
    """Les noms definis AU NIVEAU MODULE par un source d'organe."""
    noms: set[str] = set()
    arbre = ast.parse(source)
    for noeud in arbre.body:
        if isinstance(noeud, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            noms.add(noeud.name)
        elif isinstance(noeud, ast.Assign):
            for cible in noeud.targets:
                if isinstance(cible, ast.Name):
                    noms.add(cible.id)
        elif isinstance(noeud, ast.AnnAssign) and isinstance(noeud.target, ast.Name):
            noms.add(noeud.target.id)
    return noms


class TestPureteDuModule:
    """Un module pur ne lit rien, n'ecrit rien, ne parle a personne."""

    def test_le_module_ne_viole_pas_la_purete(self):
        assert _violations_purete(MODULE_SOURCE) == []

    def test_le_module_n_importe_que_re_et_le_typage(self):
        arbre = ast.parse(MODULE_SOURCE)
        imports: set[str] = set()
        for noeud in ast.walk(arbre):
            if isinstance(noeud, ast.Import):
                imports.update(a.name for a in noeud.names)
            elif isinstance(noeud, ast.ImportFrom):
                imports.add(noeud.module or "")
        assert imports == {"__future__", "re"}, imports

    def test_le_module_n_importe_pas_l_organe(self):
        arbre = ast.parse(MODULE_SOURCE)
        for noeud in ast.walk(arbre):
            if isinstance(noeud, ast.ImportFrom):
                assert (noeud.module or "") != "grain_tag"
            elif isinstance(noeud, ast.Import):
                for alias in noeud.names:
                    assert alias.name != "grain_tag"

    def test_le_temoin_negatif_detecte_un_import_interdit(self):
        sabotage = MODULE_SOURCE + "\n\nimport os\n"
        violations = _violations_purete(sabotage)
        assert violations, "le temoin n'a rien vu : le controle est AVEUGLE"
        assert "import os" in violations, violations

    def test_le_temoin_negatif_detecte_une_lecture_de_fichier(self):
        sabotage = (
            MODULE_SOURCE
            + "\n\ndef _sabotage():\n"
            + "    with open('fichier.txt', encoding='utf-8') as f:\n"
            + "        return f.read()\n"
        )
        violations = _violations_purete(sabotage)
        assert violations, "le temoin n'a rien vu : le controle est AVEUGLE"
        assert "appel open()" in violations, violations

    def test_le_temoin_negatif_detecte_un_print(self):
        sabotage = MODULE_SOURCE + "\n\ndef _sabotage():\n    print('x')\n"
        violations = _violations_purete(sabotage)
        assert violations, "le temoin n'a rien vu : le controle est AVEUGLE"
        assert "appel print()" in violations, violations

    def test_le_temoin_negatif_detecte_une_horloge(self):
        sabotage = (
            MODULE_SOURCE
            + "\n\nfrom datetime import datetime\n\n\n"
            + "def _sabotage():\n    return datetime.now()\n"
        )
        violations = _violations_purete(sabotage)
        assert violations, "le temoin n'a rien vu : le controle est AVEUGLE"
        assert any("datetime" in v for v in violations), violations

    def test_le_temoin_negatif_detecte_un_code_de_sortie(self):
        sabotage = (
            MODULE_SOURCE
            + "\n\nimport sys\n\n\ndef _sabotage():\n    sys.exit(1)\n"
        )
        violations = _violations_purete(sabotage)
        assert violations, "le temoin n'a rien vu : le controle est AVEUGLE"
        assert any("sys" in v for v in violations), violations


# ---------------------------------------------------------------------------
# L'ORGANE expose les noms deplaces, sans les redefinir
# ---------------------------------------------------------------------------

class TestExpositionParLOrgane:
    """L'organe ne decide plus : il reexporte le module pur."""

    def test_l_organe_expose_toutes_les_fonctions_deplacees(self):
        for nom in FONCTIONS_DEPLACEES:
            assert hasattr(gt, nom), f"l'organe n'expose plus {nom}"
            assert callable(getattr(gt, nom)), f"{nom} n'est pas appelable"

    def test_les_fonctions_sont_des_pointeurs_vers_le_module(self):
        for nom in FONCTIONS_DEPLACEES:
            assert getattr(gt, nom) is getattr(parse, nom), (
                f"{nom} n'est pas un alias du module pur"
            )

    def test_l_organe_expose_les_constantes_deplacees(self):
        for nom in CONSTANTES_DEPLACEES:
            assert hasattr(gt, nom), f"l'organe n'expose plus {nom}"
            assert getattr(gt, nom) is getattr(parse, nom), (
                f"{nom} n'est pas relu du module pur"
            )

    def test_l_organe_importe_les_noms_du_module_pur(self):
        arbre = ast.parse(ORGAN_SOURCE)
        importes: set[str] = set()
        for noeud in ast.walk(arbre):
            if isinstance(noeud, ast.ImportFrom) and noeud.module == "grain_tag_parse":
                importes.update(alias.name for alias in noeud.names)
        manquants = set(FONCTIONS_DEPLACEES) - importes
        assert not manquants, f"noms non importes du module pur : {sorted(manquants)}"

    def test_l_organe_ne_redefinit_aucune_fonction_deplacee(self):
        definitions = _definitions_organe(ORGAN_SOURCE)
        redefinies = definitions & set(FONCTIONS_DEPLACEES)
        assert not redefinies, (
            f"l'organe redefinit une fonction deplacee : {sorted(redefinies)}"
        )

    def test_l_organe_ne_redefinit_aucune_constante_deplacee(self):
        definitions = _definitions_organe(ORGAN_SOURCE)
        redefinies = definitions & set(CONSTANTES_DEPLACEES)
        assert not redefinies, (
            f"l'organe redefinit une constante deplacee : {sorted(redefinies)}"
        )

    def test_le_temoin_negatif_detecte_une_redefinition(self):
        sabotage = (
            ORGAN_SOURCE
            + "\n\ndef parse_grain_tag(body):\n    return None\n"
        )
        assert "parse_grain_tag" in _definitions_organe(sabotage), (
            "le controle ne voit pas une redefinition : il est AVEUGLE"
        )


# ---------------------------------------------------------------------------
# Comportement : parse_grain_tag / extract_lane / lane_marker_residues
# ---------------------------------------------------------------------------

class TestParseGrainTag:
    def test_forme_canonique(self):
        g = parse.parse_grain_tag(
            "Grain: LIGHT/guard -- lane myia-po-2023:CoursIA\n\nbody"
        )
        assert g == {"tier": "LIGHT", "genre": "guard",
                     "lane": "myia-po-2023:CoursIA"}

    def test_forme_titre_et_gras(self):
        body = "## Grain\n\n" + BT + "MED/tooling (#8056)" + BT + " -- lane " + BT + "myia-po-2023:CoursIA" + BT
        assert parse.parse_grain_tag(body) == {
            "tier": "MED", "genre": "tooling", "lane": "myia-po-2023:CoursIA"}

    def test_grain_sans_deux_points(self):
        g = parse.parse_grain_tag("Grain LIGHT/guard -- lane myia-po-2025:CoursIA")
        assert g["tier"] == "LIGHT" and g["genre"] == "guard"

    def test_lane_absente(self):
        g = parse.parse_grain_tag("**Grain** : DEEP/research-code -- bridge #2")
        assert g == {"tier": "DEEP", "genre": "research-code", "lane": None}

    def test_absence_de_substance(self):
        assert parse.parse_grain_tag("aucun tag ici") is None
        assert parse.parse_grain_tag("") is None
        assert parse.parse_grain_tag(None) is None

    def test_prose_avant_le_tag_refusee(self):
        assert parse.parse_grain_tag("le grain MED/tooling suivant") is None


class TestExtractLane:
    def test_lane_simple(self):
        assert parse.extract_lane(
            "Grain: LIGHT/guard -- lane myia-po-2025:CoursIA"
        ) == "myia-po-2025:CoursIA"

    def test_lane_avec_espaces_et_accents(self):
        assert parse.extract_lane(
            "lane myia-po-2025:Microsoft VS Code"
        ) == "myia-po-2025:Microsoft VS Code"
        assert parse.extract_lane(
            "lane myia-ai-01:LivresAgites"
        ) == "myia-ai-01:LivresAgites"

    def test_date_nue_non_avalee(self):
        assert parse.extract_lane(
            "Grain: LIGHT/guard -- lane myia-po-2023:CoursIA 2026-08-23 -- x"
        ) == "myia-po-2023:CoursIA"

    def test_periode_finale_retiree(self):
        assert parse.extract_lane(
            "Grain: LIGHT/guard -- lane myia-po-2025:CoursIA."
        ) == "myia-po-2025:CoursIA"

    def test_marker_line_bare_avant_keyworde(self):
        ligne = "[RELEASED] Claim de myia-po-2026:CoursIA retire (lane myia-po-2023:CoursIA)"
        assert parse.extract_lane(ligne, marker_line=ligne) == "myia-po-2026:CoursIA"
        assert parse.extract_lane(ligne) == "myia-po-2023:CoursIA"

    def test_marker_line_seule_sans_keyword(self):
        assert parse.extract_lane(
            "texte sans mot cle",
            marker_line="[CLAIMED] myia-po-2025:CoursIA",
        ) == "myia-po-2025:CoursIA"

    def test_aucune_lane(self):
        assert parse.extract_lane("rien du tout") is None
        assert parse.extract_lane("") is None
        assert parse.extract_lane(None) is None


class TestLaneMarkerResidues:
    def test_periode_finale_signalee(self):
        assert parse.lane_marker_residues(
            "[CLAIMED] lane myia-po-2025:CoursIA."
        ) == ["trailing-period:myia-po-2025:CoursIA."]

    def test_date_nue_signalee(self):
        assert parse.lane_marker_residues(
            "[CLAIMED] lane myia-po-2023:CoursIA 2026-08-23 -- x"
        ) == ["bare-date:2026-08-23"]

    def test_ligne_propre(self):
        assert parse.lane_marker_residues(
            "[CLAIMED] lane myia-po-2025:CoursIA -- x"
        ) == []
        assert parse.lane_marker_residues(None) == []
        assert parse.lane_marker_residues("") == []


# ---------------------------------------------------------------------------
# Comportement : parse_short_header / parse_prev / close keywords
# ---------------------------------------------------------------------------

class TestParseShortHeader:
    def test_trio_en_ligne(self):
        body = (
            "Grain: MED/guard -- lane myia-po-2023:CoursIA-2\n\n"
            "Quoi: fix the parser for #9861\n"
            "Preuve: pytest -q\n"
            "Perimetre: scripts/grain_tag.py\n"
        )
        assert parse.parse_short_header(body) == {
            "quoi": "fix the parser for #9861",
            "preuve": "pytest -q",
            "perimetre": "scripts/grain_tag.py",
        }

    def test_gras_et_casse(self):
        body = "**Quoi** : split\n**Preuve** : lake build\n**Perimetre** : lean\n"
        assert parse.parse_short_header(body) == {
            "quoi": "split", "preuve": "lake build", "perimetre": "lean"}

    def test_forme_section_multiligne(self):
        body = (
            "## Quoi\n\n"
            "Premiere ligne.\nDeuxieme ligne.\n\n"
            "## Preuve\n\nsingle-line preuve\n"
        )
        sh = parse.parse_short_header(body)
        assert sh["quoi"] == "Premiere ligne. Deuxieme ligne."
        assert sh["preuve"] == "single-line preuve"
        assert sh["perimetre"] is None

    def test_forme_mixte_et_partielle(self):
        body = "Quoi: fix\n\n## Preuve\n\npytest -q\n\n## Perimetre\n\nscripts/x.py\n"
        sh = parse.parse_short_header(body)
        assert sh == {"quoi": "fix", "preuve": "pytest -q",
                      "perimetre": "scripts/x.py"}

    def test_mention_en_milieu_de_paragraphe_refusee(self):
        body = "Un paragraphe qui cite Quoi: la convention au milieu.\n"
        assert parse.parse_short_header(body)["quoi"] is None

    def test_entrees_vides(self):
        attendu = {"quoi": None, "preuve": None, "perimetre": None}
        assert parse.parse_short_header("") == attendu
        assert parse.parse_short_header(None) == attendu


class TestParsePrev:
    def test_prev_canonique_avec_pr(self):
        r = parse.parse_prev(
            "Grain: DEEP/lean -- lane myia-po-2025:CoursIA-2 -- prev: DEEP/learn #10912"
        )
        assert r == {"present": True, "exempt": False, "tier": "DEEP",
                     "genre": "learn", "pr_number": 10912}

    def test_prev_absent(self):
        r = parse.parse_prev("Grain: DEEP/lean -- lane myia-po-2025:CoursIA-2")
        assert r["present"] is False and r["tier"] is None and r["genre"] is None

    def test_prev_none_exempt(self):
        r = parse.parse_prev("Grain: LIGHT/guard -- prev: none (premier grain)")
        assert r == {"present": False, "exempt": True, "tier": None,
                     "genre": None, "pr_number": None}

    def test_entree_vide(self):
        r = parse.parse_prev(None)
        assert r["present"] is False and r["exempt"] is False


class TestCloseKeywords:
    def test_find_prev_close_keywords(self):
        hits = parse.find_prev_close_keywords("Grain: MED/fix -- prev: MED/fix #123")
        assert hits == [{"tier": "MED", "genre": "fix"}]

    def test_find_prev_close_keywords_genre_canonique_silencieux(self):
        assert parse.find_prev_close_keywords(
            "prev: MED/tooling #123"
        ) == []

    def test_find_prev_close_keywords_titre_strippe(self):
        hits = parse.find_prev_close_keywords("## Grain\nprev: LIGHT/closes #9")
        assert hits == [{"tier": "LIGHT", "genre": "closes"}]

    def test_find_prev_close_keywords_vide(self):
        assert parse.find_prev_close_keywords(None) == []
        assert parse.find_prev_close_keywords("") == []

    def test_find_close_keyword_pr_refs(self):
        hits = parse.find_close_keyword_pr_refs("Un fix qui fixes #10094 dans le texte")
        assert len(hits) == 1
        assert hits[0]["keyword"] == "fixes"
        assert hits[0]["number"] == 10094
        assert "span" in hits[0]

    def test_find_close_keyword_pr_refs_ignore_le_code_en_ligne(self):
        texte = "La citation " + BT + "fixes #10094" + BT + " est une citation."
        assert parse.find_close_keyword_pr_refs(texte) == []

    def test_find_non_closing_refs(self):
        hits = parse.find_non_closing_refs("See #12 ; Part of #34 ; Refs #56")
        assert [(h["keyword"], h["number"]) for h in hits] == [
            ("see", 12), ("part of", 34), ("refs", 56)]

    def test_refs_vides(self):
        assert parse.find_close_keyword_pr_refs(None) == []
        assert parse.find_non_closing_refs("") == []


# ---------------------------------------------------------------------------
# Comportement : masquage et nettoyage
# ---------------------------------------------------------------------------

class TestMasquage:
    def test_mask_code_spans_preserve_la_longueur(self):
        texte = "a " + BT + "code" + BT + " b\n" + BT * 3 + "\nbloc\n" + BT * 3 + "\nc"
        masque = parse.mask_code_spans(texte)
        assert len(masque) == len(texte)
        assert "code" not in masque and "bloc" not in masque
        assert masque.startswith("a ") and masque.endswith("c")

    def test_mask_fenced_blocks_garde_le_code_en_ligne(self):
        texte = "ligne " + BT + "inline" + BT + "\n" + BT * 3 + "\nfence\n" + BT * 3 + "\napres\n"
        masque = parse.mask_fenced_blocks(texte)
        assert len(masque) == len(texte)
        assert "inline" in masque
        assert "fence" not in masque
        assert masque.endswith("apres\n")

    def test_fence_non_fermee_masque_jusqua_la_fin(self):
        texte = "avant\n~~~\na\nb\n"
        masque = parse.mask_fenced_blocks(texte)
        assert masque.startswith("avant\n")
        assert "a" not in masque.split("\n", 1)[1].replace(" ", "")
        assert len(masque) == len(texte)

    def test_blank_keeping_shape_garde_les_retours_ligne(self):
        assert parse._blank_keeping_shape("a\r\nb") == " \r\n "

    def test_strip_title_hashes(self):
        flat = "## Grain\nvoir #9861\n- Quoi: fix #9861"
        out = parse._strip_title_hashes(flat)
        assert out.startswith("Grain\n")
        assert "voir #9861" in out
        assert "Quoi: fix #9861" in out
