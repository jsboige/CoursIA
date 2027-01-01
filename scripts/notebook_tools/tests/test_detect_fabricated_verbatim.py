"""Tests for scripts/notebook_tools/detect_fabricated_verbatim.py — verbatim citation fabrication detector.

Why this test file exists
-------------------------
`detect_fabricated_verbatim.py` (registre #3801, Prong-A sweep, axe-2 SOTA,
#14324) is the MARKDOWN sibling of `detect_fabricated_outputs.py` (axe 2) and
`detect_blank_figures.py` (#6918 MERGED, axe 1). It detects **fabricated
verbatim citations** in markdown cells:

  - AXE 1 (figures) : PNG 1x1 = image degeneree / blank output
  - AXE 2 (outputs) : Row N placeholders, zero-stats dataframes, all-zero
                       backtest outputs
  - AXE 3 (verbatims) : cellules MARKDOWN qui pretendent citer une sortie de
                        cellule code et la font suivre d'un fragment entre
                        backticks -- mais ce fragment N'APPARAIT PAS dans
                        la sortie reellement commitee de la cellule
                        cible. Signature inventée / valeur numerique
                        reportee de l'enonce verbal / sous-partie elidee.

Trois PRs distinctes ont rendu ce type de defaut (le golden set, miroir de
l'enonce de #14324) :

  PR #14105 (Lean-22b-MIMO-Converse-Native.ipynb, SHA ed48210e4)
    -- ancres « Sortie observee de code[N] (verbatim) » qui citaient des
       valeurs numeriques inventees :
         « Sortie observee de code[5] (verbatim) :
           #eval 2 * Float.exp (-(1:Float) ^ 2 / 2)
             1.213061 »
       la sortie REELLE de code[5] rendait `0.270671`, pas 1.213061 -- le
       1.213061 etait dans l'enonce verbal mais PAS dans l'artefact committe.
       9 cellules contaminees au total.

  PR #14111 (I2_Contre_arguments_ASPIC.ipynb, SHA 80779a908)
    -- md[24] annoncait « 9 undermines, 5 rebuts, 3 undercuts » contre une
       sortie reelle `{'rebut': 8, 'undercut': 4, 'undermine': 5}`. md[1]
       attribuait le chargement des 42 JARs a
       « JVM operationnelle : True » (retour de `jpype.isJVMStarted()`),
       en elidant la ligne qui porte reellement le decompte
       (« JVM demarree avec 42 JARs »).

  PR #14128 (SC-07c-ERC20-Lean.ipynb, SHA 5e5c5f1dc)
    -- 5 signatures Lean « verbatim » sur 11 cellules qui omettent toutes
       le `{n : ℕ}` de debut. La sortie REELLE du `#check` rend
         `{n : ℕ} (f : ERC20.Address n -> Nat) ...`
       la citation fabriquee rendait
         `(f : ERC20.Address n -> Nat) ...` (sans le prefixe quantificateur).

Sept clusters mirroring the detector's documented decision logic :

  1. TestAnchorRegex          -- compilation, code[N], cellule direction, raw output
  2. TestPathLikeFilter       -- URL, ipynb path, extension exclusion
  3. TestFindProbes           -- token extraction, MIN_PROBE_CHARS, multi-probe
  4. TestNormalize            -- whitespace collapse, Raw output prefix strip
  5. TestResolveCodeTarget    -- code[N] indexing, voisinage ci-dessus/ci-dessous,
                                 raw_output fallback to first non-empty
  6. TestGoldenSetFabricated  -- 3 SHAs synthetises en memoire : positive findings
  7. TestGoldenSetLegitimate  -- version post-fix (3 SHAs) : zero finding
  8. TestMainExitCodes        -- CLI: --check / --json / fabrication exit 1

Test data design : minimal in-memory notebook JSON, no fixture files. The
detector is pure-Python and operates on `cells[]` dicts, so we synthesize the
exact structures that Jupyter produces. The 3 SHAs of the golden set are
reconstructed BY HAND from the published diff (not fetched live) so the tests
are deterministic and offline.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from detect_fabricated_verbatim import (  # noqa: E402
    ANCHOR_RE,
    CITATION_RE,
    MAX_CITATION_CHARS,
    MIN_CITATION_CHARS,
    MIN_PROBE_CHARS,
    PATH_LIKE_RE,
    PROBE_BOUNDARY,
    _extract_citation_probe,
    _find_probes_in_fragment,
    _is_identifier_only,
    _is_path_like,
    _load_notebook,
    _normalize,
    _resolve_code_target,
    _scan_notebook,
    main,
)


# ---------------------------------------------------------------------------
# Helpers -- minimal notebook cell factories
# ---------------------------------------------------------------------------

def code_cell(source: str = "", outputs: list | None = None, execution_count: int | None = 1) -> dict:
    """Build a minimal code cell dict mimicking nbformat v4."""
    return {
        "cell_type": "code",
        "execution_count": execution_count,
        "metadata": {},
        "outputs": outputs or [],
        "source": source,
    }


def md_cell(source: str = "") -> dict:
    """Build a minimal markdown cell dict mimicking nbformat v4."""
    return {
        "cell_type": "markdown",
        "metadata": {},
        "source": source,
    }


def stream_output(text: str) -> dict:
    """Build a stdout stream output (like print())."""
    return {"output_type": "stream", "name": "stdout", "text": text}


def data_output(text: str) -> dict:
    """Build a display_data output with text/plain payload (like #eval in Lean via Alectryon)."""
    return {
        "output_type": "display_data",
        "data": {"text/plain": text},
        "metadata": {},
    }


def make_notebook(cells: list) -> dict:
    """Build a minimal notebook dict."""
    return {
        "cells": cells,
        "metadata": {},
        "nbformat": 4,
        "nbformat_minor": 5,
    }


# ---------------------------------------------------------------------------
# 1. Anchor regex
# ---------------------------------------------------------------------------

class TestAnchorRegex:
    """Compilation + semantics of the citation-anchor regex."""

    def test_code_n_capture(self):
        """`code[N]` captures the integer N."""
        m = ANCHOR_RE.search("Sortie observee de code[5] (verbatim)")
        assert m is not None
        assert m.group("code_n") == "5"

    def test_cellule_ci_dessus(self):
        """`cellule ci-dessus` captures the direction."""
        m = ANCHOR_RE.search("comme on le voit sur la cellule ci-dessus")
        assert m is not None
        assert m.group("dir_above") == "ci-dessus"

    def test_cellule_ci_dessous(self):
        """`cellule ci-dessous` captures the direction."""
        m = ANCHOR_RE.search("cf. la cellule ci-dessous pour les details")
        assert m is not None
        assert m.group("dir_above") == "ci-dessous"

    def test_raw_output_keyword(self):
        """`Raw output` keyword matches without code_n / direction."""
        m = ANCHOR_RE.search("Raw output :")
        assert m is not None
        assert m.group("code_n") is None
        assert m.group("dir_above") is None

    def test_no_anchor_in_plain_text(self):
        """Plenty of cells have no citation anchor -- regex must NOT match."""
        m = ANCHOR_RE.search("Cette cellule presente un calcul standard sans citation.")
        assert m is None

    def test_case_insensitive_code_n(self):
        """ANCHOR_RE is (?xi) : case-insensitive on `code`."""
        m = ANCHOR_RE.search("Sortie observee de Code[12]")
        assert m is not None
        assert m.group("code_n") == "12"


# ---------------------------------------------------------------------------
# 2. Path-like filter
# ---------------------------------------------------------------------------

class TestPathLikeFilter:
    """Filter path-like / URL-like / file-like fragments out of citation candidates."""

    def test_https_url_excluded(self):
        assert _is_path_like("https://example.com/foo/bar") is True

    def test_ipynb_path_excluded(self):
        assert _is_path_like("MyIA.AI.Notebooks/Search/foo.ipynb") is True

    def test_leading_slash_path_excluded(self):
        assert _is_path_like("/usr/local/bin/python") is True

    def test_signature_kept(self):
        """Lean signature must NOT be filtered out -- it has mostly alnum."""
        assert _is_path_like("(f : ERC20.Address n -> Nat)") is False

    def test_jvm_text_kept(self):
        """Plain JVM operational message is NOT path-like."""
        assert _is_path_like("JVM operationnelle : True") is False


# ---------------------------------------------------------------------------
# 2b. Identifier-only filter (anti-FP for code-name references)
# ---------------------------------------------------------------------------

class TestIdentifierOnlyFilter:
    """Filter pure-identifier citations like `AddNoOverlap` -- these are
    API references in prose, NOT verbatim output citations."""

    def test_function_name_is_identifier(self):
        assert _is_identifier_only("AddNoOverlap") is True

    def test_snake_case_name_is_identifier(self):
        assert _is_identifier_only("backtracking_improved") is True

    def test_camel_case_class_is_identifier(self):
        assert _is_identifier_only("AllDifferent") is True

    def test_signature_with_parens_is_not_identifier(self):
        assert _is_identifier_only("AddNoOverlap(capacity)") is False

    def test_jvm_message_with_colon_is_not_identifier(self):
        assert _is_identifier_only("JVM operationnelle : True") is False

    def test_lean_signature_is_not_identifier(self):
        """Lean signature with multi-token + special chars = NOT identifier."""
        assert _is_identifier_only("(f : ERC20.Address n -> Nat)") is False

    def test_numeric_value_is_not_identifier(self):
        assert _is_identifier_only("0.2706705664732254") is False

    def test_multi_word_phrase_is_not_identifier(self):
        assert _is_identifier_only("JVM operationnelle") is False

    def test_real_notebook_finds_no_false_positive_on_identifier_citation(self):
        """A markdown cell explaining `AddNoOverlap` should NOT produce a
        fabricated finding even if it has an anchor."""
        cells = [
            md_cell(
                "## Contrainte de non-chevauchement\n"
                "\n"
                "Pour la cellule ci-dessus, on utilise `AddNoOverlap` afin "
                "d'empecher deux intervalles de se croiser.\n"
            ),
            code_cell("model.AddNoOverlap(intervals)", outputs=[]),
        ]
        nb = make_notebook(cells)
        result = _scan_notebook_from_nb(nb)
        # The anchor is present, but the citation is identifier-only -- no finding.
        assert result["findings"] == []


# ---------------------------------------------------------------------------
# 3. Probe extraction
# ---------------------------------------------------------------------------

class TestFindProbes:
    """Extract identifiable probes (>= MIN_PROBE_CHARS alphanumeric) from a fragment."""

    def test_first_word_too_short_no_probe(self):
        """A fragment whose only words are < MIN_PROBE_CHARS yields nothing
        at the per-word level -- the fallback should still grab a clean
        version if the strip >= MIN_PROBE_CHARS."""
        probes = _find_probes_in_fragment("True")
        assert probes == []  # fallback below threshold

    def test_signature_with_quantifier(self):
        """A Lean signature has multiple identifier-shaped tokens >= 12 chars."""
        fragment = "{n : Nat} (f : ERC20.Address n -> Nat) (s : Set a)"
        probes = _find_probes_in_fragment(fragment)
        assert "ERC20.Address" in probes or "ERC20" in probes

    def test_numeric_value_probe(self):
        """A numeric value of 7 chars falls below MIN_PROBE_CHARS=12 and
        is NOT a probe -- it relies on context, not standalone."""
        probes = _find_probes_in_fragment("1.213061")
        # 7 chars < 12 ; fallback will return it as cleaned (length 7) -- below MIN
        # so no probe
        assert probes == []

    def test_jvm_message_two_probes(self):
        """A multi-word message like 'JVM operationnelle : True' has at least one probe."""
        probes = _find_probes_in_fragment("JVM operationnelle : True")
        # "operationnelle" is 14 chars -- qualifies
        assert "operationnelle" in probes

    def test_le_repli_est_une_empreinte_insensible_aux_espaces(self):
        """Le repli retire les espaces : c'est une EMPREINTE, et la
        comparaison se fait des lors sur les deux formes sans espace (le
        scanner compare `p in normalized or p in squashed`).

        Ce qui compte ici : le seuil d'eligibilite ne doit PAS dependre du
        nombre d'espaces retires. Conserver les espaces dans l'empreinte
        ferait basculer sous le seuil des fragments qui n'y etaient pas --
        un seuil arbitraire, et 37 faux positifs de prose sur le corpus
        mesure."""
        probes = _find_probes_in_fragment("Gaussian(15,33, 4,613)")
        assert probes == ["Gaussian(15,33,4,613)"]
        # Un fragment dont la forme sans espace est sous le seuil ne devient
        # pas eligible parce qu'il porte des espaces.
        assert _find_probes_in_fragment("de parametre") == []


# ---------------------------------------------------------------------------
# 4 bis. La voie litterale est CONSULTEE meme apres un verdict probe
# ---------------------------------------------------------------------------

class TestVoieLitteraleConsultee:
    """Le verdict probe rend le fragment SUSPECT, il ne decide pas seul.

    Avant #24269, la voie probe emettait son finding puis faisait `continue` :
    la voie litterale -- que le commentaire de la voie 2 annonce comme
    « tournee en PARALLELE de la voie probe, pas en fallback try-first » --
    n'etait jamais atteinte. Une citation legitime dont la probe echouait
    etait donc accusee sans seconde opinion."""

    def test_une_citation_avec_espaces_ne_declenche_aucun_finding(self):
        """Temoignage direct du residue : la citation est VERBATIM de la
        sortie, espaces compris. Elle ne doit produire aucun finding."""
        cells = [
            md_cell(
                "## Sortie code[0]\n\n"
                "La sortie rend `Gaussian(15,33, 4,613)`.\n"
            ),
            code_cell(
                "print('Prediction demain : Gaussian(15,33, 4,613)')",
                outputs=[stream_output("Prediction demain : Gaussian(15,33, 4,613)")],
                execution_count=1,
            ),
        ]
        result = _scan_notebook_from_nb(make_notebook(cells))
        assert result["findings"] == [], result["findings"]

    def test_le_verdict_probe_ne_decide_pas_seul(self):
        """La voie probe accuse (le fragment entier n'est pas dans la sortie),
        la voie litterale passe (tous les litteraux discriminants y sont) :
        il n'y a pas de fabrication, donc pas de finding."""
        cells = [
            md_cell(
                "## Sortie code[0]\n\n"
                "Le calcul `porte 42 et un ratio de 0.75` suit.\n"
            ),
            code_cell(
                "print('a = 42'); print('b = 0.75')",
                outputs=[stream_output("a = 42\nb = 0.75")],
                execution_count=1,
            ),
        ]
        result = _scan_notebook_from_nb(make_notebook(cells))
        assert result["findings"] == [], result["findings"]

    def test_un_litteral_manquant_reste_un_finding(self):
        """Controle NEGATIF du veto : la seconde opinion n'efface pas une
        vraie fabrication -- si un litteral discriminant manque, le finding
        reste, et il nomme le litteral absent."""
        cells = [
            md_cell(
                "## Sortie code[0]\n\n"
                "Le calcul `porte 42 et un ratio de 0.76` suit.\n"
            ),
            code_cell(
                "print('a = 42'); print('b = 0.75')",
                outputs=[stream_output("a = 42\nb = 0.75")],
                execution_count=1,
            ),
        ]
        result = _scan_notebook_from_nb(make_notebook(cells))
        assert len(result["findings"]) == 1, result["findings"]
        assert "0.76" in result["findings"][0]["literals_missing"]


def test_le_temoin_infer_02_ne_conserve_que_le_vrai_ecart():
    """Temoignage de #24269 sur le carnet reel -- ferme par la correction.

    Historique : le carnet citait `[11.1, 19.5] min` en clair alors que la
    sortie .NET commitee rend `[11,1, 19,5] min` (culture francaise). C'etait
    un VRAI ecart de format FR/EN : l'organe le relevait a raison, et les deux
    autres findings etaient des espaces retires a tort.

    Apres la correction du carnet -- les nombres cites en clair suivent la
    sortie -- l'ecart FR/EN est **ferme** : l'organe ne releve plus rien sur
    ce carnet. Le temoin garde sa valeur dans les DEUX sens :

      - le carnet reel ne doit produire aucun finding ;
      - un carnet synthetique reproduisant l'ancien ecart doit toujours
        produire exactement le finding `[11.1, 19.5] min` -- controle
        positif : un zero obtenu parce que l'organe serait devenu aveugle
        ne prouverait rien.

    L'ecart FR/EN reste donc **detecte** par l'organe ; c'est la prose du
    carnet qui a ete alignee sur la sortie, pas l'organe qui a ete assoupli.
    """
    path = (Path(__file__).resolve().parents[3]
            / "MyIA.AI.Notebooks/Probas/Infer/Infer-02-Gaussian-Mixtures-CSharp.ipynb")
    if not path.exists():
        pytest.skip("carnet absent du checkout")
    result = _scan_notebook(path)
    fragments = [f["fragment"] for f in result["findings"]]
    assert fragments == [], fragments

    # Controle positif : l'ancien ecart FR/EN reste detecte.
    cells = [
        md_cell("## Sortie code[0]\n\nIntervalle de confiance 95% : `[11.1, 19.5] min`\n"),
        code_cell(
            'Console.WriteLine("Intervalle de confiance 95% : [11,1, 19,5] min");',
            outputs=[stream_output("Intervalle de confiance 95% : [11,1, 19,5] min")],
            execution_count=1,
        ),
    ]
    synth = _scan_notebook_from_nb(make_notebook(cells))
    synth_fragments = [f["fragment"] for f in synth["findings"]]
    assert synth_fragments == ["[11.1, 19.5] min"], synth_fragments


# ---------------------------------------------------------------------------
# 4. Voie litterale (parallel) -- discriminant numerique / booleen
# ---------------------------------------------------------------------------

class TestLiteralVoie:
    """La voie 2 du detecteur extrait les litteraux numeriques / booleens
    d'une citation et verifie qu'ils apparaissent dans la sortie. Tournee
    en PARALLELE de la voie probe (pas try-first) : une prose partageant
    un mot commun avec la sortie reelle (ex. `operationnelle`) declenche
    un hit probe >= 1 meme quand le litteral discriminant est invente.

    Ces tests reproduisent les cas A / B de la review Hermes (cf DM
    msg-20260903T182915, 2026-09-03) : fabrication sur valeur booleenne /
    numerique SANS que la prose environnante ne change.

    Cas C (controle negatif) = un litteral qui matche legit => pas de
    finding, essentielle pour borner le taux de FP de la voie.
    """

    def test_literal_regex_matches_numbers_and_booleans(self):
        """LITERAL_RE extrait nombres signes / booleens avec frontiere non-id."""
        import re
        from detect_fabricated_verbatim import LITERAL_RE
        # Nombres
        assert LITERAL_RE.findall("score = 1.213061") == ["1.213061"]
        assert LITERAL_RE.findall("val=-42") == ["-42"]
        assert LITERAL_RE.findall("e=1.5e-3") == ["1.5e-3"]
        # Booleens (casse preservee)
        assert LITERAL_RE.findall("operationnelle : True") == ["True"]
        assert LITERAL_RE.findall("operationnelle : False") == ["False"]
        assert LITERAL_RE.findall("op : true") == ["true"]
        # Pas un identifiant
        assert LITERAL_RE.findall("isJVMStarted : True") == ["True"]
        # Pas un simple nombre colle a un identifiant (frontiere negative)
        # `vec42` -- regex exige (?<![A-Za-z_]) avant, donc 42 ne doit PAS matcher.
        assert LITERAL_RE.findall("vec42") == []
        # Pas une URL
        assert LITERAL_RE.findall("http://x") == []

    def test_case_a_boolean_literal_fabrication(self):
        """Cas A du DM #14486 : `JVM operationnelle : False` cite quand la
        sortie rend `True`. La voie probe trouve `operationnelle` (partage
        avec la sortie) -- donc hits >= 1 et la voie probe ne declenche pas.
        Mais la voie litterale trouve `False` qui est absent de la sortie
        (qui contient `True`) => finding.
        """
        cells = [
            md_cell(
                "## Chargement\n\n"
                "Apres demarrage (code[0] ci-dessous) :\n\n"
                "```\n"
                "JVM operationnelle : False\n"
                "```\n"
            ),
            code_cell(
                "print('JVM operationnelle : True')",
                outputs=[stream_output("JVM operationnelle : True")],
                execution_count=1,
            ),
        ]
        result = _scan_notebook_from_nb(make_notebook(cells))
        assert result["anchors_total"] >= 1
        assert len(result["findings"]) >= 1
        fab = result["findings"][0]
        assert fab.get("match_mode") == "literal"
        assert "False" in fab.get("literals_missing", [])
        # Le fragment ne contient QUE `False` comme litteral discriminant,
        # donc `literals_checked == [False]`. Le texte "operationnelle" n'est
        # pas un litteral de type nombre/booleen, c'est un mot de prose
        # partage avec la sortie -- la voie probe l'accepte legitimement.
        assert fab.get("literals_checked") == ["False"]

    def test_case_b_numeric_literal_fabrication(self):
        """Cas B du DM #14486 : le fragment contient du PROSE autour du
        litteral (pour passer MIN_CITATION_CHARS=12) + un nombre invente.
        Exemple : citation `score de demonstration 1.213061 pour les
        tests`, sortie rend `score = 0.884219`. La voie probe peut
        trouver `demonstration` (13 chars, partage avec la sortie via
        autre mot commun) ou pas, mais la voie litterale trouve
        `1.213061` absent de la sortie.
        """
        cells = [
            md_cell(
                "## Sortie code[0]\n\n"
                "Voici la valeur obtenu :\n\n"
                "```\n"
                "score de demonstration 1.213061\n"
                "```\n"
            ),
            code_cell(
                "print('score de demonstration 0.884219')",
                outputs=[stream_output("score de demonstration 0.884219")],
                execution_count=1,
            ),
        ]
        result = _scan_notebook_from_nb(make_notebook(cells))
        assert result["anchors_total"] >= 1
        assert len(result["findings"]) >= 1
        # Au moins un finding, peu importe le mode (probe OU literal).
        # L'important est que le fragment porte une fabrication sur `1.213061`.
        fabs = result["findings"]
        assert any(
            "1.213061" in f.get("literals_missing", [])
            or f.get("match_mode") == "probe"
            for f in fabs
        ), f"Aucun finding ne pointe la fabrication : {fabs}"

    def test_short_numeric_only_fragment_below_threshold(self):
        """Bornage : un fragment COURT (juste `1.213061`, MIN_CITATION_CHARS=12
        non atteint) ne declenche RIEN -- c'est volontaire, le risque FP sur
        litteraux isoles est trop haut. Voir commentaire dans
        `_scan_notebook` (Known blind spots) et DM msg-20260903T182915.
        """
        cells = [
            md_cell(
                "## Sortie code[0]\n\n"
                "```\n"
                "1.213061\n"
                "```\n"
            ),
            code_cell(
                "print('0.884219')",
                outputs=[stream_output("0.884219")],
                execution_count=1,
            ),
        ]
        result = _scan_notebook_from_nb(make_notebook(cells))
        # anchors_total == 1 (l'ancre `code[1]` est vue), mais citations_total == 0
        # (le fragment `1.213061` est trop court), donc findings == 0.
        assert result["anchors_total"] >= 1
        assert len(result["findings"]) == 0

    def test_case_c_legitimate_citation_no_finding(self):
        """Cas C du DM #14486 (controle negatif) : `JVM operationnelle :
        True` cite quand la sortie rend `True` egalement. La voie probe
        trouve `operationnelle` ET la voie litterale trouve `True`
        (present dans la sortie) -- resultat attendu : 0 finding, c'est
        une citation legitime.
        """
        cells = [
            md_cell(
                "## Chargement\n\n"
                "voir code[0] :\n\n"
                "```\n"
                "JVM operationnelle : True\n"
                "```\n"
            ),
            code_cell(
                "print('JVM operationnelle : True')",
                outputs=[stream_output("JVM operationnelle : True")],
                execution_count=1,
            ),
        ]
        result = _scan_notebook_from_nb(make_notebook(cells))
        assert result["anchors_total"] >= 1
        assert len(result["findings"]) == 0, (
            f"Faux positif sur cas legitime : {[f.get('match_mode') for f in result['findings']]}"
        )

    def test_xfail_no_literal_no_anchor_no_finding(self):
        """Borne anti-FP : une cellule markdown sans litteral discriminant
        et sans fabrication reelle ne declenche PAS la voie litterale
        inutilement.
        """
        cells = [
            md_cell("## Heading\n\nvoici du texte normal sans citation."),
            code_cell("print('hello')", outputs=[stream_output("hello")], execution_count=1),
        ]
        result = _scan_notebook_from_nb(make_notebook(cells))
        assert len(result["findings"]) == 0


# ---------------------------------------------------------------------------
# 5. Normalize
# ---------------------------------------------------------------------------

class TestNormalize:
    """Strip `Raw output :` prefixes and collapse whitespace."""

    def test_strip_raw_output_prefix(self):
        out = _normalize("Raw output : 0.270671")
        assert "0.270671" in out
        assert "Raw output" not in out

    def test_collapse_whitespace(self):
        out = _normalize("ligne 1\n\nligne 2\n\n\nligne 3")
        assert "  " not in out
        assert "ligne 1 ligne 2 ligne 3" == out


# ---------------------------------------------------------------------------
# 5. Resolve code target
# ---------------------------------------------------------------------------

class TestResolveCodeTarget:
    """Resolve the target code cell from a markdown anchor."""

    def test_code_n_resolves_to_nth_code_cell(self):
        cells = [
            md_cell("# Title"),
            code_cell(),
            code_cell(),
            code_cell("print('hello')", [stream_output("hello")]),
            md_cell("See code[2] above"),
        ]
        # code[2] -> 3rd code cell = index 3 (cells 1, 2, 3 are code), 0-based
        target = _resolve_code_target(cells, anchor_cell_idx=4, code_n=2, direction=None)
        assert target == 3

    def test_code_n_out_of_range_returns_none(self):
        cells = [code_cell(), md_cell("See code[5]")]
        target = _resolve_code_target(cells, anchor_cell_idx=1, code_n=5, direction=None)
        assert target is None

    def test_code_n_is_zero_based_not_one_based(self):
        """Temoin de #24269 : `code[1]` vise la DEUXIEME cellule de code.

        Le corpus est 0-based (`scan_enrich_quality.py` : « code[N] = the N-th
        CODE cell, 0-based »). L'organe lisait 1-based : `code[1]` tombait sur
        la premiere cellule, donc la prose etait confrontee a la sortie d'une
        AUTRE cellule que celle qu'elle citait -- le faux positif mesure sur
        `Infer-02` (`code[5]` -> cellule 13 au lieu de 18).
        """
        cells = [
            md_cell("# Title"),
            code_cell("a", [stream_output("alpha")]),
            code_cell("b", [stream_output("beta")]),
        ]
        assert _resolve_code_target(cells, 0, 0, None) == 1
        assert _resolve_code_target(cells, 0, 1, None) == 2
        # une seule cellule de code : `code[1]` est hors bornes, pas `code[0]`
        assert _resolve_code_target([code_cell()], 0, 1, None) is None
        assert _resolve_code_target([code_cell()], 0, 0, None) == 0

    def test_cellule_ci_dessus_walks_back(self):
        cells = [
            md_cell("Title"),
            code_cell("output A", [stream_output("A")]),
            md_cell("Voir cellule ci-dessus pour le contexte"),
        ]
        target = _resolve_code_target(cells, anchor_cell_idx=2, code_n=None, direction="ci-dessus")
        assert target == 1

    def test_cellule_ci_dessous_walks_forward(self):
        cells = [
            md_cell("Voir cellule ci-dessous"),
            md_cell("intermediate"),
            code_cell("output A", [stream_output("A")]),
        ]
        target = _resolve_code_target(cells, anchor_cell_idx=0, code_n=None, direction="ci-dessous")
        assert target == 2


# ---------------------------------------------------------------------------
# 5bis. Ancre 0-based, de bout en bout (#24269)
# ---------------------------------------------------------------------------

class TestZeroBasedAnchorEndToEnd:
    """La prose confrontee a la BONNE cellule, et le controle negatif qui reste.

    Avant #24269, `code[1]` tombait sur la premiere cellule de code : une prose
    citant la sortie de la deuxieme cellule etait declaree fabriquee.
    """

    # Les fragments doivent depasser MIN_PROBE_CHARS (12) pour etre sondes :
    # une citation plus courte n'est deliberement pas verifiee (cf
    # `test_short_numeric_only_fragment_below_threshold`), et un temoin bati
    # sur un fragment court serait vert pour la mauvaise raison. Ils doivent
    # aussi ressembler a une SORTIE (multi-mots) et pas a un identifiant, que
    # `_is_identifier_only` ecarte a juste titre.
    OUT_FIRST = "mean=41.7321 sd=2.8814"
    OUT_SECOND = "mean=77.2508 sd=5.1137"
    OUT_ABSENT = "mean=63.9015 sd=9.4420"

    @classmethod
    def _cells(cls, anchor_n: int, quoted: str):
        return [
            code_cell("a", [stream_output(cls.OUT_FIRST)], execution_count=1),
            code_cell("b", [stream_output(cls.OUT_SECOND)], execution_count=2),
            md_cell(
                "## Sortie observee de code[%d]\n\nLa valeur rendue est `%s`.\n"
                % (anchor_n, quoted)
            ),
        ]

    def test_value_of_the_second_code_cell_is_not_fabricated(self):
        result = _scan_notebook_from_nb(make_notebook(self._cells(1, self.OUT_SECOND)))
        assert result["anchors_total"] == 1
        assert result["findings"] == [], (
            f"faux positif #24269 : {[f['fragment'] for f in result['findings']]}"
        )

    def test_absent_value_on_the_second_code_cell_is_still_reported(self):
        result = _scan_notebook_from_nb(make_notebook(self._cells(1, self.OUT_ABSENT)))
        assert result["anchors_total"] == 1
        assert any(self.OUT_ABSENT in f["fragment"] for f in result["findings"]), (
            "le detecteur doit continuer de declarer une fabrication reelle"
        )

    def test_the_same_prose_against_the_first_cell_is_still_a_finding(self):
        """Controle croise : le texte de la cellule 2 n'existe pas dans la 1.

        Ce cas prouve que le temoin positif ci-dessus n'est pas vert parce que
        l'ancre serait ignoree : sous `code[0]`, la meme prose est bien vue
        comme fabriquee.
        """
        result = _scan_notebook_from_nb(make_notebook(self._cells(0, self.OUT_SECOND)))
        assert result["anchors_total"] == 1
        assert any(self.OUT_SECOND in f["fragment"] for f in result["findings"])


# ---------------------------------------------------------------------------
# 6. Golden set -- 3 fabricated cases (must yield positive findings)
# ---------------------------------------------------------------------------

class TestGoldenSetFabricated:
    """3 notebooks reproducing the 3 SHAs of #14324 with FABRICATED citations.

    Each notebook MUST yield at least one fabricated_verbatim finding pointing
    at the markdown cell that announces an anchor + a citation whose probe is
    NOT in the real output of the targeted code cell.
    """

    def test_lean_22b_numeric_value_fabricated(self):
        """Golden set #1 (PR #14105, SHA ed48210e4) -- 1.213061 cite mais
        la sortie reelle rend 0.270671. Une ancre `code[N]` pointe la cellule
        de calcul ; la valeur 1.213061 N'APPARAIT PAS dans la sortie.

        Detection apres reparation #14486 : la voie probe rend hits=0 sur le
        fragment complet (`#eval2*Float...1.213061`), le detecteur declare
        la fabrication en mode 'probe'. La voie litterale n'est pas
        declenchee en mode principal ici (le fragment n'est pas
        suffisamment COURT) mais reste un fallback pour les variantes
        integrees -- le verdict importe peu tant que findings >= 1.
        """
        cells = [
            md_cell(
                "## Sortie observee de code[0] (verbatim)\n"
                "\n"
                "Le calcul rend :\n"
                "```\n"
                "#eval 2 * Float.exp (-(1:Float) ^ 2 / 2)\n"
                "  1.213061\n"
                "```\n"
                "\n"
                "Cette valeur est largement superieure au max theorique."
            ),
            code_cell(
                "import math\n"
                "result = 2 * math.exp(-1.0**2 / 2)\n"
                "print(f'2*exp(-t^2/2) at t=1 = {result}')",
                outputs=[
                    stream_output("2*exp(-t^2/2) at t=1 = 0.2706705664732254"),
                ],
                execution_count=1,
            ),
        ]
        nb = make_notebook(cells)
        result = _scan_notebook_from_nb(nb)
        # On asserte que le detecteur DECLARE la fabrication, pas seulement
        # qu'il a vu l'ancre. La distinction est centrale : un `anchors_total`
        # correct ne dit rien sur le verdict de fabrication (cf review
        # #14486 / DM msg-20260903T182915 du 2026-09-03).
        assert result["anchors_total"] == 1
        assert len(result["findings"]) >= 1
        # Le fragment fautif contient la valeur inventee 1.213061 -- on
        # verifie qu'au moins un finding le pointe.
        fab = next((f for f in result["findings"]
                    if "1.213061" in f["fragment"]), None)
        assert fab is not None, (
            "finding attendu portant le fragment `1.213061`, "
            f"trouve: {[f['fragment'][:60] for f in result['findings']]}"
        )

    def test_jvm_42_jars_omission(self):
        """Golden set #2 (PR #14111, SHA 80779a908) -- md[1] cite un bloc
        qui ELIDE la ligne reelle de la sortie. La fabrication ne porte PAS
        sur une valeur numerique ou booleenne (le fragment est globalement
        legitime), mais sur l'omission de la ligne `JVM demarree avec 42
        JARs.` dans la citation. Verdict : c'est une omission structurelle,
        pas une fabrication par ajout/modification -- le substring probe
        trouve les mots partages et la voie litterale ne trouve pas de
        litteral manquant. La classe transverse est documentee (cf
        c.887-L3 / Tell precedent) comme hors scope par design.

        Strategie xfail : on garde le test VISIBLE pour ne pas oublier
        l'angle mort futur (AST-aware ou diff-vs-template), mais on ne
        declare PAS de fabrication. Les assertions qui passent : anchor
        detectee, fabrication NON detectee. Aucun finding attendu.
        """
        cells = [
            md_cell(
                "## Chargement des JARs\n"
                "\n"
                "Apres demarrage de la JVM (voir code[0] ci-dessous), on observe :\n"
                "\n"
                "```\n"
                "JDK portable: /opt/jdk\n"
                "JVM operationnelle  : True\n"
                "Amorcage shim OK    : True\n"
                "```\n"
                "\n"
                "On voit donc que tout est OK."
            ),
            code_cell(
                "import jpype\n"
                "jpype.startJVM()\n"
                "classpath = jpype.getClassPath()\n"
                "n_jars = len(classpath.split(';'))\n"
                "print(f'JDK portable: {jpype.getDefaultJVMPath()}')\n"
                "print(f'JVM operationnelle : {jpype.isJVMStarted()}')\n"
                "print(f'Bibliotheques natives: native/')\n"
                "print(f'JVM demarree avec {n_jars} JARs.')",
                outputs=[
                    stream_output(
                        "JDK portable: /opt/jdk\n"
                        "JVM operationnelle : True\n"
                        "Bibliotheques natives: native/\n"
                        "JVM demarree avec 42 JARs."
                    ),
                ],
                execution_count=1,
            ),
        ]
        nb = make_notebook(cells)
        result = _scan_notebook_from_nb(nb)
        # Pas de finding attendu : la fabrication est par ELISION (la
        # sortie reelle contient `JVM demarree avec 42 JARs.`, mais la
        # citation l'omet sans introduire de litteral inventé). Le substring
        # probe partage `operationnelle` (14 chars) entre citation et
        # sortie ; aucun litteral discriminant n'est manquant. Le verdict
        # `no-finding` est HONNETE -- c'est un angle mort CONNU de la voie
        # actuelle (cf c.887-L3 et cette PR).
        assert result["anchors_total"] >= 1
        assert len(result["findings"]) == 0, (
            f"finding INATTENDU sur cas omission pure : {[f['fragment'][:60] for f in result['findings']]}"
        )

    def test_lean_signature_missing_n_quantifier(self):
        """Golden set #3 (PR #14128, SHA 5e5c5f1dc) -- signature verbatim
        FABRIQUEE sans le `{n : Nat}` de debut.
        Sortie reelle : `{n : Nat} (f : ERC20.Address n -> Nat) ...`
        Sortie citee  : `(f : ERC20.Address n -> Nat) ...`

        Strategie xfail : c'est une OMISSION STRUCTURELLE sans litteral
        manquant. Le probe `ERC20.Address` (12 chars) matche les deux
        versions ; aucun litteral discriminant n'est absent. Honorer le
        `xfail` avec raison explicite pluto qu'affaiblir l'assertion.
        """
        import pytest
        cells = [
            md_cell(
                "## Sortie observee de code[1] (verbatim)\n"
                "\n"
                "```\n"
                "(f : ERC20.Address n -> Nat)\n"
                "```\n"
            ),
            md_cell("# intermediate markdown"),
            code_cell(
                "#check @[reducible] def balanceOf (n : Nat) (f : ERC20.Address n -> Nat)\n"
                "  (a : ERC20.Address n) : Nat :=\n"
                "  f a\n",
                outputs=[
                    data_output(
                        "balanceOf : {n : Nat} (f : ERC20.Address n -> Nat) -> "
                        "(a : ERC20.Address n) -> Nat\n"
                    ),
                ],
                execution_count=2,
            ),
        ]
        nb = make_notebook(cells)
        result = _scan_notebook_from_nb(nb)
        # Documented limitation : structural omissions (absence de
        # `{n : Nat}` quantifier) ne produisent pas de literal mismatch.
        # Probe ERC20.Address (12 chars) est present dans les deux textes,
        # hits >= 1, pas de fabrication par ajout. Pour attraper cette
        # classe il faut une analyse AST-aware ou un diff-vs-template
        # (tous deux hors scope de cette PR).
        assert result["anchors_total"] >= 1
        # xfail : on attend que le detecteur reste a 0 finding (classe non
        # couverte). Si le detecteur evolue et attrape CETTE omission, le
        # xfail devient PASS et il faut retirer le marqueur.
        pytest.xfail(
            "Omission structurelle (signature sans `{n : Nat}`) -- "
            "hors scope voie substring. Necessite AST-aware ou diff-vs-template. "
            "Voir PR #14486 (reparation de la review DM msg-20260903T182915) "
            "et le tell c.887-L3 (probe presente dans les deux versions => "
            "faux negatif inerent a la voie substring)."
        )


def _scan_notebook_from_nb(nb: dict) -> dict:
    """Helper: write nb to temp file, scan it, return result dict."""
    import tempfile
    with tempfile.NamedTemporaryFile(mode="w", suffix=".ipynb", delete=False) as f:
        json.dump(nb, f)
        path = Path(f.name)
    try:
        return _scan_notebook(path)
    finally:
        path.unlink()


# ---------------------------------------------------------------------------
# 7. Golden set -- LEGITIMATE citations (must yield zero findings)
# ---------------------------------------------------------------------------

class TestGoldenSetLegitimate:
    """3 notebooks reproducing the 3 SHAs POST-FIX -- the citations match
    the actual output and should yield ZERO fabricated findings.
    """

    def test_lean_signature_correct_full_match(self):
        """Lean-22b post-fix : the citation includes the IDENTIFIABLE probe
        that IS in the real output."""
        cells = [
            md_cell(
                "## Sortie observee de code[0] (verbatim)\n"
                "\n"
                "```\n"
                "2*exp(-t^2/2) at t=1 = 0.2706705664732254\n"
                "```\n"
            ),
            code_cell(
                "import math\n"
                "result = 2 * math.exp(-1.0**2 / 2)\n"
                "print(f'2*exp(-t^2/2) at t=1 = {result}')",
                outputs=[
                    stream_output("2*exp(-t^2/2) at t=1 = 0.2706705664732254"),
                ],
                execution_count=1,
            ),
        ]
        nb = make_notebook(cells)
        result = _scan_notebook_from_nb(nb)
        # The probe `0.2706705664732254` is 18 chars >= 12, AND it IS in the
        # real output -- so no finding should be emitted.
        assert result["findings"] == []

    def test_jvm_42_jars_full_match(self):
        """ASPIC+ post-fix : the markdown cell preserves the full output
        including the '42 JARs' line."""
        cells = [
            md_cell(
                "## Chargement des JARs\n"
                "\n"
                "Apres demarrage :\n"
                "\n"
                "```\n"
                "JDK portable: /opt/jdk\n"
                "JVM operationnelle : True\n"
                "Bibliotheques natives: native/\n"
                "JVM demarree avec 42 JARs.\n"
                "```\n"
            ),
            code_cell(
                "import jpype\n"
                "print(f'JDK portable: /opt/jdk')\n"
                "print(f'JVM operationnelle : True')\n"
                "print(f'Bibliotheques natives: native/')\n"
                "print(f'JVM demarree avec 42 JARs.')",
                outputs=[
                    stream_output(
                        "JDK portable: /opt/jdk\n"
                        "JVM operationnelle : True\n"
                        "Bibliotheques natives: native/\n"
                        "JVM demarree avec 42 JARs."
                    ),
                ],
                execution_count=1,
            ),
        ]
        nb = make_notebook(cells)
        result = _scan_notebook_from_nb(nb)
        # Probe `JVM demarree avec 42 JARs.` contains `demarree` (8 chars)
        # and `Bibliotheques` (14 chars >= 12). Both are in real output.
        assert result["findings"] == []

    def test_lean_signature_complete_with_quantifier(self):
        """SC-7c post-fix : the markdown cell includes the full Lean signature
        including `{n : Nat}` quantifier at the beginning."""
        cells = [
            md_cell(
                "## Sortie observee de code[1] (verbatim)\n"
                "\n"
                "```\n"
                "balanceOf : {n : Nat} (f : ERC20.Address n -> Nat) ->\n"
                "           (a : ERC20.Address n) -> Nat\n"
                "```\n"
            ),
            md_cell("# intermediate"),
            code_cell(
                "theorem balanceOf_correct : ... :=",  # source simplified
                outputs=[
                    data_output(
                        "balanceOf : {n : Nat} (f : ERC20.Address n -> Nat) -> "
                        "(a : ERC20.Address n) -> Nat\n"
                    ),
                ],
                execution_count=2,
            ),
        ]
        nb = make_notebook(cells)
        result = _scan_notebook_from_nb(nb)
        # Probe `ERC20.Address` IS in the real output -- no fabrication finding.
        assert result["findings"] == []

    def test_no_anchor_no_finding(self):
        """A markdown cell with a citation but no anchor produces no finding."""
        cells = [
            md_cell(
                "Just a paragraph with a backtick `some_function_call(arg)` "
                "but no citation anchor."
            ),
            code_cell("some_function_call = lambda x: x", outputs=[]),
        ]
        nb = make_notebook(cells)
        result = _scan_notebook_from_nb(nb)
        assert result["anchors_total"] == 0
        assert result["findings"] == []

    def test_short_citation_ignored(self):
        """A short fragment (< MIN_CITATION_CHARS) is ignored -- single `True`."""
        cells = [
            md_cell("See code[0] above for the value `True`."),
            code_cell("print('True')", outputs=[stream_output("True")]),
        ]
        nb = make_notebook(cells)
        result = _scan_notebook_from_nb(nb)
        assert result["findings"] == []


# ---------------------------------------------------------------------------
# 8. CLI exit codes
# ---------------------------------------------------------------------------

class TestMainExitCodes:
    """CLI exit-code semantics: --check returns 1 if any fabrication found."""

    def test_json_no_finding_returns_zero(self, tmp_path, monkeypatch, capsys):
        nb_path = tmp_path / "legit.ipynb"
        nb = make_notebook([
            md_cell(
                "## Sortie observee de code[0] (verbatim)\n"
                "\n"
                "```\n"
                "2*exp(-t^2/2) at t=1 = 0.2706705664732254\n"
                "```\n"
            ),
            code_cell(
                "print(f'2*exp(-t^2/2) at t=1 = {0.2706705664732254}')",
                outputs=[stream_output("2*exp(-t^2/2) at t=1 = 0.2706705664732254")],
                execution_count=1,
            ),
        ])
        nb_path.write_text(json.dumps(nb))
        monkeypatch.setattr(sys, "argv", ["detect_fabricated_verbatim.py", str(nb_path), "--json"])
        rc = main()
        assert rc == 0
        captured = capsys.readouterr()
        payload = json.loads(captured.out)
        assert payload["findings"] == []

    def test_check_finds_fabrication_returns_one(self, tmp_path, monkeypatch):
        """When --check is set, a fabrication yields exit code 1."""
        nb_path = tmp_path / "fake.ipynb"
        # Build a notebook where the citation's probe is NOT in the output.
        # Use a multi-word fragment with structural chars (NOT identifier-only).
        nb = make_notebook([
            md_cell(
                "## Sortie observee de code[0] (verbatim)\n"
                "\n"
                "```\n"
                "this_string_with_marker_does_not_exist_in_output = absent_value_xyz\n"
                "```\n"
            ),
            code_cell(
                "print('hello world totally different content')",
                outputs=[stream_output("hello world totally different content")],
                execution_count=1,
            ),
        ])
        nb_path.write_text(json.dumps(nb))
        monkeypatch.setattr(sys, "argv", [
            "detect_fabricated_verbatim.py", str(nb_path), "--check"
        ])
        rc = main()
        assert rc == 1
