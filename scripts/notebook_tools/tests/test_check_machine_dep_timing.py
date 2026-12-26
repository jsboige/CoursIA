"""Tests de silence du detecteur dedie machine-dep timing (cf. #10158).

5 familles FP documentees + smoke test que le script tourne sans crasher sur
un corpus representatif.

Les tests utilisent ``scan_notebook_file`` (helper dedie) plutot que
d'invoquer le main CLI pour eviter le couplage a argparse. Le but est de
prouver la SEMANTIQUE des exemptions -- pas l'interface CLI (couverte par
un smoke test separe).
"""

from __future__ import annotations

import json
import sys
import tempfile
from pathlib import Path

# Permettre l'import du module parent (scripts/notebook_tools/) sans setup
# site-packages -- le projet n'est pas installe en editable.
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from check_machine_dep_timing import (  # noqa: E402
    _categorize,
    _collect_targets,
    _scan_notebook,
    _is_range_bound,
    _is_detached_approximate,
    _is_section_number,
    _is_unit_conversion,
    _is_code_constant_translation,
    _parse_numbers,
    _values_close,
    _COMPANION_CACHE,
    _repo_root,
    PROTOCOL_KEYWORDS,
    CONTENT_DURATION_CONSTRAINT_RE,
    DISTRIBUTION_KEYWORDS,
    TIMEOUT_LIMIT_RE,
    CATEGORY_WALLCLOCK,
    CATEGORY_DISTRIBUTION,
    CATEGORY_AMBIGUOUS,
    CATEGORY_DOMAIN_QUANTITY,
    STUDENT_PACING_RE,
    WALLCLOCK_KEYWORDS,
    DISTRIBUTION_KEYWORDS,
)

import pytest


# --------------------------------------------------------------------------- #
#  Helpers
# --------------------------------------------------------------------------- #
def _make_nb(cells: list[dict]) -> Path:
    """Ecrit un notebook JSON temporaire et renvoie son Path."""
    nb = {
        "cells": cells,
        "metadata": {},
        "nbformat": 4,
        "nbformat_minor": 5,
    }
    tmp = tempfile.NamedTemporaryFile(
        mode="w", suffix=".ipynb", delete=False, encoding="utf-8"
    )
    json.dump(nb, tmp, ensure_ascii=False)
    tmp.flush()
    tmp.close()
    return Path(tmp.name)


def _md_cell(source: str | list[str]) -> dict:
    """Construit une cellule markdown."""
    if isinstance(source, str):
        source = [source]
    return {"cell_type": "markdown", "metadata": {}, "source": source}


def _code_cell(source: str | list[str]) -> dict:
    """Construit une cellule code."""
    if isinstance(source, str):
        source = [source]
    return {"cell_type": "code", "metadata": {}, "source": source, "outputs": []}


# --------------------------------------------------------------------------- #
#  Smoke test : le script tourne sans crasher sur corpus mixte
# --------------------------------------------------------------------------- #
def test_scan_notebook_empty_path(tmp_path: Path) -> None:
    """Un chemin qui n'existe pas ou n'est pas un .ipynb -> liste vide."""
    # Ne leve jamais (cf. acceptance #10158 mode advisory).
    out = _scan_notebook(tmp_path / "does-not-exist.ipynb")
    assert out == []


def test_scan_notebook_unreadable_returns_empty(tmp_path: Path) -> None:
    """Un fichier corrompu / non-JSON -> liste vide, pas de crash."""
    bogus = tmp_path / "bogus.ipynb"
    bogus.write_text("{ not valid json", encoding="utf-8")
    assert _scan_notebook(bogus) == []


def test_scan_notebook_no_cells(tmp_path: Path) -> None:
    """Un notebook avec 0 cellule -> liste vide."""
    nb = tmp_path / "empty.ipynb"
    nb.write_text(json.dumps({"cells": [], "metadata": {}}), encoding="utf-8")
    assert _scan_notebook(nb) == []


# --------------------------------------------------------------------------- #
#  Famille FP #1 : sortie de cellule code (jamais signalee)
# --------------------------------------------------------------------------- #
def test_silence_on_code_cell_with_wallclock() -> None:
    """Une cellule code qui contient 'execution: 4.5 s' NE doit PAS etre signalee.

    Rationnel (cf. acceptance #10158) : une sortie de cellule porte la valeur
    reelle mesuree -- c'est sa fonction. Le drainage #9434 ne concerne que la
    PROSE statique, pas les outputs qui sont regenerees a chaque execution.
    """
    nb = _make_nb([_code_cell("Console.WriteLine($\"execution: 4.5 s\");")])
    try:
        assert _scan_notebook(nb) == []
    finally:
        nb.unlink()


# --------------------------------------------------------------------------- #
#  Famille FP #2 : deja conforme (tilde prefix)
# --------------------------------------------------------------------------- #
def test_silence_on_tilde_prefix_already_compliant() -> None:
    """Un '~10 s' (tilde prefix) est ORDRE DE GRANDEUR et NE doit PAS signaler.

    Rationnel : le mandat #9434 (H.1) accepte explicitement les ordres de
    grandeur en prose ('~10 s', '~quelques minutes'). Le drainage ne vise
    que les chiffres PRECIS, qui eux sont machine-dep.
    """
    nb = _make_nb([_md_cell("Le notebook prend ~10 s a s'executer.")])
    try:
        assert _scan_notebook(nb) == []
    finally:
        nb.unlink()


# --------------------------------------------------------------------------- #
#  Famille FP #3 : compte deterministe (H1 numbering, etc.)
# --------------------------------------------------------------------------- #
def test_silence_on_deterministic_count() -> None:
    """Un '3 iterations' / 'N=10 seeds' NE doit PAS etre signale.

    Rationnel : les comptes sont deterministes par construction, ils ne
    dependent pas du materiel. Le regex matche '3 iterations' mais ce n'est
    pas un temps d'horloge -- c'est un compte. (Le script cible les unites
    de duree ms/sec/min, pas les comptes, mais il arrive que 'iterations'
    ou 'seeds' soient captures par une regex large. NB: le test verifie que
    la regex NE capture PAS les comptes -- c'est le contrat du MACHINE_RE
    importe du detecteur canonique.)
    """
    nb = _make_nb([_md_cell("On execute 10000 iterations et 4 seeds.")])
    try:
        findings = _scan_notebook(nb)
        # '10000 iterations' n'est PAS capture par MACHINE_RE (pas d'unite de
        # duree) ; idem '4 seeds'. On attend donc 0 finding.
        assert findings == []
    finally:
        nb.unlink()


# --------------------------------------------------------------------------- #
#  Famille FP #4 : version / numero de release (deterministe, pas machine-dep)
# --------------------------------------------------------------------------- #
def test_silence_on_version_string() -> None:
    """Un 'Python 3.10' ou 'v1.2' NE doit PAS etre confondu avec un timing.

    Rationnel : MACHINE_RE ancre sur des unites de duree (ms/sec/min) ou un
    's' isole, pas sur des chiffres isoles. Une version est un identifiant
    deterministe -- pas une mesure de duree.
    """
    nb = _make_nb([_md_cell("Compatible Python 3.10 et PyTorch 2.5.")])
    try:
        assert _scan_notebook(nb) == []
    finally:
        nb.unlink()


# --------------------------------------------------------------------------- #
#  Famille FP #5 : parametre de distribution (bayesien/stat)
# --------------------------------------------------------------------------- #
def test_distribution_param_classified_as_such() -> None:
    """Un 'moyenne 15.33 min' dans un contexte distribution NE doit PAS etre
    classe wallclock -- c'est un parametre de modele, pas une duree machine.

    Rationnel : un 'moyenne 15.33 min' dans une cellule d'inference
    bayesienne est un parametre de distribution, pas un temps d'horloge.
    Le reviewer humain (cf. TAXONOMIE 3 classes) arbitrera distribution_param
    comme TN dur.
    """
    nb = _make_nb([_md_cell(
        "La posterior suit une Gaussian de moyenne 15.33 min et sigma 1.32 min."
    )])
    try:
        findings = _scan_notebook(nb)
        # Les 2 chiffres (15.33 min, 1.32 min) sont captures par MACHINE_RE.
        assert len(findings) >= 1
        # Mais ils sont classifies distribution_param, PAS wallclock.
        for f in findings:
            assert f["category"] == CATEGORY_DISTRIBUTION
            assert f["category"] != CATEGORY_WALLCLOCK
    finally:
        nb.unlink()


# --------------------------------------------------------------------------- #
#  Signal reel : un wall-clock strict DOIT etre signale
# --------------------------------------------------------------------------- #
def test_wallclock_signal_detected() -> None:
    """Un 'duree d'execution : 2.4 s' DOIT etre signale en categorie wallclock.

    C'est le test positif (l'inverse des 5 silences) : il verifie que le
    detecteur n'est PAS silencieux sur le cas qu'il est cense attraper.
    """
    nb = _make_nb([_md_cell("La duree d'execution est 2.4 s pour 1000 iterations.")])
    try:
        findings = _scan_notebook(nb)
        assert len(findings) >= 1
        # Au moins un finding est categorise wallclock (le contexte "duree
        # d'execution" force la classification).
        wallclock_findings = [f for f in findings if f["category"] == CATEGORY_WALLCLOCK]
        assert wallclock_findings, (
            f"Attendu >=1 wallclock, trouve {[f['category'] for f in findings]}"
        )
    finally:
        nb.unlink()


# --------------------------------------------------------------------------- #
#  Exemption pacing pedagogique (ligne entiere, cf. arbitrage 14:05:37Z)
# --------------------------------------------------------------------------- #
def test_silence_on_student_pacing_lines() -> None:
    """Les lignes 'Duree estimee : 45 minutes' sont exonerees (pacing etudiant).

    Rationnel : arbitrage user 14:05:37Z sur #9434 -- 200 FP elimines en
    exemptant les lignes de pacing H1/H2/H3 ('Duree estimee : ... minutes').
    Ce sont des estimations pedagogiques, pas des mesures de duree.
    """
    nb = _make_nb([
        _md_cell("## Duree estimee : 45 minutes"),
        _md_cell("**Notebook** : Introduction, 30-60 min selon niveau"),
    ])
    try:
        assert _scan_notebook(nb) == []
    finally:
        nb.unlink()


def test_student_pacing_regex_matches_duree() -> None:
    """Le regex STUDENT_PACING_RE detecte 'Duree estimee', 'Duree :', etc."""
    assert STUDENT_PACING_RE.search("Duree estimee : 45 minutes")
    assert STUDENT_PACING_RE.search("Duree : 30 min")
    assert STUDENT_PACING_RE.search("Duree du notebook : 1h")
    # Negatifs -- des mentions incidentes ne declenchent PAS l'exemption.
    assert not STUDENT_PACING_RE.search("La duree d'execution est 2.4 s")
    assert not STUDENT_PACING_RE.search("compute takes 5 sec")


# --------------------------------------------------------------------------- #
#  Extensions #10162 (c.1331+59) : parenhese + cellule de tableau + fourchette
# --------------------------------------------------------------------------- #
def test_student_pacing_regex_matches_paren() -> None:
    """CHANGES_REQUESTED #10162 : parenhese '(15 min)' en fin de titre de section.

    Rationnel : dans l'inventaire 978 findings wallclock, 533 etaient du pacing
    pedagogique cache dans des formes indirectes : '(15 min)' en fin de titre
    H1/H2/H3 ou '(1-2 min)' pour une fourchette. La regex doit maintenant
    matcher ces formes pour les exonerer.
    """
    assert STUDENT_PACING_RE.search("## Introduction aux Futures (15 min)")
    assert STUDENT_PACING_RE.search("### Bayes naif (1-2 min)")
    assert STUDENT_PACING_RE.search("Titre de section (30 sec)")
    # Negatif : parenthese non-pacing
    assert not STUDENT_PACING_RE.search("Voir annexe (page 12)")


def test_student_pacing_regex_matches_table_cell() -> None:
    """CHANGES_REQUESTED #10162 : cellule de tableau '| 15 min |' (sommaire).

    Rationnel : les sommaires de series utilisent typiquement un tableau
    markdown pour aligner 'Section | Duree' -- la cellule de droite est du
    pacing, pas une duree machine.
    """
    assert STUDENT_PACING_RE.search("| **1** | Introduction | 15 min |")
    assert STUDENT_PACING_RE.search("| Section | 1-2 min |")
    assert STUDENT_PACING_RE.search("| titre | 30 sec | notes |")
    # Negatif : pipe sans chiffre ou sans unite de duree
    assert not STUDENT_PACING_RE.search("| col1 | col2 |")


def test_silence_on_pacing_paren_title() -> None:
    """Le scan doit silencieux sur '## Titre (15 min)' -- c'est du pacing.

    Extrait reel observe dans l'inventaire : QC-Py-07-Futures-Forex-Python 24/24
    findings en cell[0] sommaire de la forme '| **1** | Introduction ... |'.
    """
    nb = _make_nb([
        _md_cell("# Module Futures (15 min)"),
        _md_cell("## Sous-section (1-2 min)"),
    ])
    try:
        assert _scan_notebook(nb) == []
    finally:
        nb.unlink()


def test_silence_on_pacing_table_cell() -> None:
    """Le scan doit silencieux sur les cellules de tableau de sommaire.

    Extrait reel observe dans l'inventaire : 533/978 findings du sommaire
    de QC-Py-07-Futures-Forex-Python cell[0] de la forme :
        | **1** | Introduction aux Futures | (15 min) |
        | **2** | Donnees de marche | (30 min) |
    Ces durees sont du pacing pedagogique, pas des wallclock.
    """
    nb = _make_nb([
        _md_cell(
            "| **#** | Section | Duree |\n"
            "| --- | --- | --- |\n"
            "| **1** | Introduction aux Futures | (15 min) |\n"
            "| **2** | Donnees de marche | (30 min) |\n"
            "| **3** | Strategie de base | (1-2 min) |"
        ),
    ])
    try:
        assert _scan_notebook(nb) == []
    finally:
        nb.unlink()


def test_silence_on_range_bound_estimate() -> None:
    """CHANGES_REQUESTED #10162 : fourchette/borne = soft signal.

    Rationnel : '1-2 min', '< 30 sec', '5+ min' sont des FOURCHETTES ou
    des BORNES -- comme `~`, ce sont des estimations d'ordre de grandeur,
    conformes au mandat #9434. Le scan NE doit PAS les signaler.
    """
    nb = _make_nb([
        _md_cell("Le solveur prend 1-2 min par iteration."),
        _md_cell("Reponse rapide : < 30 sec."),
        _md_cell("Cas lourd : 5+ min."),
    ])
    try:
        findings = _scan_notebook(nb)
        assert findings == [], f"Attendu 0 finding, trouve {findings}"
    finally:
        nb.unlink()


def test_is_range_bound_helper() -> None:
    """Le helper _is_range_bound detecte fourchette/borne autour du match."""
    # Fourchette : '...1-2 min...' -> match '2 min', prefix '1-'.
    line = "Le solveur prend 1-2 min par iteration."
    pos = line.index("2 min")
    assert _is_range_bound(line, pos, pos + len("2 min"))
    # Borne superieure : '< 30 sec'.
    line = "Reponse : < 30 sec."
    pos = line.index("30 sec")
    assert _is_range_bound(line, pos, pos + len("30 sec"))
    # Negatif : '4.5 sec' isole (pas de fourchette ni de borne).
    line = "Elapsed time : 4.5 sec."
    pos = line.index("4.5 sec")
    assert not _is_range_bound(line, pos, pos + len("4.5 sec"))


def test_domain_quantity_propagation_in_cell() -> None:
    """CHANGES_REQUESTED #10162 : FP-2 propagation per-cell domain_quantity.

    Rationnel : quand une cellule porte >=1 finding distribution_param, les
    autres findings wallclock de la MEME cellule basculent en domain_quantity
    -- l'unite de temps est le sujet du modele, pas une mesure d'execution.

    Extrait reel (paraphrase du cas fondateur Infer-2-Gaussian-Mixtures) :
    une cellule de plusieurs lignes ou la premiere ligne declare les
    parametres de la distribution (distribution_param), et une autre ligne
    utilise ces parametres comme variable modelisee -- ex '15 min de moins
    que la moyenne'. Les '15 min' de la 2eme ligne sont la variable
    modelisee (domain_quantity), pas une mesure wallclock.

    NB (#10178 Classe 5, c.1301+64) : on enleve les discriminants bayesiens
    ('trajet', 'observations', etc.) des lignes 2/3 pour tester la
    propagation per-cell en isolation. Sinon, la ligne 2 serait classee
    distribution_param DIRECTEMENT par les nouveaux discriminants, sans
    laisser la propagation s'exprimer.
    """
    nb = _make_nb([
        _md_cell(
            "Le modele suit une Gaussian de moyenne 15.33 min et sigma 1.32 min.\n"
            "\n"
            "La duree typique observee est de l'ordre de 15 minutes par trajet.\n"
            "La proportion de moins de 15 min est la metrique cle."
        ),
    ])
    try:
        findings = _scan_notebook(nb)
        assert len(findings) >= 2, f"Attendu >=2 findings, trouve {findings}"
        # Au moins un finding est distribution_param (le '15.33 min' / '1.32 min').
        has_distribution = any(
            f["category"] == CATEGORY_DISTRIBUTION for f in findings
        )
        assert has_distribution, f"Attendu >=1 distribution_param, categories={findings}"
        # Au moins un finding wallclock avant propagation (le '15 minutes' de
        # la ligne 2 -- pas de mot-cle distribution direct sur cette ligne,
        # donc reste wallclock au niveau ligne, et la propagation per-cell
        # doit basculer en domain_quantity).
        has_wallclock_before = any(
            f["category"] == CATEGORY_WALLCLOCK for f in findings
        )
        # Si la propagation per-cell s'applique, ces wallclock basculent en
        # domain_quantity. NB: si la ligne 2 a un mot-cle distribution
        # ('moyenne', 'distribution'), elle aussi serait distribution_param.
        # On choisit deliberement une ligne sans mot-cle distribution.
        assert has_wallclock_before or any(
            f["category"] == CATEGORY_DOMAIN_QUANTITY for f in findings
        ), (
            f"Attendu au moins un wallclock (avant/apres propagation) ou "
            f"un domain_quantity, categories={[f['category'] for f in findings]}"
        )
        # La propagation per-cell doit avoir bascule les wallclock en
        # domain_quantity.
        has_domain = any(
            f["category"] == CATEGORY_DOMAIN_QUANTITY for f in findings
        )
        assert has_domain, (
            f"Attendu >=1 domain_quantity (FP-2 propagation), "
            f"categories={[f['category'] for f in findings]}"
        )
        # Et AUCUN finding de cette cellule ne reste wallclock.
        wallclock_in_cell = [
            f for f in findings if f["category"] == CATEGORY_WALLCLOCK
        ]
        assert wallclock_in_cell == [], (
            f"Aucun wallclock attendu apres propagation, "
            f"mais trouve {wallclock_in_cell}"
        )
    finally:
        nb.unlink()


def test_sudoku13_positive_control_preserved() -> None:
    """Le controle positif Sudoku-13 reste detecte apres le fix.

    Rationnel : le detecteur est sense signaler les wallclock STRICTS. Meme
    apres l'extension STUDENT_PACING_RE (qui risque de tilter sur les
    titres) et le range-bound exemption (qui risque de tilter sur les
    fourchettes), un vrai wallclock strict reste detecte.

    Extrait reel (paraphrase du cas fondateur #10158) : un notebook
    d'optimisation Sudoku rapporte 'duree d'execution : 2.4 s pour 1000
    iterations' -- c'est le controle positif canonique.
    """
    nb = _make_nb([
        _md_cell("# Sudoku-13 -- benchmark solveur DLX"),
        _md_cell(
            "La duree d'execution est 2.4 s pour 1000 iterations. "
            "Le solveur a converge en 1.8 sec sur la grille 13x13."
        ),
    ])
    try:
        findings = _scan_notebook(nb)
        # Au moins un finding wallclock strict (le '2.4 s' et '1.8 sec').
        wallclock = [f for f in findings if f["category"] == CATEGORY_WALLCLOCK]
        assert wallclock, (
            f"Controle positif perdu : aucun wallclock trouve, "
            f"categories={[f['category'] for f in findings]}"
        )
    finally:
        nb.unlink()


# --------------------------------------------------------------------------- #
#  #10178 Classe 4 : contrainte de duree de CONTENU (longueur cible d'un media)
# --------------------------------------------------------------------------- #
def test_content_duration_constraint_regex_matches() -> None:
    """Le motif detecte les descripteurs de duree de CONTENU, pas d'execution.

    Rationnel (#10178 Classe 4) : « moins de 5 minutes pour YouTube Shorts » ou
    « 10 minutes pour un module de cours » sont des bornes du domaine video
    (longueur max du media produit), pas des durees machine. Le motif vise 5
    signaux univoques de contenu.
    """
    # Signaux positifs (chacun univoque de duree de contenu).
    assert CONTENT_DURATION_CONSTRAINT_RE.search("respecter des contraintes de duree (ex: 5 minutes)")
    assert CONTENT_DURATION_CONSTRAINT_RE.search("moins de 5 minutes pour YouTube Shorts")
    assert CONTENT_DURATION_CONSTRAINT_RE.search("exactement 10 minutes pour un module de cours")
    assert CONTENT_DURATION_CONSTRAINT_RE.search("la duree cible de la video est 30 secondes")
    assert CONTENT_DURATION_CONSTRAINT_RE.search("duree totale du clip : 2 minutes")
    assert CONTENT_DURATION_CONSTRAINT_RE.search("duree maximale autorisee : 60s")
    # Negatifs -- un vrai wallclock ne s'encadre pas ainsi.
    assert not CONTENT_DURATION_CONSTRAINT_RE.search("La duree d'execution est 2.4 s")
    assert not CONTENT_DURATION_CONSTRAINT_RE.search("Temps : 1M / 40 = 25,000 secondes = ~7 heures")
    assert not CONTENT_DURATION_CONSTRAINT_RE.search("compute took 3.5 sec on the GPU")


def test_categorize_content_duration_constraint_is_domain_quantity() -> None:
    """Une duree de contenu (contrainte de duree / Shorts / module) -> domain_quantity.

    Cas reel GenAI/Video cell[12] (#10178 Classe 4) : le « 5 minutes » est la
    longueur max d'un YouTube Shorts, pas un runtime. Le controle positif
    GenAI/Texte/10 cell[56] (throughput compute) reste wallclock.
    """
    # Ligne reelle GenAI/Video cell[12] (paraphrase ASCII conforme au notebook).
    line_video = (
        "les videos educatives doivent souvent respecter des contraintes de "
        "duree (ex: moins de 5 minutes pour YouTube Shorts)"
    )
    assert _categorize(line_video, "5 minutes") == CATEGORY_DOMAIN_QUANTITY
    # Controle positif : vrai throughput compute -> reste wallclock.
    line_throughput = "Temps : 1M / 40 = 25,000 secondes = ~7 heures"
    assert _categorize(line_throughput, "25,000 secondes") == CATEGORY_WALLCLOCK


def test_content_duration_constraint_fp_routed_to_domain_quantity() -> None:
    """Le FP GenAI/Video cell[12] (wallclock) est silencie en domain_quantity.

    Rationnel : le detecteur ne doit PLUS rapporter « 5 minutes » / « 10 minutes »
    comme wallclock quand la ligne encadre une contrainte de duree de contenu.
    Avant le fix : wallclock=2 sur ce notebook ; apres : wallclock=0 (les 2
    findings basculent en domain_quantity, categorie non-signalee par design).
    """
    nb = _make_nb([_md_cell(
        "**Contexte** : En production, les videos educatives doivent souvent "
        "respecter des contraintes de duree (ex: moins de 5 minutes pour "
        "YouTube Shorts, ou exactement 10 minutes pour un module de cours)."
    )])
    try:
        findings = _scan_notebook(nb)
        # Aucun finding wallclock (les 2 chiffres sont des durees de contenu).
        wallclock = [f for f in findings if f["category"] == CATEGORY_WALLCLOCK]
        assert not wallclock, (
            f"FP Classe 4 non corrige : wallclock trouve, "
            f"categories={[f['category'] for f in findings]}"
        )
        # Et au moins un finding route en domain_quantity (l'exemption agit).
        domain = [f for f in findings if f["category"] == CATEGORY_DOMAIN_QUANTITY]
        assert domain, (
            f"Aucun domain_quantity : l'exemption n'a pas route le finding, "
            f"categories={[f['category'] for f in findings]}"
        )
    finally:
        nb.unlink()


# --------------------------------------------------------------------------- #
#  Heuristiques de contexte : wall-clock vs distribution
# --------------------------------------------------------------------------- #
def test_wallclock_keywords_detect_execution_context() -> None:
    """Les mots-cle 'execution', 'wall-clock', 'elapsed' sont detectes."""
    assert WALLCLOCK_KEYWORDS.search("duree d'execution : 2.4 s")
    assert WALLCLOCK_KEYWORDS.search("wall-clock time was 50 ms")
    assert WALLCLOCK_KEYWORDS.search("elapsed: 1.2 sec")
    assert WALLCLOCK_KEYWORDS.search("solve took 3.5 s")


def test_distribution_keywords_detect_stat_context() -> None:
    """Les mots-cle 'moyenne', 'sigma', 'posterior' sont detectes."""
    assert DISTRIBUTION_KEYWORDS.search("Gaussian de moyenne 15.33 min")
    assert DISTRIBUTION_KEYWORDS.search("sigma=1.32, mu=0.0")
    assert DISTRIBUTION_KEYWORDS.search("posterior distribution over 3.5 sec")
    # NB: 'posterior' peut apparaitre dans un contexte wall-clock ; on prend
    # la priorite distribution dans ce cas (cf. _categorize).


def test_categorize_distribution_overrides_wallclock() -> None:
    """Si la ligne contient un mot distribution ET wall-clock, distribution
    gagne (parametre de modele prime sur contexte d'execution)."""
    line = "Posterior inference took 15.33 min with sigma 1.32"
    # 'inference' (wall-clock) ET 'Posterior'/'sigma' (distribution).
    # Distribution gagne.
    assert _categorize(line, "15.33 min") == CATEGORY_DISTRIBUTION


def test_categorize_wallclock_when_only_wallclock() -> None:
    """Ligne avec mot wall-clock seul -> wallclock."""
    line = "Elapsed time for solve : 4.5 sec"
    assert _categorize(line, "4.5 sec") == CATEGORY_WALLCLOCK


def test_categorize_ambiguous_only_when_neither() -> None:
    """Ligne sans mot-cle de contexte -> wallclock (defaut conservateur).

    Note: par design, on classe en wallclock plutot qu'ambiguous quand la
    regex matche sans contexte -- c'est le defaut conservateur qui fait
    remonter le finding au reviewer humain plutot que de le silencier.
    """
    line = "Performance is around 3.2 s with 100 iterations."
    # 'Performance' est wall-clock keyword (cf. WALLCLOCK_KEYWORDS).
    assert _categorize(line, "3.2 s") == CATEGORY_WALLCLOCK


# --------------------------------------------------------------------------- #
#  #10178 Classe 5 : discriminants bayesiens routent les durees de domaine
#                   (composante de melange, observation, trajet, ecart-type)
#                   vers distribution_param, pas wallclock.
#  Proposee par po-2024, c.66 (comment #5232772579) sur 14 + 45 findings FP
#  dans Infer-101 / Infer-2 (durees trajet velo). Falsifiable :
#    - PyMC-2 cell[17] : 3 wallclock -> 0 (composantes, observations)
#    - DecInfer-03 cell[18] : 2 wallclock -> 0 (Trajet: 60min -> 10min)
# --------------------------------------------------------------------------- #
def test_class5_distribution_keywords_composante_observation_trajet_ecarttype() -> None:
    """Les discriminants bayesiens sont detectes par DISTRIBUTION_KEYWORDS.

    Rationnel : un notebook qui modelise une grandeur temporelle (duree
    trajet, duree decision) voit ses N min/matches en wallclock alors que
    ce sont des parametres de domaine. La regex doit reconnaitre les
    discriminants bayesiens (composantes, observations, trajets,
    ecarts-types) comme contexte de distribution.

    Cas verbatim :
    - PyMC-2 cell[17] : 'La composante "normale" capture les trajets de
      11 a 20 minutes' (composantes + trajets)
    - DecInfer-03 cell[18] : 'Trajet: 60min -> 10min' (Trajet)
    - 'observations (13, 17, 16 min)' (observations)
    - 'ecart-type 4.14 min' (ecart-type)
    """
    assert DISTRIBUTION_KEYWORDS.search("composante normale")
    assert DISTRIBUTION_KEYWORDS.search("composantes de melange")
    assert DISTRIBUTION_KEYWORDS.search("observations (13, 17, 16 min)")
    assert DISTRIBUTION_KEYWORDS.search("5 nouveaux trajets (18, 25, 30)")
    assert DISTRIBUTION_KEYWORDS.search("Trajet: 60min -> 10min")
    assert DISTRIBUTION_KEYWORDS.search("ecart-type 4.14 min")
    assert DISTRIBUTION_KEYWORDS.search("ecart type de la posterieure")
    # Variantes avec trait d'union / sans trait d'union
    assert DISTRIBUTION_KEYWORDS.search("ecart-type")
    assert DISTRIBUTION_KEYWORDS.search("ecart type")


def test_class5_pymc2_composante_routed_to_distribution() -> None:
    """Verbatim PyMC-2 cell[17] : 3 wallclock 'X min(utes)' -> distribution_param.

    Cas reels (paraphrase conforme) :
    - 'La composante "normale" capture les trajets de 11 a 20 minutes'
    - 'La composante "exceptionnelle" capture les trajets de 28 a 35 minutes'
    - 'Les 3 observations extremes (28, 32, 35 min)'

    Apres le fix Classe 5 : tous les 'minutes' / 'min' dans une ligne qui
    contient 'composantes' / 'observations' / 'trajets' doivent etre
    classifies distribution_param.
    """
    line_a = (
        "La composante \"normale\" capture les trajets de 11 a 20 minutes"
    )
    assert _categorize(line_a, "20 minutes") == CATEGORY_DISTRIBUTION
    line_b = (
        "La composante \"exceptionnelle\" capture les trajets de 28 a 35 minutes"
    )
    assert _categorize(line_b, "35 minutes") == CATEGORY_DISTRIBUTION
    line_c = "Les 3 observations extremes (28, 32, 35 min)"
    assert _categorize(line_c, "35 min") == CATEGORY_DISTRIBUTION


def test_class5_decinfer4_trajet_routed_to_distribution() -> None:
    """Verbatim DecInfer-03 cell[18] : 'Trajet: 60min -> 10min' -> distribution_param.

    Cas reel (#10178 Classe 5, indice 2 notebook pedagogique) : un swing
    decisionnel sur la duree de trajet n'est pas un wallclock, c'est une
    quantite de domaine (attribut de la fonction de decision multi-criteres).
    """
    line = (
        "Un swing \"Prix: 500k -> 200k\" peut etre plus ou moins important "
        "qu'un swing \"Trajet: 60min -> 10min\""
    )
    # Premier match dans la ligne (regex cherche le 1er digit pattern).
    assert _categorize(line, "60min") == CATEGORY_DISTRIBUTION


def test_class5_does_not_break_sudoku13_control() -> None:
    """Les wallclock STRICTS Sudoku-13 restent detectes apres le fix Classe 5.

    Falsifiable : les wallclock STRICTS (TIMEOUT > 60 s, duree execution
    2.4 s, temps de banc d'essai en ms) ne contiennent PAS de discriminant
    bayesien (composantes, observations, trajets, ecart-type) et restent
    classes wallclock.

    Controle synthetique sur lignes verbatim de la cellule 43 de
    Sudoku-13-SymbolicAutomata-CSharp (banc d'essai). L'ancienne version
    scannait le notebook reel (attendu >= 25 wallclock) ; la vague #9434
    draine la serie Sudoku en continu (26 -> 0 sur ce notebook), un
    controle sur fichier reel re-casserait a chaque drain. Le sens du test
    (le fix Classe 5 ne recategorise pas les wallclock STRICTS non-bayesiens)
    est preserve tel quel.
    """
    # Lignes verbatim c43 (pre-drain) : aucun discriminant bayesien.
    strict_cases = [
        (
            "| Naif recursif | **C#** | 1,1 ms | **0,1 ms** | 2,4 ms |",
            "2,4 ms",
        ),
        (
            "| Naif recursif | Python | 16,3 ms | 1,7 ms | 43,8 ms |",
            "43,8 ms",
        ),
        (
            "| P1 Z3 `Distinct` (entiers) | z3-py | 23,3 ms | **25,2 s** | 74,4 ms |",
            "25,2 s",
        ),
        (
            "**unknown** (> 60 s) : la resolution ne se termine pas",
            "60 s",
        ),
    ]
    for line, snippet in strict_cases:
        assert _categorize(line, snippet) == CATEGORY_WALLCLOCK, (
            f"wallclock strict recategorise par le fix Classe 5 : "
            f"{_categorize(line, snippet)} pour {line!r}"
        )


def test_class5_pymc2_real_notebook_silenced() -> None:
    """Le notebook reel PyMC-2 cell[17] passe de 3 wallclock -> 0.

    Verifie directement sur le notebook reel cote owner. Skip si absent.
    """
    nb_path = (
        Path(__file__).resolve().parent.parent.parent.parent
        / "MyIA.AI.Notebooks"
        / "Probas"
        / "PyMC"
        / "PyMC-02-Gaussian-Mixtures-Python.ipynb"
    )
    if not nb_path.exists():
        import pytest
        pytest.skip(f"Notebook reel non trouve cote worker : {nb_path}")
    findings = _scan_notebook(nb_path)
    # Filtre sur cell[17] uniquement (cas verbatim Classe 5).
    cell17 = [f for f in findings if f.get("cell_index") == 17]
    wc = [f for f in cell17 if f["category"] == CATEGORY_WALLCLOCK]
    # Falsifiable : 0 wallclock sur cell[17] apres le fix.
    assert wc == [], (
        f"PyMC-2 cell[17] wallclock NON silencie : {[(f['snippet'], f['line'][:80]) for f in wc]}"
    )


# --------------------------------------------------------------------------- #
#  Edge case : notebook PII-governed
# --------------------------------------------------------------------------- #
def test_pii_governed_notebook_skipped(tmp_path: Path) -> None:
    """Les notebooks avec metadata.pii_no_output=True sont skippés.

    Rationnel : la prose de ces notebooks est gouv. par PII -- la sortie du
    detecteur les concernant est deconseillee pour eviter les faux positifs
    lies au contexte PII. Cf. _collect_targets.
    """
    # On teste _collect_targets : un notebook avec pii_no_output=True doit
    # etre filtre.
    from check_machine_dep_timing import _collect_targets
    # Creer un notebook pii_no_output=True dans un sous-dossier temporaire
    # de MyIA.AI.Notebooks/ equivalent -- on utilise directement _collect_targets
    # via monkeypatch.
    import argparse
    args = argparse.Namespace(
        all=True,
        json=True,
        check=True,
        paths=[],
    )
    # Le test verifie juste que la fonction n'inclut PAS les PII-governed dans
    # le scan -- on le teste indirectement en verifiant le filtre.
    # NB: ce test s'execute dans l'env de test ou MyIA.AI.Notebooks peut
    # ne pas exister ; on skip si le repo n'est pas accessible.
    if not (Path(__file__).resolve().parents[3] / "MyIA.AI.Notebooks").exists():
        pytest.skip("Hors env repo (MyIA.AI.Notebooks absent)")
    targets = _collect_targets(args)
    for t in targets:
        data = json.loads(t.read_text(encoding="utf-8"))
        assert data.get("metadata", {}).get("pii_no_output") is not True


# --------------------------------------------------------------------------- #
#  Main entry point : smoke test que l'argparse tient
# --------------------------------------------------------------------------- #
def test_main_runs_with_help(capsys: pytest.CaptureFixture) -> None:
    """Le main peut etre appele avec --help sans crash."""
    from check_machine_dep_timing import main
    with pytest.raises(SystemExit) as exc:
        main(["--help"])
    # --help exit code = 0
    assert exc.value.code == 0
    captured = capsys.readouterr()
    assert "machine-dep" in captured.out or "machine" in captured.out.lower()


def test_main_advisory_mode_exits_zero() -> None:
    """Mode advisory par defaut : exit 0 meme avec findings (cf. acceptance)."""
    from check_machine_dep_timing import main
    # On scan un chemin arbitraire qui peut etre vide -- exit 0 attendu.
    rc = main(["--all"])
    # Sur CI (avec MyIA.AI.Notebooks/ present), --all peut renvoyer 0 ou 1
    # selon --check, mais sans --check, c'est TOUJOURS 0 (mode advisory).
    assert rc == 0


# --------------------------------------------------------------------------- #
#  Residus #10169 : duree modelisee per-notebook + constante de protocole
#                   + --all resolu hors racine
# --------------------------------------------------------------------------- #
def test_silence_per_notebook_propagation_residu1() -> None:
    """Residu 1 #10169 : propagation per-NOTEBOOK domain_quantity.

    Rationnel : la propagation per-cell (passe 2) est trop etroite. Quand le
    notebook ENTIER porte >=1 ``distribution_param`` (une cellule Gaussienne),
    les wallclock des AUTRES cellules (sans mot-cle stat) basculent en
    ``domain_quantity`` -- l'unite de temps est le sujet du notebook, pas
    d'une cellule. Cas reel Infer-2-Gaussian-Mixtures : les moyennes ajustees
    ``| Ordinaire | 15.07 min |`` / ``| Extraordinaire | 26.69 min |`` sont la
    SORTIE du modele (obtenue par inference), pas une mesure d'execution.

    NB (#10178 Classe 5, c.1301+64) : on enleve les discriminants bayesiens
    ('Trajets') du texte de la cellule 2 pour tester la propagation
    per-NOTEBOOK en isolation. Sinon, 'Trajets normaux' serait classee
    distribution_param DIRECTEMENT par DISTRIBUTION_KEYWORDS Classe 5.
    """
    nb = _make_nb([
        # Cellule 1 : declare les parametres de la distribution (distribution_param).
        _md_cell(
            "## Modele\n"
            "Le melange suit une Gaussian de moyenne 15.33 min et sigma 1.32 min."
        ),
        # Cellule 2 : SEPARATE, sans mot-cle stat ni discriminant Classe 5.
        # Sans la passe per-notebook, les 15.07 / 26.69 resteraient wallclock
        # (la cellule 2 n'a aucun discriminant distribution).
        _md_cell(
            "## Resultats ajustes\n"
            "| Ordinaire | 15.07 min | Normaux : {13, 17, 16} |\n"
            "| Extraordinaire | 26.69 min | Longs : {20, 25, 25, 30} |"
        ),
    ])
    try:
        findings = _scan_notebook(nb)
        wallclock = [f for f in findings if f["category"] == CATEGORY_WALLCLOCK]
        assert wallclock == [], (
            f"Propagation per-notebook rate : wallclock residuel = {wallclock}"
        )
        domain = {f["snippet"]: f["category"] for f in findings
                  if f["category"] == CATEGORY_DOMAIN_QUANTITY}
        assert "15.07 min" in domain, (
            f"15.07 min (moyenne ajustee) attendue en domain_quantity: {domain}"
        )
        assert "26.69 min" in domain, (
            f"26.69 min (moyenne ajustee) attendue en domain_quantity: {domain}"
        )
    finally:
        nb.unlink()


def test_silence_protocol_constant_settle_delay_residu2() -> None:
    """Residu 2 #10169 : constante de protocole = domain_quantity, pas wallclock.

    Un ``settle_delay`` de canal de paiement (consensus) ne derive pas d'une
    machine a l'autre -- c'est un parametre du domaine. Cas reel SC-19-Ripple-XRP-Python
    cell[30] : « Le ``settle_delay`` est crucial... attendre 3600 secondes ».
    """
    nb = _make_nb([
        _md_cell(
            "**Note technique** : Le `settle_delay` est crucial pour la securite. "
            "Si Alice veut fermer le canal, elle doit attendre 3600 secondes "
            "pendant lesquelles Bob peut contester."
        ),
    ])
    try:
        findings = _scan_notebook(nb)
        wallclock = [f for f in findings if f["category"] == CATEGORY_WALLCLOCK]
        assert wallclock == [], (
            f"settle_delay 3600 secondes ne doit pas etre wallclock : {wallclock}"
        )
        assert any(f["category"] == CATEGORY_DOMAIN_QUANTITY for f in findings), (
            f"3600 secondes attendu en domain_quantity : {findings}"
        )
    finally:
        nb.unlink()


def test_silence_protocol_block_time_residu2() -> None:
    """Residu 2 #10169 : temps de bloc Ethereum = constante de protocole.

    Cas reel SC-23-Cross-Chain-Python : « 12 blocs Ethereum ... ». Le temps de bloc
    est un parametre de consensus, pas une duree machine.
    """
    nb = _make_nb([
        _md_cell("Finalite : 12 blocs Ethereum correspondent a environ 3 min."),
    ])
    try:
        findings = _scan_notebook(nb)
        wallclock = [f for f in findings if f["category"] == CATEGORY_WALLCLOCK]
        assert wallclock == [], (
            f"temps de bloc Ethereum ne doit pas etre wallclock : {wallclock}"
        )
        assert any(f["category"] == CATEGORY_DOMAIN_QUANTITY for f in findings)
    finally:
        nb.unlink()


def test_silence_detached_tilde_residu2() -> None:
    """Residu 2 #10169 : tilde detache ``~ 2 min`` = ordre de grandeur, on skip.

    Le ``MACHINE_RE`` colle ``~2 min`` est deja gere (snippet commence par ``~``).
    Ce test couvre la forme DETACHEE (espace entre marqueur et chiffre). La ligne
    est choisie SANS mot-cle protocole/distribution, pour isoler le comportement
    du tilde detache (sinon un mot-cle sauverait le finding par ailleurs).
    """
    nb = _make_nb([
        _md_cell("Estimation de convergence : ~ 2 min par appel."),
    ])
    try:
        findings = _scan_notebook(nb)
        snippets = [f["snippet"] for f in findings]
        assert "2 min" not in snippets, (
            f"Le tilde detache '~ 2 min' doit etre skip (ordre de grandeur) : "
            f"trouve {findings}"
        )
    finally:
        nb.unlink()


def test_is_detached_approximate_helper() -> None:
    """Le helper _is_detached_approximate couvre ~ et ≈, avec ou sans espace."""
    # `~ 2 min` : tilde + espace avant le chiffre.
    assert _is_detached_approximate("foo ~ 2 min", 6) is True   # '~ ' avant idx 6
    # `~2 min` : tilde colle (deja gere par MACHINE_RE, mais le helper le couvre).
    assert _is_detached_approximate("foo ~2 min", 5) is True
    # `≈ 2 min` : variante unicode.
    assert _is_detached_approximate("≈ 2 min", 2) is True
    # Sans tilde : pas un ordre de grandeur.
    assert _is_detached_approximate("duree 2 min", 6) is False


def test_bare_wallclock_still_detected_negative_control() -> None:
    """Controle negatif : sans tilde ni protocole ni distribution, un ``2 min``
    reste wallclock. Garantie que le detecteur n'est pas muet (cf. controle
    positif Sudoku-13 + celui-ci isole le comportement par defaut)."""
    nb = _make_nb([
        _md_cell("La duree d'execution est 2 min pour 1000 iterations."),
    ])
    try:
        findings = _scan_notebook(nb)
        assert any(f["category"] == CATEGORY_WALLCLOCK and f["snippet"] == "2 min"
                   for f in findings), (
            f"Un bare '2 min' sans marqueur doit rester wallclock : {findings}"
        )
    finally:
        nb.unlink()


def test_all_resolves_from_other_dir_residu3(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Residu 3 #10169 : ``--all`` resolu depuis la racine git, pas depuis le cwd.

    Invoque depuis un repertoire externe (tmp_path). ``_repo_root()`` utilise
    ``git rev-parse --show-toplevel`` (authoritatif), donc ``--all`` trouve les
    notebooks meme hors du repertoire du script. Advisory -> exit 0.
    """
    from check_machine_dep_timing import main
    if not (_repo_root() / "MyIA.AI.Notebooks").exists():
        pytest.skip("Hors env repo (MyIA.AI.Notebooks absent sous la racine git)")
    monkeypatch.chdir(tmp_path)
    rc = main(["--all"])
    assert rc == 0, (
        "--all invoque hors racine doit trouver les notebooks via git toplevel "
        "et sortir en advisory (exit 0)"
    )


def test_empty_explicit_scan_is_error_residu3(tmp_path: Path) -> None:
    """Residu 3 #10169 : un scan explicite vide = erreur bruyante (exit 1).

    Un path explicite inexistant ne doit PAS retourner un silent 0 (« Aucun
    notebook ») -- c'est exactement le piege qui apprend a la lane suivante
    qu'il n'y a rien a faire alors que l'outil a juste rate sa cible.
    """
    from check_machine_dep_timing import main
    bogus = tmp_path / "n'existe-pas.ipynb"
    rc = main([str(bogus)])
    assert rc == 1, (
        "Un path explicite inexistant doit echouer bruyamment (exit 1), "
        "pas retourner un silent 0"
    )


# --------------------------------------------------------------------------- #
#  Frontiere FP (frontier issue) : pacing-extension + planning-domain
# --------------------------------------------------------------------------- #
def test_silence_pacing_duration_with_lecture_qualifier() -> None:
    """Frontiere : « N min (lecture + execution) » = pacing (effort humain).

    Cas reel ICT-19-EnjeuBattery-Python cell[0] : « 45 min (lecture + execution
    sequentielle) ». C'est l'estimation d'effort demande a l'etudiant, pas une
    duree machine -- meme rationale que le pacing deja exempte (arbitrage
    jsboige 14:05:37Z #9434). La duree PRECEDE la parenthese (inhabituel), ce
    que le STUDENT_PACING_RE historique ratait.

    NB : on cible le qualificatif d'effort (lecture/cours/tp) precisement. La
    forme « moins de N » / « plus de N » n'est PAS exemptee -- c'est un signal
    de borne runtime ou de probabilite de domaine (ex P(trajet < 18 min)), pas
    de pacing (cf. brainstorm G.1 : sur-exemption cassait la propagation #10162).
    """
    assert STUDENT_PACING_RE.search("45 min (lecture + execution sequentielle). GPU-free.")
    assert STUDENT_PACING_RE.search("90 min (cours magistral + TP)")
    # Sans qualificatif d'effort : reste un finding (pas pacing).
    assert not STUDENT_PACING_RE.search("La duree d'execution est 45 min.")
    # « moins de N » / « plus de N » n'est PAS pacing (borne runtime/domaine).
    assert not STUDENT_PACING_RE.search("converge en plus de 10 min sur les gros cas")


def test_plan_table_cost_routed_to_domain_quantity() -> None:
    """Frontiere : « N + M = K min » = cout d'action dans une table de plan.

    Cas reel Planners-08-Temporal-Python cell[37] : « | D1 | A -> B | 5 + 4 = 9 min | ».
    Le « 9 min » est la duree DETERMINISTE d'une livraison drone (somme acces +
    vol), pas une duree machine. Routed vers domain_quantity (compte, visible),
    pas wallclock.

    On verifie via _categorize : la ligne porte l'arithmetique de cout -> le
    snippet « 9 min » est classe domain_quantity.
    """
    line = "| D1 | A -> B | 5 + 4 = 9 min | Drone 0 ou 1 |"
    assert _categorize(line, "9 min") == CATEGORY_DOMAIN_QUANTITY
    line2 = "Duree totale : 0 + 6 = 6 min pour la livraison D2."
    assert _categorize(line2, "6 min") == CATEGORY_DOMAIN_QUANTITY


def test_plan_cost_regex_does_not_overreach_real_wallclock() -> None:
    """Controle negatif : un vrai wallclock sans arithmetique de cout reste wallclock.

    Garantie que le motif « N + M = K unit » est precis. Sudoku-13 (controle
    positif canonique) rapporte « 2.4 s pour 1000 iterations » -- aucune somme
    explicite `a + b = c unit` -> reste wallclock. Ce test isole le comportement.
    """
    line = "La duree d'execution est 2.4 s pour 1000 iterations."
    # Pas d'arithmetique de cout -> _categorize ne bascule pas en domain_quantity
    # via la branche plan-cost (WALLCLOCK_KEYWORDS 'execution' -> wallclock).
    assert _categorize(line, "2.4 s") == CATEGORY_WALLCLOCK


# --------------------------------------------------------------------------- #
#  CLI correctness #10445 (partie b) : --json/--check ne doivent pas jeter paths
# --------------------------------------------------------------------------- #
def _write_nb(path: Path, cells: list[dict] | None = None) -> Path:
    """Ecrit un notebook JSON valide a un chemin precis (pour _collect_targets)."""
    nb = {"cells": cells or [], "metadata": {}, "nbformat": 4, "nbformat_minor": 5}
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(nb), encoding="utf-8")
    return path


def test_collect_targets_honors_paths_with_json(tmp_path: Path, monkeypatch) -> None:
    """``--json chemin.ipynb`` doit scanner le chemin, pas le repo entier (#10445 b).

    Avant le fix, ``args.json`` dans la premiere branche de ``_collect_targets``
    impliquait ``--all`` : le chemin explicite etait jete, le glob repo-entier
    s'executait. Incident merge-gate #10442 : 215 timings repo attribues a 1
    notebook qui en contribuait 0. Ce test epingle qu'un ``paths`` explicite
    prime sur ``--json``, ET qu'un leurre sous le glob ``MyIA.AI.Notebooks/``
    n'est PAS scanne.
    """
    import argparse

    import check_machine_dep_timing as m

    # Cible explicite (hors MyIA.AI.Notebooks/ -- pas sous le glob) + leurre
    # sous le glob : avant le fix, le glob retournait [decoy] et ignorait target.
    target = _write_nb(tmp_path / "nb_target.ipynb")
    _write_nb(tmp_path / "MyIA.AI.Notebooks" / "famille" / "decoy.ipynb")
    monkeypatch.setattr(m, "_repo_root", lambda: tmp_path)

    args = argparse.Namespace(paths=[target], all=False, json=True, check=False)
    out = _collect_targets(args)
    # Un seul cible (target), le leurre sous le glob est exclu.
    assert out == [target]


def test_collect_targets_all_with_paths_warns(tmp_path: Path, monkeypatch, capsys) -> None:
    """``--all`` + paths force l'inventaire mais ne jette pas paths en silence (#10445 b).

    ``--all`` est le seul cas ou paths est legitimement ignore (semantique :
    forcer le scan complet). La regle « ne jamais jeter un argument en silence »
    exige un avertissement stderr explicite.
    """
    import argparse

    import check_machine_dep_timing as m

    target = _write_nb(tmp_path / "nb_target.ipynb")
    monkeypatch.setattr(m, "_repo_root", lambda: tmp_path)

    args = argparse.Namespace(paths=[target], all=True, json=False, check=False)
    _collect_targets(args)  # glob vide sous tmp_path -> [] mais le warn est emis
    err = capsys.readouterr().err
    assert "paths" in err.lower() and "ignore" in err.lower()


if __name__ == "__main__":
    pytest.main([__file__, "-v"])


# --------------------------------------------------------------------------- #
#  Tranche SymbolicAI #9434 (2026-08-19) : 6 classes FP nouvelles + frontieres
# --------------------------------------------------------------------------- #


def test_timeout_limit_re_real_instances() -> None:
    """Timeout/limite de config POSE sur le pipeline = parametre, pas mesure.

    Instances reelles (5 findings wallclock -> domain_quantity sur 5
    notebooks SymbolicAI) : Planners-7 c16, Lean-13 c25, FD-Legacy c3/c14,
    RDF.Net c69. Frontieres negaties : sans timeout/limite dans la ligne,
    la duree reste un wallclock potentiel -- pas d'exemption silencieuse.
    """
    for line in [
        "Lancons le solveur CP-SAT avec un timeout de 30 secondes et observons le makespan.",
        "le build s'execute via wsl_papermill avec un timeout de 15 minutes.",
        "Un timeout de 30 minutes est configure pour gerer les compilations longues.",
        "Le temps total est limité à 30 minutes",
        "Timeout = 30000,  // 30 secondes",
        "Gestion des timeouts (3 000 ms par defaut -- parametre de configuration)",
    ]:
        assert TIMEOUT_LIMIT_RE.search(line), f"attendu parametre timeout : {line}"
    assert not TIMEOUT_LIMIT_RE.search("Le run s'est termine en 30 secondes.")
    assert not TIMEOUT_LIMIT_RE.search("Resolution du modele en 15 minutes.")


def test_student_pacing_imperative_forms() -> None:
    """Pacing IMPERATIF et borne ADVISORY cold-start = attente de l'etudiant.

    Instances reelles : Lean-2 c45 « prenez 5 minutes pour lire », Lean-3
    c53 « (essayez 5 min) », Lean-10 c27 « Si ca prend plus de 15 minutes,
    interrompez », Lean-10 c54 « peut prendre 30 minutes a plusieurs
    heures ». Frontiere : le PASSE mesure « a pris plus de » ne matche pas.
    """
    for line in [
        "prenez 5 minutes pour lire ces solutions comme des exemples.",
        "1. Ecrivez la preuve sans regarder l'exemple resolu (essayez 5 min).",
        "Si ca prend plus de 15 minutes, interrompez le kernel et passez en mode SKIP.",
        "Le premier tracing peut prendre 30 minutes a plusieurs heures.",
    ]:
        assert STUDENT_PACING_RE.search(line), f"attendu pacing : {line}"
    assert not STUDENT_PACING_RE.search("Le premier tracing a pris plus de 30 minutes.")


def test_protocol_keywords_infra_cadence() -> None:
    """Cadence d'INFRASTRUCTURE (cron du cluster) = constante de config.

    Instance reelle : Lean-20 c7 « Cluster CoursIA (4 workers, 30 min
    cadence) ». La periode du cron ne derive pas de la machine.
    """
    assert PROTOCOL_KEYWORDS.search("Cluster CoursIA (4 workers, 30 min cadence)")
    assert not PROTOCOL_KEYWORDS.search("Le build a pris 30 min.")


def test_section_number_decimal_in_header() -> None:
    """« ### 2.3 MIN (FIN) » = section 2.3 sur l'axiome MIN, pas 2,3 minutes.

    Discriminant double : snippet decimal + header markdown immediat avant.
    Frontiere : le MEME decimal hors header reste un wallclock potentiel.
    """
    line = "### 2.3 MIN (FIN) -- l'independance des choix"
    assert _is_section_number(line, line.index("2.3 MIN"), "2.3 MIN")
    assert not _is_section_number("Le build a dure 2.3 MIN", 16, "2.3 MIN")
    assert not _is_section_number("### 30 min de build", 4, "30 min")


def test_unit_conversion_parenthetical() -> None:
    """« 500s (8.3 min) » = conversion de la constante primaire, pas mesure.

    Instance reelle : Fast-Downward-Legacy c9 (bornes de config du solveur).
    La forme entiere « (5 min) » etait deja couverte par la parenthese
    pacing #10162 ; seul le decimal lui echappait.
    """
    line = "| Recherche | 500s (8.3 min) | 8000 MB |"
    assert _is_unit_conversion(line, line.index("8.3 min"))
    assert not _is_unit_conversion("mesure finale (8.3 min d'ecart au chrono)", 14)
    assert not _is_unit_conversion("La resolution a pris 8.3 min au total.", 0)


def test_code_constant_translation_sleep() -> None:
    """« sleep(0.1) ... 100ms » = traduction de la constante du code.

    Instance reelle : Argument_Analysis_UI c22. La valeur ne peut pas
    deriver d'une machine : elle EST le code affiche dans la ligne.
    """
    line = "- **Blocage** : `ui_events().poll(10)` avec `sleep(0.1)` = polling toutes les 100ms"
    assert _is_code_constant_translation(line, line.index("100ms"))
    assert not _is_code_constant_translation("Le polling prend 100ms par cycle.", 0)


def test_symbolicai_fp_pipeline_end_to_end() -> None:
    """Pipeline complet : les lignes FP SymbolicAI ne produisent AUCUN
    finding wallclock, et un wallclock strict voisin reste detecte.

    Contrôle du branchement (pas seulement des helpers isoles) : chaque
    ligne ci-dessous etait un finding wallclock reel avant la tranche.
    """
    nb = _make_nb([
        _md_cell("Lancons le solveur CP-SAT avec un timeout de 30 secondes."),
        _md_cell("Si ca prend plus de 15 minutes, interrompez le kernel."),
        _md_cell("### 2.3 MIN (FIN) -- l'independance des choix"),
        _md_cell("| Recherche | 500s (8.3 min) | 8000 MB |"),
        _md_cell(
            "La duree d'execution est 2.4 s pour 1000 iterations."
        ),
    ])
    try:
        findings = _scan_notebook(nb)
        wallclock = [f for f in findings if f["category"] == CATEGORY_WALLCLOCK]
        snippets = [f["snippet"] for f in wallclock]
        assert snippets == ["2.4 s"], (
            f"attendu uniquement le wallclock strict, trouve : {snippets}"
        )
    finally:
        nb.unlink()


# --------------------------------------------------------------------------- #
#  Provenance (#9434) -- opt-in, valide par ses FAUX NEGATIFS
# --------------------------------------------------------------------------- #
# Un motif de detection se valide par les formes qu'il DOIT attraper, pas par
# ses hits (cf. anti-regression.md : le jeu de motifs ecrit a la main sous-compte
# en silence). Les cinq formes ci-dessous sont celles qui ont fait echouer deux
# versions successives de l'instrument pendant la calibration du 2026-09-02 :
# arrondi, zero final, conversion d'unite, derivation, constante declaree.
#
# TOUS ces tests ecrivent leur notebook dans un `tmp_path` ISOLE, et ce n'est
# pas de la coquetterie : `_companion_values` scanne RECURSIVEMENT le repertoire
# du notebook. Une premiere version ecrivait dans le repertoire temporaire
# SYSTEME (via `_make_nb`) ; le controle negatif y passait en local par CHANCE
# -- 1985 nombres etrangers ramasses, aucun proche de 47 -- et echouait sur le
# runner CI, dont le voisinage portait une valeur a moins de 5 % (mesure du
# 2026-09-02, run 33604926776). Un controle negatif dont le verdict depend du
# contenu de /tmp n'est pas un controle.
@pytest.fixture(autouse=True)
def _clear_companion_cache():
    """Vide le cache compagnon entre les tests.

    C'est un global indexe par repertoire : le vider garantit qu'aucun ordre
    d'execution ne peut porter le resultat d'un test dans un autre.
    """
    _COMPANION_CACHE.clear()
    yield
    _COMPANION_CACHE.clear()


def _code_cell_with_outputs(source: str, outputs: list[dict]) -> dict:
    """Cellule code portant des sorties (le detecteur ne les LIT que sous
    ``provenance=True`` -- la passe 1 continue de les ignorer)."""
    return {"cell_type": "code", "metadata": {}, "source": [source],
            "outputs": outputs}


def _stream(text: str) -> dict:
    return {"output_type": "stream", "name": "stdout", "text": [text]}


def _nb_in(directory: Path, cells: list[dict]) -> Path:
    """Ecrit le notebook dans un repertoire ISOLE et renvoie son Path.

    L'isolation porte le sens de toute assertion de provenance : le voisinage
    du fichier fait partie de l'entree de ``_companion_values``.
    """
    p = directory / "nb.ipynb"
    p.write_text(
        json.dumps({"cells": cells, "metadata": {}, "nbformat": 4,
                    "nbformat_minor": 5}, ensure_ascii=False),
        encoding="utf-8",
    )
    return p


def _provenances(findings: list[dict]) -> list[str]:
    return [f.get("provenance") for f in findings]


def test_provenance_absent_by_default(tmp_path: Path) -> None:
    """Sans ``provenance=True``, AUCUN finding ne porte la cle.

    C'est la garantie de non-regression : les trois consommateurs mesures
    (2 workflows CI + measure_residual_machine_dep.py) lisent la sortie par
    defaut, qui doit rester inchangee.
    """
    nb = _nb_in(tmp_path, [_md_cell("L'entrainement a pris 47 minutes.")])
    findings = _scan_notebook(nb)
    assert findings, "le controle positif doit produire un finding"
    assert all("provenance" not in f for f in findings)


def test_provenance_out_on_rounded_french_decimal(tmp_path: Path) -> None:
    """« 2,97 s » lit une sortie valant 2.9682 -> OUT.

    Double piege : la virgule decimale francaise ET l'arrondi. Une comparaison
    exacte, ou une normalisation qui SUPPRIME la virgule (« 0,041 » -> 41),
    manque ce cas -- c'est l'erreur qu'a faite la premiere version.
    """
    nb = _nb_in(tmp_path, [
        _code_cell_with_outputs("bench()", [_stream("owlrl 2.9682 8005\n")]),
        _md_cell("Le raisonneur owlrl met 2,97 s sur ce graphe."),
    ])
    findings = _scan_notebook(nb, provenance=True)
    assert _provenances(findings) == ["OUT"], findings


def test_provenance_out_on_trailing_zero(tmp_path: Path) -> None:
    """« 0,041 s » lit une sortie valant 0.0410 -> OUT (zero final tronque)."""
    nb = _nb_in(tmp_path, [
        _code_cell_with_outputs("bench()", [_stream("reasonable 0.0410 939\n")]),
        _md_cell("reasonable descend a 0,041 s sur le meme graphe."),
    ])
    findings = _scan_notebook(nb, provenance=True)
    assert _provenances(findings) == ["OUT"], findings


def test_provenance_out_on_unit_conversion(tmp_path: Path) -> None:
    """« 60 ms » lit une sortie exprimee en SECONDES (0.0587) -> OUT.

    La prose convertit ; l'instrument doit reconnaitre l'echelle, sinon il
    accuse de fabrication une lecture parfaitement fidele.
    """
    nb = _nb_in(tmp_path, [
        _code_cell_with_outputs("t()", [_stream("elapsed 0.0587\n")]),
        _md_cell("L'appel prend 60 ms sur cette machine."),
    ])
    findings = _scan_notebook(nb, provenance=True)
    assert _provenances(findings) == ["OUT"], findings


def test_provenance_der_on_ratio_of_outputs(tmp_path: Path) -> None:
    """Un FACTEUR (2.9682 / 0.0410 ~= 72) est une lecture, pas une affirmation.

    Le nombre n'apparait dans aucune sortie : il se DEDUIT de deux d'entre
    elles. Sans la passe DER, ce cas serait compte comme fabrique.
    """
    nb = _nb_in(tmp_path, [
        _code_cell_with_outputs(
            "bench()", [_stream("owlrl 2.9682\nreasonable 0.0410\n")]),
        _md_cell("Le facteur mesure vaut 72 s ici."),
    ])
    findings = _scan_notebook(nb, provenance=True)
    assert _provenances(findings) == ["DER"], findings


def test_provenance_src_on_code_constant(tmp_path: Path) -> None:
    """« 500 ms » cite un ``Thread.Sleep(500)`` du notebook -> SRC.

    Une constante DECLAREE est une specification : elle ne derive pas de la
    machine et ne changera pas a la prochaine execution.
    """
    nb = _nb_in(tmp_path, [
        _code_cell("Thread.Sleep(500);"),
        _md_cell("Chaque etape marque une pause de 500 ms."),
    ])
    findings = _scan_notebook(nb, provenance=True)
    assert _provenances(findings) == ["SRC"], findings


def test_provenance_comp_on_companion_file(tmp_path: Path) -> None:
    """Une constante d'un fichier COMPAGNON pilote par le notebook -> COMP.

    Ce chemin n'est exerce par AUCUN notebook du depot au 2026-09-02 (mesure :
    ``COMP=0`` sur les 288 findings wallclock) : sans ce test, il serait du
    code non couvert qui se degraderait en silence.
    """
    (tmp_path / "Program.cs").write_text(
        "class P { static void Main() { Thread.Sleep(1500); } }",
        encoding="utf-8",
    )
    nb = _nb_in(tmp_path, [
        _code_cell_with_outputs("run_demo()", [_stream("done\n")]),
        _md_cell("Le programme de demo attend 1500 ms entre deux etapes."),
    ])
    findings = _scan_notebook(nb, provenance=True)
    assert _provenances(findings) == ["COMP"], findings


def test_provenance_comp_presuppose_un_repertoire_cure(tmp_path: Path) -> None:
    """COMP suppose un repertoire CURE -- et cette limite est pinnee ici.

    ``_companion_values`` tient pour compagnon tout fichier du sous-arbre du
    notebook. Dans le depot c'est la semantique voulue (un notebook et le
    ``Program.cs`` qu'il pilote vivent ensemble) ; dans un repertoire non cure
    c'est un FABRICANT de verdicts positifs -- il retire des lignes du residu
    ``unbacked`` sans qu'aucune specification ne porte reellement le nombre.

    Mesure : un voisin etranger portant 46.9 suffit a faire passer « 47
    minutes » de ``unbacked`` a ``COMP`` (46.9 est a moins de 5 %). C'est le
    mecanisme exact qui a fait echouer ce fichier en CI le 2026-09-02.

    Ce test ne condamne pas le comportement : il le rend VISIBLE, pour que
    personne ne lise ``COMP`` comme une preuve plus forte qu'elle ne l'est.
    """
    (tmp_path / "voisin_sans_rapport.json").write_text(
        json.dumps({"seuils": [12, 46.9, 300]}), encoding="utf-8",
    )
    nb = _nb_in(tmp_path, [
        _code_cell_with_outputs("train()", [_stream("done\n")]),
        _md_cell("L'entrainement a pris 47 minutes."),
    ])
    findings = _scan_notebook(nb, provenance=True)
    assert _provenances(findings) == ["COMP"], findings


def test_provenance_unbacked_on_fabricated_value(tmp_path: Path) -> None:
    """CONTROLE NEGATIF : un nombre porte par RIEN reste ``unbacked``.

    Une sonde se valide par son negatif (sinon elle classe tout en legitime et
    parait excellente). Ici 47 n'est ni dans les sorties, ni dans le code, ni
    dans un compagnon -- et le repertoire ne porte AUCUN autre fichier, ce qui
    est la condition sans laquelle l'assertion ne mesure rien.
    """
    nb = _nb_in(tmp_path, [
        _code_cell_with_outputs("train()", [_stream("done\n")]),
        _md_cell("L'entrainement a pris 47 minutes."),
    ])
    findings = _scan_notebook(nb, provenance=True)
    assert _provenances(findings) == ["unbacked"], findings


def test_provenance_does_not_change_categories(tmp_path: Path) -> None:
    """La provenance est ORTHOGONALE a la classification.

    Meme notebook, deux invocations : les categories doivent etre identiques.
    Un instrument qui reclasserait en annotant melangerait deux questions
    distinctes -- « quelle sorte de nombre ? » et « d'ou vient-il ? ».
    """
    nb = _nb_in(tmp_path, [
        _code_cell_with_outputs("bench()", [_stream("owlrl 2.9682\n")]),
        _md_cell("Le raisonneur owlrl met 2,97 s sur ce graphe."),
        _md_cell("La moyenne ajustee est de 15.07 min."),
        _md_cell("L'entrainement a pris 47 minutes."),
    ])
    plain = [(f["cell_index"], f["snippet"], f["category"])
             for f in _scan_notebook(nb)]
    annotated = [(f["cell_index"], f["snippet"], f["category"])
                 for f in _scan_notebook(nb, provenance=True)]
    assert plain == annotated, (plain, annotated)


def test_parse_numbers_handles_french_comma() -> None:
    """« 0,041 » vaut 0.041 -- pas 41.

    Test unitaire du defaut exact qui a fausse la premiere calibration : une
    normalisation par suppression de la virgule multipliait la valeur par 1000.
    """
    assert _parse_numbers("0,041 s") == [0.041]
    assert _parse_numbers("2,97") == [2.97]
    assert _parse_numbers("2.97") == [2.97]


def test_values_close_rejects_unrelated_magnitudes() -> None:
    """CONTROLE NEGATIF du comparateur : 47 ne « matche » pas 2.9682.

    Sans ce garde-fou, une tolerance trop large rendrait tout legitime et le
    residu ``unbacked`` tomberait a zero pour de mauvaises raisons.
    """
    assert _values_close(2.97, 2.9682)          # arrondi
    assert _values_close(60.0, 0.0587)          # s -> ms
    assert not _values_close(47.0, 2.9682)
    assert not _values_close(47.0, 0.0410)
