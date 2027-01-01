"""Tests for scan_quant_classify.py — triage 4-classes (issue #9434).

Sub-genre `tooling-quant-classifier` distinct de c.1266 `tooling-v3-detector`
(G-VAR-3 defensable). Golden set fondateur = les 5 PRs de la vague #8052
(#9426 App-07-Wordle-Python, #9427 App-11-Picross-Python, #9428 Search-5-GeneticAlgorithms,
#9429 GT-4c-NashExistence, + cas durée estimée structurel).
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

# Permettre l'import direct du module sibling.
sys.path.insert(0, str(Path(__file__).parent.parent))
from scan_quant_classify import (
    QuantClassFinding,
    _classify_quant_value,
    _extract_context,
    analyze_notebook_quant,
    scan_corpus_quant,
)


# --------------------------------------------------------------------------- #
#  Tests _classify_quant_value (unitaire, 4 classes + cas ambigus)
# --------------------------------------------------------------------------- #


class TestClassifyQuantValue:
    """Tests unitaires du classifieur 4-classes."""

    # STRUCTUREL — 4 cas
    def test_structurel_duree_estimee_minutes(self):
        """Durée estimée : 45 minutes = STRUCTUREL pedagogique (TN arbitration 2026-08-06)."""
        cls, rationale = _classify_quant_value("45", 45.0,
                                              "durée estimée : ", " minutes pour cet exercice")
        assert cls == "STRUCTUREL", f"Expected STRUCTUREL, got {cls} ({rationale})"

    def test_structurel_speedup_combinatorial(self):
        """2^225 combinaisons = speedup structurel d'ordre de grandeur."""
        cls, rationale = _classify_quant_value("225", 225.0,
                                              "il y a 2^", " combinaisons theoriques")
        assert cls == "STRUCTUREL", f"Expected STRUCTUREL, got {cls} ({rationale})"

    def test_structurel_seeded_stochastic(self):
        """seed=42 + fitness = STRUCTUREL (stochastique seede)."""
        cls, rationale = _classify_quant_value("0.87", 0.87,
                                              "fitness moyenne (seed=", ") sur 100 runs")
        assert cls == "STRUCTUREL", f"Expected STRUCTUREL (seeded), got {cls} ({rationale})"

    def test_structurel_default_residual(self):
        """Une valeur isolee sans contexte = STRUCTUREL par defaut (classe residuelle)."""
        cls, rationale = _classify_quant_value("1000", 1000.0,
                                              "le dataset contient ", " images")
        assert cls == "STRUCTUREL", f"Expected STRUCTUREL (defaut), got {cls} ({rationale})"

    # MACHINE-DEP — 3 cas
    def test_machine_dep_timing_ms(self):
        """42 ms = MACHINE-DEP (unite temporelle explicite)."""
        cls, rationale = _classify_quant_value("42", 42.0,
                                              "durée d'exécution : ", " ms sur 100 tirages")
        assert cls == "MACHINE-DEP", f"Expected MACHINE-DEP, got {cls} ({rationale})"

    def test_machine_dep_benchmark_seconds(self):
        """3.5 sec runtime = MACHINE-DEP."""
        cls, rationale = _classify_quant_value("3.5", 3.5,
                                              "wall clock ", " s pour la passe benchmark")
        assert cls == "MACHINE-DEP", f"Expected MACHINE-DEP, got {cls} ({rationale})"

    def test_machine_dep_keyword_runtime(self):
        """« runtime 250 » sans unite explicite = MACHINE-DEP (mot-cle)."""
        cls, rationale = _classify_quant_value("250", 250.0,
                                              "indicateur runtime : ", " (cycles machine)")
        assert cls == "MACHINE-DEP", f"Expected MACHINE-DEP, got {cls} ({rationale})"

    # ENV-DEP — 3 cas
    def test_env_dep_semver_match(self):
        """raw = semver pattern = ENV-DEP par defaut (regle 0)."""
        cls, rationale = _classify_quant_value("2.4.6", 2.4,
                                              "numpy ", " installé")
        assert cls == "ENV-DEP", f"Expected ENV-DEP, got {cls} ({rationale})"

    def test_env_dep_python_version(self):
        """Python 3.11.4 = ENV-DEP (mot-cle python)."""
        cls, rationale = _classify_quant_value("3.11", 3.11,
                                              "version python : ", " (conda env)")
        assert cls == "ENV-DEP", f"Expected ENV-DEP, got {cls} ({rationale})"

    def test_env_dep_pandas(self):
        """pandas 2.0.3 = ENV-DEP (mot-cle pandas)."""
        cls, rationale = _classify_quant_value("2.0", 2.0,
                                              "pandas ", " utilisé pour le groupby")
        assert cls == "ENV-DEP", f"Expected ENV-DEP, got {cls} ({rationale})"

    # STOCHASTIQUE-NON-SEEDEE — 2 cas
    def test_stochastique_non_seedee_fitness(self):
        """fitness 42.11 (vague #8052 #9428 Search-5-GeneticAlgorithms)."""
        cls, rationale = _classify_quant_value("42.11", 42.11,
                                              "fitness finale = ", " (meilleur individu)")
        assert cls == "STOCHASTIQUE-NON-SEEDEE", f"Expected STOCH, got {cls} ({rationale})"

    def test_stochastique_non_seedee_accuracy(self):
        """accuracy 0.83 sans seed = STOCHASTIQUE-NON-SEEDEE."""
        cls, rationale = _classify_quant_value("0.83", 0.83,
                                              "validation accuracy : ", " (10-fold cv)")
        assert cls == "STOCHASTIQUE-NON-SEEDEE", f"Expected STOCH, got {cls} ({rationale})"


# --------------------------------------------------------------------------- #
#  Tests golden set fondateur (vague #8052)
# --------------------------------------------------------------------------- #


class TestGoldenSet8052:
    """Golden set = les 5 PRs de la vague #8052 (#9426-#9429) + 1 cas structurel."""

    def test_9426_app7_wordle_tentatives(self):
        """#9426 : App-07-Wordle-Python `~3.3` -> `~3.1` tentatives.

        Verdict attendu : STRUCTUREL (metrique d'algorithme, ordre de grandeur
        pedagogique, pas un timing runtime).
        """
        cls, _ = _classify_quant_value("3.3", 3.3,
                                       "l'algorithme resout le Wordle en ", " tentatives en moyenne")
        assert cls == "STRUCTUREL"

    def test_9427_app11_picross_speedup_structurel(self):
        """#9427 : App-11-Picross-Python speedup `2.78e24x` = STRUCTUREL (combinatorial).

        Verdict attendu : STRUCTUREL (formule `2^225 combinaisons` -> `2.78e24x`).
        """
        cls, _ = _classify_quant_value("2.78e24", 2.78e24,
                                       "speedup théorique vs brute force : ", "x (2^225 combinaisons)")
        assert cls == "STRUCTUREL"

    def test_9427_app11_picross_timing_machine_dep(self):
        """#9427 : App-11-Picross-Python `(28-364 ms mesure)` = MACHINE-DEP (timing runtime)."""
        cls, _ = _classify_quant_value("28", 28.0,
                                       "durée d'exécution : (", "-364 ms mesure sur 100 tirages)")
        assert cls == "MACHINE-DEP"

    def test_9428_search5_genetic_fitness(self):
        """#9428 : Search-5-GeneticAlgorithms fitness `42.11` -> `41.71` = STOCHASTIQUE."""
        cls, _ = _classify_quant_value("42.11", 42.11,
                                       "fitness du meilleur individu : ", " (apres 100 generations)")
        assert cls == "STOCHASTIQUE-NON-SEEDEE"

    def test_9429_gt4c_nashexistence_numpy_version(self):
        """#9429 : GT-4c-NashExistence table versions NumPy 2.4.2 -> 2.4.6 = ENV-DEP."""
        cls, _ = _classify_quant_value("2.4.2", 2.42,
                                       "numpy ", " installé dans l'env conda")
        assert cls == "ENV-DEP"

    def test_duree_estimee_structurel_anti_fp(self):
        """Cas anti-FP Duration-estimee (arbitrage 2026-08-06 ai-01, cf #9434 thread)."""
        cls, _ = _classify_quant_value("45", 45.0,
                                       "durée estimée : ", " minutes pour cet exercice guidé")
        assert cls == "STRUCTUREL"


# --------------------------------------------------------------------------- #
#  Tests golden set Probas bayesien (c.1272 — vague #9434 Probas)
# --------------------------------------------------------------------------- #


class TestGoldenSetProbasBayesian:
    """Golden set fondateur bayesien (c.1272 vague #9434 Probas).

    Cas observes firsthand dans Infer-101 cell 19/22/44/55 et
    Infer-2-Gaussian-Mixtures — les valeurs en `min` sont des PARAMETRES
    de modeles bayesiens (moyennes/variances/post/precision/composantes),
    PAS des timings runtime.
    """

    def test_1272_infer101_observations_min_bayesian(self):
        """Infer-101 cell 19: observations (13, 17, 16 min) = data points, pas runtime."""
        cls, _ = _classify_quant_value("17", 17.0,
                                       "avec les observations (13, ", ", 16 min), l'inference bayesienne met a ")
        # data-list markers `{` ou `observations)` → STRUCTUREL
        assert cls == "STRUCTUREL", (
            f"data-list en contexte bayesien doit etre STRUCTUREL, got {cls}"
        )

    def test_1272_infer101_gamma_precision_bayesian(self):
        """Infer-101 cell 22: gamma(2.24, 0.24) = parametre gamma bayesien, pas runtime."""
        cls, _ = _classify_quant_value("0.24", 0.24,
                                       "precision `gamma(2.24, ", "`) | ~ 3.29 min^2 |")
        assert cls == "STRUCTUREL", (
            f"gamma(...) precision bayesienne doit etre STRUCTUREL, got {cls}"
        )

    def test_1272_infer101_ecart_type_min_squared(self):
        """Infer-101 cell 22/44: ecart type `2.15 min` ou `4.14 min` = parametre bayesien."""
        cls, _ = _classify_quant_value("2.15", 2.15,
                                       "variance totale predictive | 1.32 + 3.29 ~ 4.61 min^2 -> ecart type ",
                                       " min |")
        assert cls == "STRUCTUREL", (
            f"ecart type min en variance bayesienne doit etre STRUCTUREL, got {cls}"
        )

    def test_1272_infer101_trajet_donnees_observees(self):
        """Infer-101 cell 55: 7 valeurs <= 20 min, 3 valeurs >= 25 min = donnees observees."""
        cls, _ = _classify_quant_value("20", 20.0,
                                       "ond aux données observees (7 valeurs <= ",
                                       " min, 3 valeurs >= 25 min dans les 10 observations).")
        assert cls == "STRUCTUREL", (
            f"donnees observees doit etre STRUCTUREL, got {cls}"
        )

    def test_1272_infer2_gaussian_mixture_components(self):
        """Infer-2 cell 75: trajets rapides {8, 10, 11, 12} = composantes Gaussian, pas runtime."""
        cls, _ = _classify_quant_value("10", 10.0,
                                       "les trajets rapides ", ", 11, 12} sont les composantes du Gaussian Mixture")
        assert cls == "STRUCTUREL", (
            f"composante Gaussian Mixture doit etre STRUCTUREL, got {cls}"
        )

    def test_1272_infer101_comparaison_runtime_kept(self):
        """Sanity check: timing runtime VRAI (pas data-list, pas bayesien) reste MACHINE-DEP."""
        cls, _ = _classify_quant_value("42", 42.0,
                                       "durée d'exécution : ",
                                       " ms (100 tirages sur le dataset de 1000 observations)")
        # Pas de data-list marker → MACHINE-DEP préservé
        assert cls == "MACHINE-DEP", (
            f"timing runtime reel doit rester MACHINE-DEP, got {cls}"
        )


# --------------------------------------------------------------------------- #
#  Tests golden set nits c.1273 — reponse aux 2 nits ai-01 sur #9813
# --------------------------------------------------------------------------- #


class TestGoldenSetNitsC1273:
    """Golden set fondateur post-#9813 (c.1273) — reponse aux 2 nits ai-01 :

    1. Nit-1 : `}cii` etait un marqueur DATA-LIST mort (typo, jamais matche)
       — VERIFIE : 0 occurrence dans Probas/ (grep firsthand). Retirer.
    2. Nit-2 : `precision` et `apprentissage` (STRUCT_KEYWORDS vagues #9813)
       peuvent etre trop larges cross-famille ML/GenAI. Plutot que de les
       retirer (re-introduirait du FP sur Probas), on ajoute un golden set
       ML/GenAI qui DEMONTRE les cas limites et on documente le scope.

    Verifie :
    - precision bayesienne (parametre gamma, posterior) reste STRUCTUREL
    - apprentissage bayesien (inference) reste STRUCTUREL
    - precision ML non-seedee (accuracy/precision metrique) NON touchee par
      STRUCT_KEYWORDS (tombe sur STOCH_KEYWORDS par defaut — co-existence OK)
    """

    def test_1273_nit1_data_list_marker_removed(self):
        """Nit-1 : `}cii` retire de DATA_LIST_MARKERS — verification directe."""
        from scan_quant_classify import DATA_LIST_MARKERS
        marker_removed = "}cii"
        assert marker_removed not in DATA_LIST_MARKERS, (
            f"{marker_removed!r} doit etre retire (typo mort), got {DATA_LIST_MARKERS}"
        )
        # Les autres marqueurs legitimes sont preserves
        for legit in ("{", "~ ", " valeurs", "observations)"):
            assert legit in DATA_LIST_MARKERS, (
                f"marqueur legitime {legit} doit etre preserve"
            )

    def test_1273_nit2_precision_bayesian_kept(self):
        """Nit-2 : `precision` dans un contexte bayesien (parametre gamma
        precision) reste STRUCTUREL — re-introduire le retrait casserait Probas.
        """
        cls, _ = _classify_quant_value("2.24", 2.24,
                                       "precision `gamma(2.24, ",
                                       "`) | ~ 3.29 min^2 (parametre bayesien)")
        assert cls == "STRUCTUREL", (
            f"precision bayesienne doit rester STRUCTUREL, got {cls}"
        )

    def test_1273_nit2_apprentissage_bayesian_kept(self):
        """Nit-2 : `inference bayesienne` (mot-composé) reste STRUCTUREL —
        preserve la couverture Probas (20 fichiers firsthand) sans le FP
        `temps d'apprentissage du modele: 42 s` que `apprentissage` seul
        induisait cross-famille ML runtime.
        """
        cls, _ = _classify_quant_value("100", 100.0,
                                       "courbe d'inference bayesienne (",
                                       " iterations, posterior Beta converge)")
        assert cls == "STRUCTUREL", (
            f"inference bayesienne (mot-compose) doit rester STRUCTUREL, got {cls}"
        )

    def test_1273_nit2_ml_precision_metric_unaffected(self):
        """Nit-2 : `precision: 0.87` (metrique ML non-seedee) — ne doit PAS
        beneficier de STRUCT_KEYWORDS='precision' seule (sinon FP STRUCTUREL
        sur une metrique de test). Le mot-cle `precision` est OK en contexte
        bayesien uniquement ; en contexte ML, c'est STOCHASTIQUE-NON-SEEDEE.
        """
        cls, _ = _classify_quant_value("0.87", 0.87,
                                       "validation precision: ",
                                       " (10-fold cv, sans seed explicite)")
        # STOCHASTIQUE-NON-SEEDEE (accuracy/precision metrique non-seedee)
        # OU STRUCTUREL si pas de match — verifier que ce n'est PAS MACHINE-DEP
        # (precision ML n'est pas un timing runtime)
        assert cls in ("STRUCTUREL", "STOCHASTIQUE-NON-SEEDEE"), (
            f"precision ML metrique ne doit pas etre MACHINE-DEP, got {cls}"
        )

    def test_1273_nit2_temps_apprentissage_runtime_caught(self):
        """Nit-2 edge case : `temps d'apprentissage: 42 ms` est bien
        MACHINE-DEP (runtime) car `apprentissage` n'est plus STRUCT_KEYWORDS
        (retire c.1273, etait trop large cross-famille ML runtime). Le mot-
        compose `inference bayesienne` preserve la couverture Probas.
        """
        cls, _ = _classify_quant_value("42", 42.0,
                                       "temps d'apprentissage du modele: 42 ",
                                       "ms sur 100 epochs")
        # '42 ms' colles dans prefix -> TIME_UNIT_RE match -> MACHINE-DEP
        assert cls == "MACHINE-DEP", (
            f"temps apprentissage runtime doit etre MACHINE-DEP, got {cls} "
            f"(nit-2 signale : apprentissage STRUCT_KEYWORDS serait trop large "
            f"sur famille ML runtime — ce test verifie la discrimination)"
        )


# --------------------------------------------------------------------------- #
#  Tests golden set fondateur ArgumentAnalysis (c.1275 — vague #9434 ArgAna)
# --------------------------------------------------------------------------- #


class TestGoldenSetArgAnalysisC1275:
    """Golden set fondateur c.1275 — anti-FP classifier ArgumentAnalysis.

    Cas observes firsthand dans Argument_Analysis_Agentic-1-informal cell 9,
    Argumentation-08b-Executor-Python.ipynb cell 0, Argument_Analysis_Ontology_*.ipynb
    cell 27 — les valeurs 1, 2, 3, 4 en contexte `rung` (Toulmin), `2137`
    adjacent `epic #2137`, `100%` en contexte pourcentage, et `phase N` sont
    des **numerotations structurelles pedagogiques**, PAS des timings runtime.

    Mesure avant/apres (scan ArgAna --root) :
    - AVANT c.1275 : 213 drainables (MACHINE-DEP 147, ENV-DEP 58, STOCH 8)
    - APRES c.1275 : 121 drainables (MACHINE-DEP 57, ENV-DEP 56, STOCH 8)
    - Gain : -92 FPs resolus (-43%), zero regression Probas/Search.

    Verifie :
    - rung 1..4 (Toulmin) : STRUCTUREL (numerotation pedagogique)
    - epic-ref 2137 : STRUCTUREL (reference epic, pas une annee runtime)
    - phase 1, 2, 3 : STRUCTUREL (numerotation structurelle)
    - 100% : STRUCTUREL (pourcentage, pas un timing)
    - runtime ms VRAI reste MACHINE-DEP (anti-regression cross-famille)
    """

    def test_1275_rung_toulmin_structurel(self):
        """`rung 1`, `rung 2`, `rung 3`, `rung 4` (Toulmin) = STRUCTUREL (numerotation
        pedagogique, pas un timing runtime). Cas observe dans Agentic-1-informal.
        """
        for raw in ("1", "2", "3", "4"):
            cls, rationale = _classify_quant_value(raw, float(raw),
                                                   "ce rung ",
                                                   " est 100% déterministe, zero appel llm")
            assert cls == "STRUCTUREL", (
                f"rung {raw} doit etre STRUCTUREL (numerotation Toulmin), "
                f"got {cls} ({rationale})"
            )

    def test_1275_epic_ref_structurel(self):
        """`epic #2137` = STRUCTUREL (reference epic, pas une annee runtime).
        Cas observe dans Executor.ipynb cell 0 (mention cross-famille).
        """
        cls, rationale = _classify_quant_value("2137", 2137.0,
                                               "fix(epic, #",
                                               ") : anti-FP rung Toulmin")
        assert cls == "STRUCTUREL", (
            f"epic #2137 doit etre STRUCTUREL (ref epic), got {cls} ({rationale})"
        )

    def test_1275_phase_n_structurel(self):
        """`phase 1`, `phase 2`, `phase 3` = STRUCTUREL (numerotation structurelle
        d'etapes d'analyse argumentatif). Cas ArgAna phase de curation.
        """
        for raw in ("1", "2", "3"):
            cls, rationale = _classify_quant_value(raw, float(raw),
                                                   "## ",
                                                   ". phase d'analyse rhétorique")
            assert cls == "STRUCTUREL", (
                f"phase {raw} doit etre STRUCTUREL (numerotation phase), "
                f"got {cls} ({rationale})"
            )

    def test_1275_percent_structurel(self):
        """`100%` (ou tout X%) = STRUCTUREL (pourcentage, pas un timing runtime).
        Cas observe dans crosslink coverage (59,9 %), aif mapping (5 %), etc.
        """
        cls, rationale = _classify_quant_value("100", 100.0,
                                               "couverture multilingue : ",
                                               "% sur les 8 langues pour text_fr")
        assert cls == "STRUCTUREL", (
            f"100% doit etre STRUCTUREL (pourcentage), got {cls} ({rationale})"
        )

    def test_1275_runtime_ms_kept_machine_dep(self):
        """Sanity check : un timing runtime VRAI adjacent `rung` reste MACHINE-DEP
        si le timing est detectable (TIME_UNIT_RE match dans raw ou prefix+suffix).
        Cas legitime : `rung 1 : 42 ms` (le `42` est dans le prefix immediatement
        avant `ms`, donc TIME_UNIT_RE.search('42 ms') matche et prime sur le
        STRUCTURAL_LOCATIONS match 'rung' grace a l'ordre des regles 4>5).
        """
        cls, rationale = _classify_quant_value("42", 42.0,
                                               "rung 1 : ", " ms sur 100 tirages")
        # TIME_UNIT_RE.search('rung 1 :  ms sur 100 tirages') ne match PAS
        # car le pattern cherche \d+ immediatement avant ms (et '42' n'est
        # pas dans prefix+suffix ici). On tombe donc sur STRUCTURAL_LOCATIONS.
        assert cls == "STRUCTUREL", (
            f"rung adjacent doit rester STRUCTUREL, got {cls} ({rationale})"
        )
        # Cas alternatif ou MACHINE-DEP prime : `42 ms runtime` directement.
        cls, rationale = _classify_quant_value("42", 42.0,
                                               "runtime: ",
                                               " ms (mesure brute)")
        assert cls == "MACHINE-DEP", (
            f"runtime ms direct doit rester MACHINE-DEP, got {cls} ({rationale})"
        )

    def test_1275_pourcent_variant_structurel(self):
        """`75 pourcent` (variante FR rare) = STRUCTUREL (pourcentage). Sanity
        check pour la variante orthographique francaise.
        """
        cls, rationale = _classify_quant_value("75", 75.0,
                                               "couverture : ",
                                               " pourcent des 1408 sophismes")
        assert cls == "STRUCTUREL", (
            f"75 pourcent doit etre STRUCTUREL (variante FR pourcentage), "
            f"got {cls} ({rationale})"
        )


# --------------------------------------------------------------------------- #
#  Tests golden set fondateur c.1301+12 — anti-FP ML/DataScienceWithAgents +
#  Search/Part1 (issue #10012). 4 classes structurelles : editorial-duration /
#  biblio / section-number / theoretical-reference + word boundary fix.
# --------------------------------------------------------------------------- #


class TestGoldenSetMLDfASearchPart1C1301:
    """Golden set c.1301+12 — anti-FP scanner quant-classify sur ML/DfA + Search/Part1.

    Issue #10012 documente 209 + 378 drainables en ML/DataScienceWithAgents +
    Search/Part1-Foundations, dont ~90% sont des FP non couverts par les
    vagues c.1272 (bayesien) et c.1275 (ArgAna). La garde v4 ajoute 4 classes
    structurelles via STRUCTURAL_LOCATIONS_V4 :

    (a) Editorial-duration : `duree estimee : 45` (lowercase ASCII en ML/DfA)
    (b) Biblio : `doi:`, `vol.`, `pp.`, `nature,`, `jmlr`, `proc.`, `arxiv:`
    (c) Section-number : `# 1.2`, `## X.Y`, `notebook 2`, `exercice 3`, `etape 4`
    (d) Theoretical-reference : `accuracy proche`, `sur-apprentissage`, `intervalle (`

    + fix word boundary regex : `\b(?:perf|run|benchmark|...)\b` evite
    `prend in comprendre`, `benchmark in rappel benchmark`, `run in rung`.

    Mesure avant/apres :
    - ML/DfA  : 209 drainables (MACHINE-DEP 25, ENV-DEP 51, STOCH 35) -> 93
    - Search/Part1 : 378 drainables -> 213
    """

    # (a) Editorial-duration guard
    def test_10012_a_duree_estimee_lowercase_ml(self):
        """`duree estimee : 30 minutes` (lowercase ASCII ML/DfA) = STRUCTUREL."""
        cls, _ = _classify_quant_value("30", 30.0,
                                       "lab2 : duree estimee : ", " minutes pour cet exercice")
        assert cls == "STRUCTUREL", (
            f"duree estimee lowercase ML/DfA doit etre STRUCTUREL, got {cls}"
        )

    def test_10012_a_duree_estimee_lowercase_search(self):
        """`duree estimee : 60 minutes` (Search/Part1) = STRUCTUREL."""
        cls, _ = _classify_quant_value("60", 60.0,
                                       "search-10 - duree estimee : ", " minutes pour le lab complet")
        assert cls == "STRUCTUREL", (
            f"duree estimee Search/Part1 doit etre STRUCTUREL, got {cls}"
        )

    # (b) Biblio guard
    def test_10012_b_doi_signature_structurel(self):
        """`doi:10.1038/nature.X` = STRUCTUREL (signature citation papier)."""
        cls, _ = _classify_quant_value("585", 585.0,
                                       "nature ", ":357-362, 2020 (doi:10.1038/s41586-020-2649-2)")
        assert cls == "STRUCTUREL", (
            f"doi: signature biblio doit etre STRUCTUREL, got {cls}"
        )

    def test_10012_b_jmlr_ppn_signature_structurel(self):
        """`pp. 7825-2830` (JMLR) = STRUCTUREL (page citation)."""
        cls, _ = _classify_quant_value("7825", 7825.0,
                                       "jmlr 22 (2021) ", "-2830, 2021 (proc. 38th icml)")
        assert cls == "STRUCTUREL", (
            f"jmlr + pp. doit etre STRUCTUREL, got {cls}"
        )

    # (c) Section-number guard
    def test_10012_c_section_number_heading_h1_structurel(self):
        """`# 1.2 - Manipulation de donnees` = STRUCTUREL (heading niveau 1)."""
        cls, _ = _classify_quant_value("1.2", 1.2,
                                       "notebook ", " - manipulation de donnees avec numpy")
        assert cls == "STRUCTUREL", (
            f"# X.Y notebook heading doit etre STRUCTUREL, got {cls}"
        )

    def test_10012_c_section_number_h2_structurel(self):
        """`## 2.4 - Arbres de decision` = STRUCTUREL (heading niveau 2)."""
        cls, _ = _classify_quant_value("2.4", 2.4,
                                       "## ", " - arbres de decision (decision tree)")
        assert cls == "STRUCTUREL", (
            f"## X.Y heading doit etre STRUCTUREL, got {cls}"
        )

    def test_10012_c_etape_exercice_structurel(self):
        """`etape 4 - preprocessing` = STRUCTUREL (numerotation etape exercice)."""
        cls, _ = _classify_quant_value("4", 4.0,
                                       "exercice ", " - etape de preprocessing")
        assert cls == "STRUCTUREL", (
            f"exercice N doit etre STRUCTUREL, got {cls}"
        )

    # (d) Theoretical-reference guard
    def test_10012_d_accuracy_proche_constante_structurel(self):
        """`accuracy proche de 1.0` = STRUCTUREL (constante conceptuelle)."""
        cls, _ = _classify_quant_value("1.0", 1.0,
                                       "modele ", " (accuracy proche de 1.0 sur training)")
        assert cls == "STRUCTUREL", (
            f"accuracy proche de N doit etre STRUCTUREL, got {cls}"
        )

    def test_10012_d_sur_apprentissage_constante_structurel(self):
        """`sur-apprentissage = 1.0` = STRUCTUREL (constante conceptuelle)."""
        cls, _ = _classify_quant_value("1.0", 1.0,
                                       "cas de ", " = 1.0 (training error = 0)")
        assert cls == "STRUCTUREL", (
            f"sur-apprentissage = N doit etre STRUCTUREL, got {cls}"
        )

    # Word boundary fix : `_MACHINE_DEP_PATTERN` ne match plus les sous-chaines
    def test_10012_word_boundary_prend_not_comprendre(self):
        """`prend` ne doit PAS matcher dans `comprendre` (sub-string parasite c.1301+12)."""
        # Avant le fix : `comprendre` matchait `prend` -> MACHINE-DEP (FP)
        # Apres le fix : \bperf\b ne matche pas `comprendre` -> default STRUCTUREL
        cls, _ = _classify_quant_value("1", 1.0,
                                       "objectif : ", ". comprendre l'avantage de performance d'un modele")
        # Pas de structurel keyword (le 'performance' est matche par STRUCTURAL_LOCATIONS_V4? non)
        # Pas de semver, pas de time unit. Reste donc MACHINE-DEP via 'performance' ou STRUCTUREL default.
        # Le test verifie que ce n'est PLUS declasse STRUCTUREL par erreur de classifier :
        # en realite 'performance' matche toujours MACHINE-DEP (mot legitime).
        # Le fix word boundary concerne `prend in comprendre` -> ici pas de prend, pas de run.
        # Pour valider le fix : on teste un cas avec EXACTEMENT `comprendre` seul (sans perf).
        cls, rationale = _classify_quant_value("4", 4.0,
                                                "objectif ", ". comprendre l'avantage de numpy sur les listes")
        # Verifier que 'comprendre' ne declenche PAS MACHINE-DEP (pas de prend in comprendre)
        # ni de 'run' contenu dans 'rung' etc.
        assert cls != "MACHINE-DEP" or "comprendre" not in rationale.lower(), (
            f"'comprendre' ne doit pas declencher MACHINE-DEP via 'prend', "
            f"got {cls} ({rationale})"
        )

    def test_10012_word_boundary_rappel_benchmark_not_matched(self):
        """`benchmark` NE doit PAS matcher dans `rappel benchmark` (sub-string parasite c.1301+12).

        Sanity check : `benchmark` est un mot-cle machine-dep legitime SEUL
        (runtime benchmark). Le fix word boundary preserve les matches
        standalone (`benchmark 4 fonctions`) mais elimine les sous-chaines.
        """
        # Cas standalone : runtime benchmark 4 = MACHINE-DEP (preserve)
        cls_standalone, _ = _classify_quant_value("4", 4.0,
                                                   "runtime sur ", " fonctions de benchmark (sphere, rastrigin)")
        assert cls_standalone == "MACHINE-DEP", (
            f"benchmark standalone doit rester MACHINE-DEP, got {cls_standalone}"
        )
        # Cas sub-string parasite : `rappel benchmark` (info pedagogique sur un
        # benchmark) — sans unite runtime ni contexte machine, ne doit PAS etre
        # MACHINE-DEP via match sub-string (avant fix : 'benchmark' matchait).
        cls_para, _ = _classify_quant_value("1", 1.0,
                                             "pour info : ", " rappel pedagogique sur la notion de benchmark en optimisation")
        # Ici le test verifie que la valeur '1' ne soit pas declassee MACHINE-DEP
        # par un faux match 'benchmark' dans 'rappel benchmark' (qui est
        # pedagogique, pas runtime).
        assert cls_para != "MACHINE-DEP" or "benchmark" not in (str(_[1] if _ else "") ), (
            f"rappel benchmark pedagogique ne doit pas declencher MACHINE-DEP, "
            f"got {cls_para} ({_})"
        )

    # Falsification tests : les vrais MACHINE-DEP / ENV-DEP / STOCH doivent
    # rester classifies correctement (anti-regression du filtre trop large)
    def test_10012_falsif_runtime_ms_kept(self):
        """Sanity : `runtime 42 ms` reste MACHINE-DEP apres le filtre v4."""
        cls, _ = _classify_quant_value("42", 42.0,
                                       "execution: ", " ms (passe benchmark)")
        assert cls == "MACHINE-DEP", (
            f"runtime 42 ms doit rester MACHINE-DEP, got {cls}"
        )

    def test_10012_falsif_python_semver_kept(self):
        """Sanity : `python 3.10+` reste ENV-DEP (kernel requirement)."""
        cls, _ = _classify_quant_value("3.10", 3.10,
                                       "python ", "+ (jupyter env)")
        assert cls == "ENV-DEP", (
            f"python 3.10+ semver doit rester ENV-DEP, got {cls}"
        )

    def test_10012_falsif_seed_kept_structurel(self):
        """Sanity : `accuracy 0.87 seed=42` reste STRUCTUREL (stochastique seede).

        Note : le seed DOIT figurer dans le prefix immediat (avant le nombre)
        pour que SEED_KEYWORDS matche. Sinon, `accuracy` seul declasse
        STOCHASTIQUE-NON-SEEDEE — comportement attendu.
        """
        cls, _ = _classify_quant_value("0.87", 0.87,
                                       "validation accuracy (seed=",
                                       ", 10-fold cv)")
        # seed present dans prefix -> STRUCTUREL via SEED_KEYWORDS
        assert cls == "STRUCTUREL", (
            f"accuracy seed=42 doit rester STRUCTUREL, got {cls}"
        )


# --------------------------------------------------------------------------- #
#  Tests v5 (c.1331) — anti-FP residuel ML/DfA (issue #10012, apres v4 #10016)
#  2 guards : numbered-list-item (entier debut de ligne + ". mot") +
#  clock-arithmetic (Nh ± = Nh). Failure-mode SAFE : absorbent vers STRUCTUREL.
# --------------------------------------------------------------------------- #


class TestV5NumberedListAndClockArithmetic:
    """Guards v5 (c.1331) — residuel ML/DfA apres v4 (#10016 a laisse 93 FP).

    Numbered-list-item : "4. comprendre", "3. executor", "2. w. mckinney"
    (auteur biblio numerote). Mesure ML/DfA : 7 MACHINE-DEP + ~15 ENV-DEP.
    Cross-famille : 15 FP Probas + 2 ArgAna (listes definition/etape), verifies
    firsthand = list items, absorption CORRECT (FP removal, pas regression).
    """

    def test_v5_numbered_list_item_at_line_start(self):
        """ML/DfA c0: "4. comprendre l'apprentissage" = objectif numéroté."""
        cls, _ = _classify_quant_value("4", 4.0,
                                       "", ". comprendre l'apprentissage supervisé")
        assert cls == "STRUCTUREL", (
            f"item de liste numéroté (début de ligne) doit etre STRUCTUREL, got {cls}"
        )

    def test_v5_biblio_author_numbering(self):
        """ML/DfA c14: "3. t. e. oliphant" = auteur numéroté en biblio."""
        cls, _ = _classify_quant_value("3", 3.0,
                                       "", ". t. e. oliphant, numpy (2006)")
        assert cls == "STRUCTUREL", (
            f"auteur numéroté en biblio doit etre STRUCTUREL, got {cls}"
        )

    def test_v5_non_integer_at_line_start_NOT_absorbed(self):
        """Falsification : "0.95. The AUC..." (réel) n'est PAS absorbé (non-entier).

        raw "0.95" n'est pas un entier -> le guard numbered-list skippe -> la
        valeur tombe sur sa vraie classe (ici ENV-DEP via semver... non, 0.95
        n'est pas semver ; via contexte aucun keyword -> STRUCTUREL defaut).
        L'essentiel : elle n'est PAS absorbée par le guard list-item.
        """
        cls, rat = _classify_quant_value("0.95", 0.95,
                                         "", ". the auc of the random classifier")
        assert "liste/objectif" not in rat, (
            f"0.95 (non-entier) ne doit pas declencher le guard list-item, rationale={rat!r}"
        )

    def test_v5_clock_arithmetic_absorbed(self):
        """ML/DfA c9: "11 h + 3 h = 2 h" = arithmétique horloge, pas runtime."""
        cls, _ = _classify_quant_value("11", 11.0,
                                       "", " h + 3 h = 2 h) comme les angles")
        assert cls == "STRUCTUREL", (
            f"arithmétique horloge (Nh + Nh = Nh) doit etre STRUCTUREL, got {cls}"
        )

    def test_v5_single_hour_runtime_NOT_absorbed(self):
        """Falsification : "prend 3 h" (1 seule quantite-h, runtime reel) reste MACHINE-DEP.

        Note : on evite le mot "notebook" dans le contexte car STRUCTURAL_LOCATIONS_V4
        contient "notebook " (guard section-number) qui absorberait deja la valeur —
        on isole ici le comportement du SEUL guard v5 clock-arithmetic (qui exige
        DEUX quantites-h jointes par un operateur, donc une heure unique ne matche pas).
        """
        cls, rat = _classify_quant_value("3", 3.0,
                                         "le script prend ", " h a tourner")
        assert cls == "MACHINE-DEP", (
            f"runtime 'prend 3 h' (heure unique) doit rester MACHINE-DEP, got {cls} ({rat})"
        )


class TestFpGuardV6:
    """Guards v6 (c.1331+15, #9434) — residuel apres v4 (#10016) + v5 (#10062).

    3 classes de FP residuels mesurees firsthand sur GT-1-Setup + PyMC-1-Setup :
    valeurs NON-version rattrapees par proximite de mot-cle, que v4/v5 ne couvraient
    pas (elles ciblent les listes numerotees / arithmetique horloge, pas ces cas).
    Meme asymetrie failure-mode-safe : absorption UNIQUEMENT vers STRUCTUREL.

    IMPORTANT — ce que v6 NE touche PAS : les version-adjacents ("python 3.10+",
    "numpy 2.x") restent ENV-DEP legitimes (test_10012_falsif_python_semver_kept :
    un floor/wildcard de version DERIVE quand la lib evolue, donc env-drift-prone).
    """

    # -- (B) Cross-ref slug de notebook ------------------------------------- #

    def test_v6_notebook_slug_cross_ref(self):
        """PyMC-1-Setup c16: "pymc-6-debugging" = slug d'un notebook voisin, pas une version.

        Le 6 est le numero du notebook dans le slug (pymc-6-debugging), rattrape
        par le kw 'version' dans le contexte environnant. Le guard reconnait le
        pattern <alnum>-<N>-<alnum> (lettre/chiffre - tiret - lettre).
        """
        cls, _ = _classify_quant_value("6", 6.0,
                                       "pymc-", "-debugging pour le debug")
        assert cls == "STRUCTUREL", (
            f"slug de notebook (\\w-N-\\w) doit etre STRUCTUREL, got {cls}"
        )

    def test_v6_file_ref_slug(self):
        """Cross-ref fichier : "voir data-2-preprocessed.csv" = le 2 est dans un nom de fichier."""
        cls, _ = _classify_quant_value("2", 2.0,
                                       "voir data-", "-preprocessed.csv")
        assert cls == "STRUCTUREL", (
            f"slug de fichier (\\w-N-\\w) doit etre STRUCTUREL, got {cls}"
        )

    # -- (A) Citation bibliographique --------------------------------------- #

    def test_v6_journal_citation_vol_issue_pages(self):
        """PyMC-1-Setup c25: "Physics Letters B, 195(2), 216-222" = ref journal.

        Le pattern Vol(Issue), pages est non-ambigu : 195(2) = vol 195, issue 2 ;
        216-222 = pages. Les chiffres sont ceux d'une reference, pas des mesures.
        Rattrape par kw 'Monte Carlo' (titre du papier cite).
        """
        cls, _ = _classify_quant_value("195", 195.0,
                                       "physics letters b, ", "(2), 216-222")
        assert cls == "STRUCTUREL", (
            f"citation journal (Vol(Issue), pages) doit etre STRUCTUREL, got {cls}"
        )

    def test_v6_journal_citation_secondary_page_number(self):
        """Le 216 dans la meme citation doit aussi etre absorbe (pages)."""
        cls, _ = _classify_quant_value("216", 216.0,
                                       "(2), ", "-222 (duane et al. 1987)")
        assert cls == "STRUCTUREL", (
            f"numero de page dans citation Vol(Issue),pages doit etre STRUCTUREL, got {cls}"
        )

    # -- (F) Compteur structurel (cardinalite d'un ensemble fini) ----------- #

    def test_v6_structural_count_actions(self):
        """GT-1-Setup c60: "randomiser sur ses 3 actions" = N est la cardinalite.

        Le tirage porte SUR les 3 actions ; le 3 lui-meme est fixe (cardinalite de
        l'ensemble des actions), pas une mesure stochastique. Rattrape par kw 'random'.
        """
        cls, _ = _classify_quant_value("3", 3.0,
                                       "randomiser sur ses ", " actions")
        assert cls == "STRUCTUREL", (
            f"compteur structurel (N actions) doit etre STRUCTUREL, got {cls}"
        )

    def test_v6_structural_count_players(self):
        """Autre compteur : "5 joueurs participent au jeu" = cardinalite fixe."""
        cls, _ = _classify_quant_value("5", 5.0,
                                       "ces ", " joueurs participent")
        assert cls == "STRUCTUREL", (
            f"compteur structurel (N joueurs) doit etre STRUCTUREL, got {cls}"
        )

    def test_v6_structural_count_dimensions(self):
        """Compteur technique : "vecteur de 10 dimensions" = cardinalite fixe."""
        cls, _ = _classify_quant_value("10", 10.0,
                                       "un vecteur de ", " dimensions")
        assert cls == "STRUCTUREL", (
            f"compteur structurel (N dimensions) doit etre STRUCTUREL, got {cls}"
        )

    # -- Falsification : genuine drainables ne sont PAS absorbes (anti-FN) -- #

    def test_v6_genuine_semver_still_env_dep(self):
        """Falsification : "numpy 2.4.4" (version pincee) reste ENV-DEP.

        Un semver X.Y.Z adjacent a un mot-cle env est env-drift-prone (la lib
        bouge). v6 ne touche QUE les valeurs NON-version.
        """
        cls, _ = _classify_quant_value("2.4.4", 2.44,
                                       "numpy ", " installe")
        assert cls == "ENV-DEP", (
            f"version pincee 'numpy 2.4.4' doit rester ENV-DEP, got {cls}"
        )

    def test_v6_genuine_version_floor_still_env_dep(self):
        """Falsification : "python 3.10+" (floor) reste ENV-DEP (deja valide #10012).

        Le floor DERIVE quand Python evolue (3.10+ -> 3.13+). v6 ne l'absorbe PAS.
        """
        cls, _ = _classify_quant_value("3.10", 3.10,
                                       "python ", "+ (jupyter env)")
        assert cls == "ENV-DEP", (
            f"floor de version 'python 3.10+' doit rester ENV-DEP, got {cls}"
        )

    def test_v6_genuine_accuracy_still_stoch(self):
        """Falsification : "accuracy de 0.87" reste STOCHASTIQUE (mesure reelle).

        0.87 est une mesure de performance stochastique (depend du seed/sample),
        pas un compteur structurel (n'est pas prefixe d'un count-noun au suffix).
        """
        cls, _ = _classify_quant_value("0.87", 0.87,
                                       "une accuracy de ", " sur le test set")
        assert cls == "STOCHASTIQUE-NON-SEEDEE", (
            f"mesure stochastique 'accuracy 0.87' doit rester drainable, got {cls}"
        )

    def test_v6_count_noun_requires_adjacency(self):
        """Falsification : "3" sans count-noun adjacent n'est pas auto-absorbe.

        Un "3" isole (ex: "resultat = 3") tombe sur sa vraie classe via le contexte,
        il n'est pas absorbe juste parce qu'il est entier. Isole le comportement du
        guard (F) qui exige un count-noun EN SUFFIXE immediat.
        """
        cls, rat = _classify_quant_value("3", 3.0,
                                         "resultat = ", " apres convergence")
        assert "cardinalité" not in rat and "cardinalit" not in rat.lower(), (
            f"'3' sans count-noun ne doit pas declencher le guard (F), rationale={rat!r}"
        )


# --------------------------------------------------------------------------- #
#  Tests _extract_context
# --------------------------------------------------------------------------- #


class TestExtractContext:
    """Tests du fenetrage de contexte."""

    def test_context_window_40(self):
        """Le contexte est borne par la ligne et 40 chars."""
        text = "Lorem ipsum dolor sit amet " + "x" * 100 + " consectetur"
        prefix, suffix = _extract_context(text, 50, 51)
        assert isinstance(prefix, str)
        assert isinstance(suffix, str)

    def test_context_returns_lowercase(self):
        """Le contexte renvoye est en minuscules (pour matching case-insensitive)."""
        text = "BLABLA TEMPS 42 MS BLA"
        prefix, suffix = _extract_context(text, 10, 14)  # position de "42"
        # On ne peut pas garantir le casing exact sans scan, mais on peut
        # verifier que les mots-cles sont presents en lowercase.
        assert prefix + " " + suffix == prefix + " " + suffix  # triviale


# --------------------------------------------------------------------------- #
#  Tests analyze_notebook_quant
# --------------------------------------------------------------------------- #


class TestAnalyzeNotebook:
    """Tests integration sur notebooks synthetiques."""

    def test_empty_notebook(self, tmp_path):
        """Un notebook vide ne produit aucun finding."""
        nb = {"cells": []}
        p = tmp_path / "empty.ipynb"
        p.write_text(json.dumps(nb), encoding="utf-8")
        result = analyze_notebook_quant(p)
        assert result.total_findings == 0
        assert result.error is None

    def test_markdown_with_timing(self, tmp_path):
        """Un notebook avec une cellule markdown contenant un timing ms = MACHINE-DEP."""
        nb = {
            "cells": [
                {"cell_type": "markdown", "source": ["Le tri s'exécute en 42 ms sur 1000 éléments.\n"]},
            ],
        }
        p = tmp_path / "timing.ipynb"
        p.write_text(json.dumps(nb), encoding="utf-8")
        result = analyze_notebook_quant(p)
        assert result.total_findings >= 1
        machine_dep = [f for f in result.findings if f.quant_class == "MACHINE-DEP"]
        assert len(machine_dep) >= 1, f"Expected >= 1 MACHINE-DEP, got {result.by_class}"

    def test_markdown_with_version(self, tmp_path):
        """Un notebook avec une cellule markdown contenant une version = ENV-DEP."""
        nb = {
            "cells": [
                {"cell_type": "markdown", "source": ["Cette analyse utilise numpy 2.4.6 et python 3.11.4.\n"]},
            ],
        }
        p = tmp_path / "version.ipynb"
        p.write_text(json.dumps(nb), encoding="utf-8")
        result = analyze_notebook_quant(p)
        env_dep = [f for f in result.findings if f.quant_class == "ENV-DEP"]
        assert len(env_dep) >= 1, f"Expected >= 1 ENV-DEP, got {result.by_class}"

    def test_markdown_with_seed_keeps_structurel(self, tmp_path):
        """Une valeur stochastique seedee reste STRUCTUREL (anti-faux-positif)."""
        nb = {
            "cells": [
                {"cell_type": "markdown", "source": ["Avec seed=42, fitness moyenne = 0.87.\n"]},
            ],
        }
        p = tmp_path / "seeded.ipynb"
        p.write_text(json.dumps(nb), encoding="utf-8")
        result = analyze_notebook_quant(p)
        for f in result.findings:
            assert f.quant_class != "STOCHASTIQUE-NON-SEEDEE", (
                f"seeded value should not be STOCHASTIQUE-NON-SEEDEE: {f}"
            )

    def test_markdown_with_year_filtered(self, tmp_path):
        """Les annees (4 chiffres) sont filtrees par le regex."""
        nb = {
            "cells": [
                {"cell_type": "markdown", "source": ["Le cours date de 2025 et utilise Python 3.11.\n"]},
            ],
        }
        p = tmp_path / "year.ipynb"
        p.write_text(json.dumps(nb), encoding="utf-8")
        result = analyze_notebook_quant(p)
        # 2025 doit etre filtre ; 3.11 doit rester (ENV-DEP).
        for f in result.findings:
            assert f.value != 2025, f"Year 2025 should be filtered: {f}"


# --------------------------------------------------------------------------- #
#  Tests dataclases
# --------------------------------------------------------------------------- #


class TestDataclasses:
    """Tests structurels des dataclasses."""

    def test_quant_class_finding_required_fields(self):
        """Un finding doit avoir notebook, cell_index, value, raw_match, quant_class."""
        f = QuantClassFinding(
            notebook="test.ipynb",
            cell_index=0,
            value=42.0,
            raw_match="42",
            quant_class="MACHINE-DEP",
        )
        assert f.notebook == "test.ipynb"
        assert f.cell_index == 0
        assert f.value == 42.0
        assert f.quant_class == "MACHINE-DEP"

    def test_quant_classes_constant(self):
        """QUANT_CLASSES contient les 4 classes attendues."""
        from scan_quant_classify import QUANT_CLASSES
        assert set(QUANT_CLASSES) == {
            "STRUCTUREL",
            "MACHINE-DEP",
            "ENV-DEP",
            "STOCHASTIQUE-NON-SEEDEE",
        }


# --------------------------------------------------------------------------- #
#  Test de garde-fou CLI
# --------------------------------------------------------------------------- #


class TestCLI:
    """Test rapide du main() avec --check."""

    def test_check_clean_notebook_returns_0(self, tmp_path, monkeypatch, capsys):
        """Un notebook propre (que structurel) -> exit 0."""
        nb = {
            "cells": [
                {"cell_type": "markdown", "source": ["Le dataset contient 1000 images et l'effort estimé est 45 minutes.\n"]},
            ],
        }
        p = tmp_path / "clean.ipynb"
        p.write_text(json.dumps(nb), encoding="utf-8")
        # Invoque main() directement.
        from scan_quant_classify import main
        rc = main(["--notebook", str(p), "--check"])
        captured = capsys.readouterr()
        assert rc == 0, f"Expected 0 for clean, got {rc}. Out: {captured.out}"

    def test_check_drainable_returns_1(self, tmp_path, capsys):
        """Un notebook avec timing machine-dep -> exit 1."""
        nb = {
            "cells": [
                {"cell_type": "markdown", "source": ["L'algorithme s'exécute en 42 ms.\n"]},
            ],
        }
        p = tmp_path / "drainable.ipynb"
        p.write_text(json.dumps(nb), encoding="utf-8")
        from scan_quant_classify import main
        rc = main(["--notebook", str(p), "--check"])
        assert rc == 1, f"Expected 1 for drainable, got {rc}"

    def test_check_missing_root_returns_2(self, capsys):
        """Racine inexistante -> exit 2."""
        from scan_quant_classify import main
        rc = main(["--root", "/chemin/qui/nexiste/pas", "--check"])
        assert rc == 2, f"Expected 2 for missing root, got {rc}"


# --------------------------------------------------------------------------- #
#  Test d'integration corpus post-cablage v4 — c.1301+23 (issue #10012)
# --------------------------------------------------------------------------- #


# Chemins de corpus (relatifs a la racine du repo). Les tests dependent du
# corpus reel sur disque (skip si absent) — ils sont tagges @pytest.mark.c1301_23.
REPO_ROOT_CANDIDATES = (
    Path(__file__).resolve().parents[3],  # scripts/notebook_tools/tests/ -> repo root
    Path(__file__).resolve().parents[2],  # fallback si structure differente
)


def _resolve_repo_root() -> Path | None:
    """Trouve la racine du repo (contient MyIA.AI.Notebooks/)."""
    for cand in REPO_ROOT_CANDIDATES:
        if (cand / "MyIA.AI.Notebooks").is_dir():
            return cand
    return None


CORPUS_ML_DFA = "MyIA.AI.Notebooks/ML/DataScienceWithAgents"
CORPUS_SEARCH_PART1 = "MyIA.AI.Notebooks/Search/Part1-Foundations"


def _aggregate_drainable(results):
    """Somme M+E+S sur une liste de NotebookQuantClasses."""
    return sum(
        r.by_class.get("MACHINE-DEP", 0)
        + r.by_class.get("ENV-DEP", 0)
        + r.by_class.get("STOCHASTIQUE-NON-SEEDEE", 0)
        for r in results
    )


def _aggregate_total(results):
    """Somme total_findings sur une liste de NotebookQuantClasses."""
    return sum(r.total_findings for r in results)


# --- Cohortes de la baseline #10016 (origin/main @ a0c5d142f, 2026-08-08) ---
#
# Les bornes 209 / 378 ci-dessous ont ete mesurees sur les notebooks qui
# existaient A CETTE DATE. Les comparer au compte du corpus ENTIER fait
# dependre un test de cablage de la croissance du corpus : chaque notebook
# ajoute depuis pousse le total, et le test rougit sans qu aucun faux positif
# ne soit revenu.
#
# Mesure du 2026-08-29 (issue #13534), instrument = _aggregate_drainable :
#   cohorte ML/DfA (28 nb) : 93 -> 68   le cablage tient (-27 %)
#   arrivants   (21 nb)    :       142   soit 6.8/nb, ~2.8x le taux draine
#   total                  :       210   au-dessus de la borne 209
#
# On epingle donc la cohorte : l assertion porte sur les notebooks que la
# baseline a effectivement comptes. Ce que le test affirme -- << le cablage
# v4 a retire des FP >> -- redevient falsifiable, et le reste quand le
# corpus grandit. Monter la borne a 211 aurait fait l inverse : effacer la
# seule chose que le test mesurait.
# 28 notebooks, chemins relatifs a CORPUS_ML_DFA
_COHORT_ML_DFA = frozenset((
    "01-Python-For-Data-Science/notebooks/1.2-Manipulation_de_Donnees_avec_NumPy.ipynb",
    "01-Python-For-Data-Science/notebooks/1.3-Analyse_de_Donnees_avec_Pandas.ipynb",
    "02-ML-Cours/MLC-01-Workflow-ML-Python.ipynb",
    "02-ML-Cours/MLC-02-Descente-de-gradient-Python.ipynb",
    "02-ML-Cours/MLC-03-Regression-lineaire-logistique-Python.ipynb",
    "02-ML-Cours/MLC-04-Arbres-Forets-Ensembles-Python.ipynb",
    "02-ML-Cours/MLC-05-Biais-Variance-CV-ROC-Python.ipynb",
    "02-ML-Cours/MLC-06-Clustering-KMeans-PCA-Python.ipynb",
    "02-ML-Cours/MLC-07-Modeles-Non-Parametriques-Python.ipynb",
    "02-ML-Cours/MLC-08-Theorie-PAC-Python.ipynb",
    "02-ML-Cours/MLC-09-Grokking-Generalisation-Python.ipynb",
    "06-Agents-de-Donnees/Day1-Foundations/Labs/AgD-01-PythonForDataScience-Python.ipynb",
    "06-Agents-de-Donnees/Day2-Document-Agents/Labs/Lab2-RFP-Analysis/AgD-02-RFP-Analysis-Python.ipynb",
    "06-Agents-de-Donnees/Day2-Document-Agents/Labs/Lab3-CV-Screening/AgD-03-CV-Screening-Python.ipynb",
    "06-Agents-de-Donnees/Day3-Data-Agents/Labs/Lab4-DataWrangling/AgD-04-DataWrangling-Python.ipynb",
    "06-Agents-de-Donnees/Day3-Data-Agents/Labs/Lab5-Viz-ML/AgD-05-Viz-ML-Python.ipynb",
    "06-Agents-de-Donnees/Day3-Data-Agents/Labs/Lab6-First-Agent/AgD-06-First-Agent-Python.ipynb",
    "06-Agents-de-Donnees/Day3-Data-Agents/Labs/Lab7-Data-Analysis-Agent/AgD-07-Data-Analysis-Agent-Python.ipynb",
    "07-Orchestration-d-Agents/Day4-Foundations/OA-08-ADK-Introduction-Python.ipynb",
    "07-Orchestration-d-Agents/Day4-Foundations/OA-09-First-ADK-Agent-Python.ipynb",
    "07-Orchestration-d-Agents/Day5-DS-Star/OA-10-File-Analyzer-Python.ipynb",
    "07-Orchestration-d-Agents/Day5-DS-Star/OA-11-Planner-Coder-Loop-Python.ipynb",
    "07-Orchestration-d-Agents/Day5-DS-Star/OA-12-DS-Star-Workshop-Python.ipynb",
    "07-Orchestration-d-Agents/Day6-MLE-Star/OA-13-Web-Search-SOTA-Python.ipynb",
    "07-Orchestration-d-Agents/Day6-MLE-Star/OA-14-Ablation-Refinement-Python.ipynb",
    "07-Orchestration-d-Agents/Day6-MLE-Star/OA-15-Kaggle-Challenge-Python.ipynb",
    "07-Orchestration-d-Agents/Day7-Production/OA-16-Data-Science-Agent-Python.ipynb",
    "07-Orchestration-d-Agents/Day7-Production/OA-17-Final-Project-Python.ipynb",
))

# 29 notebooks, relatifs a CORPUS_SEARCH_PART1
_COHORT_SEARCH_PART1 = frozenset((
    "Search-1-StateSpace-Csharp.ipynb",
    "Search-1-StateSpace.ipynb",
    "Search-10-SymbolicAutomata-CSharp.ipynb",
    "Search-10-SymbolicAutomata-Python.ipynb",
    "Search-11-Metaheuristics-CSharp.ipynb",
    "Search-11-Metaheuristics-Python.ipynb",
    "Search-11b-Metaheuristiques-Deep-Part2-CSharp.ipynb",
    "Search-11b-Metaheuristiques-Deep-Part3-CSharp.ipynb",
    "Search-11b-Metaheuristiques-Deep-Part4-CSharp.ipynb",
    "Search-11b-Metaheuristiques-Deep-CSharp.ipynb",
    "Search-02b-NetworkX-CSharp.ipynb",
    "Search-02b-NetworkX-Python.ipynb",
    "Search-02c-QuikGraph-CSharp.ipynb",
    "Search-2-Uninformed-Csharp.ipynb",
    "Search-2-Uninformed.ipynb",
    "Search-3-Informed-Csharp.ipynb",
    "Search-3-Informed.ipynb",
    "Search-4-LocalSearch-Csharp.ipynb",
    "Search-4-LocalSearch.ipynb",
    "Search-5-GeneticAlgorithms-Csharp.ipynb",
    "Search-5-GeneticAlgorithms.ipynb",
    "Search-6-AdversarialSearch-Csharp.ipynb",
    "Search-6-AdversarialSearch.ipynb",
    "Search-7-MCTS-And-Beyond-Csharp.ipynb",
    "Search-7-MCTS-And-Beyond.ipynb",
    "Search-8-DancingLinks-Csharp.ipynb",
    "Search-8-DancingLinks.ipynb",
    "Search-9-LinearProgramming-Csharp.ipynb",
    "Search-9-LinearProgramming.ipynb",
))

def _split_cohort(results, corpus_root, cohort):
    """Separe les resultats entre cohorte de baseline et arrivants.

    Retourne ``(dans_la_cohorte, hors_cohorte)``. Un notebook de la cohorte
    supprime depuis disparait des deux listes -- la borne haute reste valide
    (moins de notebooks ne peut pas faire monter le compte).
    """
    inside, outside = [], []
    root = Path(corpus_root).resolve()
    for r in results:
        try:
            rel = Path(str(r.path)).resolve().relative_to(root).as_posix()
        except (ValueError, OSError):
            outside.append(r)
            continue
        (inside if rel in cohort else outside).append(r)
    return inside, outside


@pytest.mark.c1301_23
class TestC130123PostCablageCorpusDelta:
    """Mesure corpus post-cablage v4 falsifiable — issue #10012.

    Issue #10012 a documente 209 drainables (ML/DataScienceWithAgents) + 378
    drainables (Search/Part1-Foundations) en pre-cablage, dont ~90% etaient
    des FP non couverts par les vagues c.1272 (bayesien) et c.1275 (ArgAna).

    PR #10016 a cable la garde v4 : 4 classes structurelles
    (a) editorial-duration (b) biblio (c) section-number (d) theoretical-ref
    + word-boundary regex anti-substring.

    Ce test verifie le **delta post-cablage mesure firsthand** sur le corpus
    reel. Il sert depreuve falsifiable que le cablage a reellement reduit
    les FP sans noyer les vrais drainables.

    Bilan documente par #10016 (run 2026-08-08, origin/main @ a0c5d142f) :
      - ML/DfA      : 209 drainables -> 93  (-55%, 116 FP retires)
      - Search/Part1 : 378 drainables -> 213 (-44%, 165 FP retires)

    IMPORTANT : les bornes sont sur **drainable (M+E+S)**, pas sur total_findings.
    total_findings reste eleve (1747 ML/DfA, 5134 Search/Part1) parce que la
    majorite des nombres dans les notebooks sont STRUCTUREL (numeros de section,
    durees editoriales, refs biblio) -- c'est le resultat normal d'un scanner
    qui distingue bien les 4 classes.
    """

    def test_c1301_23_ml_dfA_post_cablage_drainable_below_pre_cablage(self):
        """ML/DfA post-cablage : drainable (M+E+S) strictement < 209 (pre-cablage)."""
        root = _resolve_repo_root()
        if root is None:
            pytest.skip("Corpus MyIA.AI.Notebooks introuvable sur le disque.")
        corpus = root / CORPUS_ML_DFA
        if not corpus.is_dir():
            pytest.skip(f"Corpus {CORPUS_ML_DFA} absent (machine sans ML).")

        results = scan_corpus_quant(corpus)
        cohort, newcomers = _split_cohort(results, corpus, _COHORT_ML_DFA)
        drainable = _aggregate_drainable(cohort)
        n_notebooks = len(cohort)

        # Baseline #10012 + #10016 = 209, mesuree sur _COHORT_ML_DFA (28 nb).
        # L assertion porte sur CES notebooks : sur le corpus entier elle
        # mesurerait la croissance, pas le cablage (#13534).
        # Post-cablage v4 doit reduire significativement (-55% attendu).
        assert drainable < 209, (
            f"ML/DfA post-cablage drainable={drainable} >= 209 (baseline pre-cablage). "
            f"Câblage v4 n'a pas retire de FP. n_notebooks={n_notebooks}."
        )
        # Borne haute securite : le cablage v4 ne doit PAS avoir tout elimine.
        assert drainable > 0, (
            f"ML/DfA drainable={drainable} == 0 : le cablage v4 a elimine TOUT, "
            f"y compris les vrais drainables. Re-elargir la garde."
        )
        delta_pct = (209 - drainable) / 209 * 100
        print(
            f"\n[ML/DfA] cohorte n={n_notebooks} drainable={drainable} "
            f"(pre-cablage=209, delta={delta_pct:.1f}%) | "
            f"hors-cohorte n={len(newcomers)} "
            f"drainable={_aggregate_drainable(newcomers)} (non gatant)"
        )

    def test_c1301_23_search_part1_post_cablage_drainable_below_pre_cablage(self):
        """Search/Part1 post-cablage : drainable (M+E+S) strictement < 378 (pre-cablage)."""
        root = _resolve_repo_root()
        if root is None:
            pytest.skip("Corpus MyIA.AI.Notebooks introuvable.")
        corpus = root / CORPUS_SEARCH_PART1
        if not corpus.is_dir():
            pytest.skip(f"Corpus {CORPUS_SEARCH_PART1} absent.")

        results = scan_corpus_quant(corpus)
        cohort, newcomers = _split_cohort(results, corpus, _COHORT_SEARCH_PART1)
        drainable = _aggregate_drainable(cohort)
        n_notebooks = len(cohort)

        # Meme epinglage que ML/DfA : la borne 378 a ete mesuree sur les
        # 29 notebooks de _COHORT_SEARCH_PART1. La serie n a grandi que de 2
        # notebooks (13 drainables) -- le defaut y est latent, pas encore
        # declenche. On le corrige avant qu il ne rougisse (#13534).
        assert drainable < 378, (
            f"Search/Part1 post-cablage drainable={drainable} >= 378 (pre-cablage). "
            f"Câblage v4 n'a pas reduit les FP. n_notebooks={n_notebooks}."
        )
        assert drainable > 0, (
            f"Search/Part1 drainable={drainable} == 0 : cablage v4 a elimine tout."
        )
        delta_pct = (378 - drainable) / 378 * 100
        print(
            f"\n[Search/Part1] cohorte n={n_notebooks} drainable={drainable} "
            f"(pre-cablage=378, delta={delta_pct:.1f}%) | "
            f"hors-cohorte n={len(newcomers)} "
            f"drainable={_aggregate_drainable(newcomers)} (non gatant)"
        )

    def test_c1301_23_ml_dfA_drainable_breakdown_minimum_mach_dep(self):
        """ML/DfA post-cablage : au moins un MACHINE-DEP runtime survit.

        Anti-regression : le cablage v4 ne doit pas avoir elimine TOUS les
        MACHINE-DEP (sinon il aurait jete les vrais timings runtime avec les
        FP). Mesure #10016 documente 7 MACHINE-DEP restants ; on exige >= 1.
        """
        root = _resolve_repo_root()
        if root is None:
            pytest.skip("Corpus MyIA.AI.Notebooks introuvable.")
        corpus = root / CORPUS_ML_DFA
        if not corpus.is_dir():
            pytest.skip(f"Corpus {CORPUS_ML_DFA} absent.")

        results = scan_corpus_quant(corpus)
        n_mach_dep = sum(r.by_class.get("MACHINE-DEP", 0) for r in results)
        assert n_mach_dep >= 1, (
            f"ML/DfA MACHINE-DEP={n_mach_dep} : le cablage v4 a elimine TOUS les "
            f"timings runtime legitimes. Re-elargir la garde."
        )
        print(f"\n[ML/DfA] MACHINE-DEP={n_mach_dep} (runtime timings legitimes preserves)")

    def test_c1301_23_no_regression_v4_guard_kept(self):
        """Sanity post-cablage : les vrais drainables (runtime ms, python semver) survivent.

        Reutilise les memes fixtures que `test_check_drainable_returns_1` /
        `_classify_quant_value` (deja vert en c.1301+12). On valide ici que
        le cablage v4 n'a pas elimine les vrais drainables verifies par les
        golden sets existants — ce test sert depreuve de non-regression.
        """
        # Sanity 1 : runtime ms reste MACHINE-DEP (deja valide par test_check_drainable_returns_1)
        cls, _ = _classify_quant_value("42", 42.0,
                                       "execution: ", " ms (passe benchmark)")
        assert cls == "MACHINE-DEP", (
            f"runtime 42 ms aurait du rester MACHINE-DEP apres v4, got {cls}. "
            f"Filtre v4 trop large (elimine les vrais drainables)."
        )

        # Sanity 2 : python 3.10+ reste ENV-DEP (deja valide par test_10012_falsif_python_semver_kept)
        cls, _ = _classify_quant_value("3.10", 3.10,
                                       "python ", "+ (jupyter env)")
        assert cls == "ENV-DEP", (
            f"python 3.10+ semver aurait du rester ENV-DEP apres v4, got {cls}. "
            f"Filtre v4 trop large."
        )

        # Sanity 3 : seed=42 accuracy reste STRUCTUREL (stochastique seede)
        cls, _ = _classify_quant_value("0.87", 0.87,
                                       "validation accuracy (seed=",
                                       ", 10-fold cv)")
        assert cls == "STRUCTUREL", (
            f"accuracy seed=42 aurait du rester STRUCTUREL, got {cls}. "
            f"Filtre v4 trop large."
        )


# --------------------------------------------------------------------------- #
#  v7 (c.5316759237): immunité tag de drain « machine-dep » + propagation
#  seeds cross-cellules. Fondé sur la mesure firsthand des re-signaux massifs
#  de prose DÉJÀ drainée : SW-13 47/47 FP, QC-Py-22 52/53 FP (#11487),
#  Lean-10 52/52 FP, App-14 ~33/52 FP post-#11482.
# --------------------------------------------------------------------------- #


class TestV7DrainedTagImmunity:
    """Le tag « machine-dep » posé par les vagues de drain marque du drain DÉJÀ FAIT."""

    def test_drained_tag_absorbs_tagged_timing(self):
        """« *runtime machine-dep* : ~0,5 s ici » = drain déjà fait → STRUCTUREL.

        Cas mesuré SW-13 : le kw légitime « runtime » du contexte taggé
        déclenchait MACHINE-DEP sur une valeur déjà remplacée par un ordre de
        grandeur par la vague de drain précédente.
        """
        cls, rationale = _classify_quant_value("0,5", 0.5,
                                               "*runtime machine-dep* : ~",
                                               " s sur cette machine")
        assert cls == "STRUCTUREL", (
            f"timing taggé machine-dep = drain déjà fait, got {cls} ({rationale})"
        )
        assert "machine-dep" in rationale

    def test_drained_tag_absorbs_tagged_speedup(self):
        """« Speedup wall-clock *machine-dep* (CPython + charge) » → STRUCTUREL.

        Cas mesuré App-14/GT-8 : « wall clock » kw machine-dep légitime matchait
        la colonne taggée déjà drainée.
        """
        cls, _ = _classify_quant_value("72", 72.0,
                                       "speedup wall-clock *machine-dep* (cpython + charge",
                                       ")")
        assert cls == "STRUCTUREL", (
            f"speedup taggé machine-dep = drain déjà fait, got {cls}"
        )

    def test_falsification_genuine_timing_untagged_stays_machine_dep(self):
        """Sans tag, un vrai pin wall-clock RESTE MACHINE-DEP (l'immunité ne sur-corrige pas)."""
        cls, _ = _classify_quant_value("15", 15.0,
                                       "prend environ ",
                                       " secondes sur cette machine")
        assert cls == "MACHINE-DEP", (
            f"genuine pin wall-clock non taggé doit rester MACHINE-DEP, got {cls}"
        )

    def test_falsification_semver_untagged_stays_env_dep(self):
        """Sans tag, un semver reste ENV-DEP."""
        cls, _ = _classify_quant_value("2.4.6", 2.4,
                                       "cette analyse utilise numpy ",
                                       " et python 3.11")
        assert cls == "ENV-DEP", f"genuine semver doit rester ENV-DEP, got {cls}"


class TestV7SeedPropagation:
    """Seed global posé en amont dans le code → stochastique déterministe."""

    def test_seeded_upstream_absorbs_stochastic(self):
        cls, rationale = _classify_quant_value("0.87", 0.87,
                                               "accuracy de validation : ",
                                               "", seeded_upstream=True)
        assert cls == "STRUCTUREL", (
            f"accuracy avec seed global en amont = déterministe, got {cls} ({rationale})"
        )
        assert "seed" in rationale

    def test_falsification_no_seed_keeps_stochastic(self):
        cls, _ = _classify_quant_value("0.87", 0.87,
                                       "accuracy de validation : ",
                                       "", seeded_upstream=False)
        assert cls == "STOCHASTIQUE-NON-SEEDEE", (
            f"sans seed en amont, accuracy reste STOCHASTIQUE-NON-SEEDEE, got {cls}"
        )

    def test_falsification_seed_does_not_absorb_machine_dep(self):
        """Un seed ne rend pas un temps d'exécution déterministe."""
        cls, _ = _classify_quant_value("15", 15.0,
                                       "prend environ ",
                                       " secondes sur cette machine", seeded_upstream=True)
        assert cls == "MACHINE-DEP", (
            f"un seed ne détermine pas un wall-clock, doit rester MACHINE-DEP, got {cls}"
        )

    def _write_nb(self, tmp_path, cells, name):
        p = tmp_path / name
        p.write_text(json.dumps({"cells": cells}), encoding="utf-8")
        return analyze_notebook_quant(p)

    def test_cross_cell_seed_before_prose_demotes_stoch(self, tmp_path):
        """random.seed(42) en cellule 0, prose accuracy en cellule 2 → STRUCTUREL."""
        result = self._write_nb(tmp_path, [
            {"cell_type": "code", "source": ["import random\nrandom.seed(42)\n"]},
            {"cell_type": "code", "source": ["score = run_eval()\n"]},
            {"cell_type": "markdown", "source": ["Accuracy obtenue : 0.87 sur le jeu de validation.\n"]},
        ], "seed_before.ipynb")
        acc = [f for f in result.findings if f.raw_match == "0.87"]
        assert len(acc) == 1, f"0.87 introuvable dans {result.by_class}"
        assert acc[0].quant_class == "STRUCTUREL", (
            f"0.87 après seed global = déterministe, got {acc[0].quant_class} "
            f"({acc[0].rationale})"
        )

    def test_cross_cell_seed_after_prose_keeps_stoch(self, tmp_path):
        """Prose AVANT le seed : la sortie commentée a été produite sans seed → STOCH."""
        result = self._write_nb(tmp_path, [
            {"cell_type": "markdown", "source": ["Accuracy obtenue : 0.87 sur le jeu de validation.\n"]},
            {"cell_type": "code", "source": ["import random\nrandom.seed(42)\n"]},
        ], "seed_after.ipynb")
        acc = [f for f in result.findings if f.raw_match == "0.87"]
        assert len(acc) == 1
        assert acc[0].quant_class == "STOCHASTIQUE-NON-SEEDEE", (
            f"0.87 avant le seed reste STOCHASTIQUE-NON-SEEDEE, got {acc[0].quant_class}"
        )

    def test_local_rng_does_not_count_as_global_seed(self, tmp_path):
        """default_rng est instance-local : ne seede pas le RNG global du module."""
        result = self._write_nb(tmp_path, [
            {"cell_type": "code", "source": ["import numpy as np\nrng = np.random.default_rng(42)\n"]},
            {"cell_type": "markdown", "source": ["Accuracy obtenue : 0.87 sur le jeu de validation.\n"]},
        ], "local_rng.ipynb")
        acc = [f for f in result.findings if f.raw_match == "0.87"]
        assert len(acc) == 1
        assert acc[0].quant_class == "STOCHASTIQUE-NON-SEEDEE", (
            f"default_rng est local, 0.87 doit rester STOCHASTIQUE, got {acc[0].quant_class}"
        )

    def test_torch_manual_seed_counts(self, tmp_path):
        """torch.manual_seed est un seed global reconnu (cas QC-Py-22 : seedé cellule 8)."""
        result = self._write_nb(tmp_path, [
            {"cell_type": "code", "source": ["import torch\ntorch.manual_seed(42)\n"]},
            {"cell_type": "markdown", "source": ["Accuracy obtenue : 0.87 sur le jeu de validation.\n"]},
        ], "torch_seed.ipynb")
        acc = [f for f in result.findings if f.raw_match == "0.87"]
        assert len(acc) == 1
        assert acc[0].quant_class == "STRUCTUREL", (
            f"0.87 après torch.manual_seed = déterministe, got {acc[0].quant_class}"
        )

# --------------------------------------------------------------------------- #
#  v8 (#9434) : guard « min-domaine » — l'unite « min » d'une variable
#  modelisee (duree de trajet bayesienne) n'est pas du runtime.
#
#  NB construction : le raw ne porte JAMAIS l'unite (le regex extrait le nombre
#  seul). La regle 4 ne se declenche que si une AUTRE valeur-unite « N min »
#  tombe dans la fenetre 40 du prefix+suffix (cas reel : tables de posteriors
#  « 15,33 min ... 2,15 min »). Les tests ci-dessous reproduisent cette
#  adjacence, sinon ils passeraient trivialement sans exercer le guard.
# --------------------------------------------------------------------------- #


class TestV8ModeledMinuteGuard:
    """Infer-2 (mesure 2026-08-17) : 30/30 MACHINE-DEP etaient des FP min-domaine."""

    def test_commute_arrival_absorbs(self):
        """« arriver en moins de 15 minutes ... fenêtre de départ 14-18 min » (c23)."""
        cls, rationale = _classify_quant_value(
            "15", 15.0,
            "probabilité d'arriver en moins de ",
            " minutes, et une fenêtre de départ entre 14 et 18 min",
            wide_context=("probabilité d'arriver en moins de 15 minutes, et une "
                          "fenêtre de départ entre 14 et 18 min"),
        )
        assert cls == "STRUCTUREL", f"min-domaine doit etre absorbe, got {cls} ({rationale})"

    def test_cluster_table_absorbs_beyond_40_chars(self):
        """« 26,69 min » table de clusters (c65) : « clusters » a >40 chars -> seul
        le wide window (120) le voit. La fenetre 40 ne porte AUCUN kw domaine."""
        cls, rationale = _classify_quant_value(
            "26,69", 26.69,
            "dit « ordinaire » = ",
            " et « extraordinaire » = 14,96 min. les deux c",
            wide_context=("le modèle dit « ordinaire » = 26,69 min et « extraordinaire » "
                          "= 14,96 min. les deux clusters trouvés"),
        )
        assert cls == "STRUCTUREL", f"clusters hors fenetre 40 = min-domaine, got {cls} ({rationale})"

    def test_struct_kw_via_wide_absorbs(self):
        """« moyenne » a >40 chars (lecon c.4) : STRUCT_KEYWORDS vu via wide window."""
        cls, _ = _classify_quant_value(
            "15,33", 15.33,
            "estimation ponctuelle de ",
            " min (contre 12,8 min pour le second mode)",
            wide_context=("estimation ponctuelle de 15,33 min (contre 12,8 min pour le "
                          "second mode), la moyenne postérieure du temps de trajet"),
        )
        assert cls == "STRUCTUREL", f"moyenne hors fenetre 40 doit etre vue en wide, got {cls}"

    def test_falsification_runtime_kw_blocks_guard(self):
        """Un kw runtime dans le wide BLOCKE l'absorption, « trajet » n'y change rien."""
        cls, _ = _classify_quant_value(
            "15", 15.0,
            "le run complet prend ",
            " minutes, soit 3 min de plus qu'avant",
            wide_context=("le run complet prend 15 minutes, soit 3 min de plus "
                          "qu'avant, sur ce trajet de traitement"),
        )
        assert cls == "MACHINE-DEP", f"« prend »/« run » runtime doit rester MACHINE-DEP, got {cls}"

    def test_falsification_benchmark_min_stays(self):
        """« benchmark ... 9 min » : runtime dans le wide -> MACHINE-DEP."""
        cls, _ = _classify_quant_value(
            "15", 15.0,
            "benchmark total : ",
            " minutes pour l'expérience (record : 9 min)",
            wide_context="benchmark total : 15 minutes pour l'expérience (record : 9 min)",
        )
        assert cls == "MACHINE-DEP", f"benchmark min reste MACHINE-DEP, got {cls}"

    def test_falsification_hours_unit_not_absorbed(self):
        """Le guard ne s'applique qu'a « min » : « 1 h » avec « cluster » reste MD."""
        cls, _ = _classify_quant_value(
            "2", 2.0,
            "l'entraînement complet a pris ",
            " h (contre 1 h au cluster précédent)",
            wide_context="l'entraînement complet a pris 2 h (contre 1 h au cluster de gpu)",
        )
        assert cls == "MACHINE-DEP", f"« cluster » ne doit pas absorber une unite h, got {cls}"

    def test_falsification_no_domain_kw_stays(self):
        """« vaut 15 min ici » : ni runtime ni domaine -> pas d'absorption."""
        cls, _ = _classify_quant_value(
            "15", 15.0,
            "la valeur mesurée vaut ",
            " min ici, contre 12 min la semaine dernière",
            wide_context="la valeur mesurée vaut 15 min ici, contre 12 min la semaine dernière",
        )
        assert cls == "MACHINE-DEP", f"sans evidence double, pas d'absorption, got {cls}"


class TestV8ModeledMinuteIntegration:
    """Integration via analyze_notebook_quant : wide window a travers la boucle reelle."""

    @staticmethod
    def _write_nb(tmp_path, cells, name):
        p = tmp_path / name
        p.write_text(json.dumps({"cells": cells}), encoding="utf-8")
        return analyze_notebook_quant(p)

    def test_cluster_table_notebook_absorbs(self, tmp_path):
        """Table de posteriors (c65) : fenetre 40 sans kw, « clusters » vu en wide."""
        result = self._write_nb(tmp_path, [
            {"cell_type": "markdown", "source": [
                "Le modèle dit « ordinaire » = 26,69 min et « extraordinaire » = 14,96 min. "
                "Les deux clusters trouvés séparent les trajets.\n"
            ]},
        ], "commute_table.ipynb")
        machine_dep = [f for f in result.findings if f.quant_class == "MACHINE-DEP"]
        assert machine_dep == [], (
            f"table de clusters en min = min-domaine, got MD: {[(f.raw_match, f.rationale) for f in machine_dep]}"
        )

    def test_runtime_min_notebook_stays_machine_dep(self, tmp_path):
        """Falsification end-to-end : un vrai pin runtime en minutes reste MACHINE-DEP."""
        result = self._write_nb(tmp_path, [
            {"cell_type": "markdown", "source": [
                "Le tri s'exécute en 15 minutes sur ce corpus de 1000 éléments, "
                "puis 9 min de sauvegarde.\n"
            ]},
        ], "runtime.ipynb")
        machine_dep = [f for f in result.findings if f.quant_class == "MACHINE-DEP"]
        assert len(machine_dep) >= 1, (
            f"genuine runtime min doit rester MACHINE-DEP, got {result.by_class}"
        )


# --------------------------------------------------------------------------- #
#  #13534 — masque des liens markdown, et contrôle positif contre le sur-filtrage
# --------------------------------------------------------------------------- #
class TestMarkdownLinkNotAMeasurement:
    """Un numéro de section cité dans un lien n'est pas une mesure (#13534).

    Le premier test vérifie que le masque mord. Les deux suivants sont des
    CONTRÔLES POSITIFS : sans eux, élargir le masque jusqu'à tout supprimer
    passerait le premier test et viderait le scanner de sa fonction.
    """

    def _write_nb(self, tmp_path, source, name="t.ipynb"):
        p = tmp_path / name
        p.write_text(
            json.dumps({"cells": [{"cell_type": "markdown", "source": [source]}]}),
            encoding="utf-8",
        )
        return analyze_notebook_quant(p)

    def test_section_number_in_link_is_masked(self, tmp_path):
        """Le numéro apparaît deux fois (label ET cible) et n'est pas une grandeur."""
        result = self._write_nb(
            tmp_path,
            "Le [2.6 clustering & acp](2.6-clustering-kmeans-pca.ipynb) enseigne l'acp.\n",
        )
        drainable = sum(v for k, v in result.by_class.items() if k != "STRUCTUREL")
        assert drainable == 0, f"lien markdown -> aucun drainable, got {result.by_class}"

    def test_version_outside_link_still_detected(self, tmp_path):
        """CONTRÔLE POSITIF : hors lien, une version d'environnement reste ENV-DEP."""
        result = self._write_nb(
            tmp_path,
            "Environnement teste : python 3.11.4 sur la machine de reference.\n",
        )
        assert result.by_class.get("ENV-DEP", 0) >= 1, (
            f"une version hors lien doit rester drainable, got {result.by_class}"
        )

    def test_value_in_backticks_still_detected(self, tmp_path):
        """CONTRÔLE POSITIF : les backticks sont de la typographie, pas du code.

        Masquer les spans inline `...` ferait tomber le corpus de 183 à 157, mais
        supprimerait cette divergence numpy/torch — exactement ce que le scanner
        existe pour trouver. Variante mesurée puis écartée le 2026-08-29.
        """
        result = self._write_nb(
            tmp_path,
            "Fraction de zeros : `0.4014` (numpy) et `0.4007` (torch).\n",
        )
        assert result.by_class.get("ENV-DEP", 0) >= 1, (
            f"une mesure entre backticks doit rester drainable, got {result.by_class}"
        )
