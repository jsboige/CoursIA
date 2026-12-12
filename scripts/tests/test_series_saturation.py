#!/usr/bin/env python3
"""Tests de rattachement de `series_saturation.py` (#13435).

Le defaut vise : `_DECL_RE` comptait un renvoi purement referentiel
(`voir #N`, bare `EPIC #N`) comme une declaration de travail -- la PR se
voyait rattachee a la zone dominante de l'issue citee, ce qui amortissait le
poids d'une issue neutre et gonflait l'expansion apparente d'une zone deja
saturee (reserve Hermes sur #13419, mesure : 19/459 rattachements sur la
fenetre 14 j du 2026-08-29).

Un detecteur se valide par ses faux negatifs (anti-regression.md) : les
controles ci-dessous epinglent les DEUX sens -- le renvoi de contexte NE
rattache PAS, la declaration (et la forme structurelle) rattache.

Extension #13507 : `parent_issue` applique la meme distinction declaration vs
renvoi -- le motif nu `EPIC #N` ne rattache qu'en tete de corps, jamais au
fil du texte.
"""
from __future__ import annotations

import datetime as dt
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts" / "coordination"))

import series_saturation as ss  # noqa: E402


def _pr(body: str = "", title: str = "", number: int = 9999) -> dict:
    return {"body": body, "title": title, "number": number}


def test_context_ref_voir_does_not_attach():
    """Controle positif du fix : `voir #N` seul ne rattache pas (#13435)."""
    cited = ss.cited_issues(_pr(body="Contexte historique : voir #12373 pour le recit."))
    assert 12373 not in cited, f"`voir #N` ne doit pas rattacher, cite={cited}"


def test_context_bare_epic_does_not_attach():
    """Un bare `EPIC #N` en prose ne declare pas servir la zone."""
    cited = ss.cited_issues(_pr(body="Pourquoi ce bump etait attendu. L'EPIC #4960 suit son cours ailleurs."))
    assert 4960 not in cited, f"bare `EPIC #N` ne doit pas rattacher, cite={cited}"


def test_context_ombrelle_does_not_attach():
    cited = ss.cited_issues(_pr(body="Cadre general (ombrelle #11268), hors perimetre de cette PR."))
    assert 11268 not in cited, f"`ombrelle #N` ne doit pas rattacher, cite={cited}"


def test_declaration_see_attaches():
    """La classe declaration rattache toujours (regression guard du split)."""
    cited = ss.cited_issues(_pr(body="Contribution partielle. See #12373."))
    assert 12373 in cited, f"`See #N` doit rattacher, cite={cited}"


def test_declaration_closes_attaches():
    cited = ss.cited_issues(_pr(body="Closes #11168."))
    assert 11168 in cited


def test_declaration_refs_attaches():
    cited = ss.cited_issues(_pr(body="Refs : #12373 (epic)."))
    assert 12373 in cited, "`Refs :` doit rattacher meme suivi de `(epic)` en parenthese"


def test_structural_enfant_de_attaches():
    """Les formes structurelles restent des declarations (via _PARENT_RE)."""
    cited = ss.cited_issues(_pr(body="Enfant de l'Epic #12373, paire 4/9."))
    assert 12373 in cited, f"`Enfant de l'Epic #N` doit rattacher, cite={cited}"


def test_structural_paire_de_attaches():
    cited = ss.cited_issues(_pr(body="Paire 3/9 de l'EPIC #12373."))
    assert 12373 in cited, f"`Paire N/N de l'EPIC #N` doit rattacher, cite={cited}"


def test_title_ref_still_attaches():
    """Les refs du titre ne dependent pas du split (_REF_RE inchange)."""
    cited = ss.cited_issues(_pr(body="Rien de special.", title="fix(mgs,#12373): livraison"))
    assert 12373 in cited


def test_prev_grain_line_masked():
    """La clause `prev:` du tag Grain reste masquee (adjacence != sujet)."""
    cited = ss.cited_issues(_pr(body="Grain: MED/lean -- lane x:y -- prev: MED/lean #10999\n\nCloses #12373."))
    assert 10999 not in cited, "prev: ne doit jamais rattacher"
    assert 12373 in cited


def test_saturation_does_not_map_zone_from_context_ref():
    """Integration : une PR `voir #N` seule ne cree pas d'entree issue->zone."""
    prs = [{
        "number": 4242,
        "title": "feat(x): unrelated work",
        "body": "Incidemment, voir #12373 pour le contexte.",
        "files": [{"path": "MyIA.AI.Notebooks/Search/Part4-Metaheuristics/Foo.ipynb",
                   "additions": 10, "deletions": 0}],
    }]
    zones, i2f = ss.saturation(prs)
    assert 12373 not in i2f, f"renvoi contexte ne doit pas mapper l'issue a une zone, i2f={i2f}"
    assert "MyIA.AI.Notebooks/Search/Part4-Metaheuristics" in zones


def test_saturation_maps_zone_from_declaration():
    """Integration miroir : `See #N` + depot dans la zone rattache #N."""
    prs = [{
        "number": 4243,
        "title": "feat(x): work",
        "body": "See #12373.",
        "files": [{"path": "MyIA.AI.Notebooks/Search/Part4-Metaheuristics/Foo.ipynb",
                   "additions": 10, "deletions": 0}],
    }]
    zones, i2f = ss.saturation(prs)
    assert i2f.get(12373) == "MyIA.AI.Notebooks/Search/Part4-Metaheuristics"


# --- Emballement : la MAGNITUDE que la polarite ne voit pas -----------------
# Les deux premiers tests sont les DEUX zones reelles mesurees le 2026-08-29 :
# c'est leur ecart qui definit le critere, et non l'inverse. Si un jour le
# seuil devait bouger, c'est ce couple qui doit continuer a se separer.


def _slot(landed, exp, con):
    return {"new_notebooks": landed, ss.EXPANSION: exp,
            ss.CONSOLIDATION: con, ss.NEUTRAL: 0}


def test_runaway_fires_on_dswa_shape():
    """DataScienceWithAgents mesure : 11 arrivees, 3 consolidations ouvertes.

    Le verdict de POLARITE la disait OK -- trois remedes ouverts pour deux
    expansions ouvertes. C'est exactement la zone que le user a nommee comme
    symptomatique. La parite ne suffit pas : elle ne compte pas ce qui est
    deja tombe.
    """
    slot = _slot(11, 2, 3)
    assert ss.zone_verdict(slot) == ss.BALANCED, "la polarite reste OK -- c'est le point"
    assert ss.is_runaway(slot), "11 arrivees pour 3 consolidations = emballement"


def test_runaway_silent_on_mgs_shape():
    """Search/Part4-Metaheuristics mesure : 6 arrivees, 3 consolidations.

    Zone signalee en premier par le user, mais dont la consolidation est
    engagee (EPIC #12373). Un critere qui la ferait rougir sanctionnerait le
    remede en cours -- le meme defaut que l'amortissement aveugle corrige la
    veille.
    """
    slot = _slot(6, 1, 3)
    assert not ss.is_runaway(slot), "consolidation engagee : ne pas sanctionner"


def test_runaway_ignores_small_zones():
    """Trois notebooks sans aucun remede, c'est petit -- pas emballe.

    `SANS REMEDE` dit deja ce qu'il faut en faire. Qualifier ca d'emballement
    diluerait le mot sur le cas ou il n'apporte rien.
    """
    slot = _slot(3, 0, 0)
    assert ss.zone_verdict(slot) == ss.NO_REMEDY
    assert not ss.is_runaway(slot)


def test_runaway_fires_with_zero_consolidation():
    """Le plancher a 1 evite la division par zero ET tient le cas le pire.

    Six arrivees et aucun remede ouvert doit rougir : c'est le cas ou personne
    n'a encore ouvert la contrepartie.
    """
    assert ss.is_runaway(_slot(6, 4, 0))


def test_runaway_is_orthogonal_to_polarity():
    """Une zone peut etre DESEQUILIBREE sans etre emballee, et l'inverse.

    Les deux mesures repondent a deux questions differentes ; les fondre en
    une seule ferait perdre celle qui manquait.
    """
    petite_desequilibree = _slot(2, 5, 0)
    assert ss.zone_verdict(petite_desequilibree) == ss.IMBALANCED
    assert not ss.is_runaway(petite_desequilibree)

    grosse_ok = _slot(12, 0, 1)
    assert ss.zone_verdict(grosse_ok) == ss.BALANCED
    assert ss.is_runaway(grosse_ok)


# --- Polarity : forme [<tag> N/M] (#13533) --------------------------------
# Bug #13533 : la sous-fille EPIC #12373 utilise la forme compacte
# `paire 4/9` precede d'une etiquette (ex. `[MGS-vs-mealpy 4/9]`).
# Le pattern originel `paire \d+\s*/\s*\d+` ne matche pas cette forme,
# et la sous-fille tombe en `consolidation` par defaut, ce qui fausse
# la parite de `Search/Part4-Metaheuristics` : 5 expansions mesuerees
# comme `consolidation` (vs parite reelle 6/5 OK).
# Le pattern etendu doit :
#   1. Rattraper la forme bracket-tag exact -- sans bruit sur les autres.
#   2. Ne pas reclasser `consolidation` ni `neutral` (sanity guards).
#   3. Rattraper la forme `paire N/M` SANS etiquette (le pattern originel).


def test_polarity_bracket_tag_pattern_is_expansion():
    """#13533 -- `paire N/M` precede d'un tag [<...>] est expansion."""
    title = "[MGS-vs-mealpy 4/9] Algorithme genetique vs metaheuristique"
    assert ss.polarity(title, "") == ss.EXPANSION, (
        f"forme bracket-tag classee {ss.polarity(title, '')!r}, "
        f"attendue {ss.EXPANSION!r}"
    )


def test_polarity_bracket_tag_variations_all_expansion():
    """Variations reelles mesurees sur les 5 sous-filles #12373."""
    for title in (
        "[MGS-vs-mealpy 4/9] titre",
        "[MGS-vs-mealpy  4 / 9 ] titre",
        "[autre-tag 1/12] titre",
        "[foo bar 7/42] titre",
    ):
        assert ss.polarity(title, "") == ss.EXPANSION, (
            f"variation {title!r} classee {ss.polarity(title, '')!r}"
        )


def test_polarity_bracket_tag_does_not_regress_consolidation():
    """Sanity guard -- le pattern ne doit pas reclasser une consolidation.

    Si `_EXPANSION_RE` mange un ratio qui suit un mot-cle consolidation
    (ex. `consolidation 4/9`), la polarite bascule. Verifier que
    l'ordre `_CONSOLIDATION_RE` -> `_EXPANSION_RE` tient.
    """
    title = "consolidation 4/9 vers une seule paire"
    assert ss.polarity(title, "") == ss.CONSOLIDATION, (
        f"consolidation classee {ss.polarity(title, '')!r} -- regression"
    )


def test_polarity_bracket_tag_does_not_match_neutral():
    r"""Sanity guard -- un titre neutre sans aucune paire ne doit pas matcher.

    Si le pattern etait trop large (ex. `[\d+\s*/\s*\d+]`), il mangerait
    `4/9` isoles. Le pattern exige un tag texte (non-vide) avant le ratio.
    """
    assert ss.polarity("note de release", "") == ss.NEUTRAL
    assert ss.polarity("ratio 4/9 hors bracket-tag", "") == ss.NEUTRAL


def test_zone_verdict_matches_legacy_inline_logic():
    """Le verdict extrait doit rendre EXACTEMENT ce que le picker rendait.

    `SANS REMEDE` a un effet de bord -- il retient des grains hors tirage.
    Extraire la logique sans la reproduire au bit pres changerait le tirage
    en silence.
    """
    for landed in (0, 3, 9):
        for exp in range(4):
            for con in range(4):
                slot = _slot(landed, exp, con)
                if exp == 0 and con == 0:
                    attendu = "SANS REMEDE"
                elif con >= exp:
                    attendu = "OK"
                else:
                    attendu = "DESEQUILIBRE"
                assert ss.zone_verdict(slot) == attendu, (landed, exp, con)


def test_zone_umbrellas_names_the_feeding_epic():
    """Nommer l'EPIC : sans lui, le lecteur du verdict doit le chercher."""
    pool = [
        {"number": 1, "parent": 12373, "title": "a", "body": ""},
        {"number": 2, "parent": 12373, "title": "b", "body": ""},
        {"number": 3, "parent": 999, "title": "c", "body": ""},
        {"number": 4, "parent": None, "title": "d", "body": ""},
    ]
    i2f = {1: "Z", 2: "Z", 3: "Z", 4: "Z"}
    out = ss.zone_umbrellas(i2f, pool)
    assert out["Z"] == {12373: 2, 999: 1}, out


def test_zone_umbrellas_empty_when_no_parent_declared():
    """Zone chaude sans EPIC : le cas le PLUS grave, pas le plus propre.

    Il doit rendre un vide explicite, que l'appelant rend en clair -- personne
    n'y est comptable de la contrepartie.
    """
    pool = [{"number": 1, "parent": None, "title": "a", "body": ""}]
    assert ss.zone_umbrellas({1: "Z"}, pool) == {}


def test_zone_umbrellas_names_root_tracker_attested_in_zone():
    """Tracker racine sans fille ouverte (#13934) : nomme pour sa zone.

    Ses tranches vivent dans des PRs mergees qui le citent -- `issue_to_family`
    l'atteste dans la zone, `parent` reste None, et sans la source (2) la zone
    chaude rendait "(aucun EPIC declare)" alors que son remede est ouvert.
    """
    pool = [
        {"number": 100, "parent": None, "title": "Enrichissement AI-Engine-WordPress : ",
         "body": "queue de tranches -- la zone reste vivante", "labels": []},
        {"number": 101, "parent": None, "title": "d", "body": "", "labels": []},
    ]
    i2f = {100: "GenAI/Plateformes-Conversationnelles", 101: "Z"}
    out = ss.zone_umbrellas(i2f, pool)
    assert out["GenAI/Plateformes-Conversationnelles"] == {100: 1}, out


def test_zone_umbrellas_names_epic_label_root_attested():
    """EPIC racine par label, attestee dans une zone : nommee comme comptable."""
    pool = [
        {"number": 50, "parent": None, "title": "g", "labels": ["EPIC"], "body": ""},
        {"number": 51, "parent": None, "title": "h", "body": ""},
    ]
    out = ss.zone_umbrellas({50: "Z"}, pool)
    assert out["Z"] == {50: 1}, out


def test_zone_umbrellas_ignores_plain_attested_issue():
    """Une issue ordinaire attestee n'est pas nommee comptable.

    Le controle negatif du garde d'attribution : le predicat repare qui rend
    "tout le monde alimente tout" est un predicat casse dans l'autre sens.
    """
    pool = [{"number": 7, "parent": None, "title": "upgrade", "body": ""}]
    assert ss.zone_umbrellas({7: "Z"}, pool) == {}


def test_zone_umbrellas_ignores_unattested_tracker_mention():
    """Tracker mentionne mais NON atteste : pas de comptable.

    L'attestation (`issue_to_family`, PRs mergees qui citent l'issue) est la
    porte d'entree : une issue qui ne fait que citer la zone dans son texte
    (body de diagnostic, renvoi de contexte) ne nomme pas la zone -- le cas
    d'un corps qui paraphrasait "queue de tranches" en se citant lui-meme.
    """
    pool = [
        {"number": 200, "parent": None, "title": "x",
         "body": "queue de tranches -- zone Z mentionnee au fil du texte",
         "labels": []},
    ]
    assert ss.zone_umbrellas({}, pool) == {}


def test_zone_umbrellas_rejects_parented_tranche_child():
    """Fille d'EPIC titree "tranches" : pas un comptable en propre.

    Le predicat de tracker (titre "tranches") s'applique aussi a une fille
    d'EPIC : un sous-grain qui dit "tranche" dans son titre ne devient pas
    racine pour autant. Sans le gate `parent is None` de la source (2), cette
    fille attestee est comptee a la fois comme elle-meme (3) ET sous son
    parent (9) -- la zone rend alors {9:1, 3:1} au lieu de {9:1}.
    """
    pool = [
        {"number": 3, "parent": 9, "title": "tranches de l'EPIC #9",
         "body": "", "labels": []},
    ]
    out = ss.zone_umbrellas({3: "Z"}, pool)
    assert out["Z"] == {9: 1}, out


# --- Attribution : ce qui empechait de NOMMER l'EPIC -----------------------


def test_family_from_text_prefers_frequency_over_length():
    """Le sujet est ce que l'issue REPETE, pas sa plus longue citation.

    Cas reel : l'EPIC #13504 nomme deux fois `ML/DataScienceWithAgents` et
    cite une fois `Search/Part4-Metaheuristics` dans un tableau de
    comparaison. Le second est plus LONG (45 vs 44). Sous l'ancien
    tie-break, l'EPIC ouvert pour declarer une zone se rattachait a l'autre
    -- l'organe repondait le contraire de ce qui venait d'etre ecrit.
    """
    fams = ["MyIA.AI.Notebooks/ML/DataScienceWithAgents",
            "MyIA.AI.Notebooks/Search/Part4-Metaheuristics"]
    txt = ("MyIA.AI.Notebooks/ML/DataScienceWithAgents est la zone chaude. "
           "La suivante, MyIA.AI.Notebooks/Search/Part4-Metaheuristics, est "
           "a 6. Voir MyIA.AI.Notebooks/ML/DataScienceWithAgents.")
    assert ss.family_from_text(txt, fams) == fams[0]


def test_family_from_text_length_still_breaks_ties():
    """A frequence egale, la longueur departage -- le garde d'origine tient."""
    fams = ["MyIA.AI.Notebooks/GenAI/Texte", "GenAI"]
    assert ss.family_from_text("MyIA.AI.Notebooks/GenAI/Texte", fams) == fams[0]


def test_distinctive_segment_matches_identifiers_not_words():
    """Un identifiant se cherche seul ; un mot francais courant, jamais.

    C'est la condition qui permet a un TITRE de rattacher une zone : personne
    n'ecrit le chemin complet dans un titre. Le refus total protegeait de
    `Texte`, il coutait `DataScienceWithAgents`.
    """
    for mot in ("Texte", "Audio", "Video", "Search", "ML"):
        assert not ss._is_distinctive(mot), mot
    for ident in ("DataScienceWithAgents", "Part4-Metaheuristics",
                  "ML-Training-Pipeline", "ArgumentAnalysis", "ICT-Series"):
        assert ss._is_distinctive(ident), ident


def test_family_from_title_alone_resolves_a_distinctive_zone():
    """Integration : le titre reel de #13505 doit suffire."""
    fams = ["MyIA.AI.Notebooks/ML/DataScienceWithAgents"]
    titre = ("consolidation(DataScienceWithAgents): absorber 2.8c dans "
             "2.8b/2.8d")
    assert ss.family_from_text(titre, fams) == fams[0]


def test_family_from_text_does_not_match_common_word_zone_by_leaf():
    """Miroir : `Texte` en prose ne doit rattacher aucune zone."""
    fams = ["MyIA.AI.Notebooks/GenAI/Texte"]
    assert ss.family_from_text("On corrige le texte de la conclusion.",
                               fams) is None


def test_issue_zone_is_a_series_not_a_script_path():
    """Une zone est une SERIE de notebooks, pas `scripts/<fichier>.py`.

    Cas reel : mes propres PRs de picker citent #12373 (l'EPIC MGS) en prose
    et ne touchent que des scripts. `i2f[12373]` valait donc
    `scripts/coordination/series_saturation.py`, et TOUTE fille de cet EPIC heritait de la
    zone d'un script au lieu de sa serie.
    """
    prs = [
        {"number": 1, "title": "tooling", "body": "See #12373.",
         "files": [{"path": "scripts/coordination/series_saturation.py",
                    "additions": 40, "deletions": 2}]},
        {"number": 2, "title": "notebook", "body": "See #12373.",
         "files": [{"path": "MyIA.AI.Notebooks/Search/Part4-Metaheuristics/"
                            "MGS-30.ipynb", "additions": 900, "deletions": 0}]},
    ]
    _, i2f = ss.saturation(prs)
    assert i2f[12373] == "MyIA.AI.Notebooks/Search/Part4-Metaheuristics", i2f


def test_series_attribution_is_not_overwritten_by_a_later_script_pr():
    """La promotion va dans UN sens : serie remplace non-serie, jamais l'inverse."""
    prs = [
        {"number": 2, "title": "notebook", "body": "See #12373.",
         "files": [{"path": "MyIA.AI.Notebooks/Search/Part4-Metaheuristics/"
                            "MGS-30.ipynb", "additions": 900, "deletions": 0}]},
        {"number": 3, "title": "tooling", "body": "See #12373.",
         "files": [{"path": "scripts/pick_idle_grain.py",
                    "additions": 40, "deletions": 2}]},
    ]
    _, i2f = ss.saturation(prs)
    assert i2f[12373] == "MyIA.AI.Notebooks/Search/Part4-Metaheuristics"


def test_is_series_rejects_tooling_paths():
    assert ss._is_series("MyIA.AI.Notebooks/ML/DataScienceWithAgents")
    for p in ("scripts/coordination/series_saturation.py", ".github/workflows/x.yml",
              "docs/reference/y.md"):
        assert not ss._is_series(p), p
def test_parent_issue_prose_renvoi_mid_body_returns_none():
    """Controle positif du fix #13507 : la phrase REELLE du corps de #13504.

    #13504 se voyait attribuer parent=12373 sur ce seul renvoi de comparaison
    mi-corps : "dont l'EPIC #12373 porte la consolidation".
    """
    body_13504 = (
        "## La zone\n\nDecrire `ML/DataScienceWithAgents`.\n\nC'est la difference exacte avec "
        "`Part4-Metaheuristics`, qui recoit vite **aussi** mais dont l'EPIC #12373 porte la "
        "consolidation."
    )
    assert ss.parent_issue(body_13504) is None


def test_parent_issue_structural_formulations_anywhere():
    """Les formulations REELLES des filles de #12373 rattachent, quelle que soit la position."""
    assert ss.parent_issue("Enfant de l'Epic #12373.") == 12373
    assert ss.parent_issue("Paire 9/9 de l'EPIC #12373 (MGS vs mealpy).") == 12373
    assert ss.parent_issue("Paire 8/9 de l'EPIC #12373.") == 12373
    assert ss.parent_issue("Intro longue.\n\nPuis du recit.\n\nEnfin : Fille de l'EPIC #5081.") == 5081


def test_parent_issue_naked_epic_head_declares():
    """Le motif nu garde sa valeur de declaration en TETE de corps.

    Formes reelles mesurees sur les issues ouvertes : #13436, #12915, #12607.
    """
    assert ss.parent_issue("## Contexte\nSous-grain de l'EPIC #1454.") == 1454
    assert ss.parent_issue("## Contexte\nTranche T5 de l'EPIC #12904.") == 12904
    assert ss.parent_issue("Fils techniques de l'axe 5 de l'Epic #12373.") == 12373


def test_parent_issue_naked_epic_mid_body_returns_none():
    """Le MEME motif nu, mi-corps, ne rattache plus (frontiere des 3 lignes)."""
    body = (
        "Un long sujet.\n\nUne premiere etape.\n\nUne deuxieme etape.\n\n"
        "Pour finir : l'EPIC #1621 a corrige ce point ailleurs."
    )
    assert ss.parent_issue(body) is None


if __name__ == "__main__":
    import pytest
    sys.exit(pytest.main([__file__, "-v"]))


# --- Zone d'un EPIC : le vote de ses enfants (#12373 / #13268) -------------
#
# `saturation()` fige une issue sur la zone de la PREMIERE PR mergee qui la
# cite. Pour un EPIC -- un tracker cite par tout ce qui l'outille -- cela le
# fige sur un chemin de script, zone qui ne portera jamais de notebook. Ses
# filles sans PR citante propre heritent alors d'un frein NUL. Mesure du
# 2026-08-29 : #13268 prenait x1.00 la ou sa soeur #13394, meme EPIC et meme
# zone saturee, prenait x0.33.
#
# Un detecteur se valide par ses faux negatifs : les trois controles epinglent
# les deux sens -- le vote comble l'absente ET la muette, et n'ecrase JAMAIS
# une attribution deja informative ni n'invente une zone.

NB_A = "MyIA.AI.Notebooks/Search/Part4-Metaheuristics"
NB_B = "MyIA.AI.Notebooks/GenAI/Texte"
SCRIPT_ZONE = "scripts/coordination/series_saturation.py"


def test_parent_vote_replaces_a_zone_that_holds_no_notebook():
    """L'EPIC fige sur un chemin de script recoit la zone de ses enfants."""
    zones = {NB_A: {"new_notebooks": 6}, SCRIPT_ZONE: {"new_notebooks": 0}}
    i2f = {12373: SCRIPT_ZONE, 13394: NB_A, 12607: NB_A}
    pool = [{"number": 13394, "parent": 12373},
            {"number": 12607, "parent": 12373},
            {"number": 13268, "parent": 12373}]
    out = ss.enrich_parent_families(pool, i2f, zones)
    assert out[12373] == NB_A


def test_parent_vote_never_overwrites_an_informative_zone():
    """Une attribution qui porte deja des notebooks reste intacte."""
    zones = {NB_A: {"new_notebooks": 4}, NB_B: {"new_notebooks": 9}}
    i2f = {1: NB_A, 2: NB_B}
    out = ss.enrich_parent_families([{"number": 2, "parent": 1}], i2f, zones)
    assert out[1] == NB_A


def test_parent_vote_invents_nothing_without_an_informative_child():
    """Aucun enfant informatif : la carte est rendue telle quelle."""
    zones = {SCRIPT_ZONE: {"new_notebooks": 0}}
    i2f = {10: SCRIPT_ZONE}
    out = ss.enrich_parent_families([{"number": 99, "parent": 10}], i2f, zones)
    assert out[10] == SCRIPT_ZONE


def test_resolve_family_walks_past_a_zone_without_notebooks():
    """La cascade ne s'arrete pas sur une source qui n'informe pas le frein."""
    zones = {NB_B: {"new_notebooks": 4}, SCRIPT_ZONE: {"new_notebooks": 0}}
    item = {"number": 77, "parent": 10,
            "title": "GenAI/Texte : renumerotation", "body": ""}
    fam = ss.resolve_family(item, {10: SCRIPT_ZONE}, tuple(zones), zones)
    assert fam == NB_B


def test_resolve_family_keeps_legacy_answer_without_zones():
    """Sans `zones` on ne sait rien : comportement anterieur preserve."""
    item = {"number": 77, "parent": 10, "title": "x", "body": ""}
    assert ss.resolve_family(item, {10: SCRIPT_ZONE}, ()) == SCRIPT_ZONE

def test_informative_is_false_on_an_empty_candidate_list():
    """Le cas qui a casse les appelants a trois arguments.

    `_informative` raccourcit sur `zones is None` pour ne pas degrader
    l'existant. Sans garde prealable, ce raccourci repondait True sur une
    liste VIDE -- donc `resolve_family` croyait tenir une source informative
    la ou elle n'en avait aucune, et sautait le repli par le texte. Trois
    tests de `test_family_resolution.py` rendaient alors None.

    Une liste vide n'informe jamais, avec ou sans `zones`.
    """
    assert ss._informative([], None) is False
    assert ss._informative([], {}) is False
    assert ss._informative(["X"], None) is True


# --- age de derniere livraison reelle des umbrellas (#15491 Phase 1) ---------

import datetime as _dt  # noqa: E402


def _delivery_pr(number, merged_at, body=""):
    return {"number": number, "title": "pr %d" % number, "body": body,
            "mergedAt": merged_at, "files": []}


_NOW = _dt.datetime(2026, 9, 10, 12, 0, tzinfo=_dt.timezone.utc)


def test_delivery_unavailable_when_fetch_failed_empty():
    """Fetch/cache indisponible : toutes les umbrellas neutres, l'erreur rendue."""
    sig = ss.measure_delivery([], [1101, 1102], now=_NOW, days=14,
                              fetch_error="CalledProcessError: gh down")
    assert sig["corpus_error"] == "CalledProcessError: gh down"
    assert sig["corpus_size"] == 0
    for num in (1101, 1102):
        assert sig["items"][num]["state"] == ss.DELIVERY_UNAVAILABLE
        assert sig["items"][num]["factor_theoretical"] == 1.0


def test_delivery_empty_corpus_distinct_from_no_delivery():
    """0 PR mergee dans la fenetre : EMPTY_CORPUS, pas NONE_IN_WINDOW --
    un zero de corpus ne doit jamais se lire comme un zero de livraison."""
    sig = ss.measure_delivery([], [1101], now=_NOW, days=14, fetch_error=None)
    assert sig["items"][1101]["state"] == ss.DELIVERY_EMPTY_CORPUS
    assert sig["items"][1101]["factor_theoretical"] == 1.0
    assert sig["items"][1101]["body_route"] is None


def test_delivery_none_in_window_routes_body_update():
    """Mesure valide, aucune declaration : NONE_IN_WINDOW + route #13906.
    L'umbrella reste tirable : le signal annote, il ne met pas de veto."""
    corpus = [_delivery_pr(900, "2026-09-08T10:00:00Z", "See #1999")]
    sig = ss.measure_delivery(corpus, [1101], now=_NOW, days=14)
    item = sig["items"][1101]
    assert item["state"] == ss.DELIVERY_NONE_IN_WINDOW
    assert item["body_route"] == "coord_update_13906"
    # Plafond du facteur au max de calibration, pas 1.0 : le delaissement
    # de LIVRAISON est prouve, distinct du delaissement updatedAt.
    assert item["factor_theoretical"] == 1.5


def test_delivery_delivered_takes_newest_and_counts():
    """Plusieurs PRs declarent l'umbrella : la plus recente porte la date,
    le compte empeche de lire 'la livraison' comme l'unique."""
    corpus = [
        _delivery_pr(901, "2026-09-01T10:00:00Z", "Closes #1101"),
        _delivery_pr(902, "2026-09-09T18:00:00Z", "See #1101"),
    ]
    sig = ss.measure_delivery(corpus, [1101], now=_NOW, days=14)
    item = sig["items"][1101]
    assert item["state"] == ss.DELIVERY_DELIVERED
    assert item["last_delivery"] == "2026-09-09T18:00:00Z"
    assert item["deliveries"] == 2
    assert item["age_days"] == round((_NOW - _dt.datetime(
        2026, 9, 9, 18, tzinfo=_dt.timezone.utc)).total_seconds() / 86400.0, 2)
    assert item["body_route"] is None


def test_delivery_incidental_mention_is_not_a_delivery():
    """La regle de declaration existante (cited_issues) fait le tri : un
    bare `EPIC #N` en prose mi-corps raconte le contexte, ne declare pas."""
    corpus = [
        _delivery_pr(903, "2026-09-09T10:00:00Z",
                     "dont l'EPIC #1101 porte la consolidation"),
    ]
    sig = ss.measure_delivery(corpus, [1101], now=_NOW, days=14)
    assert sig["items"][1101]["state"] == ss.DELIVERY_NONE_IN_WINDOW


def test_delivery_window_effective_and_truncation():
    """Fenetre demandee vs reelle rendues separement, et la troncature par
    la limite de fetch signalelee -- sinon une fenetre courte se lirait
    comme une absence de livraison."""
    corpus = [_delivery_pr(904, "2026-09-08T10:00:00Z", "See #1999")]
    sig = ss.measure_delivery(corpus, [], now=_NOW, days=14)
    # Le plus vieux merge couvre 2 j : la fenetre EFFECTIVE est 2 j, pas 14.
    assert sig["window_days_requested"] == 14
    assert sig["window_days_effective"] == 2.08
    assert sig["truncated"] is False
    truncated = [_delivery_pr(n, "2026-09-09T10:00:00Z") for n in range(400)]
    sig2 = ss.measure_delivery(truncated, [1101], now=_NOW, days=14,
                               fetch_limit=400)
    assert sig2["truncated"] is True


def test_delivery_truncated_requires_an_explicit_fetch_limit():
    """Greffe #19212 sur #19213 : le corpus honnete post-#19209 (~9650 PRs
    sur 90 j) rendait `len(prs) >= fetch_limit` (defaut 400) toujours vrai --
    chaque tirage imprimait « TRONQUEE par la limite de fetch » sur un corpus
    COMPLET. La troncature ne se deduit plus que d'un plafond EXPLICITEMENT
    passe par un appelant qui fetch encore sous limite."""
    corpus = [_delivery_pr(n, "2026-09-09T10:00:00Z") for n in range(401)]
    sig = ss.measure_delivery(corpus, [1101], now=_NOW, days=14)
    assert sig["truncated"] is False, (
        "un corpus de 401 PRs sans plafond explicite n'est pas tronque "
        "post-#19209 (fetch decoupe : la saturation LEVE, elle ne tronque pas)"
    )
    sig2 = ss.measure_delivery(corpus, [1101], now=_NOW, days=14,
                               fetch_limit=400)
    assert sig2["truncated"] is True


def test_delivery_factor_graduation():
    """Livraison toute recente = 1.0 ; age croissant vers le plafond quand
    la derniere livraison vieillit jusqu'a l'horizon ; absence valide =
    plafond ; indisponible = neutre ; boost 0 = kill switch total."""
    assert ss.delivery_factor(ss.DELIVERY_DELIVERED, 0.0, 14, 0.5) == 1.0
    assert ss.delivery_factor(ss.DELIVERY_DELIVERED, 7.0, 14, 0.5) == 1.25
    assert ss.delivery_factor(ss.DELIVERY_DELIVERED, 14.0, 14, 0.5) == 1.5
    assert ss.delivery_factor(ss.DELIVERY_DELIVERED, 40.0, 14, 0.5) == 1.5
    assert ss.delivery_factor(
        ss.DELIVERY_NONE_IN_WINDOW, None, 14, 0.5) == 1.5
    assert ss.delivery_factor(
        ss.DELIVERY_UNAVAILABLE, None, 14, 0.5) == 1.0
    assert ss.delivery_factor(
        ss.DELIVERY_EMPTY_CORPUS, None, 14, 0.5) == 1.0
    for state in (ss.DELIVERY_DELIVERED, ss.DELIVERY_NONE_IN_WINDOW,
                  ss.DELIVERY_UNAVAILABLE, ss.DELIVERY_EMPTY_CORPUS):
        assert ss.delivery_factor(state, 12.0, 14, 0.0) == 1.0


# --- Geste 3 #18203 : helper last_delivery_per_issue -----------------------


def test_last_delivery_per_issue_picks_newest_merged_at():
    """L'organe retourne la date de la PR la plus recente qui cite l'issue."""
    prs = [
        {"mergedAt": "2026-09-15T12:00:00Z", "body": "closes #18500"},
        {"mergedAt": "2026-09-28T08:00:00Z", "body": "fixes #18500"},
        {"mergedAt": "2026-09-20T18:00:00Z", "body": "see #18500"},
    ]
    out = ss.last_delivery_per_issue(prs, [18500])
    assert out == {18500: "2026-09-28T08:00:00Z"}


def test_last_delivery_per_issue_ignores_prs_without_merged_at():
    """Une PR non mergée ne compte pas comme livraison, meme si elle cite."""
    prs = [
        {"mergedAt": None, "body": "closes #18500"},
        {"mergedAt": "2026-09-28T08:00:00Z", "body": "fixes #18500"},
    ]
    assert ss.last_delivery_per_issue(prs, [18500]) == {18500: "2026-09-28T08:00:00Z"}


def test_last_delivery_per_issue_returns_none_when_no_pr_cites():
    """Issue qui n'a aucune PR mergée qui la cite -> None."""
    prs = [
        {"mergedAt": "2026-09-28T08:00:00Z", "body": "fixes #19999"},
    ]
    assert ss.last_delivery_per_issue(prs, [18500]) == {18500: None}


def test_last_delivery_per_issue_empty_corpus():
    """Corpus vide -> toutes les issues None, sans crash."""
    assert ss.last_delivery_per_issue([], [18500, 18600]) == {18500: None, 18600: None}


def test_last_delivery_per_issue_does_not_count_self_citation():
    """Une PR ne se cite pas elle-meme."""
    prs = [
        {"mergedAt": "2026-09-28T08:00:00Z", "body": "closes #18500",
         "number": 18500},
    ]
    assert ss.last_delivery_per_issue(prs, [18500]) == {18500: None}


def test_last_delivery_per_issue_handles_multiple_issues_at_once():
    """Plusieurs issues, chaque issue recupere SA derniere livraison."""
    prs = [
        {"mergedAt": "2026-09-15T12:00:00Z", "body": "closes #18500"},
        {"mergedAt": "2026-09-28T08:00:00Z", "body": "fixes #18600"},
        {"mergedAt": "2026-09-25T08:00:00Z", "body": "closes #18600"},
    ]
    out = ss.last_delivery_per_issue(prs, [18500, 18600])
    assert out == {18500: "2026-09-15T12:00:00Z", 18600: "2026-09-28T08:00:00Z"}


# --- end geste 3 #18203 -----------------------------------------------------


# --- Fenetre --belt : le corpus doit atteindre le cutoff (#19209) ------------
#
# `BELT_WINDOW_DAYS` a ete porte a 90 par #18866, mais la couverture REELLE
# restait de ~5 jours : l'unique `gh pr list --limit 400 --search` passait par
# l'API de recherche, plafonnee, et la troncature emportait les livraisons les
# plus ANCIENNES -- exactement celles qu'une fenetre longue existe pour voir.
# Les deux controles ci-dessous epinglent la couverture (le cutoff est
# reellement demande) et le refus du corpus partiel (une tranche indecoupable
# rend une ERREUR, jamais un corpus tronque qui aurait l'air complet).

_NOW_19209 = dt.datetime(2026, 10, 5, 12, 0, tzinfo=dt.timezone.utc)


def test_belt_window_asks_for_the_full_cutoff(monkeypatch):
    """Acceptance 1 : la fenetre de 90 j demande le corpus jusqu'au cutoff.

    2026-10-05 moins 90 jours = 2026-07-07 -- la date que l'issue mesure.
    """
    calls: list[dict] = []

    def fake_fetch(**kw):
        calls.append(kw)
        return []

    monkeypatch.setattr(ss, "fetch_merged_window", fake_fetch)
    prs, err = ss.fetch_merged(90, now=_NOW_19209)
    assert err is None, err
    assert prs == []
    assert len(calls) == 1, calls
    assert calls[0]["since"] == "2026-07-07", (
        f"le cutoff demande doit atteindre 90 j, obtenu {calls[0]['since']!r}"
    )
    assert calls[0]["today"] == _NOW_19209.date()


def test_belt_window_asks_for_the_files_field(monkeypatch):
    """`files` est necessaire a `family_of` : le fetch doit le demander."""
    calls: list[dict] = []
    monkeypatch.setattr(ss, "fetch_merged_window",
                        lambda **kw: (calls.append(kw), [])[1])
    ss.fetch_merged(90, now=_NOW_19209)
    assert "files" in calls[0]["fields"], calls[0]["fields"]


def test_indivisible_slice_is_an_error_not_a_partial_corpus(monkeypatch):
    """Acceptance 3 : une tranche indecoupable rend une ERREUR.

    Le corpus doit etre VIDE avec un message -- jamais une liste partielle qui
    se lirait comme un corpus complet (c'est le defaut que #19209 corrige).
    """
    def boom(**kw):
        raise RuntimeError("tranche indecoupable : 1000 PRs sur un seul jour")

    monkeypatch.setattr(ss, "fetch_merged_window", boom)
    prs, err = ss.fetch_merged(90, now=_NOW_19209)
    assert prs == [], f"un corpus partiel ne doit jamais sortir : {prs!r}"
    assert err is not None and "RuntimeError" in err, err


def test_fetch_merged_no_longer_calls_gh_in_a_single_capped_request(monkeypatch):
    """Le defaut d'origine : un `gh pr list --limit 400` unique.

    Controle negatif -- si `fetch_merged` rappelle `subprocess.run` en direct,
    c'est que le fetch plafonne est revenu.
    """
    def forbidden(*a, **kw):
        raise AssertionError(f"appel gh direct dans fetch_merged : {a!r}")

    monkeypatch.setattr(ss.subprocess, "run", forbidden)
    monkeypatch.setattr(ss, "fetch_merged_window", lambda **kw: [])
    prs, err = ss.fetch_merged(90, now=_NOW_19209)
    assert err is None and prs == []


# --- Cache par tranche de dates (#19236) -----------------------------------
#
# Le defaut de cout : le corpus entier (90 j, ~30 tranches, champ `files`)
# vivait sous UNE entree de cache a TTL 1 h. A chaque expiration, les ~30
# tranches etaient re-telechargees -- 7 min 25 s a froid, toutes les heures
# et par lane (mesure ai-01 du 05/10). Les tranches closes sont immuables ;
# seule la tranche vive qui contient aujourd'hui doit repartir en reseau.

_NOW_19236 = dt.datetime(2026, 10, 5, 12, 0, tzinfo=dt.timezone.utc)
# Grille ancree sur SLICE_ANCHOR (#19236) : 2026-09-26 est aligne, donc
# [26-29), [29-02), [02-05) sont closes et [05-06) est la tranche vive.
_LIVE_SLICE_19236 = ("2026-10-05", "2026-10-06")
_CLOSED_SLICES_19236 = [("2026-09-26", "2026-09-29"),
                        ("2026-09-29", "2026-10-02"),
                        ("2026-10-02", "2026-10-05")]


class _SliceNetwork:
    """Faux reseau par tranche : compte les appels, paie par tranche.

    Le payload d'une tranche est DETERMINISTE en fonction de ses bornes (et
    non de l'ordre des appels) : c'est ce qui permet de comparer le corpus a
    chaud et a froid -- un corpus qui ne differe que par les numeros de PR
    fabriques par l'ordre d'appel ne prouverait rien.
    """

    def __init__(self):
        self.calls: list[tuple[str, str]] = []

    def __call__(self, since, until, fields=None):
        self.calls.append((since, until))
        num = int(since.replace("-", "")) % 100000
        return [{"number": num, "mergedAt": since + "T00:00:00Z",
                 "title": "", "body": "", "files": []}]


def _cached_19236(tmp_path, clock):
    from gh_payload_cache import PayloadCache
    return PayloadCache(tmp_path, clock=clock)


def test_only_the_live_slice_is_refetched_when_the_outer_cache_expires(tmp_path, monkeypatch):
    """Acceptance #19236 : a chaud, le tapis paie UNE requete (la vive).

    Le cache global expire au bout d'une heure ; les trois tranches closes
    restent servies depuis leur entree. C'est le mecanisme qui ramene le
    tapis de ~30 requetes a une seule.
    """
    net = _SliceNetwork()
    monkeypatch.setattr(ss, "fetch_slice_raw", net)
    now_clock = [1_800_000_000.0]
    cache = _cached_19236(tmp_path, lambda: now_clock[0])

    first, err1 = ss.fetch_merged(9, now=_NOW_19236, cache=cache,
                                  cache_mode="auto", cache_ttl_seconds=3600)
    assert err1 is None, err1
    assert sorted(net.calls) == sorted(_CLOSED_SLICES_19236 + [_LIVE_SLICE_19236]), net.calls

    now_clock[0] += 2 * 3600  # le cache global (1 h) a expire
    second, err2 = ss.fetch_merged(9, now=_NOW_19236, cache=cache,
                                   cache_mode="auto", cache_ttl_seconds=3600)
    assert err2 is None, err2
    closed_after = [c for c in net.calls if c in _CLOSED_SLICES_19236]
    assert closed_after == _CLOSED_SLICES_19236, (
        "une tranche close a ete re-telechargee : {}".format(net.calls))
    assert net.calls[-1] == _LIVE_SLICE_19236, (
        "la tranche vive doit, elle, repartir en reseau a l'expiration : "
        "{}".format(net.calls))
    assert len(net.calls) == 5, net.calls
    import json as _json
    assert (_json.dumps(second, sort_keys=True) == _json.dumps(first, sort_keys=True)), (
        "le corpus a chaud doit etre IDENTIQUE au corpus a froid")


def test_a_closed_slice_survives_within_its_long_ttl(tmp_path, monkeypatch):
    """Une tranche close n'est pas re-telechargee tant que sa TTL longue court.

    Controle du sens inverse : sans TTL longue, la deuxieme passe repaierait
    les trois tranches closes.
    """
    net = _SliceNetwork()
    monkeypatch.setattr(ss, "fetch_slice_raw", net)
    now_clock = [1_800_000_000.0]
    cache = _cached_19236(tmp_path, lambda: now_clock[0])
    ss.fetch_merged(9, now=_NOW_19236, cache=cache, cache_mode="auto",
                    cache_ttl_seconds=3600)
    now_clock[0] += 29 * 24 * 3600  # dans la TTL longue (30 j)
    ss.fetch_merged(9, now=_NOW_19236, cache=cache, cache_mode="auto",
                    cache_ttl_seconds=3600)
    assert [c for c in net.calls if c in _CLOSED_SLICES_19236] == _CLOSED_SLICES_19236, (
        "a 29 j, une tranche close ne doit toujours pas etre re-telechargee : "
        "{}".format(net.calls))


def test_the_slice_summary_is_reported_apart_from_cache_status(tmp_path, monkeypatch):
    """Observabilite : tranches servies vs telechargees, HORS `cache_status`.

    `cache_status` est le contrat `nom -> verdict de cache` : tous ses
    consommateurs lisent `entry["status"]` (cf `cache_notice_lines` et les
    tests de `pick_idle_grain_cache`). Un compteur de tranches s'y lirait
    comme un verdict de plus -- il passe donc par son propre canal.
    """
    net = _SliceNetwork()
    monkeypatch.setattr(ss, "fetch_slice_raw", net)
    now_clock = [1_800_000_000.0]
    cache = _cached_19236(tmp_path, lambda: now_clock[0])
    stats, status = {}, {}
    ss.fetch_merged(9, now=_NOW_19236, cache=cache, cache_mode="auto",
                    cache_ttl_seconds=3600, cache_status=status, slice_stats=stats)
    assert stats["slices"] == 4 and stats["fetches"] == 4, stats
    assert "series-slices" not in status, (
        "le resume de tranches ne doit pas polluer le contrat cache_status")

    now_clock[0] += 2 * 3600
    stats2, status2 = {}, {}
    ss.fetch_merged(9, now=_NOW_19236, cache=cache, cache_mode="auto",
                    cache_ttl_seconds=3600, cache_status=status2, slice_stats=stats2)
    assert stats2["hits"] == 3 and stats2["fetches"] == 1, stats2


def test_off_mode_downloads_are_counted_as_downloads_not_hits(tmp_path, monkeypatch):
    """Reserve Hermes #19246 : en mode `off`, chaque tranche part en reseau.

    `get_or_fetch` rend `bypass` APRES avoir appele `fetch()` (mode `off`,
    ou echec d'ecriture disque) : la tranche est telechargee, pas servie
    depuis le cache. La compter comme hit faisait afficher « 4 servie(s)
    depuis le cache, 0 telechargee(s) » a un run qui venait de payer 4
    appels reseau -- exactement le defaut reproduit par Hermes au head
    ec761a4989.
    """
    net = _SliceNetwork()
    monkeypatch.setattr(ss, "fetch_slice_raw", net)
    cache = _cached_19236(tmp_path, lambda: 1_800_000_000.0)
    stats = {}
    ss.fetch_merged(9, now=_NOW_19236, cache=cache, cache_mode="off",
                    cache_ttl_seconds=3600, slice_stats=stats)
    assert len(net.calls) == 4, net.calls
    assert stats["hits"] == 0 and stats["fetches"] == 4, stats


def test_a_slice_at_the_search_cap_still_raises(tmp_path, monkeypatch):
    """#19209 : une tranche indecoupable LEVE -- la saturation est inchangee.

    Le cache par tranche ne doit pas absorber ce comportement : un corpus
    tronque qui aurait l'air complet resterait le pire des etats. Le test
    passe par le VRAI walker (mode `off`, donc chaque tranche part en
    reseau) -- patcher `fetch_slice_raw` en direct court-circuiterait le
    decoupage qu'on veut eprouver.
    """
    monkeypatch.setattr(ss, "fetch_slice_raw",
                        lambda s, u, fields=None: [{"number": i} for i in range(1000)])
    cache = _cached_19236(tmp_path, lambda: 1_800_000_000.0)
    prs, err = ss.fetch_merged(3, now=_NOW_19236, cache=cache, cache_mode="off")
    assert prs == [], prs
    assert err is not None and "search cap" in err, err


def test_a_stale_slice_raises_instead_of_composing_a_mixed_corpus(tmp_path, monkeypatch):
    """Une tranche servie en `stale` ne se mele pas a des tranches fraiches.

    Sinon le corpus compose -- frais sur la tranche vive, vieux de 30 j sur
    une close -- serait recache comme neuf au niveau global : provenance
    illisible. L'erreur est NOMMEE, et le corpus precedent n'est pas
    ecrase.
    """
    net = _SliceNetwork()
    monkeypatch.setattr(ss, "fetch_slice_raw", net)
    now_clock = [1_800_000_000.0]
    cache = _cached_19236(tmp_path, lambda: now_clock[0])
    first, err = ss.fetch_merged(9, now=_NOW_19236, cache=cache,
                                 cache_mode="auto", cache_ttl_seconds=3600)
    assert err is None and len(first) == 4

    # La tranche close [29-02) devient injoignable, et sa TTL longue expire.
    def failing(since, until, fields=None):
        if (since, until) == ("2026-09-29", "2026-10-02"):
            raise RuntimeError("gh down")
        return net(since, until, fields)

    monkeypatch.setattr(ss, "fetch_slice_raw", failing)
    now_clock[0] += 31 * 24 * 3600
    prs, err = ss.fetch_merged(9, now=_NOW_19236, cache=cache,
                               cache_mode="auto", cache_ttl_seconds=3600)
    assert err is not None and "stale" in err and "09-29" in err, err

    # L'invariant qui compte : le melange n'a PAS ete recache comme neuf au
    # niveau global. Si le corpus compose (tranches fraiches + une close de
    # 30 j) avait ete ecrit avec un fetched_at neuf, l'appel suivant le
    # servirait sans erreur -- ici il re-tente et re-echoue, en nommant la
    # meme panne.
    prs2, err2 = ss.fetch_merged(9, now=_NOW_19236, cache=cache,
                                 cache_mode="auto", cache_ttl_seconds=3600)
    assert err2 is not None and "stale" in err2, (
        "un melange a ete servi comme neuf par le cache global : {}".format(err2))


# --- Transport REST : l'API de BASE quand `files` n'est pas demande (#24823)
#
# L'API de recherche est saturee pour le compte partage ; l'API de base
# (`gh api .../pulls`) plafonne a 5000 requetes/heure mais ne produit PAS
# `files`. Le choix du transport se fait donc sur les CHAMPS demandes :
# `files` present -> recherche (seule voie qui le produit) ; `files`
# absent -> base d'abord, recherche en secours. Les controles ci-dessous
# pinnent les trois etats du repli : REST seul, REST puis recherche, et
# l'echec des DEUX (fail-closed, jamais un corpus partiel qui dirait
# complet).

_NOW_REST = dt.datetime(2026, 12, 11, 9, 0, tzinfo=dt.timezone.utc)


def _rest_pr(number: int, merged_at: str = "2026-12-10T10:00:00Z") -> dict:
    return {"number": number, "title": "t", "body": "b", "mergedAt": merged_at,
            "state": "MERGED"}


def test_the_search_transport_is_kept_when_the_files_field_is_requested(monkeypatch):
    """`files` n'existe que sur l'API de recherche : la demande `files`
    interdit le transport REST."""
    appels = []

    monkeypatch.setattr(ss, "fetch_merged_rest",
                        lambda **kw: appels.append(("rest", kw)) or [])
    monkeypatch.setattr(ss, "fetch_merged_window",
                        lambda **kw: appels.append(("search", kw)) or [])

    ss.fetch_merged(90, now=_NOW_REST, fields=ss.MERGED_FIELDS)

    assert [a[0] for a in appels] == ["search"], appels


def test_the_rest_transport_serves_a_caller_that_does_not_ask_for_files(monkeypatch):
    """L'index du picker ne lit que `number,title,body,mergedAt` : il va
    sur l'API de base, et la recherche n'est PAS appellee."""
    appels = []

    monkeypatch.setattr(ss, "fetch_merged_rest",
                        lambda **kw: appels.append(("rest", kw)) or [_rest_pr(1)])
    monkeypatch.setattr(ss, "fetch_merged_window",
                        lambda **kw: appels.append(("search", kw)) or [])

    prs, err = ss.fetch_merged(90, now=_NOW_REST,
                                fields=ss.MERGED_FIELDS_NO_FILES)

    assert err is None, err
    assert [a[0] for a in appels] == ["rest"], appels
    assert [p["number"] for p in prs] == [1], prs


def test_the_transport_chosen_is_observable(monkeypatch):
    """Le transport employe doit etre DIT, pas devine."""
    transports = {}

    monkeypatch.setattr(ss, "fetch_merged_rest",
                        lambda **kw: [_rest_pr(1)])
    ss.fetch_merged(90, now=_NOW_REST, fields=ss.MERGED_FIELDS_NO_FILES,
                    transport_out=transports)
    assert transports["transport"] == "rest", transports

    monkeypatch.setattr(ss, "fetch_merged_window",
                        lambda **kw: [_rest_pr(2)])
    ss.fetch_merged(90, now=_NOW_REST, fields=ss.MERGED_FIELDS,
                    transport_out=transports)
    assert transports["transport"] == "search", transports


def test_a_rest_failure_falls_back_on_the_search_transport(monkeypatch):
    """L'echec de l'API de base bascule sur la recherche, qui sait
    produire le meme corpus."""
    appels = []

    def boom(**kw):
        appels.append("rest")
        raise RuntimeError("API de base muette")

    monkeypatch.setattr(ss, "fetch_merged_rest", boom)
    monkeypatch.setattr(ss, "fetch_merged_window",
                        lambda **kw: appels.append("search") or [_rest_pr(9)])

    prs, err = ss.fetch_merged(90, now=_NOW_REST,
                                fields=ss.MERGED_FIELDS_NO_FILES)

    assert err is None, err
    assert appels == ["rest", "search"], appels
    assert [p["number"] for p in prs] == [9], prs


def test_the_failure_of_both_transports_is_an_error_not_a_partial_corpus(monkeypatch):
    """Fail-closed preserve : les deux voies en echec rendent un corpus
    VIDE et une erreur -- jamais un corpus partiel qui dirait complet."""
    def boom(**kw):
        raise RuntimeError("voie muette")

    monkeypatch.setattr(ss, "fetch_merged_rest", boom)
    monkeypatch.setattr(ss, "fetch_merged_window", boom)

    prs, err = ss.fetch_merged(90, now=_NOW_REST,
                                fields=ss.MERGED_FIELDS_NO_FILES)

    assert prs == [], prs
    assert err is not None and "RuntimeError" in err, err


def test_the_rest_walk_is_amortised_by_the_slice_cache(tmp_path, monkeypatch):
    """Le cout de l'API de base : 133 pages pour une fenetre de 90 j
    (~2,2 s la page). Sans amortissement, chaque tirage paierait la
    fenetre entiere. Avec le cache par tranche, la marche ne couvre que
    les tranches froides.

    Controle : deux appels a un jour d'intervalle, en `auto` (le mode
    par defaut du picker). Le deuxieme ne doit PLUS couvrir la fenetre
    entiere -- les tranches closes sont servies par le cache, seules les
    tranches froides repartent en marche.

    Les bornes sont ANCREES (#19236) : la fenetre commence a la borne
    alignee ANTERIEURE au cutoff, donc le surplus de moins de
    `SLICE_DAYS` jours est elime par le filtre de fenetre. Sans cette
    ancre, la tranche la plus ancienne changerait de clef chaque jour
    et le cout resterait celui du premier jour (mesure du 2026-12-11 :
    189 s a froid, 192 s le lendemain).
    """
    from gh_payload_cache import PayloadCache

    marches = []
    # Une PR par jour de la plage marchee : le corpus se compte en jours,
    # et l'on voit ce que le cache a rejoue et ce que la marche a ajoute.
    def fake_rest(since, until, repo=None, **kw):
        marches.append(since)
        jour = dt.date.fromisoformat(since)
        fin = dt.date.fromisoformat(until)
        corps = []
        while jour < fin:
            corps.append(_rest_pr(jour.toordinal(), jour.isoformat() + "T10:00:00Z"))
            jour += dt.timedelta(days=1)
        return corps

    monkeypatch.setattr(ss, "fetch_merged_rest", fake_rest)
    horloge = {"t": _NOW_REST.timestamp()}
    cache = PayloadCache(tmp_path, max_entries=64,
                         clock=lambda: horloge["t"])

    premier, err = ss.fetch_merged(30, now=_NOW_REST,
                                    fields=ss.MERGED_FIELDS_NO_FILES,
                                    cache=cache, cache_mode="auto")
    assert err is None, err
    assert premier, "la premiere marche doit rapporter un corpus"
    assert len(marches) == 1, marches
    fenetre_entiere = marches[0]
    # La grille ancree : la borne de depart est alignee ANTERIEURE au
    # cutoff (2026-11-11), donc la marche part de la borne de grille.
    assert fenetre_entiere < "2026-11-11", marches
    assert (dt.date.fromisoformat("2026-11-11")
            - dt.date.fromisoformat(fenetre_entiere)).days < ss.SLICE_DAYS, marches
    # La fenetre [2026-11-11, 2026-12-11] couvre 31 JOURS de dates --
    # le filtre est au grain du jour, comme la voie recherche
    # (`merged:>=2026-11-11`). Le surplus de grille (2026-11-10) est
    # elimine.
    assert len(premier) == 31, len(premier)

    # Le lendemain, en `auto` : les tranches closes sont servies par le
    # cache, seules les tranches froides repartent en marche -- donc la
    # marche ne couvre plus la fenetre entiere. L'horloge du cache
    # avance d'un jour et d'une heure : l'entree de fenetre (TTL d'une
    # heure) est perimee, les tranches closes (TTL de 30 j) sont
    # fraiches.
    marches.clear()
    horloge["t"] = (_NOW_REST + dt.timedelta(days=1, hours=1)).timestamp()
    second, err = ss.fetch_merged(30, now=_NOW_REST + dt.timedelta(days=1),
                                   fields=ss.MERGED_FIELDS_NO_FILES,
                                   cache=cache, cache_mode="auto")
    assert err is None, err
    assert second, "le corpus du lendemain ne doit pas etre vide"
    assert len(marches) == 1, (
        "la marche du lendemain a couvert {} tranches : l'amortissement "
        "par tranche ne joue pas".format(marches))
    assert marches[0] > fenetre_entiere, (
        "la marche du lendemain a encore couvert la fenetre entiere : "
        "{} vs {}".format(marches[0], fenetre_entiere))
    # La marche du lendemain ne couvre que le BOUT de la fenetre : une
    # cellule de tranche au plus, pas les 30 jours.
    couvert = (dt.date.fromisoformat("2026-12-13")
               - dt.date.fromisoformat(marches[0])).days
    assert couvert <= ss.SLICE_DAYS + 2, (
        "la marche du lendemain a couvert {} jours : l'amortissement par "
        "tranche ne joue pas".format(couvert))
    # ... et le corpus conserve les tranches closes, servies par le cache :
    # la fenetre du lendemain couvre elle aussi 31 jours de dates.
    assert len(second) == 31, len(second)


def test_the_refresh_mode_remesures_the_whole_window(tmp_path, monkeypatch):
    """`refresh` REMESURE TOUT, comme la voie recherche : il ne sert ni
    les tranches froides du cache, ni leurs contenus.

    Un corps melange -- une tranche d'il y a 30 j servie du cache et une
    tranche d'hier marchee -- aurait une provenance illisible : le cache
    rapporte un etat du 2026-12-11 la ou la mesure dit "aujourd'hui".
    """
    from gh_payload_cache import PayloadCache

    marches = []

    def fake_rest(since, until, repo=None, **kw):
        marches.append(since)
        return [_rest_pr(1, since + "T00:00:00Z")]

    monkeypatch.setattr(ss, "fetch_merged_rest", fake_rest)
    horloge = {"t": _NOW_REST.timestamp()}
    cache = PayloadCache(tmp_path, max_entries=64, clock=lambda: horloge["t"])

    ss.fetch_merged(30, now=_NOW_REST, fields=ss.MERGED_FIELDS_NO_FILES,
                    cache=cache, cache_mode="auto")
    assert len(marches) == 1, marches

    marches.clear()
    horloge["t"] = (_NOW_REST + dt.timedelta(days=1, hours=1)).timestamp()
    ss.fetch_merged(30, now=_NOW_REST + dt.timedelta(days=1),
                    fields=ss.MERGED_FIELDS_NO_FILES,
                    cache=cache, cache_mode="refresh")
    assert len(marches) == 1, marches
    assert marches[0] <= "2026-11-11", (
        "la marche en `refresh` a ete amputee : {} -- elle doit couvrir "
        "la fenetre entiere".format(marches))


def test_the_rest_corpus_is_trimmed_to_the_announced_window(tmp_path, monkeypatch):
    """Les tranches sont ANCREES : la tranche la plus ancienne est un
    SURPLUS de moins de `SLICE_DAYS` jours devant le cutoff. Ce surplus
    doit etre ELIMINE -- sinon le corpus REST serait plus large que la
    fenetre annoncee, et l'index contiendrait des livraisons hors
    fenetre.

    Controle : la marche rapporte une PR mergee un jour AVANT le cutoff ;
    elle ne doit pas sortir du corpus.
    """
    from gh_payload_cache import PayloadCache

    def fake_rest(since, until, repo=None, **kw):
        return [_rest_pr(1, "2026-11-09T10:00:00Z")]

    monkeypatch.setattr(ss, "fetch_merged_rest", fake_rest)
    horloge = {"t": _NOW_REST.timestamp()}
    cache = PayloadCache(tmp_path, max_entries=64, clock=lambda: horloge["t"])

    prs, err = ss.fetch_merged(30, now=_NOW_REST,
                                fields=ss.MERGED_FIELDS_NO_FILES,
                                cache=cache, cache_mode="auto")
    assert err is None, err
    assert prs == [], (
        "une PR mergee avant le cutoff de la fenetre a survecu : "
        "{}".format(prs))
