#!/usr/bin/env python3
"""La couche de DECISION des candidats, testee sur des fixtures enregistrees.

#26364 (tranche T7) : `scripts/check_pr_perimeter.py` lisait la decision
-- ce qui est, dans la prose d'une PR ou d'une revue, une REVENDICATION
de perimetre, et ce qui la rend BLOQUANTE ou SIGNALE -- dans sa fonction
`select_candidates`, melangee aux lectures reseau et aux impressions. Cette
decision est desormais dans `scripts/ci/pr_perimeter_candidates.py` : des
fonctions pures, sans reseau ni disque ni horloge ni journal, dont voici
les witnesses.

Les fixtures sont ENREGISTREES, pas inventees : les corps sont ceux du
corpus mesure (le fondateur #11227, les formes #11712, #11985, #11678,
#11648-b1, #12547, #11616) et les listes de fichiers sont celles des PRs
concernees.

Ce que ces tests prouvent :
  * l'EXTRACTION des candidats est celle d'avant l'extraction (cites,
    code inline, tableaux, fences, rubriques exclues) ;
  * l'INCIDENTALITE d'un compte (#11712) et du marqueur d'exclusivite
    (#11616) sont inchangees ;
  * la SUPERSESSION (#11648-b1) et la REGLE #11985 sont inchangees ;
  * le CONTEXTE (paragraphe #13335, bloc #13791) est inchange ;
  * l'ORGANE et le module partagent la MEME definition (une seule
    definition, deux consommateurs) ;
  * le module ne parle a PERSONNE : ni reseau, ni disque, ni horloge, ni
    journal -- verifie sur son ARBRE SYNTAXTIQUE.

Run: python -m pytest scripts/tests/test_pr_perimeter_candidates.py
"""
from __future__ import annotations

import ast
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts"))
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))

import check_pr_perimeter as cpp  # noqa: E402
import pr_perimeter_candidates as ppc  # noqa: E402

MODULE = REPO_ROOT / "scripts" / "ci" / "pr_perimeter_candidates.py"


# --- fixtures ENREGISTREES --------------------------------------------------

# La PR #11227 -- le fondateur du garde : trois fichiers, dont un workflow.
FILES_11227 = [
    {"path": ".github/workflows/lean-knot.yml", "additions": 18, "deletions": 10},
    {"path": "MyIA.AI.Notebooks/SymbolicAI/Lean/knot_lean/Knots/Invariant.lean"},
    {"path": "MyIA.AI.Notebooks/SymbolicAI/Lean/knot_lean/Knots/Invariant_en.lean"},
]

DEUX_FICHIERS = [{"path": "a.py"}, {"path": "b.py"}]
TROIS_FICHIERS = [{"path": "a.py"}, {"path": "b.py"}, {"path": "c.py"}]

# Le body du fondateur #11227.
BODY_FONDATEUR = """## Perimetre

Perimetre : 3 fichiers uniquement : Invariant.lean, Invariant_en.lean,
lean-knot.yml.
"""

# #11678 : le fondateur de la fence orpheline -- l'ouvreur n'est jamais ferme.
BODY_FENCE_ORPHELINE = (
    "intro\n"
    "```\n"
    "$ echo hi\n"
    "\n"
    "Perimetre : 3 fichiers modifies uniquement.\n"
)

# #11712 : un compte INCIDENTAL (une portee de scan).
BODY_INCIDENTEL = """## Perimetre

Perimetre : 3 fichiers.

Le scan a porte sur 73 fichiers du depot.
"""

# #11985 regle 1 : le body declare le compte effectif AILLEURS.
BODY_DECLARE_PUIS_COMPTE = """## Perimetre

Perimetre : 3 fichiers.

Cette PR ajoute 7 fichiers de documentation.
"""

# #11616 forme B : le marqueur d'exclusivite est en parentheses.
BODY_EXCLUSIVITE_EN_PARENTHESES = (
    "La phase est marquee (SL-8/SL-9 only, scope minimal).\n"
)

# #12547 : un marqueur NIEGUE n'assert pas l'exclusivite.
BODY_MARQUEUR_NEGUE = (
    "Le gate attend tous les checks non-advisory, pas seulement les requis.\n"
)

# #13335 : le paragraphe qui precede la ligne (le scan a porte sur...).
BODY_PARAGRAPHE = """## Perimetre

Le scan a porte sur 73 fichiers du depot.
"""


def _body(text, author="auteur-pr", kind="PR body"):
    return {"kind": kind, "author": author, "body": text, "source": "body", "ts": ""}


def _revue(text, author="tiers", ts="2026-12-02T10:00:00Z", state="COMMENTED"):
    return {
        "kind": f"review ({state})",
        "author": author,
        "body": text,
        "source": "thread",
        "ts": ts,
    }


# --- l'extraction ------------------------------------------------------------


def test_le_body_du_fondateur_donne_un_seul_candidat():
    """#11227 : le corps du fondateur porte UNE revendication de perimetre."""
    candidats, orphelin = ppc.select_candidates([_body(BODY_FONDATEUR)], n_files=3)
    assert orphelin is None
    assert len(candidats) == 1, candidats
    assert candidats[0].text.startswith("Perimetre : 3 fichiers uniquement")
    assert candidats[0].source == "body"
    assert candidats[0].blocking is True


def test_un_compte_cite_entre_guillemets_n_est_pas_un_candidat():
    """Un compte rapporte (discours cite) n'est pas une revendication."""
    body = "Le rapport dit « Perimetre : 5 fichiers ».\n"
    candidats, _ = ppc.select_candidates([_body(body)], n_files=3)
    assert candidats == [], candidats


def test_un_compte_cite_en_code_inline_n_est_pas_un_candidat():
    """Un compte montre en code inline n'est pas une revendication (#12024)."""
    body = "Le rapport dit `Perimetre : 5 fichiers`.\n"
    candidats, _ = ppc.select_candidates([_body(body)], n_files=3)
    assert candidats == [], candidats


def test_une_ligne_de_tableau_n_est_pas_un_candidat():
    """Une cellule de tableau est une structure de rapport, pas une prose."""
    body = "| Support | Nombre |\n|---|---|\n| Fichiers | 5 |\n"
    candidats, _ = ppc.select_candidates([_body(body)], n_files=3)
    assert candidats == [], candidats


def test_une_fence_fermee_exclut_son_contenu():
    """#11670 : une fence fermee est une transcription, pas une revendication."""
    body = "## Perimetre\n\nPerimetre : 3 fichiers.\n\n```\n5 fichiers de transcription\n```\n"
    candidats, _ = ppc.select_candidates([_body(body)], n_files=3)
    assert [c.text for c in candidats] == ["Perimetre : 3 fichiers."], candidats


def test_une_fence_orpheline_est_localisee():
    """#11678 / #11723 : l'ouvreur orphelin est LOCALISE (ligne 0-based)."""
    candidats, orphelin = ppc.select_candidates([_body(BODY_FENCE_ORPHELINE)], n_files=3)
    assert orphelin == 1, orphelin
    # la fence exclut tout ce qui suit : le perimetre declare apres la fence
    # n est pas lu.
    assert [c.text for c in candidats] == [], candidats


def test_le_masque_des_rubriques_exclues_n_alimente_pas_les_candidats():
    """Une rubrique explicitement exclue du perimetre n'alimente pas le compte."""
    body = (
        "## Perimetre\n\nPerimetre : 3 fichiers.\n\n"
        "## Hors perimetre\n\nCette PR ajoute 5 fichiers de documentation.\n"
    )
    candidats, _ = ppc.select_candidates([_body(body)], n_files=3)
    assert [c.text for c in candidats] == ["Perimetre : 3 fichiers."], candidats


def test_le_paragraphe_qui_precede_est_porte():
    """#13335 : chaque candidat porte le paragraphe qui le precede -- vide
    quand le candidat ouvre son paragraphe."""
    candidats, _ = ppc.select_candidates([_body(BODY_PARAGRAPHE)], n_files=3)
    assert len(candidats) == 1, candidats
    assert candidats[0].context == "", candidats[0].context
    assert candidats[0].block == "Le scan a porte sur 73 fichiers du depot.", candidats[0].block


def test_le_contexte_porte_le_paragraphe_et_le_bloc():
    """#13335 / #13791 : le prefixe (ce qui precede) et le bloc (ce qui
    contient) sont portes par le candidat -- la classification ne depend pas
    de l enveloppement de la ligne."""
    body = (
        "## Perimetre\n\n"
        "Le scan a porte sur 73 fichiers du depot\n"
        "et le perimetre effectif est de 3 fichiers.\n"
    )
    candidats, _ = ppc.select_candidates([_body(body)], n_files=3)
    par_texte = {c.text: c for c in candidats}
    candidat = par_texte["et le perimetre effectif est de 3 fichiers."]
    assert candidat.context == "Le scan a porte sur 73 fichiers du depot", candidat.context
    assert candidat.block == (
        "Le scan a porte sur 73 fichiers du depot\n"
        "et le perimetre effectif est de 3 fichiers."
    ), candidat.block


# --- l'incidentalite ---------------------------------------------------------


def test_un_inventaire_est_incidental():
    """#11712 : un inventaire ne bloque pas -- il est SIGNE."""
    candidats, _ = ppc.select_candidates([_body(BODY_INCIDENTEL)], n_files=3)
    par_texte = {c.text: c for c in candidats}
    assert "Le scan a porte sur 73 fichiers du depot." in par_texte
    assert par_texte["Le scan a porte sur 73 fichiers du depot."].blocking is False
    assert par_texte["Perimetre : 3 fichiers."].blocking is True


def test_un_seuil_cite_est_incidental():
    """Un seuil cite (« < 15 fichiers ») n'est pas une revendication."""
    body = "Le seuil du garde reste a < 15 fichiers.\n"
    assert ppc._is_incidental_assertion(body) is True


def test_une_attestation_de_zero_est_incidentale():
    """Une PR n'a jamais zero fichier : l'attestation de zero est incidente."""
    body = "0 fichier machine-path dans ce lot.\n"
    assert ppc._is_incidental_assertion(body) is True


def test_un_compte_avec_portee_forte_n_est_pas_incidental():
    """FN safety (#11712) : une portee forte garde la ligne bloquante."""
    assert ppc._is_incidental_assertion("Perimetre : 3 fichiers.") is False


def test_un_marqueur_en_parentheses_est_incidental():
    """#11616 forme B : un marqueur entre parentheses n'est pas autorial."""
    assert ppc._is_incidental_assertion(BODY_EXCLUSIVITE_EN_PARENTHESES) is True


def test_un_marqueur_negue_n_est_pas_un_candidat():
    """#12547 : « pas seulement » n'assert pas l'exclusivite."""
    candidats, _ = ppc.select_candidates([_body(BODY_MARQUEUR_NEGUE)], n_files=3)
    assert candidats == [], candidats


# --- la supersession et le canal --------------------------------------------


def test_seule_la_derniere_revision_d_un_auteur_compte():
    """#11648-b1 : un auteur qui se corrige eteint son propre rouge."""
    items = [
        _body("## Perimetre\n\nPerimetre : 3 fichiers.\n"),
        _revue("Perimetre : 5 fichiers.", author="ai-01", ts="2026-12-01T14:29:00Z"),
        _revue("Perimetre : 3 fichiers.", author="ai-01", ts="2026-12-01T14:48:00Z"),
    ]
    candidats, _ = ppc.select_candidates(items, n_files=3)
    texts = [c.text for c in candidats]
    assert texts.count("Perimetre : 5 fichiers.") == 0, texts
    assert texts.count("Perimetre : 3 fichiers.") == 2, texts  # le body + la derniere revue


def test_une_revision_sans_revendication_ne_supersede_pas():
    """Une revision qui ne dit rien du perimetre est un silence, pas une retraction."""
    items = [
        _body("## Perimetre\n\nPerimetre : 3 fichiers.\n"),
        _revue("Perimetre : 5 fichiers.", author="ai-01", ts="2026-12-01T14:29:00Z"),
        _revue("Looks good to me.", author="ai-01", ts="2026-12-01T15:00:00Z"),
    ]
    candidats, _ = ppc.select_candidates(items, n_files=3)
    texts = [c.text for c in candidats]
    assert "Perimetre : 5 fichiers." in texts, texts


def test_un_candidat_du_fil_de_revue_ne_bloque_pas():
    """#11648-b2 : une revendication d'un tiers ne bloque pas la PR."""
    items = [
        _body("## Perimetre\n\nPerimetre : 3 fichiers.\n"),
        _revue("Perimetre : 5 fichiers."),
    ]
    candidats, _ = ppc.select_candidates(items, n_files=3)
    revue = [c for c in candidats if c.source == "thread"]
    assert len(revue) == 1, revue
    assert revue[0].blocking is False


def test_le_body_qui_declare_le_compte_effectif_declasse_ses_autres_comptes():
    """#11985 regle 1 : le body qui declare AILLEURS le bon compte voit ses
    autres comptes discordants reclasses en signal."""
    candidats, _ = ppc.select_candidates([_body(BODY_DECLARE_PUIS_COMPTE)], n_files=3)
    par_texte = {c.text: c for c in candidats}
    assert par_texte["Perimetre : 3 fichiers."].body_declares_effective_count is True
    autre = par_texte["Cette PR ajoute 7 fichiers de documentation."]
    assert autre.body_declares_effective_count is True


def test_la_forme_en_mots_declenche_la_meme_regle():
    """#11985 / #12024 : « trois fichiers » arme la meme regle que « 3 fichiers »."""
    body = "## Perimetre\n\nPerimetre : trois fichiers.\n\nCette PR ajoute 7 fichiers de documentation.\n"
    candidats, _ = ppc.select_candidates([_body(body)], n_files=3)
    par_texte = {c.text: c for c in candidats}
    assert par_texte["Perimetre : trois fichiers."].body_declares_effective_count is True
    assert par_texte["Cette PR ajoute 7 fichiers de documentation."].body_declares_effective_count is True


def test_sans_n_files_le_body_ne_declare_aucun_compte_effectif():
    """La regle #11985 n'arme que si le compte effectif est connu."""
    candidats, _ = ppc.select_candidates([_body(BODY_DECLARE_PUIS_COMPTE)], n_files=None)
    assert all(c.body_declares_effective_count is False for c in candidats), candidats


# --- le contrat avec l'organe -----------------------------------------------


PARTAGES = (
    "Candidate",
    "select_candidates",
    "extract_perimeter_assertions",
    "extract_perimeter_assertions_with_block",
    "extract_perimeter_assertions_with_context",
    "_count_is_incidental",
    "_extract_line_candidates",
    "_is_incidental_assertion",
    "_paragraph_block",
    "_paragraph_prefix",
)


def test_l_organe_et_le_module_partagent_les_memes_definitions():
    """Une seule definition, deux consommateurs : jamais deux copies."""
    for nom in PARTAGES:
        assert getattr(cpp, nom) is getattr(ppc, nom), nom


def test_le_module_ne_redit_aucun_symbole_de_l_organe():
    """Le module ne redonne pas un symbole qui reste dans l'organe."""
    redits = []
    for nom, valeur in vars(ppc).items():
        if nom.startswith("__"):
            continue
        if getattr(valeur, "__module__", "") != ppc.__name__:
            continue
        if nom in vars(cpp) and getattr(cpp, nom) is not valeur:
            redits.append(nom)
    assert not redits, redits


def test_l_organe_et_le_module_rendent_la_meme_liste():
    """L'organe et le module rendent la MEME liste de candidats."""
    items = [_body(BODY_FONDATEUR), _revue("Perimetre : 5 fichiers.")]
    de_organe, orphelin_organe = cpp.select_candidates(items, n_files=3)
    de_module, orphelin_module = ppc.select_candidates(items, n_files=3)
    assert orphelin_organe == orphelin_module
    assert [(c.text, c.source, c.blocking) for c in de_organe] == [
        (c.text, c.source, c.blocking) for c in de_module
    ]


def test_le_module_expose_le_candidat_avec_ses_quatre_faits():
    """Le candidat porte ce que la couche de decision attend de lui."""
    candidat = ppc.Candidate(
        text="Perimetre : 3 fichiers.",
        kind="PR body",
        author="auteur-pr",
        source="body",
    )
    assert candidat.blocking is True
    assert candidat.body_declares_effective_count is False
    assert candidat.context == ""
    assert candidat.block == ""
    assert candidat.body_text == ""


# --- la purete du module -----------------------------------------------------


def test_le_module_ne_parle_a_personne():
    """Ni reseau, ni disque, ni horloge, ni journal -- sur l'ARBRE SYNTAXTIQUE."""
    modules_interdits = {
        "time", "subprocess", "urllib", "requests", "socket", "datetime",
        "os", "sys", "shutil", "pathlib", "logging", "io", "tempfile",
    }
    appels_interdits = {
        "print", "sleep", "exit", "open", "read_text", "write_text",
        "read_bytes", "write_bytes", "system", "run", "Popen", "getLogger",
    }
    arbre = ast.parse(MODULE.read_text(encoding="utf-8"))
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert alias.name.split(".")[0] not in modules_interdits, (
                    f"{MODULE.name} n'importe pas {alias.name}"
                )
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            assert racine not in modules_interdits, (
                f"{MODULE.name} n'importe pas {noeud.module}"
            )
        elif isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom not in appels_interdits, (
                f"{MODULE.name} n'appelle pas {nom}()"
            )


def test_le_module_ne_depend_pas_de_l_organe():
    """La fleche est a sens unique : le module ne se relit pas lui-meme."""
    arbre = ast.parse(MODULE.read_text(encoding="utf-8"))
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "check_pr_perimeter" not in alias.name, (
                    f"{MODULE.name} ne doit pas importer l'organe"
                )
        elif isinstance(noeud, ast.ImportFrom):
            assert "check_pr_perimeter" not in (noeud.module or ""), (
                f"{MODULE.name} ne doit pas importer l'organe"
            )


def test_le_module_ne_compose_qu_avec_les_modules_purs_jumeaux():
    """Le module s'appuie sur le lexique et le masque -- il ne les recopie pas."""
    import pr_perimeter_assertion as ppa
    import pr_perimeter_mask as ppm

    assert ppc.COUNT_CLAIM is ppa.COUNT_CLAIM
    assert ppc.WORD_FORM_TRIGGERS is ppa.WORD_FORM_TRIGGERS
    assert ppc.COMPARISON_PREFIX is ppa.COMPARISON_PREFIX
    assert ppc._mask_excluded_sections is ppm._mask_excluded_sections
    assert ppc._fence_line_indices is ppm._fence_line_indices


if __name__ == "__main__":  # pragma: no cover
    import pytest

    sys.exit(pytest.main([__file__]))
