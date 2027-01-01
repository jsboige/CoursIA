#!/usr/bin/env python3
"""La couche de DECISION de la confrontation d'assertion, testee sur des fixtures enregistrees.

#26364 (tranche T7) : `scripts/check_pr_perimeter.py` (3035 lignes) lisait la
confrontation d'une revendication de perimetre avec la liste effective des
fichiers comme une seule fonction de 179 lignes -- les masques, les predicats
et la decision etaient entrelaces. La deuxieme moitie est desormais dans
`scripts/ci/pr_perimeter_assertion.py` : des fonctions pures, sans reseau ni
disque ni horloge ni journal, dont voici les witnesses.

Tranche suivante : ce module de decision separe a son tour le LEXIQUE (le
vocabulaire ferme du compte et les predicats qui lisent la prose seule) de la
DECISION (ce qui regarde la liste effective des fichiers et compose le
verdict). Le lexique vit dans `scripts/ci/pr_perimeter_assertion_lexique.py`,
lui aussi pur -- les deux modules sont controles ici, sur leur ARBRE
SYNTAXTIQUE.

Les fixtures sont ENREGISTREES, pas inventees : les corps sont ceux du corpus
mesure (le fondateur #11227, les formes #11985, #12103, #13610, #13791,
#13946, #16085, #16162, #25091) et les listes de fichiers sont celles des PRs
concernees.

Ce que ces tests prouvent :
  * le COMPTE revendique est selectionne par les memes filtres qu'avant, et
    la confrontation rend le meme message, au meme octet ;
  * les FRONTIERES de verdict (compte juste, compte faux, forme en mots,
    enumeration additive, repli « touche N », exclusivite nommee ou non,
    formulation non verifiable) sont celles d'avant l'extraction ;
  * l'ORGANE rend exactement ce que rend le module ;
  * les deux modules ne parlent a PERSONNE : ni reseau, ni disque, ni
    horloge, ni journal -- verifie sur leur ARBRE SYNTAXTIQUE.

Run: python -m pytest scripts/tests/test_pr_perimeter_assertion.py
"""
from __future__ import annotations

import ast
import re
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts"))
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))

import check_pr_perimeter as cpp  # noqa: E402
import pr_perimeter_assertion as ppa  # noqa: E402
import pr_perimeter_assertion_lexique as ppl  # noqa: E402


# --- fixtures ENREGISTREES --------------------------------------------------

# La PR #11227 -- trois fichiers, dont un workflow (le fondateur du garde).
FILES_11227 = [
    {"path": ".github/workflows/lean-knot.yml", "additions": 18, "deletions": 10},
    {
        "path": "MyIA.AI.Notebooks/SymbolicAI/Lean/knot_lean/Knots/Invariant.lean",
        "additions": 43,
        "deletions": 67,
    },
    {
        "path": "MyIA.AI.Notebooks/SymbolicAI/Lean/knot_lean/Knots/Invariant_en.lean",
        "additions": 42,
        "deletions": 66,
    },
]

# La PR #11695 -- une seule ligne de code.
FILES_11695 = [
    {"path": "MyIA.AI.Notebooks/GenAI/Audio/XTTS/foo.ipynb", "additions": 5, "deletions": 2}
]

# #13610 -- trois fichiers de la PR #13539, dont le referent NOMMÉ du corps
# (`pick_idle_grain.py`) n'en fait PAS partie.
FILES_13610 = [
    {"path": ".github/workflows/epic-charter-advisory.yml"},
    {"path": "scripts/check_epic_charter.py"},
    {"path": "scripts/tests/test_epic_charter.py"},
]

# #25091 -- la paire FR/EN et un fichier tiers.
FILES_FR_EN = [
    {"path": "MyIA.AI.Notebooks/SymbolicAI/Lean/knot_lean/Knots/Invariant.lean"},
    {"path": "MyIA.AI.Notebooks/SymbolicAI/Lean/knot_lean/Knots/Invariant_en.lean"},
    {"path": "scripts/check_epic_charter.py"},
]

DEUX_FICHIERS = [{"path": "a.py"}, {"path": "b.py"}]
TROIS_FICHIERS = [{"path": "a.py"}, {"path": "b.py"}, {"path": "c.py"}]

# Le body du garde : une PR qui modifie le garde lui-meme (bootstrap #12201).
FILES_GARDE = [
    {"path": "scripts/check_pr_perimeter.py"},
    {"path": ".github/workflows/lean-knot.yml"},
]

FENCE_ONLY_BODY = "```\n0 fichiers en commun\n```\n"


def _verdict(files, assertion, block="", body_hint=""):
    """Le verdict de la couche de decision (la liste des problemes)."""
    return ppa.evaluate_assertion(files, assertion, block, body_hint)


# --- la confrontation du compte ---------------------------------------------


def test_le_compte_qui_egale_la_liste_effective_ne_rend_rien():
    """« Perimetre : 3 fichiers » sur une PR de 3 fichiers : rien a dire."""
    assert _verdict(FILES_11227, "Perimetre : 3 fichiers") == []


def test_le_compte_qui_different_rend_le_message_exact():
    """Le message de confrontation, mot pour mot (le contrat de sortie)."""
    assert _verdict(DEUX_FICHIERS, "Cette PR touche 1 fichier") == [
        "l'assertion pretend 1 fichier(s), la liste effective en compte 2 : a.py, b.py"
    ]


def test_le_forme_en_mots_compte_comme_un_compte():
    """#12092 : « trois fichiers » est un compte, comme « 3 fichiers »."""
    assert _verdict(TROIS_FICHIERS, "trois fichiers modifies") == []


def test_le_forme_en_mots_qui_different_rend_le_message_exact():
    """La meme forme en mots, confrontée a la liste effective."""
    assert _verdict(TROIS_FICHIERS, "deux fichiers modifies") == [
        "l'assertion pretend 2 fichier(s), la liste effective en compte 3 : a.py, b.py, c.py"
    ]


def test_la_forme_restrictive_un_seul_fichier_reste_un_cardinal():
    """#14438 : « un seul fichier » denombre reellement un perimetre."""
    assert _verdict(DEUX_FICHIERS, "un seul fichier modifie : a.py") == [
        "l'assertion pretend 1 fichier(s), la liste effective en compte 2 : a.py, b.py"
    ]


def test_un_zero_nest_jamais_le_perimetre():
    """#11730 : sur une ligne mixte, c'est le compte NON NUL qui est lu."""
    assert _verdict(DEUX_FICHIERS, "- 0 fichier catalogue, 2 fichiers touches.") == []
    assert _verdict([{"path": "a.py"}], "- 0 fichier catalogue, 2 fichiers touches.") == [
        "l'assertion pretend 2 fichier(s), la liste effective en compte 1 : a.py"
    ]


# --- la somme additive et le repli « touche N » ------------------------------


def test_l_enumeration_additive_somme_les_comptes():
    """#12103 : « 1 fichier modifie, 1 fichier ajoute » declare 1 + 1 = 2."""
    assert _verdict(DEUX_FICHIERS, "1 fichier modifie, 1 fichier ajoute") == []
    assert _verdict(DEUX_FICHIERS, "1 fichier modifie, 1 fichier ajoute, 1 fichier de test") != []


def test_l_enumeration_additive_franchit_le_retour_a_la_ligne():
    """#13791 : l'enumeration se liste vers le bas -- c'est le BLOC qui compte."""
    corps = "- 1 fichier modifie (...)\n- 1 fichier de test modifie (...)"
    assertion = "cette PR touche 1 fichier\n\n" + corps
    assert _verdict(DEUX_FICHIERS, assertion, corps) == []
    # Controle : sans le bloc, la somme de la ligne seule ne vaut pas 2.
    assert _verdict(DEUX_FICHIERS, assertion) != []


def test_le_repli_touche_n_retrouve_la_revendication():
    """#13946 : « ... par cette PR qui en touche 2 (a.py + b.py) »."""
    corps = "le perimetre livre par cette PR qui en touche 2 (a.py + b.py)"
    assert _verdict(DEUX_FICHIERS, corps, corps) == []


def test_sans_le_bloc_le_repli_touche_n_ne_dit_rien():
    """Controle : le repli « touche N » cherche le BLOC puis le body, pas la ligne."""
    corps = "le perimetre livre par cette PR qui en touche 2 (a.py + b.py)"
    problems = _verdict(DEUX_FICHIERS, corps)
    assert problems == [
        "assertion sans compte de fichiers ni marqueur d'exclusivite reconnaissable -- "
        "formulation non verifiable (ecrire par ex. 'N fichiers : a, b, c')"
    ]


# --- les formes qui ne sont pas une revendication ----------------------------


def test_le_compte_en_citation_nest_pas_une_revendication():
    """#12201 : un compte dans une citation est du discours rapporte."""
    problems = _verdict(TROIS_FICHIERS, "la revue precedente citait « 2 fichiers »")
    assert problems == [
        "assertion sans compte de fichiers ni marqueur d'exclusivite reconnaissable -- "
        "formulation non verifiable (ecrire par ex. 'N fichiers : a, b, c')"
    ]


def test_le_compte_en_plage_de_noms_nest_pas_une_revendication():
    """#12273 : « 12 fichiers `70.png`-`81.png` » est un intervalle rendu."""
    problems = _verdict(TROIS_FICHIERS, "12 fichiers `70.png`-`81.png`")
    assert any("non verifiable" in p for p in problems)


def test_le_compte_annote_hors_scope_nest_pas_une_revendication():
    """#13946 : « Tranche 3 (hors scope PR) : ... (28 fichiers constates) »."""
    problems = _verdict(
        TROIS_FICHIERS, "Tranche 3 (hors scope PR) : suite (28 fichiers constates)"
    )
    assert any("non verifiable" in p for p in problems)


def test_le_compte_negationne_est_eteint_sans_message_de_formulation():
    """#16147 : « Ne convertit pas le notebook en deux fichiers » -- le compte
    est eteint, et la ligne ne porte AUCUNE revendication : pas de message
    « formulation non verifiable »."""
    assert _verdict(TROIS_FICHIERS, "Ne convertit pas le notebook en deux fichiers") == []


def test_le_compte_d_une_autre_pr_est_eteint():
    """#16157 : « le diff de #16125 (2 fichiers, tests hermetiques) »."""
    assert _verdict(TROIS_FICHIERS, "le diff de #16125 (2 fichiers, tests hermetiques)") == []


def test_le_compte_de_variante_de_langue_est_eteint():
    """#25091 : « ces deux fichiers » jumeaux FR/EN ne sont pas le perimetre."""
    corps = "les deux fichiers jumeaux francais et anglais"
    assert _verdict(FILES_FR_EN, corps) == []


def test_sans_la_paire_fr_en_dans_la_pr_le_compte_rouge():
    """Controle FN : sans la paire FR/EN dans la PR, le compte reste un compte."""
    corps = "les deux fichiers jumeaux francais et anglais"
    assert _verdict(TROIS_FICHIERS, corps) != []


def test_la_forme_restrictive_qui_nomme_un_fichier_hors_pr_ne_rougit_pas():
    """#13610 (founder #13539 l.43) : « un seul fichier » designe un fichier
    que la PR ne touche pas -- pas une revendication de perimetre."""
    corps = (
        "generaliser demanderait d'editer pick_idle_grain.py, un seul "
        "fichier deja porteur de deux PRs ouvertes de la meme lane"
    )
    assert _verdict(FILES_13610, corps) == []


def test_le_cardinal_anaphorique_avec_antecedent_nomme_ne_rougit_pas():
    """#16085 : « dans ces deux fichiers » -- la deixse porte la reference des
    modules nommes au paragraphe precedent."""
    corps = (
        "`Invariant.lean` et `Invariant_en.lean` sont les deux modules\n\n"
        "Les occurrences des mots sorry dans ces deux fichiers sont de la prose"
    )
    assert _verdict(FILES_FR_EN, corps) == []


def test_le_cardinal_anaphorique_sans_antecedent_nomme_rouge():
    """Controle FN : un antecedent ANONYME garde le rouge (defaut fail-loud)."""
    corps = "Les occurrences des mots sorry dans ces deux fichiers sont de la prose"
    assert _verdict(FILES_FR_EN, corps) != []


def test_le_resultat_de_mesure_ne_rougit_pas():
    """#13791 : « **0 occurrence** sur les **deux fichiers** corriges »."""
    corps = (
        "les anciennes formes `Z3-Python 07` et la cle baseline "
        "`Z3_PYTHON_CLAVIER`: **0 occurrence** sur les **deux fichiers** corriges"
    )
    fichiers = [{"path": f"file-{i}.py"} for i in range(6)]
    assert _verdict(fichiers, corps) == []


def test_le_verbe_de_discrimination_ne_rougit_pas():
    """#13791 : « distinguer deux fichiers corrompus d'un fichier offensif » --
    les objets d'une comparaison, pas le perimetre."""
    corps = (
        "le script echoue sur un faux positif (l instrument ne peut pas "
        "distinguer deux fichiers corrompus d un fichier offensif)"
    )
    assert _verdict(TROIS_FICHIERS, corps) == []


# --- la frontiere d'exclusivite ---------------------------------------------


def test_l_exclusivite_nommee_passe():
    """#11268-2 : le workflow touche est nomme, l'exclusivite tient."""
    assertion = (
        "Perimetre : 3 fichiers uniquement : Invariant.lean, "
        "Invariant_en.lean, lean-knot.yml"
    )
    assert _verdict(FILES_11227, assertion) == []


def test_l_exclusivite_non_nommee_rend_le_message_exact():
    """Le workflow touche non nomme : le message, mot pour mot."""
    problems = _verdict(FILES_11227, "Perimetre : 3 fichiers uniquement, aucune autre modification.")
    assert problems == [
        "assertion d'exclusivite sans nommer le workflow touche "
        ".github/workflows/lean-knot.yml (critere #11268-2 : tout "
        ".github/workflows/** doit etre enumere nommement)"
    ]


def test_l_exclusivite_neyee_est_une_universalite():
    """#12547 : « pas seulement les 2 fichiers » elargit l'ensemble -- le
    marqueur d'exclusivite n'est pas lu, et seul le COMPTE reste confronte."""
    problems = _verdict(TROIS_FICHIERS, "pas seulement les 2 fichiers requis")
    assert problems == [
        "l'assertion pretend 2 fichier(s), la liste effective en compte 3 : a.py, b.py, c.py"
    ]


def test_le_body_du_garde_lui_meme_echappe_a_la_confrontation():
    """#12201 bootstrap : le body d'une PR qui modifie le garde est un corpus
    diagnostique -- la confrontation d'egalite y est ECARTEE."""
    corps = "28 fichiers constates sur les PRs fondatrices"
    assert _verdict(FILES_GARDE, corps) == []


def test_le_garde_lui_meme_garde_la_frontiere_d_exclusivite():
    """Controle : le bootstrap n'eteint que l'egalite, pas l'exclusivite."""
    problems = _verdict(FILES_GARDE, "2 fichiers uniquement")
    assert problems == [
        "assertion d'exclusivite sans nommer le workflow touche "
        ".github/workflows/lean-knot.yml (critere #11268-2 : tout "
        ".github/workflows/** doit etre enumere nommement)"
    ]


def test_un_body_de_fences_seules_est_non_verifiable():
    """#11695 : une fence est une transcription, jamais une revendication."""
    problems = _verdict(FILES_11695, FENCE_ONLY_BODY)
    assert problems == [
        "assertion sans compte de fichiers ni marqueur d'exclusivite reconnaissable -- "
        "formulation non verifiable (ecrire par ex. 'N fichiers : a, b, c')"
    ]


# --- l'attestation de parite non comptee -------------------------------------

# #35409 (po-2028:CoursIA-2) -- le carnet jumeau C# et son ATTESTATION DE
# PARITE. Le corps comptait le carnet, pas l'attestation ; l'ecart etait
# refuse sans dire de quoi il s'agissait. Trois PR de la meme lane et de la
# meme forme (#35413, #35397, #35511).
FILES_35409 = [
    {
        "path": "MyIA.AI.Notebooks/GameTheory/"
        "GameTheory-05-ZeroSum-Minimax-CSharp.ipynb"
    },
    {
        "path": "scripts/notebook_tools/twin_pairs.d/gametheory-5-zerosum-minimax/"
        "0075-2026-12-29-myia-po-2028-CoursIA-2.yaml"
    },
]
ATTESTATION_35409 = FILES_35409[1]["path"]


def test_le_message_nomme_l_attestation_de_parite_non_comptee():
    """Le message dit QUE le fichier manquant est une attestation de parite."""
    problems = _verdict(FILES_35409, "Perimetre : 1 fichier")
    assert len(problems) == 1
    message = problems[0]
    assert message.startswith(
        "l'assertion pretend 1 fichier(s), la liste effective en compte 2 : "
    )
    assert "ATTESTATIONS DE PARITE" in message
    assert ATTESTATION_35409 in message


def test_la_phrase_proposee_par_le_message_passe_le_garde():
    """Le message propose une phrase CONFRONTABLE : l'ecart qu'il constate
    disparait quand on ecrit cette phrase. (Temoin positif -- sans lui, la note
    pourrait proposer une phrase que le garde refuse.)"""
    problems = _verdict(FILES_35409, "Perimetre : 1 fichier")
    phrase = re.search(r"« (.+) »", problems[0]).group(1)
    assert _verdict(FILES_35409, phrase) == []


def test_la_phrase_proposee_est_reconnue_comme_une_assertion():
    """Temoin NEGATIF du temoin positif : la phrase proposee est bien
    PARSEE comme une revendication de perimetre. Sans lui, le test
    precedent pourrait passer pour une raison vide -- une phrase que le
    garde ne lit pas ne declenche aucune erreur, donc « aucun probleme »
    ne prouverait rien. Un SOUS-compte de la MEME phrase doit etre
    refuse."""
    problems = _verdict(FILES_35409, "Perimetre : 1 fichier")
    phrase = re.search(r"« (.+) »", problems[0]).group(1)
    sous_compte = re.sub(r"^Perimetre : \d+", "Perimetre : 1", phrase)
    assert sous_compte != phrase          # la substitution a bien agi
    refuses = _verdict(FILES_35409, sous_compte)
    assert len(refuses) == 1
    assert refuses[0].startswith(
        "l'assertion pretend 1 fichier(s), la liste effective en compte 2 : "
    )


def test_l_attestation_comptee_ne_donne_plus_de_note():
    """Le cas nominal : rien a dire."""
    assert _verdict(FILES_35409, "Perimetre : 2 fichiers") == []


def test_un_ecart_qui_ne_se_resume_pas_aux_attestations_ne_porte_pas_de_note():
    """Un fichier manquant qui n'est PAS une attestation : le message generique
    reste seul -- la note ne pretend pas que tout ecart est une attestation."""
    files = [
        {"path": "a.py"},
        {"path": "b.py"},
        {"path": ATTESTATION_35409},
    ]
    assert _verdict(files, "Perimetre : 1 fichier") == [
        "l'assertion pretend 1 fichier(s), la liste effective en compte 3 : "
        "a.py, b.py, " + ATTESTATION_35409
    ]


def test_la_forme_en_mots_porte_la_meme_note():
    """La forme en mots (« un seul fichier ») rend le meme ecart, donc la meme
    note."""
    problems = _verdict(FILES_35409, "un seul fichier modifie")
    assert len(problems) == 1
    assert "ATTESTATIONS DE PARITE" in problems[0]


def test_l_attestation_de_parite_nest_pas_une_franchise():
    """Temoin NEGATIF : la note n'assouplit rien -- la PR reste refusee, et le
    code de sortie du garde ne bouge pas."""
    problems = _verdict(FILES_35409, "Perimetre : 1 fichier")
    assert problems  # le verdict reste un refus


# --- l'organe et le module rendu a l'identique ------------------------------


def test_l_organe_rend_la_meme_chos_que_le_module():
    """La coquille de l'organe ne AJOUTE rien et ne RETIRE rien."""
    corps = "Perimetre : 2 fichiers uniquement, aucune autre modification."
    assert cpp.check_assertion(FILES_11227, corps) == ppa.evaluate_assertion(
        FILES_11227, corps
    )


def test_l_organe_accepte_les_memes_arguments_nommes():
    """Le contrat d'appel est inchange (mots-cles, valeurs par defaut)."""
    corps = "cette PR touche 1 (a.py)"
    assert cpp.check_assertion(
        DEUX_FICHIERS, corps, block=corps, body_hint=corps
    ) == ppa.evaluate_assertion(DEUX_FICHIERS, corps, corps, corps)


# --- la purete du module -----------------------------------------------------


# Les DEUX modules de la confrontation : la decision et son lexique. Le
# controle de purete porte sur les deux -- un module pur qui ouvrirait un
# fichier briserait la garantie du garde aussi surement qu'un verdict faux.
MODULES_PURS = (
    REPO_ROOT / "scripts" / "ci" / "pr_perimeter_assertion.py",
    REPO_ROOT / "scripts" / "ci" / "pr_perimeter_assertion_lexique.py",
)


def _arbres_des_modules():
    return [
        ast.parse(chemin.read_text(encoding="utf-8")) for chemin in MODULES_PURS
    ]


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
    for chemin, arbre in zip(MODULES_PURS, _arbres_des_modules()):
        for noeud in ast.walk(arbre):
            if isinstance(noeud, ast.Import):
                for alias in noeud.names:
                    assert alias.name.split(".")[0] not in modules_interdits, (
                        f"{chemin.name} n'importe pas {alias.name}"
                    )
            elif isinstance(noeud, ast.ImportFrom):
                racine = (noeud.module or "").split(".")[0]
                assert racine not in modules_interdits, (
                    f"{chemin.name} n'importe pas {noeud.module}"
                )
            elif isinstance(noeud, ast.Call):
                nom = ast.unparse(noeud.func)
                assert nom not in appels_interdits, (
                    f"{chemin.name} n'appelle pas {nom}()"
                )


def test_le_module_ne_depend_pas_de_l_organe():
    """Le module ne se relit pas lui-meme : la fleche est a sens unique."""
    for chemin, arbre in zip(MODULES_PURS, _arbres_des_modules()):
        for noeud in ast.walk(arbre):
            if isinstance(noeud, ast.Import):
                for alias in noeud.names:
                    assert "check_pr_perimeter" not in alias.name, (
                        f"{chemin.name} ne doit pas importer l'organe"
                    )
            elif isinstance(noeud, ast.ImportFrom):
                assert "check_pr_perimeter" not in (noeud.module or ""), (
                    f"{chemin.name} ne doit pas importer l'organe"
                )


def test_le_lexique_ne_depend_pas_de_la_decision():
    """La fleche reste a sens unique : le lexique ne connait pas la decision.

    Le module lexical se suffit : il lit la prose et rend des predicats. Si
    il importait le module de decision, les deux modules se reliraient et la
    garantie « une seule definition, deux consommateurs » deviendrait une
    boucle.
    """
    lexique = ast.parse(
        (REPO_ROOT / "scripts" / "ci" / "pr_perimeter_assertion_lexique.py").read_text(
            encoding="utf-8"
        )
    )
    for noeud in ast.walk(lexique):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "pr_perimeter_assertion" not in alias.name, (
                    "le module lexical ne doit pas importer le module de decision"
                )
        elif isinstance(noeud, ast.ImportFrom):
            assert "pr_perimeter_assertion" not in (noeud.module or ""), (
                "le module lexical ne doit pas importer le module de decision"
            )


def test_le_module_n_expose_que_la_decision():
    """L'API publique du module : une seule fonction de decision."""
    publique = [
        nom
        for nom in dir(ppa)
        if not nom.startswith("_") and callable(getattr(ppa, nom))
        and getattr(getattr(ppa, nom), "__module__", "") == ppa.__name__
    ]
    assert "evaluate_assertion" in publique
    assert len(publique) == 1, (
        f"le module n'expose qu'une decision, pas une API : {publique}"
    )


# --- la decoupe : le lexique LIT, la decision COMPOSE -----------------------


def test_le_vocabulaire_a_une_seule_source():
    """Une seule definition, deux consommateurs : jamais deux copies.

    Le module de decision re-exporte le vocabulaire du lexique, et l'organe
    le relit depuis le module de decision. Si les trois divergeaient, le
    compte revendique et le compte extrait ne seraient plus d'accord.
    """
    assert ppa.COUNT_CLAIM is ppl.COUNT_CLAIM
    assert cpp.COUNT_CLAIM is ppl.COUNT_CLAIM
    assert cpp.WORD_FORM_TRIGGERS is ppl.WORD_FORM_TRIGGERS
    assert cpp.COMPARISON_PREFIX is ppl.COMPARISON_PREFIX


def test_les_predicats_de_lecture_vivent_dans_le_lexique():
    """La frontiere de la decoupe : ce qui LIT la prose, c'est le lexique."""
    for nom in (
        "_count_in_citation",
        "_count_is_range_enum",
        "_count_is_out_of_scope_annotation",
        "_count_is_negated",
        "_count_is_other_pr",
        "_count_has_incidental_qualifier",
        "_count_is_exempt",
        "_count_is_provenance_sha",
    ):
        assert hasattr(ppl, nom), f"{nom} doit vivre dans le lexique"
        assert getattr(ppa, nom) is getattr(ppl, nom)
    # la confrontation, elle, reste dans le module de decision
    assert hasattr(ppa, "evaluate_assertion")
    assert not hasattr(ppl, "evaluate_assertion")


def test_le_lexique_ne_rend_aucun_verdict():
    """Le lexique rend des predicats, pas une decision : son API reste vide."""
    publique = [
        nom
        for nom in dir(ppl)
        if not nom.startswith("_") and callable(getattr(ppl, nom))
        and getattr(getattr(ppl, nom), "__module__", "") == ppl.__name__
    ]
    assert publique == [], f"le lexique n'expose aucune decision : {publique}"


if __name__ == "__main__":  # pragma: no cover
    sys.exit(pytest.main([__file__]))
