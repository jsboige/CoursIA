#!/usr/bin/env python3
"""Le compte de perimetre lit un nombre a separateur de milliers (#11268, grain 5).

Fondateur #33030 : le body de la PR annoncait « 8 195 fichiers perdus » --
une MESURE de chemins perdus par un outil. Le motif de compte lisait « 195
fichiers » (le separateur passait pour une frontiere de mot) et la garde
confrontait 195 a la liste effective des fichiers de la PR (3) : rouge sur
une PR saine, et un compte faux dans le rapport.

Ces tests fixent les DEUX volets demandes :

  1. un nombre a separateur de milliers est UN nombre ;
  2. un compte qui ne designe pas les fichiers de la PR (un compte de mesure)
     ne revendique pas le perimetre -- tandis qu'une DECLARATION reste
     bloquante, y compris avec un nombre separes.

Le second volet a ete IMPLEMENTE puis MESURE sur le corpus : la regle
generale (« seul un compte qui designe les fichiers de la PR est une
revendication ») rompait 29 controles fail-loud de
`scripts/tests/test_check_pr_perimeter.py` (un « 13 fichiers » nu doit
rester bloquant -- #13471). Le defaut reste donc bruyant, et la regle
s'applique a la forme mesuree (le nombre ecrit avec separateur), la ou
l'incident a ete mesure.
"""

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from check_pr_perimeter import (  # noqa: E402
    COUNT_CLAIM,
    Candidate,
    check_assertion,
)

# Les trois fichiers de la PR #33030 (la mesure en corps de body, la
# declaration de perimetre, un workflow).
FILES_33030 = [
    {"path": "scripts/ci/cited_paths_diff.py", "additions": 30, "deletions": 4},
    {"path": "scripts/ci/tests/test_cited_paths_preselection.py", "additions": 40, "deletions": 0},
    {"path": ".github/workflows/scripts-tests.yml", "additions": 2, "deletions": 2},
]

# Le body du fondateur : une mesure (8 195 chemins perdus) et la declaration
# du perimetre reel (3 fichiers).
BODY_33030 = """\
Grain: MED/guard — lane myia-ai-01:CoursIA-2 — prev: MED/tooling #33000

**Perimetre : 3 fichiers** — `scripts/ci/cited_paths_diff.py`,
`scripts/ci/tests/test_cited_paths_preselection.py`,
`.github/workflows/scripts-tests.yml`.

Mesure du contrat : **8 195 fichiers perdus** par la version naive, contre 37
chemins dans la version decoupee.
"""


def test_le_nombre_separe_est_un_seul_nombre():
    """« 8 195 fichiers » est UN compte (8195), pas « 195 fichiers »."""
    matches = list(COUNT_CLAIM.finditer("8 195 fichiers perdus"))
    assert len(matches) == 1, f"un seul compte attendu : {matches}"
    digits = "".join(ch for ch in matches[0].group(1) if ch.isdigit())
    assert digits == "8195", matches[0].group(1)


def test_les_trois_separateurs_admis_sont_lus():
    """Espace, espace insecable (U+00A0) et espace fine insecable (U+202F)."""
    for sep in (" ", " ", " "):
        ligne = f"8{sep}195 fichiers perdus"
        matches = list(COUNT_CLAIM.finditer(ligne))
        assert len(matches) == 1, f"separateur {sep!r} : {matches}"
        chiffres = "".join(ch for ch in matches[0].group(1) if ch.isdigit())
        assert chiffres == "8195", ligne


def test_un_compte_ordinaire_reste_un_compte_ordinaire():
    """« 195 fichiers » (aucun separateur) reste 195 -- le defaut est conserve."""
    matches = list(COUNT_CLAIM.finditer("195 fichiers perdus"))
    assert len(matches) == 1
    chiffres = "".join(ch for ch in matches[0].group(1) if ch.isdigit())
    assert chiffres == "195"


def test_un_compte_de_mesure_ne_revendique_pas_le_perimetre():
    """Le compte de mesure est un SIGNAL : il ne bloque pas la PR."""
    candidat = Candidate(
        "- **8 195 fichiers perdus** par la version naive", "body", "author", "body"
    )
    assert candidat.blocking is False, (
        "un compte de mesure ne revendique pas le perimetre de la PR"
    )


def test_le_body_du_fondateur_ne_rouge_pas():
    """Le corps complet du fondateur ne produit aucun probleme."""
    problemes = check_assertion(FILES_33030, BODY_33030)
    assert problemes == [], problemes


def test_une_declaration_separee_reste_bloquante_et_lue_comme_un_seul_nombre():
    """« Perimetre : 8 195 fichiers » reste une declaration, lue 8195.

    La regle du grain 5 ne doit pas rendre muet un compte FAUX : la
    declaration d'un perimetre inexistant doit toujours rougir, et le
    message doit nommer le nombre TEL QUE L'AUTEUR L'ECRIT.
    """
    problemes = check_assertion(
        FILES_33030, "**Perimetre : 8 195 fichiers** — `scripts/ci/cited_paths_diff.py`."
    )
    assert problemes, "une declaration fausse doit rouge"
    assert "pretend 8195 fichier(s)" in problemes[0], problemes
    assert "pretend 195 fichier(s)" not in problemes[0], (
        f"le compte doit etre lu 8195, pas 195 : {problemes}"
    )


def test_un_perimetre_ordinaire_reste_bloquant():
    """Le defaut bruyant est conserve : « Perimetre : 2 fichiers » sur 3 rougit."""
    problemes = check_assertion(
        FILES_33030, "**Perimetre : 2 fichiers** — `scripts/ci/cited_paths_diff.py`."
    )
    assert problemes, "une declaration fausse doit rouge"
    assert "2 fichier(s)" in problemes[0], problemes


# ---------------------------------------------------------------------------
# La reprise du 20/12 (revue Hermes) : le compte de mesure doit etre muet
# SUR LE CHEMIN QUI BLOQUE, pas seulement sur le candidat.
# ---------------------------------------------------------------------------
#
# Le premier jet de cette PR posait l'exemption du compte de mesure dans
# `_count_is_exempt` -- un predicat que `evaluate_assertion` ne consulte
# JAMAIS : la selection du compte revendique ne lisait que les masques
# (citation, plage, annotation hors scope, negation, autre PR, variante de
# langue). Le test 4 ci-dessus mesurait donc le CONSOMMATEUR `Candidate`,
# pas le chemin qui bloque. Un body qui porte la MESURE avant la DECLARATION
# rougissait sur un compte qui ne designe rien.
#
# Les trois cas ci-dessous sont PRIS SUR LE CHEMIN QUI BLOQUE
# (`check_assertion`, la confrontation), et le dernier est le MUTANT : si la
# regle disparait, le cas 3 doit redevenir rouge. Un test qui ne distingue
# pas la regle de son absence ne prouve rien.


def test_la_mesure_ne_rouge_pas_le_chemin_qui_bloque():
    """« Mesure : 8 195 fichiers analyses. Perimetre : 3 fichiers » ne rouge pas.

    La forme qui BLOQUE (`evaluate_assertion`) etait muette sur ce body sain :
    le compte de mesure etait selectionne comme compte revendique, puis
    confronte a la liste effective (3 fichiers).
    """
    problemes = check_assertion(
        FILES_33030,
        "Mesure : 8 195 fichiers analysés. Périmètre : 3 fichiers (a, b, c).",
    )
    assert problemes == [], (
        f"un compte de mesure ne doit pas rougir le chemin qui bloque : {problemes}"
    )


def test_la_mesure_avant_la_declaration_ne_rouge_pas_non_plus():
    """L'ordre des deux phrases ne change rien : la mesure reste muette."""
    problemes = check_assertion(
        FILES_33030,
        "Périmètre : 3 fichiers (a, b, c). Mesure : 8 195 fichiers analysés.",
    )
    assert problemes == [], problemes


def test_le_mutant_de_la_regle_redevient_rouge():
    """Le mutant : sans la regle, le cas precedent redevient rouge.

    Ce test est le TEMOIN de la regle : il echoue des que le filtre du
    compte de mesure disparait du chemin qui bloque. Sans lui, les deux
    tests precedents passeraient aussi avec une regle absente -- ils
    prouvaient la forme, pas la cause.
    """
    sans_regle = check_assertion(
        FILES_33030, "Mesure : 8 195 fichiers analysés."
    )
    # Le mutant est simule en supprimant le filtre : on rejoue la
    # confrontation en neutralisant `_count_is_separated_measurement`.
    import pr_perimeter_assertion as assertion_module

    original = assertion_module._count_is_separated_measurement
    try:
        assertion_module._count_is_separated_measurement = lambda *args, **kwargs: False
        mutant = check_assertion(
            FILES_33030,
            "Mesure : 8 195 fichiers analysés. Périmètre : 3 fichiers (a, b, c).",
        )
    finally:
        assertion_module._count_is_separated_measurement = original
    assert mutant, "le mutant doit redevenir rouge : la regle porte le cas"
    assert "8195" in mutant[0], mutant
    assert sans_regle, "sans la regle, la mesure seule rougit aussi"


def test_une_declaration_fausse_reste_rouge_meme_avec_une_mesure():
    """La regle ne fait pas taire une declaration FAUSSE.

    « Mesure : 8 195 fichiers analyses. Perimetre : 8 195 fichiers » declare
    un perimetre de 8195 fichiers sur une PR de 3 : c'est une declaration,
    et une declaration fausse doit toujours rougir.
    """
    problemes = check_assertion(
        FILES_33030,
        "Mesure : 8 195 fichiers analysés. Périmètre : 8 195 fichiers (a, b, c).",
    )
    assert problemes, "une declaration fausse doit rouge meme avec une mesure"
    assert "pretend 8195 fichier(s)" in problemes[0], problemes


def test_perdus_uniquement_reste_une_mesure_et_la_forme_jumelle_une_revendication():
    """Le mot de scope n'est lu que dans le mot qui SUIT le compte.

    Dans « 8 195 fichiers perdus uniquement », ce mot est « perdus » : le
    compte reste une mesure, sur le chemin qui bloque comme sur `Candidate`.
    Dans la forme jumelle « 8 195 fichiers uniquement », « uniquement » suit
    le compte : c'est une revendication, confrontee a la liste effective.

    Les deux fichiers retenus excluent le workflow : « uniquement » est aussi
    un marqueur d'exclusivite, juge par une autre regle (#11268-2).
    """
    fichiers = FILES_33030[:2]
    mesure = "8 195 fichiers perdus uniquement"
    assert check_assertion(fichiers, mesure) == []
    assert Candidate(mesure, "body", "author", "body").blocking is False

    jumelle = "8 195 fichiers uniquement"
    problemes = check_assertion(fichiers, jumelle)
    assert len(problemes) == 1, problemes
    assert "pretend 8195 fichier(s)" in problemes[0], problemes
    assert Candidate(jumelle, "body", "author", "body").blocking is True
