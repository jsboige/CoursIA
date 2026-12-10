#!/usr/bin/env python3
"""Le MASQUE des rubriques exclues, teste en ISOLATION (#31348).

`scripts/ci/pr_perimeter_mask.py` porte le masque des rubriques
explicitement exclues (« Hors perimetre », « Out of scope », ...), le retrait
des commentaires HTML ouverts ET fermes sur une meme ligne (#31270) et le
detecteur de fence markdown dont ils dependent.

Ce fichier les teste SANS l'organe : le module est importe seul, son ARBRE
SYNTAXTIQUE est controle (ni reseau, ni disque, ni horloge, ni journal), et
ses comportements sont prices sur des CAS NOMMES :

  * les deux TEMOINS MULTILIGNES de #30267 -- un commentaire HTML ouvert sur
    plusieurs lignes ne doit ni avaler la rubrique qui suit, ni y laisser la
    rubrique exclue active ;
  * les cas de commentaire inline : ferme, deux fermes sur une ligne, NON
    ferme, `<!-- a --> --> b`, `<!-- -->` ;
  * le MASQUE ne deplace pas les numeros de ligne (une rubrique exclue est
    remplacee par des lignes VIDES, pas par des lignes retirees) ;
  * un BANC de 200 000 chaines generees, sur les invariants du helper.

Run: python -m pytest scripts/tests/test_pr_perimeter_mask.py
"""
from __future__ import annotations

import ast
import random
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts"))
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))

import check_pr_perimeter as cpp  # noqa: E402
import pr_perimeter_mask as ppm  # noqa: E402

MODULE = REPO_ROOT / "scripts" / "ci" / "pr_perimeter_mask.py"


# ---------------------------------------------------------------------------
# Purete -- verifiee sur l'ARBRE SYNTAXTIQUE, comme le module jumeau
# ---------------------------------------------------------------------------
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


def test_le_masque_est_le_meme_code_que_celui_de_l_organe():
    """Une seule definition, deux consommateurs -- jamais deux copies.

    L'organe RELIT les symboles depuis le module pur : si l'organe gardait
    sa propre copie, les deux divergeraient au premier correctif, et le
    gardeStarted healerait le texte avec une version de masque differente
    de celle de l'organe.
    """
    assert cpp._mask_excluded_sections is ppm._mask_excluded_sections
    assert cpp._strip_closed_inline_comments is ppm._strip_closed_inline_comments
    assert cpp._fence_line_indices is ppm._fence_line_indices
    # Le vocabulaire des rubriques exclues n'est plus relu par l'organe :
    # il n'y sert qu'a l'interieur du masque.
    assert not hasattr(cpp, "_EXCLUDED_SCOPE_HEADING")


# ---------------------------------------------------------------------------
# Le helper de commentaire inline (#31270)
# ---------------------------------------------------------------------------
def test_le_helper_retire_le_commentaire_ferme():
    assert ppm._strip_closed_inline_comments(
        "## Titre <!-- note --> visible") == "## Titre  visible"


def test_le_helper_retire_deux_commentaires_fermes_sur_une_ligne():
    assert ppm._strip_closed_inline_comments(
        "a <!-- c1 --> b <!-- c2 --> c") == "a  b  c"


def test_le_helper_laisse_intact_un_commentaire_non_ferme():
    assert ppm._strip_closed_inline_comments(
        "## Titre <!-- note ouverte") == "## Titre <!-- note ouverte"


def test_le_helper_laisse_intact_une_fermeture_sans_ouverture():
    """`-->` seul n'ouvre rien : la ligne reste intacte."""
    assert ppm._strip_closed_inline_comments("a --> b") == "a --> b"


def test_le_helper_ne_requiert_pas_de_fermeture_apres_une_ouverture():
    """`<!-- a --> --> b` : seule la premiere paire est retiree."""
    assert ppm._strip_closed_inline_comments("<!-- a --> --> b") == " --> b"


def test_le_helper_retire_un_commentaire_vide():
    assert ppm._strip_closed_inline_comments("<!-- -->") == ""
    assert ppm._strip_closed_inline_comments("x <!-- --> y") == "x  y"


# ---------------------------------------------------------------------------
# Le masque (#30267)
# ---------------------------------------------------------------------------
def test_le_masque_remplace_la_rubrique_exclue_par_des_lignes_vides():
    """Les numeros de ligne ne bougent pas : une rubrique exclue laisse sa
    place (des lignes vides), elle n'est pas RETIREE."""
    texte = (
        "## Périmètre\n"
        "4 fichiers modifiés.\n"
        "\n"
        "## Hors périmètre\n"
        "2114 fichiers exclus.\n"
        "\n"
        "## Périmètre\n"
        "2 fichiers modifiés.\n"
    )
    masque = ppm._mask_excluded_sections(texte)
    lignes = masque.splitlines()
    assert len(lignes) == len(texte.splitlines())
    assert lignes[0] == "## Périmètre"
    # Le TITRE de la rubrique exclue est masque comme son corps : la
    # rubrique entiere laisse sa place, ligne par ligne.
    assert lignes[3] == ""
    assert lignes[4] == ""
    assert lignes[6] == "## Périmètre"
    assert lignes[7] == "2 fichiers modifiés."


def test_le_masque_ferme_le_commentaire_multiligne_avant_la_rubrique_exclue():
    """TEMOIN MULTILIGNE 1 (#30267) : le commentaire multiligne precede le
    titre « Hors perimetre ». Avant la fermeture correcte, le garde restait
    « dans le commentaire » jusqu'en fin de body : aucune rubrique n'etait
    detectee, le compte exclus (2114) n'etait pas masque, et deux erreurs
    s'affichaient.
    """
    corps = (
        "<!--\n"
        "note de bas de page\n"
        "-->\n"
        "## Hors périmètre\n"
        "2114 fichiers exclus.\n"
        "\n"
        "## Périmètre\n"
        "4 fichiers modifiés.\n"
    )
    masque = ppm._mask_excluded_sections(corps)
    assert "2114 fichiers exclus." not in masque
    assert "4 fichiers modifiés." in masque
    # La rubrique exclue est bien masquee (titre compris), et le retour au
    # perimetre reste visible.
    assert "## Hors périmètre" not in masque
    assert "## Périmètre" in masque


def test_le_masque_ferme_le_commentaire_multiligne_dans_la_rubrique_exclue():
    """TEMOIN MULTILIGNE 2 (#30267) : le commentaire multiligne est dans la
    rubrique « Hors perimetre », avant le retour a « Perimetre ». Avant la
    fermeture correcte, le retour n'etait pas detecte, la rubrique exclue
    restait active et le compte de 4 fichiers etait masque.
    """
    corps = (
        "## Hors périmètre\n"
        "<!--\n"
        "commentaire dans la rubrique exclue\n"
        "-->\n"
        "## Périmètre\n"
        "4 fichiers modifiés.\n"
    )
    masque = ppm._mask_excluded_sections(corps)
    assert "4 fichiers modifiés." in masque
    lignes = masque.splitlines()
    assert len(lignes) == len(corps.splitlines())
    # Le corps de la rubrique exclue est masque, pas la ligne qui suit.
    assert lignes[3] == ""
    assert lignes[4] == "## Périmètre"
    assert lignes[5] == "4 fichiers modifiés."


def test_le_masque_ignore_une_fence():
    """Une fence est transcription : un titre « Hors perimetre » dedans ne
    masque rien."""
    corps = (
        "```md\n"
        "## Hors périmètre\n"
        "```\n"
        "4 fichiers modifiés.\n"
    )
    masque = ppm._mask_excluded_sections(corps)
    assert "4 fichiers modifiés." in masque
    assert "## Hors périmètre" in masque


# ---------------------------------------------------------------------------
# Le banc de 200 000 chaines generees
# ---------------------------------------------------------------------------
FRAGMENTS = (
    "texte", "  ", "<!--", "-->", "<!-- c -->", "a <!-- b --> c",
    "`<!--`", "<pre>", "</pre>", "## Titre", "#", "- item", "\t",
)


def _est_sous_sequence(aiguille: str, meule: str) -> bool:
    """Vrai si `aiguille` est une sous-suite de `meule` (dans l'ordre)."""
    curseur = iter(meule)
    return all(caractere in curseur for caractere in aiguille)


def test_le_banc_de_200_000_chaines_ne_rompt_pas_le_helper():
    """Banc genere (200 000 chaines, graine fixe) : le helper ne leve jamais,
    n'ajoute jamais de marqueur, ne fait que RETIRER, et laisse intacte toute
    ligne sans commentaire.

    La graine est fixe : un banc qui change a chaque execution ne prouve
    rien le lendemain.
    """
    generateur = random.Random(20261209)
    for _ in range(200_000):
        ligne = "".join(
            generateur.choice(FRAGMENTS)
            for _ in range(generateur.randint(0, 6))
        )
        retire = ppm._strip_closed_inline_comments(ligne)
        # P1 -- jamais d'exception (le banc le prouverait sur le premier cas).
        assert isinstance(retire, str)
        # P2 -- le helper n'ajoute jamais de marqueur, et ne rallonge rien.
        assert retire.count("<!--") <= ligne.count("<!--")
        assert retire.count("-->") <= ligne.count("-->")
        assert len(retire) <= len(ligne)
        # P3 -- une ligne sans commentaire est rendue a l'identique.
        if "<!--" not in ligne:
            assert retire == ligne
        # P4 -- le helper ne fait que RETIRER : le resultat est une
        # sous-suite de la ligne d'origine, dans l'ordre.
        assert _est_sous_sequence(retire, ligne)
        # P5 -- une ligne qui porte une paire complete perd au moins cette
        # paire (le cas « <!--a--> » est mesure : 8 caracteres en moins).
        if "<!--" in ligne and "-->" in ligne:
            if ligne.find("-->") >= ligne.find("<!--") + 4:
                assert len(retire) < len(ligne)
