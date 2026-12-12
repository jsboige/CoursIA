"""Tests du module pur de mesure de la composition des slides (#26364, tranche T7).

`scripts/notebook_tools/slidev_composition_measure.py` est la COUCHE DE
MESURE de l'organe `scripts/notebook_tools/scan_slidev_composition.py` : elle
reçoit des textes et des structures DÉJÀ lues et rend des structures. Ce
module ne parle à PERSONNE — ni disque, ni réseau, ni navigateur, ni
horloge, ni journal, ni code de sortie ; un test le vérifie sur son ARBRE
SYNTAXTIQUE, avec son témoin négatif.
"""

from __future__ import annotations

import ast
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[3]
TOOLS_DIR = REPO_ROOT / "scripts" / "notebook_tools"
sys.path.insert(0, str(TOOLS_DIR))

import scan_slidev_composition as ssc  # noqa: E402
import slidev_composition_measure as scm  # noqa: E402

MODULE_PATH = TOOLS_DIR / "slidev_composition_measure.py"


# --- Les Helpers
DECK = """---
theme: ../theme-ia101
paginate: true
layout: cover
---

# Titre cover

---

## Sommaire

- point A
- point B

---

```python
# un separateur --- dans un fence n'est PAS un separateur
print("---")
```

---

# Derniere slide
"""


def _rapport(results, canvas=(980, 552), font_env=None, font_sig=None,
             pin=None, lignes=None):
    """Un rapport minimal, de la forme produite par l'organe."""
    rapport = {
        "canvas": list(canvas), "url": "http://localhost:8767/",
        "results": results,
        "_slide_lines": lignes if lignes is not None else {
            str(r["slide"]): 100 + 10 * r["slide"] for r in results},
    }
    if font_env is not None:
        rapport["font_environment"] = font_env
    if font_sig is not None:
        rapport["font_signature"] = font_sig
    if pin is not None:
        rapport["font_pin"] = pin
    return rapport


def _resultat(slide=1, head="Titre de slide", hors=None, chev=None,
              eteints=None, rec=None, occ=None):
    """Un résultat de mesure, de la forme produite par l'instrument."""
    return {
        "slide": slide, "text_head": head,
        "hors_canvas": hors if hors is not None else [],
        "chevauchements": chev if chev is not None else [],
        "chevauchements_eteints": eteints if eteints is not None else [],
        "recouvrements": rec if rec is not None else [],
        "occupation": occ,
    }


def _hors(tag="P", cls="titre", bbox=(0, 0, 100, 700)):
    """Un élément hors canvas."""
    return {"tag": tag, "cls": cls, "bbox": list(bbox)}


def _occupation(gap_left=0.0, gap_right=0.0, offset=0.0, n_images=1, bottom=0):
    """Un relevé d'occupation, de la forme produite par l'instrument."""
    return {
        "n_images": n_images,
        "img_span": [0, 400],
        "span_ratio": 0.408,
        "center_offset_pct": offset,
        "gap_right_pct": gap_right,
        "gap_left_pct": gap_left,
        "dispersion": 0.0,
        "content_bottom": bottom,
    }


def _noeud(node_id, children=None, node_type=1, value=None):
    """Un nœud de l'arbre DOM CDP."""
    noeud = {"nodeId": node_id, "nodeType": node_type}
    if node_type == 3:
        noeud["nodeValue"] = value
    else:
        noeud["children"] = children if children is not None else []
    return noeud  # noqa: E501 -- noeud DOM CDP


def _font(family="Arial", postscript="Arial", custom=False, glyphs=3):
    """Une police telle que CDP la rend pour un nœud."""
    return {"familyName": family, "postScriptName": postscript,
            "isCustomFont": custom, "glyphCount": glyphs}


# --- Le DÉCOUPE d'un deck — `split_slides_source`
def test_le_deck_se_decoupe_en_slides():
    """Un deck ordinaire donne une slide par bloc de contenu."""
    slides = scm.split_slides_source(DECK)
    assert [s["no"] for s in slides] == [1, 2, 3, 4]
    # le frontmatter occupe les lignes 1 à 5 : la slide commence à 7
    assert slides[0]["start_line"] == 7


def test_le_frontmatter_global_n_est_pas_une_slide():
    """Le bloc d'ouverture (YAML global) n'est pas une slide."""
    slides = scm.split_slides_source(DECK)
    assert all(s["start_line"] > 5 for s in slides)


def test_un_separateur_dans_un_fence_code_ne_coupe_pas():
    """Un `---` dans un fence code n'est pas un séparateur de slides."""
    slides = scm.split_slides_source(DECK)
    # 4 blocs de contenu, pas 5 : le fence ne compte pas.
    assert len(slides) == 4


def test_un_bloc_yaml_seul_est_un_frontmatter():
    """Un bloc purement YAML est un frontmatter, pas une slide vide."""
    deck = "---\nlayout: cover\n---\n\n# Une slide\n\n---\n\ntransition: fade\n---\n\n# Deux\n"
    slides = scm.split_slides_source(deck)
    assert [s["no"] for s in slides] == [1, 2]


def test_un_heading_avec_puces_reste_une_slide():
    """Un titre markdown et des puces ne sont PAS du YAML (cf #24495)."""
    deck = "---\nlayout: cover\n---\n\n# Titre\n\n- un\n- deux\n"
    slides = scm.split_slides_source(deck)
    assert len(slides) == 1


def test_un_bloc_vide_entre_separateurs_est_ignore():
    """Deux séparateurs consécutifs ne donnent pas de slide vide."""
    deck = "---\nlayout: cover\n---\n\n# Une\n\n---\n\n---\n\n# Deux\n"
    slides = scm.split_slides_source(deck)
    assert [s["no"] for s in slides] == [1, 2]


def test_une_chaine_vide_ne_donne_aucune_slide():
    """Entrée vide : aucune slide, pas d'exception."""
    assert scm.split_slides_source("") == []


def test_un_texte_sans_separateur_ne_donne_aucune_slide():
    """Sans `---`, il n'y a pas de slide : le bloc d'avant est ignoré."""
    assert scm.split_slides_source("# juste du texte\n") == []


def test_un_frontmatter_seul_ne_donne_aucune_slide():
    """Un deck réduit à son frontmatter ne donne aucune slide."""
    assert scm.split_slides_source("---\nlayout: cover\n---\n") == []


def test_le_numero_de_slide_est_1_bases_et_consecutif():
    """`no` est aligné sur la navigation Slidev : 1-based, sans trou."""
    slides = scm.split_slides_source(DECK)
    assert [s["no"] for s in slides] == list(range(1, len(slides) + 1))


def test_la_ligne_source_est_la_premiere_ligne_non_vide():
    """`start_line` pointe la PREMIÈRE ligne non vide du bloc."""
    deck = "---\nlayout: cover\n---\n\n\n\n# Titre\n\ntexte\n"
    slides = scm.split_slides_source(deck)
    assert slides[0]["start_line"] == 7


def test_un_fence_tilde_ne_coupe_pas_non_plus():
    """Les fences `~~~` sont fence-aware comme les fences ```."""
    deck = "---\nlayout: cover\n---\n\n~~~\n---\n~~~\n\n# Une\n"
    slides = scm.split_slides_source(deck)
    assert len(slides) == 1


# --- Les PRÉDICATS de composition — `content_overflow`, `occupation_flagged`
def test_un_débordement_de_contenu_est_un_défaut():
    """Une balise de contenu qui déborde : le défaut est visible."""
    r = _resultat(hors=[_hors("P")])
    assert scm.content_overflow(r) is True


def test_un_conteneur_seul_qui_déborde_n_est_pas_un_défaut():
    """Une boîte CSS qui déborde ne coupe aucun contenu."""
    r = _resultat(hors=[_hors("DIV")])
    assert scm.content_overflow(r) is False


def test_une_badge_inline_qui_déborde_est_un_défaut():
    """Les balises inline comptent (#15664) : une ancre coupée se voit."""
    r = _resultat(hors=[_hors("A")])
    assert scm.content_overflow(r) is True


def test_aucun_débordement_ne_sont_pas_un_défaut():
    """Pas de débordement : rien à signaler."""
    assert scm.content_overflow(_resultat()) is False
    assert scm.content_overflow({}) is False


def test_occupation_absente_n_est_jamais_signalée():
    """Pas de mesure d'occupation : aucun constat (pas de faux positif)."""
    assert scm.occupation_flagged(_resultat(), 552) is False
    assert scm.occupation_flagged(_resultat(occ={}), 552) is False


def test_occupation_f1_bande_unilatérale_marquée():
    """F1 : une bande vide de 71 % d'un côté EST un constat."""
    r = _resultat(occ=_occupation(gap_left=71.4, gap_right=2.0, n_images=2))
    assert scm.occupation_flagged(r, 552) is True


def test_occupation_f1_le_seuil_de_55_est_inclusif():
    """F1 : 55 % exactement EST déjà une bande marquée."""
    r = _resultat(occ=_occupation(gap_left=55.0))
    assert scm.occupation_flagged(r, 552) is True


def test_occupation_f2_bande_modérée_avec_décentrage():
    """F2 : bande de 40 % ET décentrage de 25 % : constat."""
    r = _resultat(occ=_occupation(gap_left=40.0, offset=-25.0, n_images=2))
    assert scm.occupation_flagged(r, 552) is True


def test_occupation_f2_sans_décentrage_n_est_pas_un_constat():
    """F2 : la bande seule, sans décentrage, ne suffit pas."""
    r = _resultat(occ=_occupation(gap_left=40.0, offset=0.0, n_images=2))
    assert scm.occupation_flagged(r, 552) is False


def test_occupation_f3_image_unique_très_décentrée():
    """F3 : une image unique décentrée de 30 % : constat."""
    r = _resultat(occ=_occupation(offset=-30.0, n_images=1))
    assert scm.occupation_flagged(r, 552) is True


def test_occupation_f4_bande_et_saturation_verticale():
    """F4 : bande de 25 % ET contenu qui déborde en bas : constat."""
    r = _resultat(hors=[_hors("P")], occ=_occupation(gap_right=30.0, n_images=2))
    assert scm.occupation_flagged(r, 552) is True


def test_occupation_f4_saturation_par_le_bas_du_contenu():
    """F4 : bande de 25 % ET `content_bottom` qui frôle le bas : constat."""
    r = _resultat(occ=_occupation(gap_right=30.0, bottom=540, n_images=2))
    assert scm.occupation_flagged(r, 552) is True


def test_occupation_f4_bande_seule_ne_suffit_pas():
    """F4 : bande de 25 % sans saturation : rien à signaler."""
    r = _resultat(occ=_occupation(gap_right=30.0, bottom=10, n_images=2))
    assert scm.occupation_flagged(r, 552) is False


def test_occupation_f4_le_bord_de_25_est_strict():
    """F4 : 25 % exactement ne compte pas comme bande (comparaison stricte)."""
    r = _resultat(occ=_occupation(gap_right=25.0, bottom=10, n_images=2))
    assert scm.occupation_flagged(r, 552) is False


def test_occupation_une_composition_centrée_n_est_pas_un_constat():
    """Image centrée, pas de bande : la composition est VOLONTAIRE."""
    r = _resultat(occ=_occupation(gap_left=10.0, gap_right=10.0, offset=0.0))
    assert scm.occupation_flagged(r, 552) is False


def test_occupation_le_canvas_change_le_verdict():
    """Le seuil de saturation est relatif au canvas : il change le verdict."""
    r = _resultat(occ=_occupation(gap_right=30.0, bottom=540, n_images=2))
    assert scm.occupation_flagged(r, 552) is True
    assert scm.occupation_flagged(r, 2000) is False


# --- L'EMPREINTE de l'environnement de polices — `font_signature`
ENV = {
    "declared_stack": "Segoe UI, sans-serif", "font_size": "16px",
    "line_height": "normal", "line_height_normal_stack_px": 18.4,
    "line_height_real_px": 18.4, "line_height_delta_px": 0.2,
    "families": [
        {"name": "Segoe UI", "resolved": True, "generic": False},
        {"name": "sans-serif", "resolved": None, "generic": True},
    ],
}


def test_une_sonde_absente_donne_une_empreinte_nommée():
    """Pas de sonde : l'empreinte le DIT ("indisponible"), jamais vide."""
    assert scm.font_signature({}) == "indisponible"
    assert scm.font_signature(None) == "indisponible"


def test_une_sonde_en_erreur_donne_une_empreinte_nommée():
    """Une sonde en erreur : l'empreinte le dit aussi."""
    assert scm.font_signature({"error": "sonde cassée"}) == "indisponible"


def test_l_empreinte_est_déterministe():
    """Mêmes entrées, même empreinte."""
    assert scm.font_signature(ENV) == scm.font_signature(dict(ENV))


def test_l_empreinte_ne_depend_pas_de_l_ordre_des_clés():
    """L'ordre des clés du relevé ne change pas l'empreinte."""
    permute = {k: ENV[k] for k in reversed(list(ENV))}
    assert scm.font_signature(permute) == scm.font_signature(ENV)


def test_deux_piles_différentes_dont_deux_empreintes():
    """Une pile déclarée différente : l'empreinte change."""
    autre = dict(ENV, declared_stack="Georgia, serif")
    assert scm.font_signature(autre) != scm.font_signature(ENV)


def test_le_canal_monospace_change_l_empreinte():
    """Un bloc de code change l'empreinte (#24495) : le canal est libre."""
    avec = dict(ENV)
    avec["monospace"] = {"declared_stack": "Consolas", "families": [],
                         "line_height_normal_stack_px": 19.0,
                         "line_height_real_px": 19.0}
    assert scm.font_signature(avec) != scm.font_signature(ENV)


def test_les_familles_génériques_n_entrent_pas_dans_l_empreinte():
    """Une famille générique n'est pas une famille résolue."""
    generique = dict(ENV, families=[{"name": "sans-serif", "resolved": None,
                                      "generic": True}])
    assert scm.font_signature(generique) != scm.font_signature(ENV)


# --- Les ANNOTATIONS GitHub — `github_annotations`
def test_une_annotation_par_débordement_de_contenu():
    """HORS_CANVAS qui coupe du contenu : une annotation par occurrence."""
    rapport = _rapport([_resultat(hors=[_hors("P"), _hors("LI")])])
    lignes = scm.github_annotations(rapport, Path("slides.md"))
    warns = [l for l in lignes if l.startswith("::warning")]
    assert len(warns) == 2
    assert "[HORS_CANVAS] slide 1" in warns[0]
    assert "file=slides.md,line=110" in warns[0]


def test_un_débordement_de_conteneur_seul_est_une_notice():
    """Conteneur seul : une notice, jamais un warning."""
    rapport = _rapport([_resultat(hors=[_hors("DIV")])])
    lignes = scm.github_annotations(rapport, Path("slides.md"))
    assert any("[HORS_CANVAS container-only]" in l for l in lignes)
    assert not any(l.startswith("::warning") for l in lignes)


def test_au_plus_trois_annotations_par_signe():
    """Au-delà de trois occurrences, l'annotation sature (actionnable)."""
    rapport = _rapport([_resultat(hors=[_hors("P"), _hors("LI"),
                                        _hors("H1"), _hors("H2")])])
    warns = [l for l in scm.github_annotations(rapport, Path("slides.md"))
             if l.startswith("::warning")]
    assert len(warns) == 3


def test_un_chevauchement_est_une_annotation():
    """CHEVAUCHEMENT : le warning porte les deux boîtes et l'overlap."""
    chev = [{"a": "P.x", "b": "LI.y", "overlap": [4, 7],
             "element_overlap": [3, 6]}]
    rapport = _rapport([_resultat(chev=chev)])
    lignes = scm.github_annotations(rapport, Path("slides.md"))
    assert any("[CHEVAUCHEMENT]" in l and "P.x × LI.y" in l for l in lignes)


def test_les_paires_éteintes_sont_une_notice_agrégée():
    """CHEVAUCHEMENT-FANTOME : une notice par slide, pas par paire."""
    eteints = [{"a": "P.x", "b": "LI.y", "overlap": [1, 1],
                "element_disjoint": True}]
    rapport = _rapport([_resultat(eteints=eteints)])
    lignes = scm.github_annotations(rapport, Path("slides.md"))
    fantomes = [l for l in lignes if "[CHEVAUCHEMENT-FANTOME]" in l]
    assert len(fantomes) == 1
    assert "1 effleurement(s)" in fantomes[0]


def test_un_recouvrement_texte_image_est_une_annotation():
    """RECOUVREMENT-TEXTE-IMAGE : le warning nomme le texte et l'image."""
    rec = [{"texte": "un texte repeint", "texte_bbox": [0, 0, 10, 10],
            "image": "img_006.png", "image_bbox_rendu": [0, 0, 10, 10],
            "overlap": [10, 10], "alpha_zone": 1.0}]
    rapport = _rapport([_resultat(rec=rec)])
    lignes = scm.github_annotations(rapport, Path("slides.md"))
    assert any("[RECOUVREMENT-TEXTE-IMAGE]" in l and "img_006.png" in l
               for l in lignes)


def test_une_occupation_signalée_est_une_annotation():
    """OCCUPATION : le warning porte les deux bandes et le bas du contenu."""
    rapport = _rapport([_resultat(occ=_occupation(gap_left=71.4, n_images=2))])
    lignes = scm.github_annotations(rapport, Path("slides.md"))
    assert any("[OCCUPATION]" in l and "gap_left=71.4%" in l for l in lignes)


def test_une_slide_sans_signal_ne_produit_aucune_annotation():
    """Une slide propre ne produit RIEN : pas de bruit en CI."""
    rapport = _rapport([_resultat()])
    lignes = scm.github_annotations(rapport, Path("slides.md"))
    assert [l for l in lignes if "slide 1" in l] == []


def test_la_ligne_par_défaut_est_1_sans_mapping():
    """Sans `_slide_lines`, l'annotation pointe la ligne 1."""
    rapport = _rapport([_resultat(hors=[_hors("P")])], lignes={})
    lignes = scm.github_annotations(rapport, Path("slides.md"))
    assert any("line=1" in l for l in lignes)


def test_une_sonde_de_polices_absente_produit_une_notice():
    """Pas de sonde : la notice le DIT (une ignorance nommée)."""
    rapport = _rapport([_resultat()])
    lignes = scm.github_annotations(rapport, Path("slides.md"))
    assert any("[ENVIRONNEMENT-POLICES]" in l and "non exécutée" in l
               for l in lignes)


def test_une_sonde_de_polices_erreur_produit_une_notice():
    """Sonde en erreur : la notice nomme l'erreur."""
    rapport = _rapport([_resultat()], font_env={"error": "boom"})
    lignes = scm.github_annotations(rapport, Path("slides.md"))
    assert any("[ENVIRONNEMENT-POLICES]" in l and "boom" in l for l in lignes)


def test_une_sonde_de_polices_mesurée_nomme_les_familles():
    """Sonde mesurée : la notice nomme les familles RÉSOLUES."""
    rapport = _rapport([_resultat()], font_env=ENV)
    lignes = scm.github_annotations(rapport, Path("slides.md"))
    assert any("Segoe UI" in l for l in lignes)


def test_le_pin_de_polices_produit_une_notice():
    """Sous pin : la notice `[PIN-POLICES]` porte la signature."""
    pin = {"enabled": True, "verified": True, "signature": "abcdef0123456789",
           "escaped": []}
    rapport = _rapport([_resultat()], font_env=ENV, pin=pin)
    lignes = scm.github_annotations(rapport, Path("slides.md"))
    assert any("[PIN-POLICES]" in l and "abcdef012345" in l for l in lignes)


def test_le_pin_non_vérifié_liste_les_polices_échappées():
    """Pin non vérifié : les familles servies par une police système sont nommées."""
    pin = {"enabled": True, "verified": False, "signature": "abcdef0123456789",
           "escaped": [{"family": "Arial", "slide": 3}]}
    rapport = _rapport([_resultat()], font_env=ENV, pin=pin)
    lignes = scm.github_annotations(rapport, Path("slides.md"))
    assert any("[PIN-POLICES]" in l and "Arial" in l for l in lignes)


def test_la_borne_advisory_est_toujours_imprimee():
    """La dernière ligne rappelle que le rendu est ADVISORY."""
    rapport = _rapport([_resultat()])
    lignes = scm.github_annotations(rapport, Path("slides.md"))
    assert lignes[-1].startswith("::notice file=slides.md::Plancher mécanique advisory")
    assert scm.BORNE in lignes[-1]


def test_le_chemin_du_deck_est_écrit_en_posix():
    """Le chemin du deck est celui des annotations : sa forme POSIX."""
    rapport = _rapport([_resultat(hors=[_hors("P")])])
    lignes = scm.github_annotations(rapport, Path("slides/S3/slides.md"))
    assert any("file=slides/S3/slides.md" in l for l in lignes)


def test_un_rapport_vide_ne_produit_que_la_borne():
    """Un rapport sans résultat : la borne, rien d'autre."""
    lignes = scm.github_annotations(_rapport([]), Path("slides.md"))
    assert len(lignes) == 2  # l'environnement de polices + la borne


# --- Le VERDICT d'une slide mesurée — `build_slide_verdict`
def test_une_mesure_absente_donne_une_erreur_nommée():
    """Pas de `#slide-content` : le verdict le DIT."""
    verdict = scm.build_slide_verdict(None, 4, "tête", 980, 552)
    assert verdict == {"slide": 4, "error": "no #slide-content"}


def test_le_verdict_porte_les_mesures_de_l_instrument():
    """Le verdict est la mesure brute, sous les noms du rapport."""
    brut = {"horsCanvas": [], "chevauchements": [{"a": "P"}],
            "chevauchementsEteints": [], "recouvrements": [],
            "occupation": None}
    verdict = scm.build_slide_verdict(brut, 2, "titre", 980, 552)
    assert verdict["slide"] == 2
    assert verdict["text_head"] == "titre"
    assert verdict["canvas"] == [980, 552]
    assert verdict["chevauchements"] == [{"a": "P"}]
    assert verdict["occupation"] is None


def test_un_débordement_de_contenu_ne_donne_pas_container_only():
    """`container_only` est faux quand le débordement coupe du contenu."""
    brut = {"horsCanvas": [_hors("P")]}
    verdict = scm.build_slide_verdict(brut, 1, "t", 980, 552)
    assert verdict["container_only"] is False


def test_un_débordement_de_conteneur_donne_container_only():
    """`container_only` est vrai quand seule une boîte CSS déborde."""
    brut = {"horsCanvas": [_hors("DIV")]}
    verdict = scm.build_slide_verdict(brut, 1, "t", 980, 552)
    assert verdict["container_only"] is True


def test_aucun_débordement_ne_donne_pas_container_only():
    """Sans débordement, `container_only` est faux (pas de débordement du tout)."""
    verdict = scm.build_slide_verdict({"horsCanvas": []}, 1, "t", 980, 552)
    assert verdict["container_only"] is False


def test_les_paires_éteintes_sont_reprises_telles_que():
    """#16188 : le champ des paires éteintes est OBSERVABLE."""
    eteints = [{"a": "P", "b": "LI", "overlap": [1, 1]}]
    verdict = scm.build_slide_verdict(
        {"horsCanvas": [], "chevauchementsEteints": eteints}, 1, "t", 980, 552)
    assert verdict["chevauchements_eteints"] == eteints


def test_une_mesure_sans_occupation_donne_none():
    """L'occupation absente de la mesure reste absente du verdict."""
    verdict = scm.build_slide_verdict({"horsCanvas": []}, 1, "t", 980, 552)
    assert verdict["occupation"] is None


# --- L'AGRÉGATION des polices rendues — `find_node_by_id`, `text_node_ids`,
#     `aggregate_platform_fonts`
def test_le_nœud_du_contenu_est_retrouvé_dans_l_arbre():
    """Le nœud `#slide-content` est cherché par identifiant, dans l'arbre."""
    arbre = _noeud(1, [_noeud(2, [_noeud(7, [_noeud(8, node_type=3,
                                                     value="texte")])])])
    assert scm.find_node_by_id(arbre, 7)["nodeId"] == 7


def test_un_nœud_absent_donne_none():
    """Un identifiant inconnu : None, pas d'exception."""
    assert scm.find_node_by_id(_noeud(1, [_noeud(2)]), 99) is None


def test_un_arbre_vide_donne_none():
    """Un arbre sans nœud : None."""
    assert scm.find_node_by_id(_noeud(1), 1) is not None
    assert scm.find_node_by_id(_noeud(1), 2) is None


def test_seuls_les_nœuds_texte_non_vides_sont_relevés():
    """Un nœud texte vide (espaces) ne sert aucune police."""
    contenu = _noeud(7, [
        _noeud(8, node_type=3, value="bonjour"),
        _noeud(9, node_type=3, value="   "),
        _noeud(10, node_type=3, value=""),
        _noeud(11, [_noeud(12, node_type=3, value="mondial")]),
    ])
    assert scm.text_node_ids(contenu) == [8, 12]


def test_un_contenu_sans_texte_ne_donne_aucun_nœud():
    """Un contenu sans texte : aucun nœud, pas d'exception."""
    assert scm.text_node_ids(_noeud(7, [_noeud(8)])) == []


def test_les_polices_sont_fusionnées_par_famille():
    """Deux nœuds servis par la même police : les glyphes s'ADDENT."""
    fusion = scm.aggregate_platform_fonts([
        [_font(family="Arial", glyphs=3)],
        [_font(family="Arial", glyphs=4)],
    ])
    assert fusion == [{"family": "Arial", "postscript": "Arial",
                       "custom": False, "glyphs": 7}]


def test_les_polices_sont_triées_par_famille():
    """L'ordre de sortie est le tri du triplet (famille, postscript, custom)."""
    fusion = scm.aggregate_platform_fonts([
        [_font(family="Verdana"), _font(family="Arial")],
    ])
    assert [f["family"] for f in fusion] == ["Arial", "Verdana"]


def test_une_police_sans_postscript_name_est_admise():
    """CDP n'envoie pas toujours de `postScriptName` : la clé reste stable."""
    sans = {"familyName": "Arial", "isCustomFont": False, "glyphCount": 2}
    fusion = scm.aggregate_platform_fonts([[sans]])
    assert fusion == [{"family": "Arial", "postscript": "", "custom": False,
                       "glyphs": 2}]


def test_une_police_livrée_est_marquée_custom():
    """Une police LIVRÉE (pin) est distinguée d'une police système."""
    fusion = scm.aggregate_platform_fonts([
        [_font(family="Selawik", custom=True, glyphs=5)],
    ])
    assert fusion[0]["custom"] is True


def test_aucun_noeud_texte_ne_donne_aucune_police():
    """Pas de texte : la liste des polices est vide, pas une exception."""
    assert scm.aggregate_platform_fonts([]) == []
    assert scm.aggregate_platform_fonts([[]]) == []


# --- La PURETÉ du module (vérifiée sur son ARBRE SYNTAXTIQUE)
MODULES_INTERDITS = {
    "os", "sys", "subprocess", "time", "socket", "urllib", "requests", "pathlib",
    "shutil", "logging", "io", "tempfile", "threading", "concurrent", "importlib",
    "pickle", "http", "ftplib",
}

APPELS_INTERDITS = {
    "print", "open", "input", "exit", "quit", "eval", "exec", "compile",
    "breakpoint", "__import__", "system", "run", "Popen", "sleep", "open",
    "read_text", "write_text", "read_bytes", "write_bytes", "resolve", "exists",
    "is_file", "is_dir", "mkdir", "unlink", "rmdir", "rename", "replace",
    "iterdir", "rglob", "glob", "stat", "now", "today", "utcnow", "monotonic",
    "perf_counter", "time", "getLogger", "urlopen", "request", "evaluate",
    "send", "apply",
}


def _violations(source: str) -> list[str]:
    """Les fautes de pureté d'un code source, lues sur son AST."""
    fautes: list[str] = []
    arbre = ast.parse(source)
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                if alias.name.split(".")[0] in MODULES_INTERDITS:
                    fautes.append(f"import {alias.name}")
        elif isinstance(noeud, ast.ImportFrom):
            if (noeud.module or "").split(".")[0] in MODULES_INTERDITS:
                fautes.append(f"import {noeud.module}")
        elif isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            if nom in APPELS_INTERDITS:
                fautes.append(f"appel {nom}()")
        elif isinstance(noeud, ast.Attribute):
            if (isinstance(noeud.value, ast.Name)
                    and noeud.value.id in MODULES_INTERDITS):
                fautes.append(f"acces {noeud.value.id}.{noeud.attr}")
    # Aucun effet de bord AU NIVEAU MODULE : le corps du module ne peut
    # porter que des définitions, des imports et des affectations.
    permis = (ast.Import, ast.ImportFrom, ast.Assign, ast.AnnAssign,
               ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)
    for noeud in arbre.body:
        if isinstance(noeud, ast.Expr):
            constante = (isinstance(noeud.value, ast.Constant)
                         and isinstance(noeud.value.value, str))
            if not constante:
                fautes.append(f"effet au niveau module (ligne {noeud.lineno})")
        elif not isinstance(noeud, permis):
            fautes.append(f"noeud inattendu au niveau module (ligne {noeud.lineno})")
    return fautes


def test_le_module_ne_parle_a_personne():
    """Ni réseau, ni horloge, ni disque, ni journal -- sur l'ARBRE."""
    fautes = _violations(MODULE_PATH.read_text(encoding="utf-8"))
    assert not fautes, "le module n'est plus pur : %s" % ", ".join(fautes)


def test_le_module_n_importe_jamais_l_organe():
    """L'organe ne peut pas dépendre du module : ce serait une boucle."""
    arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "scan_slidev_composition" not in alias.name
        if isinstance(noeud, ast.ImportFrom):
            assert "scan_slidev_composition" not in (noeud.module or "")


def test_le_module_ne_rend_aucun_code_de_sortie():
    """Un module propose : l'organe rend les codes de sortie."""
    for nom in dir(scm):
        objet = getattr(scm, nom)
        if nom.startswith("_") or not callable(objet) or isinstance(objet, type):
            continue
        assert not getattr(objet, "__module__", "").startswith("sys"), nom


def test_le_detecteur_de_purete_mord():
    """TEMOIN NÉGATIF : le détecteur doit voir une faute quand il y en a une.

    Sans ce témoin, le test précédent ne distingue pas « une seule
    occurrence » d'un « détecteur aveugle ».
    """
    fautes = _violations(
        "import subprocess\n"
        "def a():\n"
        "    with open('x') as f:\n"
        "        return f.read()\n"
        "def b():\n"
        "    subprocess.run([])\n"
        "print('au niveau module')\n"
    )
    for attendu in ("import subprocess", "appel open()", "acces subprocess.run",
                    "effet au niveau module (ligne 7)"):
        assert attendu in fautes


def test_le_module_est_déterministe():
    """Mêmes entrées, mêmes sorties : le module ne tire rien du sien."""
    rapport = _rapport([_resultat(hors=[_hors("P")])])
    assert scm.github_annotations(rapport, Path("slides.md")) == (
        scm.github_annotations(rapport, Path("slides.md")))


def test_le_module_ne_tient_aucun_état():
    """Un module pur ne garde pas d'état entre deux appels."""
    r = _resultat(occ=_occupation(gap_left=71.4, n_images=2))
    assert scm.occupation_flagged(r, 552) == scm.occupation_flagged(r, 552)


def test_slide_start_lines_associe_le_numero_a_la_ligne():
    """`slide_start_lines` indexe le numéro de slide par sa ligne source."""
    assert scm.slide_start_lines(DECK) == {1: 7, 2: 11, 3: 18, 4: 25}


def test_les_conditions_de_rendu_rendent_leur_empreinte():
    """Les conditions de rendu rendent une empreinte ET sa borne."""
    conditions = scm.rendering_conditions(
        "Chromium 156", [980, 552], [{"slide": 1, "fonts": []}])
    assert conditions["browser"] == "Chromium 156"
    assert len(conditions["signature"]) == 64
    assert "borne" in conditions
    vide = scm.rendering_conditions("Chromium 156", [980, 552], [])
    assert vide["signature"] == "indisponible"


# --- Le CONTRAT avec l'organe
def test_l_organe_expose_les_noms_extraits():
    """Les cinq noms visés restent accessibles depuis l'organe."""
    for nom in ("measure_slide", "github_annotations", "split_slides_source",
                "rendered_fonts", "occupation_flagged"):
        assert hasattr(ssc, nom), nom


def test_l_organe_expose_le_meme_module():
    """L'organe et le module partagent les MÊMES objets : pas de doublon."""
    assert ssc.split_slides_source is scm.split_slides_source
    assert ssc.occupation_flagged is scm.occupation_flagged
    assert ssc.github_annotations is scm.github_annotations
    assert ssc.content_overflow is scm.content_overflow
    assert ssc.font_signature is scm.font_signature
    assert ssc.slide_start_lines is scm.slide_start_lines
    assert ssc.rendering_conditions is scm.rendering_conditions
    assert ssc.BORNE == scm.BORNE


def test_l_organe_ne_redéfinit_plus_les_fonctions_extraits():
    """ANTI-DRIFT : l'organe ne doit plus porter de copie des fonctions."""
    arbre = ast.parse(
        (TOOLS_DIR / "scan_slidev_composition.py").read_text(encoding="utf-8"))
    definies = {n.name for n in arbre.body if isinstance(n, ast.FunctionDef)}
    for nom in ("split_slides_source", "occupation_flagged",
                "github_annotations", "content_overflow", "font_signature",
                "slide_start_lines", "rendering_conditions"):
        assert nom not in definies, (
            f"{nom} est encore défini dans l'organe : c'est une copie "
            "inline, elle se dériverait du module")


def test_l_organe_délègue_le_verdict_au_module():
    """`measure_slide` reste dans l'organe, son CŒUR pur est dans le module."""
    assert ssc.build_slide_verdict is scm.build_slide_verdict
    assert hasattr(ssc, "measure_slide")


def test_l_organe_délègue_l_agrégation_des_polices_au_module():
    """`rendered_fonts` reste dans l'organe, son CŒUR pur est dans le module."""
    assert ssc.aggregate_platform_fonts is scm.aggregate_platform_fonts
    assert ssc.text_node_ids is scm.text_node_ids
    assert ssc.find_node_by_id is scm.find_node_by_id
