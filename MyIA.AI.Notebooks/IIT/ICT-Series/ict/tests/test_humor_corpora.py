# -*- coding: utf-8 -*-
"""Tests du comparatif des corpus d'humour 2023+ (#20301).

Le comparatif est un **organe de decision** : ses tests verifient les
invariants qui rendent sa lecture opposable, pas la verite d'une mesure
exterieure (les mesures viennent des API de l'hebergeur, citees dans les
champs ``*_source`` de l'organe de droits).

Invariants verifies :

* la **grille** est complete et dans l'ordre annonce : cinq cases, ni plus
  ni moins ;
* l'**axe** est explicite : un corpus image ne porte pas la typologie
  textuelle ;
* la **typologie** employee est celle de l'organe
  (``ict/humor_typology.py``), jamais une recopie locale ;
* la **porte de licence** est **derivee** des droits, jamais declaree a
  cote : une porte et un droit qui divergent, ce serait deux etats ;
* le **census** est arithmetiquement coherent et dit ce qu'il mesure ;
* la **recommandation** ne nomme que des corpus presents au comparatif ;
* le comparatif **consomme** l'organe de droits ``ict/corpus_registry.py``
  au lieu de le dupliquer (regle ``organ-first-implementation``).
"""

from __future__ import annotations

import dataclasses

import pytest

from ict.humor_corpora import (
    AXE_IMAGE,
    AXE_TEXTE,
    AXES,
    BASELINE,
    BASELINE_GRILLE,
    CANDIDATS_2023,
    CENSUS_2023,
    GRILLE,
    GRILLE_LIGNES,
    PORTE_FERMEE,
    PORTE_GATED,
    PORTE_OUVERTE,
    PORTE_SUR_DEMANDE,
    RACINE_GISEMENT,
    STATUTS_PORTE,
    candidats_textuels,
    droits_de,
    ligne_grille,
    par_cle,
    porte_de,
    portes_ouvertes,
    racine_gisible,
    recommandation,
    tableau_comparatif,
    verifier_registre,
    verifier_typologie,
)


# --------------------------------------------------------------------------- #
# Grille
# --------------------------------------------------------------------------- #


def test_grille_complete_et_ordonnee() -> None:
    """Les cinq cases de la grille, dans l'ordre du premier comparatif."""
    assert GRILLE == (
        "taille",
        "langue",
        "licence",
        "granularite",
        "controles_non_humoristiques",
    )


def test_chaque_corpus_remplit_la_grille() -> None:
    """Aucune case vide : une case vide est une mesure non faite."""
    for ligne in GRILLE_LIGNES:
        cases = ligne_grille(ligne)
        assert tuple(cases) == GRILLE, f"{ligne.cle}: cases hors grille"
        for axe, valeur in cases.items():
            assert valeur.strip(), f"{ligne.cle}: case '{axe}' vide"
            assert axe in GRILLE, f"{ligne.cle}: case inconnue '{axe}'"


def test_tableau_comparatif_aligne_sur_le_registre() -> None:
    """Le tableau rendu a autant de lignes que le comparatif, meme ordre."""
    lignes = tableau_comparatif()
    assert len(lignes) == len(GRILLE_LIGNES)
    assert [l["cle"] for l in lignes] == [l.cle for l in GRILLE_LIGNES]
    for ligne, source in zip(lignes, GRILLE_LIGNES):
        assert ligne["taille"] == ligne_grille(source)["taille"]
        assert ligne["licence"] == ligne_grille(source)["licence"]
        assert ligne["porte"] == porte_de(droits_de(source.cle_droits))
        assert ligne["axe"] == source.axe


def test_les_cinq_cases_sont_presentses_dans_le_tableau() -> None:
    """Le tableau rendu expose les cinq cases, pas un resume de trois."""
    for ligne in tableau_comparatif():
        for axe in GRILLE:
            assert axe in ligne, f"{ligne['cle']}: case '{axe}' absente du tableau"


# --------------------------------------------------------------------------- #
# Axe et typologie
# --------------------------------------------------------------------------- #


def test_axe_explicite_et_unique() -> None:
    """Chaque corpus porte un axe parmi les deux axes declares."""
    for ligne in GRILLE_LIGNES:
        assert ligne.axe in AXES


def test_corpus_image_ne_porte_pas_de_typologie_textuelle() -> None:
    """Un corpus visuel n'a pas de mecanique comique a annoter."""
    for ligne in GRILLE_LIGNES:
        if ligne.axe == AXE_IMAGE:
            assert ligne.annotation_types == (), (
                f"{ligne.cle}: corpus image portant une typologie textuelle"
            )


def test_typologie_non_redefinie_localement() -> None:
    """Les types employes sont ceux de l'organe, pas une copie locale.

    Ce test attrape le cas ou le comparatif garderait une nomenclature
    perimee apres un changement de l'organe.
    """
    from ict.humor_typology import TYPES

    canon = set(TYPES)
    for ligne in GRILLE_LIGNES:
        assert set(ligne.annotation_types) <= canon, (
            f"{ligne.cle}: types hors nomenclature de l'organe"
        )


def test_verifier_typologie_ne_signale_aucun_ecart() -> None:
    """Le controle interne de typologie passe sur le comparatif actuel."""
    assert verifier_typologie() == []


def test_le_comparatif_ne_duplique_pas_la_typologie() -> None:
    """Le comparatif ne **definit** pas la nomenclature : il la consomme.

    Il doit donc etre possible de charger la typologie de l'organe sans
    que le comparatif en porte une copie -- c'est ce que garantit
    :func:`ict.humor_corpora.typologie_canonique`.
    """
    from ict.humor_corpora import typologie_canonique

    assert typologie_canonique() == tuple(
        __import__("ict.humor_typology", fromlist=["TYPES"]).TYPES
    )


# --------------------------------------------------------------------------- #
# Porte de licence
# --------------------------------------------------------------------------- #


def test_porte_ouverte_exige_une_licence_etablie() -> None:
    """Une porte ouverte avec une licence non etablie est un ecart."""
    for candidat in CANDIDATS_2023:
        if porte_de(candidat) == PORTE_OUVERTE:
            assert "non etabli" not in candidat.redistribution.lower(), (
                f"{candidat.cle}: porte ouverte sans redistribution etablie"
            )


def test_la_porte_est_derivee_des_droits() -> None:
    """La porte n'est pas declaree : elle se deduit des conditions.

    C'est la garantie qu'il n'existe pas deux etats (un droit et une porte)
    qui pourraient diverger. Le cas de reference : le corpus StandUp4AI est
    sur demande, donc sa porte est ``sur_demande`` et non ``fermee``.
    """
    from ict.humor_corpora import PORTE_GATED as GATED

    standup = droits_de("Standup4AI/dataset")
    assert porte_de(standup) == PORTE_SUR_DEMANDE
    chumor = droits_de("MichiganNLP/Chumor")
    assert porte_de(chumor) == GATED
    humorbench = droits_de("atreydesai/humorbench")
    assert porte_de(humorbench) == PORTE_FERMEE
    assert PORTE_GATED in STATUTS_PORTE


def test_porte_feree_lorsque_les_droits_ne_sont_pas_etablis() -> None:
    """Un corpus dont les droits ne sont pas etablis n'a pas de porte ouverte."""
    for candidat in CANDIDATS_2023:
        if "non etabli" in candidat.redistribution.lower():
            assert porte_de(candidat) != PORTE_OUVERTE, (
                f"{candidat.cle}: porte ouverte alors que la redistribution "
                "n'est pas etablie"
            )


def test_census_dit_ce_qui_n_existe_pas() -> None:
    """Le census mesure : aucun corpus d'humour avec licence >= 1M depuis 2023.

    C'est le resultat central du comparatif : l'ensemble demande
    ("massif", "public", "recent", "sous licence") **n'existe pas** comme
    artefact pret a l'emploi. Le test epingle ce resultat pour qu'une
    revision du comparatif doive le contester explicitement.
    """
    assert CENSUS_2023["avec_licence_et_taille_1M_plus"] == 0
    assert (
        CENSUS_2023["avec_licence"] + CENSUS_2023["sans_licence"]
        == CENSUS_2023["datasets_2023_plus"]
    )
    assert CENSUS_2023["mesure_le"] == "2026-11-30"


def test_verifier_registre_ne_signale_aucun_ecart() -> None:
    """Le controle interne du comparatif passe sur l'etat mesure."""
    assert verifier_registre() == []


def test_verifier_registre_detecte_une_ligne_incoherente(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Le controle est fail-CLOSED : il doit voir un ecart quand il y en a un.

    On injecte une ligne dont la granularite est vide : le controle doit
    la nommer, pas l'avaler.
    """
    from ict import humor_corpora as hc

    mauvaise = hc.GrilleLigne(
        cle="factice",
        annee=2024,
        axe=AXE_TEXTE,
        granularite="   ",
        controles_non_humoristiques="aucun",
        cle_droits="atreydesai/humorbench",
    )
    monkeypatch.setattr(hc, "GRILLE_LIGNES", (mauvaise,))
    ecarts = hc.verifier_registre()
    assert ecarts, "une ligne vide doit etre signalee"
    assert any("granularite" in e for e in ecarts), ecarts


def test_verifier_typologie_detecte_un_type_hors_nomenclature(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Le controle de typologie est fail-CLOSED lui aussi.

    Une nomenclature obsolete dans le comparatif doit etre signalee, pas
    absorbee : c'est le seul garde-fou contre la derivation d'un second
    etat de nomenclature.
    """
    from ict import humor_corpora as hc

    mauvaise = hc.GrilleLigne(
        cle="factice",
        annee=2024,
        axe=AXE_TEXTE,
        granularite="binaire",
        controles_non_humoristiques="aucun",
        annotation_types=("type-inexistant",),
        cle_droits="atreydesai/humorbench",
    )
    monkeypatch.setattr(hc, "GRILLE_LIGNES", (mauvaise,))
    ecarts = hc.verifier_typologie()
    assert ecarts, "un type hors nomenclature doit etre signale"
    assert "type-inexistant" in " ".join(ecarts), ecarts


def test_portes_ouvertes_sont_bien_les_portes_ouvertes() -> None:
    """La liste derivee des portes ouvertes correspond aux lignes concernees."""
    attendus = tuple(
        l.cle
        for l in GRILLE_LIGNES
        if porte_de(droits_de(l.cle_droits)) == PORTE_OUVERTE
    )
    assert portes_ouvertes() == attendus
    assert PORTE_FERMEE != PORTE_OUVERTE
    assert PORTE_SUR_DEMANDE != PORTE_OUVERTE


# --------------------------------------------------------------------------- #
# Corpus et recommandation
# --------------------------------------------------------------------------- #


def test_par_cle_trouve_chaque_corpus() -> None:
    """L'acces par cle est total sur le comparatif."""
    for ligne in GRILLE_LIGNES:
        assert par_cle(ligne.cle) is ligne


def test_par_cle_rejette_une_cle_inconnue() -> None:
    """Une cle inconnue leve, elle ne renvoie pas None."""
    with pytest.raises(KeyError):
        par_cle("corpus-inexistant")


def test_candidats_textuels_excluent_le_corpus_visuel() -> None:
    """L'axe texte ne contient pas le corpus image."""
    cles = {l.cle for l in candidats_textuels()}
    assert "humordb" not in cles
    assert BASELINE_GRILLE in cles


def test_le_corpus_de_service_a_sa_porte_ouverte() -> None:
    """Le corpus en service reste accessible : il est la ligne de base."""
    assert porte_de(droits_de(BASELINE)) == PORTE_OUVERTE
    assert BASELINE_GRILLE in portes_ouvertes()


def test_le_meilleur_candidat_textuel_est_conditionne() -> None:
    """StandUp4AI est le meilleur candidat textuel, mais sa porte est fermee.

    C'est le point dur du comparatif : le meilleur candidat n'est pas
    actionnable tant que la licence n'est pas etablie. Epingler ce couple
    empeche qu'une revision future le presente comme tel.
    """
    ligne = par_cle("standup4ai")
    assert ligne.axe == AXE_TEXTE
    assert porte_de(droits_de(ligne.cle_droits)) == PORTE_SUR_DEMANDE
    assert "non etablie" in droits_de(ligne.cle_droits).redistribution.lower()


def test_recommandation_nome_des_corpus_presents() -> None:
    """Toute cle nommee par la recommandation existe au comparatif."""
    rec = recommandation()
    cles = {l.cle for l in GRILLE_LIGNES}
    for champ in (
        "corpus_actionnable",
        "corpus_textuel_conditionne",
        "complement_immediat",
        "corpus_conserve",
    ):
        assert rec[champ] in cles, f"{champ}: corpus absent du comparatif"


def test_recommandation_actionnable_est_une_porte_ouverte() -> None:
    """Le corpus actionnable est actionnable : sa porte est ouverte."""
    rec = recommandation()
    actionnable = par_cle(rec["corpus_actionnable"])
    assert porte_de(droits_de(actionnable.cle_droits)) == PORTE_OUVERTE


def test_recommandation_reserve_le_visuel() -> None:
    """La recommandation nomme la reserve : le corpus actionnable est visuel."""
    rec = recommandation()
    actionnable = par_cle(rec["corpus_actionnable"])
    assert actionnable.axe == AXE_IMAGE
    assert "VISUEL" in rec["reserve"]


def test_recommandation_ne_propose_aucun_telechargement() -> None:
    """La recommandation nomme une porte, pas une URL de telechargement."""
    rec = recommandation()
    for valeur in rec.values():
        assert "http" not in valeur, "la recommandation ne doit pas prescrire un dl"


def test_recommandation_nomme_la_barriere_restante() -> None:
    """La recommandation nomme ce qui manque au candidat conditionne.

    Une recommandation qui ne dit pas *ce qui bloque* force le lecteur a
    refaire l'enquete des droits.
    """
    rec = recommandation()
    assert "licence" in rec["gate_d_attente"].lower()


# --------------------------------------------------------------------------- #
# Consommation de l'organe de droits (organ-first-implementation)
# --------------------------------------------------------------------------- #


def test_le_comparatif_consomme_l_organe_de_droits() -> None:
    """Les droits viennent de l'organe, ils ne sont pas redefinis ici.

    La ligne de base (ColBERT) est un candidat de l'organe : le
    comparatif la lit, il n'en declare pas une seconde fois.
    """
    from ict import corpus_registry

    assert BASELINE in {c.cle for c in corpus_registry.CANDIDATS}
    base = par_cle(BASELINE_GRILLE)
    assert base.cle_droits == BASELINE
    # Meme objet que celui de l'organe : pas une seconde declaration.
    assert droits_de(BASELINE) is corpus_registry.par_cle(BASELINE)


def test_les_droits_viennent_de_l_organe_pour_chaque_ligne() -> None:
    """Chaque ligne du comparatif pointe vers un candidat de droits resolu."""
    for ligne in GRILLE_LIGNES:
        candidat = droits_de(ligne.cle_droits)
        assert candidat.cle == ligne.cle_droits
        assert candidat.statut in ("retenu", "candidat", "a-verifier", "ecarte")


def test_aucun_champ_ne_depasse_le_garde_de_l_organe() -> None:
    """Le garde anti-recopie de l'organe s'applique aussi aux lignes.

    ``LONGUEUR_MAX_CHAMP = 400`` : au-dela, un champ textuel ressemble a
    un echantillon de donnees. Le comparatif ne doit donc rien copier
    d'un corpus, pas meme dans ses descriptions.
    """
    from ict.corpus_registry import LONGUEUR_MAX_CHAMP

    for candidat in CANDIDATS_2023:
        for champ in dataclasses.fields(candidat):
            valeur = getattr(candidat, champ.name)
            if isinstance(valeur, str):
                assert len(valeur) <= LONGUEUR_MAX_CHAMP, (
                    f"{candidat.cle}.{champ.name} depasse {LONGUEUR_MAX_CHAMP} caracteres"
                )
    for ligne in GRILLE_LIGNES:
        for champ in dataclasses.fields(ligne):
            valeur = getattr(ligne, champ.name)
            if isinstance(valeur, str):
                assert len(valeur) <= LONGUEUR_MAX_CHAMP, (
                    f"{ligne.cle}.{champ.name} depasse {LONGUEUR_MAX_CHAMP} caracteres"
                )


# --------------------------------------------------------------------------- #
# Provenance bibliographique
# --------------------------------------------------------------------------- #


def test_les_archives_declarees_sont_des_pdf_du_gisement() -> None:
    """Toute archive declaree est un PDF **du gisement** -- controle de forme.

    Ce controle est **toujours** execute, sur tout poste : il ne touche pas
    au volume, il lit la chaine. Il dit que la declaration est bien formee
    (chemin sous la racine du gisement, extension PDF), ce qui est vrai
    partout -- y compris sur la CI, ou le volume n'est pas monte.

    Le chemin est lu en **semantique Windows** : sur un poste non-Windows,
    ``Path`` traiterait ``G:\\...`` comme un nom de fichier relatif et
    designerait un faux « present » ou un faux « absent ».
    """
    from pathlib import PureWindowsPath

    racine = PureWindowsPath(RACINE_GISEMENT)
    for ligne in GRILLE_LIGNES:
        if not ligne.archive:
            continue
        chemin = PureWindowsPath(ligne.archive)
        assert racine.drive, "racine du gisement sans lettre de lecteur"
        assert chemin.drive == racine.drive, (
            f"{ligne.cle}: archive sur un autre volume que le gisement : "
            f"{ligne.archive}"
        )
        assert racine.parts == chemin.parts[: len(racine.parts)], (
            f"{ligne.cle}: archive hors du gisement partage : {ligne.archive}"
        )
        assert chemin.suffix.lower() == ".pdf", (
            f"{ligne.cle}: archive qui n'est pas un PDF : {ligne.archive}"
        )


def test_publications_citees_sont_archivees() -> None:
    """Toute publication dont le comparatif porte l'archive existe au gisement.

    La regle ``bibliography-hygiene`` impose l'archive avant l'attribution :
    ce controle verifie que le chemin declare existe **sur le volume**.

    Le volume n'est visible que sur le poste qui porte le gisement (le lecteur
    ``G:`` de Google Drive). La CI tourne sur ``ubuntu-24.04``, ou ce chemin
    Windows ne peut pas exister : l'affirmation y serait un **faux vert**.
    L'absence du volume est donc un **etat non mesure**, pas une reussite --
    meme vocabulaire que l'organe d'ordre d'archivage
    (``scripts/audit/check_distillation_archival_order.py``), dont le code 3
    signifie « instrument indisponible (gisement absent) » et jamais
    « aucune distillation fautive ».

    Sur le poste qui porte le volume, l'archive est **exigee** : une
    publication attribuee dont le PDF a disparu du gisement fait echouer
    le test.
    """
    from pathlib import Path

    for ligne in GRILLE_LIGNES:
        if not ligne.archive:
            continue
        chemin = Path(ligne.archive)
        if not chemin.exists():
            if not racine_gisible():
                # Le volume n'est pas monte ici : la mesure n'est pas faite.
                # On le dit, on ne le declare pas conforme.
                pytest.skip(
                    "gisement non visible sur ce poste -- existence des "
                    "archives NON MESUREE ; invariants de forme verifies "
                    "par ailleurs"
                )
            assert False, f"{ligne.cle}: archive absente : {chemin}"
        assert chemin.suffix.lower() == ".pdf"


def test_attribution_seule_impose_une_archive() -> None:
    """On n'attribue une publication que depuis une copie archivee.

    Un corpus dont la publication n'est pas archivee est donc cite sans
    auteur : c'est la consequence directe de la regle
    ``bibliography-hygiene``, et le comparatif doit la respecter.
    """
    for ligne in GRILLE_LIGNES:
        if ligne.attribution:
            assert ligne.archive, (
                f"{ligne.cle}: attribution sans archive -- "
                "l'attribution doit etre ecrite depuis la copie archivee"
            )
        else:
            assert not ligne.archive, (
                f"{ligne.cle}: archive sans attribution -- "
                "une copie archivee doit etre attribuee"
            )


def test_le_registre_de_droits_archive_les_memes_publications() -> None:
    """Les publications citees par le comparatif le sont aussi par l'organe.

    L'organe porte l'archive du corpus en service ; le comparatif porte
    celle des candidats 2023+. Les deux ne doivent pas diverger sur la
    ligne de base.
    """
    from ict import corpus_registry

    base = droits_de(BASELINE)
    assert base.publication_archivee
    ligne = par_cle(BASELINE_GRILLE)
    assert ligne.archive == base.publication_archivee
    assert corpus_registry.par_cle(BASELINE).publication_archivee == base.publication_archivee
