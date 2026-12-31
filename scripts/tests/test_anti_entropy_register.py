#!/usr/bin/env python3
"""Tests du registre anti-entropie (#23175).

L'organe porte un **instrument de resultat** par entree : une commande, et
la valeur que cette commande rend. Ce que ces tests verrouillent :

  1. **le verdict** — `AVANCE`, `STAGNE`, `RECULE` — dans les deux sens
     (moins c'est mieux, plus c'est mieux), et `PREMIERE MESURE` quand il
     n'y a pas encore de reference ;
  2. le **controle positif** exige par l'issue : le padding rend `RECULE`
     a la mesure du 2026-10-28 (813 contre une reference de 776) ;
  3. le **controle negatif** : une valeur qui va vers sa cible rend
     `AVANCE` ;
  4. l'**instrument** : une valeur absente n'est pas un zero, et le code
     de sortie d'un organe qui constate un ecart reel ne rend pas la
     mesure invalide ;
  5. le **commentaire** : il porte le marqueur, la valeur du jour, la
     reference et le verdict ;
  6. la **fraîcheur** : le registre ne commente pas toutes les demi-heures.

Les nombres viennent de mesures REELLES (issue #23175, 2026-10-28T20:45Z,
et la mesure de l'organe dans la meme journee).
"""

import datetime as dt
import importlib.util
import os
import pathlib
import subprocess
import sys

import pytest

COORD = pathlib.Path(__file__).resolve().parent.parent / "coordination"
if str(COORD) not in sys.path:
    sys.path.insert(0, str(COORD))

_spec = importlib.util.spec_from_file_location(
    "anti_entropy_register", COORD / "anti_entropy_register.py")
aer = importlib.util.module_from_spec(_spec)
sys.modules["anti_entropy_register"] = aer
_spec.loader.exec_module(aer)

# La mesure du soir (2026-10-28), reprise de l'issue #23175 et remesuree
# par l'organe dans la meme journee.
PADDING_SOIR = 813.0
# La reference d'origine : mesuree le 2026-10-21 par l'instrument
# d'AVANT #23193. Elle reste une entree de test du verdict (une grandeur
# synthetique), mais elle n'est plus la reference du registre : comparer
# 38 (instrument courant) a 776 (ancien instrument) fabricait un verdict.
PADDING_REFERENCE = 776.0
# La reference REBASEE historique : meme arbre, mesure par l'instrument
# (`inventory_notebook_names.py` a 6144b71eb), sur un checkout ALIGNE sur
# la revision nommee (`origin/main` a f798021d4), mesuree le 2026-10-31.
#
# 39 et non 44 : cet ancien instrument prenait sa LISTE de carnets dans la revision
# nommee mais lisait leur CONTENU dans l'arbre local. Sur un checkout aligne
# il rend 39 ; sur un checkout en retard (clone principal a d9aee247) il
# rend 44 -- l'ecart est exactement la serie Wavelet renommee par
# 6135a06. La reference est donc celle de l'ARBRE NOMME, mesuree dans
# les conditions ou l'instrument mesure ce qu'il dit mesurer.
#
# 39 et non 38 (le rebasage precedent) : #23625 a touche l'instrument
# lui-meme, et l'ecart 38 -> 39 vient de l'ARBRE, pas de l'instrument --
# mesure sur le meme arbre, l'ancien instrument (d818b008b) rend 39 lui
# aussi.
# Quatrieme rebasage (2026-11-05, #24678) : la GRANDEUR change, pas
# seulement l'instrument -- `_index_zero_padded` lit la lettre d'accretion,
# donc 14 carnets zero-pades sortent du bucket `ambigu` (40 -> 26, mesure
# sur l'arbre 536cf434700). La reference ne se compare donc PAS aux points
# precedents (39, 40) : ils restent dans `historique`, avec l'identite de
# l'instrument qui les a produits.
# Cinquieme rebasage (2026-11-06, #23655) : instrument seul, comme le
# troisieme -- le correctif `_kernelspecs_at` ne change pas la grandeur
# (26 avant et apres, mesure sur l'arbre a284df8293f) : pas de point de
# serie neuf, seule l'identite de l'instrument change.
# Sixieme rebasage (2026-11-13, #5081, sur main) : la grandeur CHANGE,
# comme le quatrieme -- l'instrument reconnait le prefixe de kernel d'env
# `coursia-py313` (publie dans kernels-runtime.md), deux carnets au nom
# canonique sortent du bucket (27 -> 25 sur l'arbre 9f2ffff292b9).
#
# Septieme rebasage (2026-11-13, PR #26349) : le balayage de referents T8
# touche l'instrument (cas de self-test + docstring), la logique de
# classification ne change pas -- `ambigu` vaut 27 sur l'arbre de la PR
# comme sur `origin/main` nu. L'ecart 26 -> 27 vient de l'arbre main
# depuis le 2026-11-06, pas de l'instrument.
#
# Huitieme rebasage (2026-11-13, PR #26349, review ai-01 point 2) :
# l'organe APPREND l'index d'accretion des series a prefixe -- le correctif
# change ce que l'instrument compte, comme le quatrieme rebasage. Six
# carnets paddes a kernel non lu quittent le bucket (27 -> 21) ; 2 dettes
# non paddes (SC-7b, SL-1b) deviennent visibles rename_proposed, hors de
# cette grandeur.
#
# Neuvieme point (2026-11-15, merge de main b73e66c94e4 dans la PR) : les
# correctifs #5081 (prefixe kernel) et #26349 (index d'accretion) se
# combinent dans l'instrument du merge et se recouvrent sur
# Argumentation-08b / Complexity-02c : la re-mesure sur l'arbre fusionne
# rend 21.
#
# Neuvieme rebasage (2026-11-22, #23175) : la grandeur CHANGE, comme le
# quatrieme et le sixieme -- l'instrument reconnait le kernel `rust` porte
# par la vague de portage -Rust (25 carnets `-Rust.ipynb` + le temoin
# docker `witness-rust.ipynb`). Sur
# l'arbre aligne origin/main = cd62365c02, l'instrument d'avant rend 46 et
# le corrige 28 : le pouls RECULE du jour portait 18 unites d'artefact
# d'instrument pour ~3 d'increment reel (21 -> 28).
#
# Dixieme rebasage (2026-11-28, #29039, canon #5081) : la grandeur CHANGE,
# comme le quatrieme, le sixieme et le neuvieme -- l'instrument lit la
# connaissance d'un kernel dans une table de familles (langues du depot +
# noyaux d'environnement declares, chacun avec sa source publiee) et sort
# du corpus, par une regle de chemin explicite, les carnets temoins du
# notebook-runner Docker. Sur l'arbre aligne origin/main = 8c1391e8b7d,
# l'instrument d'avant rend 31 et le corrige 5 ; les 5 qui restent nomment
# leur raison (`noyau-absent`).
#
# Douzieme rebasage (2026-12-08, #23175, noyau #30552/#31140) : la grandeur
# CHANGE, comme le quatrieme, le sixieme, le neuvieme, le dixieme et le
# onzieme -- le noyau `coursia-argumentanalysis`, publie dans
# `docs/reference/kernels-runtime.md` et pose par #31140, entre dans la table.
# Sur l'arbre aligne `8fe63d0ff1`, l'instrument d'avant rend 21 et le corrige
# 0 : les 21 carnets de `SymbolicAI/ArgumentAnalysis` portent un nom canonique
# et ne tombaient en `ambigu` que par `noyau-inconnu`.
#
# Dix-septieme rebasage (2026-12-31, #23175) : la grandeur CHANGE encore,
# pour la meme cause -- trois noyaux mesures et publies dans
# `docs/reference/kernels-runtime.md` (`acestep`, `clipspy-31476`,
# `coursia-maf`) entrent dans la table. Sur l'arbre aligne `ba710e8ce9`,
# l'instrument d'avant rend 5 et le corrige 1 (reste `physiqueml14`, noyau
# publie nulle part hors le manifeste de dependances genere).
PADDING_REFERENCE_REBASE = 1.0
# Fixture de sha pour les tests qui simulent `git log` : ce n'est plus une
# identite attendue du registre (c'etait le faux vert de #24678 -- la
# constante de test et la donnee etaient la meme chaine, donc le test ne
# pouvait pas voir la derive de sha qui a rendu l'entree `INSTRUMENT
# ILLEGIBLE` sur `main`).
INSTRUMENT_PADDING = ("scripts/notebook_tools/inventory_notebook_names.py"
                       "@735ada5ba11cd900dee9649c71fedb38fd6fe52c")


def entree(cle="padding-nommage", sens="descend", cible=0.0):
    return next(e for e in aer.REGISTRE if e.cle == cle) if sens else None


# --- le verdict --------------------------------------------------------------

@pytest.mark.parametrize("valeur,attendu", [
    (700.0, "AVANCE"),    # le padding baisse : on avance
    (776.0, "STAGNE"),    # rien ne bouge
    (813.0, "RECULE"),    # le padding monte : le chantier recule
    (900.0, "RECULE"),
])
def test_le_verdict_descend(valeur, attendu):
    assert aer.verdict(valeur, PADDING_REFERENCE, "descend") == attendu


@pytest.mark.parametrize("valeur,attendu", [
    (2.0, "AVANCE"),      # l'escalier se materialise
    (1.0, "STAGNE"),
    (0.0, "RECULE"),      # la pile recule
])
def test_le_verdict_ascend(valeur, attendu):
    assert aer.verdict(valeur, 1.0, "ascend") == attendu


def test_sans_reference_le_verdict_dit_premiere_mesure():
    assert aer.verdict(813.0, None, "descend") == "PREMIERE MESURE"


def test_une_valeur_absente_ne_compare_pas_a_une_reference():
    """Une valeur absente n'est pas une valeur : l'instrument a ete muet.

    Comparer `None` a une reference levait un `TypeError` qui cassait le
    cycle entier — et la reference existe presque toujours (celle portee
    par l'issue), donc le premier instrument muet suffisait.
    """
    assert aer.verdict(None, PADDING_REFERENCE, "descend") == \
        "INSTRUMENT ILLEGIBLE"
    assert aer.verdict(None, None, "descend") == "INSTRUMENT ILLEGIBLE"
    assert aer.verdict(None, PADDING_REFERENCE, "ascend") == \
        "INSTRUMENT ILLEGIBLE"


def test_un_sens_inconnu_est_une_erreur():
    with pytest.raises(ValueError):
        aer.verdict(1.0, 2.0, "baisse")


# --- le controle positif (exige par l'issue) ---------------------------------

def test_le_padding_rend_recule_a_la_mesure_du_soir():
    """Le controle positif de l'issue : « un controle positif sur le padding :
    il doit rendre RECULE a la mesure de ce soir ».

    Il tient dans les deux sens : contre la reference d'origine (776, une
    grandeur synthetique) et contre la reference rebassee du registre (44).
    Dans les deux cas la mesure du soir (813) est un RECULE."""
    e = entree("padding-nommage")
    assert e.reference is not None
    assert aer.verdict(PADDING_SOIR, PADDING_REFERENCE, e.sens) == "RECULE"
    assert aer.verdict(PADDING_SOIR, e.reference.valeur, e.sens) == "RECULE"


def test_le_controle_negatif_une_valeur_qui_va_vers_la_cible_rend_avance():
    """Le controle negatif de l'issue : « une entree dont la valeur bouge
    vers sa cible rend AVANCE »."""
    assert aer.verdict(700.0, PADDING_REFERENCE, "descend") == "AVANCE"
    assert aer.vers_cible(700.0, PADDING_REFERENCE, 0.0, "descend") is True
    assert aer.vers_cible(813.0, PADDING_REFERENCE, 0.0, "descend") is False


# --- l'instrument ------------------------------------------------------------

def test_extraire_un_chemin_dans_un_json():
    sortie = '{"by_classification": {"ambigu": 813, "conforme": 757}}'
    assert aer.extraire(sortie, ("chemin", "by_classification.ambigu")) == 813.0


def test_extraire_le_nombre_de_lignes():
    assert aer.extraire("a\n\nb\nc\n", ("lignes",)) == 3.0


def test_extraire_le_nombre_de_lignes_filtrees_par_suffixe():
    """Le filtre par suffixe aligne l'instrument sur sa cible : la cible
    de l'escalier est en CARNETS, donc un README de plus ne doit pas
    faire bouger la valeur."""
    sortie = "a.ipynb\nb.md\nc.ipynb\n"
    assert aer.extraire(sortie, ("lignes", ".ipynb")) == 2.0
    assert aer.extraire(sortie, ("lignes",)) == 3.0


def test_extraire_la_somme_de_deux_listes():
    sortie = '{"divergence": {"missing": [1, 2, 3], "phantom": [4]}}'
    assert aer.extraire(sortie, ("somme_listes", ("divergence.missing",
                                                  "divergence.phantom"))) == 4.0


def test_une_specification_inconnue_est_une_erreur():
    with pytest.raises(ValueError):
        aer.extraire("{}", ("inconnu",))


def test_age_jours_rend_un_age_positif():
    now = dt.datetime(2026, 10, 28, 22, 0, tzinfo=dt.UTC)
    # 1793220204 = 2026-10-28T20:43Z
    age = aer.extraire("1793220204", ("age_jours",), maintenant=now)
    assert 0.0 < age < 0.1


def test_age_jours_borne_a_zero_un_timestamp_futur():
    """Un timestamp dans le futur (horloge en avance) ne doit pas rendre un
    age NEGATIF : un age negatif se lirait « plus recent que maintenant »,
    ce qui n'est pas un ecart de mesure."""
    now = dt.datetime(2020, 1, 1, tzinfo=dt.UTC)
    assert aer.extraire("1793220204", ("age_jours",), maintenant=now) == 0.0


def test_la_valeur_publiee_se_relu_egalement():
    """La detection « la valeur a bouge » relit la valeur DANS le commentaire
    publie et la compare a la mesure du jour. Une valeur qui ne fait pas
    l'aller-retour rendrait la detection faussement negative (ou
    faussement positive a chaque passage)."""
    valeur = aer.extraire("1793220204", ("age_jours",))
    corps = aer.commentaire_du_jour(
        [{"cle": "catalogue-fraicheur", "issue": 5081, "titre": "t",
          "commande": ["git"], "sens": "descend", "valeur": valeur,
          "erreur": "", "reference": None, "verdict": "PREMIERE MESURE"}],
        "2026-10-28T23:00:00Z")
    assert aer._valeur_du_commentaire(corps, "catalogue-fraicheur") == valeur


def test_un_instrument_qui_echoue_ne_donne_pas_de_zero():
    """Une valeur absente n'est PAS un zero : c'est une mesure non faite."""
    e = aer.Entree(cle="cas", issue=1, titre="x",
                   commande=("python", "-c", "import sys; sys.exit(3)"),
                   extraction=("lignes",), sens="descend")
    valeur, erreur, _note = aer.mesurer(e)
    assert valeur is None
    assert erreur


def test_le_commentaire_publie_ne_publie_pas_de_chemin_de_machine():
    """Le commentaire est PUBLIC : y afficher le chemin absolu de
    l'interpreteur publie une empreinte de la machine
    (`C:\\Python314\\python.exe`)."""
    corps = aer.commentaire_du_jour(
        [{"cle": "padding-nommage", "issue": 5081, "titre": "t",
          "commande": [sys.executable, "scripts/notebook_tools/x.py", "--json"],
          "sens": "descend", "cible": 0.0, "valeur": 813.0, "erreur": "",
          "reference": None, "verdict": "RECULE"}],
        "2026-10-28T23:00:00Z")
    assert sys.executable not in corps
    assert "python scripts/notebook_tools/x.py --json" in corps


def test_un_code_de_sortie_non_nul_ne_rend_pas_la_mesure_invalide():
    """`check_catalog_freshness.py` sort 1 quand l'ecart constate est REEL :
    la valeur se lit quand meme."""
    e = aer.Entree(cle="cas", issue=1, titre="x",
                   commande=("python", "-c",
                             "import sys; print('{\"v\": 7}'); sys.exit(1)"),
                   extraction=("chemin", "v"), sens="descend")
    valeur, erreur, note = aer.mesurer(e)
    assert valeur == 7.0
    assert erreur == ""
    assert "rc=1" in note


def test_le_chemin_reel_ne_crashe_pas_quand_l_instrument_est_muet(monkeypatch):
    """Le chemin REEL (`mesurer_tout`), avec un instrument muet ET une
    reference presente : le verdict doit etre `INSTRUMENT ILLEGIBLE`.

    C'est le `TypeError` constate a la relecture : `verdict(None, …)`
    comparait `None` a une reference. Comme la reference de repli est
    portee par l'issue, elle existe presque toujours — le premier
    instrument muet suffisait a casser le cycle entier (traceback, aucune
    publication, aucun etat).
    """
    e = aer.Entree(cle="cas", issue=1, titre="x",
                   commande=(sys.executable, "-c", "import sys; sys.exit(3)"),
                   extraction=("lignes",), sens="descend",
                   reference=aer.Reference(776.0, "2026-10-21"))
    monkeypatch.setattr(aer, "_commentaires_marques", lambda issue: [])
    out = aer.mesurer_tout(registre=(e,),
                           now=dt.datetime(2026, 10, 29, 3, 0, tzinfo=dt.UTC))
    assert out[0]["valeur"] is None
    assert out[0]["verdict"] == "INSTRUMENT ILLEGIBLE"


# --- le commentaire ----------------------------------------------------------

def test_le_commentaire_porte_le_marqueur_et_les_trois_champs():
    entrees = [{
        "cle": "padding-nommage", "issue": 5081, "titre": "t",
        "commande": ["cmd"], "sens": "descend",
        "valeur": 813.0, "erreur": "",
        "reference": {"valeur": 776.0, "mesure_le": "2026-10-21"},
        "verdict": "RECULE",
    }]
    corps = aer.commentaire_du_jour(entrees, "2026-10-28T23:00:00Z")
    assert aer.MARQUEUR in corps
    assert "813" in corps
    assert "776" in corps
    assert "RECULE" in corps
    assert "#5081" in corps


def test_une_entree_sans_valeur_n_invente_pas_de_zero():
    entrees = [{
        "cle": "x", "issue": 1, "titre": "t", "commande": ["cmd"],
        "sens": "descend", "valeur": None, "erreur": "instrument muet",
        "reference": None, "verdict": "PREMIERE MESURE",
    }]
    corps = aer.commentaire_du_jour(entrees, "2026-10-28T23:00:00Z")
    assert "INSTRUMENT ILLEGIBLE" in corps
    assert "| 0 |" not in corps


# --- la fraicheur de la publication ------------------------------------------

def _corps(valeur):
    return (f"<!-- {aer.MARQUEUR} -->\n\n"
            "| entree | issue | valeur | reference (7 j) | sens | verdict |\n"
            "|---|---|---:|---:|---|---|\n"
            f"| `padding-nommage` | #5081 | {valeur} | 776 (2026-10-21) | "
            "descend | RECULE |\n")


def test_sans_commentaire_precedent_on_publie():
    due, motif = aer.due_pour_publier(None, [], aer.dt.datetime.now())
    assert due is True
    assert "premiere" in motif


def test_un_commentaire_de_la_journee_et_une_valeur_inchangee_ne_republie_pas():
    """Deux passages du meme cycle ne commentent pas deux fois."""
    now = dt.datetime.now(dt.UTC)
    dernier = {"created_at": (now - dt.timedelta(hours=3)).strftime(
        "%Y-%m-%dT%H:%M:%SZ"), "body": _corps(813.0)}
    entrees = [{"cle": "padding-nommage", "issue": 5081, "valeur": 813.0}]
    due, _motif = aer.due_pour_publier(dernier, entrees, now)
    assert due is False


def test_une_valeur_changee_oblige_a_republier():
    now = dt.datetime.now(dt.UTC)
    dernier = {"created_at": (now - dt.timedelta(hours=3)).strftime(
        "%Y-%m-%dT%H:%M:%SZ"), "body": _corps(813.0)}
    entrees = [{"cle": "padding-nommage", "issue": 5081, "valeur": 812.0}]
    due, motif = aer.due_pour_publier(dernier, entrees, now)
    assert due is True
    assert "changee" in motif


def test_un_commentaire_vexe_d_un_jour_se_rafreshit():
    """Le mandat veut le verdict lisible dans le cycle qui l'observe : un
    registre qui ne se republie que tous les sept jours masquerait un
    `RECULE` pendant une semaine."""
    now = dt.datetime.now(dt.UTC)
    dernier = {"created_at": (now - dt.timedelta(days=1, hours=1)).strftime(
        "%Y-%m-%dT%H:%M:%SZ"), "body": _corps(813.0)}
    entrees = [{"cle": "padding-nommage", "issue": 5081, "valeur": 813.0}]
    due, motif = aer.due_pour_publier(dernier, entrees, now)
    assert due is True
    assert "vieux" in motif


# --- le registre -------------------------------------------------------------

def test_le_registre_a_des_instruments_reels():
    """Chaque entree porte une commande et une extraction : l'issue demande
    « une commande, et la valeur que cette commande rend »."""
    for e in aer.REGISTRE:
        assert e.commande, e.cle
        assert e.extraction[0] in ("chemin", "lignes", "somme_listes",
                                   "age_jours"), e.cle
        assert e.sens in ("descend", "ascend"), e.cle
        assert e.issue > 0


def test_les_instruments_du_registre_existent_dans_le_depot():
    """L'instrument de chaque entree existe dans le depot.

    Le test doit porter sur l'ENTREE, pas sur le fait que le premier mot
    de la commande soit litteralement « python » : le registre y met
    `sys.executable` (un chemin absolu), donc la condition n'etait jamais
    vraie et le corps du test ne s'executait pas — un test qui passe sans
    rien verifier.
    """
    for e in aer.REGISTRE:
        if pathlib.Path(str(e.commande[0])).name.startswith("python"):
            assert len(e.commande) > 1, f"{e.cle} : commande sans script"
            chemin = pathlib.Path(str(e.commande[1]))
            if not chemin.is_absolute():
                chemin = aer.RACINE / chemin
            assert chemin.exists(), f"{e.cle} : {chemin} introuvable"


def test_l_escalier_compte_les_carnets_et_non_les_fichiers():
    """La cible de l'escalier est en CARNETS : l'instrument ne doit pas
    compter un README de plus comme une marche de l'escalier."""
    e = entree("dynamics-escalier")
    assert e.extraction == ("lignes", ".ipynb"), e.extraction
    assert ".ipynb" in e.note


def test_la_reference_du_padding_est_celle_de_l_issue():
    """La reference du padding est REBASEE sur l'instrument courant.

    Elle porte l'identite de l'instrument qui l'a produite : sans elle, une
    reference n'est pas comparable a la mesure du jour (cf
    `comparables`), et c'est ce qui produisait le verdict « AVANCE »
    fabrique sur l'entree « padding et nommage »."""
    e = entree("padding-nommage")
    assert e.reference.source.startswith("issue #23175")
    assert e.reference.mesure_le == "2026-12-31"
    assert e.reference.valeur == PADDING_REFERENCE_REBASE
    # Les rebasages qui changent la grandeur (4e, 6e, 8e, 9e, 10e, 11e, 12e
    # et 17e) : les points d'avant chaque correctif restent dans la serie,
    # ils ne servent plus de reference.
    assert e.reference.valeur not in {39.0, 40.0, 26.0, 21.0, 46.0, 28.0,
                                      5.0, 0.0}
    assert {r.valeur for r in e.historique} >= {
        26.0, 39.0, 40.0, 27.0, 25.0, 21.0, 46.0, 28.0, 5.0, 0.0}
    # Et la reference rebasee est comparable a l'instrument courant : par le
    # sha, par la SOURCE du script ou par la date -- quel que soit le chemin
    # que la fusion laissera (une fusion en squash reecrit le sha sans
    # toucher au contenu, c'est le cas qui rendait la comparaison morte).
    assert aer.reference_comparable(
        e.commande, aer.identite_instrument(e.commande), e.reference)
    # Elle declare l'EMPREINTE de son instrument, et c'est celle de
    # l'instrument de l'arbre courant. Sur `main`, le sha de branche
    # n'existera plus, et la voie de la date ne tient que si le squash tombe
    # le jour de la mesure (mesure du 2026-11-29, revue de #29127) :
    # l'empreinte est la voie qui tient dans tous les cas, a condition
    # d'etre celle du code que la fusion posera.
    assert e.reference.empreinte, "la reference ne declare pas d empreinte"
    assert e.reference.empreinte == aer.empreinte_du_script(
        aer.identite_instrument(e.commande))


def test_le_cliquet_lit_l_etat_des_verdicts():
    """Le cliquet du budget (#23174) lit l'etat ecrit par l'organe : un
    etat absent ne retient rien (fail-OPEN)."""
    etat = aer.lire_etat(str(pathlib.Path("C:/nonexistent/etat.json")))
    assert etat == {}


# --- la reference lue dans le commentaire publie -----------------------------

def _commentaire(valeur, reference, date):
    return (f"<!-- {aer.MARQUEUR} -->\n\n"
            "| entree | issue | valeur | reference (7 j) | sens | verdict |\n"
            "|---|---|---:|---:|---|---|\n"
            f"| `padding-nommage` | #5081 | {valeur} | {reference} | descend "
            "| RECULE |\n")


def test_la_reference_est_la_publication_dotee_de_sept_jours(monkeypatch):
    """La reference = la valeur portee par la publication la plus recente
    **dotee d'au moins sept jours**.

    Une publication declenchee par un CHANGEMENT de valeur peut dater de
    la veille : s'y fier daterait la reference d'un jour faux, et le
    verdict porterait sur 24 h au lieu de 7 jours.
    """
    commentaires = [
        {"created_at": "2026-10-21T20:00:00Z",
         "body": _commentaire(776, "— (pas de reference)", "2026-10-21")},
        {"created_at": "2026-10-28T20:00:00Z",
         "body": _commentaire(813, "776 (2026-10-21)", "2026-10-28")},
    ]
    monkeypatch.setattr(aer, "_commentaires_marques",
                        lambda issue: commentaires)
    now = dt.datetime(2026, 10, 28, 22, 0, tzinfo=dt.UTC)
    ref = aer.lire_reference(5081, "padding-nommage", now=now)
    assert ref is not None
    assert ref.valeur == 776.0
    assert ref.mesure_le == "2026-10-21"


def test_sans_sept_jours_d_historique_la_reference_est_absente(monkeypatch):
    """Tant qu'aucune publication n'a sept jours, la reference est ABSENTE.

    Le repli sur « la plus ancienne publication » remplacerait la
    reference de sept jours par une valeur de la veille : le verdict
    porterait alors sur un intervalle d'un jour au lieu de sept. L'appelant
    garde alors la reference de l'issue (la valeur mesuree il y a sept
    jours, publiee dans l'issue elle-meme).
    """
    commentaires = [
        {"created_at": "2026-10-27T20:00:00Z",
         "body": _commentaire(800, "— (pas de reference)", "2026-10-27")},
        {"created_at": "2026-10-28T20:00:00Z",
         "body": _commentaire(813, "800 (2026-10-27)", "2026-10-28")},
    ]
    monkeypatch.setattr(aer, "_commentaires_marques",
                        lambda issue: commentaires)
    now = dt.datetime(2026, 10, 28, 22, 0, tzinfo=dt.UTC)
    assert aer.lire_reference(5081, "padding-nommage", now=now) is None


def test_sans_commentaire_publie_la_reference_est_absente(monkeypatch):
    monkeypatch.setattr(aer, "_commentaires_marques", lambda issue: [])
    assert aer.lire_reference(5081, "padding-nommage") is None


def test_une_entree_absente_du_commentaire_n_a_pas_de_reference(monkeypatch):
    monkeypatch.setattr(aer, "_commentaires_marques",
                        lambda issue: [{"created_at": "2026-10-28T20:00:00Z",
                                        "body": _commentaire(813, "776", "2026-10-28")}])
    assert aer.lire_reference(5081, "autre-entree") is None


# --- la publication ----------------------------------------------------------

def test_la_publication_echoue_si_le_corpus_publie_est_trop_court(monkeypatch):
    """Un corps < 100 caracteres apres une publication depuis un fichier =
    le piege `-f body=@` a tire. La publication doit etre signalee KO."""
    import json as _json
    publie = f"<!-- {aer.MARQUEUR} -->\n@C:/tmp/f.md"
    monkeypatch.setattr(aer.subprocess, "run", lambda *a, **k: type(
        "R", (), {"returncode": 0,
                  "stdout": _json.dumps([{"body": publie}])})())
    assert aer._verifier_publication(5081, publie) is False


def test_la_publication_echoue_si_le_corpus_publie_est_un_payload_json(monkeypatch):
    """Le corps publie ne doit pas etre le PAYLOAD JSON complet passe
    comme corps : c'est le piege de transport, et il est long — la garde
    de longueur est structurellement aveugle a ce cas.

    Il ne porte pas le marqueur : la relecture, qui cherche le commentaire
    balise parmi les derniers commentaires, ne le trouve donc pas, et la
    publication est signalee KO."""
    import json as _json
    payload = _json.dumps({"body": "x" * 200})
    monkeypatch.setattr(aer.subprocess, "run", lambda *a, **k: type(
        "R", (), {"returncode": 0,
                  "stdout": _json.dumps([{"body": payload}])})())
    assert aer._verifier_publication(5081, "x" * 200) is False


def test_la_publication_reussit_si_le_corpus_publie_est_le_bon(monkeypatch):
    import json as _json
    corps = f"<!-- {aer.MARQUEUR} -->\n" + "x" * 200
    monkeypatch.setattr(aer.subprocess, "run", lambda *a, **k: type(
        "R", (), {"returncode": 0,
                  "stdout": _json.dumps([{"body": corps}])})())
    assert aer._verifier_publication(5081, corps) is True


def test_un_commentaire_tiers_intercale_ne_provoque_pas_de_faux_echec(monkeypatch):
    """Le fil de l'issue est actif et plusieurs lanes y ecrivent : un
    commentaire tiers peut arriver ENTRE le POST et la relecture.

    Lire « le dernier commentaire de l'issue » produirait alors un faux
    echec — et le cliquet avancerait sur une publication reelle mais non
    verifiee. La relecture cherche le commentaire BALISE parmi les
    derniers."""
    import json as _json
    corps = f"<!-- {aer.MARQUEUR} -->\n" + "x" * 200
    tiers = "commentaire d'une autre lane, sans marqueur"
    monkeypatch.setattr(aer.subprocess, "run", lambda *a, **k: type(
        "R", (), {"returncode": 0,
                  "stdout": _json.dumps([{"body": corps},
                                          {"body": tiers}])})())
    assert aer._verifier_publication(5081, corps) is True


# --- la pagination (defauts de la relecture du 2026-10-29) -------------------

def test_les_pages_du_fil_sont_collectees_et_non_une_seule(monkeypatch):
    """`gh api --paginate` CONCATENE les pages : une page JSON par page de
    reponse.

    Un `json.loads` de la sortie entiere echoue des la deuxieme page, et
    l'except rendait `[]` en silence : les references historiques
    disparaissaient, et la detection de premiere publication etait
    reactivee a chaque cycle.

    Deux pages, dont une seule porte le marqueur : le commentaire
    balise de la deuxieme page doit etre trouve, et le commentaire sans
    marqueur de la premiere ne doit rien contribuer."""
    import json as _json
    page1 = _json.dumps([{"created_at": "2026-10-20T10:00:00Z",
                          "body": "commentaire de fond, sans marqueur"}])
    page2 = _json.dumps([{"created_at": "2026-10-21T10:00:00Z",
                          "body": f"<!-- {aer.MARQUEUR} -->\n"
                                  + "x" * 200}])
    vus = {}

    def _run(cmd, **k):
        vus["cmd"] = cmd
        return type("R", (), {"returncode": 0,
                              "stdout": page1 + "\n" + page2 + "\n"})()

    monkeypatch.setattr(aer.subprocess, "run", _run)
    trouves = aer._commentaires_marques(5081)
    assert len(trouves) == 1, trouves
    assert aer.MARQUEUR in trouves[0]["body"]
    assert "--paginate" in vus["cmd"], "la lecture doit paginer"


def test_une_publication_au_dela_de_la_premiere_page_est_relu(monkeypatch):
    """Une issue de plus de trente commentaires porte notre publication
    RECENTE au-dela de la premiere page.

    `.[-10:]` sans `--paginate` selectionnait les dix derniers elements
    de la PREMIERE page : notre publication n'y etait pas, et une
    publication reelle etait declaree en echec.

    La relecture paginee doit trouver la publication, qu'elle soit
    precedee de trente commentaires anciens sans notre corps.

    Le temoin est **discriminant** : on verifie que la commande reellement
    emise PAGINE, et pas seulement le verdict. Une relecture qui rend
    `True` parce qu'elle n'a rien su lire (repli fail-open) passerait
    sinon ce test sans avoir rien verifie."""
    import json as _json
    corps = f"<!-- {aer.MARQUEUR} -->\n" + "x" * 200
    anciens = [{"created_at": "2026-10-20T10:00:00Z",
                 "body": f"commentaire ancien {i}"} for i in range(30)]
    # page 1 : les trente anciens ; page 2 : notre publication
    page1 = _json.dumps(anciens)
    page2 = _json.dumps([{"created_at": "2026-10-29T10:00:00Z", "body": corps}])
    vus = []

    def _run(cmd, **k):
        vus.append(cmd)
        return type("R", (), {"returncode": 0,
                              "stdout": page1 + "\n" + page2 + "\n"})()

    monkeypatch.setattr(aer.subprocess, "run", _run)
    assert aer._verifier_publication(5081, corps) is True
    assert vus, "la relecture doit avoir interroge l'API"
    assert "--paginate" in vus[0], f"la relecture doit paginer : {vus[0]}"


def test_la_publication_est_relue_par_son_identifiant_exact(monkeypatch):
    """Quand le POST a rendu l'URL du commentaire, la relecture vise CE
    commentaire : elle ne depend plus du volume de commentaires de
    l'issue, ni d'un commentaire tiers intercale."""
    import json as _json
    corps = f"<!-- {aer.MARQUEUR} -->\n" + "x" * 200
    vus = {}

    def _run(cmd, **k):
        vus["cmd"] = cmd
        return type("R", (), {"returncode": 0,
                              "stdout": _json.dumps([{"body": corps}])})()

    monkeypatch.setattr(aer.subprocess, "run", _run)
    assert aer._verifier_publication(5081, corps, 6480453395) is True
    assert "issues/comments/6480453395" in " ".join(vus["cmd"]), vus["cmd"]


def test_l_identifiant_du_commentaire_publie_est_lu_dans_la_sortie_du_post():
    """`gh issue comment` rend l'URL du commentaire cree : elle porte son
    identifiant, qui permet la relecture exacte."""
    sortie = "https://github.com/jsboige/CoursIA/issues/5081#issuecomment-6480453395\n"
    assert aer._identifiant_commentaire(sortie) == 6480453395
    assert aer._identifiant_commentaire("") is None
    assert aer._identifiant_commentaire("pas une URL") is None


def test_le_post_publie_puis_relu_par_son_identifiant(monkeypatch):
    """Le cycle complet : le POST rend une URL, la relecture vise le
    commentaire designe. Aucun second parcours du fil n'est necessaire."""
    corps = f"<!-- {aer.MARQUEUR} -->\n" + "x" * 200
    import json as _json
    appels = []

    def _run(cmd, **k):
        appels.append(cmd)
        if cmd[1] == "issue":
            return type("R", (), {
                "returncode": 0,
                "stdout": "https://github.com/jsboige/CoursIA/issues/5081"
                          "#issuecomment-6480453395\n"})()
        return type("R", (), {"returncode": 0,
                              "stdout": _json.dumps([{"body": corps}])})()

    monkeypatch.setattr(aer, "_token_gh", lambda: "jeton")
    monkeypatch.setattr(aer.subprocess, "run", _run)
    assert aer.publier(5081, corps) is True
    relire = [c for c in appels if "issues/comments/" in " ".join(c)]
    assert relire, "la relecture doit viser le commentaire par son identifiant"


def test_publier_refuse_une_identite_non_verifiee(monkeypatch):
    """Sans jeton resolvable ET sans compte actif verifie, l'organe ne
    publie pas.

    Le trousseau `gh` de la machine est partage et le compte actif
    bascule : une ecriture faite sous une identite non verifiee n'est pas
    levable par le coordinateur. Aucune ecriture ne doit partir."""
    monkeypatch.setattr(aer, "_token_gh", lambda: "")
    monkeypatch.setattr(aer, "_compte_actif_gh", lambda: "autre-compte")
    appels = []

    def _run(cmd, **k):
        appels.append(cmd)
        return type("R", (), {"returncode": 0, "stdout": "", "stderr": ""})()

    monkeypatch.setattr(aer.subprocess, "run", _run)
    assert aer.publier(5081, "x" * 200) is False
    assert appels == [], "aucune ecriture ne doit partir"


def test_le_payload_de_publication_est_un_fichier_temporaire(monkeypatch):
    """Le payload est un fichier TEMPORAIRE : un nom fixe laisse des debris
    quand `TEMP` est absent (Linux), et se fait ecraser par une execution
    concurrente (organe cron + relance manuelle) entre l'ecriture et le
    POST."""
    monkeypatch.setattr(aer, "_token_gh", lambda: "jeton")
    vus = {}

    def _run(cmd, **k):
        if "--body-file" in cmd:
            chemin = cmd[cmd.index("--body-file") + 1]
            vus["chemin"] = chemin
            vus["corps"] = pathlib.Path(chemin).read_text(encoding="utf-8")
        return type("R", (), {"returncode": 0, "stdout": "[]",
                              "stderr": ""})()

    monkeypatch.setattr(aer.subprocess, "run", _run)
    aer.publier(5081, "x" * 200)
    assert vus["corps"] == "x" * 200
    assert not pathlib.Path(vus["chemin"]).exists(), \
        "le fichier temporaire doit etre retire"
    assert vus["chemin"] != "anti_entropy_comment.md"


def test_un_dry_run_n_ecrit_pas_l_etat(monkeypatch, tmp_path):
    """Un dry-run qui ecrit l'etat a un effet de bord mesurable : l'etat
    est l'ENTREE du cliquet du budget (#23174). L'ecrire, c'est activer
    ou desactiver la retenue — sans que le lecteur sache qu'il a agi.
    """
    cible = tmp_path / "etat.json"
    monkeypatch.setenv(aer.ENV_ETAT, str(cible))

    mesure = [{"cle": "padding-nommage", "issue": 5081, "titre": "t",
               "commande": ["cmd"], "sens": "descend", "valeur": 813.0,
               "erreur": "", "reference": None, "verdict": "RECULE"}]
    monkeypatch.setattr(aer, "mesurer_tout",
                        lambda issue_filtre=None, now=None, revision=None: mesure)
    monkeypatch.setattr(aer, "dernier_commentaire_issue", lambda issue: None)
    publie = []

    def _publier(issue, corps, dry_run=False):
        publie.append((issue, dry_run))
        return True

    monkeypatch.setattr(aer, "publier", _publier)

    aer.main(["--dry-run"])
    assert not cible.exists(), "le dry-run a ecrit l'etat du cliquet"

    aer.main([])
    assert cible.exists(), "le run reel n'a pas ecrit l'etat du cliquet"
    assert publie == [(5081, True), (5081, False)], publie


def test_un_echec_de_publication_sort_en_echec(monkeypatch, tmp_path):
    """Une publication qui echoue doit SORTIR en echec, pas en 0 muet.

    La reference se lit dans les commentaires PUBLIES : une publication qui
    echoue sans bruit fait perdre la fenetre de sept jours, et le verdict
    se fige sur une premiere mesure. L'etat reste ecrit — le verdict est
    mesure, independamment de la publication — mais le code de sortie le dit.
    """
    cible = tmp_path / "etat.json"
    monkeypatch.setenv(aer.ENV_ETAT, str(cible))

    mesure = [{"cle": "padding-nommage", "issue": 5081, "titre": "t",
               "commande": ["cmd"], "sens": "descend", "valeur": 813.0,
               "erreur": "", "reference": None, "verdict": "RECULE"}]
    monkeypatch.setattr(aer, "mesurer_tout",
                        lambda issue_filtre=None, now=None, revision=None: mesure)
    monkeypatch.setattr(aer, "dernier_commentaire_issue", lambda issue: None)
    monkeypatch.setattr(aer, "publier",
                        lambda issue, corps, dry_run=False: False)

    rc = aer.main([])
    assert rc == 1, "un echec de publication doit sortir en 1"
    assert cible.exists(), "le verdict est mesure : l'etat reste ecrit"


def test_un_dry_run_ne_signale_pas_d_echec(monkeypatch, tmp_path):
    """Le dry-run ne publie rien PAR CONSTRUCTION : il ne doit donc pas
    sortir en echec."""
    cible = tmp_path / "etat.json"
    monkeypatch.setenv(aer.ENV_ETAT, str(cible))

    mesure = [{"cle": "padding-nommage", "issue": 5081, "titre": "t",
               "commande": ["cmd"], "sens": "descend", "valeur": 813.0,
               "erreur": "", "reference": None, "verdict": "RECULE"}]
    monkeypatch.setattr(aer, "mesurer_tout",
                        lambda issue_filtre=None, now=None, revision=None: mesure)
    monkeypatch.setattr(aer, "dernier_commentaire_issue", lambda issue: None)
    monkeypatch.setattr(aer, "publier",
                        lambda issue, corps, dry_run=False: False)

    assert aer.main(["--dry-run"]) == 0


# --- l'identite de l'instrument ----------------------------------------------
#
# Une valeur n'est comparable a une autre que si le MEME instrument les a
# produites. Or un instrument change : #23193 (d818b008b) a corrige
# `inventory_notebook_names.py`, et sur le meme arbre l'ancien instrument
# rend 776 la ou le nouveau rend 44. Comparer les deux, c'est fabriquer un
# verdict qui ne dit rien du depot -- et le verdict fabrique s'ouvre a
# contresens dans le cliquet du budget de creation (#23174).

def test_l_identite_de_l_instrument_suit_le_sha_du_script(monkeypatch):
    """Un instrument qui est un script du depot est identifie par le sha du
    dernier commit qui a touche ce script : c'est la grandeur qui change
    quand l'instrument change."""
    def faux_run(cmd, timeout=600):
        if "log" in cmd and "inventory_notebook_names.py" in " ".join(cmd):
            return 0, INSTRUMENT_PADDING.rsplit("@", 1)[1] + "\n", ""
        return 1, "", ""
    monkeypatch.setattr(aer, "_run", faux_run)
    identite = aer.identite_instrument(
        ("python", "scripts/notebook_tools/inventory_notebook_names.py",
         "--json", "--base", "origin/main"))
    assert identite == INSTRUMENT_PADDING


def test_une_commande_git_a_une_identite_stable(monkeypatch):
    """Un instrument built-in de git n'a pas de version : son identite est
    la commande, et elle est la meme d'une publication a l'autre."""
    monkeypatch.setattr(aer, "_run", lambda cmd, timeout=600: (1, "", ""))
    commande = ("git", "ls-tree", "-r", "--name-only", "origin/main", "--",
                "MyIA.AI.Notebooks/GameTheory/Dynamics/")
    assert aer.identite_instrument(commande) == aer.identite_instrument(commande)
    assert aer.identite_instrument(commande).startswith("git:git ")


def test_une_identite_inconnue_ne_vaut_pas_comparabilite():
    """On ne presume jamais la comparabilite : une identite inconnue n'est
    pas une identite."""
    assert aer.comparables("a@1", "a@1") is True
    assert aer.comparables("a@1", "a@2") is False
    assert aer.comparables("", "a@1") is False
    assert aer.comparables("a@1", "") is False
    assert aer.comparables("", "") is False


def test_l_identite_de_l_instrument_est_inconnue_si_le_sha_ne_se_lit_pas(monkeypatch):
    monkeypatch.setattr(aer, "_run", lambda cmd, timeout=600: (1, "", ""))
    assert aer.identite_instrument(
        ("python", "scripts/notebook_tools/inventory_notebook_names.py")) == ""


def test_une_reference_transverse_est_refusee(monkeypatch):
    """La reference produite par un autre instrument n'est pas comparee :
    le verdict est `INSTRUMENT ILLEGIBLE`, et le motif est nomme."""
    e = aer.Entree(cle="x", issue=1, titre="t",
                   commande=("python", "scripts/notebook_tools/o.py"),
                   extraction=("lignes",), sens="descend", cible=0.0,
                   reference=aer.Reference(776.0, "2026-10-21", "issue #1",
                                          instrument="scripts/notebook_tools/o.py@ancien"))
    monkeypatch.setattr(aer, "mesurer",
                        lambda entree, maintenant=None: (44.0, "", ""))
    monkeypatch.setattr(aer, "identite_instrument",
                        lambda commande: "scripts/notebook_tools/o.py@nouveau")
    monkeypatch.setattr(
        aer, "lire_reference",
        lambda issue, cle, now=None: aer.Reference(776.0, "2026-10-21",
                                                    "commentaire publie",
                                                    instrument="scripts/notebook_tools/o.py@ancien"))
    monkeypatch.setattr(aer, "points_publies", lambda *a, **k: [])
    out = aer.mesurer_tout(registre=(e,))[0]
    assert out["verdict"] == "INSTRUMENT ILLEGIBLE"
    assert "transverse" in out["non_comparable"]
    assert out["reference"] is None


def test_une_reference_du_meme_instrument_est_comparee(monkeypatch):
    """Meme instrument des deux cotes : la comparaison a lieu, et elle rend
    ce qu'elle rend (ici STAGNE, la valeur du jour valant la reference)."""
    e = aer.Entree(cle="x", issue=1, titre="t",
                   commande=("python", "scripts/notebook_tools/o.py"),
                   extraction=("lignes",), sens="descend", cible=0.0,
                   reference=aer.Reference(44.0, "2026-10-30", "issue #1",
                                          instrument="scripts/notebook_tools/o.py@meme"))
    monkeypatch.setattr(aer, "mesurer",
                        lambda entree, maintenant=None: (44.0, "", ""))
    monkeypatch.setattr(aer, "identite_instrument",
                        lambda commande: "scripts/notebook_tools/o.py@meme")
    monkeypatch.setattr(aer, "lire_reference", lambda issue, cle, now=None: None)
    monkeypatch.setattr(aer, "points_publies", lambda *a, **k: [])
    out = aer.mesurer_tout(registre=(e,))[0]
    assert out["verdict"] == "STAGNE"
    assert out["non_comparable"] == ""
    assert out["reference"]["valeur"] == 44.0


def test_le_commentaire_publie_porte_l_identite_de_l_instrument():
    """La publication porte l'identite : c'est elle qui rendra la
    reference relisible, avec la valeur, dans sept jours."""
    e = {"cle": "padding-nommage", "issue": 5081, "titre": "Padding",
         "valeur": 44.0,
         "reference": {"valeur": 44.0, "mesure_le": "2026-10-30"},
         "sens": "descend", "cible": 0.0, "verdict": "STAGNE",
         "instrument": INSTRUMENT_PADDING,
         "commande": ("python", "scripts/notebook_tools/inventory_notebook_names.py")}
    corps = aer.commentaire_du_jour([e], "2026-10-31T00:00:00Z")
    assert "| instrument |" in corps
    assert INSTRUMENT_PADDING in corps


def test_l_identite_se_relit_dans_un_commentaire_publie():
    """Une publication qui porte la colonne se relit ; une publication
    ancienne (detail seul, script) ne donne PAS d'identite — le sha du
    script n'y est pas, et on ne presume pas qu'il n'a pas change."""
    corps = ("<!-- ANTI-ENTROPY-REGISTER -->\n\n"
             "| entree | issue | valeur | reference (7 j) | sens | verdict | instrument |\n"
             "|---|---|---:|---:|---|---|---|\n"
             f"| `padding-nommage` | #5081 | 44 | 44 (2026-10-30) | descend "
             f"| STAGNE | {INSTRUMENT_PADDING} |\n")
    assert aer.identite_du_commentaire(corps, "padding-nommage") == INSTRUMENT_PADDING

    ancien = ("<!-- ANTI-ENTROPY-REGISTER -->\n\n"
              "| entree | issue | valeur | reference (7 j) | sens | verdict |\n"
              "|---|---|---:|---:|---|---|\n"
              "| `padding-nommage` | #5081 | 44 | 776 (2026-10-21) | descend "
              "| RECULE |\n"
              "\n- `padding-nommage` (#5081) — Padding : `python "
              "scripts/notebook_tools/inventory_notebook_names.py --json`\n")
    assert aer.identite_du_commentaire(ancien, "padding-nommage") == ""


def test_une_publication_ancienne_a_commande_git_garde_son_identite():
    """Une commande git n'a pas de version : l'identite se relit dans le
    detail, et la comparaison transverse reste impossible a creer."""
    ancien = ("<!-- ANTI-ENTROPY-REGISTER -->\n\n"
              "- `catalogue-fraicheur` (#5081) — Catalogue : `git log -1 "
              "--format=%ct --grep scheduled auto-regenerate origin/main`\n")
    identite = aer.identite_du_commentaire(ancien, "catalogue-fraicheur")
    assert identite.startswith("git:git log -1")


# --- l'arbre mesure ----------------------------------------------------------
#
# L'ancien instrument `inventory_notebook_names.py --base origin/main` prenait sa
# LISTE de carnets dans la revision nommee (`git ls-tree`) et lisait le
# CONTENU de chaque carnet dans l'ARBRE LOCAL (`open(path)`). Les deux ne
# concordent que si l'arbre local porte le meme contenu que la revision,
# dans le rayon que l'instrument lit.
#
# Mesure du 2026-10-31, meme `origin/main` (6135a06), meme instrument
# (d818b008b), deux checkouts : 38 sur le checkout aligne, 44 sur le clone
# principal en retard (d9aee247). L'ecart est exactement la serie Wavelet
# renommee par 6135a06. Sans garde, la valeur publiee decrirait un melange
# de deux arbres, et le verdict vaudrait pour aucun des deux.
# L'inventaire actuel lit aussi les contenus dans la revision ; le garde
# reste necessaire aux instruments qui lisent le checkout.

def _run_avec_divergence(divergents):
    """Un `_run` qui repond a la seule question posee par le garde :
    quels fichiers divergent entre la revision nommee et l'arbre local."""
    def faux_run(cmd, timeout=600):
        args = [str(m) for m in cmd]
        if args[:2] == ["git", "diff"]:
            return 0, "".join(f + chr(10) for f in divergents), ""
        return 1, "", ""
    return faux_run


def test_le_garde_refuse_un_arbre_local_divergent(monkeypatch):
    monkeypatch.setattr(aer, "_run", _run_avec_divergence(
        ["MyIA.AI.Notebooks/ML/DataScienceWithAgents/04b-Wavelet-Scattering/"
         "WS-00a-Ondelettes-1D-from-scratch-Python.ipynb"]))
    aligne, motif = aer.arbre_aligne(
        ("python", "scripts/notebook_tools/inventory_notebook_names.py",
         "--json", "--base", "origin/main"),
        "MyIA.AI.Notebooks")
    assert aligne is False
    # Le motif nomme les deux arbres et le fichier divergent : un refus
    # sans motif se lit comme une panne.
    assert "origin/main" in motif
    assert "WS-00a-Ondelettes-1D-from-scratch-Python.ipynb" in motif


def test_le_garde_accepte_un_arbre_local_aligne(monkeypatch):
    monkeypatch.setattr(aer, "_run", _run_avec_divergence([]))
    aligne, motif = aer.arbre_aligne(
        ("python", "scripts/notebook_tools/inventory_notebook_names.py",
         "--json", "--base", "origin/main"),
        "MyIA.AI.Notebooks")
    assert aligne is True
    assert "meme contenu" in motif


def test_le_garde_ignore_les_gitlinks_mais_refuse_un_fichier_divergent(monkeypatch):
    """Les gitlinks sont hors du contenu lu par ls-tree -r/cat-file de la racine.

    Le test injecte les reponses des commandes git : un gitlink mode 160000
    est ignore, mais un fichier ordinaire divergent garde le refus.
    """
    gitlink = "MyIA.AI.Notebooks/SymbolicAI/Argument_Analysis/Argumentum"
    notebook = "MyIA.AI.Notebooks/ML/Example.ipynb"
    appels = []

    def faux_run(cmd, timeout=600):
        args = [str(m) for m in cmd]
        appels.append(args)
        if args[:2] == ["git", "diff"]:
            return 0, gitlink + chr(10) + notebook + chr(10), ""
        if args[:2] == ["git", "ls-tree"]:
            chemin = args[-1]
            if chemin == gitlink:
                return 0, f"160000 commit abcdef1234567890\t{gitlink}" + chr(10), ""
            if chemin == notebook:
                return 0, f"100644 blob abcdef1234567890\t{notebook}" + chr(10), ""
        return 1, "", "unexpected git command"

    monkeypatch.setattr(aer, "_run", faux_run)
    aligne, motif = aer.arbre_aligne(
        ("python", "scripts/notebook_tools/inventory_notebook_names.py",
         "--json", "--base", "origin/main"),
        "MyIA.AI.Notebooks")
    assert aligne is False
    assert "Example.ipynb" in motif
    assert gitlink in [args[-1] for args in appels if args[:2] == ["git", "ls-tree"]]


def test_un_instrument_sans_rayon_declared_est_toujours_aligne(monkeypatch):
    """Un instrument qui ne lit que la revision qu'il nomme (un builtin git
    comme `git ls-tree`) declare un rayon vide : il n'y a rien a verifier.
    Et un instrument qui ne nomme aucune revision non plus."""
    monkeypatch.setattr(aer, "_run", lambda cmd, timeout=600: (1, "", ""))
    aligne, motif = aer.arbre_aligne(
        ("git", "ls-tree", "-r", "--name-only", "origin/main", "--", "x/"), "")
    assert aligne is True
    assert motif == ""
    aligne, motif = aer.arbre_aligne(
        ("python", "scripts/notebook_tools/o.py"), "MyIA.AI.Notebooks")
    assert aligne is True
    assert motif == ""


def test_la_mesure_est_refusee_quand_l_arbre_local_divergente(monkeypatch):
    """La mesure refusee ne porte PAS de verdict de comparaison : elle
    porte `INSTRUMENT ILLEGIBLE` et le motif de l refus."""
    e = aer.Entree(cle="x", issue=1, titre="t",
                   commande=("python", "scripts/notebook_tools/o.py",
                             "--base", "origin/main"),
                   extraction=("lignes",), sens="descend", cible=0.0,
                   reference=aer.Reference(38.0, "2026-10-31", "issue #1",
                                          instrument="scripts/notebook_tools/o.py@meme"),
                   arbre="MyIA.AI.Notebooks")
    monkeypatch.setattr(aer, "mesurer",
                        lambda entree, maintenant=None: (44.0, "", ""))
    monkeypatch.setattr(aer, "identite_instrument",
                        lambda commande: "scripts/notebook_tools/o.py@meme")
    monkeypatch.setattr(aer, "lire_reference",
                        lambda issue, cle, now=None: None)
    monkeypatch.setattr(aer, "_run", _run_avec_divergence(
        ["MyIA.AI.Notebooks/ML/WS-00a-Ondelettes-1D-from-scratch-Python.ipynb"]))
    monkeypatch.setattr(aer, "points_publies", lambda *a, **k: [])
    out = aer.mesurer_tout(registre=(e,))[0]
    assert out["verdict"] == "INSTRUMENT ILLEGIBLE"
    assert "mesure refusee" in out["non_comparable"]
    # La reference de repli n'est pas non plus appliquee : elle decrirait
    # l'arbre nomme, pas l'arbre mesure.
    assert out["reference"] is None


def test_le_rayon_de_lecture_est_declare_par_l_entree():
    """Le rayon est une propriete de l'entree : c'est lui qui dit quel
    contenu l'instrument lit dans l'arbre local."""
    e = entree("padding-nommage")
    assert e.arbre == ""
    # Les deux autres instruments ne lisent que la revision qu'ils nomment.
    assert entree("catalogue-fraicheur").arbre == ""
    assert entree("dynamics-escalier").arbre == ""


def test_le_commentaire_nomme_l_arbre_mesure():
    """Le commentaire dit sur quel arbre la valeur a ete prise."""
    e = {"cle": "padding-nommage", "issue": 5081, "titre": "Padding",
         "valeur": 38.0, "reference": None,
         "sens": "descend", "cible": 0.0, "verdict": "PREMIERE MESURE",
         "instrument": INSTRUMENT_PADDING,
         "commande": ("python", "scripts/notebook_tools/inventory_notebook_names.py"),
         "alignement": "l arbre local porte le meme contenu que `origin/main` "
                       "sur `MyIA.AI.Notebooks`"}
    corps = aer.commentaire_du_jour([e], "2026-10-31T00:00:00Z")
    assert "arbre : l arbre local porte le meme contenu" in corps


# --- la fenetre de comparaison -----------------------------------------------
#
# Pendant la fenetre de rebasage, la reference n'est pas une PUBLICATION de
# sept jours : c'est la valeur mesuree le jour du rebasage. Le verdict
# porte alors sur un intervalle plus court. Un lecteur qui ne le voit pas
# lit « STAGNE » comme « le chantier n'a pas bouge depuis sept jours » --
# c'est precisement le faux « AVANCE » qu'on vient de corriger. Le
# marqueur est donc porte par la mesure, la publication ET l'etat ecrit.

def _entree_de_test():
    return aer.Entree(
        cle="x", issue=1, titre="t",
        commande=("python", "scripts/notebook_tools/o.py"),
        extraction=("lignes",), sens="descend", cible=0.0,
        reference=aer.Reference(38.0, "2026-10-31", "issue #1",
                               instrument="scripts/notebook_tools/o.py@meme"))


def test_la_fenetre_de_rebasage_est_suspendue(monkeypatch):
    """Sans publication de sept jours, la reference est celle du rebasage :
    la fenetre est SUSPENDUE, et le dit (motif et seuil de sept jours)."""
    e = _entree_de_test()
    monkeypatch.setattr(aer, "mesurer",
                        lambda entree, maintenant=None: (38.0, "", ""))
    monkeypatch.setattr(aer, "identite_instrument",
                        lambda commande: "scripts/notebook_tools/o.py@meme")
    monkeypatch.setattr(aer, "lire_reference",
                        lambda issue, cle, now=None: None)
    monkeypatch.setattr(aer, "points_publies", lambda *a, **k: [])
    out = aer.mesurer_tout(registre=(e,))[0]
    assert out["comparaison_suspendue"] is True
    assert "SUSPENDUE" in out["fenetre"]
    assert "2026-10-31" in out["fenetre"]
    assert "2026-11-07" in out["fenetre"]


def test_une_publication_de_sept_jours_ouvre_la_fenetre(monkeypatch):
    """Une reference venue d'une publication de sept jours : la fenetre est
    ACTIVE, rien n'est suspendu."""
    e = _entree_de_test()
    monkeypatch.setattr(aer, "mesurer",
                        lambda entree, maintenant=None: (30.0, "", ""))
    monkeypatch.setattr(aer, "identite_instrument",
                        lambda commande: "scripts/notebook_tools/o.py@meme")
    monkeypatch.setattr(
        aer, "lire_reference",
        lambda issue, cle, now=None: aer.Reference(
            38.0, "2026-10-24", "commentaire publie",
            instrument="scripts/notebook_tools/o.py@meme"))
    monkeypatch.setattr(aer, "points_publies", lambda *a, **k: [])
    out = aer.mesurer_tout(registre=(e,))[0]
    assert out["comparaison_suspendue"] is False
    assert "active" in out["fenetre"]


def test_le_commentaire_porte_la_fenetre(monkeypatch):
    """La publication dit si la comparaison est suspendue : le lecteur ne
    doit pas pouvoir lire « STAGNE » comme une mesure de sept jours."""
    e = _entree_de_test()
    monkeypatch.setattr(aer, "mesurer",
                        lambda entree, maintenant=None: (38.0, "", ""))
    monkeypatch.setattr(aer, "identite_instrument",
                        lambda commande: "scripts/notebook_tools/o.py@meme")
    monkeypatch.setattr(aer, "lire_reference",
                        lambda issue, cle, now=None: None)
    monkeypatch.setattr(aer, "points_publies", lambda *a, **k: [])
    out = aer.mesurer_tout(registre=(e,))[0]
    corps = aer.commentaire_du_jour([out], "2026-10-31T00:00:00Z")
    assert "SUSPENDUE" in corps
    assert "rebascage 2026-10-31" in corps


# --- la serie a instrument constant (le controle positif, VIF) ---------------
#
# Le controle positif exige par l'issue etait devenu MUET : il affirmait un
# `RECULE` ecrit en dur, sans jamais mesurer. Depuis le merge de #23193,
# l'instrument a change : la valeur du jour et la reference ne sont plus
# comparables, et le controle ne testait plus ce qu'il croyait tester.
#
# Ces tests exercent le controle sur la SERIE A INSTRUMENT CONSTANT : les
# points reels de l'entree, groupes par l'instrument qui les a produits.


def _entree_padding():
    return next(e for e in aer.REGISTRE if e.cle == "padding-nommage")


def test_le_controle_positif_rend_recule_sur_une_serie_reelle():
    """776 -> 813 -> 840 a instrument constant : RECULE.

    Ce sont les trois points REELS de l'entree (la reference inscrite dans
    l'issue, la publication balisee du 28/10, la mesure du 30/10), avec
    l'identite declaree de l'instrument qui les a produits. La tendance
    d'un groupe est le verdict entre sa premiere et sa derniere valeur,
    dans le sens de l'entree : le padding monte, donc il RECULE.
    """
    e = _entree_padding()
    groupes = aer.serie_par_instrument(
        e.commande, e.sens,
        [("2026-10-21", 776.0, "issue #23175", "instrument@avant-23193"),
         ("2026-10-28", 813.0, "publication du 28/10", "instrument@avant-23193"),
         ("2026-10-30", 840.0, "mesure du 30/10", "instrument@avant-23193")])
    assert len(groupes) == 1
    assert groupes[0]["tendance"] == "RECULE"
    assert [p["valeur"] for p in groupes[0]["points"]] == [776.0, 813.0, 840.0]


def test_la_serie_separe_les_instruments():
    """Deux instruments distincts donnent deux groupes : on ne les melange
    jamais, c'est precisement le defaut de #23193."""
    e = _entree_padding()
    groupes = aer.serie_par_instrument(
        e.commande, e.sens,
        [("2026-10-28", 813.0, "publication", "instrument@avant-23193"),
         ("2026-10-31", 38.0, "mesure du jour", "instrument@apres-23193")])
    assert len(groupes) == 2
    assert groupes[0]["tendance"] == "PREMIERE MESURE"
    assert groupes[1]["tendance"] == "PREMIERE MESURE"


def test_deux_mesures_du_meme_jour_ne_font_pas_une_tendance():
    """Une tendance se lit entre deux JOURS : deux publications du meme jour
    (a l'ocasion d'un evenement) ne sont pas un ecart de sept jours."""
    e = _entree_padding()
    groupes = aer.serie_par_instrument(
        e.commande, e.sens,
        [("2026-10-28T22:32:02Z", 0.08, "publication 1", "instrument@x"),
         ("2026-10-28T23:06:38Z", 0.1, "publication 2", "instrument@x")])
    assert groupes[0]["tendance"] == "SANS TENDANCE (mesures du meme jour)"


def test_un_point_sans_identite_est_laisse_de_cote(monkeypatch):
    """Un point dont l'identite ne peut pas etre etablie ne se compare a
    rien : il sort de la serie plutot que d'etre attribue au hasard."""
    monkeypatch.setattr(aer, "identite_instrument_a",
                        lambda commande, au: "")
    e = _entree_padding()
    groupes = aer.serie_par_instrument(
        e.commande, e.sens,
        [("2026-10-28", 813.0, "publication", ""),
         ("2026-10-31", 38.0, "mesure", "")])
    assert groupes == []


def test_les_points_historiques_declarent_leur_source():
    """Un point historique sans source est une valeur inventee."""
    e = _entree_padding()
    assert len(e.historique) >= 2
    for h in e.historique:
        assert h.source
        assert h.mesure_le


def _ancetre_de(sha_a: str, sha_b: str) -> bool:
    """`sha_a` est-il un ancetre de `sha_b` ? (`git merge-base`)"""
    rc, _, _ = aer._run(["git", "-C", str(aer.RACINE),
                          "merge-base", "--is-ancestor", sha_a, sha_b])
    return rc == 0


def test_l_identite_derivee_a_la_date_est_celle_des_points_declares():
    """L'identite declaree d'un point doit designer une version REELLE de
    l'instrument : celle qui l'a produit, ou l'une de ses ancetres.

    L'EGALITE stricte avec l'identite derivee a la date du point ne peut
    pas etre exigee : le jour se resout a sa FIN (`_borne_de`), donc
    l'identite derivee est la derniere version de l'instrument qui
    existait CE JOUR-LA, alors que l'identite declaree designe le
    PRODUISANT, qui peut etre plus ancien. Ce qui doit etre vrai, c'est
    que l'identite declaree est un ancetre de l'identite derivee — ou
    l'identite derivee elle-meme. Une identite declaree qui n'est pas
    un ancetre, ou qui porte un autre script, est un mensonge : c'est ce
    que le controle refuse.

    La derivation est epinglee a la FIN du jour du point (`T23:59:59`), la
    meme convention que `reference_comparable`. Sans cette epingle, git
    remplit l'heure manquante avec celle de l'horloge : une serie dont
    deux points tombent le meme jour a des heures differentes passait le
    matin et echouait le soir, sur le meme arbre et sans qu'aucune donnee
    ait bouge. Mesure : au 2026-10-31 la serie porte 38 (instrument
    `d818b008`, 20:42 la veille) puis 39 (instrument `6144b71e`, 05:18) ;
    derivee a `01:00` elle rend `d818b008`, donc 39 n'a plus d'ancetre et
    le controle rougit a tort. Epinglee a `23:59:59`, elle rend
    `6144b71e` et chaque point retrouve son producteur.

    Le test est ignore sur un clone superficiel : l'historique de
    l'instrument n'y existe pas, et une identite non etablie ne prouve
    rien (c'est le principe que l'organe applique partout ailleurs).
    """
    e = _entree_padding()
    for h in e.historique:
        derivee = aer.identite_instrument_a(e.commande, h.mesure_le + "T23:59:59")
        if not derivee:
            pytest.skip("historique de l'instrument indisponible "
                        "(clone superficiel)")
        script_declare, _, sha_declare = h.instrument.rpartition("@")
        script_derive, _, sha_derive = derivee.rpartition("@")
        assert script_declare == script_derive, (
            f"l identite declaree ({h.instrument}) ne porte pas le meme "
            f"instrument que l identite derivee au {h.mesure_le} ({derivee})")
        assert sha_declare == sha_derive or _ancetre_de(sha_declare, sha_derive), (
            f"l identite declaree ({h.instrument}) n'est ni l'identite "
            f"derivee au {h.mesure_le} ({derivee}) ni un ancetre de celle-ci")


def test_la_borne_du_jour_est_ecrite_a_la_fin_du_jour(monkeypatch):
    """Un jour se resout a sa FIN, jamais a l'heure de l'horloge.

    `git log --before=2026-10-31` lit la date SANS heure avec l'heure
    COURANTE du moment ou la commande est lancee : l'identite derivee
    d'un jour passe bougeait donc avec l'heure du jour. Un point declare
    par un instrument modifie PLUS TARD dans la journee se retrouvait
    alors posterieur a l'identite derivee, et le controle d'ANCETRE le
    lisait comme un mensonge -- alors que la mesure etait exacte. C'est
    ce que le job `Scripts Tests (CPU)` mesurait le 05/11 (CI a 01:27Z)
    sur le point du 2026-10-31 declare par l'instrument de 05:18.

    Le temoin est sur la COMMANDE, pas sur l'horloge : la borne porte
    la fin du jour. Le controle NEGATIF est le code d'avant -- il
    ecrivait `--before=2026-10-31` -- que ce temoin refuse.
    """
    captures = []

    def faux_run(cmd, timeout=600):
        captures.append(tuple(str(a) for a in cmd))
        return 1, "", ""

    monkeypatch.setattr(aer, "_run", faux_run)
    aer.identite_instrument_a(("python", "scripts/notebook_tools/o.py"),
                              "2026-10-31")
    bornes = [a for c in captures for a in c if a.startswith("--before=")]
    assert bornes, "aucune borne --before= dans la commande git de l'organe"
    assert bornes[0] == "--before=2026-10-31 23:59:59"


def test_une_date_qui_porte_deja_une_heure_n_est_pas_elargie():
    """L'appelant qui demande un INSTANT garde son instant."""
    assert aer._borne_de("2026-10-31") == "2026-10-31 23:59:59"
    assert aer._borne_de("2026-10-31T12:00:00Z") == "2026-10-31T12:00:00Z"


def test_l_identite_du_jour_vaut_la_version_de_la_fin_de_ce_jour():
    """L'identite derivee d'un jour vaut l'instrument de la FIN de ce jour.

    La borne est ecrite PAR LE TEST, avec la fin du jour : le resultat
    ne depend donc pas de l'heure a laquelle le test tourne. Sur un
    clone superficiel, l'historique n'existe pas : le test s'ignore,
    comme le test voisin.
    """
    e = _entree_padding()
    script = "scripts/notebook_tools/inventory_notebook_names.py"
    code, out, _ = aer._run(("git", "log", "-1", "--format=%H",
                             "--before=2026-10-31 23:59:59",
                             "origin/main", "--", script))
    if code != 0 or not out.strip():
        pytest.skip("historique de l'instrument indisponible "
                    "(clone superficiel)")
    derivee = aer.identite_instrument_a(e.commande, "2026-10-31")
    assert derivee == f"{script}@{out.strip()}"


def test_le_commentaire_publie_la_serie(monkeypatch):
    """La serie est PUBLIEE : c'est elle qui rend le controle positif lisible
    par un tiers, sans qu'il ait a rejouer la mesure."""
    e = aer.Entree(
        cle="x", issue=1, titre="t",
        commande=("python", "scripts/notebook_tools/o.py"),
        extraction=("lignes",), sens="descend", cible=0.0,
        historique=(aer.Reference(776.0, "2026-10-21", "issue #1",
                                  instrument="o.py@ancien"),))
    monkeypatch.setattr(aer, "mesurer",
                        lambda entree, maintenant=None: (840.0, "", ""))
    monkeypatch.setattr(aer, "identite_instrument",
                        lambda commande: "o.py@ancien")
    monkeypatch.setattr(aer, "points_publies", lambda *a, **k: [])
    monkeypatch.setattr(aer, "lire_reference",
                        lambda issue, cle, now=None: None)
    out = aer.mesurer_tout(registre=(e,))[0]
    corps = aer.commentaire_du_jour([out], "2026-10-31T00:00:00Z")
    assert "Serie a instrument constant" in corps
    assert "776" in corps and "840" in corps
    assert "**RECULE**" in corps


def test_la_mesure_refusee_n_entre_pas_dans_la_serie(monkeypatch):
    """Une mesure refusee (arbre divergent, instrument muet) ne decrit
    rien : elle n'entre pas dans la serie."""
    e = aer.Entree(
        cle="x", issue=1, titre="t",
        commande=("python", "scripts/notebook_tools/o.py"),
        extraction=("lignes",), sens="descend", cible=0.0,
        historique=(aer.Reference(776.0, "2026-10-21", "issue #1",
                                  instrument="o.py@ancien"),))
    monkeypatch.setattr(aer, "mesurer",
                        lambda entree, maintenant=None: (840.0, "", ""))
    monkeypatch.setattr(aer, "identite_instrument",
                        lambda commande: "o.py@ancien")
    monkeypatch.setattr(aer, "points_publies", lambda *a, **k: [])
    monkeypatch.setattr(aer, "lire_reference",
                        lambda issue, cle, now=None: None)
    monkeypatch.setattr(aer, "arbre_aligne",
                        lambda commande, rayon="": (False, "arbre divergent"))
    out = aer.mesurer_tout(registre=(e,))[0]
    for groupe in out["serie"]:
        for p in groupe["points"]:
            assert p["source"] != "mesure du jour"


def test_la_valeur_publiee_est_lue_dans_la_colonne_valeur():
    """La valeur d'une publication se lit dans la colonne `valeur` — pas
    dans la reference, ni dans le verdict."""
    corps = ("| `padding-nommage` | #5081 | 813 | 776 (2026-10-21) | "
             "descend | **RECULE** | `o.py@x` |")
    assert aer._valeur_publiee(corps, "padding-nommage") == 813.0
    assert aer._valeur_publiee(corps, "autre") is None
    assert aer._valeur_publiee("| `x` | #1 | — | — | descend | **STAGNE** |",
                               "x") is None


def test_l_instrument_reel_rend_encore_une_valeur():
    """Le controle est VIF : il mesure le VRAI instrument du depot.

    C'est le test qui aurait attrape un changement de la forme de la
    sortie de l'instrument (une cle renommee, un JSON restructure) : le
    couplage entre l'instrument et la specification d'extraction n'est
    verifie par aucun autre test.
    """
    e = _entree_padding()
    # `--base HEAD` plutot que `origin/main` : le test mesure l'ARBRE
    # LOCAL, qui existe toujours, et ne depend pas d'une reference
    # distante absente d'un clone CI.
    source = e.commande
    commande = tuple("HEAD" if i and source[i - 1] == "--base" else mot
                     for i, mot in enumerate(source))
    variante = aer.Entree(cle=e.cle, issue=e.issue, titre=e.titre,
                          commande=commande, extraction=e.extraction,
                          sens=e.sens, cible=e.cible, arbre=e.arbre)
    valeur, erreur, _ = aer.mesurer(variante)
    assert erreur == "", f"l instrument reel ne rend plus de valeur : {erreur}"
    assert valeur is not None and valeur >= 0


# ---------------------------------------------------------------------------
# Comparabilite par SOURCE, pas par sha (#24678)
# ---------------------------------------------------------------------------
#
# L'egalite des shas est un proxy de « meme instrument » qui se casse a
# chaque fusion en squash : la reference declaree avec le sha de sa branche
# n'est plus jamais comparable une fois mergee. Mesure du 2026-11-05 sur
# `main` : `padding-nommage` rendait `INSTRUMENT ILLEGIBLE` alors que
# l'instrument n'avait pas change de contenu, et le test du registre restait
# vert parce qu'il recopiait la meme identite que la donnee (faux vert).

def test_instrument_inchange_compare_la_source_pas_le_sha(monkeypatch):
    """Deux shas differents, meme CODE de script => meme instrument."""
    monkeypatch.setattr(aer, "_code_du_script",
                        lambda identite: {"a@1": "code-x", "a@2": "code-x",
                                          "a@3": "code-y"}.get(identite, ""))
    assert aer.instrument_inchange("a@2", "a@1") is True
    assert aer.instrument_inchange("a@3", "a@1") is False
    # Aucune presomption : un code illisible ne rend pas « comparable ».
    assert aer.instrument_inchange("a@9", "a@1") is False


# ---------------------------------------------------------------------------
# Comparabilite par CODE, pas par blob (#28257)
# ---------------------------------------------------------------------------
#
# Comparer les BLOBS rendait l'instrument change a chaque retouche de
# commentaire : une reference declaree, puis re-orphelinee au squash suivant,
# alors que l'instrument n'avait pas change. Mesure du 2026-11-23 : les blobs
# `ea8f8263` et `c1697629` de `scripts/notebook_tools/inventory_notebook_names.py`
# ne different que par des commentaires -- et `c1697629` est la version sur
# `main` au 23/11.

#: Les deux blobs du cas reel (mesure du 2026-11-23).
BLOB_AVANT = "ea8f8263f21a37549bc052850f248213282765fc"
BLOB_APRES = "c169762914879cf65524c208a77de283950579e4"

_SOURCE_A = '''#!/usr/bin/env python3
"""Doc."""
# un commentaire
def f():
    return 1
'''

_SOURCE_COMMENTAIRE = '''#!/usr/bin/env python3
"""Doc."""
# un commentaire retouche
def f():
    return 1
'''

_SOURCE_CODE = '''#!/usr/bin/env python3
"""Doc."""
# un commentaire retouche
def f():
    return 2
'''

# Un script SHELL dont une ligne contient une parenthese ouvrante : le
# tokeniseur Python echoue (TokenError), et les deux versions ne different
# que par l'INDENTATION de cette ligne (reserve du 26/11, #28259).
_SOURCE_SHELL = '''#!/bin/sh
cat <<'EOF'
echo (une ligne
EOF
'''

_SOURCE_SHELL_RETOUCHE = '''#!/bin/sh
cat <<'EOF'
  echo (une ligne
EOF
'''

# Une chaine triple-quotee dont seule la SECONDE ligne change : le contenu
# du jeton fait partie du code, donc l'instrument a change (reserve du
# 25/11, #28259). Ne garder que la ligne d'ouverture normaliserait les
# deux versions a l'identique.
_SOURCE_CHAINE_MULTILIGNE = '''#!/usr/bin/env python3
"""Doc."""
# un commentaire
TEXTE = """ligne une
ligne deux
"""
def f():
    return TEXTE
'''

_SOURCE_CHAINE_MULTILIGNE_RETOUCHEE = '''#!/usr/bin/env python3
"""Doc."""
# un commentaire
TEXTE = """ligne une
ligne deux retouchee
"""
def f():
    return TEXTE
'''


def _faux_blobs(monkeypatch, sources: dict[str, str]) -> None:
    """Sert des contenus de blob a la place de git."""
    def run(cmd, timeout=600):
        if list(cmd[:2]) == ["git", "cat-file"]:
            sha = cmd[-1]
            if sha in sources:
                return 0, sources[sha], ""
            return 128, "", "introuvable"
        return 1, "", "commande inattendue"

    monkeypatch.setattr(aer, "_run", run)
    monkeypatch.setattr(aer, "_blob_du_script",
                        lambda identite: identite.split("@", 1)[-1])


def test_instrument_inchange_ignore_un_commentaire_retouche(monkeypatch):
    """Temoin rouge : deux versions qui ne different que par un commentaire
    designent le MEME instrument.

    Le script est un **Python** (`s.py`) : c'est `tokenize` qui distingue le
    code d'un commentaire. Hors Python, la comparaison est exacte (voir
    `test_le_code_d_un_script_shell_est_compare_exactement`).
    """
    _faux_blobs(monkeypatch, {"blob-1": _SOURCE_A,
                              "blob-2": _SOURCE_COMMENTAIRE})
    assert aer.instrument_inchange("s.py@blob-2", "s.py@blob-1") is True


def test_instrument_inchange_detecte_une_vraie_ligne_de_code(monkeypatch):
    """Temoin vert : une vraie ligne de code changee fait deux instruments."""
    _faux_blobs(monkeypatch, {"blob-1": _SOURCE_A,
                              "blob-2": _SOURCE_CODE})
    assert aer.instrument_inchange("s.py@blob-2", "s.py@blob-1") is False


def test_le_code_d_un_script_shell_est_compare_exactement(monkeypatch):
    """Le temoin shell demande par la reserve du 26/11 (#28259).

    Un here-document dont une ligne contient une parenthese ouvrante fait
    echouer le tokeniseur Python : le repli ligne-a-ligne applique `strip()`
    a chaque ligne, et rendait identiques deux documents dont cette ligne
    differe par son indentation -- alors que le shell imprime des octets
    differents. Hors Python, la comparaison est donc **exacte**.
    """
    assert aer._lignes_avec_code(_SOURCE_SHELL) is None, (
        "le tokeniseur doit echouer sur ce source : le temoin perdrait son sens")
    assert aer._code_normalise(_SOURCE_SHELL, python=False) \
        != aer._code_normalise(_SOURCE_SHELL_RETOUCHE, python=False), (
        "hors Python, deux sources qui different par l'indentation sont "
        "deux instruments")
    _faux_blobs(monkeypatch, {"blob-1": _SOURCE_SHELL,
                              "blob-2": _SOURCE_SHELL_RETOUCHE})
    assert aer.instrument_inchange("s.sh@blob-2", "s.sh@blob-1") is False, (
        "le script shell a change : l'instrument a change")


def test_un_python_que_le_tokeniseur_ne_sait_pas_lire_est_compare_exactement():
    """Meme regle pour un Python illisible : la comparaison est exacte.

    Sans elle, `strip()` par ligne rendrait identiques deux sources qui ne
    different que par l'indentation (reserve du 26/11, #28259).
    """
    assert aer._code_normalise(_SOURCE_SHELL) == _SOURCE_SHELL, (
        "un Python que le tokeniseur ne sait pas lire est compare tel quel")
    assert aer._code_normalise(_SOURCE_SHELL) \
        != aer._code_normalise(_SOURCE_SHELL_RETOUCHE)


def test_instrument_inchange_detecte_le_contenu_d_un_jeton_multiligne(monkeypatch):
    """Temoin vert : le CONTENU d'une chaine multiligne fait l'instrument.

    Le jeton s'etend sur plusieurs lignes : ne conserver que sa ligne
    d'ouverture faisait normaliser a l'identique deux scripts dont la
    seule seconde ligne de la chaine differe (reserve du 25/11, #28259).
    """
    _faux_blobs(monkeypatch, {"blob-1": _SOURCE_CHAINE_MULTILIGNE,
                              "blob-2": _SOURCE_CHAINE_MULTILIGNE_RETOUCHEE})
    assert aer._code_normalise(_SOURCE_CHAINE_MULTILIGNE) \
        != aer._code_normalise(_SOURCE_CHAINE_MULTILIGNE_RETOUCHEE)
    assert aer.instrument_inchange("s@blob-2", "s@blob-1") is False


def test_le_cas_reel_les_deux_blobs_ne_different_que_par_des_commentaires():
    """Le cas mesure du 23/11, sur les VRAIS blobs du depot.

    Les deux blobs DOIVENT differer (sinon le temoin ne prouve rien) et leur
    CODE doit etre identique : l'instrument n'a pas change.
    """
    code_a, source_a, _ = aer._run(("git", "cat-file", "blob", BLOB_AVANT))
    code_b, source_b, _ = aer._run(("git", "cat-file", "blob", BLOB_APRES))
    if code_a != 0 or code_b != 0:
        pytest.skip(f"blobs absents du clone : {BLOB_AVANT} / {BLOB_APRES}")
    assert source_a != source_b, \
        "les deux blobs doivent differer : sinon le temoin ne prouve rien"
    assert aer._code_normalise(source_a) == aer._code_normalise(source_b), \
        "le code est le meme : l'instrument n'a pas change"
    assert aer.instrument_inchange("", "a@1") is False


def test_reference_comparable_par_la_fin_du_jour_de_la_reference(monkeypatch):
    """Le sha de branche disparu apres fusion est retrouve par la DATE.

    Troisieme voie de `reference_comparable` : l'instrument tel qu'il etait
    dans `main` a la fin du jour de la reference.
    """
    reference = aer.Reference(26.0, "2026-11-05", "test", instrument="a@branche")
    monkeypatch.setattr(aer, "_blob_du_script", lambda identite: "")
    monkeypatch.setattr(aer, "identite_instrument_a",
                        lambda commande, au: "a@fusion")
    monkeypatch.setattr(aer, "instrument_inchange",
                        lambda identite, ref: identite == "a@fusion")
    assert aer.reference_comparable(("python", "x.py"), "a@fusion", reference) is True
    assert aer.reference_comparable(("python", "x.py"), "a@autre", reference) is False


# ---------------------------------------------------------------------------
# Comparabilite par EMPREINTE du code : la reference survit au squash (#29127)
# ---------------------------------------------------------------------------
#
# Les voies du sha et de la SOURCE supposent l'une et l'autre que l'objet du
# sha de branche est encore dans le clone ; la voie de la date suppose que le
# squash tombe le jour de la mesure. Mesure du coordinateur (2026-11-29,
# revue de #29127) : sur un arbre ou le squash est date du 29 pour une
# reference mesuree le 28, aucune des trois ne tient, et l'entree
# `padding-nommage` rend `INSTRUMENT ILLEGIBLE` sur `main`. Troisieme
# occurrence de la classe (#24678 le 05/11, #28257 le 23/11). La reference
# declare donc l'EMPREINTE du code de son instrument, qui ne nomme aucun
# commit.

def test_l_empreinte_est_celle_du_code_pas_du_blob(monkeypatch):
    """L'empreinte suit le CODE, comme `instrument_inchange`.

    Un commentaire retouche apres la declaration ne doit pas l'orpheliner
    au squash suivant (#28257) ; une ligne de code changee doit la changer ;
    un code illisible n'a pas d'empreinte.
    """
    _faux_blobs(monkeypatch, {"blob-1": _SOURCE_A, "blob-2": _SOURCE_COMMENTAIRE,
                              "blob-3": _SOURCE_CODE})
    assert len(aer.empreinte_du_script("s.py@blob-1")) == 64
    assert aer.empreinte_du_script("s.py@blob-1") \
        == aer.empreinte_du_script("s.py@blob-2"), \
        "un commentaire retouche ne change pas l instrument"
    assert aer.empreinte_du_script("s.py@blob-1") \
        != aer.empreinte_du_script("s.py@blob-3"), \
        "une ligne de code changee change l instrument"
    assert aer.empreinte_du_script("s.py@blob-inconnu") == ""
    assert aer.empreinte_du_script("") == ""


def test_reference_comparable_par_l_empreinte_du_contenu(monkeypatch):
    """Le sha de branche a disparu du clone : seule l'empreinte parle.

    Sans empreinte declaree, la reference n'est plus comparable une fois
    l'objet de la branche absent -- c'est la mesure du 2026-11-29. Avec
    elle, elle l'est ; et elle ne l'est pas pour un instrument qui a
    change : l'empreinte n'est pas un passe-droit.
    """
    _faux_blobs(monkeypatch, {"blob-1": _SOURCE_A, "blob-2": _SOURCE_COMMENTAIRE,
                              "blob-3": _SOURCE_CODE})
    reference = aer.Reference(5.0, "", "test", instrument="s.py@blob-1",
                              empreinte=aer.empreinte_du_script("s.py@blob-1"))

    # L'objet du sha de branche n'est plus dans le clone : la voie de la
    # SOURCE ne parle plus, seule l'empreinte peut dire « meme code ».
    blob_present = aer._blob_du_script
    monkeypatch.setattr(aer, "_blob_du_script",
                        lambda identite: "" if identite == "s.py@blob-1"
                        else blob_present(identite))
    assert aer.instrument_inchange("s.py@blob-2", "s.py@blob-1") is False
    assert aer.reference_comparable(("python", "s.py"), "s.py@blob-2", reference) is True
    sans_emp = aer.Reference(5.0, "", "test", instrument="s.py@blob-1")
    assert aer.reference_comparable(("python", "s.py"), "s.py@blob-2", sans_emp) is False
    assert aer.reference_comparable(("python", "s.py"), "s.py@blob-3", reference) is False


_SCRIPT_AVANT = 'VALEUR = 1\n'
_SCRIPT_CORRIGE = "# correctif de l'instrument\nVALEUR = 2\n"
_SCRIPT_AUTRE = "VALEUR = 3\n"
_CHEMIN_INSTRUMENT = "scripts/outil/mesure.py"


def _git_dans(depot, *args, date=None):
    """git dans un depot jetable ; `date` fixe auteur ET committer (UTC)."""
    env = dict(os.environ)
    if date:
        env["GIT_AUTHOR_DATE"] = date
        env["GIT_COMMITTER_DATE"] = date
    r = subprocess.run(["git", *args], cwd=str(depot), capture_output=True,
                       text=True, encoding="utf-8", errors="replace", env=env)
    assert r.returncode == 0, "git %s -> %s" % (" ".join(args), r.stderr.strip())
    return r.stdout.strip()


def _poser(depot, source, message, date):
    """Commite l'instrument `source` dans `depot`, date du `date`."""
    chemin = depot / _CHEMIN_INSTRUMENT
    chemin.parent.mkdir(parents=True, exist_ok=True)
    chemin.write_text(source, encoding="utf-8", newline="\n")
    _git_dans(depot, "add", "-A")
    _git_dans(depot, "commit", "-qm", message, date=date)


def _depots_de_la_fusion_en_squash(monkeypatch, tmp_path):
    """Deux depots jetables : celui de la BRANCHE, ou la reference est
    mesuree, et celui de `main` APRES LE SQUASH.

    Le deuxieme ne connait que `main` : le commit de branche n'y a jamais
    existe, comme dans un clone frais apres la fusion. Le squash y porte le
    code de la branche et il est date du LENDEMAIN de la mesure -- le cas ou
    aucune des trois voies d'avant l'empreinte ne tient.

    Rend `(branche, main, commande, reference)`, le registre pointant sur
    `main`.
    """
    branche = tmp_path / "branche"
    main = tmp_path / "main"
    for depot in (branche, main):
        depot.mkdir()
        _git_dans(depot, "init", "-q")
        _git_dans(depot, "config", "user.email", "test@example.invalid")
        _git_dans(depot, "config", "user.name", "test")
        _git_dans(depot, "config", "core.autocrlf", "false")

    # La mesure, sur la branche, le 28 : l'instrument corrige.
    _poser(branche, _SCRIPT_CORRIGE, "correctif de l'instrument",
           "2026-11-28T10:00:00+00:00")
    commande = ("python", _CHEMIN_INSTRUMENT)
    monkeypatch.setattr(aer, "RACINE", branche)
    identite = aer.identite_instrument(commande)
    assert identite == "%s@%s" % (_CHEMIN_INSTRUMENT,
                                  _git_dans(branche, "rev-parse", "HEAD"))
    reference = aer.Reference(5.0, "2026-11-28", "mesuree sur la branche",
                              instrument=identite,
                              empreinte=aer.empreinte_du_script(identite))

    # `main` : l'instrument d'avant la veille, puis le squash du correctif,
    # date du lendemain de la mesure.
    _poser(main, _SCRIPT_AVANT, "instrument d'avant", "2026-11-27T10:00:00+00:00")
    _poser(main, _SCRIPT_CORRIGE, "fusion en squash du correctif",
           "2026-11-29T10:00:00+00:00")
    monkeypatch.setattr(aer, "RACINE", main)
    return branche, main, commande, reference


def test_la_reference_survit_a_un_squash_date_du_lendemain(monkeypatch, tmp_path):
    """Sur un arbre SQUASHE dont la fusion est datee apres la mesure, la
    reference declaree avec l'empreinte de son instrument reste comparable.

    C'est l'arbre de `main` apres la fusion de la PR : le sha de branche
    n'y existe pas, et l'instrument de la fin du jour de la mesure est
    celui d'avant le correctif.
    """
    _branche, main, commande, reference = _depots_de_la_fusion_en_squash(
        monkeypatch, tmp_path)

    # Le temoin ne prouve rien si le commit de branche est encore la.
    sha_branche = reference.instrument.rpartition("@")[2]
    present = subprocess.run(["git", "cat-file", "-e", sha_branche], cwd=str(main),
                             capture_output=True)
    assert present.returncode != 0, \
        "le commit de branche existe encore dans main : temoin non demontratif"

    identite = aer.identite_instrument(commande)
    assert identite.endswith("@" + _git_dans(main, "rev-parse", "HEAD"))
    # Les trois voies d'avant l'empreinte echouent, chacune pour sa raison.
    assert aer.comparables(identite, reference.instrument) is False
    assert aer._blob_du_script(reference.instrument) == ""
    assert aer.instrument_inchange(identite, reference.instrument) is False
    derivee = aer.identite_instrument_a(commande, "2026-11-28T23:59:59")
    assert derivee.endswith("@" + _git_dans(main, "rev-parse", "HEAD~1")), \
        "a la fin du jour de la mesure, l'instrument de main est celui d'avant"
    assert aer.instrument_inchange(identite, derivee) is False

    # La mesure du coordinateur : sans empreinte, la reference est morte.
    sans_emp = aer.Reference(reference.valeur, reference.mesure_le,
                             reference.source, instrument=reference.instrument)
    assert aer.reference_comparable(commande, identite, sans_emp) is False
    # Le correctif : avec elle, elle tient.
    assert aer.reference_comparable(commande, identite, reference) is True

    # Un instrument qui a CHANGE n'est pas comparable, empreinte ou pas.
    _poser(main, _SCRIPT_AUTRE, "autre correctif", "2026-11-30T10:00:00+00:00")
    autre = aer.identite_instrument(commande)
    assert aer.reference_comparable(commande, autre, reference) is False


def test_un_instrument_modifie_dans_l_arbre_de_travail_est_d_identite_inconnue(monkeypatch):
    """Le sha vient de `origin/main`, mais le code qui TOURNE est l'arbre de
    travail : un script modifie non commite n'est pas ce sha. Le declarer
    identique a fabrique un `AVANCE` 39 -> 26 le 2026-11-05 (#24678)."""
    def faux_run(cmd, timeout=600):
        if "log" in cmd:
            return 0, "deadbeef\n", ""
        if "status" in cmd:
            return 0, " M scripts/notebook_tools/inventory_notebook_names.py\n", ""
        return 1, "", ""
    monkeypatch.setattr(aer, "_run", faux_run)
    assert aer.identite_instrument(
        ("python", "scripts/notebook_tools/inventory_notebook_names.py")) == ""

    def propre(cmd, timeout=600):
        if "log" in cmd:
            return 0, "deadbeef\n", ""
        if "status" in cmd:
            return 0, "", ""
        return 1, "", ""
    monkeypatch.setattr(aer, "_run", propre)
    assert aer.identite_instrument(
        ("python", "scripts/notebook_tools/inventory_notebook_names.py")) == (
            "scripts/notebook_tools/inventory_notebook_names.py@deadbeef")


def test_padding_revision_absente_refuse_la_mesure(monkeypatch):
    e = entree("padding-nommage")
    appels = []

    def run(cmd, **kwargs):
        appels.append(cmd)
        return 1, "", "revision absente"
    monkeypatch.setattr(aer, "_run", run)
    monkeypatch.setattr(aer, "identite_instrument", lambda commande: "instrument")
    monkeypatch.setattr(aer, "lire_reference", lambda *a, **k: None)
    monkeypatch.setattr(aer, "points_publies", lambda *a: [])
    resultat = aer.mesurer_tout((e,), revision="absente")[0]
    assert resultat["valeur"] is None
    assert resultat["verdict"] == "INSTRUMENT ILLEGIBLE"
    assert "revision absente" in resultat["erreur"]
    assert not any(len(c) > 1 and str(c[1]).endswith("inventory_notebook_names.py") for c in appels)
    assert appels[0][-2:] == ("--end-of-options", "absente^{commit}")


def test_padding_inventaire_revision_et_lecture_complete(monkeypatch):
    import json
    import dataclasses
    sha = "a" * 40
    e = entree("padding-nommage")
    cmd = list(e.commande)
    cmd[cmd.index("--base") + 1] = sha
    e = dataclasses.replace(e, commande=tuple(cmd))
    data = {"ref": sha, "denominator": 1, "entries": [{"kernel_lu": True}],
            "by_classification": {"ambigu": 1}}
    monkeypatch.setattr(aer, "_run", lambda cmd: (0, json.dumps(data), ""))
    assert aer.mesurer(e)[0] == 1
    data["ref"] = "b" * 40
    assert aer.mesurer(e)[0] is None
    data["ref"] = sha
    data["entries"][0]["kernel_lu"] = False
    assert aer.mesurer(e)[0] is None


def test_revision_interdite_hors_dry_run_5081():
    for args in (["--revision", "HEAD"],
                 ["--dry-run", "--revision", "HEAD"],
                 ["--dry-run", "--issue", "123", "--revision", "HEAD"]):
        with pytest.raises(SystemExit):
            aer.main(args)


def test_padding_meme_revision_sur_deux_worktrees(tmp_path, monkeypatch):
    """Le carnet local diverge. Seul un changement de --base change la mesure."""
    import json
    import shutil

    principal = tmp_path / "principal"
    branche = tmp_path / "branche"
    principal.mkdir()
    _git_dans(principal, "init", "-q")
    _git_dans(principal, "config", "user.email", "test@example.invalid")
    _git_dans(principal, "config", "user.name", "test")
    _git_dans(principal, "config", "commit.gpgsign", "false")
    outils = pathlib.Path("scripts/notebook_tools")
    (principal / outils).mkdir(parents=True)
    for fichier in ("inventory_notebook_names.py", "inventory_names_classify.py",
                    "inventory_names_strict.py", "check_kernel_suffix_canon.py"):
        shutil.copyfile(aer.RACINE / outils / fichier, principal / outils / fichier)
    # Depuis la fournee 2 de #32982, le canon vit dans `nommage/` :
    # `inventory_names_strict.py` l'importe via `scripts.notebook_tools.nommage`.
    (principal / outils / "nommage").mkdir()
    shutil.copyfile(aer.RACINE / outils / "nommage" / "naming_canon.py",
                    principal / outils / "nommage" / "naming_canon.py")
    # `inventory_names_strict.py` lit la liste des langues dans ce module.
    perimetre = pathlib.Path("scripts/translation/check_perimeter.py")
    (principal / perimetre).parent.mkdir()
    shutil.copyfile(aer.RACINE / perimetre, principal / perimetre)
    (principal / "scripts/__init__.py").touch()
    carnet = pathlib.Path("MyIA.AI.Notebooks/Exemple-01-Introduction-Python.ipynb")
    (principal / carnet).parent.mkdir()

    def poser(depot, noyau):
        contenu = {"metadata": {"kernelspec": {"name": noyau}}, "cells": []}
        (depot / carnet).write_text(json.dumps(contenu), encoding="utf-8")
        _git_dans(depot, "add", ".")
        _git_dans(depot, "commit", "-qm", noyau)

    poser(principal, "python3")
    base = _git_dans(principal, "rev-parse", "HEAD")
    _git_dans(principal, "update-ref", "refs/remotes/origin/main", base)
    _git_dans(principal, "worktree", "add", "-qb", "divergence", str(branche))
    poser(branche, "noyau-inconnu-33462")
    e = _entree_padding()
    monkeypatch.setattr(aer, "RACINE", principal)
    ref = aer.Reference(0, "2026-12-08", "publication",
                        instrument=aer.identite_instrument(e.commande))
    monkeypatch.setattr(aer, "lire_reference", lambda *a, **k: ref)
    monkeypatch.setattr(aer, "points_publies", lambda *a, **k: [])

    for depot in (principal, branche):
        monkeypatch.setattr(aer, "RACINE", depot)
        mesure = aer.mesurer_tout((e,))[0]
        assert mesure["revision"] == base
        assert mesure["valeur"] == mesure["reference"]["valeur"] == 0
        assert mesure["verdict"] == "STAGNE"
    autre, = aer.mesurer_tout(issue_filtre=5081, revision="HEAD")
    assert autre["revision"] == _git_dans(branche, "rev-parse", "HEAD") != base
    assert autre["valeur"] == 1
    assert autre["verdict"] == "RECULE"


def test_repli_apres_refus_de_publication_reste_un_verdict(monkeypatch):
    e = _entree_de_test()
    monkeypatch.setattr(aer, "mesurer", lambda *a, **k: (44, "", ""))
    monkeypatch.setattr(aer, "identite_instrument", lambda cmd: e.reference.instrument)
    ancienne = aer.Reference(51, "2026-10-24", "publication", instrument="ancien")
    monkeypatch.setattr(aer, "lire_reference", lambda *a, **k: ancienne)
    monkeypatch.setattr(aer, "reference_comparable", lambda cmd, ident, ref: ref is e.reference)
    monkeypatch.setattr(aer, "points_publies", lambda *a: [])
    mesure, = aer.mesurer_tout((e,))
    assert mesure["verdict"] == "RECULE"
    assert mesure["comparaison_suspendue"]
    texte = aer.commentaire_du_jour([mesure], "2026-11-01T10:00:00Z")
    assert "publication ecartee, repli applique" in texte
    assert "comparaison refusee" not in texte
    assert "faute de publication compatible" in texte
    assert "elle s'ouvre le" not in texte
    assert "si aucune des deux ne convient" in texte
