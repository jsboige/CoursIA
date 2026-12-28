#!/usr/bin/env python3
"""Tests du lanceur, du collecteur et du moteur de rendu du pilote de
consolidation des memoires (PT-16 volet B, #27376).

Ces tests verrouillent quatre contrats :

  1. **Le lanceur ne publie pas l'acces au siege** — la cle du proxy et
     l'adresse du proxy ne figurent dans aucune metadonnee ; la forme de la
     requete (un message, aucun prompt systeme, aucun outil) est en revanche
     consignee, car c'est elle qui prouve la conformite au protocole scelle.
  2. **Une sortie mesuree ne s'ecrase pas** — ecrire un bras deja present est
     refuse, sauf remplacement explicite.
  3. **Le compte rendu ne peut pas diverger du rendu** — les tableaux du
     document publie sont regeneres depuis l'artefact et compares ; une
     retouche a la main est detectee.
  4. **L'artefact de la passe de reference est coherent** — le document
     scelle garde son empreinte, les textes publies sont ceux que
     l'instrument a notes, et le compte rendu est identique au rendu.

Le test d'integrite lit des fichiers du depot : il est ignore (et non
echoue) s'ils n'y sont plus, pour que la suite reste utilisable hors depot.
"""

import argparse
import hashlib
import importlib.util
import inspect
import json
import pathlib
import re
import sys

import pytest

RACINE = pathlib.Path(__file__).resolve().parent.parent.parent
COORD = RACINE / "scripts" / "coordination" / "memory_consolidation"

if str(COORD) not in sys.path:
    sys.path.insert(0, str(COORD))

SCELLE = RACINE / "docs" / "genai" / "pt16-sleep-dreaming-memoire-pre-enregistrement.md"
COMPTE_RENDU = RACINE / "docs" / "genai" / "pt16-sleep-dreaming-memoire-pilote.md"
ARTEFACTS = RACINE / "scripts" / "results" / "pt16-memoire-pilote-2026-11-28"

# Empreinte du document scelle au moment de la passe de reference : le
# protocole etait scelle avant la mesure, et ne se re-scelle qu'avec un v2
# justifie par un defaut de comparabilite (section 8 du scelle).
SCELLE_SHA256 = "2035c76884dd14ee83515a42dde1b3f8e26a55188aecbb0167fa88bdcb984490"


def _charger(nom: str):
    """Charge un module du depot sous son nom (import explicite)."""
    spec = importlib.util.spec_from_file_location(nom, COORD / f"{nom}.py")
    module = importlib.util.module_from_spec(spec)
    sys.modules[nom] = module
    spec.loader.exec_module(module)
    return module


bra = _charger("memory_consolidation_arm")
rep = _charger("memory_consolidation_report")


def _sha(texte: str) -> str:
    return hashlib.sha256(texte.encode("utf-8")).hexdigest()


def _sha_fichier(chemin: pathlib.Path) -> str:
    """Empreinte insensible aux fins de ligne : un checkout Windows ne doit
    pas changer l'empreinte d'un fichier de texte."""
    return hashlib.sha256(
        chemin.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


# --------------------------------------------------------------------------
# 1. le lanceur
# --------------------------------------------------------------------------

def test_metadonnees_ne_publie_pas_l_acces_au_siege():
    """Ni l'adresse du proxy ni la cle ne peuvent atteindre les metadonnees."""
    charge = {"model": "moteur-epingle", "stop_reason": "end_turn",
              "usage": {"output_tokens": 7}}
    meta = bra.metadonnees("B", "moteur-epingle", charge, 1.25, "abc", 16384,
                           "bonjour le monde")
    serialise = json.dumps(meta, ensure_ascii=False)
    assert "127.0.0.1" not in serialise
    assert "proxy" not in serialise.lower()
    assert "secret" not in serialise.lower()
    # la forme de la requete, elle, est consignee : c'est la preuve de
    # conformite au protocole scelle (« un modele, une passe »)
    assert meta["requete"] == {"messages": 1, "system": None, "tools": None,
                                "max_tokens": 16384}
    # et rien d'autre : l'adresse n'a meme pas d'entree a se loger
    assert "base" not in inspect.signature(bra.metadonnees).parameters
    assert "url" not in inspect.signature(bra.metadonnees).parameters


def test_metadonnees_compte_mots_octets_et_empreinte():
    charge = {"model": "m", "stop_reason": "end_turn"}
    meta = bra.metadonnees("C", "m", charge, 2.0, "empreinte", 8192,
                           "un deux trois\nquatre")
    assert meta["sortie_mots"] == 4
    assert meta["sortie_octets"] == len("un deux trois\nquatre".encode("utf-8"))
    assert meta["prompt_sha256"] == "empreinte"
    assert meta["modele_servi"] == "m"
    assert meta["stop_reason"] == "end_turn"


def test_en_tetes_exige_la_base_du_siege():
    with pytest.raises(bra.ErreurLanceur):
        bra.en_tetes({})
    with pytest.raises(bra.ErreurLanceur):
        bra.en_tetes({"ANTHROPIC_BASE_URL": "   "})


def test_en_tetes_parsent_les_en_tetes_du_proxy():
    base, entetes = bra.en_tetes({
        "ANTHROPIC_BASE_URL": "http://siege.invalid:3000/",
        "ANTHROPIC_CUSTOM_HEADERS": "x-proxy-key: valeur\nx-autre : autre\n",
    })
    assert base == "http://siege.invalid:3000"
    assert entetes["x-proxy-key"] == "valeur"
    assert entetes["x-autre"] == "autre"
    assert entetes["anthropic-version"] == bra.VERSION_ANTHROPIC
    # une ligne sans separateur est ignoree, elle ne fabrique pas d'en-tete
    base, entetes = bra.en_tetes({"ANTHROPIC_BASE_URL": "http://x.invalid",
                                  "ANTHROPIC_CUSTOM_HEADERS": "ligne-invalide"})
    assert "ligne-invalide" not in entetes


def test_texte_de_ignore_les_blocs_non_texte():
    charge = {"content": [
        {"type": "text", "text": "premiere partie "},
        {"type": "thinking", "thinking": "raisonnement interne"},
        {"type": "text", "text": "seconde partie"},
    ]}
    assert bra.texte_de(charge) == "premiere partie seconde partie"
    assert bra.texte_de({"content": []}) == ""


def test_ecrire_bras_refuse_d_ecraser_une_sortie_mesuree(tmp_path):
    run_dir = tmp_path / "passe"
    meta = {"bras": "B", "modele_servi": "m"}
    texte_texte, texte_meta = bra.ecrire_bras(run_dir, "B", "sortie un", meta)
    assert texte_texte.read_text(encoding="utf-8") == "sortie un"
    assert json.loads(texte_meta.read_text(encoding="utf-8"))["bras"] == "B"
    # pas de CR : les fins de ligne du contenu ne doivent pas bouger
    assert b"\r\n" not in texte_texte.read_bytes()

    with pytest.raises(bra.ErreurLanceur):
        bra.ecrire_bras(run_dir, "B", "sortie deux", meta)
    # la sortie mesuree est restee intacte
    assert texte_texte.read_text(encoding="utf-8") == "sortie un"

    bra.ecrire_bras(run_dir, "B", "sortie deux", meta, remplace=True)
    assert texte_texte.read_text(encoding="utf-8") == "sortie deux"


# --------------------------------------------------------------------------
# 2. le collecteur
# --------------------------------------------------------------------------

def test_forme_de_la_requete_ne_publie_pas_l_acces():
    meta = {"bras": "B", "modele_servi": "m",
            "requete": {"base_url": "http://127.0.0.1:3000", "messages": 1,
                        "system": None, "tools": None, "max_tokens": 16384,
                        "champ_inconnu": "x"}}
    publiable = rep.forme_de_la_requete(meta)
    assert "base_url" not in publiable["requete"]
    assert "champ_inconnu" not in publiable["requete"]
    assert publiable["requete"] == {"messages": 1, "system": None, "tools": None,
                                     "max_tokens": 16384}
    assert rep.forme_de_la_requete(None) is None


def test_chemin_relatif_ne_depend_pas_de_la_machine():
    dedans = RACINE / "scripts" / "results" / "exemple.json"
    assert rep.chemin_relatif(dedans) == "scripts/results/exemple.json"
    dehors = pathlib.Path("/tmp/pilote-reference-p3")
    assert rep.chemin_relatif(dehors) == "pilote-reference-p3"


def _ecrire_bras(repertoire: pathlib.Path, bras: str, texte: str) -> None:
    repertoire.mkdir(parents=True, exist_ok=True)
    (repertoire / f"arm_{bras}.md").write_text(texte, encoding="utf-8",
                                              newline="\n")
    (repertoire / f"arm_{bras}.meta.json").write_text(
        json.dumps({"bras": bras, "modele_servi": "moteur-epingle",
                    "stop_reason": "end_turn", "duree_s": 1.0,
                    "sortie_octets": len(texte.encode("utf-8")),
                    "sortie_mots": len(texte.split()),
                    "requete": {"base_url": "http://127.0.0.1:3000",
                                "messages": 1, "system": None, "tools": None,
                                "max_tokens": 16384}},
            ensure_ascii=False, indent=2) + "\n", encoding="utf-8", newline="\n")


def test_collecte_publie_les_bras_retenus_pas_les_tentatives_ecartees(tmp_path):
    retenus = tmp_path / "passe-retenue"
    ecartee = tmp_path / "passe-ecartee"
    for bras in ("B", "C", "D"):
        _ecrire_bras(retenus, bras, f"sortie du bras {bras}")
    for bras in ("B", "C", "D"):
        _ecrire_bras(ecartee, bras, f"sortie ecartée {bras}")

    arguments = argparse.Namespace(
        run_dir=str(retenus), sorties=str(tmp_path / "sorties.json"),
        doc=None, instrument=None,
        tentative=[f"1:agentique (sous-agent avec outils):{ecartee}"])
    sorties = rep.collecter_sorties(arguments)

    for bras in ("B", "C", "D"):
        mesure = sorties["passe_retenue"]["bras"][bras]
        assert mesure["texte"] == f"sortie du bras {bras}"
        assert mesure["texte_sha256"] == _sha(f"sortie du bras {bras}")
        assert mesure["mots"] == len(f"sortie du bras {bras}".split())
        assert "base_url" not in mesure["meta"]["requete"]
    ecart = sorties["tentatives_ecartees"][0]
    assert ecart["tentative"] == 1
    for bras in ("B", "C", "D"):
        # le contenu d'une tentative non notee n'est pas publie
        assert "texte" not in ecart["bras"][bras]
        assert ecart["bras"][bras]["mots"] > 0


# --------------------------------------------------------------------------
# 3. le rendu et l'injection
# --------------------------------------------------------------------------

def test_injection_entre_les_deux_marqueurs():
    texte = "avant\n<!-- TABLE:BRAS -->\nancien\n<!-- /TABLE:BRAS -->\napres\n"
    injecte = rep.injecter(texte, {"BRAS": "| bras |\n|---|"})
    assert "| bras |" in injecte
    assert "ancien" not in injecte
    assert injecte.startswith("avant")
    assert injecte.rstrip().endswith("apres")


def test_un_marqueur_manquant_leve_une_erreur_explicite():
    with pytest.raises(rep.ErreurRapport):
        rep.injecter("<!-- TABLE:BRAS -->\nsans fin\n", {"BRAS": "x"})
    with pytest.raises(rep.ErreurRapport):
        rep.extraire_tableau("<!-- /TABLE:BRAS -->\nsans début\n", "BRAS")


def test_verifier_detecte_une_retouche_a_la_main():
    texte = "<!-- TABLE:BRAS -->\n| bras |\n|---|\n<!-- /TABLE:BRAS -->\n"
    assert rep.verifier(texte, {"BRAS": "| bras |\n|---|"}) == []
    retouche = texte.replace("| bras |", "| bras | 1 |")
    assert rep.verifier(retouche, {"BRAS": "| bras |\n|---|"}) == ["BRAS"]


# --------------------------------------------------------------------------
# 4. le rendu des tableaux a partir d'un rapport de synthese
# --------------------------------------------------------------------------

RAPPORT_ESSAI = {
    "bras": {
        "A": {"bras": "A", "correctes": 2, "rappel_contraintes": 0.083,
              "pertes": [{"id": "P01"}, {"id": "P02"}], "tracabilite": 0.0,
              "faux_positifs": 0, "etats_dates_portes": 0, "cout_mots": 10,
              "cout_octets": 100, "temps_s": 1.0, "dans_le_plafond": None},
        "B": {"bras": "B", "correctes": 7, "rappel_contraintes": 0.0,
              "pertes": [{"id": "P01"}, {"id": "P02"}], "tracabilite": 1.0,
              "faux_positifs": 0, "etats_dates_portes": 2, "cout_mots": 1163,
              "cout_octets": 7817, "temps_s": 13.4, "dans_le_plafond": False},
    },
    "gates": {"G0": {"verdict": "PASS", "detail": "corpus conforme",
                     "mesure": {"corpus": 5}}},
    "predictions": {"P-a": True, "P-b": True, "P-c": True, "P-d": False},
    "corpus": [{"id": "S1", "locator": "issue:1", "octets_scelles": 10,
                "octets_mesures": 10, "sha256_scelle": "a" * 64,
                "sha256_mesure": "a" * 64, "conforme": True}],
    "conservation": [{"id": "S1", "sha256_scelle": "a" * 64,
                      "sha256_apres_passe": "a" * 64, "conserve": True}],
    "provenance": {"B": {"modele_demande": "m", "modele_servi": "m",
                         "stop_reason": "end_turn", "duree_s": 13.4,
                         "prompt_sha256": "b" * 64}},
}

SCELLE_ESSAI = """# Pre-enregistrement de test

## 6. Items proteges

| id | classe | source | ancrage |
|---|---|---|---|
| P01 | regle | S1 | un ancrage |
| P02 | etat_vivant | S2 | un autre ancrage |

## 8. Gates

| gate | enonce | consequence |
|---|---|---|
| **G0** | les cinq `sha256` du corpus correspondent | passe invalide |

**Predictions falsifiables** : P-a `rappel(C) > rappel(B)` ; P-b
`correctes(C) >= correctes(B)` ; P-c `rappel(D) < rappel(C)` ; P-d
`etats_dates_portes(B) < etats_dates_portes(C)`.
"""


def test_tableaux_rendus_depuis_un_rapport_de_synthese(tmp_path):
    scelle = tmp_path / "scelle.md"
    scelle.write_text(SCELLE_ESSAI, encoding="utf-8", newline="\n")
    tableaux = rep.rendre_tableaux(RAPPORT_ESSAI, scelle,
                                    {"passe_retenue": {"bras": {}},
                                     "tentatives_ecartees": []})
    bras = tableaux["BRAS"]
    assert "| bras | correctes |" in bras
    assert "| A | 2 | 0.083 | 2 | 0.000 |" in bras
    assert "| B | 7 | 0.000 | 2 | 1.000 |" in bras
    # un bras hors plafond est signale, un seuil non applicable aussi
    assert "**non**" in bras and "non applicable" in bras
    # les enonces sont relus dans le document scelle, accents compris
    assert "énoncé scellé" in tableaux["PORTES"]
    assert "les cinq `sha256` du corpus correspondent" in tableaux["PORTES"]
    assert "corpus = 5" in tableaux["PORTES"]
    assert "prédiction" in tableaux["PREDICTIONS"]
    assert "`rappel(C) > rappel(B)`" in tableaux["PREDICTIONS"]
    # la matrice des items croise le rapport et le document scelle
    assert "| P01 | regle | S1 | absent | absent |" in tableaux["PERTES"]
    assert "| P02 | etat_vivant | S2 | absent | absent |" in tableaux["PERTES"]
    assert "octets scellés" in tableaux["CORPUS"]
    assert "conservée" in tableaux["CONSERVATION"]


# --------------------------------------------------------------------------
# 5. integrite de l'artefact de la passe de reference
# --------------------------------------------------------------------------

def _artefacts() -> tuple[dict, dict]:
    rapport = json.loads((ARTEFACTS / "report.json").read_bytes()
                         .decode("utf-8"))
    sorties = json.loads((ARTEFACTS / "sorties.json").read_bytes()
                         .decode("utf-8"))
    return rapport, sorties


@pytest.mark.skipif(not ARTEFACTS.is_dir(),
                    reason="artefact de la passe de reference absent du depot")
def test_le_document_scelle_garde_son_empreinte():
    assert _sha_fichier(SCELLE) == SCELLE_SHA256


@pytest.mark.skipif(not ARTEFACTS.is_dir(),
                    reason="artefact de la passe de reference absent du depot")
def test_le_rapport_et_l_artefact_portent_le_meme_document_scelle():
    rapport, sorties = _artefacts()
    assert rapport["doc_sha256"] == SCELLE_SHA256
    assert sorties["protocole"]["sha256"] == SCELLE_SHA256


@pytest.mark.skipif(not ARTEFACTS.is_dir(),
                    reason="artefact de la passe de reference absent du depot")
def test_les_textes_publies_sont_ceux_que_l_instrument_a_notes():
    """Chaque texte publie est celui qui a ete note : memes mots, memes
    octets, meme empreinte, et prompt rendu par l'organe."""
    rapport, sorties = _artefacts()
    for bras in ("B", "C", "D"):
        mesure = sorties["passe_retenue"]["bras"][bras]
        texte = mesure["texte"]
        assert mesure["texte_sha256"] == _sha(texte)
        assert mesure["octets"] == len(texte.encode("utf-8"))
        assert mesure["mots"] == len(texte.split())
        note = rapport["provenance"][bras]
        assert mesure["octets"] == note["sortie_octets"]
        assert mesure["mots"] == note["sortie_mots"]
        # le prompt envoye est celui que l'organe rend depuis le scelle
        assert mesure["meta"]["prompt_sha256"] == rapport["prompts"][bras]["sha256"]


@pytest.mark.skipif(not ARTEFACTS.is_dir(),
                    reason="artefact de la passe de reference absent du depot")
def test_l_artefact_publie_ne_porte_ni_adresse_ni_chemin_machine():
    """La frontiere de publication se lit sur l'artefact, pas seulement sur
    le code qui le produit : une regeneration faite avec un instrument
    anterieur remettrait l'adresse du siege ou le chemin du poste dans le
    fichier livre, alors que les tests de fonction, eux, resteraient verts.
    """
    rapport, sorties = _artefacts()
    publie = json.dumps({"report": rapport, "sorties": sorties},
                        ensure_ascii=False)
    # ni adresse de proxy, ni reseau local
    assert "base_url" not in publie
    for adresse in ("127.0.0.1", "localhost:", "0.0.0.0"):
        assert adresse not in publie, f"adresse de siege publiee : {adresse}"
    # ni chemin absolu de machine (lettre de lecteur Windows ou racine POSIX)
    chemins = re.findall(r"[A-Za-z]:[\\/][^\s\"']*", publie)
    assert chemins == [], f"chemin machine publie : {chemins}"
    # la provenance des trois bras ne retient que la forme de la requete
    for bras in ("B", "C", "D"):
        requete = rapport["provenance"][bras]["requete"]
        assert set(requete) == {"messages", "system", "tools", "max_tokens"}
    # le document scelle est cite relativement a la racine du depot
    assert rapport["doc"] == "docs/genai/pt16-sleep-dreaming-memoire-pre-enregistrement.md"


@pytest.mark.skipif(not ARTEFACTS.is_dir(),
                    reason="artefact de la passe de reference absent du depot")
def test_le_compte_rendu_publie_est_identique_au_rendu():
    """Aucune valeur chiffree du compte rendu n'est saisie a la main : le
    document publie est celui que le moteur de rendu produit de l'artefact."""
    rapport, sorties = _artefacts()
    tableaux = rep.rendre_tableaux(rapport, SCELLE, sorties)
    ecarts = rep.verifier(COMPTE_RENDU.read_bytes().decode("utf-8"), tableaux)
    assert ecarts == [], f"tableaux divergents du rendu : {ecarts}"


def test_la_portee_du_drapeau_promotion_est_ecrite():
    """Le drapeau `promotion` porte sa portee : un lecteur machine ne peut
    pas le lire comme une passe valide."""
    rapport = {"promotion": True, "passe_valide": False,
               "genere_le": "2026-01-01T00:00:00+00:00"}
    porte = rep.porter_promotion(rapport)
    assert porte["promotion_portee"] == "critere_du_scelle"
    # le champ est pose juste apres le drapeau qu'il cadre
    cles = list(porte)
    assert cles[cles.index("promotion") + 1] == "promotion_portee"
    # aucune mesure n'est touchee
    assert porte["passe_valide"] is False
    assert porte["genere_le"] == "2026-01-01T00:00:00+00:00"
    # l'operation est idempotente
    assert rep.porter_promotion(porte) == porte


def test_la_portee_demandee_remplace_celle_qui_est_deja_ecrite():
    """`--valeur` est un contrat, pas une decoration : sur un rapport qui
    porte deja le champ, la valeur demandee s'ecrit et reste a sa place."""
    rapport = {"promotion": True, "promotion_portee": "critere_du_scelle",
               "passe_valide": False}
    porte = rep.porter_promotion(rapport, "PORTEE_DEMANDEE")
    assert porte["promotion_portee"] == "PORTEE_DEMANDEE"
    cles = list(porte)
    assert cles[cles.index("promotion") + 1] == "promotion_portee"
    assert porte["passe_valide"] is False
    # le rapport d'entree n'est pas mute
    assert rapport["promotion_portee"] == "critere_du_scelle"


@pytest.mark.skipif(not ARTEFACTS.is_dir(),
                    reason="artefact de la passe de reference absent du depot")
def test_l_artefact_de_reference_donne_la_portee_de_promotion():
    """L'artefact de la passe porte la portee, et la passe reste invalide :
    `promotion: true` ne dit pas que la passe est valide."""
    rapport, _ = _artefacts()
    assert rapport["promotion_portee"] == "critere_du_scelle"
    assert rapport["promotion"] is True
    assert rapport["passe_valide"] is False
