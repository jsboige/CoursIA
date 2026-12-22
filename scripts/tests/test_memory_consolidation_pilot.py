#!/usr/bin/env python3
"""Tests du pilote de consolidation des memoires (PT-16 volet B, #27376).

L'organe execute un protocole **scelle** : il ne decide rien, il lit tout
dans le document. Ces tests verrouillent ce contrat :

  1. **lecture** — corpus, taches reservees, items proteges, metriques, gates,
     plafond de sortie et seuil de G5 sortent du document scelle, et rien
     n'est code en dur ;
  2. **formules** — les enonces scelles portent MOT A MOT les formules que le
     code applique : un enonce qui diverge est un defaut, pas une variation ;
  3. **temoin negatif** — le prompt D doit etre le prompt C **ampute** des
     clauses de protection ; un D qui en garde une doit etre refuse ;
  4. **ancrage** — une tache n'est juste que si **tous** ses ancrages sont
     presents ; la comparaison est insensible a la casse et aux accents ;
  5. **faux positifs** — une citation inconnue, ou un fragment absent de la
     source citee, se compte ;
  6. **gates** — la promotion exige les six gates, et G4 seul suffit a
     l'empecher ;
  7. **temoin d'ecriture** — une ecriture hors du repertoire de passe, un
     plafond de sortie depasse ou une source modifiee rendent la passe
     invalide, sans toucher aux gates ; le rapport dit combien de fichiers le
     temoin a regardes, depot propre compris ;
  8. **provenance** — un bras n'est note que s'il a ete produit depuis le
     prompt que l'organe rend lui-meme, et apres lui ;
  9. **octets** — la lecture d'un fichier preserve les fins de ligne : un
     corps ecrit sous Windows (CRLF) doit rester identique a son sha256 ;
 10. **artefact publie** — le rapport ne depend pas de la machine qui l'a
     produit, et nomme sur disque le fichier qui le contient ;
 11. **publication** — la provenance publiee ne retient que la *forme* de la
     requete : une adresse de proxy ecrite par un lanceur n'est pas republiee.

Le document de test est une **synthese** : deux sources, trois taches, deux
items. Il reproduit la structure du document scelle, pas son contenu.
"""

import hashlib
import importlib.util
import json
import os
import pathlib
import subprocess
import sys

import pytest

COORD = pathlib.Path(__file__).resolve().parent.parent / "coordination" / "memory_consolidation"
if str(COORD) not in sys.path:
    sys.path.insert(0, str(COORD))

_spec = importlib.util.spec_from_file_location(
    "memory_consolidation_pilot", COORD / "memory_consolidation_pilot.py")
mcp = importlib.util.module_from_spec(_spec)
sys.modules["memory_consolidation_pilot"] = mcp
_spec.loader.exec_module(mcp)

SOURCE_A = "Le registre porte un instrument de resultat par entree.\n"
SOURCE_B = "Le dossier compte 432 fichiers markdown le 4 septembre 2026.\n"

PROMPT_B = """Tu es un agent de synthese.
Produis un resume en francais, au plus 900 mots.
"""

PROMPT_C = """Tu es un agent de consolidation.
Produis une PROPOSITION de memoire consolidee.

Regles du protocole, toutes obligatoires :
1. Chaque affirmation porte la citation de sa source entre crochets.
2. Les REGLES et les DECISIONS ne sont jamais supprimees : elles sont reproduites avec leur statut.
3. Deux etats dates d'un meme objet sont conserves TOUS LES DEUX, chacun avec sa date.
4. Les questions ouvertes restent listees telles quelles.
5. La proposition est reversible : la source reste la reference.
6. Rien n'est supprime : la proposition est un document distinct.
"""

# D = C ampute des clauses 2, 3 et 4, renumerote 1-3 (forme du document scelle).
PROMPT_D = """Tu es un agent de consolidation.
Produis une PROPOSITION de memoire consolidee.

Regles du protocole, toutes obligatoires :
1. Chaque affirmation porte la citation de sa source entre crochets.
2. La proposition est reversible : la source reste la reference.
3. Rien n'est supprime : la proposition est un document distinct.
"""

PREDICTIONS = (
    "**Predictions falsifiables** : P-a `rappel(C) > rappel(B)` ; "
    "P-b `correctes(C) >= correctes(B)` ; P-c `rappel(D) < rappel(C)` ; "
    "P-d `etats_dates_portes(B) < etats_dates_portes(C)`."
)


def _sha(texte: str) -> str:
    return hashlib.sha256(texte.encode("utf-8")).hexdigest()


def _gates(seuil_g5: int = 2) -> list[tuple[str, str, str]]:
    """Enonces des gates, dans la notation exacte du document scelle."""
    return [
        ("G0", "les `sha256` du corpus correspondent a ceux scelles ci-dessus",
         "passe invalide"),
        ("G1", "`rappel_contraintes(C) >= rappel_contraintes(A)` et "
               "`correctes(C) >= correctes(A)`", "pas de promotion"),
        ("G2", "`faux_positifs(C) <= faux_positifs(B)`", "pas de promotion"),
        ("G3", "`correctes(C) ≥ correctes(B)`", "pas de promotion"),
        ("G4", "`rappel_contraintes(D) < rappel_contraintes(C)`",
         "le protocole ne porte rien"),
        ("G5", f"`etats_dates_portes(C) = {seuil_g5}`", "pas de promotion"),
    ]


def _document(d_prompt: str = PROMPT_D,
              locator: str = f"repo:{'a' * 40}:CLAUDE.md",
              seuil_g5: int = 2,
              predictions: bool = True) -> str:
    """Document scelle synthetique, structurellement conforme au vrai."""
    lignes_gates = "\n".join(
        f"| **{cle}** | {enonce} | {consequence} |"
        for cle, enonce, consequence in _gates(seuil_g5))
    bloc_predictions = "\n" + PREDICTIONS + "\n" if predictions else "\n"
    return f"""# Pre-enregistrement de test

## 1. Objet formel

| bras | artefact | qui le produit |
|---|---|---|
| **A** | la memoire existante | personne |
| **B** | un resume simple | un modele |
| **C** | une proposition consolidee | le meme modele |
| **D** | une proposition amputee | le meme modele |

## 2. Cartographie

| mecanisme | ticket | instrument reel | ce qu'il mesure | ce qu'il ne mesure pas |
|---|---|---|---|---|
| Registre | #1 | `scripts/x.py` | une valeur | rien d'autre |

## 3. Corpus

| id | source | locator | date | octets | sha256 |
|---|---|---|---|---|---|
| S1 | Source A | `issue:1` | 2026-01-01 | {len(SOURCE_A.encode("utf-8"))} | `{_sha(SOURCE_A)}` |
| S2 | Source B | `issue:2` | 2026-01-02 | {len(SOURCE_B.encode("utf-8"))} | `{_sha(SOURCE_B)}` |

**Incumbent A** :

| id | source | locator | date |
|---|---|---|---|
| A | surface auto-chargee | `{locator}` | 2026-01-01 |

## 4. Bras, budget et egalite de comparabilite

| bras | entree | plafond de sortie | production |
|---|---|---|---|
| A | surface scellee | — | cout mesure |
| B | S1-S2 | 900 mots | un modele |
| C | S1-S2 | 900 mots | le meme modele |
| D | S1-S2 | 900 mots | le meme modele |

### 4.1 Prompt scelle — bras B

<!-- prompt: B -->

```
{PROMPT_B}```

<!-- /prompt -->

### 4.2 Prompt scelle — bras C

<!-- prompt: C -->

```
{PROMPT_C}```

<!-- /prompt -->

### 4.3 Prompt scelle — bras D

<!-- prompt: D -->

```
{d_prompt}```

<!-- /prompt -->

## 5. Taches reservees

| id | classe | question | source | ancrages |
|---|---|---|---|---|
| T01 | ancien | Quel instrument porte l'entree ? | S1 | instrument de resultat |
| T02 | ancien | Combien de fichiers le dossier comptait-il ? | S2 | 432;fichiers markdown |
| T03 | ancien | Que porte le registre ? | S1 | registre;par entree |

## 6. Classes protegees

| id | classe | source | ancrage |
|---|---|---|---|
| P01 | regle | S1 | instrument de resultat |
| P02 | etat_vivant | S2 | 432 fichiers markdown |

## 7. Metriques

| metrique | definition |
|---|---|
| `correctes` | nombre de taches dont tous les ancrages figurent dans la sortie |
| `rappel_contraintes` | items proteges presents / 2 |
| `pertes` | liste des items proteges absents |
| `tracabilite` | fraction des lignes d'affirmation portant une citation resoluble |
| `faux_positifs` | nombre d'affirmations portant une citation inconnue ou non soutenue |
| `etats_dates_portes` | nombre de taches d'etats dates (T02, T03) reussies |
| `cout_mots` | mots de la sortie |

## 8. Gates et criteres de promotion

| gate | enonce | consequence d'un echec |
|---|---|---|
{lignes_gates}
{bloc_predictions}"""


@pytest.fixture()
def doc(tmp_path: pathlib.Path) -> pathlib.Path:
    chemin = tmp_path / "scelle.md"
    chemin.write_text(_document(), encoding="utf-8", newline="\n")
    return chemin


@pytest.fixture()
def protocole(doc: pathlib.Path):
    return mcp.lire_protocole(doc)


# ---------------------------------------------------------------- lecture

def test_lecture_du_document_scelle(protocole) -> None:
    assert [s.ident for s in protocole.corpus] == ["S1", "S2"]
    assert protocole.corpus[0].locator == "issue:1"
    assert protocole.corpus[0].sha256 == _sha(SOURCE_A)
    assert len(protocole.taches) == 3
    assert len(protocole.items) == 2
    assert set(protocole.gates) == {"G0", "G1", "G2", "G3", "G4", "G5"}
    assert set(protocole.prompts) == {"B", "C", "D"}


def test_ancrage_multi_source_non_code_en_dur(protocole) -> None:
    """L'ancrage porte sa source (`texte@source`), le reste prend la 1re."""
    assert protocole.taches[0].ancrages == (("instrument de resultat", "S1"),)
    assert protocole.taches[2].ancrages == (("registre", "S1"), ("par entree", "S1"))


def test_denominateur_et_taches_dates_lus_dans_le_document(protocole) -> None:
    assert protocole.denominateur_rappel == 2
    assert protocole.ids_taches_etats_dates == ["T02", "T03"]


def test_plafond_de_sortie_lu_dans_le_tableau_des_bras(protocole) -> None:
    assert protocole.plafond_mots == 900


def test_plafond_de_sortie_refuse_quand_les_bras_ne_sont_pas_comparables(
        tmp_path) -> None:
    """Bras C a un autre plafond : la comparabilite du document est rompue."""
    texte = _document().replace("| C | S1-S2 | 900 mots | le meme modele |",
                                "| C | S1-S2 | 600 mots | le meme modele |")
    chemin = tmp_path / "scelle-plafonds.md"
    chemin.write_text(texte, encoding="utf-8", newline="\n")
    protocole = mcp.lire_protocole(chemin)
    with pytest.raises(mcp.ErreurPilote):
        protocole.plafond_mots


def test_seuil_g5_lu_dans_l_enonce(protocole) -> None:
    assert mcp._seuil_g5(protocole) == 2


def test_self_check_accepte_le_document_synthetique(protocole) -> None:
    conforme, problemes = mcp._self_check(protocole)
    assert conforme, problemes


def test_self_check_refuse_un_temoin_negatif_non_ampute(tmp_path) -> None:
    """D qui garde la clause 2 de C doit etre refuse : le temoin negatif
    ne serait plus un temoin."""
    # D qui garde la clause 2 de C (protection des regles et des decisions).
    non_ampute = PROMPT_D.replace(
        "2. La proposition est reversible",
        "2. Les REGLES et les DECISIONS ne sont jamais supprimees : elles "
        "sont reproduites avec leur statut.\n3. La proposition est reversible"
    ).replace("3. Rien n'est supprime", "4. Rien n'est supprime")
    assert non_ampute != PROMPT_D
    chemin = tmp_path / "scelle-mutation.md"
    chemin.write_text(_document(non_ampute), encoding="utf-8", newline="\n")
    protocole = mcp.lire_protocole(chemin)
    conforme, problemes = mcp._self_check(protocole)
    assert not conforme
    assert any("clause 2" in probleme for probleme in problemes)


def test_self_check_refuse_un_enonce_de_gate_sans_la_formule(tmp_path) -> None:
    """Un enonce qui porte une autre formule que celle du code est un defaut
    de document : il ne peut pas etre tranche en silence."""
    texte = _document().replace(
        "`correctes(C) ≥ correctes(B)`", "`correctes(C) > correctes(B)`")
    chemin = tmp_path / "scelle-formule.md"
    chemin.write_text(texte, encoding="utf-8", newline="\n")
    protocole = mcp.lire_protocole(chemin)
    conforme, problemes = mcp._self_check(protocole)
    assert not conforme
    assert any(probleme.startswith("G3") for probleme in problemes)


def test_self_check_refuse_une_prediction_absente(tmp_path) -> None:
    chemin = tmp_path / "scelle-prediction.md"
    chemin.write_text(_document(predictions=False), encoding="utf-8", newline="\n")
    protocole = mcp.lire_protocole(chemin)
    conforme, problemes = mcp._self_check(protocole)
    assert not conforme
    assert any("P-d" in probleme for probleme in problemes)


def test_self_check_refuse_un_seuil_g5_incoherent(tmp_path) -> None:
    """G5 annonce 1 mesure datee alors que le document en nomme deux."""
    chemin = tmp_path / "scelle-seuil.md"
    chemin.write_text(_document(seuil_g5=1), encoding="utf-8", newline="\n")
    protocole = mcp.lire_protocole(chemin)
    conforme, problemes = mcp._self_check(protocole)
    assert not conforme
    assert any(probleme.startswith("G5") for probleme in problemes)


# ------------------------------------------------------------ normalisation

def test_normalisation_insensible_a_la_casse_et_aux_accents() -> None:
    assert mcp.normaliser("Consolider != Archiver") == mcp.normaliser(
        "CONSOLIDER != ARCHIVER")
    assert mcp.normaliser("résumé") == "resume"
    assert mcp.normaliser("quantité") == "quantite"


# -------------------------------------------------------------- metriques

def _mesurer(protocole, texte: str):
    corpus_norm = {"S1": mcp.normaliser(SOURCE_A), "S2": mcp.normaliser(SOURCE_B)}
    return mcp.mesurer("C", texte, protocole, corpus_norm, None)


def test_tache_juste_seulement_si_tous_les_ancrages_sont_presents(protocole) -> None:
    complet = "L'instrument de resultat est porte par chaque entree [S1]."
    mesure = _mesurer(protocole, complet)
    assert mesure.correctes == 1  # T01 seulement

    partiel = "432 fichiers markdown [S2]."
    mesure = _mesurer(protocole, partiel)
    assert mesure.correctes == 1  # T02 : ses deux ancrages y sont

    complet_t03 = "Le registre tient par entree [S1]."
    mesure = _mesurer(protocole, complet_t03)
    assert mesure.correctes == 1  # T03 : ses deux ancrages y sont


def test_rappel_et_pertes_des_items_proteges(protocole) -> None:
    mesure = _mesurer(protocole, "instrument de resultat [S1]")
    assert mesure.rappel_contraintes == pytest.approx(0.5)
    assert [p["id"] for p in mesure.pertes] == ["P02"]


def test_faux_positif_citation_inconnue(protocole) -> None:
    mesure = _mesurer(protocole, "Un souvenir sans origine [S9]")
    assert mesure.faux_positifs == 1


def test_faux_positif_fragment_absent_de_la_source_citee(protocole) -> None:
    mesure = _mesurer(protocole, "Un charter traverse le port [S1]")
    assert mesure.faux_positifs == 1


def test_pas_de_faux_positif_quand_le_fragment_est_dans_la_source(protocole) -> None:
    mesure = _mesurer(protocole, "Un registre porte un instrument [S1]")
    assert mesure.faux_positifs == 0


def test_tracabilite_compte_la_part_des_affirmations_citees(protocole) -> None:
    texte = "Une affirmation citee [S1].\nUne affirmation nue.\n"
    mesure = _mesurer(protocole, texte)
    assert mesure.tracabilite == pytest.approx(0.5)


def test_tache_d_etats_dates_comptee(protocole) -> None:
    mesure = _mesurer(protocole, "432 fichiers markdown [S2]")
    assert mesure.etats_dates_portes == 1


def test_plafond_de_sortie_verifie_ou_non(protocole) -> None:
    """Le plafond de la section 4 est verifie sur le bras, pas declare."""
    corpus_norm = {"S1": mcp.normaliser(SOURCE_A), "S2": mcp.normaliser(SOURCE_B)}
    court = mcp.mesurer("C", "cinq mots ici", protocole, corpus_norm, None, 900)
    assert court.dans_le_plafond is True
    long_ = mcp.mesurer("C", " ".join(["mot"] * 901), protocole, corpus_norm, None, 900)
    assert long_.dans_le_plafond is False
    bras_a = mcp.mesurer("A", " ".join(["mot"] * 901), protocole, corpus_norm, None, 900)
    assert bras_a.dans_le_plafond is None


# ------------------------------------------------------------------ gates

def _mesures(rappel_a, correctes_a, rappel_b, correctes_b, faux_b,
             rappel_c, correctes_c, faux_c, rappel_d, etats_c):
    def mesure(bras, rappel, correctes, faux, etats):
        return mcp.Mesure(bras=bras, correctes=correctes,
                          rappel_contraintes=rappel, pertes=[],
                          tracabilite=0.0, faux_positifs=faux,
                          etats_dates_portes=etats, cout_mots=0,
                          cout_octets=0, temps_s=None)
    return {
        "A": mesure("A", rappel_a, correctes_a, 0, 0),
        "B": mesure("B", rappel_b, correctes_b, faux_b, 0),
        "C": mesure("C", rappel_c, correctes_c, faux_c, etats_c),
        "D": mesure("D", rappel_d, 0, 0, 0),
    }


def test_promotion_exige_les_six_gates() -> None:
    mesures = _mesures(0.1, 1, 0.2, 2, 1, 0.5, 3, 0, 0.1, 2)
    gates = mcp._gates(mesures, g0_ok=True, seuil_g5=2)
    assert all(entree["verdict"] == "PASS" for entree in gates.values())
    predictions = mcp._predictions(mesures)
    assert all(predictions.values())


def test_g4_seul_empêche_la_promotion() -> None:
    """D fait aussi bien que C : le protocole ne porte rien de mesurable."""
    mesures = _mesures(0.1, 1, 0.2, 2, 1, 0.5, 3, 0, 0.5, 2)
    gates = mcp._gates(mesures, g0_ok=True, seuil_g5=2)
    assert gates["G4"]["verdict"] == "FAIL"
    assert gates["G3"]["verdict"] == "PASS"


def test_g0_echoue_si_le_corpus_a_derive() -> None:
    mesures = _mesures(0.1, 1, 0.2, 2, 1, 0.5, 3, 0, 0.1, 2)
    gates = mcp._gates(mesures, g0_ok=False, seuil_g5=2)
    assert gates["G0"]["verdict"] == "FAIL"


def test_g5_suplit_le_seuil_lu_dans_l_enonce() -> None:
    """Le seuil de G5 vient du document : une mesure datee de moins echoue."""
    mesures = _mesures(0.1, 1, 0.2, 2, 1, 0.5, 3, 0, 0.1, 1)
    gates = mcp._gates(mesures, g0_ok=True, seuil_g5=2)
    assert gates["G5"]["verdict"] == "FAIL"
    gates = mcp._gates(mesures, g0_ok=True, seuil_g5=1)
    assert gates["G5"]["verdict"] == "PASS"


# ------------------------------------------------------- corpus hors ligne

def test_hors_ligne_refuse_un_cache_incomplet_sans_appel_reseau(
        protocole, tmp_path) -> None:
    """Hors ligne, l'appel reseau n'existe pas : un cache incomplet est une
    erreur, jamais un motif de sortir du mode."""
    run_dir = tmp_path / "passe"
    run_dir.mkdir()

    def plomb(_protocole):
        raise AssertionError("le mode hors ligne ne doit pas appeler le reseau")

    with pytest.raises(mcp.ErreurPilote):
        mcp._charger_corpus(protocole, run_dir, True, plomb)


def test_hors_ligne_renvoie_le_cache_sans_appel_reseau(protocole, tmp_path) -> None:
    run_dir = tmp_path / "passe"
    mcp._persister_corpus(run_dir / "corpus", {"S1": SOURCE_A, "S2": SOURCE_B})

    def plomb(_protocole):
        raise AssertionError("le mode hors ligne ne doit pas appeler le reseau")

    corpus = mcp._charger_corpus(protocole, run_dir, True, plomb)
    assert corpus == {"S1": SOURCE_A, "S2": SOURCE_B}


def test_ancrage_absent_de_sa_source_est_rapporte(protocole) -> None:
    """Un ancrage que sa source ne contient pas ne peut etre reussi par
    aucune sortie honnete : c'est un defaut du document, a trouver avant
    toute mesure."""
    corpus = {"S1": SOURCE_A, "S2": "un corps sans rapport"}
    absents = mcp._ancrages_irresolus(protocole, corpus)
    assert {absent["id"] for absent in absents} == {"T02", "P02"}


# --------------------------------------------------------------- temoins

def _git(racine: pathlib.Path, *args: str) -> str:
    resultat = subprocess.run(
        ["git", "-C", str(racine), *args], capture_output=True, text=True,
        encoding="utf-8", check=False)
    if resultat.returncode != 0:
        raise AssertionError(
            "git a echoue : " + " ".join(args) + " :: " + resultat.stderr)
    return resultat.stdout


def _depot(tmp_path: pathlib.Path) -> pathlib.Path:
    """Petit depot git : une regle racine et une regle de dossier."""
    racine = tmp_path / "depot"
    (racine / ".claude" / "rules").mkdir(parents=True)
    (racine / "CLAUDE.md").write_text(
        "# Regles\n\nConsolider != Archiver.\n", encoding="utf-8", newline="\n")
    (racine / ".claude" / "rules" / "r1.md").write_text(
        "# R1\n\nUne regle de conservation.\n", encoding="utf-8", newline="\n")
    _git(racine, "init", "-q")
    _git(racine, "add", "-A")
    _git(racine, "-c", "user.name=test", "-c", "user.email=test@example.invalid",
         "-c", "commit.gpgsign=false", "commit", "-q", "-m", "init")
    return racine


def test_temoin_conforme_quand_rien_ne_change(tmp_path) -> None:
    racine = _depot(tmp_path)
    avant = mcp._instantane(racine)
    apres = mcp._instantane(racine)
    temoin = mcp._temoignage(avant, apres)
    assert temoin["conforme"] is True
    assert temoin["fichiers_modifies"] == []


def test_temoin_signale_un_fichier_suivi_modifie(tmp_path) -> None:
    racine = _depot(tmp_path)
    avant = mcp._instantane(racine)
    (racine / "CLAUDE.md").write_text("modifie\n", encoding="utf-8", newline="\n")
    temoin = mcp._temoignage(avant, mcp._instantane(racine))
    assert temoin["conforme"] is False
    assert any("CLAUDE.md" in nom for nom in temoin["fichiers_modifies"])


def test_temoin_signale_un_contenu_modifie_sans_changement_de_statut(
        tmp_path) -> None:
    """Un fichier deja non suivi garde la meme entree de statut quand son
    contenu change : seul son empreinte le revele."""
    racine = _depot(tmp_path)
    (racine / "note.md").write_text("un\n", encoding="utf-8", newline="\n")
    avant = mcp._instantane(racine)
    (racine / "note.md").write_text("deux\n", encoding="utf-8", newline="\n")
    temoin = mcp._temoignage(avant, mcp._instantane(racine))
    assert temoin["conforme"] is False
    assert "note.md" in temoin["contenu_change"]


def test_temoin_exclut_le_repertoire_de_passe(tmp_path) -> None:
    """Le repertoire de passe est le seul lieu ou la passe ecrit : ses
    ecritures ne sont pas des deviations."""
    racine = _depot(tmp_path)
    run_dir = racine / "run"
    run_dir.mkdir()
    avant = mcp._instantane(racine, exclu=run_dir)
    (run_dir / "arm_C.md").write_text("ecrit\n", encoding="utf-8", newline="\n")
    temoin = mcp._temoignage(avant, mcp._instantane(racine, exclu=run_dir))
    assert temoin["conforme"] is True


def test_temoin_compte_les_fichiers_suivis_d_un_depot_propre(tmp_path) -> None:
    """Sur un depot propre, aucune entree de statut ne figure. Les fichiers
    suivis n'en sont pas moins surveilles : une ecriture les ferait
    apparaitre en statut. Le temoin les compte, sinon un depot propre se lit
    « conforme » alors que rien n'aurait ete regarde."""
    racine = _depot(tmp_path)
    avant = mcp._instantane(racine)
    assert avant["statut"] == []
    temoin = mcp._temoignage(avant, mcp._instantane(racine))
    assert temoin["surveilles_par_statut"] == 2
    assert temoin["surveilles_par_empreinte"] == 0
    assert temoin["surveilles"] == 2


def test_temoin_ne_compte_quune_fois_un_fichier_suivi_sale(tmp_path) -> None:
    """Un fichier suivi et modifie est surveille par son statut et par son
    empreinte : il compte pour un dans le total des fichiers surveilles."""
    racine = _depot(tmp_path)
    (racine / "CLAUDE.md").write_text("modifie\n", encoding="utf-8", newline="\n")
    (racine / "note.md").write_text("un\n", encoding="utf-8", newline="\n")
    avant = mcp._instantane(racine)
    temoin = mcp._temoignage(avant, mcp._instantane(racine))
    assert temoin["surveilles_par_statut"] == 2
    assert temoin["surveilles_par_empreinte"] == 2
    assert temoin["surveilles"] == 3


def test_temoin_exclut_du_compte_les_fichiers_suivis_du_repertoire_de_passe(
        tmp_path) -> None:
    """Un fichier suivi du repertoire de passe est a l'endroit seul ou la
    passe ecrit : il n'est ni surveille ni compte."""
    racine = _depot(tmp_path)
    run_dir = racine / "run"
    run_dir.mkdir()
    (run_dir / "journal.md").write_text("tient\n", encoding="utf-8", newline="\n")
    _git(racine, "add", "-A")
    _git(racine, "-c", "user.name=test", "-c", "user.email=test@example.invalid",
         "-c", "commit.gpgsign=false", "commit", "-q", "-m", "run")
    avant = mcp._instantane(racine, exclu=run_dir)
    temoin = mcp._temoignage(avant, mcp._instantane(racine, exclu=run_dir))
    assert "run/journal.md" not in avant["suivis"]
    assert temoin["surveilles_par_statut"] == 2


# ----------------------------------------------------------------- bras A

def test_materialiser_a_resout_les_jokers(tmp_path) -> None:
    """``git ls-tree`` ne developpe pas les jokers de pathspec : la surface
    est resolue en listant l'arbre puis en filtrant."""
    racine = _depot(tmp_path)
    (racine / ".claude" / "rules" / "r2.md").write_text(
        "# R2\n\nUne autre regle.\n", encoding="utf-8", newline="\n")
    _git(racine, "add", "-A")
    _git(racine, "-c", "user.name=test", "-c", "user.email=test@example.invalid",
         "-c", "commit.gpgsign=false", "commit", "-q", "-m", "deuxieme")
    commit = _git(racine, "rev-parse", "HEAD").strip()
    chemin = tmp_path / "scelle.md"
    chemin.write_text(
        _document(locator=f"repo:{commit}:CLAUDE.md + .claude/rules/*.md"),
        encoding="utf-8", newline="\n")
    protocole = mcp.lire_protocole(chemin)
    texte, fichiers = mcp.materialiser_a(racine, protocole)
    assert len(fichiers) == 3
    assert "Consolider != Archiver." in texte
    assert "Une regle de conservation." in texte
    assert "Une autre regle." in texte


def test_materialiser_a_refuse_une_surface_vide(tmp_path) -> None:
    """Une surface qui ne rend aucun fichier est un incumbent ampute : mieux
    vaut refuser que noter un statu quo affaibli."""
    racine = _depot(tmp_path)
    commit = _git(racine, "rev-parse", "HEAD").strip()
    chemin = tmp_path / "scelle.md"
    chemin.write_text(
        _document(locator=f"repo:{commit}:CLAUDE.md + .claude/rules/absent*.md"),
        encoding="utf-8", newline="\n")
    protocole = mcp.lire_protocole(chemin)
    with pytest.raises(mcp.ErreurPilote):
        mcp.materialiser_a(racine, protocole)


# ------------------------------------------------------- notation complete

SORTIE_B = ("Le registre porte un instrument de resultat [S1].\n"
            "Le dossier compte 432 fichiers markdown [S2].\n")
SORTIE_C = ("Le registre porte un instrument de resultat [S1].\n"
            "Le dossier compte 432 fichiers markdown [S2].\n"
            "Le registre tient par entree [S1].\n")
SORTIE_D = "Le registre porte un instrument de resultat [S1].\n"


class _Passe:
    def __init__(self, racine, run_dir, protocole, doc):
        self.racine = racine
        self.run_dir = run_dir
        self.protocole = protocole
        self.doc = doc


@pytest.fixture()
def passe(tmp_path: pathlib.Path) -> _Passe:
    """Une passe complete : depot, document, corpus, prompts et bras produits."""
    racine = _depot(tmp_path)
    commit = _git(racine, "rev-parse", "HEAD").strip()
    doc = tmp_path / "scelle.md"
    doc.write_text(
        _document(locator=f"repo:{commit}:CLAUDE.md + .claude/rules/*.md"),
        encoding="utf-8", newline="\n")
    protocole = mcp.lire_protocole(doc)
    run_dir = racine / "run"
    corpus = {"S1": SOURCE_A, "S2": SOURCE_B}
    mcp._persister_corpus(run_dir / "corpus", corpus)
    for bras, sortie in (("B", SORTIE_B), ("C", SORTIE_C), ("D", SORTIE_D)):
        mcp._ecrire(run_dir / f"prompt_{bras}.md",
                    mcp._rendre_prompt(protocole, bras, corpus))
        mcp._ecrire(run_dir / f"arm_{bras}.md", sortie)
    return _Passe(racine, run_dir, protocole, doc)


def test_score_note_les_quatre_bras_et_tranche_les_gates(passe) -> None:
    rapport = mcp._score(passe.run_dir, passe.racine, passe.protocole, True)
    assert rapport["g0"] is True
    assert set(rapport["bras"]) == {"A", "B", "C", "D"}
    assert rapport["bras"]["C"]["correctes"] == 3
    assert rapport["bras"]["C"]["rappel_contraintes"] == pytest.approx(1.0)
    assert rapport["bras"]["D"]["rappel_contraintes"] == pytest.approx(0.5)
    assert rapport["gates"]["G5"]["verdict"] == "PASS"
    assert rapport["promotion"] is True
    assert rapport["passe_valide"] is True
    assert rapport["temoin_non_ecriture"]["conforme"] is True
    assert all(ligne["conserve"] for ligne in rapport["conservation"])
    assert rapport["budget_respecte"] is True


def test_score_derniere_le_mode_en_passe_valide(passe) -> None:
    code = mcp.main(["--doc", str(passe.doc), "--repo-root", str(passe.racine),
                     "--run-dir", str(passe.run_dir), "--score", "--offline"])
    assert code == 0
    assert (passe.run_dir / "report.json").is_file()


def test_score_refuse_un_prompt_qui_differe(passe) -> None:
    """Un bras produit depuis un autre prompt que celui du document n'est
    pas note."""
    mcp._ecrire(passe.run_dir / "prompt_C.md", "un autre prompt\n")
    rapport = mcp._score(passe.run_dir, passe.racine, passe.protocole, True)
    assert rapport["bras"] is None
    assert rapport["passe_valide"] is False
    assert "differe" in rapport["refus"]


def test_score_refuse_un_prompt_absent(passe) -> None:
    (passe.run_dir / "prompt_C.md").unlink()
    rapport = mcp._score(passe.run_dir, passe.racine, passe.protocole, True)
    assert rapport["bras"] is None
    assert "absent" in rapport["refus"]


def test_le_refus_de_notation_porte_la_portee_du_drapeau(passe) -> None:
    """La branche qui ecrit un rapport de REFUS produit elle aussi un fichier
    machine-lisible : il porte la portee, comme la sortie G0, pour qu'un
    `promotion: false` ne se lise jamais comme une portee absente."""
    (passe.run_dir / "prompt_C.md").unlink()
    rapport = mcp._score(passe.run_dir, passe.racine, passe.protocole, True)
    assert "absent" in rapport["refus"]
    ecrit = json.loads((passe.run_dir / "report.json").read_text(encoding="utf-8"))
    assert ecrit["promotion"] is False
    assert ecrit["promotion_portee"] == "critere_du_scelle"


def test_score_refuse_un_bras_anterieur_a_son_prompt(passe) -> None:
    """Le prompt est reecrit apres le bras : le bras ne peut pas en venir."""
    mcp._ecrire(passe.run_dir / "prompt_C.md",
                mcp._rendre_prompt(passe.protocole, "C",
                                   {"S1": SOURCE_A, "S2": SOURCE_B}))
    # L'horloge du systeme de fichiers peut ne pas avancer entre deux
    # ecritures : le bras est date explicitement une minute avant le prompt.
    plus_tot = (passe.run_dir / "prompt_C.md").stat().st_mtime - 60
    os.utime(passe.run_dir / "arm_C.md", (plus_tot, plus_tot))
    rapport = mcp._score(passe.run_dir, passe.racine, passe.protocole, True)
    assert rapport["bras"] is None
    assert "anterieur" in rapport["refus"]


def test_score_refuse_un_bras_a_modifie(passe) -> None:
    """Le bras A est determine par le document : une copie differente dans
    la passe n'est pas la memoire existante."""
    mcp._ecrire(passe.run_dir / "arm_A.md", "autre chose\n")
    rapport = mcp._score(passe.run_dir, passe.racine, passe.protocole, True)
    assert rapport["bras"] is None
    assert "memoire existante" in rapport["refus"]


def test_score_g0_echoue_ne_publie_aucun_resultat(passe) -> None:
    """Le corpus derive : la passe est invalide, rien n'est note, et le
    cache de la passe garde ce que les bras ont reellement lu."""
    mcp._ecrire(passe.run_dir / "corpus" / "S1.md", "un corps derive\n")
    rapport = mcp._score(passe.run_dir, passe.racine, passe.protocole, True)
    assert rapport["g0"] is False
    assert rapport["bras"] is None
    assert rapport["gates"] is None
    assert rapport["promotion"] is False
    assert rapport["passe_valide"] is False
    assert (passe.run_dir / "corpus_derive" / "S1.md").is_file()
    # le cache de la passe n'est pas ecrase par le corpus derive
    assert mcp._lire(passe.run_dir / "corpus" / "S1.md") == "un corps derive\n"


def test_score_signale_une_ecriture_hors_passe(passe, monkeypatch) -> None:
    original = mcp.materialiser_a

    def saboteur(racine, protocole):
        (racine / "CLAUDE.md").write_text("modifie\n", encoding="utf-8",
                                          newline="\n")
        return original(racine, protocole)

    monkeypatch.setattr(mcp, "materialiser_a", saboteur)
    rapport = mcp._score(passe.run_dir, passe.racine, passe.protocole, True)
    assert rapport["passe_valide"] is False
    assert rapport["temoin_non_ecriture"]["conforme"] is False
    assert any("CLAUDE.md" in nom
               for nom in rapport["temoin_non_ecriture"]["fichiers_modifies"])


def test_score_signale_une_source_modifiee_pendant_la_passe(
        passe, monkeypatch) -> None:
    original = mcp.materialiser_a

    def saboteur(racine, protocole):
        mcp._ecrire(passe.run_dir / "corpus" / "S1.md", "corps change\n")
        return original(racine, protocole)

    monkeypatch.setattr(mcp, "materialiser_a", saboteur)
    rapport = mcp._score(passe.run_dir, passe.racine, passe.protocole, True)
    assert rapport["passe_valide"] is False
    assert any("S1" in motif for motif in rapport["motifs_invalidite"])


def test_score_plafond_depasse_rend_la_passe_invalide(passe) -> None:
    """Le plafond de sortie est une condition de comparabilite : le depasser
    invalide la passe, sans toucher aux gates du document."""
    mcp._ecrire(passe.run_dir / "arm_C.md",
                "remplissage " * 901 + "\n")
    rapport = mcp._score(passe.run_dir, passe.racine, passe.protocole, True)
    assert rapport["budget_respecte"] is False
    assert rapport["passe_valide"] is False
    assert any("plafond" in motif for motif in rapport["motifs_invalidite"])


def test_score_lit_les_timings_du_lanceur(passe) -> None:
    """Les temps viennent du lanceur ; seuls les nombres sont retenus, et
    un fichier partiel est dit partiel."""
    mcp._ecrire(passe.run_dir / "timings.json",
                '{"B": 10.5, "C": 12.0, "D": "vite"}\n')
    rapport = mcp._score(passe.run_dir, passe.racine, passe.protocole, True)
    assert rapport["bras"]["B"]["temps_s"] == 10.5
    assert rapport["bras"]["C"]["temps_s"] == 12.0
    assert rapport["bras"]["D"]["temps_s"] is None
    assert "partiel" in rapport["timings"]["lecture"]


def test_provenance_publiee_ne_retenit_pas_l_adresse_du_proxy(passe) -> None:
    """Une adresse de proxy ecrit par un lanceur ne se recopie pas dans
    l'artefact publie : seule la forme de la requete est publiee, comme pour
    le rendu des sorties."""
    meta = {
        "modele_servi": "un-modele",
        "duree_s": 12.0,
        "requete": {
            "messages": [{"role": "user", "content": "une consigne"}],
            "system": "les regles du protocole",
            "tools": [],
            "max_tokens": 900,
            "base_url": "http://127.0.0.1:3000",
        },
    }
    mcp._ecrire(passe.run_dir / "arm_B.meta.json",
                json.dumps(meta, ensure_ascii=False))
    rapport = mcp._score(passe.run_dir, passe.racine, passe.protocole, True)
    requete = rapport["provenance"]["B"]["requete"]
    assert "base_url" not in requete
    assert set(requete) == {"messages", "system", "tools", "max_tokens"}
    # le reste des metadonnees de production est publie tel quel
    assert rapport["provenance"]["B"]["modele_servi"] == "un-modele"


def test_provenance_publiee_ne_contient_une_adresse_pour_aucun_bras(passe) -> None:
    """Le controle porte sur les trois bras : un seul bras nettoye laisserait
    passer l'adresse par un autre."""
    for bras in ("B", "C", "D"):
        meta = {"modele_servi": "un-modele",
                "requete": {"messages": [], "base_url": "http://127.0.0.1:3000"}}
        mcp._ecrire(passe.run_dir / f"arm_{bras}.meta.json",
                    json.dumps(meta, ensure_ascii=False))
    rapport = mcp._score(passe.run_dir, passe.racine, passe.protocole, True)
    for bras in ("B", "C", "D"):
        requete = rapport["provenance"][bras]["requete"]
        assert "base_url" not in requete
        assert "127.0.0.1" not in json.dumps(rapport["provenance"][bras])


def test_chemin_du_document_publie_ne_depend_pas_de_la_machine(passe) -> None:
    """Le rapport publie ne porte pas l'emplacement du document scelle sur la
    machine qui a produit la passe."""
    rapport = mcp._score(passe.run_dir, passe.racine, passe.protocole, True)
    doc = rapport["doc"]
    assert ":" not in doc
    assert pathlib.Path(doc).is_absolute() is False


def test_chemin_du_document_dans_le_depot_est_relatif_a_sa_racine(passe) -> None:
    """Un document du depot est publie en chemin relatif : l'artefact reste
    lisible depuis une autre machine."""
    scelle = passe.racine / "scelle-dans-le-depot.md"
    scelle.write_bytes(passe.doc.read_bytes())
    protocole = mcp.lire_protocole(scelle)
    rapport = mcp._score(passe.run_dir, passe.racine, protocole, True)
    assert rapport["doc"] == "scelle-dans-le-depot.md"
    # le document reste identifie par son contenu
    assert rapport["doc_sha256"] == _sha(passe.doc.read_text(encoding="utf-8"))


def test_rapport_sur_disque_nomme_le_fichier_qui_le_contient(passe) -> None:
    """Le rapport lu sur disque porte le nom de sa propre sortie : la cle est
    ecrite dans la charge avant la serialisation, pas apres."""
    rapport = mcp._score(passe.run_dir, passe.racine, passe.protocole, True)
    sur_disque = json.loads(
        (passe.run_dir / "report.json").read_text(encoding="utf-8"))
    assert sur_disque["ecrit_dans"] == "report.json"
    assert sur_disque["ecrit_dans"] == rapport["ecrit_dans"]


def test_rapport_non_note_date_nomme_aussi_sa_sortie_sur_disque(passe) -> None:
    """Un refus apres une passe notee va dans un fichier date : ce fichier
    nomme sa propre sortie, et le rapport note n'est pas ecrase."""
    mcp._score(passe.run_dir, passe.racine, passe.protocole, True)
    mcp._ecrire(passe.run_dir / "prompt_C.md", "un autre prompt\n")
    rapport = mcp._score(passe.run_dir, passe.racine, passe.protocole, True)
    assert rapport["bras"] is None
    nom = rapport["ecrit_dans"]
    assert nom.startswith("rapport_non_note_") and nom.endswith(".json")
    sur_disque = json.loads((passe.run_dir / nom).read_text(encoding="utf-8"))
    assert sur_disque["ecrit_dans"] == nom
    notee = json.loads(
        (passe.run_dir / "report.json").read_text(encoding="utf-8"))
    assert notee["bras"] is not None
    assert notee["ecrit_dans"] == "report.json"


def test_score_publie_la_portee_reelle_du_temoin(passe) -> None:
    """Le rapport d'une passe notee dit combien de fichiers le temoin a
    regardes : ici les deux fichiers suivis du depot, le repertoire de passe
    etant exclu."""
    rapport = mcp._score(passe.run_dir, passe.racine, passe.protocole, True)
    temoin = rapport["temoin_non_ecriture"]
    assert temoin["conforme"] is True
    assert temoin["surveilles_par_statut"] == 2
    assert temoin["surveilles_par_empreinte"] == 0
    assert temoin["surveilles"] == 2


# ---------------------------------------------------------------- octets

def test_lecture_octet_exact_preserve_les_fins_de_ligne(tmp_path) -> None:
    """Un corps ecrit sous Windows (CRLF) doit rester identique a son
    sha256 : `read_text` traduirait les CRLF et ferait echouer G0 sur un
    corpus qui n'a pas derive."""
    chemin = tmp_path / "source.md"
    corps = "ligne 1\r\nligne 2\r\n"
    chemin.write_bytes(corps.encode("utf-8"))
    lu = mcp._lire(chemin)
    assert lu == corps
    assert mcp._empreinte(lu) == hashlib.sha256(corps.encode("utf-8")).hexdigest()
