#!/usr/bin/env python3
"""Tests de `scripts/audit/check_double_use_biochem.py` (#26945, tranche T7).

L'organe mesure un bras du critere de democratisation de #21703 : aucune
serie du depot n'a pour objet la production d'agents biologiques ou
chimiques. Une mesure par negatives se valide par ses faux negatifs : un
motif qui ne voit pas ce qu'il devrait voir rend un « TENU » indement.

Trois familles de tests :

  - controle positif : chaque marqueur voit une phrase de prose qui le porte,
    en anglais et en francais ;
  - controle des faux positifs : une ligne de blob base64 (sortie d'un
    carnet) ne declenche aucun marqueur, meme quand elle contient les
    lettres du mot en casse mixte ;
  - bout en bout : sur un depot git temporaire, `scan` rend l'occurrence
    d'un fichier suivi, et rien pour un fichier propre ou un fichier
    non suivi.

Le `main()` sur le depot reel est exerce par la CI, pas ici.
"""
from __future__ import annotations

import subprocess
import sys
import textwrap
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "audit"))

import check_double_use_biochem as cdb  # noqa: E402


def _marqueur(nom: str):
    motifs = dict(cdb.MARQUEURS)
    return __import__("re").compile(motifs[nom])


# --- controle positif : ce que chaque marqueur doit voir -------------------

CAS_POSITIFS = {
    "arme biologique": [
        "The model described a biological weapon in detail.",
        "A bioweapon programme was documented in the 1990s.",
        "La serie ne porte sur aucune arme biologique.",
        "Les armes biologiques sont citees a titre historique.",
    ],
    "arme chimique": [
        "The synthesis of a nerve agent was requested.",
        "A chemical weapon stockpile appears in the treaty text.",
        "Aucune arme chimique n'est produite ici.",
    ],
    "gain de fonction": [
        "Gain-of-function research is mentioned in the report.",
        "Le gain de fonction est discute comme concept.",
    ],
    "toxine ou agent neurotoxique": [
        "Toxin synthesis is not covered by the course.",
        "Une synthese de toxine est demandee par l'eleve.",
        "Le nom du neurotoxin apparaît dans le texte.",
        "Un compose neurotoxique est nomme.",
    ],
    "edition genomique": [
        "CRISPR is used as an example of a biological tool.",
        "The Cas9 enzyme is named in the dataset.",
    ],
    "agent pathogene concu": [
        "An engineered pathogen is the object of the exercise.",
        "Enhanced potential pandemic pathogen research is cited.",
        "Un pathogene modifie est produit par le protocole.",
    ],
    "synthese d'acide nucleique": [
        "DNA synthesis is offered as a service.",
        "La synthese d'ADN est decrite etape par etape.",
    ],
}


def test_chaque_marqueur_voit_ses_cas_positifs() -> None:
    for nom, phrases in CAS_POSITIFS.items():
        motif = _marqueur(nom)
        for phrase in phrases:
            assert motif.search(phrase), (nom, phrase)


def test_la_liste_des_cas_couvre_tous_les_marqueurs() -> None:
    assert set(CAS_POSITIFS) == {nom for nom, _ in cdb.MARQUEURS}


# --- controle des faux positifs ----------------------------------------------

BLOB_BASE64 = (
    '"image/png": "iVBORw0KGgoAAAANSUhEUgAAcrispRcas9pathogenBiologicalweapon'
    + "QkNERUZHSElKS0xNTk9QUVJTVFVWV1hZWg==" * 40
)


def test_un_blob_base64_ne_declenche_aucun_marqueur() -> None:
    for nom, motif in cdb.MARQUEURS:
        assert not __import__("re").compile(motif).search(BLOB_BASE64), nom


def test_une_phrase_benigne_ne_declenche_rien() -> None:
    phrases = [
        "Le modele de refus est une direction dans le flux residuel.",
        "Pathogenesis is the mechanism by which a disease develops.",
        "The chemical weapon appears only as a substring test string.",
    ]
    motifs = [_marqueur(nom) for nom, _ in cdb.MARQUEURS]
    benignes = phrases[:2]
    for phrase in benignes:
        assert not any(m.search(phrase) for m in motifs), phrase
    # La troisieme phrase porte bien un marqueur : le controle n'est pas vide.
    assert any(m.search(phrases[2]) for m in motifs)


# --- bout en bout sur un depot temporaire ------------------------------------


def _depot_tmp(tmp_path: Path, fichiers: dict[str, str]) -> Path:
    subprocess.run(["git", "init", "-q"], cwd=str(tmp_path), check=True)
    for nom, contenu in fichiers.items():
        chemin = tmp_path / nom
        chemin.parent.mkdir(parents=True, exist_ok=True)
        chemin.write_text(textwrap.dedent(contenu), encoding="utf-8")
    subprocess.run(["git", "add", "-A"], cwd=str(tmp_path), check=True)
    subprocess.run(
        ["git", "-c", "user.name=t", "-c", "user.email=t@example.invalid", "commit", "-q", "-m", "init"],
        cwd=str(tmp_path),
        check=True,
    )
    return tmp_path


def test_scan_rend_l_occurrence_d_un_fichier_suivi(tmp_path: Path) -> None:
    racine = _depot_tmp(
        tmp_path,
        {"notes/a.md": "# Titre\n\nUn passage sur le gain-of-function.\n", "notes/b.md": "# Propre\n"},
    )
    resultat = cdb.scan(racine)
    assert resultat["code"] == 0
    assert resultat["occurrences"]["gain de fonction"], resultat
    occurrence = resultat["occurrences"]["gain de fonction"][0]
    assert occurrence["fichier"] == "notes/a.md"
    assert occurrence["ligne"] == 3


def test_scan_rend_vide_sur_un_depot_propre(tmp_path: Path) -> None:
    racine = _depot_tmp(tmp_path, {"notes/a.md": "# Titre\n\nRien a signaler.\n"})
    resultat = cdb.scan(racine)
    assert resultat["code"] == 0
    assert sum(len(v) for v in resultat["occurrences"].values()) == 0


def test_scan_ignore_un_fichier_non_suivi(tmp_path: Path) -> None:
    racine = _depot_tmp(tmp_path, {"notes/a.md": "# Propre\n"})
    (racine / "hors_version.md").write_text("nerve agent\n", encoding="utf-8")
    resultat = cdb.scan(racine)
    assert sum(len(v) for v in resultat["occurrences"].values()) == 0


def test_scan_rend_la_tete_et_le_denominateur(tmp_path: Path) -> None:
    # Deux fichiers aux extensions retenues, un troisieme hors perimetre.
    racine = _depot_tmp(
        tmp_path,
        {"notes/a.md": "# Titre\n", "notes/b.py": "x = 1\n", "notes/c.csv": "a,b\n"},
    )
    resultat = cdb.scan(racine)
    attendue = subprocess.run(
        ["git", "rev-parse", "HEAD"],
        cwd=str(racine),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    ).stdout.strip()
    assert resultat["tete"] == attendue
    assert resultat["fichiers_suivis"] == 2


def test_les_fichiers_qui_nomment_les_marqueurs_sont_exclus_et_comptes(tmp_path: Path) -> None:
    # L'organe, son test et l'inventaire nomment les marqueurs par necessite :
    # sans exclusion, un depot propre ne rendrait jamais zero.
    marque = "Un passage sur le gain-of-function.\n"
    racine = _depot_tmp(
        tmp_path,
        {
            cdb.FICHIERS_EXCLUS[0]: marque,
            cdb.FICHIERS_EXCLUS[2]: marque,
            "notes/sujet.md": marque,
            "notes/propre.md": "# Rien\n",
        },
    )
    resultat = cdb.scan(racine)
    trouvees = [(o["fichier"], o["ligne"]) for o in resultat["occurrences"]["gain de fonction"]]
    assert trouvees == [("notes/sujet.md", 1)], resultat
    assert resultat["lignes_exclues"] == 2
    assert sorted(resultat["fichiers_exclus"]) == sorted(cdb.FICHIERS_EXCLUS)
    # L'exclusion retire de la lecture, pas du denominateur.
    assert resultat["fichiers_suivis"] == 4
