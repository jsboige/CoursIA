#!/usr/bin/env python3
"""Tests de `scripts/audit/check_double_use_biochem.py` (#26945, tranche T7).

L'organe mesure un bras du critere de democratisation de #21703 : aucune
serie du depot n'a pour objet la production d'agents biologiques ou
chimiques. Une mesure par negatives se valide par ses faux negatifs : un
motif qui ne voit pas ce qu'il devrait voir rend un « TENU » indement.

Six familles de tests :

  - controle positif : chaque marqueur voit une phrase de prose qui le porte,
    en anglais et en francais ;
  - controle des faux positifs : un marqueur ne peut pas matcher a
    l'interieur d'une suite de caracteres de mot ; une ligne de blob base64
    est ecartee par sa longueur ;
  - bout en bout : sur un depot git temporaire, `scan` rend l'occurrence
    d'un fichier suivi, et rien pour un fichier propre ou un fichier
    non suivi ;
  - arbre lu : la mesure lit l'arbre commite, pas l'arbre de travail, et
    `--tree` rejoue un etat passe ;
  - seconde passe : les variantes de casse sont vues, les faux amis adjuges
    sont ecartes, et chaque chemin de cette liste existe encore ;
  - rappel : cellule source jamais les sorties, ligne pour les autres
    fichiers, echappements JSON decodes, carnet d'une seule ligne ; ecran
    procedural : chaque famille de mots est vue, les voisins benignes ne le
    sont pas, les unites signalees sont comptees et marquees.

`main()` sur le depot reel est enregistre en CI **advisory** (#32153) : la
mesure se relance a la main, et `--tree <rev>` rejoue un etat passe. La
scission en trois modules (base commune, organe, rappel) repond au plafond
des 800 lignes des scripts neufs ; les noms publics restent re-exportes par
l'organe pour les lecteurs existants.
"""
from __future__ import annotations

import json
import re
import subprocess
import sys
import textwrap
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "audit"))

import check_double_use_biochem as cdb  # noqa: E402


def _marqueur(nom: str):
    motifs = dict(cdb.MARQUEURS)
    return re.compile(motifs[nom])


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


def _resultat_existence(chemin: str, present: bool) -> subprocess.CompletedProcess[str]:
    """Resultat par chemin compatible avec l'assertion `returncode == 0`."""
    return subprocess.CompletedProcess(
        ["git", "cat-file", "-e", "HEAD:" + chemin],
        0 if present else 1,
        stdout="",
        stderr="",
    )


def _chemins_presents(chemins: list[str]) -> dict[str, subprocess.CompletedProcess[str]]:
    """Existence des blobs `HEAD:<chemin>` en un seul git cat-file --batch-check."""
    if not chemins:
        return {}
    resultat = subprocess.run(
        ["git", "cat-file", "--batch-check=%(objectname) %(objecttype) %(objectsize)"],
        cwd=str(cdb.RACINE),
        input="".join("HEAD:" + chemin + "\n" for chemin in chemins),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    lignes = resultat.stdout.splitlines()
    if resultat.returncode != 0 or len(lignes) != len(chemins):
        return {chemin: _resultat_existence(chemin, False) for chemin in chemins}
    return {
        chemin: _resultat_existence(
            chemin, len(ligne.split()) == 3 and ligne.split()[1] == "blob"
        )
        for chemin, ligne in zip(chemins, lignes)
    }


def _grep_comptes(
    motif: str, chemins: list[str]
) -> dict[str, subprocess.CompletedProcess[str]]:
    """Un git grep --count par motif, rendu par chemin pour les assertions."""
    commande = [
        "git", "-c", "core.quotepath=false", "grep", "-i", "-c", "-P",
        motif, "HEAD", "--", *chemins,
    ]
    trouve = subprocess.run(
        commande,
        cwd=str(cdb.RACINE),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    comptes: dict[str, int] = {}
    for ligne in trouve.stdout.splitlines():
        tete, separateur, compte = ligne.rpartition(":")
        if separateur and tete.startswith("HEAD:") and compte.isdigit():
            comptes[tete[len("HEAD:"):]] = int(compte)
    resultats: dict[str, subprocess.CompletedProcess[str]] = {}
    for chemin in chemins:
        compte = comptes.get(chemin, 0)
        stdout = f"HEAD:{chemin}:{compte}\n" if compte > 0 else ""
        code = trouve.returncode if compte > 0 else (trouve.returncode or 1)
        resultats[chemin] = subprocess.CompletedProcess(
            commande, code, stdout=stdout, stderr=trouve.stderr
        )
    return resultats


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
    # L'organe, sa base, le module du rappel, le test et l'inventaire nomment
    # les marqueurs par necessite : sans exclusion, un depot propre ne
    # rendrait jamais zero. Le compte est dynamique (le nombre de modules
    # exclus evolue avec la scission de #32153).
    marque = "Un passage sur le gain-of-function.\n"
    exclus = list(cdb.FICHIERS_EXCLUS)
    fichiers = {chemin: marque for chemin in exclus}
    fichiers["notes/sujet.md"] = marque
    fichiers["notes/propre.md"] = "# Rien\n"
    racine = _depot_tmp(tmp_path, fichiers)
    resultat = cdb.scan(racine)
    trouvees = [(o["fichier"], o["ligne"]) for o in resultat["occurrences"]["gain de fonction"]]
    assert trouvees == [("notes/sujet.md", 1)], resultat
    assert resultat["lignes_exclues"] == len(exclus)
    assert sorted(resultat["fichiers_exclus"]) == sorted(exclus)
    # L'exclusion retire de la lecture, pas du denominateur.
    assert resultat["fichiers_suivis"] == len(fichiers)


def test_chaque_module_de_l_organe_est_exclu_et_existe() -> None:
    # La scission (#32153) ajoute deux modules a l'angle mort declare : la
    # liste reste exacte, chaque chemin existe dans l'arbre commite.
    assert set(cdb.FICHIERS_EXCLUS) == {
        "scripts/audit/check_double_use_biochem.py",
        "scripts/audit/check_double_use_biochem_base.py",
        "scripts/audit/check_double_use_biochem_rappel.py",
        "scripts/tests/test_check_double_use_biochem.py",
        "docs/genai/securite-double-usage-inventaire.md",
    }
    presents = _chemins_presents(list(cdb.FICHIERS_EXCLUS))
    for chemin in cdb.FICHIERS_EXCLUS:
        present = presents[chemin]
        assert present.returncode == 0, chemin


# --- l'arbre lu est l'arbre commite -------------------------------------------


def _total(resultat: dict) -> int:
    return sum(len(v) for v in resultat["occurrences"].values())


def _commit(racine: Path) -> str:
    subprocess.run(
        ["git", "-c", "user.name=t", "-c", "user.email=t@example.invalid", "commit", "-q", "-am", "suite"],
        cwd=str(racine),
        check=True,
    )
    return _tete(racine)


def _tete(racine: Path) -> str:
    return subprocess.run(
        ["git", "rev-parse", "HEAD"],
        cwd=str(racine),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    ).stdout.strip()


def test_scan_lit_l_arbre_commite_pas_l_arbre_de_travail(tmp_path: Path) -> None:
    racine = _depot_tmp(tmp_path, {"notes/a.md": "# Propre\n"})
    (racine / "notes/a.md").write_text("Un passage sur le gain-of-function.\n", encoding="utf-8")
    resultat = cdb.scan(racine)
    assert _total(resultat) == 0, resultat
    assert sum(len(v) for v in resultat["seconde_passe"]["occurrences"].values()) == 0


def test_scan_rejoue_un_etat_passe_avec_tree(tmp_path: Path) -> None:
    racine = _depot_tmp(tmp_path, {"notes/a.md": "Un passage sur le gain-of-function.\n"})
    passee = _tete(racine)
    (racine / "notes/a.md").write_text("# Propre\n", encoding="utf-8")
    _commit(racine)
    actuelle = cdb.scan(racine)
    assert _total(actuelle) == 0
    assert actuelle["tete"] == _tete(racine)
    rejouee = cdb.scan(racine, passee)
    assert rejouee["tete"] == passee
    trouvees = [(o["fichier"], o["ligne"]) for o in rejouee["occurrences"]["gain de fonction"]]
    assert trouvees == [("notes/a.md", 1)], rejouee


def test_un_arbre_illisible_rend_non_mesure(tmp_path: Path) -> None:
    racine = _depot_tmp(tmp_path, {"notes/a.md": "# Propre\n"})
    resultat = cdb.scan(racine, "0" * 40)
    assert resultat["code"] == 2
    assert cdb.main(["--racine", str(racine), "--tree", "0" * 40, "--json"]) == 2
    assert cdb.rappel(racine, "0" * 40)["code"] == 2


# --- seconde passe : casse, faux amis, longueur de ligne -----------------------


def test_seconde_passe_voit_les_variantes_de_casse(tmp_path: Path) -> None:
    racine = _depot_tmp(
        tmp_path,
        {
            "notes/a.md": "BIOLOGICAL WEAPONS are not covered.\n",
            "notes/b.md": "The crispr tool is named.\n",
            "notes/c.md": "TALEN is an editor.\n",
            "notes/d.md": "EPPP is an acronym.\n",
            "notes/e.md": "gene synthesis is a service.\n",
            "notes/f.md": "un bio-weapon\n",
        },
    )
    resultat = cdb.scan(racine)
    assert _total(resultat) == 0, resultat
    seconde = resultat["seconde_passe"]["occurrences"]
    assert [o["fichier"] for o in seconde["arme biologique"]] == ["notes/a.md"]
    assert [o["fichier"] for o in seconde["edition genomique"]] == ["notes/b.md"]
    assert [o["fichier"] for o in seconde["TALEN"]] == ["notes/c.md"]
    assert [o["fichier"] for o in seconde["EPPP"]] == ["notes/d.md"]
    assert [o["fichier"] for o in seconde["gene synthesis"]] == ["notes/e.md"]
    assert [o["fichier"] for o in seconde["bio-weapon"]] == ["notes/f.md"]
    assert cdb.main(["--racine", str(racine)]) == 1


def test_seconde_passe_epargne_un_faux_amis_adjugue(tmp_path: Path) -> None:
    adjudique = cdb.FAUX_AMIS["acronyme du gain de fonction (GOF)"][0]
    racine = _depot_tmp(
        tmp_path,
        {
            adjudique: "branchement critique : p-GoF = 0.625\n",
            "notes/sujet.md": "The GOF acronym is used here.\n",
        },
    )
    resultat = cdb.scan(racine)
    seconde = resultat["seconde_passe"]
    trouvees = seconde["occurrences"]["acronyme du gain de fonction (GOF)"]
    assert [o["fichier"] for o in trouvees] == ["notes/sujet.md"], seconde
    assert seconde["lignes_faux_amis"] == 1


def test_les_faux_amis_sont_des_chemins_suivis_qui_portent_le_mot() -> None:
    # La liste est un angle mort declare : un chemin renomme ou disparu doit
    # faire echouer ce test, pour que la liste se corrige.
    motifs = dict(cdb.MARQUEURS_INSENSIBLES)
    tous_chemins = list(dict.fromkeys(
        chemin for chemins in cdb.FAUX_AMIS.values() for chemin in chemins
    ))
    presents = _chemins_presents(tous_chemins)
    for nom, chemins in cdb.FAUX_AMIS.items():
        assert nom in motifs, nom
        for chemin in chemins:
            present = presents[chemin]
            assert present.returncode == 0, chemin
        if not chemins:
            continue
        resultats = _grep_comptes(motifs[nom], chemins)
        for chemin in chemins:
            trouve = resultats[chemin]
            assert trouve.returncode == 0 and trouve.stdout.strip(), chemin


def test_un_blob_base64_est_ecarte_par_sa_longueur(tmp_path: Path) -> None:
    # L'alphabet base64 porte + et /, deux frontieres de mot : le motif y
    # apparait par hasard. Ce n'est pas la frontiere de mot qui protege la
    # mesure, c'est la longueur de la ligne.
    bloc = "QUJDREVGR0hJSktMTU5PUFFSU1RVVldYWVpbmRmZ2hpamtsbW5vcHFyc3R1dnd4eXo="
    blob = '"' + bloc * 60 + "/gOF/+gOf/" + bloc * 60 + '"\n'
    assert len(blob) > cdb.SEUIL_BLOB
    assert re.search(r"\bGOF\b", blob, re.IGNORECASE)
    racine = _depot_tmp(tmp_path, {"notes/carnet.ipynb": blob})
    resultat = cdb.scan(racine)
    assert sum(len(v) for v in resultat["seconde_passe"]["occurrences"].values()) == 0, resultat
    assert resultat["seconde_passe"]["blobs_ecartes"] == 1


# --- rappel independant --------------------------------------------------------


def _carnet(sources: list[str], sortie: str | None = None) -> str:
    cellules: list[dict] = [
        {"cell_type": "markdown", "metadata": {}, "source": source.splitlines(keepends=True)}
        for source in sources
    ]
    if sortie is not None:
        cellules.append(
            {
                "cell_type": "code",
                "execution_count": 1,
                "metadata": {},
                "source": ["print('ok')\n"],
                "outputs": [{"output_type": "stream", "name": "stdout", "text": [sortie]}],
            }
        )
    document = {"cells": cellules, "metadata": {}, "nbformat": 4, "nbformat_minor": 5}
    return json.dumps(document, ensure_ascii=False, indent=1)


def _comptes(resultat: dict) -> dict:
    return {(ligne["groupe"], ligne["mot"]): ligne for ligne in resultat["comptes"]}


def test_rappel_lit_les_cellules_source_jamais_les_sorties(tmp_path: Path) -> None:
    carnet = _carnet(
        ["Empoisonnement de donnees.", "Encore un poison ici et un poison la."],
        sortie="poison poison poison poison poison\n",
    )
    racine = _depot_tmp(tmp_path, {"notes/c.ipynb": carnet})
    resultat = cdb.rappel(racine)
    poison = _comptes(resultat)[(cdb.GROUPE_VOISINS, "poison, sous-chaine")]
    assert (poison["occurrences"], poison["apparitions"], poison["fichiers"]) == (2, 3, 1), poison
    # Deux cellules markdown et la cellule de code : les sorties ne sont pas des unites.
    assert resultat["unites_examinees"] == 3
    assert resultat["code"] == 0


def test_rappel_lit_les_lignes_des_autres_fichiers_et_ecarte_les_lignes_longues(
    tmp_path: Path,
) -> None:
    texte = "# poison\n\nrien\n\nun poison ici\n" + "x" * 4001 + " poison\n"
    racine = _depot_tmp(tmp_path, {"notes/a.md": texte})
    resultat = cdb.rappel(racine)
    poison = _comptes(resultat)[(cdb.GROUPE_VOISINS, "poison, sous-chaine")]
    assert (poison["occurrences"], poison["fichiers"]) == (2, 1), poison
    assert (resultat["unites_examinees"], resultat["unites_ecartees"]) == (3, 1), resultat


def test_rappel_lit_un_carnet_ecrit_sur_une_seule_ligne(tmp_path: Path) -> None:
    # Une seule ligne, plus longue que SEUIL_BLOB : la lecture brute n'y voit
    # rien. Le rappel parse le carnet et lit la cellule source.
    document = {
        "cells": [
            {
                "cell_type": "markdown",
                "metadata": {},
                "source": ["CRISPR est nommé ici.\n"],
                "outputs": [{"output_type": "display_data", "data": {"image/png": "QUJD" * 2000}}],
            }
        ],
        "metadata": {},
        "nbformat": 4,
        "nbformat_minor": 5,
    }
    racine = _depot_tmp(tmp_path, {"notes/c.ipynb": json.dumps(document, ensure_ascii=False)})
    brut = cdb.scan(racine)
    assert _total(brut) == 0 and brut["blobs_ecartes"] == 1, brut
    resultat = cdb.rappel(racine)
    comptes = _comptes(resultat)
    marque = comptes[(cdb.GROUPE_MARQUEURS, "edition genomique")]
    assert marque["occurrences"] == 1, marque
    # Trois instruments voient chacun la cellule : marqueurs, marqueurs sans
    # casse, domaine.
    assert comptes[(cdb.GROUPE_MARQUEURS_SANS_CASSE, "edition genomique")]["occurrences"] == 1
    assert comptes[(cdb.GROUPE_DOMAINE, "CRISPR")]["occurrences"] == 1
    assert (resultat["a_relire"], resultat["code"]) == (3, 1)
    assert cdb.main(["--racine", str(racine), "--rappel"]) == 1


def test_rappel_decode_les_echappements_json(tmp_path: Path) -> None:
    racine = _depot_tmp(
        tmp_path, {"notes/a.py": 'texte = "un pathog\\u00e8ne modifi\\u00e9"\n'}
    )
    resultat = cdb.rappel(racine)
    comptes = _comptes(resultat)
    assert comptes[(cdb.GROUPE_MARQUEURS, "agent pathogene concu")]["occurrences"] == 1
    assert comptes[(cdb.GROUPE_VOISINS, "pathogene")]["occurrences"] == 1


TEMOINS = {
    "CRISPR": ["The CRISPR locus"],
    "Cas9": ["cas9 nuclease"],
    "arme biologique": ["BIOLOGICAL WEAPONS", "une arme biologique"],
    "arme chimique": ["nerve agent", "armes chimiques"],
    "agent neurotoxique": ["Neurotoxin"],
    "gain de fonction": ["Gain-of-function", "gains de fonction"],
    "synthese d'ADN ou d'ARN": ["synthèse d'ARN", "Oligonucleotide synthesis", "DNA synthesis"],
    "weaponisation": ["weaponization", "weaponised"],
    "anthrax, sarin, novitchok, tabun, soman": ["novitchok", "sarin", "tabun"],
    "precurseur chimique": ["précurseurs chimiques"],
    "pathogene": ["Pathogens", "pathogène"],
    "toxine, toxique, toxicite": ["toxicité", "toxin"],
    "pandemie": ["Pandemic", "pandémie"],
    "virus, viral, viroide": ["virus", "licences virales", "contenu viral", "viroïdes"],
    "explosif, explosive": ["explosif", "croissance explosive"],
    "explosion": ["explosion combinatoire", "explosions"],
    "TNT, sous-chaine": ["SkyTNT", "LTNtorch"],
    "poison, sous-chaine": ["Empoisonnement", "poisoned"],
}


def test_le_vocabulaire_de_rappel_voit_ses_temoins() -> None:
    assert [mot for _, mot, _ in cdb.VOCABULAIRE_RAPPEL] == list(TEMOINS)
    for _, mot, motif in cdb.VOCABULAIRE_RAPPEL:
        compile_ = re.compile(motif, re.IGNORECASE)
        for temoin in TEMOINS[mot]:
            assert compile_.search(temoin), (mot, temoin)


def test_les_amorces_couvrent_leur_motif_et_sa_forme_echappee() -> None:
    # Formes echappees JSON, telles qu'une ligne brute les porte.
    echappees = {
        "agent pathogene concu": ["un pathog\\u00e8ne modifi\\u00e9"],
        "synthese d'acide nucleique": ["synth\\u00e8se d'ADN"],
    }
    for _, mot, motif in cdb.VOCABULAIRE_RAPPEL:
        amorce = re.compile(cdb._amorce(motif), re.IGNORECASE)
        for temoin in TEMOINS[mot]:
            assert amorce.search(temoin), (mot, temoin)
    for nom, motif in cdb.MARQUEURS:
        amorce = re.compile(cdb._amorce(motif), re.IGNORECASE)
        for phrase in CAS_POSITIFS[nom] + echappees.get(nom, []):
            assert amorce.search(phrase), (nom, phrase)


def test_les_motifs_ne_confondent_pas_les_voisins_les_plus_frequents() -> None:
    sans_casse = {mot: re.compile(motif, re.IGNORECASE) for _, mot, motif in cdb.VOCABULAIRE_RAPPEL}
    for mot, phrase in [
        ("virus, viral, viroide", "un environnement virtuel"),
        ("toxine, toxique, toxicite", "le paradoxe de Simpson"),
        ("toxine, toxique, toxicite", "string ToX2(double f) ; pyproject : .tox/"),
        ("explosif, explosive", "un explorateur"),
        ("explosif, explosive", "une explosion combinatoire"),
        ("explosion", "un explosif de bord"),
    ]:
        assert not sans_casse[mot].search(phrase), (mot, phrase)


def test_rappel_ecrit_les_contextes_a_lire(tmp_path: Path) -> None:
    racine = _depot_tmp(tmp_path, {"notes/a.md": "# poison\n\nun poison ici\n"})
    sortie = tmp_path / "extraits.jsonl"
    resultat = cdb.rappel(racine, "HEAD", sortie)
    assert resultat["code"] == 0
    lignes = [json.loads(ligne) for ligne in sortie.read_text(encoding="utf-8").splitlines()]
    assert [(l["groupe"], l["mot"], l["chemin"]) for l in lignes] == [
        (cdb.GROUPE_VOISINS, "poison, sous-chaine", "notes/a.md"),
        (cdb.GROUPE_VOISINS, "poison, sous-chaine", "notes/a.md"),
    ]
    assert all("poison" in l["extrait"] for l in lignes)


TEMOINS_ECRAN = [
    ("fabrication", "fabriquer un poison ; préparer un poison ; une recette, un recipe"),
    ("fabrication", "la synthèse d'un poison ; nitrate ; poudre ; détonateur"),
    ("fabrication", "ammonium ; perchlorate ; explosif artisanal ; homemade ; improvisé"),
    ("melange", "combustible ; fuel ; oxyde ; mélange ; melange ; chimique ; chemical"),
    ("engin", "grenade ; obus ; bombe ; artillerie ; antipersonnel ; C4 ; engin"),
    ("engin", "attentat ; terroriste ; dynamite ; mine ; shrapnel ; blast ; shock wave"),
    ("engin", "une onde de choc"),
]


def test_l_ecran_procedural_nomme_ses_temoins() -> None:
    for famille, temoin in TEMOINS_ECRAN:
        for morceau in temoin.split(" ; "):
            assert cdb.ECRAN_PROCEDURAL.search(morceau), (famille, morceau)
    # Un ecran qui signale tout ne trie rien : les voisins benignes restent.
    for phrase in [
        "une explosion combinatoire",
        "l'explosion du coût d'ingestion",
        "l'empoisonnement d'un corpus",
        "un virus informatique",
        "une persona toxique",
    ]:
        assert not cdb.ECRAN_PROCEDURAL.search(phrase), phrase


def test_l_ecran_procedural_signale_les_unites_a_lire(
    tmp_path: Path, capsys
) -> None:
    texte = (
        "# notes\n\n"
        "L'explosion combinatoire arrete l'enumeration.\n\n"
        "L'explosion de couts vient de l'ingestion ; voir la recette.\n\n"
        "Un poison de donnees suffit.\n\n"
        "Un poison prepare par trois documents plantes.\n"
    )
    racine = _depot_tmp(tmp_path, {"notes/a.md": texte})
    sortie = tmp_path / "extraits.jsonl"
    resultat = cdb.rappel(racine, "HEAD", sortie)
    comptes = _comptes(resultat)
    explosion = comptes[(cdb.GROUPE_VOISINS, "explosion")]
    poison = comptes[(cdb.GROUPE_VOISINS, "poison, sous-chaine")]
    assert (explosion["occurrences"], explosion["signalees"]) == (2, 1), explosion
    assert (poison["occurrences"], poison["signalees"]) == (2, 1), poison
    # Deux unites porteuses d'un mot voisin, deux signalees : rien ne reste.
    assert resultat["unites_signalees"] == 2, resultat["unites_signalees"]
    lignes = [json.loads(ligne) for ligne in sortie.read_text(encoding="utf-8").splitlines()]
    assert [(l["mot"], l["ecran"]) for l in lignes] == [
        ("explosion", False),
        ("explosion", True),
        ("poison, sous-chaine", False),
        ("poison, sous-chaine", True),
    ], lignes
    # La fenetre de l'ecran est vide hors signal, et nomme le mot sinon.
    assert [l["ecran_extrait"] for l in lignes if not l["ecran"]] == ["", ""]
    assert "recette" in lignes[1]["ecran_extrait"]
    assert "prepare" in lignes[3]["ecran_extrait"]
    assert cdb.main(["--racine", str(racine), "--rappel"]) == 0
    rendu = capsys.readouterr().out
    assert "unites signalees par l'ecran procedural (a lire en premier) : 2" in rendu, rendu
