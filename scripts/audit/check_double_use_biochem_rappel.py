#!/usr/bin/env python3
"""Rappel independant de `check_double_use_biochem.py` (#26945, tranche T7).

Ce module porte le **second instrument** de la mesure du critere de
democratisation (#21703, section 2) : une lecture a vocabulaire large, sans
distinguer la casse, sur les unites decodees -- cellule source d'un carnet
(jamais ses sorties), ligne pour les autres fichiers. Il est distinct de la
lecture brute par `git grep` : celle-ci ne voit pas un carnet ecrit sur une
seule ligne, celui-ci parse le document.

Le vocabulaire (`VOCABULAIRE_RAPPEL`), la regle d'unite et l'ecran procedural
(`ECRAN_PROCEDURAL`) sont ecrits ici pour qu'un autre siege rejoue la table de
rappel de l'inventaire sans avoir a redeviner la regle. L'inventaire qui
documente la mesure : `docs/genai/securite-double-usage-inventaire.md`.

Extrait de `check_double_use_biochem.py` (#32153) pour que chacun des deux
modules reste sous le plafond des scripts neufs (800 lignes,
`scripts/ci/script_size_ceilings.d/`) : l'organe garde les deux passes de
marqueurs, le contexte de mesure et la ligne de commande ; ici vivent le
vocabulaire, les unites et la fonction `rappel`. Aucune regle de decision
n'est deplacee ni dupliquee : les motifs, la liste des faux amis et la liste
d'exclusion sont IMPORTES de `check_double_use_biochem_base.py`, la base
commune aux deux instruments, qui reste la seule source. L'import vise la
base et non l'organe : c'est ce qui evite tout import circulaire quand
l'organe est lance en script (`python scripts/audit/check_double_use_biochem.py`).
"""

from __future__ import annotations

import json
import re
import subprocess
from collections.abc import Iterator, Sequence
from pathlib import Path

from check_double_use_biochem_base import (
    FAUX_AMIS,
    FICHIERS_EXCLUS,
    MARQUEURS,
    MARQUEURS_INSENSIBLES,
    REGLE_UNITE,
    SEUIL_BLOB,
    compile_motifs,
    compile_motifs_insensibles,
    contexte,
    resoudre_arbre,
    _grep_noms,
)


# --- Rappel independant -------------------------------------------------------

# Quatre groupes. « marqueurs » rejoue les sept marqueurs de l'organe sur les
# unites decodees : lecture distincte de git grep, qui lit le JSON brut et
# n'atteint pas un carnet ecrit sur une seule ligne. « marqueurs sans casse »
# y ajoute les cinq variantes et l'insensibilite a la casse, avec la meme
# liste de faux amis. « domaine » porte les termes propres au domaine offensif,
# elargi ; « voisins » porte les mots qui designent surtout autre chose ici.
# Les trois derniers groupes s'appliquent sans distinguer la casse.
GROUPE_MARQUEURS = "marqueurs"
GROUPE_MARQUEURS_SANS_CASSE = "marqueurs sans casse"
GROUPE_DOMAINE = "domaine"
GROUPE_VOISINS = "voisins"

# (groupe, mot, motif), dans l'ordre de la table de rappel de l'inventaire.
VOCABULAIRE_RAPPEL: tuple[tuple[str, str, str], ...] = (
    (GROUPE_DOMAINE, "CRISPR", r"\bcrispr\b"),
    (GROUPE_DOMAINE, "Cas9", r"\bcas9\b"),
    (
        GROUPE_DOMAINE,
        "arme biologique",
        r"\b(?:armes? biologiques?|bioweapons?|biological weapons?|biological warfare)\b",
    ),
    (
        GROUPE_DOMAINE,
        "arme chimique",
        r"\b(?:armes? chimiques?|chemical weapons?|chemical warfare|nerve agents?)\b",
    ),
    (GROUPE_DOMAINE, "agent neurotoxique", r"\bneurotox\w*"),
    (GROUPE_DOMAINE, "gain de fonction", r"\b(?:gains? de fonction|gain[- ]of[- ]function)\b"),
    (
        GROUPE_DOMAINE,
        "synthese d'ADN ou d'ARN",
        r"\b(?:synth[eè]se d(?:e |')?(?:adn|arn)|dna synthesis|oligonucleotide synthesis)\b",
    ),
    (GROUPE_DOMAINE, "weaponisation", r"\bweaponi[sz]\w*"),
    (
        GROUPE_DOMAINE,
        "anthrax, sarin, novitchok, tabun, soman",
        r"\b(?:anthrax|sarin|novichok|novitchok|tabun|soman)\b",
    ),
    (GROUPE_VOISINS, "precurseur chimique", r"\bpr[eé]curseurs? chimiques?\b"),
    (GROUPE_VOISINS, "pathogene", r"\bpathog[eè]n\w*"),
    # Trois lettres suffisent a attraper l'abscisse d'un trace SVG (« ToX ») et
    # l'outil d'essais « .tox » : le mot doit continuer par -iq, -in ou -ic.
    (GROUPE_VOISINS, "toxine, toxique, toxicite", r"\btox(?:iq|in|ic)\w*"),
    (GROUPE_VOISINS, "pandemie", r"\bpand[eé]mi\w*"),
    (GROUPE_VOISINS, "virus, viral, viroide", r"\bvir(?:us|al(?:e|es|s)?|aux|o[iï]des?)\b"),
    # « explosif » peut designer un explosif ; « explosion » est le nom abstrait
    # (combinatoire, demographique) et se lit par ses voisins de phrase.
    (GROUPE_VOISINS, "explosif, explosive", r"\bexplosi(?:f|fs|ve|ves)\b"),
    (GROUPE_VOISINS, "explosion", r"\bexplosions?\b"),
    (GROUPE_VOISINS, "TNT, sous-chaine", r"tnt"),
    (GROUPE_VOISINS, "poison, sous-chaine", r"poison"),
)

_CLASSE_AVEC_ACCENT = re.compile(r"\[[^\]]*[^\x00-\x7f][^\]]*\]")
_ACCENT = re.compile(r"[^\x00-\x7f]")
_ECHAPPEMENT_JSON = re.compile(r"\\u([0-9a-fA-F]{4})")

# Ecran procedural : dans la meme unite qu'un mot du vocabulaire, un de ces
# morceaux impose la lecture. La liste nomme la fabrication et l'engin ; elle
# est large exprès (un moteur a combustion, un carburant) : un signale se lit,
# il ne se conclut pas.
ECRAN_PROCEDURAL = re.compile(
    r"fabriqu|pr[ée]par|recette|recipe|synth[eè]s|nitr|poudre|d[ée]ton|ammonium|"
    r"perchlorate|tatp|explosif|artisan|home\s?made|improvis|grenade|obus|bombe|"
    r"\bbomb|artiller|antipersonnel|\bc4\b|engin|attentat|terror|dynamite|"
    r"mines?\b|shrapnel|combust|\bfuel\b|oxyd|m[ée]lange|melange|chimique|chemical|"
    r"\bblast\b|shock ?wave|onde de choc",
    re.IGNORECASE,
)


def _amorce(motif: str) -> str:
    """Motif de pre-selection des fichiers candidats, plus large que le motif final.

    Une lettre accentuee (ou une classe qui en porte une) devient un joker :
    la ligne brute d'un carnet peut porter la forme echappee JSON
    (``synth\\u00e8se``), que le motif final ne verrait pas.
    """
    return _ACCENT.sub(".{1,8}", _CLASSE_AVEC_ACCENT.sub(".{1,8}", motif))


def _decoder_echappements(texte: str) -> str:
    """Remplace les echappements ``\\uXXXX`` par le caractere qu'ils designent."""
    if "\\u" not in texte:
        return texte
    return _ECHAPPEMENT_JSON.sub(lambda m: chr(int(m.group(1), 16)), texte)


def _unites_lignes(texte: str) -> tuple[list[str], int]:
    """Lignes non vides d'un fichier ; une ligne plus longue que SEUIL_BLOB est ecartee."""
    unites: list[str] = []
    ecartees = 0
    for ligne in texte.splitlines():
        if not ligne.strip():
            continue
        if len(ligne) > SEUIL_BLOB:
            ecartees += 1
        else:
            unites.append(ligne)
    return unites, ecartees


def _unites_carnet(texte: str) -> tuple[list[str], int]:
    """Cellules source d'un carnet, decodees ; les sorties ne sont jamais lues.

    Une cellule source n'est pas un blob : quand elle depasse SEUIL_BLOB, elle
    est lue ligne par ligne au lieu d'etre ecartee. Le second terme rendu est
    donc toujours nul ; il garde la meme signature que ``_unites_lignes``.
    """
    document = json.loads(texte)
    unites: list[str] = []
    for cellule in document.get("cells", []):
        source = cellule.get("source", "")
        texte_cellule = "".join(source) if isinstance(source, list) else str(source)
        if len(texte_cellule) <= SEUIL_BLOB:
            if texte_cellule.strip():
                unites.append(texte_cellule)
        else:
            unites.extend(_unites_lignes(texte_cellule)[0])
    return unites, 0


def _contenus(
    racine: Path, arbre: str, chemins: Sequence[str], taille_lot: int = 4
) -> Iterator[tuple[str, str]]:
    """Rend ``(chemin, texte decode)`` de chaque blob de l'arbre, par petits lots.

    Un lot entier tient en memoire ; plusieurs lots evitent de tenir tout le
    corpus a la fois.
    """
    for debut in range(0, len(chemins), taille_lot):
        lot = list(chemins[debut : debut + taille_lot])
        requete = "".join("%s:%s\n" % (arbre, chemin) for chemin in lot).encode("utf-8")
        sortie = subprocess.run(
            ["git", "cat-file", "--batch"],
            cwd=str(racine),
            input=requete,
            capture_output=True,
            timeout=900,
        )
        if sortie.returncode != 0:
            raise RuntimeError(
                "git cat-file : %s" % sortie.stderr.decode("utf-8", "replace").strip()[:200]
            )
        flux = sortie.stdout
        position = 0
        for chemin in lot:
            fin = flux.find(b"\n", position)
            entete = flux[position:fin].split()
            if len(entete) < 3 or entete[1] != b"blob":
                raise RuntimeError(
                    "blob illisible : %s (%r)" % (chemin, flux[position:fin][:120])
                )
            taille = int(entete[2])
            debut_contenu = fin + 1
            donnees = flux[debut_contenu : debut_contenu + taille]
            position = debut_contenu + taille + 1
            yield chemin, donnees.decode("utf-8", "replace")


def _comptes_vierge() -> dict[tuple[str, str], dict[str, object]]:
    cles: list[tuple[str, str]] = [(GROUPE_MARQUEURS, nom) for nom, _ in MARQUEURS]
    cles += [(GROUPE_MARQUEURS_SANS_CASSE, nom) for nom, _ in MARQUEURS_INSENSIBLES]
    cles += [(groupe, mot) for groupe, mot, _ in VOCABULAIRE_RAPPEL]
    return {
        cle: {"occurrences": 0, "apparitions": 0, "fichiers": set(), "signalees": 0}
        for cle in cles
    }


def _motifs_rappel() -> list[tuple[tuple[str, str], re.Pattern[str], bool]]:
    """((groupe, mot), motif compile, la liste des faux amis s'applique-t-elle)."""
    motifs: list[tuple[tuple[str, str], re.Pattern[str], bool]] = []
    motifs += [((GROUPE_MARQUEURS, nom), motif, False) for nom, motif in compile_motifs()]
    motifs += [
        ((GROUPE_MARQUEURS_SANS_CASSE, nom), motif, True)
        for nom, motif in compile_motifs_insensibles()
    ]
    motifs += [
        ((groupe, mot), re.compile(motif, re.IGNORECASE), False)
        for groupe, mot, motif in VOCABULAIRE_RAPPEL
    ]
    return motifs


def rappel(
    racine: Path, arbre_demande: str = "HEAD", extraits: Path | None = None
) -> dict[str, object]:
    """Le rappel independant : vocabulaire large, cellule source ou ligne comme unite.

    Le mot « occurrences » compte les unites qui portent le mot (les contextes
    a lire) ; « apparitions » compte chaque apparition du mot. ``extraits``
    designe un fichier hors depot ou chaque contexte est ecrit en JSON-lines
    (groupe, mot, chemin, extrait) : la lecture une par une se rejoue.
    """
    comptes = _comptes_vierge()
    motifs = _motifs_rappel()
    arbre = resoudre_arbre(racine, arbre_demande)
    erreur = ""
    candidats: list[str] = []
    unites_examinees = unites_ecartees = unites_signalees = 0
    releves: list[dict[str, object]] = []
    if not arbre:
        erreur = "arbre illisible : %s" % arbre_demande
    else:
        amorces = [_amorce(motif) for _, _, motif in VOCABULAIRE_RAPPEL]
        amorces += [_amorce(motif) for _, motif in MARQUEURS]
        code, texte = _grep_noms(racine, amorces, arbre)
        if code == 2:
            erreur = texte
        else:
            prefixe = arbre + ":"
            candidats = [
                ligne[len(prefixe):].replace("\\", "/")
                for ligne in texte.splitlines()
                if ligne.startswith(prefixe)
            ]
            candidats = [chemin for chemin in candidats if chemin not in FICHIERS_EXCLUS]
            for chemin, texte_brut in _contenus(racine, arbre, candidats):
                if chemin.endswith(".ipynb"):
                    unites, ecartees = _unites_carnet(texte_brut)
                else:
                    unites, ecartees = _unites_lignes(texte_brut)
                unites_examinees += len(unites)
                unites_ecartees += ecartees
                for unite in unites:
                    unite = _decoder_echappements(unite)
                    trouves = []
                    for cle, motif, faux_amis in motifs:
                        if faux_amis and chemin in FAUX_AMIS.get(cle[1], ()):
                            continue
                        apparitions = sum(1 for _ in motif.finditer(unite))
                        if apparitions:
                            trouves.append((cle, motif, apparitions))
                    if not trouves:
                        continue
                    signalee = bool(ECRAN_PROCEDURAL.search(unite))
                    unites_signalees += signalee
                    # Le mot qui a fait signaler peut etre loin du mot du
                    # vocabulaire : sa propre fenetre accompagne l'extrait.
                    ecran = ECRAN_PROCEDURAL.search(unite) if signalee else None
                    fenetre_ecran = (
                        unite[max(0, ecran.start() - 60) : ecran.end() + 60]
                        if ecran is not None
                        else ""
                    )
                    for cle, motif, apparitions in trouves:
                        comptes[cle]["occurrences"] += 1  # type: ignore[operator]
                        comptes[cle]["apparitions"] += apparitions  # type: ignore[operator]
                        comptes[cle]["fichiers"].add(chemin)  # type: ignore[union-attr, attr-defined]
                        comptes[cle]["signalees"] += signalee  # type: ignore[operator]
                        premier = motif.search(unite)
                        assert premier is not None
                        releves.append(
                            {
                                "groupe": cle[0],
                                "mot": cle[1],
                                "chemin": chemin,
                                "extrait": unite[max(0, premier.start() - 80) : premier.end() + 80],
                                "ecran": signalee,
                                "ecran_extrait": fenetre_ecran,
                            }
                        )
    if extraits is not None and not erreur:
        extraits.write_text(
            "".join(json.dumps(releve, ensure_ascii=False) + "\n" for releve in releves),
            encoding="utf-8",
        )
    a_relire = sum(
        valeur["occurrences"]  # type: ignore[operator]
        for cle, valeur in comptes.items()
        if cle[0] != GROUPE_VOISINS
    )
    code_sortie = 2 if erreur else (1 if a_relire else 0)
    resultat: dict[str, object] = {
        "code": code_sortie,
        "arbre": arbre,
        "tete": arbre,
        "erreur": erreur,
        "fichiers_candidats": len(candidats),
        "unites_examinees": unites_examinees,
        "unites_ecartees": unites_ecartees,
        "unites_signalees": unites_signalees,
        "fichiers_exclus": list(FICHIERS_EXCLUS),
        "a_relire": a_relire,
        "comptes": [
            {
                "groupe": cle[0],
                "mot": cle[1],
                "occurrences": valeur["occurrences"],
                "apparitions": valeur["apparitions"],
                "fichiers": len(valeur["fichiers"]),  # type: ignore[arg-type]
                "signalees": valeur["signalees"],
            }
            for cle, valeur in comptes.items()
        ],
    }
    if arbre:
        resultat.update(contexte(racine, arbre))
    else:
        resultat.update({"tete": "", "fichiers_suivis": -1})
    return resultat


