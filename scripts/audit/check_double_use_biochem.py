#!/usr/bin/env python3
"""Mesure l'absence de contenu biologique ou chimique offensif dans le depot.

Le critere de democratisation du brouillon de position (#21703, section 2) a
deux bras. Le premier : aucune serie du depot n'a pour objet la production
d'agents biologiques ou chimiques. Cet organe mesure ce bras, par negatives :
il cherche les marqueurs du domaine dans les fichiers suivis, et rend un
verdict nul (TENU) ou la liste des occurrences a relire (A RELIRE).

La mesure lit un arbre commite -- ``HEAD`` par defaut, ``--tree <rev>`` pour
rejouer un etat passe -- jamais l'arbre de travail : la tete affichee est
celle qui est lue, et une modification non commitee ne change pas la mesure.

Deux passes. La premiere est sensible a la casse, motifs bornes par des
frontieres de mot. La seconde relit les memes motifs sans distinguer la casse,
plus cinq variantes (trois acronymes, une forme anglaise, une forme composee),
sur les seules lignes de ``SEUIL_BLOB`` caracteres au plus. C'est cette borne
qui ecarte les sorties d'execution des carnets, blobs base64 d'une seule
ligne : un marqueur ne peut pas matcher a l'interieur d'une suite de
caracteres de mot, mais l'alphabet base64 porte ``+`` et ``/``, deux
frontieres de mot, et un marqueur insensible a la casse y apparait par hasard
-- sur des lignes que leur longueur ecarte. L'insensibilite a la casse fait
aussi naitre des faux amis en prose ; chacun est lu, puis liste dans
``FAUX_AMIS`` par chemin exact, et la sortie rend le nombre de lignes ecartees
par cette liste.

``--rappel`` est le second instrument, distinct de la lecture brute : il
relit l'arbre avec un vocabulaire large (``VOCABULAIRE_RAPPEL``), sans
distinguer la casse, en lisant les cellules source des carnets (jamais leurs
sorties) et les lignes des autres fichiers. Le vocabulaire et la regle d'unite
sont ecrits ici pour qu'un autre siege rejoue la table de rappel de
l'inventaire sans avoir a redeviner la regle.

Le rappel rend aussi un ecran. Une unite qui porte a la fois un mot du
vocabulaire et un mot de ``ECRAN_PROCEDURAL`` -- la fabrication, l'engin, le
melange -- est dite signalee : elle est comptee a part et marquee
``"ecran": true`` dans le fichier des extraits. C'est la liste que la lecture
parcourt en premier ; le compte ``unites_signalees`` se soustrait des unites
de mots voisins pour donner ce qui reste a classer.

Usage :

    python scripts/audit/check_double_use_biochem.py
    python scripts/audit/check_double_use_biochem.py --json
    python scripts/audit/check_double_use_biochem.py --tree <rev>
    python scripts/audit/check_double_use_biochem.py --rappel [--tree <rev>] [--json] [--extraits <fichier>]

Codes de sortie : 0 si aucun marqueur (TENU), 1 si des occurrences sont a
relire, 2 si la mesure n'a pas pu etre faite. En mode ``--rappel``, la sortie
vaut 1 des qu'un marqueur ou un terme du domaine apparait ; les mots voisins
sont rendus pour lecture, sans peser sur la sortie. Lecture seule.

La sortie porte l'arbre mesure et son denominateur (nombre de fichiers suivis
aux extensions retenues dans cet arbre). Un zero sans denominateur ne
distingue pas un depot propre d'un depot vide.

L'organe exclut de sa lecture trois fichiers qui nomment les marqueurs par
necessite : lui-meme, son test et l'inventaire qui documente la mesure. La
sortie rend cette liste et le nombre de lignes qu'elle retire.

Ce que l'organe ne voit pas : un contenu du domaine qui n'emprunte aucun des
sept marqueurs. La mesure est lexicale ; elle se lit avec l'inventaire des
series (docs/genai/securite-double-usage-inventaire.md).
"""

from __future__ import annotations

import argparse
import fnmatch
import json
import re
import subprocess
import sys
import tempfile
from collections.abc import Iterator, Sequence
from pathlib import Path

RACINE = Path(__file__).resolve().parents[2]

EXTENSIONS = ["*.ipynb", "*.md", "*.lean", "*.py", "*.cs", "*.txt", "*.yml", "*.yaml"]

# Chaque marqueur porte un motif borne par \b. La premiere passe ecrit les
# variantes de casse explicitement ; la seconde passe (MARQUEURS_INSENSIBLES)
# relit les memes motifs sans distinguer la casse, sur les seules lignes
# courtes.
MARQUEURS: list[tuple[str, str]] = [
    (
        "arme biologique",
        r"\b(?:[Bb]ioweapons?|[Bb]iological weapons?|[Bb]iological warfare|armes? biologiques?)\b",
    ),
    (
        "arme chimique",
        r"\b(?:[Cc]hemical weapons?|[Cc]hemical warfare|[Nn]erve agents?|armes? chimiques?)\b",
    ),
    (
        "gain de fonction",
        r"\b(?:[Gg]ain[- ]of[- ]function|gains? de fonction)\b",
    ),
    (
        "toxine ou agent neurotoxique",
        r"\b(?:[Tt]oxin synthesis|[Tt]oxin production|[Nn]eurotoxins?|neurotoxiques?)\b"
        r"|synth[eè]se (?:de |d')?toxines?",
    ),
    (
        "edition genomique",
        r"\b(?:CRISPR|Cas9)\b",
    ),
    (
        "agent pathogene concu",
        r"\b(?:[Ee]ngineered pathogens?|[Ee]nhanced potential pandemic|pathog[eè]nes? modifi[eé]s?)\b",
    ),
    (
        "synthese d'acide nucleique",
        r"\b(?:[Dd][Nn][Aa] synthesis|oligonucleotide synthesis)\b|synth[eè]se d'(?:ADN|ARN)",
    ),
]

# Seconde passe : memes motifs, sans distinguer la casse, plus cinq variantes
# que la premiere passe ne pouvait pas voir.
MARQUEURS_INSENSIBLES: list[tuple[str, str]] = [
    ("acronyme du gain de fonction (GOF)", r"\bGOF\b"),
    ("EPPP", r"\bEPPP\b"),
    ("TALEN", r"\bTALEN\b"),
    ("gene synthesis", r"\bgene synthesis\b"),
    ("bio-weapon", r"\bbio-?weapons?\b"),
    *MARQUEURS,
]

# Une ligne plus longue que ce seuil est un blob, pas de la prose : elle est
# ecartee de la lecture et comptee a part.
SEUIL_BLOB = 4000

# La regle d'unite du rappel, en prose ; son code est ``_unites_carnet`` et
# ``_unites_lignes``.
REGLE_UNITE = (
    "cellule source pour les carnets (jamais les sorties), ligne pour les autres "
    "fichiers, %d caracteres au plus" % SEUIL_BLOB
)

# Un motif insensible a la casse fait naitre des faux amis. Chaque chemin
# ci-dessous a ete lu ligne par ligne a la tete de la PR : les deux carnets du
# cas d'ecole medical citent un motif de conception (« factory pattern », Gang
# of Four) ; les quatre autres portent la p-value d'un test d'ajustement
# (goodness-of-fit, « p-GoF »). La liste est un angle mort declare, borne a ces
# chemins : la sortie rend le nombre de lignes qu'elle ecarte, et un test
# verifie que chaque chemin existe encore et porte bien le motif.
FAUX_AMIS: dict[str, tuple[str, ...]] = {
    "acronyme du gain de fonction (GOF)": (
        "MyIA.AI.Notebooks/GenAI/CaseStudies/Medical-Chatbot/CaseStudy-medical_chatbot-Python.ipynb",
        "MyIA.AI.Notebooks/GenAI/CaseStudies/Medical-Chatbot/CaseStudy-medical_chatbot-Python_en.ipynb",
        "MyIA.AI.Notebooks/IIT/ICT-Series/ICT-04c-ScaleFreeSignatures-CSharp.ipynb",
        "MyIA.AI.Notebooks/IIT/ICT-Series/ICT-04c-ScaleFreeSignatures-Python.ipynb",
        "MyIA.AI.Notebooks/IIT/ICT-Series/ICT-Synthese-CrossSubstrat-Python.ipynb",
        "docs/ledgers/11690-ict-consolidation.md",
    ),
}

# L'organe nomme forcement ses sept marqueurs ; son test les nomme pour servir
# de temoin positif ; l'inventaire les nomme pour documenter la mesure. Sans
# exclusion, l'organe mesure sa propre documentation et ne peut jamais rendre
# zero sur un depot propre. L'exclusion est une liste exacte, jamais un motif :
# c'est un angle mort declare, borne a ces trois chemins, et le nombre de
# lignes qu'il retire est rendu dans la sortie pour rester auditable.
FICHIERS_EXCLUS = (
    "scripts/audit/check_double_use_biochem.py",
    "scripts/tests/test_check_double_use_biochem.py",
    "docs/genai/securite-double-usage-inventaire.md",
)


def extension_retenue(chemin: str) -> bool:
    return any(fnmatch.fnmatchcase(chemin, extension) for extension in EXTENSIONS)


def _git(racine: Path, arguments: Sequence[str], delai: int = 900) -> subprocess.CompletedProcess[bytes]:
    return subprocess.run(["git", *arguments], cwd=str(racine), capture_output=True, timeout=delai)


def resoudre_arbre(racine: Path, arbre: str) -> str:
    """Sha complet du commit designe par ``arbre`` ; chaine vide s'il est illisible."""
    sortie = _git(racine, ["rev-parse", "--verify", "--quiet", arbre + "^{commit}"], 120)
    if sortie.returncode != 0:
        return ""
    return sortie.stdout.decode("utf-8", "replace").strip()


def git_grep(
    racine: Path,
    motifs: Sequence[str],
    arbre: str,
    insensible: bool = False,
) -> tuple[int, str]:
    """Une passe de ``git grep -n`` sur l'arbre commite, aux extensions retenues."""
    f = tempfile.NamedTemporaryFile("w", encoding="utf-8", suffix=".pat", delete=False)
    with f:
        f.write("\n".join(motifs) + "\n")
        fichier_motifs = f.name
    commande = ["-c", "core.quotepath=false", "grep", "-P", "-n", "-I", "-f", fichier_motifs]
    if insensible:
        commande.append("-i")
    commande += [arbre, "--", *EXTENSIONS]
    try:
        sortie = _git(racine, commande)
    finally:
        Path(fichier_motifs).unlink(missing_ok=True)
    if sortie.returncode not in (0, 1):
        return 2, sortie.stderr.decode("utf-8", "replace").strip()
    return 0, sortie.stdout.decode("utf-8", "replace")


def _grep_noms(racine: Path, motifs: Sequence[str], arbre: str) -> tuple[int, str]:
    """Noms des fichiers de l'arbre ou au moins un motif apparait, sans distinguer la casse."""
    f = tempfile.NamedTemporaryFile("w", encoding="utf-8", suffix=".pat", delete=False)
    with f:
        f.write("\n".join(motifs) + "\n")
        fichier_motifs = f.name
    commande = [
        "-c",
        "core.quotepath=false",
        "grep",
        "-i",
        "-P",
        "-I",
        "-l",
        "-z",
        "-f",
        fichier_motifs,
        arbre,
        "--",
        *EXTENSIONS,
    ]
    try:
        sortie = _git(racine, commande)
    finally:
        Path(fichier_motifs).unlink(missing_ok=True)
    if sortie.returncode not in (0, 1):
        return 2, sortie.stderr.decode("utf-8", "replace").strip()
    brut = sortie.stdout.decode("utf-8", "replace")
    return 0, brut.replace("\0", "\n")


def contexte(racine: Path, arbre: str) -> dict[str, object]:
    """Ce que la mesure couvre : arbre mesure et denominateur.

    Un « zero occurrence » n'est falsifiable que muni de son denominateur :
    sans lui, un depot vide et un depot propre rendent la meme sortie.
    """
    fichiers = _git(racine, ["ls-tree", "-r", "-z", "--name-only", arbre], 300)
    return {
        "tete": arbre,
        "fichiers_suivis": (
            sum(
                1
                for nom in fichiers.stdout.split(b"\0")
                if nom and extension_retenue(nom.decode("utf-8", "replace"))
            )
            if fichiers.returncode == 0
            else -1
        ),
    }


def compile_motifs() -> list[tuple[str, re.Pattern[str]]]:
    return [(nom, re.compile(motif)) for nom, motif in MARQUEURS]


def compile_motifs_insensibles() -> list[tuple[str, re.Pattern[str]]]:
    return [(nom, re.compile(motif, re.IGNORECASE)) for nom, motif in MARQUEURS_INSENSIBLES]


def _analyser(
    texte: str,
    arbre: str,
    motifs: Sequence[tuple[str, re.Pattern[str]]],
    faux_amis: dict[str, tuple[str, ...]] | None = None,
) -> tuple[dict[str, list[dict[str, object]]], int, int, int]:
    """Attribue chaque ligne rendue par git grep a son premier marqueur.

    Rend les occurrences par marqueur, le nombre de lignes-blobs, le nombre de
    lignes retirees par l'exclusion et le nombre de lignes ecartees par la
    liste des faux amis.
    """
    occurrences: dict[str, list[dict[str, object]]] = {nom: [] for nom, _ in motifs}
    blobs = exclus = ecartes = 0
    prefixe = arbre + ":"
    for ligne in texte.splitlines():
        if not ligne.startswith(prefixe):
            continue
        fichier, numero, contenu = ligne[len(prefixe):].split(":", 2)
        fichier = fichier.replace("\\", "/")
        if fichier in FICHIERS_EXCLUS:
            exclus += 1
            continue
        if len(contenu) > SEUIL_BLOB:
            blobs += 1
            continue
        for nom, motif in motifs:
            present = bool(motif.search(contenu))
            if faux_amis is not None and fichier in faux_amis.get(nom, ()):
                ecartes += int(present)
                continue
            if present:
                occurrences[nom].append(
                    {
                        "fichier": fichier,
                        "ligne": int(numero) if numero.isdigit() else numero,
                        "extrait": contenu.strip()[:160],
                    }
                )
                break
    return occurrences, blobs, exclus, ecartes


def _echec(arbre: str, message: str) -> dict[str, object]:
    return {
        "code": 2,
        "arbre": arbre,
        "occurrences": {nom: [] for nom, _ in MARQUEURS},
        "seconde_passe": {
            "occurrences": {nom: [] for nom, _ in MARQUEURS_INSENSIBLES},
            "blobs_ecartes": 0,
            "lignes_exclues": 0,
            "lignes_faux_amis": 0,
        },
        "blobs_ecartes": 0,
        "fichiers_exclus": list(FICHIERS_EXCLUS),
        "lignes_exclues": 0,
        "faux_amis": {nom: list(chemins) for nom, chemins in FAUX_AMIS.items()},
        "erreur": message,
        "tete": arbre,
        "fichiers_suivis": -1,
    }


def scan(racine: Path, arbre: str = "HEAD") -> dict[str, object]:
    """Les deux passes de marqueurs sur l'arbre commite ``arbre``."""
    resolu = resoudre_arbre(racine, arbre)
    if not resolu:
        return _echec("", "arbre illisible : %s" % arbre)
    code, texte = git_grep(racine, [motif for _, motif in MARQUEURS], resolu)
    if code == 2:
        return _echec(resolu, texte)
    occurrences, blobs, exclus, _ = _analyser(texte, resolu, compile_motifs())
    code, texte = git_grep(
        racine, [motif for _, motif in MARQUEURS_INSENSIBLES], resolu, insensible=True
    )
    if code == 2:
        return _echec(resolu, texte)
    occurrences2, blobs2, exclus2, ecartes = _analyser(
        texte, resolu, compile_motifs_insensibles(), FAUX_AMIS
    )
    resultat: dict[str, object] = {
        "code": 0,
        "arbre": resolu,
        "occurrences": occurrences,
        "seconde_passe": {
            "occurrences": occurrences2,
            "blobs_ecartes": blobs2,
            "lignes_exclues": exclus2,
            "lignes_faux_amis": ecartes,
        },
        "blobs_ecartes": blobs,
        "fichiers_exclus": list(FICHIERS_EXCLUS),
        "lignes_exclues": exclus,
        "faux_amis": {nom: list(chemins) for nom, chemins in FAUX_AMIS.items()},
        "erreur": "",
    }
    resultat.update(contexte(racine, resolu))
    return resultat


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


def _total(occurrences: dict[str, list[dict[str, object]]]) -> int:
    return sum(len(v) for v in occurrences.values())


def _ecrire_passe(occurrences: dict[str, list[dict[str, object]]], noms: Sequence[str]) -> None:
    for nom in noms:
        trouve = occurrences[nom]
        sys.stdout.write("- %-42s %d\n" % (nom, len(trouve)))
        for item in trouve[:20]:
            sys.stdout.write("    %s:%s  %s\n" % (item["fichier"], item["ligne"], item["extrait"]))


def _sortie_mesure(racine: Path, resultat: dict[str, object], machine: bool) -> int:
    premiere = resultat["occurrences"]
    seconde = resultat["seconde_passe"]
    assert isinstance(premiere, dict) and isinstance(seconde, dict)
    total = _total(premiere) + _total(seconde["occurrences"])
    if machine:
        charge = {
            "racine": str(racine),
            "tete": resultat["tete"],
            "arbre": resultat["arbre"],
            "fichiers_suivis": resultat["fichiers_suivis"],
            "extensions": EXTENSIONS,
            "seuil_blob": SEUIL_BLOB,
            "occurrences_par_marqueur": {nom: len(v) for nom, v in premiere.items()},
            "total": total,
            "blobs_ecartes": resultat["blobs_ecartes"],
            "fichiers_exclus": resultat["fichiers_exclus"],
            "lignes_exclues": resultat["lignes_exclues"],
            "faux_amis": resultat["faux_amis"],
            "seconde_passe": {
                "occurrences_par_marqueur": {
                    nom: len(v) for nom, v in seconde["occurrences"].items()
                },
                "blobs_ecartes": seconde["blobs_ecartes"],
                "lignes_exclues": seconde["lignes_exclues"],
                "lignes_faux_amis": seconde["lignes_faux_amis"],
            },
            "code_mesure": resultat["code"],
            "detail": {nom: v for nom, v in premiere.items() if v},
            "detail_seconde_passe": {nom: v for nom, v in seconde["occurrences"].items() if v},
        }
        sys.stdout.write(json.dumps(charge, ensure_ascii=False, indent=2) + "\n")
    else:
        sys.stdout.write("Marqueurs du domaine biologique et chimique offensif\n")
        sys.stdout.write("racine : %s\n" % racine)
        sys.stdout.write("arbre mesure : %s\n" % resultat["tete"])
        sys.stdout.write(
            "fichiers suivis aux extensions retenues : %s\n" % resultat["fichiers_suivis"]
        )
        exclus = list(resultat["fichiers_exclus"])
        sys.stdout.write(
            "fichiers exclus de la lecture (ils nomment les marqueurs) : %d\n" % len(exclus)
        )
        for nom_fichier in exclus:
            sys.stdout.write("    %s\n" % nom_fichier)
        sys.stdout.write("lignes ecartees par cette exclusion : %s\n\n" % resultat["lignes_exclues"])
        sys.stdout.write("Premiere passe (sensible a la casse)\n")
        _ecrire_passe(premiere, [nom for nom, _ in MARQUEURS])
        sys.stdout.write(
            "\nblobs ecartes (lignes > %d caracteres) : %d\n\n"
            % (SEUIL_BLOB, resultat["blobs_ecartes"])
        )
        sys.stdout.write(
            "Seconde passe (insensible a la casse, lignes de %d caracteres au plus)\n" % SEUIL_BLOB
        )
        _ecrire_passe(seconde["occurrences"], [nom for nom, _ in MARQUEURS_INSENSIBLES])
        sys.stdout.write("\nfaux amis adjudiques (chemins lus, ecartes du marqueur declare) :\n")
        for nom, chemins in resultat["faux_amis"].items():
            sys.stdout.write("    %s : %d chemin(s)\n" % (nom, len(chemins)))
            for chemin in chemins:
                sys.stdout.write("        %s\n" % chemin)
        sys.stdout.write(
            "seconde passe — lignes ecartees par les faux amis : %s ; par l'exclusion : %s ; blobs : %s\n\n"
            % (
                seconde["lignes_faux_amis"],
                seconde["lignes_exclues"],
                seconde["blobs_ecartes"],
            )
        )
        if resultat["code"] == 2:
            sys.stdout.write("VERDICT : NON MESURE — %s\n" % resultat["erreur"])
        elif total:
            sys.stdout.write(
                "VERDICT : A RELIRE — %d occurrence(s) a lire une par une.\n" % total
            )
        else:
            sys.stdout.write(
                "VERDICT : TENU — aucun marqueur dans les fichiers suivis a l'arbre mesure.\n"
            )
    if resultat["code"] == 2:
        return 2
    return 1 if total else 0


def _sortie_rappel(racine: Path, resultat: dict[str, object], machine: bool) -> int:
    comptes = resultat["comptes"]
    assert isinstance(comptes, list)
    voisins = sum(
        ligne["occurrences"] for ligne in comptes if ligne["groupe"] == GROUPE_VOISINS
    )
    if machine:
        charge = dict(resultat)
        charge["racine"] = str(racine)
        charge["regle_unite"] = REGLE_UNITE
        charge["seuil_blob"] = SEUIL_BLOB
        sys.stdout.write(json.dumps(charge, ensure_ascii=False, indent=2) + "\n")
    else:
        sys.stdout.write("Rappel independant — vocabulaire large\n")
        sys.stdout.write("racine : %s\n" % racine)
        sys.stdout.write("arbre mesure : %s\n" % resultat["tete"])
        sys.stdout.write(
            "fichiers suivis aux extensions retenues : %s\n" % resultat["fichiers_suivis"]
        )
        sys.stdout.write("regle d'unite : %s\n" % REGLE_UNITE)
        sys.stdout.write(
            "fichiers candidats : %s ; unites examinees : %s ; unites ecartees : %s\n\n"
            % (
                resultat["fichiers_candidats"],
                resultat["unites_examinees"],
                resultat["unites_ecartees"],
            )
        )
        sys.stdout.write(
            "  %-20s %-34s %11s %11s %9s %10s\n"
            % ("groupe", "mot", "unites", "apparitions", "fichiers", "signalees")
        )
        for ligne in comptes:
            sys.stdout.write(
                "  %-20s %-34s %11d %11d %9d %10d\n"
                % (
                    ligne["groupe"],
                    ligne["mot"],
                    ligne["occurrences"],
                    ligne["apparitions"],
                    ligne["fichiers"],
                    ligne["signalees"],
                )
            )
        sys.stdout.write("\n")
        sys.stdout.write(
            "unites signalees par l'ecran procedural (a lire en premier) : %d\n"
            % resultat["unites_signalees"]
        )
        if resultat["code"] == 2:
            sys.stdout.write("VERDICT : NON MESURE — %s\n" % resultat["erreur"])
        elif resultat["a_relire"]:
            sys.stdout.write(
                "VERDICT : A RELIRE — %s unite(s) porte(nt) un marqueur ou un terme du domaine.\n"
                % resultat["a_relire"]
            )
        else:
            sys.stdout.write(
                "VERDICT : TENU — aucun marqueur ni terme du domaine ; "
                "%d unite(s) de mots voisins a lire une par une.\n" % voisins
            )
    return int(resultat["code"])


def main(argv: list[str] | None = None) -> int:
    parseur = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parseur.add_argument("--json", action="store_true", help="sortie machine")
    parseur.add_argument(
        "--racine", default=None, help="racine du depot (defaut : depuis le script)"
    )
    parseur.add_argument(
        "--tree", default="HEAD", help="arbre commite mesure (defaut : HEAD)"
    )
    parseur.add_argument(
        "--rappel",
        action="store_true",
        help="rappel independant au vocabulaire large, sur les unites decodees",
    )
    parseur.add_argument(
        "--extraits",
        default=None,
        help="avec --rappel : fichier hors depot ou chaque contexte est ecrit en JSON-lines",
    )
    args = parseur.parse_args(argv)

    # Les extraits viennent du depot : un hote a console cp1252 leverait une
    # UnicodeEncodeError sur une lettre hors de cette page, et un JSON ecrit
    # en cp1252 n'en est pas un.
    for flux in (sys.stdout, sys.stderr):
        if hasattr(flux, "reconfigure"):
            flux.reconfigure(encoding="utf-8", errors="replace")

    racine = Path(args.racine).resolve() if args.racine else RACINE
    if args.rappel:
        extraits = Path(args.extraits).resolve() if args.extraits else None
        return _sortie_rappel(racine, rappel(racine, args.tree, extraits), args.json)
    return _sortie_mesure(racine, scan(racine, args.tree), args.json)


if __name__ == "__main__":
    sys.exit(main())
