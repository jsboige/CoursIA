#!/usr/bin/env python3
"""Base commune de l'organe de double usage biologique et chimique (#26945, T7).

Ce module porte les **definitions partagees** de la mesure : la liste des
marqueurs et leurs variantes insensibles a la casse, la liste des faux amis
adjudiques (chemins lus un par un), la liste exacte des fichiers exclus (ceux
qui nomment les marqueurs par necessite), le seuil de longueur de ligne qui
ecarte les blobs base64, et les primitives d'acces a l'arbre commite (resolution
de l'arbre, `git grep`, denominateur des fichiers suivis) ainsi que la premiere
passe d'analyse des occurrences.

Le point d'entree de la mesure est `check_double_use_biochem.py` ; le rappel
independant a vocabulaire large est `check_double_use_biochem_rappel.py`. Les
deux importent d'ici : c'est ce module, et non un des deux instruments, qui
porte la regle -- une regle ecrite une seule fois.

Scission de #32153 : `check_double_use_biochem.py` depassait le plafond des
scripts neufs (800 lignes, `scripts/ci/script_size_ceilings.d/`). Les noms
publics restent accessibles depuis l'organe par re-export, pour ses tests et
pour les lecteurs existants.
"""

from __future__ import annotations

import fnmatch
import json
import re
import subprocess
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
        "MyIA.AI.Notebooks/GenAI/CaseStudies/Medical-Chatbot/CaseStudy-03-medical_chatbot-Python.ipynb",
        "MyIA.AI.Notebooks/GenAI/CaseStudies/Medical-Chatbot/CaseStudy-03-medical_chatbot-Python_en.ipynb",
        "MyIA.AI.Notebooks/IIT/ICT-Series/ICT-04c-ScaleFreeSignatures-CSharp.ipynb",
        "MyIA.AI.Notebooks/IIT/ICT-Series/ICT-04c-ScaleFreeSignatures-Python.ipynb",
        "MyIA.AI.Notebooks/IIT/ICT-Series/ICT-21-Synthese-CrossSubstrat-Python.ipynb",
        "docs/ledgers/11690-ict-consolidation.md",
    ),
}

# L'organe nomme forcement ses sept marqueurs ; sa base et le module du rappel
# les nomment aussi ; son test les nomme pour servir de temoin positif ;
# l'inventaire les nomme pour documenter la mesure. Sans exclusion, l'organe
# mesure sa propre documentation et ne peut jamais rendre zero sur un depot
# propre. L'exclusion est une liste exacte, jamais un motif : c'est un angle
# mort declare, borne a ces cinq chemins, et le nombre de lignes qu'il retire
# est rendu dans la sortie pour rester auditable.
FICHIERS_EXCLUS = (
    "scripts/audit/check_double_use_biochem.py",
    "scripts/audit/check_double_use_biochem_base.py",
    "scripts/audit/check_double_use_biochem_rappel.py",
    "scripts/tests/test_check_double_use_biochem.py",
    "docs/genai/securite-double-usage-inventaire.md",
)


def extension_retenue(chemin: str) -> bool:
    return any(fnmatch.fnmatchcase(chemin, extension) for extension in EXTENSIONS)


def _git(racine: Path, arguments: Sequence[str], delai: int = 900) -> subprocess.CompletedProcess[bytes]:
    return subprocess.run(["git", "-c", "core.quotePath=false", *arguments], cwd=str(racine), capture_output=True, timeout=delai)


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


