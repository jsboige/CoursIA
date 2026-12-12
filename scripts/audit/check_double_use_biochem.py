#!/usr/bin/env python3
"""Mesure l'absence de contenu biologique ou chimique offensif dans le depot.

Le critere de democratisation du brouillon de position (#21703, section 2) a
deux bras. Le premier : aucune serie du depot n'a pour objet la production
d'agents biologiques ou chimiques. Cet organe mesure ce bras, par negatives :
il cherche les marqueurs du domaine dans les fichiers suivis, et rend un
verdict nul (TENU) ou la liste des occurrences a relire (A RELIRE).

La mesure passe par ``git grep`` (une passe, motifs sensibles a la casse et
bornes par des frontiers de mot). Les sorties d'execution des carnets sont
des blobs base64 : une longue suite de caracteres de mot, ou une frontiere de
mot ne peut pas tomber a l'interieur. Un marqueur ne peut donc pas y matcher
par hasard, et les carnets n'ont pas a etre parses.

Usage :

    python scripts/audit/check_double_use_biochem.py
    python scripts/audit/check_double_use_biochem.py --json

Codes de sortie : 0 si aucun marqueur (TENU), 1 si des occurrences sont a
relire, 2 si la mesure n'a pas pu etre faite. Lecture seule.

La sortie porte sa tete et son denominateur (nombre de fichiers suivis aux
extensions retenues). Un zero sans denominateur ne distingue pas un depot
propre d'un depot vide.

L'organe exclut de sa lecture trois fichiers qui nomment les marqueurs par
necessite : lui-meme, son test et l'inventaire qui documente la mesure. La
sortie rend cette liste et le nombre de lignes qu'elle retire.

Ce que l'organe ne voit pas : un contenu du domaine qui n'emprunte aucun des
sept marqueurs. La mesure est lexicale ; elle se lit avec l'inventaire des
series (docs/genai/securite-double-usage-inventaire.md).
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

RACINE = Path(__file__).resolve().parents[2]

EXTENSIONS = ["*.ipynb", "*.md", "*.lean", "*.py", "*.cs", "*.txt", "*.yml", "*.yaml"]

# Chaque marqueur porte un motif sensible a la casse, borne par \b. Les
# variantes de casse sont ecrites explicitement : un motif insensible a la
# casse matcherait dans les blobs base64 des sorties de carnets.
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

# Une ligne plus longue que ce seuil est un blob, pas de la prose : elle est
# ecartee de la lecture et comptee a part.
SEUIL_BLOB = 4000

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


def compile_motifs() -> list[tuple[str, re.Pattern[str]]]:
    return [(nom, re.compile(motif)) for nom, motif in MARQUEURS]


def git_grep(racine: Path) -> tuple[int, str]:
    """Une passe de git grep sur les fichiers suivis, aux extensions retenues."""
    with tempfile.NamedTemporaryFile("w", encoding="utf-8", suffix=".pat", delete=False) as f:
        f.write("\n".join(motif for _, motif in MARQUEURS))
        fichier_motifs = f.name
    commande = ["git", "grep", "-P", "-n", "-I", "-f", fichier_motifs, "--", *EXTENSIONS]
    try:
        sortie = subprocess.run(
            commande, cwd=str(racine), capture_output=True, timeout=900
        )
    finally:
        Path(fichier_motifs).unlink(missing_ok=True)
    code = sortie.returncode
    if code not in (0, 1):
        message = sortie.stderr.decode("utf-8", "replace").strip()
        return 2, message
    return 0, sortie.stdout.decode("utf-8", "replace")


def contexte(racine: Path) -> dict[str, object]:
    """Ce que la mesure couvre : tete mesuree et denominateur.

    Un « zero occurrence » n'est falsifiable que muni de son denominateur :
    sans lui, un depot vide et un depot propre rendent la meme sortie.
    """
    tete = subprocess.run(
        ["git", "rev-parse", "HEAD"], cwd=str(racine), capture_output=True, timeout=120
    )
    fichiers = subprocess.run(
        ["git", "ls-files", "--cached", "-z", "--", *EXTENSIONS],
        cwd=str(racine),
        capture_output=True,
        timeout=300,
    )
    return {
        "tete": tete.stdout.decode("utf-8", "replace").strip() if tete.returncode == 0 else "",
        "fichiers_suivis": (
            sum(1 for nom in fichiers.stdout.split(b"\0") if nom) if fichiers.returncode == 0 else -1
        ),
    }


def scan(racine: Path) -> dict[str, object]:
    code, texte = git_grep(racine)
    motifs = compile_motifs()
    occurrences: dict[str, list[dict[str, object]]] = {nom: [] for nom, _ in motifs}
    blobs = 0
    exclus = 0
    if code == 0:
        for ligne in texte.splitlines():
            parties = ligne.split(":", 2)
            if len(parties) != 3:
                continue
            fichier, numero, contenu = parties
            fichier = fichier.replace("\\", "/")
            if fichier in FICHIERS_EXCLUS:
                exclus += 1
                continue
            if len(contenu) > SEUIL_BLOB:
                blobs += 1
                continue
            for nom, motif in motifs:
                if motif.search(contenu):
                    occurrences[nom].append(
                        {
                            "fichier": fichier,
                            "ligne": int(numero) if numero.isdigit() else numero,
                            "extrait": contenu.strip()[:160],
                        }
                    )
                    break
    resultat: dict[str, object] = {
        "code": code,
        "occurrences": occurrences,
        "blobs_ecartes": blobs,
        "fichiers_exclus": list(FICHIERS_EXCLUS),
        "lignes_exclues": exclus,
        "erreur": texte if code == 2 else "",
    }
    resultat.update(contexte(racine))
    return resultat


def main(argv: list[str] | None = None) -> int:
    parseur = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parseur.add_argument("--json", action="store_true", help="sortie machine")
    parseur.add_argument("--racine", default=None, help="racine du depot (defaut : depuis le script)")
    args = parseur.parse_args(argv)

    racine = Path(args.racine).resolve() if args.racine else RACINE
    resultat = scan(racine)
    total = sum(len(v) for v in resultat["occurrences"].values())  # type: ignore[arg-type]

    # Les extraits viennent du depot : un hote a console cp1252 leverait une
    # UnicodeEncodeError sur une lettre hors de cette page, et un JSON ecrit
    # en cp1252 n'en est pas un.
    for flux in (sys.stdout, sys.stderr):
        if hasattr(flux, "reconfigure"):
            flux.reconfigure(encoding="utf-8", errors="replace")

    if args.json:
        charge = {
            "racine": str(racine),
            "tete": resultat["tete"],
            "fichiers_suivis": resultat["fichiers_suivis"],
            "extensions": EXTENSIONS,
            "occurrences_par_marqueur": {
                nom: len(v) for nom, v in resultat["occurrences"].items()  # type: ignore[union-attr]
            },
            "total": total,
            "blobs_ecartes": resultat["blobs_ecartes"],
            "fichiers_exclus": resultat["fichiers_exclus"],
            "lignes_exclues": resultat["lignes_exclues"],
            "code_mesure": resultat["code"],
            "detail": {
                nom: v
                for nom, v in resultat["occurrences"].items()  # type: ignore[union-attr]
                if v
            },
        }
        sys.stdout.write(json.dumps(charge, ensure_ascii=False, indent=2) + "\n")
    else:
        sys.stdout.write("Marqueurs du domaine biologique et chimique offensif\n")
        sys.stdout.write("racine : %s\n" % racine)
        sys.stdout.write("tete : %s\n" % resultat["tete"])
        sys.stdout.write("fichiers suivis aux extensions retenues : %s\n" % resultat["fichiers_suivis"])
        exclus = resultat["fichiers_exclus"]  # type: ignore[union-attr]
        sys.stdout.write("fichiers exclus de la lecture (ils nomment les marqueurs) : %d\n" % len(exclus))
        for nom_fichier in exclus:
            sys.stdout.write("    %s\n" % nom_fichier)
        sys.stdout.write("lignes ecartees par cette exclusion : %s\n\n" % resultat["lignes_exclues"])
        for nom, _ in MARQUEURS:
            trouve = resultat["occurrences"][nom]  # type: ignore[index]
            sys.stdout.write("- %-30s %d\n" % (nom, len(trouve)))
            for item in trouve[:20]:  # type: ignore[union-attr]
                sys.stdout.write("    %s:%s  %s\n" % (item["fichier"], item["ligne"], item["extrait"]))
        sys.stdout.write("\nblobs ecartes (lignes > %d caracteres) : %d\n" % (SEUIL_BLOB, resultat["blobs_ecartes"]))
        if resultat["code"] == 2:
            sys.stdout.write("VERDICT : NON MESURE — %s\n" % resultat["erreur"])
        elif total:
            sys.stdout.write("VERDICT : A RELIRE — %d occurrence(s) a lire une par une.\n" % total)
        else:
            sys.stdout.write("VERDICT : TENU — aucun marqueur dans les fichiers suivis.\n")

    if resultat["code"] == 2:
        return 2
    return 1 if total else 0


if __name__ == "__main__":
    sys.exit(main())
