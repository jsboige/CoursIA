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
sorties) et les lignes des autres fichiers. Il vit dans le module separe
``check_double_use_biochem_rappel.py`` (#32153, plafond des 800 lignes). Les
motifs, la liste des faux amis et la liste d'exclusion vivent une seule fois
dans ``check_double_use_biochem_base.py``, importe par les deux instruments :
c'est ce qui evite tout import circulaire quand ce fichier est lance en
script. Les noms publics restent re-exportes ici pour les lecteurs existants.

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

L'organe exclut de sa lecture les fichiers qui nomment les marqueurs par
necessite : ce fichier, sa base, le module du rappel, son test et
l'inventaire qui documente la mesure. La sortie rend cette liste et le nombre
de lignes qu'elle retire.

Ce que l'organe ne voit pas : un contenu du domaine qui n'emprunte aucun des
sept marqueurs. La mesure est lexicale ; elle se lit avec l'inventaire des
series (docs/genai/securite-double-usage-inventaire.md).
"""

import argparse
import json
import sys
from collections.abc import Sequence
from pathlib import Path

from check_double_use_biochem_base import (  # noqa: F401  (re-exports publics)
    EXTENSIONS,
    FAUX_AMIS,
    FICHIERS_EXCLUS,
    MARQUEURS,
    MARQUEURS_INSENSIBLES,
    RACINE,
    SEUIL_BLOB,
    compile_motifs,
    compile_motifs_insensibles,
    contexte,
    extension_retenue,
    git_grep,
    resoudre_arbre,
    scan,
)
from check_double_use_biochem_rappel import (  # noqa: F401
    ECRAN_PROCEDURAL,
    GROUPE_DOMAINE,
    GROUPE_MARQUEURS,
    GROUPE_MARQUEURS_SANS_CASSE,
    GROUPE_VOISINS,
    REGLE_UNITE,
    VOCABULAIRE_RAPPEL,
    _amorce,
    rappel,
)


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
