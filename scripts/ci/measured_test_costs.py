#!/usr/bin/env python3
"""Cout MESURE des fichiers de test, pour une partition de jambes equitable.

**Le probleme.** `shard_pytest_paths.py` (#29389) repartit deja les fichiers
de test entre les jambes du job CPU par un proxy de cout. Ce proxy est la
**taille du fichier en octets** : il borne le nombre d'items collectes, mais
il ne dit rien du temps passe. Un petit fichier qui lance des
sous-processus est sous-pondere, un gros fichier d'assertions rapides est
sur-pondere. Mesure : au 2026-12-20 (run 50608688518), la jambe (2) a ete
coupee a 44,85 min contre 14,8 et 15,0 min sur les deux autres.

**Ce que fait ce module.** Il lit une **table de durees mesurees** --
secondes par fichier de test, versionnee dans le depot -- et la convertit en
poids de repartition. Pour un fichier mesure, le poids est sa duree reelle ;
pour un fichier non mesure, le poids est sa taille convertie en secondes par
la calibration de la table (ratio mesure : duree totale / taille totale des
fichiers mesures). Sans table, le repli est l'ancien comportement (octets) :
rien ne change tant que la table n'est pas la.

**La table.** `scripts/ci/test_cost_table.json` porte la provenance
(`measured_at`, `source`, `unit`) : une table sans provenance n'est pas un
tableau de mesures, c'est une estimation deguisee.

**Ecriture de la table.** Elle se construit depuis un rapport pytest
`--durations` :

    python -m pytest <suites> --durations=0 -q > rapport.txt
    python scripts/ci/measured_test_costs.py --write-from rapport.txt

Le rapport se lit ligne a ligne (`<duree>s <phase> <nodeid>`) et les durees
sont sommees par fichier de test. Le fichier est ecrit avec un point-virgule
final et des fins de ligne LF (convention du depot).

Lecture seule par defaut : ce module n'ecrit que sur demande explicite
(`--write-from`).
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from datetime import UTC, datetime
from pathlib import Path

#: Chemin relatif (depuis la racine du depot) de la table de couts.
COST_TABLE_RELPATH = "scripts/ci/test_cost_table.json"

#: Une ligne du rapport pytest `--durations` : duree, phase, nodeid.
DUREE_LIGNE = re.compile(
    r"^(?P<duree>[0-9]+(?:\.[0-9]+)?)s\s+(?P<phase>call|setup|teardown)\s+(?P<nodeid>\S+)"
)


def parse_durations(texte: str) -> dict[str, float]:
    """Secondes cumulees par fichier de test, depuis un rapport `--durations`.

    Les phases `setup`, `call` et `teardown` sont additionnees : c'est le
    temps de mur attribuable au fichier. Les lignes qui ne sont pas des
    durees sont ignorees silencieusement (le rapport contient autre chose).
    """
    totaux: dict[str, float] = {}
    for ligne in texte.splitlines():
        trouve = DUREE_LIGNE.match(ligne.strip())
        if trouve is None:
            continue
        nodeid = trouve.group("nodeid")
        fichier = nodeid.split("::", 1)[0].replace("\\", "/")
        if not fichier:
            continue
        totaux[fichier] = totaux.get(fichier, 0.0) + float(trouve.group("duree"))
    return totaux


def load_table(repo_root: Path, relpath: str = COST_TABLE_RELPATH) -> dict[str, float]:
    """Table de couts (secondes par fichier). Vide si absente ou illisible.

    Une table illisible ne doit jamais faire echouer la CI : le repli est
    l'ancien proxy (taille), et l'absence de table se voit dans le rapport
    de repartition.
    """
    chemin = repo_root / relpath
    try:
        donnees = json.loads(chemin.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {}
    fichiers = donnees.get("files")
    if not isinstance(fichiers, dict):
        return {}
    table: dict[str, float] = {}
    for rel, valeur in fichiers.items():
        try:
            table[str(rel)] = float(valeur)
        except (TypeError, ValueError):
            continue
    return table


def write_table(
    repo_root: Path,
    totaux: dict[str, float],
    source: str,
    relpath: str = COST_TABLE_RELPATH,
    measured_at: str | None = None,
) -> Path:
    """Ecrit la table de couts avec sa provenance. Retourne le chemin ecrit."""
    chemin = repo_root / relpath
    chemin.parent.mkdir(parents=True, exist_ok=True)
    charge = {
        "measured_at": measured_at or datetime.now(UTC).isoformat(timespec="seconds"),
        "source": source,
        "unit": "seconds",
        "files": {rel: round(valeur, 3) for rel, valeur in sorted(totaux.items())},
    }
    texte = json.dumps(charge, indent=2, sort_keys=True, ensure_ascii=False) + "\n"
    with chemin.open("w", encoding="utf-8", newline="\n") as sortie:
        sortie.write(texte)
    return chemin


def calibrate(table: dict[str, float], repo_root: Path) -> tuple[float, float]:
    """Le modele de cout des fichiers NON mesures : (intercept, pente).

    Un fichier de test ne coute pas proportionnellement a sa taille : il y a
    un cout FIXE par fichier (imports, fixtures, collecte) et une part
    proportionnelle a sa taille. Le modele ajuste est donc

        secondes ~= intercept + pente x octets

    ajuste par moindres carres sur les fichiers MESURES. C'est le seul lien
    entre les deux unites : sans lui, un poids en secondes et un poids en
    octets ne seraient pas comparables.

    Repli : si l'ajustement est degenere (moins de deux points, ou pente
    nulle ou negative -- une taille qui ne predit pas le temps), on revient
    au ratio agrege secondes/octets, qui est au moins une borne superieure
    du cout total mesure.
    """
    duree_totale = sum(table.values())
    taille_totale = 0
    points: list[tuple[int, float]] = []
    for rel, duree in table.items():
        try:
            taille = (repo_root / rel).stat().st_size
        except OSError:
            continue
        taille_totale += taille
        points.append((taille, duree))
    if duree_totale <= 0 or taille_totale <= 0:
        return 0.0, 0.0
    ratio = duree_totale / taille_totale
    if len(points) < 2:
        return 0.0, ratio
    n = len(points)
    sx = sum(x for x, _ in points)
    sy = sum(y for _, y in points)
    sxx = sum(x * x for x, _ in points)
    sxy = sum(x * y for x, y in points)
    denominateur = n * sxx - sx * sx
    if denominateur == 0:
        return 0.0, ratio
    pente = (n * sxy - sx * sy) / denominateur
    if pente <= 0:
        return 0.0, ratio
    intercept = (sy - pente * sx) / n
    if intercept < 0:
        intercept = 0.0
    return intercept, pente


def _taille(repo_root: Path, rel: str) -> int:
    try:
        return (repo_root / rel).stat().st_size
    except OSError:
        return 0


def weights(
    files: list[str], repo_root: Path, relpath: str = COST_TABLE_RELPATH
) -> dict[str, float]:
    """Poids de repartition, en secondes.

    Sans table : la taille en octets (comportement historique). Avec table :
    la duree mesuree quand elle existe, sinon le cout ESTIME par le modele
    calibre sur les fichiers mesures.
    """
    table = load_table(repo_root, relpath)
    if not table:
        return {rel: float(_taille(repo_root, rel)) for rel in files}
    intercept, pente = calibrate(table, repo_root)
    poids: dict[str, float] = {}
    for rel in files:
        if rel in table:
            poids[rel] = table[rel]
        else:
            poids[rel] = intercept + pente * _taille(repo_root, rel)
    return poids


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--write-from",
        nargs="+",
        default=[],
        help="Rapports pytest --durations a convertir en table de couts",
    )
    parser.add_argument(
        "--cost-table",
        default=COST_TABLE_RELPATH,
        help="Chemin relatif de la table (defaut : scripts/ci/test_cost_table.json)",
    )
    parser.add_argument(
        "--repo-root", default="", help="Racine du depot (defaut : la racine du module)"
    )
    parser.add_argument(
        "--source",
        default="",
        help="Provenance inscrite dans la table (message libre)",
    )
    args = parser.parse_args(argv)

    repo_root = (
        Path(args.repo_root).resolve()
        if args.repo_root
        else Path(__file__).resolve().parents[2]
    )

    if not args.write_from:
        table = load_table(repo_root, args.cost_table)
        if not table:
            print("table absente ou illisible : la repartition retombe sur la taille")
            return 1
        total = sum(table.values())
        print(f"table : {len(table)} fichier(s), {total:.1f} s cumulees")
        for rel, valeur in sorted(table.items(), key=lambda item: -item[1])[:20]:
            print(f"  {valeur:8.2f} s  {rel}")
        return 0

    totaux: dict[str, float] = {}
    lus: list[str] = []
    for nom in args.write_from:
        rapport = Path(nom)
        try:
            texte = rapport.read_text(encoding="utf-8", errors="replace")
        except OSError:
            print(f"rapport illisible : {rapport}", file=sys.stderr)
            return 2
        part = parse_durations(texte)
        if not part:
            print(
                f"aucune duree lue dans {rapport} : le format `--durations` a-t-il change ?",
                file=sys.stderr,
            )
            continue
        lus.append(rapport.name)
        for rel, valeur in part.items():
            # Deux rapports peuvent couvrir le meme fichier : on garde la
            # MESURE LA PLUS HAUTE (c'est la moins favorable, donc la plus
            # sure), jamais la somme -- qui compterait deux fois le meme test.
            if valeur > totaux.get(rel, 0.0):
                totaux[rel] = valeur
    if not totaux:
        print("aucune duree lue dans les rapports", file=sys.stderr)
        return 1
    source = args.source or "rapport(s) pytest --durations : " + ", ".join(lus)
    chemin = write_table(repo_root, totaux, source, args.cost_table)
    print(
        f"table ecrite : {chemin} ({len(totaux)} fichier(s), {sum(totaux.values()):.1f} s)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
