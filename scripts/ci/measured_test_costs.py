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
poids de repartition. Pour un fichier **present dans la table**, le poids est
sa duree reelle. Pour un fichier absent, le poids est une **part du budget
residuel** du corpus : le total mesure du run, moins la somme des durees
tabulees, reparti au prorata de la taille des fichiers. La somme des poids
reproduit ainsi **exactement le total mesure du corpus**.

**Pourquoi un budget residuel, et non un modele.** Un modele lineaire
`secondes = intercept + pente x octets` ajuste sur les **seuls fichiers
tabules** est biaise : ces fichiers sont les plus lents, leur cout fixe
d'import est eleve, et l'extrapolation applique ce cout fixe a TOUS les
fichiers, y compris les plus rapides. Mesure du 22/12 (revue du #33593) : la
table livre 31 fichiers pour 2 665,72 s, l'ajustement donne 67,34 s de cout
fixe et 0,000 82 s/octet, donc **80,33 s par fichier non mesure** -- les
1 696 fichiers non mesures pèsent 172 138 s, soit 47,8 h, contre un corpus
reellement mesure en quelques minutes de_CPU_ par jambe : le modele
surestime d'environ **30 fois**, et les durees mesurees ne pèsent plus que
1,9 % du total. Le budget residuel, lui, est une **mesure** : il vient du
rapport `--durations=0` du run complet, ou chaque fichier rapide est
compte. Le modele linear reste le **repli** quand la table ne porte pas
d'ancre (table ancienne, table ecrite a la main) : il est signale comme tel.

**La table.** `scripts/ci/test_cost_table.json` porte la provenance
(`measured_at`, `source`, `unit`), les durees tabulees (`files`) et l'**ancre**
(`corpus_total_seconds`, `corpus_files`, `corpus_total_source`) : le total
mesure du corpus, le nombre de fichiers qu'il a couverts, et la MESURE dont
vient ce total. Sans ancre, la table n'est pas un tableau de mesures, c'est
une estimation deguisee.

**D'ou vient l'ancre.** Deux voies, et la table dit laquelle elle a prise :

- le **rapport lui-meme** : un rapport `--durations=0` qui couvre TOUT le
  corpus donne le total de ses durees ; c'est l'ancre la plus exacte, et
  c'est celle que la CLI prend par defaut ;
- une **mesure externe**, quand le rapport ne couvre pas tout le corpus :
  `--corpus-total-seconds` avec `--corpus-total-source` (obligatoire) permet
  de fixer l'ancre sur une observation reelle du meme corpus -- les trois
  jambes d'un run CI, par exemple. L'ancre est alors une **borne**, pas une
  moyenne : elle majore le cout du corpus, donc le budget residuel, donc le
  poids des fichiers non mesures. Elle ne peut pas les sous-estimer.

**Ecriture de la table.** Elle se construit depuis un rapport pytest
`--durations=0` :

    python -m pytest <suites> --durations=0 -q > rapport.txt
    python scripts/ci/measured_test_costs.py --write-from rapport.txt

Le rapport se lit ligne a ligne (`<duree>s <phase> <nodeid>`) et les durees
sont sommees par fichier de test. Le fichier est ecrit avec un saut de ligne
final et des fins de ligne LF (convention du depot). Seuls les fichiers dont
la duree vaut au moins `SEUIL_TABLE` secondes entrent dans `files` ; les
autres restent dans l'ancre, qui est leur place exacte.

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

#: Duree minimale (secondes) pour qu'un fichier entre dans `files`. En dessous,
#: le fichier reste dans l'ancre du corpus : sa place exacte y est deja.
SEUIL_TABLE = 1.0

#: Marqueurs d'un test dont la duree depend de l'ETAT AMBIANT de la machine
#: qui l'a joue : appel reel a l'API GitHub, lecture du journal local, parcours
#: des worktrees locaux. Une telle mesure ne se transporte pas sur un runner
#: CI neuf : elle est exclue de la table ET de l'ancre. Detection heuristique
#: (le source du test est lu) : la liste des exclus est inscrite dans la table,
#: pour etre relue a la main.
AMBIENT = re.compile(
    r"""(?ix)
    ( \bgh \s (pr|issue|api|run)\b            # la CLI GitHub sur donnees vives
    | api\.github\.com                        # l'API REST GitHub
    | merge_ready | prune_merged_worktrees    # outils lisant l'etat des PR
    | pick_idle_grain | pick_lane_record      # lecteurs de journal local
    | lane_claim                              # claims d'issue/PR vivants
    | slot_reservation | adjoint_prevalidation
    | anti_entropy_register )                 # tableau local / journal
    """
)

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


def load_measure(repo_root: Path, relpath: str = COST_TABLE_RELPATH) -> dict:
    """La table COMPLETE : durees tabulees, ancre et provenance.

    Retourne un dict vide si la table est absente ou illisible. La charge utile
    n'est un objet JSON que si elle porte une cle `files` : une liste (ou un
    nombre) n'est pas une table, elle ne doit pas faire echouer la lecture.
    """
    chemin = repo_root / relpath
    try:
        donnees = json.loads(chemin.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {}
    if not isinstance(donnees, dict):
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
    mesure = dict(donnees)
    mesure["files"] = table
    return mesure


def load_table(repo_root: Path, relpath: str = COST_TABLE_RELPATH) -> dict[str, float]:
    """Table de couts (secondes par fichier). Vide si absente ou illisible.

    Une table illisible ne doit jamais faire echouer la CI : le repli est
    l'ancien proxy (taille), et l'absence de table se voit dans le rapport
    de repartition.
    """
    return dict(load_measure(repo_root, relpath).get("files", {}))


def write_table(
    repo_root: Path,
    totaux: dict[str, float],
    source: str,
    relpath: str = COST_TABLE_RELPATH,
    measured_at: str | None = None,
    corpus_total_seconds: float | None = None,
    corpus_files: int | None = None,
    corpus_total_source: str | None = None,
    excluded_files: list[str] | None = None,
) -> Path:
    """Ecrit la table de couts avec sa provenance et son ancre.

    `corpus_total_seconds` est le total mesure du run source (tous fichiers
    confondus) : c'est lui qui borne le budget residuel. `corpus_files` est
    le nombre de fichiers couverts par ce run. Sans eux, la table n'a pas
    d'ancre et la repartition retombe sur le modele (repli, signale).
    `corpus_total_source` nomme la MESURE dont vient l'ancre quand elle
    n'est pas le rapport lui-meme (une observation de la CI, par exemple) :
    une ancre sans provenance n'est pas une mesure.
    `excluded_files` nomme les fichiers ecartees pour dependance a l'etat
    ambiant : la liste est dans la table, pour etre relue a la main.
    """
    chemin = repo_root / relpath
    chemin.parent.mkdir(parents=True, exist_ok=True)
    charge = {
        "measured_at": measured_at or datetime.now(UTC).isoformat(timespec="seconds"),
        "source": source,
        "unit": "seconds",
        "files": {rel: round(valeur, 3) for rel, valeur in sorted(totaux.items())},
    }
    if corpus_total_seconds is not None:
        charge["corpus_total_seconds"] = round(float(corpus_total_seconds), 3)
    if corpus_files is not None:
        charge["corpus_files"] = int(corpus_files)
    if corpus_total_source:
        charge["corpus_total_source"] = corpus_total_source
    if excluded_files:
        charge["excluded_files"] = sorted(excluded_files)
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

    **Ce modele est un REPLI, pas une mesure.** L'ajustement porte sur les
    seuls fichiers tabules, qui sont les plus lents : leur cout fixe est
    eleve, et l'extrapolation l'applique a tous les fichiers, y compris les
    plus rapides. Mesure du 22/12 : 67,34 s de cout fixe pour la table
    livree, soit 80,33 s par fichier non mesure -- environ 30 fois le cout
    reel observe. La voie exacte est le budget residuel (`weights()`), qui
    s'appuie sur l'ancre `corpus_total_seconds` de la table et **reproduit
    exactement le cout total mesure** du corpus.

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


def est_ambiant(repo_root: Path, rel: str) -> bool:
    """La duree mesuree de ce fichier depend-elle de l'etat de la machine ?

    Detection heuristique : le source du test est lu et cherche. Un test qui
    appelle l'API GitHub, lit le journal local ou parcours les worktrees de
    la machine ne donne pas la meme duree sur un runner CI neuf -- sa mesure
    ne doit donc ni entrer dans la table, ni dans l'ancre du corpus.
    """
    chemin = repo_root / rel
    try:
        texte = chemin.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return False
    return AMBIENT.search(texte) is not None


def weights(
    files: list[str], repo_root: Path, relpath: str = COST_TABLE_RELPATH
) -> dict[str, float]:
    """Poids de repartition, en secondes.

    Sans table : la taille en octets (comportement historique).

    Avec table **ancree** (`corpus_total_seconds` present) : la duree
    mesuree pour les fichiers tabules, et pour les autres une **part du
    budget residuel** -- le total mesure du corpus moins la somme des durees
    tabulees -- repartie au prorata de la taille. La somme des poids
    reproduit alors exactement le total mesure du corpus.

    Avec table **sans ancre** : le repli historique par modele lineaire
    ajuste sur les fichiers tabules. Ce repli est BIAISE (il extrapole le
    cout fixe des fichiers lents a tous les fichiers) : il ne vaut qu'un
    ordre de grandeur, et `ancre_manquante()` le signale.
    """
    mesure = load_measure(repo_root, relpath)
    table = mesure.get("files", {})
    if not table:
        return {rel: float(_taille(repo_root, rel)) for rel in files}
    poids: dict[str, float] = {}
    budget = _budget_residuel(mesure, table)
    if budget is not None:
        autres = [rel for rel in files if rel not in table]
        octets = sum(_taille(repo_root, rel) for rel in autres)
        for rel in files:
            if rel in table:
                poids[rel] = table[rel]
            elif octets > 0:
                poids[rel] = budget * _taille(repo_root, rel) / octets
            else:
                poids[rel] = 0.0
        return poids
    intercept, pente = calibrate(table, repo_root)
    for rel in files:
        if rel in table:
            poids[rel] = table[rel]
        else:
            poids[rel] = intercept + pente * _taille(repo_root, rel)
    return poids


def _budget_residuel(mesure: dict, table: dict[str, float]) -> float | None:
    """Le budget residuel du corpus, ou None si la table n'a pas d'ancre.

    C'est le total mesure du run source, moins la somme des durees tabulees :
    la part du corpus que la table ne detaille pas. Negative ou nulle, elle
    ne dit rien -- on rend alors None (repli par modele).
    """
    ancre = mesure.get("corpus_total_seconds")
    if not isinstance(ancre, (int, float)) or isinstance(ancre, bool):
        return None
    residuel = float(ancre) - sum(table.values())
    return residuel if residuel > 0 else None


def ancre_manquante(repo_root: Path, relpath: str = COST_TABLE_RELPATH) -> bool:
    """La table est-elle depourvue d'ancre (repli biaise en vigueur) ?"""
    mesure = load_measure(repo_root, relpath)
    if not mesure.get("files"):
        return False
    return _budget_residuel(mesure, mesure["files"]) is None


def fondement(repo_root: Path, relpath: str = COST_TABLE_RELPATH) -> str:
    """Le fondement des poids, en clair : de quoi ils sont tires.

    - `taille` : aucune table -- le proxy historique (octets) ;
    - `budget_residuel` : table ancree -- durees mesurees et budget residuel
      du corpus, dont la somme reproduit le total mesure ;
    - `modele` : table sans ancre -- repli biaise, signale.
    """
    mesure = load_measure(repo_root, relpath)
    if not mesure.get("files"):
        return "taille"
    if _budget_residuel(mesure, mesure["files"]) is None:
        return "modele"
    return "budget_residuel"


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
    parser.add_argument(
        "--exclude-ambiant",
        action="store_true",
        help=(
            "Ecarter de la table ET de l'ancre les fichiers dont la duree "
            "depend de l'etat de la machine (API GitHub, journal local, "
            "worktrees) : leur mesure ne se transporte pas sur un runner CI"
        ),
    )
    parser.add_argument(
        "--corpus-total-seconds",
        type=float,
        default=None,
        help=(
            "Ancre EXTERNE : total mesure du corpus (secondes de temps de "
            "test), quand il ne vient pas du rapport lui-meme -- une "
            "observation de la CI, par exemple. Sans elle, l'ancre est la "
            "somme des durees du rapport, qui ne vaut que si le rapport "
            "couvre TOUT le corpus."
        ),
    )
    parser.add_argument(
        "--corpus-files",
        type=int,
        default=None,
        help="Nombre de fichiers couverts par l'ancre (defaut : l'effectif mesure)",
    )
    parser.add_argument(
        "--corpus-total-source",
        default="",
        help="Provenance de l'ancre : la MESURE dont elle est tiree",
    )
    args = parser.parse_args(argv)

    repo_root = (
        Path(args.repo_root).resolve()
        if args.repo_root
        else Path(__file__).resolve().parents[2]
    )

    if not args.write_from:
        mesure = load_measure(repo_root, args.cost_table)
        table = mesure.get("files", {})
        if not table:
            print("table absente ou illisible : la repartition retombe sur la taille")
            return 1
        total = sum(table.values())
        print(f"table : {len(table)} fichier(s), {total:.1f} s cumulees")
        ancre = mesure.get("corpus_total_seconds")
        if isinstance(ancre, (int, float)) and not isinstance(ancre, bool):
            budget = _budget_residuel(mesure, table)
            print(
                f"ancre : {ancre:.1f} s mesurees sur {mesure.get('corpus_files', '?')} "
                f"fichier(s) -- budget residuel {budget:.1f} s"
                if budget is not None
                else f"ancre : {ancre:.1f} s -- budget residuel nul ou negatif"
            )
            origine = mesure.get("corpus_total_source")
            if origine:
                print(f"  provenance de l'ancre : {origine}")
        else:
            print(
                "ancre ABSENTE : le repli par modele lineaire s'applique, et il "
                "surestime les fichiers non mesures (voir la docstring du module)"
            )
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
    # La population eligible : par defaut tout le run mesure. Sur demande,
    # les fichiers dont la duree depend de l'etat ambiant de la machine sont
    # ecartes -- de la table ET de l'ancre (leur duree locale ne vaut pas
    # celle d'un runner CI neuf).
    exclus: list[str] = []
    if args.exclude_ambiant:
        for rel in sorted(totaux):
            if est_ambiant(repo_root, rel):
                exclus.append(rel)
        for rel in exclus:
            totaux.pop(rel, None)
    # L'ancre est le total mesure du run source, TOUS fichiers confondus : les
    # fichiers sous le seuil ne sont pas discarded, ils sont comptes la.
    ancre = sum(totaux.values())
    source_ancre = "rapport(s) pytest --durations : total des durees mesurees"
    if args.corpus_total_seconds is not None:
        # Ancre EXTERNE : le total du corpus vient d'une autre mesure (une
        # observation de la CI, typiquement). Elle doit dire de quoi elle
        # est tiree : une ancre sans provenance n'est pas une mesure.
        if not args.corpus_total_source:
            print(
                "ancre externe sans provenance : "
                "--corpus-total-source est obligatoire",
                file=sys.stderr,
            )
            return 2
        ancre = float(args.corpus_total_seconds)
        source_ancre = args.corpus_total_source
    tabules = {rel: valeur for rel, valeur in totaux.items() if valeur >= SEUIL_TABLE}
    chemin = write_table(
        repo_root,
        tabules,
        source,
        args.cost_table,
        corpus_total_seconds=ancre,
        corpus_files=args.corpus_files if args.corpus_files else len(totaux),
        corpus_total_source=source_ancre,
        excluded_files=exclus,
    )
    print(
        f"table ecrite : {chemin} ({len(tabules)} fichier(s) tabules, "
        f"{sum(tabules.values()):.1f} s -- ancre {ancre:.1f} s sur "
        f"{args.corpus_files if args.corpus_files else len(totaux)} fichier(s)"
        + (f", {len(exclus)} ecarte(s) pour dependance ambiante" if exclus else "")
        + ")"
    )
    print(f"  provenance de l'ancre : {source_ancre}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
