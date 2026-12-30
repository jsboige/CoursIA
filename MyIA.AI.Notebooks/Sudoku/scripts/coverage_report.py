"""coverage_report -- couverture des regles du corpus pilote, sans recherche (#27214).

Residu du volet 3 de l'Epic #26242 (issue #27214) apres la livraison du
format de trace verifiable (#30964), de l'aggregation par regle et par
strate (#30972) et du protocole v2 (#35549) : personne ne generait encore
les documents de trace a partir des corpus. Ce module ferme cet ecart.

Pour chaque grille distincte des six corpus pilotes, il resout par
l'organe natif ``InferenceSolver`` (regles nommees de ``RULE_ORDER``
seulement, aucune recherche ni retour arriere), convertit la trace en
document durable par ``trace_document.to_document`` et ne compte les pas
que si ``trace_document.verify_document`` accepte le document -- le
meme controle que ``measure_coverage`` applique aux traces, ici porte sur
le document. L'aggregation par regle et par strate passe par
``trace_document.coverage_report`` et ``render_coverage`` ; aucune
reimplementation du solveur, du verificateur ni de l'aggregation.

Les strates viennent du manifeste committe
``MyIA.AI.Notebooks/Sudoku/Puzzles/effort_labels.csv`` (protocole v2,
``frontier_v2.py label``) : l'effort y est mesure par
``corpus.search_effort`` et la strate definie par le seuil 13, jamais par
le resultat de l'inference. Une grille absente du manifeste fait echouer
la generation au lieu d'etre placee dans une strate supposee.

La page ``MyIA.AI.Notebooks/Sudoku/COUVERTURE.md`` est generee par
``--write`` et controlee par ``--check`` (suite de tests CI, comme la
frontiere de ``FRONTIERE-INFERENCE.md`` dans ``test_ecarts_27533.py``).

Usage :

    python scripts/coverage_report.py --write
    python scripts/coverage_report.py --check
    python scripts/coverage_report.py --limit 10 --markdown
    python scripts/coverage_report.py --json /chemin/rapport.json
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import sys
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

_SUDOKU = Path(__file__).resolve().parents[1]
for _p in (str(_SUDOKU), str(_SUDOKU / "scripts")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from inference_trace import InferenceSolver, parse_grid  # noqa: E402
from path_profile import load_puzzles  # noqa: E402
from trace_document import (  # noqa: E402
    coverage_entry,
    coverage_report,
    render_coverage,
    to_document,
    CoverageEntry,
)

# Les six corpus du pilote, dans l'ordre de `frontier_v2.CORPUS` et de
# `rule_class_coverage.CORPUS_PILOTE`.
CORPUS = (
    "Sudoku_gen_facile.txt",
    "Sudoku_gen_moyen.txt",
    "Sudoku_gen_difficile.txt",
    "Sudoku_Easy51.txt",
    "Sudoku_hardest.txt",
    "Sudoku_top95.txt",
)
PUZZLES = _SUDOKU / "Puzzles"
MANIFESTE = PUZZLES / "effort_labels.csv"
PAGE = _SUDOKU / "COUVERTURE.md"

# Seuil de strate du protocole v2 (frontier_v2.SEUEIL_REFERENCE) : la
# strate haute commence a 13 decisions de retour arriere.
SEUIL_REFERENCE = 13

MANIFESTE_CHAMPS = ("corpus", "index", "sha256", "effort", "bande", "strate")


def empreinte(grille: str) -> str:
    """SHA-256 de la chaine de 81 caracteres, telle qu'elle est lue.

    Meme definition que ``frontier_v2.empreinte`` : la jonction avec le
    manifeste porte sur cette forme, pas sur une grille reserialisee.
    """
    return hashlib.sha256(grille.encode("utf-8")).hexdigest()


def strate(valeur: int, seuil: int = SEUIL_REFERENCE) -> str:
    """Strate du protocole v2 : definie par l'echelle, jamais par ``R``.

    Reproduction de ``frontier_v2.strate`` pour garder le module sur la
    stdlib seule ; les tests la confrontent a la colonne ``strate`` du
    manifeste committe, genere par ``frontier_v2`` lui-meme.
    """
    if valeur < 0:
        return "hors_echelle"
    if valeur >= seuil:
        return "haut"
    if valeur >= 6:
        return "milieu"
    return "bas"


def load_manifest(manifest_path: Path = MANIFESTE) -> Dict[str, Dict[str, object]]:
    """Manifeste d'efforts par empreinte de grille. Fail-closed.

    Levee ``FileNotFoundError`` si le manifeste est absent (il est
    committe avant toute etude, protocole v2 section 3) et
    ``ValueError`` sur une ligne incomplète, une strate inconnue ou un
    doublon d'empreinte : aucun strate n'est devine.
    """
    if not manifest_path.is_file():
        raise FileNotFoundError(
            f"manifeste absent : {manifest_path} "
            "(generer avec `frontier_v2.py label --write`)")
    index: Dict[str, Dict[str, object]] = {}
    with manifest_path.open(encoding="utf-8", newline="") as flux:
        for ligne in csv.DictReader(flux):
            if tuple(ligne) != MANIFESTE_CHAMPS:
                raise ValueError(f"manifeste : en-tete inattendu {tuple(ligne)}")
            if not ligne["sha256"] or not ligne["corpus"]:
                raise ValueError(f"manifeste : ligne incomplete {ligne}")
            try:
                effort = int(ligne["effort"])
            except ValueError:
                raise ValueError(f"manifeste : effort non entier {ligne}") from None
            attendu = strate(effort)
            if ligne["strate"] != attendu:
                raise ValueError(
                    f"manifeste : strate {ligne['strate']!r} incoherente avec "
                    f"effort {effort} (attendu {attendu!r}) pour {ligne['sha256'][:16]}")
            if ligne["sha256"] in index:
                raise ValueError(f"manifeste : empreinte dupliquee {ligne['sha256'][:16]}")
            index[ligne["sha256"]] = {
                "corpus": ligne["corpus"], "index": int(ligne["index"]),
                "effort": effort, "bande": ligne["bande"], "strate": ligne["strate"],
            }
    return index


def distinct_puzzles(corpus_dir: Path = PUZZLES) -> List[Tuple[str, str, str]]:
    """Grilles distinctes des six corpus : (empreinte, corpus, grille).

    Dedup par empreinte de la ligne telle qu'elle est lue, dans l'ordre
    des corpus et des fichiers ; la premiere occurrence nomme le corpus
    d'origine. Aucune exclusion autre que le format de ``load_puzzles``.
    """
    vues: Dict[str, Tuple[str, str, str]] = {}
    for nom in CORPUS:
        lignes, _ignorees = load_puzzles(corpus_dir / nom)
        for ligne in lignes:
            sha = empreinte(ligne)
            if sha not in vues:
                vues[sha] = (sha, nom, ligne)
    return list(vues.values())


def generate(corpus_dir: Path = PUZZLES, manifest_path: Path = MANIFESTE,
             limit: Optional[int] = None) -> List[CoverageEntry]:
    """Documents verifies de chaque grille distincte, dans l'ordre des corpus.

    Leve ``ValueError`` sur une grille absente du manifeste ou une trace
    non terminale (``to_document`` refuse une trace tronquee) : la
    generation s'interrompt plutot que de publier une couverture partielle
    sans le dire.
    """
    manifeste = load_manifest(manifest_path)
    grilles = distinct_puzzles(corpus_dir)
    if limit is not None:
        grilles = grilles[:limit]
    entries: List[CoverageEntry] = []
    for sha, _corpus, grille in grilles:
        etiquette = manifeste.get(sha)
        if etiquette is None:
            raise ValueError(
                f"grille absente du manifeste : {sha[:16]} ({grille[:9]}...) ; "
                "regenerer avec `frontier_v2.py label --write`")
        parse_grid(grille)  # forme controlee avant resolution
        trace = InferenceSolver(grille).solve()
        document = to_document(trace)
        entries.append(coverage_entry(str(etiquette["strate"]), document))
    return entries


def build_report(corpus_dir: Path = PUZZLES, manifest_path: Path = MANIFESTE,
                 limit: Optional[int] = None) -> Dict[str, object]:
    """Rapport de couverture complet, source declaree par empreinte du manifeste."""
    entries = generate(corpus_dir, manifest_path, limit=limit)
    source = hashlib.sha256(manifest_path.read_bytes()).hexdigest()
    rapport = coverage_report(entries,
                              rule_order=list(InferenceSolver.RULE_ORDER),
                              source_sha256=source)
    rapport["grilles_distinctes"] = len(entries)
    rapport["limite"] = limit
    return rapport


def render_page(rapport: Dict[str, object]) -> str:
    """Page commitee : methode, tableau regles x strates, lectures.

    Deterministe : aucune date, aucun chemin local. Le controle
    ``--check`` compare le fichier octet pour octet a cette sortie.
    """
    totals = rapport["totals"]
    lignes: List[str] = []
    lignes.append("# Couverture des règles sur les corpus du pilote, sans recherche")
    lignes.append("")
    lignes.append(
        "Chaque grille distincte des six corpus du pilote est résolue par "
        "[`InferenceSolver`](scripts/inference_trace.py) avec les seules règles "
        "nommées de `RULE_ORDER` : aucune valeur supposée, aucun retour "
        "arrière. La trace devient un document durable "
        "([`trace_document`](scripts/trace_document.py)) et ses pas ne sont "
        "comptés que si le document est accepté par la vérification contre "
        "l'oracle exact. Les strates viennent du manifeste d'effort committe "
        "[`Puzzles/effort_labels.csv`](Puzzles/effort_labels.csv) (protocole "
        "v2, seuil 13), jamais du résultat de l'inférence.")
    lignes.append("")
    lignes.append(
        f"Mesure : {totals['documents']} grilles distinctes, "
        f"{totals['accepted']} documents acceptés, {totals['refused']} refusés ; "
        f"{totals['solved']} résolues par les règles, {totals['stalled']} en "
        f"arrêt résiduel ; {totals['steps']} pas comptés.")
    lignes.append("")
    lignes.append("## Par strate")
    lignes.append("")
    lignes.append("| Strate | Documents | Acceptés | Résolues | Arrêts résiduels | Pas |")
    lignes.append("|---|---:|---:|---:|---:|---:|")
    for nom in rapport["strata"]:
        cell = rapport["by_stratum"][nom]
        lignes.append(f"| {nom} | {cell['documents']} | {cell['accepted']} | "
                      f"{cell['solved']} | {cell['stalled']} | {cell['steps']} |")
    lignes.append("")
    lignes.append("## Par règle et par strate")
    lignes.append("")
    lignes.append(render_coverage(rapport))
    lignes.append("")
    if rapport["rules_never_fired"]:
        lignes.append(
            f"{len(rapport['rules_never_fired'])} règle(s) ne tirent dans aucun "
            "document accepté : la couverture est une mesure sur ces corpus, "
            "pas une preuve que la règle est inutile ailleurs.")
        lignes.append("")
    lignes.append(
        "Généré par `scripts/coverage_report.py --write` ; fraicheur contrôlée "
        "par `--check` dans la suite Sudoku de la CI.")
    return "\n".join(lignes) + "\n"


def main(argv: Optional[Sequence[str]] = None) -> int:
    """Point d'entrée : génération, écriture, contrôle ou impression."""
    analyseur = argparse.ArgumentParser(description=__doc__)
    analyseur.add_argument("--corpus-dir", type=Path, default=PUZZLES,
                           help="dossier des six corpus (defaut : Sudoku/Puzzles)")
    analyseur.add_argument("--manifest", type=Path, default=MANIFESTE,
                           help="manifeste d'efforts (defaut : Puzzles/effort_labels.csv)")
    analyseur.add_argument("--page", type=Path, default=PAGE,
                           help="page generee (defaut : Sudoku/COUVERTURE.md)")
    analyseur.add_argument("--limit", type=int, default=None,
                           help="borne le nombre de grilles distinctes (diagnostic rapide)")
    analyseur.add_argument("--write", action="store_true",
                           help="ecrire la page generee")
    analyseur.add_argument("--check", action="store_true",
                           help="comparer la page commitee a la generation ; exit 1 si different")
    analyseur.add_argument("--json", type=Path, default=None,
                           help="ecrire le rapport complet dans ce fichier")
    analyseur.add_argument("--markdown", action="store_true",
                           help="imprimer la page generee")
    args = analyseur.parse_args(argv)

    rapport = build_report(args.corpus_dir, args.manifest, limit=args.limit)
    if args.json is not None:
        args.json.write_text(json.dumps(rapport, ensure_ascii=False, indent=1),
                             encoding="utf-8")
    texte = render_page(rapport)
    if args.write:
        args.page.write_text(texte, encoding="utf-8")
        print(f"page ecrite : {args.page} "
              f"({rapport['totals']['accepted']}/{rapport['totals']['documents']} "
              f"documents acceptes)")
        return 0
    if args.check:
        if not args.page.is_file():
            print(f"page absente : {args.page}")
            return 1
        actuel = args.page.read_text(encoding="utf-8")
        if actuel != texte:
            print(f"page perimee : {args.page} differe de la generation "
                  f"({len(actuel)} octets, {len(texte)} attendus) ; "
                  "regenerer avec --write")
            return 1
        print(f"page a jour : {args.page}")
        return 0
    if args.markdown:
        print(texte, end="")
        return 0
    totals = rapport["totals"]
    print(f"grilles distinctes={totals['documents']} "
          f"acceptees={totals['accepted']} refusees={totals['refused']} "
          f"resolues={totals['solved']} residuelles={totals['stalled']} "
          f"pas={totals['steps']} regles_ne_tirent_jamais="
          f"{len(rapport['rules_never_fired'])}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
