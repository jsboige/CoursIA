#!/usr/bin/env python3
"""Libelles de liens perimes : mesure de la dette de navigation (#35398).

Un renommage de carnets reecrit la CIBLE d'un lien, jamais son LIBELLE libre.
Quand le libelle porte l'index de l'ancien nom (par exemple ``[3.9]`` vers un
carnet devenu ``DL-09-...``), le lecteur voit un identifiant qui n'existe plus
au depot : c'est la dette mesuree par #35398.

L'organe lit le registre des renommages (``docs/reference/rename-ledger.d/``),
en deduit pour chaque carnet renomme les index de sa chaine d'ancetres, puis
signale les liens dont le libelle porte encore l'un de ces index.

Module pur : il ne modifie rien. Un correctif se fait par un organe distinct
(le meme qui connait les formes de libelle), la mesure reste la brique de base.

Usage :

    python scripts/notebook_tools/check_stale_index_labels.py
    python scripts/notebook_tools/check_stale_index_labels.py --json
    python scripts/notebook_tools/check_stale_index_labels.py --fail
    python scripts/notebook_tools/check_stale_index_labels.py --self-test
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path
from typing import Any, Iterable

ROOT = Path(__file__).resolve().parents[2]
LEDGER_DIR = ROOT / "docs" / "reference" / "rename-ledger.d"

#: Lien markdown vers un carnet : libelle sans crochet imbrique, cible jusqu'au
#: ``.ipynb``.
LINK_RE = re.compile(
    r"\[(?P<label>[^\[\]\n]*)\]\(<?(?P<target>[^()<>\s]+\.ipynb)(?=[#?)>\s])",
    re.IGNORECASE,
)

#: Index d'un nom de carnet en tete (avant le premier tiret) : ``3.9``,
#: ``2.3b``, ``04``. Le separateur qui suit l'index peut etre un tiret, un
#: tiret bas ou la fin du nom : les noms d'index historique separes par un
#: tiret bas (``03_CRF_Etiquetage_Sequentiel``) portent un index au meme titre
#: que les autres (``03-CRF``), sinon la chaine des renommages s'arrete a
#: moitie et le lecteur ne voit jamais l'index d'origine (#35398).
OLD_INDEX_RE = re.compile(r"^(?P<index>\d+(?:\.\d+)?[a-z]?)(?=[-_.]|$)")

#: Dossiers ou la mesure n'a pas de sens (dependances, artefacts, scratch).
SKIP_DIRS = {".git", ".tmp", ".lake", "node_modules", "dist", "build", "site", "__pycache__"}

#: Familles de fichiers balayes : prose et cellules markdown des carnets.
SCAN_SUFFIXES = (".md", ".ipynb")


def load_rename_chains(ledger_dir: Path = LEDGER_DIR) -> dict[str, list[str]]:
    """Rend ``nom nouveau -> ancetres porteurs d'un index``, du plus proche au plus ancien.

    Le registre est la seule source de verite : aucune table d'index n'est
    ecrite a la main ici (une table ecrite a la main derive au prochain
    renommage, ce que #35398 reproche).

    Un carnet traverse parfois plusieurs lignes du registre : renomme
    (``4.1-X -> CV-01-X``), puis deplace a nom constant
    (``CV-01-X -> CV-01-X``, autre dossier). La derniere ligne lue ne porte
    alors plus l'index d'origine : on retient l'ancien nom porteur d'un index
    de tete, on ignore les lignes a nom constant, et on suit la chaine des
    renommages jusqu'au plus ancien nom (``4.1-X -> CV-01-X -> CV-01-X-Python``
    rend ``4.1-X``).

    La chaine se remonte jusqu'a sa RACINE, pas seulement jusqu'au premier
    ancetre porteur d'un index : un carnet passe par `03_CRF` puis `05_CRF`
    puis `NLP-05` (#35398, releve du 29/12).

    TOUS les index de la chaine sont conserves, du plus proche au plus
    ancien : un libelle perime peut porter l'un ou l'autre (``[05 - CRF]``
    comme ``[03 - CRF]`` vers le meme carnet), et le registre porte chacun
    des deux maillons. Ne garder que le dernier (la racine) ferait disparaitre
    la dette des maillons intermediaires.

    Le registre peut contenir une boucle (``A -> B`` et ``B -> A``) : le
    parcours s'arrete sur le dernier maillon sur, jamais en boucle.
    """
    if not ledger_dir.is_dir():
        return {}
    pairs: list[tuple[str, str]] = []
    for tsv in sorted(ledger_dir.glob("*.tsv")):
        try:
            lines = tsv.read_text(encoding="utf-8").splitlines()
        except (OSError, UnicodeDecodeError):
            continue
        if not lines:
            continue
        header = lines[0].split("\t")
        if header[:2] != ["ancien", "nouveau"]:
            continue
        for line in lines[1:]:
            parts = line.split("\t")
            if len(parts) < 2 or not parts[0] or not parts[1]:
                continue
            old_name, new_name = Path(parts[0]).name, Path(parts[1]).name
            if old_name != new_name:
                pairs.append((new_name, old_name))

    predecessor: dict[str, str] = {}
    for new_name, old_name in pairs:
        previous = predecessor.get(new_name)
        if previous is None or (
            old_index_of(old_name) is not None and old_index_of(previous) is None
        ):
            predecessor[new_name] = old_name

    chains: dict[str, list[str]] = {}
    for new_name, candidate in predecessor.items():
        seen = {new_name, candidate}
        chain: list[str] = []
        while True:
            if old_index_of(candidate) is not None and candidate not in chain:
                chain.append(candidate)
            if candidate not in predecessor:
                break
            following = predecessor[candidate]
            if following in seen:
                break
            seen.add(following)
            candidate = following
        chains[new_name] = chain
    return chains


def chain_indexes(chain: list[str]) -> list[str]:
    """Index de chaque ancetre de la chaine, du plus proche au plus ancien.

    Deux ancetres peuvent porter le meme index (renommage a l'identite) :
    l'index n'est alors retenu qu'une fois.
    """
    indexes: list[str] = []
    for name in chain:
        index = old_index_of(name)
        if index and index not in indexes:
            indexes.append(index)
    return indexes


def old_index_of(old_name: str) -> str | None:
    """Index de tete du nom ancien (``3.9``, ``2.3b``, ``03_CRF``) ou ``None``.

    L'index est lu sur le premier segment du nom, celui qui precede le
    premier tiret. Un nom dont l'index est suivi d'un tiret bas
    (``03_CRF_Etiquetage_Sequentiel``) est reconnu comme les autres : c'est
    l'index que le lecteur suit encore dans ses libelles.
    """
    stem = old_name[:-6] if old_name.endswith(".ipynb") else old_name
    match = OLD_INDEX_RE.match(stem.split("-")[0])
    return match.group("index") if match else None


def new_index_of(new_name: str) -> str | None:
    """Prefixe d'index du nom nouveau (``DL-09``, ``MLC-03b``) ou ``None``.

    Le nom canonique est ``<Prefixe>-<NN><lettre?>-<Titre>-<Noyau>`` : le
    prefixe d'index est donc le premier couple de segments (``DL`` et ``09``).
    Un nom deja canonique garde cet index ; un nom sans prefixe de serie n'en a
    pas et n'est pas mesure.
    """
    stem = new_name[:-6] if new_name.endswith(".ipynb") else new_name
    parts = stem.split("-")
    if len(parts) < 2:
        return None
    head = parts[0]
    if not head or not head[0].isalpha():
        return None
    second = parts[1]
    if not second[:1].isdigit():
        return None
    return "%s-%s" % (head, second)


def label_carries(label: str, index: str) -> bool:
    """Le libelle porte-t-il cet index comme jeton isole ?

    ``3.9`` et ``3.9d`` sont des jetons ; ``03-Deep-Learning`` et ``2.10`` ne le
    sont pas de la meme facon (le deuxieme est un prefixe de nom de fichier).
    Le predicat est volontairement strict : il vaut mieux laisser un cas douteux
    au controle humain que réécrire un libelle qui n'était pas perime.
    """
    return bool(re.search(r"(?<![\w.-])" + re.escape(index) + r"(?![\w])", label))


def scan_text(text: str, origin: str, chains: dict[str, list[str]]) -> list[dict[str, Any]]:
    """Signale les liens d'un texte dont le libelle porte un index perime.

    Un lien est signale des que son libelle porte l'un des index de la
    chaine des renommages du carnet vise : la chaine entiere est examinee,
    pas seulement son maillon le plus ancien.
    """
    findings: list[dict[str, Any]] = []
    for match in LINK_RE.finditer(text):
        label = match.group("label")
        target = match.group("target")
        base = target.rsplit("/", 1)[-1]
        chain = chains.get(base)
        if not chain:
            continue
        indexes = chain_indexes(chain)
        new_index = new_index_of(base)
        if not indexes or not new_index:
            continue
        lowered = label.lower()
        if new_index.lower() in lowered:
            continue
        # ``RAG 01`` designe ``RAG-01`` : le prefixe de serie est la, seul le
        # separateur differe. Ce libelle n'est pas perime.
        if new_index.split("-")[0].lower() in lowered:
            continue
        carried = None
        for old_index in indexes:
            if old_index == new_index:
                continue
            if label_carries(label, old_index):
                carried = old_index
                break
        if carried is None:
            continue
        findings.append({
            "origin": origin,
            "label": label,
            "target": target,
            "old_index": carried,
            "old_indexes": indexes,
            "new_index": new_index,
            "notebook": base,
        })
    return findings


def iter_scannable(root: Path = ROOT) -> Iterable[Path]:
    """Fichiers de prose et carnets du depot, hors dependances."""
    for path in root.rglob("*"):
        # Parties RELATIVES : un worktree loge sous `.tmp/` etait saute en entier,
        # et la mesure rendait un faux zero.
        if SKIP_DIRS & set(path.relative_to(root).parts):
            continue
        if path.suffix in SCAN_SUFFIXES:
            yield path


def scan_notebook(path: Path, root: Path, chains: dict[str, list[str]]) -> list[dict[str, Any]]:
    """Cellules markdown d'un carnet : les sorties ne sont jamais lues."""
    try:
        notebook = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError):
        return []
    findings: list[dict[str, Any]] = []
    relative = path.relative_to(root).as_posix()
    for index, cell in enumerate(notebook.get("cells", [])):
        if cell.get("cell_type") != "markdown":
            continue
        source = "".join(cell.get("source", []))
        for finding in scan_text(source, "%s#cell%d" % (relative, index), chains):
            finding["cell"] = index
            findings.append(finding)
    return findings


def scan(root: Path = ROOT, chains: dict[str, list[str]] | None = None) -> list[dict[str, Any]]:
    """Toutes les occurrences mesurees sur l'arbre local."""
    if chains is None:
        chains = load_rename_chains()
    findings: list[dict[str, Any]] = []
    for path in iter_scannable(root):
        if path.suffix == ".md":
            try:
                text = path.read_text(encoding="utf-8")
            except (OSError, UnicodeDecodeError):
                continue
            findings.extend(scan_text(text, path.relative_to(root).as_posix(), chains))
        else:
            findings.extend(scan_notebook(path, root, chains))
    return findings


def summarize(findings: list[dict[str, Any]]) -> dict[str, Any]:
    """Agregat par famille de prefixe et par fichier."""
    families: dict[str, int] = {}
    files: dict[str, int] = {}
    for finding in findings:
        family = finding["new_index"].split("-")[0]
        families[family] = families.get(family, 0) + 1
        files[finding["origin"]] = files.get(finding["origin"], 0) + 1
    return {
        "count": len(findings),
        "files": len(files),
        "families": dict(sorted(families.items(), key=lambda item: (-item[1], item[0]))),
        "files_by_count": dict(sorted(files.items(), key=lambda item: (-item[1], item[0]))),
    }


def _self_test() -> int:
    """Controles positif et negatif (critere I : l'organe se prouve)."""
    chains = {"DL-09-Compression-Quantization-FP-Python.ipynb": ["3.9-Compression-Quantization-FP.ipynb"]}

    target = "DL-09-Compression-Quantization-FP-Python.ipynb"
    positive = scan_text(
        "voir [3.9](%s) et [3.9 — Compression](%s)" % (target, target),
        "t.md",
        chains,
    )
    if len(positive) != 2:
        print("ECHEC : les deux libelles perimes n'ont pas ete signales", file=sys.stderr)
        return 1

    negative = [
        "[DL-09](%s)" % target,                         # deja aligne
        "[3.9d](%s)" % target,                          # autre index ( lettre )
        "[13.9](%s)" % target,                          # chiffre prefixe
        "[3.9](Autre-Carnet.ipynb)",                    # cible non renommee
        "[Compression](%s)" % target,                   # prose sans index
    ]
    for text in negative:
        if scan_text(text, "t.md", chains):
            print("ECHEC : faux positif sur %r" % text, file=sys.stderr)
            return 1

    if load_rename_chains(LEDGER_DIR) == {}:
        print("ECHEC : registre des renommages vide ou illisible", file=sys.stderr)
        return 1

    print("SELF-TEST OK : 2 positifs, 5 negatifs, registre lu")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0] if __doc__ else None)
    parser.add_argument("--json", action="store_true", help="sortie JSON machine")
    parser.add_argument("--fail", action="store_true", help="code de sortie 1 si des liens perimes sont mesures")
    parser.add_argument("--self-test", action="store_true", help="controles positifs et negatifs")
    args = parser.parse_args(argv)

    if args.self_test:
        return _self_test()

    findings = scan()
    if args.json:
        payload = {"summary": summarize(findings), "findings": findings}
        sys.stdout.write(json.dumps(payload, ensure_ascii=False, indent=1) + "\n")
    else:
        summary = summarize(findings)
        print("Liens a libelle perime : %d occurrences dans %d fichiers" % (summary["count"], summary["files"]))
        for family, count in list(summary["families"].items())[:20]:
            print("  %-20s %d" % (family, count))
    return 1 if (args.fail and findings) else 0


if __name__ == "__main__":
    raise SystemExit(main())
