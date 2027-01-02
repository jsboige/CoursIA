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

Deux formes d'ancien index sont lues : l'index en tete (``3.9``, ``04_CRF``)
et, quand la SERIE preface ses carnets, le couple serie-index (``ICT-18``,
``GameTheory-23b``). Dans une telle serie un index se recycle : ``ICT-14`` a
designe l'energie libre (devenue ``ICT-10``) avant de designer la fleche du
temps (ancienne ``ICT-18``). La mesure rattache donc chaque libelle a la
chaine de SA cible, jamais a l'index seul.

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

#: Ancien index d'une serie qui preface ses carnets : le couple serie-index
#: (``ICT-18``, ``GameTheory-23b``). L'index en tete seul ne le voit pas --
#: ``ICT`` n'est pas un nombre -- et la chaine d'un carnet renomme dans une
#: telle serie restait vide : la mesure rendait zero sur toute la famille.
SERIES_OLD_INDEX_RE = re.compile(
    r"^(?P<series>[A-Za-z][A-Za-z0-9]*)-(?P<index>\d+[a-z]?)(?=[-.]|$)"
)

#: Numero courant en forme COURTE, en tete d'un libelle : ``05b — Ondelettes
#: 1D (ex WS-00a)``. Une serie a prefixe long y affiche le numero seul.
SHORT_INDEX_LEAD_RE = re.compile(r"^\s*(?P<index>\d+[a-z]?)(?![\w])")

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

    Un ancetre qui porte deja l'index CANONIQUE du carnet n'entre pas dans la
    chaine (``CV-01-Conv -> CV-01-Conv-Python``, ``ICT-14-Fleche ->
    ICT-14-ArrowOfTime``) : un changement de titre a index constant ne laisse
    aucun index perime, et le parcours continue vers ses propres ancetres.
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
            legacy_index_of(old_name) is not None and legacy_index_of(previous) is None
        ):
            predecessor[new_name] = old_name

    chains: dict[str, list[str]] = {}
    for new_name, candidate in predecessor.items():
        seen = {new_name, candidate}
        chain: list[str] = []
        current = new_index_of(new_name)
        while True:
            index = legacy_index_of(candidate)
            if index is not None and index != current and candidate not in chain:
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
        index = legacy_index_of(name)
        if index and index not in indexes:
            indexes.append(index)
    return indexes


def old_index_of(old_name: str) -> str | None:
    """Index de tete du nom ancien (``3.9``, ``2.3b``, ``03_CRF``) ou ``None``.

    L'index est lu sur le premier segment du nom, celui qui precede le
    premier tiret. Un nom dont l'index est suivi d'un tiret bas
    (``03_CRF_Etiquetage_Sequentiel``) est reconnu comme les autres : c'est
    l'index que le lecteur suit encore dans ses libelles.

    Cette fonction ne lit PAS l'index d'une serie a prefixe (``ICT-18``).
    Elle reste la forme etroite, celle qu'importe l'organe de reecriture
    (`fix_stale_index_labels.py`), qui n'a pas encore la garde des index
    recycles : sur ces familles il s'arrete en echec ferme (sortie 2) plutot
    que de reecrire un index courant. La lecture large est ``legacy_index_of``.
    """
    stem = old_name[:-6] if old_name.endswith(".ipynb") else old_name
    match = OLD_INDEX_RE.match(stem.split("-")[0])
    return match.group("index") if match else None


def series_index_of(old_name: str) -> str | None:
    """Index ``<Serie>-<NN>`` du nom ancien d'une serie a prefixe, ou ``None``.

    ``ICT-18-ArrowOfTime`` rend ``ICT-18``, ``GameTheory-23b-X`` rend
    ``GameTheory-23b``. Le prefixe fait partie de l'index : dans une telle
    serie il est le seul a distinguer deux series, et l'index nu s'y recycle
    d'un carnet a l'autre.
    """
    stem = old_name[:-6] if old_name.endswith(".ipynb") else old_name
    match = SERIES_OLD_INDEX_RE.match(stem)
    if not match:
        return None
    return "%s-%s" % (match.group("series"), match.group("index"))


def legacy_index_of(old_name: str) -> str | None:
    """Index que le lecteur suivait dans l'ancien nom, quelle que soit sa forme.

    Index en tete (``3.9``) ou couple serie-index (``ICT-18``) : la chaine des
    renommages et la mesure lisent cette forme large.
    """
    return old_index_of(old_name) or series_index_of(old_name)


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


def leads_with_short_index(label: str, new_index: str) -> bool:
    """Le libelle commence-t-il par le numero courant, sans le prefixe de serie ?

    Une serie a prefixe long affiche souvent le numero seul en tete de libelle
    (``05b — Ondelettes 1D (ex WS-00a)`` vers ``SignalProcessing-05b-...``).
    Ce libelle est a jour : l'ancien index y est une PROVENANCE annoncee
    (``ex``), pas un identifiant que le lecteur suivrait. La forme courte
    n'est acceptee qu'en tete, la ou se lit l'identifiant affiche : un nombre
    pris au milieu d'un titre n'est pas un index.
    """
    match = SHORT_INDEX_LEAD_RE.match(label)
    return bool(match) and match.group("index") == new_index.split("-", 1)[1]


def scan_text(text: str, origin: str, chains: dict[str, list[str]]) -> list[dict[str, Any]]:
    """Signale les liens d'un texte dont le libelle porte un index perime.

    Un lien est signale des que son libelle porte l'un des index de la
    chaine des renommages du carnet vise : la chaine entiere est examinee,
    pas seulement son maillon le plus ancien. Dans une serie a prefixe, un
    numero seul en tete de libelle compte comme l'index qu'il abrege, pour
    l'index courant comme pour un index perime.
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
        series = new_index.split("-")[0].lower()
        # Les ancetres d'une serie a prefixe portent un index de la forme
        # ``<Serie>-<NN>``. Quand c'est la meme serie, le prefixe figure dans
        # TOUT libelle, perime ou non : il ne prouve rien.
        prefixed = any("-" in index for index in indexes)
        same_series = any(index.lower().startswith(series + "-") for index in indexes)
        if not same_series and new_index.lower() in lowered:
            continue
        if not same_series and series in lowered:
            # ``RAG 01`` designe ``RAG-01`` : le prefixe de serie est la, seul le
            # separateur differe. Ce libelle n'est pas perime.
            continue
        # Index courant : jeton isole en forme longue (``ICT-14b`` ne l'est pas
        # pour un carnet ``ICT-14``) ou numero seul en tete de libelle ; sinon
        # la cible tranche.
        if prefixed and label_carries(label, new_index):
            continue
        if prefixed and leads_with_short_index(label, new_index):
            continue
        stale = [index for index in indexes if index != new_index]
        # Le jeton exact d'abord : sur une chaine mixte (``13`` puis ``ICT-13``),
        # ``[13]`` designe l'index en tete, pas sa forme prefixee.
        carried = next(
            (index for index in stale if label_carries(label, index)), None
        )
        if carried is None and prefixed:
            # Le numero seul en tete vaut comme dette : ``18 — Fleche du temps``
            # sur un carnet devenu ``ICT-14``.
            carried = next(
                (index for index in stale if leads_with_short_index(label, index)),
                None,
            )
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

    # Serie a prefixe : l'ancien index est le couple serie-index, et le
    # prefixe -- present dans tout libelle de la serie -- ne masque plus un
    # index perime. Un index recycle se lit sur la CIBLE : ``ICT-14`` est
    # l'ancien index de l'energie libre et l'index courant de la fleche du
    # temps.
    serie = {
        "ICT-14-ArrowOfTime-Python.ipynb": ["ICT-18-ArrowOfTime-Python.ipynb"],
        "ICT-10-FreeEnergy-Python.ipynb": ["ICT-14-FreeEnergy.ipynb"],
    }
    arrow = "ICT-14-ArrowOfTime-Python.ipynb"
    free = "ICT-10-FreeEnergy-Python.ipynb"
    stale = scan_text(
        "[ICT-18 — Fleche du temps](%s) puis [ICT-14 — Energie libre](%s)" % (arrow, free),
        "t.md",
        serie,
    )
    if [finding["old_index"] for finding in stale] != ["ICT-18", "ICT-14"]:
        print("ECHEC : les libelles perimes de la serie a prefixe n'ont pas ete signales", file=sys.stderr)
        return 1
    for text in (
        "[ICT-14 — Fleche du temps](%s)" % arrow,
        "[ICT-10 — Energie libre](%s)" % free,
        "[ICT-14b — Budget](%s)" % arrow,
        "[14 — Fleche du temps](%s)" % arrow,
    ):
        if scan_text(text, "t.md", serie):
            print("ECHEC : faux positif sur %r" % text, file=sys.stderr)
            return 1

    # Forme courte en tete de libelle : l'ancien index y est une provenance
    # annoncee (``ex``), pas une dette ; seul un libelle qui n'affiche pas
    # l'index courant est signale.
    ondelettes = {"SignalProcessing-05b-Ondelettes-1D-Python.ipynb": ["WS-00a-Ondelettes-1D.ipynb"]}
    cible = "SignalProcessing-05b-Ondelettes-1D-Python.ipynb"
    if scan_text("[05b — Ondelettes 1D (ex WS-00a)](%s)" % cible, "t.md", ondelettes):
        print("ECHEC : faux positif sur un libelle a forme courte", file=sys.stderr)
        return 1
    if len(scan_text("[WS-00a — Ondelettes 1D](%s)" % cible, "t.md", ondelettes)) != 1:
        print("ECHEC : le libelle a ancien index WS n'a pas ete signale", file=sys.stderr)
        return 1
    if len(scan_text("[18 — Fleche du temps](%s)" % arrow, "t.md", serie)) != 1:
        print("ECHEC : le numero ancien en forme courte n'a pas ete signale", file=sys.stderr)
        return 1

    if load_rename_chains(LEDGER_DIR) == {}:
        print("ECHEC : registre des renommages vide ou illisible", file=sys.stderr)
        return 1

    print("SELF-TEST OK : 6 positifs, 9 negatifs, registre lu")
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
