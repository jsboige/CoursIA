"""Compte les occurrences d'une famille de modeles dans les carnets GenAI.

Pourquoi cet organe existe
---------------------------
La section 10 de ``docs/genai/model-mapping.md`` annonce, pour douze familles
de modeles a poids ouverts, le nombre d'occurrences trouvees dans le carnet
qui l'execute. Ces chiffres sont des **mesures** : ils doivent donc etre
rejouables par un tiers. Tant que la methode de comptage n'est pas epinglee,
ils ne le sont pas -- et la colonne « Etat » (CUR / OBS / PED), qui repose sur
l'observation que le carnet cite appelle le modele en cellule de code, repose
elle-meme sur une mesure non refaisable.

La methode epinglee ici (verifiee le 2026-12-30 sur ``origin/main@2a38dc03f4a``)
est la suivante :

  * **occurrences**, et non cellules ni lignes : le motif est compte autant
    de fois qu'il apparait ;
  * **sensible a la casse** par defaut : ``Kokoro`` ne se confond pas avec
    ``kokoro`` ;
  * deux surfaces distinctes : les **cellules de code** (la source) et les
    **sorties commises** (texte des sorties de code) ; les cellules markdown
    sont comptees a part et ne sont jamais melangees aux deux autres ;
  * le motif est **epingle par famille** (``PINNED_PATTERNS``), et non deduit
    du texte : c'est la seule facon d'avoir un chiffre reproductible.

Ce qui se reproduit exactement sous cette regle, sur le commit de reference :
FLUX (15/6 et 3), Kokoro (34/12 et 36/22), XTTS (16/4), MusicGen (13/2 et
11/5), Demucs (8/2 et 13/5), Wan (5/5), Hunyuan (18/2), CogVideoX (10/1).
Quatre familles ne se reproduisent pas et doivent etre corrigees ou
qualifiees : SD 3.5, Qwen-Image-Edit, SVD (volet sorties) et Sora.

Usage
-----
Compter une famille dans un carnet donne :

    python scripts/notebook_tools/count_model_family.py \\
        --notebook MyIA.AI.Notebooks/GenAI/Audio/01-Foundation/Audio-01-5-TTS-Local-ONNX-Python.ipynb \\
        --pattern Kokoro

Rejouer toute la table de la section 10 d'un document donne :

    python scripts/notebook_tools/count_model_family.py \\
        --section-10 --doc docs/genai/model-mapping.md --root .

Codes de sortie : ``0`` tout se reproduit (ou la section est absente du
document), ``1`` au moins un couple de chiffres cite ne se reproduit pas,
``2`` usage invalide ou document/carnet introuvable.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from dataclasses import dataclass, field
from pathlib import Path

#: Racine des carnets GenAI : les chemins du tableau sont relatifs a ce prefixe.
GENAI_ROOT = "MyIA.AI.Notebooks/GenAI"

#: Motif epingle par famille (sensible a la casse). Une famille peut porter
#: plusieurs alternatives : elles sont comptees en une passe (la plus longue
#: d'abord), donc une variante qui contient une autre n'est pas double-comptee.
#:
#: Chaque motif a ete choisi pour reproduire les chiffres cites dans la
#: section 10 ; la famille qui ne se reproduit pas est signalee par l'organe,
#: avec la valeur mesuree -- qui est alors la valeur a ecrire dans le
#: document.
PINNED_PATTERNS: dict[str, tuple[str, ...]] = {
    "FLUX": ("FLUX.1",),
    "SD 3.5": ("stable-diffusion-3.5",),
    "Qwen-Image-Edit": ("Qwen-Image-Edit", "qwen_image_edit"),
    "Kokoro": ("Kokoro",),
    "XTTS": ("XTTS",),
    "MusicGen": ("MusicGen",),
    "Demucs": ("Demucs",),
    "Wan": ("Wan 2.1",),
    "Hunyuan": ("Hunyuan",),
    "CogVideoX": ("CogVideoX",),
    "SVD": ("SVD 1.1",),
    "Sora": ("Sora",),
}

#: Ce que chaque epingle dit de la citation qu'elle reproduit (ou non).
#: Sert de trace lisible dans la sortie de l'organe.
PIN_RATIONALE: dict[str, str] = {
    "FLUX": "le carnet nomme le modele « FLUX.1-schnell » / « FLUX.1-dev »",
    "SD 3.5": "l'identifiant du modele ; le nom de famille « SD 3.5 » ne suffit pas",
    "Qwen-Image-Edit": "deux graphies dans le carnet : « Qwen-Image-Edit » et « qwen_image_edit »",
    "Kokoro": "la graphie de marque (« Kokoro-82M ») se distingue de « kokoro-onnx »",
    "XTTS": "la graphie de marque",
    "MusicGen": "la graphie de marque se distingue de « facebook/musicgen-* »",
    "Demucs": "la graphie de marque se distingue de « htdemucs »",
    "Wan": "la version « Wan 2.1 » se distingue du seul nom de famille",
    "Hunyuan": "la graphie de marque",
    "CogVideoX": "la graphie de marque",
    "SVD": "la version « SVD 1.1 » se distingue du seul sigle",
    "Sora": "la graphie de marque se distingue de « sora-2 »",
}

#: Motif de la ligne d'en-tete du tableau de la section 10.
_HEADING_RE = re.compile(r"^##\s+(\d+)\.")
#: ``15 occurrences en code, 6 en sortie`` ou ``34 en code, 12 en sortie``.
_PRIMARY_COUNTS_RE = re.compile(
    r"(\d+)\s+(?:occurrences?\s+)?en\s+code\s*,\s*(\d+)\s+en\s+sortie"
)
#: Le commit de mesure epingle dans la section : ``origin/main@2a38dc03f4a``.
_REF_RE = re.compile(r"origin/main@([0-9a-f]{7,40})")
#: ``(36 en code, 22 en sortie)`` ou ``(3 en code)``.
_PAREN_COUNTS_RE = re.compile(
    r"(\d+)\s+en\s+code(?:\s*,\s*(\d+)\s+en\s+sortie)?"
)
#: Un chemin de carnet cite entre accents graves.
_PATH_RE = re.compile(r"`([^`]*?\.ipynb)`")


@dataclass
class Counts:
    """Occurrences d'un motif sur les trois surfaces d'un carnet."""

    code: int = 0
    markdown: int = 0
    outputs: int = 0

    def as_dict(self) -> dict[str, int]:
        return {"code": self.code, "markdown": self.markdown, "outputs": self.outputs}


@dataclass
class Citation:
    """Un chiffre cite dans le document, avec le carnet et le motif epingles."""

    family: str
    notebook: str
    pattern: tuple[str, ...]
    cited_code: int | None = None
    cited_outputs: int | None = None
    measured: Counts = field(default_factory=Counts)
    resolved_path: str = ""
    base_dir: str = ""
    error: str = ""

    @property
    def ok(self) -> bool:
        if self.error:
            return False
        if self.cited_code is not None and self.measured.code != self.cited_code:
            return False
        if self.cited_outputs is not None and self.measured.outputs != self.cited_outputs:
            return False
        return True

    def as_dict(self) -> dict[str, object]:
        return {
            "famille": self.family,
            "carnet": self.notebook,
            "motif": " | ".join(self.pattern),
            "cite_code": self.cited_code,
            "cite_sorties": self.cited_outputs,
            "mesure_code": self.measured.code,
            "mesure_sorties": self.measured.outputs,
            "mesure_markdown": self.measured.markdown,
            "chemin": self.resolved_path,
            "verdict": "OK" if self.ok else "MISMATCH",
            "erreur": self.error,
        }


def cell_text(cell: dict) -> str:
    """Source d'une cellule, quel que soit le decoupage (liste ou chaine)."""
    source = cell.get("source", [])
    if isinstance(source, list):
        return "".join(str(part) for part in source)
    return str(source)


def output_texts(cell: dict) -> list[str]:
    """Textes des sorties commises d'une cellule de code.

    Seul ``text/plain`` est retenu : la variante ``text/html`` repete le meme
    texte dans une autre forme, et la compter double les occurrences.
    """
    texts: list[str] = []
    for output in cell.get("outputs", []) or []:
        kind = output.get("output_type")
        if kind == "stream":
            texts.append("".join(str(part) for part in output.get("text", [])))
        elif kind in ("execute_result", "display_data"):
            value = (output.get("data") or {}).get("text/plain")
            if isinstance(value, list):
                texts.append("".join(str(part) for part in value))
            elif isinstance(value, str):
                texts.append(value)
    return texts


def count_occurrences(text: str, pattern: str | tuple[str, ...], ignore_case: bool) -> int:
    """Nombre d'occurrences du motif dans le texte.

    Une famille peut declarer plusieurs alternatives : elles sont comptees en
    une seule passe, la plus longue d'abord, pour qu'une variante qui contient
    une autre ne soit pas double-comptee.
    """
    alternatives = (pattern,) if isinstance(pattern, str) else pattern
    ordered = sorted(alternatives, key=len, reverse=True)
    regex = "|".join(re.escape(alt) for alt in ordered)
    flags = re.IGNORECASE if ignore_case else 0
    return len(re.findall(regex, text, flags=flags))


def count_notebook(path: Path, pattern: str | tuple[str, ...], ignore_case: bool = False) -> Counts:
    """Compte le motif sur les trois surfaces d'un carnet."""
    return count_notebook_text(path.read_text(encoding="utf-8"), pattern, ignore_case)


def section_body(document: str, number: int) -> str | None:
    """Corps de la section ``## <number>.`` d'un document markdown."""
    lines = document.splitlines()
    start: int | None = None
    for index, line in enumerate(lines):
        match = _HEADING_RE.match(line)
        if match and int(match.group(1)) == number:
            start = index
            break
    if start is None:
        return None
    body: list[str] = []
    for line in lines[start + 1 :]:
        if _HEADING_RE.match(line):
            break
        body.append(line)
    return "\n".join(body)


def table_rows(section: str) -> list[list[str]]:
    """Lignes du tableau markdown d'une section (en-tete et separateur exclus)."""
    rows: list[list[str]] = []
    for line in section.splitlines():
        stripped = line.strip()
        if not stripped.startswith("|"):
            continue
        cells = [cell.strip() for cell in stripped.strip("|").split("|")]
        if not cells:
            continue
        if all(set(cell) <= {"-", ":", " "} for cell in cells):
            continue
        if cells[0] == "Famille":
            continue
        rows.append(cells)
    return rows


def parse_citations(section: str) -> list[Citation]:
    """Extrait les citations de la section 10 (lignes de famille du tableau)."""
    citations: list[Citation] = []
    for cells in table_rows(section):
        if len(cells) < 4:
            continue
        family = cells[0]
        pattern = PINNED_PATTERNS.get(family)
        if pattern is None:
            continue
        note = cells[4] if len(cells) > 4 else ""
        principal = _PATH_RE.search(cells[3])
        if principal is None:
            continue
        base_dir = principal.group(1).rsplit("/", 1)[0] if "/" in principal.group(1) else ""
        counts = _PRIMARY_COUNTS_RE.search(note)
        citations.append(
            Citation(
                family=family,
                notebook=principal.group(1),
                pattern=pattern,
                cited_code=int(counts.group(1)) if counts else None,
                cited_outputs=int(counts.group(2)) if counts else None,
                base_dir=base_dir,
            )
        )
        # Occurrences secondaires : « aussi `carnet` (36 en code, 22 en sortie) ».
        for match in _PATH_RE.finditer(note):
            path = match.group(1)
            if path == principal.group(1):
                continue
            tail = note[match.end() :]
            paren = re.match(r"\s*\(([^)]*)\)", tail)
            if paren is None:
                continue
            numbers = _PAREN_COUNTS_RE.search(paren.group(1))
            if numbers is None:
                continue
            citations.append(
                Citation(
                    family=family,
                    notebook=path,
                    pattern=pattern,
                    cited_code=int(numbers.group(1)),
                    cited_outputs=int(numbers.group(2)) if numbers.group(2) else None,
                    base_dir=base_dir,
                )
            )
    return citations


def resolve_notebook(root: Path, notebook: str, base_dir: str = "") -> Path:
    """Resout un chemin de carnet cite.

    Le tableau cite des chemins relatifs a la racine GenAI
    (``Image/02-Advanced/...``) et, pour les occurrences secondaires, un nom
    de fichier seul (``Image-01-5-...ipynb``) : le dossier du carnet
    principal fait alors foi.
    """
    candidates = [root / notebook, root / GENAI_ROOT / notebook]
    if base_dir:
        candidates.insert(0, root / GENAI_ROOT / base_dir / notebook)
        candidates.insert(1, root / base_dir / notebook)
    for candidate in candidates:
        if candidate.exists():
            return candidate
    return candidates[0]


def read_notebook_at_ref(root: Path, path: Path, ref: str | None) -> str:
    """Contenu d'un carnet, soit sur l'arbre de travail, soit au commit epingle."""
    if not ref:
        return path.read_text(encoding="utf-8")
    import subprocess

    proc = subprocess.run(
        ["git", "-C", str(root), "show", f"{ref}:{path.relative_to(root).as_posix()}"],
        capture_output=True,
    )
    if proc.returncode != 0:
        raise OSError(
            f"carnet absent au commit {ref} : {path.relative_to(root).as_posix()}"
        )
    return proc.stdout.decode("utf-8")


def count_notebook_text(
    payload: str, pattern: str | tuple[str, ...], ignore_case: bool = False
) -> Counts:
    """Compte le motif sur les trois surfaces d'un carnet deja charge en memoire."""
    nb = json.loads(payload)
    code: list[str] = []
    markdown: list[str] = []
    outputs: list[str] = []
    for cell in nb.get("cells", []):
        kind = cell.get("cell_type")
        if kind == "code":
            code.append(cell_text(cell))
        elif kind == "markdown":
            markdown.append(cell_text(cell))
        outputs.extend(output_texts(cell))
    return Counts(
        code=sum(count_occurrences(t, pattern, ignore_case) for t in code),
        markdown=sum(count_occurrences(t, pattern, ignore_case) for t in markdown),
        outputs=sum(count_occurrences(t, pattern, ignore_case) for t in outputs),
    )


def check_section_10(
    root: Path,
    document_path: Path,
    ignore_case: bool = False,
    ref: str | None = None,
) -> tuple[list[Citation], bool, str | None]:
    """Rejoue les citations de la section 10.

    Renvoie ``(citations, section trouvee, commit de mesure)``. Le commit est
    celui epingle dans le document (``origin/main@<sha>``) quand il est
    declare, et celui demande en ligne de commande sinon.
    """
    document = document_path.read_text(encoding="utf-8")
    section = section_body(document, 10)
    if section is None:
        return [], False, None
    pinned = _REF_RE.search(section)
    measure_ref = ref or (pinned.group(1) if pinned else None)
    citations = parse_citations(section)
    for citation in citations:
        path = resolve_notebook(root, citation.notebook, citation.base_dir)
        citation.resolved_path = str(path)
        if not path.exists() and not measure_ref:
            citation.error = f"carnet introuvable : {path}"
            continue
        try:
            payload = read_notebook_at_ref(root, path, measure_ref)
            citation.measured = count_notebook_text(payload, citation.pattern, ignore_case)
        except (OSError, ValueError, json.JSONDecodeError) as exc:
            citation.error = f"carnet illisible : {exc}"
    return citations, True, measure_ref


def render_citations(citations: list[Citation]) -> str:
    """Rend le tableau des citations mesurees."""
    lines = [
        f"{'famille':17} {'motif':30} {'carnet':46} "
        f"{'cite(code/sorties)':20} {'mesure(code/sorties)':22} verdict"
    ]
    for citation in citations:
        cited = (
            f"{citation.cited_code if citation.cited_code is not None else '-'}"
            f"/{citation.cited_outputs if citation.cited_outputs is not None else '-'}"
        )
        measured = f"{citation.measured.code}/{citation.measured.outputs}"
        name = citation.notebook.rsplit("/", 1)[-1][:44]
        pattern = " | ".join(citation.pattern)
        verdict = "OK" if citation.ok else "MISMATCH"
        if citation.error:
            verdict = f"ERREUR ({citation.error})"
        lines.append(
            f"{citation.family:17} {pattern:30} {name:46} "
            f"{cited:20} {measured:22} {verdict}"
        )
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Compte les occurrences d'une famille de modeles dans un carnet.",
    )
    parser.add_argument("--notebook", help="chemin du carnet a mesurer")
    parser.add_argument("--pattern", help="motif a compter (sensible a la casse)")
    parser.add_argument(
        "--ignore-case",
        action="store_true",
        help="compter sans tenir compte de la casse (par defaut : sensible)",
    )
    parser.add_argument(
        "--section-10",
        action="store_true",
        help="rejouer toutes les citations de la section 10 du document",
    )
    parser.add_argument(
        "--doc",
        default="docs/genai/model-mapping.md",
        help="document markdown portant la section 10",
    )
    parser.add_argument(
        "--ref",
        default=None,
        help=(
            "commit de mesure ; par defaut, celui epingle dans le document "
            "(`origin/main@<sha>`)"
        ),
    )
    parser.add_argument("--root", default=".", help="racine du depot")
    parser.add_argument("--json", action="store_true", help="sortie JSON")
    parser.add_argument(
        "--pins",
        action="store_true",
        help="afficher la table des motifs eingles par famille, puis sortir",
    )
    args = parser.parse_args(argv)

    root = Path(args.root).resolve()

    if args.pins:
        print(render_pins())
        return 0

    if args.section_10:
        document_path = root / args.doc
        if not document_path.exists():
            print(f"document introuvable : {document_path}", file=sys.stderr)
            return 2
        citations, found, measure_ref = check_section_10(
            root, document_path, args.ignore_case, args.ref
        )
        if not found:
            print("section 10 absente du document : rien a rejouer")
            return 0
        mismatches = [c for c in citations if not c.ok]
        if args.json:
            print(
                json.dumps(
                    {
                        "commit_mesure": measure_ref,
                        "citations": [c.as_dict() for c in citations],
                        "mismatches": len(mismatches),
                    },
                    ensure_ascii=False,
                    indent=2,
                )
            )
        else:
            print(render_citations(citations))
            print()
            print(
                f"{len(citations)} citation(s) rejouee(s) au commit "
                f"{measure_ref or 'arbre de travail'}, "
                f"{len(mismatches)} non reproductible(s)"
            )
            for citation in mismatches:
                print(
                    f"  - {citation.family} ({' | '.join(citation.pattern)}) : "
                    f"cite {citation.cited_code}/{citation.cited_outputs}, "
                    f"mesure {citation.measured.code}/{citation.measured.outputs}"
                    + (f" -- {citation.error}" if citation.error else "")
                )
        return 1 if mismatches else 0

    if not args.notebook or not args.pattern:
        parser.error("--notebook et --pattern sont requis hors mode --section-10")
    notebook = Path(args.notebook)
    if not notebook.is_absolute():
        notebook = root / notebook
    if not notebook.exists():
        print(f"carnet introuvable : {notebook}", file=sys.stderr)
        return 2
    counts = count_notebook(notebook, args.pattern, args.ignore_case)
    if args.json:
        print(json.dumps(counts.as_dict(), ensure_ascii=False))
    else:
        print(f"motif {args.pattern!r} dans {notebook.name}")
        print(f"  cellules de code : {counts.code}")
        print(f"  cellules markdown : {counts.markdown}")
        print(f"  sorties commises  : {counts.outputs}")
    return 0


def render_pins() -> str:
    """Rend la table des epingles : famille, motif, ce que l'epingle dit."""
    lines = ["famille           motif epingle                      justification"]
    for family, alternatives in PINNED_PATTERNS.items():
        pattern = " | ".join(alternatives)
        lines.append(
            f"{family:17} {pattern:33} {PIN_RATIONALE.get(family, '')}"
        )
    return "\n".join(lines)


if __name__ == "__main__":
    raise SystemExit(main())
