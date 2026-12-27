#!/usr/bin/env python3
"""Inventaire de ce qui sort d'un README reecrit entre deux revisions git (#33379).

Pourquoi cet outil existe
-------------------------
Les reecritures de README (#3973, remontee ascendante #25670) sont relues sur
la qualite de l'ecriture, pas sur ce qu'elles retirent. Une mesure du 21/12
sur les 20 reecritures fusionnees en 30 h montre sept README amputes de
contenu reel : exercices, commandes, procedures, contrats de service,
checklists, liens et carnets nommes qu'aucun autre fichier du depot ne cite
plus. Exemple : `Open-WebUI/00-Tour-Plateforme/README.md` 326 -> 100 lignes,
quatre exercices disparus.

La longueur n'est pas le critere : un README long est accepte s'il est
stratifie. Le critere est la **conservation** : tout element qui sort d'un
README va quelque part (README enfant, annexe, carnet) ou sa disparition est
motivee. Cet organe rend cet inventaire mesurable : pour chaque element
retire d'un README, il cherche s'il reapparait dans la revision de tete,
ailleurs dans le depot, et rend le verdict `DEPLACE <chemin>` ou `PERDU`.

Comment ca marche
-----------------
1. Resolution des revisions : `--pr N` (tete `refs/pull/N/head`, base = point
   de branchement avec `origin/main`, sinon premier parent) ; `--commit SHA`
   (base = premier parent) ; ou `--base X --head Y` explicites.
2. Perimetre : les `README*.md` modifies entre les deux revisions
   (ajoutes, supprimes, modifies, renommes).
3. Inventaire avant/apres, par README : titres (niveau + texte normalise) ;
   liens (cible normalisee, ancre retiree) ; carnets nommes (`*.ipynb`) ;
   blocs de code (empreinte sha256 du contenu normalise) ; lignes de tableau ;
   nombres significatifs (au moins trois chiffres, ou pourcentages) ; sections
   d'exercice (titres portant `Exercice`, `Checklist`, `Prerequis`,
   `Demarrage`...).
4. Pour chaque element retire, recherche dans l'arbre de la tete, hors du
   README source : retrouve -> `DEPLACE <chemin>` ; absent -> `PERDU`.
   La recherche est **bornee par defaut** au dossier de chaque README
   (`--scope dossier`) : un seul `git grep` par dossier, et non un par
   README. Ce perimetre est **majorant** : un element deplace hors du
   dossier du README est compte perdu alors qu'il existe ailleurs dans le
   depot. La sortie l'annonce. `--scope depot` rend la recherche complete
   (tous les dossiers, une seule passe) : c'est la forme lente mesuree
   (#34824 : 15 min sans sortie sur une branche de six README).
   La lecture des README est **groupee par revision** (`git cat-file
   --batch`) : sur ce siege, chaque processus git coute 5 a 10 s (magasin
   d'objets lent), et c'etait le cout dominant. Mesure du 26/12 sur la
   branche temoin de six README : 153,3 s pour la forme d'origine
   (recherche non bornee, un `git show` par README), 41,9 s une fois la
   recherche bornee et les lectures groupees, 50,6 s en perimetre complet.
   La recherche est stricte par classe : un titre doit reapparaitre sous forme
   de titre de texte equivalent ; un lien, sous forme de cible normalisee
   equivalente ; un carnet, au token exact (frontiere de mot : le nom long
   `SemanticKernel-04-Filters-Observability-Python.ipynb` ne couvre pas le
   nom nu `04-Filters-Observability.ipynb`) ; un bloc de code, par sa
   premiere ligne significative ; une ligne de tableau, par son debut ;
   un nombre, par apparition textuelle.
5. Exit 1 si au moins un `PERDU` de classe bloquante (titre d'exercice, bloc
   de code, lien ou carnet) ; exit 0 sinon (un `PERDU` de titre simple, de
   ligne de tableau ou de nombre est rapporte mais ne bloque pas) ; exit 2
   sur erreur d'entree (ref introuvable, arguments manquants, fetch impossible).

Limite assumee : la detection d'un bloc de code deplace repose sur sa
premiere ligne significative ; une premiere ligne generique (`print(...)`)
peut produire un `DEPLACE` trop indulgent. L'organe mesure, le relecteur
decide (hors perimetre #33379 : juger la prose, reecrire un README).

Usage
-----
    python readme_content_delta.py --commit 32b5559e3
    python readme_content_delta.py --pr 33336
    python readme_content_delta.py --base f4e622da30 --head 32b5559e3 --json
    python readme_content_delta.py --pr 33336 --scope depot

Sortie texte (par README) puis verdicts ; `--json` pour la sortie machine.

Voir aussi
----------
- detect_md_content_loss.py (#8655) -- perte de contenu dans les notebooks
- Issue #33379 -- cahier des charges + 3 commits temoins
- Issue #25670 -- remontee ascendante des reecritures de README
"""
from __future__ import annotations

import argparse
import hashlib
import json
import posixpath
import re
import subprocess
import sys
import tempfile
import unicodedata
from dataclasses import dataclass, field
from pathlib import Path
from typing import Iterable

# Classes bloquantes : un PERDU de ces classes fait sortir en 1.
BLOCKING_CLASSES = frozenset({"titre_exercice", "bloc_code", "lien", "carnet"})

_HEADING_RE = re.compile(r"^(#{1,6})\s+(.+?)(?:\s+#+)?\s*$")
_FENCE_RE = re.compile(r"^\s*(```+|~~~+)(.*)$")
_LINK_RE = re.compile(r"\[[^\]]*\]\(\s*(<[^>]+>|[^\s)]+)(?:\s+\"[^\"]*\")?\s*\)")
_NOTEBOOK_RE = re.compile(
    r"(?<![\w\-.])((?:\.\.?/)*[\w\-]+(?:/[\w\-]+)*\.ipynb)(?!\w)")
_TABLE_SEP_RE = re.compile(r"^\s*\|?[\s:|-]+\|?\s*$")
_NUMBER_RE = re.compile(r"\b\d+(?:[.,]\d+)?\s*%|\b\d[\d\s]*\d\b")
_EXERCISE_PATTERNS = (
    r"exercices?", r"checklists?", r"prerequis", r"demarr\w*",
)
_EXERCISE_RES = tuple(re.compile(rf"\b{p}\b") for p in _EXERCISE_PATTERNS)
_JSON_STRING_RE = re.compile(r'"(?:[^"\\]|\\.)*"')
_README_BASENAME_RE = re.compile(r"^README.*\.md$", re.IGNORECASE)


def _norm_ws(text: str) -> str:
    """Espaces repliables, casse pliée : la cle de comparaison des titres."""
    return " ".join(text.split()).casefold()


def _strip_accents(text: str) -> str:
    return "".join(
        c for c in unicodedata.normalize("NFKD", text) if not unicodedata.combining(c)
    )


def _is_exercise_heading(normalized: str) -> bool:
    """Titre d'exercice : mot cle present dans le texte normalise (sans accents)."""
    flat = _strip_accents(normalized)
    return any(rx.search(flat) for rx in _EXERCISE_RES)


def _norm_link_target(raw: str, source_path: str = "") -> str | None:
    """Cible canonique d'un lien, ou None si la cible n'est pas inventoriable.

    Ancre retiree, forme `<...>` depliee. Une cible relative est resolue
    depuis le dossier du fichier qui porte le lien (`source_path`), puis
    normalisee : deux fichiers a des profondeurs differentes qui visent le
    meme fichier rendent le meme chemin depuis la racine du depot.
    Les ancres pures (`#section`) et `mailto:` ne portent pas de contenu
    externe a conserver : elles sont exclues de l'inventaire.
    """
    target = raw.strip()
    if target.startswith("<") and target.endswith(">"):
        target = target[1:-1].strip()
    if not target or target.startswith("#") or target.startswith("mailto:"):
        return None
    path = target.split("#", 1)[0].strip()
    if not path:
        return None
    if "://" in path:
        return path
    base = posixpath.dirname(source_path)
    if base:
        path = posixpath.join(base, path)
    return posixpath.normpath(path)


def _link_search_needle(raw: str) -> str:
    """Aiguille `git grep` d'un lien : son dernier segment (ou l'URL entiere).

    La cible d'un lien deplace change de prefixe relatif (`Guide.md` devient
    `../Guide.md`) : seule la fin du chemin est commune a toutes ses formes.
    """
    target = raw.strip()
    if target.startswith("<") and target.endswith(">"):
        target = target[1:-1].strip()
    path = target.split("#", 1)[0].strip()
    if "://" in path:
        return path
    base = posixpath.basename(path)
    if base and base not in (".", ".."):
        return base
    return path or raw


def _split_fenced(text: str) -> tuple[list[str], list[list[str]]]:
    """Decouper en lignes hors blocs fenced et liste des blocs fenced bruts."""
    lines: list[str] = []
    blocks: list[list[str]] = []
    in_fence = False
    marker = ""
    current: list[str] = []
    for line in text.splitlines():
        m = _FENCE_RE.match(line)
        if m and (not in_fence or m.group(1)[0] == marker[0]):
            if in_fence:
                blocks.append(current)
                current = []
                in_fence = False
            else:
                in_fence = True
                marker = m.group(1)
            continue
        if in_fence:
            current.append(line)
        else:
            lines.append(line)
    if current:
        blocks.append(current)
    return lines, blocks


def _code_fingerprint(block: list[str]) -> str:
    """Empreinte d'un bloc de code : lignes strip, blancs marginaux retires."""
    body = [ln.strip() for ln in block]
    while body and not body[0].strip():
        body.pop(0)
    while body and not body[-1].strip():
        body.pop()
    return hashlib.sha256("\n".join(body).encode("utf-8")).hexdigest()


def _first_significant_line(block: list[str]) -> str:
    for ln in block:
        if ln.strip():
            return ln.strip()
    return ""


@dataclass(frozen=True)
class Item:
    """Un element inventorie d'un README, avec sa cle et son aiguille de recherche."""

    cls: str
    value: str  # forme lisible, telle qu'imprimee
    key: str  # cle de comparaison base/head
    needle: str  # aiguille de recherche dans l'arbre de tete


@dataclass
class Inventory:
    items: list[Item] = field(default_factory=list)

    def by_class(self, cls: str) -> list[Item]:
        return [i for i in self.items if i.cls == cls]


def inventory(text: str, source_path: str = "") -> Inventory:
    """Inventorier les elements conservables d'un README.

    `source_path` (chemin du README dans le depot) sert a resoudre les cibles
    de liens relatives depuis son dossier.
    """
    prose_lines, blocks = _split_fenced(text)
    inv = Inventory()
    for line in prose_lines:
        m = _HEADING_RE.match(line)
        if m:
            level, raw = len(m.group(1)), m.group(2).strip()
            norm = _norm_ws(raw)
            if _is_exercise_heading(norm):
                inv.items.append(Item("titre_exercice", raw, f"{level}:{norm}", norm))
            else:
                inv.items.append(Item("titre", raw, f"{level}:{norm}", norm))
        stripped = line.strip()
        if stripped.startswith("|") and not _TABLE_SEP_RE.match(line):
            norm = _norm_ws(stripped)
            inv.items.append(Item("ligne_tableau", stripped, norm, norm[:40]))
    for line in prose_lines:
        for m in _LINK_RE.finditer(line):
            target = _norm_link_target(m.group(1), source_path)
            if target is not None:
                inv.items.append(Item("lien", m.group(1), target,
                                      _link_search_needle(m.group(1))))
        for m in _NOTEBOOK_RE.finditer(line):
            name = posixpath.basename(m.group(1))
            inv.items.append(Item("carnet", m.group(1), name, name))
        for m in _NUMBER_RE.finditer(line):
            token = m.group(0).strip()
            digits = re.sub(r"\D", "", token)
            if len(digits) >= 3 or "%" in token:
                inv.items.append(Item("nombre", token, token, token))
    for block in blocks:
        first = _first_significant_line(block)
        if not first:
            continue
        inv.items.append(Item("bloc_code", first,
                              _code_fingerprint(block), first))
    return inv


def removed_items(base: Inventory, head: Inventory) -> list[Item]:
    """Elements presents en base, absents en tete (par classe puis par cle)."""
    head_keys = {(i.cls, i.key) for i in head.items}
    seen: set[tuple[str, str]] = set()
    out: list[Item] = []
    for item in base.items:
        sig = (item.cls, item.key)
        if sig not in head_keys and sig not in seen:
            seen.add(sig)
            out.append(item)
    return out


# ---------------------------------------------------------------------------
# Recherche dans l'arbre de tete
# ---------------------------------------------------------------------------

SCOPES = ("dossier", "depot")


def _scope_dir(source_path: str) -> str:
    """Dossier de recherche d'un README : son propre dossier (recursif)."""
    return posixpath.dirname(source_path) or "."


def _expand_patterns(needles: list[str]) -> list[str]:
    """Formes cherchees pour chaque aiguille (elle-meme, et ses deux echappements JSON)."""
    patterns: list[str] = []
    for needle in needles:
        for form in (needle,
                     json.dumps(needle, ensure_ascii=False)[1:-1],
                     json.dumps(needle, ensure_ascii=True)[1:-1]):
            if form and form not in patterns:
                patterns.append(form)
    return patterns


def _grep(repo: Path, head_ref: str, patterns: list[str],
          pathspec: str) -> list[tuple[str, str]]:
    """(chemin, texte) de chaque ligne de la tete qui porte une des aiguilles.

    Un seul `git grep -F -i` pour toutes les aiguilles, borne au `pathspec` :
    sur un depot en clone partiel, un grep par element retelechargeait
    l'arbre a chaque appel (mesure 21/12 : le temoin 32b5559e3 n'avait pas
    termine apres 120 s) ; la recherche non bornee sur l'arbre entier a
    depasse 15 min sur une branche de six README (#34824).
    La prefiltre est insensible a la casse (les aiguilles de titres sont
    casefold) ; chaque aiguille est aussi cherchee sous sa forme echappee
    JSON (guillemets, accents `\\uXXXX`) pour atteindre les `.ipynb`.
    """
    pattern_file: Path | None = None
    try:
        with tempfile.NamedTemporaryFile(
                "w", encoding="utf-8", suffix=".txt", delete=False,
                newline="\n") as handle:
            pattern_file = Path(handle.name)
            handle.write("\n".join(patterns) + "\n")
        args = ["git", "-c", "core.quotePath=false", "-C", str(repo), "grep",
                "-n", "-F", "-i",
                "-f", str(pattern_file), head_ref, "--", pathspec]
        try:
            out = subprocess.run(args, capture_output=True, text=True,
                                 encoding="utf-8", errors="replace", check=False)
        except (FileNotFoundError, OSError) as exc:
            raise InputError(f"git grep indisponible : {exc}") from exc
    finally:
        if pattern_file is not None:
            try:
                pattern_file.unlink()
            except OSError:
                pass
    if out.returncode not in (0, 1):
        raise InputError(
            f"git grep en erreur (code {out.returncode}) : "
            f"{out.stderr.strip()[:200]}")
    lines: list[tuple[str, str]] = []
    for raw in out.stdout.splitlines():
        parts = raw.split(":", 3)
        if len(parts) == 4:
            _ref, path, _lineno, line = parts
        elif len(parts) == 3:
            path, _lineno, line = parts
        else:
            continue
        lines.append((path, line))
    return lines


def search_items_multi(repo: Path, head_ref: str,
                       entries: list[tuple[str, list[Item]]],
                       scope: str = "dossier") -> list[list[list[str]]]:
    """Chemins de tete contenant chaque element, par README (dossier, elements).

    `entries` est la liste des (chemin_du_README, elements_retires). Les
    README qui partagent un perimetre de recherche sont traites par **un
    seul** `git grep` : la recherche est groupee par dossier (mode
    `dossier`, le defaut) ou globale (mode `depot`).

    Le README source d'un element est toujours exclu de ses hits : un
    element retire ne doit pas se retrouver « deplace » dans le fichier
    dont il vient. Les autres README du meme dossier restent des cibles
    legitimes, comme dans la forme non bornee.

    Retourne une liste parallele a `entries` : pour chaque README, la liste
    des chemins (tries, uniques) de chaque element.
    """
    slots: list[tuple[int, int, str, Item]] = []
    for idx, (source_path, items) in enumerate(entries):
        for i, item in enumerate(items):
            slots.append((idx, i, source_path, item))
    slot_hits: list[list[str]] = [[] for _ in slots]
    groups: dict[str, list[int]] = {}
    for slot_idx, (idx, _i, source_path, _item) in enumerate(slots):
        key = "." if scope == "depot" else _scope_dir(source_path)
        groups.setdefault(key, []).append(slot_idx)
    for pathspec, group in groups.items():
        needles = [slots[s][3].needle for s in group if slots[s][3].needle]
        if not needles:
            continue
        lines = _grep(repo, head_ref, _expand_patterns(needles), pathspec)
        for path, line in lines:
            texts = _ipynb_texts(line) if path.endswith(".ipynb") else [line]
            for slot_idx in group:
                _idx, _i, source_path, item = slots[slot_idx]
                if not item.needle or path == source_path:
                    continue
                if path in slot_hits[slot_idx]:
                    continue
                if any(_accepts_text(item, text, path) for text in texts):
                    slot_hits[slot_idx].append(path)
    hits: list[list[list[str]]] = []
    cursor = 0
    for _source_path, items in entries:
        row = [sorted(slot_hits[cursor + i]) for i in range(len(items))]
        cursor += len(items)
        hits.append(row)
    return hits


def search_items(repo: Path, head_ref: str, items: list[Item],
                 source_path: str, scope: str = "dossier") -> list[list[str]]:
    """Chemins de tete (hors `source_path`) contenant chaque element, en lot.

    Enveloppe a un seul README de `search_items_multi`.
    """
    return search_items_multi(repo, head_ref, [(source_path, items)], scope)[0]


def _ipynb_texts(line: str) -> list[str]:
    """Textes candidats d'une ligne JSON de carnet : ses chaines JSON decodees.

    Dans un `.ipynb`, `git grep` rend une ligne JSON (`"## Exercice 1\\n",`) :
    le titre ou la ligne de code y est echappee. On decode chaque litteral de
    chaine avant l'acceptance, en repli sur la ligne brute.
    """
    out: list[str] = []
    for token in _JSON_STRING_RE.findall(line):
        try:
            value = json.loads(token)
        except ValueError:
            continue
        if isinstance(value, str):
            out.extend(value.splitlines() or [""])
    return out or [line]


def _accepts_text(item: Item, line: str, path: str) -> bool:
    """Un texte de ligne accepte-t-il cet element ? (stricte par classe)."""
    if item.cls in ("titre", "titre_exercice"):
        m = _HEADING_RE.match(line.strip())
        return bool(m) and _norm_ws(m.group(2)) == item.needle
    if item.cls == "lien":
        return any(_norm_link_target(m.group(1), path) == item.key
                   for m in _LINK_RE.finditer(line))
    if item.cls == "carnet":
        return bool(re.search(rf"(?<![\w\-.]){re.escape(item.needle)}(?!\w)",
                              line))
    if item.cls == "bloc_code":
        return line.strip() == item.needle
    if item.cls == "ligne_tableau":
        return item.needle in _norm_ws(line)
    if item.cls == "nombre":
        return item.needle in line
    return False


def _line_accepts(item: Item, line: str, path: str = "") -> bool:
    """Un hit de `git grep -F` est-il reellement cet element ? (stricte par classe)."""
    texts = _ipynb_texts(line) if path.endswith(".ipynb") else [line]
    return any(_accepts_text(item, text, path) for text in texts)


def classify_removed(items: Iterable[Item], hits_by_item: list[list[str]]) -> list[dict]:
    """Verdict DEPLACE/PERDU pour chaque element retire.

    `hits_by_item` est parallele a `items` (sortie de `search_items`) ; une
    liste vide signifie `PERDU`, sinon `DEPLACE` vers le premier chemin trie.
    """
    verdicts: list[dict] = []
    for item, hits in zip(items, hits_by_item):
        if hits:
            verdicts.append({"classe": item.cls, "valeur": item.value,
                             "verdict": "DEPLACE", "deplace_vers": hits[0],
                             "autres_occurrences": hits[1:]})
        else:
            verdicts.append({"classe": item.cls, "valeur": item.value,
                             "verdict": "PERDU"})
    return verdicts


# ---------------------------------------------------------------------------
# Couche git : revisions et contenus
# ---------------------------------------------------------------------------

class InputError(Exception):
    """Entree invalide : ref introuvable, fetch impossible, arguments manquants."""


def _git(repo: Path, *args: str) -> subprocess.CompletedProcess[str]:
    try:
        return subprocess.run(["git", "-c", "core.quotePath=false", "-C", str(repo), *args],
                              capture_output=True,
                              text=True, encoding="utf-8", errors="replace",
                              check=False)
    except (FileNotFoundError, OSError) as exc:
        raise InputError(f"git indisponible : {exc}") from exc


def _ref_resolves(repo: Path, ref: str) -> bool:
    """La ref existe-t-elle ? `rev-parse` suffit et ne touche pas aux objets.

    `cat-file -e` lit l'objet : sur ce siege, la lecture du magasin d'objets
    coutait 5 a 10 s par appel (mesure 26/12), alors que `rev-parse` rend sa
    reponse en 0,1 s. La verification d'existence n'a besoin que du nom.
    """
    return _git(repo, "rev-parse", "--verify", "--quiet", ref).returncode == 0


def _first_parent(repo: Path, ref: str) -> str:
    out = _git(repo, "rev-list", "--parents", "-n", "1", ref)
    if out.returncode != 0:
        raise InputError(f"premier parent de {ref} illisible")
    parts = out.stdout.split()
    if len(parts) < 2:
        raise InputError(f"{ref} n'a pas de parent (racine d'historique)")
    return parts[1]


def _sha_of(repo: Path, ref: str) -> str:
    """SHA mesure de `ref` (revision de commit), ou InputError."""
    out = _git(repo, "rev-parse", "--verify", "--quiet", f"{ref}^{{commit}}")
    sha = out.stdout.strip()
    if out.returncode != 0 or not sha:
        raise InputError(f"revision de {ref} illisible")
    return sha


def resolve_revisions(repo: Path, *, pr: int | None, commit: str | None,
                      base: str | None, head: str | None) -> tuple[str, str]:
    """(base, head) a comparer, ou InputError."""
    if pr is not None:
        head_ref = f"refs/pull/{pr}/head"
        # Le fetch est TOUJOURS refait : la ref locale peut dater du passage
        # precedent, et le push de l'auteur ne l'a pas mise a jour. On ne
        # rabat sur la ref locale qu'en cas d'echec du fetch, en le disant.
        fetched = _git(repo, "fetch", "--quiet", "origin",
                       f"+pull/{pr}/head:{head_ref}")
        if fetched.returncode != 0 or not _ref_resolves(repo, head_ref):
            if not _ref_resolves(repo, head_ref):
                raise InputError(f"tete de PR #{pr} introuvable (fetch echoue)")
            print(f"[AVERTISSEMENT] fetch de pull/{pr}/head en echec "
                  f"(code {fetched.returncode}) : mesure sur la ref locale "
                  f"{head_ref}, qui peut etre perimee", file=sys.stderr)
        if _ref_resolves(repo, "origin/main"):
            mb = _git(repo, "merge-base", head_ref, "origin/main")
            if mb.returncode == 0 and mb.stdout.strip():
                return mb.stdout.strip(), head_ref
        return _first_parent(repo, head_ref), head_ref
    if commit is not None:
        if not _ref_resolves(repo, commit):
            raise InputError(f"commit introuvable : {commit}")
        return _first_parent(repo, commit), commit
    if base and head:
        if not _ref_resolves(repo, base):
            raise InputError(f"base introuvable : {base}")
        if not _ref_resolves(repo, head):
            raise InputError(f"head introuvable : {head}")
        return base, head
    raise InputError("il faut --pr N, --commit SHA ou --base X --head Y")


def _read_at_ref(repo: Path, ref: str, path: str) -> str | None:
    out = _git(repo, "show", f"{ref}:{path}")
    if out.returncode != 0:
        return None
    return out.stdout


def _read_many_at_ref(repo: Path, ref: str,
                      paths: list[str]) -> dict[str, str | None]:
    """Lire plusieurs fichiers d'une revision en **un seul** processus git.

    `git show` par fichier coutait 5 a 10 s sur ce siege (mesure 26/12 : le
    magasin d'objets de `D:` est lent a ouvrir) : six README x deux revisions
    facturaient douze processus, soit la quasi-totalite du temps de calcul.
    `git cat-file --batch` charge le magasin une fois et sert tous les blobs :
    un processus pour toute la lecture (mesure 26/12 sur la branche temoin de
    six README : 165,8 s -> 47 s).

    Un chemin absent de la revision vaut None, comme le retour None de
    `git show` en echec.
    """
    if not paths:
        return {}
    requests = "\n".join(f"{ref}:{path}" for path in paths) + "\n"
    try:
        proc = subprocess.run(
            ["git", "-C", str(repo), "cat-file", "--batch"],
            input=requests.encode("utf-8"),
            capture_output=True, check=False)
    except (FileNotFoundError, OSError) as exc:
        raise InputError(f"git indisponible : {exc}") from exc
    if proc.returncode != 0:
        raise InputError(
            f"git cat-file --batch en erreur (code {proc.returncode}) : "
            f"{proc.stderr.decode('utf-8', 'replace').strip()[:200]}")
    data = proc.stdout
    out: dict[str, str | None] = {}
    pos = 0
    for path in paths:
        newline = data.find(b"\n", pos)
        if newline < 0:
            out[path] = None
            break
        header = data[pos:newline].decode("utf-8", "replace").split()
        pos = newline + 1
        # En-tete : "<sha> <type> <taille>" ; absent : "<nom> missing".
        if len(header) < 3 or header[-1] == "missing":
            out[path] = None
            continue
        size = int(header[-1])
        out[path] = data[pos:pos + size].decode("utf-8", "replace")
        pos += size + 1  # le contenu est suivi d'un saut de ligne
    return out


@dataclass
class ReadmeChange:
    """Un README modifie entre base et head (renommage : old_path -> new_path)."""

    old_path: str | None
    new_path: str | None


def changed_readmes(repo: Path, base: str, head: str) -> list[ReadmeChange]:
    out = _git(repo, "diff", "--name-status", "-M", base, head, "--")
    if out.returncode != 0:
        raise InputError(f"git diff {base}..{head} en erreur")
    changes: list[ReadmeChange] = []
    for line in out.stdout.splitlines():
        parts = line.split("\t")
        if len(parts) < 2:
            continue
        status = parts[0][0]
        if status == "R" and len(parts) >= 3:
            old, new = parts[1], parts[2]
            if _README_BASENAME_RE.match(Path(new).name):
                changes.append(ReadmeChange(old_path=old, new_path=new))
        elif len(parts) == 2 and _README_BASENAME_RE.match(Path(parts[1]).name):
            if status == "A":
                changes.append(ReadmeChange(old_path=None, new_path=parts[1]))
            elif status == "D":
                changes.append(ReadmeChange(old_path=parts[1], new_path=None))
            elif status == "M":
                changes.append(ReadmeChange(old_path=parts[1], new_path=parts[1]))
    return changes


def analyze(repo: Path, base: str, head: str, scope: str = "dossier") -> dict:
    """Analyse complete : verdicts par README, comptages, verdict global."""
    readmes: list[dict] = []
    blocking = 0
    changes = changed_readmes(repo, base, head)
    prepared: list[tuple[ReadmeChange, str, list[Item]]] = []
    # Une lecture par revision, en un seul processus : le nombre de processus
    # git est le cout dominant de l'organe (mesure 26/12).
    base_paths = sorted({c.old_path for c in changes if c.old_path})
    head_paths = sorted({c.new_path for c in changes if c.new_path})
    base_texts = _read_many_at_ref(repo, base, base_paths)
    head_texts = _read_many_at_ref(repo, head, head_paths)
    for change in changes:
        source_path = change.new_path or change.old_path or ""
        base_text = (base_texts.get(change.old_path)
                     if change.old_path else None)
        head_text = (head_texts.get(change.new_path)
                     if change.new_path else None)
        # Ajout : rien a perdre. Suppression : tout est retire.
        base_inv = (inventory(base_text, change.old_path or "")
                    if base_text is not None else Inventory())
        head_inv = (inventory(head_text, change.new_path or "")
                    if head_text is not None else Inventory())
        removed = removed_items(base_inv, head_inv)
        # Un titre conserve dans le meme README a un autre niveau n'est pas
        # perdu (la cle porte le niveau, la recherche externe exclut la source).
        head_headings = {i.needle for i in head_inv.items
                         if i.cls in ("titre", "titre_exercice")}
        removed = [i for i in removed
                   if not (i.cls in ("titre", "titre_exercice")
                           and i.needle in head_headings)]
        prepared.append((change, source_path, removed))
    # Une seule passe de recherche par perimetre partage (dossier ou depot).
    hits_per_readme = search_items_multi(
        repo, head, [(source_path, removed)
                     for _change, source_path, removed in prepared], scope)
    for (change, source_path, removed), hits in zip(prepared, hits_per_readme):
        verdicts = classify_removed(removed, hits)
        lost = [v for v in verdicts if v["verdict"] == "PERDU"]
        blocking += sum(1 for v in lost if v["classe"] in BLOCKING_CLASSES)
        readmes.append({
            "chemin": source_path,
            "chemin_avant": change.old_path,
            "chemin_apres": change.new_path,
            "elements_retires": verdicts,
            "perdus": len(lost),
            "perdus_bloquants": sum(1 for v in lost
                                    if v["classe"] in BLOCKING_CLASSES),
        })
    dossiers = sorted({_scope_dir(source_path)
                       for _change, source_path, _removed in prepared})
    return {"base": base, "head": head, "readmes": readmes,
            "perdus_bloquants": blocking,
            "perimetre": {"mode": scope, "dossiers": dossiers}}


def _discover_repo(explicit: str | None) -> Path:
    if explicit:
        return Path(explicit)
    out = subprocess.run(["git", "rev-parse", "--show-toplevel"],
                         capture_output=True, text=True, encoding="utf-8",
                         check=False)
    if out.returncode != 0 or not out.stdout.strip():
        raise InputError("racine git introuvable (lancez dans un depot, ou --repo)")
    return Path(out.stdout.strip())


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Ce qui sort d'un README reecrit : DEPLACE ou PERDU (#33379).")
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--pr", type=int, default=None, help="Numero de PR GitHub")
    source.add_argument("--commit", default=None, help="SHA du commit (base = premier parent)")
    parser.add_argument("--base", default=None, help="Ref de base (paire avec --head)")
    parser.add_argument("--head", default=None, help="Ref de tete (paire avec --base)")
    parser.add_argument("--json", action="store_true", help="Sortie JSON machine")
    parser.add_argument("--repo", default=None, help="Racine du depot (defaut : toplevel git)")
    parser.add_argument(
        "--scope", choices=SCOPES, default="dossier",
        help="Perimetre de recherche : 'dossier' (defaut, borne au dossier de "
             "chaque README, compte majorant) ou 'depot' (tous les dossiers, "
             "complet et lent)")
    args = parser.parse_args(argv)
    try:
        repo = _discover_repo(args.repo)
        base, head = resolve_revisions(
            repo, pr=args.pr, commit=args.commit, base=args.base, head=args.head)
        result = analyze(repo, base, head, scope=args.scope)
        # Le SHA mesure est affiche : la ref seule ne dit pas quel commit a
        # ete lu (la ref locale peut dater du passage precedent).
        result["base_sha"] = _sha_of(repo, base)
        result["head_sha"] = _sha_of(repo, head)
    except InputError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2
    if args.json:
        print(json.dumps(result, ensure_ascii=False, indent=2))
    else:
        print(f"[BASE] {result['base']} ({result['base_sha'][:12]})")
        print(f"[HEAD] {result['head']} ({result['head_sha'][:12]})")
        perimetre = result["perimetre"]
        if perimetre["mode"] == "depot":
            print("[PERIMETRE] tout le depot (recherche complete, forme lente)")
        else:
            dossiers = ", ".join(perimetre["dossiers"]) or "(racine)"
            print(f"[PERIMETRE] recherche bornee aux dossiers : {dossiers}")
            print("[PERIMETRE] compte majorant : un element deplace hors de "
                  "ces dossiers est compte perdu")
        for readme in result["readmes"]:
            print(f"\n[README] {readme['chemin']} "
                  f"(retires: {len(readme['elements_retires'])}, "
                  f"perdus: {readme['perdus']}, bloquants: {readme['perdus_bloquants']})")
            for v in readme["elements_retires"]:
                if v["verdict"] == "DEPLACE":
                    print(f"  DEPLACE [{v['classe']}] {v['valeur']} -> {v['deplace_vers']}")
                else:
                    marque = " (bloquant)" if v["classe"] in BLOCKING_CLASSES else ""
                    print(f"  PERDU [{v['classe']}] {v['valeur']}{marque}")
        print(f"\n[VERDICT] {result['perdus_bloquants']} PERDU bloquant(s)")
    return 1 if result["perdus_bloquants"] else 0


if __name__ == "__main__":
    sys.exit(main())
