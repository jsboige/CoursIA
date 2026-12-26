#!/usr/bin/env python3
"""La couche d'ANALYSE de la chaîne de navigation (#26364, T7).

`check_notebook_nav_chain.py` lit le dépôt -- les carnets, les README de
série --, construit le graphe de navigation et juge, série par série, ce
qu'il trouve. Ce module ne lit rien : il ne relit aucun carnet, n'ouvre
aucun README, ne frappe aucun disque, ne parle à personne et ne lit pas
l'heure. Il reçoit des DONNÉES DÉJÀ LUES et rend des structures.

Ce qui est décidé ici
---------------------
* la RECONNAISSANCE d'un lien de navigation, à ses trois portées (le lien,
  la ligne, la cellule) ;
* la DIRECTION d'un lien (@BT@@prev` / `next`), par le texte du lien et par le
  repli positionnel de la ligne ;
* les ARÊTES sortantes d'un carnet et ses liens de navigation CASSÉS ;
* les liens DIRECTIONNELS d'un carnet (la portée du mode « chaîne d'une
  série ») ;
* les TABLES d'un README et les MARCHES qu'elles déclarent ;
* le JUGEMENT de la direction d'une chaîne déclarée, et la SÉLECTION du
  tableau qui la déclare ;
* le JUGEMENT d'atteignable, série par série : les entrées, les départs de
  chaîne, les composants déconnectés, les carnets inatteignables, les ancres
  externes et le prédécesseur déclaré de l'entrée unique.

Ce qui reste dans l'organe
--------------------------
* la LECTURE : le carnet, le README de série, la découverte des carnets ;
* la MESURE : l'existence sur disque, la résolution d'une cible, le chemin
  repo-relatif ;
* le VOCABULAIRE des marqueurs -- il est POSÉ ici et REPRIS par l'organe,
  qui le réexporte sous ses noms historiques : une seule définition, jamais
  deux ;
* l'ASSEMBLAGE du rapport et les codes de sortie de la ligne de commande.

Un module pur ne lit rien : il DEMANDE les mesures qu'il lui faut et décide
sur ce qu'on lui rend. Les mesures lui sont injectées par l'organe, dans un
`Contexte` ; le module ne fait qu'en RENDRE la décision. C'est la
répartition « l'organe mesure, le module décide ».

Le contrat de l'organe est INCHANGÉ : mêmes arguments, mêmes résultats, mêmes
codes de sortie, sur les mêmes entrées.
"""
from __future__ import annotations

import re
from collections import deque
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable, Iterable, Mapping

__all__ = [
    "CHAIN_CELL_MARKERS",
    "CHAIN_NEXT_MARKS",
    "CHAIN_NEXT_PATTERN",
    "CHAIN_NEXT_WORDS",
    "CHAIN_PREV_MARKS",
    "CHAIN_PREV_PATTERN",
    "CHAIN_PREV_WORDS",
    "ENTRY_PREV_PATTERN",
    "NAV_KEYWORDS",
    "NAV_LINE_MARKERS",
    "Contexte",
    "analyse",
    "broken_nav_links",
    "chain_links",
    "check_series_chain",
    "explicit_direction",
    "line_direction",
    "looks_nav",
    "nav_edges",
    "readme_steps",
    "readme_tables",
    "reachable_from",
    "rel_safe",
    "run_series_chain",
]


# ---------------------------------------------------------------------------
# Le vocabulaire des marqueurs
# ---------------------------------------------------------------------------
# Vocabulaire de navigation. Base sur celui de check_notebook_navlinks.py (où il
# sert à CLASSER un lien cassé), **complété par mesure** : il sert ici à
# décider si un lien est une ARETE du graphe, et un mot manquant fabrique un
# faux orphelin. Mesure du 2026-09-21, sur un échantillon de 30 orphelins
# déclarés : 13 portaient une référence entrante, dont la rangée de nav
# canonique écrite avec des FLECHES plutôt que des chevrons --
#
#     [← MGS-7b LandscapeMultidim](MGS-07b-LandscapeMultidim-CSharp.ipynb) · [MGS-8 LandscapeExplorer →](MGS-08-LandscapeExplorer-CSharp.ipynb)
#
# ni « précédent »/« suivant » ni marqueur `Navigation` dans la cellule : la
# rangée était donc invisible au détecteur. Les flèches sont ajoutées ici.
# Les autres références de l'échantillon sont de la PROSE (un nom de fichier en
# `backticks`) ou des listes « voir aussi » titrées : elles ne sont pas des
# arêtes, et ne doivent pas le devenir -- c'est la chaîne de navigation qui est
# jugée, pas la simple mention.
NAV_KEYWORDS = (
    "precedent", "précédent", "prec", "préc",
    "suivant", "suivante", "next", "prev",
    "navigation", "index", ">>", "<<",
    "←", "→", "↑", "↓",  # ← → ↑ ↓
)

# Sous-ensemble employé pour scanner la LIGNE ENTIÈRE (et non le seul texte du
# lien). Mesure du 2026-09-21 : `MGS-10-CenterBias-CSharp` écrit sa rangée de nav
# ainsi
#
#     **Série MetaGeneticSharp** | Précédent : [MGS-9 - Relief Everest](MGS-09-EverestRelief-CSharp.ipynb) | [↑ Série MGS](README.md)
#
# -- le mot « Précédent » est sur la ligne, HORS du texte du lien, et le texte
# du lien est le titre du voisin. Scanner le seul `text+target` manquait
# l'arête. `index`/`prec`/`préc` sont EXCLUS de ce scan large : trop
# fréquents en prose (« l'index de la liste », « précisément ») pour y servir
# de marqueur.
NAV_LINE_MARKERS = (
    "precedent", "précédent", "suivant", "suivante", "next", "prev",
    "navigation", ">>", "<<",
    "←", "→", "↑", "↓",
)

# Un marqueur ALPHABÉTIQUE est un MOT, pas une sous-chaîne. Mesure du
# 2026-12-25, sur les 25 978 liens des 2 963 carnets du graphe : 7 n'étaient
# reconnus comme navigation que parce qu'un mot sans rapport CONTENAIT un
# marqueur -- « prevision » (6, une colonne de table) et « prevailing » (1)
# contiennent `prev`. Le cas fondateur est « inextensible », qui contient `next` : un
# carnet nommé `...-Bases-Produit-Inextensibles-...` devenait la cible d'une
# arête dès qu'on le liait, et une phrase « base produit inextensible » posée
# sur la ligne d'un lien fabriquait la première arête interne d'une série qui
# n'en avait aucune -- donc la faisait JUGER, avec six orphelins imputés à une
# PR qui ne touchait pas ces carnets (#34770).
#
# Les FLEXIONS d'un marqueur restent reconnues, et c'est voulu : « Carnets
# suivants : [A](...) », « La feuille précédente -- [B](...) », « the previous
# notebook: [C](...) » sont des renvois de parcours écrits à la main (72 liens
# à la même mesure). Les symboles, eux, n'ont pas de frontière de mot : ils
# restent reconnus par sous-chaîne.
_LETTRES = "a-zà-öø-ÿœæ"
_FLEXIONS = {
    "precedent": "precedente?s?",
    "précédent": "précédente?s?",
    "suivant": "suivante?s?",
    "suivante": "suivantes?",
    "prev": "prev(?:ious)?",
}


def _symboles(marqueurs: Iterable[str]) -> tuple:
    """Les marqueurs non alphabétiques (chevrons, flèches)."""
    return tuple(m for m in marqueurs if not m[:1].isalpha())


def _motif_mots(marqueurs: Iterable[str]) -> re.Pattern:
    """Motif qui reconnaît les marqueurs alphabétiques comme MOTS ENTIERS.

    La frontière est une lettre (accentuée ou non) : un chiffre, un tiret ou
    un souligné n'en est pas une, si bien que `13-Suivant.ipynb` et
    `prev_notebook` restent reconnus. Un marqueur qui se termine déjà par sa
    propre frontière (« préc. », « prec  ») n'en reçoit pas une seconde à
    droite : « Préc. Carnet 3 » doit rester reconnu.
    """
    alternatives = []
    for m in marqueurs:
        if not m[:1].isalpha():
            continue
        fin = f"(?![{_LETTRES}])" if m[-1:].isalpha() else ""
        alternatives.append(_FLEXIONS.get(m, re.escape(m)) + fin)
    return re.compile(f"(?<![{_LETTRES}])(?:{'|'.join(alternatives)})")


_NAV_KEYWORD_SYMBOLS = _symboles(NAV_KEYWORDS)
_NAV_KEYWORD_WORDS = _motif_mots(NAV_KEYWORDS)
_NAV_LINE_SYMBOLS = _symboles(NAV_LINE_MARKERS)
_NAV_LINE_WORDS = _motif_mots(NAV_LINE_MARKERS)

# Marqueurs de direction portés par le TEXTE d'un lien. Les chevrons sont la
# convention de la série GameTheory (`<< X | Index | Y >>`), les flèches celle
# de MetaGeneticSharp (`[← MGS-7b ...](...)`).
CHAIN_PREV_MARKS = ("<<", "←", "‹")
CHAIN_NEXT_MARKS = (">>", "→", "›")
# Mots de direction. `prec`/`préc` sont écrits avec leur séparateur (`préc `,
# `prec.`) : sans lui, « précisément » serait lu comme un « précédent ».
CHAIN_PREV_WORDS = ("précédent", "precedent", "préc.", "préc ", "prec.", "prec ", "prev")
# Mots entiers, flexions comprises : « prevision » ne porte pas `prev`.
CHAIN_PREV_PATTERN = _motif_mots(CHAIN_PREV_WORDS)
# Le diagnostic d’entrée unique exige un mot de direction : « preview » et
# « previously » annoncent souvent une illustration ou un rappel de lecture.
ENTRY_PREV_PATTERN = re.compile(r"\b(?:pr[ée]c(?:[ée]dente?s?)?|prev(?:ious)?)\b")
CHAIN_NEXT_WORDS = ("suivant", "suivante", "next")
# Mots entiers, flexions comprises : un lien dont le texte dit « bases produit
# inextensibles » ne porte pas de direction `next`.
CHAIN_NEXT_PATTERN = _motif_mots(CHAIN_NEXT_WORDS)
# Marqueurs de navigation au niveau de la CELLULE : une cellule qui porte l'un
# d'eux est une cellule de navigation, et c'est dans ces cellules que le
# repli positionnel (le mot de direction est sur la ligne, hors du lien) a le
# droit de s'appliquer.
CHAIN_CELL_MARKERS = ("navigation", "nav ", "précédent", "precedent",
                       "suivant", "suivante", "prev", "next")


# ---------------------------------------------------------------------------
# Les mesures que l'organe injecte
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Contexte:
    """Les MESURES de l'organe, dont le module fait sa matière.

    Un module pur ne lit rien : il demande les mesures qu'il lui faut et
    décide sur ce qu'on lui rend. Aucun champ n'est un effet de bord du
    module -- ce sont des fonctions ou des valeurs que l'organe fournit.

    * `link_pattern` : le motif des liens -- SOURCE UNIQUE
      (`check_notebook_navlinks.LINK_PATTERN`), jamais recopié ;
    * `resolve` : la résolution d'une cible relative au carnet -- SOURCE
      UNIQUE (`check_notebook_navlinks._resolve_target`) ;
    * `rel` : le chemin repo-relatif POSIX d'un chemin ;
    * `is_file` : l'existence d'un FICHIER (un dossier ne compte pas) ;
    * `repo_root` : la racine du dépôt ;
    * `tables_of` : les tables d'un README (la lecture est faite par
      l'organe) ;
    * `chain_links_of` : les liens directionnels d'un carnet (la lecture est
      faite par l'organe).
    """

    link_pattern: Any
    resolve: Callable[[Path, str], Path]
    rel: Callable[[Path], str]
    is_file: Callable[[Path], bool]
    repo_root: Path
    tables_of: Callable[[Path], list]
    chain_links_of: Callable[..., list]


def rel_safe(ctx: Contexte, path: Path) -> str:
    """Chemin repo-relatif quand c'est possible, sinon le chemin absolu.

    Même contrat que l'aide d'origine : un chemin hors du dépôt n'est pas une
    erreur, c'est un chemin absolu. L'ancrage au dépôt est celui de la mesure
    `rel` : c'est elle qui en décide.
    """
    try:
        return ctx.rel(path)
    except ValueError:
        return path.as_posix()


# ---------------------------------------------------------------------------
# Les primitives de reconnaissance
# ---------------------------------------------------------------------------


def looks_nav(text: str, target: str, line: str, cell_is_nav: bool) -> bool:
    """True si le lien est une arete de navigation.

    Trois portees, parce que les trois conventions coexistent dans le depot et
    qu'une portee trop etroite fabrique un faux orphelin (mesures du 2026-09-21) :

      1. **le lien** — `[Suivant >>](13-foo.ipynb)` : le mot est dans le texte du
         lien ou dans la cible.
      2. **la ligne** — `**Série MGS** | Précédent : [MGS-9 ...](MGS-09-....ipynb)` :
         le mot est sur la ligne, HORS du lien, et le texte du lien est le titre
         du voisin. Scan restreint a `NAV_LINE_MARKERS`.
      3. **la cellule** — le bloc canonique est une TABLE sous un titre, donc le
         marqueur et les liens sont sur deux lignes differentes :

             ## Navigation
             | [Sudoku-05-PSO](Sudoku-05-PSO-CSharp.ipynb) | | [Sudoku-07-...](...) |

    Ce qui n'est **pas** une arete, volontairement : une mention en prose (nom
    de fichier entre `backticks`), une liste « voir aussi » titree, un lien
    de parite de jumeaux (`| ↔ Python | [Search-03c — LDS (Python)](...)`). Ce sont
    des references, pas la chaine de navigation — c'est la chaine qui est jugee.

    Un marqueur alphabetique est reconnu comme MOT ENTIER, flexions comprises
    (« suivants », « précédente », « previous ») : « inextensible » ne porte
    pas `next`, « prevision » ne porte pas `prev`. Un symbole (chevron, fleche)
    reste reconnu par sous-chaine.
    """
    low = f"{text} {target}".lower()
    if any(k in low for k in _NAV_KEYWORD_SYMBOLS) or _NAV_KEYWORD_WORDS.search(low):
        return True
    low_line = line.lower()
    if any(k in low_line for k in _NAV_LINE_SYMBOLS) or _NAV_LINE_WORDS.search(low_line):
        return True
    return cell_is_nav


def explicit_direction(text: str, prev_pattern: re.Pattern = CHAIN_PREV_PATTERN):
    """Direction portee par le texte d'un lien : 'prev', 'next' ou None.

    Un lien sans marqueur de direction n'est PAS une arete de parcours : c'est
    une reference (index, jumeau C#/Python, « voir aussi »). C'est ce qui
    permet de lire un carnet reel sans transformer chaque mention en prose en
    arete.
    """
    low = text.lower()
    for mark in CHAIN_PREV_MARKS:
        if mark in low:
            return "prev"
    for mark in CHAIN_NEXT_MARKS:
        if mark in low:
            return "next"
    if prev_pattern.search(low):
        return "prev"
    if CHAIN_NEXT_PATTERN.search(low):
        return "next"
    return None


def line_direction(line: str, pos: int, prev_pattern: re.Pattern = CHAIN_PREV_PATTERN):
    """Direction portee par la LIGNE, quand elle ne porte qu'un seul lien.

    Repli positionnel : le mot de direction est avant le lien (« Precedent :
    [X](...) ») ou apres (« [X](...) — Suivant »). Volontairement limite au
    cas a un seul lien : une barre multi-liens (`<< A | Index | B >>`) porte
    ses directions DANS les liens, et un repli positionnel y attribuerait une
    direction arbitraire aux liens sans marqueur (l'index deviendrait un
    « precedent »).
    """
    before, after = line[:pos].lower(), line[pos:].lower()
    if prev_pattern.search(before) or any(m in before for m in CHAIN_PREV_MARKS):
        return "prev"
    if CHAIN_NEXT_PATTERN.search(after) or any(m in after for m in CHAIN_NEXT_MARKS):
        return "next"
    return None


# ---------------------------------------------------------------------------
# L'extraction des liens -- le carnet est DEJA LU
# ---------------------------------------------------------------------------


def _cell_texts(notebook: Mapping) -> list:
    """Textes des cellules markdown d'un carnet déjà lu.

    La source d'une cellule est une liste de chaînes ou une chaîne : dans les
    deux cas c'est le texte de la cellule qui fait foi. Un carnet illisible
    (`None`) n'a aucune cellule : la réponse est alors vide.
    """
    if notebook is None:
        return []
    out = []
    for cell in notebook.get("cells", []):
        if cell.get("cell_type") != "markdown":
            continue
        src = cell.get("source", [])
        out.append(src if isinstance(src, str) else "".join(src))
    return out


def nav_edges(nb_path: Path, notebook: Mapping, ctx: Contexte) -> list:
    """Aretes sortantes de `nb_path` : les .ipynb cibles de ses liens de nav.

    Retourne une liste de chemins resolus (absolus, dedupliques). Un lien dont
    la cible n'existe pas est **ignore** : c'est un 404, deja le metier de
    check_notebook_navlinks.py, et il ne peut pas etre un noeud du graphe.
    """
    out = []
    for text_lines in _cell_texts(notebook):
        cell_is_nav = "navigation" in text_lines.lower()
        for line in text_lines.splitlines():
            for m in ctx.link_pattern.finditer(line):
                text, target = m.group(1), m.group(2)
                if not looks_nav(text, target, line, cell_is_nav):
                    continue
                resolved = ctx.resolve(nb_path, target)
                if resolved.suffix.lower() != ".ipynb":
                    continue
                if not ctx.is_file(resolved):
                    continue
                out.append(resolved)
    # dedup en preservant l'ordre (determinisme du parcours)
    seen, uniq = set(), []
    for r in out:
        if r not in seen:
            seen.add(r)
            uniq.append(r)
    return uniq


def broken_nav_links(nb_path: Path, notebook: Mapping, ctx: Contexte) -> list:
    """Liens de nav d'un notebook dont la cible .ipynb est ABSENTE (404).

    Meme portee trois-niveaux que `looks_nav` : on ne retourne que les liens
    RECONNUS comme navigation (mot-cle dans le texte, sur la ligne, ou cellule
    `## Navigation`), sinon on confondrait un 404 de prose et un 404 de nav.
    Un lien de prose est deja le metier de check_notebook_navlinks.py.

    Retourne une liste de dicts {text, target} -- un par lien casse.
    """
    out = []
    for text_lines in _cell_texts(notebook):
        cell_is_nav = "navigation" in text_lines.lower()
        for line in text_lines.splitlines():
            for m in ctx.link_pattern.finditer(line):
                text, target = m.group(1), m.group(2)
                if not looks_nav(text, target, line, cell_is_nav):
                    continue
                resolved = ctx.resolve(nb_path, target)
                if resolved.suffix.lower() != ".ipynb":
                    continue
                if ctx.is_file(resolved):
                    continue
                out.append({"text": text, "target": target})
    return out


def chain_links(nb_path: Path, notebook: Mapping, ctx: Contexte,
                prev_pattern: re.Pattern = CHAIN_PREV_PATTERN) -> list:
    """Liens de navigation **directionnels** d'un carnet.

    Portee volontairement plus stricte que `nav_edges` : un lien n'entre dans
    le mode chaine que s'il porte une direction explicite dans son texte
    (`<<`, `>>`, `←`, `→`, « précédent », « suivant »), ou qu'il est pose dans
    une cellule de navigation dont la ligne ne porte qu'un seul lien (repli
    positionnel). Une mention en prose — un lien dont le texte ne porte pas
    de direction — n'est donc jamais lue comme une arete de parcours.

    Retourne une liste de dicts {direction, target, text} ; `target` est le
    chemin resolu (absolu).
    """
    out = []
    for text_lines in _cell_texts(notebook):
        low = text_lines.lower()
        cell_is_nav = any(m in low for m in CHAIN_CELL_MARKERS)
        for line in text_lines.splitlines():
            matches = list(ctx.link_pattern.finditer(line))
            for m in matches:
                text, target = m.group(1), m.group(2)
                direction = explicit_direction(text, prev_pattern)
                if direction is None and cell_is_nav and len(matches) == 1:
                    direction = line_direction(line, m.start(), prev_pattern)
                if direction is None:
                    continue
                resolved = ctx.resolve(nb_path, target)
                if resolved.suffix.lower() != ".ipynb":
                    continue
                out.append({"direction": direction, "target": resolved, "text": text})
    return out


# ---------------------------------------------------------------------------
# La lecture des README de serie -- le texte est DEJA LU
# ---------------------------------------------------------------------------


def readme_tables(text: str) -> list:
    """Tables markdown d'un README : [{caption, header, rows}].

    `caption` = le dernier titre de niveau precede la table (le titre de la
    section qui la porte) ; `header` = sa ligne d'en-tete ; `rows` = ses
    lignes de donnees (la ligne de separation `|---|` est sautee).
    """
    tables, cur, caption = [], None, ""
    for raw in text.splitlines():
        line = raw.strip()
        if line.startswith("|"):
            if cur is None:
                cur = {"caption": caption, "header": line, "rows": []}
                continue
            if set(line.replace("|", "").replace(" ", "")) <= set("-:"):
                continue
            cur["rows"].append(line)
            continue
        if cur is not None:
            tables.append(cur)
            cur = None
        if line.startswith("#"):
            caption = line.lstrip("#").strip()
    if cur is not None:
        tables.append(cur)
    return tables


def readme_steps(readme_path: Path, table: Mapping, ctx: Contexte) -> list:
    """Marches declarees par une table de README, dans l'ordre du document.

    Regle : la PREMIERE cible `.ipynb` de la ligne est la marche ; les
    suivantes sont des **jumeaux** (le C# d'une marche Python, la version Lean
    d'une marche Python) et ne comptent pas comme marches — convention ecrite
    dans les README de serie (« Les jumeaux ne comptent pas comme marches »).
    Une marche dont le carnet n'existe pas est quand meme listee : l'absence
    est un finding, pas une raison de reordonner la chaine.
    """
    steps = []
    for row in table["rows"]:
        targets = [m.group(2) for m in ctx.link_pattern.finditer(row)
                   if m.group(2).lower().endswith(".ipynb")]
        if not targets:
            continue
        steps.append({
            "notebook": ctx.resolve(readme_path, targets[0]),
            "twins": [ctx.resolve(readme_path, target) for target in targets[1:]],
        })
    return steps


# ---------------------------------------------------------------------------
# Le jugement de la direction d'une chaine declaree
# ---------------------------------------------------------------------------


def check_series_chain(readme_path: Path, table: Mapping, ctx: Contexte) -> list:
    """Verifie la DIRECTION de la chaine declaree par une table de README.

    Pour chaque paire de marches consecutives (A, B) de l'ordre declare :
      - A doit porter un lien de direction `next` vers B ;
      - B doit porter un lien de direction `prev` vers A.

    Les liens vers l'exterieur de la serie (porte d'entree, capstone, index,
    jumeaux) sont hors perimetre : seule l'adjacence **declaree** est jugee.

    Retourne une liste de findings {kind, notebook, series, expected, found}.
    """
    steps = readme_steps(readme_path, table, ctx)
    series = rel_safe(ctx, readme_path.parent)
    findings = []

    def add(kind, nb, expected, found):
        findings.append({
            "kind": kind,
            "notebook": rel_safe(ctx, nb),
            "series": series,
            "expected": rel_safe(ctx, expected) if expected else "",
            "found": [rel_safe(ctx, f) for f in found],
        })

    for i, step in enumerate(steps):
        nb = step["notebook"]
        if not ctx.is_file(nb):
            add("chain_step_missing", nb, nb, [])
            continue
        links = ctx.chain_links_of(nb)
        prevs = [l["target"] for l in links if l["direction"] == "prev"]
        nexts = [l["target"] for l in links if l["direction"] == "next"]
        if i > 0:
            expected = steps[i - 1]["notebook"]
            if not prevs:
                add("chain_no_prev", nb, expected, [])
            elif expected not in prevs:
                add("chain_prev_wrong", nb, expected, prevs)
        if i < len(steps) - 1:
            expected = steps[i + 1]["notebook"]
            if not nexts:
                add("chain_no_next", nb, expected, [])
            elif expected not in nexts:
                add("chain_next_wrong", nb, expected, nexts)
    return findings


def run_series_chain(readme_args: Iterable, table_selector=None,
                     ctx: Contexte = None) -> tuple:
    """Mode chaine : verifie une ou plusieurs chaines declarees.

    Retourne (report, rc, errors) :
      - rc=0 : toutes les chaines lues sont conformes ;
      - rc=1 : au moins un finding ;
      - rc=2 : erreur d'usage (README introuvable, aucun tableau de carnets,
        tableau absent ou ambigu). Le tableau est **ambigu** quand le README
        expose plusieurs tableaux de carnets et qu'aucun selecteur n'est
        donne : on ne devine pas la table qui declare l'ordre — la table
        « Catalogue » d'un README n'est pas l'ordre de lecture.
    """
    chains, findings, errors = [], [], []
    for raw in readme_args:
        readme = Path(raw)
        if not readme.is_absolute():
            readme = ctx.repo_root / raw
        if not ctx.is_file(readme):
            errors.append(f"README introuvable: {raw}")
            continue
        candidates = []
        for tb in ctx.tables_of(readme):
            steps = readme_steps(readme, tb, ctx)
            if len(steps) >= 2:
                candidates.append((tb, steps))
        if not candidates:
            errors.append(f"{rel_safe(ctx, readme)} : aucun tableau de carnets (>= 2 marches)")
            continue
        if table_selector:
            sel = table_selector.lower()
            matches = [(tb, st) for tb, st in candidates
                       if sel in tb["caption"].lower() or sel in tb["header"].lower()]
            if not matches:
                listed = ", ".join(f"{tb['caption'][:40]!r} ({len(st)} marches)"
                                   for tb, st in candidates)
                errors.append(f"{rel_safe(ctx, readme)} : aucun tableau ne correspond a "
                              f"{table_selector!r} ; candidats : {listed}")
                continue
            if len(matches) > 1:
                errors.append(f"{rel_safe(ctx, readme)} : {table_selector!r} selectionne "
                              f"{len(matches)} tableaux ; le selecteur doit etre plus precis")
                continue
            chosen = matches[0]
        elif len(candidates) == 1:
            chosen = candidates[0]
        else:
            listed = ", ".join(f"{tb['caption'][:40]!r} ({len(st)} marches)"
                               for tb, st in candidates)
            errors.append(f"{rel_safe(ctx, readme)} : {len(candidates)} tableaux de carnets ; "
                          f"--chain-table est obligatoire (candidats : {listed})")
            continue
        tb, steps = chosen
        found = check_series_chain(readme, tb, ctx)
        chains.append({"readme": rel_safe(ctx, readme), "table": tb["caption"],
                       "header": tb["header"],
                       "steps": [rel_safe(ctx, s["notebook"]) for s in steps],
                       "findings": found})
        findings.extend(found)
    rc = 2 if errors else (1 if findings else 0)
    return {"chains": chains, "findings": findings}, rc, errors


# ---------------------------------------------------------------------------
# Le graphe : l'atteignable, serie par serie
# ---------------------------------------------------------------------------


def reachable_from(entries, outbound) -> set:
    """Noeuds atteignables par parcours en largeur depuis `entries`."""
    seen = set(entries)
    queue = deque(entries)
    while queue:
        node = queue.popleft()
        for nxt in outbound.get(node, ()):
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
    return seen


def analyse(inbound, outbound, series, ctx: Contexte) -> dict:
    """Applique le jugement par serie. Retourne un dict de rapport.

    Un finding est un couple (kind, key) ou `key` identifie la ligne :
      - `orphan_entry` : notebook sans lien entrant, dans une serie qui en a
        plus d'un (donc : rien ne mène a lui depuis la chaine) ;
      - `independent_chain` : la serie porte au moins un depart de chaine
        (forme mutualisee) qu'aucune entree n'atteint -- composante navigable
        mais deconnectee (#17625). Cle = la serie, un finding par serie ;
      - `unreachable`  : notebook non-entry qu'aucune entree ni depart de
        chaine n'atteint.
    Une serie sans entree (chaine bouclee) est jugee depuis son depart le plus
    couvrant -- jamais declaree saine par defaut.

    Statut d'entree INTRA-SERIE (#19076, option (a), arbitrage coordinateur du
    2026-10-11, c.6114582529). Le statut d'entree d'un carnet ne se perd que
    par un lien entrant venu de SA serie : un lien venu d'une AUTRE serie
    (ancre externe) ne le lui retire plus. Historique : calcule sur le graphe
    global, le statut d'entree etait vole par la premiere ancre externe venue
    (cas fondateur 07-Aspire, #18987, reclasse `unreachable` puis baseline
    realigne option b, PR #19075 ; troisieme occurrence Lean-12b/12c, #20392)
    -- un classement par un lien qui n'appartient pas a la convention de
    navigation de la serie jugee. La reachability reste GLOBALE. La vue
    `externally_anchored` (carnets sans lien entrant INTRA-serie mais pourvus
    d'un lien entrant exterieur, avec leurs sources) reste publiee a titre
    informatif : sous l'option (a), ces carnets sont des entrees de leur
    serie, et l'ancre externe reste une information de lecture.

    Une serie n'est jugee que si elle **exhibe** une convention de navigation,
    c'est-a-dire au moins une arete INTERNE. Sans cela le dossier n'est pas une
    serie navigable (dossier de recherche, de scripts, de brouillons) : le juger
    produirait un finding par notebook, tous faux, et un baseline de bruit.
    L'exclusion est **comptee et publiee** (`not_judged`), jamais silencieuse.
    """
    findings = []
    wrapped = []
    not_judged = []
    per_series = []
    for directory in sorted(series, key=ctx.rel):
        members = series[directory]
        if len(members) < 2:
            # Une serie d'un seul notebook n'a pas de chaine a juger.
            not_judged.append({"series": ctx.rel(directory), "notebooks": len(members),
                               "reason": "series_single_notebook"})
            continue
        member_set = set(members)
        internal_edges = sum(1 for nb in members
                             for dst in outbound.get(nb, ()) if dst in member_set)
        if internal_edges == 0:
            not_judged.append({"series": ctx.rel(directory), "notebooks": len(members),
                               "reason": "no_internal_nav_edge"})
            continue
        # Statut d'entree INTRA-SERIE (option (a) de l'arbitrage #19076,
        # tranchee par le coordinateur le 2026-10-11, c.6114582529) : un lien
        # venu d'une AUTRE serie ne retire plus a un carnet son statut
        # d'entree dans la sienne. Le statut d'entree se perd desormais
        # seulement par un lien entrant INTRA-serie ; la reachability, elle,
        # reste calculee sur le graphe GLOBAL (BFS depuis le basis).
        def _has_intra_inbound(nb, member_set=member_set):
            return any(src in member_set for src in inbound.get(nb, ()))

        entries = sorted((nb for nb in members if not _has_intra_inbound(nb)),
                         key=ctx.rel)
        chain_starts = []
        reach_entries = set()
        if entries:
            reach_entries = reachable_from(entries, outbound)
            # Departs de chaine (#17625) : non-entrees dont tout inbound vient
            # d'un notebook qu'elles atteignent. Detectees par BFS individuel --
            # le Precedent du 2e vers le 1er est l'exemple type.
            for nb in sorted(members, key=ctx.rel):
                if not _has_intra_inbound(nb):
                    continue
                if inbound.get(nb) <= reachable_from([nb], outbound):
                    chain_starts.append(nb)
            basis = list(entries) + chain_starts
            reach = reachable_from(basis, outbound)
        else:
            # Aucun notebook n'est sans lien entrant INTRA-serie : la chaine
            # **boucle** (le « suivant » du dernier pointe le premier). C'est une convention de
            # navigation legitime, pas une serie non jugeable -- la declarer
            # telle laissait 18 series hors du garde. On se juge alors depuis le
            # depart le plus couvrant : si partir de lui atteint toute la serie,
            # elle se parcourt en entier quel que soit le point d'entree.
            wrapped.append({"series": ctx.rel(directory), "notebooks": len(members)})
            best = max(sorted(members, key=ctx.rel),
                       key=lambda n: len(reachable_from([n], outbound) & member_set))
            basis = [best]
            reach = reachable_from(basis, outbound)
        entry_set = set(basis)
        unreachable = sorted(
            (nb for nb in members if nb not in entry_set and nb not in reach), key=ctx.rel
        )
        # Ancres externes (#19076, informative). `externally_anchored` = carnet
        # sans lien entrant INTRA-serie, pourvu d'au moins un lien entrant
        # exterieur : sous l'option (a) c'est une ENTREE de sa serie, et
        # l'ancre externe reste une information de lecture. Les sources sont
        # publiees -- sans elles la classification serait un constat muet.
        # N'entre pas dans `findings` et ne bouge aucun verdict.
        externally_anchored = []
        for nb in sorted(members, key=ctx.rel):
            sources = inbound.get(nb)
            if not sources or any(src in member_set for src in sources):
                continue
            externally_anchored.append({
                "notebook": ctx.rel(nb),
                "sources": sorted({ctx.rel(src) for src in sources}),
            })
        # Le prédécesseur declare par l'unique entree est un indice de lien
        # retour manquant. Il reste consultatif, hors des cles du baseline.
        entry_predecessors = []
        if len(entries) == 1:
            entry = entries[0]
            entry_predecessors = sorted({
                ctx.rel(link["target"])
                for link in ctx.chain_links_of(entry, prev_pattern=ENTRY_PREV_PATTERN)
                if link["direction"] == "prev" and link["target"] in member_set
                and link["target"] != entry
            })
        if len(entries) > 1:
            for nb in entries:
                findings.append({"kind": "orphan_entry", "notebook": ctx.rel(nb),
                                 "series": ctx.rel(directory)})
        # Un depart de chaine qu'aucune entree n'atteint : composante mutualisee
        # deconnectee. Navigable en soi (seeding), mais deconnectee -- rapporte,
        # un finding par serie (la cle baseline est la serie, pas chaque membre).
        # NB : reach_entries couvre deja les departs de chaine rattaches a la
        # partie atteignable (BFS transitif), la condition tient en un test.
        independent_heads = [nb for nb in chain_starts if nb not in reach_entries]
        if independent_heads:
            findings.append({"kind": "independent_chain",
                             "notebook": ctx.rel(directory),
                             "series": ctx.rel(directory)})
        for nb in unreachable:
            findings.append({"kind": "unreachable", "notebook": ctx.rel(nb),
                             "series": ctx.rel(directory)})
        per_series.append({
            "series": ctx.rel(directory),
            "notebooks": len(members),
            "entries": [ctx.rel(nb) for nb in entries],
            "basis": [ctx.rel(nb) for nb in basis],
            "wrapped": not entries,
            "chain_starts": len(chain_starts),
            "independent_chains": len(independent_heads),
            "unreachable": [ctx.rel(nb) for nb in unreachable],
            "externally_anchored": externally_anchored,
            "entry_predecessors": entry_predecessors,
        })
    findings.sort(key=lambda f: (f["kind"], f["notebook"]))
    return {"findings": findings, "wrapped": wrapped,
            "not_judged": not_judged, "series": per_series}
