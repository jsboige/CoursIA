#!/usr/bin/env python3
"""Repare les orphelines de la chaine de navigation -- deterministe, par serie.

Pourquoi cet outil existe
-------------------------
`check_notebook_nav_chain.py` REPORTE les orphelines : un carnet d'une serie
qui n'a **aucun lien entrant** intra-serie, dans une serie qui en a plus d'un.
Le constat est juste, mais il ne repare rien : la classe est restee vivante sur
66 carnets / 12 series (#29329).

Reparer une orpheline, ce n'est pas l'ecrire dans le carnet orphelin : c'est
**ecrire le lien chez le carnet qui precede**. Le lecteur suit la navigation
depuis l'entree de la serie ; si rien ne nomme l'orpheline, elle reste
invisible -- que tous les liens resolvent ou non.

L'organe natif existe deja : c'est `check_notebook_nav_chain.py`. Ce fixer
**reutilise ses primitives** (`nav_edges`, `build_graph`, `analyse`) au lieu de
reimplementer la reconnaissance des aretes : si les deux divergent, le fixer
repare une serie que l'organe ne voit pas.

La regle du donneur, par ordre de preuve decroissante
-----------------------------------------------------
1. **Jumeau** -- un membre de la meme serie porte la **meme cle de notion**
   (le nom sans le suffixe de noyau final : `Search-01-StateSpace` et
   `Search-01-StateSpace-CSharp` partagent `Search-01-StateSpace` ; le
   suffixe de langue `_en` compte aussi : `01-1-OpenAI-DALL-E-3` et
   `01-1-OpenAI-DALL-E-3_en` partagent la meme notion). Le lien qui manque
   est alors le lien de VARIANTE, celui que le depot ecrit deja partout sous
   la forme `Version C#` / `Version Rust` / `English →` : le lien APPARTIENT
   au carnet de reference, c'est sa place.

   La LETTRE d'accretion de l'ordinal ne fait pas partie de la notion :
   `SL-01-LogicalLearning` (Python) et `SL-01b-LogicalLearning-Lean` (Lean)
   sont la meme notion dans deux runtimes -- le second se declare lui-meme
   « jumeau natif » du premier (cellule 0, lue le 2026-11-29). La cle de
   notion ne les voit pas (`01` et `01b` different) : c'est `topic_key`
   (sujet + ordinal, lettre ignoree) qui les rapproche, et le lien ecrit
   est alors `Version Lean` -- un lien de VARIANTE. Ecrit `Suivant >>`, il
   mentirait sur la direction : `SL-01` porte deja son cran d'aval (`SL-02`).
   Mesure de l'effet sur le plan complet du 2026-11-29 : **une seule**
   proposition change sur 34 (celle-la).
2. **Reciproque** -- l'orpheline pointe deja vers un membre de sa serie, et ce
   membre ne pointe pas vers elle. L'arete existante PROUVE l'intention : il
   manque l'arete retour. C'est le cas ou le jumeau n'existe pas ou ne peut
   pas porter le lien (son carnet n'a pas de cellule de navigation).
3. **Chaine** -- aucun jumeau, aucune arete reciproque : on rattache l'orpheline
   a son **predecesseur immediat** dans la serie. Le lien ecrit est alors un
   lien de chaine : `Suivant >>`.

   Ce tier est le plus expose : mesure du 2026-11-29 sur `origin/main`, ses
   **16 propositions etaient toutes fausses**. Les quatre conditions qu'il
   exige aujourd'hui sont donc mesurees, pas supposees :

   - l'orpheline **et** le donneur portent un **ordinal de serie** ;
   - le donneur est le membre d'ordinal **strictement inferieur** le plus
     proche (un membre s'intercalant, comme `Actuariat-04` entre `03` et `05`,
     rend le lien faux) ;
   - si ce predecesseur est lui-meme orpheline, il a ete **repaire dans ce
     plan** (sinon le lien partirait d'un carnet inatteignable) ;
   - le donneur ne porte **pas deja** un lien de chaine vers l'aval.

Ce qui n'est **pas** repare par cet outil
-----------------------------------------
- une orpheline dont le donneur n'a **pas** de ligne de navigation : le lien
  serait invente dans une forme qui n'est pas celle du depot ;
- une orpheline dont le donneur porte sa navigation sous forme de **tableau** :
  l'insertion d'un lien dans une rangee de tableau n'est pas mecanique ;
- une orpheline dont le carnet donneur n'est pas **canonique** (la
  re-serialisation ne redonne pas le fichier octet pour octet) : le fixer
  refuse plutot que de reecrire un carnet pour y glisser du churn ;
- une orpheline **generee** (`Notebook-Generated`, `Notebook-Template`,
  `Workbook-Template`, `...-output`) : un artefact n'a pas de place dans un
  fil pedagogique.

Ce refus n'est pas un echec silencieux : il est **publie** (`non_reparable`),
comme le `not_judged` de l'organe.

Portee et garantie
------------------
- Seules des **cellules markdown** sont touchees : aucune cellule de code,
  aucune sortie, aucun `execution_count`. Une edition markdown-only ne rend
  donc **pas** de re-execution C.2 due.
- L'ecriture est **chirurgicale** : le carnet est re-serialise a l'identique
  (`json.dumps(..., indent=1, ensure_ascii=False)` + le saut de ligne final
  d'origine) et **seule** la cellule de navigation change.
- L'ecriture se fait en `write_bytes` : `pathlib.write_text` injecte des CRLF
  sous Windows et deplacerait chaque ligne du carnet.

Usage
-----
    # voir le plan sans ecrire (defaut)
    python scripts/notebook_tools/fix_nav_chain_orphans.py
    # une serie seulement
    python scripts/notebook_tools/fix_nav_chain_orphans.py --series Search/Part1-Foundations
    # ecrire
    python scripts/notebook_tools/fix_nav_chain_orphans.py --apply --series Search/Part1-Foundations
    # sortie machine
    python scripts/notebook_tools/fix_nav_chain_orphans.py --json

Codes de sortie
---------------
    0 -- plan etendu (ou applique) sans refus
    2 -- erreur d'usage ou carnet illisible
    3 -- `--apply` : au moins une ecriture a ete refusee (carnet non canonique,
        forme non geree). Le refus est toujours **publie** dans la sortie.

Voir aussi
----------
- `check_notebook_nav_chain.py` -- l'organe qui REPORTE les orphelines
- `check_notebook_navlinks.py` -- les primitives de liens partagees
- Issue #29329 -- nav-chain : le plan de reparation (fixer, puis fournée par serie)
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from collections import defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import check_notebook_nav_chain as cnc  # noqa: E402
from check_notebook_navlinks import (  # noqa: E402
    LINK_PATTERN,
    _iter_notebooks,
)

# Suffixes de noyau : un carnet porte au plus UN suffixe de noyau en fin de
# nom. La cle de notion est le nom SANS ce suffixe -- et un nom qui n'en porte
# pas est sa propre cle (mesure du 2026-11-29 : `Search-01-StateSpace.ipynb`
# et `Search-01-StateSpace-CSharp.ipynb` sont la meme notion).
LANG_SUFFIXES = ("Python", "CSharp", "Rust", "Lean", "Julia", "VBnet", "FSharp")

# Ordinal de serie : le premier nombre du nom. `GameTheory-15c-...` -> 15.
_ORDINAL_RE = re.compile(r"(\d+)")

# La ligne de navigation porte le marqueur **en debut de ligne** :
# `**Navigation** :`, `> **Navigation** :`, `- **Navigation** : ...`. Mesure du
# 2026-11-29 sur 2287 carnets : 1549 portent cette forme, 29 n'ont pas
# d'ancre exploitable. Le repli « premiere ligne porteuse d'un lien » est
# RETIRE : il selectionnait parfois une phrase de prose (orpheline
# Actuariat-03), ou le lien ecrit serait un corps de texte, pas une navigation.
# Un **titre** (`## Navigation`) n'est pas une ancre non plus : y ajouter un
# lien transformerait le titre en lien, et la section qui suit porte des
# noms en code, pas des liens.
NAV_LINE_RE = re.compile(
    r"^\s{0,4}(?:>\s*)*(?:[-*+]\s+)?(?:\*\*|__)?\s*navigation\b"
    r"\s*(?:\*\*|__)?\s*(?:[:：.]|\s|$)",
    re.IGNORECASE,
)

# Un lien de chaine vers l'AVAL : le libelle annonce un pas en avant.
# `Version C#` et `English →` ne sont PAS des liens de chaine : ils
# portent la VARIANTE, pas l'etape suivante.
FORWARD_LINK_RE = re.compile(r"(>>|suivant|next)", re.IGNORECASE)

# Un carnet GENERE n'a pas de place dans un fil pedagogique : il n'est pas un
# cran de chaine. Mesure du 2026-11-29 : `SL-12c-...-output-Python`,
# `SL-13-...-output-Python`, `Notebook-Generated`, `Notebook-Template`,
# `Workbook-Template`, `Workbook-Template-Python`. Le motif est volontairement
# etroit : `03_Structured_Outputs` (carnet de cours) n'est PAS un artefact.
ARTIFACT_RE = re.compile(
    r"(?i)(?:^|[-_])output(?:$|[-_])"
    r"|(?:^|[-_])(?:notebook|workbook)[-_](?:template|generated)(?:$|[-_])"
)

# Noyaux -> libelle de variante. Le libelle annonce le RUNTIME de la cible,
# pas son suffixe de nom : mesure du 2026-11-29, `Search-01-StateSpace.ipynb`
# (kernel `python3`) et `Search-01-StateSpace-CSharp.ipynb` (kernel
# `.net-csharp`) designent la meme notion, deux runtimes.
_LANG_BY_KERNEL = (
    (("csharp", "c#", ".net"), "C#"),
    (("rust",), "Rust"),
    (("julia",), "Julia"),
    (("lean",), "Lean"),
    (("python",), "Python"),
)


def notion_key(stem: str) -> str:
    """Cle de notion : nom du carnet sans son suffixe de noyau final.

    Deux familles de suffixe portent la MEME notion : le suffixe de **noyau**
    (`-CSharp`, `-Python`, ...) et le suffixe de **langue** (`_en`). Le
    suffixe `_en` designe une traduction, pas un noyau : c'est pourquoi le
    libelle du lien est `English →` et non `Version Python`.
    """
    if stem.endswith("_en"):
        return stem[:-3]
    parts = stem.split("-")
    if len(parts) > 1 and parts[-1] in LANG_SUFFIXES:
        return "-".join(parts[:-1])
    return stem


def ordinal_of(stem: str):
    """Ordinal de serie lu dans le nom. None si le nom n'en porte aucun.

    L'ordinal est le premier groupe de chiffres du nom : `GameTheory-15c` ->
    15, `SL-12b` -> 12, `Notebook-Template` -> None.
    """
    m = _ORDINAL_RE.search(stem)
    return int(m.group(1)) if m else None


# L'ordinal porte parfois une LETTRE d'accretion : `SL-01b` est l'accretion
# de `SL-01`. La lettre ne fait pas partie du NOM de la notion :
# `SL-01-LogicalLearning` (Python) et `SL-01b-LogicalLearning-Lean` (Lean)
# sont la meme notion dans deux runtimes -- le second se declare lui-meme
# « jumeau natif » du premier (cellule 0, lue le 2026-11-29). Sans cette
# distinction, la cle de notion ne voit pas le jumeau et le lien ecrit
# ment sur la direction.
_ORDINAL_TOKEN_RE = re.compile(r"(?<![0-9A-Za-z])(\d+)([a-z]?)(?![0-9A-Za-z])")


def topic_key(stem: str) -> str:
    """Cle de SUJET : le nom sans son ordinal (et sa lettre) ni son noyau.

    `SL-01-LogicalLearning` et `SL-01b-LogicalLearning-Lean` donnent la meme
    cle (`sl logicallearning`) : c'est ce qui permet de reconnaitre le
    jumeau que `notion_key` ne voit pas.
    """
    base = _ORDINAL_TOKEN_RE.sub(" ", notion_key(stem), count=1)
    return re.sub(r"[\s\-_]+", " ", base).strip().lower()


def language_of_path(path: Path) -> str:
    """Runtime annonce par le carnet sur disque. '' si le carnet est illisible."""
    try:
        nb = json.loads(path.read_bytes().decode("utf-8"))
    except (OSError, json.JSONDecodeError, UnicodeDecodeError):
        return ""
    return language_of(nb)


def is_variant_of(a: Path, b: Path) -> bool:
    """`a` et `b` sont-ils la meme notion dans deux runtimes ?

    Trois conditions, toutes necessaires :

    - le **sujet** est identique (`topic_key`) ;
    - l'**ordinal** est identique, lettre d'accretion ignoreee (`01` et `01b`
      designent le meme rang de serie) ;
    - le **runtime** differe : sans cela, ce serait le meme carnet.
    """
    oa, ob = ordinal_of(a.stem), ordinal_of(b.stem)
    if oa is None or ob is None or oa != ob:
        return False
    if topic_key(a.stem) != topic_key(b.stem):
        return False
    return language_of_path(a) != language_of_path(b)


def has_letter_accretion(stem: str) -> bool:
    """Le token d'ordinal porte-t-il une lettre d'accretion (`SL-01b`) ?"""
    m = _ORDINAL_TOKEN_RE.search(notion_key(stem))
    return bool(m and m.group(2))


def ordinal_key(stem: str):
    """Cle d'ordre de serie : (ordinal, nom). Un carnet sans ordinal passe apres."""
    o = ordinal_of(stem)
    return (10 ** 6 if o is None else o, stem)


def language_of(nb: dict) -> str:
    """Runtime annonce par le carnet (metadonnees de noyau). '' si inconnu."""
    meta = nb.get("metadata", {}) or {}
    probe = (
        f"{meta.get('kernelspec', {}).get('name', '')} "
        f"{(meta.get('language_info', {}) or {}).get('name', '')}"
    ).lower()
    for needles, label in _LANG_BY_KERNEL:
        if any(n in probe for n in needles):
            return label
    return ""


def cell_text(cell: dict) -> str:
    """Texte d'une cellule (la source est une liste de chaines ou une chaine)."""
    src = cell.get("source", [])
    return src if isinstance(src, str) else "".join(src)


def _split_source(text: str) -> list:
    """Redecoupe un texte en liste de chaines, forme `nbformat` (une par ligne)."""
    return text.splitlines(keepends=True)


def find_nav_anchor(nb: dict):
    """Cellule + ligne ou un lien de navigation peut etre insere.

    Renvoie `(index_cellule, index_ligne)` ou `None`.

    La convention du depot (mesure du 2026-11-29 sur 2287 carnets) est une
    ligne dont le marqueur `**Navigation**` OUVRE la ligne, ses liens etant
    separes par ` | `. 1549 carnets portent cette forme ; les autres n'ont pas
    d'ancre exploitable et sont donc **refuses** : c'est la sortie honnete, la
    ou l'ancien repli « premiere ligne porteuse d'un lien » selectionnait une
    phrase de prose (l'orpheline Actuariat-03) et y ajoutait un lien.

    Une rangee de tableau (`| ... |`) n'est jamais une ancre : inserer un
    lien dans une rangee de tableau n'est pas mecanique. Un **titre**
    (`## Navigation`) non plus : la section qui suit porte des noms en code,
    pas des liens -- y ecrire un lien creerait un lien isole. Une ligne de
    navigation **sans lien** n'est pas une ancre non plus.
    """
    for i, cell in enumerate(nb.get("cells", [])):
        if cell.get("cell_type") != "markdown":
            continue
        lines = cell_text(cell).splitlines()
        for j, line in enumerate(lines):
            if line.lstrip().startswith("|"):
                continue
            if not NAV_LINE_RE.match(line):
                continue
            if not LINK_PATTERN.search(line):
                continue
            return i, j
    return None


def _canonical(raw: bytes, nb: dict) -> bool:
    """Le carnet se re-serialise-t-il a l'octet pres ? (garde anti-churn)"""
    try:
        rebuilt = json.dumps(nb, ensure_ascii=False, indent=1) + _trailing_newline(raw)
    except (TypeError, ValueError):
        return False
    return rebuilt == raw.decode("utf-8")


def _trailing_newline(raw: bytes) -> str:
    if raw.endswith(b"\r\n"):
        return "\r\n"
    if raw.endswith(b"\n"):
        return "\n"
    return ""


def writable_reason(path: Path) -> str:
    """Motif de refus d'ecriture chez ce donneur. '' si le carnet est writable.

    Un donneur est writable s'il est **canonique** (la re-serialisation redonne
    le fichier octet pour octet) et s'il porte une **cellule de navigation**
    exploitable. Le refus est motive, jamais muet.
    """
    try:
        raw = path.read_bytes()
        nb = json.loads(raw.decode("utf-8"))
    except (OSError, json.JSONDecodeError, UnicodeDecodeError) as exc:
        return f"donneur illisible: {exc}"
    if not _canonical(raw, nb):
        return "donneur non canonique (re-serialisation non identique)"
    if find_nav_anchor(nb) is None:
        return "donneur sans cellule de navigation exploitable"
    return ""


def nav_line_of(nb: dict) -> str:
    """La ligne d'ancre d'un carnet. '' si le carnet n'a pas d'ancre."""
    anchor = find_nav_anchor(nb)
    if anchor is None:
        return ""
    lines = cell_text(nb["cells"][anchor[0]]).splitlines()
    if anchor[1] >= len(lines):
        return ""
    return lines[anchor[1]]


def has_forward_link(path: Path) -> bool:
    """Le carnet porte-t-il deja un lien de chaine vers l'aval ?

    Un carnet qui porte deja `Suivant >>` a un cran d'aval : lui en ajouter un
    second rendrait la chaine ambigue. Mesure du 2026-11-29 : 5 donneurs du
    plan `chaine` etaient dans ce cas (`GameTheory-18-Capstone-Metajeux`,
    `Semantic-fleet-MultiConnector-Routing`, `QC-Py-28-Market-Regime-Detection`,
    `QC-Py-41-PaperTrading-IBKR`).
    """
    try:
        nb = json.loads(path.read_bytes().decode("utf-8"))
    except (OSError, json.JSONDecodeError, UnicodeDecodeError):
        return False
    line = nav_line_of(nb)
    for m in LINK_PATTERN.finditer(line):
        if FORWARD_LINK_RE.search(m.group(1) or ""):
            return True
    return False


def is_artifact(path: Path) -> bool:
    """Le carnet est-il un artefact genere (gabarit, sortie) et non un cran ?

    Un gabarit ou une sortie `-output` n'a pas de place dans un fil
    pedagogique : le lier comme une etape de chaine-learn serait faux.
    """
    return bool(ARTIFACT_RE.search(path.stem))


def _copy_graph(inbound, outbound):
    """Copie modifiable du graphe : simuler une arete sans la commiter."""
    return ({k: set(v) for k, v in inbound.items()},
            {k: list(v) for k, v in outbound.items()})


def _series_verdict(sim_in, sim_out, sdir, members, baseline_keys):
    """Verdict d'une serie sur un graphe simule.

    Renvoie `(cles_neuves, rapport)`.

    L'analyse **filtee** sur une serie donne le meme verdict que l'analyse
    globale pour cette serie : mesure sur les 12 series du depot, avant ET
    apres application du plan (cout : 0,001 a 0,36 s par serie, contre 3,2 s
    pour l'analyse globale). L'oracle local est donc **exact** et abordable :
    c'est lui qui permet de verifier chaque proposition d'arete avant de
    l'ecrire, sans rejouer l'analyse globale a chaque fois.
    """
    sub = cnc.analyse(sim_in, sim_out, {sdir: members})
    return cnc._finding_keys(sub) - baseline_keys, sub


def _finding_series(finding: dict) -> str:
    """Serie a laquelle appartient un finding.

    `independent_chain` porte la SERIE dans `notebook` ; les autres findings
    portent le carnet, dont le dossier est la serie.
    """
    rel = finding["notebook"]
    if finding["kind"] == "independent_chain":
        return rel
    return rel.rsplit("/", 1)[0]


def _repair_value(orphan, members, outbound, orphan_set, refusal) -> int:
    """Valeur pedagogique de la reparation d'une orpheline.

    `jumeau` (2) > `reciproque` (1) > `chaine` (0) > aucune (-1).

    Quand il faut choisir l'entree **survivante** (celle qu'on ne repare pas),
    c'est cette valeur qui decide : on ne sacrifie jamais un lien de variante
    (jumeau) ni un lien reciproque (l'arete existante en est la preuve) si une
    simple chaine peut l'etre.
    """
    usable = [s for s in members
              if s != orphan and s not in orphan_set and s not in refusal]
    if any(notion_key(s.stem) == notion_key(orphan.stem) for s in usable):
        return 2
    if any(s in outbound.get(orphan, ()) for s in usable):
        return 1
    if not is_artifact(orphan) and ordinal_of(orphan.stem) is not None:
        ordered = sorted(members, key=lambda p: ordinal_key(p.stem))
        names = [p.stem for p in ordered]
        if orphan.stem in names and names.index(orphan.stem) > 0:
            return 0
    return -1


def _plan_series(orphans, candidates, inbound, outbound, members, baseline_keys,
                 orphan_set, refusal):
    """Plan de reparation d'une serie : reparer TOUT SAUF une entree survivante.

    L'organe ne signale `orphan_entry` que si la serie compte **plus d'une**
    entree. Une serie saine a donc exactement **UNE** entree : reparer toutes
    les orphelines ferait tomber la serie a **zero** entree, ce qui fait
    basculer l'organe dans son mode « chaine bouclee » (la base se resume au
    seul depart le plus couvrant) et fait apparaitre des `unreachable`
    (mesure : `Part3-Cas-pratiques`, 2 `unreachable` neuves).

    Les orphelines **non reparables** (pas de donneur admissible) sont
    conservees et rapportees comme refus motives : elles restent des entrees,
    et une seule suffit a evider le `orphan_entry` de la serie.

    S'il n'y a **aucune** orpheline non reparable, reparer toutes les
    orphelines ferait tomber la serie a zero entree. On designe alors l'une
    d'elles comme **survivante** -- celle qui devient l'entree de la serie.

    Le survivant n'est pas choisi par valeur mais par **COUVERTURE** : c'est
    l'entree, donc il doit atteindre le reste de la serie ; une survivante
    qui n'atteint rien transforme la chaine en « chaine independante » et
    l'organe le signale. A couverture egale, on sacrifie la reparation la
    moins precieuse (valeur), puis le nom decide. Et la **garde tranche** :
    les candidats sont essaies dans cet ordre, et le premier dont le plan
    ne fait apparaitre aucun finding neuf l'emporte.

    Chaque proposition est de plus **verifiee contre l'organe** avant d'etre
    retenue : on simule l'arete, on rejoue l'analyse filtree de la serie, et
    l'arete est refusee si elle fait apparaitre une cle absente de la
    reference (l'analyse globale AVANT plan : un finding deja present n'est
    pas un neuf).
    """
    sdir = members[0].parent
    value = {o: _repair_value(o, members, outbound, orphan_set, refusal)
             for o in orphans}
    coverage = {p: len(cnc._reachable_from([p], outbound) & set(members))
                for p in orphans}

    # Passe seche (ordre de serie) : qu'est-il REPARABLE si on repare les
    # orphelines dans l'ordre ? Une orpheline dont le predecesseur immediat est
    # lui-meme orpheline EST reparable si celui-ci est repare avant elle --
    # la passe seche le sait, une lecture a froid (repare = vide) non plus.
    dry_repaired = set()
    best = {}
    for o in sorted(orphans, key=lambda p: ordinal_key(p.stem)):
        donor, tier, reason = _pick_donor(
            o, candidates[o], outbound, members, dry_repaired)
        best[o] = (donor, tier, reason)
        if donor is not None:
            dry_repaired.add(o)
    unrepairable = [o for o in orphans if best[o][0] is None]
    repairable = [o for o in orphans if best[o][0] is not None]

    def attempt(survivor):
        """Plan de la serie pour un survivant donne ; la garde tranche."""
        sim_in, sim_out = _copy_graph(inbound, outbound)
        accepted, refusals, repaired = [], [], set()
        for o in sorted(unrepairable, key=cnc._rel):
            refusals.append({
                "orphan": cnc._rel(o),
                "reason": best[o][2] or "aucun donneur intra-serie writable",
            })
        to_repair = [o for o in repairable if o != survivor]
        for o in sorted(to_repair, key=lambda p: ordinal_key(p.stem)):
            donor, tier, reason = _pick_donor(
                o, candidates[o], sim_out, members, repaired, survivor)
            if donor is None:
                refusals.append({
                    "orphan": cnc._rel(o),
                    "reason": reason or "aucun donneur intra-serie writable",
                })
                continue
            entry = _propose(donor, o, tier, members)
            if entry.get("refused"):
                refusals.append(entry)
                continue
            # La garde se joue sur le graphe **avec** l'arete proposee :
            # simuler avant l'arete ne prouverait rien.
            probe_in, probe_out = _copy_graph(sim_in, sim_out)
            probe_out.setdefault(donor, []).append(o)
            probe_in.setdefault(o, set()).add(donor)
            new, _ = _series_verdict(probe_in, probe_out, donor.parent,
                                      members, baseline_keys)
            if new:
                refusals.append({
                    "orphan": cnc._rel(o),
                    "target": cnc._rel(o),
                    "reason": ("l'arete fait apparaitre "
                               + ", ".join(sorted(f"{k} [{n}]" for k, n, _ in new))),
                })
                continue
            sim_out.setdefault(donor, []).append(o)
            sim_in.setdefault(o, set()).add(donor)
            repaired.add(o)
            accepted.append(entry)
        new, sub = _series_verdict(sim_in, sim_out, sdir, members, baseline_keys)
        return {
            "survivor": survivor,
            "repairs": accepted,
            "refusals": refusals,
            "new": new,
            "orphans_after": sum(1 for f in sub["findings"]
                                 if f["kind"] == "orphan_entry"),
            "coverage": coverage[survivor] if survivor is not None else 0,
        }

    if unrepairable or not repairable:
        # Une orpheline non reparable reste une entree : une seule suffit, il
        # n'y a donc pas de survivant a designer.
        return attempt(None)

    order = sorted(repairable,
                   key=lambda o: (-coverage[o], value[o], cnc._rel(o)))
    first = None
    fallback = None
    for survivor in order:
        result = attempt(survivor)
        if first is None:
            first = result
        if not result["new"]:
            if result["repairs"]:
                return result
            if fallback is None:
                fallback = result
    # Aucun survivant ne donne un plan qui repare sans casser : on garde le
    # plan stable (aucun finding neuf), sinon le premier plan, que la garde
    # globale ecartera.
    return fallback if fallback is not None else first


def build_plan(notebooks, series_filter=None) -> dict:
    """Construit le plan de reparation.

    Renvoie un dict : `repairs` (liste de propositions), `non_reparable`
    (liste de refus motives), `survivors` (l'entree conservee par serie),
    `orphans` (les orphelines vues par l'organe).
    """
    inbound, outbound, series = cnc.build_graph(notebooks)
    report = cnc.analyse(inbound, outbound, series)
    baseline_keys = cnc._finding_keys(report)

    by_rel = {cnc._rel(nb): nb for nb in notebooks}
    orphan_rels = [f["notebook"] for f in report["findings"] if f["kind"] == "orphan_entry"]
    orphan_set = {by_rel[r] for r in orphan_rels if r in by_rel}

    # Un donneur non writable ne peut pas porter le lien : on l'ecarte AVANT
    # le classement, sinon le meilleur rapport (le jumeau) serait refuse alors
    # qu'un autre membre de la serie sait recevoir le lien.
    refusal = {}
    for directory, members in series.items():
        for s in members:
            if s in orphan_set:
                continue
            reason = writable_reason(s)
            if reason:
                refusal[s] = reason

    # Candidats par orpheline, une fois pour toutes.
    candidates = {}
    for o in sorted(orphan_set, key=lambda p: cnc._rel(p)):
        members = series.get(o.parent, [])
        cands = []
        for s in members:
            if s == o or s in orphan_set:
                continue
            if o in outbound.get(s, ()):
                continue  # le donneur nomme deja l'orpheline
            if s in refusal:
                continue  # le donneur ne peut pas porter le lien
            cands.append(s)
        candidates[o] = cands

    orphans_by_series = defaultdict(list)
    for o in orphan_set:
        orphans_by_series[cnc._rel(o.parent)].append(o)

    # La garde locale verifie chaque arete serie par serie ; une garde
    # globale re-verifie l'ensemble du plan, parce que l'organe raisonne sur
    # une portee GLOBALE. Si une serie fait apparaitre une cle neuve que la
    # garde locale n'a pas vue, son plan est abandonne et le plan recalcule
    # (au plus trois tours).
    excluded = set()
    repairs, non_reparable, survivors = [], [], []
    for _ in range(3):
        repairs, non_reparable, survivors = [], [], []
        for srel in sorted(orphans_by_series):
            orphans = orphans_by_series[srel]
            if srel in excluded:
                for o in orphans:
                    non_reparable.append({
                        "orphan": cnc._rel(o),
                        "reason": ("garde globale : le plan de cette serie "
                                   "faisait apparaitre un finding neuf, abandonne"),
                    })
                continue
            sdir = orphans[0].parent
            members = series.get(sdir, [])
            choice = _plan_series(
                orphans, candidates, inbound, outbound, members, baseline_keys,
                orphan_set, refusal)
            repairs.extend(choice["repairs"])
            non_reparable.extend(choice["refusals"])
            if choice["survivor"] is not None:
                survivors.append({
                    "series": srel,
                    "survivor": cnc._rel(choice["survivor"]),
                    "coverage": choice["coverage"],
                    "orphans_after": choice["orphans_after"],
                    "new_findings": sorted(f"{k} [{n}]" for k, n, _ in choice["new"]),
                })

        sim_in, sim_out = _copy_graph(inbound, outbound)
        for entry in repairs:
            donor = by_rel[entry["donor"]]
            target = by_rel[entry["target"]]
            sim_out.setdefault(donor, []).append(target)
            sim_in.setdefault(target, set()).add(donor)
        after = cnc.analyse(sim_in, sim_out, series)
        new_keys = cnc._finding_keys(after) - baseline_keys
        if not new_keys:
            break
        for f in after["findings"]:
            if (f["kind"], f["notebook"], f.get("target", "")) in new_keys:
                excluded.add(_finding_series(f))

    if series_filter:
        repairs = [r for r in repairs if _in_series(r, series_filter)]
        non_reparable = [r for r in non_reparable if _in_series(r, series_filter)]
        survivors = [s for s in survivors
                     if s["series"] == series_filter
                     or s["series"].endswith("/" + series_filter)]

    return {
        "repairs": repairs,
        "non_reparable": non_reparable,
        "survivors": survivors,
        "orphans": sorted(cnc._rel(o) for o in orphan_set),
        "series": sorted({cnc._rel(o.parent) for o in orphan_set}),
    }


def _in_series(entry: dict, series_filter: str) -> bool:
    """Le carnet vise par une proposition appartient-il a la serie demandee ?

    Le filtre est un chemin repo-relative **suffixe** : `Search/Part1-Foundations`
    selectionne `MyIA.AI.Notebooks/Search/Part1-Foundations`. Un filtre exact
    est aussi accepte.
    """
    rel = entry.get("orphan") or entry.get("target") or entry.get("donor") or ""
    if not rel:
        return False
    parent = rel.rsplit("/", 1)[0]
    return parent == series_filter or parent.endswith("/" + series_filter)


def _pick_donor(orphan, candidates, outbound, members, repaired, survivor=None):
    """Choisit le donneur d'une orpheline.

    Renvoie `(donneur, tier, motif)` ; `(None, "", motif)` quand aucun donneur
    n'est admissible -- le motif est toujours publie.

    L'ordre des criteres est **pedagogique**, pas decoratif :

    1. **Jumeau** d'abord. Quand l'orpheline est la VARIANTE d'un autre carnet
       de la meme serie (`Search-03b-PatternDatabases-CSharp` est la variante
       C# de `Search-03b-PatternDatabases`), le lien qui manque est le lien
       de VARIANTE, et il appartient au jumeau de reference. Le donneur
       reciprocal -- le membre que l'orpheline nomme -- n'est pas
       necesariamente le jumeau : l'orpheline peut nommer son **predecesseur
       de chaine**, et lui rendre la pare alors qu'elle continue vers son
       jumeau -- mecanique, mais faux pour le lecteur.
    2. **Reciproque** ensuite : l'orpheline pointe deja vers le donneur, et le
       donneur ne pointe pas vers elle. L'arete existante PROUVE l'intention.
    3. **Chaine** enfin : le **predecesseur immediat** de l'orpheline dans la
       serie (voir `_chain_donor`).
    """
    # L'arete retour ne manque que si le donneur ne pointe PAS deja vers
    # l'orpheline : l'exclusion est faite en amont, a la construction des
    # candidats (`le donneur nomme deja l'orpheline`).
    aimed = [s for s in candidates if s in outbound.get(orphan, ())]
    twins = [s for s in candidates if notion_key(s.stem) == notion_key(orphan.stem)]
    # Le jumeau peut porter une LETTRE d'accretion (`SL-01b-...-Lean`) :
    # `notion_key` ne voit pas la variante, `is_variant_of` la voit.
    variants = (
        [] if twins else [s for s in candidates if is_variant_of(s, orphan)]
    )
    if twins or variants:
        pool = twins or variants
        # Preference : le jumeau vise par l'orpheline, puis le jumeau sans
        # suffixe (la reference du depot), puis l'ordre alphabetique -- jamais
        # le hasard.
        aimed_twins = [s for s in pool if s in aimed]
        if aimed_twins:
            return sorted(aimed_twins, key=lambda p: p.stem)[0], "jumeau", ""
        if variants and not twins:
            # La REFERENCE -- le nom sans lettre d'accretion -- porte le lien
            # de variante : `SL-01` porte le lien vers son jumeau Lean
            # `SL-01b`, pas l'inverse.
            base = [s for s in variants if not has_letter_accretion(s.stem)]
            pool = base or variants
        return sorted(pool, key=lambda p: (_lang_rank(p), p.stem))[0], "jumeau", ""
    if aimed:
        return sorted(aimed, key=lambda p: p.stem)[0], "reciproque", ""
    return _chain_donor(orphan, candidates, members, repaired, survivor)


def _chain_donor(orphan, candidates, members, repaired, survivor=None):
    """Le **predecesseur immediat** de l'orpheline dans sa serie.

    Renvoie `(donneur, "chaine", motif)`.

    Les quatre conditions sont mesurees, pas supposees. Le plan `chaine` du
    depot produit **16** propositions et **les 16 etaient fausses** (mesure du
    2026-11-29 sur `origin/main`) ; chacune des conditions ci-dessous en
    elimine une famille :

    - l'orpheline et le donneur doivent porter un **ordinal de serie** : sans
      lui, « le plus proche » n'a aucun sens (`Notebook-Generated`,
      `Workbook-Template`, `Semantic-fleet-*`) ;
    - le donneur est le membre d'ordinal **strictement inferieur** le plus
      proche : un donneur eloigne est une fausse arete (`Actuariat-03` ->
      `Actuariat-05` alors que `Actuariat-04` s'intercale ; `PyMC-14` ->
      `PyMC-18` avec trois carnets entre les deux) ;
    - si ce predecesseur est **lui-meme orpheline**, il doit avoir ete
      **repaire dans ce plan** : sinon le lien partirait d'un carnet que le
      lecteur ne peut pas atteindre. Exception : l'orpheline **survivante**
      de la serie -- celle qui reste l'entree -- est atteinte par definition
      (c'est elle qui ouvre la chaine), elle peut donc porter le lien ;
    - le donneur ne doit pas porter **deja un lien de chaine vers l'aval**
      (verifie dans `_propose`) : deux liens « suivant » dans la meme ligne
      rendent la chaine ambigue.
    """
    if is_artifact(orphan):
        return None, "", "carnet genere (artefact) : hors chaine pedagogique"
    if ordinal_of(orphan.stem) is None:
        return None, "", "l'orpheline ne porte pas d'ordinal de serie"
    ordered = sorted(members, key=lambda p: ordinal_key(p.stem))
    names = [p.stem for p in ordered]
    if orphan.stem not in names:
        return None, "", "l'orpheline n'appartient pas a sa serie"
    idx = names.index(orphan.stem)
    if idx == 0:
        return None, "", "l'orpheline est le premier carnet de sa serie"
    pred = ordered[idx - 1]
    if pred == orphan:
        return None, "", "l'orpheline est son propre predecesseur"
    if pred not in candidates:
        # Le predecesseur immediat est une orpheline (donc exclu des
        # candidats) ou un membre qui ne peut pas porter le lien.
        if pred in repaired and not writable_reason(pred):
            return pred, "chaine", ""
        if survivor is not None and pred == survivor and not writable_reason(pred):
            return pred, "chaine", ""
        detail = writable_reason(pred)
        if detail:
            return None, "", (f"le predecesseur immediat ({pred.name}) ne peut pas "
                              f"porter le lien de chaine : {detail}")
        return None, "", (f"le predecesseur immediat ({pred.name}) est lui-meme "
                          "orpheline et n'a pas ete repare dans ce plan")
    return pred, "chaine", ""


def _lang_rank(path: Path) -> tuple:
    """Rang de preference d'un jumeau : le sans-suffixe (la reference) d'abord."""
    stem = path.stem
    suffixed = stem.endswith("_en") or (
        len(stem.split("-")) > 1 and stem.split("-")[-1] in LANG_SUFFIXES)
    return (0 if not suffixed else 1, stem)


def _tier(donor, orphan, outbound) -> str:
    """Tier du lien : la relation qui justifie l'arete qu'on ajoute.

    `jumeau` = le donneur est la reference de la variante de l'orpheline ;
    `reciproque` = l'orpheline nomme deja le donneur (l'arete retour manque) ;
    `chaine` = le donneur est le predecesseur de l'orpheline dans la serie.
    """
    if notion_key(donor.stem) == notion_key(orphan.stem):
        return "jumeau"
    if is_variant_of(donor, orphan):
        return "jumeau"
    if donor in outbound.get(orphan, ()):
        return "reciproque"
    return "chaine"


def _propose(donor: Path, orphan: Path, tier: str, members) -> dict:
    """Prepare l'insertion du lien chez le donneur. Peut refuser."""
    entry = {
        "donor": cnc._rel(donor),
        "target": cnc._rel(orphan),
        "tier": tier,
        "href": orphan.name,
    }
    try:
        raw = donor.read_bytes()
        nb = json.loads(raw.decode("utf-8"))
    except (OSError, json.JSONDecodeError, UnicodeDecodeError) as exc:
        entry["refused"] = f"donneur illisible: {exc}"
        return entry

    if not _canonical(raw, nb):
        entry["refused"] = "donneur non canonique (re-serialisation non identique)"
        return entry

    anchor = find_nav_anchor(nb)
    if anchor is None:
        entry["refused"] = "donneur sans cellule de navigation exploitable"
        return entry
    cell_index, line_index = anchor

    # Le lien de chaine ne s'ecrit que si le donneur n'a pas deja son cran
    # d'aval : deux liens « suivant » dans la meme ligne rendent la chaine
    # ambigue, et le lecteur ne sait plus quel carnet est le prochain.
    if tier == "chaine" and has_forward_link(donor):
        entry["refused"] = ("le donneur porte deja un lien de chaine vers l'aval")
        return entry

    label = _label(donor, orphan, tier, members)
    entry["label"] = label
    entry["cell"] = cell_index
    entry["line"] = line_index
    return entry


def _label(donor: Path, orphan: Path, tier: str, members) -> str:
    """Libelle du lien insere.

    - lien de VARIANTE (le donneur est la reference de la variante) : le
      libelle annonce le **runtime de la cible** -- `Version C#`,
      `Version Rust` -- forme deja dominante dans le depot ;
    - lien de CHAINE vers le **voisin immediat** de la serie : `Suivant >>` ou
      `<< Precedent`, formes deja dominantes aussi ;
    - sinon : le libelle **nomme la cible**, comme le fait deja le depot
      (`[Search-02-Uninformed](Search-02-Uninformed.ipynb)`). Un libelle qui
      ment sur la direction (`Suivant >>` vers un carnet qui n'est pas le
      suivant) serait pire qu'un libelle neutre.
    """
    same_notion = notion_key(donor.stem) == notion_key(orphan.stem)
    if not same_notion:
        # Jumeau a LETTRE d'accretion (`SL-01` / `SL-01b`) : meme sujet,
        # meme rang, deux runtimes -- la variante porte le lien de VARIANTE.
        same_notion = is_variant_of(donor, orphan)
    if same_notion:
        if orphan.stem.endswith("_en"):
            # Variante linguistique : le donneur est la version FR de la cible.
            # Le depot ecrit deja `[English →]` (3 occurrences mesurees).
            return "English →"
        lang = language_of_path(orphan)
        if lang:
            return f"Version {lang}"
        return orphan.stem
    ordered = sorted(members, key=lambda p: ordinal_key(p.stem))
    if orphan in ordered:
        idx = ordered.index(orphan)
        if idx > 0 and ordered[idx - 1] == donor:
            return "Suivant >>"
        if idx + 1 < len(ordered) and ordered[idx + 1] == donor:
            return "<< Precedent"
    return orphan.stem


def _insert(entry: dict) -> bool:
    """Ecrit le lien chez le donneur. Renvoie True si le carnet a ete ecrit."""
    donor = cnc.REPO_ROOT / entry["donor"]
    raw = donor.read_bytes()
    nb = json.loads(raw.decode("utf-8"))
    cell = nb["cells"][entry["cell"]]
    text = cell_text(cell)
    lines = text.splitlines(keepends=True)
    idx = entry["line"]
    line = lines[idx]
    stripped = line.rstrip("\n")
    newline = line[len(stripped):]
    link = f"[{entry['label']}]({entry['href']})"
    if stripped.rstrip().endswith("|"):
        stripped = stripped.rstrip() + " " + link
    else:
        stripped = stripped.rstrip() + " | " + link
    lines[idx] = stripped + newline
    cell["source"] = _split_source("".join(lines))
    payload = json.dumps(nb, ensure_ascii=False, indent=1) + _trailing_newline(raw)
    donor.write_bytes(payload.encode("utf-8"))
    return True


def _verify(notebooks, series_filter=None) -> dict:
    """Recompte les orphelines apres ecriture (mesure de l'effet reellement obtenu)."""
    inbound, outbound, series = cnc.build_graph(notebooks)
    report = cnc.analyse(inbound, outbound, series)
    orphans = [f["notebook"] for f in report["findings"] if f["kind"] == "orphan_entry"]
    if series_filter:
        orphans = [o for o in orphans
                   if o.rsplit("/", 1)[0] == series_filter
                   or o.rsplit("/", 1)[0].endswith("/" + series_filter)]
    return {"orphans_after": len(orphans), "orphan_list_after": sorted(orphans)}


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(
        description="Repare les orphelines de la chaine de navigation (deterministe).")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--scan", action="store_true",
                      help="affiche le plan sans ecrire (defaut)")
    mode.add_argument("--apply", action="store_true",
                      help="ecrit les liens proposes")
    parser.add_argument("--series", default=None,
                        help="restreint a une serie (chemin repo-relative du dossier)")
    parser.add_argument("--json", action="store_true", help="sortie machine")
    args = parser.parse_args(argv)

    if args.series:
        series_filter = args.series.strip("/").replace("\\", "/")
    else:
        series_filter = None

    notebooks = list(_iter_notebooks(None, tracked_only=True))
    if not notebooks:
        print("error: aucun notebook trouve sous MyIA.AI.Notebooks/", file=sys.stderr)
        return 2

    plan = build_plan(notebooks, series_filter=series_filter)

    if args.apply:
        for entry in plan["repairs"]:
            _insert(entry)
        after = _verify(notebooks, series_filter=series_filter)
        rc = 3 if plan["non_reparable"] else 0
    else:
        after = None
        rc = 0

    if args.json:
        payload = dict(plan)
        if after:
            payload["after"] = after
        print(json.dumps(payload, ensure_ascii=False, indent=2))
    else:
        for entry in plan["repairs"]:
            print(f"[{entry['tier']:>10}] {entry['donor']}")
            print(f"             + [{entry['label']}]({entry['href']})"
                  f"  ->  {entry['target']}  (cellule {entry['cell']}, ligne {entry['line']})")
        for entry in plan["non_reparable"]:
            print(f"[NON REPARABLE] {entry.get('orphan', entry.get('target', '?'))}"
                  f" -- {entry.get('reason', entry.get('refused', ''))}")
        for entry in plan["survivors"]:
            print(f"[SURVIVANTE] {entry['series']}"
                  f" -- {entry['survivor']} (couverture {entry['coverage']},"
                  f" orphelines restantes {entry['orphans_after']})")
        print()
        print(f"reparations proposees : {len(plan['repairs'])}")
        print(f"orphelines vues       : {len(plan['orphans'])}")
        print(f"non reparables        : {len(plan['non_reparable'])}")
        if after:
            print(f"orphelines apres      : {after['orphans_after']}")

    return rc


if __name__ == "__main__":
    sys.exit(main())
