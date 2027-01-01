#!/usr/bin/env python3
"""Detecte les liens dont le LIBELLE nomme un notebook different de la CIBLE.

Pourquoi cet outil existe
-------------------------
Incident fondateur #13645. Le renommage `ICT-15d-NerveDiscriminant.ipynb` ->
`../../MyIA.AI.Notebooks/IIT/ICT-Series/ICT-11-Capstone-PhiFK/ICT-15j-NerveDiscriminant-Python.ipynb` (commit `641be890a4`, refactor(notebooks,#12375))
a mis a jour le **href** et laisse le **texte affiche** a l'ancien identifiant :

    [ICT-15d](../../MyIA.AI.Notebooks/IIT/ICT-Series/ICT-11-Capstone-PhiFK/ICT-15j-NerveDiscriminant-Python.ipynb)

Un lecteur qui suit « ICT-15d » atterrit sur ICT-15j. Le defaut a ete trouve a
l'oeil, dans un notebook Lean qui n'etait meme pas dans le perimetre du renommage.

Pourquoi les quatre gardes existants ne le voient pas
----------------------------------------------------
Tous verifient que la CIBLE existe ; ici elle existe.

- `check_docs_links.py`          : 404 sur .md, ne scanne pas les .ipynb.
- `check_notebook_navlinks.py`   : 404 sur les cibles dans les cellules markdown.
- `detect_link_target_regression.py` : regressions d'ACCENTS dans les cibles.
- `check_notebook_link_render.py`: rendu .html vs .ipynb brut.

Aucun ne compare le libelle a la cible. C'est le predicat ajoute ici, et rien
d'autre : cet outil ne remplace aucun des quatre, il comble leur angle mort commun.

Ce que l'outil signale
----------------------
Le cas non ambigu : le libelle porte un identifiant de notebook et il **differe**
de celui de la cible. Un libelle en prose (« voir le notebook sur les faisceaux »)
ne declenche rien : l'absence d'identifiant n'est pas un desaccord.

Deux chemins, depuis #23684 :

- **meme famille** que la cible : l'identifiant est cherche **partout** dans le
  libelle, et l'ordinal doit concorder (comportement d'origine, #13645) ;
- **famille differente** : c'est le cas du **reclass** -- un carnet change de
  famille, le href suit, le libelle reste a l'ancien nom (`GameTheory-6c` vers
  `Dynamics-01-...`). Deux bornes le rendent exploitable plutot que bruyant :
  la famille citee doit exister dans le corpus (`corpus_families`), et
  l'identifiant doit **ouvrir** le libelle (`leading_label_id`). Sans elles,
  le vocabulaire du domaine (standard `ERC-20`, modele `Qwen3.5-0.8B`,
  bibliotheque `DoWhy-2`) et les alias propres a un deck (`AA-1-informal`)
  entrent dans la comparaison : mesure du 2026-11-06, 169 findings en lecture
  libre contre 84 avec les deux bornes.

Troisieme chemin, depuis #33251 : l'**ancienne numeration decimale** (`2.5b-`,
`3.0-`). `ID_IN_LABEL_RE` exige une famille commencant par une lettre, donc un
libelle qui cite un carnet sous son ancien nom (`2.5b-Calibration-Probabilites`
vers `MLC-05b-...`) etait invisible. Borne au motif de l'issue
`<n>.<n><lettre ?>-<Mot>-<Mot>` (majuscule apres le tiret) pour ne pas rouvrir
les faux positifs de #31857. Sur `main` (7d99b871), parmi les libelles de forme
`<n>.<n><lettre ?>-<Mot>-<Mot>`, seuls les trois `2.3d-Modele-Gaussien` du trio
MLC-03c visent une cible renommee ; leur correction attend #32071/#32112. Les
formes a espace ou a tiret long (`2.3b Naive Bayes`, `2.3 — …`) restent hors
de portee. Les deux mots du motif n'acceptent que des lettres ASCII, sans accents.

La population mesuree au 2026-11-06 sur `origin/main` est de **84** findings
(contre 1 avant l'elargissement) : la classe dominante est celle du reclass
(`Lean-17a`->`KNOTS-01`, `Lean-22`->`GALOIS-01`, `GameTheory-06x`->`Dynamics-0x`).
Le correctif de **contenu** de ces libelles ne releve pas de cet organe
(#22291, #20442) ; celui-ci ne fait que rendre le desaccord visible. Le
check-run CI est **advisory**, donc l'elargissement ne rougit aucune PR.

Usage
-----
    python scripts/notebook_tools/check_link_label_agreement.py [--json] [--fail]
    python scripts/notebook_tools/check_link_label_agreement.py --self-test

Portee
------
Notebooks, READMEs de serie, `docs/`, et les decks `slides/**/slides.md`
(#15867). Un deck cite ses notebooks par leur basename ; un renommage qui met a
jour le href en laissant le libelle derriere produit exactement le defaut
#13645. Le predicat n'a pas eu besoin d'etre assoupli pour la forme « basename
sans extension » : il compare un identifiant de famille extrait des DEUX cotes,
donc l'extension et la glose hors crochets ne le concernent pas.

Chemins illisibles
------------------
Un chemin que l'OS refuse de stat-er n'interrompt plus le balayage : il est
consigne, affiche sur `stderr`, et rendu dans `unreadable` en `--json`. Il ne
change pas le code de sortie -- ce n'est pas un desaccord, et `rc=1` appartient
a `--fail` (cf. `iter_scan_files` pour la mesure fondatrice : WinError 1920 sur
un paquet `.lake` sous Windows rendait l'organe muet, `rc=1` sans verdict).
"""

from __future__ import annotations

import argparse
import fnmatch
import json
import os
import re
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]

SCAN_GLOBS = ("MyIA.AI.Notebooks/**/*.ipynb", "MyIA.AI.Notebooks/**/README.md", "docs/**/*.md")
EXCLUDE_PARTS = {".ipynb_checkpoints", "_archive", "_archives", ".lake", "node_modules", ".git"}

# Decks (#15867). A deck cites its notebooks as `[Basename](../../MyIA.AI.Notebooks/...)`
# -- the label IS the basename, so a rename that updates the href and leaves the
# label behind is exactly the #13645 defect this organ exists for. Deck-only
# scope: `slides/**/*.md` would pull in the `analysis/` trees and the `.marp.md`
# siblings sourced from a different pipeline (see `scripts/check_docs_links.py`
# DECK_DIR for the measured cost of the wider scope).
DECK_DIR = "slides"
DECK_GLOB = "slides/**/slides.md"

# [texte](cible) -- cible non-http, non-ancre
LINK_RE = re.compile(r"\[([^\]\n]{1,200})\]\(([^)\s]+?\.ipynb)(?:#[^)\s]*)?\)", re.I)
# <Prefixe>-<num><lettre?>- : la convention du depot (le tiret precede le titre)
ID_IN_NAME_RE = re.compile(r"^(?P<pre>.+?)[-_](?P<num>\d{1,3})(?P<let>[a-z])?[-_]", re.I)
# <famille>-<num><lettre?> : identifiant cite DANS un libelle, quelle que soit
# la famille (#23684). La famille n'est pas ancree a celle de la cible : c'est
# ce qui rend visible un libelle qui nomme une AUTRE famille.
ID_IN_LABEL_RE = re.compile(
    r"\b(?P<fam>[A-Za-z][A-Za-z0-9]*(?:[._][A-Za-z0-9]+)*)[-_](?P<num>\d{1,3})(?P<let>[a-z])?\b",
    re.I,
)
# (c) #33251 : l'ancienne numeration decimale des carnets (`2.5b-`, `3.0-`).
# ID_IN_LABEL_RE exige une famille commencant par une lettre : ces libelles
# etaient donc invisibles. Borne au motif de l'issue
# `<n>.<n><lettre ?>-<Mot>-<Mot>` (majuscule apres le tiret, d'ou l'absence de
# re.I sur les mots) : une version (`1.2.3`), une date (`2024-01`) ou un titre
# d'un seul mot ne portent pas ce motif. La cible est de toute facon deja
# filtree par LINK_RE (`.ipynb`) puis par target_id (un `-NN[l]-` dans le nom).
OLD_ID_IN_LABEL_RE = re.compile(
    r"\b(?P<oid>\d{1,3}\.\d{1,3}[a-zA-Z]?)-(?P<w1>[A-Z][A-Za-z]*)-(?P<w2>[A-Z][A-Za-z]*)"
)

# --- #31857 : deux bornes pour le chemin « meme famille » ------------------
#
# (a) CONCORDANCE -- le libelle designe la CIBLE par sa forme heritee
#     (« 04-5b » pour « Video-04-5b-… ») : les autres identifiants du
#     libelle sont alors de la glose, pas un desaccord. La borne est etroite
#     et mesuree : la chaine doit OUVRIR le libelle et comporter au moins
#     deux rangs -- c'est l'identite legacy d'un carnet. Un rang seul (« 01 »)
#     est partage par plusieurs series et ne designe rien.
# (b) NOMS DE PRODUITS -- une citation « famille-NN » qui fait partie d'une
#     expression complete (« MiniMax video-01 ») n'est pas une citation de
#     carnet : c'est le nom d'un modele. Liste courte, tenue a la main, comme
#     la forme (b) de #31857 ; l'ancrage sur l'expression ENTIERE laisse le
#     jeton nu (« Video-01 », groupe de la serie) disponible comme citation.
LEGACY_CHAIN_RE = re.compile(r"^\s*(\d{1,3}[a-z]?(?:[-_]\d{1,3}[a-z]?)+)", re.I)
ORDINAL_PART_RE = re.compile(r"\d{1,3}[a-z]?", re.I)
PRODUCT_PHRASES = ("minimax video-01",)


def target_id(filename: str):
    """(prefixe, numero, lettre) depuis un nom de fichier notebook, ou None."""
    m = ID_IN_NAME_RE.match(Path(filename).name)
    if not m:
        return None
    return (m.group("pre").lower(), int(m.group("num")), (m.group("let") or "").lower())


def ordinal_chain(filename: str):
    """Chaine ordinale d'un nom de carnet : `['04', '5b']` pour `Video-04-5b-…`.

    Les rangs sont pris dans le nom jusqu'au premier segment non ordinal. Le
    nom renomme `Video-04-5b-…` et le nom herite `04-5b-…` portent la meme
    chaine : c'est ce qui permet de reconnaitre le second dans un libelle.
    """
    chain = []
    for part in re.split(r"[-_]", Path(filename).stem):
        if ORDINAL_PART_RE.fullmatch(part):
            chain.append(part.lower())
        elif chain:
            break
    return chain


def leading_legacy_chain(label: str):
    """Chaine ordinale qui OUVRE le libelle, ou `[]` (#31857 (a))."""
    m = LEGACY_CHAIN_RE.match(label)
    if not m:
        return []
    return [x.lower() for x in re.split(r"[-_]", m.group(1)) if x]


def mask_product_phrases(text: str) -> str:
    """Neutralise les expressions de nom de produit (#31857 (b)).

    Le remplacement conserve la longueur et la position : un motif
    d'identifiant ne peut plus s'apparier, ni en traversant le masque.
    """
    out = text
    for phrase in PRODUCT_PHRASES:
        out = re.sub(re.escape(phrase), lambda m: " " * len(m.group(0)), out, flags=re.I)
    return out


def labels_in_text(text: str, families=None):
    """Identifiants `famille-NN[l]` cites dans le libelle.

    `families=None` n'impose aucune restriction (self-test, mesure) ; sinon seuls
    les prefixes presents dans le corpus sont retenus (#23684). La restriction
    n'est pas cosmetique : sans elle, une date (`2024-01`), une version ou un
    numero d'issue ressemblant a un identifiant entreraient dans la comparaison.

    Les expressions de nom de produit sont neutralisees avant la lecture (#31857) :
    « MiniMax video-01 » est un modele, pas une citation de carnet.
    """
    out = []
    for fam, n, l in ID_IN_LABEL_RE.findall(mask_product_phrases(text)):
        fam = fam.lower()
        if families is not None and fam not in families:
            continue
        out.append((fam, int(n), (l or "").lower()))
    return out


# Decoration de tete toleree devant un identifiant de libelle (nav, gras, citation).
LEAD_STRIP = " \t\r\n*_`\"'«»()[]|#>~-–—:,.←→↑↓<>/\\"


def leading_label_id(text: str, families=None):
    """Identifiant qui OUVRE le libelle, ou None (#23684).

    Le reclass se lit en tete : `<famille>-<NN>` puis un separateur puis le
    titre. Chercher l'identifiant n'importe ou dans le libelle ramene la
    prose -- une glose `(Qwen3.5-0.8B)`, un standard `(Solidity ERC-20)`, un
    nom de modele `Z-Image (Lumina-2)` -- et rougit 87 fois a tort sur le
    corpus mesure le 2026-11-06. La tete seule separe la citation d'identifiant
    du vocabulaire du domaine.

    Les expressions de nom de produit sont neutralisees avant la lecture
    (#31857) : « MiniMax video-01 » ne peut pas ouvrir un libelle.
    """
    s = mask_product_phrases(text).lstrip(LEAD_STRIP)
    m = ID_IN_LABEL_RE.match(s)
    if not m:
        return None
    fam = m.group("fam").lower()
    if families is not None and fam not in families:
        return None
    return (fam, int(m.group("num")), (m.group("let") or "").lower())


def leading_old_id(text: str):
    """Ancien identifiant decimal qui OUVRE le libelle, ou `None` (#33251).

    L'ancienne convention numerotait les carnets `<serie>.<item><lettre>`
    (`2.5b-Calibration-Probabilites`). `ID_IN_LABEL_RE` exige une famille
    commencant par une lettre : ces libelles etaient invisibles. La borne est
    le motif de l'issue -- `<n>.<n><lettre ?>-<Mot>-<Mot>` (majuscule apres le
    tiret) : une version (`1.2.3`), une date (`2024-01`) ou un titre d'un seul
    mot ne portent pas ce motif. Les expressions de produit sont neutralisees
    avant la lecture (#31857), comme aux deux autres entrees.
    """
    s = mask_product_phrases(text).lstrip(LEAD_STRIP)
    m = OLD_ID_IN_LABEL_RE.match(s)
    return m.group("oid").lower() if m else None


def check_text(source: str, path: str, families=None):
    out = []
    for label, target in LINK_RE.findall(source):
        tid = target_id(target)
        if not tid:
            continue
        prefix, tnum, tlet = tid
        # (a) concordance (#31857) : le libelle ouvre sur l'identite heritee
        # de la cible -> il la designe, et les autres identifiants du libelle
        # sont de la glose. Borne etroite : deux rangs au moins (l'identite
        # legacy d'un carnet), une chaine, et elle en tete.
        chain = ordinal_chain(target)
        if len(chain) >= 2 and leading_legacy_chain(label) == chain:
            continue
        # (c) #33251 : libelle a l'ancienne numeration decimale (`2.5b-`) vers
        # une cible de la convention nouvelle -- le href a suivi le renommage,
        # le libelle est resté a l'ancien nom (le defaut #13645). La cible a
        # deja un identifiant (sinon `target_id` aurait rendu None plus haut).
        old = leading_old_id(label)
        if old:
            out.append({
                "file": path,
                "label": label.strip()[:80],
                "target": target,
                "says": old,
                "points_to": f"{prefix}-{tnum}{tlet}",
            })
            continue
        lead = leading_label_id(label, families)
        for lfam, lnum, llet in labels_in_text(label, families):
            # Famille de la cible : comportement inchange (toute position).
            # Autre famille (#23684) : seule la tete du libelle compte, sinon
            # le vocabulaire du domaine rentre dans la comparaison.
            if lfam != prefix and (lfam, lnum, llet) != lead:
                continue
            if (lnum, llet) != (tnum, tlet):
                out.append({
                    "file": path,
                    "label": label.strip()[:80],
                    "target": target,
                    "says": f"{lfam}-{lnum}{llet}",
                    "points_to": f"{prefix}-{tnum}{tlet}",
                })
                break
    return out


def _record_walk_error(root: Path, unreadable: list, exc: OSError) -> None:
    """Rappel ``onerror`` de ``os.walk`` : un dossier illisible est consigné, pas fatal."""
    where = getattr(exc, "filename", None)
    try:
        shown = Path(os.path.relpath(where, root)).as_posix()
    except (TypeError, ValueError):
        shown = str(where)
    unreadable.append({"path": shown, "error": str(exc)})


def _glob_surviving(root: Path, pattern: str, unreadable: list):
    """Rend les fichiers de ``root`` que ``pattern`` désigne, comme ``Path.glob``.

    Pourquoi ne pas appeler ``Path.glob`` (mesure du 2026-12-19, Windows,
    Python 3.11, #32974). Avant de rendre un chemin, l'itérateur de ``Path.glob``
    le sonde par ``os.stat`` ; sur un chemin que le système refuse
    (`WinError 1920`, un fichier sous `.lake/packages/batteries/docs/`), il lève
    `OSError` de lui-même, depuis l'intérieur du ``for`` de l'appelant. La
    protection de `is_file()` n'est jamais atteinte et le balayage entier meurt :
    `rc=1` sans verdict, le symptôme fondateur, par une autre porte.

    `os.walk` ne lit que des noms et remet chaque erreur de parcours à
    ``onerror`` : le balayage reprend après le dossier refusé, et ce dossier est
    consigné dans ``unreadable``.

    Portée : celle de ``Path.glob`` pour les motifs de cet organe. Le préfixe
    littéral du motif est la racine du balayage ; `**/` désigne zéro répertoire
    ou plus. Fichiers seulement. Les dossiers de `EXCLUDE_PARTS` ne sont pas
    descendus : leur contenu était de toute façon écarté par le filtre. Une
    racine absente est une portée vide, sans erreur, comme sous `Path.glob`.
    """
    parts = pattern.split("/")
    literal = 0
    while literal < len(parts) and not any(ch in parts[literal] for ch in "*?["):
        literal += 1
    if literal == len(parts):
        yield root.joinpath(*parts)
        return
    start = root.joinpath(*parts[:literal])
    try:
        if not start.is_dir():
            return
    except OSError as exc:
        _record_walk_error(root, unreadable, exc)
        return
    candidates = [pattern]
    if parts[literal] == "**":
        candidates.append("/".join(parts[:literal] + parts[literal + 1:]))

    def on_error(exc: OSError) -> None:
        _record_walk_error(root, unreadable, exc)

    for dirpath, dirnames, filenames in os.walk(start, onerror=on_error):
        dirnames[:] = [name for name in dirnames if name not in EXCLUDE_PARTS]
        for name in filenames:
            path = Path(dirpath, name)
            shown = Path(os.path.relpath(path, root)).as_posix()
            if any(fnmatch.fnmatch(shown, candidate) for candidate in candidates):
                yield path


def corpus_families(root: Path, unreadable: list | None = None) -> set:
    """Préfixes de famille présents dans le corpus de notebooks (#23684)."""
    fams = set()
    for p in _glob_surviving(root, "MyIA.AI.Notebooks/**/*.ipynb",
                             unreadable if unreadable is not None else []):
        tid = target_id(p.name)
        if tid:
            fams.add(tid[0])
    return fams


def cell_sources(nb_path: Path):
    try:
        nb = json.loads(nb_path.read_text(encoding="utf-8"))
    except Exception:
        return
    for cell in nb.get("cells", []):
        if cell.get("cell_type") == "markdown":
            src = cell.get("source", "")
            yield "".join(src) if isinstance(src, list) else src


def iter_scan_files(root: Path, globs, unreadable: list):
    """Rend les fichiers a scanner. Un chemin illisible est consigne, jamais fatal.

    Pourquoi cette fonction existe (mesure du 2026-10-26, Windows). Le balayage
    testait `p.is_file()` **avant** `EXCLUDE_PARTS` : un chemin que la portee
    exclut -- `MyIA.AI.Notebooks/.../erc20_lean/.lake/packages/batteries/docs/
    README.md` -- levait `OSError: [WinError 1920]` et tuait la boucle entiere.
    L'organe rendait alors `rc=1` **sans aucun verdict** : indiscernable, pour
    une lane qui le lance avant de committer, d'un desaccord trouve par `--fail`.
    Un gate qui ne peut pas conclure n'est pas un gate.

    Deux corrections, dans cet ordre : l'exclusion est evaluee d'abord (elle est
    purement lexicale, donc gratuite, et elle evite de toucher un arbre qu'on
    n'a pas a lire), puis `is_file()` est protege. Un chemin illisible est
    **rendu a l'appelant** (`unreadable`), qui l'affiche : le silence sur une
    portee non lue serait un faux vert de plus (#15867).

    Mesure du 2026-12-19 (#32974) : ces deux corrections ne couvraient pas
    l'erreur levée **par l'itérateur de ``Path.glob`` lui-même**, avant qu'un
    chemin ne parvienne jusqu'au filtre. Le parcours passe donc par
    `_glob_surviving` ; les deux corrections restent, pour un fichier que seul
    `is_file()` refuse.
    """
    seen = set()
    for glob in globs:
        for p in _glob_surviving(root, glob, unreadable):
            if p in seen or EXCLUDE_PARTS & set(p.parts):
                continue
            try:
                if not p.is_file():
                    continue
            except OSError as exc:
                unreadable.append({
                    "path": p.relative_to(root).as_posix(),
                    "error": str(exc),
                })
                continue
            seen.add(p)
            yield p


# Univers de familles fige pour le self-test : il doit rendre le meme verdict
# quelle que soit la machine, y compris sur un corpus partiel (#23684).
SELF_TEST_FAMILIES = {"ict", "lean", "gametheory", "search", "dynamics", "analyse", "pt", "video"}

SELF_TEST_CASES = [
    # (source, nb_findings_attendus, intitule)
    ("L'erreur du premier Cech affine ([ICT-15d](../../MyIA.AI.Notebooks/IIT/ICT-Series/ICT-11-Capstone-PhiFK/ICT-15j-NerveDiscriminant-Python.ipynb)) "
     "ne se corrige pas...", 1, "#13645 verbatim -- doit ROUGIR"),
    ("[ICT-15j](../../MyIA.AI.Notebooks/IIT/ICT-Series/ICT-11-Capstone-PhiFK/ICT-15j-NerveDiscriminant-Python.ipynb)", 0, "libelle exact -- doit passer"),
    ("[le notebook sur le nerf](../../MyIA.AI.Notebooks/IIT/ICT-Series/ICT-11-Capstone-PhiFK/ICT-15j-NerveDiscriminant-Python.ipynb)", 0, "libelle en prose -- doit passer"),
    ("[ICT-15j -- Nerve Discriminant](../../MyIA.AI.Notebooks/IIT/ICT-Series/ICT-11-Capstone-PhiFK/ICT-15j-NerveDiscriminant-Python.ipynb)", 0, "libelle titre complet -- doit passer"),
    ("[Lean-16](../Lean/Lean-16e-Something.ipynb)", 1, "lettre perdue au libelle -- doit ROUGIR"),
    ("[GameTheory-03e](GameTheory-03e-Chambers.ipynb)", 0, "accretion coherente -- doit passer"),
    ("[voir Search-9](Search-11c-Advanced.ipynb)", 1, "numero different -- doit ROUGIR"),
    # #23684 -- le predicat comparait le libelle a la famille de la CIBLE, donc un
    # libelle nommant une AUTRE famille n'etait jamais lu (0 finding, quel que
    # soit l'ordinal affiche).
    ("[GameTheory-6c](../IIT/Dynamics/Dynamics-01-Bifurcations.ipynb)", 1,
     "#23684 controle POSITIF : famille differente + ordinal different -- doit ROUGIR"),
    ("[PT-06b](../Analyse/ANALYSE-06b-Etude.ipynb)", 0,
     "#23684 controle NEGATIF : famille differente + ordinal CORRECT -- doit passer"),
    ("[ANALYSE-06](../Analyse/ANALYSE-06b-Etude.ipynb)", 1,
     "#23684 meme famille, lettre perdue -- doit ROUGIR"),
    # #31857 -- le renommage de serie a fait du nom de famille un mot courant
    # (`video`), et le nom de modele `MiniMax video-01` a ete lu comme un
    # ordinal de carnet. Deux faux positifs mesures sur le corpus renomme.
    ("[MiniMax video-01 (v1) — Service cloud generation video]"
     "(Video-04-5b-Video-Cloud-API-v1-Python.ipynb)", 0,
     "#31857 nom de modele -- doit passer"),
    ("[04-5b MiniMax video-01 v1 >>](Video-04-5b-Video-Cloud-API-v1-Python.ipynb)", 0,
     "#31857 identite heritee -- doit passer"),
    ("[Video-01](Video-04-5b-Video-Cloud-API-v1-Python.ipynb)", 1,
     "#31857 jeton nu -- doit ROUGIR"),
    ("[04-5b Video-01](Video-04-2-Workflows-Python.ipynb)", 1,
     "#31857 concordance non exacte -- doit ROUGIR"),
    # #33251 -- l'ancienne numeration decimale (`2.5b-`) etait invisible :
    # ID_IN_LABEL_RE exige une famille a lettre. Libelle ancien vers cible
    # renommee -> desaccord ; la version a trois segments ne doit pas passer.
    ("[2.5b-Calibration-Probabilites →](MLC-05b-Calibration-Probabilites-Python.ipynb)", 1,
     "#33251 ancienne numeration decimale -- doit ROUGIR"),
    ("[1.2.3-Stable](../../MyIA.AI.Notebooks/IIT/ICT-Series/ICT-11-Capstone-PhiFK/ICT-15j-NerveDiscriminant-Python.ipynb)", 0,
     "#33251 version a trois segments -- doit passer"),
    ("[2.5-Stable](../../MyIA.AI.Notebooks/IIT/ICT-Series/ICT-11-Capstone-PhiFK/ICT-15j-NerveDiscriminant-Python.ipynb)", 0,
     "#33251 version et titre d'un mot -- doit passer"),
    ("[2.5-release-notes](../../MyIA.AI.Notebooks/IIT/ICT-Series/ICT-11-Capstone-PhiFK/ICT-15j-NerveDiscriminant-Python.ipynb)", 0,
     "#33251 version et titre en minuscules -- doit passer"),
]


def self_test() -> int:
    ok = True
    for src, expected, title in SELF_TEST_CASES:
        got = len(check_text(src, "<self-test>", SELF_TEST_FAMILIES))
        status = "OK " if got == expected else "ECHEC"
        if got != expected:
            ok = False
        print(f"  [{status}] attendu={expected} obtenu={got}  {title}")
    print("\nself-test:", "PASS" if ok else "FAIL")
    return 0 if ok else 1


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--json", action="store_true", help="sortie machine")
    ap.add_argument("--fail", action="store_true", help="sortie 1 si au moins un desaccord")
    ap.add_argument("--self-test", action="store_true", help="controle positif (#13645) et negatifs")
    args = ap.parse_args()

    if args.self_test:
        return self_test()

    unreadable: list = []
    families = corpus_families(REPO_ROOT, unreadable)

    findings, scanned = [], 0
    for p in iter_scan_files(REPO_ROOT, SCAN_GLOBS + (DECK_GLOB,), unreadable):
        scanned += 1
        rel = p.relative_to(REPO_ROOT).as_posix()
        if p.suffix == ".ipynb":
            for src in cell_sources(p):
                findings += check_text(src, rel, families)
        else:
            try:
                findings += check_text(p.read_text(encoding="utf-8"), rel, families)
            except Exception:
                pass

    # Anti-silent-scan (#15867): `slides/` present but matching no deck would
    # render "0 desaccord" indistinguishable from a scope that scanned nothing.
    if (REPO_ROOT / DECK_DIR).is_dir() and not any(
        (REPO_ROOT / DECK_DIR).rglob("slides.md")
    ):
        print(f"ERREUR : {DECK_DIR}/ existe mais aucun {DECK_DIR}/**/slides.md "
              f"trouve -- refus de rendre un scan propre depuis une portee vide "
              f"(#15867).", file=sys.stderr)
        return 2

    # Un chemin illisible est signale, jamais tu : le scan a une portee non lue,
    # et le taire rendrait le verdict plus propre qu'il ne l'est. Il ne rougit
    # pas pour autant -- ce n'est pas un desaccord, et rc=1 y est deja pris par
    # `--fail` (c'est precisement la collision qui rendait le crash illisible).
    for u in unreadable[:20]:
        print(f"AVERTISSEMENT : chemin illisible, ignore -- {u['path']} ({u['error']})",
              file=sys.stderr)
    if len(unreadable) > 20:
        print(f"AVERTISSEMENT : {len(unreadable) - 20} autre(s) chemin(s) illisible(s) "
              f"non detailles -- relancer avec --json pour la liste complete.",
              file=sys.stderr)

    if args.json:
        print(json.dumps({"scanned": scanned, "unreadable": unreadable, "findings": findings},
                         indent=2, ensure_ascii=False))
    else:
        print(f"Fichiers scannes : {scanned}")
        if unreadable:
            print(f"Chemins illisibles (ignores) : {len(unreadable)}")
        print(f"Desaccords libelle/cible : {len(findings)}\n")
        for f in findings:
            print(f"  {f['file']}")
            print(f"    libelle dit  : {f['says']}   ([{f['label']}])")
            print(f"    cible pointe : {f['points_to']}   ({f['target']})")
    return 1 if (args.fail and findings) else 0


if __name__ == "__main__":
    sys.exit(main())
