#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Renommage canonique d'une serie de notebooks (#17784, chantier A de #16231).

PRINCIPE -- organe d'abord : les gardes existants DETECTENT les liens casses
apres coup (`check_duplicate_notebook_index`, `check_notebook_navlinks`,
`check_link_label_agreement`, `check_twin_parity`, `check_kernel_suffix_canon`),
aucun ne FAIT le renommage. Chaque tranche refaisait donc son balayage a la
main, avec la meme classe de defauts a chaque fois (tableau d'ouverture de
#17784). Cet outil fait le renommage en une commande, dans l'ordre qui garde
les gardes verts.

GRAMMAIRE (arbitrage mainteneur 25/09, #16231 c.5829840595) :

    <Prefixe>-<NN><lettre?>-<Titre>[-Part<N>]-<Noyau>[_<langue>].ipynb
    Noyau : Python | CSharp | Lean | Lean-Python

- le suffixe de noyau est TOUJOURS present et TOUJOURS en dernier ;
- le titre ne repete ni le prefixe ni le noyau (infixe redondant retire) ;
- `-Native`, `-Lean-Native`, `-Lean-Companion`, `-Companion` resorbes ;
- un numero ou une lettre ne se propose JAMAIS : la renumerotation reste un acte
  pedagogique (notebook-accretion-numbering). L'outil ne touche qu'au padding
  du numero, au suffixe de noyau et a la redondance du titre.

INVARIANTS DURS -- les defauts du tableau d'ouverture sont des regressions de
ces invariants, pas des details :

  I1  edition AU TEXTE, jamais par re-serialisation JSON : les remplacements
      sont des sous-chaines du fichier tel qu'il est ecrit ; hors ces
      sous-chaines le fichier reste identique OCTET PAR OCTET. C'est par un
      json.load/json.dump qu'une cellule ancienne est revenue en #17363.
      Garde verifiee APRES la passe : re-parse + comparaison structurelle.
  I2  cellules de code : JAMAIS reecrites -- listees, avec la re-execution C.2
      qu'elles demandent. Fail-closed : si un fichier melange referents
      reescrivables et referents en cellule de code, le fichier ENTIER est
      refuse et liste (jamais de remplacement partiel au petit bonheur).
  I3  sorties commitees : JAMAIS touchees (secrets-hygiene regle 6) -- listees.
  I4  historique, catalogue, fixtures declarees : exclus par listes explicites.
  I5  dry-run par defaut ; `--apply` explicite.
  I6  deux commits : 1 = `git mv` seuls, 2 = referents (une PR = un sujet).
      Un renommage de casse seule passe par un nom-relais, et le commit 1 ne
      nomme pas ses chemins (git refuse un pathspec des que l'index porte une
      variante de casse -- #19159).

CSV DE TRADUCTION (#16231) : un CSV du pipeline de traduction (schema T1,
`translations/**/*.csv`) porte le hash de chaque texte qu'il detient. Le
renommage d'un carnet cite dans `text_<lang>` reecrit ce texte ; les colonnes
de hash invalidees par cette reecriture sont rafraichies dans la meme passe
(`_refresh_translation_hashes`), et rien d'autre : un chemin reecrit dans
`notebook` ne touche a aucun hash, une ligne non reecrite reste identique
octet par octet.

BASELINE DE DENSITE (#32047) : en `--apply`, les cles renommees sont deplacees
dans `pedagogy_density_baseline.json` (ou son fragment proprietaire) via
`pedagogy_density.py --update-baseline --move-key OLD NEW` : valeur conservee
telle quelle, aucune re-mesure, ordre canonique et fins de ligne du fichier
inchanges. Les surfaces `.qmd` sont balayees ; les fixtures et exemples declares
non referents vivent dans `FIXTURES_DECLARED` (liste fermee).

HOOKS PRE-COMMIT : les commits de l'outil passent par les hooks du depot. Un
hook qui CORRIGE un fichier indexe (fix-hr-separator sur un carnet renomme) ou
qui REFUSE un fichier entier (check-subprocess-encoding sur un script dont un
chemin est reecrit) fait echouer le commit 1 ou 2 au milieu de --apply (tranche
socle Lean, #17545). Avant --apply : `python -m pre_commit run --files <carnets
de la table + referents du dry-run>`, et committer ses corrections a part.

USAGE
-----
    python scripts/notebook_tools/rename_notebooks.py --propose MyIA.AI.Notebooks/SymbolicAI/Lean
    python scripts/notebook_tools/rename_notebooks.py --mapping table.tsv            (dry-run)
    python scripts/notebook_tools/rename_notebooks.py --mapping table.tsv --apply
    python scripts/notebook_tools/rename_notebooks.py --mapping issue:16231#5788043716
    python scripts/notebook_tools/rename_notebooks.py --rebase-helper [--apply]

Sortie : 0 = plan/execution completes ; 1 = refus (collision, fichier absent,
surfaces melangees) ; 2 = erreur d'invocation.
"""
from __future__ import annotations

import argparse
import csv
import datetime
import importlib.util
import io
import json
import os
import posixpath
import re
import subprocess
import sys
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

_here = str(Path(__file__).resolve().parent)
if _here not in sys.path:
    sys.path.insert(0, _here)

import rename_ledger_io  # noqa: E402  (registre partage, #30717)

# #31801 / c0337 : le filtre de serie --prefix lit le prefixe (y compris les
# prefixees a tiret, QC-Py, Argumentation-Obs) par le canon partage.
# #31973 : `STEM_RE` et `naming_canon.SERIES_NUM_RE` jugent la meme grammaire
# de prefixe -- ils lisent le MEME fragment, jamais une copie.
from naming_canon import SERIES_NUM_RE, SERIES_PREFIX_PATTERN  # noqa: E402

LEDGER_RELPATH = rename_ledger_io.FROZEN_RELPATH
LEDGER_DIR_RELPATH = rename_ledger_io.DIR_RELPATH

# ---------------------------------------------------------------------------
# Grammaire
# ---------------------------------------------------------------------------

# Familles de noyaux -> suffixe canonique. Les noms effectivement presents dans
# l'arbre (mesure naming_canon/check_kernel_suffix_canon). Un kernelspec absent
# de la table tombe en `A TRANCHER`, jamais devine en silence.
# `dia-tts` : environnement PYTHON d'un carnet de l'arbre
# (`Audio-02-08-Expressive-TTS-Python`, kernelspec
# `{"display_name": "Python (dia-tts)", "language": "python", "name": "dia-tts"}`),
# arbitrage #31009 (voie 2). Sans cette entree, `kernel_to_suffix` renvoie None
# et le carnet reste « A TRANCHER — noyau hors table » : le renommage canonique
# ne se decide pas, et la garde de coherence ne le controle pas.
# `gsplat310` : meme cas, serie `GenAI/3D` (#31805). Deux carnets portent le
# kernelspec `{"display_name": "Python 3.10 (gsplat)", "language": "python",
# "name": "gsplat310"}`, `language_info.name = python`, version 3.10.22. Le
# noyau est deja classe python par `inventory_names_classify.KERNEL_LOCAL` et
# documente dans `docs/reference/kernels-runtime.md`.
PYTHON_KERNELS = {"python3", "python3-wsl", "python3-coursia2", "python3-lean",
                  "coursia-ml-training", "conda-torch", "pyphi", "global-3.13",
                  "pycharm", "dia-tts", "gsplat310"}
CSHARP_KERNELS = {".net-csharp"}
LEAN_KERNELS = {"lean4", "lean4-wsl", "lean4-wsl-conway", "lean4-wsl-groth16200",
                "lean4-wsl-perc"}
# Le noyau RUST est un noyau de carnet comme les autres : le canon partage
# leDeclare deja (`naming_canon.KERNEL_LANG_SUFFIXES` porte "-rust",
# `check_kernel_suffix_canon.KERNEL_CANONICAL["rust"] = "Rust"`). Le pilote etait
# le dernier endroit a l'ignorer : ses 64 carnets tombaient en "noyau hors
# table" (mesure 24/11 : 64 `metadata.kernelspec.name == "rust"` dans l'arbre).
RUST_KERNELS = {"rust"}

# Queue de titre legacy a resorber quand le noyau est Lean/Lean-Python, au
# profit du suffixe canonique. Ordre : plus long d'abord, resorption repetee.
LEAN_LEGACY_TAILS = ("-lean-native", "-lean-companion", "-native", "-companion", "-lean")

# Temoin qu'un notebook Python PILOTE reellement Lean (suffixe -Lean-Python) :
# appel subprocess d'un binaire lake/lean, wrapper dedie, ou pont LeanDojo/REPL.
LEAN_DRIVE_RES = (
    re.compile(r'subprocess\.\w+\([^)]*["\'](?:lake|lean)["\']', re.S),
    re.compile(r'\brun_lake\s*\('),
    re.compile(r'\bfrom\s+lean_dojo\b|\blean_dojo\b|LeanDojo\.'),
    re.compile(r'lean4_repl|LeanREPL|repl_mode', re.I),
    # Appel lake/lean DANS une chaine de commande (f-string incluse) : le
    # pilotage reel est souvent indirect -- `run_wsl(f"cd {dir} && lake build
    # X")` passe le binaire dans une variable, seul le litteral temoigne
    # (mesure ai-01 : Tweety-02d/3b/5d/5e invisibles aux quatre motifs ci-dessus).
    re.compile(r'["\'][^"\']*\blake\s+(?:build|env|exe|check)\b', re.S),
    re.compile(r'["\'][^"\']*\blean\s+--run\b', re.S),
)

# Un nom qui porte une de ces queues pretend piloter Lean ; sous noyau Python
# SANS preuve citee, la cible ne se devine pas (review #17801 point 2).
# `-lean-python` en fait partie : c'est le suffixe que l'outil produit LUI-MEME
# quand la preuve existe, donc un nom qui le porte sans preuve revendique autant
# qu'un `-Lean` -- et le retrait en point fixe (#19157) le ferait disparaitre en
# silence au profit de `-Python`.
LEAN_CLAIM_TAILS = LEAN_LEGACY_TAILS + ("-lean-python",)

# Exclusions EXPLICITES (I4) : jamais devinees par heuristique.
EXCLUDED_BASENAMES = {"research.ipynb"}
EXCLUDED_DIR_PARTS = {"_archive", ".lake", "student", "results", "__pycache__",
                      "node_modules", "_peters"}
EXCLUDED_NAME_SUFFIXES = ("_output.ipynb",)
# Chemins dont l'HISTOIRE cite des noms par nature (ledgers, archives) : la
# reecriture y fabriquerait du revisionnisme de registre.
# `docs/transients` : rapports DATE et FIGES (chacun porte sa date et la
# mention « fige » en tete). Ils citent les noms de carnets tels qu'ils
# s'appelaient le jour de l'audit : les reecrire daterait l'audit d'un nom
# qui n'existait pas encore. Mesure 07/12 (#31009) : le rapport
# `2026-08-13-10678-interp-positioning-audit.md` cite le nom que le carnet
# portait AU JOUR DE L'AUDIT -- le nom cite est un fait d'aout, pas une
# reference a tenir a jour.
HISTORY_DIR_MARKERS = ("docs/archive", "docs/ledgers", "scripts/results",
                       "docs/reference/rename-ledger.d", "docs/transients",
                       "_archive", ".lake", ".git")
CATALOG_BASENAME_PREFIX = "COURSE_CATALOG.generated"

# Fixtures a nom volontairement NON reecrit : liste DECLAREE (chemins relatifs
# au depot), remplie par chaque tranche pour ses propres series.
FIXTURES_DECLARED: tuple[str, ...] = (
    # Cas fondateur de l'organe output-collapse (#15209) : --self-test relit le
    # carnet par `git show 6b327a9bf:<chemin>` -- a ces SHA il ne porte que son
    # ANCIEN nom. Le reecrire casse le self-test qui garde le job CI.
    "scripts/notebook_tools/check_output_collapse.py",
    ".github/workflows/notebook-output-collapse-ratchet.yml",
    # Citations d'incidents fondateurs epinglees a des SHA (#15209, #15862,
    # #16097...) : le nom cite est celui d'alors.
    ".claude/rules/pr-review-discipline.md",
    # Recensement date (Date run 2026-08-08) : les chemins y sont les
    # identifiants d'epoque du scan -- un second passage Q171 les a restaures
    # a la main (4329707b92), la declaration evite le troisieme.
    "docs/reference/quant-prose-census.md",
    # Attestation de parite historique (#25461) : l'entree known_differences
    # documente le renvoi tel qu'il s'appelait alors -- elle reste telle
    # quelle (le renvoi pointe le README du dossier, pas le carnet). Le
    # chemin suit la fiche dans l'arborescence miroir (#31742).
    "scripts/notebook_tools/twin_pairs.d/Search/Part1-Foundations/search-02b-networkx.yaml",
    # #31009 : les DEUX fichiers de test de cette vague citent l'ancien nom
    # comme ENTREE du test -- `canonical_target("Audio-02-8-...ipynb")` doit
    # rester l'ancien nom, sinon le test verifie la cible au lieu de la
    # regle. Le reecrire invaliderait le test qui le couvre.
    "scripts/notebook_tools/tests/test_rename_notebooks.py",
    "scripts/tests/test_check_kernel_suffix_canon.py",
    # #27170 : echantillon VERBATIM d'un lot de commentaires reels de l'API
    # (14 issues). Un `[CLAIMED] ... -- paths:` d'aout 2026 y cite le nom que
    # portait le carnet CE JOUR-LA : le commentaire sur GitHub reste tel quel,
    # la fixture doit le mirer, pas le moderniser -- la reecrire faisait
    # diverger l'echantillon de la source qu'il sert a tester.
    "scripts/tests/fixtures/claim_grammar/batch.json",
    # Citation d'incident dans une docstring (#15917, fonction
    # `_keys_lost_by_rename`) : le nom d'arrivee y est celui du renommage
    # d'alors -- le reecrire a une vague ulterieuse date l'incident d'un nom
    # qui n'existait pas encore (#29328).
    "scripts/notebook_tools/pedagogy_density.py",
    # #28195 : ce corpus rejoue des corps d'issue DATES, dont un recensement
    # qui cite les carnets par leur nom d'alors en se declarant « verbatim »
    # sur un sha de `main`. Le reecrire rendrait la citation fausse -- c'est
    # l'entree du test, pas une reference a tenir a jour.
    "scripts/tests/fixtures/requalification/corpus.json",
    # #31805 (tranche GenAI/Video) : instantane de PRs FERMEES, corps et listes
    # de fichiers cites verbatim a leur date. Les chemins y sont des faits
    # d'alors ; les reecrire fabriquerait une PR qui n'a jamais porte ce nom.
    "scripts/ci/tests/fixtures/list_closed_unmerged_prs_snapshot.json",
    # #32047 : fixtures et exemples dont l'ANCIEN nom est le SUJET du test ou
    # de la docstring. Les reecrire pendant #27170 a casse 5 tests (fixtures,
    # table d'auto-tests, exemple de docstring). La liste fermee reste le
    # mecanisme (I4) ; ces quatre surfaces sont declarees non-referentes.
    "scripts/notebook_tools/tests/test_inventory_names_strict.py",
    "scripts/notebook_tools/tests/test_check_lib_versions.py",
    "scripts/notebook_tools/naming_canon.py",
    "scripts/notebook_tools/check_duplicate_notebook_index.py",
)

# #31973 : le prefixe est la SEQUENCE de tokens a tiret du canon partage
# (`QC-Py`, `QC-Py-Cloud`, `Argumentation-Obs` : 79 carnets, #31801), pas un
# token unique. Un token qui ouvre par un CHIFFRE n'en fait pas partie, donc
# `Audio-04-01-Titre` reste `prefix=Audio, num=04`. Mesure #31813 (tranche
# QuantConnect/Python) : le token unique refusait les 70 cibles QC-Py, les
# annoncait « hors grammaire de serie » et promettait un second renommage.
STEM_RE = re.compile(
    r"^(?P<prefix>" + SERIES_PREFIX_PATTERN + r")-"
    r"(?P<num>\d+)(?P<accr>[a-z]?)(?P<sep>[-_])(?P<title>.+)$")

# Nom d'un fichier d'attestation du registre twin (#14911) : ordinal (1 a 4
# chiffres) suivi d'une date ISO (`0037-2026-12-05-...`, `01-2026-11-20-...`).
# Mesure du 14/12/2026 : les 7251 fichiers d'audit du registre portent cette
# forme ; c'est le critere d'historique de `_is_history` (#31742).
_AUDIT_NAME_RE = re.compile(r"^\d{1,4}-20\d{2}-")

# Forme d'ACCRETION : `Prefix-NN-NN-Titre` (DEUX niveaux numeriques). Elle
# est lue AVANT `STEM_RE` : sinon le premier niveau est pris pour l'ordinal de
# serie et le second -- l'ordinal REEL -- passe dans le titre, ou il ne
# serait jamais paddé. La famille `GenAI/Audio` (`Audio-02-1-...`) est de
# cette forme (mesure #28827, 29/11/2026).
#
# `dir` est le numero de DOSSIER (`02`, `04`) : il est conserve tel quel,
# avec le meme zero-pad que `STEM_RE` en applique au premier niveau, pour que
# la forme lue ici redonne EXACTEMENT la cible d'aujourd'hui.
ACCR_RE = re.compile(
    r"^(?P<prefix>[A-Za-z][A-Za-z0-9]*)-(?P<dir>\d+)-(?P<num>\d+)"
    r"(?P<accr>[a-z]?)(?P<sep>[-_])(?P<title>.+)$")
PART_RE = re.compile(r"[-_]Part(\d+)$", re.I)

# Stem INDEXE EN TETE, sans prefixe de serie (`3.5-Phenomenes-de-Generalisation`) :
# le numero de lecon ouvre le nom, il
# est donc hors `STEM_RE`. Les formes courtes y sont admises par
# `build_patterns` sous une condition d'unicite MESUREE (`RefForms.unique_name`).
INDEXED_RE = re.compile(r"^\d+(?:\.\d+)?[a-z]?[-_]")

# Prefixe de serie LEGACY a initiale CHIFFRE (`3D-01-NeRF-Depuis-Zero`) : la
# grammaire exige une initiale lettree (#16231), donc il n'entre ni dans
# `STEM_RE` (initiale chiffre) ni dans `INDEXED_RE` (des lettres suivent le
# chiffre) -- il tient pourtant lieu d'identifiant de serie. Mesure #31805
# (13/12, serie `GenAI/3D`, arbre d'avant renommage) : sans ces formes,
# les liens relatifs des carnets voisins et des README de la serie
# restaient sur l'ancien nom. Les formes courtes y sont admises par
# `build_patterns` sous la meme condition d'unicite MESUREE que `INDEXED_RE`
# (`RefForms.unique_name`).
LEGACY_PREFIX_RE = re.compile(r"^\d+[A-Za-z]+-\d+")

_CAP_MAP = {"python": "Python", "csharp": "CSharp", "lean": "Lean",
            "rust": "Rust"}


def _cap(suffix: str) -> str:
    """python->Python, csharp->CSharp, lean-python->Lean-Python."""
    return "-".join(_CAP_MAP.get(p, p.capitalize()) for p in suffix.split("-"))


# ---------------------------------------------------------------------------
# Racine du depot (resolue depuis git, testable sur un depot temporaire)
# ---------------------------------------------------------------------------

def repo_root() -> Path:
    """Use a repository cwd, otherwise the checkout containing this script.

    An absolute invocation from an unrelated cwd must still target its own
    worktree. A cwd inside a temporary test repository, however, is the
    explicit repository context used by the test suite and callers.
    """
    cwd = Path.cwd().resolve()
    result = subprocess.run(
        ["git", "rev-parse", "--show-toplevel"],
        cwd=cwd, capture_output=True, text=True, encoding="utf-8",
        errors="replace",
    )
    if result.returncode == 0:
        return Path(result.stdout.strip()).resolve()
    return Path(__file__).resolve().parents[2]


# ---------------------------------------------------------------------------
# Lecture du noyau d'un notebook (lecture seule : json.load OK, c'est la
# RE-ECRITURE de ce qu'on a parse qui est interdite, I1)
# ---------------------------------------------------------------------------

def kernel_of(nb: dict) -> str | None:
    ks = (nb.get("metadata") or {}).get("kernelspec") or {}
    name = ks.get("name")
    return name if isinstance(name, str) else None


def kernel_to_suffix(ks: str | None) -> str | None:
    if not ks:
        return None
    low = ks.strip().lower()
    if low in RUST_KERNELS:
        return "rust"
    if low in CSHARP_KERNELS or "csharp" in low:
        return "csharp"
    if low in LEAN_KERNELS or low.startswith("lean4"):
        return "lean"
    if low in PYTHON_KERNELS or low.startswith("python"):
        return "python"
    return None


def lean_drive_proof(nb: dict) -> tuple[int, str] | None:
    """Premier temoin (index de cellule, extrait) qu'un notebook Python pilote Lean."""
    for i, cell in enumerate(nb.get("cells", [])):
        if cell.get("cell_type") != "code":
            continue
        src = "".join(cell.get("source", []))
        for pat in LEAN_DRIVE_RES:
            m = pat.search(src)
            if m:
                excerpt = src[max(0, m.start() - 15):m.end() + 25].replace("\n", " ")
                return i, excerpt.strip()[:90]
    return None


# ---------------------------------------------------------------------------
# Nom canonique
# ---------------------------------------------------------------------------

# Le suffixe de noyau se consomme d'un BLOC : `-Lean-Python` est UN suffixe, pas
# deux mots. Plus long d'abord, sinon `lean-python` serait coupe en `lean`.
_FINAL_KERNEL_RE = re.compile(r"[-_]+(?:lean-python|lean|python|csharp|rust)$", re.I)

# Mot de noyau dans le TITRE : la grammaire l'exclut (le suffixe seul nomme le
# noyau), en infixe comme EN TETE -- `Lean-Argumentation-Lean` repete le noyau,
# ce que la regle d'accretion §1 refuse. Une cible qui en porte un sera renommee
# une seconde fois -- review #17801 point 3 : elle tombe en A TRANCHER au lieu
# d'etre proposee.
#
# `rust` y entre avec le noyau Rust (#28323) : mesure du 24/11 sur les 2098
# carnets de l'arbre, AUCUN titre ne porte `Rust` en infixe -- le prix de la
# regle (un titre qui cite le langage Rust sous un autre noyau tombe en A
# TRANCHER) est nul sur l'etat mesure.
_KERNEL_INFIX_RE = re.compile(r"(?:^|[-_])(?:lean|python|csharp|rust)(?=[-_]|$)", re.I)


def _strip_final_kernel(title: str) -> str:
    """Retire le suffixe de noyau final, EN POINT FIXE et d'un bloc.

    `-Lean-Python` est UN suffixe : n'en retirer que le dernier mot laissait
    `-Lean` dans le titre, que `canonical_target` re-suffixait en
    `-Lean-Lean-Python` (#19157). Le point fixe consomme aussi les empilements
    herites (`-Python-Python`), ce qui rend la cible idempotente.
    """
    while True:
        reduit = _FINAL_KERNEL_RE.sub("", title)
        if reduit == title:
            return title
        title = reduit


def canonical_target(filename: str, kernel_suffix: str,
                     pad_ordinal: bool = False) -> str:
    """Nom canonique d'un fichier pour un suffixe de noyau donne.

    Ne renumerote JAMAIS : numero et lettre traversent tels quels, seul le
    zero-pad du numero est applique (mise en forme, pas choix d'index).

    `pad_ordinal` ne concerne que la forme d'acccretion
    (`Prefix-NN-NN-Titre`) : il demande le zero-pad de l'ORDINAL DE SERIE
    (le second niveau), celui dont le tri lexicographique casse au-dela de 9.
    Par defaut il est FAUX : la forme d'acccretion rend alors EXACTEMENT la
    cible d'aujourd'hui (le dossier garde son propre zero-pad, l'ordinal
    traverse tel quel).
    """
    stem = re.sub(r"\.ipynb$", "", filename, flags=re.I)
    accr_m = ACCR_RE.match(stem)
    if accr_m:
        # Le dossier garde le zero-pad du premier niveau -- celui que
        # `STEM_RE` appliquait -- pour que la cible soit inchangee.
        prefix = "%s-%s" % (accr_m.group("prefix"), accr_m.group("dir").zfill(2))
        num = accr_m.group("num")
        accr = accr_m.group("accr")
        title = accr_m.group("title")
        num_out = num.zfill(2) if pad_ordinal else num
    else:
        m = STEM_RE.match(stem)
        if not m:
            # Nom hors grammaire de serie (index nu, prefixe absent) : on se
            # borne a apposer le suffixe de noyau, acte minimal sans risque --
            # mais en retirant d'abord un suffixe DEJA present, sinon la cible
            # en empile un second a chaque passage (`Diagnostic-Medical` ->
            # `-Python-Python`, mesure #19157 : 2824 cas d'idempotence sur
            # l'arbre).
            stem = _strip_final_kernel(stem)
            return f"{stem}-{_cap(kernel_suffix)}.ipynb"
        prefix, num, accr = m.group("prefix"), m.group("num"), m.group("accr")
        title = m.group("title")
        num_out = num.zfill(2)

    part = ""
    pm = PART_RE.search(title)
    if pm:
        part = f"-Part{pm.group(1)}"
        title = title[: pm.start()]

    if kernel_suffix in ("lean", "lean-python"):
        # Resorption en point fixe : l'ordre des queues n'est pas garanti dans
        # le nom d'origine (`-Native-Companion` doit perdre les deux).
        changed = True
        while changed:
            changed = False
            low = title.lower()
            for leg in LEAN_LEGACY_TAILS:
                if low.endswith(leg):
                    title = title[: -len(leg)]
                    changed = True
                    break
        if prefix.lower() == "lean":             # infixe redondant avec le prefixe
            title = re.sub(r"^Lean[-_]", "", title, flags=re.I)
            title = re.sub(r"[-_]Lean(?=[-_]|$)", "", title, flags=re.I)

    # Le titre ne se termine jamais par le suffixe de noyau qu'on va apposer --
    # dans N'IMPORTELLE casse heritee (`-Csharp` compte, mesure de l'arbre :
    # 114 fichiers). Retrait en point fixe : cf `_strip_final_kernel` (#19157).
    title = _strip_final_kernel(title)

    title = title.strip("-_ ")
    body = f"{title}{part}" if title else part.lstrip("-")
    return f"{prefix}-{num_out}{accr}-{body}-{_cap(kernel_suffix)}.ipynb"


def target_violation(new_name: str) -> str | None:
    """Pourquoi la cible calculee ne satisfait PAS elle-meme la grammaire.

    Renvoie None si la cible est canonique (STEM_RE + noyau en dernier, jamais
    repete dans le titre -- ni en infixe, ni EN TETE), sinon la raison. Une cible
    non canonique promet un SECOND renommage : la ligne de la table doit tomber
    en A TRANCHER, pas etre livree.

    Le basename est extrait avant toute analyse : un chemin complet passe a
    l'appel (POSIX ou Windows) recevrait a tort la raison generique « hors
    grammaire de serie » (#18192 pour main(), l.828 ; ce site-ci, l.364,
    #18450). La violation eventuelle doit decrire le nom, pas le chemin.
    """
    new_name = new_name.replace("\\", "/").rsplit("/", 1)[-1]
    stem = re.sub(r"\.ipynb$", "", new_name, flags=re.I)
    m = STEM_RE.match(stem)
    if not m:
        return "hors grammaire de serie (prefixe absent, index en tete ou separateur _)"
    prefix = m.group("prefix")
    # #31973 : un prefixe a PLUSIEURS tokens qui porte un mot de noyau
    # (`Z3-Python-13-...`) n'est pas un identifiant de serie -- le mot y est un
    # infixe du nom. La grammaire a un token refusait ce nom (« hors grammaire
    # »), donc la cible tombait deja en A TRANCHER ; l'elargissement du prefixe
    # lui garde ce verdict (review #17801 point 3) au lieu de la proposer.
    if "-" in prefix and _KERNEL_INFIX_RE.search(prefix):
        return "mot de noyau en infixe du titre"
    core = _FINAL_KERNEL_RE.sub("", m.group("title"))
    core = PART_RE.sub("", core)
    if _KERNEL_INFIX_RE.search(core):
        return "mot de noyau en infixe du titre"
    return None


def is_excluded(rel: str) -> bool:
    parts = rel.split("/")
    name = parts[-1]
    if name in EXCLUDED_BASENAMES or name.startswith(CATALOG_BASENAME_PREFIX):
        return True
    if name.lower().endswith(EXCLUDED_NAME_SUFFIXES):
        return True
    if set(parts[:-1]) & EXCLUDED_DIR_PARTS:
        return True
    return False


def _is_history(rel: str) -> bool:
    parts = rel.split("/")
    # Un marqueur a plusieurs composantes ("docs/archive") ne peut pas etre un
    # element de `parts` : il se compare a une sous-suite de composantes.
    for marker in HISTORY_DIR_MARKERS:
        mparts = marker.split("/")
        n = len(mparts)
        if any(parts[i:i + n] == mparts for i in range(len(parts) - n)):
            return True
    # twin_pairs.d : les fiches se reecritent, l'historique date des
    # attestations ne se reecrit pas. Dispositions (#31742) : plat
    # `<slug>.yaml` / `<slug>/<fichier>.yaml` ; miroir
    # `<fam>/<slug>.yaml` / `<fam>/<slug>/<fichier>.yaml`. Le nom d'un
    # fichier d'audit porte toujours un ordinal suivi d'une date ISO
    # (`NNNN-2026-...` ou `NN-2026-...`, mesure du 14/12 sur les 7251
    # fichiers) : c'est LE critere, pas le nombre de segments -- une fiche
    # dont le slug commence par un digit existe (`3-4d-fourier-...`), et
    # l'ancien critere de profondeur la classerait a tort en historique.
    if "twin_pairs.d" in parts:
        tail = parts[parts.index("twin_pairs.d") + 1:]
        if tail and _AUDIT_NAME_RE.match(tail[-1]):
            return True
    return False


# ---------------------------------------------------------------------------
# --propose
# ---------------------------------------------------------------------------

@dataclass
class Row:
    old: str
    new: str
    kernel: str | None
    suffix: str
    verdict: str          # RENOMMAGE | CONFORME | A TRANCHER | EXCLU
    proof: str


def propose(series_dir: str, repo: Path | None = None,
            prefix: str | None = None) -> str:
    repo = repo or repo_root()
    root = repo / series_dir
    rows: list[Row] = []
    accr_info: dict[str, dict] = {}
    for p in sorted(root.rglob("*.ipynb")):
        rel = p.relative_to(repo).as_posix()
        if is_excluded(rel):
            rows.append(Row(rel, rel, None, "—", "EXCLU", "exclusion declaree"))
            continue
        try:
            nb = json.loads(p.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            rows.append(Row(rel, rel, None, "?", "A TRANCHER", "notebook illisible"))
            continue
        ks = kernel_of(nb)
        suffix = kernel_to_suffix(ks)
        if suffix is None:
            rows.append(Row(rel, rel, ks, "?", "A TRANCHER", "noyau hors table"))
            continue
        proof = "—"
        final = suffix
        if suffix == "python":
            d = lean_drive_proof(nb)
            if d:
                final = "lean-python"
                proof = f"cell {d[0]} : `{d[1]}`"
        parent, name = rel.rsplit("/", 1) if "/" in rel else ("", rel)
        stem = re.sub(r"\.ipynb$", "", name, flags=re.I)
        if prefix is not None:
            sm = SERIES_NUM_RE.match(stem)
            if not sm or sm.group("prefix") != prefix:
                continue  # hors du filtre de serie (c0337)
        accr_m = ACCR_RE.match(stem)
        if accr_m:
            accr_info[rel] = {
                "parent": parent,
                "serie": "%s-%s" % (accr_m.group("prefix"),
                                    accr_m.group("dir").zfill(2)),
                "ordinal": int(accr_m.group("num")),
                "digits": len(accr_m.group("num")),
            }
        if suffix == "python" and final == "python" \
                and stem.lower().endswith(LEAN_CLAIM_TAILS):
            # Le nom ACTUEL pretend piloter Lean ; sans preuve citee, apposer
            # -Python effacerait l'information et promettrait un second
            # renommage -- l'inverse du garde kernel_suffix de cette meme PR
            # (review #17801 point 2). On ne devine pas : on tranche.
            rows.append(Row(rel, rel, ks, "?", "A TRANCHER",
                            "portait -Lean sous noyau python sans preuve de "
                            "pilotage : trancher -Lean-Python (preuve a citer) "
                            "ou -Python"))
            continue
        new_name = canonical_target(name, final)
        viol = target_violation(new_name)
        if viol:
            rows.append(Row(rel, rel, ks, final, "A TRANCHER",
                            f"cible non canonique : {viol}"))
            continue
        new_rel = f"{parent}/{new_name}" if parent else new_name
        verdict = "CONFORME" if new_rel == rel else "RENOMMAGE"
        rows.append(Row(rel, new_rel, ks, final, verdict, proof))

    # --- Padding de l'ordinal de serie, CONNAISSANCE DE SERIE -------------
    # Le defaut du grain #28827 n'est REEL que si la serie franchit 9 dans
    # le MEME DOSSIER : sinon le tri lexicographique reste correct et le
    # renommage serait du churn sans benefice. La regle est donc appliquee
    # par serie et par dossier, jamais carnet par carnet.
    series_max: dict[tuple[str, str], int] = {}
    for info in accr_info.values():
        key = (info["parent"], info["serie"])
        series_max[key] = max(series_max.get(key, 0), info["ordinal"])
    for r in rows:
        info = accr_info.get(r.old)
        if not info or r.verdict not in ("CONFORME", "RENOMMAGE") \
                or info["digits"] != 1:
            continue
        mx = series_max.get((info["parent"], info["serie"]), 0)
        if mx <= 9:
            continue
        name = r.old.rsplit("/", 1)[-1]
        new_name = canonical_target(name, r.suffix, pad_ordinal=True)
        current = r.new.rsplit("/", 1)[-1]
        if new_name == current:
            continue
        viol = target_violation(new_name)
        if viol:
            r.verdict = "A TRANCHER"
            r.proof = f"cible non canonique : {viol}"
            continue
        new_rel = f"{info['parent']}/{new_name}" if info["parent"] else new_name
        r.new = new_rel
        r.verdict = "RENOMMAGE"
        # La preuve deja portee (preuve de pilotage Lean) n'est jamais
        # perdue : le padding s'y AJOUTE, il ne la remplace pas.
        note = (f"padding d'ordinal : ordinal a un chiffre, "
                f"serie max = {mx} (> 9)")
        r.proof = note if r.proof in ("", "—") else f"{r.proof} ; {note}"

    seen: dict[str, str] = {}
    for r in rows:
        if r.verdict in ("CONFORME", "EXCLU"):
            continue
        if r.new in seen:
            r.verdict = "A TRANCHER"
            r.proof = f"collision avec {seen[r.new]}"
        seen[r.new] = r.old

    lines = ["| Actuel | Cible | Noyau | Verdict | Preuve / note |",
             "|---|---|---|---|---|"]
    for r in rows:
        lines.append(f"| `{r.old}` | `{r.new}` | {r.kernel} | {r.verdict} | {r.proof} |")
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Formes de reference
# ---------------------------------------------------------------------------

_KNOWN_TAILS = ("-lean-python", "-csharp", "-python", "-lean", "-rust", "_en", "_fr")


@dataclass
class RefForms:
    """Formes textuelles sous lesquelles un ancien nom est cite."""
    old_rel: str
    new_rel: str
    full: str
    filename: str
    stem: str
    urlencoded: str
    abbrev: str            # Prefixe-NN<lettre> nu
    # #27170 : le basename (ancien ; nouveau pour le rebase-helper)
    # n'appartient qu'a UN SEUL fichier tracke. Pose par
    # `_annotate_unique_names` ; FAUX par defaut -- une forme construite hors
    # scan reste en forme complete seule (fail-closed).
    unique_name: bool = False


def ref_forms(old_rel: str, new_rel: str) -> RefForms:
    filename = old_rel.rsplit("/", 1)[-1]
    stem = re.sub(r"\.ipynb$", "", filename, flags=re.I)
    m = STEM_RE.match(stem)
    abbrev = stem
    if m:
        abbrev = f"{m.group('prefix')}-{m.group('num')}{m.group('accr')}"
    return RefForms(old_rel, new_rel, old_rel, filename, stem,
                    stem.replace(" ", "%20"), abbrev)


def _new_stem(forms: RefForms) -> str:
    return re.sub(r"\.ipynb$", "", forms.new_rel.rsplit("/", 1)[-1], flags=re.I)


def _new_abbrev(forms: RefForms) -> str:
    m = STEM_RE.match(_new_stem(forms))
    return f"{m.group('prefix')}-{m.group('num')}{m.group('accr')}" if m else _new_stem(forms)


def _tail_of(stem: str) -> str:
    """Queue de suffixe de noyau telle qu'ECRITE dans le stem (casse d'origine),
    ou vide."""
    low = stem.lower()
    for t in _KNOWN_TAILS:
        if low.endswith(t):
            return stem[-len(t):]
    return ""


def build_patterns(forms_list: list[RefForms]) -> list[tuple[RefForms, re.Pattern[str], str, str]]:
    """(formes, motif, forme_ancienne, forme_nouvelle), alternatives triees par
    longueur decroissante pour que la forme la plus longue gagne (le chemin
    complet avant le nom de fichier avant le stem avant l'abrege)."""
    out: list[tuple[RefForms, re.Pattern[str], str, str]] = []
    for f in forms_list:
        new_stem = _new_stem(f)
        # Abregee PORTANTE du suffixe (defaut #17784 « abrege rate ») : elle
        # n'existe comme forme ANCIENNE que si l'ancien nom portait deja un
        # suffixe. L'abregee nue `Prefixe-NN` est un IDENTIFIANT DE SERIE
        # invariant : un renommage qui ajoute un suffixe ne la touche pas --
        # la reecrire fabriquerait « S-01-Python » dans chaque mention de
        # serie (mesure : premier jet de l'outil, test TestI1).
        old_tail = _tail_of(f.stem)
        pairs = [
            (f.full, f.new_rel),
        ]
        # #28490 (defaut 1) : les formes filename/stem/urlencoded ne sont
        # portantes QUE si l'ancien basename porte l'identifiant de serie
        # (Prefixe-NN). Pour un basename generique (README.md, les feuilles
        # des sous-series dissoutes), elles reconnaissent le mot nu dans tout
        # le corpus : 1 038 fichiers planifies et 1 394 liens refuses par la
        # garde path_refused (#19154) -- plan inexploitable. On ne garde alors
        # que la forme complete, inambigue (le referent par chemin).
        #
        #
        # #27170 : un stem INDEXE EN TETE (`3.5-Phenomenes-de-Generalisation`)
        # est hors STEM_RE, mais l'index y tient lieu d'identifiant de serie --
        # sans prefixe, il n'est unique que MESURE. Les formes courtes y sont
        # admises ssi le basename ancien est unique dans l'arbre
        # (`unique_name`, pose par le scan AVANT le git mv). Mesure 09/12 sur
        # `02-ML-Cours` (53 carnets) : sans elles, 440 liens de navigation
        # voisins restaient pendants (forme courte `](<stem>-indexe>.ipynb)`).
        #
        # #31805 : meme garde pour un PREFIXE DE SERIE LEGACY a initiale
        # chiffre (`3D-01-NeRF-Depuis-Zero`), hors STEM_RE comme d'INDEXED_RE.
        # L'unicite seule n'ouvre toujours rien : un nom generique unique
        # (`Introduction.ipynb`) reste en forme complete seule.
        if (STEM_RE.match(f.stem)
                or (f.unique_name
                    and (INDEXED_RE.match(f.stem)
                         or LEGACY_PREFIX_RE.match(f.stem)))):
            pairs += [
                (f.filename, new_stem + ".ipynb"),
                (f.stem, new_stem),
                (f.urlencoded, new_stem.replace(" ", "%20")),
            ]
        if old_tail:
            pairs.append((f.abbrev + old_tail,
                          _new_abbrev(f) + _tail_of(new_stem)))
        for old, new in sorted({(o, n) for o, n in pairs if o != n},
                               key=lambda p: -len(p[0])):
            # Frontieres mot : le lookbehind n'exclut PAS `/` -- un referent
            # embarque dans un chemin relatif (`](sub/Notebook.ipynb)`,
            # `metadata.papermill.input_path`) est un referent comme un autre.
            # L'alternation triee par longueur decroissante fait que la forme
            # complete gagne avant que le stem ne puisse la recouper.
            #
            # Forme NUE (sans extension) : la frontiere droite exclut AUSSI
            # `/` (D1, #24807). Un stem immediatement suivi d'un separateur de
            # chemin est un COMPOSANT DE DOSSIER, jamais un referent de
            # fichier : le reecrire recoiffe le dossier du meme nom
            # (`.../ICT-12-ValenceFieldsAndAnimats/` devenu
            # `.../ICT-12-ValenceFieldsAndAnimats-Python/`, 541 remplacements
            # sur iit.csv dont 0 chemin valide apres coup). Les formes qui
            # portent l'extension (.ipynb) gardent la frontiere large : elles
            # ne peuvent pas designer un dossier.
            #
            # LIMITE CONNUE (reserve NanoClaw, review de #24819) : la garde
            # repose sur le separateur. Une mention du dossier en PROSE, sans
            # slash final (« le dossier ICT-12-ValenceFieldsAndAnimats
            # contient... »), reste recoiffee alors que le dossier garde son
            # nom. Departerager demanderait un index des dossiers du corpus,
            # que ``rewrite_file`` ne recoit pas (il ne voit qu'un fichier et
            # des formes). Le cas mesure etait un chemin CSV, attrape par le
            # lookahead ; le cas prose n'a jamais ete observe dans le corpus.
            right = (r"(?![\w/-])" if not old.lower().endswith(".ipynb")
                     else r"(?![\w-])")
            pat = re.compile(r"(?<![\w-])" + re.escape(old) + right)
            out.append((f, pat, old, new))
    return out


def _same_name_detection(
        forms_list: list[RefForms]) -> list[tuple[re.Pattern[str], str]]:
    """Motifs de DETECTION des citations du nom nu pour les renommages qui
    changent de dossier SANS changer de nom (#19173, reserve Hermes sur la
    review de #19154).

    Sur une telle paire, la paire filename est un no-op (``o == n``, eliminee
    de build_patterns) : aucune reecriture du nom n'est possible ni
    necessaire. Mais ces citations sont des segments de chemin dont le
    prefixe devient faux apres le deplacement, et sans motif le scan les
    comptait a zero -- le porteur etait saute AVANT la garde
    ``_path_context_hits`` : ni reecrit, ni refuse, 404 silencieux (mesure :
    un deplacement Part1-Foundations -> Part2-structures a nom conserve).

    Ces motifs n'allument QUE le refus (signatures (a) et (b) de la garde) :
    un hit de detection seul n'entre jamais dans ``rewrites`` ni dans
    ``mixed_refused`` -- le nom ne change pas, il n'y a rien a ecrire. Meme
    litteraux que la garde : filename et forme urlencodee -- le stem nu
    n'est jamais un segment de chemin.
    """
    out: list[tuple[re.Pattern[str], str]] = []
    for f in forms_list:
        old_dir = f.old_rel.rsplit("/", 1)[0] if "/" in f.old_rel else ""
        new_dir = f.new_rel.rsplit("/", 1)[0] if "/" in f.new_rel else ""
        if old_dir == new_dir:
            continue  # meme dossier : aucun prefixe ne devient faux
        if f.filename != _new_stem(f) + ".ipynb":
            continue  # le nom change : les motifs de reecriture le couvrent
        for literal in {f.filename, f.urlencoded}:
            out.append((re.compile(r"(?<![\w-])" + re.escape(literal)
                                   + r"(?![\w-])"), literal))
    return out


# ---------------------------------------------------------------------------
# Scan des referents
# ---------------------------------------------------------------------------

@dataclass
class Plan:
    moves: list[tuple[str, str]] = field(default_factory=list)
    rewrites: dict[str, int] = field(default_factory=dict)      # fichier -> nb
    mixed_refused: list[str] = field(default_factory=list)      # ipynb I2/I3 fail-closed
    path_refused: list[tuple[str, str]] = field(default_factory=list)  # fichier, ancien -- #19154
    code_cells: list[tuple[str, int, str]] = field(default_factory=list)
    outputs: list[tuple[str, int, str]] = field(default_factory=list)
    fragmented: list[tuple[str, int]] = field(default_factory=list)


def _path_context_hits(raw: str, forms_list: list[RefForms],
                       carrier_rel: str = "") -> list[str]:
    """Occurrences du NOM DE FICHIER ancien employees comme segment de chemin
    -- c'est-a-dire immédiatement precedees de `/` -- pour les paires dont le
    renommage CHANGE DE DOSSIER (#19154).

    Reecriture de leur seul basename fabriquerait un chemin dont le prefixe
    n'est plus valide (lien relatif `../../prefix/OldName.ipynb` -> 404
    silencieux une fois le notebook deplace). Ces occurrences demandent un
    recalcul du prefixe selon l'emplacement du porteur, que l'organe ne fait
    pas : il les REFUSE. Fail-closed assume : un sur-refus ne casse rien, la
    reecriture d'un lien casse la navigation.

    Les occurrences couvertes par la forme COMPLETE (`full`, chemin depuis la
    racine) ne sont pas des hits : leur prefixe est remplace en meme temps que
    le nom, correctement. Seul le nom de fichier `foo.ipynb` et sa forme
    urlencodee `foo%20bar.ipynb` sont examines -- le stem nu n'est jamais un
    segment de chemin.
    """
    hits: list[str] = []
    for f in forms_list:
        old_dir = f.old_rel.rsplit("/", 1)[0] if "/" in f.old_rel else ""
        new_dir = f.new_rel.rsplit("/", 1)[0] if "/" in f.new_rel else ""
        if old_dir == new_dir:
            continue  # meme dossier : le prefixe relatif reste valide
        if carrier_rel == f.old_rel:
            # Le fichier RENOMME lui-meme : ses auto-mentions (prose,
            # metadata.papermill au chemin machine) ne sont pas des liens de
            # navigation vers le renomme.
            continue
        covered = list(re.finditer(
            r"(?<![\w-])" + re.escape(f.full) + r"(?![\w-])", raw))
        # Litteraux tries par longueur decroissante : le filename contient le
        # stem (urlencode == stem sans espace), une seule occurrence ne doit
        # produire qu'UN hit -- le literal le plus long.
        seen: list[tuple[int, int]] = []
        for literal in sorted({f.filename, f.urlencoded}, key=len, reverse=True):
            for m in re.finditer(
                    r"/" + re.escape(literal) + r"(?![\w-])", raw):
                span = (m.start() + 1, m.end())      # le literal, sans le `/`
                if any(s <= span[0] and span[1] <= e for s, e in seen):
                    continue                          # deja couvert par un plus long
                if not any(c.start() < m.start() + 1 and
                           m.end() <= c.end() for c in covered):
                    seen.append(span)
                    hits.append(literal)
    return hits


def _resolve_link_hits(raw: str, dir_change: list[RefForms],
                       carrier_rel: str) -> list[str]:
    """Liens relatifs du porteur qui RESOLVENT vers l'emplacement ANCIEN d'un
    fichier deplace, reconstitués DEPUIS le dossier du porteur (#28490,
    reserve ai-01 sur la review de #28495).

    Pour un basename generique (README.md, feuille de sous-serie) la seule
    forme portante est la forme complete -- un lien relatif `Ancienne/README.md`
    d'un porteur d'un autre dossier ne la contient pas. Il ne matche donc ni un
    pattern de reecriture (raw_total = 0) ni `_path_context_hits` (appele quand
    raw_total vaut 0), et le scan ne le voyait plus : ni reecrit, ni signale,
    404 silencieux.

    On reconstitue ici, pour CHAQUE porteur, le chemin relatif exact qui mene
    de son dossier a l'emplacement ANCIEN du fichier deplace, et on le cherche
    borne comme cible de lien. La precision est structurelle : un homonyme
    (un `README.md` dans UN AUTRE dossier, NON deplace) n'est pas dans
    `dir_change`, et un lien vers lui ne coincide pas avec le chemin reconstitue
    vers le fichier VRAIMENT deplace -- il ne matche pas.
    """
    if not dir_change:
        return []
    cdir = carrier_rel.rsplit("/", 1)[0] if "/" in carrier_rel else ""
    out: list[str] = []
    for f in dir_change:
        if carrier_rel == f.old_rel:
            continue  # le fichier deplace lui-meme : auto-mention, pas un lien
        rel = posixpath.relpath(f.old_rel, cdir) if cdir else f.old_rel
        if rel == f.full:
            # Porteur a la RACINE : le chemin reconstitue EST la forme
            # complete, que la reecriture sait deja mettre a jour (prefixe et
            # nom ensemble). Le compter ici ferait refuser un porteur sain --
            # faux refus mesure en ecrivant le temoin.
            continue
        # `rel in raw` = court-circuit C rapide sur les porteurs sans aucune
        # occurrence du chemin reconstitue ; la borne garantit qu'on ne prend
        # pas `X/Ancienne/README.md` (un autre fichier) pour notre cible.
        if rel in raw and re.search(
                r"(?<![\w/])" + re.escape(rel) + r"(?![\w])", raw):
            out.append(rel)
    return out


_TEXT_SUFFIXES = frozenset({
    ".py", ".md", ".ipynb", ".yaml", ".yml", ".json", ".lean", ".cs", ".txt",
    ".csv", ".sh", ".ps1", ".html", ".htm", ".js", ".ts", ".tex", ".cff",
    ".bib", ".xml", ".svg", ".dot", ".cfg", ".toml", ".ini", ".rst", ".mermaid",
    # #31009 : `.tsv` porte des CHEMINS de carnets (registre de refus pyodide,
    # tables de translation) -- sans cette surface, un renommage laissait un
    # renvoi vers un fichier qui n'existe plus, en silence.
    ".tsv",
    # #32047 : `.qmd` (Quarto) cite des carnets dans ses tableaux de parcours
    # (`docs/parcours.qmd`) ; sans cette surface, le lien casse n'etait vu
    # qu'en CI apres la tranche.
    ".qmd",
})


def _annotate_unique_names(forms_list: list[RefForms], tracked: list[str],
                           *, new: bool = False) -> None:
    """Pose `unique_name` sur chaque forme : le basename est celui d'UN SEUL
    fichier tracke (insensible a la casse -- NTFS l'est aussi, #19159).

    `tracked` est la sortie de `git ls-files`. `new=False` (scan, AVANT le
    git mv) mesure le basename ancien ; `new=True` (rebase-helper, APRES le
    git mv) le basename nouveau -- l'ancien nom n'est plus dans l'arbre et
    la mesure sur lui dirait « non unique » pour tout le monde ; le
    renommage etant bijectif sur les noms, l'unicite du nom nouveau dit la
    meme chose.
    """
    seen: dict[str, int] = {}
    for line in tracked:
        base = line.strip().rsplit("/", 1)[-1].lower()
        if base:
            seen[base] = seen.get(base, 0) + 1
    for f in forms_list:
        name = f.new_rel if new else f.filename
        f.unique_name = seen.get(name.rsplit("/", 1)[-1].lower(), 0) == 1


def scan_referents(forms_list: list[RefForms], repo: Path | None = None) -> Plan:
    repo = repo or repo_root()
    plan = Plan()
    ls = subprocess.run(["git", "-c", "core.quotePath=false", "ls-files"], cwd=repo, capture_output=True,
                        text=True, encoding="utf-8", errors="replace", check=True)
    # #27170 : l'unicite du basename ancien se mesure AVANT le git mv (les
    # anciens noms sont encore dans l'arbre) et AVANT build_patterns, qui en
    # depend pour les stems indexes en tete.
    _annotate_unique_names(forms_list, ls.stdout.splitlines())
    pats = build_patterns(forms_list)
    # #19154 : la garde path-context ne concerne que les renommages qui
    # changent de dossier ; sans aucun deplacement, cout nul.
    dir_change = [f for f in forms_list
                  if (f.old_rel.rsplit("/", 1)[0] if "/" in f.old_rel else "")
                  != (f.new_rel.rsplit("/", 1)[0] if "/" in f.new_rel else "")]
    # #19173 : motifs de detection des citations du nom nu pour les paires
    # meme-nom changeant de dossier -- sans eux, raw_total = 0 sur ces
    # porteurs et la garde ci-dessous ne les voyait jamais.
    det_pats = _same_name_detection(forms_list)
    # Prefiltre combine : une alternation des litteraux, SANS frontieres. Tout
    # match d'un pattern individuel (litteral + frontieres) contient le
    # litteral, donc ce filtre ne peut jamais exclure un fichier porteurl --
    # il ne fait qu'epargner les ~200 scans par cellule sur les fichiers sans
    # aucune occurrence (mesure : dry-run GameTheory, 11 759 fichiers tracks,
    # >70 min a 100 % CPU sur le chemin non prefiltre). Les litteraux de
    # detection y entrent aussi : sinon le prefiltre exclurait exactement les
    # porteurs que la detection doit allumer.
    _pre = re.compile("|".join(sorted(
        {re.escape(old) for _, _, old, _ in pats}
        | {re.escape(lit) for _, lit in det_pats},
        key=len, reverse=True)))
    for line in ls.stdout.splitlines():
        rel = line.strip()
        if not rel or _is_history(rel) or rel in FIXTURES_DECLARED:
            continue
        # Le REGISTRE des renommages EST l'historique du geste : le reecrire
        # reviendrait a effacer la memoire du renommage (une ligne de ledger
        # porte l'ancien nom ET le nouveau -- l'ancien nom y est un fait).
        # Le marqueur `docs/reference/rename-ledger.d` couvre la forme
        # DIRECTOIRE du registre ; le registre lui-meme est un FICHIER
        # (`docs/reference/rename-ledger.tsv`) et n'etait pas exclu.
        # Mesure 07/12 (#31009) : la ligne 931 du registre (renommage du
        # 24/11/2026) porte une cible -- la reecrire y ferait dire au
        # registre qu'il a produit un nom qu'il n'a jamais produit.
        if rel == LEDGER_RELPATH:
            continue
        # Le catalogue appartient a sa regeneration (I4) : jamais reecrit ici.
        if rel.rsplit("/", 1)[-1].startswith(CATALOG_BASENAME_PREFIX):
            continue
        p = repo / rel
        # Un referent textuel ne vit que dans un fichier texte : ~2 200
        # binaires pistes (png/npz/csv...) etaient lus pour echouer au decode.
        if p.suffix.lower() not in _TEXT_SUFFIXES:
            continue
        if not p.is_file():
            continue
        try:
            raw = p.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError):
            continue
        pre_hit = _pre.search(raw) is not None
        raw_total = (sum(len(pat.findall(raw)) for _, pat, _, _ in pats)
                     if pre_hit else 0)
        # #19173 : hits de detection (nom nu d'un renommage meme-nom changeant
        # de dossier) -- ils ne reecrivent rien, ils allument la garde.
        det_total = (sum(len(pat.findall(raw)) for pat, _ in det_pats)
                     if det_pats and pre_hit else 0)

        # #19154 : un referent en CONTEXTE DE CHEMIN ne peut pas etre reecrit
        # sans recalculer son prefixe -- chose que l'organe ne fait pas. Deux
        # signatures : (a) le nom precede de `/` (lien `../prefix/Old.ipynb`,
        # valide depuis n'importe quel dossier) ; (b) le nom NU cite par un
        # porteur du DOSSIER D'ORIGINE (lien voisin `(Old.ipynb)`, resolu
        # contre ce dossier avant comme apres -- mesure : Search-12a cite
        # Search-11d en nu). Refus fail-closed, passage manuel. Le fichier
        # RENOMME lui-meme est exclu de (b) : ses auto-mentions (prose,
        # metadata.papermill) ne sont pas des liens de navigation.
        # #19173 : la garde s'allume aussi sur un hit de DETECTION seul --
        # c'est le seul canal par lequel un citateur du nom nu d'un renommage
        # meme-nom changeant de dossier est vu.
        path_hits = (_path_context_hits(raw, dir_change, rel)
                     if raw_total or det_total else [])
        cdir = rel.rsplit("/", 1)[0] if "/" in rel else ""
        same_dir = [f for f in dir_change
                    if rel != f.old_rel
                    and cdir == (f.old_rel.rsplit("/", 1)[0]
                                 if "/" in f.old_rel else "")]
        # #28490 (reserve ai-01) : basename generique deplace -- un lien
        # relatif d'un porteur qui RESOLUT vers l'ancien emplacement n'est ni
        # reecrivable (forme complete seule) ni vu par _path_context_hits ;
        # on le signale (refus, passage manuel) au lieu du 404 silencieux.
        resolve_hits = _resolve_link_hits(raw, dir_change, rel)

        if not rel.endswith(".ipynb"):
            if (raw_total or det_total) and (path_hits or same_dir):
                plan.path_refused.append(
                    (rel, path_hits[0] if path_hits else same_dir[0].filename))
            elif resolve_hits:
                # #28490 (reserve ai-01, 2e tour) : ordre conservateur. Un lien
                # relatif qui resout vers l'ancien emplacement n'est pas
                # reecrivable ; il prime sur une reecriture par ailleurs
                # possible. Mesure : sur un porteur Markdown, ce chemin est
                # ATTEINT par les signatures (a)/(b) -- le basename d'un lien
                # relatif est precede de `/`, et un nom nu implique un porteur
                # du dossier d'origine. L'ordre est garde pour que l'invariant
                # tienne par construction plutot que par cette interaction.
                plan.path_refused.append((rel, resolve_hits[0]))
            elif raw_total:
                plan.rewrites[rel] = raw_total
            continue

        try:
            nb = json.loads(raw)
        except ValueError:
            if raw_total:
                plan.mixed_refused.append(rel)
            continue

        # Reference FRAGMENTEE : la source JSON scinde le nom en elements de
        # liste -- la cellule JOINTE cite le nom mais le texte brut ne peut pas
        # le remplacer. Se detecte par ECART de comptage entre la source join
        # et sa serialization par elements, meme quand raw_total vaut 0.
        for i, cell in enumerate(nb.get("cells", [])):
            joined = "".join(cell.get("source", []))
            if not _pre.search(joined):
                continue
            joined_hits = sum(len(pat.findall(joined)) for _, pat, _, _ in pats)
            if not joined_hits:
                continue
            blob_hits = sum(len(pat.findall(json.dumps(cell.get("source", []),
                                                        ensure_ascii=False)))
                            for _, pat, _, _ in pats)
            if blob_hits < joined_hits:
                plan.fragmented.append((rel, i))
        # #28490 (reserve ai-01, 2e tour) : resolve_hits est calcule AVANT ce
        # saut -- un porteur notebook dont le seul referent est le lien relatif
        # resolu (raw_total = det_total = 0) etait saute ici, sans refus.
        if not raw_total and not det_total and not resolve_hits:
            continue

        # Comptage par surface : markdown + metadata top-niveau = REESCRIRE ;
        # code / sorties = JAMAIS (I2/I3). Un nom ne contient aucun caractere
        # echappable en JSON : chaque occurrence du texte brut vit entierement
        # dans une seule chaine JSON, les deux comptages sont comparables.
        allowed = 0
        for cell in nb.get("cells", []):
            if cell.get("cell_type") == "code":
                continue
            blob = json.dumps(cell, ensure_ascii=False)
            if _pre.search(blob):
                allowed += sum(len(pat.findall(blob)) for _, pat, _, _ in pats)
        meta_blob = json.dumps(nb.get("metadata") or {}, ensure_ascii=False)
        if _pre.search(meta_blob):
            allowed += sum(len(pat.findall(meta_blob)) for _, pat, _, _ in pats)

        if raw_total > allowed:
            # Fail-closed I2/I3 : le fichier melange surfaces reescrivables et
            # protegees, ou porte une occurrence hors zones connues.
            plan.mixed_refused.append(rel)
        elif (allowed or det_total) and (path_hits or same_dir):
            # #19154 : surfaces saines mais lien relatif dont le prefixe
            # deviendrait faux -- refuser plutot que committer un 404.
            # #19173 : un hit de detection seul suffit -- les citations du nom
            # nu d'un renommage meme-nom changeant de dossier ne donnent aucun
            # coup de reecriture (allowed = 0), le refus est pourtant du.
            plan.path_refused.append(
                (rel, path_hits[0] if path_hits else same_dir[0].filename))
        elif resolve_hits:
            # #28490 (reserve ai-01, 2e tour) : meme regle que la branche non
            # notebook -- le lien relatif resolu prime sur la reecriture des
            # surfaces saines, sinon il survit au scan en 404 silencieux.
            plan.path_refused.append((rel, resolve_hits[0]))
        elif allowed:
            plan.rewrites[rel] = allowed

        for i, cell in enumerate(nb.get("cells", [])):
            joined = "".join(cell.get("source", []))
            if _pre.search(joined):
                cell_hit = [old for _, pat, old, _ in pats if pat.search(joined)]
                for old in cell_hit[:1]:
                    if cell.get("cell_type") == "code":
                        plan.code_cells.append((rel, i, old))
            for out in cell.get("outputs", []) or []:
                blob = json.dumps(out, ensure_ascii=False)
                if not _pre.search(blob):
                    continue
                for _, pat, old, _ in pats:
                    if pat.search(blob):
                        plan.outputs.append((rel, i, old))
                        break
    return plan


# ---------------------------------------------------------------------------
# Garde de cibles : NTFS est insensible a la casse
# ---------------------------------------------------------------------------

def conflicting_targets(pairs: list[tuple[str, str]], repo: Path) -> list[str]:
    """Cibles deja presentes ET distinctes de leur propre source.

    Sur un FS insensible a la casse (NTFS, HFS+ par defaut), un renommage
    case-only (-Csharp -> -CSharp) voit sa cible « deja presente » parce
    qu'elle EST la source. Un vrai conflit est une cible existante qui est
    un fichier DISTINCT de sa propre source.
    """
    out: list[str] = []
    for old, new in pairs:
        if not (repo / new).exists():
            continue
        try:
            distinct = not os.path.samefile(repo / old, repo / new)
        except OSError:
            distinct = True
        if distinct:
            out.append(new)
    return out


# ---------------------------------------------------------------------------
# Mouvement des fichiers et garde de commit (#19159)
# ---------------------------------------------------------------------------
# Un renommage de CASSE SEULE (-Csharp -> -CSharp) est un cas a part sur un FS
# insensible a la casse : il faut deux temps pour que l'INDEX enregistre la
# casse cible, et le commit ne peut pas nommer ses chemins. Mesure en issue
# (#19159) : quatre sequences testees, un `git mv` direct laisse l'index sur
# l'ancienne graphie, et `git commit -- <chemins>` est refuse par git des que
# l'index porte une variante de casse du chemin nomme (`will not add file
# alias`) -- meme quand l'index porte deja la bonne casse.

class MoveError(RuntimeError):
    """Un `git mv` a echoue. Le message porte la sortie git brute."""


def _git_run(repo: Path, *args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(["git", *args], cwd=repo, capture_output=True, text=True,
                          encoding="utf-8", errors="replace")


def _case_tmp_rel(repo: Path, new: str) -> str:
    """Nom-relais, dans le MEME dossier, pour un renommage de casse seule."""
    dossier, base = os.path.split(new)
    index = 0
    while True:
        nom = f".rename-case-{index}-{base}"
        rel = f"{dossier}/{nom}" if dossier else nom
        if not (repo / rel).exists():
            return rel
        index += 1


def move_file(repo: Path, old: str, new: str) -> list[str]:
    """`git mv` d'un fichier ; en DEUX temps quand seule la casse change.

    Le detour par un nom-relais est ce qui fait passer l'index sur la casse
    cible : `git mv N-Csharp.ipynb N-CSharp.ipynb` laisse l'index sur
    `N-Csharp.ipynb` et le commit suivant echoue (#19159). Rend les deux
    graphies, pour la verification d'ensemble de `commit_moves`.
    """
    etapes = [(old, new)]
    if old != new and old.lower() == new.lower():
        tmp = _case_tmp_rel(repo, new)
        etapes = [(old, tmp), (tmp, new)]
    for src, dst in etapes:
        r = _git_run(repo, "mv", src, dst)
        if r.returncode != 0:
            raise MoveError(f"git mv {src} -> {dst} : {(r.stderr or r.stdout).strip()[:200]}")
    return [old, new]


def staged_paths(repo: Path) -> list[str]:
    """Tous les chemins touches par l'index -- les DEUX cotes d'un renommage.

    `--name-only` ne rend que le nouveau nom d'un renommage ; `--name-status`
    rend `R100\t<ancien>\t<nouveau>`, ce dont la garde a besoin.
    """
    r = _git_run(repo, "diff", "--cached", "--name-status")
    if r.returncode != 0:
        raise MoveError(f"git diff --cached : {(r.stderr or r.stdout).strip()[:200]}")
    out: list[str] = []
    for ligne in r.stdout.splitlines():
        out += [p for p in ligne.split("\t")[1:] if p]
    return out


def commit_moves(repo: Path, expected: set[str], msg: str) -> int:
    """Commit 1 : les mouvements SEULS, sans pathspec.

    Le pathspec portait la garantie « ne committer que ses propres mouvements »
    mais git le refuse sur un renommage de casse seule (#19159). La garantie
    est donc rendue autrement : l'ensemble stage est verifie AVANT le commit,
    et un chemin etranger fait refuser la passe sans rien committer.
    """
    etrangers = sorted({p for p in staged_paths(repo) if p not in expected})
    if etrangers:
        print("INDEX ETRANGER -- refus de committer. Chemins hors mouvements :")
        for p in etrangers:
            print("   ", p)
        return 1
    r = _git_run(repo, "commit", "-m", msg)
    if r.returncode != 0:
        print(f"[commit 1] echec : {(r.stdout + r.stderr).strip()[:300]}")
    return r.returncode


# ---------------------------------------------------------------------------
# --mapping : chargement (TSV ou commentaire d'issue)
# ---------------------------------------------------------------------------

MD_ROW_RE = re.compile(r"^\|\s*`([^`]+)`\s*\|\s*`([^`]+)`")


def load_mapping(src: str, repo: Path | None = None) -> list[tuple[str, str]]:
    repo = repo or repo_root()
    if src.startswith("issue:"):
        spec = src[len("issue:"):]
        _issue, _, cid = spec.partition("#")
        if not cid:
            raise SystemExit("forme attendue : issue:<N>#<id-commentaire>")
        r = subprocess.run(
            ["gh", "api", f"repos/jsboige/CoursIA/issues/comments/{cid}",
             "--jq", ".body"],
            cwd=repo, capture_output=True, text=True, encoding="utf-8",
            errors="replace")
        if r.returncode != 0:
            raise SystemExit(f"gh api a echoue : {r.stderr.strip()[:200]}")
        pairs: list[tuple[str, str]] = []
        for line in r.stdout.splitlines():
            m = MD_ROW_RE.match(line)
            if not m:
                continue
            old, new = m.group(1).strip(), m.group(2).strip()
            if old == new or "CONFORME" in line or "A TRANCHER" in line:
                continue
            pairs.append((old, new))
        if not pairs:
            raise SystemExit(f"aucune ligne de table exploitable dans {spec}")
        return pairs
    p = Path(src)
    pairs = []
    for line in p.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split("\t")
        if len(parts) < 2:
            continue
        old, new = parts[0].strip(), parts[1].strip()
        if old and new and old != new:
            pairs.append((old, new))
    if not pairs:
        raise SystemExit(f"aucune ligne exploitable dans {src}")
    return pairs


# ---------------------------------------------------------------------------
# Application des reecritures (I1 : au texte, garde structurelle apres coup)
# ---------------------------------------------------------------------------

#: Contexte de DOCUMENTATION d'un renommage (D2, #24807) : la forme ancienne
#: est le membre GAUCHE d'une expression de transformation. La reecrire ferait
#: `nouveau -> nouveau` et detruirait la phrase qui documente le geste
#: (mesure : PARITY-INVENTORY.md, 21 remplacements, `X -> Y` devenus `Y -> Y`).
#:
#: L'EXTENSION de carnet peut s'interposer entre la forme citee et le
#: marqueur : la forme citee est le plus souvent la TIGNE, sans extension, et le
#: texte continue par `.ipynb devient ...` (#28323). Sans cette tolerance, la
#: garde lisait `.ipynb` la ou elle attendait le marqueur, ne reconnaittait pas
#: `devient`, et la ligne d'historique du registre devenait
#: `Y-CSharp.ipynb devient Y-CSharp.ipynb` -- une tautologie qui FAUSSAIT
#: l'historique du renommage.
#:
#: Seule l'extension `.ipynb` est toleree : c'est la seule extension que le
#: pilote renomme. Un `.rst` ou un `.py` qui suivrait la forme n'ouvre aucun
#: contexte de documentation et reste un referent a reecrire.
_RENAME_DOC_CONTEXT = re.compile(
    r"\s*(?:\.ipynb)?\s*(?:->|=>|→|⟶|devient\b|renomm[ée]e?\s+en\b)",
    re.IGNORECASE,
)


def _doc_preserving_repl(new: str, source: str,
                         applied: list[int]) -> "callable":
    """Fonction de remplacement qui garde la forme ancienne lorsqu'elle est
    suivie d'un contexte de documentation de renommage.

    ``applied`` recoit le compte des remplacements REELLEMENT ecrits : une
    occurrence preservee est un match de ``subn`` comme un autre, et
    l'incrementer ferait annoncer a ``rewrite_file`` des remplacements qui
    n'ont pas eu lieu (reserve NanoClaw sur la review de #24819).
    """
    def _repl(m: re.Match) -> str:
        if _RENAME_DOC_CONTEXT.match(source, m.end()):
            return m.group(0)
        applied[0] += 1
        return new
    return _repl


def rewrite_file(p: Path, forms_list: list[RefForms]) -> int:
    """Reecrit AU TEXTE un fichier dont toutes les occurrences sont en surfaces
    autorisees. Rend le nombre de remplacements REELLEMENT effectues -- les
    occurrences preservees par le contexte de documentation (``X -> Y``) sont
    des matchs sans ecriture et ne comptent donc pas. Leve SystemExit si la
    garde structurelle echoue ; dans ce cas rien n'est ecrit.

    Sur un CSV de traduction, les hashs des textes reecrits sont rafraichis
    dans la meme passe (``_refresh_translation_hashes``) : ce sont les seuls
    octets touches en plus des sous-chaines remplacees.
    """
    raw = p.read_text(encoding="utf-8")
    edited = raw
    total = 0
    for _f, pat, _old, new in build_patterns(forms_list):
        applied = [0]
        edited = pat.sub(_doc_preserving_repl(new, edited, applied), edited)
        total += applied[0]
    if total == 0 or edited == raw:
        return 0
    if p.name.lower().endswith(".ipynb"):
        try:
            a, b = json.loads(raw), json.loads(edited)
            assert len(a.get("cells", [])) == len(b.get("cells", []))
            for ca, cb in zip(a.get("cells", []), b.get("cells", [])):
                assert ca.get("cell_type") == cb.get("cell_type")
                assert ca.get("execution_count") == cb.get("execution_count")
                if ca.get("cell_type") == "code":
                    assert ca.get("source") == cb.get("source"), "I2 : source de code modifiee"
                assert ca.get("outputs") == cb.get("outputs"), "I3 : sortie modifiee"
        except (ValueError, AssertionError, KeyError, TypeError) as e:
            raise SystemExit(f"I1/I2/I3 VIOLes sur {p} ({e}) : rien n'est ecrit")
    if p.suffix.lower() == ".csv":
        edited, n_hashes = _refresh_translation_hashes(raw, edited)
        if n_hashes:
            print(f"[hash] {p} : {n_hashes} cellule(s) de hash de traduction "
                  "rafraichie(s)")
    p.write_text(edited, encoding="utf-8", newline="")
    return total


# ---------------------------------------------------------------------------
# CSV de traduction : rafraichir les hashs des textes reecrits (#16231)
# ---------------------------------------------------------------------------
# Un CSV de synchro de traduction (schema T1, scripts/translation/) porte, par
# cellule de notebook, le texte de chaque langue et son hash :
# ``hash_<lang> = cell_hash(text_<lang>)``, et pour le pivot
# ``src_hash = hash_<pivot> = cell_hash(text_<pivot>)``. Reecrire un nom de
# carnet dans un texte sans rafraichir son hash laissait la ligne incoherente
# pour T2 (mesure : 45 anomalies nouvelles sur audio.csv pour un renommage de
# 30 carnets, #16231). ``rewrite_file`` etant l'entree unique des deux modes
# (--mapping commit 2 et --rebase-helper), le rafraichissement vit la et
# couvre l'un et l'autre.

#: Colonnes qui signent un CSV de synchro. Volontairement minimales : ni
#: l'ordre ni la presence des autres colonnes ne portent la semantique, et les
#: CSV legacy n'ont pas tous ``translate_policy`` ni ``src_hash_<lang>``.
_TRANSLATION_SIGNATURE = frozenset({"notebook", "src_hash", "text_fr", "hash_fr"})

_T2_MODULE: Any = None

_CSV_SPECIAL = re.compile(r'[",\n]')
_CSV_QUOTE = re.compile(r'"')


def _translation_hash_module() -> Any:
    """Le module T2 (``check_translation_sync``), source unique de ``cell_hash``.

    Import PAR CHEMIN et paresseux : ce module reste importable seul
    (``scripts/ci/creation_budget.py`` l'importe) et aucun hash n'est calcule
    tant qu'aucun CSV de traduction n'est reecrit. Une seconde copie de
    ``normalize`` divergerait en silence -- c'est le defaut meme que ce
    rafraichissement corrige -- donc module introuvable = SystemExit, rien
    n'est ecrit.
    """
    global _T2_MODULE
    if _T2_MODULE is None:
        path = (Path(__file__).resolve().parents[1] / "translation"
                / "check_translation_sync.py")
        spec = (importlib.util.spec_from_file_location(
            "_rename_notebooks_check_translation_sync", path)
            if path.is_file() else None)
        if spec is None or spec.loader is None:
            raise SystemExit(
                f"module de traduction introuvable ({path}) : hashs de CSV de "
                "traduction non rafraichissables, rien n'est ecrit")
        mod = importlib.util.module_from_spec(spec)
        sys.modules[spec.name] = mod
        spec.loader.exec_module(mod)
        _T2_MODULE = mod
    return _T2_MODULE


def _csv_field_spans(text: str) -> list[list[tuple[int, int, bool]]]:
    """Bornes de chaque champ d'un texte CSV, telles que le module ``csv`` le
    decoupe (dialecte d'ecriture de T1 : QUOTE_MINIMAL, LF, UTF-8 sans BOM).

    Rend, par enregistrement, la liste ``(debut, fin, entre_guillemets)`` ou
    ``text[debut:fin]`` est le CONTENU du champ, guillemets encadrants exclus
    (un guillemet litteral y reste double, comme a l'ecriture). Une ligne vide
    rend ``[]``, comme ``csv.reader``. Sert a remplacer un champ sans
    re-serialiser le fichier : hors ces bornes, rien ne bouge (I1).

    Leve ValueError sur toute structure que le module ``csv`` lirait
    autrement ; ``_csv_records`` compare les deux decoupages et l'appelant
    refuse d'ecrire au moindre desaccord.
    """
    records: list[list[tuple[int, int, bool]]] = []
    record: list[tuple[int, int, bool]] = []
    n = len(text)
    i = 0
    while True:
        start = i
        if i < n and text[i] == '"':
            i += 1
            while True:
                m = _CSV_QUOTE.search(text, i)
                if m is None:
                    raise ValueError("guillemet non ferme")
                if m.end() < n and text[m.end()] == '"':
                    i = m.end() + 1          # guillemet litteral double
                    continue
                break
            record.append((start + 1, m.start(), True))
            i = m.end()
            if i < n and text[i] not in ",\n":
                raise ValueError("caractere apres un guillemet fermant")
        else:
            m = _CSV_SPECIAL.search(text, i)
            i = m.start() if m else n
            record.append((start, i, False))
        if i >= n:
            records.append(record)
            break
        if text[i] == ",":
            i += 1
            continue
        # Fin d'enregistrement : une ligne vide est ``[]`` pour csv.reader.
        if len(record) == 1 and not record[0][2] and record[0][0] == record[0][1]:
            records.append([])
        else:
            records.append(record)
        record = []
        i += 1
        if i >= n:
            break
    return records


def _csv_records(text: str) -> tuple[list[list[str]], list[list[tuple[int, int, bool]]]]:
    """Valeurs (module ``csv``) et bornes (scanner local), verifiees l'une
    contre l'autre. Leve ValueError si les deux decoupages divergent."""
    spans = _csv_field_spans(text)
    values = list(csv.reader(io.StringIO(text, newline="")))
    if len(values) != len(spans):
        raise ValueError(f"{len(values)} enregistrement(s) csv, {len(spans)} au scanner")
    for vrow, srow in zip(values, spans):
        if len(vrow) != len(srow):
            raise ValueError(f"enregistrement a {len(vrow)} champ(s) csv, "
                             f"{len(srow)} au scanner")
        for val, (s, e, quoted) in zip(vrow, srow):
            raw_field = text[s:e]
            unescaped = raw_field.replace('""', '"') if quoted else raw_field
            if unescaped != val:
                raise ValueError(f"champ {raw_field[:40]!r} : csv={val[:40]!r}")
    return values, spans


def _refresh_translation_hashes(raw: str, edited: str) -> tuple[str, int]:
    """Rend ``(texte, nombre de cellules de hash rafraichies)``.

    Ne s'applique qu'a un CSV signe par ``_TRANSLATION_SIGNATURE`` ; tout autre
    fichier est rendu tel quel (comportement d'avant #16231). Regles, une par
    colonne invalidee par la reecriture :

    - ``hash_<lang>`` : recalcule (``cell_hash`` du texte T2) si ``text_<lang>``
      a ete reecrit ET que la cellule de hash n'etait pas vide ;
    - pivot de la ligne (``src_lang``, defaut ``fr``) : ``src_hash`` recalcule
      si ``text_<pivot>`` a ete reecrit et que ``src_hash`` n'etait pas vide ;
      ``hash_<pivot>`` suit la premiere regle (meme valeur que ``src_hash``) ;
    - ``src_hash_<lang>`` : avance au nouveau ``src_hash`` SEULEMENT si le pivot
      ET ``text_<lang>`` ont ete reecrits dans la meme passe et que la trace
      etait coherente avant (egale a l'ancien ``src_hash``). Une trace deja
      perimee le reste (le renommage ne blanchit pas une anciennete
      anterieure), et une traduction dont le texte n'a pas bouge garde sa
      trace : T2 la signale ``STALE_TRAD``, comme apres un ``--update`` de T1
      (meme convention, #20836).

    Une cellule de hash vide reste vide (on ne fabrique pas de trace), et un
    chemin reecrit dans ``notebook`` ne touche aucun hash. Toute structure non
    relisible, tout desaccord scanner/csv et toute modification hors des
    cellules visees leve SystemExit : rien n'est ecrit (fail-closed).
    """
    header_line = edited.split("\n", 1)[0]
    try:
        header_fields = next(csv.reader([header_line]), [])
    except csv.Error:
        return edited, 0                       # pas un CSV lisible : rien a faire
    if header_fields:
        header_fields = [header_fields[0].lstrip("\ufeff")] + header_fields[1:]
    if not _TRANSLATION_SIGNATURE <= set(header_fields):
        return edited, 0
    try:
        before, _ = _csv_records(raw)
        after, spans = _csv_records(edited)
    except (ValueError, csv.Error) as exc:
        raise SystemExit(f"CSV de traduction non relisible ({exc}) : rien n'est ecrit")
    if len(before) != len(after) or any(len(a) != len(b) for a, b in zip(after, before)):
        raise SystemExit("CSV de traduction : la reecriture a change la structure "
                         "(enregistrements/champs) -- rien n'est ecrit")
    header = list(after[0])
    if header:
        header[0] = header[0].lstrip("\ufeff")
    if len(set(header)) != len(header):
        raise SystemExit("CSV de traduction : en-tete a colonnes dupliquees -- "
                         "rien n'est ecrit")
    col = {name: k for k, name in enumerate(header)}
    cell_hash = _translation_hash_module().cell_hash
    pivot_defaut = _translation_hash_module().PIVOT_LANG
    hash_langs = [name[len("hash_"):] for name in header if name.startswith("hash_")]
    trace_langs = [name[len("src_hash_"):] for name in header
                   if name.startswith("src_hash_")]
    expected = [row[:] for row in after]
    edits: list[tuple[int, int, str]] = []
    for r in range(1, len(after)):
        arow, brow = after[r], before[r]
        if not arow:
            continue                          # ligne vide (csv.reader rend [])
        changed = {name for name in col if brow[col[name]] != arow[col[name]]}
        if not changed:
            continue
        pivot = (arow[col["src_lang"]] if "src_lang" in col else "") or pivot_defaut
        old_src = brow[col["src_hash"]]
        new_src = ""
        text_pivot = f"text_{pivot}"
        if text_pivot in changed and text_pivot in col and old_src:
            new_src = cell_hash(arow[col[text_pivot]])
        for lang in hash_langs:
            text_name = f"text_{lang}"
            if text_name not in col or text_name not in changed:
                continue
            old_hash = brow[col[f"hash_{lang}"]]
            if not old_hash or not arow[col[text_name]]:
                continue                      # hash vide : on ne fabrique rien
            new_hash = cell_hash(arow[col[text_name]])
            if new_hash == old_hash:
                continue
            expected[r][col[f"hash_{lang}"]] = new_hash
            edits.append((*spans[r][col[f"hash_{lang}"]][:2], new_hash))
        if not new_src:
            continue
        if old_src != new_src:
            expected[r][col["src_hash"]] = new_src
            edits.append((*spans[r][col["src_hash"]][:2], new_src))
        for lang in trace_langs:
            trace_name = f"src_hash_{lang}"
            if trace_name not in col or f"text_{lang}" not in changed:
                continue
            trace = brow[col[trace_name]]
            if trace and trace == old_src and trace != new_src:
                expected[r][col[trace_name]] = new_src
                edits.append((*spans[r][col[trace_name]][:2], new_src))
    if not edits:
        return edited, 0
    out = edited
    for start, end, value in sorted(edits, key=lambda e: e[0], reverse=True):
        out = out[:start] + value + out[end:]
    try:
        final, _ = _csv_records(out)
    except (ValueError, csv.Error) as exc:
        raise SystemExit(f"rafraichissement des hashs non relisible ({exc}) : "
                         "rien n'est ecrit")
    if final != expected:
        raise SystemExit("rafraichissement des hashs : la relecture ne rend pas "
                         "les valeurs attendues -- rien n'est ecrit")
    return out, len(edits)


LEDGER_HEADER = "ancien\tnouveau\tdate\tlane"


def _is_ledger_header(parts: list[str]) -> bool:
    """Vrai pour une ligne d'EN-TETE du registre, ou qu'elle se trouve.

    Le registre est un historique partage, appendu par plusieurs branches en
    parallele : deux branches qui le creent chacune ecrivent l'en-tete, et la
    fusion peut en laisser DEUX dans le meme fichier (mesure : en-tete
    repete a la ligne 230 de `docs/reference/rename-ledger.tsv`, la ligne 1
    portant la meme).

    Un lecteur qui saute seulement la premiere ligne (`splitlines()[1:]`)
    prend alors l'en-tete repete pour une entree de renommage : le couple
    `ancien` -> `nouveau` devient un couple de formes de reference, et le
    motif construit la-dessus reconnait le mot « ancien » dans TOUTE ligne
    de prose ajoutee. Le `--rebase-helper --apply` reecrirait alors « l'ancien
    nom du carnet » en « le nouveau nom du carnet », sans le signaler
    (#16231). L'en-tete se reconnait donc par sa FORME, partout ou il est --
    et pas seulement a la premiere ligne.

    On ne peut pas exiger que la premiere colonne soit un chemin `.ipynb` :
    le registre contient aussi des renommages de `.png` et de `.py`, qui
    sont precisement des references a reecrire.
    """
    return (len(parts) >= 2
            and parts[0].strip() == "ancien"
            and parts[1].strip() == "nouveau")


def append_ledger(pairs: list[tuple[str, str]], lane: str,
                  repo: Path | None = None, slug: str | None = None,
                  date: str | None = None) -> Path:
    """Ecrit les lignes du deplacement dans `rename-ledger.d/<date>-<slug>.tsv`.

    #30717 : le fichier gele `docs/reference/rename-ledger.tsv` ne recoit plus
    rien. Chaque deplacement ecrit son propre fichier -- deux PRs en vol ne
    se disputent alors aucune fin de fichier, donc le merge serveur de GitHub
    (qui n'honore pas `merge=union`) n'a plus rien a arbitrer. Le nom vient du
    `--ledger-slug` (defaut : la branche courante assainie).

    Rend le chemin ecrit, relatif a la racine du depot.
    """
    repo = repo or repo_root()
    stamp = date or datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d")
    path = rename_ledger_io.append_rows(
        repo, slug or _default_ledger_slug(repo),
        [(old, new, stamp, lane) for old, new in pairs], date=stamp)
    return path.relative_to(repo) if path.is_absolute() else path


def _default_ledger_slug(repo: Path) -> str:
    """Slug par defaut : la branche git courante, assainie."""
    r = subprocess.run(["git", "rev-parse", "--abbrev-ref", "HEAD"],
                       cwd=repo, capture_output=True, text=True,
                       encoding="utf-8", errors="replace")
    branch = (r.stdout or "").strip() if r.returncode == 0 else ""
    return rename_ledger_io.slug_from_branch(branch)


# ---------------------------------------------------------------------------
# Organes de fin de passe
# ---------------------------------------------------------------------------

def move_density_baseline_keys(pairs: list[tuple[str, str]],
                               repo: Path | None = None) -> list[str] | None:
    """Move the pedagogy-density baseline keys for a rename (#32047).

    Delegates to ``pedagogy_density.py --update-baseline --move-key OLD NEW``
    (value carried verbatim, no re-measure, canonical order, EOL preserved).
    Returns the repo-relative paths written (possibly empty), or ``None`` when
    the organ refused -- the caller must not commit a half-written baseline.
    """
    repo = repo or repo_root()
    density = repo / "scripts" / "notebook_tools" / "pedagogy_density.py"
    if not density.is_file():
        return []
    # Only the pairs the baseline actually keys: an unkeyed notebook has no
    # key to move, and the strict --move-key organ refuses an absent source.
    baseline = density.with_name("pedagogy_density_baseline.json")
    keyed: set[str] = set()
    try:
        if baseline.is_file():
            keyed |= set((json.loads(baseline.read_text(encoding="utf-8"))
                          .get("notebooks") or {}))
        fragments_dir = density.with_name("pedagogy_density_baseline.d")
        if fragments_dir.is_dir():
            for fragment in sorted(fragments_dir.glob("*.json")):
                try:
                    keyed |= set((json.loads(fragment.read_text(encoding="utf-8"))
                                  .get("notebooks") or {}))
                except (OSError, ValueError):
                    continue
    except (OSError, ValueError):
        return None
    pairs_to_move = [(old, new) for old, new in pairs if old in keyed]
    if not pairs_to_move:
        return []
    argv = [sys.executable or "python", str(density), "--update-baseline"]
    for old, new in pairs_to_move:
        argv += ["--move-key", old, new]
    r = subprocess.run(argv, cwd=repo, capture_output=True, text=True,
                       encoding="utf-8", errors="replace")
    if r.returncode != 0:
        print(f"[baseline] deplacement refuse rc={r.returncode} : "
              f"{(r.stdout + r.stderr).strip()[:300]}")
        return None
    written: list[str] = []
    for line in (r.stdout or "").splitlines():
        if not line.startswith("Baseline written: "):
            continue
        raw = line.split(": ", 1)[1].strip()
        try:
            rel = (repo / raw).resolve().relative_to(repo.resolve()).as_posix()
        except ValueError:
            continue
        if rel not in written:
            written.append(rel)
    return sorted(written)


def organ_argv() -> list[list[str]]:
    py = sys.executable or "python"
    base = "scripts/notebook_tools"
    return [
        [py, f"{base}/check_duplicate_notebook_index.py", "--base", "{BASE}"],
        [py, f"{base}/check_kernel_suffix_canon.py", "--base", "{BASE}"],
        [py, f"{base}/check_link_label_agreement.py", "--fail"],
        [py, f"{base}/check_notebook_navlinks.py", "--check", "--tracked-only"],
        [py, f"{base}/check_twin_parity.py", "--check"],
    ]


def run_organs(base_sha: str, repo: Path | None = None) -> int:
    repo = repo or repo_root()
    worst = 0
    for argv in organ_argv():
        cmd = [a.replace("{BASE}", base_sha) for a in argv]
        r = subprocess.run(cmd, cwd=repo, capture_output=True, text=True,
                           encoding="utf-8", errors="replace")
        tail = (r.stdout or r.stderr or "").strip().splitlines()[-1:]
        try:
            print(f"[organe] {Path(cmd[1]).name} -> rc={r.returncode} {' '.join(tail)}")
        except UnicodeEncodeError:
            # #28490 (defaut 2) : un caractere non encodable dans la sortie
            # d'un organe (U+FFFD issu de errors="replace" sur console cp1252)
            # ne doit pas interrompre la boucle -- les gardes restantes et le
            # verdict final doivent toujours tourner.
            print(f"[organe] {Path(cmd[1]).name} -> rc={r.returncode} <sortie non affichable>")
        worst = max(worst, r.returncode)
    return worst


# ---------------------------------------------------------------------------
# Rapport
# ---------------------------------------------------------------------------

def report(plan: Plan, pairs: list[tuple[str, str]]) -> None:
    print(f"== {len(pairs)} renommage(s) (commit 1 : git mv seuls)")
    for old, new in pairs:
        print(f"   {old}\n     -> {new}")
    print(f"== referents a reecrire (commit 2) : {len(plan.rewrites)} fichier(s)")
    for rel in sorted(plan.rewrites):
        print(f"   {rel} : {plan.rewrites[rel]} occurrence(s)")
    if plan.code_cells:
        print(f"== CELLULES DE CODE (I2 : jamais reecrites, re-execution C.2 due) : {len(plan.code_cells)}")
        for rel, i, old in plan.code_cells:
            print(f"   {rel} cell {i} cite `{old}`")
    if plan.outputs:
        print(f"== SORTIES COMMITTEES (I3 : jamais touchees) : {len(plan.outputs)}")
        for rel, i, old in plan.outputs:
            print(f"   {rel} cell {i} : `{old}`")
    if plan.mixed_refused:
        print(f"== FICHIERS REFUSES (surfaces melangees, fail-closed I2/I3) : {len(plan.mixed_refused)} -- passage manuel requis")
        for rel in plan.mixed_refused:
            print(f"   {rel}")
    if plan.path_refused:
        print(f"== LIENS RELATIFS REFUSES (changement de dossier, prefixe non recalculable, #19154) : {len(plan.path_refused)} -- passage manuel requis")
        for rel, old in plan.path_refused:
            print(f"   {rel} cite `{old}` dans un chemin relatif")
    if plan.fragmented:
        print(f"== REFERENCES FRAGMENTEES (source JSON scindee en elements) : {len(plan.fragmented)} -- manuel")
        for rel, i in plan.fragmented:
            print(f"   {rel} cell {i}")


# ---------------------------------------------------------------------------
# --rebase-helper : reecrire les lignes AJOUTEES qui citent un ancien nom
# ---------------------------------------------------------------------------

def rebase_helper(apply: bool, repo: Path | None = None) -> int:
    repo = repo or repo_root()
    if not (repo / LEDGER_RELPATH).is_file() and not (repo / LEDGER_DIR_RELPATH).is_dir():
        print("aucun registre de renommage : rien a faire")
        return 0
    renames: dict[str, str] = {}
    # #30717 : lecture de l'UNION (fichier gele + `rename-ledger.d/*.tsv`),
    # en-tete saute par sa forme dans chaque fichier.
    for row in rename_ledger_io.iter_rows(repo):
        renames[row.ancien] = row.nouveau
    if not renames:
        return 0
    diff = subprocess.run(
        ["git", "diff", "--unified=0", "origin/main...HEAD"],
        cwd=repo, capture_output=True, text=True, encoding="utf-8",
        errors="replace", check=True).stdout

    forms_list = [ref_forms(o, n) for o, n in renames.items()]
    # #27170 : memes formes courtes que le scan pour les stems indexes en
    # tete. Ici le git mv a deja eu lieu : l'unicite se mesure sur le nom
    # nouveau.
    ls = subprocess.run(["git", "-c", "core.quotePath=false", "ls-files"], cwd=repo, capture_output=True,
                        text=True, encoding="utf-8", errors="replace", check=True)
    _annotate_unique_names(forms_list, ls.stdout.splitlines(), new=True)
    touched: dict[str, int] = {}
    cur = None
    for line in diff.splitlines():
        if line.startswith("+++ b/"):
            cur = line[6:]
        elif line.startswith("+") and not line.startswith("+++") and cur:
            if any(pat.search(line[1:]) for _, pat, _, _ in build_patterns(forms_list)):
                touched[cur] = touched.get(cur, 0) + 1
    if not touched:
        print("aucune ligne ajoutee ne cite un ancien nom du registre")
        return 0

    total = 0
    for rel in sorted(touched):
        p = repo / rel
        if not p.is_file():
            continue
        if rel == LEDGER_RELPATH:
            # Le registre EST l'historique des renommages : le reecrire
            # reviendrait a effacer la memoire du geste.
            continue
        if rel.startswith(LEDGER_DIR_RELPATH + "/") or rel == LEDGER_DIR_RELPATH:
            # Meme raison pour les fichiers du repertoire (#30717).
            continue
        if rel.endswith(".ipynb"):
            # Fail-closed : sur un notebook en cours d'iteration, la decision
            # d'editer une cellule appartient a la lane qui la re-execute (C.2).
            print(f"   {rel} : {touched[rel]} ligne(s) ajoutee(s) -- MANUEL (notebook)")
            continue
        n = rewrite_file(p, forms_list) if apply else touched[rel]
        total += n
        print(f"   {rel} : {touched[rel]} ligne(s) ajoutee(s)"
              + (f"  [{n} remplacement(s) APPLIQUES]" if apply else "  [dry-run]"))
    print(f"total : {total} remplacement(s)" + ("" if apply else " (dry-run)"))
    return 0


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------

def main(argv: list[str] | None = None) -> int:
    # #28490 (defaut 2) : sous Windows, la sortie standard est cp1252 sans
    # PYTHONIOENCODING ; une sortie d'organe lue avec errors="replace" porte
    # alors U+FFFD et son affichage leve UnicodeEncodeError. Reconfigurer la
    # sortie du module en UTF-8 (replace) supprime l'erreur a la source.
    if hasattr(sys.stdout, "reconfigure"):
        try:
            sys.stdout.reconfigure(encoding="utf-8", errors="replace")
        except (ValueError, OSError):
            pass
    ap = argparse.ArgumentParser(
        description="Renommage canonique d'une serie : proposition, application "
                    "en 2 commits, reecriture des referents au texte.")
    ap.add_argument("--propose", metavar="DOSSIER")
    ap.add_argument("--prefix", default=None, metavar="PREFIXE",
                    help="filtre de --propose : ne proposer que les carnets de "
                         "la serie donnee (ex. QC-Py, Argumentation-Obs) ; le "
                         "prefixe est lu par naming_canon.SERIES_NUM_RE (c0337)")
    ap.add_argument("--mapping", metavar="TSV|issue:N#comment")
    ap.add_argument("--apply", action="store_true", help="sinon : dry-run")
    ap.add_argument("--allow-manual", action="store_true",
                    help="autoriser une application avec des references a traiter manuellement")
    ap.add_argument("--rebase-helper", action="store_true")
    ap.add_argument("--lane", default=os.environ.get("ROOSYNC_LANE", "unknown"))
    ap.add_argument("--ledger-slug", default=None, dest="ledger_slug",
                    help="nom du fichier de registre ecrit sous "
                         "docs/reference/rename-ledger.d/ (defaut : la branche "
                         "git courante, assainie)")
    a = ap.parse_args(argv)

    repo = repo_root()

    if a.propose:
        print(propose(a.propose, repo, prefix=a.prefix))
        return 0
    if a.rebase_helper:
        return rebase_helper(a.apply, repo)
    if not a.mapping:
        ap.error("--propose, --mapping ou --rebase-helper requis")

    pairs = load_mapping(a.mapping, repo)

    missing = [old for old, _ in pairs if not (repo / old).is_file()]
    if missing:
        print("FICHIERS INTROUVABLES (table perimee ?) :")
        for m in missing:
            print("   ", m)
        return 1
    targets = [new for _, new in pairs]
    collisions = sorted({n for n in targets if targets.count(n) > 1})
    if collisions:
        print("COLLISIONS dans la table :", collisions)
        return 1
    exist = conflicting_targets(pairs, repo)
    if exist:
        print("CIBLES DEJA PRESENTES :", exist)
        return 1
    for old, new in pairs:
        viol = target_violation(new.rsplit("/", 1)[-1])
        if viol:
            # La table est humaine, on execute ; mais une cible non canonique
            # promet un second renommage -- le dire, ne pas le taire.
            print(f"AVERTISSEMENT : {old} -> {new} : {viol} (second renommage attendu)")

    forms_list = [ref_forms(old, new) for old, new in pairs]
    plan = scan_referents(forms_list, repo)
    plan.moves = pairs
    report(plan, pairs)

    if not a.apply:
        print("\n[dry-run] rien n'a ete ecrit. Avant --apply : passer les hooks "
              "sur les fichiers ci-dessus (HOOKS PRE-COMMIT, en tete du module).")
        return 0

    pending = (f"mixed_refused={len(plan.mixed_refused)} "
               f"path_refused={len(plan.path_refused)} "
               f"code_cells={len(plan.code_cells)} "
               f"fragmented={len(plan.fragmented)}")
    if not a.allow_manual and (plan.mixed_refused or plan.path_refused
                               or plan.code_cells or plan.fragmented):
        print(f"VERDICT : application refusee, passage manuel requis ({pending})")
        return 1

    pre = subprocess.run(["git", "rev-parse", "HEAD"], cwd=repo,
                         capture_output=True, text=True, encoding="utf-8",
                         errors="replace", check=True).stdout.strip()

    # Garde d'arbre propre (review #17801 point 1) : un renommage ne committe
    # QUE ses propres fichiers. Tout le reste (scratch, sortie papermill, body
    # de PR, WIP d'une autre session) partirait dans le commit de referents.
    dirty = subprocess.run(["git", "status", "--porcelain"], cwd=repo,
                           capture_output=True, text=True, encoding="utf-8",
                           errors="replace").stdout.strip()
    if dirty:
        print("ARBRE NON PROPRE -- refus d'appliquer. Committer ou retirer avant :")
        print(dirty[:600])
        return 1

    # commit 1 : git mv seuls (R100 visibles, aucun contenu modifie). La garde
    # « ne committer que ses propres mouvements » vit dans `commit_moves` --
    # verification de l'ensemble stage, pas pathspec : git refuse un pathspec
    # des qu'un renommage de casse seule est dans l'index (#19159).
    expected: set[str] = set()
    try:
        for old, new in pairs:
            (repo / new).parent.mkdir(parents=True, exist_ok=True)
            expected.update(move_file(repo, old, new))
    except MoveError as exc:
        print(f"MOUVEMENT INTERROMPU : {exc}")
        print("Des renommages peuvent etre presents sur le disque SANS etre "
              "committes : les committer ou les retirer avant de relancer.")
        return 1
    msg1 = (f"rename(#16231): git mv purs ({len(pairs)} notebooks)\n\n"
            f"Table : {a.mapping}, pilotee par rename_notebooks.py.")
    if commit_moves(repo, expected, msg1) != 0:
        return 1

    # commit 2 : referents par surface, au texte -- add et commit nommes.
    # Le plan a ete scanne AVANT les git mv : un notebook deplace qui cite un
    # autre notebook deplace (lien de navigation entre voisins) y figure a son
    # ANCIEN chemin. Le reecrire la ou il vit desormais (crash FileNotFoundError
    # releve sur #18015).
    moved = dict(pairs)
    done = {}
    for rel in sorted(moved.get(r, r) for r in plan.rewrites):
        n = rewrite_file(repo / rel, forms_list)
        if n:
            done[rel] = n
    ledger_path = append_ledger(pairs, a.lane, repo, slug=a.ledger_slug)
    # #32047 : la baseline de densite deplace ses cles avec le renommage, sans
    # re-mesure (le contenu du carnet n'a pas change) et sans perdre les fins
    # de ligne du fichier.
    baseline_written = move_density_baseline_keys(pairs, repo)
    if baseline_written is None:
        print("BASELINE NON DEPLACEE -- refus d'appliquer le commit 2")
        return 1
    touched2 = sorted(done) + [str(ledger_path)] + baseline_written
    msg2 = (f"rename(#16231): referents reecrits par surface ({len(done)} fichiers)\n\n"
            f"Cellules de code citees : jamais reecrites (re-execution C.2 due).\n"
            f"Sorties commitees : jamais touchees.")
    subprocess.run(["git", "add", "--", *touched2], cwd=repo, check=True)
    r = subprocess.run(["git", "commit", "-m", msg2, "--", *touched2], cwd=repo,
                       capture_output=True, text=True, encoding="utf-8",
                       errors="replace")
    if r.returncode != 0:
        print(f"[commit 2] rien a committer ou echec : {(r.stdout + r.stderr).strip()[:300]}")
    print(f"[commit 2] {len(done)} fichier(s) reecrit(s) au texte")

    rc = run_organs(pre, repo)
    manual_status = f" ; en attente : {pending}" if a.allow_manual else ""
    print(f"VERDICT : organes rc={rc} (base = pre-rename {pre[:12]}){manual_status}")
    return rc


if __name__ == "__main__":
    sys.exit(main())
