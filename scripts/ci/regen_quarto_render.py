#!/usr/bin/env python3
"""Regenerate the Quarto ``project.render`` list in ``_quarto.yml``.

Quarto 1.7 does not expand ``**/README.md`` globs across nested directories in
``project.render`` (the glob matches only the root file). To render every
README of the pedagogical tree as HTML (Axe C of #4211, validated user
2026-07-05), we list every git-tracked ``README.md`` explicitly.

This script is idempotent: it rewrites only the ``project.render`` block,
preserving the rest of ``_quarto.yml`` byte-for-byte. It is meant to be run:
  - locally before ``quarto render`` (a developer check),
  - on CI as a pre-render step of ``quarto-pages-deploy.yml`` (so new READMEs
    appear on the site without a manual regen commit).

The .ipynb notebooks of the pilot subtree (``NOTEBOOK_SUBTREES``, currently
``Search/``) ARE rendered to HTML (EPIC #10921, Phase A #10923): they are
listed explicitly with the same mechanism. Rendering consumes the committed
outputs (rule C.2) without kernel re-execution and shows the code cells: the
root ``execute`` block carries ``enabled: false`` + ``echo: true`` (measured
firsthand on the pilot: a directory-scoped ``_quarto.yml`` is NOT applied to
.ipynb documents in Quarto 1.7.32, only the root project block is).

Usage:
    python scripts/ci/regen_quarto_render.py            # rewrite _quarto.yml in place
    python scripts/ci/regen_quarto_render.py --check    # exit 1 if drift (CI guard)
"""
from __future__ import annotations

import argparse
import ast
import json
import os
import posixpath
import re
import subprocess
import sys
import urllib.parse
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
QUARTO_YML = REPO_ROOT / "_quarto.yml"

# Files always rendered first (landing pages). Order matters for build log only.
LANDING_PAGES = [
    "index.qmd",
    "MyIA.AI.Notebooks/SciencesCalcul/index.qmd",
    "docs/curriculum/veille.qmd",
    "MyIA.AI.Notebooks/index.qmd",
    "MyIA.AI.Notebooks/Search/index.qmd",
    "MyIA.AI.Notebooks/Sudoku/index.qmd",
    "MyIA.AI.Notebooks/GameTheory/index.qmd",
    "MyIA.AI.Notebooks/Probas/index.qmd",
    "MyIA.AI.Notebooks/SciencesCalcul/Physique/index.qmd",
    "MyIA.AI.Notebooks/SciencesCalcul/Biologie/index.qmd",
    "MyIA.AI.Notebooks/SymbolicAI/SymPy/index.qmd",
    "docs/index.qmd",
    # Page parcours : deplacee de la racine vers docs/ (#13751, fenetre Quarto)
    # — la racine ne garde que index.qmd ; elle est listee explicitement.
    "docs/parcours.qmd",
    # Carte des prerequis (#27556) : page GENERE par
    # scripts/curriculum/generate_prereq_map.py depuis docs/curriculum/taxonomy/.
    # Listee ici pour survivre a la regeneration de la liste de rendu (meme
    # raison que docs/parcours.qmd : un ajout a la main dans _quarto.yml est
    # ecrase par cette regeneration avant chaque rendu de deploiement).
    "docs/curriculum/prerequis.qmd",
    # COURSE_CATALOG.generated.md est lie depuis index.qmd (L64) mais servi en
    # texte brut sinon : on le REND en HTML (verifie firsthand #10925 Q2 —
    # quarto render standalone -> HTML 176 Ko, exit 0, sans front-matter).
    # Le fichier catalogue lui-meme reste byte-identique (catalog-pr-hygiene R1 :
    # on rend le fichier committe, on ne le regenere jamais sur une branche).
    "COURSE_CATALOG.generated.md",
]

# READMEs in vendored / archived / LFS subtrees that must NOT render.
# - vendored: external Lean/Foundry libs (not our content)
# - archived: internal history (docs/archive, _archive-*, */archive/) — these
#   often start with '---' which Quarto mis-parses as YAML front-matter, and
#   they add no pedagogical value to the public site anyway.
EXCLUDE_MARKERS = (
    ".lake/packages",      # vendored Lean Mathlib checkouts
    "foundry-lib/lib",     # vendored Foundry lib
    "docs/archive",        # internal suivi history
    "_archive-",           # archived docker configs / snapshots
    "/archive/",           # any archive/ subdir (notebook families, scripts)
    "\\archive\\",
)

# Notebooks rendered to HTML (EPIC #10921). Pilot = Search (#10923 Phase A);
# tranche 2 = Sudoku + GameTheory + Probas (#10923, les 3 familles deja
# surfacees par la navbar — la nav ne doit mener a aucun non-rendu). The root
# execute block (_quarto.yml) already carries enabled: false + echo: true for
# every notebook — a directory-scoped _quarto.yml is NOT applied to .ipynb in
# Quarto 1.7.32 (measured firsthand), so no per-subtree override exists.
NOTEBOOK_SUBTREES = (
    "MyIA.AI.Notebooks/Search/",                 # pilote #10923 (111 rendus apres exclusions)
    "MyIA.AI.Notebooks/Sudoku/",                # tranche 2 #10923 (37)
    "MyIA.AI.Notebooks/GameTheory/",            # tranche 2 #10923 (56)
    "MyIA.AI.Notebooks/Probas/",                # tranche 2 #10923 (58)
    "MyIA.AI.Notebooks/CaseStudies/",            # tranche 15 #10923 (6)
    "MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/",             # tranche 19 #18423 (9 notebooks, complexite computationnelle)
    "MyIA.AI.Notebooks/NLP/",                    # tranche 19 #18423 (5, TAL/TALN)
    "MyIA.AI.Notebooks/SciencesCalcul/Physique/",                 # serie Physique numerique (EPIC #23161) -- Integrales deplaces de Probas/Applications/ (T1)
    "MyIA.AI.Notebooks/SciencesCalcul/Biologie/",             # serie Bio & Medecine (#28135) -- pli Dynamiques, fondation de la serie
    "MyIA.AI.Notebooks/SciencesCalcul/Droit/",                # serie Droit (#29888) -- pilote Successions de CDD, recherche bornee ; meme regime que Biologie, premiere serie du hub portee par un carnet
    "MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/",        # serie Mathematiques (#29871) -- premier dossier de l'entree Mathematiques du hub Sciences et calcul
    "MyIA.AI.Notebooks/SciencesCalcul/Geographie/",           # serie Geographie (#29880) -- pilote SIG-02 jointure choroplethe ; meme regime que Biologie et Droit, premiere serie du hub portee par un carnet
    "MyIA.AI.Notebooks/SymbolicAI/SymPy/",          # serie SymPy (#29532) -- etape 05, equation differentielle lineaire ; outil de calcul formel a cote de Lean
    "MyIA.AI.Notebooks/QuantConnect/",           # tranche 19 #18423 (203 rendus, 221 git-tracked - 18 sous /archive/ ; sous-familles : projects, Python, research, ML-Training-Pipeline, partner-course-quant-trading, kelly_lean)
    "MyIA.AI.Notebooks/GenAI/00-GenAI-Environment/",  # tranche 19 #18423 (6)
    "MyIA.AI.Notebooks/GenAI/3D/",                # serie 3D Pli 2 #19949 (2, NeRF from scratch + critique des limitations)
    "MyIA.AI.Notebooks/GenAI/AgentFramework/",  # dossier Agent Framework #34061
    "MyIA.AI.Notebooks/GenAI/Integrations-DotNet/Aspire/",  # tranche 18 #13581 (9, deplace depuis GenAI/Aspire/ en tranche T2 hub .NET) -- couvert aussi par Integrations-DotNet/ ci-dessous (dedup OK)
    "MyIA.AI.Notebooks/GenAI/Integrations-DotNet/",  # tranche 19 #18423 (15 sur 4 sous-familles : Aspire, CopilotSDK, EFCore, Orleans ; 9 deja couverts via Aspire ci-dessus, 6 nouveaux uniques)
    "MyIA.AI.Notebooks/GenAI/Audio/",            # tranche 15 #10923 (30)
    "MyIA.AI.Notebooks/GenAI/CaseStudies/",      # tranche 15 #10923 (4)
    "MyIA.AI.Notebooks/GenAI/FallacyDetection/", # tranche 13 #10923 (2, deplace depuis top-level FallacyDetection/ en tranche 1 #13581)
    "MyIA.AI.Notebooks/GenAI/FineTuning/",       # tranche 15 #10923 (5)
    "MyIA.AI.Notebooks/GenAI/Image/",            # tranche 15 #10923 (20)
    "MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/",  # tranche 15 #10923 (23)
    "MyIA.AI.Notebooks/GenAI/PostTraining/",     # tranche 15 #10923 (14)
    "MyIA.AI.Notebooks/GenAI/HumorDetection/",   # serie HumorDetection #20301 (1, introduction a la detection d'humour)
    "MyIA.AI.Notebooks/GenAI/RAG-et-Memoire-Semantique/",  # tranche 15 #10923 (1)
    "MyIA.AI.Notebooks/GenAI/Security/",         # tranche 19 #18423 (6, Control / Oversight / Tooling)
    "MyIA.AI.Notebooks/GenAI/SemanticKernel/",   # tranche 15 #10923 (20)
    "MyIA.AI.Notebooks/GenAI/Texte/",            # tranche 15 #10923 (21)
    "MyIA.AI.Notebooks/GenAI/Vibe-Coding/",      # tranche 15 #10923 (8)
    "MyIA.AI.Notebooks/GenAI/Video/",            # tranche 15 #10923 (21)
    "MyIA.AI.Notebooks/IIT/",                    # tranche 15 #10923 (56)
    "MyIA.AI.Notebooks/ML/",                     # tranche 15 #10923 (48)
    "MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/",                     # tranche 15 #10923 (21)
    "MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/",  # tranche 3 #10923 (25, EPITA Argumentum)
    "MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/",         # tranche 5 #10923 (26, RDF/OWL/SPARQL EPITA-Sub-symbolic)
    "MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/",               # tranche 14 #10923 (46 notebooks Z3/SMT)
    "MyIA.AI.Notebooks/SymbolicAI/SmartContracts/",    # tranche 14 #10923 (27 notebooks blockchain)
    "MyIA.AI.Notebooks/SymbolicAI/Tweety/",            # tranche 4 #10923 (32, manipulation arguments)
    "MyIA.AI.Notebooks/SymbolicAI/Planners/",          # tranche 6 #10923 (24)
    "MyIA.AI.Notebooks/ML/ApprentissageSymbolique/",  # tranche 6 #10923 (23)
    # SymbolicAI/Lean/ couvre aussi Mathematiques/Geometry/ depuis le re-parenting #18601
    # (ex SymbolicAI/Geometry/, tranche 19 #18423).
    "MyIA.AI.Notebooks/SymbolicAI/Lean/",             # tranche 13 #10923 (33 notebooks .ipynb pedagogique Lean)
    "MyIA.AI.Notebooks/cross-series/",                # tranche 13 #10923 (1)
    "MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression/",                 # tranche finale #18423 (1, codes prefixes Shannon-Fano -> Huffman)
    "MyIA.AI.Notebooks/SciencesCalcul/Physique/",                     # serie Physique #23161 (Jauge : Noether, jauge U(1)/SU(2), reseau de Wilson)
    # Prefix famille : couvre OR-tools-Stiegler.ipynb au niveau racine de
    # SymbolicAI/ (38 cellules, pedagogique). Les sous-repertoires deja
    # couverts par leurs entrees individuelles ci-dessus restent dedup
    # (precedent Integrations-DotNet/ <- Aspire/, tranche 18 #13581).
    "MyIA.AI.Notebooks/SymbolicAI/",                  # tranche finale #18423 (prefix famille, +1 racine)
    "MyIA.AI.Notebooks/SciencesCalcul/Informatique/Cryptography/",  # serie Cryptography #27081 (chiffrement homomorphe, preuves ZK ; carnet .NET BCL) ; sous-serie du hub Information et calcul #27092 (Carnet 04 post-quantique, #27369) -- entree unique, doublon retire (#31335)
    "MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/",  # serie InformationTheory #27077 (codage de canal, sous le hub SciencesCalcul/Informatique)
    "MyIA.AI.Notebooks/SciencesCalcul/Informatique/SignalProcessing/",  # serie SignalProcessing #27086 (carnet 02 convolution/filtrage, hub SciencesCalcul/Informatique)
    "MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/",  # serie Automata #27158 (automates et langages formels, jumeaux Python/C#)
    "MyIA.AI.Notebooks/SciencesCalcul/Informatique/Verification/",  # serie Verification #29533 (preuves Lean verifiees, deplacee de SymbolicAI/Lean/Verif le 2026-12-26 ; meme regime que les sous-series voisines du hub SciencesCalcul/Informatique)
)

# Notebook subtrees that must NOT render (archived families only — vendored
# subtrees are never git-tracked under these prefixes).
NOTEBOOK_EXCLUDE_MARKERS = (
    "/_archive/",
    "/archive/",
)

# Notebook files volontairement exclus du rendu HTML, avec raison mesurée.
# Vide depuis 2026-08-14 (issue #10968) : la pathologie qui motivait les 7
# exclusions — le filtre lua de Quarto 1.7.32 qui pend (CPU-bound, aucune
# sortie) sur les cellules echo:true dont une ligne de source se termine par
# \n et qui sont suivies d'un output display_data — est corrigee en Quarto
# 1.10.18 (pin CI mis a jour). Verifie firsthand (2026-08-14, standalone) :
#   - App-9b-EdgeDetection-CSharp.ipynb : 1.7.32 >= 15 min sans progression
#     -> 1.10.18 rend en ~6 s (HTML 4.88 MB).
#   - MGS-09-EverestRelief-CSharp / MGS-15-LandscapeAnalysis-CSharp : 1.10.18 rendent en
#     7 s / 3 s (leger vs lourd de la famille MetaGeneticSharp).
#   - Mini-repro minimal (1 cellule code, ligne de source terminant par \n +
#     1 display_data) : 1.7.32 pend, 1.10.18 rend en ~13 s.
# NB : pandoc n'est PAS en cause (reader + writer ipynb<->html en 0 s) ;
# c'est le filtre post-traitement de Quarto 1.7.32 (main.lua:9677, recherche
# de fenced-div ":::") qui boucle sur la combinaison source+display_data.
# L'ancienne liste des 7 (App-9b + MGS-4/8/9/11/14/15) est conservee dans
# l'historique git du fichier. Laisser ce tuple vide sauf raison mesuree.
NOTEBOOK_EXCLUDE_FILES = ()

# Notebooks git-tracks qui restent HORS perimetre de rendu, avec raison
# mesuree (#18423 : « le dire dans le script plutot que laisser implicite »).
# La garde uncovered_notebooks() verifie que c'est exactement la population
# non rendue : tout nouveau .ipynb hors sous-arbres ET hors cette liste fait
# rougir --check (le hole de couverture ne peut plus revenir silencieusement).
NOTEBOOKS_HORS_PERIMETRE = {
    # Outil interne de notation (GradeBookApp), pas un carnet de cours.
    "MyIA.AI.Notebooks/GradeBook.ipynb",
    # Recherche interne (validation e2e quant), hors publication pedagogique.
    "MyIA.AI.Notebooks/GenAI/_research/Research-02-e2e-quant-validation-Python.ipynb",
    # Recherche interne (pilote RAG04-BPE, parite tokenizer C#/Qwen), hors
    # publication pedagogique -- precedent e2e_quant_validation ci-dessus.
    "MyIA.AI.Notebooks/GenAI/_research/Research-01-RAG04-BPE-Parite-Natif-vs-Qwen-CSharp.ipynb",
    # Sondes d'outillage : reproduction du bug .NET #17361, smoke runtime.
    "scripts/notebook_tools/probes/dotnet-restore-bug-17361.ipynb",
    "scripts/notebook_tools/verify_runtime_smoke.ipynb",
    # Temoins d'integration de l'image d'apprentissage (#27545, pli 1.2) :
    # executes par le workflow learning-image-ghcr (#27546) dans le
    # conteneur pour prouver chaque famille de noyau, jamais rendus pour
    # le site -- precedent sondes d'outillage ci-dessus.
    "docker-configurations/notebook-runner/witness/witness-python3.ipynb",
    "docker-configurations/notebook-runner/witness/witness-global-313.ipynb",
    "docker-configurations/notebook-runner/witness/witness-net-csharp.ipynb",
    "docker-configurations/notebook-runner/witness/witness-net-fsharp.ipynb",
    "docker-configurations/notebook-runner/witness/witness-net-powershell.ipynb",
    "docker-configurations/notebook-runner/witness/witness-rust.ipynb",
    "docker-configurations/notebook-runner/witness/witness-lean4.ipynb",
    # Carnets temoins du test scan_media sur un vrai noyau (#30546) : donnees de
    # test, jamais rendues pour le site.
    "scripts/notebook_tools/tests/fixtures/scan_media_render_noyau/html_et_texte_meme_uri.ipynb",
    "scripts/notebook_tools/tests/fixtures/scan_media_render_noyau/html_markdown_meme_uri.ipynb",
    "scripts/notebook_tools/tests/fixtures/scan_media_render_noyau/image_natif_display.ipynb",
    "scripts/notebook_tools/tests/fixtures/scan_media_render_noyau/image_natif_expression_finale.ipynb",
    "scripts/notebook_tools/tests/fixtures/scan_media_render_noyau/texte_seul_expression_finale.ipynb",
    "scripts/notebook_tools/tests/fixtures/scan_media_render_noyau/texte_seul_print.ipynb",
}

# Sous-arbres `docs/` dont les `*.md` non-README sont rendus en HTML par
# Quarto (issue #18422, Axe C #4211 etendu des READMEs aux .md simples).
# Le constat (audit Playwright 2026-09-29) : la page docs/ du site sert ses
# liens .md en markdown brut, alors que les READMEs siblings sont rendus
# HTML. Meme mecanisme : lister explicitement dans project.render car Quarto
# 1.7 n'etend pas `**/*.md` dans project.render (cf. header du fichier).
# La garde `has_hr_separator` (#11451) s'applique a ces .md comme aux
# notebooks : 24.5 % des docs/*.md portent un `---` hr qui declenche
# le meme YAMLException (49 fichiers mesures au 2026-10-01, exclus du rendu).
# Memes EXCLUDE_MARKERS (archive, vendored) que les READMEs.
DOCS_MD_SUBTREES = ("docs/",)

# --- Garde de separateur horizontal `---` (issue #11451) --------------------
#
# Une ligne `---` seule dans une cellule markdown ouvre un bloc
# `yaml_metadata_block` ; le `---` d'une cellule suivante le referme. Quarto
# parse ce bloc en YAML (`readYamlFromMarkdown` -> `extractYaml`). Le contenu
# intermediaire est de la prose et des titres du type `### Interpretation : X`,
# que YAML lit comme des paires cle/valeur : `quarto render` s'arrete sur
# `YAMLException` et AUCUNE page du site n'est publiee.
#
# Mesure (2026-08-18) : au dernier build vert (98c877037, 2026-08-17T19:09Z) la
# render-list portait 118 notebooks ; le rollout #10923 (tranches 6 a 13) l'a
# portee a 348, dont 234 contiennent au moins un `---`. Deux pannes du site le
# meme jour, sur deux notebooks differents de cette classe (FallacyDetection-02
# corrige par #11629, puis SymbolicLearning SL-8). Quarto s'arretant a la
# PREMIERE erreur, les corriger un par un = une panne par notebook.
#
# La garde est SYNTAXIQUE et volontairement conservatrice : elle ne cherche pas
# a rejouer la logique d'appariement de Quarto (un modele js-yaml fidele rendait
# encore 4 faux positifs sur le lot vert de reference, cf. #11451). Elle se
# contente de la condition NECESSAIRE : pas de `---`, pas de bloc, pas de
# panne possible.
#
# Elle est AUTO-RESORBANTE : des qu'une famille est nettoyee (`---` -> `***`,
# meme rendu <hr> en Pandoc, aucune semantique YAML), ses notebooks
# reintegrent la render-list sans toucher a ce script.
_FENCE_RE = re.compile(r"^(```|~~~)")


def has_hr_separator(rel_path: str) -> bool:
    """True si un fichier (notebook .ipynb OU .md) porte un `---` hr separator.

    Detection issue #11451 (notebooks) etendue aux .md par #18422. Un `---`
    seul en debut de cellule-ligne (apres une ligne vide ou au tout debut)
    ouvre un bloc `yaml_metadata_block` que Quarto interprete en YAML ->
    `YAMLException` -> AUCUNE page publiee.

    Regles distinguees :
      - `.ipynb` : on parse le JSON et on itere sur `cells` (markdown uniquement)
      - `.md` : on lit le texte brut ligne par ligne (memes regles setext / fence)

    Dans les deux cas on ignore :
      - les `---` a l'interieur d'un bloc de code fence (``` ou ~~~)
      - les `---` qui SOULIGNENT du texte (titre setext H2) : seul un `---`
        precede d'une ligne vide ou du debut de cellule-ligne ouvre un bloc.
    """
    try:
        content = (REPO_ROOT / rel_path).read_text(encoding="utf-8")
    except OSError:
        return False  # fichier inexistant / illisible : laisser la CI trancher
    return _has_hr_separator_content(rel_path, content)


def _has_hr_separator_content(rel_path: str, content: str) -> bool:
    """Garde ``---`` sur un contenu deja lu (fichier d'une AUTRE revision).

    Meme semantique que ``has_hr_separator`` ; la separation existe pour juger
    le blob d'une revision (``git show rev:path``) sans le materialiser dans le
    worktree (#30669).
    """
    # Branche notebook (.ipynb) : JSON, on itere sur les cellules markdown
    if rel_path.endswith(".ipynb"):
        try:
            nb = json.loads(content)
        except ValueError:
            return False  # JSON invalide : laisser la CI trancher
        for cell in nb.get("cells", []):
            if cell.get("cell_type") != "markdown":
                continue
            src = cell.get("source")
            text = "".join(src) if isinstance(src, list) else (src or "")
            if _text_has_hr(text):
                return True
        return False
    # Branche markdown (.md) : texte brut, on scanne ligne a ligne
    if rel_path.endswith(".md"):
        return _text_has_hr(content)
    # Autres extensions : pas de garde
    return False


def _text_has_hr(text: str) -> bool:
    """Helper : True si le texte markdown porte un `---` hr separator.

    Reprend la logique de la garde #11451 : un `---` seul en debut de
    cellule-ligne (apres une ligne vide ou au tout debut) ouvre un bloc
    YAML. Les `---` dans un bloc fence ou en soulignement setext sont ignores.
    """
    lines = text.split("\n")
    in_fence = False
    for i, line in enumerate(lines):
        if _FENCE_RE.match(line.strip()):
            in_fence = not in_fence
            continue
        if in_fence:
            continue
        if line.rstrip() == "---":
            prev = lines[i - 1].strip() if i > 0 else ""
            if prev == "":
                return True
    return False


def git_tracked_notebooks() -> list[str]:
    """Return repo-relative POSIX paths of every git-tracked ``.ipynb`` under
    NOTEBOOK_SUBTREES, excluding archived subtrees.

    Same `git ls-files` + quote handling as ``git_tracked_readmes`` (raw UTF-8
    paths, single YAML wrap stays valid on every machine).
    """
    patterns = []
    for tree in NOTEBOOK_SUBTREES:
        patterns.append(tree + "*.ipynb")
        patterns.append(tree + "**/*.ipynb")
    out = subprocess.run(
        ["git", "-C", str(REPO_ROOT), "-c", "core.quotePath=false", "ls-files", *patterns],
        capture_output=True, text=True, encoding="utf-8", errors="replace", check=True,
    )
    paths = []
    for line in out.stdout.splitlines():
        p = line.strip()
        if not p:
            continue
        if any(bad in p for bad in NOTEBOOK_EXCLUDE_MARKERS):
            continue
        if p in NOTEBOOK_EXCLUDE_FILES:
            continue
        if has_hr_separator(p):
            continue  # cf. garde `---` ci-dessus (#11451)
        paths.append(p)
    # Sort for deterministic diffs (by path, case-insensitive)
    paths.sort(key=lambda s: s.lower())
    return paths


def all_tracked_notebooks() -> list[str]:
    """Enumeration exhaustive ``git ls-files '*.ipynb'``, POSIX, triee.

    Population de reference partagee par ``uncovered_notebooks()`` et
    ``hr_blocked_notebooks()`` : une marche pour deux lectures.
    """
    out = subprocess.run(
        ["git", "-C", str(REPO_ROOT), "-c", "core.quotePath=false", "ls-files", "*.ipynb"],
        capture_output=True, text=True, encoding="utf-8", errors="replace", check=True,
    )
    return sorted({p.strip() for p in out.stdout.splitlines() if p.strip()},
                  key=str.lower)


def _in_notebook_scope(p: str, hors=None) -> bool:
    """Un carnet qui n'est ni declare hors perimetre ni sous marqueur d'exclusion.

    ``hors`` permet d'evaluer le perimetre d'une AUTRE revision (#30669) ;
    par defaut, la liste de la tete.
    """
    if hors is None:
        hors = NOTEBOOKS_HORS_PERIMETRE
    return p not in hors and not any(
        bad in p for bad in NOTEBOOK_EXCLUDE_MARKERS)


def _is_uncovered(p: str, *, subtrees, hors, exclude_files,
                  hr_blocked: bool) -> bool:
    """Predicat PARTAGE par l'enumeration de la tete et celle d'une revision.

    Un carnet declare hors perimetre, archive ou ecarte par la garde `---`
    n'est pas un trou ; un carnet sous un sous-arbre rendu non plus. Les deux
    lectures (``uncovered_notebooks`` pour la tete, ``notebooks_uncovered_at``
    pour le merge-base, #30669) passent par ici : deux copies du predicat
    divergeraient, et un trou herite serait rapporte comme introduit.
    """
    if not _in_notebook_scope(p, hors):
        return False
    if hr_blocked:
        return False
    under_rendered = any(p.startswith(t) for t in subtrees)
    return not (under_rendered and p not in exclude_files)


def uncovered_notebooks() -> list[str]:
    """Git-tracked ``.ipynb`` neither rendered nor declared out-of-scope (#18423).

    Diff d'ensemble (un motif qui rate les noms pointes est un faux negatif) :
    enumeration exhaustive ``git ls-files '*.ipynb'``, moins la render-list,
    moins les archives (NOTEBOOK_EXCLUDE_MARKERS), moins
    NOTEBOOKS_HORS_PERIMETRE, moins les carnets ecartes par la garde `---`
    (#11451). Tout residu = trou de couverture : un sous-arbre a ajouter, ou
    une exclusion a declarer.

    Les carnets hr-bloques ne sont **pas** des trous : ``git_tracked_notebooks``
    les ecarte par construction, la garde est auto-resorbante, et le seul geste
    possible -- retirer le `---` du carnet -- est un choix de contenu, pas de
    perimetre. Les rapporter ici fait rougir la garde en permanence sur un etat
    legitime (mesure 2026-10-10 : ``Lean-12-Sensitivity-Theorem-Lean-Python.ipynb``, seul
    ecarte du sous-arbre SymbolicAI/Lean, et la cause du rouge de la jambe
    `Smoke test` de `quarto-render-list-freshness.yml`). Ils sont rendus a part
    par ``hr_blocked_notebooks()``, a titre informatif.

    Ce residu est celui de l'arbre COURANT. En contexte de PR, le test
    ``test_real_repo_has_no_uncovered_notebook`` ne fait echouer que sur les
    trous INTRODUITS, via ``introduced_uncovered_notebooks()`` (#30669).
    """
    rendered = set(git_tracked_notebooks())
    return [p for p in all_tracked_notebooks()
            if p not in rendered
            and _is_uncovered(p, subtrees=NOTEBOOK_SUBTREES,
                              hors=NOTEBOOKS_HORS_PERIMETRE,
                              exclude_files=NOTEBOOK_EXCLUDE_FILES,
                              hr_blocked=has_hr_separator(p))]


def _git_notebook_paths_at(rev: str) -> list[str]:
    """Chemins ``*.ipynb`` de l'arbre de ``rev`` (aucun blob demande).

    Le filtre est applique en Python, PAS par un pathspec : dans
    ``git ls-tree``, un joker ne traverse pas les repertoires
    (``git ls-tree -r HEAD -- '*.ipynb'`` rend 0 ligne sur ce depot avec git
    2.48.1, la ou ``git ls-files '*.ipynb'`` en rend 2445 -- mesure du 05/12).
    Un filtre par pathspec ne se verrait pas : il rendrait la garde inerte en
    la faisant passer pour stricte.
    """
    out = subprocess.run(
        ["git", "-C", str(REPO_ROOT), "-c", "core.quotePath=false",
         "ls-tree", "-r", "--name-only", rev],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
        check=True,
    )
    return sorted({p.strip() for p in out.stdout.splitlines()
                   if p.strip().endswith(".ipynb")},
                  key=str.lower)


def _git_blob_id(rev: str, rel_path: str) -> str | None:
    """Identifiant du blob ``rel_path`` a ``rev``, ``None`` s'il n'y existe pas.

    ``rev-parse rev:path`` lit l'arbre du commit, jamais le worktree : le
    resultat ne depend pas de l'etat local du fichier.
    """
    out = subprocess.run(
        ["git", "-C", str(REPO_ROOT), "-c", "core.quotePath=false",
         "rev-parse", "--verify", "-q", f"{rev}:{rel_path}"],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    return out.stdout.strip() or None


def _has_hr_separator_at(rev: str, rel_path: str) -> bool:
    """Garde ``---`` evaluee sur le contenu du fichier A ``rev``.

    Un carnet que la PR n'a pas edite a le meme blob a la base et a la tete :
    la lecture du worktree est alors exacte et gratuite (aucun telechargement
    dans un clone partiel). Un blob different est lu a la revision -- un
    fichier, jamais la population -- et si git ne peut pas le rendre, on
    retombe sur la copie du worktree.
    """
    if _git_blob_id(rev, rel_path) == _git_blob_id("HEAD", rel_path):
        return has_hr_separator(rel_path)
    try:
        shown = subprocess.run(
            ["git", "-C", str(REPO_ROOT), "show", f"{rev}:{rel_path}"],
            capture_output=True, text=True, encoding="utf-8", errors="replace",
            check=True,
        )
    except (subprocess.CalledProcessError, OSError):
        return has_hr_separator(rel_path)
    return _has_hr_separator_content(rel_path, shown.stdout)


_NOTEBOOK_PERIMETER_NAMES = (
    "NOTEBOOK_SUBTREES",
    "NOTEBOOKS_HORS_PERIMETRE",
    "NOTEBOOK_EXCLUDE_FILES",
)


def _notebook_perimeter_at(rev: str) -> dict:
    """Perimetre de rendu tel qu'il est DEFINI a ``rev``.

    Les trois constantes sont lues dans la version du module A ``rev``
    (``git show rev:scripts/ci/regen_quarto_render.py``, ``ast.literal_eval`` --
    jamais d'execution). Une PR qui retire un sous-arbre de
    ``NOTEBOOK_SUBTREES`` ne peut donc pas se cacher derriere le perimetre de
    la tete. Module illisible ou forme inattendue : constantes de la tete pour
    la constante concernee, et le repli est ecrit ici plutot que tu.
    """
    perimeter = {
        "NOTEBOOK_SUBTREES": NOTEBOOK_SUBTREES,
        "NOTEBOOKS_HORS_PERIMETRE": NOTEBOOKS_HORS_PERIMETRE,
        "NOTEBOOK_EXCLUDE_FILES": NOTEBOOK_EXCLUDE_FILES,
    }
    try:
        shown = subprocess.run(
            ["git", "-C", str(REPO_ROOT), "show",
             f"{rev}:scripts/ci/regen_quarto_render.py"],
            capture_output=True, text=True, encoding="utf-8", errors="replace",
            check=True,
        )
        tree = ast.parse(shown.stdout)
    except (subprocess.CalledProcessError, OSError, SyntaxError, ValueError):
        return perimeter
    for node in tree.body:
        if isinstance(node, ast.Assign):
            names = [t.id for t in node.targets if isinstance(t, ast.Name)]
            value = node.value
        elif isinstance(node, ast.AnnAssign) and isinstance(node.target, ast.Name):
            names = [node.target.id]
            value = node.value
        else:
            continue
        for name in names:
            if name not in _NOTEBOOK_PERIMETER_NAMES or value is None:
                continue
            try:
                perimeter[name] = ast.literal_eval(value)
            except ValueError:
                continue
    return perimeter


def notebooks_uncovered_at(rev: str, candidates: list[str]) -> set[str]:
    """Sous-ensemble de ``candidates`` qui etaient DEJA des trous a ``rev``.

    Sert au calcul ``uncovered(tete) - uncovered(merge-base)`` de #30669 : un
    carnet present a la base et decouvert a la tete est HERITE, pas introduit.
    Le perimetre est celui de ``rev`` (cf. ``_notebook_perimeter_at``) ; la
    garde ``---`` est lue sur le contenu de ``rev`` (cf.
    ``_has_hr_separator_at``). Une base illisible rend l'ensemble VIDE : rien
    n'est declare herite, donc l'assertion reste pleine -- jamais un vert par
    vacuite.
    """
    wanted = list(dict.fromkeys(candidates))
    if not wanted:
        return set()
    try:
        at_rev = set(_git_notebook_paths_at(rev))
    except (subprocess.CalledProcessError, OSError):
        return set()
    present = [p for p in wanted if p in at_rev]
    if not present:
        return set()
    perimeter = _notebook_perimeter_at(rev)
    return {p for p in present
            if _is_uncovered(p, subtrees=perimeter["NOTEBOOK_SUBTREES"],
                             hors=perimeter["NOTEBOOKS_HORS_PERIMETRE"],
                             exclude_files=perimeter["NOTEBOOK_EXCLUDE_FILES"],
                             hr_blocked=_has_hr_separator_at(rev, p))}


def pull_request_merge_base() -> tuple[str | None, str]:
    """``(merge-base, motif)`` de la revision courante, en contexte de PR.

    Contexte de PR = ``GITHUB_EVENT_NAME == "pull_request"`` et un
    ``GITHUB_BASE_REF`` non vide, ce que GitHub Actions pose. Sur un push
    (``main``) et en local, rend ``(None, motif)`` : l'assertion pleine est
    celle de ``main``, et elle ne depend pas d'un geste local.

    La base visee est ``origin/<base_ref>`` ; la reference locale du meme nom
    est acceptee en repli (depot jouet, poste de travail), et ``origin/main``
    en dernier recours pour une base empilee que le fetch borne de
    ``Scripts Tests`` ne tire pas (T-K ne tire que ``refs/heads/main``).
    Aucune ref resolvable, ou aucun merge-base : ``(None, motif)`` --
    fail-closed, jamais un vert par vacuite.
    """
    event = os.environ.get("GITHUB_EVENT_NAME", "")
    if event != "pull_request":
        return None, ("hors contexte de PR (GITHUB_EVENT_NAME="
                      + (event or "absent")
                      + ") : assertion pleine sur l'arbre")
    base_ref = os.environ.get("GITHUB_BASE_REF", "").strip()
    if not base_ref:
        return None, "PR sans GITHUB_BASE_REF : assertion pleine (fail-closed)"
    refs = [f"origin/{base_ref}", base_ref]
    if base_ref != "main":
        refs.append("origin/main")
    tried = []
    for ref in refs:
        probe = subprocess.run(
            ["git", "-C", str(REPO_ROOT), "rev-parse", "--verify", "-q",
             f"{ref}^{{commit}}"],
            capture_output=True, text=True, encoding="utf-8", errors="replace",
        )
        if probe.returncode != 0:
            tried.append(ref + " (absente)")
            continue
        merged = subprocess.run(
            ["git", "-C", str(REPO_ROOT), "merge-base", ref, "HEAD"],
            capture_output=True, text=True, encoding="utf-8", errors="replace",
        )
        if merged.returncode == 0 and merged.stdout.strip():
            return merged.stdout.strip(), f"merge-base({ref}, HEAD)"
        tried.append(ref + " (merge-base introuvable)")
    return None, ("merge-base introuvable pour " + ", ".join(tried)
                  + " : assertion pleine (fail-closed)")


def introduced_uncovered_notebooks() -> tuple[list[str], str]:
    """``(trous que la revision courante INTRODUIT, motif)`` (#30669).

    En contexte de PR (cf. ``pull_request_merge_base``) rend
    ``uncovered(tete) - uncovered(merge-base)`` : un trou de ``main`` dont la
    PR herite ne la fait plus rougir, et un carnet que la PR ajoute sans le
    couvrir (ou sans le declarer) reste rouge.

    Hors contexte de PR, et quand le merge-base n'est pas resolvable, rend
    ``uncovered(tete)`` tel quel : l'assertion pleine reste celle de ``main``.
    """
    uncovered = uncovered_notebooks()
    merge_base, reason = pull_request_merge_base()
    if not uncovered or merge_base is None:
        return uncovered, reason
    inherited = notebooks_uncovered_at(merge_base, uncovered)
    introduced = [p for p in uncovered if p not in inherited]
    return introduced, (f"{reason} : {len(inherited)} trou(s) herite(s) de la "
                        f"base, {len(introduced)} introduit(s)")


def hr_blocked_notebooks() -> list[str]:
    """Carnets de cours ecartes du rendu par la garde `---` (#11451).

    Compteur informatif : un carnet ecarte est absent du site **sans** qu'aucune
    exclusion ne le declare -- c'est le seul endroit ou cet ecart est visible.
    La garde etant auto-resorbante, retirer le `---` du carnet le reintegre au
    rendu au tirage suivant, sans toucher aux constantes de perimetre.
    """
    return [p for p in all_tracked_notebooks()
            if _in_notebook_scope(p) and has_hr_separator(p)]


def git_tracked_readmes() -> list[str]:
    """Return repo-relative POSIX paths of every git-tracked README.md,
    excluding vendored and archived subtrees."""
    # `-c core.quotePath=false`: without it, git quotes non-ASCII paths
    # (accents/spaces) as "\303\251..." AND wraps them in double-quotes under
    # CI's default core.quotePath=true. The emitter below wraps again -> doubled
    # quotes ("" ... "") -> broken YAML in _quarto.yml (CI Quarto Pages Deploy
    # failure since 2026-07-05). Forcing false yields raw UTF-8 paths, so the
    # single wrap below stays valid YAML on every machine (CI or local).
    out = subprocess.run(
        ["git", "-C", str(REPO_ROOT), "-c", "core.quotePath=false", "ls-files", "*README.md"],
        capture_output=True, text=True, encoding="utf-8", errors="replace", check=True,
    )
    paths = []
    for line in out.stdout.splitlines():
        p = line.strip()
        if not p or p == "README.md":
            continue  # root handled separately (added with explicit form)
        # Skip vendored / archived subtrees
        if any(bad in p for bad in EXCLUDE_MARKERS):
            continue
        paths.append(p)
    # Sort for deterministic diffs (by path, case-insensitive)
    paths.sort(key=lambda s: s.lower())
    return paths


def git_tracked_docs_md() -> list[str]:
    """Return repo-relative POSIX paths of every git-tracked ``*.md`` under
    DOCS_MD_SUBTREES, excluding vendored/archived subtrees and files with a
    ``---`` hr separator (issue #11451, applique aux .md comme aux notebooks).

    Memes garde-fous que ``git_tracked_readmes`` :
      - ``-c core.quotePath=false`` (paths UTF-8 bruts, cf. commentaires ci-dessus)
      - ``EXCLUDE_MARKERS`` (archive, vendored)
      - ``has_hr_separator`` (#11451) : exclut les 49 fichiers mesurant un hr
        en debut de cellule-ligne (24.5 % du corpus au 2026-10-01). La garde
        est AUTO-RESORBANTE : un futur passage qui convertit `---` en `***`
        reintegre le fichier sans toucher a ce script.
      - Exclusion des README.md (deja comptabilises par ``git_tracked_readmes``
        pour rester single-source-of-truth).
    """
    patterns = []
    for tree in DOCS_MD_SUBTREES:
        patterns.append(tree + "*.md")
        patterns.append(tree + "**/*.md")
    out = subprocess.run(
        ["git", "-C", str(REPO_ROOT), "-c", "core.quotePath=false", "ls-files", *patterns],
        capture_output=True, text=True, encoding="utf-8", errors="replace", check=True,
    )
    paths = []
    for line in out.stdout.splitlines():
        p = line.strip()
        if not p or p == "README.md":
            continue
        if p.endswith("/README.md"):
            continue  # READMEs geres par git_tracked_readmes()
        if any(bad in p for bad in EXCLUDE_MARKERS):
            continue
        if has_hr_separator(p):
            continue  # cf. garde `---` ci-dessus (#11451)
        paths.append(p)
    # Sort for deterministic diffs (by path, case-insensitive)
    paths.sort(key=lambda s: s.lower())
    return paths


def unmerged_paths() -> list[str]:
    """Chemins en conflit dans l'index, dedoublonnes et tries (#20055).

    Pendant un merge non resolu, l'index porte trois etages pour un meme
    chemin (1=base, 2=ours, 3=theirs) et ``git ls-files`` le rend donc une
    fois par etage : l'enumeration produit des doublons silencieux dans la
    render-list. Mesure du fait fondateur sur un depot jouet :

        git ls-files '*README.md'            -> README.md (x3)
        git diff --name-only --diff-filter=U -> README.md (x1)

    ``--diff-filter=U`` est donc l'instrument retenu : il nomme le chemin une
    fois, ce qui est exactement ce qu'un message d'erreur doit rendre.
    """
    out = subprocess.run(
        ["git", "-C", str(REPO_ROOT), "-c", "core.quotePath=false", "diff", "--name-only", "--diff-filter=U"],
        capture_output=True, text=True, encoding="utf-8", errors="replace", check=True,
    )
    return sorted({line.strip() for line in out.stdout.splitlines() if line.strip()},
                  key=str.lower)


def render_sections() -> dict[str, list[str]]:
    """Sections ordonnees de la render-list, dans leur ordre d'emission.

    Une seule enumeration par section : ``build_render_block`` et
    ``duplicate_render_entries`` consomment le meme dictionnaire, donc la
    garde anti-doublon voit exactement ce qui sera ecrit.
    """
    return {
        "landing": list(LANDING_PAGES),
        "readmes": ["README.md", *git_tracked_readmes()],
        "docs": git_tracked_docs_md(),
        "notebooks": git_tracked_notebooks(),
    }


def duplicate_render_entries(
    sections: dict[str, list[str]] | None = None,
) -> list[tuple[str, str]]:
    """Entrees repetees *dans une meme section* de la render-list (#20055).

    Un doublon intra-section est la signature d'un index non resolu (cf.
    ``unmerged_paths``) : le chemin y apparait une fois par etage.

    Le meme chemin present dans DEUX sections differentes reste legitime :
    ``docs/reference/branch-cleanup-manifest.README.md`` figure a la fois dans
    la section READMEs (motif ``*README.md``) et dans la section docs/*.md sur
    ``main``. La garde ne porte donc que sur le doublon intra-section -- sans
    cette distinction, elle refuserait un etat legitime du depot.
    """
    if sections is None:
        sections = render_sections()
    dupes: list[tuple[str, str]] = []
    for label, entries in sections.items():
        seen: set[str] = set()
        for entry in entries:
            if entry in seen:
                dupes.append((label, entry))
            else:
                seen.add(entry)
    return dupes


def _emit_entry(lines: list[str], emitted: set[str], path: str) -> None:
    """Ajoute ``- "path"`` sauf si le chemin est deja emis (#22274).

    Le meme fichier peut apparaitre dans deux sections : un
    ``docs/reference/*.README.md`` satisfait le motif ``*README.md`` **et** le
    motif ``docs/*.md``. Quarto ne rend le document qu'une fois, mais la liste
    generee portait les deux lignes, et le doublon faisait echouer toute
    comparaison « nombre d'entrees == nombre d'entrees uniques ». La premiere
    section gagne (ordre d'emission : landing, readmes, docs, notebooks) ; le
    dedup ne s'applique qu'a l'**emission**, jamais a
    ``duplicate_render_entries``, qui garde son role de signal d'index non
    resolu *intra*-section (#20055).
    """
    if path in emitted:
        return
    emitted.add(path)
    lines.append(f'    - "{path}"')


def build_render_block(sections: dict[str, list[str]] | None = None) -> list[str]:
    """Build the YAML lines for the project.render list.

    ``sections`` permet a l'appelant de fournir une enumeration deja faite
    (cf. ``render_sections``) : la garde anti-doublon et l'emission portent
    alors sur la meme liste, au lieu de deux enumerations qui pourraient
    diverger entre deux appels a git.

    Chaque chemin est emis **au plus une fois** (#22274) : un fichier present
    dans deux sections n'est rendu qu'une fois par Quarto, et la liste generee
    doit le refleter, sinon elle ne satisfait pas son propre critere de
    fraicheur (« autant d'entrees que d'entrees uniques »).
    """
    if sections is None:
        sections = render_sections()
    readmes = sections["readmes"]
    docs_md = sections["docs"]
    notebooks = sections["notebooks"]
    emitted: set[str] = set()

    lines = ["project:", "  type: site", "  output-dir: _site", "  render:"]
    # Landing pages (qmd) + catalogue genere (rendu HTML, cf. LANDING_PAGES)
    lines.append("    # Landing pages (.qmd) + COURSE_CATALOG.generated.md (rendu HTML).")
    for entry in sections["landing"]:
        _emit_entry(lines, emitted, entry)
    # READMEs (explicit list — globs do not expand in Quarto 1.7, see header)
    lines.append("    # README.md rendus en HTML (Axe C #4211). Liste explicite")
    lines.append("    # (regeneree par scripts/ci/regen_quarto_render.py) car Quarto 1.7")
    lines.append("    # n'etend pas le glob **/README.md sur les sous-repertoires.")
    # Aucun compteur n'est ecrit ici (ni pour les READMEs, ni pour les docs/*.md,
    # ni pour les notebooks) : un total dans un fichier genere se perime a chaque
    # merge, et deux PRs qui ajoutent des carnets en meme temps soit conflicent
    # sur la ligne, soit fusionnent proprement un total FAUX (arbitrage ai-01
    # #19901, cas mesure #19579). La liste triee qui suit fusionne sans conflit.
    lines.append("    # Archives et libs vendored EXCLUES (history interne, non pedagogique).")
    for p in readmes:
        _emit_entry(lines, emitted, p)
    # docs/*.md (non-README) rendus en HTML (issue #18422, etend Axe C #4211).
    # Meme mecanisme que les READMEs : liste explicite par garde de Quarto 1.7
    # (cf. header). Les fichiers avec `---` hr sont exclus (garde #11451,
    # auto-resorbante : un futur passage `---` -> `***` les reintegre sans
    # toucher a ce script).
    if docs_md:
        lines.append("    # docs/*.md rendus en HTML (issue #18422). Meme mecanisme")
        lines.append("    # que les READMEs : liste explicite (globs non etendus en Quarto 1.7).")
        lines.append("    # Garde `---` (#11451) appliquee auto-resorbante.")
        for p in docs_md:
            _emit_entry(lines, emitted, p)
    # Notebooks rendered to HTML (EPIC #10921, pilote Search #10923). Explicit
    # list (globs do not expand in Quarto 1.7, see README comment above).
    if notebooks:
        lines.append("    # Notebooks rendus en HTML (EPIC #10921, pilote Search #10923).")
        lines.append("    # Liste explicite — globs non etendus en Quarto 1.7.")
        lines.append("    # Execution desactivee + echo: true au niveau racine (_quarto.yml).")
        lines.append("    # Sous-arbres rendus : " + ", ".join(sorted(NOTEBOOK_SUBTREES)) + ".")
        for p in notebooks:
            _emit_entry(lines, emitted, p)
    return lines


def _parse_block_entries(yml_text: str) -> set[str]:
    """Return the set of render-list paths currently present in ``yml_text``.

    The block is the ``project:`` top-level section; we scan for any line
    of the form ``    - "path"`` (the comment lines are skipped by the regex
    because they don't match the entry pattern). Used by ``--check`` to name
    the missing/stale entries on rouge, not just say "stale" (#19895).
    """
    out: set[str] = set()
    in_block = False
    for line in yml_text.splitlines():
        if line.startswith("project:"):
            in_block = True
            continue
        if in_block:
            if line and not line.startswith((" ", "\t", "#", "-")):
                # A new top-level key ends the project block.
                break
            m = re.match(r'\s*-\s+"([^"]+)"\s*$', line)
            if m:
                out.add(m.group(1))
    return out


def _section_of(entry: str) -> str:
    """Return the section a render-list entry belongs to.

    Used by ``--check`` to label each named diff with its section, so the
    reviewer doesn't have to re-derive it from NOTEBOOK_SUBTREES by hand.
    """
    if entry in LANDING_PAGES:
        return "landing"
    if entry.endswith("README.md") or entry == "README.md":
        return "readmes"
    if entry.startswith("docs/") and entry.endswith(".md"):
        return "docs"
    return "notebooks"


def replace_render_block(yml_text: str, new_block_lines: list[str]) -> str:
    """Replace the project: {...} block at the top of _quarto.yml.

    The block runs from the first ``project:`` line up to (but not including)
    the next top-level key (``site:``). Everything after is preserved.
    """
    lines = yml_text.splitlines(keepends=True)
    start = None
    end = len(lines)
    top_keys = ("site:", "format:", "execute:", "lang:", "notebook-preview:",
                "editor:", "website:", "book:", "manuscript:", "server:")
    for i, line in enumerate(lines):
        if line.startswith("project:"):
            start = i
            continue
        if start is not None and line and not line.startswith((" ", "\t", "#", "-")):
            if any(line.startswith(k) for k in top_keys):
                end = i
                break
    if start is None:
        raise SystemExit("_quarto.yml: no 'project:' block found")
    # Rebuild: new block + original tail (from `end` onward)
    new_block = "\n".join(new_block_lines) + "\n"
    tail = "".join(lines[end:])
    return new_block + tail


# --- Regle render-list-vs-README (#13025, suite audit #10921 c.5418776353) --
#
# Mesure Playwright 2026-08-26 : les READMEs de series continuent de lier les
# .ipynb bruts alors que le site ne sert QUE les rendus (un lien .ipynb sur
# Pages = 404 ; Search : 21 liens .ipynb au README, rendus .html siblings
# presents ; RL : 11 liens, rendus manquants). L'experience apprenant
# dominante etait la page JSON brute -- exactement le defect que l'EPIC
# #10921 demandait d'etreindre, ressuscite a chaque nouvelle serie.
#
# REGLE : la render-list doit couvrir 100% des notebooks listes dans les
# READMEs des series rendues. Concrenement, tout lien notebook d'un README
# sous un NOTEBOOK_SUBTREES doit mener soit a un rendu .html (cible dans la
# render-list), soit rester une source brute EXPLICITE (notebook exclu du
# rendu par la garde `---` #11451 ou hors sous-arbre rendu). Les READMEs hors
# sous-arbres rendus (ex. QuantConnect/) forment la population « source
# brute » documentee -- nonverifies par cette garde.
_IPYNB_LINK_RE = re.compile(r"\]\(([^)\s]+?\.ipynb(?:[?#][^)\s]*)?)\)")
_HTML_LINK_RE = re.compile(r"\]\(([^)\s]+?\.html(?:[?#][^)\s]*)?)\)")


def _normalise_readme_target(base: Path, href: str) -> str:
    """Return a repository-relative POSIX path with ``..`` resolved.

    Le href est decode de son percent-encoding avant resolution : sur
    github.com le navigateur decode, donc ``Cr%C3%A9ateur%20de%20mail.ipynb``
    vise reellement ``Créateur de mail.ipynb``. La comparaison litterale
    produisait un faux positif BROKEN sur les README liençant des carnets
    a accents/espaces (2 violations fantomes sur main, mesurees le 25/10).

    La query et le fragment sont retires **avant** le decodage : un lien
    ``carnet.ipynb#section`` ou ``carnet.ipynb?raw=1`` designe le fichier, pas
    un nom qui contiendrait ``#`` ou ``?``. L'ordre est celui de
    ``check_docs_index.py`` (split avant ``unquote``) ; le prendre a l'envers
    laisserait un ``%23`` decode en ``#`` dans le chemin. Mesure du 25/10 sur
    563 README : **0** lien relatif ``.ipynb``/``.html`` portant ``#`` ou ``?``
    -- la classe est latente, pas active, mais elle produirait un BROKEN
    fantome au premier lien ancre.
    """
    path_part = href.split("#", 1)[0].split("?", 1)[0]
    return posixpath.normpath(
        (base / urllib.parse.unquote(path_part)).as_posix()
    )


def readme_link_violations(
    pr_added_files: set[str] | None = None,
) -> list[tuple[str, str, str]]:
    """Return [(readme, class, detail)] for README link drift.

    Classes (post-#18911 arbitration, 2026-10-09):
      HTML_404  -- a relative `.html` link whose target is NOT committed in the
                   repository: github.com serves a 404, because the Quarto
                   renders live only on the Pages deployment and are never
                   committed to the tree. This is the class the guard protects.
      BROKEN    -- a `.ipynb` link whose target does not exist on disk (a dead
                   link on github.com too).

    `.ipynb` links are NOT violations: the reference navigation is github.com,
    where a README that links a notebook in `.ipynb` opens the notebook viewer.
    The site is the component that adapts — Quarto rewrites project-target
    `.ipynb` links to their render at build time (gesture 3 of the same
    arbitration). The former `STALE_LINK` class (`.ipynb` target listed in
    project.render) and `DEAD_RENDER` are retired: `DEAD_RENDER` is subsumed by
    `HTML_404` (a `.html` link to a notebook that is not rendered is a 404 on
    github.com like any other uncommitted `.html`).

    UNRENDERED targets (file exists but excluded from the render list by the
    #11451 `---` guard or by an exclude marker) are NOT violations: they are
    the documented raw-source population (reported by --check-readme-links as
    a tally so the sweep stays honest, but the fix is notebook-side).

    ``pr_added_files`` (#19631) is retained for the CLI/dumper contract: it no
    longer affects the violation set (the PR-added-notebook false positive was
    specific to the retired `STALE_LINK` class), only the informational
    `unrendered` tally in :func:`report_readme_links`.
    """
    readmes = [p for p in git_tracked_readmes()
               if any(p.startswith(t) for t in NOTEBOOK_SUBTREES)]
    out: list[tuple[str, str, str]] = []
    for rel_readme in sorted(readmes):
        text = (REPO_ROOT / rel_readme).read_text(encoding="utf-8", errors="replace")
        base = Path(rel_readme).parent
        for m in _IPYNB_LINK_RE.finditer(text):
            href = m.group(1)
            if href.startswith(("http://", "https://", "#", "mailto:")):
                continue  # absolute/anchor links are out of scope
            norm = _normalise_readme_target(base, href)
            if not (REPO_ROOT / norm).exists():
                out.append((rel_readme, "BROKEN", href))
            # else: valid raw-source link -- the github.com reference form
        for m in _HTML_LINK_RE.finditer(text):
            href = m.group(1)
            if href.startswith(("http://", "https://", "#", "mailto:")):
                continue
            norm = _normalise_readme_target(base, href)
            if not (REPO_ROOT / norm).exists():
                out.append((rel_readme, "HTML_404", href))
    return out


def report_readme_links(pr_added_files: set[str] | None = None) -> int:
    """Print the README-link audit and exit 1 on HTML_404/BROKEN.

    Violations (post-#18911 arbitration): an `.html` link whose render is not
    committed (404 on github.com), and a `.ipynb` link whose target is absent.
    A `.ipynb` link to an existing notebook is valid, rendered or not.

    ``pr_added_files`` (#19631) is retained for the CLI/dumper contract; it no
    longer changes the violation set, only the ``unrendered`` tally below.
    """
    rendered = set(git_tracked_notebooks())
    if pr_added_files:
        # A notebook added by this PR has no Pages render yet, so counting it
        # as rendered would understate the raw-source tally below. This feeds
        # that tally only: ``readme_link_violations`` no longer reads
        # ``pr_added_files`` (its only consumer was the retired STALE_LINK
        # class), so the violation set is unchanged by this branch.
        rendered -= pr_added_files
    readmes = [p for p in git_tracked_readmes()
               if any(p.startswith(t) for t in NOTEBOOK_SUBTREES)]
    unrendered = 0
    for rel_readme in sorted(readmes):
        text = (REPO_ROOT / rel_readme).read_text(encoding="utf-8", errors="replace")
        base = Path(rel_readme).parent
        for m in _IPYNB_LINK_RE.finditer(text):
            href = m.group(1)
            if href.startswith(("http://", "https://", "#", "mailto:")):
                continue  # absolute/anchor links are out of scope
            norm = _normalise_readme_target(base, href)
            if norm not in rendered and (REPO_ROOT / norm).exists():
                unrendered += 1
    violations = readme_link_violations(pr_added_files=pr_added_files)
    for rel_readme, cls, href in violations:
        print(f"::error::{cls} {rel_readme} -> {href}", file=sys.stderr)
    n_readmes = len(readmes)
    print(f"README-link audit: {n_readmes} rendered-subtree READMEs, "
          f"{len(violations)} violation(s), {unrendered} raw-source link(s) "
          "(excluded from render -- garde #11451 or hors sous-arbre).")
    return 1 if violations else 0


def _load_added_files(path: str | None) -> set[str]:
    """Read PR-added files list (one POSIX path per line, blank lines ignored).

    Used by ``--pr-added-files`` (#19631) so the readme-ipynb-links-guard
    workflow can hand the scanner the set of files added by the PR, so the
    base-vs-head delta collapses to 0 on links targeting PR-added notebooks
    (the founding case : CB-00 README -> CB-00.ipynb added by PR #19310).
    """
    if not path:
        return set()
    added = set()
    with open(path, encoding="utf-8") as f:
        for line in f:
            p = line.strip()
            if p:
                added.add(p)
    return added


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Regenerate Quarto render list or check it for staleness."
    )
    ap.add_argument("--check", action="store_true",
                    help="exit 1 if _quarto.yml render list is stale")
    ap.add_argument("--check-readme-links", action="store_true",
                    help="exit 1 if a rendered-subtree README links a .html "
                         "whose target is not committed (HTML_404, a 404 on "
                         "github.com) or a .ipynb whose source is missing "
                         "(BROKEN). A .ipynb link is valid (#18911)")
    ap.add_argument("--pr-added-files", default=None, metavar="PATH",
                    help="file listing PR-added paths (one per line, POSIX). "
                         "Retained for the CLI/dumper contract (#19631); since "
                         "#18911 it no longer changes the violation set -- only "
                         "the informational `unrendered` tally.")
    args = ap.parse_args()

    # Garde 1 (#20055) : un index non resolu fait rendre a `git ls-files` un
    # chemin une fois par etage (1=base, 2=ours, 3=theirs). Toutes les
    # enumerations de la render-list passant par git, regenerer dans cet etat
    # ecrit des doublons silencieux. On refuse, en nommant les chemins.
    conflicted = unmerged_paths()
    if conflicted:
        print("::error::index non resolu (merge en cours) : " + ", ".join(conflicted)
              + " -- resoudre le conflit avant de regenerer la render-list : "
                "`git ls-files` enumere sinon un chemin une fois par etage "
                "d'index (#20055)", file=sys.stderr)
        return 1

    if args.check_readme_links:
        return report_readme_links(pr_added_files=_load_added_files(args.pr_added_files))

    sections = render_sections()
    # Garde 2 (#20055) : la meme entree deux fois *dans une meme section*. Le
    # meme chemin dans deux sections differentes reste legitime (cf.
    # duplicate_render_entries) -- la garde ne vise que l'intra-section.
    dupes = duplicate_render_entries(sections)
    if dupes:
        print("::error::entree dupliquee dans la render-list : "
              + ", ".join(f"{entry} (section {label})" for label, entry in dupes)
              + " -- une entree repetee dans une meme section vient d'un index "
                "non resolu (#20055)", file=sys.stderr)
        return 1

    new_block = build_render_block(sections)
    current = QUARTO_YML.read_text(encoding="utf-8")
    proposed = replace_render_block(current, new_block)

    if args.check:
        new_entries = _parse_block_entries(proposed)
        cur_entries = _parse_block_entries(current)
        added = sorted(new_entries - cur_entries, key=str.lower)
        removed = sorted(cur_entries - new_entries, key=str.lower)
        if added or removed:
            lines: list[str] = ["::error::_quarto.yml render list is stale (#19895):"]
            if added:
                lines.append(
                    f"::error::  +{len(added)} added (in tree, missing from "
                    f"_quarto.yml) :"
                )
                for p in added[:20]:
                    lines.append(f"::error::    + [{_section_of(p)}] {p}")
                if len(added) > 20:
                    lines.append(
                        f"::error::    ... and {len(added) - 20} more"
                    )
            if removed:
                lines.append(
                    f"::error::  -{len(removed)} removed (listed in _quarto.yml, "
                    f"absent from tree) :"
                )
                for p in removed[:20]:
                    lines.append(f"::error::    - [{_section_of(p)}] {p}")
                if len(removed) > 20:
                    lines.append(
                        f"::error::    ... and {len(removed) - 20} more"
                    )
            lines.append(
                "::error::Run: python scripts/ci/regen_quarto_render.py "
                "(regen re-ecrit le bloc). Sur conflit de merge, garder la "
                "version de main et re-regen (la liste est un artefact genere, "
                "cf. issue #19895)."
            )
            print("\n".join(lines), file=sys.stderr)
            return 1
        n = len(sections["readmes"])
        n_docs = len(sections["docs"])
        nb = len(sections["notebooks"])
        uncovered = uncovered_notebooks()
        if uncovered:
            print("::error::notebooks git-tracks ni rendus ni declares hors "
                  "perimetre : " + ", ".join(uncovered)
                  + " -- ajouter le sous-arbre a NOTEBOOK_SUBTREES ou declarer "
                    "l'exclusion dans NOTEBOOKS_HORS_PERIMETRE (#18423)",
                  file=sys.stderr)
            return 1
        print(f"_quarto.yml render list up to date "
              f"({n} READMEs, {n_docs} docs/*.md, {nb} notebooks, "
              f"{len(NOTEBOOKS_HORS_PERIMETRE)} declares hors perimetre, "
              f"{len(hr_blocked_notebooks())} ecartes par la garde `---`).")
        return 0

    QUARTO_YML.write_text(proposed, encoding="utf-8")
    n = len(sections["readmes"])
    n_docs = len(sections["docs"])
    nb = len(sections["notebooks"])
    print(f"_quarto.yml updated: render list now includes "
          f"{n} READMEs, {n_docs} docs/*.md, {nb} notebooks.")
    return 0


if __name__ == "__main__":
    try:
        rc = main()
    except SystemExit:
        raise
    except Exception as e:
        print(f"::error::regen_quarto_render crashed: {type(e).__name__}: {e}", file=sys.stderr)
        sys.exit(2)
    raise SystemExit(rc)
