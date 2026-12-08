#!/usr/bin/env python3
"""Inventaire canonique des notebooks : noms, kernels, cibles et collisions.

Issu de l'issue #15488 (W0 de #5081 / #11840). Le dépôt ne peut pas dérouler
un renommage global fiable à partir de regex partielles : sur `origin/main`,
les notebooks se répartissent en parsed / non parsed / kernel connu / kernel
inconnu / suffixe reconnu / exception justifiée. Cette W0 produit
l'inventaire déterministe qui rend les vagues de renommage réservables et
vérifiables — sans renommer de notebook dans cette PR.

Le parseur partage sa grammaire avec `naming_canon.py` (centralisé par #15503
depuis `check_duplicate_notebook_index`) : `INDEX_RE`, `LANG_SUFFIXES`,
`index_key`, `strip_lang` y sont définis. Aucune duplication de regex.

La mesure est une fonction de la **seule révision mesurée** : la liste des
carnets ET leur contenu sont lus dans `<base>` (via `git ls-tree` et
`git cat-file --batch`), jamais dans l'arbre local. Un checkout en retard ne
peut donc pas changer le résultat (#23623).

Chaque entrée porte sa classe ET la raison de cette classe (`reason`, code
avant `:`). Un noyau est « connu » quand son nom est dans la table des
familles (langues du dépôt + noyaux d'environnement déclarés, chacun avec sa
source publiée, #29039) ; un noyau lu et absent de la table reste « inconnu »
et son carnet tombe en `ambigu`. La sortie JSON porte l'identité de
l'instrument exécuté (`instrument`) : une mesure se publie avec elle.

Usage:
    python scripts/notebook_tools/inventory_notebook_names.py --base origin/main
    python scripts/notebook_tools/inventory_notebook_names.py --base origin/main --json
    python scripts/notebook_tools/inventory_notebook_names.py --self-test

Sortie : 0 = inventaire produit ; 1 = erreur d'invocation / dénombrement ≠ baseline.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import threading
from pathlib import PurePosixPath

# Ajoute le root du dépôt au sys.path pour permettre l'absolu
# `from scripts.notebook_tools.check_duplicate_notebook_index import ...`.
# Pas de manipulation permanente — strictement locale au module.
_REPO_ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if _REPO_ROOT not in sys.path:
    sys.path.insert(0, _REPO_ROOT)

# Grammaire importée du canon de nommage (#15503 a centralisé LANG_SUFFIXES +
# INDEX_RE dans naming_canon.py partagé entre gardes). Le parseur reste UNIQUE
# dans le dépôt (cf #15488 body). Si l'import échoue, message d'erreur lisible.
try:
    from scripts.notebook_tools.naming_canon import (
        INDEX_RE,
        LANG_SUFFIXES,
        SERIES_NUM_RE,
        index_key,
        strip_lang,
    )
except ImportError as e:
    sys.stderr.write(
        "error: inventory_notebook_names.py depends on naming_canon "
        "(INDEX_RE, LANG_SUFFIXES, SERIES_NUM_RE, index_key, strip_lang). "
        "Run from repo root. Original: %s\n" % e
    )
    sys.exit(2)

# Suffixes de plateformes / externes / vendored — classifiés en `exception`
# (jamais absorbés silencieusement dans « non conforme »).
_PLATFORM_HINTS = ("QuantConnect/projects",)
_VENDORED_HINTS = (".lake/packages", "_peters", "foundry-lib", "Z3.Linq")
_EXTERNAL_HINTS = ("docs/archive", "docs/ledgers", "jsboigeEPF", "jsboigeECE", "jsboigeEpita")
_STUDENT_HINTS = ("jsboigeEPF/", "jsboigeECE/", "jsboigeEpita/")

# Temoins du notebook-runner Docker (`docker-configurations/notebook-runner/
# witness/`). Ces carnets temoignent d'un kernel, ils ne sont pas des
# carnets de cours : ils sortent du corpus pedagogique par une REGLE
# EXPLICITE (chemin), pas par deduction (absence de prefixe de nom).
# Mesure du 2026-11-28 (#29039) : 7 temoins, dont 3 classes `ambigu` par
# kernel inconnu (`.net-fsharp`, `.net-powershell`, `global-3.13`) -- ils
# etaient comptes dans le bucket du canon alors qu'ils sont hors corpus.
_WITNESS_HINTS = ("docker-configurations/notebook-runner/witness/",)

# Table des familles de noyaux (#29039, canon #5081).
#
# Un noyau porte une LANGUE (`metadata.language_info.name`, lue dans le
# carnet) : c'est elle que le suffixe de noyau du canon contraint
# (`-Python`, `-CSharp`, `-Lean`, `-Rust`). La table dit, pour chaque nom
# de noyau, a quelle FAMILLE il appartient. Le noyau est « connu » quand
# son nom y est ; un noyau lu et absent de la table reste « inconnu » et
# le carnet tombe en `ambigu` (controle negatif de #15488, conserve).
#
# Historique des ajouts, tous apres MESURE : la liste d'origine ignorait
# `.net-csharp` (245 carnets), `coursia-ml-training` (49) et `pyphi` (10,
# serie IIT) — lus depuis les kernelspecs mais classes « kernel inconnu »
# (2026-10-29, #23175), alors que `naming_canon.py` les documentait deja
# comme kernels mesures du depot ; `coursia-py313` (prefixe, couvre le
# `-argu` publie dans kernels-runtime.md ; 2026-11-13, #5081) ; `rust`
# (2026-11-22, #23175 : 26 kernelspec `rust` poses par la vague de portage
# Python->Rust, 18 classes ambigus, l'entree padding-nommage du registre
# anti-entropie passait de 25 a 46 sur ce seul artefact d'instrument).
#
# 2026-11-28 (#29039) : la liste unique de prefixes devient DEUX tables.
# La mesure du corpus (`origin/main` 8c1391e8b7d, 2266 carnets, 39 noms
# de kernelspec distincts) dit que 16 noyaux d'environnement, publies dans
# le depot, manquaient a la table : 23 carnets au nom canonique etaient
# classes `ambigu` pour cette seule raison. Chaque ligne porte la SOURCE
# qui publie le nom — la table ne s'elargit pas par sympathie, seulement
# par mesure publiee, et un test relit chaque source.
#
# 2026-12-08 (#30552) : `coursia-argumentanalysis`, env conda dedie de la
# serie SymbolicAI/ArgumentAnalysis. Le kernelspec a ete pose par #31140
# (merge le 08/12 a 08:09Z) et le nom est publie dans
# `docs/reference/kernels-runtime.md` (rangee de versions + section « Env
# dedie ArgumentAnalysis »). Sans cette ligne, les 21 carnets Python de la
# serie tombaient en `ambigu` par `noyau-inconnu` : l'entree
# `padding-nommage` du registre anti-entropie est passee de 0 a 21 sur ce
# seul artefact d'instrument, mesure sur l'arbre aligne `8fe63d0ff1`. Le
# depot n'avait pas regresse, l'instrument ne connaissait pas le noyau.
#
# Familles canoniques : (prefixe, famille). Les langues du depot.
# `conda` est python : l'unique noyau `conda-torch` du corpus declare
# `language_info.name == python` (mesure du 2026-11-28).
_KERNEL_FAMILY_PREFIXES = (
    ("python", "python"),
    ("dotnet-interactive", "csharp"),
    (".net-csharp", "csharp"),
    ("csharp", "csharp"),
    (".net-fsharp", "fsharp"),
    ("fsharp", "fsharp"),
    (".net-powershell", "powershell"),
    ("pwsh", "powershell"),
    ("lean", "lean"),
    ("rust", "rust"),
    ("ir", "r"),
    ("julia-", "julia"),
    ("javascript", "javascript"),
    ("java", "java"),
    ("typescript", "typescript"),
    ("sas", "sas"),
    ("sql", "sql"),
    ("soql", "soql"),
    ("xcube", "xcube"),
    ("xeus", "xeus"),
    ("conda", "python"),
)

# Noyaux d'environnement du corpus : (nom, famille, source publiee).
# Leur nom ne dit pas la langue (`gametheory-wsl`, `ict-py313`, ...) : la
# famille a ete MESUREE dans un carnet porteur (`language_info.name`), et
# le nom est PUBLIE dans le document cite. Deux noyaux sont publies par le
# seul catalogue genere (colonne `kernel`), sans rangee de version dans
# `kernels-runtime.md` : `basicpitch-t4` et `coursia-genai-audio`.
# `leandojo-v2` est un noyau PYTHON (mesure), bien que son nom commence
# par `lean` : le plus long prefixe gagne, il n'est plus range a tort
# dans la famille Lean.
_KERNEL_LOCAL = (
    ("arviz110", "python", "docs/reference/kernels-runtime.md"),
    ("basicpitch-t4", "python", "COURSE_CATALOG.generated.json"),
    ("coursia-argumentanalysis", "python", "docs/reference/kernels-runtime.md"),
    ("coursia-drift", "python", "docs/reference/kernels-runtime.md"),
    ("coursia-genai-audio", "python", "COURSE_CATALOG.generated.json"),
    ("coursia-ml-training", "python", "docs/reference/kernels-runtime.md"),
    ("coursia-py313", "python", "docs/reference/kernels-runtime.md"),
    ("dia-tts", "python", "docs/reference/kernels-runtime.md"),
    ("difflogic-sl12", "python", "docs/reference/kernels-runtime.md"),
    ("gametheory-wsl", "python", "docs/reference/kernels-runtime.md"),
    ("global-3.13", "python", "docs/reference/kernels-runtime.md"),
    ("gsplat310", "python", "docs/reference/kernels-runtime.md"),
    ("ict-py313", "python", "docs/reference/kernels-runtime.md"),
    ("leandojo-v2", "python", "MyIA.AI.Notebooks/SymbolicAI/Lean/README.md"),
    ("mert2-gpu", "python", "docs/reference/kernels-runtime.md"),
    ("ml313-cuda", "python", "docs/reference/kernels-runtime.md"),
    ("pipecat-kokoro", "python", "docs/reference/kernels-runtime.md"),
    ("py310-gpu", "python", "docs/reference/launch-buttons.md"),
    ("py311-po2028", "python", "docs/reference/kernels-runtime.md"),
    ("pyphi", "python", "docs/reference/kernels-runtime.md"),
    ("rvc-wsl", "python", "docs/reference/kernels-runtime.md"),
    ("sheetsage2-gpu", "python", "docs/reference/kernels-runtime.md"),
    ("smartcontracts", "python", "docs/reference/kernels-runtime.md"),
)

# Table de recherche : prefixes les plus longs d'abord — le PREMIER match
# gagne, donc `javascript` l'emporte sur `java` et `leandojo-v2` sur `lean`.
_KERNEL_FAMILIES = tuple(sorted(
    list(_KERNEL_FAMILY_PREFIXES) + [(n, f) for n, f, _ in _KERNEL_LOCAL],
    key=lambda pf: -len(pf[0])))
#: source publiee de chaque noyau local declare : nom -> document.
_KERNEL_SOURCES = {nom: source for nom, _famille, source in _KERNEL_LOCAL}

# Classification finale — chaque notebook est classifié dans exactement 1 case.
# La somme `conforme + rename_proposed + exception + ambigu = total`.
_CLASSIF_CONFORME = "conforme"
_CLASSIF_RENAME = "rename_proposed"
_CLASSIF_EXCEPTION = "exception"
_CLASSIF_AMBIGU = "ambigu"


def _git(args):
    """Sous-process git avec MSYS_NO_PATHCONV (chemins Windows)."""
    env = dict(os.environ, MSYS_NO_PATHCONV="1")
    r = subprocess.run(["git"] + args, capture_output=True, text=True,
                       encoding="utf-8", errors="replace", env=env)
    if r.returncode != 0:
        raise RuntimeError("git %s -> %s" % (" ".join(args), (r.stderr or "").strip()[:200]))
    return r.stdout


def _kernelspec_bytes(data: bytes | None) -> str | None:
    """Kernelspec lu dans les OCTETS d'un carnet — aucun accès disque.

    Le contenu vient de l'objet git de la révision mesurée (cf
    `_kernelspecs_at`) : la mesure ne dépend donc pas du checkout local
    (#23623). Retourne None si le carnet n'a pas de kernelspec (rare mais vu
    sur archives) ou si le contenu n'est pas du JSON lisible.
    """
    if not data:
        return None
    try:
        nb = json.loads(data.decode("utf-8", errors="replace"))
    except ValueError:
        return None
    if not isinstance(nb, dict):
        return None
    spec = nb.get("metadata", {})
    if not isinstance(spec, dict):
        return None
    spec = spec.get("kernelspec", {})
    if not isinstance(spec, dict):
        return None
    name = spec.get("name") or spec.get("display_name")
    return name if isinstance(name, str) and name.strip() else None


def _kernelspecs_at(ref: str, paths: list[str]) -> dict[str, str | None]:
    """Kernelspec de chaque carnet — voir `_kernelspecs_lus_at`."""
    return _kernelspecs_lus_at(ref, paths)[0]


def _kernelspecs_lus_at(ref: str, paths: list[str]) -> tuple[dict[str, str | None], set[str]]:
    """Kernelspec de chaque carnet, lus DANS la révision `ref`, et blobs lus.

    Retourne `(specs, lus)` : `specs` associe a chaque chemin le nom du
    kernelspec ou `None` ; `lus` est l'ensemble des chemins dont le BLOB a
    ete lu. Un `None` hors de `lus` dit « non lu » (objet absent de la
    revision) ; un `None` dans `lus` dit « lu, sans `metadata.kernelspec` ».
    Les deux causes sont distinctes et la raison de l'entree les nomme.

    Un seul processus `git cat-file --batch` : la liste des carnets et leur
    contenu viennent alors de la même révision, et la mesure ne dépend plus
    de l'état du checkout (cf #23623 — la liste venait de la révision mais le
    contenu de l'arbre local).

    Protocole : on écrit `<ref>:<chemin>` sur stdin ; git répond par une
    ligne d'en-tête `<sha> <type> <size>` suivie du blob puis d'un
    séparateur. Un chemin absent de la révision répond `<object> missing`.
    L'écriture est faite par un thread dédié : sans lui, un gros lot de
    requêtes remplirait le tampon stdin pendant que git remplit stdout —
    interblocage.

    Deux causes distinctes pour un kernelspec `None` partout (cf #23655) :
    zéro blob lu = protocole rompu, on lève au lieu d'écrire un inventaire
    vide (un résultat sans mesure n'est pas un résultat) ; blobs lus mais
    aucun kernelspec trouvé = révision d'archives (JSON sans
    `metadata.kernelspec`), inventaire légitime publié avec kernel `None`
    partout, signalé sur stderr.
    """
    if not paths:
        return {}, set()
    env = dict(os.environ, MSYS_NO_PATHCONV="1")
    proc = subprocess.Popen(
        ["git", "cat-file", "--batch"],
        stdin=subprocess.PIPE, stdout=subprocess.PIPE,
        stderr=subprocess.DEVNULL, env=env,
    )
    payload = "".join("%s:%s\n" % (ref, p) for p in paths).encode("utf-8")

    def _feed():
        try:
            proc.stdin.write(payload)
            proc.stdin.flush()
        except (BrokenPipeError, ValueError, OSError):
            pass
        finally:
            try:
                proc.stdin.close()
            except (BrokenPipeError, OSError, ValueError):
                pass

    writer = threading.Thread(target=_feed, daemon=True)
    writer.start()
    specs: dict[str, str | None] = {}
    lus: set[str] = set()
    try:
        for p in paths:
            header = proc.stdout.readline()
            if not header:
                raise RuntimeError(
                    "git cat-file --batch : sortie prematuree sur %s" % p)
            parts = header.split()
            # En-tete valide : `<sha> <type> <size>`. Sinon git a repondu
            # `<object> missing|ambiguous|dangling` : le chemin n'est pas dans
            # la revision — kernel non lu (et kernel `None` = non lu).
            if len(parts) < 3 or parts[1] not in (b"blob", b"tree", b"commit", b"tag"):
                specs[p] = None
                continue
            size = int(parts[2])
            data = proc.stdout.read(size)
            proc.stdout.read(1)  # séparateur
            lus.add(p)
            specs[p] = _kernelspec_bytes(data)
    finally:
        try:
            proc.stdout.close()
        finally:
            proc.wait()
    lus_spec = sum(1 for v in specs.values() if v is not None)
    if paths and not lus:
        raise RuntimeError(
            "git cat-file --batch : aucun blob lu pour %d chemin(s) dans %s "
            "-- protocole rompu, aucun inventaire produit" % (len(paths), ref))
    if lus and not lus_spec:
        sys.stderr.write(
            "note: %d blob(s) lu(s) mais aucun kernelspec dans %s "
            "-- inventaire publie avec kernel None partout "
            "(revision d'archives ? cf #23655)\n" % (len(lus), ref))
    return specs, lus


def _family(path: str) -> str:
    """Famille = segment juste après `MyIA.AI.Notebooks/` (ex: `GenAI`).

    Les chemins hors `MyIA.AI.Notebooks/` reçoivent la valeur `'<external>'`
    (QuantConnect/projects/, jsboigeEPF/, etc.).
    """
    parts = path.split("/")
    if len(parts) >= 3 and parts[0] == "MyIA.AI.Notebooks" and parts[1] != "":
        return parts[1]
    return "<external>"


def _subseries(path: str) -> tuple[str, str]:
    """(famille, sous-série) = 2 premiers segments après `MyIA.AI.Notebooks/`.

    Pour `MyIA.AI.Notebooks/GenAI/Texte/01_OpenAI_Intro.ipynb` :
        famille = `GenAI`, sous-série = `Texte`.
    Pour les fichiers à la racine de la famille (`MyIA.AI.Notebooks/GenAI/x.ipynb`) :
        sous-série = '' (racine de famille).
    """
    parts = path.split("/")
    if len(parts) >= 3 and parts[0] == "MyIA.AI.Notebooks" and parts[1] != "":
        family = parts[1]
        sub = parts[2] if len(parts) >= 4 else ""
        return family, sub
    return "<external>", ""


def _kernel_family(kernel: str | None) -> str | None:
    """Famille d'un noyau — la LANGUE qu'il exécute — ou `None` s'il est inconnu.

    Le nom est apparié par PLUS LONG préfixe de `_KERNEL_FAMILIES` (familles
    canoniques + noyaux d'environnement déclarés), sans tenir compte de la
    casse. `None` dit « noyau lu et inconnu de la table » ou « noyau non
    lu » (`kernel` à `None`) : les deux se distinguent par la RAISON rendue
    par `_classify_ex`, jamais par ce seul booléen.
    """
    if not kernel:
        return None
    low = kernel.lower().strip()
    for prefix, famille in _KERNEL_FAMILIES:
        if low.startswith(prefix):
            return famille
    return None


def _kernel_known(kernel: str | None) -> bool:
    """Un kernelspec est « connu » si sa famille est déclarée dans la table
    (`python`, `lean`, `dotnet-interactive`, etc.). Retourne False pour None
    ou chaîne vide. Préfixe-match et non equality stricte — Lean 4 publie
    ses kernels sous `lean4`, `lean-4`, `lean` etc.
    """
    return _kernel_family(kernel) is not None


def _hint_of(path: str, hints: tuple[str, ...]) -> str:
    """Le premier indice d'une famille de chemins présent dans `path`."""
    for hint in hints:
        if hint in path:
            return hint
    return ""


def _classify_ex(path: str, stem: str, idx: str | None, kernel: str | None,
                 suffix: str, zero_padded: bool | None,
                 kernel_lu: bool | None = None) -> tuple[str, str]:
    """`(classification, raison)` d'un notebook — la raison nomme la cause.

    Même arbre de décision que `_classify` (qui ne rend que la classe) :
    chaque sortie porte la RAISON qui la fonde, en ASCII (la sortie humaine
    hérite de la page de code locale). `kernel_lu` dit si le BLOB du carnet
    a été lu dans la révision mesurée ; à `None`, il n'est pas connu.

    Les causes d'une entrée `ambigu` sont distinctes, chacune nommée par son
    code (le mot avant `:`) :

      * `noyau-absent`      — nom sans index, blob lu, mais le carnet n'a
                              pas de `metadata.kernelspec` (illisible ou
                              absent) ;
      * `noyau-non-lu`      — nom sans index, blob non lu dans la révision ;
      * `noyau-non-verifie` — nom sans index, lecture du blob non connue
                              (cas synthétique : `kernel_lu` à None) ;
      * `noyau-inconnu`     — noyau LU, absent de la table des familles :
                              le signal « kernel inconnu » de #15488 ;
      * `suffixe-inconnu`   — suffixe de langue non reconnu ET noyau inconnu
                              (garde défensive héritée : `_suffix` ne rend
                              par construction qu'un suffixe reconnu, la
                              branche ne tire pas sur l'inventaire) ;
      * `zero-pad-indecis`  — index à un chiffre dont le zéro-pad ne se lit pas.

    La RAISON est ce qui rend la liste des `ambigu` lisible sans rouvrir
    chaque carnet (#29039 : « chacun nommé avec sa raison »).
    """
    # Exceptions d'abord (jamais absorbées dans « non conforme »).
    if any(h in path for h in _PLATFORM_HINTS):
        return _CLASSIF_EXCEPTION, "plateforme: chemin sous %s" % _hint_of(
            path, _PLATFORM_HINTS)
    if any(h in path for h in _WITNESS_HINTS):
        return _CLASSIF_EXCEPTION, (
            "temoin: carnet temoin du notebook-runner (%s), hors corpus "
            "pedagogique" % _hint_of(path, _WITNESS_HINTS).rstrip("/"))
    if any(h in path for h in _VENDORED_HINTS):
        return _CLASSIF_EXCEPTION, "vendored: chemin sous %s" % _hint_of(
            path, _VENDORED_HINTS)
    if any(h in path for h in _EXTERNAL_HINTS):
        return _CLASSIF_EXCEPTION, "externe: chemin sous %s" % _hint_of(
            path, _EXTERNAL_HINTS)
    famille = _kernel_family(kernel)
    # Nom non parsé : ambigu (sauf base implicite avec kernel connu LU).
    # Un suffixe de langue RECONNU n'exclut pas la conformité — la docstring
    # du module dit « suffixe reconnu ou absent », et `_suffix()` ne retourne
    # par construction qu'un suffixe reconnu ou "" : tout suffixe visible ici
    # est reconnu. L'ancien garde `not suffix` (suffixe ABSENT seulement)
    # classait 475 noms canoniques à préfixe de série en ambigu (mesure
    # 2026-10-29, #23175 : `Complexity-02b-...-Python.ipynb`, kernel python3
    # connu, suffixe `-python` reconnu — forme couverte par `naming_canon.py`).
    if idx is None:
        if kernel is not None and famille is not None:
            return (_CLASSIF_CONFORME,
                    "base-implicite: pas d'index, noyau connu (%s)" % famille)
        if kernel is None:
            if kernel_lu is True:
                return (_CLASSIF_AMBIGU,
                        "noyau-absent: nom sans index ; metadata.kernelspec "
                        "absent ou illisible dans le carnet (blob lu)")
            if kernel_lu is False:
                return (_CLASSIF_AMBIGU,
                        "noyau-non-lu: nom sans index ; blob non lu dans la "
                        "revision mesuree")
            return (_CLASSIF_AMBIGU,
                    "noyau-non-verifie: nom sans index ; noyau ni lu ni connu")
        return (_CLASSIF_AMBIGU,
                "noyau-inconnu: nom sans index et noyau `%s` absent de la "
                "table des familles" % kernel)
    # Suffixe de langue non reconnu ET kernel LU inconnu = ambigu (le
    # suffixe seul ne suffit pas — un suffixe non pair peut signaler une
    # langue single-rendering, ex `-Rust` pour un notebook Rust sans
    # twin Python/Csharp). c'est la conjonction
    # « suffixe inconnu ET kernel non confirmé » qui pose question.
    if (suffix and suffix.lower() not in LANG_SUFFIXES
            and kernel is not None and famille is None):
        if not (path.startswith("MyIA.AI.Notebooks/QuantConnect/projects/")
                or "/Lean/" in path or "/lean/" in path):
            return (_CLASSIF_AMBIGU,
                    "suffixe-inconnu: suffixe `%s` non reconnu et noyau `%s` "
                    "inconnu" % (suffix, kernel))
    # Idx à 1 chiffre : conforme si zero-pad, rename_proposed sinon.
    if re.fullmatch(r"[1-9][a-z]?", idx):
        if zero_padded is True:
            return (_CLASSIF_CONFORME,
                    "zero-pad: index a un chiffre zero-pade (0%s)" % idx)
        if zero_padded is False:
            return (_CLASSIF_RENAME,
                    "sans-zero-pad: index a un chiffre sans zero-pad (%s), "
                    "cible canonique 0%s" % (idx, idx))
        return (_CLASSIF_AMBIGU,
                "zero-pad-indecis: index a un chiffre (%s) dont le zero-pad "
                "ne se lit pas" % idx)
    # Index multi-chiffres : conforme sauf kernel LU explicitement inconnu.
    if kernel is not None and famille is None:
        return (_CLASSIF_AMBIGU,
                "noyau-inconnu: nom canonique, noyau `%s` absent de la table "
                "des familles" % kernel)
    if kernel is None:
        return (_CLASSIF_CONFORME,
                "nom-canonique: index %s, noyau non verifie" % idx)
    return (_CLASSIF_CONFORME,
            "nom-canonique: index %s, noyau connu (%s)" % (idx, famille))


def _classify(path: str, stem: str, idx: str | None, kernel: str | None,
              suffix: str, zero_padded: bool | None) -> str:
    """Classification d'un notebook : conforme / rename_proposed / exception / ambigu.

    Rend la CLASSE seule ; la raison qui la fonde est rendue par
    `_classify_ex` (même arbre de décision). L'organe du budget de création
    (`scripts/ci/creation_budget.py`) lit cette signature.

    - `exception` : chemin plateforme / témoin / vendored / externe — classifié
      explicitement, jamais absorbé dans « non conforme ».
    - `ambigu` : nom non parsé (hors base implicite) sans kernel connu LU,
      ou suffixe de langue non reconnu conjugué à un noyau inconnu.
    - `rename_proposed` : nom parsé en index à 1 chiffre SANS zéro-pad
      (`1_OpenAI_Intro`) — convention `notebook-accretion-numbering.md §1` :
      le zéro-pad `01_` est canonique.
    - `conforme` : nom canonique (zero-pad OU multi-chiffres OU base
      implicite), kernel vérifié None (= non lu) ou connu, suffixe reconnu
      ou absent.

    kernel `None` = "non vérifié sur disque" (chemin
    fictif ou I/O impossible) ≠ kernel LU et explicitement hors liste
    connue. La classification reste au naming quand le kernel est None.
    """
    return _classify_ex(path, stem, idx, kernel, suffix, zero_padded)[0]


def _suffix(stem: str) -> str:
    """Suffixe terminal d'un nom de notebook, ou '' si pas de suffixe de langue."""
    low = stem.lower()
    for suf in LANG_SUFFIXES:
        if low.endswith(suf):
            return suf
    return ""


def _index_zero_padded(stem: str) -> bool | None:
    """Le stem commence-t-il par un idx déjà zéro-padé (0N_) ?

    Retourne :
      - True  si le stem commence par `0N_` (idx 0N déjà canonique).
      - False si le stem commence par `N_` avec N=1..9 (à zéro-pader).
      - None  si le stem n'a pas d'index en tête.

    `_INDEX_RE` perd cette info (il rend `7` pour `07-Foo`
    ET pour `7-Foo`). On la recalcule ici à partir du stem brut, sans
    toucher au parseur partagé du voisin (cf #15488 : « Le parseur doit
    partager sa grammaire avec les gardes de #5081 »).

    La LETTRE D'ACCRETION fait partie de l'index (`03b_`, `09e_`, `01b-`) :
    la tête reste zéro-padée. L'ancien motif exigeait un séparateur
    immédiatement après les chiffres et rendait donc `None` — classé
    `ambigu` — sur 14 carnets réels de `main` (`03b_Typed_Decisions_System1`,
    `09e_Production_Exploitation`, ...).
    Mesure du 2026-11-05 (#24678) : le bucket `ambigu` passe de 40 à 26,
    sans qu'un seul nom du dépôt change.

    Le lookahead est celui de `INDEX_RE` (#22059) : une lettre suivie d'un
    niveau numérique (`3D-04`, `3d-01`) est la queue d'un PRÉFIXE de série,
    pas une lettre d'accrétion — sans lui, `3d-01` deviendrait « index nu
    non zéro-padé », donc `rename_proposed` sur un nom correct.
    """
    m = re.match(r"^(0[1-9])(?:[a-z](?![.\-]\d)|(?=[._\-\s]))[._\-\s]", stem)
    if m:
        return True
    m = re.match(r"^([1-9])(?:[a-z](?![.\-]\d)|(?=[._\-\s]))[._\-\s]", stem)
    if m:
        return False
    return None


def _accr_index(basename: str) -> tuple[str | None, bool | None]:
    """Index d'accrétion d'un nom de série à préfixe (`ChoixSocial-01b-…`).

    `SERIES_NUM_RE` (naming_canon) capture déjà préfixe/numéro/lettre sans
    qu'`index_key` ne le voie (INDEX_RE est leading-digits-only). Pour un nom
    à préfixe PORTANT une lettre d'accrétion, numéro+lettre EST l'index au
    sens de la grammaire d'accrétion (notebook-accretion-numbering §1 :
    `01b` canonique, `1b` à renommer) — le suffixe de noyau `-Lean` /
    `-Lean-Python` reste en dernière position et ne change rien ici.

    Sans lettre (`CSP-1-…`, `GameTheory-22-…`), le nom reste la base
    implicite de sa série : (None, None), doctrine inchangée.

    Retourne (idx normalisé, zero_padded) — idx None hors cas accrétion.

    Mesure 2026-11-13 (#20316 review) : sur `origin/main`, 53 bases
    implicites sans lettre restent conformes, 160 noms paddés (`02b`, `01b`)
    restent conformes, et 2 dettes réelles non paddées (`SC-7b-…`,
    `SL-1b-…`) deviennent visibles `rename_proposed` — c'est la convention
    appliquée, pas un effet de bord.
    """
    m = SERIES_NUM_RE.match(basename)
    if not m or not m.group("accr"):
        return None, None
    idx = "%d%s" % (int(m.group("num")), m.group("accr"))
    return idx, m.group("num").startswith("0")


def notebooks_at(ref: str) -> list[str]:
    """Liste les chemins .ipynb d'une révision git (relatifs au root).

    `-z` : la sortie est séparée par NUL et n'est PAS échappée par git —
    un chemin contenant un espace ou un caractère non-ASCII survit intact,
    et le protocole `git cat-file --batch` (un chemin par ligne) reste
    synchrone avec la liste.
    """
    out = _git(["ls-tree", "-r", "-z", "--name-only", ref])
    return [p for p in out.split("\0") if p.strip().lower().endswith(".ipynb")]


def build_inventory(ref: str, baseline: int | None = None) -> dict:
    """Construit l'inventaire canonique pour `ref`.

    La mesure est une fonction de `ref` **seul** : la liste des carnets et
    leur contenu sont lus dans la révision (cf #23623), jamais dans l'arbre
    local. Deux checkouts différents, même révision, même résultat.

    Retourne un dict avec :
      `ref` : révision examinée.
      `denominator` : nombre de notebooks scannés.
      `baseline` : attendu ; si None, déduit automatiquement du décompte de
        entries (classification --base).
        avait fixé HEAD à l'origine, ce qui cassait toute PR ajoutant un
        notebook (baseline > denominator, delta=-1 systématique, gate rouge
        sans défaut substance). Une baseline figée (entier explicite) reste
        possible pour les tests historiques : passer l'entier directement à
        build_inventory.
      `by_classification` : comptage par classification.
      `entries` : liste de dicts, un par notebook — chacun porte la RAISON
        de sa classe (`reason`, code avant `:`), la famille de langue de son
        noyau (`kernel_family`) et le fait que son blob a été lu dans la
        révision (`kernel_lu`).
      `instrument` : identité de l'instrument exécuté (cf
        `_instrument_identity`) : la mesure se publie avec elle.

    dénombrement réel imprimé TOUJOURS, jamais
    confondu avec « 0 trouvé ». aucune absorption
    silencieuse dans « non conforme » — exception / ambigu sont
    comptés à part. baseline auto = `ref` pour
    que la comparaison baseline == denominator tienne sur la même
    révision (le test cherche un écart de classification, pas un écart
    de scope).
    """
    paths = notebooks_at(ref)
    # Filtre les _output (artefacts d'exécution, pas source canonique) AVANT
    # la lecture des blobs : ils constitueraient l'essentiel du volume lu
    # pour un résultat nul.
    paths = [p for p in paths
             if "/_output/" not in p and not p.startswith("_output/")]
    # Les kernelspec sont lus DANS la révision mesurée, pas dans l'arbre
    # local : sans cela, un checkout en retard (carnet renommé, ajouté ou
    # retiré depuis) fait basculer des centaines de carnets de classe sans
    # que le dépôt ait bougé (#23623).
    specs, lus = _kernelspecs_lus_at(ref, paths)
    # baseline auto = entries (classification --base).
    # choisissait HEAD : c'est vrai sur main (où la
    # PR n'a pas encore bougé) mais faux sur la branche PR qui ajoute un
    # notebook (baseline = HEAD branche > denominator = origin/main sans le
    # notebook) — gate rouge mécanique. Aligner baseline sur entries (et non
    # paths) rend la comparaison self-consistent ET blindée contre un futur
    # commit accidentel d'artefact `_output/` (paths augmenterait, denominator
    # non, et le test rougirait sans défaut substance) — dette future colmatée.
    by_class: dict[str, int] = {
        _CLASSIF_CONFORME: 0,
        _CLASSIF_RENAME: 0,
        _CLASSIF_EXCEPTION: 0,
        _CLASSIF_AMBIGU: 0,
    }
    entries = []
    for p in paths:
        stem = re.sub(r"\.ipynb$", "", p, flags=re.I)
        basename = os.path.basename(p)
        idx = index_key(basename)
        kernel = specs.get(p)
        suf = _suffix(stem)
        # zero-pad lu sur le stem (préfixe `0N_` vs `N_`),
        # pas sur l'idx (qui perd l'info).
        zero_padded = _index_zero_padded(basename)
        # Série à préfixe + lettre d'accrétion : le numéro de série + lettre
        # EST l'index (#20316) — `_index_zero_padded` rend None sur une tête
        # alphabétique, le zero-pad se lit alors sur le numéro écrit.
        if idx is None:
            accr_idx, accr_zp = _accr_index(basename)
            if accr_idx is not None:
                idx = accr_idx
                zero_padded = accr_zp
        kernel_lu = p in lus
        classification, raison = _classify_ex(p, stem, idx, kernel, suf,
                                              zero_padded, kernel_lu)
        family, sub = _subseries(p)
        by_class[classification] += 1
        entries.append({
            "path": p,
            "family": family,
            "subseries": sub,
            "filename": basename,
            "stem": stem,
            "index": idx,
            "kernelspec": kernel,
            "lang_suffix": suf,
            "zero_padded": zero_padded,
            "classification": classification,
            "reason": raison,
            "kernel_family": _kernel_family(kernel),
            "kernel_lu": kernel_lu,
        })
    if baseline is None:
        baseline = len(entries)
    return {
        "ref": ref,
        "denominator": len(entries),
        "baseline": baseline,
        "by_classification": by_class,
        "entries": entries,
        "instrument": _instrument_identity(),
    }


def _instrument_identity() -> dict:
    """Identité de l'instrument EXÉCUTÉ, portée par la mesure (#29039).

    Une mesure ne se compare à une autre qu'à instrument identique. Trois
    champs la disent, chacun tolérant (un `git` muet rend `None`, jamais une
    mesure sans identité affichée comme telle) :

      `commit`   — dernier commit qui a touché le script dans le checkout
                   exécuté : la forme d'identité du registre anti-entropie
                   (`scripts/coordination/anti_entropy_register.py`,
                   `identite_instrument`). Un SHA de branche meurt au squash :
                   l'identité se redéclare alors sur le commit de `main` ;
      `blob`     — empreinte du contenu du script tel que git le committerait :
                   stable à travers un squash, à contenu égal ;
      `grammar`  — même couple pour `naming_canon.py` : la mesure dépend de
                   sa grammaire (`INDEX_RE`, `LANG_SUFFIXES`, `SERIES_NUM_RE`)
                   autant que du script.

    `identity` = `path@commit`, la clé que publie le registre. Un script
    MODIFIÉ dans l'arbre de travail n'est pas le script de son commit
    (`dirty` à vrai) : l'identité est alors inconnue (`None`), jamais celle
    d'un commit dont le code n'est pas celui qui tourne — même doctrine que
    le registre (mesure du 2026-11-05, #24678 : un instrument édité non
    commité fabriquait un progrès par la seule édition).
    """
    def _identite(chemin: str) -> dict:
        out = {"path": chemin, "commit": None, "blob": None}
        racine = ["-C", _REPO_ROOT]
        try:
            out["commit"] = _git(racine + ["log", "-1", "--format=%H",
                                           "--", chemin]).strip() or None
        except (RuntimeError, OSError):
            pass
        try:
            out["blob"] = _git(racine + ["hash-object", "--",
                                         os.path.join(_REPO_ROOT, chemin)]).strip() or None
        except (RuntimeError, OSError):
            pass
        return out

    moi = os.path.relpath(os.path.abspath(__file__), _REPO_ROOT).replace(os.sep, "/")
    out = _identite(moi)
    blob_commit = None
    if out["commit"]:
        try:
            blob_commit = _git(["-C", _REPO_ROOT, "rev-parse",
                                "%s:%s" % (out["commit"], moi)]).strip() or None
        except (RuntimeError, OSError):
            pass
    out["dirty"] = bool(out["commit"] and out["blob"] != blob_commit)
    out["identity"] = (None if out["dirty"] or not out["commit"]
                       else "%s@%s" % (out["path"], out["commit"]))
    out["grammar"] = _identite("scripts/notebook_tools/naming_canon.py")
    return out


def _fmt_human(inv: dict) -> str:
    """Sortie humaine : dénom. + comptages + ambigu nommés + 1 ligne par notebook."""
    lines = []
    lines.append("ref=%s denominator=%d baseline=%d delta=%+d"
                 % (inv["ref"], inv["denominator"], inv["baseline"],
                    inv["denominator"] - inv["baseline"]))
    for cls in (_CLASSIF_CONFORME, _CLASSIF_RENAME, _CLASSIF_EXCEPTION, _CLASSIF_AMBIGU):
        lines.append("  %-16s %d" % (cls, inv["by_classification"][cls]))
    inst = inv.get("instrument") or {}
    lines.append("instrument: %s (blob %s)%s"
                 % (inst.get("identity") or "identite inconnue",
                    inst.get("blob"),
                    "  [script modifie, non commite]" if inst.get("dirty") else ""))
    ambigus = [e for e in inv["entries"] if e["classification"] == _CLASSIF_AMBIGU]
    lines.append("")
    lines.append("--- ambigus (%d) ---" % len(ambigus))
    for e in ambigus:
        lines.append("  %s  kernel=%s" % (e["path"], e["kernelspec"]))
        lines.append("      %s" % e.get("reason"))
    lines.append("")
    lines.append("--- entrées (%d) ---" % len(inv["entries"]))
    for e in inv["entries"]:
        lines.append("  %-12s %s  %s  idx=%s kernel=%s"
                     % (e["classification"], e["family"], e["path"],
                        e["index"], e["kernelspec"]))
        lines.append("      %s" % e.get("reason"))
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------- self-test
# Cas positifs + négatifs par classification, dont les 7 demandés par #15488 :
# 00, base implicite `a`, `b/c`, sous-série, variants multi-kernel, exception
# plateforme, suffix ambigu.
_CASES = [
    # (filename, classification_attendue, kernelspec_attendu, index_attendu)
    ("01_OpenAI_Intro.ipynb", _CLASSIF_CONFORME, "python3", "1"),
    ("00_Introduction.ipynb", _CLASSIF_CONFORME, "python3", "0"),
    # Base implicite `a` : « Foo.ipynb » sans index = conforme, pas ambigu
    # (le garde voisin ne le classifie pas comme collision car pas d'index).
    ("Foo.ipynb", _CLASSIF_CONFORME, "python3", None),
    # Variante b/c : « 2.3b-... » est conforme (lettre accolée, cf convention §1).
    ("2.3b-Naive-Bayes.ipynb", _CLASSIF_CONFORME, "python3", "2.3b"),
    ("2.8c-Borne-Temoin.ipynb", _CLASSIF_CONFORME, "python3", "2.8c"),
    # Sous-série : `Texte/03_Structured_Outputs.ipynb` (idx=3, sous-série `Texte`).
    # La classification regarde l'idx + le kernelspec — pas la sous-série.
    # Le test vérifie donc juste que le filename sous-série est bien parsé.
    ("03_Structured_Outputs.ipynb", _CLASSIF_CONFORME, "python3", "3"),
    # Variant multi-kernel : suffix Csharp (.NET Interactive).
    # le kernelspec simulé doit être un nom CONNU de
    # `_KERNEL_FAMILIES` (`dotnet-interactive`, `python`, etc.) —
    # sinon la classification tombe en `ambigu` à cause du kernel, et le
    # test deviendrait circulaire (testerait kernel+classification).
    ("3.1-Retropropagation-Csharp.ipynb", _CLASSIF_CONFORME, "dotnet-interactive", "3.1"),
    ("3.1-Retropropagation-Python.ipynb", _CLASSIF_CONFORME, "python3", "3.1"),
    # Sibling i18n _en : conforme (suffixe reconnu).
    ("07-Shapley_en.ipynb", _CLASSIF_CONFORME, "lean4", "7"),
    # Quadrant non épingle avant #23175 : préfixe de série + suffixe de
    # noyau RECONNU + kernel connu => conforme, pas ambigu. Mesure
    # 2026-10-29 : 475 noms réels de ce gabarit (`Complexity-02b-...-Python`)
    # étaient faux ambigu via l'ancien garde `not suffix`.
    ("GameTheory-04c-NashExistence-CSharp.ipynb", _CLASSIF_CONFORME,
     ".net-csharp", "4c"),
    ("Complexity-02b-SAT-PhaseTransition-Python.ipynb", _CLASSIF_CONFORME,
     "python3", "2b"),
    # Contrôle négatif : kernel LU et hors liste connue reste ambigu,
    # même avec un nom de forme canonique (exigence #15488 : le signal
    # « kernel inconnu » doit pouvoir tirer sur des données réelles).
    ("Search-08-JumpPointSearch-Python.ipynb", _CLASSIF_AMBIGU,
     "kernel-inconnu-xyz", None),
    # Index à 1 chiffre sans zéro-pad = rename_proposed.
    ("1_OpenAI_Intro.ipynb", _CLASSIF_RENAME, "python3", "1"),
    ("9_Production_Patterns.ipynb", _CLASSIF_RENAME, "python3", "9"),
    # Exception plateforme : QuantConnect/projects/.
    # `_INDEX_RE` matche un stem qui commence par un chiffre — `path` n'est
    # PAS parsé (seul le basename l'est par `index_key()`). La classification
    # passe par `_PLATFORM_HINTS` d'abord (chemin), AVANT de regarder l'idx.
    ("QuantConnect/projects/01-Foo.ipynb", _CLASSIF_EXCEPTION, "python3", None),
    # Vendored : foundry-lib/ (cf submodule-maintenance.md).
    ("foundry-lib/lib/foo.ipynb", _CLASSIF_EXCEPTION, "python3", None),
    # Externe : docs/archive/.
    ("docs/archive/2026-07-11-foo.ipynb", _CLASSIF_EXCEPTION, "python3", None),
    # Ambigu : nom non parsé (préfixe alphabétique sans index) + kernel
    # non vérifié. avec kernel None (cas synthétique du
    # self-test), la base implicite NE passe PAS en conforme — seul un
    # kernel LU et explicitement connu la hisse. Cette voie garde la
    # distinction sémantique « kernel non vérifié ≠ kernel connu ».
    ("MGS-26-Equilibrium.ipynb", _CLASSIF_AMBIGU, None, None),
    # Ambigu : kernel LU et explicitement hors liste connue (signal
    # exigé par body #15488 — distinct du kernel None).
    ("22_Evaluating_Generated_Text.ipynb", _CLASSIF_AMBIGU, "kernel-inconnu-xyz", "22"),
    # Ambigu : suffixe de langue non reconnu ET kernel LU inconnu.
    # la conjonction est nécessaire — un suffixe non
    # pair (`-Rust`) seul peut signaler un single-rendering sans twin.
    ("3.1-Retropropagation-Rust.ipynb", _CLASSIF_AMBIGU, "kernel-inconnu-xyz", "3.1"),
    # --- fixtures du critere 3 de #24678 --------------------------------
    # Les quatre familles nommees par l'issue, epinglees sur le comportement
    # MESURE du 2026-11-05 : prefixe a chiffre suivi d'un suffixe de langue,
    # prefixe alphabetique, tete nue, et un non-parse reel (kernel LU
    # inconnu => ambigu legitime). Aucun de ces noms n'est renomme.
    ("Z3-01-Introduction-Python.ipynb", _CLASSIF_CONFORME, "python3", None),
    ("GameTheory-03-Cooperative-Solution.ipynb", _CLASSIF_CONFORME,
     "python3", None),
    ("01-Foo.ipynb", _CLASSIF_CONFORME, "python3", "1"),
    ("Freeform-Notes.ipynb", _CLASSIF_AMBIGU, "kernel-inconnu-xyz", None),
    # Lettre d'accretion : la tete `03` / `09` EST zero-padee. L'ancien motif
    # rendait None => ambigu sur 14 carnets reels (#24678).
    ("03b_Typed_Decisions_System1.ipynb", _CLASSIF_CONFORME, "python3", "3b"),
    ("09e_Production_Exploitation.ipynb", _CLASSIF_CONFORME, "python3", "9e"),
    # Série à préfixe + lettre d'accrétion : le numéro+lettre EST l'index
    # (#20316) — suffixe de noyau `-Lean` / `-Lean-Python` en dernière
    # position, zéro-pad lu sur le numéro écrit. idx appris, conforme.
    ("ChoixSocial-01b-Lean-SocialChoice-Formal-Lean.ipynb", _CLASSIF_CONFORME, "lean4", "1b"),
    ("ChoixSocial-06b-Mobius-Coalitions-Lean-Python.ipynb", _CLASSIF_CONFORME, "lean4", "6b"),
    # Controle negatif, meme grammaire : accrétion à préfixe SANS zero-pad
    # reste a renommer (dettes réelles mesurées sur main : SC-7b, SL-1b).
    ("SC-7b-ERC20-Lean-Verification-Companion.ipynb", _CLASSIF_RENAME, "python3", "7b"),
    # Base implicite SANS lettre d'accrétion : doctrine inchangée (#20316).
    ("CSP-1-Fundamentals.ipynb", _CLASSIF_CONFORME, "python3", None),
    # Controle negatif : sans zero-pad, la meme forme reste a renommer.
    ("3b-Typed-Decisions.ipynb", _CLASSIF_RENAME, "python3", "3b"),
    # Controle negatif du lookahead : `3d-01` est un prefixe de serie mixte,
    # pas un index -- il ne doit pas basculer en rename_proposed (#22059).
    ("3d-01-Some-Notebook.ipynb", _CLASSIF_CONFORME, "python3", None),
    # --- #29039 : noyaux d'environnement declares, temoins, noyau absent ----
    # Un 5e element facultatif porte `kernel_lu` (le blob a-t-il ete lu).
    # Noyau d'environnement DECLARE dans `_KERNEL_LOCAL` (source publiee) :
    # nom a prefixe de serie + noyau connu => conforme, par la base implicite.
    ("GameTheory-13-ImperfectInfo-CFR-Python.ipynb", _CLASSIF_CONFORME,
     "gametheory-wsl", None),
    ("SL-12-DifferentiableLogicGateNetworks-Python.ipynb", _CLASSIF_CONFORME,
     "difflogic-sl12", None),
    # `leandojo-v2` est un noyau PYTHON bien que son nom commence par `lean`
    # (language_info lue dans son carnet porteur) : le plus long prefixe gagne.
    ("Lean-08-Agentic-Proving-Python.ipynb", _CLASSIF_CONFORME,
     "leandojo-v2", None),
    # Les 3 temoins du notebook-runner sortent du corpus par une regle de
    # CHEMIN (exception), quel que soit leur noyau -- connu ou non.
    ("docker-configurations/notebook-runner/witness/witness-rust.ipynb",
     _CLASSIF_EXCEPTION, "rust", None),
    ("docker-configurations/notebook-runner/witness/witness-net-fsharp.ipynb",
     _CLASSIF_EXCEPTION, ".net-fsharp", None),
    ("docker-configurations/notebook-runner/witness/witness-global-313.ipynb",
     _CLASSIF_EXCEPTION, "global-3.13", None),
    # Blob LU sans `metadata.kernelspec` : ambigu, et la raison le dit
    # (les 5 « sans noyau lisible » de #29039 : ICT-38, 4 Kelly_companion).
    ("ICT-38-SLens-SelfLocation-Python.ipynb", _CLASSIF_AMBIGU, None, None, True),
    ("Kelly_companion-Fractional-Python.ipynb", _CLASSIF_AMBIGU, None, None, True),
    # Controle negatif, conserve (#15488) : un noyau lu et absent de la
    # table reste ambigu, meme declare « lu » -- la table ne s'elargit pas
    # par sympathie.
    ("Search-08-JumpPointSearch-Python.ipynb", _CLASSIF_AMBIGU,
     "noyau-fantome-xyz", None, True),
]

# Code de raison (`<code>: <detail>`) admis par classe : la raison d'une
# entree dit la cause de SA classe, jamais une autre.
_REASON_CODES = {
    _CLASSIF_EXCEPTION: ("plateforme", "temoin", "vendored", "externe"),
    _CLASSIF_CONFORME: ("base-implicite", "zero-pad", "nom-canonique"),
    _CLASSIF_RENAME: ("sans-zero-pad",),
    _CLASSIF_AMBIGU: ("noyau-absent", "noyau-non-lu", "noyau-non-verifie",
                      "noyau-inconnu", "suffixe-inconnu", "zero-pad-indecis"),
}


def self_test():
    ko = 0
    print("--- classification (%d cas) ---" % len(_CASES))
    for case in _CASES:
        fname, want_class, want_kernel, want_idx = case[:4]
        kernel_lu = case[4] if len(case) > 4 else None
        stem = re.sub(r"\.ipynb$", "", fname, flags=re.I)
        got_idx = index_key(fname)
        got_zp = _index_zero_padded(fname)
        # Même dérivation d'accrétion que la boucle d'inventaire (#20316) :
        # le self-test teste l'organe réel, pas le seul parseur partagé.
        if got_idx is None:
            accr_idx, accr_zp = _accr_index(fname)
            if accr_idx is not None:
                got_idx = accr_idx
                got_zp = accr_zp
        got_class, raison = _classify_ex(fname, stem, got_idx, want_kernel,
                                         _suffix(stem), got_zp, kernel_lu)
        ok_class = got_class == want_class
        ok_idx = got_idx == want_idx
        # La raison dit la cause de la classe rendue, en ASCII (la sortie
        # humaine herite de la page de code locale).
        ok_reason = (raison.partition(":")[0] in _REASON_CODES[got_class]
                     and raison.isascii() and ": " in raison)
        if not ok_class or not ok_idx or not ok_reason:
            ko += 1
        print("  %s %-46s -> idx=%s class=%-16s (attendu idx=%s class=%s)"
              % ("OK " if ok_class and ok_idx and ok_reason else "KO ",
                 fname, got_idx, got_class, want_idx, want_class))
        print("       %s" % raison)
    print("")
    print("--- familles de noyaux (%d) ---" % len(_KERNEL_FAMILIES))
    for prefix, famille in _KERNEL_FAMILIES:
        got = _kernel_family(prefix)
        ok = got == famille
        if not ok:
            ko += 1
        print("  %s %-22s -> %s" % ("OK " if ok else "KO ", prefix, got))
    print("")
    print("%s : %d cas, %d echec(s)"
          % ("ECHEC" if ko else "SUCCES", len(_CASES), ko))
    return 1 if ko else 0


def main():
    ap = argparse.ArgumentParser(
        description=("Inventaire canonique des notebooks : noms, kernels, "
                     "cibles et collisions (W0 #15488)."))
    ap.add_argument("--base", default="origin/main",
                    help="revision de base (defaut: origin/main)")
    ap.add_argument("--baseline", type=int, default=None,
                    help="denominateur nominal (defaut: auto=ref, aligne sur "
                         "entries (classification --base))")
    ap.add_argument("--json", action="store_true",
                    help="sortie JSON machine (defaut: humain)")
    ap.add_argument("--self-test", action="store_true",
                    help="controles positifs et negatifs")
    a = ap.parse_args()

    if a.self_test:
        return self_test()

    inv = build_inventory(a.base, baseline=a.baseline)
    if a.json:
        # RFC 8259 : le JSON est de l'UTF-8, meme sous Windows. Pipe,
        # stdout herite de la page de code locale (cp1252) et le premier
        # accent casse le consommateur qui decode proprement (registre
        # anti-entropie : UnicodeDecodeError -> INSTRUMENT ILLEGIBLE).
        # Force uniquement l'emission machine, pas la sortie humaine.
        if hasattr(sys.stdout, "reconfigure"):
            sys.stdout.reconfigure(encoding="utf-8")
        sys.stdout.write(json.dumps(inv, indent=2, sort_keys=True, ensure_ascii=False))
        sys.stdout.write("\n")
    else:
        sys.stdout.write(_fmt_human(inv))
    # exit 1 si dénombrement ≠ baseline — l'écart est
    # documenté en stdout (delta=±N) mais la machine ne peut pas trancher
    # sans lecture humaine, donc on retourne 0 même avec écart et on laisse
    # l'utilisateur inspecter.
    return 0


if __name__ == "__main__":
    sys.exit(main())
