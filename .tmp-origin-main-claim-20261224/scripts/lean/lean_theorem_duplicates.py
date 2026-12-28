#!/usr/bin/env python3
"""Theoremes en double entre lacs Lean (extension de la carte du materiel).

Issue #24183 (T0). Deux lacs du depot peuvent prouver le ** meme** resultat :
c'est ce que #23097 avait conclu "absent" en comparant les **noms de modules**,
instrument structurellement aveugle a la question posee ("Arrow et Sen sont
prouves deux fois").

Cet organe repond a la question par le **contenu** des declarations :

- le **nom normalise** de la declaration (namespace retire, camelCase decoupe) ;
- les **mots-cles de la docstring** ;
- les **tokens de l'enonce**.

Deux declarations ne sont comparees que si leurs noms **designent le meme
resultat** (l'un est contenu dans l'autre : `arrow` et `arrow_impossibility`),
ET si un **terme discriminant** relie leurs docstrings -- un terme du nom que
les deux docstrings mentionnent, et que le corpus rare. Sans cette seconde
condition, le tableau serait noyé de `refl`, `trans`, `card` et `step`, qui
portent les memes noms dans des lacs sans rapport (les lemmes generiques ne
sont pas des doublons de resultat).

Un candidat est une paire de declarations **de lacs differents**. La sortie
est un **signal**, pas un verdict : retirer, fusionner ou deplacer une preuve
est une decision humaine (la tranche T1 de #24183) ; cet organe ne touche a
aucun fichier de preuve.

Controle positif obligatoire : la paire Arrow
(`MyIA.AI.Notebooks/GameTheory/SocialChoice/social_choice_core_lean/SocialChoice/Arrow.lean`
contre `MyIA.AI.Notebooks/GameTheory/lean_game_defs/SocialChoice.lean`) et la
paire Sen (`.../social_choice_core_lean/SocialChoice/Sen.lean` contre le meme
fichier) doivent apparaitre. Le temoin suit le lac : depuis la descente
#24183, Arrow et Sen vivent dans le lac autonome social_choice_core_lean.

Usage :
    python scripts/lean/lean_theorem_duplicates.py             # candidats (texte)
    python scripts/lean/lean_theorem_duplicates.py --json      # sortie machine
    python scripts/lean/lean_theorem_duplicates.py --write      # regenere la page
    python scripts/lean/lean_theorem_duplicates.py --check      # exit 1 si derive
    python scripts/lean/lean_theorem_duplicates.py --df-max 8

Garde de derive d'arbre (`--ref`, `--require-fresh`) :
    `git ls-files` mesure l'**index de l'arbre courant**, pas une reference. Sur
    un arbre de travail en retard, l'organe mesure donc des fichiers que la
    reference n'a plus -- et le tableau se remplit de paires qui n'existent
    nulle part ailleurs (lacs fantomes). Constat mesure du 09/11/2026 sur
    #24183 : **415 lignes** depuis l'arbre partage contre **49** depuis un
    arbre a `origin/main`, sans un mot d'avertissement. L'organe compare
    desormais sa population a celle de `--ref` (defaut `origin/main`) et
    avertit sur **stderr** -- la page commitee reste byte-identique, donc le
    gate `--check` n'est pas couple a la fraicheur de l'arbre local.
"""


from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path

# La couche de DETECTION (textes et structures en entree, structures en
# sortie) vit dans un module pur, teste a part :
# `scripts/lean/theorem_duplicates_detect.py`. L'organe garde les effets --
# git, lecture des fichiers, ecriture de la page, codes de sortie -- et
# reexpose les noms extraits pour que son espace de noms et son comportement
# observable ne changent pas.
_LEAN_DIR = str(Path(__file__).resolve().parent)
if _LEAN_DIR not in sys.path:
    sys.path.insert(0, _LEAN_DIR)

from theorem_duplicates_detect import (  # noqa: E402,F401
    DECL_RE,
    DEFAULT_CONTAINMENT,
    DEFAULT_DF_MAX,
    DEFAULT_DOC_SIM,
    DOC_CLOSE,
    DOC_OPEN,
    STOPWORDS,
    Declaration,
    _deaccent,
    _doc_blocks,
    _is_transparent,
    _pair_record,
    _words,
    containment,
    doc_tokens,
    doc_words,
    document_frequency,
    drift_between,
    find_duplicates,
    jaccard,
    name_frequency,
    owner,
    parse_file,
    raw_name_tokens,
    render_page,
    render_section,
    stmt_tokens,
)


REPO_ROOT = Path(__file__).resolve().parents[2]

# Le nom du script, deduit du fichier lui-meme : un nom ecrit en dur dans la
# docstring d'usage ou dans l'en-tete de la page peut deriver de la reality (le
# nom livre a ete `lean_theorem_duplicates.py`, l'organe en citait un autre --
# sept occurrences, dont une sur la page commitee, qui ne pouvait donc etre
# copie sans `No such file or directory`). Le nom vient donc de `__file__`, et
# un test verifie que la docstring d'usage et l'en-tete de page nomment
# exactement ce fichier.
SCRIPT_NAME = Path(__file__).name

# La page generee : son propre fichier, distinct de la carte du materiel
# (`lean-material-map.md`, touchee par une autre lane). Le contenu est
# regenere par `--write` ; `--check` echoue quand page et arbre divergent.
PAGE = REPO_ROOT / "docs" / "reference" / "lean-theorem-duplicates.md"

# Les repertoires exclus : le Lean vendu (`.lake/packages`, `foundry-lib/lib`),
# les references tierces (`_peters/`) et les fixtures de reference du prover.
EXCLUDED_MARKERS = (
    ".lake/",
    "_peters/",
    "foundry-lib/lib/",
    "agent_tests/prover/session_state/reference_docs/",
    "node_modules/",
)


def _git(*args: str) -> str:
    try:
        r = subprocess.run(
            ["git", "-C", str(REPO_ROOT), *args],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
    except OSError:
        return ""
    if r.returncode != 0:
        return ""
    return r.stdout


def git_paths(*patterns: str) -> list[str]:
    """Les chemins git correspondant aux motifs (population mesuree)."""
    out = _git("ls-files", "-z", *patterns)
    return [p for p in out.split("\0") if p]


def _git_opt(*args: str) -> str | None:
    """Comme `_git`, mais distingue l'echec de la sortie vide.

    `_git` rend `""` aussi bien quand la commande echoue que quand elle ne rend
    rien. Pour une garde de derive, confondre les deux ferait passer une
    reference illisible pour une reference vide : tous les fichiers mesures
    seraient alors declares « absents de la reference ». La sonde rend donc
    `None` sur echec, et l'appelant traite ce cas comme NON MESURE.
    """
    try:
        r = subprocess.run(
            ["git", "-c", "core.quotePath=false", "-C", str(REPO_ROOT), *args],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
    except OSError:
        return None
    if r.returncode != 0:
        return None
    return r.stdout


DEFAULT_UPSTREAM = "origin/main"


def measured_lean_paths() -> list[str]:
    """Les `.lean` que `collect()` va reellement mesurer (meme filtre)."""
    return [
        p
        for p in git_paths("*.lean")
        if not any(marker in p for marker in EXCLUDED_MARKERS)
    ]


def upstream_lean_paths(ref: str = DEFAULT_UPSTREAM) -> list[str] | None:
    """Les `.lean` de la reference distante, ou `None` si elle est illisible.

    `git ls-tree` lit l'ARBRE de la reference, la ou `git ls-files` lit l'INDEX
    de l'arbre courant ; c'est cette difference qui rend la derive mesurable.

    Le filtrage se fait **en Python, pas par pathspec**. Mesure du 09/11/2026
    sur git 2.51.0.windows.1 : `git ls-tree -r <ref> -- '*.lean'` rend **0**
    fichier alors que l'arbre en porte 924, et `-- 'CLAUDE*'` rend 0 la ou
    `-- 'CLAUDE.md'` en rend 1 -- les pathspecs a wildcard sont **inertes** sur
    cet `ls-tree` (un chemin litteral, lui, fonctionne). Un filtre `*.lean`
    pose ici aurait donc declare la totalite de la population « absente de la
    reference », c'est-a-dire accuse l'arbre a tort, en silence. On liste tout
    et on filtre soi-meme : aucun wildcard ne peut plus mentir par vide.

    Une liste **vide** est traitee comme NON MESUREE (`None`) : un depot qui
    porte des fichiers `.lean` mesures n'a pas zero fichier `.lean` en amont,
    donc le vide dit l'echec de la sonde, pas une reference vide.
    """
    out = _git_opt("ls-tree", "-r", "--name-only", ref)
    if out is None:
        return None
    paths = [p for p in out.splitlines() if p]
    if not paths:
        return None
    return [p for p in paths if p.endswith(".lean")]


def tree_drift(ref: str = DEFAULT_UPSTREAM) -> tuple[int, list[str]] | None:
    """(nombre de mesures, chemins absents de la reference), ou `None`.

    `None` = reference illisible : la fraicheur n'est pas prouvable, ce qui
    n'est PAS la meme chose qu'une absence de derive.
    """
    measured = measured_lean_paths()
    upstream = upstream_lean_paths(ref)
    if upstream is None:
        return None
    return len(measured), drift_between(measured, upstream)


def warn_if_stale(ref: str = DEFAULT_UPSTREAM, require_fresh: bool = False) -> int:
    """Avertit sur STDERR quand l'arbre mesure derive de la reference.

    Ecrit sur `stderr` et jamais sur `stdout` : la page commitee est comparee
    octet a octet par `--check`, et coupler la garde de derive a cette page
    ferait rougir le gate sur un simple retard d'arbre local.

    Rend 0 en temps normal, 1 seulement sous `--require-fresh` : la garde est
    informative par defaut, bloquante sur demande explicite.
    """
    drift = tree_drift(ref)
    if drift is None:
        print(
            "AVERTISSEMENT : reference `%s` illisible (clone superficiel ou ref"
            " absente) ; la fraicheur de l'arbre n'est pas prouvable." % ref,
            file=sys.stderr,
        )
        return 1 if require_fresh else 0
    total, absent = drift
    if not absent:
        return 0
    print(
        "AVERTISSEMENT : %d fichier(s) `.lean` mesures ici sont ABSENTS de `%s`"
        " (sur %d mesures). L'arbre de travail est en retard sur la reference :"
        " la mesure porte sur des fichiers que la reference n'a plus (lacs"
        " fantomes compris). Relancer depuis un arbre a jour avant de conclure."
        % (len(absent), ref, total),
        file=sys.stderr,
    )
    for path in absent[:5]:
        print("  absent de %s : %s" % (ref, path), file=sys.stderr)
    if len(absent) > 5:
        print("  ... et %d autre(s)" % (len(absent) - 5), file=sys.stderr)
    return 1 if require_fresh else 0


def lake_dirs() -> list[str]:
    """Les dossiers de lac, du plus long au plus court (attribution par contient)."""
    dirs = []
    for lakefile in git_paths("*lakefile.lean", "*lakefile.toml"):
        dirs.append(lakefile.rsplit("/", 1)[0] if "/" in lakefile else ".")
    return sorted(set(dirs), key=len, reverse=True)


def collect(include_mirrors: bool = False) -> list[Declaration]:
    """Toutes les declarations du depot (population mesuree, hors vendored).

    Les freres `_en` sont **exclus par defaut** : ils republishent le contenu
    FR (convention i18n #4980), les comparer transformerait chaque paire en
    deux paires identiques.
    """
    dirs = lake_dirs()
    decls: list[Declaration] = []
    for path in git_paths("*.lean"):
        if any(marker in path for marker in EXCLUDED_MARKERS):
            continue
        if not include_mirrors and path.endswith("_en.lean"):
            continue
        full = REPO_ROOT / path
        try:
            text = full.read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        decls.extend(parse_file(path, text, owner(path, dirs)))
    return decls


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true", help="sortie machine")
    parser.add_argument("--df-max", type=int, default=DEFAULT_DF_MAX)
    parser.add_argument("--min-containment", type=float, default=DEFAULT_CONTAINMENT)
    parser.add_argument("--include-mirrors", action="store_true")
    parser.add_argument(
        "--write", action="store_true", help="regenere la page de reference"
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="echoue (1) quand la page regeneree differe de l'arbre",
    )
    parser.add_argument(
        "--ref",
        default=DEFAULT_UPSTREAM,
        help="reference de comparaison pour la garde de derive (defaut : %s)"
        % DEFAULT_UPSTREAM,
    )
    parser.add_argument(
        "--require-fresh",
        action="store_true",
        help="echoue (1) quand l'arbre mesure derive de --ref, ou quand --ref"
        " est illisible (fraicheur non prouvable)",
    )
    args = parser.parse_args(argv)

    # La garde passe AVANT la collecte : elle coute un `ls-tree`, et un arbre
    # en retard fausse le resultat qu'on s'apprete a produire.
    stale = warn_if_stale(args.ref, args.require_fresh)
    if stale:
        return stale

    decls = collect(include_mirrors=args.include_mirrors)
    df = document_frequency(decls)
    ndf = name_frequency(decls)
    pairs = find_duplicates(
        decls, args.df_max, args.min_containment, df=df, ndf=ndf
    )
    if args.json:
        print(
            json.dumps(
                {
                    "df_max": args.df_max,
                    "min_containment": args.min_containment,
                    "declarations": len(decls),
                    "pairs": pairs,
                },
                indent=1,
                ensure_ascii=False,
            )
        )
        return 0

    if args.write or args.check:
        page = render_page(pairs, args.df_max, args.min_containment)
        if args.write:
            PAGE.parent.mkdir(parents=True, exist_ok=True)
            PAGE.write_text(page, encoding="utf-8", newline="\n")
            print("ecrit : %s" % PAGE)
        # `--check` est evalue MEME avec `--write`. Avant, le chemin `write`
        # sortait en premier : `--write --check` rendait 0 sans jamais
        # comparer -- un faux feu vert. La comparaison porte desormais sur le
        # fichier reellement present sur le disque, donc elle verifie aussi
        # que l'ecriture a bien atterri.
        current = ""
        if PAGE.is_file():
            current = PAGE.read_text(encoding="utf-8")
        if current != page:
            print(
                "DIVERGENCE : %s ne correspond plus a l'arbre ;"
                " relancer avec --write." % PAGE
            )
            return 1
        if args.check:
            print("OK : %s suit l'arbre." % PAGE)
        return 0

    for line in render_section(pairs, args.df_max, args.min_containment):
        print(line)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
