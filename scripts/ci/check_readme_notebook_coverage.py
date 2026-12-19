#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Couverture README -> carnet -- organe du critere 3 de #13504.

Le critere 3 de l'EPIC #13504 s'enoncait « chaque notebook de ``02`` et
``03`` a une ligne dans le README de son dossier », et son bloc de fraicheur
du 2026-10-28 recommandait explicitement d'en faire un **organe** plutot
qu'une case cochee a la main une fois par trimestre.

Ce que ce controle ajoute, et pourquoi il n'existait pas :

  - ``scripts/ci/check_site_links.py`` couvre la direction **README -> carnet**
    (un lien du README qui pointe vers un fichier absent, 404) ;
  - la direction **inverse** -- un carnet present sur disque qu'aucune ligne
    du README de son dossier ne nomme -- n'etait couverte par aucun organe.
    C'est pourtant celle qui laisse un carnet invisible pour un lecteur qui
    n'ouvre que le README.

Convention mesuree avant conception, et qui dicte les classes :

  - un dossier « a convention en force » est un dossier dont le README nomme
    au moins un carnet : la, l'absence d'une ligne est un **defaut** ;
  - sur ``origin/main`` au 2026-10-31 : 1722 carnets suivis, 464 dossiers
    portant un README, 1593 couverts, 28 manquants, 12 jumeaux ``_en``
    manquants, 89 carnets sous un dossier sans README, 6 dossiers a
    convention OFF ;
  - les jumeaux ``_en`` sont **advisory** et jamais bloquants : la convention
    mesuree (ex. ``GenAI/Texte/FineTuning``) est de ne pas les lister. Un
    controle qui les rougirait fabriquerait du travail de masse sans
    fondement ;
  - les dossiers sans README et ceux a convention OFF sont **advisory** :
    l'absence de README n'est pas une derive, c'est un etat.

Le stock ne rougit personne (precedent ``prose-counts``, #17636) : en scan
complet les 28 manquants sont **rapportes**, pas sanctionnes. En mode delta
(``--diff-base``), un carnet **ajoute par la PR** dans un dossier a
convention en force et sans ligne au README est un **echec** -- c'est le seul
geste que la PR peut corriger elle-meme.

**Chaine feuille -> famille -> racine** (fille a de #32814, 18/12) : le niveau
feuille ci-dessus ne voit pas la dette des deux niveaux hauts. Une
**sous-serie** est un dossier de niveau 2 sous la racine pedagogique
(``MyIA.AI.Notebooks/<famille>/<sous-serie>``) qui porte des carnets, recursif
(comptage : 72 sur ``main`` au 18/12). L'organe verifie que chaque
sous-serie est nommee par le **README de sa famille** et par le **README
racine** (celui de la racine du depot, 807 lignes). Mesure au 18/12 : 0
sous-serie absente de son README de famille, 16 absentes du README racine --
la dette est en haut, pas aux feuilles.

Meme contrat que la feuille : le stock des deux niveaux est **rapporte** sans
rougrir personne ; en mode delta, seule une sous-serie **ajoutee ou deplacee
par la PR** et non nommee par ses README parents est un echec. Une
sous-serie qu'aucune PR ne touche est du stock.

Le mode delta passe par l'entree de voie rapide existante
(``scripts/ci/fast_lane_registry.d/tranche34.yaml``, entree
``readme-notebook-coverage``) : aucune entree nouvelle, un seul argv.

Piege de mesure ecarte : ``3.9d`` vit sous ``_archive/`` et n'a pas a figurer
au README. Un comptage naif le rend « manquant ». Il est ecarte par lecture
du chemin, jamais par suppression du controle.

Usage :

    python scripts/ci/check_readme_notebook_coverage.py
    python scripts/ci/check_readme_notebook_coverage.py --json
    python scripts/ci/check_readme_notebook_coverage.py --diff-base origin/main
    python scripts/ci/check_readme_notebook_coverage.py --strict   # warnings = exit 1
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from dataclasses import dataclass, field
from functools import lru_cache
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]

# Racine pedagogique par defaut. Les carnets hors de cette racine (scripts,
# tests) ne sont pas concernes par la convention README de dossier.
DEFAULT_ROOT = "MyIA.AI.Notebooks"

# Dossiers dont le contenu est archive, jetable ou genere : l'absence de ligne
# au README y est normale, et les exclure ici vaut mieux que de les tolerer
# plus loin comme faux positifs.
SKIP_DIR_NAMES = frozenset({
    "_archive",
    ".ipynb_checkpoints",
    "node_modules",
    ".lake",
    ".ipynb",
})

# Classes de verdicts. Seule `missing_in_readme` peut faire echouer le delta ;
# les autres sont des avertissements (advisory), promus par `--strict`.
MISSING = "missing_in_readme"
EN_SIBLING = "en_sibling_missing"
NO_README = "no_dir_readme"
CONVENTION_OFF = "convention_off"

ADVISORY_CLASSES = (EN_SIBLING, NO_README, CONVENTION_OFF)

# --- Chaine feuille -> famille -> racine (fille a de #32814) ---------------
#
# L'organe feuille (ci-dessus) ne voit qu'un carnet qu'aucun README de son
# dossier ne nomme. La dette du 18/12 est plus haute : sur 72 sous-series de
# niveau 2 porteuses de carnets, 16 ne sont pas nommees par le README racine
# et 0 ne l'est par le README de leur famille. Ces deux niveaux sont donc
# mesures ici.
#
# Meme contrat que le niveau feuille : le **stock** est rapporte sans rougir
# personne (precedent `prose-counts`, #17636) ; en mode **delta**, une
# sous-serie ajoutee ou deplacee par la PR et non nommee par ses README
# parents est un echec -- c'est le seul geste que la PR peut corriger
# elle-meme.
SUB_MISSING_FAMILY = "sub_series_missing_in_family"
SUB_MISSING_ROOT = "sub_series_missing_in_root"

CHAIN_CLASSES = (SUB_MISSING_FAMILY, SUB_MISSING_ROOT)


@dataclass
class Finding:
    """Un carnet et le verdict qui le concerne."""

    path: str
    kind: str
    detail: str

    def as_dict(self) -> dict[str, str]:
        return {"path": self.path, "kind": self.kind, "detail": self.detail}


@dataclass
class Report:
    """Resultat d'une passe, pret a etre rendu en texte ou en JSON."""

    totals: dict[str, int] = field(default_factory=dict)
    findings: list[Finding] = field(default_factory=list)
    added: list[str] = field(default_factory=list)
    # Sous-series enumeratees (chemin relatif au depot) et sous-series
    # touchees par la PR (delta). Les deux sont des chemins de sous-serie,
    # donc comparables aux `Finding.path` des deux classes de chaine.
    sub_series: list[str] = field(default_factory=list)
    touched: list[str] = field(default_factory=list)
    delta: bool = False

    def blocking(self) -> list[Finding]:
        """Manquants qui comptent : le stock en scan complet, le delta sinon."""

        missing = [f for f in self.findings if f.kind == MISSING]
        if not self.delta:
            return []
        added = set(self.added)
        out = [f for f in missing if f.path in added]
        # Chaine famille/racine : seule une sous-serie **touchee** par la PR
        # peut etre corrigee par cette PR. Le reste est du stock.
        touched = set(self.touched)
        out.extend(f for f in self.findings
                   if f.kind in CHAIN_CLASSES and f.path in touched)
        return out


def _git_list(repo_root: Path, pattern: str) -> list[str] | None:
    """Chemins suivis par git pour un motif, ou ``None`` si git est indisponible.

    ``-z`` : les chemins accentues ou espaces ne sont pas echappes, donc aucun
    demultiplexage fragile. Un ``None`` n'est pas une erreur : c'est le signal
    qu'il faut retomber sur le disque (tests, export sans git).
    """

    proc = subprocess.run(
        ["git", "-C", str(repo_root), "ls-files", "-z", "--", pattern],
        capture_output=True, text=True, encoding="utf-8", errors="surrogateescape",
    )
    if proc.returncode != 0:
        return None
    return [p for p in proc.stdout.split("\0") if p.strip()]


def _enumerate(repo_root: Path, root_rel: str, suffix: str) -> list[str]:
    """Chemins relatifs au depot, **suivis** quand git repond, disque sinon.

    Lire le suivi plutot que le disque n'est pas un detail : un carnet ignore
    (``MyIA.AI.Notebooks/GradeBook.ipynb`` l'est) n'existe pas dans un
    checkout CI mais existe sur un poste, ce qui ferait diverger les comptes
    entre les deux sans qu'aucun des deux ne soit faux. Un organe de mesure
    mesure ce qui est publie.
    """

    tracked = _git_list(repo_root, f"{root_rel}/**/*{suffix}")
    if tracked is not None:
        return sorted(p for p in tracked
                      if not (set(Path(p).parts) & SKIP_DIR_NAMES))
    base = repo_root / root_rel
    out = [p.relative_to(repo_root).as_posix() for p in base.rglob(f"*{suffix}")
           if p.is_file() and not (set(p.parts) & SKIP_DIR_NAMES)]
    return sorted(out)


def _readme_texts(repo_root: Path, readme_paths: list[str]) -> dict[str, str]:
    """Texte concatene des README d'un dossier, indexe par dossier."""

    by_dir: dict[str, list[str]] = {}
    for rel in readme_paths:
        by_dir.setdefault(str(Path(rel).parent.as_posix()), []).append(rel)
    texts: dict[str, str] = {}
    for directory, readmes in by_dir.items():
        chunks = []
        for rel in sorted(readmes):
            try:
                chunks.append((repo_root / rel).read_text(
                    encoding="utf-8", errors="replace"))
            except OSError:
                continue
        if chunks:
            texts[directory] = "\n".join(chunks)
    return texts


def scan(repo_root: Path, root_rel: str = DEFAULT_ROOT) -> Report:
    """Passe complete : classe chaque carnet du perimetre."""

    report = Report()
    if not (repo_root / root_rel).is_dir():
        report.totals = {"notebooks": 0}
        return report

    notebooks = _enumerate(repo_root, root_rel, ".ipynb")
    readmes = _readme_texts(repo_root, _enumerate(repo_root, root_rel, "README*.md"))

    per_dir: dict[str, list[str]] = {}
    for rel in notebooks:
        per_dir.setdefault(str(Path(rel).parent.as_posix()), []).append(rel)

    covered = 0
    for directory, members in per_dir.items():
        text = readmes.get(directory)
        names = {rel: Path(rel).name for rel in members}

        if text is None:
            for rel in members:
                report.findings.append(Finding(
                    rel, NO_README, "le dossier ne porte aucun README"))
            continue

        if not any(name in text for name in names.values()):
            # README present mais aucun carnet liste : la convention n'y est
            # pas en force, l'absence de ligne n'est donc pas un defaut.
            for rel in members:
                report.findings.append(Finding(
                    rel, CONVENTION_OFF,
                    "le README du dossier ne liste aucun carnet"))
            continue

        for rel in members:
            if names[rel] in text:
                covered += 1
                continue
            kind = EN_SIBLING if names[rel].endswith("_en.ipynb") else MISSING
            detail = (
                "jumeau `_en` non liste (convention : les jumeaux ne le sont pas)"
                if kind == EN_SIBLING
                else "absent du README de son dossier, qui en liste d'autres"
            )
            report.findings.append(Finding(rel, kind, detail))

    counts: dict[str, int] = {MISSING: 0, EN_SIBLING: 0, NO_README: 0,
                              CONVENTION_OFF: 0}
    for finding in report.findings:
        counts[finding.kind] = counts.get(finding.kind, 0) + 1
    counts["notebooks"] = len(notebooks)
    counts["covered"] = covered
    # Dossiers qui portent a la fois des carnets et un README : c'est le seul
    # ensemble ou la question « ce carnet a-t-il sa ligne ? » a un sens.
    counts["dirs_with_notebooks_and_readme"] = sum(
        1 for d in per_dir if d in readmes)

    # Chaine feuille -> famille -> racine (fille a de #32814) : le niveau
    # feuille est mesure ci-dessus, les deux niveaux hauts le sont ici.
    chain, chain_counts, sub_series = chain_findings(repo_root, root_rel)
    report.findings.extend(chain)
    report.sub_series = [ss.path for ss in sub_series]
    counts.update(chain_counts)

    report.totals = counts
    return report


@dataclass(frozen=True)
class SubSeries:
    """Une sous-serie de niveau 2 : ``<racine>/<famille>/<sous-serie>``."""

    family: str
    name: str
    path: str
    notebooks: int

    @property
    def key(self) -> str:
        """Identifiant court ``famille/sous-serie``."""

        return f"{self.family}/{self.name}"


def _depth(root_rel: str) -> int:
    """Profondeur de la racine pedagogique, en segments de chemin."""

    return len(Path(root_rel).parts)


def enumerate_sub_series(repo_root: Path,
                          root_rel: str = DEFAULT_ROOT) -> list[SubSeries]:
    """Sous-series de niveau 2 porteuses d'au moins un carnet.

    Le compte est **recursif** : une sous-serie dont les carnets vivent dans
    un sous-dossier (`SciencesCalcul/Biologie/Dynamiques`) porte bien des
    carnets. C'est la definition employee pour la mesure de depart de
    #32814 (72 sous-series sur les 72 du corpus au 18/12).
    """

    depth = _depth(root_rel)
    counts: dict[tuple[str, str], int] = {}
    for rel in _enumerate(repo_root, root_rel, ".ipynb"):
        parts = Path(rel).parts
        if len(parts) < depth + 3:
            # carnet pose directement dans la famille : ce n'est pas une
            # sous-serie, c'est la serie mere (GameTheory-01-... .ipynb).
            continue
        key = (parts[depth], parts[depth + 1])
        counts[key] = counts.get(key, 0) + 1
    return [SubSeries(family, name, f"{root_rel}/{family}/{name}", n)
            for (family, name), n in sorted(counts.items())]


@lru_cache(maxsize=None)
def _name_pattern(name: str) -> re.Pattern:
    """Motif de « nom de sous-serie cite » : segment de chemin ou mot.

    Le nom doit etre un segment a part entiere : ``Coalitions`` et
    ``Coalitions/`` comptent, ``Coalitions2`` ou ``PreCoalitions`` non. Sans
    cette borne, un mot de prose masquerait une sous-serie reellement absente.
    """

    return re.compile(r"(?<![\w.\-])" + re.escape(name) + r"(?![\w.\-])")


def _bare_name_found(text: str, name: str) -> bool:
    """Le nom seul est-il cite -- hors segment d'un chemin ?

    Une occurrence precedee de ``/`` appartient a un chemin
    (``GameTheory/gateway``) : elle nomme la sous-serie de CE chemin-la, pas
    les autres sous-series qui porteraient le meme nom.
    """

    for m in _name_pattern(name).finditer(text):
        if m.start() == 0 or text[m.start() - 1] != "/":
            return True
    return False


def _names(text: str, family: str, name: str, *,
           ambiguous: frozenset[str] | set[str] = frozenset(),
           root_level: bool = False) -> bool:
    """Ce texte nomme-t-il la sous-serie ?

    Deux formes acceptes : le chemin ``famille/sous-serie`` (la forme des
    liens) et le nom seul cite comme segment (la forme de la prose : le
    README racine ecrit « sous-series Dynamics, Coalitions, Metajeux »).

    **Ambiguite.** Quand le meme nom porte plusieurs sous-series de
    familles differentes (``gateway`` sous GameTheory, NLP et RL), le nom
    seul ne suffit plus a la **racine**, qui melange les familles : le
    chemin qualifie y est exige. Sans cette borne, un lien vers
    ``GameTheory/gateway`` masquerait ``NLP/gateway`` et ``RL/gateway`` --
    un faux vert. Au niveau famille, le texte est deja scope par la famille
    : le nom seul y suffit.
    """

    if not text:
        return False
    if f"{family}/{name}" in text:
        return True
    if root_level and name in ambiguous:
        return False
    return _bare_name_found(text, name)


def _ambiguous_names(sub_series: list[SubSeries]) -> frozenset[str]:
    """Noms portes par plus d'une famille : le nom seul ne les distingue pas."""

    counts: dict[str, int] = {}
    for ss in sub_series:
        counts[ss.name] = counts.get(ss.name, 0) + 1
    return frozenset(name for name, n in counts.items() if n > 1)


def _readme_text_in_dir(repo_root: Path, dir_rel: str) -> str:
    """Texte des README d'un dossier precis (tous les ``README*.md``)."""

    tracked = _git_list(repo_root, f"{dir_rel}/README*.md")
    if tracked is None:
        base = repo_root / dir_rel if dir_rel else repo_root
        tracked = [f"{dir_rel}/{p.name}" if dir_rel else p.name
                   for p in sorted(base.glob("README*.md"))]
    chunks = []
    for rel in sorted(tracked):
        try:
            chunks.append((repo_root / rel).read_text(
                encoding="utf-8", errors="replace"))
        except OSError:
            continue
    return "\n".join(chunks)


def chain_findings(repo_root: Path,
                   root_rel: str = DEFAULT_ROOT
                   ) -> tuple[list[Finding], dict[str, int], list[SubSeries]]:
    """Niveau famille et niveau racine : quelles sous-series ne sont pas nommees.

    Retourne les constats, les compteurs et l'inventaire des sous-series.
    """

    sub_series = enumerate_sub_series(repo_root, root_rel)
    ambiguous = _ambiguous_names(sub_series)
    root_text = _readme_text_in_dir(repo_root, "")
    family_text: dict[str, str] = {}
    findings: list[Finding] = []
    missing_family = missing_root = 0

    for ss in sub_series:
        family_dir = f"{root_rel}/{ss.family}"
        if family_dir not in family_text:
            family_text[family_dir] = _readme_text_in_dir(repo_root, family_dir)
        if not _names(family_text[family_dir], ss.family, ss.name,
                      ambiguous=ambiguous):
            findings.append(Finding(
                ss.path, SUB_MISSING_FAMILY,
                f"la sous-serie n'est pas nommee par le README de sa "
                f"famille ({ss.family})"))
            missing_family += 1
        if not _names(root_text, ss.family, ss.name,
                      ambiguous=ambiguous, root_level=True):
            findings.append(Finding(
                ss.path, SUB_MISSING_ROOT,
                "la sous-serie n'est pas nommee par le README racine"))
            missing_root += 1

    counts = {
        "sub_series": len(sub_series),
        SUB_MISSING_FAMILY: missing_family,
        SUB_MISSING_ROOT: missing_root,
    }
    return findings, counts, sub_series


def added_notebooks(repo_root: Path, diff_base: str,
                    root_rel: str = DEFAULT_ROOT,
                    diff_filter: str = "A") -> list[str]:
    """Carnets ajoutes entre ``diff_base`` et HEAD, restreints au perimetre.

    ``diff_filter="AR"`` ajoute les **deplacements** (le chemin nouveau est
    seul rendu) : c'est ce qui permet de voir une sous-serie vers laquelle la
    PR a deplace un carnet.
    """

    # `encoding=` est obligatoire : un chemin accentue (le corpus en porte)
    # ferait lever un UnicodeDecodeError sous la locale cp1252 de Windows.
    # `core.quotePath=false` (#28809) : un chemin cite ne matche aucun prefixe
    # et le perimetre se viderait en silence.
    proc = subprocess.run(
        ["git", "-c", "core.quotePath=false", "-C", str(repo_root), "diff",
         f"--diff-filter={diff_filter}", "--name-only", f"{diff_base}...HEAD"],
        capture_output=True, text=True, encoding="utf-8",
        errors="surrogateescape",
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"git diff a echoue contre {diff_base!r}: {proc.stderr.strip()}")
    prefix = root_rel.rstrip("/") + "/"
    out = []
    for line in proc.stdout.splitlines():
        rel = line.strip()
        if not rel.endswith(".ipynb") or not rel.startswith(prefix):
            continue
        if set(Path(rel).parts) & SKIP_DIR_NAMES:
            continue
        out.append(rel)
    return sorted(out)


def touched_sub_series(repo_root: Path, diff_base: str,
                       root_rel: str = DEFAULT_ROOT) -> list[str]:
    """Sous-series touchees par la PR : ajoutees ou deplacees.

    Une sous-serie est touchee quand la PR y **ajoute** un carnet ou y
    **deplace** un carnet (le filtre ``AR`` rend le chemin nouveau seul).
    C'est la population sur laquelle le mode delta peut bloquer : une
    sous-serie qu'aucune PR ne touche est du stock, donc rapportee.
    """

    depth = _depth(root_rel)
    keys: set[str] = set()
    for rel in added_notebooks(repo_root, diff_base, root_rel,
                               diff_filter="AR"):
        parts = Path(rel).parts
        if len(parts) < depth + 3:
            continue
        keys.add(f"{root_rel}/{parts[depth]}/{parts[depth + 1]}")
    return sorted(keys)


def run(repo_root: Path, root_rel: str = DEFAULT_ROOT,
        diff_base: str | None = None) -> Report:
    """Passe complete, optionnellement restreinte a un delta de PR."""

    report = scan(repo_root, root_rel)
    if diff_base:
        report.delta = True
        report.added = added_notebooks(repo_root, diff_base, root_rel)
        report.touched = touched_sub_series(repo_root, diff_base, root_rel)
    return report


def render(report: Report, stream=None) -> None:
    """Rapport lisible par un humain."""

    if stream is None:
        # Defaut resolu a l'appel, jamais a l'import : `sys.stdout` fige au
        # chargement du module echappe a la capture (pytest, redirection shell).
        stream = sys.stdout
    t = report.totals
    print(f"Perimetre : {t.get('notebooks', 0)} carnets, "
          f"{t.get('dirs_with_notebooks_and_readme', 0)} dossiers a carnets "
          f"portant un README, {t.get('covered', 0)} couverts", file=stream)
    print(f"Classes : {MISSING}={t.get(MISSING, 0)}, "
          f"{EN_SIBLING}={t.get(EN_SIBLING, 0)}, "
          f"{NO_README}={t.get(NO_README, 0)}, "
          f"{CONVENTION_OFF}={t.get(CONVENTION_OFF, 0)}", file=stream)
    print(f"Chaine : {t.get('sub_series', 0)} sous-serie(s) de niveau 2 -- "
          f"{SUB_MISSING_FAMILY}={t.get(SUB_MISSING_FAMILY, 0)}, "
          f"{SUB_MISSING_ROOT}={t.get(SUB_MISSING_ROOT, 0)}", file=stream)

    if report.delta:
        print(f"Delta contre {len(report.added)} carnet(s) ajoute(s) et "
              f"{len(report.touched)} sous-serie(s) touchee(s)", file=stream)
        blocking = report.blocking()
        leaf = [f for f in blocking if f.kind == MISSING]
        chain = [f for f in blocking if f.kind in CHAIN_CLASSES]
        if leaf:
            print("ECHEC -- carnet(s) ajoute(s) sans ligne au README "
                  "d'un dossier a convention en force :", file=stream)
            for finding in leaf:
                print(f"  - {finding.path}", file=stream)
            print("  Corriger : ajouter la ligne au README du dossier dans "
                  "cette PR.", file=stream)
        if chain:
            print("ECHEC -- sous-serie(s) touchee(s) par la PR sans ligne "
                  "dans ses README parents (famille puis racine) :", file=stream)
            for finding in chain:
                print(f"  - {finding.path} ({finding.kind})", file=stream)
            print("  Corriger : mettre a jour la chaine de README parents "
                  "dans cette PR, ou nommer la dette dans le body de la PR "
                  "par une ligne `README-debt: <chemin>` (contrat #32814).",
                  file=stream)
        if not blocking:
            print("OK -- aucun carnet ajoute sans ligne au README, aucune "
                  "sous-serie touchee sans ligne dans ses README parents",
                  file=stream)
    else:
        missing = [f for f in report.findings if f.kind == MISSING]
        if missing:
            print(f"Stock : {len(missing)} carnet(s) sans ligne au README "
                  "(rapporte, non sanctionne -- le stock ne rougit personne) :",
                  file=stream)
            for finding in missing[:20]:
                print(f"  - {finding.path}", file=stream)
            if len(missing) > 20:
                print(f"  ... et {len(missing) - 20} autre(s)", file=stream)
        chain_stock = [f for f in report.findings if f.kind in CHAIN_CLASSES]
        if chain_stock:
            print(f"Stock : {len(chain_stock)} constat(s) de chaine "
                  "(sous-serie non nommee par le README de sa famille ou par "
                  "le README racine -- rapporte, non sanctionne) :", file=stream)
            for finding in chain_stock[:20]:
                print(f"  - {finding.path} ({finding.kind})", file=stream)
            if len(chain_stock) > 20:
                print(f"  ... et {len(chain_stock) - 20} autre(s)", file=stream)

    advisory = [f for f in report.findings if f.kind in ADVISORY_CLASSES]
    if advisory:
        print(f"Advisory : {len(advisory)} constat(s) non bloquant(s)",
              file=stream)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Couverture README -> carnet (critere 3 de #13504)")
    parser.add_argument("--repo-root", default=str(REPO_ROOT),
                        help="racine du depot (defaut : deduite du script)")
    parser.add_argument("--root", default=DEFAULT_ROOT,
                        help=f"racine pedagogique scannee (defaut : {DEFAULT_ROOT})")
    parser.add_argument("--diff-base", default=None,
                        help="ref de base : ne fait echouer que les carnets "
                             "AJOUTES et les sous-series touchees")
    parser.add_argument("--json", action="store_true",
                        help="sortie machine")
    parser.add_argument("--strict", action="store_true",
                        help="les constats advisory deviennent bloquants")
    args = parser.parse_args(argv)

    # Un carnet au nom accentue dans une console cp1252 (Windows) ferait lever
    # un UnicodeEncodeError au milieu du rapport : l'organe mourrait avec un
    # code non concluant au lieu de rendre son verdict. On force l'encodage de
    # sortie, sans echouer si le flux ne se reconfigure pas (capture, pipe).
    for stream in (sys.stdout, sys.stderr):
        try:
            stream.reconfigure(encoding="utf-8", errors="replace")
        except (AttributeError, OSError, ValueError):
            pass

    repo_root = Path(args.repo_root).resolve()
    try:
        report = run(repo_root, args.root, args.diff_base)
    except RuntimeError as exc:
        print(f"incident d'entree: {exc}", file=sys.stderr)
        return 2

    blocking = report.blocking()
    advisory = [f for f in report.findings if f.kind in ADVISORY_CLASSES]
    failed = bool(blocking) or (args.strict and bool(advisory))

    if args.json:
        print(json.dumps({
            "totals": report.totals,
            "delta": report.delta,
            "added": report.added,
            "sub_series": report.sub_series,
            "touched": report.touched,
            "blocking": [f.as_dict() for f in blocking],
            "advisory": [f.as_dict() for f in advisory],
            "findings": [f.as_dict() for f in report.findings],
            "verdict": "FAIL" if failed else "OK",
        }, ensure_ascii=False, indent=2))
    else:
        render(report)
        if args.strict and advisory and not blocking:
            print(f"ECHEC (--strict) : {len(advisory)} constat(s) advisory",
                  file=sys.stderr)

    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
