#!/usr/bin/env python3
"""Recensement des sous-series figees en vol -- l'unite est la FAMILLE numerotee.

Mandat du mainteneur (30/11, #29529 §2) : « Toutes ces sous-series a un ou deux
carnets figees en vol aussi. » Le coordinateur a mesure 50 repertoires de un ou
deux carnets ; ce compte est faux sur deux points, et cet organe les corrige.

Ce que la mesure par repertoire ne voit pas
--------------------------------------------
1. **L'UNITE.** Une sous-serie est une **famille numerotee** -- un prefixe de
   serie, un numero, des lettres d'accretion (``Lean-13``, ``Lean-13b`` ..
   ``Lean-13h``, ``ICT-12``, ``ICT-12b`` .. ``ICT-12e``) -- et non un
   repertoire. Le repertoire `IIT/ICT-Series/ICT-12-ValenceFieldsAndAnimats/`
   porte les cinq membres de la famille `ICT-12` ; d'autres repertoires n'en
   portent qu'un. Le comptage par repertoire compte des boites, pas des
   sous-series.
2. **LA DATE.** La date du dernier commit est faussee par les passes de masse
   (densite pedagogique, bannieres, normalisations de nommage) : elles
   touchent tous les carnets du depot le meme jour. Ce qui dit si une famille
   est **figee**, c'est la date du dernier **AJOUT** de carnet a la famille,
   donc la date de **naissance** de ses membres -- lues par
   `git log --diff-filter=A`, pas par `git log` sur le chemin.

Ce que l'organe rend, par famille
---------------------------------
- la date de naissance de chaque carnet (`--diff-filter=A`, avec repli
  `--follow` pour un carnet renomme) ;
- la date du dernier ajout de la famille ;
- le plan annonce dans le README de la serie (le README le plus proche qui
  parle de la famille) ;
- l'issue ouverte qui la porte (un appel `gh`, degrade proprement) ;
- le verdict : **figee** ou non, avec son motif.

Organes natifs REUTILISES (regle organ-first, CLAUDE.md)
--------------------------------------------------
- `naming_canon.parse_name` : la lecture UNIQUE du nom d'un carnet
  (`series`, `number`, `accr`, `index`, `lang`). Aucune grammaire reecrite ici.
- `naming_canon.strip_lang` : l'appariement d'un carnet et de ses jumeaux
  (meme contenu, noyau different). Une famille de deux carnets dont les deux
  fichiers sont le meme contenu est une famille d'**un** carnet.
- `notebook_walk.iter_notebooks` : le parcours canonique des carnets
  (git-tracked, `SKIP_DIRS`).

La FORME d'une sous-serie (criterе de descendance)
--------------------------------------------------
Une famille n'est une sous-serie que si elle est **descendue** : le carnet
porte une **lettre d'accretion** (`Lean-13b` .. `Lean-13h`) ou il occupe son
**propre sous-repertoire** (`ICT-12-ValenceFieldsAndAnimats/`). Un carnet
**du fil principal** (`Lean-01`, `Search-01`, `ML-01`) n'est pas une
sous-serie : il n'a pas ete descendu, meme s'il est seul et ancien.

Les noms que `naming_canon.parse_name` ne lit pas (prefixe de serie chiffre
ou absent : `04-Audiobook/`, `01-decouverte/`) ne produisent **aucune**
famille : ils vont dans un **seau « non canonique »** a part, compte et
publie, jamais dans le verdict.

Le verdict « figee »
--------------------
Une famille est **figee** quand elle remplit les quatre conditions :

1. elle a la **forme** d'une sous-serie (accretion ou sous-repertoire propre) ;
2. elle porte **au plus** `--max-notebooks` carnets (2 par defaut) ;
3. son dernier ajout est plus vieux que `--frozen-days` (21 par defaut) ;
4. aucune issue ouverte ne la porte.

Une famille qui a un **plan** n'est pas figee pour autant : le plan dit ce
qu'il reste a faire, c'est la **date de reprise** qui manque. Les deux sont
rapportes separement, pour que le coordinateur serve la liste sans avoir a
relire les README.

Usage
-----
    python scripts/notebook_tools/census_frozen_subseries.py
    python scripts/notebook_tools/census_frozen_subseries.py --json
    python scripts/notebook_tools/census_frozen_subseries.py --dashboard-line
    python scripts/notebook_tools/census_frozen_subseries.py --frozen-days 30
    python scripts/notebook_tools/census_frozen_subseries.py --repo-root <mini-depot>

Codes de sortie : 0 = recensement produit ; 1 = erreur d'invocation.
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from collections import defaultdict
from dataclasses import dataclass, field
from datetime import datetime, timedelta, timezone
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from naming_canon import parse_name, strip_lang  # noqa: E402
from notebook_walk import NOTEBOOKS_ROOT, REPO_ROOT, iter_notebooks  # noqa: E402

INSTRUMENT_VERSION = "2026-11-30.2"

#: Jours sans ajout au-dela desquels une famille est dite figee.
DEFAULT_FROZEN_DAYS = 21
#: Nombre de carnets au-dessus duquel une famille n'est plus une « sous-serie
#: a un ou deux carnets ».
DEFAULT_MAX_NOTEBOOKS = 2

#: Racines exclues du recensement, avec leur motif. La mesure grossiere du
#: coordinateur (30/11) les excluait deja ; on les exclut donc aussi, et on les
#: nomme dans la sortie pour que l'exclusion soit visible et non silencieuse.
EXCLUDED_ROOTS: dict[str, str] = {
    "QuantConnect/projects": "projets QuantConnect (carnets de backtest, pas des "
                             "sous-series de cours)",
    "CaseStudies": "paires etudiant/solution (contenu d'evaluation, pas une "
                   "sous-serie)",
    "Config": "utilitaires",
}

_ISO_RE = re.compile(r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}")


@dataclass(frozen=True)
class Family:
    """La famille numerotee : un prefixe de serie, un numero, des letters.

    `key` est l'identite de la famille (comparaison numerique du numero :
    `Audio-04` et `Audio-4` sont la meme famille) ; `label` est la forme
    ecrite, reprise du nom d'un de ses membres.
    """

    serie: str
    number: str
    key: str
    label: str

    @property
    def number_int(self) -> int:
        return int(self.number)


@dataclass
class Member:
    """Un carnet de la famille."""

    path: str
    accr: str | None
    lang: str | None
    concept: str
    birth: str | None = None
    #: Le carnet porte-t-il une lettre d'accretion (`Lean-13b`) ?
    a_accretion: bool = False
    #: Le carnet occupe-t-il son propre sous-repertoire ?
    sous_repertoire: bool = False

    def as_dict(self) -> dict:
        return {
            "path": self.path,
            "accretion": self.accr,
            "lang": self.lang,
            "concept": self.concept,
            "birth": self.birth,
            "accretion_letter": self.a_accretion,
            "own_subdirectory": self.sous_repertoire,
        }


@dataclass
class FamilyReport:
    """Le rendu d'une famille."""

    family: Family
    members: list[Member] = field(default_factory=list)
    readme: str | None = None
    plan: bool = False
    plan_evidence: str | None = None
    open_issues: list[int] = field(default_factory=list)
    frozen: bool = False
    reason: str = ""

    @property
    def concepts(self) -> int:
        return len({m.concept for m in self.members})

    @property
    def descendue(self) -> bool:
        """La famille a-t-elle la FORME d'une sous-serie ?

        Une famille est **descendue** quand au moins un de ses membres porte
        une **lettre d'accretion** (`Lean-13b`) ou occupe son **propre
        sous-repertoire** (`ICT-12-ValenceFieldsAndAnimats/`). Un carnet du
        **fil principal** (`Lean-01`, `Search-01`) n'est pas descendu : le
        nommer « sous-serie figee » le ferait passer pour une entree de
        dispatch qui n'existe pas.
        """
        return any(m.a_accretion or m.sous_repertoire for m in self.members)

    @property
    def births(self) -> list[str]:
        return sorted(m.birth for m in self.members if m.birth)

    @property
    def last_add(self) -> str | None:
        return self.births[-1] if self.births else None

    @property
    def first_add(self) -> str | None:
        return self.births[0] if self.births else None

    def as_dict(self) -> dict:
        return {
            "family": self.family.label,
            "key": self.family.key,
            "serie": self.family.serie,
            "number": self.family.number,
            "notebooks": len(self.members),
            "concepts": self.concepts,
            "descendue": self.descendue,
            "members": [m.as_dict() for m in self.members],
            "first_add": self.first_add,
            "last_add": self.last_add,
            "readme": self.readme,
            "plan": self.plan,
            "plan_evidence": self.plan_evidence,
            "open_issues": self.open_issues,
            "frozen": self.frozen,
            "reason": self.reason,
        }


# --------------------------------------------------------------------------
# L'UNITE : la famille numerotee
# --------------------------------------------------------------------------

def family_of(rel_path: Path) -> Family | None:
    """La famille numerotee d'un carnet, ou None s'il n'en porte pas.

    Deux formes, dans l'ordre :

    - le nom porte un **prefixe de serie** (``Lean-13-Kochen-Specker``,
      ``ICT-12b-LearnedValence``) : la famille est ce prefixe et ce numero.
      Le nom canonique le donne par `naming_canon.parse_name`, qui lit
      `series`, `number` et `accr` -- l'accretion etant une lettre
      (``13b``), la famille restant ``Lean-13`` ;
    - le nom ne porte qu'un **index** (``03-Voting-Methods``) : la famille est
      le dossier qui la porte et le numero de tete de l'index.

    Le numero est compare **numeriquement** : `04` et `4` sont le meme numero,
    la famille ne se scinde pas sur la forme ecrite.

    **Un nom que le canon ne lit pas ne produit AUCUNE famille.** Le prefixe
    de serie du canon commence par une lettre (`SERIES_NUM_RE`) : un nom dont
    le prefixe est un chiffre (`04-Audiobook/`, `01-decouverte/`) n'est pas
    un nom canonique. Ces carnets sont ranges dans un **seau « non
    canonique »** a part (`non_canonical_names`), jamais dans le verdict :
    sans cela, le dossier `04-Audiobook/` (qui porte 6 carnets) fabrique une
    famille `04-Audiobook-04` de 2 carnets et jette les 4 autres ailleurs.
    """
    nom = parse_name(rel_path.name)
    if nom.series and nom.number:
        serie, number = nom.series, nom.number
    else:
        m_num = re.match(r"^(\d+)", nom.stem)
        if not m_num:
            return None
        serie = rel_path.parent.name
        number = m_num.group(1)
        # Le prefixe du canon commence par une lettre : un dossier nomme
        # `04-Audiobook` n'est pas une serie canonique. On ne fabrique pas
        # une famille de ce nom-la.
        if not serie[:1].isalpha():
            return None
    if not number.isdigit():
        return None
    key = f"{serie}-{int(number)}"
    return Family(serie=serie, number=number, key=key,
                  label=f"{serie}-{number}")


def own_subdirectory(rel_path: Path, repo_root: Path, notebooks_root: Path,
                     serie: str) -> bool:
    """Le carnet occupe-t-il son PROPRE sous-repertoire ?

    C'est la seconde forme de la descendance : `ICT-12-ValenceFieldsAndAnimats/`
    est un dossier qui ne porte que lui, et son nom n'est **pas** celui de la
    serie (`ICT`).

    Deux garde-fous :
    - le **dossier de serie** n'est pas une descente : `Lean/` porte les
      carnets de `Lean-01` a `Lean-22`, `SerieE/` porte `SerieE-01`. Son nom
      est celui de la serie ;
    - un dossier qui ne porte qu'**un seul** carnet est le sous-repertoire de
      ce carnet (sinon le dossier de serie d'une serie d'un seul carnet
      compterait comme une descente).

    `rel_path` est un chemin **relatif a la racine du depot** : le dossier
    est donc resolu par rapport a `repo_root`, jamais par rapport au
    repertoire courant du processus (qui n'a rien a voir avec le depot
    mesure) ni par rapport a la racine des carnets (qui est **deja**
    dans le depot : la joindre deux fois ne resout aucun dossier).
    """
    dossier = repo_root / rel_path.parent
    if dossier == notebooks_root or notebooks_root not in dossier.parents:
        return False
    if not dossier.is_dir():
        return False
    if dossier.name == serie:
        return False
    carnets = list(dossier.glob("*.ipynb"))
    return len(carnets) == 1


def concept_of(rel_path: Path) -> str:
    """L'identite de contenu d'un carnet : le nom sans son suffixe de noyau.

    `strip_lang` (naming_canon) retire `-Python`, `-CSharp`, `-Rust`, `-Lean`,
    `-Lean-Python` et les suffixes i18n : un carnet et son jumeau .NET ont le
    meme concept. Sans cela, une famille « Python + C# » compterait pour deux
    carnets alors qu'elle n'en enseigne qu'un.
    """
    return strip_lang(rel_path.name)


# --------------------------------------------------------------------------
# LA DATE : la naissance (le dernier AJOUT), pas le dernier commit
# --------------------------------------------------------------------------

def _git(repo_root: Path, args: list[str]) -> subprocess.CompletedProcess:
    return subprocess.run(["git", "-C", str(repo_root), *args],
                          capture_output=True, text=True, check=False,
                          encoding="utf-8", errors="replace")


def birth_dates(repo_root: Path, notebooks_root: Path,
                paths: list[str]) -> dict[str, str]:
    """La date de naissance de chaque carnet : `git log --diff-filter=A`.

    Une seule passe sur l'historique de la racine des carnets : chaque commit
    qui **ajoute** un fichier porte sa date et le nom du fichier ajoute. La
    date de naissance d'un carnet est celle du commit qui l'a ajoute.

    Un carnet **renomme** n'apparait pas dans cette passe (le commit de
    renommage n'est pas un ajout) : son nom nouveau n'a pas d'entree A. Une
    seconde passe sur les renommages (`--diff-filter=R`) donne la chaine
    `ancien nom -> nouveau nom` ; resolue dans l'ordre **chronologique**
    (les renommages sont lus du plus ancien au plus recent), elle restitue la
    date du nom d'origine. Le `--follow` par carnet ne reste qu'en dernier
    recours, sur le residuel -- il est lent (un `git log` par carnet).
    """
    naissances: dict[str, str] = {}
    specs = str(notebooks_root.relative_to(repo_root)).replace("\\", "/")
    commun = ["-c", "core.quotePath=false", "log"]

    ajout = _git(repo_root, commun + [
        "--diff-filter=A", "--name-only", "--pretty=format:%aI", "--", specs,
    ])
    if ajout.returncode == 0 and ajout.stdout:
        date_courante: str | None = None
        for ligne in ajout.stdout.splitlines():
            ligne = ligne.strip()
            if not ligne:
                continue
            if _ISO_RE.match(ligne):
                date_courante = ligne
                continue
            if date_courante is not None:
                naissances[ligne] = date_courante

    # Les renommages : du plus ancien au plus recent, pour resoudre la chaine.
    renommages = _git(repo_root, commun + [
        "--diff-filter=R", "--name-status", "-M", "--pretty=format:%aI",
        "--", specs,
    ])
    chaines: list[tuple[str, str]] = []
    if renommages.returncode == 0 and renommages.stdout:
        for ligne in renommages.stdout.splitlines():
            ligne = ligne.rstrip()
            if not ligne or _ISO_RE.match(ligne.strip()):
                continue
            champs = ligne.split("\t")
            if len(champs) >= 3 and champs[0].startswith("R"):
                chaines.append((champs[1].strip(), champs[2].strip()))
    for ancien, nouveau in reversed(chaines):
        if nouveau in naissances:
            continue
        date_ancienne = naissances.get(ancien)
        if date_ancienne:
            naissances[nouveau] = date_ancienne

    for chemin in paths:
        if chemin in naissances:
            continue
        suivi = _git(repo_root, commun + [
            "--diff-filter=A", "--follow", "--pretty=format:%aI", "--", chemin,
        ])
        if suivi.returncode == 0 and suivi.stdout.strip():
            lignes = [l.strip() for l in suivi.stdout.splitlines() if l.strip()]
            if lignes:
                naissances[chemin] = lignes[-1]
    return naissances


# --------------------------------------------------------------------------
# LE PLAN : le README de la serie
# --------------------------------------------------------------------------

def readme_for(repo_root: Path, rel_path: Path,
               notebooks_root: Path) -> Path | None:
    """Le README le plus proche qui parle de la famille.

    On remonte depuis le dossier du carnet vers la racine des carnets : le
    README trouve le premier est le plus specifique (celui de la sous-serie
    elle-meme s'il existe, sinon celui de la serie).
    """
    dossier = (repo_root / rel_path).parent
    racine = notebooks_root
    while True:
        candidat = dossier / "README.md"
        if candidat.is_file():
            return candidat
        if dossier == racine or racine not in dossier.parents:
            return None
        dossier = dossier.parent


def plan_in(readme_text: str, family: Family,
            membres: list[Member]) -> tuple[bool, str | None]:
    """Le README annonce-t-il un plan pour cette famille ?

    Deux formes mesurees dans le depot :

    - le **lien vers le carnet** (``[Lean-13-Kochen-Specker](Lean-13-Kochen-
      Specker.ipynb)`` ou ``[ICT-12b-LearnedValence](...)``) : le label de la
      famille apparait dans le texte ;
    - la **cellule de tableau** qui porte le numero (``| 13 | ...``,
      ``| 13b | ...``) : le README de `SymbolicAI/Lean` liste la famille par
      son numero et son accretion.

    La preuve (la ligne qui porte la mention) est conservee : un verdict sans
    preuve lisible n'est pas opposable.
    """
    bas = readme_text.lower()
    for ligne in readme_text.splitlines():
        ll = ligne.lower()
        if family.label.lower() in ll:
            return True, ligne.strip()[:200]
    for membre in membres:
        if membre.accr:
            motif = re.compile(r"\|\s*" + re.escape(family.number + membre.accr) +
                                r"\s*\|")
            for ligne in readme_text.splitlines():
                if motif.search(ligne):
                    return True, ligne.strip()[:200]
    if re.search(r"\|\s*" + re.escape(family.number) + r"\s*\|", readme_text):
        for ligne in readme_text.splitlines():
            if re.search(r"\|\s*" + re.escape(family.number) + r"\s*\|", ligne):
                return True, ligne.strip()[:200]
    return False, None


# --------------------------------------------------------------------------
# L'ISSUE : l'issue ouverte qui porte la famille
# --------------------------------------------------------------------------

def open_issues(repo_root: Path) -> tuple[list[tuple[int, str]], bool]:
    """Les issues ouvertes du depot : un seul appel `gh`, degrade proprement.

    Renvoie `(issues, disponible)`. Sans `gh` (reseau absent, depot de test),
    `disponible` est False et l'issue porteuse est INCONNUE : le census le
    dit plutot que de pretendre qu'aucune issue ne porte la famille.
    """
    proc = subprocess.run(
        ["gh", "issue", "list", "--state", "open", "--limit", "1000",
         "--json", "number,title"],
        cwd=str(repo_root), capture_output=True, text=True, check=False,
        encoding="utf-8", errors="replace")
    if proc.returncode != 0:
        return [], False
    try:
        brut = json.loads(proc.stdout or "[]")
    except json.JSONDecodeError:
        return [], False
    return [(int(i["number"]), str(i.get("title") or "")) for i in brut], True


# --------------------------------------------------------------------------
# LE RECENSEMENT
# --------------------------------------------------------------------------

def _exclu(rel_path: str, notebooks_root: Path) -> str | None:
    """La racine ecartee de ce carnet, ou None.

    Les cles de `EXCLUDED_ROOTS` sont relatives a la **racine des carnets**
    (`CaseStudies`, `QuantConnect/projects`), pas a la racine du depot : le
    chemin du carnet est donc mesure **depuis la racine des carnets**.
    Comparer un chemin relatif au depot a une cle relative aux carnets ne
    peut jamais repondre vrai : l'exclusion etait donc declaree dans la
    sortie mais jamais appliquee.
    """
    for racine in EXCLUDED_ROOTS:
        if rel_path == racine or rel_path.startswith(racine + "/"):
            return racine
    return None


def _raison_non_canonique(rel_path: Path, nom) -> str:
    """Pourquoi ce nom n'est-il pas lu par le canon ?

    Trois formes mesurees dans le depot :
    - le prefixe de serie est **chiffre** (`04-Audiobook/`, `01-decouverte/`) ;
    - le nom ne porte **ni prefixe ni index** (`GameTheory.ipynb`) ;
    - le prefixe existe mais le numero ne se lit pas.
    """
    if nom.series and nom.number:
        return "prefixe de serie lu mais numero illisible"
    if not nom.series and nom.index:
        return f"prefixe de serie chiffre ou absent : {rel_path.parent.name}"
    if not nom.series and not nom.index:
        return "ni prefixe de serie ni index"
    return "nom non lu par le canon"


def census(repo_root: Path, notebooks_root: Path, *,
           frozen_days: int = DEFAULT_FROZEN_DAYS,
           max_notebooks: int = DEFAULT_MAX_NOTEBOOKS,
           with_issues: bool = True,
           issues: list[tuple[int, str]] | None = None,
           now: datetime | None = None) -> dict:
    """Le recensement complet : un rapport JSON, pret a etre publie.

    `now` est injectable pour que les tests n'aient pas a dormir. `issues`
    est injectable aussi : le test ne doit pas appeler `gh` pour prouver un
    cas, et un depot de test n'a pas d'issue.
    """
    now = now or datetime.now(timezone.utc)
    seuil = now - timedelta(days=frozen_days)

    chemins: list[str] = []
    for chemin in iter_notebooks(notebooks_root, tracked_only=True):
        rel = str(chemin.relative_to(repo_root)).replace("\\", "/")
        rel_carnets = str(chemin.relative_to(notebooks_root)).replace("\\", "/")
        if _exclu(rel_carnets, notebooks_root):
            continue
        chemins.append(rel)
    # Tri : le label d'une famille (la forme ecrite de son numero) est pris
    # sur son premier membre -- sans tri, il depend de l'ordre du parcours.
    chemins.sort()

    familles: dict[str, FamilyReport] = {}
    non_canoniques: list[dict] = []
    naissances = birth_dates(repo_root, notebooks_root, chemins)

    for rel in chemins:
        rel_path = Path(rel)
        famille = family_of(rel_path)
        if famille is None:
            # Seau « non canonique » : le nom n'est pas lu par le canon.
            # Compte et publie, jamais dans le verdict.
            nom = parse_name(rel_path.name)
            non_canoniques.append({
                "path": rel,
                "stem": nom.stem,
                "index": nom.index,
                "title": nom.title,
                "reason": _raison_non_canonique(rel_path, nom),
            })
            continue
        rapport = familles.get(famille.key)
        if rapport is None:
            rapport = FamilyReport(family=famille)
            familles[famille.key] = rapport
        nom = parse_name(rel_path.name)
        rapport.members.append(Member(
            path=rel,
            accr=nom.accr,
            lang=nom.lang,
            concept=concept_of(rel_path),
            birth=naissances.get(rel),
            a_accretion=bool(nom.accr),
            sous_repertoire=own_subdirectory(rel_path, repo_root,
                                             notebooks_root, famille.serie),
        ))

    for rapport in familles.values():
        rapport.members.sort(key=lambda m: (m.accr or "", m.path))

    # Le plan : le README le plus proche de chaque membre.
    readmes: dict[str, tuple[str | None, str | None]] = {}
    for rapport in familles.values():
        for membre in rapport.members:
            if membre.path in readmes:
                continue
            chemin_readme = readme_for(repo_root, Path(membre.path),
                                       notebooks_root)
            if chemin_readme is None:
                readmes[membre.path] = (None, None)
                continue
            try:
                texte = chemin_readme.read_text(encoding="utf-8", errors="replace")
            except OSError:
                texte = ""
            rel_readme = str(chemin_readme.relative_to(repo_root)).replace("\\", "/")
            readmes[membre.path] = (rel_readme, texte)
        n_lu = [readmes[m.path] for m in rapport.members]
        rel_readme = next((r for r, _ in n_lu if r), None)
        texte = next((t for r, t in n_lu if t), "") or ""
        rapport.readme = rel_readme
        rapport.plan, rapport.plan_evidence = plan_in(texte, rapport.family,
                                                      rapport.members)

    # Les issues ouvertes : une seule requete, une fois.
    issues_disponibles = True
    if issues is None:
        issues, issues_disponibles = ([], False)
        if with_issues:
            issues, issues_disponibles = open_issues(repo_root)
    elif not with_issues:
        issues_disponibles = False
    for rapport in familles.values():
        cible = rapport.family.label.lower()
        rapport.open_issues = [num for num, titre in issues
                               if cible in titre.lower()]

    # Le verdict.
    for rapport in familles.values():
        rapport.frozen, rapport.reason = _verdict(rapport, seuil,
                                                   max_notebooks)

    liste = sorted(familles.values(), key=lambda r: r.family.key)
    figees = [r for r in liste if r.frozen]
    return {
        "instrument": {
            "name": "census_frozen_subseries",
            "version": INSTRUMENT_VERSION,
            "unit": "famille numerotee (prefixe de serie + numero + accretion)",
            "subseries_form": ("lettre d'accretion OU sous-repertoire propre ; "
                               "un carnet du fil principal n'est pas une "
                               "sous-serie"),
        },
        "params": {
            "frozen_days": frozen_days,
            "max_notebooks": max_notebooks,
            "notebooks_root": str(notebooks_root),
            "repo_root": str(repo_root),
            "excluded_roots": EXCLUDED_ROOTS,
            "issues_available": issues_disponibles,
            "measured_at": now.isoformat(),
        },
        "totals": {
            "notebooks": len(chemins),
            "families": len(liste),
            "frozen": len(figees),
            "families_with_plan": sum(1 for r in liste if r.plan),
            "families_at_most_max": sum(1 for r in liste
                                        if r.concepts <= max_notebooks),
            "families_descended": sum(1 for r in liste if r.descendue),
            "non_canonical_notebooks": len(non_canoniques),
        },
        "frozen_families": [r.as_dict() for r in figees],
        "families": [r.as_dict() for r in liste],
        "non_canonical_names": non_canoniques,
    }


def _verdict(rapport: FamilyReport, seuil: datetime,
             max_notebooks: int) -> tuple[bool, str]:
    """Le verdict d'une famille : figee, ou non, et pourquoi.

    Un carnet dont la naissance est **inconnue** ne prouve pas une anciennete :
    la famille est alors **inconnue**, pas figee. On ne fige que ce qu'on a
    mesure.

    Le **controle de forme** vient en premier : une famille du fil principal
    (`Lean-01`) n'est pas une sous-serie, quelle que soit son anciennete. Sans
    ce controle, un carnet unique et ancien passe pour une sous-serie figee
    alors qu'il est une entree de parcours.
    """
    n = rapport.concepts
    if not rapport.descendue:
        return False, ("pas la forme d'une sous-serie (ni lettre d'accretion, "
                       "ni sous-repertoire propre) : carnet du fil principal")
    if n > max_notebooks:
        return False, f"{n} carnets : au-dessus du seuil de {max_notebooks}"
    if rapport.open_issues:
        return False, ("issue ouverte : " +
                       ", ".join(f"#{i}" for i in rapport.open_issues))
    naissances = rapport.births
    if len(naissances) < len(rapport.members):
        return False, ("naissance inconnue pour un membre : anciennete non "
                       "etablie")
    derniere = datetime.fromisoformat(rapport.last_add)
    if derniere >= seuil:
        return False, (f"dernier ajout le {rapport.last_add[:10]} : plus "
                       f"recent que {seuil.date().isoformat()}")
    return True, (f"{n} carnet(s), forme de sous-serie, dernier ajout le "
                  f"{rapport.last_add[:10]} (> {seuil.date().isoformat()}), "
                  f"aucune issue ouverte")


# --------------------------------------------------------------------------
# LES SORTIES
# --------------------------------------------------------------------------

def dashboard_line(report: dict) -> str:
    """La ligne de tableau de bord : un compte, et ce qui le cause."""
    params = report["params"]
    figees = report["frozen_families"]
    totaux = report["totals"]
    exclus = ", ".join(sorted(params["excluded_roots"]))
    base = (f"census sous-series figees : {len(figees)} famille(s) figee(s) sur "
            f"{totaux['families']} familles numerotees "
            f"({totaux['notebooks']} carnets, seuil "
            f"{params['frozen_days']} j, max {params['max_notebooks']} "
            f"carnets ; non canoniques : "
            f"{totaux.get('non_canonical_notebooks', 0)} ; exclusions : {exclus})")
    if not figees:
        return base
    apercu = ", ".join(f["family"] for f in figees[:8])
    if len(figees) > 8:
        apercu += f", +{len(figees) - 8} autre(s)"
    return f"{base} : {apercu}"


def _rapport_texte(report: dict) -> str:
    params = report["params"]
    totaux = report["totals"]
    lignes = [
        "Sous-series figees en vol -- familles numerotees",
        f"racine : {params['notebooks_root']}",
        f"seuil : {params['frozen_days']} j sans ajout, "
        f"max {params['max_notebooks']} carnets par famille",
        "forme exigee : lettre d'accretion OU sous-repertoire propre "
        "(un carnet du fil principal n'est pas une sous-serie)",
        f"issues ouvertes : {'oui' if params['issues_available'] else 'NON (gh indisponible)'}",
        f"noms non canoniques (seau a part, hors verdict) : "
        f"{totaux.get('non_canonical_notebooks', 0)}",
        "",
    ]
    if not report["frozen_families"]:
        lignes.append("Aucune famille figee.")
        return "\n".join(lignes)
    for famille in report["frozen_families"]:
        membres = ", ".join(Path(m["path"]).name for m in famille["members"])
        lignes.append(f"- {famille['family']}  ({famille['notebooks']} "
                      f"carnets, concept(s) {famille['concepts']})")
        lignes.append(f"    membres : {membres}")
        lignes.append(f"    dernier ajout : {famille['last_add'][:10]}")
        lignes.append(f"    plan : {'oui' if famille['plan'] else 'non'}"
                      + (f" ({famille['readme']})" if famille["readme"] else ""))
        lignes.append(f"    motif : {famille['reason']}")
        lignes.append("")
    return "\n".join(lignes)


def main(argv: list[str] | None = None) -> int:
    analyseur = argparse.ArgumentParser(
        description="Recensement des sous-series figees en vol "
                    "(unite : famille numerotee).")
    analyseur.add_argument("--repo-root", default=str(REPO_ROOT),
                            help="racine du depot (defaut : le depot de l'organe)")
    analyseur.add_argument("--notebooks-root", default=None,
                            help="racine des carnets, relative au depot "
                                 "(defaut : MyIA.AI.Notebooks)")
    analyseur.add_argument("--frozen-days", type=int, default=DEFAULT_FROZEN_DAYS,
                            help=f"jours sans ajout (defaut : {DEFAULT_FROZEN_DAYS})")
    analyseur.add_argument("--max-notebooks", type=int,
                            default=DEFAULT_MAX_NOTEBOOKS,
                            help=f"carnets au-dessus desquels la famille n'est "
                                 f"pas une sous-serie (defaut : {DEFAULT_MAX_NOTEBOOKS})")
    analyseur.add_argument("--json", action="store_true",
                            help="sortie JSON (le rapport complet)")
    analyseur.add_argument("--dashboard-line", action="store_true",
                            help="une ligne pour le tableau de bord")
    analyseur.add_argument("--no-gh", action="store_true",
                            help="ne pas chercher les issues ouvertes")
    args = analyseur.parse_args(argv)

    repo_root = Path(args.repo_root).resolve()
    if args.notebooks_root:
        notebooks_root = (repo_root / args.notebooks_root).resolve()
    else:
        notebooks_root = NOTEBOOKS_ROOT if args.repo_root == str(REPO_ROOT) \
            else (repo_root / "MyIA.AI.Notebooks").resolve()
    if not notebooks_root.is_dir():
        print(f"racine de carnets introuvable : {notebooks_root}",
              file=sys.stderr)
        return 1

    report = census(repo_root, notebooks_root,
                    frozen_days=args.frozen_days,
                    max_notebooks=args.max_notebooks,
                    with_issues=not args.no_gh)

    if args.json:
        print(json.dumps(report, ensure_ascii=False, indent=2))
    elif args.dashboard_line:
        print(dashboard_line(report))
    else:
        print(_rapport_texte(report))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
