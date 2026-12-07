#!/usr/bin/env python3
"""Garde des pages derivees de l'arbre Lean (pages regenerees, jamais ecrites a la main).

Parent : #24183 (page `lean-theorem-duplicates.md`) et #23097 (page
`lean-material-map.md`).

**Pourquoi ce garde existe** (mesure du 2026-11-03) : le job `Scripts Tests
(CPU)` execute tous les tests de `scripts/`, donc le test de derive de
`docs/reference/lean-theorem-duplicates.md` rendait **rouge toute PR de la
flotte** qui touche `scripts/` -- 22 PRs de la lane `myia-ai-01:CoursIA-2`
bloquees le meme jour. La derive elle-meme est legitime (l'arbre Lean bouge,
la page doit suivre) ; c'est la **portee** du predicat qui etait fausse : une
PR qui ne touche pas l'arbre Lean ne peut pas la causer, et la porte globale
lui imputait quand meme la faute.

Ce garde porte le predicat **la ou il est causable** :
  * il est cable sur les PRs qui touchent un fichier `.lean`, un generateur,
    ou une page derivee ;
  * il nomme la commande qui regenere la page (`--write`) ;
  * il ne teste pas l'etat du depot comme un test global : il verifie que la
    page **commitee** suit l'arbre **de la revision testee**.

**Ce que le garde ne fait pas** : il ne remplace pas la lecture du tableau
des paires (c'est un signal, pas un verdict -- la decision de retirer ou
fusionner une preuve est humaine).

**Prealable : l'historique doit etre complet.** Un generateur qui lit
`git log` rend une valeur fausse sur un clone **shallow**, et il la rend
plausible : la page et sa verification partagent la troncature, donc
`--check` s'auto-confirme en local pendant que la porte CI (`fetch-depth: 0`)
rougit. Le garde mesure donc l'historique avant de conclure, et rend
`non_mesurable` -- bloquant, sans accuser la page -- quand il est tronque.

Usage :
    python scripts/lean/check_lean_derived_pages.py            # verdict humain
    python scripts/lean/check_lean_derived_pages.py --json     # verdict machine
    python scripts/lean/check_lean_derived_pages.py --timeout 900
    python scripts/lean/check_lean_derived_pages.py --base origin/main   # attribution
    python scripts/lean/check_lean_derived_pages.py --base origin/main --advisory

**Attribution (#28841).** Avec `--base`, une page `divergente` que la PR n'a
pas causee -- elle n'ecrit ni `.lean`, ni generateur, ni page -- passe en
avertissement : le retard appartient a la base, et le geste de regeneration
est nomme au lieu d'etre exige de la PR. Les statuts `non_mesurable`,
`mesure_impossible` et `illisible` ne sont pas des derives de page : ils
restent bloquants quel que soit `--base`. Mecanique et bornes :
`scripts/ci/freshness_attribution.py`.

**Mode `--advisory` (#30822).** Les pages derivees sont la propriete du bot de
regeneration (`derived-pages-cron.yml`, PR de livraison
`chore/derived-pages-refresh-pending`) : une PR de feature ne les regenere
plus sur sa branche. Raison mesuree (scan `merge-tree` du 06/12, #30822) : la
garde bloquante exigeait de chaque PR touchant l'arbre Lean qu'elle regenere
la page, donc deux PR la regeneraient chacune de leur cote et la seconde a
fusionner heritait un conflit textuel sur un fichier qu'aucune des deux
n'avait a ecrire. Dans ce mode l'organe **nomme** la situation (annotations
`::notice` / `::warning`, proprietaire nomme) et sort **toujours 0**.

Il ne mesure alors que ce qui a un sens de mesurer sur une branche :

  * la PR **ecrit** une page derivee : avertit et demande de la retirer (page
    generee) ou de remettre la table a l'etat de la base (page MIXTE, le
    README de la serie) -- sans interroger les generateurs, sauf s'il y a
    lieu de controler l'un d'eux ;
  * la PR touche un **generateur** : l'organe l'interroge sur l'arbre teste,
    c'est le controle du generateur, et il rend son verdict en annotation ;
  * la PR ne touche que des **entrees** (un `.lean`, un carnet) : la derive
    est attendue par construction et le bot la repare sur `main` -- rien a
    mesurer, l'organe rend une annotation et s'arrete.

Le mode par defaut reste fail-closed : c'est lui que le cron interroge comme
post-condition, sur l'arbre regenere, avant de pousser.

**Casse contre derive (#30869).** Un `--check` non nul ne dit pas, a lui seul,
si la page a derive ou si le generateur s'est casse : les deux rendent rc=1,
et un mode qui les confond classe `divergente` une traceback -- la PR mergerait
verte avec un outil casse. Le discriminant est la sonde `--json` du generateur
(un modele publie = la mesure est faite, donc derive ; traceback ou sortie
illisible = casse). Le mode `--generateur-casse` expose ce verdict a un job
bloquant dont le nom ne porte PAS `advisory` : la derive reste advisory, la
casse rougit.
"""

from __future__ import annotations

import argparse
import fnmatch
import json
import subprocess
import sys
import time
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]

sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))

from freshness_attribution import (  # noqa: E402
    attribuer,
    echapper,
    fichiers_propres,
    message,
)

# Entrees des pages derivees : l'arbre Lean (les carnets qui portent des blocs
# Lean comptent), les generateurs, leurs registres, et les pages elles-memes.
MOTIFS_ENTREE: tuple[str, ...] = (
    "**/*.lean",
    "**/lakefile.toml",
    "scripts/lean/lean_*.py",
    "scripts/lean/check_lean_derived_pages.py",
    "docs/reference/lean-*.md",
    "MyIA.AI.Notebooks/SymbolicAI/Lean/README.md",
    # `Lean/**/*.ipynb` exige AU MOINS un repertoire entre `Lean/` et le
    # fichier : les carnets a la racine de la serie (`Lean/Lean-06-...ipynb`),
    # qui sont la majorite de la table de maturite, echappaient a l'entree.
    # Une PR qui les ecrivait sans regenerer le README etait alors classee
    # `heritee` au lieu de `causee`. Les deux motifs sont necessaires.
    "MyIA.AI.Notebooks/SymbolicAI/Lean/**/*.ipynb",
    "MyIA.AI.Notebooks/SymbolicAI/Lean/*.ipynb",
    "scripts/lean/ci_lakes.json",
    "scripts/lean/lean_births.json",
)

# Code de sortie conventionnel d'un generateur qui n'a pas pu MESURER (il le
# dit lui-meme : ni `--write` ni `--check` n'ont ete executes, la page sur
# disque n'a pas ete touchee). Distinct de 1 (`divergente`) : la page peut
# etre parfaitement saine, c'est la machine qui n'a pas repondu a l'organe
# amont. Convention posee par `scripts/lean/lean_material_map.py`
# (`UNMEASURABLE_RC`).
GENERATOR_UNMEASURABLE_RC = 2

# (generateur, page). Le generateur est l'organe qui possede la page : il
# sait la regenerer (`--write`) et la verifier (`--check`). Le garde ne
# reimplementerait ni l'un ni l'autre -- il les **interroge**.
PAGES: tuple[tuple[str, str], ...] = (
    ("scripts/lean/lean_theorem_duplicates.py",
     "docs/reference/lean-theorem-duplicates.md"),
    ("scripts/lean/lean_material_map.py",
     "docs/reference/lean-material-map.md"),
    ("scripts/lean/lean_series_maturity.py",
     "MyIA.AI.Notebooks/SymbolicAI/Lean/README.md"),
)

# Les generateurs qui lisent l'HISTORIQUE (`git log`, `rev-list`, `blame`), par
# opposition a ceux qui ne lisent que l'ARBRE (`git ls-files`). La distinction
# n'est pas cosmetique : un clone **shallow** tronque l'historique, donc ces
# generateurs rendent une valeur fausse -- et ils la rendent **plausible**, ce
# qui est precisement ce qui les rend dangereux.
#
# `lean_material_map.py` calcule sa colonne « Naissance » avec
# `git log -1 --diff-filter=A` : sur un historique tronque, tout lac anterieur a
# la frontiere rend la date de la frontiere (mesure du 2026-11-05 : 35 fois
# `2026-10-17` la ou `main` n'en porte aucune).
# `lean_theorem_duplicates.py` ne lit que `git ls-files` : insensible a la
# troncature, il n'a pas a etre bloque pour elle.
READS_HISTORY: frozenset[str] = frozenset({
    "scripts/lean/lean_material_map.py",
})

# --- le modele des pages a proprietaire (#30822) -----------------------------
#
# Qui regenere les pages, et sur quelle branche.
# Sans article : les phrases l'emploient apres « au » ou « le ».
PROPRIETAIRE = ("bot de regeneration (workflow `derived-pages-cron.yml`, PR de "
                "livraison `chore/derived-pages-refresh-pending`)")

# La page MIXTE : le generateur n'y reecrit QU'UNE SECTION (la table « Statut
# de maturite », `lean_series_maturity.py`) d'un README que les humains
# editeent aussi -- un carnet neuf y ajoute sa ligne de navigation. Dire de
# cette page « retirez-la de la branche » jetterait cette ligne avec la table.
PAGE_MIXTE = "MyIA.AI.Notebooks/SymbolicAI/Lean/README.md"

# Les generateurs et l'organe lui-meme. Une PR qui les touche est la seule
# pour laquelle interroger la page sur une branche apprend quelque chose :
# c'est le controle du GENERATEUR (sort-il ? rend-il un verdict ?), pas celui
# de la page commitee, qui appartient a la base.
MOTIFS_GENERATEURS: tuple[str, ...] = (
    "scripts/lean/lean_*.py",
    "scripts/lean/check_lean_derived_pages.py",
)


def _sonde_mesure(generator: str, gen_path: Path, root: Path,
                  timeout: int) -> tuple[bool | None, str]:
    """Le generateur sait-il encore MESURER ? Sonde `--json` (#30869).

    Un `--check` non nul ne dit pas, a lui seul, si la page a derive ou si le
    generateur s'est casse : les deux rendent rc=1. Le discriminant est le
    mode machine du generateur -- il calcule son modele et le publie sans
    comparer la page. Un JSON parsable veut donc dire « la mesure est faite,
    il y a derive ou non » ; un traceback ou une sortie illisible veut dire
    « le generateur est casse ».

    Rend `(verdict, detail)` :

      * `(True, "")`  -- la mesure est faite : le rc de `--check` est un
        verdict de derive ;
      * `(False, x)`  -- le generateur est casse ; `x` nomme la derniere
        ligne de sa sortie (le message d'exception, quand il y en a un) ;
      * `(None, "")`  -- la sonde ne conclut pas : le generateur n'annonce
        pas `--json` (la capacite ne fait pas partie de son contrat), ou la
        sonde a expire. Un delai n'est pas une casse -- meme doctrine que
        `expiree` : on ne rougit pas une PR pour un runner lent.
    """
    try:
        aide = subprocess.run(
            [sys.executable, str(gen_path), "--help"],
            cwd=str(root), capture_output=True, text=True,
            encoding="utf-8", errors="replace", timeout=timeout)
    except subprocess.TimeoutExpired:
        return None, ""
    if "--json" not in ((aide.stdout or "") + (aide.stderr or "")):
        return None, ""
    try:
        proc = subprocess.run(
            [sys.executable, str(gen_path), "--json"],
            cwd=str(root), capture_output=True, text=True,
            encoding="utf-8", errors="replace", timeout=timeout)
    except subprocess.TimeoutExpired:
        return None, ""
    if proc.returncode == GENERATOR_UNMEASURABLE_RC:
        # Le generateur a TOURNE et a declare sa mesure impossible : ce n'est
        # pas une casse, c'est l'etat de la machine.
        return None, ""
    try:
        charge = json.loads(proc.stdout or "")
    except (json.JSONDecodeError, ValueError):
        charge = None
    if isinstance(charge, dict):
        return True, ""
    sortie = (proc.stderr or proc.stdout or "").strip()
    detail = sortie.splitlines()[-1] if sortie else (
        "le generateur a rendu rc=%d en mode --json sans sortie"
        % proc.returncode)
    return False, detail


def _run_check(generator: str, timeout: int, repo_root: Path | None = None) -> dict:
    """Interroge un generateur en mode `--check`.

    Rend `{"generator", "page", "status", "drifted", "casse", "rc",
    "duration_s", "detail"}`, avec `status` :

      * `conforme`   -- le generateur a rendu 0 ;
      * `divergente` -- le generateur a rendu non nul, mais sa sonde `--json`
        a montre qu'il MESURE encore : la page ne suit plus l'arbre ;
      * `casse`      -- le generateur rend non nul et sa mesure ne sort plus
        (traceback, JSON illisible). Ce que le `--check` rapportait comme une
        derive etait le symptome d'un outil casse -- un mode qui conclut
        « divergente » ici blanchirait la casse, et la PR mergerait verte
        (#30869) ;
      * `illisible` -- generateur ou page absente : « je n'ai pas pu lire »
        n'est pas « c'est conforme », donc BLOQUE aussi (une installation
        cassee doit se voir) ;
      * `expiree`    -- le generateur a depasse le delai. Ce n'est PAS un
        defaut de la page : c'est une contrainte de temps de la machine.
        Elle est signalee, elle ne bloque pas -- sinon une page lente
        condamnerait les PRs Lean sans dire pourquoi.

    `casse` est un booleen a part de `status` : le job bloquant (#30869) ne
    regarde que lui, pour rougir sur la casse sans juger la derive.
    """
    root = Path(repo_root) if repo_root is not None else REPO_ROOT
    gen_path = root / generator
    page = root / dict(PAGES)[generator]
    start = time.monotonic()
    if not gen_path.is_file():
        # Le generateur attendu a disparu : ce n'est pas une derive de page,
        # c'est l'organe qui ne peut plus mesurer du tout. Le job bloquant
        # (#30869) le compte comme une casse -- le cron, lui, echouerait de
        # toute facon sur l'arbre regenere.
        return {"generator": generator, "page": str(page), "status": "illisible",
                "drifted": True, "casse": True, "rc": None, "duration_s": 0.0,
                "detail": "generateur absent : %s" % generator}
    if not page.is_file():
        return {"generator": generator, "page": str(page), "status": "illisible",
                "drifted": True, "casse": False, "rc": None, "duration_s": 0.0,
                "detail": "page absente : %s" % page}
    try:
        proc = subprocess.run(
            [sys.executable, str(gen_path), "--check"],
            cwd=str(root), capture_output=True, text=True,
            encoding="utf-8", errors="replace", timeout=timeout)
    except subprocess.TimeoutExpired:
        return {"generator": generator, "page": str(page), "status": "expiree",
                "drifted": False, "casse": False, "rc": None,
                "duration_s": round(time.monotonic() - start, 1),
                "detail": "verification expiree apres %d s" % timeout}
    out = (proc.stdout or proc.stderr or "").strip()
    detail = out.splitlines()[-1] if out else ""
    if proc.returncode != 0 and not detail:
        # Un generateur qui sort en erreur SANS rien dire n'est pas un verdict
        # muet : le garde doit pouvoir nommer la page et le geste.
        detail = "le generateur a rendu rc=%d sans message" % proc.returncode
    if proc.returncode == GENERATOR_UNMEASURABLE_RC:
        # Le generateur a declare sa mesure IMPOSSIBLE : ce n'est pas un
        # verdict sur la page, c'est l'etat de la machine qui interdit de
        # conclure. La page sur disque n'a PAS ete modifiee, donc la regeneree
        # serait un piege : elle y ecrirait une mesure degradee. On bloque
        # (comme le clone shallow) mais en nommant le bon geste.
        return {
            "generator": generator,
            "page": str(page),
            "status": "mesure_impossible",
            "drifted": True,
            "casse": False,
            "rc": proc.returncode,
            "duration_s": round(time.monotonic() - start, 1),
            "detail": detail or "le generateur n'a pas pu mesurer la page",
        }
    casse = False
    if proc.returncode != 0:
        # rc non nul : derive OU casse ? Le `--check` ne le dit pas. La sonde
        # `--json` tranche (#30869) : un modele publie = la mesure est faite,
        # donc derive ; pas de modele = l'outil est casse.
        mesure, sonde_detail = _sonde_mesure(generator, gen_path, root, timeout)
        if mesure is False:
            casse = True
            detail = "generateur casse (sonde --json) : %s" % sonde_detail
        elif mesure is None and "Traceback (most recent call last)" in (
                proc.stderr or ""):
            # Repli pour un generateur qui n'annonce pas `--json` : un
            # traceback ne peut pas etre un verdict de derive.
            casse = True
            detail = ("generateur casse (traceback) : %s"
                      % ((proc.stderr or "").strip().splitlines() or [""])[-1])
    return {
        "generator": generator,
        "page": str(page),
        "status": "casse" if casse else (
            "conforme" if proc.returncode == 0 else "divergente"),
        "drifted": proc.returncode != 0,
        "casse": casse,
        "rc": proc.returncode,
        "duration_s": round(time.monotonic() - start, 1),
        "detail": detail,
    }


def shallow_clone_detail(repo_root: Path | None = None) -> str | None:
    """Rend le motif si l'historique est tronque (clone shallow), sinon `None`.

    **Pourquoi ce prealable existe** (mesure du 2026-11-05). Une page regeneree
    sur un clone shallow a ecrit 35 fois la date de frontiere a la place des
    vraies dates de naissance, et le `--check` **local** rendait CONFORME : le
    generateur et la page partageaient la meme troncature, donc la verification
    se confirmait elle-meme. La porte CI, elle, tourne sur `fetch-depth: 0` et
    a rougi. Un verdict local sur un historique tronque ne mesure donc rien, et
    il se trompe dans les **deux** sens : faux vert sur une page corrompue par
    la troncature, faux rouge sur une page saine regeneree sur un historique
    complet. C'est pourquoi il bloque au lieu de passer.

    Un repertoire qui n'est pas un depot git n'est pas concerne : la mesure
    revient alors aux generateurs, qui diront ce qu'ils ne peuvent pas lire.
    """
    root = Path(repo_root) if repo_root is not None else REPO_ROOT
    try:
        proc = subprocess.run(
            ["git", "-C", str(root), "rev-parse", "--is-shallow-repository"],
            capture_output=True, text=True, encoding="utf-8",
            errors="replace", timeout=30)
    except (OSError, subprocess.SubprocessError):
        return None
    if proc.returncode != 0:
        return None
    if (proc.stdout or "").strip() != "true":
        return None
    boundary = ""
    try:
        shallow_file = root / ".git" / "shallow"
        if shallow_file.is_file():
            head = shallow_file.read_text(encoding="utf-8").split()
            if head:
                boundary = " (frontiere %s)" % head[0][:10]
    except OSError:
        boundary = ""
    return (
        "historique TRONQUE : clone shallow%s -- les generateurs qui lisent "
        "`git log` rendent la date de la frontiere au lieu de la vraie, et le "
        "verdict local s'auto-confirme. Repare par `git fetch --unshallow`, "
        "puis regenere la page." % boundary)


def check_all(timeout: int = 900, repo_root: Path | None = None) -> list[dict]:
    """Verifie toutes les pages derivees. Rend la liste des verifications.

    Le statut `non_mesurable` (clone shallow) est BLOQUANT, mais il se nomme
    pour ce qu'il est : ce n'est pas un verdict sur la page, c'est l'etat du
    depot qui interdit de conclure. Le regenerer ici serait exactement le
    piege -- la page ressortirait avec des dates fabriquees.
    """
    root = Path(repo_root) if repo_root is not None else REPO_ROOT
    truncated = shallow_clone_detail(root)
    results: list[dict] = []
    for gen, page in PAGES:
        if truncated is not None and gen in READS_HISTORY:
            results.append({
                "generator": gen,
                "page": str(root / page),
                "status": "non_mesurable",
                "drifted": True,
                "casse": False,
                "rc": None,
                "duration_s": 0.0,
                "detail": truncated,
            })
            continue
        results.append(_run_check(gen, timeout, root))
    return results


def _bloque(resultat: dict) -> bool:
    """Ce resultat bloque-t-il la jambe ?

    Un statut de machine bloque toujours : ce n'est pas une derive de page,
    c'est l'impossibilite de conclure, et l'attribution ne l'absout pas. Une
    `divergente` ne bloque que si la PR l'a causee -- ou si l'attribution n'a
    pas pu etre faite (fail-closed, cf `freshness_attribution`).
    """
    if resultat["status"] in ("non_mesurable", "mesure_impossible", "illisible"):
        return True
    if resultat["status"] == "casse":
        # Un generateur casse n'est jamais une derive de page : aucune
        # attribution ne l'absout, et le job bloquant le rougit (#30869).
        return True
    if resultat["status"] != "divergente":
        return False
    attribution = resultat.get("attribution")
    return True if attribution is None else bool(attribution["bloquant"])


def pages_ecrites(fichiers: list[str] | None) -> list[str]:
    """Pages derivees que les commits PROPRES de la PR ecrivent (`base..HEAD`).

    Une liste vide rendue sur `fichiers is None` signifie « je ne sais pas »,
    pas « la PR n'ecrit rien » : l'appelant qui tient une base illisible doit
    le lire comme tel.
    """
    if not fichiers:
        return []
    vus = set(fichiers)
    return [page for _, page in PAGES if page in vus]


def touche_generateur(fichiers: list[str] | None) -> bool:
    """La PR ecrit-elle un generateur, ou l'organe lui-meme ?"""
    if not fichiers:
        return False
    return any(fnmatch.fnmatchcase(f, motif)
               for f in fichiers for motif in MOTIFS_GENERATEURS)


def _attacher_attribution(results: list[dict],
                          fichiers: list[str] | None) -> dict | None:
    """Attribue chaque derive de PAGE (#28841) ; rend l'attribution posee.

    Un statut de machine (`non_mesurable`, `mesure_impossible`, `illisible`)
    n'est pas une derive et ne s'attribue pas.
    """
    pour_pages = [r for r in results if r["status"] == "divergente"]
    if not pour_pages:
        return None
    attribution = attribuer(True, fichiers, MOTIFS_ENTREE)
    for r in pour_pages:
        r["attribution"] = attribution
    return attribution


def _nom(page: str) -> str:
    """Chemin de page lisible dans une annotation : relatif a la racine."""
    try:
        return Path(page).resolve().relative_to(REPO_ROOT).as_posix()
    except ValueError:
        return Path(page).as_posix()


def notices_advisory(results: list[dict] | None,
                     fichiers: list[str] | None) -> list[tuple[str, str, str]]:
    """Ce que le detecteur annonce -- jamais un rouge.

    Rend une liste de `(niveau, titre, corps)`, `niveau` valant `notice` ou
    `warning`. Une liste vide ne se produit pas : un detecteur muet se lirait
    comme une verification.

    Trois familles, de la plus contraignante a la plus generale :

    * la PR **ecrit** une page derivee : elle n'est pas la proprietaire. La
      page generee se retire de la branche ; la page MIXTE (le README de la
      serie) ne retire que sa table -- le reste du README est a la PR ;
    * la PR touche un **generateur** : les pages ont ete mesurees sur l'arbre
      teste, et chaque verdict est rendu pour ce qu'il est (conforme, derive
      causee ou heritee, non mesuree) ;
    * la PR ne touche que des **entrees** : rien n'a ete mesure, parce que
      rien ne pouvait l'etre utilement -- la derive est attendue, et le bot
      la repare sur `main`.

    `results is None` encode la troisieme famille : « non mesure », qui ne se
    confond jamais avec « conforme ».
    """
    annotations: list[tuple[str, str, str]] = []

    for page in pages_ecrites(fichiers):
        if page == PAGE_MIXTE:
            annotations.append((
                "warning",
                "Pages Lean derivees -- table regeneree sur la branche",
                "Cette PR ecrit aussi %s. Ce README est un fichier MIXTE : vos "
                "modifications hors table restent les bienvenues, mais la table "
                "« Statut de maturite » y est generee par "
                "scripts/lean/lean_series_maturity.py et appartient au %s. Ne la "
                "regenerez pas sur la branche : remettez cette section a l'etat "
                "de la base." % (page, PROPRIETAIRE)))
        else:
            annotations.append((
                "warning",
                "Pages Lean derivees -- ecrites par cette PR",
                "Cette PR ecrit %s. Cette page appartient au %s : depuis #30822 "
                "une PR de feature ne la regenere plus -- deux PR qui la "
                "regenerent chacune de leur cote se contredisent dessus, et "
                "c'est la seconde a fusionner qui herite le conflit. Retirez-la "
                "de la branche en la remettant a l'etat de la base ; le bot la "
                "regenere sur `main`." % (page, PROPRIETAIRE)))

    if results is None:
        if not annotations:
            annotations.append((
                "notice",
                "Pages Lean derivees -- rien a faire sur cette branche",
                "Cette PR touche des entrees des pages derivees mais n'ecrit "
                "ni les pages ni leurs generateurs : c'est le %s qui les "
                "regenere sur `main`. Ne pas les regenerer sur la branche "
                "(#30822) : la derive y est attendue, et le bot la repare."
                % PROPRIETAIRE))
        else:
            # La(les) page(s) ecrite(s) sont deja nommees ci-dessus. Une
            # seconde annonce ne doit pas affirmer le contraire (« la PR
            # n'ecrit pas les pages ») : elle dit seulement ce qui n'a pas
            # ete mesure, et pourquoi.
            annotations.append((
                "notice", "Pages Lean derivees -- rien a mesurer",
                "Les generateurs n'ont pas ete interroges : la PR n'en touche "
                "aucun, et la reponse ne depend pas d'une mesure. C'est le %s "
                "qui regenere les pages sur `main`." % PROPRIETAIRE))
        return annotations

    derives = [r for r in results if r["status"] != "conforme"]
    if not derives:
        annotations.append((
            "notice", "Pages Lean derivees -- conformes",
            "%d page(s) derivee(s) conforme(s) a l'arbre Lean de cette "
            "revision." % len(results)))
        return annotations

    for r in derives:
        nom = _nom(r["page"])
        if r["status"] == "casse":
            # La derive reste advisory, mais la casse a son propre job
            # bloquant (#30869) : ici on la NOMME seulement, sans rougir.
            annotations.append((
                "warning", "Pages Lean derivees -- generateur casse",
                "%s : le generateur %s ne rend plus sa mesure (%s). Le job "
                "« generateur casse » est, lui, bloquant : c'est une casse de "
                "l'outil, pas une derive de la page."
                % (nom, r["generator"], r["detail"])))
        elif r["status"] == "divergente":
            verdict = (r.get("attribution") or {}).get("verdict",
                                                       "non_attribuable")
            if verdict == "causee":
                annotations.append((
                    "notice",
                    "Pages Lean derivees -- derive causee par cette PR",
                    "%s ne suit plus l'arbre de cette revision : la PR touche une "
                    "de ses entrees ou son generateur. Elle appartient au %s : "
                    "c'est lui qui la regenere sur `main`, ne pas la regenerer "
                    "sur la branche." % (nom, PROPRIETAIRE)))
            elif verdict == "heritee":
                annotations.append((
                    "notice", "Pages Lean derivees -- derive heritee",
                    "La derive de %s est heritee de la base : cette PR n'ecrit "
                    "aucune de ses entrees. C'est le %s qui la regenere sur "
                    "`main`." % (nom, PROPRIETAIRE)))
            else:
                annotations.append((
                    "notice", "Pages Lean derivees -- derive nommee",
                    "La derive de %s n'a pas pu etre attribuee (base illisible "
                    "dans ce clone). C'est le %s qui la regenere sur `main`."
                    % (nom, PROPRIETAIRE)))
        elif r["status"] == "expiree":
            annotations.append((
                "warning", "Pages Lean derivees -- non mesuree",
                "%s : %s. Ce n'est pas un defaut de la page, et ce job ne "
                "bloque pas." % (nom, r["detail"])))
        else:
            # `non_mesurable`, `mesure_impossible`, `illisible` : la page n'a
            # pas ete mesuree. Ce n'est pas un verdict sur elle -- et ce job ne
            # bloque pas : ce qui bloque reste la post-condition du cron.
            annotations.append((
                "warning", "Pages Lean derivees -- non mesuree",
                "%s : %s. Ne pas regenerer sur cette branche ; la "
                "post-condition du cron reste, elle, bloquante."
                % (nom, r["detail"])))
    return annotations


def _advisory(base: str | None, timeout: int) -> int:
    """Mode detecteur : nomme la situation et sort TOUJOURS 0.

    La mesure n'est lancee que si elle peut apprendre quelque chose : sans
    base (verdict absolu, `workflow_dispatch`), base illisible (on mesure sans
    attribuer), ou generateur touche (controle du generateur). Une PR qui ne
    touche que des entrees ne paie pas les generateurs.
    """
    fichiers = None if base is None else fichiers_propres(REPO_ROOT, base)
    base_illisible = base is not None and fichiers is None
    results: list[dict] | None = None
    if base is None or base_illisible or touche_generateur(fichiers):
        results = check_all(timeout)
        _attacher_attribution(results, fichiers)
    if base_illisible:
        print("::warning title=%s::%s" % (
            echapper("Pages Lean derivees -- base illisible"),
            echapper("La base n'a pas pu etre lue dans ce clone : l'attribution "
                     "est impossible. Verdict absolu, sans attribution ; ce job "
                     "ne bloque pas.")))
    for niveau, titre, corps in notices_advisory(results, fichiers):
        print("::%s title=%s::%s" % (niveau, echapper(titre), echapper(corps)))
    if results is None:
        print("pages Lean derivees : detecteur advisory -- rien a mesurer sur "
              "cette branche, aucune regeneration attendue.")
    else:
        casses = [r for r in results if r.get("casse")]
        print("pages Lean derivees : detecteur advisory -- %d page(s) mesuree(s), "
              "%d en derive ; aucune regeneration attendue sur cette branche."
              % (len(results), sum(1 for r in results if r["drifted"])))
        if casses:
            # Le detecteur ne peut pas rougir (contrat du job), mais il ne
            # doit pas laisser croire que tout va bien : la casse est portee
            # par le job bloquant voisin, il le dit.
            print("generateur(s) casse(s) : %d -- voir le job bloquant "
                  "« generateur casse »." % len(casses))
    return 0


def _generateur_casse(base: str | None, timeout: int) -> int:
    """Mode du job BLOQUANT (#30869) : rougit sur la casse, jamais sur la derive.

    Le corps de ce mode est une seule question : les generateurs qui
    possedent les pages rendent-ils encore leur mesure sur l'arbre de la PR ?
    Une page qui a derive n'est pas un motif de rouge -- c'est le bot de
    regeneration qui la fait suivre sur `main`, et le job advisory voisin la
    nomme. Un generateur qui ne rend plus rien, si : la PR qui l'a casse
    mergerait sinon verte, et le cron echouerait apres coup sur `main`.

    Portee : la mesure n'est payee que si la PR touche un generateur (meme
    regle de cout que le mode advisory). Base absente ou illisible : on
    mesure tout -- une panne de lecture ne doit pas blanchir une casse.
    """
    fichiers = None if base is None else fichiers_propres(REPO_ROOT, base)
    if base is not None and fichiers is not None and not touche_generateur(fichiers):
        print("generateurs : cette PR ne touche aucun generateur -- rien a "
              "verifier (la derive de page reste advisory).")
        return 0
    results = check_all(timeout)
    casses = [r for r in results if r.get("casse")]
    for r in casses:
        print("::error title=%s::%s" % (
            echapper("Generateur casse"),
            echapper("%s ne rend plus sa mesure (%s) : %s"
                     % (r["generator"], r["detail"], _nom(r["page"])))))
    if casses:
        print("generateurs : %d casse(s) sur %d -- l'outil de mesure est "
              "casse, ce n'est pas une derive de page." % (len(casses),
                                                           len(results)))
        return 1
    print("generateurs : %d mesure(s), aucune casse ; la derive eventuelle "
          "reste advisory." % len(results))
    return 0


def main(argv: list | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Pages derivees de l'arbre Lean : la page suit-elle l'arbre ?")
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--json", action="store_true",
                      help="verdict machine (rapport JSON pur sur stdout)")
    mode.add_argument("--advisory", action="store_true",
                      help="mode detecteur (#30822) : nomme la situation par "
                           "des annotations `::notice` / `::warning` et sort "
                           "toujours 0. Le job appelant porte `advisory` dans "
                           "son nom, donc pr_gate.py le classe hors du lot "
                           "bloquant (regle 6).")
    mode.add_argument("--generateur-casse", dest="generateur_casse",
                      action="store_true",
                      help="mode du job bloquant (#30869) : rougit (1) quand "
                           "un generateur ne rend plus sa mesure, et seulement "
                           "dans ce cas -- une derive de page reste advisory. "
                           "Le job appelant ne doit PAS porter `advisory` dans "
                           "son nom (pr_gate.py, regle 6).")
    ap.add_argument("--base", default=None,
                    help="reference de base : active l'attribution (#28841). "
                         "Absente -> verdict absolu, comme avant.")
    ap.add_argument("--timeout", type=int, default=900,
                    help="secondes accordees a chaque generateur (defaut: 900)")
    args = ap.parse_args(argv)

    if args.advisory:
        return _advisory(args.base, args.timeout)
    if args.generateur_casse:
        return _generateur_casse(args.base, args.timeout)

    results = check_all(args.timeout)

    # Attribution (#28841) : elle ne porte que sur les derives de PAGE. Un
    # statut de machine (`non_mesurable`, `mesure_impossible`, `illisible`)
    # n'est pas une derive et ne s'attribue pas.
    attribution = None
    if args.base is not None:
        attribution = _attacher_attribution(
            results, fichiers_propres(REPO_ROOT, args.base))

    drifted = [r for r in results if r["drifted"]]
    bloquees = [r for r in drifted if _bloque(r)]
    casses = [r for r in results if r.get("casse")]
    expirees = [r for r in results if r["status"] == "expiree"]
    unmeasurable = [r for r in bloquees if r["status"] == "non_mesurable"]
    impossible = [r for r in bloquees if r["status"] == "mesure_impossible"]

    if args.json:
        print(json.dumps({
            "pages": results,
            "drifted": bool(drifted),
            "bloquant": bool(bloquees),
            "casse": bool(casses),
            "casses": [r["generator"] for r in casses],
            "expired": bool(expirees),
            "non_mesurable": bool(unmeasurable),
            "mesure_impossible": bool(impossible),
            "base": args.base,
            "attribution": attribution,
            "heritees": [r["page"] for r in drifted if not _bloque(r)],
            "n_pages": len(results),
        }, indent=2, sort_keys=True))
    else:
        for r in results:
            print("%-12s %s (%.1f s)"
                  % (r["status"].upper(), r["page"], r["duration_s"]))
            if r["drifted"]:
                print("   %s" % (r["detail"] or "la page ne suit pas l'arbre"))
                if r["status"] == "casse":
                    # Le geste n'est pas « regenerer » : la page n'a pas ete
                    # mesuree, c'est l'outil qui est casse. Regenerer avec un
                    # outil casse ecrirait n'importe quoi.
                    print("   geste : reparer le generateur, PAS regenerer")
                elif r["status"] == "non_mesurable":
                    # Nommer `--write` ici enverrait la lane droit dans le
                    # piege : la page ressortirait avec des dates fabriquees.
                    print("   geste : reparer l'historique, PAS regenerer")
                elif r["status"] == "mesure_impossible":
                    # Meme piege, autre cause : la page n'a pas ete mesuree,
                    # elle n'est pas pour autant fausse. Regenerer ici
                    # ecrirait une mesure degradee (la colonne de couverture
                    # tomberait a `hors matrice` pour tous les lacs).
                    print("   geste : la machine n'a pas repondu -- NE PAS"
                          " regenerer ici ; rejouer ou elargir le budget")
                elif not _bloque(r):
                    # Derive heritee : la page ne suit pas l'arbre, mais la PR
                    # n'ecrit aucune de ses entrees. Le geste est nomme pour la
                    # base ; il n'est pas exige de la PR.
                    print("   %s" % message(r["attribution"]["verdict"],
                                            "python %s --write"
                                            % r["generator"]))
                else:
                    print("   regenere par : python %s --write"
                          % r["generator"])
            elif r["status"] == "expiree":
                print("   %s -- NON BLOQUANT (contrainte de temps, pas un "
                      "defaut de la page)" % r["detail"])

    # Une seule ligne de verdict : un « conforme » qui suivrait une ligne
    # « DIVERGENTE » se lirait comme un acquittement.
    #
    # En mode `--json`, cette ligne part sur **stderr** : stdout doit rester
    # un JSON PARSABLE, sinon le rapport se lit comme un fichier casse. Mesure
    # du 2026-11-03 : la premiere passe de la porte CI a echoue sur un
    # `json.load` alors que le verdict etait « CONFORME (2 pages) » -- les
    # deux pages suivaient l'arbre, mais la sortie melangeait JSON et texte.
    stream = sys.stderr if args.json else sys.stdout
    if bloquees:
        if casses:
            # Une casse nommee « DIVERGENCE » accuserait la page d'un defaut
            # dont la cause est l'outil -- exactement le contresens de #30869.
            print("VERDICT: GENERATEUR CASSE (%d sur %d -- reparer le "
                  "generateur, la page n'a pas ete mesuree)"
                  % (len(casses), len(results)), file=stream)
        elif len(unmeasurable) == len(bloquees):
            # Rien n'a ete mesure : dire « DIVERGENCE » accuserait la page
            # d'un defaut dont la seule cause mesuree est la troncature.
            print("VERDICT: NON MESURABLE (%d page(s) sur %d -- clone "
                  "shallow)" % (len(bloquees), len(results)), file=stream)
        elif len(impossible) == len(bloquees):
            # Meme raison, autre cause : la machine n'a pas repondu a l'organe
            # amont. La page n'est pas accusee a tort -- elle n'est pas
            # certifiable ici.
            print("VERDICT: MESURE IMPOSSIBLE (%d page(s) sur %d -- la machine "
                  "n'a pas repondu)" % (len(bloquees), len(results)), file=stream)
        else:
            print("VERDICT: DIVERGENCE (%d page(s) sur %d)"
                  % (len(bloquees), len(results)), file=stream)
        return 1
    if drifted:
        # Toute la derive est heritee : la PR n'ecrit aucune entree des pages.
        # Le retard appartient a la base ; on le nomme, on ne le lui impute
        # pas. Non bloquant, et le message dit quoi faire sur `main`.
        print("VERDICT: HERITE (%d page(s) sur %d -- la PR n'ecrit aucune "
              "entree ; regenerer sur main)"
              % (len(drifted), len(results)), file=stream)
        return 0
    print("VERDICT: CONFORME (%d page(s))" % len(results), file=stream)
    return 0


if __name__ == "__main__":
    sys.exit(main())
