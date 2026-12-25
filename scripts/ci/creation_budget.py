#!/usr/bin/env python3
"""Budget de creation de carnets, a l'echelle de la FLOTTE (#23174).

Mandat (user, session directe du 2026-10-28, via le coordinateur) :

    « Il faut ralentir la creation de carnets, qui ne doit correspondre
    qu'au rythme auquel les issues ouvertes le proposent, c'est a dire une
    minorite a cote des nombreuses issues de corrections ouvertes. »

    « ... ralentir les nouvelles creations (pas les arreter, juste ralentir) »

Ce module porte la DETECTION et la DERIVATION ; le compteur et le
branchement dans le tapis sont ailleurs :

  * `scripts/ci/creation_budget_counter.py` mesure l'etat et ecrit l'etat ;
  * `scripts/pick_idle_grain.py` lit l'etat et ecarte un grain de creation
    quand le compteur depasse le budget, avec la cause nommee
    `BUDGET CREATION`.

Deux decisions de conception, toutes deux mesurees.

1. LE DEPOT EST L'ORACLE, LA PROSE EST UN TEMOIGNAGE DATE
------------------------------------------------------------
« Ce grain livre-t-il un carnet neuf ? » se repond en opposant le depot
(`git ls-tree -r origin/main`) a l'issue :

  O1 serie + rang  -> le rang est-il deja livre dans cette serie ?
  O2 fichier cite  -> l'issue cite-t-elle un `.ipynb` absent du depot ?
  O3 phrase        -> l'issue DECLARE-t-elle la creation ?

O2 ne declare « absent » que si le nom cite n'est dans le depot SOUS AUCUN
nom : le registre des renommages (`docs/reference/rename-ledger.tsv` puis
`docs/reference/rename-ledger.d/`, #30717) est consulte, parce qu'un carnet
renomme existe deja sous son nouveau nom (#24887). Un registre absent ne
change rien.

Un VETO de reparation (audit, correction, renumerotation, collision, prose)
l'emporte sur les trois : un grain de reparation n'est JAMAIS ecarte. Le sens
de l'erreur est choisi -- on saute un carnet neuf *quand on le sait*, on ne
saute pas un grain qu'on ne sait pas classer.

Mesure du 2026-10-28 (jeu de controle derive des PRs OUVERTES : positifs =
`Add|Feat` qui ajoutent un `.ipynb` absent de main, negatifs =
`Fix|Docs|Refactor` qui modifient un `.ipynb` present) :

    precision 1,00 (0 faux positif sur 55 negatifs)
    rappel    0,92 (11 des 12 positifs classables ; 7 indetermines)

La polarite existante (`scripts/coordination/series_saturation.py::polarity`) a ete
mesuree sur le meme jeu, comme l'issue l'exige : **precision 0,67, rappel
0,11**. Elle ne voit que 21 des issues de creation du pool ouvert, et elle
classe « consolidation » **13 issues dont la livraison est un carnet neuf**.
Elle est donc utilisee comme un SIGNAL, jamais comme le critere.

2. L'EPIC EST UN CONTENEUR : LA REGLE S'APPLIQUE AU SOUS-GRAIN
--------------------------------------------------------------
L'issue propose « un grain de creation (un EPIC hors `consolidation`, ou un
grain dont la livraison est un carnet neuf) ». La premiere moitie, lue
literalement, ecarte **30 EPICs qui ne creent rien** : le soutien des
sous-modules, les audits de series, la bibliographie, le slimming du
harnais, les tranches de tests .NET. Un EPIC est un CONTENEUR — la regle du
tapis dit « un EPIC en tete se sert par un sous-grain, jamais par un claim
de l'EPIC entier » — et le classement d'un conteneur n'est pas le classement
de son contenu.

La regle appliquee est donc la regle de l'issue portee au sous-grain
effectif :

  * un grain ordinaire est de creation si sa livraison est un carnet neuf ;
  * un EPIC est de creation si toutes ses filles ouvertes sont de creation
    (servir cet EPIC, c'est alors servir de la creation) ; s'il a une seule
    fille de reparation, il ne l'est jamais.

C'est la lecture qui passe le controle negatif de l'issue (« aucune issue
`consolidation` ni de correction n'est ecartee par le budget »).

LE BUDGET EST DERIVE, JAMAIS POSE
----------------------------------
Le budget se deduit de deux mesures, jamais d'une constante :

    part_creation = (grains de creation du pool ouvert) / (pool ouvert)
    budget        = round(part_creation x grains livres la semaine ecoulee)

C'est la lecture directe de « le rythme auquel les issues ouvertes le
proposent » : la part de creation que le pool propose, appliquee au nombre
de grains que la flotte a livres. Un plancher de 1 carnet subsiste : le
regime RALENTIT la creation, il ne l'ARRETE pas.

L'etat est lu depuis un fichier JSON (variable `COURSIA_CREATION_BUDGET_FILE`).
Un fichier absent, illisible ou perime ne fait ecarter PERSONNE : le regime
ne doit pas vider le tapis parce qu'un compteur n'a pas tourne.

LE VETO : UNE AUTRE PORTE, DEJA MANDATEE
---------------------------------------
Le regime du budget **ralentit** ; il n'a jamais arrete. Le mandat user du
30/10 est plus fort : « aucun nouveau carnet », maintenu tant que les
issues ouvertes sont au moins `EXPANSION_VETO_THRESHOLD` (400).

Les deux portes sont distinctes, et la mesure du 11/11 montre que seule la
seconde fait ce qu'on attend d'elle :

  * le **budget** separe le regime : il lit un etat que **aucune lane ne
    pose** (`COURSIA_CREATION_BUDGET_FILE` est absente), donc
    `load_state()` rend `None` et `over_budget()` rend « rien n'est ecarte » ;
    meme avec un etat pose, son plancher de 1 carnet laisse passer tout
    grain de creation ;
  * le **veto** est independant de l'etat : il lit le **compte d'issues
    ouvertes** — celui qui alimente deja `expansion_factor` dans le tapis —
    et ecarte tout grain de creation au-dela du seuil.

Le veto ne touche ni le budget, ni le cliquet anti-entropie, ni le veto de
reparation : un grain de REPARATION n'est jamais ecarte, quel que soit le
compte. Une grain de creation porte le marqueur `[EXEMPTION-FINITION]`
(mandat user du 06/11) reste servi.

LEVEE DU VETO (decision user du 12/11)
--------------------------------------
Le user a leve le veto le 12/11, avant que le compte ne repasse sous le
seuil : les fermetures en cours doivent l'y ramener, et un chantier de
parite qui ouvre des issues ne doit pas tenir la creation fermee a lui
seul. `VETO_ACTIF` vaut donc `False` : la porte ne s'active plus, mais son
mecanisme reste en place et teste, pour qu'un nouveau mandat le rearme en
une ligne. Le seuil garde son second role : c'est le pivot de
`expansion_factor` dans le tapis, qui PONDERE l'expansion au-dela de 400
issues ouvertes sans jamais la refuser (decision user du 12/10).

LA DECISION EST AILLEURS (#26364, tranche T7)
----------------------------------------------
La couche de DECISION pure du budget vit dans le module NEUF
`scripts/ci/creation_budget_decision.py` : classement de la livraison et
du grain, derivation du budget, depassement, relations parent -> filles,
noyau du veto. L'organe, lui, MESURE et AGIT : il lit le depot
(`git ls-tree`), le registre des renommages, l'instantane des
commentaires, l'etat du compteur et le registre anti-entropie, puis
compose la porte `creation_gate`. Les noms extraits restent re-exposes
ici : rien ne change pour les scripts qui importent `creation_budget`.
"""

from __future__ import annotations

import json
import os
import pathlib
import re
import subprocess
import sys
from collections.abc import Iterable, Sequence
from functools import lru_cache

# Registre des renommages, lecteur partage (#30717) : fichier gele +
# `docs/reference/rename-ledger.d/*.tsv`.
_NOTEBOOK_TOOLS_DIR = pathlib.Path(__file__).resolve().parents[1] / "notebook_tools"
if str(_NOTEBOOK_TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(_NOTEBOOK_TOOLS_DIR))
from nommage import rename_ledger_io  # noqa: E402

# #26364 (tranche T7) : la COUCHE DE DECISION sort dans
# `scripts/ci/creation_budget_decision.py`, un module NEUF et PUR :
# l'organe mesure (git, registre des renommages, instantane des
# commentaires, etat du compteur, registre anti-entropie), le module
# decide. Les noms extraits restent accessibles depuis l'organe : rien
# ne change pour les scripts qui l'importent (`creation_budget_counter.py`,
# `simulate_creation_budget.py`, `pick_idle_grain.py`, les tests unitaires
# du classement). La fleche est a sens unique : l'organe importe ce module,
# ce module n'importe jamais l'organe.
_ICI = pathlib.Path(__file__).resolve().parent
if str(_ICI) not in sys.path:
    sys.path.insert(0, str(_ICI))
import creation_budget_decision as decision  # noqa: E402
from creation_budget_decision import (  # noqa: E402
    DELIVERY_EXISTING,
    DELIVERY_NEW,
    DELIVERY_UNKNOWN,
    EXPANSION_VETO_THRESHOLD,
    VERDICT_CREATION,
    VERDICT_NEUTRAL,
    VERDICT_REPAIR,
    _PARENT_BODY_RE,
    _PARENT_TITLE_KIND_EPIC_RE,
    _PARENT_TITLE_KIND_RE,
    _PARENT_TITLE_RE,
    _RE_BRACKET_RANK,
    _RE_CARNET_KW,
    _RE_CREATE_INTENT,
    _RE_CREATE_PHRASE,
    _RE_IPYNB,
    _RE_LEAD_RANK,
    _RE_PREFIX_RANK,
    _RE_R_RANK,
    _RE_REPAIR,
    _RE_SERIE_RANK,
    _RE_UMBRELLA,
    _UNIT_GUARD,
    _exists_in_catalog,
    _norm,
    _renamed_targets,
    _series_candidates,
    _series_of,
    _tokens,
    absent_notebooks,
    build_children_index,
    children_of,
    classify_delivery,
    classify_grain,
    creation_proposals,
    derive_budget,
    has_consolidation_label,
    is_umbrella,
    labels_of,
    over_budget,
    parent_refs,
    rank_exists,
    series_and_rank,
)
# La variable d'environnement qui pointe l'etat du budget. Elle est
# VOLONTAIREMENT absente par defaut : sans elle, aucune lane n'ecarte rien.
ENV_STATE = "COURSIA_CREATION_BUDGET_FILE"

# La cause nommee que le tapis affiche quand un grain est ecarte. Le
# libelle est celui de l'issue (#23174), accent compris : une cause nommee
# doit se retrouver telle quelle dans les journaux de tirage.
CAUSE = "BUDGET CRÉATION"


# --- registre des renommages : le nom cite a peut-etre change -----------------

# Le registre est la SEULE source qui dit « ce nom n'existe plus, il s'appelle
# desormais comme cela ». Sans lui, un grain qui cite le nom d'un carnet
# renomme est pris pour une creation de carnet neuf : le carnet existe, mais
# sous un autre nom (#24887).
LEDGER_RELPATH = rename_ledger_io.FROZEN_RELPATH


@lru_cache(maxsize=8)
def _rename_ledger(root: str) -> tuple[tuple[str, str], ...]:
    """Les couples (ancien chemin, nouveau chemin) du registre de renommage.

    Le registre est un TSV `ancien / nouveau / date / lane`, porte par le
    fichier gele et le repertoire `rename-ledger.d/` (lecteur partage
    `scripts/notebook_tools/nommage/rename_ledger_io.py`, #30717). Un registre
    absent, illisible ou sans ligne exploitable donne une table VIDE : aucun
    renommage n'est alors resolu et le classement garde exactement le
    comportement d'avant. Aucune invention, aucune tolerance.
    """
    try:
        rows = rename_ledger_io.iter_rows(root)
        out: list[tuple[str, str]] = []
        for row in rows:
            if not row.ancien or not row.nouveau or row.ancien == row.nouveau:
                continue
            if not (row.ancien.endswith(".ipynb") and row.nouveau.endswith(".ipynb")):
                continue
            out.append((row.ancien, row.nouveau))
    except Exception:  # noqa: BLE001 - registre absent = aucune resolution
        return ()
    return tuple(out)


class NotebookCatalog:
    """L'etat du depot : les carnets connus, leurs noms et leurs series.

    Construit depuis `git ls-tree -r <ref> --name-only`. Une liste VIDE est
    un catalogue INCONNU : le classement rend alors `indetermine` partout et
    rien n'est ecarte (le regime ne doit pas vider le tapis parce qu'un `git`
    a echoue).
    """

    def __init__(self, ipynb_paths: Sequence[str], root: str | None = None):
        self.paths = list(ipynb_paths)
        # La racine du depot sert a lire le registre des renommages : sans
        # elle, un nom cite qui a change reste impossible a resoudre.
        self.root = root
        self.stems = {p.rsplit("/", 1)[-1][:-6] for p in self.paths if p.endswith(".ipynb")}
        self.norm_stems = {_norm(s): s for s in self.stems}
        self.series: dict[str, set[str]] = {}
        for p in self.paths:
            if not p.endswith(".ipynb"):
                continue
            for d in p.split("/")[:-1]:
                self.series.setdefault(_norm(d), set()).add(d)

    @property
    def ledger(self) -> tuple[tuple[str, str], ...]:
        """La table des renommages de ce depot, lue par le registre gele.

        La LECTURE reste ici, dans l'organe : le module de decision ne lit
        jamais un fichier. Elle passe par `_rename_ledger` (lecteur partage
        #30717, mis en cache), resolu au moment de l'appel pour qu'un test
        puisse le remplacer. Sans racine, la table est vide : aucune
        resolution inventee.
        """
        root = self.root
        if not root:
            return ()
        return _rename_ledger(str(root))

    @property
    def known(self) -> bool:
        return bool(self.paths)

    @classmethod
    def from_repo(cls, repo_root: str | pathlib.Path | None = None,
                  ref: str = "origin/main") -> NotebookCatalog:
        root = pathlib.Path(repo_root) if repo_root else pathlib.Path.cwd()
        try:
            out = subprocess.run(
                ["git", "-C", str(root), "-c", "core.quotePath=false", "ls-tree", "-r", ref, "--name-only"],
                capture_output=True, text=True, check=True, timeout=60,
                encoding="utf-8",
            ).stdout
        except Exception:  # noqa: BLE001 - un git muet = catalogue inconnu
            return cls([])
        return cls([p for p in out.splitlines() if p.endswith(".ipynb")],
                   root=str(root))


# --- le budget, derive -------------------------------------------------------

# --- l'etat du compteur ------------------------------------------------------

def state_path() -> pathlib.Path | None:
    """Le fichier d'etat, ou None si la variable n'est pas posee.

    Elle n'est PAS posee par defaut : sans elle, aucune lane n'ecarte rien.
    """
    raw = os.environ.get(ENV_STATE, "").strip()
    return pathlib.Path(raw) if raw else None


def load_state(path: pathlib.Path | None = None) -> dict | None:
    """L'etat du budget, ou None s'il est absent/illisible (fail-OPEN)."""
    p = pathlib.Path(path) if path else state_path()
    if p is None:
        return None
    try:
        data = json.loads(p.read_text(encoding="utf-8"))
    except Exception:  # noqa: BLE001 - un etat illisible n'ecarte personne
        return None
    return data if isinstance(data, dict) else None


# --- le veto de creation (mandat user du 30/10) -----------------------------

# Le seuil du veto. Il DOIT rester aligne sur la constante du tapis
# (`scripts/pick_idle_grain.py::EXPANSION_VETO_THRESHOLD`) : le tapis
# annonce ce seuil dans ses journaux, et la porte en appliquerait un
# autre si les deux divergeaient. Le test
# `scripts/tests/test_creation_budget_veto.py` verifie l'alignement.
# La valeur vit dans le module de decision (`creation_budget_decision`) et
# l'organe la re-exporte : une seule source, pas de copie a deriver.

# Le veto est-il arme ? Leve par le user le 12/11 (cf la docstring du
# module, « LEVEE DU VETO ») : la porte ne s'active plus. Le rearmer est un
# geste de mandat user, pas de lane -- remettre `True` ici, dans une PR qui
# cite le mandat.
VETO_ACTIF = False

# La cause nommee du veto : elle doit se retrouver telle quelle dans les
# journaux de tirage et dans la sortie JSON.
CAUSE_VETO = "VETO CREATION"

# Le marqueur d'exemption de finition (mandat user du 06/11) : un grain
# que le coordinateur a explicitement autorise a finir reste servi.
MARQUEUR_EXEMPTION = "[EXEMPTION-FINITION]"

# L'auteur qui ACCORDE l'exemption. Le marqueur est un jeton de
# coordination : il est pose par le coordinateur, pas par la lane qui
# voudrait se servir d'un grain de creation.
AUTEUR_EXEMPTION = "myia-ai-01"

# Le depot dont l'instantane local de commentaires est lu.
REPO = "jsboige/CoursIA"


def veto_creation(open_count: int) -> bool:
    """Le veto de creation est-il actif ?

    Le mandat user du 30/10 : « aucun nouveau carnet », maintenu tant que
    les issues ouvertes sont au moins `EXPANSION_VETO_THRESHOLD`. Ce mode
    est **independant de l'etat du budget** : le compteur peut ne pas
    avoir tourne, le veto s'applique quand meme — c'est le point mesure
    le 11/11 (l'etat n'est pose par aucune lane, `load_state()` rendait
    `None`, et le budget valait `max(1, ...)`, ce qui ralentit sans
    jamais arreter).

    Leve le 12/11 (`VETO_ACTIF = False`) : rend `False` quel que soit le
    compte tant que le veto n'est pas rearme.

    L'ARMEMENT (`VETO_ACTIF`) et le seuil restent dans l'organe : c'est ici
    que le mandat user et le test d'armement les ecrivent. Le noyau
    decisionnel est `creation_budget_decision.veto_creation`, qui recoit
    l'armement en parametre et n'a aucun etat propre.
    """
    return decision.veto_creation(open_count, VETO_ACTIF,
                                  EXPANSION_VETO_THRESHOLD)


def _commentaires_locaux() -> dict:
    """Les commentaires de l'instantane LOCAL, charges UNE fois.

    Aucun appel reseau : l'instantane est un fichier local pose par le
    tapis. Une absence de l'instantane (module introuvable, fichier
    illisible) rend une table VIDE — l'exemption ne peut alors pas etre
    prouvee, ce qui laisse le veto s'appliquer (fail-CLOSED sur le veto,
    fail-open sur le budget : les deux polarites ne se confondent pas).
    """
    try:
        from coordination import gh_snapshot
    except Exception:  # noqa: BLE001 - module absent = aucune exemption lue
        return {}
    try:
        snapshot = gh_snapshot.load_snapshot(REPO)
    except Exception:  # noqa: BLE001 - instantane illisible = aucune exemption
        return {}
    comments = snapshot.get("comments")
    return comments if isinstance(comments, dict) else {}


def exemption_finition(it: dict,
                       commentaires: dict | None = None) -> bool:
    """Le grain porte-t-il l'exemption de finition ?

    UN SEUL canal vaut preuve : un **commentaire** signe `myia-ai-01`.

    Le corps de l'issue n'en est pas un. Un corps s'ecrit sous le login
    partage `jsboige` : n'importe quelle lane peut y poser le marqueur,
    et une exemption accordee par une lane s'ecarterait du veto que le
    mandat user du 30/10 pose -- une porte d'interdiction qu'on laisse
    decoffrer par la meme main qu'elle arrete. Le canal des commentaires
    est le seul ou le coordinateur signe (action `myia-ai-01` du 11/11 :
    « seul le canal des commentaires `myia-ai-01` prouve qui accorde
    l'exemption »).

    Le corps reste lu, mais pour DIAGNOSTIQUER : un corps qui porte le
    marqueur sans commentaire signe produit une cause qui le dit, au
    lieu d'ecarter silencieusement le grain.
    """
    number = it.get("number")
    if number is None:
        return False
    table = commentaires if commentaires is not None else _commentaires_locaux()
    entry = table.get(str(number))
    if not isinstance(entry, list):
        return False
    for c in entry:
        if not isinstance(c, dict):
            continue
        if MARQUEUR_EXEMPTION not in str(c.get("body") or ""):
            continue
        login = ((c.get("author") or {}).get("login") or "")
        if login == AUTEUR_EXEMPTION:
            return True
    return False


# --- la porte du tapis --------------------------------------------------------

def creation_gate(pool: Sequence[dict],
                  catalog: NotebookCatalog | None = None,
                  state: dict | None = None,
                  open_count: int | None = None) -> dict[int, str]:
    """Les grains de creation a ecarter, avec la cause nommee.

    Rend `{numero: cause}` — vide quand rien n'est ecarte. La porte est
    **fail-OPEN** sur ses trois entrees :

      * pas d'etat (le compteur n'a pas tourne) -> rien n'est ecarte ;
      * etat mal forme -> rien n'est ecarte ;
      * catalogue du depot inconnu -> rien n'est ecarte (un `git` muet ne
        doit pas vider le tapis).

    Et elle ne s'active QUE sur un depassement de budget mesure : le regime
    ralentit la creation, il ne l'arrete pas.

    Le **VETO** (mandat user du 30/10) est la seule exception : il est
    independant de l'etat du budget, et il ecarte tout grain de creation
    tant que les issues ouvertes sont au moins
    `EXPANSION_VETO_THRESHOLD`. Il ne touche ni le budget, ni le cliquet
    anti-entropie : les trois causes restent distinctes.
    """
    cat = catalog if catalog is not None else NotebookCatalog.from_repo()
    if not cat.known:
        return {}
    index = build_children_index(pool)
    out: dict[int, str] = {}

    # Le VETO : prioritaire, parce qu'il est le mandat user et non une
    # mesure de regime. Le compte est celui que l'appelant passe : le
    # compte REEL des issues ouvertes, mesure hors du tapis (la taille du
    # pool est une vue, et un veto compare a une vue se leve trop tot --
    # action `myia-ai-01` du 11/11). A defaut de mesure, l'appelant
    # repasse la taille du pool : la porte reste fail-OPEN.
    n_ouvertes = len(pool) if open_count is None else open_count
    if veto_creation(n_ouvertes):
        commentaires = _commentaires_locaux()
        for it in pool:
            verdict, proof = classify_grain(it, cat, pool, index)
            if verdict != VERDICT_CREATION:
                continue
            if exemption_finition(it, commentaires):
                continue
            # Un corps qui porte le marqueur SANS commentaire signe ne
            # vaut pas exemption : la cause le dit, plutot que d'ecarter
            # le grain en silence (un lane verrait un refus sans motif).
            note = ""
            if MARQUEUR_EXEMPTION in str(it.get("body") or ""):
                note = (" (le corps porte [EXEMPTION-FINITION], mais seul un "
                        "commentaire signe myia-ai-01 vaut exemption)")
            out[it["number"]] = (
                f"{CAUSE_VETO} : {n_ouvertes} issues ouvertes >= "
                f"{EXPANSION_VETO_THRESHOLD} (veto user du 30/10) -- "
                f"servir un grain de reparation ou de consolidation. "
                f"Motif : {proof}{note}")

    # Le BUDGET : la porte principale, activee par un depassement mesure.
    st = state if state is not None else load_state()
    trop, why = over_budget(st)
    if trop:
        for it in pool:
            if it["number"] in out:
                continue
            verdict, proof = classify_grain(it, cat, pool, index)
            if verdict != VERDICT_CREATION:
                continue
            out[it["number"]] = (
                f"{CAUSE} : {why} -- la creation est ralentie, pas arretee ; "
                f"servir un grain de reparation ou un grain de consolidation. "
                f"Motif : {proof}")

    # Le CLIQUET (#23175) : quand le registre anti-entropie ne peut pas
    # prouver que le chantier de padding progresse, un carnet neuf au nom
    # NON CONFORME est retenu — meme si le budget n'est pas depasse. C'est
    # le lien que l'issue #23174 nomme : « le budget de #23174 lit le
    # verdict RECULE de l'entree "padding et nommage" » — et, depuis le
    # rebasage du 2026-10-30, aussi les verdicts non comparables
    # (`INSTRUMENT ILLEGIBLE`), qui ne prouvent rien non plus.
    if cliquet_actif():
        for it in pool:
            if it["number"] in out:
                continue
            verdict, proof = classify_grain(it, cat, pool, index)
            if verdict != VERDICT_CREATION:
                continue
            non_conforme, motif = nom_non_conforme(it, cat)
            if non_conforme:
                out[it["number"]] = (
                    f"{CAUSE_NOM} : le chantier de padding ne progresse "
                    f"pas de facon etablie (registre anti-entropie) -- un "
                    f"carnet neuf au nom non conforme aggraverait le "
                    f"chantier. Motif : {motif}")
    return out


# --- le cliquet anti-entropie (#23175) ---------------------------------------

# L'etat des verdicts du registre anti-entropie. Il est ecrit par
# `scripts/coordination/anti_entropy_register.py`.
ENV_ANTI_ENTROPY = "COURSIA_ANTI_ENTROPY_FILE"

# L'entree du registre qui parle de padding et de nommage.
CLE_PADDING = "padding-nommage"

# La cause nommee du cliquet.
CAUSE_NOM = "NOM NON CONFORME"


def _chemin_anti_entropie() -> pathlib.Path | None:
    raw = os.environ.get(ENV_ANTI_ENTROPY, "").strip()
    if raw:
        return pathlib.Path(raw)
    base = os.environ.get("LOCALAPPDATA") or str(pathlib.Path.home())
    return pathlib.Path(base) / "CoursIA" / "anti_entropy_register.json"


def cliquet_actif(chemin: str | None = None) -> bool:
    """Le chantier de padding progresse-t-il ?

    Le cliquet retient un carnet neuf au nom non conforme **tant qu'on ne
    peut pas prouver que le chantier progresse** :

      * `RECULE` — le chantier recule : on retient ;
      * `STAGNE` — le chantier n'a pas bouge : le progres n'est pas prouve,
        donc on retient ;
      * `INSTRUMENT ILLEGIBLE` — la mesure n'est **pas comparable** (l'instrument
        a change, ou il est muet) : on ne peut rien prouver, donc on retient ;
      * une **comparaison suspendue** (fenetre de rebasage : la reference
        n'est pas une publication de sept jours) : le verdict porte sur un
        intervalle plus court, donc il ne prouve rien — on retient.

    C'est un garde fail-CLOSED sur la *comparabilite* de la mesure : avant
    le rebasage du 2026-10-30, l'entree « padding et nommage » comparait la
    valeur du jour (44, nouvel instrument) a une reference produite par
    l'ancien instrument (776) et affichait un `AVANCE` fabrique -- le cliquet
    s'ouvrait a contresens sur une base qui ne mesurait rien. Le verdict
    `INSTRUMENT ILLEGIBLE` existe deja dans l'organe ; il n'etait produit
    que par un echec de lecture.

    L'absence d'etat reste fail-OPEN : un etat absent, illisible, ou qui ne
    parle pas de padding, ne retient **rien** — l'absence de mesure n'est
    pas une sanction, et le registre n'a encore rien publie.
    """
    p = pathlib.Path(chemin) if chemin else _chemin_anti_entropie()
    if p is None:
        return False
    try:
        data = json.loads(p.read_text(encoding="utf-8"))
    except Exception:  # noqa: BLE001 - etat illisible = pas de cliquet
        return False
    if not isinstance(data, dict):
        return False
    entrees = data.get("entrees")
    if not isinstance(entrees, dict):
        return False
    entree = entrees.get(CLE_PADDING)
    if not isinstance(entree, dict):
        return False
    # La fenetre de comparaison est lue AVANT le verdict : une comparaison
    # SUSPENDUE (fenetre de rebasage : la reference n'est pas une
    # publication de sept jours) ne prouve aucun progres, quel que soit
    # le verdict affiche. Le fail-CLOSED doit etre VISIBLE -- un lecteur
    # qui ne voit que le verdict lit « STAGNE » comme « le chantier n'a
    # pas bouge depuis sept jours », et « aucune retention » comme « le
    # chantier s'est ameneliore ».
    if entree.get("comparaison_suspendue"):
        return True
    verdict = str(entree.get("verdict") or "").upper()
    # Seul un verdict etabli qui PROUVE le progres libere. Tout le reste
    # retient :
    #
    #   * `RECULE` — le chantier recule ;
    #   * `STAGNE` — le chantier n'a pas bouge : rien n'est prouve, donc
    #     rien n'est libere (c'est le meme principe que pour une mesure
    #     non comparable) ;
    #   * `INSTRUMENT ILLEGIBLE` — la mesure n'est pas comparable ;
    #   * `PREMIERE MESURE`, verdict inconnu — rien a dire.
    #
    # On ne presume jamais le progres : le cliquet retient par defaut et
    # ne s'ouvre que sur une preuve.
    return verdict != "AVANCE"


# T3-d (#26104) : le module vit desormais dans `scripts/ci/`, mais ses
# organes de famille restent dans `scripts/notebook_tools` -- un cran
# au-dessus. La resolution se prend depuis la racine `scripts/`, jamais
# depuis le dossier du module : resoudre `sibling / "notebook_tools"`
# depuis `scripts/ci/` ne trouverait aucun organe, et le cliquet de noms
# retiendrait alors moins que sur `main` (mesure : 6 tests rouges).
_SCRIPTS_DIR = pathlib.Path(__file__).resolve().parent.parent


def _organe_noms():
    """L'organe d'inventaire des noms, ou None s'il est absent."""
    try:
        dossier = _SCRIPTS_DIR / "notebook_tools"
        if str(dossier) not in sys.path:
            sys.path.insert(0, str(dossier))
        import inventory_notebook_names as inv
    except Exception:  # noqa: BLE001 - organe absent = pas de classification
        return None
    return inv


def _organe_renommage():
    """L'organe de renommage canonique, ou None s'il est absent."""
    try:
        dossier = _SCRIPTS_DIR / "notebook_tools"
        if str(dossier) not in sys.path:
            sys.path.insert(0, str(dossier))
        import rename_notebooks as rn
    except Exception:  # noqa: BLE001 - organe absent = pas de renommage
        return None
    return rn


def classer_nom(chemin: str) -> str:
    """La classification du nom d'un carnet, par l'organe canonique.

    L'organe est `scripts/notebook_tools/inventory_notebook_names.py` : on
    l'appelle, on ne reimplement pas ses regles (organ-first). Si l'import
    echoue, on ne classe rien — le cliquet ne retient alors personne.

    Le noyau est passe a `None` : un carnet qui n'existe pas encore n'a pas
    de noyau lisible. Cela ne fausse que les jugements qui en dependent, et
    le cliquet n'actionne QUE la classe `rename_proposed` (un defaut de
    zero-pad, independant du noyau) — voir `nom_non_conforme`.
    """
    inv = _organe_noms()
    if inv is None:
        return ""
    try:
        stem = re.sub(r"\.ipynb$", "", chemin, flags=re.IGNORECASE)
        basename = chemin.rsplit("/", 1)[-1]
        return inv._classify(chemin, stem, inv.index_key(basename), None,
                             inv._suffix(stem), inv._index_zero_padded(basename))
    except Exception:  # noqa: BLE001 - classification impossible = pas de verdict
        return ""


def defaut_zero_pad(chemin: str) -> str:
    """Le nom porte-t-il un rang qui n'est PAS zero-pad ?

    **Une seule des deux moities du defaut de padding.** Les deux
   organes canoniques le voient chacun sur une forme de nom differente,
    et cette fonction ne couvre que la seconde :

      * l'organe d'inventaire (`inventory_notebook_names`) voit le rang
        d'un nom a index EN TETE (`1_OpenAI_Intro`) et le rend
        `rename_proposed` ;
      * l'organe de renommage (`rename_notebooks`) voit le rang d'un nom
        a PREFIXE DE SERIE (`ML-7-Recommendation`) et le rendrait
        `ML-07-Recommendation`.

    Mesure du 2026-10-28 : 708 des 813 `ambigu` de l'inventaire sont des
    noms a prefixe de serie — son `INDEX_RE` ne lit qu'un index en tete.
    L'inventaire les appelle donc `ambigu`, ce qui est un **verdict
    d'INCERTITUDE**, pas un defaut : les retenir tous reviendrait a
    bloquer 6 des 11 creations reelles du pool (#23142, #23140, #22810,
    #21881, #21752) pour des noms parfaitement conformes.

    On compare donc le rang du nom au rang que le renommage canonique
    produirait : s'ils different, le nom sera renumerote — c'est le
    chantier de padding qui grossit. Le calcul passe par
    `canonical_target` de l'organe, on ne reimplement pas sa grammaire.
    """
    rn = _organe_renommage()
    if rn is None:
        return ""
    try:
        basename = chemin.rsplit("/", 1)[-1]
        stem = re.sub(r"\.ipynb$", "", basename, flags=re.IGNORECASE)
        m = rn.STEM_RE.match(stem)
        if not m:
            # Hors grammaire de serie (index en tete, separateur `_`) :
            # ce n'est PAS le chantier du padding, c'est celui du prefixe.
            return ""
        rang = m.group("num")
        # Le noyau est inconnu (fichier a creer) : il ne change que la
        # queue du nom, jamais le rang. On compare donc les RANGS.
        cible = rn.canonical_target(basename, "python")
        m2 = rn.STEM_RE.match(re.sub(r"\.ipynb$", "", cible, flags=re.IGNORECASE))
        if not m2:
            return ""
        rang_cible = m2.group("num")
        if rang_cible and rang_cible != rang:
            return (f"le rang {rang} n'est pas zero-pad : le renommage "
                    f"canonique le donnerait {rang_cible} (convention `0N`)")
    except Exception:  # noqa: BLE001 - mesure impossible = pas de verdict
        return ""
    return ""


def nom_non_conforme(item: dict, catalog: NotebookCatalog) -> tuple[bool, str]:
    """Le carnet que ce grain creerait porterait-il un nom non conforme ?

    Une seule source : **le nom du fichier que l'issue nomme**. Un issue
    qui ne nomme pas son fichier ne permet aucun jugement de nom — et le
    cliquet ne retient que ce qu'il sait.

    Deux organes canoniques, chacun sur sa forme de nom :

      * `inventory_notebook_names` rend `rename_proposed` quand le rang
        d'un nom a index EN TETE n'est pas zero-pad (`1_OpenAI_Intro`) ;
      * `rename_notebooks` renumerote le rang d'un nom a PREFIXE DE SERIE
        (`ML-7-Recommendation` -> `ML-07-Recommendation`).

    Les deux sont lus, jamais reimplementes (organ-first).

    **Ce qui n'est PAS un defaut** : la classe `ambigu` de l'inventaire.
    Mesure du 2026-10-28 sur le pool reel : 708 des 813 `ambigu` sont des
    noms a prefixe de serie (`Complexity-02b-...`), que l'inventaire ne
    sait pas lire — son `INDEX_RE` ne voit qu'un index en tete. Les
    retenir reviendrait a ecarter 6 des 11 creations reelles du pool
    (#23142, #23140, #22810, #21881, #21752) alors que leurs noms sont
    conformes : c'est un verdict d'INCERTITUDE, pas un defaut. Le cliquet
    n'actionne que les DEUX defauts de zero-pad, mesures par l'organe.
    """
    title = item.get("title") or ""
    body = item.get("body") or ""
    cites = absent_notebooks(title + "\n" + body, catalog)
    if not cites:
        return False, ""
    chemin = cites[0]

    # 1. L'inventaire : zero-pad d'un index en tete.
    classe = classer_nom(chemin)
    if classe == "rename_proposed":
        return True, (f"le carnet `{chemin}` a un rang non zero-pad "
                      f"(l'inventaire le classe {classe})")

    # 2. Le renommage : zero-pad d'un rang a prefixe de serie.
    motif = defaut_zero_pad(chemin)
    if motif:
        return True, f"le carnet `{chemin}` : {motif}"

    return False, ""
