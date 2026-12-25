#!/usr/bin/env python3
"""La couche de DECISION du budget de creation de carnets (#26364, tranche T7).

Le regime est decrit en tete de `scripts/ci/creation_budget.py` (l'organe) :
le depot est l'oracle, l'EPIC est un conteneur, le budget est derive, le veto
de reparation l'emporte. Ce module-ci porte la DECISION ; l'organe porte la
MESURE et les effets.

Ce que ce module decide
-----------------------
* la LIVRAISON d'un grain (`classify_delivery`, `absent_notebooks`,
  `series_and_rank`, `rank_exists`, `_renamed_targets`,
  `_exists_in_catalog`) ;
* le GRAIN de creation (`classify_grain`, `creation_proposals`,
  `labels_of`, `is_umbrella`, `has_consolidation_label`) ;
* la DERIVE du budget (`derive_budget`) et le depassement (`over_budget`) ;
* le VETO de creation (`veto_creation`) — son noyau decisionnel ;
* les RELATIONS parent -> filles (`parent_refs`, `children_of`,
  `build_children_index`).

Ce qui reste dans l'organe
--------------------------
Les effets et les lectures : `git ls-tree` (`NotebookCatalog.from_repo`),
la lecture du registre des renommages (`_rename_ledger`, lecteur partage
#30717), la lecture de l'instantane des commentaires
(`_commentaires_locaux`), la lecture de l'etat du budget et du registre
anti-entropie, l'exemption de finition, le classement des noms et la porte
`creation_gate` qui compose le tout.

Le registre des renommages : `absent_notebooks` RECOIT la table des
renommages en parametre — son noyau est ici, pur. La lecture du TSV reste
dans l'organe : `NotebookCatalog.ledger` la porte, et le module lit cet
attribut du catalogue quand la table ne lui est pas passee. Un catalogue
sans table se comporte comme un registre absent : aucune resolution inventee.

Le veto : `veto_creation` recoit l'armement en parametre. `VETO_ACTIF`
reste dans l'organe, ou le mandat user et le test d'armement l'ecrivent ;
l'organe le lit et le passe au noyau, qui n'a aucune etat propre.

Un organe propose, il ne fait pas autorite : ce module n'ecrit AUCUN fichier,
ne lit AUCUN fichier, ne parle a AUCUN reseau, ne lit AUCUNE horloge, ne
journalise rien, n'imprime rien et ne rend aucun code de sortie. La fleche
est a sens unique : l'organe importe ce module, ce module n'importe jamais
l'organe.
"""

from __future__ import annotations

import re
from collections.abc import Iterable, Sequence
from typing import Protocol

VERDICT_CREATION = "creation"
VERDICT_REPAIR = "repair"
VERDICT_NEUTRAL = "neutre"

DELIVERY_NEW = "carnet_neuf"
DELIVERY_EXISTING = "carnet_existant"
DELIVERY_UNKNOWN = "indetermine"

# Le seuil du veto. Il DOIT rester aligne sur la constante du tapis
# (`scripts/pick_idle_grain.py::EXPANSION_VETO_THRESHOLD`) : le tapis
# annonce ce seuil dans ses journaux, et la porte en appliquerait un autre si
# les deux divergeaient. Le test `scripts/tests/test_creation_budget_veto.py`
# verifie l'alignement.
EXPANSION_VETO_THRESHOLD = 400


class Catalogue(Protocol):
    """Ce que la decision attend du catalogue du depot, fourni par l'organe.

    `ledger` n'est pas exige par ce protocole : la table de renommages est
    lue par `getattr(catalog, "ledger", ())` quand elle n'est pas passee en
    parametre, et un catalogue sans elle vaut registre absent.
    """

    paths: Sequence[str]
    norm_stems: dict[str, str]
    series: dict[str, set[str]]
    root: str | None
    known: bool


# --- livraison : le depot contre l'issue -------------------------------------

# Un rang de carnet : deux chiffres (+ lettre eventuelle). Le deuxieme chiffre
# est exige parce que « Tweety 1.28 » (une version) ne doit pas etre lu
# comme le rang 1 d'une serie.
#
# La garde d'UNITE empeche une QUANTITE en prose d'etre lue comme un rang :
# mesure du 2026-10-28, #21871 « ... le PDF a ete archive 11 jours apres la
# PR » resolvait la serie « archive » et le rang « 11 » — un grain d'AUDIT
# sur un carnet existant, entendu comme une creation.
_UNIT_GUARD = r"(?!\s*(?:jours?|mois|ans?|semaines?|heures?|minutes?|fois|pour\s*cent)\b)"

_RE_CARNET_KW = re.compile(
    r"\b(?:carnet|notebook|palier|slot)\s*[:\-–]?\s*(\d{2}[a-z]?)" + _UNIT_GUARD,
    re.IGNORECASE)
_RE_SERIE_RANK = re.compile(
    r"\b([A-Za-z][A-Za-z0-9]{1,})[- ]+(\d{2}[a-z]?)" + _UNIT_GUARD)
_RE_BRACKET_RANK = re.compile(r"\]\s*(\d{2}[a-z]?)" + _UNIT_GUARD + r"\s*[—–-]")
_RE_PREFIX_RANK = re.compile(r"([A-Za-z][A-Za-z0-9]{1,})-(\d{2}[a-z]?)" + _UNIT_GUARD)
_RE_R_RANK = re.compile(r"\b([A-Za-z][A-Za-z0-9]{1,})\s+R-(\d{2})\b")
_RE_LEAD_RANK = re.compile(
    r"^\s*([A-Za-z][A-Za-z0-9]{1,})-(\d{2}[a-z]?)" + _UNIT_GUARD)

_RE_IPYNB = re.compile(r"[A-Za-z0-9_][A-Za-z0-9_./\- ]*?\.ipynb")

_RE_CREATE_PHRASE = re.compile(
    r"(premier\s+(?:num[eé]ro|trou|slot)\s+libre"
    r"|num[eé]ro\s+libre\s+suivant"
    r"|prochain\s+num[eé]ro\s+libre"
    r"|nouveau\s+carnet|nouvelle\s+carnet"
    r"|carnet\s+neuf|carnets\s+neufs"
    r"|cr[eé]er\s+(?:un|le|ce)\s+carnet"
    r"|aucun\s+carnet\s+\d"
    r"|slot\s*:"
    r"|nouvelle\s+distillation)",
    re.IGNORECASE,
)

_RE_CREATE_INTENT = re.compile(
    r"(nouveau|nouvelle|cr[ée]er|ajouter|add\b|distill\w*|x[ée]cuter|"
    r"construire|r[ée]diger|carnet\s+\d|notebook\s+\d|palier\s+\d)",
    re.IGNORECASE,
)

# VETO : un mot de reparation dans le titre. La liste est courte et
# explicite : elargir le filet sur-accuse (cf #14682 — un detecteur qui
# sur-accuse d'un facteur 5 est un detecteur qu'on contourne).
_RE_REPAIR = re.compile(
    r"(fix\b|corrig|r[ée]par|audit|hermes|consolidat|d[ée]plac|renum|renumérot|"
    r"num[eé]rotation|align|prose|accent|typo|bibliograph|doc\b|docs\b|lecture|"
    r"nettoy|supprim|d[ée]dup|verif|recheck|re[- ]?exec|densit|reachability|"
    r"seed\b|tranche\s+\d|suivi\s+#|r[ée]align|chronologie|collision)",
    re.IGNORECASE,
)

_RE_UMBRELLA = re.compile(r"^\s*\[?\s*EPIC\b", re.IGNORECASE)


def _norm(text: str) -> str:
    return re.sub(r"[^a-z0-9]", "", (text or "").lower())


def _tokens(text: str) -> list[str]:
    return re.findall(r"[A-Za-z][A-Za-z0-9]{1,}", text or "")


# --- registre des renommages : le nom cite a peut-etre change -----------------

# Le registre est la SEULE source qui dit « ce nom n'existe plus, il s'appelle
# desormais comme cela ». Sans lui, un grain qui cite le nom d'un carnet
# renomme est pris pour une creation de carnet neuf : le carnet existe, mais
# sous un autre nom (#24887).


def _renamed_targets(path: str, ledger: Sequence[tuple[str, str]]) -> list[str]:
    """Les noms que le registre donne pour un nom cite.

    Deux formes de correspondance : le chemin exact (le grain cite le chemin
    complet) et le nom de fichier seul (le grain cite `ML-7-...` sans son
    dossier, ou avec un dossier different).
    """
    stem = ""
    if path.endswith(".ipynb"):
        stem = _norm(path.rsplit("/", 1)[-1][:-6])
    out: list[str] = []
    for old, new in ledger:
        if old == path:
            out.append(new)
            continue
        if not stem:
            continue
        old_stem = old.rsplit("/", 1)[-1][:-6]
        if _norm(old_stem) == stem:
            out.append(new)
    return out


def _exists_in_catalog(path: str, catalog: Catalogue) -> bool:
    """Le nom designe-t-il un carnet du depot ?

    Meme correspondance approximative qu'avant (`-Python`, `-en`,
    `-CSharp`...), pour qu'un renommage ne soit pas traite differently d'un
    nom que le depot porte deja.
    """
    if path in catalog.paths:
        return True
    key = _norm(path.rsplit("/", 1)[-1][:-6])
    if not key:
        return False
    if key in catalog.norm_stems:
        return True
    return any(key in ns or ns in key for ns in catalog.norm_stems)


def _table_renommages(catalog: Catalogue,
                      ledger: Sequence[tuple[str, str]] | None) -> tuple[tuple[str, str], ...]:
    """La table de renommages a appliquer : celle REÇUE, ou celle du catalogue.

    La lecture du registre est un effet : elle reste dans l'organe, qui en
    garnit le catalogue (`NotebookCatalog.ledger`). Un catalogue sans table
    vaut registre absent.
    """
    if ledger is not None:
        return tuple(ledger)
    return tuple(getattr(catalog, "ledger", ()) or ())


def _renamed_exists(path: str, catalog: Catalogue,
                    ledger: Sequence[tuple[str, str]]) -> bool:
    """Le nom cite est-il celui d'un carnet renomme qui existe encore ?

    On suit la chaine des renommages (un carnet peut avoir ete renomme
    plusieurs fois) et on s'arrete des qu'un des noms intermediaires est
    present dans le depot. Le verdict est binaire : soit le nom se resout
    vers un carnet present, soit rien n'est tranche et le classement
    d'« absent » reste applicable.
    """
    if not ledger:
        return False
    frontier = [path]
    visited: set[str] = set()
    for _ in range(5):  # chaine bornee : au-dela, c'est un cycle, pas un nom
        nxt: list[str] = []
        for cur in frontier:
            if cur in visited:
                continue
            visited.add(cur)
            nxt.extend(_renamed_targets(cur, ledger))
        if not nxt:
            return False
        for cand in nxt:
            if _exists_in_catalog(cand, catalog):
                return True
        frontier = nxt
    return False


def _series_of(catalog: Catalogue, tokens: Iterable[str]) -> str | None:
    for token in tokens:
        if _norm(token) in catalog.series:
            return token
    return None


def _series_candidates(prefix: str) -> list[str]:
    """Les noms de serie qu'un prefixe de titre peut designer.

    « Serre 100 » designe le dossier `Serre100`, « Z3 Linq2Z3 » le dossier
    `Z3-Linq2Z3` : la ponctuation du depot n'est pas celle du titre. On
    essaie donc le mot isole, les paires de mots voisins, et le prefixe
    entier normalise.
    """
    tokens = _tokens(prefix)
    out: list[str] = list(tokens)
    out.extend(tokens[i] + tokens[i + 1] for i in range(len(tokens) - 1))
    out.append(prefix)
    return out


def series_and_rank(title: str, catalog: Catalogue) -> tuple[str | None, str | None]:
    """La serie et le rang que le titre nomme, s'il en nomme un."""
    text = title or ""
    m = _RE_CARNET_KW.search(text)
    if m:
        rank = m.group(1)
        before = text[: m.start()]
        serie = _series_of(catalog, reversed(_series_candidates(before)))
        if serie is None:
            serie = _series_of(catalog, _series_candidates(text))
        return serie, rank
    for rx in (_RE_R_RANK, _RE_PREFIX_RANK, _RE_SERIE_RANK, _RE_LEAD_RANK):
        m = rx.search(text)
        if m:
            return _series_of(catalog, [m.group(1)]) or m.group(1), m.group(2)
    m = _RE_BRACKET_RANK.search(text)
    if m:
        return _series_of(catalog, _tokens(text)), m.group(1)
    return None, None


def rank_exists(catalog: Catalogue, serie: str | None, rank: str) -> bool | None:
    """Le depot porte-t-il deja un carnet de ce rang dans cette serie ?

    Le rang est lu sur le NOM du fichier (`07-...`, `Search-07-...`,
    `GameTheory-11c-...`) et la serie sur le CHEMIN (le dossier de la
    serie, a n'importe quel niveau). `None` = serie inconnue du depot : on
    ne peut rien dire.
    """
    if not serie:
        return None
    key = _norm(serie)
    if key not in catalog.series:
        return None
    for path in catalog.paths:
        parts = path.split("/")
        dirs = {_norm(d) for d in parts[:-1]}
        if key not in dirs:
            continue
        stem = parts[-1][:-6]
        m = re.match(r"^(?:([A-Za-z0-9]+)-)?(\d{2}[a-z]?)([-_.].*)?$", stem)
        if not m or m.group(2) != rank:
            continue
        prefix = m.group(1)
        if prefix and _norm(prefix) != key and not _norm(prefix).endswith(key):
            continue
        return True
    return False


def absent_notebooks(text: str, catalog: Catalogue,
                     ledger: Sequence[tuple[str, str]] | None = None) -> list[str]:
    """Les `.ipynb` cites par le texte dont le nom ne correspond a aucun
    carnet du depot : l'issue en cree un.

    La correspondance est **approximative** (`-Python`, `-en`, `-CSharp`...) :
    c'est ce qui empeche un audit de citer `Serre100/08-serre-dans-mathlib
    .ipynb` alors que le depot porte `SERRE-08-serre-dans-mathlib-Lean.ipynb` de
    compter pour une creation.

    Un nom cite peut aussi avoir ete **renomme** : le registre des
    renommages est alors consulte, et le carnet est reconnu comme existant
    sous son nouveau nom (#24887). Un registre absent ne change rien.

    La table des renommages est REÇUE en parametre (`ledger`) : la lecture
    du registre reste dans l'organe. A defaut, elle est prise sur le
    catalogue (`catalog.ledger`), que l'organe garnit de la meme lecture.
    """
    table = _table_renommages(catalog, ledger)
    out: list[str] = []
    for m in _RE_IPYNB.finditer(text or ""):
        path = m.group(0).strip().replace("\\", "/").lstrip("./")
        if "/" not in path:
            continue
        if _exists_in_catalog(path, catalog):
            continue
        if _renamed_exists(path, catalog, table):
            continue
        out.append(path)
    return sorted(set(out))


def classify_delivery(item: dict, catalog: Catalogue) -> tuple[str, str]:
    """La livraison de ce grain est-elle un carnet neuf ?

    Rend `(verdict, preuve)` avec verdict dans {`carnet_neuf`,
    `carnet_existant`, `indetermine`}. La preuve est une phrase courte,
    citable telle quelle sur l'issue.
    """
    title = item.get("title") or ""
    body = item.get("body") or ""

    if _RE_REPAIR.search(title):
        return DELIVERY_EXISTING, "titre de reparation -> livraison d'un carnet existant"

    if _RE_UMBRELLA.search(title):
        return DELIVERY_UNKNOWN, "umbrella : le classement se fait sur le sous-grain"

    if not catalog.known:
        return DELIVERY_UNKNOWN, "catalogue du depot indisponible"

    cited = absent_notebooks(title + "\n" + body, catalog)
    if cited and _RE_CREATE_INTENT.search(title):
        return DELIVERY_NEW, f"carnet cite absent du depot : {cited[0]}"

    # L'ORACLE DU DEPOT passe AVANT la prose. Une issue est datee de sa
    # REDACTION : son corps peut encore dire « premier numero libre » alors
    # que le carnet a ete livre depuis (mesure : #21799 « [GameTheory] 11c »,
    # dont le rang 11c est desormais sur `main`).
    serie, rank = series_and_rank(title, catalog)
    if serie and rank:
        exists = rank_exists(catalog, serie, rank)
        if exists is True:
            return DELIVERY_EXISTING, f"rang {rank} deja livre dans la serie {serie}"
        if exists is False:
            return DELIVERY_NEW, f"rang {rank} absent de la serie {serie}"

    if _RE_CREATE_PHRASE.search(title + "\n" + body):
        return DELIVERY_NEW, "l'issue declare la creation d'un carnet"

    return DELIVERY_UNKNOWN, "livrable non nomme"


# --- le grain de creation ----------------------------------------------------

def labels_of(item: dict) -> list[str]:
    out = []
    for x in (item.get("labels") or []):
        out.append(str(x.get("name") if isinstance(x, dict) else x).lower())
    return out


def is_umbrella(item: dict) -> bool:
    """Une issue conteneur (EPIC), declaree par son etiquette ou son titre."""
    if set(labels_of(item)) & {"epic", "umbrella", "ombrelle"}:
        return True
    return bool(_RE_UMBRELLA.search(item.get("title") or ""))


def has_consolidation_label(item: dict) -> bool:
    return "consolidation" in labels_of(item)


_PARENT_BODY_RE = re.compile(r"(?i)\bpart of #(\d+)")
_PARENT_TITLE_RE = re.compile(r"^\s*\[#(\d+)\b")
_PARENT_TITLE_KIND_RE = re.compile(r"(?i)^\s*[\w.\- ]+?\s*\([^)]*\)\s*:")
_PARENT_TITLE_KIND_EPIC_RE = re.compile(r",\s*#(\d+)")


def parent_refs(item: dict) -> set[int]:
    """Les conteneurs que cette issue DECLARE servir.

    Les memes surfaces que `scripts/pick_idle_grain.py::parent_refs`, portees
    ici pour que le module ne depende pas du picker (le picker, lui, depend
    de ce module — le sens de la dependance doit rester unique) :

      * `Part of #N` dans le corps ;
      * `[#N ...]` en tete de titre (forme des sous-grains d'EPIC) ;
      * `kind(zone,#EPIC):` en tete de titre (forme des tranches).
    """
    refs = {int(m) for m in _PARENT_BODY_RE.findall(item.get("body") or "")}
    title = item.get("title") or ""
    m = _PARENT_TITLE_RE.match(title)
    if m:
        refs.add(int(m.group(1)))
    kind = _PARENT_TITLE_KIND_RE.match(title)
    if kind:
        refs.update(int(m) for m in _PARENT_TITLE_KIND_EPIC_RE.findall(kind.group(0)))
    refs.discard(item.get("number"))
    return refs


def children_of(item: dict, pool: Sequence[dict]) -> list[dict]:
    """Les filles ouvertes de cet item (lecture directe, pool par pool)."""
    number = item.get("number")
    return [it for it in pool
            if it.get("number") != number
            and (it.get("parent") == number or number in parent_refs(it))]


def build_children_index(pool: Sequence[dict]) -> dict[int, list[dict]]:
    """Le graphe parent -> filles, calcule UNE FOIS.

    Deux sources, PRISES ENSEMBLE : le `parent` que le picker calcule deja
    (`scripts/pick_idle_grain.py::fetch_pool`) et les renvois declares
    (`parent_refs`). La seconde est plus large — elle lit le titre — et elle
    compte DAVANTAGE de filles : le sens de l'erreur est choisi, on ne saute
    pas un EPIC parce qu'une de ses filles de reparation n'a pas ete vue.

    L'index evite le carre : 629 issues x 629 lectures de regex.
    """
    index: dict[int, list[dict]] = {}
    for it in pool:
        number = it.get("number")
        if number is None:
            continue
        parents = set(parent_refs(it))
        if it.get("parent") is not None:
            parents.add(it["parent"])
        for p in parents:
            index.setdefault(p, []).append(it)
    return index


def classify_grain(item: dict, catalog: Catalogue,
                   pool: Sequence[dict],
                   index: dict[int, list[dict]] | None = None,
                   _seen: frozenset = frozenset()) -> tuple[str, str]:
    """Ce grain est-il de CREATION, au sens de la PORTE ?

    Regle : la creation est jugee sur le SOUS-GRAIN effectif.

      * un grain ordinaire : creation si sa livraison est un carnet neuf ;
      * un EPIC : creation s'il a AU MOINS UNE fille de creation et AUCUNE
        fille de reparation — servir cet EPIC ne peut alors servir que de
        la creation. Une seule fille de reparation suffit a le rendre
        non-creation : un EPIC qui a un pendant de reparation n'est jamais
        ecarte ;
      * un EPIC **consolide** (label `consolidation`) n'est JAMAIS une porte
        de creation : c'est un conteneur de consolidation, et l'ecart se
        porte sur la fille de creation qu'il contient, pas sur lui.

    Le veto de reparation du titre l'emporte sur tout.

    `_seen` coupe les CYCLES de rattachement : le graphe des parents est
    declare par les issues elles-memes, il peut donc contenir une boucle
    (A se declare fille de B, B se declare fille de A). Sans garde, la
    recursion ne s'arrete jamais — mesure du 2026-10-28 : `RecursionError`
    sur le pool reel. Un cycle se traite comme une fille non classable :
    elle ne compte ni comme creation ni comme reparation.
    """
    title = item.get("title") or ""
    if _RE_REPAIR.search(title):
        return VERDICT_REPAIR, "titre de reparation -> jamais ecarte"

    # Le label `consolidation` est un VETO, quelle que soit la livraison :
    # l'issue #23174 impose le controle negatif « aucune issue de
    # `consolidation` ou de correction ne peut etre ecarte ». Un grain
    # declare consolidation par son auteur est un grain de consolidation,
    # meme si son corps parle de carnet neuf.
    #
    # Mesure du 2026-10-28 : #23175 (registre anti-entropie) porte ce label
    # et son corps parle de « carnet » — sans ce veto, le grain etait ecarte.
    if has_consolidation_label(item):
        return (VERDICT_NEUTRAL,
                ("label consolidation : un grain de consolidation n'est "
                "jamais ecarte"))

    number = item.get("number")
    if number is not None:
        if number in _seen:
            return VERDICT_NEUTRAL, "cycle de rattachement : classe sur la fille"
        _seen = _seen | {number}

    if is_umbrella(item):
        if index is None:
            index = build_children_index(pool)
        filles = index.get(number, [])
        if not filles:
            return VERDICT_NEUTRAL, "umbrella sans fille ouverte : rien a servir"
        statuts = [classify_grain(f, catalog, pool, index, _seen)[0]
                   for f in filles]
        creations = statuts.count(VERDICT_CREATION)
        repars = statuts.count(VERDICT_REPAIR)
        if creations and not repars:
            return (VERDICT_CREATION,
                    (f"umbrella : {creations} fille(s) de creation, aucune de "
                    f"reparation sur {len(filles)}"))
        return (VERDICT_REPAIR,
                (f"umbrella : {repars} fille(s) de reparation sur {len(filles)} "
                f"-> jamais ecarte"))

    verdict, why = classify_delivery(item, catalog)
    if verdict == DELIVERY_NEW:
        return VERDICT_CREATION, why
    if verdict == DELIVERY_EXISTING:
        return VERDICT_REPAIR, why
    return VERDICT_NEUTRAL, why


def creation_proposals(pool: Sequence[dict], catalog: Catalogue) -> list[dict]:
    """Les issues du pool qui PROPOSENT de la creation.

    C'est la definition de l'issue, lue littéralement : « un EPIC hors
    `consolidation`, ou un grain dont la livraison est un carnet neuf ».

    Elle ne dit pas ce que SERVIR un candidat produirait — c'est le role de
    `classify_grain`, qui juge le sous-grain effectif. Les deux quantites
    sont differentes et chacune est nommee :

      * une PROPOSITION mesure ce que le pool propose (la part de creation
        dans le pool ouvert, qui donne le budget) ;
      * une PORTE mesure ce que servir produirait (ce que le budget peut
        ecarter sans risquer de perdre un grain de reparation).

    Mesure du 2026-10-28 : 103 propositions sur 629 issues ouvertes, dont
    75 EPIC hors `consolidation` et 28 grains dont la livraison est un
    carnet neuf.
    """
    out: list[dict] = []
    for it in pool:
        # Meme veto que la porte : un grain declare consolidation n'est
        # jamais une proposition de creation.
        if has_consolidation_label(it):
            continue
        if is_umbrella(it):
            out.append(it)
            continue
        if classify_delivery(it, catalog)[0] == DELIVERY_NEW:
            out.append(it)
    return out


# --- le budget, derive -------------------------------------------------------

def derive_budget(pool: Sequence[dict], delivered_last_week: int,
                  catalog: Catalogue) -> tuple[int, dict]:
    """Le budget de creation, DERIVE de deux mesures.

        part_creation = (propositions de creation du pool) / (pool)
        budget        = round(part_creation x grains livres la semaine)

    C'est la lecture directe de « le rythme auquel les issues ouvertes le
    proposent » : la part de creation que le pool propose, appliquee au
    nombre de grains que la flotte a livres la semaine ecoulee.

    Un plancher de 1 : le regime RALENTIT la creation, il ne l'ARRETE pas.
    """
    propositions = creation_proposals(pool, catalog)
    portes = [it for it in pool if classify_grain(it, catalog, pool)[0] == VERDICT_CREATION]
    part = (len(propositions) / len(pool)) if pool else 0.0
    brut = round(part * max(0, delivered_last_week))
    budget = max(1, brut)
    preuve = {
        "pool_ouvert": len(pool),
        "propositions_creation": len(propositions),
        "part_creation": round(part, 4),
        "portes_creation": len(portes),
        "grains_livres_semaine": delivered_last_week,
        "budget_brut": brut,
        "budget": budget,
        "plancher_applique": budget > brut,
    }
    return budget, preuve


def over_budget(state: dict | None) -> tuple[bool, str]:
    """Le compteur depasse-t-il le budget ?

    Sans etat mesurable, la reponse est **NON** : fail-OPEN.
    """
    if not state:
        return False, "etat du budget indisponible : rien n'est ecarte"
    try:
        compte = int(state["carnets_neufs_demarres"])
        budget = int(state["budget"])
    except Exception:  # noqa: BLE001 - un etat mal forme n'ecarte personne
        return False, "etat du budget illisible : rien n'est ecarte"
    if compte > budget:
        return True, f"{compte} carnets neufs demarres sur 7 jours > budget {budget}"
    return False, f"{compte} carnets neufs demarres sur 7 jours <= budget {budget}"


# --- le veto de creation (mandat user du 30/10) ------------------------------

def veto_creation(open_count: int, actif: bool,
                  seuil: int = EXPANSION_VETO_THRESHOLD) -> bool:
    """Le veto de creation est-il actif, pour cet armement et ce seuil ?

    Le mandat user du 30/10 : « aucun nouveau carnet », maintenu tant que
    les issues ouvertes sont au moins `EXPANSION_VETO_THRESHOLD`. Ce mode
    est **independant de l'etat du budget** : le compteur peut ne pas
    avoir tourne, le veto s'applique quand meme — c'est le point mesure
    le 11/11 (l'etat n'est pose par aucune lane, `load_state()` rendait
    `None`, et le budget valait `max(1, ...)`, ce qui ralentit sans
    jamais arreter).

    Leve le 12/11 (`VETO_ACTIF = False`) : rend `False` quel que soit le
    compte tant que le veto n'est pas rearme.

    Le noyau est PUR : l'armement (`actif`) et le seuil sont passes en
    parametres. L'organe lit `VETO_ACTIF` dans son espace de noms — la ou le
    mandat et le test d'armement l'ecrivent — et le passe ici.
    """
    if not actif:
        return False
    try:
        n = int(open_count)
    except (TypeError, ValueError):
        return False
    return n >= seuil
