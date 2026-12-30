#!/usr/bin/env python3
"""La couche de DECISION des metadonnees Git du catalogue (#26364, tranche T7).

`scripts/notebook_tools/generate_catalog.py` parle a git (`git log`,
`git rev-parse`), au disque (le registre des renommages), a l'horloge (la
duree de la passe) et au journal (les lignes `Git metadata: ...`). Ce
module ne parle a aucun des quatre : il calcule le CATALOGUE et ses
DIAGNOSTICS a partir de donnees recues en parametre.

Ce qui est decide ici
---------------------
* l'HISTORIQUE RACCORDE de chaque carnet : les dates de creation et de
  derniere validation, les issues des PR qui l'ont touche, le nombre de
  revisions et d'auteurs -- a travers les renommages ;
* le RACCORD TEMPOREL des renommages : une arete ne s'applique qu'a une
  chaine entree AVANT elle (#26198) ;
* les RENOMMAGES NON RACCORDES -- ceux que ni le registre ni git
  n'expliquent -- et les ORPHELINS, dont aucun carnet actuel n'est
  identifiable ;
* la FRONTIERE de l'historique coupe : un carnet dont le plus vieux commit
  est une frontiere de greffe ;
* les COMPTEURS que le journal affiche (coupes, raccordes, non raccordes,
  orphelins).

Un organe propose, il ne fait pas autorite : ce module ne rend AUCUN code
de sortie, n'ecrit AUCUN fichier et n'imprime AUCUNE ligne.
`generate_catalog.build_git_metadata` reste le seul a parler a git, au
disque et au journal.

Les entrees du registre des renommages sont lues par l'organe et passees
ici : ce module ne lit aucun fichier, et ne connait ni le disque ni
l'horloge. C'est ce qui permet de le tester hors ligne, sur des
fixtures enregistrees.
"""
from __future__ import annotations

import re
from typing import NamedTuple


# Rang d'un evenement sans ordre connu : plus petit que tout ce que produisent
# les deux sources. `-1` ne suffirait pas -- un renommage git porte
# `-1 - index`, donc un rang d'autant plus petit que le commit est ancien, et
# une arete du meme jour qu'une entree se lirait comme ANTERIEURE a elle.
ORDRE_MIN = -(10 ** 9)


class AliasEdge(NamedTuple):
    """Une arete de renommage, datee et ordonnee.

    `order` situe l'arete parmi celles de MEME date : une ligne du registre
    prend sa position dans le fichier (>= 0), un renommage vu par git prend
    `-1 - index` -- le commit le plus recent est a l'index 0, donc au plus
    grand rang. Sans cet ordre, deux aretes du meme jour resteraient
    indiscernables : l'echange de noms `App-17` du 2026-11-10 en porte deux,
    et c'est leur ordre qui dit laquelle a vide quel nom (#26198).
    """

    name: str
    date: str
    order: int


class MetadataReport(NamedTuple):
    """Le catalogue rendu par la passe, et ce que le journal en dit.

    `metadata` : chemin relatif (barres obliques) -> entree du catalogue.
    `truncated_count` : carnets dont l'historique est coupe (greffe).
    `raccordes` : commits dont l'historique a ete raccorde a un renommage.
    `non_resolus` : renommages que rien n'explique.
    `orphelins` : renommages non expliques dont aucun carnet actuel n'est
    identifiable.
    """

    metadata: dict[str, dict]
    truncated_count: int
    raccordes: int
    non_resolus: set[str]
    orphelins: set[str]


def alive_paths(commits: list[dict]) -> set[str]:
    """Les chemins qui existent encore.

    `git log` rend du plus recent au plus ancien : le PREMIER statut vu pour
    un chemin est donc son statut actuel. Un chemin renomme n'existe plus sous
    son ancien nom (`R`), un chemin supprime non plus (`D`) ; `A` et `M` sont
    les statuts d'un chemin vivant.
    """
    statut: dict[str, str] = {}
    for commit in commits:
        for old, new in commit["renames"]:
            statut.setdefault(old, "R")
            statut.setdefault(new, "A")
        for path in commit["added"]:
            statut.setdefault(path, "A")
        for path in commit["modified"]:
            statut.setdefault(path, "M")
        for path in commit["deleted"]:
            statut.setdefault(path, "D")
    return {path for path, code in statut.items() if code in ("A", "M")}


def alias_table(
    commits: list[dict],
    ledger_rows: list[tuple[str, str, str]],
) -> dict[str, str]:
    """La table des renommages connus : registre + renommages exacts vus par git.

    Ce sont deux tables de chemins, jamais des lectures de blob : la passe
    reste jouable sur le clone PARTIEL du catalogue (#24230).

    Le registre passe en premier : une ligne du registre vaut plus qu'un
    renommage exact de git, qui ne s'applique qu'a un nom absent du registre.
    """
    aliases = {old: new for old, new, _ in ledger_rows}
    for commit in commits:
        for old, new in commit["renames"]:
            if old.endswith(".ipynb") and new.endswith(".ipynb"):
                aliases.setdefault(old, new)
    return aliases


def known_paths(commits: list[dict]) -> set[str]:
    """Tous les chemins que git a vus : ajoutes, modifies, supprimes, renommes.

    C'est le seul vocabulaire de chemins dont dispose l'organe, sans aucune
    lecture de blob -- la passe reste jouable sur le clone PARTIEL du
    catalogue (#24230).
    """
    paths: set[str] = set()
    for commit in commits:
        paths.update(commit["added"])
        paths.update(commit["modified"])
        paths.update(commit["deleted"])
        for old, new in commit["renames"]:
            paths.add(old)
            paths.add(new)
    return paths


def directory_moves(
    commits: list[dict],
    ledger_rows: list[tuple[str, str, str]],
) -> list[tuple[str, str, str, int]]:
    """Les deplacements de DOSSIER declares par le registre, etendus aux carnets.

    Le registre dit aussi QUAND UN DOSSIER a ete deplace : une ligne dont
    l'ancien chemin n'est JAMAIS un fichier, mais qui est le prefixe de
    fichiers connus. Une telle ligne vaut pour chaque carnet qui vivait sous
    l'ancien dossier. Sans expansion, la ligne ne rejoint aucun carnet et
    reste INERTE -- l'historique de tout un dossier reste perdu (#26198) :
    git voit le deplacement comme une suppression et un ajout, parce que la
    passe de production ne detects que les renommages EXACTS (`-M100%`).

    Chaque deplacement est rendu `(source, cible, date, rang)` : `source` est
    le chemin du carnet sous l'ancien dossier, `cible` son chemin sous le
    nouveau. La cible n'est retenue que si git la connait -- on ne declare
    jamais un lien vers un carnet qui n'a pas existe.

    Le `rang` est celui de la ligne mere dans le registre : deux deplacements
    du meme jour se tranchent donc comme les lignes du registre se tranchent
    entre elles, et le veto temporel garde son sens.
    """
    connus = known_paths(commits)
    moves: list[tuple[str, str, str, int]] = []
    for rang, (old, new, date) in enumerate(ledger_rows):
        if old in connus:
            continue                      # l'ancien chemin EST un fichier
        prefixe = old + "/"
        if not any(path.startswith(prefixe) for path in connus):
            continue                      # ce n'est pas un dossier de carnets
        for path in sorted(connus):
            if not path.startswith(prefixe):
                continue
            cible = new + "/" + path[len(prefixe):]
            if cible not in connus:
                continue                  # la cible n'a jamais existe
            moves.append((path, cible, date, rang))
    return moves


def alias_edges(
    commits: list[dict],
    ledger_rows: list[tuple[str, str, str]],
) -> dict[str, AliasEdge]:
    """La table d'alias, chaque arete portant sa date et son rang.

    Memes sources et meme priorite que `alias_table` -- registre d'abord,
    puis renommages EXACTS vus par git (`R100`) -- pour que les deux tables
    portent exactement les memes cles.

    Une seule arete par nom, la plus recente, comme la table plate. En garder
    plusieurs ferait boucler les renommages aller-retour : un carnet sorti
    puis revenu au meme nom (`fort-boyard-chsarp.ipynb`, 2026-01-19 puis
    2026-01-22) rendrait une chaine qui repasse par un nom deja visite, donc
    `None`, donc l'historique perdu. Une arete unique rend la chaine
    fonctionnelle : elle ne peut pas se mordre la queue.
    """
    edges: dict[str, AliasEdge] = {}
    for order, (old, new, date) in enumerate(ledger_rows):
        edges[old] = AliasEdge(new, date, order)
    for index, commit in enumerate(commits):
        for old, new in commit["renames"]:
            if old.endswith(".ipynb") and new.endswith(".ipynb"):
                edges.setdefault(old, AliasEdge(new, commit["date"], -1 - index))
    return edges


def ledger_exits(
    ledger_rows: list[tuple[str, str, str]],
) -> dict[str, list[str]]:
    """Les dates ou le registre fait SORTIR un chemin.

    Une ligne `B -> C` datee dit que `B` a ete vide a cette date : elle ferme
    l'incarnation de `B` a compter de la, meme quand git n'y voit qu'un `M`
    -- c'est le cas d'un nom reste en place et pourtant vide, puis repris par
    un autre contenu (#26198). Toutes les lignes comptent, y compris celles
    qu'une ligne plus recente du meme chemin a supplantees dans la table
    d'alias : c'est la sortie qui ferme l'incarnation, pas la destination.
    """
    exits: dict[str, list[str]] = {}
    for old, _new, date in ledger_rows:
        if date:
            exits.setdefault(old, []).append(date)
    return exits


def rename_chain(
    path: str, aliases: dict[str, str],
    aliases_ci: dict[str, set[str]] | None = None,
) -> list[str]:
    """Suit le chemin exact ; sans correspondance exacte, refuse l'ambiguite.

    Deux cles Git distinctes peuvent differer seulement par leur casse. Un
    index replie ne doit ni ecraser une arete ni interdire un vrai changement
    de casse. Le repli sans casse n'est accepte que pour une destination unique.
    """
    if aliases_ci is None:
        aliases_ci = {}
        for old, new in aliases.items():
            aliases_ci.setdefault(old.lower(), set()).add(new)
    chain = [path]
    vus = {path}
    current = path
    while True:
        suivant = aliases.get(current)
        if suivant is None:
            candidates = aliases_ci.get(current.lower(), set())
            if len(candidates) != 1:
                break
            suivant = next(iter(candidates))
        if suivant in vus:
            break
        vus.add(suivant)
        chain.append(suivant)
        current = suivant
    return chain


def is_posterior(mark: tuple[str, int], since: tuple[str, int]) -> bool:
    """L'arete datee `mark` est-elle posterieure a l'entree datee `since` ?

    Une date manquante d'un cote ou de l'autre ne permet pas d'ordonner les
    deux evenements : l'arete s'applique alors, comme avant #26198. C'est le
    seul choix qui ne perd pas d'historique quand la source ne date pas ce
    qu'elle declare.
    """
    date, order = mark
    since_date, since_order = since
    if not date or not since_date:
        return True
    if date != since_date:
        return date > since_date
    return order > since_order


def next_edge(
    path: str,
    aliases: dict[str, str],
    edges: dict[str, AliasEdge] | None,
    since: tuple[str, int],
    dir_edges: dict[str, list[AliasEdge]] | None = None,
    alive: set[str] | None = None,
) -> AliasEdge | None:
    """L'arete qui s'applique a une chaine entree dans `path` au moment `since`.

    Sans `edges` (audit, appel d'avant #26198), la table plate fait foi : le
    successeur declare, sans borne temporelle.

    Avec `edges`, une arete ANTERIEURE a l'entree ne s'applique pas : elle
    appartient a une incarnation precedente du meme nom -- un autre contenu a
    emprunte ce chemin, l'a vide en partant, et l'historique de ce contenu ne
    doit pas suivre celui qui l'a remplace (#26198).

    Le veto est le SEUL role de la date. Choisir parmi plusieurs aretes serait
    une erreur : sur un renommage aller-retour, la plus ancienne des aretes
    posterieures ramene a un nom deja parcouru, et la chaine se declare
    cyclique alors qu'elle est simplement revenue sur ses pas.

    `dir_edges` porte les deplacements de DOSSIER, etendus aux carnets
    concernes (#26198) : une arete de dossier ne s'applique que si sa cible
    existe ENCORE, sinon elle enverrait la chaine vers un nom mort. Quand
    plusieurs deplacements de dossier claims le meme carnet, c'est le plus
    RECENT -- a rang de registre pres -- qui s'applique : le carnet est
    parti le premier avec le dossier, puis le dossier lui-meme a bouge.
    """
    edge = edges.get(path) if edges is not None else None
    if edge is not None:
        return edge if is_posterior((edge.date, edge.order), since) else None
    candidates = [
        dir_edge
        for dir_edge in (dir_edges or {}).get(path, ())
        if is_posterior((dir_edge.date, dir_edge.order), since)
        and (alive is None or dir_edge.name in alive)
    ]
    if candidates:
        return max(candidates, key=lambda e: (e.date, e.order))
    suivant = aliases.get(path)
    return None if suivant is None else AliasEdge(suivant, "", ORDRE_MIN)


def resolve_current_path(
    path: str,
    aliases: dict[str, str],
    alive: set[str],
    edges: dict[str, AliasEdge] | None = None,
    entry: tuple[str, int] | None = None,
    dir_edges: dict[str, list[AliasEdge]] | None = None,
) -> str | None:
    """Chemin courant d'un chemin historique, a travers les renommages.

    `aliases` relie un chemin a son successeur ; `alive` porte les chemins qui
    existent encore. La chaine est suivie jusqu'a son bout -- un maillon
    intermediaire a disparu, ca ne rompt pas la chaine, c'est son dernier
    maillon qui compte. Le resultat est le DERNIER maillon vivant : c'est le
    nom que porte aujourd'hui le carnet.

    `edges` et `entry` rendent la resolution TEMPORELLE : une arete ne
    s'applique qu'a une chaine entree AVANT elle. Sans eux, la table plate
    reste celle d'avant #26198 -- l'audit et les appelants existants gardent
    leur comportement.

    `dir_edges` ajoute les deplacements de DOSSIER declares par le registre
    (#26198) : une ligne qui dit "ce dossier a change de place" vaut pour
    chaque carnet qui y vivait, et sans expansion elle ne rejoint aucun
    carnet.

    La resolution s'arrete sur un CYCLE -- le registre est un graphe, pas une
    liste -- et rend alors None plutot qu'un chemin invente.
    """
    seen = {path}
    chain = [path]
    current = path
    since = entry or ("", ORDRE_MIN)
    while True:
        edge = next_edge(current, aliases, edges, since, dir_edges, alive)
        if edge is None:
            break
        if edge.name in seen:
            return None                  # chaine ambigue : on ne devine pas
        seen.add(edge.name)
        chain.append(edge.name)
        current = edge.name
        since = (edge.date, edge.order)
    for node in reversed(chain):
        if node in alive:
            return node
    return path


def unresolved_renames(
    commits: list[dict], aliases: dict[str, str], alive: set[str],
) -> tuple[dict[str, str], set[str]]:
    """Les renommages que rien n'explique.

    Un ajout est EXPLIQUE quand la chaine d'un fichier supprime dans le meme
    commit passe par son nom : le renommage est connu, meme si la chaine
    continue apres (deplacement ulterieur dans un sous-dossier). Un ajout non
    explique n'est signale que si son nom prolonge un nom supprime dans le
    meme dossier -- meme famille que le renommage du depot : meme dossier,
    nom nouveau = nom ancien + suffixe. La comparaison des noms est insensible
    a la casse (`-Csharp` et `-CSharp` sont deux noms distincts, mais la
    difference n'est qu'une capitalisation) ; l'egalite, elle, est exacte --
    un nom qui ne differe que par sa casse reste un renommage a signaler.

    Rend (rattachements, orphelins) :
    - rattachements : chemin courant du carnet -> chemin historique non
      explique ; le drapeau va sur l'entree du catalogue ;
    - orphelins : les renommages non expliques dont AUCUN carnet actuel n'est
      identifiable -- le registre ne dit pas par quel nom il a ete renomme.
    """
    aliases_ci: dict[str, set[str]] = {}
    for old, new in aliases.items():
        aliases_ci.setdefault(old.lower(), set()).add(new)
    non_resolus: set[str] = set()
    for commit in commits:
        ajoutes = [p for p in commit["added"] if p.endswith(".ipynb")]
        supprimes = [p for p in commit["deleted"] if p.endswith(".ipynb")]
        for neuf in ajoutes:
            dossier_n, base_n = neuf.rsplit("/", 1)
            memes_dossier = [
                p for p in supprimes
                if p.rsplit("/", 1)[0].lower() == dossier_n.lower()
            ]
            if not memes_dossier:
                continue
            if any(noeud.lower() == neuf.lower()
                   for ancien in memes_dossier
                   for noeud in rename_chain(ancien, aliases, aliases_ci)):
                continue                    # rename connu : rien a signaler
            for ancien in memes_dossier:
                base_a = ancien.rsplit("/", 1)[1]
                if base_n[:-6].lower().startswith(base_a[:-6].lower()):
                    if base_n[:-6] != base_a[:-6]:
                        non_resolus.add(neuf)
                    break

    rattachements: dict[str, str] = {}
    orphelins: set[str] = set()
    for path in non_resolus:
        resolved = resolve_current_path(path, aliases, alive) or path
        if resolved in alive:
            rattachements[resolved] = path
        else:
            orphelins.add(path)
    return rattachements, orphelins


def entry_mark(
    path: str,
    index: int,
    commits: list[dict],
    frontieres: dict[str, list[tuple[int, str]]],
) -> tuple[str, int]:
    """Le moment ou l'incarnation PORTANT le commit `index` entre dans `path`.

    C'est le plus proche `A` au sens du temps, c'est-a-dire -- `git log`
    rendant du plus recent au plus ancien -- le plus PETIT index parmi les
    `A` d'index >= `index`. Prendre le plus ancien `A` de tous melangerait
    les incarnations : un nom renomme puis repris verrait ses aretes de la
    premiere incarnation s'appliquer aux commits de la seconde, et la
    chaine repartirait en arriere (#26198).

    Le rang vaut `ORDRE_MIN`, donc une arete du registre datee du MEME jour
    reste posterieure et s'applique : un carnet cree puis renomme le meme
    jour garde son historique. Sans `A` connu -- chemin vu pour la premiere
    fois sur un `M` -- aucune date, et toute arete s'applique comme avant
    #26198.
    """
    meilleur: int | None = None
    for idx, code in frontieres.get(path, ()):
        if code == "A" and idx >= index and (meilleur is None or idx < meilleur):
            meilleur = idx
    if meilleur is None:
        return ("", ORDRE_MIN)
    return (commits[meilleur]["date"], ORDRE_MIN)


def incarnation_ended(
    path: str,
    index: int,
    commits: list[dict],
    frontieres: dict[str, list[tuple[int, str]]],
    sorties: dict[str, list[str]],
) -> bool:
    """L'incarnation du chemin au commit `index` s'est-elle terminee
    ENSUITE ?

    C'est ce qui distingue un renommage d'une RENUMEROTATION de nom : un
    nom supprime puis recree garde sa propre incarnation, et son
    historique ne doit pas partir vers le successeur du premier.

    Deux signaux, et le second est celui que git ne donne pas : une ligne
    du registre qui fait sortir `path` ferme son incarnation a cette date,
    meme quand git n'y voit qu'un `M` (#26198). Sans lui, un nom reste en
    place et repris par un autre carnet portait l'historique des deux.
    """
    date_commit = commits[index]["date"]
    if date_commit:
        for date_sortie in sorties.get(path, ()):
            if date_commit < date_sortie:
                return True
    evenements = frontieres.get(path)
    if not evenements:
        return False
    for j in range(len(evenements) - 1, -1, -1):
        idx, code = evenements[j]
        if idx < index:
            return code in ("R", "D")
    return False


def build_metadata(
    commits: list[dict],
    *,
    ledger_rows: list[tuple[str, str, str]],
    grafts: set[str] | None,
    prefix: str,
) -> MetadataReport:
    """Les metadonnees Git de tous les carnets, et les compteurs du journal.

    `commits` : les commits decoupes par `git log --name-status`, du plus
    recent au plus ancien.
    `ledger_rows` : les lignes du registre des renommages, (ancien, nouveau,
    date) -- lues par l'organe.
    `grafts` : les SHA de greffe du clone local, ou None quand la question
    n'a pas pu etre posee. None est traite comme COUPE : fail-closed.
    `prefix` : le prefixe des chemins retenus (`MyIA.AI.Notebooks/`).

    Le DERNIER commit vu pour un chemin est le plus ancien : `git log` rend du plus
    recent au plus ancien, et c'est lui qui date la creation.
    """
    # Qui existe encore ? `git log` rend du plus recent au plus ancien : le
    # PREMIER statut vu pour un chemin est donc son statut actuel. Un chemin
    # renomme n'existe plus sous son ancien nom (`R`), un chemin supprime non
    # plus (`D`) ; `A` et `M` sont les statuts d'un chemin vivant.
    alive = alive_paths(commits)

    # Table d'alias : le registre des renommages, complete par les
    # renommages EXACTS que git a vus (`R100`, contenu identique). Les deux
    # sources sont des tables de chemins, jamais des lectures de blob. La
    # version datee sert a la resolution, qui doit distinguer deux
    # incarnations successives du meme nom (#26198).
    aliases = alias_table(commits, ledger_rows)
    edges = alias_edges(commits, ledger_rows)

    # Sorties DECLAREES par le registre : les dates ou une ligne fait sortir
    # un chemin. Elles ferment l'incarnation a cette date, ce que git ne dit
    # pas quand le chemin ne bouge pas (#26198).
    sorties = ledger_exits(ledger_rows)

    # Deplacements de DOSSIER : le registre dit "ce dossier a change de
    # place", et la ligne doit valoir pour chaque carnet qui y vivait.
    # Sans cette expansion, elle ne rejoint aucun carnet et reste inerte
    # (#26198) -- l'historique de tout un dossier reste perdu.
    deplacements = directory_moves(commits, ledger_rows)
    dir_edges: dict[str, list[AliasEdge]] = {}
    for source, cible, date, rang in deplacements:
        dir_edges.setdefault(source, []).append(AliasEdge(cible, date, rang))
        if date:
            sorties.setdefault(source, []).append(date)

    metadata: dict[str, dict] = {}
    raccordes = 0

    # Frontieres d'incarnation : les evenements qui changent l'existence d'un
    # chemin -- ajout (`A`), renommage (`R` sur l'ancien nom), suppression
    # (`D`). `git log` rend du plus recent au plus ancien : l'index 0 est le
    # commit le plus recent, donc un evenement d'index < i est PLUS RECENT que
    # le commit i.
    frontieres: dict[str, list[tuple[int, str]]] = {}
    for index, commit in enumerate(commits):
        for path in commit["added"]:
            frontieres.setdefault(path, []).append((index, "A"))
        for path in commit["deleted"]:
            frontieres.setdefault(path, []).append((index, "D"))
        for old, new in commit["renames"]:
            frontieres.setdefault(old, []).append((index, "R"))
            frontieres.setdefault(new, []).append((index, "A"))

    for index, commit in enumerate(commits):
        issue_nums = re.findall(r"#(\d+)", commit["subject"])
        directes: list[str] = []
        supprimees: list[str] = []
        for path in commit["added"] + commit["modified"]:
            if path.endswith(".ipynb"):
                directes.append(path)
        for old, new in commit["renames"]:
            if new.endswith(".ipynb"):
                directes.append(new)
        for path in commit["deleted"]:
            if path.endswith(".ipynb"):
                supprimees.append(path)

        vus: dict[str, bool] = {}
        for path in directes:
            if incarnation_ended(path, index, commits, frontieres, sorties):
                resolved = resolve_current_path(
                    path, aliases, alive, edges,
                    entry_mark(path, index, commits, frontieres),
                    dir_edges,
                )
                if resolved is None:
                    resolved = path          # chaine ambigue : chemin brut
                if resolved != path:
                    raccordes += 1
            else:
                resolved = path              # incarnation vivante : son propre nom
            vus[resolved] = True
        for path in supprimees:
            # Une suppression EST le renommage : le chemin disparu porte
            # l'historique de son successeur.
            resolved = resolve_current_path(
                path, aliases, alive, edges,
                entry_mark(path, index, commits, frontieres),
                dir_edges,
            )
            if resolved is None:
                resolved = path
            if resolved != path:
                raccordes += 1
            vus.setdefault(resolved, False)

        for resolved, direct in vus.items():
            if not resolved.startswith(prefix):
                continue
            rel = resolved[len(prefix):].replace("\\", "/")
            entry = metadata.get(rel)
            if entry is None:
                entry = metadata[rel] = {
                    "last_validation": "",
                    "last_validator": "",
                    "issues_prs": [],
                    "revisions": 0,
                    "_authors": set(),
                    "_issues": [],
                    "_alias_issues": [],
                    "_last_any": ("", ""),
                }
            entry["revisions"] += 1
            entry["_authors"].add(commit["email"])
            # `git log` rend du plus recent au plus ancien : le dernier commit
            # vu pour un chemin est donc le plus ancien.
            entry["first_commit"] = commit["date"]
            entry["_first_sha"] = commit["sha"]
            if not entry["_last_any"][0]:
                entry["_last_any"] = (commit["date"], commit["email"])
            if direct:
                # Le commit touche le chemin LUI-MEME : c'est lui qui date la
                # derniere validation et qui porte les issues du carnet.
                if not entry["last_validation"]:
                    entry["last_validation"] = commit["date"]
                    entry["last_validator"] = commit["email"]
                    entry["_issues"] = list(issue_nums)
            else:
                # Le commit touche un CHEMIN ANCIEN : il compte pour le
                # chemin courant (revisions, auteurs, premiere revision), et
                # ses issues rattachent aussi a ce carnet.
                for num in issue_nums:
                    if num not in entry["_alias_issues"]:
                        entry["_alias_issues"].append(num)

    # Un renommage que rien ne raccorde : le carnet porte le nom nouveau, son
    # historique est sous l'ancien nom, et le registre ne dit rien de ce
    # lien. La chaine n'est donc pas etablie -- l'etat sera visible, jamais un
    # COMPLETE silencieux.
    rattachements, orphelins = unresolved_renames(commits, aliases, alive)
    for resolved in rattachements:
        rel = resolved[len(prefix):].replace("\\", "/")
        entry = metadata.get(rel)
        if entry is not None:
            entry["history_unresolved_rename"] = True
    non_resolus = set(rattachements.values()) | orphelins

    truncated_count = 0
    for entry in metadata.values():
        entry["authors"] = len(entry.pop("_authors"))
        first_sha = entry.pop("_first_sha", "")
        # Les issues du carnet : celles de son dernier commit, plus celles des
        # commits qui touchaient ses chemins anciens (le renommage et ce qui
        # l'a precede). Sans renommage, la liste est celle d'avant.
        issues = list(entry.pop("_issues"))
        for num in entry.pop("_alias_issues"):
            if num not in issues:
                issues.append(num)
        entry["issues_prs"] = [f"#{n}" for n in issues[:5]]
        last_any = entry.pop("_last_any")
        if not entry["last_validation"]:
            entry["last_validation"], entry["last_validator"] = last_any
        # Un notebook est coupe si son PROPRE plus vieux commit est une
        # frontiere de greffe : l'historique s'y arrete faute d'objets, pas
        # faute de commits. `grafts is None` (question impossible) est traite
        # comme coupe -- fail-closed.
        entry["history_truncated"] = grafts is None or first_sha in grafts
        truncated_count += entry["history_truncated"]
    return MetadataReport(
        metadata, truncated_count, raccordes, non_resolus, orphelins,
    )
