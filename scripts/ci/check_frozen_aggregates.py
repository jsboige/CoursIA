#!/usr/bin/env python3
"""Temoign des agregats derives geles (#30822, voie 1, arbitrage c0274).

Trois agregats derives sont **geles** sur ``main`` : chaque PR depose ses
entrees dans le dossier de fragments ``<agregat>.d/``, et les organes qui
les consomment lisent l'union du fichier gele et des fragments (deja
merge, #30893 / #30894). Ce temoin rend ROUGE toute PR qui ecrit encore le
fichier gele lui-meme :

    scripts/notebook_tools/live_read_registry.json
        -> scripts/notebook_tools/live_read_registry.d/
    scripts/tests/baseline_nb_nav_coverage.json
        -> scripts/tests/baseline_nb_nav_coverage.d/
    scripts/notebook_tools/pedagogy_density_baseline.json
        -> scripts/notebook_tools/pedagogy_density_baseline.d/

Le verdict est BORNE AU DIFF (``base...head``, merge-base) : une PR n'est
chargee que de ce qu'elle change, et une PR qui ne touche aucun des trois
fichiers est verte par construction.

La version de reference d'un agregat gele (celle contre laquelle la preuve
par inversion est faite) est le POINT DE DIVERGENCE de ``base`` et ``head`` --
le meme que celui du diff. La reference employee est IMPRIMEE dans le verdict.
Une reference qui ne peut pas etre etablie n'est jamais remplacee en silence
par la pointe de ``base`` : la garde refuse de conclure (code 2).

**La tete a passer est celle de la PR.** En CI, l'arbre extrait est le commit
de FUSION de la PR (``refs/pull/<N>/merge``). Mesure sur ce commit : son point
de divergence avec la base est son premier parent (la base au moment de la
fusion), non celui de la PR, et une ecriture de la PR que la base porte deja
n'y figure pas. Le registre de la voie rapide passe donc la tete de PR
(``{head_sha}``, ``FAST_LANE_HEAD_SHA``) -- forme que les autres gardes du
registre utilisent deja.

**Exception du deplacement de cle atteste** (reco (a) de la revue
CHANGES_REQUESTED de #31546) : un ecris dans un agregat gele est EXCUSE
(vert) quand il se reduce a des deplacements de cle attestés par le diff.
Un renommage de carnet reecrit forcement le chemin de ce carnet dans la
baseline (cle ``pedagogy_density_baseline.json``, entree de
``baseline_nb_nav_coverage.json``) ; sans cette exception une PR de
renommage n'aurait plus de chemin vert. L'ecris est atteste quand chaque
chemin retire reapparaît sous le nouveau nom d'un renommage attesté --
detection de renommage de git (``diff -M``) ou registre
``rename-ledger.d/*.tsv`` de la PR -- avec la meme valeur, et rien d'autre
ne change. L'organe le prouve par INVERSION : il reecrit dans la version de
tete chaque nouveau chemin atteste par son ancien, et si le resultat redevient
EXACTEMENT la version de base, l'ecris n'est qu'un deplacement. Tout le reste
(ajout d'une entree, valeur modifiee) reste rouge.

**Exception symétrique — suppression de cle atteste par le diff** : un
carnet supprime ne laisse plus de ratchet a tenir ; sa cle doit donc pouvoir
disparaitre de la baseline sans re-mesure complete (qui re-armerait le
cliquet sur toute la population). L'ecris est atteste quand chaque cle
retiree est le chemin d'un fichier supprime par le diff, et rien d'autre ne
change. L'organe le prouve par INVERSION composee : il retire de la version
de tete chaque chemin supprime (formes complete et relative), remappe les
deplacements attestés, et exige l'egalite exacte avec la version de base.
Une suppression de cle sans fichier supprime correspondant reste rouge.

**Exception du retri** (#35531) : un ecris qui ne fait que remettre les cles
de la carte ``notebooks`` dans l'ordre canonique est excuse. Un renommage
excuse ci-dessus peut laisser la baseline desordonnee (l'egalite de contenu
ignore l'ordre) ; sans cette exception, aucune PR ne pourrait la reparer.

Un meme deplacement se lit sous trois FORMES dans les agregats geles : le
chemin complet depuis la racine du depot (cles de
``pedagogy_density_baseline.json``), le chemin relatif a la racine des
carnets (entrees de ``baseline_nb_nav_coverage.json``, convention de
``check_notebook_nav_coverage.py``) et la carte ``dossier -> carnets`` de
cette meme baseline, dont un deplacement de dossier reecrit la cle en meme
temps que les entrees. L'inversion remappe les deux formes de chemin ; une
carte de dossiers bien formee se prouve en plus par ses ENTREES, sa cle
n'etant que leur dossier. Ne reconnaitre que la forme complete rougissait la
baseline de navigation d'un renommage que cette docstring excuse (mesure sur
#31902 : entree ; sur 6dc3b89d6b5, #31289 : cle de dossier). Deux cles
distinctes qui retombent sur le meme ancien chemin invalident la preuve --
l'une masquerait l'autre -- et l'ecris reste rouge.

Controle positif -- ``--self-test`` : le temoin prouve qu'il tire (un diff
factice qui ecrit un fichier gele rend 1 ; un diff de fragments seuls,
vide ou etranger, rend 0). Un detecteur qui ne prouve pas qu'il tire est
indiscernable d'un detecteur debranche (lecons #11685 / #12817, pattern
TRANCHE54). L'exception du deplacement atteste est git-dependante et se
valide dans ``scripts/tests/test_check_frozen_aggregates.py``.

Usage
-----
    check_frozen_aggregates.py --base origin/main --head <tete de PR>
    check_frozen_aggregates.py --self-test

Codes de sortie
---------------
    0  aucun agrégat gelé n'est modifié par le diff, ou les seules
       modifications d'agrégat gelé sont des deplacements de cle attestés
       ou un retri sans changement de contenu
    1  le diff modifie au moins un agrégat gelé au-dela de deplacements de
       cle attestés (déposer les entrées dans le dossier ``.d/`` à la place)
    2  la mesure a échoué (git n'a pas rendu de diff, ou le point de
       divergence n'a pas pu être établi) — jamais un vert sur un diff
       illisible, jamais un repli silencieux sur la pointe de la base
"""
from __future__ import annotations

import argparse
import json
import subprocess
import sys
from collections.abc import Callable, Sequence
from pathlib import Path

EXIT_CLEAN = 0
EXIT_FROZEN_WRITE = 1
EXIT_UNREADABLE = 2

REPO_ROOT = Path(__file__).resolve().parents[2]

#: Les trois agregats geles de la voie 1 de #30822, vers le dossier de
#: fragments ou la PR doit deposer ses entrees a la place.
FROZEN_AGGREGATES: dict[str, str] = {
    "scripts/notebook_tools/live_read_registry.json":
        "scripts/notebook_tools/live_read_registry.d/",
    "scripts/tests/baseline_nb_nav_coverage.json":
        "scripts/tests/baseline_nb_nav_coverage.d/",
    "scripts/notebook_tools/pedagogy_density_baseline.json":
        "scripts/notebook_tools/pedagogy_density_baseline.d/",
}

#: Seul un fichier ``.tsv`` sous ce dossier atteste un deplacement de cle ;
#: les autres ``.tsv`` d'un diff ne sont pas un registre de renommage.
LEDGER_DIR = "rename-ledger.d/"

#: Racine des carnets : un renommage ATTESTE sous cette racine se lit aussi
#: sous sa forme relative (entree de ``baseline_nb_nav_coverage.json``).
NOTEBOOKS_ROOT = "MyIA.AI.Notebooks/"

#: Point de couture des tests : runner(cmd, timeout) -> (code, stdout, stderr).
Runner = Callable[..., tuple[int, str, str]]


def run_subprocess(cmd: Sequence[str], timeout: float | None = None) -> tuple[int, str, str]:
    """Execute ``cmd`` sans shell et rend ``(code, stdout, stderr)`` : le runner par defaut."""
    try:
        proc = subprocess.run(
            list(cmd), capture_output=True, text=True, encoding="utf-8",
            errors="replace", timeout=timeout,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        return 128, "", f"{type(exc).__name__}: {exc}"
    return proc.returncode, proc.stdout, proc.stderr


def changed_files(base: str, head: str, repo: Path,
                  runner: Runner = run_subprocess) -> list[str] | None:
    """Chemins modifies par le diff ``base...head`` (merge-base).

    Rend ``None`` quand git n'a pas pu calculer le diff -- jamais une liste
    vide sur une sortie inattendue.
    """
    rc, out, _ = runner(
        ["git", "-c", "core.quotePath=false", "-C", str(repo),
         "diff", "--name-only", f"{base}...{head}"],
        timeout=120.0,
    )
    if rc != 0:
        return None
    return [line for line in out.splitlines() if line.strip()]


def offending(changed: Sequence[str]) -> list[str]:
    """Agregats geles modifies par le diff, par ordre stable."""
    hit = set(changed)
    return sorted(path for path in FROZEN_AGGREGATES if path in hit)


def report(changed: Sequence[str]) -> tuple[str, int]:
    """ ``(texte, code de sortie)`` : le texte dit le geste a faire a la place.

    Ne connait pas l'exception du deplacement atteste (pure function sur les
    chemins) ; celle-ci est portee par :func:`verdict` sur le chemin git.
    """
    hits = offending(changed)
    if not hits:
        return (f"VERDICT : CLEAN -- {len(changed)} fichier(s) dans le diff, "
                "aucun agrégat gelé touché.", EXIT_CLEAN)
    lines = ["VERDICT : FROZEN WRITE -- le diff écrit dans un agrégat gelé :"]
    for path in hits:
        lines.append(f"  {path}")
        lines.append(f"    -> deposer les entrees dans {FROZEN_AGGREGATES[path]} "
                     "a la place (les organes lisent l'union gele + fragments)")
    lines.append("Les agrégats sont gelés sur main (#30822, voie 1, arbitrage c0274).")
    return "\n".join(lines), EXIT_FROZEN_WRITE


# ---------------------------------------------------------------------------
# Exception du deplacement de cle atteste (reco (a) de #31546)
# ---------------------------------------------------------------------------

def show_at(rev: str, path: str, repo: Path,
            runner: Runner = run_subprocess) -> str | None:
    """Contenu de ``path`` a la rev ``rev`` (``git show rev:path``), ou ``None``."""
    rc, out, _ = runner(["git", "-C", str(repo), "show", f"{rev}:{path}"], timeout=60.0)
    return out if rc == 0 else None


def common_bases(base: str, head: str, repo: Path,
                 runner: Runner = run_subprocess) -> list[str] | None:
    """Points de divergence de ``base`` et ``head`` (``git merge-base --all``).

    Le diff est borne a ``base...head`` ; la version de reference d'un agregat
    gele doit l'etre aussi. Lue a la pointe de ``base``, elle contient les
    renommages fusionnes depuis l'ouverture de la PR, et le deplacement atteste
    de la PR devient indemontrable (faux rouge mesure sur #33726 et #33413 a la
    fusion de #32580).

    Rend la liste des points de divergence -- plusieurs quand l'historique
    croise deux fusions -- ou ``None`` si git n'en rend aucun. Aucun repli sur
    ``base`` : une reference qui ne peut pas etre etablie se dit, elle ne se
    substitue pas en silence (:func:`verdict` refuse alors de conclure).
    """
    rc, out, _ = runner(["git", "-C", str(repo), "merge-base", "--all", base, head],
                        timeout=60.0)
    if rc != 0:
        return None
    found = [line.strip() for line in out.splitlines() if line.strip()]
    return found or None


def divergence(base: str, head: str, repo: Path,
               runner: Runner = run_subprocess) -> tuple[str | None, str]:
    """ ``(reference, message)`` : le point de divergence de ``base`` et ``head``
    et la ligne qui le nomme dans le verdict.

    ``reference`` est ``None`` quand la reference ne peut pas etre etablie et
    ``message`` dit pourquoi : git n'a rendu aucun point de divergence, ou il en
    a rendu plusieurs et la garde n'en choisit aucun.
    """
    bases = common_bases(base, head, repo, runner)
    if bases is None:
        return None, (f"point de divergence illisible : git merge-base --all n'a "
                      f"rien rendu pour {base} et {head}")
    if len(bases) > 1:
        return None, (f"{len(bases)} points de divergence entre {base} et {head} "
                      f"({', '.join(bases)}) : la garde n'en choisit pas -- "
                      "fusionner la base dans la PR, ou la rebaser, pour n'en "
                      "garder qu'un")
    return (bases[0],
            f"reference de la preuve : {bases[0]} "
            f"(point de divergence de {base} et {head})")


def _is_ledger_file(rel: str) -> bool:
    """True si ``rel`` est une entree du registre des renommages (``.tsv`` sous
    ``rename-ledger.d/``)."""
    return LEDGER_DIR in rel and rel.endswith(".tsv")


def _ledger_pairs(text: str) -> set[tuple[str, str]]:
    """Paires ``(ancien, nouveau)`` d'un fichier de registre TSV
    (``ancien<TAB>nouveau<TAB>date<TAB>lane``)."""
    pairs: set[tuple[str, str]] = set()
    for line in text.splitlines():
        cols = line.split("\t")
        if len(cols) >= 2 and cols[0].strip() and cols[1].strip():
            pairs.add((cols[0].strip(), cols[1].strip()))
    return pairs


def renamed_pairs(base: str, head: str, repo: Path, changed: Sequence[str],
                  runner: Runner = run_subprocess) -> set[tuple[str, str]]:
    """Paires ``(ancien, nouveau)`` de renommage ATTESTEES par le diff.

    Union de deux sources (l'une suffit pour attester un deplacement) :
      - la detection de renommage de git (``diff -M --name-status``, entrees R) ;
      - le registre des renommages de la PR (les fichiers ``rename-ledger.d/*.tsv``
        presents dans le diff, lus a leur tete).
    C'est cette attestation qui distingue un deplacement de cle (le chemin d'un
    carnet renomme, reecrit dans l'agregat gele) d'une ecriture libre.
    """
    pairs: set[tuple[str, str]] = set()
    rc, out, _ = runner(
        ["git", "-c", "core.quotePath=false", "-C", str(repo),
         "diff", "-M", "--name-status", f"{base}...{head}"],
        timeout=120.0,
    )
    if rc == 0:
        for line in out.splitlines():
            cols = line.split("\t")
            if len(cols) >= 3 and cols[0].startswith("R"):
                pairs.add((cols[1], cols[2]))
    for rel in changed:
        if _is_ledger_file(rel):
            text = show_at(head, rel, repo, runner)
            if text:
                pairs |= _ledger_pairs(text)
    return pairs


def deleted_paths(base: str, head: str, repo: Path,
                  runner: Runner = run_subprocess) -> set[str] | None:
    """Chemins SUPPRIMES par le diff ``base...head`` (merge-base, entrees D).

    Rend ``None`` quand git n'a pas pu calculer le diff -- jamais un ensemble
    vide sur une sortie inattendue : un vide fabriqué excuserait une
    suppression de cle non attestée.
    """
    rc, out, _ = runner(
        ["git", "-c", "core.quotePath=false", "-C", str(repo),
         "diff", "-M", "--name-status", f"{base}...{head}"],
        timeout=120.0,
    )
    if rc != 0:
        return None
    deleted: set[str] = set()
    for line in out.splitlines():
        cols = line.split("\t")
        if len(cols) >= 2 and cols[0] == "D":
            deleted.add(cols[1])
    return deleted


class _DuplicateNew(Exception):
    """Deux anciens distincts attestés vers un même nouveau : le registre
    est contradictoire (un chemin ne peut pas hériter de deux origines) --
    en garder un seul masquerait l'autre, et le choix dépendrait de
    l'ordre d'itération du ``set`` d'attestations."""


def attested_new_to_old(attested: set[tuple[str, str]]) -> dict[str, str]:
    """Table ``nouveau -> ancien`` des renommages attestés, sous les deux
    FORMES de chemin dont un agregat gele designe un carnet.

    - COMPLETE : chemin depuis la racine du depot (cles de
      ``pedagogy_density_baseline.json``) ;
    - RELATIVE : chemin depuis la racine des carnets (entrees de
      ``baseline_nb_nav_coverage.json``), derivee d'une paire attestee dont
      les deux cotes sont sous cette racine.

    Une chaine dont le nouveau nom ne correspond a aucun renommage atteste
    n'est jamais remappee.

    Un nouveau attesté par deux anciens distincts n'est pas forcement
    contradictoire : un déplacement fait en deux temps (renommage puis
    déménagement, ou l'inverse) atteste la chaine ``racine -> intermédiaire
    -> nouveau`` -- l'ancien retenu est alors la racine, l'ancien qui
    n'est le nouveau d'aucune autre paire. Deux racines distinctes vers
    un même nouveau restent contradictoires : :class:`_DuplicateNew` est
    levée, en forme complète ou en forme relative -- le cas symétrique
    de :class:`_InversionAmbigue`, refuse au lieu d'un choix arbitraire
    (l'ordre d'un ``set`` change d'un processus à l'autre).
    """
    def _racines(cle: str, par_nouveau: dict[str, set[str]],
                 vu: frozenset[str]) -> set[str]:
        """Les anciens racines de ``cle`` : on remonte, par tous les
        anciens qui sont eux-mêmes des nouveaux attestés, jusqu'aux
        anciens qui n'en sont le nouveau d'aucune paire. Une boucle
        rend la chaine indécidable : _DuplicateNew."""
        if cle in vu:
            raise _DuplicateNew(cle)
        candidats = par_nouveau.get(cle)
        if not candidats:
            return {cle}
        racines: set[str] = set()
        for candidat in candidats:
            racines |= _racines(candidat, par_nouveau, vu | {cle})
        return racines

    def _racine(cle: str, par_nouveau: dict[str, set[str]]) -> str:
        racines = _racines(cle, par_nouveau, frozenset())
        if len(racines) != 1:
            raise _DuplicateNew(cle)
        return next(iter(racines))

    par_nouveau: dict[str, set[str]] = {}
    for old, new in attested:
        par_nouveau.setdefault(new, set()).add(old)
    new_to_old = {new: _racine(new, par_nouveau) for new in par_nouveau}
    par_nouveau_rel: dict[str, set[str]] = {}
    for old, new in attested:
        if old.startswith(NOTEBOOKS_ROOT) and new.startswith(NOTEBOOKS_ROOT):
            par_nouveau_rel.setdefault(new[len(NOTEBOOKS_ROOT):], set()).add(
                old[len(NOTEBOOKS_ROOT):])
    for rel_new in par_nouveau_rel:
        choisi = _racine(rel_new, par_nouveau_rel)
        if new_to_old.setdefault(rel_new, choisi) != choisi:
            raise _DuplicateNew(rel_new)
    return new_to_old


class _InversionAmbigue(Exception):
    """Deux cles distinctes de la tete retombent sur la meme cle ancienne :
    la preuve par inversion est impossible -- en garder une seule masquerait
    l'autre, et une cle AJOUTEE passerait pour un deplacement."""


def _reverse_renames(node, new_to_old: dict[str, str]):
    """Reecurse la structure JSON et reecrit chaque chemin qui est le COTE
    NOUVEAU d'un renommage atteste par son COTE ANCIEN -- dans les cles des
    dictionnaires, les elements des listes et les valeurs scalaires.

    Leve :class:`_InversionAmbigue` si deux cles distinctes retombent sur la
    meme cle ancienne.
    """
    if isinstance(node, dict):
        out: dict = {}
        for k, v in node.items():
            old_k = new_to_old.get(k, k) if isinstance(k, str) else k
            if old_k in out:
                raise _InversionAmbigue(old_k)
            out[old_k] = _reverse_renames(v, new_to_old)
        return out
    if isinstance(node, list):
        return [_reverse_renames(v, new_to_old) for v in node]
    if isinstance(node, str):
        return new_to_old.get(node, node)
    return node


def _est_carte_de_dossiers(carte) -> bool:
    """True si ``carte`` est une carte ``dossier -> [carnets]`` bien formee :
    chaque entree est une chaine directement sous sa cle -- la forme qu'ecrit
    ``check_notebook_nav_coverage.py`` (entrees relatives a la racine des
    carnets)."""
    return isinstance(carte, dict) and all(
        isinstance(carnets, list)
        and all(isinstance(c, str) and c.rpartition("/")[0] == dossier
                for c in carnets)
        for dossier, carnets in carte.items()
    )


def _regroupe_par_dossier(carte: dict) -> dict[str, list[str]]:
    """Forme canonique d'une carte de dossiers : chaque entree rangee sous son
    propre dossier, listes triees -- la cle n'y apporte rien que les entrees
    ne disent deja."""
    groupes: dict[str, list[str]] = {}
    for carnets in carte.values():
        for c in carnets:
            groupes.setdefault(c.rpartition("/")[0], []).append(c)
    return {dossier: sorted(c) for dossier, c in groupes.items()}


def _retablit_la_base(head_obj, base_obj, new_to_old: dict[str, str]) -> bool:
    """True si la version de tete, chaque nouveau chemin atteste remplace par
    son ancien, redonne EXACTEMENT la version de base.

    La preuve par inversion suffit partout, sauf pour une carte de dossiers
    dont la CLE a bouge (deplacement de dossier, fusion de deux dossiers) :
    la cle n'est pas un chemin de carnet atteste, mais la carte bien formee
    se lit par ses entrees -- on compare alors les entrees rangees sous leur
    dossier. Une carte mal formee d'un cote comme de l'autre n'a pas droit a
    cette preuve : l'inversion stricte seule tranche.
    """
    try:
        if _reverse_renames(head_obj, new_to_old) == base_obj:
            return True
    except _InversionAmbigue:
        return False
    if not (isinstance(base_obj, dict) and isinstance(head_obj, dict)):
        return False
    # Une carte de dossiers bien formee des deux cotes se lit par ses entrees ;
    # tout le reste de l'objet (y compris ses cles) reste soumis a l'inversion
    # stricte.
    for cle, carte_base in base_obj.items():
        carte_head = head_obj.get(cle)
        if _est_carte_de_dossiers(carte_base) and _est_carte_de_dossiers(carte_head):
            cles_ok = ({new_to_old.get(k, k) for k in head_obj} == set(base_obj))
            reste_ok = all(_reverse_renames(head_obj.get(k), new_to_old) == v
                           for k, v in base_obj.items() if k != cle)
            inversee = _reverse_renames(carte_head, new_to_old)
            return (cles_ok and reste_ok
                    and _regroupe_par_dossier(inversee)
                    == _regroupe_par_dossier(carte_base))
    return False


def is_pure_rename_move(base: str, head: str, repo: Path, path: str,
                        attested: set[tuple[str, str]],
                        runner: Runner = run_subprocess) -> bool:
    """True si l'ecris de l'agregat gele ``path`` se reduce a des deplacements
    de cle attestés.

    Preuve par inversion : on reecrit dans la version ``head`` chaque nouveau
    chemin atteste par son ancien ; si le resultat est EXACTEMENT la version
    ``base`` (egalite des structures JSON), l'ecris n'a ni ajoute d'entree ni
    modifie de valeur -- c'est un deplacement pur. Une carte ``dossier ->
    carnets`` bien formee des deux cotes se prouve par ses entrees quand sa
    cle a bouge (:func:`_retablit_la_base`). L'absence d'attestation, un
    fichier illisible, un JSON invalide ou une inversion ambigue (deux cles
    distinctes qui retombent sur la meme ancienne) n'excuse jamais.
    """
    if not attested:
        return False
    base_text = show_at(base, path, repo, runner)
    head_text = show_at(head, path, repo, runner)
    if base_text is None or head_text is None:
        return False
    try:
        base_obj = json.loads(base_text)
        head_obj = json.loads(head_text)
    except json.JSONDecodeError:
        return False
    try:
        table = attested_new_to_old(attested)
    except _DuplicateNew:
        return False
    return _retablit_la_base(head_obj, base_obj, table)


def _drop_deleted(node, deleted_forms: set[str]) -> tuple[object, int]:
    """Reecrit ``node`` en retirant chaque cle / element de liste dont le
    chemin est dans ``deleted_forms`` (formes complete et relative).

    Rend ``(resultat, nombre de chemins retires)`` ; les scalaires non
    retires sont rendus tels quels.
    """
    if isinstance(node, dict):
        out: dict = {}
        n = 0
        for k, v in node.items():
            if isinstance(k, str) and k in deleted_forms:
                n += 1
                continue
            new_v, sub = _drop_deleted(v, deleted_forms)
            out[k] = new_v
            n += sub
        return out, n
    if isinstance(node, list):
        out_list: list = []
        n = 0
        for item in node:
            if isinstance(item, str) and item in deleted_forms:
                n += 1
                continue
            new_item, sub = _drop_deleted(item, deleted_forms)
            out_list.append(new_item)
            n += sub
        return out_list, n
    return node, 0


def is_pure_move_or_deletion(base: str, head: str, repo: Path, path: str,
                             attested: set[tuple[str, str]],
                             deleted: set[str] | None,
                             runner: Runner = run_subprocess) -> bool:
    """True si l'ecris de l'agregat gele ``path`` se reduce a des
    deplacements de cle attestés ET/OU a des suppressions de cle dont le
    chemin a ete SUPPRIME par le diff.

    Preuve par inversion composee : on retire de la version ``base`` chaque
    chemin supprime par le diff (formes complete et relative), puis on
    remappe les nouveaux chemins attestés de la version ``head`` par leurs
    anciens ; si le resultat est EXACTEMENT la base epuree, l'ecris n'a ni
    ajoute d'entree ni modifie de valeur -- c'est un deplacement et/ou une
    suppression pure. Un ensemble de suppressions illisible (``None``) ou
    vide n'excuse jamais ; le ``count`` d'une baseline ``notebooks`` est
    recalcule uniquement quand au moins une cle a ete retitee.
    """
    if not deleted:
        return False
    base_text = show_at(base, path, repo, runner)
    head_text = show_at(head, path, repo, runner)
    if base_text is None or head_text is None:
        return False
    try:
        base_obj = json.loads(base_text)
        head_obj = json.loads(head_text)
    except json.JSONDecodeError:
        return False
    try:
        table = attested_new_to_old(attested)
    except _DuplicateNew:
        return False
    forms = set(deleted)
    for d in deleted:
        if d.startswith(NOTEBOOKS_ROOT):
            forms.add(d[len(NOTEBOOKS_ROOT):])
    try:
        epuree, n_dropped = _drop_deleted(base_obj, forms)
    except RecursionError:
        return False
    if not n_dropped:
        return False
    if isinstance(epuree, dict) and isinstance(epuree.get("notebooks"), dict):
        if "count" in epuree:
            epuree = dict(epuree)
            epuree["count"] = len(epuree["notebooks"])
    return _retablit_la_base(head_obj, epuree, table)


def is_canonical_resort(base: str, head: str, repo: Path, path: str,
                        runner: Runner = run_subprocess) -> bool:
    """True si l'ecris de ``path`` ne fait que TRIER la carte ``notebooks``.

    Contenu egal des deux cotes, aucune cle repetee dans la version ``head``
    et cles de la carte triees : ni entree ajoutee, ni valeur modifiee. Un
    agregat sans carte ``notebooks``, un fichier illisible ou un ordre encore
    faux n'excuse jamais.
    """
    base_text = show_at(base, path, repo, runner)
    head_text = show_at(head, path, repo, runner)
    if base_text is None or head_text is None:
        return False

    def sans_doublon(pairs: list[tuple[str, object]]) -> dict:
        if len({k for k, _v in pairs}) != len(pairs):
            raise ValueError("cle repetee")
        return dict(pairs)

    try:
        head_obj = json.loads(head_text, object_pairs_hook=sans_doublon)
        base_obj = json.loads(base_text)
    except ValueError:  # JSONDecodeError en derive
        return False
    carte = head_obj.get("notebooks") if isinstance(head_obj, dict) else None
    return (isinstance(carte, dict) and head_obj == base_obj
            and list(carte) == sorted(carte))


def verdict(base: str, head: str, repo: Path,
            runner: Runner = run_subprocess) -> tuple[str, int]:
    """Verdict complet borne au diff, avec l'exception du deplacement atteste.

    Remplace l'appel inline ``report(changed)`` du chemin ``--base`` : un ecris
    d'agregat gele qui se reduce a des deplacements de cle attestés ne rend pas
    rouge ; tout le reste reste rouge.
    """
    changed = changed_files(base, head, repo, runner)
    if changed is None:
        return (f"VERDICT : UNREADABLE -- git n'a pas rendu de diff "
                f"({base}...{head}).", EXIT_UNREADABLE)
    hits = offending(changed)
    if not hits:
        return (f"VERDICT : CLEAN -- {len(changed)} fichier(s) dans le diff, "
                "aucun agrégat gelé touché.", EXIT_CLEAN)
    attested = renamed_pairs(base, head, repo, changed, runner)
    ref, trace = divergence(base, head, repo, runner)
    if ref is None:
        return (f"VERDICT : UNREADABLE -- {trace} ; la preuve par inversion "
                "n'est pas tentee, aucun repli sur la pointe de la base.",
                EXIT_UNREADABLE)
    deleted = deleted_paths(ref, head, repo, runner)
    if deleted is None:
        return (f"VERDICT : UNREADABLE -- git n'a pas rendu les suppressions "
                "du diff ; la preuve par inversion n'est pas tentee, aucun "
                "repli sur la pointe de la base.", EXIT_UNREADABLE)
    excused = [p for p in hits if is_pure_rename_move(ref, head, repo, p, attested, runner)
               or is_pure_move_or_deletion(ref, head, repo, p, attested, deleted, runner)
               or is_canonical_resort(ref, head, repo, p, runner)]
    real = [p for p in hits if p not in excused]
    if real:
        lines = ["VERDICT : FROZEN WRITE -- le diff écrit dans un agrégat gelé :"]
        for path in real:
            lines.append(f"  {path}")
            lines.append(f"    -> deposer les entrees dans {FROZEN_AGGREGATES[path]} "
                         "a la place (les organes lisent l'union gele + fragments)")
        lines.append("Les agrégats sont gelés sur main (#30822, voie 1, arbitrage c0274).")
        if excused:
            lines.append("Excusé(s) comme deplacement de cle atteste ou suppression "
                         "de cle d'un fichier supprime : " + ", ".join(excused))
        lines.append(trace + ".")
        return "\n".join(lines), EXIT_FROZEN_WRITE
    return (f"VERDICT : CLEAN -- {len(changed)} fichier(s) dans le diff, "
            f"{len(excused)} ecriture(s) d'agregat gelé excusée(s) comme "
            f"deplacement de cle atteste (renommage) ou suppression de cle "
            f"d'un fichier supprime, ou retri sans changement de contenu ; "
            f"{trace}.", EXIT_CLEAN)


def self_test() -> int:
    """Controles positif + negatif : le temoin prouve qu'il tire."""
    failures: list[str] = []
    # Controle positif : chaque fichier gele, seul dans le diff, rend rouge.
    for path in FROZEN_AGGREGATES:
        got = offending([path])
        if got != [path]:
            failures.append(f"positif : {path} -> {got} (attendu [{path}])")
    # Controles negatifs : fragments seuls (le chemin sanctionne), vide,
    # etranger -- tous verts.
    fragments = [f"{d}2026-12-11-branche.json" for d in FROZEN_AGGREGATES.values()]
    for label, sample in (
        ("fragments seuls", fragments),
        ("diff vide", []),
        ("sans rapport", ["README.md", "MyIA.AI.Notebooks/Foo.ipynb"]),
    ):
        if offending(sample) != []:
            failures.append(f"negatif : {label} -> {offending(sample)} (attendu [])")
    # Le rapport d'un hit nomme le dossier de fragments de remplacement.
    text, rc = report(["scripts/tests/baseline_nb_nav_coverage.json", "x.md"])
    if rc != EXIT_FROZEN_WRITE:
        failures.append(f"rapport : rc {rc} (attendu {EXIT_FROZEN_WRITE})")
    elif "baseline_nb_nav_coverage.d/" not in text:
        failures.append("rapport : le dossier de fragments n'est pas nomme")
    # Exception du deplacement atteste (partie PURE) : la table nouveau ->
    # ancien porte les deux formes de chemin d'un deplacement sous la racine
    # des carnets -- chemin depot-relatif et chemin relatif a cette racine --
    # et rien d'autre. Sans la forme relative, l'entree de la baseline de
    # navigation n'est jamais remappee (faux positif mesure sur #31902).
    ancien = f"{NOTEBOOKS_ROOT}Foo/Foo-01-Python.ipynb"
    nouveau = f"{NOTEBOOKS_ROOT}Foo/Foo-01.ipynb"
    table = attested_new_to_old({(ancien, nouveau)})
    for forme, attendu in ((nouveau, ancien),
                           (nouveau[len(NOTEBOOKS_ROOT):],
                            ancien[len(NOTEBOOKS_ROOT):])):
        if table.get(forme) != attendu:
            failures.append(f"deplacement atteste : {forme} -> "
                            f"{table.get(forme)} (attendu {attendu})")
    hors_attestation = nouveau.replace("Foo/", "Hors/Foo/", 1)
    if table.get(hors_attestation) or table.get(hors_attestation[len(NOTEBOOKS_ROOT):]):
        failures.append("deplacement atteste : un chemin non atteste est remappe")
    deplace = attested_new_to_old(
        {(f"{NOTEBOOKS_ROOT}Foo/Foo-01.ipynb", f"{NOTEBOOKS_ROOT}Bar/Foo-01.ipynb")})
    carte_base = {"deficit": {"Foo": ["Foo/Foo-01.ipynb"]}}
    if not _retablit_la_base({"deficit": {"Bar": ["Bar/Foo-01.ipynb"]}},
                             carte_base, deplace):
        failures.append("carte de dossiers : un dossier deplace n'est pas excuse")
    if _retablit_la_base({"deficit": {"Foo": ["Foo/Foo-01.ipynb"],
                                      "Bar": ["Bar/Foo-01.ipynb"]}},
                         carte_base, deplace):
        failures.append("carte de dossiers : une entree ajoutee est excusée")
    # Deux cles distinctes qui retombent sur le meme ancien : la preuve echoue.
    try:
        _reverse_renames({"Bar": [], "Foo": []}, {"Bar": "Foo"})
    except _InversionAmbigue:
        pass
    else:
        failures.append("inversion : une collision de cles ne fait pas echouer la preuve")
    # Deux anciens distincts attestes vers le meme nouveau : la table refuse
    # au lieu de garder un des deux selon l'ordre du set (forme complete,
    # puis forme relative).
    for paires in (
        {("Foo/ancien.ipynb", "Foo/nouveau.ipynb"),
         ("Bar/ancien.ipynb", "Foo/nouveau.ipynb")},
        {(f"{NOTEBOOKS_ROOT}Foo/ancien.ipynb", f"{NOTEBOOKS_ROOT}Foo/nouveau.ipynb"),
         (f"{NOTEBOOKS_ROOT}Bar/ancien.ipynb", f"{NOTEBOOKS_ROOT}Foo/nouveau.ipynb")},
    ):
        try:
            attested_new_to_old(paires)
        except _DuplicateNew:
            pass
        else:
            failures.append(f"doublon nouveau : {paires} n'est pas refuse")
    # Suppression de cle : _drop_deleted retire la cle du fichier supprime
    # (formes complete et relative) et laisse le reste intact.
    dropped, n = _drop_deleted(
        {"notebooks": {"A.ipynb": 1.0, "B.ipynb": 2.0}, "count": 2},
        {"B.ipynb", "B.ipynb".replace("B", "B")})
    if dropped != {"notebooks": {"A.ipynb": 1.0}, "count": 2} or n != 1:
        failures.append(f"suppression de cle : {dropped} (n={n})")
    dropped_rel, n_rel = _drop_deleted(
        {"deficit": {"Foo": ["Foo/Bar.ipynb", "Foo/Garder.ipynb"]}},
        {f"{NOTEBOOKS_ROOT}Foo/Bar.ipynb", "Foo/Bar.ipynb"})
    if dropped_rel != {"deficit": {"Foo": ["Foo/Garder.ipynb"]}} or n_rel != 1:
        failures.append(f"suppression de cle relative : {dropped_rel} (n={n_rel})")
    if failures:
        print("self-test: ECHEC")
        for line in failures:
            print(f"  {line}")
        return EXIT_FROZEN_WRITE
    print("self-test: OK -- controle positif (3 geles -> rouge), negatifs "
          "(fragments/vide/etranger -> vert), deplacement atteste "
          "(chemin complet, chemin relatif, carte de dossiers ; collision -> echec) "
          "et suppression de cle atteste par le diff verifies.")
    return EXIT_CLEAN


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--base", help="rev de base du diff (ex: origin/main)")
    parser.add_argument("--head", default="HEAD", help="rev de tete (defaut: HEAD)")
    parser.add_argument("--self-test", action="store_true",
                        help="controles positif + negatif, sans depot")
    args = parser.parse_args(argv)
    if args.self_test:
        return self_test()
    if not args.base:
        parser.error("--base requis (hors --self-test)")
    text, rc = verdict(args.base, args.head, REPO_ROOT)
    if rc == EXIT_UNREADABLE:
        print(text, file=sys.stderr)
    else:
        print(text)
    return rc


if __name__ == "__main__":
    sys.exit(main())
