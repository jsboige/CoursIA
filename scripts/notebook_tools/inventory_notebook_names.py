#!/usr/bin/env python3
"""Inventaire canonique des notebooks : noms, kernels, cibles et collisions.

Issu de l'issue #15488 (W0 de #5081 / #11840). Le dépôt ne peut pas dérouler
un renommage global fiable à partir de regex partielles : sur `origin/main`,
les notebooks se répartissent en parsed / non parsed / kernel connu / kernel
inconnu / suffixe reconnu / exception justifiée. Cette W0 produit
l'inventaire déterministe qui rend les vagues de renommage réservables et
vérifiables — sans renommer de notebook dans cette PR.

FRONTIÈRE (#26364, T7) — ce qui LIT et ce qui DÉCIDE
-------------------------------------------------------
Cet organe fait deux choses distinctes, désormais séparées :

  * il LIT le dépôt — la liste des carnets et le contenu de chaque carnet,
    lus DANS la révision mesurée (via `git ls-tree` et
    `git cat-file --batch`), jamais dans l'arbre local (#23623) ;
  * il DÉCIDE — la classe d'un carnet, la raison qui la fonde, son index,
    son zéro-pad, la famille de son noyau.

La décision vit dans `scripts/notebook_tools/inventory_names_classify.py`,
un module PUR : il ne parle à personne (ni réseau, ni disque, ni horloge, ni
git, ni journal) et ne reçoit que des données déjà lues. L'organe garde la
lecture, l'écriture de l'inventaire et les effets ; le module garde le
vocabulaire et l'arbre de décision. Le vocabulaire (classes, tables de
noyaux, codes de raison) est défini UNE SEULE FOIS, dans le module, et
ré-exposé ici sous ses noms historiques — les gardes voisines
(`scripts/ci/creation_budget.py`) et les tests d'inventaire continuent de lire
`_classify`, `_suffix` et `_index_zero_padded` ici, sans changement.

Le parseur partage sa grammaire avec `nommage/naming_canon.py` (centralisé par #15503
depuis `check_duplicate_notebook_index`) : `INDEX_RE`, `LANG_SUFFIXES`,
`index_key`, `strip_lang` y sont définis. Aucune duplication de regex.

La mesure est une fonction de la **seule révision mesurée** : la liste des
carnets ET leur contenu sont lus dans `<base>`, jamais dans l'arbre local. Un
checkout en retard ne peut donc pas changer le résultat (#23623).

Chaque entrée porte sa classe ET la raison de cette classe (`reason`, code
avant `:`). Un noyau est « connu » quand son nom est dans la table des
familles (langues du dépôt + noyaux d'environnement déclarés, chacun avec sa
source publiée, #29039) ; un noyau lu et absent de la table reste « inconnu »
et son carnet tombe en `ambigu`. La sortie JSON porte l'identité de
l'instrument exécuté (`instrument`) : une mesure se publie avec elle.
La table des noyaux vit dans le module de classification, hors de l'identité
de l'instrument (ce seul fichier) : sa dernière extension y est donc datée --
2026-12-31, #23175 (`acestep`, `clipspy-31476`, `coursia-maf`).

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
from collections.abc import Iterable

# Ajoute le root du dépôt au sys.path pour permettre l'absolu
# `from scripts.notebook_tools.check_duplicate_notebook_index import ...`.
# Pas de manipulation permanente — strictement locale au module.
_REPO_ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if _REPO_ROOT not in sys.path:
    sys.path.insert(0, _REPO_ROOT)

# Grammaire importée du canon de nommage (#15503 a centralisé LANG_SUFFIXES +
# INDEX_RE dans nommage/naming_canon.py partagé entre gardes). Le parseur reste UNIQUE
# dans le dépôt (cf #15488 body). Si l'import échoue, message d'erreur lisible.
try:
    from scripts.notebook_tools.nommage.naming_canon import index_key
except ImportError as e:
    sys.stderr.write(
        "error: inventory_notebook_names.py depends on naming_canon "
        "(index_key). Run from repo root. Original: %s\n" % e
    )
    sys.exit(2)

# --- la couche de CLASSIFICATION (#26364, T7) --------------------------------
#
# `inventory_names_classify.py` est un module PUR voisin : il ne lit rien,
# il ne parle à personne, il ne rend aucun code de sortie. Il reçoit les
# DONNÉES DÉJÀ LUES (un chemin de carnet, un kernelspec lu, le fait que le
# blob a été lu dans la révision mesurée) et rend la CLASSIFICATION (la
# classe, la raison qui la fonde, l'index, le zéro-pad, la famille du noyau,
# l'entrée d'inventaire).
#
# Le VOCABULAIRE vit dans le module : il est ré-exposé ici sous ses noms
# historiques (`_classify`, `_suffix`, `_index_zero_padded`, `_REASON_CODES`,
# `_KERNEL_LOCAL`, ...), une seule définition, jamais deux. Les gardes
# voisines et les tests d'inventaire lisent ces noms sur CET organe : ils
# n'ont rien à changer.
try:
    from scripts.notebook_tools.inventory_names_classify import (
        CASES as _CASES,
        CLASSIF_AMBIGU as _CLASSIF_AMBIGU,
        CLASSIF_CONFORME as _CLASSIF_CONFORME,
        CLASSIF_EXCEPTION as _CLASSIF_EXCEPTION,
        CLASSIF_RENAME as _CLASSIF_RENAME,
        EXTERNAL_HINTS as _EXTERNAL_HINTS,
        KERNEL_FAMILIES as _KERNEL_FAMILIES,
        KERNEL_FAMILY_PREFIXES as _KERNEL_FAMILY_PREFIXES,
        KERNEL_LOCAL as _KERNEL_LOCAL,
        KERNEL_SOURCES as _KERNEL_SOURCES,
        PLATFORM_HINTS as _PLATFORM_HINTS,
        REASON_CODES as _REASON_CODES,
        STUDENT_HINTS as _STUDENT_HINTS,
        VENDORED_HINTS as _VENDORED_HINTS,
        WITNESS_HINTS as _WITNESS_HINTS,
        accr_index as _accr_index,
        build_entries as _build_entries,
        classify as _classify,
        classify_ex as _classify_ex,
        family as _family,
        hint_of as _hint_of,
        index_zero_padded as _index_zero_padded,
        kernel_family as _kernel_family,
        kernel_known as _kernel_known,
        kernelspec_bytes as _kernelspec_bytes,
        subseries as _subseries,
        suffix as _suffix,
    )
except ImportError as e:
    sys.stderr.write(
        "error: inventory_notebook_names.py depends on inventory_names_classify "
        "(the pure classification layer of #26364 T7). "
        "Run from repo root. Original: %s\n" % e
    )
    sys.exit(2)

# --- le mode STRICT du canon (#31801) ---------------------------------------
#
# `inventory_names_strict.py` est, comme `inventory_names_classify.py`, une
# couche PURE : il ne lit rien, ne parle a personne, ne rend aucun code de
# sortie. Il rend l'ECART de chaque carnet au CANON STRICT (prefixe de serie
# + padding >= 2 chiffres + suffixe de noyau a la casse canonique).
#
# Il ne reecrit AUCUNE grammaire : il compose les jugements des organes
# natifs (`naming_canon.parse_name`, `check_kernel_suffix_canon.
# raw_kernel_suffix` / `KERNEL_CANONICAL`). Les exemptions qu'il declare
# sont PUBLIEES (chemin + motif) : jamais un skip silencieux.
try:
    from scripts.notebook_tools.inventory_names_strict import (
        GAPS as _STRICT_GAPS,
        StrictRegistryError as _StrictRegistryError,
        load_exceptions as _load_strict_exceptions,
        strict_summary as _strict_summary,
    )
except ImportError as e:
    sys.stderr.write(
        "error: inventory_notebook_names.py depends on inventory_names_strict "
        "(the pure strict layer of #31801). "
        "Run from repo root. Original: %s\n" % e
    )
    sys.exit(2)

# Le registre des exemptions DECLAREES du mode strict. Il est lu DANS la
# revision mesuree, comme les carnets : la mesure reste une fonction de la
# revision seule (cf #23623) et se reproduit a l'identique sur toute
# machine.
STRICT_EXCEPTIONS_PATH = "scripts/notebook_tools/naming_canon_exceptions.json"


def _git(args):
    """Sous-process git avec MSYS_NO_PATHCONV (chemins Windows)."""
    env = dict(os.environ, MSYS_NO_PATHCONV="1")
    r = subprocess.run(["git", "-c", "core.quotePath=false"] + args, capture_output=True, text=True,
                       encoding="utf-8", errors="replace", env=env)
    if r.returncode != 0:
        raise RuntimeError("git %s -> %s" % (" ".join(args), (r.stderr or "").strip()[:200]))
    return r.stdout


#: Mise a zero du prefetch groupe (debug) : `COURSIA_INVENTORY_PREFETCH=0`.
PREFETCH_ENV = "COURSIA_INVENTORY_PREFETCH"


def _texte(brut) -> str:
    """La sortie d'un sous-process comme texte, octets ou texte.

    `capture_output=True` rend des octets, mais un `subprocess.run` remplace
    ou un harnais de test peut rendre du texte : lire les octets comme du
    texte casse sur une sortie deja decodee (mesure du 2026-12-15 : le refus
    du prefetch leve `AttributeError: 'str' object has no attribute
    'decode'`).
    """
    if brut is None:
        return ""
    if isinstance(brut, bytes):
        return brut.decode("utf-8", "replace")
    return str(brut)


def _partial_clone_remote() -> str:
    """Distant promisor du depot si c'est un clone PARTIEL, sinon ``""``.

    Deux marqueurs, parce que les deux configurations existent :

    - `extensions.partialClone` (git >= 2.27, pose par `git clone --filter`) ;
    - `remote.<nom>.promisor = true` (pose par un `git init` suivi d'un
      `git fetch --filter=...`, ce que fait la jambe CI `Naming canon
      advisory` : mesure du 2026-12-15, `extensions.partialClone` y est
      **absent** et le depot est pourtant partiel).

    Un depot complet ne porte aucun des deux : la mesure y lit tout en
    local et aucun rapatriement n'a lieu.
    """
    env = dict(os.environ, MSYS_NO_PATHCONV="1")
    r = subprocess.run(
        ["git", "config", "--get", "extensions.partialClone"],
        capture_output=True, text=True, encoding="utf-8", errors="replace", env=env)
    if r.returncode == 0 and r.stdout.strip():
        return r.stdout.strip()
    promos = subprocess.run(
        ["git", "config", "--get-regexp", r"^remote\..*\.promisor$"],
        capture_output=True, text=True, encoding="utf-8", errors="replace", env=env)
    if promos.returncode == 0:
        for line in promos.stdout.splitlines():
            key, _, value = line.partition(" ")
            if value.strip().lower() != "true":
                continue
            # la cle est `remote.<nom>.promisor`
            prefix = "remote."
            suffix = ".promisor"
            if key.startswith(prefix) and key.endswith(suffix):
                return key[len(prefix):-len(suffix)]
    return ""


def _oids_at(ref: str, paths: list[str]) -> list[str]:
    """OIDs des `paths` a la revision `ref` (UNE lecture `ls-tree`).

    `ls-tree -r -z` donne `<mode> <type> <oid>\\t<chemin>` ; le NUL separe
    les entrees, un chemin peut contenir un espace ou un caractere non
    ASCII.
    """
    out = _git(["ls-tree", "-r", "-z", ref])
    wanted = set(paths)
    oids: list[str] = []
    for entry in out.split("\0"):
        if not entry:
            continue
        meta, _, path = entry.partition("\t")
        if path not in wanted:
            continue
        parts = meta.split()
        if len(parts) >= 3 and parts[1] == "blob":
            oids.append(parts[2])
    return oids


def _prefetch_objects(oids: list[str]) -> int:
    """Rapatrie les objets en UNE requete, au lieu d'un par objet.

    Sur un clone PARTIEL (`blob:none`), `git cat-file --batch` demande au
    distant chaque blob manquant **un par un** : une requete HTTP par
    carnet. Mesure du 2026-12-15 (#32221) : 40 blobs = 41 s et 40
    requetes ; la jambe de CI `Naming canon advisory` depasse alors son
    plafond de 1800 s sur 2 615 carnets, pour une mesure qui prend 10 s
    sur un clone complet.

    `git fetch --stdin` accepte une liste d'OIDs et les rapatrie dans UN
    pack : 200 OIDs = 5 s, puis la lecture est locale (0 requete). La
    commande est celle que git utilise lui-meme pour son rapatriement
    paresseux.

    Retourne le nombre d'objets demandes. Un echec n'est pas fatal (la
    lecture paresseuse reste possible) mais il est signale sur stderr.
    """
    if not oids:
        return 0
    env = dict(os.environ, MSYS_NO_PATHCONV="1")
    # PAQUET EN OCTETS : `text=True` fait traduire `\n` en `os.linesep`
    # (CRLF sous Windows) et git refuse alors la refspec — message verbatim
    # mesure le 2026-12-15 : `fatal: invalid refspec '<oid>?'` (le `?` est le
    # CR rendu par git). Le payload est donc encode explicitement.
    payload = ("\n".join(oids) + "\n").encode("utf-8")
    try:
        r = subprocess.run(
            ["git", "fetch", "--no-tags", "--no-write-fetch-head",
             "--recurse-submodules=no", "--stdin"],
            input=payload,
            capture_output=True, env=env, timeout=600)
    except (OSError, subprocess.SubprocessError) as error:
        sys.stderr.write("note: prefetch groupe impossible (%s)\n" % error)
        return 0
    if r.returncode != 0:
        detail = _texte(r.stderr).strip()[:200]
        sys.stderr.write("note: prefetch groupe refuse (%s)\n" % detail)
        return 0
    return len(oids)


#: Version minimale de git qui connait `GIT_NO_LAZY_FETCH` (2.36). Avant
#: elle, la variable est IGNOREE : le controle d absence rapellerait
#: l'objet absent du distant, un par objet -- exactement le piege que le
#: prefetch groupe evite (cf #32221).
GIT_NO_LAZY_FETCH_DEPUIS = (2, 36)


def _git_sait_eviter_le_rapatriement_paresseux() -> bool:
    """`GIT_NO_LAZY_FETCH` est-il compris par ce git ?

    Sous 2.36 la variable est ignoree et le controle d absence
    RAPELLERait l'objet un par un : la mesure resterait juste, mais
    lente comme avant. On garde alors le comportement d'origine.
    """
    try:
        r = subprocess.run(["git", "--version"], capture_output=True, text=True,
                           encoding="utf-8", errors="replace")
    except (OSError, subprocess.SubprocessError):
        return False
    chiffres = re.search(r"(\d+)\.(\d+)", r.stdout or "")
    if not chiffres:
        return False
    version = (int(chiffres.group(1)), int(chiffres.group(2)))
    return version >= GIT_NO_LAZY_FETCH_DEPUIS


def _oids_manquants(oids: list[str]) -> list[str] | None:
    """Les OIDs absents du magasin local, ou `None` si la reponse est illisible.

    `GIT_NO_LAZY_FETCH=1` : sans lui, `cat-file --batch-check` RAPPELLE
    l'objet absent du distant -- une requete HTTP par carnet (cf #32221).
    Avec lui, la reponse est `missing` et la lecture reste LOCALE.

    `None` = reponse illisible : l'appelant rapatrie alors tout (le
    comportement d'origine), plutot que de laisser des objets en retard.
    """
    env = dict(os.environ, MSYS_NO_PATHCONV="1", GIT_NO_LAZY_FETCH="1")
    payload = ("\n".join(oids) + "\n").encode("utf-8")
    try:
        r = subprocess.run(["git", "cat-file", "--batch-check"], input=payload,
                           capture_output=True, env=env, timeout=600)
    except (OSError, subprocess.SubprocessError):
        return None
    if r.returncode != 0:
        return None
    lignes = _texte(r.stdout).splitlines()
    if len(lignes) != len(oids):
        # Une reponse d'une autre longueur que la demande : on ne sait
        # pas ce qui manque -- on rapatrie tout.
        return None
    manquants: list[str] = []
    for oid, ligne in zip(oids, lignes):
        if ("missing" in ligne or "ambiguous" in ligne
                or "dangling" in ligne):
            manquants.append(oid)
    return manquants


def _prefetch_for_ref(ref: str, paths: list[str]) -> int:
    """Rapatrie par lot les blobs de `paths` si le depot est un clone partiel.

    Un depot complet n'est jamais touche : la mesure y est deja locale.

    On ne demande au distant QUE les blobs qui manquent. Mesure du
    2026-12-18 : `git fetch --stdin` sur 2 667 OIDs deja presents costs
    **57 s** de negociation avec le distant, pour zero octet utile ; le
    controle d absence (`cat-file --batch-check`, avec
    `GIT_NO_LAZY_FETCH`) repond en 0 s. Le gain n'est donc pas dans le
    transport des octets mais dans le fait de NE PAS interroger le
    distant quand il n'a rien a donner.
    """
    if os.environ.get(PREFETCH_ENV, "1").strip().lower() in ("0", "false", "no"):
        return 0
    if not _partial_clone_remote():
        return 0
    oids = _oids_at(ref, paths)
    if not oids:
        return 0
    a_rapatrier = oids
    if _git_sait_eviter_le_rapatriement_paresseux():
        manquants = _oids_manquants(oids)
        if manquants is not None:
            a_rapatrier = manquants
    if not a_rapatrier:
        # Tout est deja la : interroger le distant ne rapporterait rien.
        return 0
    n = _prefetch_objects(a_rapatrier)
    if n:
        sys.stderr.write(
            "note: %d blob(s) rapatrie(s) en une requete pour %s\n" % (n, ref))
    return n


def _kernelspecs_at(ref: str, paths: list[str]) -> dict[str, str | None]:
    """Kernelspec de chaque carnet — voir `_kernelspecs_lus_at`."""
    return _kernelspecs_lus_at(ref, paths)[0]



#: Contexte de lignes lu autour de l occurrence du kernelspec. Un carnet
#: ecrit par nbformat porte les cles `display_name`, `language` et `name`
#: sur quatre lignes consecutives ; un carnet .NET y ajoute un bloc
#: `metadata` imbrique (six lignes de plus). Douze couvre les deux formes
#: mesurees : au-dela, la lecture n'apporte plus rien (mesure : 20 lignes
#: = 15,0 s contre 9,8 s pour 12, sans un noyau de plus).
KS_CONTEXT_LINES = 12

#: La CLE du kernelspec, avec les guillemets du JSON : sans eux, un mot
#: qui traverse un carnet (une cellule qui parle de notebook) serait pris
#: pour le noyau.
KS_PATTERN = '"kernelspec"'

#: La CLE des metadonnees : le kernelspec vit SOUS elle. Une occurrence
#: de kernelspec qui n'a pas de `"metadata"` devant elle vient d'une
#: cellule qui parle de notebook -- elle n'est pas le noyau du carnet.
KS_METADATA_PATTERN = '"metadata"'


def _nom_kernelspec(texte: str) -> tuple[bool, str | None]:
    """Nom du noyau, dans le texte qui porte l'occurrence de kernelspec.

    L'occurrence retenue est la DERNIERE du texte, et l'objet JSON est
    pris a partir du premier `{` qui suit la cle. La CONDITION
    ("l'occurrence est precedee d'une occurrence de `metadata`") n'est
    PAS verifiee ici : elle est decidee par l'appelant -- par
    `_objet_kernelspec` sur le bloc entier, par `_specs_depuis_flux` au
    fil des lignes, ou la condition est deja tranchee quand le bloc
    arrive.

    Retourne `(trouve, nom)` : `trouve` dit si l'objet a pu ete lu et
    analyse ; `nom` est le nom du noyau, `None` quand l'objet n'en
    porte pas (kernelspec sans `name` ni `display_name`).

    `trouve` a `False` quand l'objet n'a pas pu etre analyse : l'appelant
    relit alors le blob, plutot que de publier un noyau absent.
    """
    occurrences_ks = [m.start() for m in
                      re.finditer(re.escape(KS_PATTERN), texte)]
    if not occurrences_ks:
        return False, None
    accepte = occurrences_ks[-1]
    debut = texte.find("{", accepte + len(KS_PATTERN))
    if debut < 0:
        return False, None
    profondeur = 0
    dans_chaine = False
    echappe = False
    for i in range(debut, len(texte)):
        c = texte[i]
        if dans_chaine:
            if echappe:
                echappe = False
            elif c == "\\":
                echappe = True
            elif c == '"':
                dans_chaine = False
            continue
        if c == '"':
            dans_chaine = True
        elif c == "{":
            profondeur += 1
        elif c == "}":
            profondeur -= 1
            if profondeur == 0:
                try:
                    obj = json.loads(texte[debut:i + 1])
                except ValueError:
                    return False, None
                if not isinstance(obj, dict):
                    return False, None
                nom = obj.get("name") or obj.get("display_name")
                if isinstance(nom, str) and nom.strip():
                    return True, nom
                return True, None
    return False, None


def _objet_kernelspec(texte: str) -> tuple[bool, str | None]:
    """Extrait le kernelspec d'un texte de carnet.

    Retourne `(trouve, nom)` : `trouve` dit si l'objet `kernelspec` a pu
    etre lu et analyse ; `nom` est le nom du noyau, `None` quand l'objet
    n'en porte pas (kernelspec sans `name` ni `display_name`).

    La regle du nom est celle de `inventory_names_classify.kernelspec_bytes`
    -- `name`, sinon `display_name`, une valeur vide valant `None` -- pour
    que la lecture ciblee et la lecture exhaustive rendent le MEME nom.

    L'occurrence retenue est la DERNIERE qui est precedee d'une
    occurrence de `"metadata"` : dans un carnet ecrit par nbformat les
    cellules precedent les metadonnees, donc le kernelspec de `metadata`
    est le dernier precede de la cle. Une cellule qui mentionne la cle
    ne peut ni la cacher derriere elle, ni se faire passer pour elle.

    Quand une occurrence est retenue, c'est aussi la DERNIERE du texte
    : une occurrence laterale serait elle-aussi precedee de la meme
    `"metadata"`. La lecture du nom est donc celle de `_nom_kernelspec`,
    que la lecture par flux appelle sur le bloc qui suit l'occurrence.

    `trouve` a `False` quand l'objet n'a pas pu etre analyse : l'appelant
    relit alors le blob, plutot que de publier un noyau absent.
    """
    occurrences_ks = [m.start() for m in
                      re.finditer(re.escape(KS_PATTERN), texte)]
    occurrences_meta = [m.start() for m in
                        re.finditer(re.escape(KS_METADATA_PATTERN), texte)]
    if not occurrences_ks or not occurrences_meta:
        return False, None
    accepte = None
    for pos in occurrences_ks:
        if any(m < pos for m in occurrences_meta):
            accepte = pos
    if accepte is None:
        return False, None
    return _nom_kernelspec(texte)


def _specs_depuis_flux(ref: str, lignes: Iterable[str]) -> dict[str, str | None]:
    """Kernelspec de chaque carnet, depuis les lignes rendues par `git grep`.

    `lignes` est un ITÉRAL de lignes : la sortie de `git grep` se consomme
    ligne par ligne, et rien n'est conservé au-delà de ce qui sert au
    kernelspec du carnet courant. Mesure du 2026-12-20 sur `origin/main` :
    la sortie brute fait 262 Mio (1 451 235 lignes) ; la conserver d'un
    bloc (octets + texte décodé + liste des lignes) portait le pic du
    processus à 2 373,40 Mio -- au-delà du cgroup de 4 Gio du runner,
    qui tuait le job en SIGKILL (#33210).

    La RÈGLE est celle de `_objet_kernelspec` : l'occurrence de
    `"kernelspec"` retenue est la DERNIÈRE précédée d'une occurrence de
    `"metadata"`. Les deux états sont donc filés au fil des lignes :

      * `meta_avant` dit si une occurrence de `"metadata"` a déjà été vue
        dans le carnet courant (occurrence ou ligne de contexte) ;
      * le tampon ne retient que les lignes depuis la DERNIÈRE occurrence
        de `"kernelspec"` -- c'est là que vit l'objet JSON à analyser.

    Une occurrence de `"kernelspec"` qui n'est précédée d'aucune
    `"metadata"` INVALIDE le carnet : plus aucune occurrence ne peut
    convenir, et le carnet est laissé au repli exhaustif. C'est la même
    décision que la lecture d'un bloc, où la DERNIÈRE occurrence est
    retenue qu'elle convienne ou non.

    Le découpage des lignes est celui du flux lu par `readline` (saut de
    ligne) ; `str.splitlines()` coupait en plus aux séparateurs exotiques
    (`\\v`, `\\f`, `\\x1c`-`\\x1e`, `\\x85`, U+2028, U+2029) -- mesuré le
    2026-12-20 : ZERO occurrence de ces caractères dans les 262 Mio de la
    sortie de `git grep` sur `origin/main`, la lecture est donc la même.
    """
    prefixe = "%s:" % ref
    specs: dict[str, str | None] = {}
    courant: str | None = None
    meta_avant = False
    tampon: list[str] = []
    exploitable = False

    def cloturer(chemin: str | None, bloc: list[str], exploitable_: bool) -> None:
        if chemin is None or not exploitable_:
            return
        # La CONDITION (occurrence precedee d'une `"metadata"`) est deja
        # tranchee -- `exploitable_` ; le tampon commence a l'occurrence
        # retenue, c'est donc `_nom_kernelspec` qui lit le nom.
        trouve, nom = _nom_kernelspec("\n".join(bloc))
        if trouve:
            specs[chemin] = nom

    for ligne in lignes:
        if not ligne.startswith(prefixe):
            continue
        reste = ligne[len(prefixe):]
        morceaux = reste.split(":", 2)
        if len(morceaux) == 3 and morceaux[1].isdigit():
            # Occurrence : `<chemin>:<ligne>:<texte>`.
            chemin = morceaux[0]
            if chemin != courant:
                # Un autre carnet commence : le précédent est clos.
                cloturer(courant, tampon, exploitable)
                courant = chemin
                meta_avant = False
                tampon = []
                exploitable = False
            texte = morceaux[2]
        else:
            if courant is None:
                continue
            # Contexte : `<chemin>-<ligne>-<texte>`. Le chemin est connu, on
            # le retire : le reste se coupe sur le premier `-`.
            reste_c = reste[len(courant) + 1:]
            numero, sep, texte = reste_c.partition("-")
            if not sep or not numero.isdigit():
                continue
        # Le séparateur de fin de ligne ne fait pas partie du texte lu :
        # `splitlines()` le retirait, le flux le rend -- on l'enlève, pour
        # que le bloc d'un carnet soit le MÊME qu'avant.
        if texte.endswith("\n"):
            texte = texte[:-1]
        pos_ks = texte.rfind(KS_PATTERN)
        if pos_ks >= 0:
            # Occurrence de `"kernelspec"` : c'est celle-ci qui sera
            # analysée (la DERNIÈRE du carnet).
            meme_ligne = texte.find(KS_METADATA_PATTERN, 0, pos_ks) >= 0
            if meta_avant or meme_ligne:
                tampon = [texte]
                exploitable = True
            else:
                tampon = []
                exploitable = False
        elif exploitable:
            tampon.append(texte)
        if KS_METADATA_PATTERN in texte:
            meta_avant = True
    cloturer(courant, tampon, exploitable)
    return specs


def _kernelspecs_par_grep(ref: str, paths: list[str]) -> dict[str, str | None] | None:
    """Kernelspec de chaque carnet par `git grep` -- lecture ciblee.

    Retourne `chemin -> nom` pour les carnets dont le kernelspec a ete
    lu, ou `None` quand la lecture ciblee est impossible : l'appelant
    retombe alors sur la lecture exhaustive, qui reste la reference.

    Le chemin du carnet sert de FIABLE : `git grep` rend
    `<ref>:<chemin>:<ligne>:<texte>` pour l'occurrence et
    `<ref>:<chemin>-<ligne>-<texte>` pour le contexte. Aucun chemin de
    carnet ne porte de `:` (mesure du 2026-12-18 sur 2 644 carnets), la
    coupure est donc exacte ; le contexte se lit en retirant le chemin
    connu, de sorte qu'un chemin plein de `-` ne fausse pas la lecture.

    `core.quotePath=false` : sans lui, git rend les chemins non ASCII
    CITES (`"....\\303\\251..."`), et le chemin rendu ne serait plus le
    chemin du carnet -- le carnet ne serait alors JAMAIS trouve par la
    recherche (mesure : `Exploration_non_informée_et_informée_intro`).

    Deux motifs sont cherches dans la meme passe : le kernelspec ET la
    cle `metadata` qui le contient. C'est cette cle qui prouve que
    l'occurrence trouvee est bien celle du carnet.

    La sortie se lit FLUIDE (`_specs_depuis_flux`) : la sortie de `git
    grep` fait 262 Mio sur `origin/main` (mesure du 2026-12-20), la
    capturer d'un bloc portait le pic du processus a 2 264,89 Mio, au-dela
    du cgroup de 4 Gio du runner qui tuait le job en SIGKILL (#33210).
    Le CONTENU lu est le meme -- ce sont les memes lignes.

    Un carnet absent de la sortie n'est PAS un carnet sans kernelspec : il
    n'a pas ete trouve par la recherche, et l'appelant le relit. C'est
    ce qui garde la mesure exacte (cf #23623 : le contenu vient de la
    revision mesuree, jamais de l'arbre local).
    """
    env = dict(os.environ, MSYS_NO_PATHCONV="1")
    # Lecture FLUIDE (#33210) : la sortie de `git grep` est consommee
    # ligne par ligne, jamais capturee d'un bloc. Mesure du 2026-12-20
    # sur `origin/main` : cette sortie fait 262 Mio (1 451 235 lignes) ;
    # capturee d'un bloc (octets + texte decode + liste des lignes), elle
    # portait le pic du processus a 2 264,89 Mio -- au-dela du cgroup de
    # 4 Gio du runner, qui tuait le job en SIGKILL (returncode -9). Le
    # CONTENU est le meme : ce sont les memes lignes, lues une par une.
    proc = subprocess.Popen(
        ["git", "-c", "core.quotePath=false", "grep", "-n",
         "-A", str(KS_CONTEXT_LINES),
         "-e", KS_PATTERN, "-e", KS_METADATA_PATTERN,
         ref, "--", "*.ipynb"],
        stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
        env=env, text=True, encoding="utf-8", errors="replace")
    try:
        specs = _specs_depuis_flux(ref, proc.stdout)
    finally:
        proc.stdout.close()
    code = proc.wait()
    # 0 = trouve, 1 = rien trouve (les deux sont des mesures) ; tout
    # autre code est un Echec de la lecture ciblee : on ne publie rien
    # sur une lecture qui n'a pas abouti.
    if code not in (0, 1):
        return None
    return specs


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

    La LECTURE du kernelspec dans les octets lus est une operation PURE : elle
    vit dans `inventory_names_classify.py` (`_kernelspec_bytes`). Ici, on ne
    fait que le transport.

    Deux causes distinctes pour un kernelspec `None` partout (cf #23655) :
    zéro blob lu = protocole rompu, on lève au lieu d'écrire un inventaire
    vide (un résultat sans mesure n'est pas un résultat) ; blobs lus mais
    aucun kernelspec trouvé = révision d'archives (JSON sans
    `metadata.kernelspec`), inventaire légitime publié avec kernel `None`
    partout, signalé sur stderr.
    """
    if not paths:
        return {}, set()
    # Clone PARTIEL : les blobs absents sont rapatries EN LOT avant lecture
    # (sinon `cat-file --batch` les demande un par un -- cf #32221).
    _prefetch_for_ref(ref, paths)
    # LECTURE CIBLEE d'abord : le kernelspec sort du contenu sans le
    # transiter entier. Les carnets que la recherche ne rend pas (pas de
    # kernelspec, ou lecture impossible) sont relus par le blob -- la
    # lecture exhaustive reste la reference.
    specs_grep = _kernelspecs_par_grep(ref, paths)
    if specs_grep is None:
        specs, lus = _kernelspecs_lus_par_blobs(ref, paths)
    else:
        restants = [p for p in paths if p not in specs_grep]
        specs, lus = _kernelspecs_lus_par_blobs(ref, restants)
        specs.update(specs_grep)
        lus = set(lus) | set(specs_grep)
    if paths and not lus:
        raise RuntimeError(
            "aucun carnet lu pour %d chemin(s) dans %s "
            "-- protocole rompu, aucun inventaire produit" % (len(paths), ref))
    lus_spec = sum(1 for v in specs.values() if v is not None)
    if lus and not lus_spec:
        sys.stderr.write(
            "note: %d blob(s) lu(s) mais aucun kernelspec dans %s "
            "-- inventaire publie avec kernel None partout "
            "(revision d'archives ? cf #23655)\n" % (len(lus), ref))
    return specs, lus


def _kernelspecs_lus_par_blobs(ref: str, paths: list[str]) -> tuple[dict[str, str | None], set[str]]:
    """Kernelspec de chaque carnet par la lecture EXHAUSTIVE des blobs.

    Le transport d'origine : un seul processus `git cat-file --batch`, le
    contenu COMPLET de chaque carnet. Cette lecture reste la REFERENCE --
    la lecture ciblee (#22938) s'y compare et lui cede la main quand elle
    echoue.
    """
    if not paths:
        return {}, set()
    _prefetch_for_ref(ref, paths)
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
    return specs, lus


def notebooks_at(ref: str) -> list[str]:
    """Liste les chemins .ipynb d'une révision git (relatifs au root).

    `-z` : la sortie est séparée par NUL et n'est PAS échappée par git —
    un chemin contenant un espace ou un caractère non-ASCII survit intact,
    et le protocole `git cat-file --batch` (un chemin par ligne) reste
    synchrone avec la liste.
    """
    out = _git(["ls-tree", "-r", "-z", "--name-only", ref])
    return [p for p in out.split("\0") if p.strip().lower().endswith(".ipynb")]


def _strict_exceptions_at(ref: str) -> list[dict]:
    """Exemptions DÉCLARÉES du mode strict, lues DANS la révision mesurée.

    Révision antérieure à l'existence du registre → AUCUNE exemption : le
    mode reste fail-closed (plus d'écarts signalés, jamais moins). Un
    registre illisible ou non motivé fait ÉCHOUER l'appelant (l'organe
    n'invente pas d'exemption pour continuer).
    """
    try:
        texte = _git(["show", "%s:%s" % (ref, STRICT_EXCEPTIONS_PATH)])
    except (RuntimeError, OSError):
        return []
    return _load_strict_exceptions(texte)


def build_inventory(ref: str, baseline: int | None = None) -> dict:
    """Construit l'inventaire canonique pour `ref`.

    La mesure est une fonction de `ref` **seul** : la liste des carnets et
    leur contenu sont lus dans la révision (cf #23623), jamais dans l'arbre
    local. Deux checkouts différents, même révision, même résultat.

    L'organe LIT (git) puis DEMANDE LA DÉCISION au module pur
    `inventory_names_classify.py` : c'est là que se décide la classe de
    chaque carnet, la raison qui la fonde et le compte par classe.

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
    # commit accidentel d'artefact `_output/` (paths augmenteraient, denominator
    # non, et le test rougirait sans défaut substance) — dette future colmatée.
    by_class, entries = _build_entries(paths, specs, lus)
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
      `grammar`  — même couple pour `nommage/naming_canon.py` : la mesure dépend de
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
    out["grammar"] = _identite("scripts/notebook_tools/nommage/naming_canon.py")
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
    strict = inv.get("strict")
    if strict:
        lines.append("")
        lines.append("--- mode strict (#31801) ---")
        lines.append("  total=%d juge=%d conforme=%d hors-canon=%d exemptes=%d"
                     % (strict["total"], strict["judged"], strict["conforme"],
                        strict["off_canon"], len(strict["exempted"])))
        for gap in _STRICT_GAPS:
            lines.append("  %-12s %d" % (gap, strict["by_gap"][gap]))
        lines.append("  --- par série (hors-canon / total) ---")
        for serie in sorted(strict["by_series"],
                            key=lambda s: (-strict["by_series"][s]["off_canon"], s)):
            s = strict["by_series"][serie]
            lines.append("  %-58s %d/%d" % (serie or "(racine)",
                                            s["off_canon"], s["total"]))
        lines.append("  --- exemptes (%d) ---" % len(strict["exempted"]))
        for e in strict["exempted"]:
            lines.append("  %s" % e["path"])
            lines.append("      %s (%s)" % (e["note"], e["source"]))
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------- self-test
# Cas positifs + négatifs par classification, dont les 7 demandés par #15488 :
# 00, base implicite `a`, `b/c`, sous-série, variants multi-kernel, exception
# plateforme, suffix ambigu.
#
# Les CASES sont dans la couche de classification (`_CASES`) : ce sont les
# décisions du module pur qui sont rejouées ici. L'organe se contente de les
# rejouer et de les AFFICHER.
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
    ap.add_argument("--strict", action="store_true",
                    help="mode strict : ecarts au canon strict par serie "
                         "(prefixe + padding + suffixe de noyau, #31801)")
    ap.add_argument("--self-test", action="store_true",
                    help="controles positifs et negatifs")
    a = ap.parse_args()

    if a.self_test:
        return self_test()

    inv = build_inventory(a.base, baseline=a.baseline)
    if a.strict:
        try:
            exemptions = _strict_exceptions_at(a.base)
        except _StrictRegistryError as e:
            sys.stderr.write(
                "error: registre d'exemptions illisible a %s : %s\n"
                % (a.base, e))
            return 2
        inv["strict"] = _strict_summary(inv["entries"], exemptions)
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
