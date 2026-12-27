#!/usr/bin/env python3
"""Cout MESURE des fichiers de test, pour une partition de jambes equitable.

**Le probleme.** `shard_pytest_paths.py` (#29389) repartit deja les fichiers
de test entre les jambes du job CPU par un proxy de cout. Ce proxy est la
**taille du fichier en octets** : il borne le nombre d'items collectes, mais
il ne dit rien du temps passe. Un petit fichier qui lance des
sous-processus est sous-pondere, un gros fichier d'assertions rapides est
sur-pondere. Mesure : au 2026-12-20 (run 50608688518), la jambe (2) a ete
coupee a 44,85 min contre 14,8 et 15,0 min sur les deux autres.

**Ce que fait ce module.** Il lit une **table de durees mesurees** --
secondes par fichier de test, versionnee dans le depot -- et la convertit en
poids de repartition. Pour un fichier **present dans la table**, le poids est
sa duree reelle. Pour un fichier absent, le poids est une **part du budget
residuel** du corpus : le total mesure du run, moins la somme des durees
tabulees, reparti au prorata de la taille des fichiers. La somme des poids
reproduit ainsi **exactement le total mesure du corpus**.

**Pourquoi un budget residuel, et non un modele.** Un modele lineaire
`secondes = intercept + pente x octets` ajuste sur les **seuls fichiers
tabules** est biaise : ces fichiers sont les plus lents, leur cout fixe
d'import est eleve, et l'extrapolation applique ce cout fixe a TOUS les
fichiers, y compris les plus rapides. Mesure du 23/12 (revue du #33593) : la
table livre 467 fichiers pour 11 992,3 s, l'ajustement donne 9,31 s de cout
fixe et 0,000 71 s/octet, donc **30,6 s pour un fichier de 30 Ko** -- les
1 300 fichiers non mesures de la population du shard pèseraient 39 780 s,
soit 11 h, alors que leur duree REELLEMENT MESUREE dans le rapport qui a
produit la table est de 202,1 s : le modele les surestime d'un facteur
**197**, et les durees mesurees ne pèsent plus que 90,9 % du total. Le
budget residuel, lui, est une **mesure** : il vient du rapport
`--durations=0` du run complet, ou chaque fichier rapide est compte. Le
modele linear reste le **repli** quand la table ne porte pas d'ancre (table
ancienne, table ecrite a la main) : il est signale comme tel.

**La table.** `scripts/ci/test_cost_table.json` porte la provenance
(`measured_at`, `source`, `unit`), les durees tabulees (`files`) et l'**ancre**
(`corpus_total_seconds`, `corpus_files`, `corpus_total_source`) : le total
mesure du corpus, le nombre de fichiers qu'il a couverts, et la MESURE dont
vient ce total. Sans ancre, la table n'est pas un tableau de mesures, c'est
une estimation deguisee. Elle porte aussi le **taux du corpus**
(`taux_par_octet`, secondes par octet) : le budget residuel reparti sur les
octets des fichiers qu'elle ne detaille pas. Ce taux change la portee du
partage -- un fichier non mesure pese sa taille dans le CORPUS, et non la
part que sa portee demandee lui vaut dans le budget, sinon une portee
restreinte rafle tout le budget du corpus (revue du 23/12 sur #33593 : les
7 fichiers de `scripts/secrets/tests` recevaient 181,8 s pour 1,5 s mesurees).

**Les fichiers ambiants.** Un test dont la duree depend de l'ETAT de la
machine qui l'a joue -- appel a l'API GitHub, lecture de `origin/main`,
parcours des worktrees -- ne donne pas la meme duree sur un runner CI neuf.
Sa mesure locale n'est donc pas transportable : le fichier est ecarte de la
table ET de l'ancre, et il est inscrit dans `excluded_files` pour etre relu a
la main. Le verdict est relu a la LECTURE : le detecteur tranche avant
l'appartenance a la table, pour qu'une duree tabulee devenue non
transportable ne reste pas un poids.

Un fichier ecarte n'est pas pour autant un fichier gratuit : il porte un
**cout realiste** (`ambient_files`), le cout MOYEN mesure d'un fichier du
corpus (ancre / nombre de fichiers). Ce cout est **hors du budget residuel** :
les fichiers ambiants ne consomment pas la part des fichiers non mesures,
sinon ils se repartiraient entre eux un budget qui ne les couvre pas. Le
contrat de l'ancre devient donc : la somme des poids de la population
**transportable** reproduit exactement l'ancre ; les fichiers ambiants y
ajoutent leur cout realiste, et leur duree locale -- non transportable --
n'entre dans aucun des deux.

La detection vise un **APPEL**, pas un mot : un fichier dont les DONNEES
mentionnent `api.github.com` n'est pas un fichier qui interroge l'API. Le
motif lit l'arbre syntaxique du test et ne retient que les appels dont les
arguments nomment un etat vivant (`origin/...`), la CLI GitHub (`gh`), une
commande git qui touche le reseau, ou une URL de l'API GitHub.

**D'ou vient l'ancre.** Deux voies, et la table dit laquelle elle a prise :

- le **rapport lui-meme** : un rapport `--durations=0` qui couvre TOUT le
  corpus donne le total de ses durees ; c'est l'ancre la plus exacte, et
  c'est celle que la CLI prend par defaut ;
- une **mesure externe**, quand le rapport ne couvre pas tout le corpus :
  `--corpus-total-seconds` avec `--corpus-total-source` (obligatoire) permet
  de fixer l'ancre sur une observation reelle du meme corpus -- les trois
  jambes d'un run CI, par exemple. L'ancre est alors une **borne**, pas une
  moyenne : elle majore le cout du corpus, donc le budget residuel, donc le
  poids des fichiers non mesures. Elle ne peut pas les sous-estimer.

**Ecriture de la table.** Elle se construit depuis un rapport pytest
`--durations=0` :

    python -m pytest <suites> --durations=0 -q > rapport.txt
    python scripts/ci/measured_test_costs.py --write-from rapport.txt

Le rapport se lit ligne a ligne (`<duree>s <phase> <nodeid>`) et les durees
sont sommees par fichier de test. Le fichier est ecrit avec un saut de ligne
final et des fins de ligne LF (convention du depot). Seuls les fichiers dont
la duree vaut au moins `SEUIL_TABLE` secondes entrent dans `files` ; les
autres restent dans l'ancre, qui est leur place exacte.

**Plusieurs rapports, plusieurs passages.** `--write-from` accepte une liste
de rapports : un fichier mesure par plusieurs passages (les trois jambes d'un
run CI, ou deux mesures de la meme suite avant et apres un correctif) est
fusionne selon `--politique-fusion`. La politique par defaut (`max`) garde la
mesure la plus defavorable ; `min`, `mediane` et `dernier` sont disponibles
pour un corpus remesure -- un passage ne doit pas ecraser la mesure d'un
autre. Jamais la somme : deux rapports qui couvrent le meme test le
compteraient deux fois.

**Le plafond d'un fichier.** Une duree mesuree qui depasse **une jambe
entiere** (le tiers du corpus mesure, `--plafon-fichier` pour une autre
borne) est un ACCIDENT, pas un cout : un test qui lit un etat distant, une
machine saturee, un rapport anterieur a un correctif qui divise le temps
par huit. La mesure est alors **refusee** : le fichier n'entre ni dans la
table ni dans l'ancre, il redevient un fichier non mesure (son poids vient
du budget residuel), et la valeur refusee est inscrite dans
`refused_files` -- un refus doit se relire, pas disparaitre.

Lecture seule par defaut : ce module n'ecrit que sur demande explicite
(`--write-from`).
"""

from __future__ import annotations

import argparse
import ast
import json
import re
import statistics
import sys
from datetime import UTC, datetime
from pathlib import Path
from urllib.parse import urlsplit

#: Chemin relatif (depuis la racine du depot) de la table de couts.
COST_TABLE_RELPATH = "scripts/ci/test_cost_table.json"

#: Duree minimale (secondes) pour qu'un fichier entre dans `files`. En dessous,
#: le fichier reste dans l'ancre du corpus : sa place exacte y est deja.
SEUIL_TABLE = 1.0

#: Part maximale du corpus qu'un **seul** fichier peut peser. Au-dela, la
#: mesure est un ACCIDENT -- un test qui lit un etat distant, une machine
#: saturee, un rapport de la premiere mesure (avant un correctif qui divise
#: le temps par huit) -- et non un cout : la REFUSER vaut mieux que la
#: propager. Le tiers du corpus = une jambe entiere : au-dela, le fichier
#: occuperait a lui seul plus qu'une jambe, et l'equilibre de la repartition
#: deviendrait impossible. Le seuil est donc **relatif** : il se lit dans la
#: meme unite que la mesure, quel que soit son facteur d'echelle.
PART_MAX_FICHIER = 1.0 / 3.0

#: En dessous de cette duree de corpus, une PART n'a pas de sens : le corpus
#: est trop petit pour qu'un fichier y occupe une part notable, et la borne
#: relative ne s'applique donc pas (une table d'un seul fichier de 5 s ne
#: doit pas etre rejetee parce qu'il est tout le corpus).
ANCRE_MINIMALE = 60.0

#: Politiques de fusion de plusieurs rapports pour un meme fichier.
#:
#: - `max` : la mesure la plus haute (la plus defavorable, donc la plus
#:   sure) -- le defaut historique ;
#: - `min` : la mesure la plus basse -- un accident de mesure ne survit pas ;
#: - `mediane` : la mediane des passages -- l'ecart-type robuste ;
#: - `dernier` : la mesure du DERNIER rapport -- le code mesure le plus
#:   recent prime (c'est le cas quand on remesure apres un correctif).
POLITIQUES_FUSION = ("max", "min", "mediane", "dernier")

#: Marqueurs d'un test dont la duree depend de l'ETAT AMBIANT de la machine
#: qui l'a joue : appel reel a l'API GitHub, lecture du journal local, parcours
#: des worktrees locaux. Une telle mesure ne se transporte pas sur un runner
#: CI neuf : elle est exclue de la table ET de l'ancre. Detection par
#: l'ARBRE SYNTAXIQUE (le motif vise un APPEL, pas un mot) : la liste des
#: exclus est inscrite dans la table, pour etre relue a la main.

#: Une reference a un etat VIVANT du clone : `origin/main`, `origin/<branche>`.
#: Le fichier lit un etat que le runner ne garantit pas (la reference peut y
#: etre absente, ou perime), et sa duree en depend.
REF_CLOONE = re.compile(r"\borigin/[\w./-]+")

#: Les appels qui lancent une commande : c'est la que se trouve le `gh` ou le
#: `git` d'un test qui interroge l'etat vivant.
APPELS_SOUS_PROCESSUS = frozenset({
    "subprocess.run", "subprocess.check_output", "subprocess.check_call",
    "subprocess.call", "subprocess.Popen", "os.system", "os.popen",
})

#: Les sous-commandes git qui touchent le reseau ou l'etat local du clone.
GIT_ETAT = frozenset({
    "fetch", "pull", "clone", "ls-remote", "remote", "worktree", "stash",
})

#: Les appels HTTP : une URL de l'API GitHub y est une donnee VIVE.
APPELS_HTTP = ("requests.", "httpx.", "urllib.", "urlopen", "session.", "http.")

#: Nom d'hote de l'API GitHub. On compare le NOM D'HOTE, jamais une
#: sous-chaine : `https://exemple.fr/?api.github.com` porte la chaine sans
#: interroger l'API (CodeQL `py/incomplete-url-substring-sanitization`).
HOTE_API_GITHUB = "api.github.com"

#: Les callees qui ne-font-que-porter une DONNEE : y ecrire une reference de
#: clone ne dit rien de l'etat lu (un fichier de test peut inscrire
#: `origin/main` dans une fixture sans jamais interroger le clone).
APPELS_DONNEES = frozenset({
    "write_text", "write_bytes", "read_text", "read_bytes", "open",
    "join", "format", "dumps", "loads", "split", "strip", "replace",
    "startswith", "endswith", "assertEqual", "assertIn", "assertNotIn",
    "assertTrue", "assertFalse", "assertRegex", "assert_",
})

#: Une ligne du rapport pytest `--durations` : duree, phase, nodeid.
DUREE_LIGNE = re.compile(
    r"^(?P<duree>[0-9]+(?:\.[0-9]+)?)s\s+(?P<phase>call|setup|teardown)\s+(?P<nodeid>\S+)"
)


def parse_durations(texte: str) -> dict[str, float]:
    """Secondes cumulees par fichier de test, depuis un rapport `--durations`.

    Les phases `setup`, `call` et `teardown` sont additionnees : c'est le
    temps de mur attribuable au fichier. Les lignes qui ne sont pas des
    durees sont ignorees silencieusement (le rapport contient autre chose).
    """
    totaux: dict[str, float] = {}
    for ligne in texte.splitlines():
        trouve = DUREE_LIGNE.match(ligne.strip())
        if trouve is None:
            continue
        nodeid = trouve.group("nodeid")
        fichier = nodeid.split("::", 1)[0].replace("\\", "/")
        if not fichier:
            continue
        totaux[fichier] = totaux.get(fichier, 0.0) + float(trouve.group("duree"))
    return totaux


def load_measure(repo_root: Path, relpath: str = COST_TABLE_RELPATH) -> dict:
    """La table COMPLETE : durees tabulees, couts ambiants, ancre et provenance.

    Retourne un dict vide si la table est absente ou illisible. La charge utile
    n'est un objet JSON que si elle porte une cle `files` : une liste (ou un
    nombre) n'est pas une table, elle ne doit pas faire echouer la lecture.
    """
    chemin = repo_root / relpath
    try:
        donnees = json.loads(chemin.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {}
    if not isinstance(donnees, dict):
        return {}
    fichiers = donnees.get("files")
    if not isinstance(fichiers, dict):
        return {}
    mesure = dict(donnees)
    mesure["files"] = _durees(fichiers)
    mesure["ambient_files"] = _durees(donnees.get("ambient_files"))
    mesure["refused_files"] = _durees(donnees.get("refused_files"))
    return mesure


def _durees(source: object) -> dict[str, float]:
    """Les durees d'un objet JSON : les valeurs non numeriques sont ignorees."""
    if not isinstance(source, dict):
        return {}
    durees: dict[str, float] = {}
    for rel, valeur in source.items():
        try:
            durees[str(rel)] = float(valeur)
        except (TypeError, ValueError):
            continue
    return durees


def load_table(repo_root: Path, relpath: str = COST_TABLE_RELPATH) -> dict[str, float]:
    """Table de couts (secondes par fichier). Vide si absente ou illisible.

    Une table illisible ne doit jamais faire echouer la CI : le repli est
    l'ancien proxy (taille), et l'absence de table se voit dans le rapport
    de repartition.
    """
    return dict(load_measure(repo_root, relpath).get("files", {}))


def _fusionner(mesures: dict[str, list[tuple[int, float]]], politique: str) -> dict[str, float]:
    """Fusionne les mesures d'un fichier mesure par plusieurs rapports.

    `mesures` associe a chaque fichier la liste des couples
    `(rang du rapport, duree)`, dans l'ordre de lecture des rapports. La
    politique decide de la valeur retenue :

    - `max` : la plus haute (la plus defavorable, donc la plus sure) ;
    - `min` : la plus basse (un accident de mesure ne survit pas) ;
    - `mediane` : la mediane des passages (l'ecart-type robuste) ;
    - `dernier` : la mesure du rapport le plus recent qui contient le
      fichier (le code mesure le plus recent prime).

    Jamais la somme : deux rapports qui couvrent le meme test le
    compteraient deux fois.
    """
    fusion: dict[str, float] = {}
    for rel, paires in mesures.items():
        valeurs = [valeur for _, valeur in paires]
        if politique == "min":
            fusion[rel] = min(valeurs)
        elif politique == "mediane":
            fusion[rel] = float(statistics.median(valeurs))
        elif politique == "dernier":
            fusion[rel] = dict(paires)[max(rang for rang, _ in paires)]
        else:
            fusion[rel] = max(valeurs)
    return fusion


def write_table(
    repo_root: Path,
    totaux: dict[str, float],
    source: str,
    relpath: str = COST_TABLE_RELPATH,
    measured_at: str | None = None,
    corpus_total_seconds: float | None = None,
    corpus_files: int | None = None,
    corpus_total_source: str | None = None,
    excluded_files: list[str] | None = None,
    ambient_costs: dict[str, float] | None = None,
    refused_files: dict[str, float] | None = None,
    taux_par_octet: float | None = None,
) -> Path:
    """Ecrit la table de couts avec sa provenance et son ancre.

    `corpus_total_seconds` est le total mesure du run source (tous fichiers
    confondus) : c'est lui qui borne le budget residuel. `corpus_files` est
    le nombre de fichiers couverts par ce run. Sans eux, la table n'a pas
    d'ancre et la repartition retombe sur le modele (repli, signale).
    `corpus_total_source` nomme la MESURE dont vient l'ancre quand elle
    n'est pas le rapport lui-meme (une observation de la CI, par exemple) :
    une ancre sans provenance n'est pas une mesure.
    `excluded_files` nomme les fichiers ecartees pour dependance a l'etat
    ambiant : la liste est dans la table, pour etre relue a la main.
    `ambient_costs` porte le cout REALISTE de chacun de ces fichiers : il
    est inscrit dans la table (`ambient_files`) pour que le poids d'un
    fichier ecarte soit une donnee lisible, et non une part du budget
    residuel des autres.
    `refused_files` porte les mesures REFUSEES (au-dela du plafond d'une
    jambe) : le fichier et la valeur mesuree sont inscrits, pour que le
    refus soit relisible et non silencieux.
    `taux_par_octet` est le taux du CORPUS -- secondes par octet -- pour un
    fichier que la table ne detaille pas : le budget residuel reparti sur
    les octets des fichiers non mesures. Il l'est pour que la portee
    demandee ne rafle pas tout le budget du corpus (revue du 23/12 sur
    #33593).
    """
    chemin = repo_root / relpath
    chemin.parent.mkdir(parents=True, exist_ok=True)
    charge = {
        "measured_at": measured_at or datetime.now(UTC).isoformat(timespec="seconds"),
        "source": source,
        "unit": "seconds",
        "files": {rel: round(valeur, 3) for rel, valeur in sorted(totaux.items())},
    }
    if corpus_total_seconds is not None:
        charge["corpus_total_seconds"] = round(float(corpus_total_seconds), 3)
    if corpus_files is not None:
        charge["corpus_files"] = int(corpus_files)
    if corpus_total_source:
        charge["corpus_total_source"] = corpus_total_source
    if excluded_files:
        charge["excluded_files"] = sorted(excluded_files)
    if ambient_costs:
        charge["ambient_files"] = {
            rel: round(float(valeur), 3) for rel, valeur in sorted(ambient_costs.items())
        }
    if refused_files:
        charge["refused_files"] = {
            rel: round(float(valeur), 3) for rel, valeur in sorted(refused_files.items())
        }
    if taux_par_octet is not None:
        charge["taux_par_octet"] = float(taux_par_octet)
    texte = json.dumps(charge, indent=2, sort_keys=True, ensure_ascii=False) + "\n"
    with chemin.open("w", encoding="utf-8", newline="\n") as sortie:
        sortie.write(texte)
    return chemin


def calibrate(table: dict[str, float], repo_root: Path) -> tuple[float, float]:
    """Le modele de cout des fichiers NON mesures : (intercept, pente).

    Un fichier de test ne coute pas proportionnellement a sa taille : il y a
    un cout FIXE par fichier (imports, fixtures, collecte) et une part
    proportionnelle a sa taille. Le modele ajuste est donc

        secondes ~= intercept + pente x octets

    ajuste par moindres carres sur les fichiers MESURES. C'est le seul lien
    entre les deux unites : sans lui, un poids en secondes et un poids en
    octets ne seraient pas comparables.

    **Ce modele est un REPLI, pas une mesure.** L'ajustement porte sur les
    seuls fichiers tabules, qui sont les plus lents : leur cout fixe est
    eleve, et l'extrapolation l'applique a tous les fichiers, y compris les
    plus rapides. Mesure du 23/12 : 9,31 s de cout fixe pour la table
    livree, soit 30,6 s pour un fichier de 30 Ko non mesure -- environ 197
    fois la duree reellement mesuree de ces fichiers (202,1 s au total dans
    le rapport source). La voie exacte est le budget residuel (`weights()`),
    qui s'appuie sur l'ancre `corpus_total_seconds` de la table et
    **reproduit exactement le cout total mesure** du corpus (population
    transportable).

    Repli : si l'ajustement est degenere (moins de deux points, ou pente
    nulle ou negative -- une taille qui ne predit pas le temps), on revient
    au ratio agrege secondes/octets, qui est au moins une borne superieure
    du cout total mesure.
    """
    duree_totale = sum(table.values())
    taille_totale = 0
    points: list[tuple[int, float]] = []
    for rel, duree in table.items():
        try:
            taille = (repo_root / rel).stat().st_size
        except OSError:
            continue
        taille_totale += taille
        points.append((taille, duree))
    if duree_totale <= 0 or taille_totale <= 0:
        return 0.0, 0.0
    ratio = duree_totale / taille_totale
    if len(points) < 2:
        return 0.0, ratio
    n = len(points)
    sx = sum(x for x, _ in points)
    sy = sum(y for _, y in points)
    sxx = sum(x * x for x, _ in points)
    sxy = sum(x * y for x, y in points)
    denominateur = n * sxx - sx * sx
    if denominateur == 0:
        return 0.0, ratio
    pente = (n * sxy - sx * sy) / denominateur
    if pente <= 0:
        return 0.0, ratio
    intercept = (sy - pente * sx) / n
    if intercept < 0:
        intercept = 0.0
    return intercept, pente


def _taille(repo_root: Path, rel: str) -> int:
    try:
        return (repo_root / rel).stat().st_size
    except OSError:
        return 0


def _nom_appel(func: ast.AST) -> str:
    """Le nom pointu de l'appel : `subprocess.run`, `requests.get`, `cas.findings`."""
    try:
        return ast.unparse(func)
    except (AttributeError, ValueError):  # pragma: no cover - defensive
        return ""


def _litteraux(noeud: ast.AST) -> list[str]:
    """Les chaines litterales d'un sous-arbre (les arguments d'un appel)."""
    return [
        n.value
        for n in ast.walk(noeud)
        if isinstance(n, ast.Constant) and isinstance(n.value, str)
    ]


def _interroge_l_api_github(texte: str) -> bool:
    """Le texte est-il l'URL de l'API GitHub ?

    On compare le NOM D'HOTE, extrait par parsing, et non une sous-chaine :
    `https://exemple.fr/?api.github.com` contient la chaine `api.github.com`
    sans interroger l'API -- le predicat par sous-chaine le classait
    AMBIANT a tort (CodeQL `py/incomplete-url-substring-sanitization`).

    Un texte sans schema (`api.github.com/repos/x`) est lu comme un hote nu,
    et la casse de l'hote est indiferente : les noms d'hote ne sont pas
    sensibles a la casse.
    """
    candidat = texte if "://" in texte else "//" + texte.lstrip("/")
    try:
        hote = urlsplit(candidat).hostname
    except ValueError:
        return False
    return bool(hote) and hote.lower() == HOTE_API_GITHUB


def _appel_ambiant(noeud: ast.Call) -> bool:
    """Cet APPEL interroge-t-il un etat vivant de la machine ?

    Quatre motifs, tous portes par un appel :

    1. la commande lancee est la CLI GitHub (`gh`) : donnees vives ;
    2. la commande lancee est un `git` qui touche le reseau ou l'etat local
       (`fetch`, `pull`, `clone`, `ls-remote`, `remote`, `worktree`, `stash`),
       ou qui lit une reference du clone (`origin/...`) ;
    3. l'appel est HTTP et son URL est celle de l'API GitHub ;
    4. un argument nomme une reference du clone (`origin/main`) ET le callee
       n'est pas un simple porteur de donnees : le fichier interroge alors un
       etat que le runner ne garantit pas.

    Un MOTIF qui n'est qu'une DONNEE n'eclaire rien : un fichier de test dont
    les fixtures contiennent `api.github.com` n'interroge pas l'API.
    """
    arguments = list(noeud.args) + [kw.value for kw in noeud.keywords]
    litteraux = [s for argument in arguments for s in _litteraux(argument)]
    nom = _nom_appel(noeud.func)
    if nom in APPELS_SOUS_PROCESSUS:
        commande = [s for argument in arguments[:1] for s in _litteraux(argument)]
        if "gh" in commande:
            return True
        if "git" in commande and (
            any(s in GIT_ETAT for s in commande)
            or any(REF_CLOONE.search(s) for s in commande)
        ):
            return True
    if nom.startswith(APPELS_HTTP) and any(_interroge_l_api_github(s) for s in litteraux):
        return True
    if nom.rsplit(".", 1)[-1] not in APPELS_DONNEES:
        if any(REF_CLOONE.search(s) for s in litteraux):
            return True
    return False


def est_ambiant(repo_root: Path, rel: str) -> bool:
    """La duree mesuree de ce fichier depend-elle de l'etat de la machine ?

    Detection par l'ARBRE SYNTAXIQUE : le source du test est lu et PARSE, et
    seuls les APPELS qui interrogent un etat vivant sont retenus. Un test qui
    appelle l'API GitHub, lit `origin/main` ou lance un `git fetch` ne donne
    pas la meme duree sur un runner CI neuf -- sa mesure ne doit donc ni
    entrer dans la table, ni dans l'ancre du corpus.

    Un fichier illisible ou illisible comme Python n'est jamais ambient : on
    ne retire pas un fichier de la mesure sur une faute de lecture.
    """
    chemin = repo_root / rel
    try:
        source = chemin.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return False
    try:
        arbre = ast.parse(source)
    except SyntaxError:
        return False
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Call) and _appel_ambiant(noeud):
            return True
    return False


def _taux_par_octet(mesure: dict) -> float | None:
    """Le taux du corpus : secondes par octet, pour un fichier NON mesure.

    La table l'inscrit quand elle a pu le calculer (le budget residuel
    reparti sur les octets des fichiers que la table ne detaille pas). Sa
    presence change la portee du partage : le poids d'un fichier non mesure
    suit sa taille **dans le corpus**, et non la part que sa porte demandee
    lui vaut dans le budget -- sinon une portee restreinte rafle tout le
    budget du corpus (revue du 23/12 sur #33593 : les 7 fichiers de
    `scripts/secrets/tests` recevaient 181,8 s pour 1,5 s mesurees).

    Un fichier que la table a deja **ecarte** le reste : sa mesure n'a pas
    ete retenue, il n'a donc pas de duree tabulee a lui opposer -- il
    porte son cout realiste, comme un fichier devenu ambiant depuis.
    """
    taux = mesure.get("taux_par_octet")
    if isinstance(taux, bool) or not isinstance(taux, (int, float)):
        return None
    return float(taux) if taux > 0 else None


def _cout_ambiant(mesure: dict, ambiants: dict[str, float], rel: str) -> float:
    """Le cout REALISTE d'un fichier dont la duree ne se transporte pas.

    La table l'inscrit (`ambient_files`) quand elle l'a ecarte a l'ecriture ;
    sinon on prend le cout MOYEN mesure d'un fichier du corpus
    (`ancre / effectif`) -- la meme mesure que la table utilise.
    """
    if rel in ambiants:
        return float(ambiants[rel])
    ancre = mesure.get("corpus_total_seconds")
    effectif = mesure.get("corpus_files")
    if (
        isinstance(ancre, (int, float))
        and not isinstance(ancre, bool)
        and isinstance(effectif, int)
        and not isinstance(effectif, bool)
        and effectif > 0
    ):
        return float(ancre) / float(effectif)
    return 0.0


def weights(
    files: list[str], repo_root: Path, relpath: str = COST_TABLE_RELPATH
) -> dict[str, float]:
    """Poids de repartition, en secondes.

    Sans table : la taille en octets (comportement historique).

    Avec table **ancree** (`corpus_total_seconds` present) : la duree
    mesuree pour les fichiers tabules, et pour les autres une **part du
    budget residuel** -- le total mesure du corpus moins la somme des durees
    tabulees -- repartie au prorata de la taille.

    **Le verdict ambiant passe AVANT l'appartenance a la table.** Un fichier
    dont la duree depend de l'etat de la machine qui l'a joue (lecture de
    `origin/main`, appel a l'API GitHub, parcours des worktrees) ne donne
    pas la meme duree sur un runner CI neuf : sa mesure locale n'est pas
    transportable, meme si la table la tabule. Le detecteur livre tranche,
    et le fichier porte alors son cout realiste (`ambient_files`), hors du
    budget residuel -- sinon `scripts/tests/test_pr_gate.py` passerait de
    415 s a 1,6 s (revue du 22/12 sur #33593). Le contrat de l'ancre porte
    donc sur la population **transportable** ; les fichiers ambiants y
    ajoutent leur cout, hors du budget residuel.

    **Le taux du corpus** (`taux_par_octet`), quand la table l'inscrit,
    remplace le partage par la portee demandee : un fichier non mesure
    pese sa taille au taux du CORPUS. Le partage par portee reste le
    repli, pour une table qui ne porte pas de taux.

    Avec table **sans ancre** : le repli historique par modele lineaire
    ajuste sur les fichiers tabules. Ce repli est BIAISE (il extrapole le
    cout fixe des fichiers lents a tous les fichiers) : il ne vaut qu'un
    ordre de grandeur, et `ancre_manquante()` le signale.
    """
    mesure = load_measure(repo_root, relpath)
    table = mesure.get("files", {})
    if not table:
        return {rel: float(_taille(repo_root, rel)) for rel in files}
    ambiants = mesure.get("ambient_files", {}) or {}
    poids: dict[str, float] = {}
    budget = _budget_residuel(mesure, table)
    taux = _taux_par_octet(mesure)
    # Le verdict LIVE du detecteur ambiant est relu sur les fichiers
    # demandes : c'est lui qui dit si une duree tabulee est transportable,
    # et si un fichier que la table ignore n'est pas, lui non plus,
    # dependant de l'etat de la machine.
    verdict = {rel: est_ambiant(repo_root, rel) for rel in files}
    if budget is not None:
        autres = [
            rel for rel in files
            if rel not in table and rel not in ambiants
        ]
        octets = sum(_taille(repo_root, rel) for rel in autres)
        for rel in files:
            if verdict.get(rel) or rel in ambiants:
                poids[rel] = _cout_ambiant(mesure, ambiants, rel)
            elif rel in table:
                poids[rel] = table[rel]
            elif taux is not None:
                poids[rel] = taux * _taille(repo_root, rel)
            elif octets > 0:
                poids[rel] = budget * _taille(repo_root, rel) / octets
            else:
                poids[rel] = 0.0
        return poids
    intercept, pente = calibrate(table, repo_root)
    for rel in files:
        if verdict.get(rel) or rel in ambiants:
            poids[rel] = _cout_ambiant(mesure, ambiants, rel)
        elif rel in table:
            poids[rel] = table[rel]
        else:
            poids[rel] = intercept + pente * _taille(repo_root, rel)
    return poids


def _budget_residuel(mesure: dict, table: dict[str, float]) -> float | None:
    """Le budget residuel du corpus, ou None si la table n'a pas d'ancre.

    C'est le total mesure du run source, moins la somme des durees tabulees :
    la part du corpus que la table ne detaille pas. Negative ou nulle, elle
    ne dit rien -- on rend alors None (repli par modele).
    """
    ancre = mesure.get("corpus_total_seconds")
    if not isinstance(ancre, (int, float)) or isinstance(ancre, bool):
        return None
    residuel = float(ancre) - sum(table.values())
    return residuel if residuel > 0 else None


def ancre_manquante(repo_root: Path, relpath: str = COST_TABLE_RELPATH) -> bool:
    """La table est-elle depourvue d'ancre (repli biaise en vigueur) ?"""
    mesure = load_measure(repo_root, relpath)
    if not mesure.get("files"):
        return False
    return _budget_residuel(mesure, mesure["files"]) is None


def fondement(repo_root: Path, relpath: str = COST_TABLE_RELPATH) -> str:
    """Le fondement des poids, en clair : de quoi ils sont tires.

    - `taille` : aucune table -- le proxy historique (octets) ;
    - `budget_residuel` : table ancree -- durees mesurees et budget residuel
      du corpus, dont la somme reproduit le total mesure ;
    - `modele` : table sans ancre -- repli biaise, signale.
    """
    mesure = load_measure(repo_root, relpath)
    if not mesure.get("files"):
        return "taille"
    if _budget_residuel(mesure, mesure["files"]) is None:
        return "modele"
    return "budget_residuel"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--write-from",
        nargs="+",
        default=[],
        help="Rapports pytest --durations a convertir en table de couts",
    )
    parser.add_argument(
        "--cost-table",
        default=COST_TABLE_RELPATH,
        help="Chemin relatif de la table (defaut : scripts/ci/test_cost_table.json)",
    )
    parser.add_argument(
        "--repo-root", default="", help="Racine du depot (defaut : la racine du module)"
    )
    parser.add_argument(
        "--source",
        default="",
        help="Provenance inscrite dans la table (message libre)",
    )
    parser.add_argument(
        "--exclude-ambiant",
        action="store_true",
        help=(
            "Ecarter de la table ET de l'ancre les fichiers dont la duree "
            "depend de l'etat de la machine (API GitHub, journal local, "
            "worktrees) : leur mesure ne se transporte pas sur un runner CI"
        ),
    )
    parser.add_argument(
        "--corpus-total-seconds",
        type=float,
        default=None,
        help=(
            "Ancre EXTERNE : total mesure du corpus (secondes de temps de "
            "test), quand il ne vient pas du rapport lui-meme -- une "
            "observation de la CI, par exemple. Sans elle, l'ancre est la "
            "somme des durees du rapport, qui ne vaut que si le rapport "
            "couvre TOUT le corpus."
        ),
    )
    parser.add_argument(
        "--corpus-files",
        type=int,
        default=None,
        help="Nombre de fichiers couverts par l'ancre (defaut : l'effectif mesure)",
    )
    parser.add_argument(
        "--corpus-total-source",
        default="",
        help="Provenance de l'ancre : la MESURE dont elle est tiree",
    )
    parser.add_argument(
        "--politique-fusion",
        choices=POLITIQUES_FUSION,
        default="max",
        help=(
            "Comment fusionner les mesures d'un fichier mesure par plusieurs "
            "rapports : 'max' (la plus defavorable, defaut), 'min' (la plus "
            "basse : un accident de mesure ne survit pas), 'mediane', ou "
            "'dernier' (la mesure du rapport le plus recent)"
        ),
    )
    parser.add_argument(
        "--plafon-fichier",
        type=float,
        default=0.0,
        help=(
            "Duree maximale acceptee pour un fichier (secondes). Au-dela, la "
            "mesure est refusee : le fichier n'entre ni dans la table ni dans "
            "l'ancre. Defaut : le tiers du corpus (une jambe entiere)"
        ),
    )
    args = parser.parse_args(argv)

    repo_root = (
        Path(args.repo_root).resolve()
        if args.repo_root
        else Path(__file__).resolve().parents[2]
    )

    if not args.write_from:
        mesure = load_measure(repo_root, args.cost_table)
        table = mesure.get("files", {})
        if not table:
            print("table absente ou illisible : la repartition retombe sur la taille")
            return 1
        total = sum(table.values())
        print(f"table : {len(table)} fichier(s), {total:.1f} s cumulees")
        ancre = mesure.get("corpus_total_seconds")
        if isinstance(ancre, (int, float)) and not isinstance(ancre, bool):
            budget = _budget_residuel(mesure, table)
            print(
                f"ancre : {ancre:.1f} s mesurees sur {mesure.get('corpus_files', '?')} "
                f"fichier(s) -- budget residuel {budget:.1f} s"
                if budget is not None
                else f"ancre : {ancre:.1f} s -- budget residuel nul ou negatif"
            )
            origine = mesure.get("corpus_total_source")
            if origine:
                print(f"  provenance de l'ancre : {origine}")
        else:
            print(
                "ancre ABSENTE : le repli par modele lineaire s'applique, et il "
                "surestime les fichiers non mesures (voir la docstring du module)"
            )
        for rel, valeur in sorted(table.items(), key=lambda item: -item[1])[:20]:
            print(f"  {valeur:8.2f} s  {rel}")
        return 0

    totaux: dict[str, float] = {}
    lus: list[str] = []
    mesures: dict[str, list[tuple[int, float]]] = {}
    for rang, nom in enumerate(args.write_from):
        rapport = Path(nom)
        try:
            texte = rapport.read_text(encoding="utf-8", errors="replace")
        except OSError:
            print(f"rapport illisible : {rapport}", file=sys.stderr)
            return 2
        part = parse_durations(texte)
        if not part:
            print(
                f"aucune duree lue dans {rapport} : le format `--durations` a-t-il change ?",
                file=sys.stderr,
            )
            continue
        lus.append(rapport.name)
        for rel, valeur in part.items():
            # Deux rapports peuvent couvrir le meme fichier : la fusion suit
            # la politique demandee (jamais la somme -- qui compterait deux
            # fois le meme test).
            mesures.setdefault(rel, []).append((rang, valeur))
    totaux = _fusionner(mesures, args.politique_fusion)
    if not totaux:
        print("aucune duree lue dans les rapports", file=sys.stderr)
        return 1
    source = args.source or "rapport(s) pytest --durations : " + ", ".join(lus)
    # La population eligible : par defaut tout le run mesure. Sur demande,
    # les fichiers dont la duree depend de l'etat ambiant de la machine sont
    # ecartes -- de la table ET de l'ancre (leur duree locale ne vaut pas
    # celle d'un runner CI neuf).
    exclus: list[str] = []
    if args.exclude_ambiant:
        for rel in sorted(totaux):
            if est_ambiant(repo_root, rel):
                exclus.append(rel)
        for rel in exclus:
            totaux.pop(rel, None)
    # L'ancre est le total mesure du run source, TOUS fichiers confondus : les
    # fichiers sous le seuil ne sont pas discarded, ils sont comptes la.
    ancre = sum(totaux.values())
    source_ancre = (
        "rapport(s) pytest --durations : total des durees mesurees, moins les "
        "fichiers ambiants et les mesures refusees (population transportable)"
    )
    if args.corpus_total_seconds is not None:
        # Ancre EXTERNE : le total du corpus vient d'une autre mesure (une
        # observation de la CI, typiquement). Elle doit dire de quoi elle
        # est tiree : une ancre sans provenance n'est pas une mesure.
        if not args.corpus_total_source:
            print(
                "ancre externe sans provenance : "
                "--corpus-total-source est obligatoire",
                file=sys.stderr,
            )
            return 2
        ancre = float(args.corpus_total_seconds)
        source_ancre = args.corpus_total_source
    # Le PLAFOND d'un fichier se lit dans la meme unite que la mesure : au
    # dela d'une jambe entiere, la mesure est un accident, pas un cout. Le
    # fichier est alors REFUSE : il ne rentre ni dans la table ni dans
    # l'ancre, et son poids revient au budget residuel -- comme un fichier
    # jamais mesure. Une mesure refusee n'est pas une mesure : la propager
    # est pire que de l'ignorer.
    if args.plafon_fichier > 0:
        plafond = args.plafon_fichier
    elif ancre >= ANCRE_MINIMALE:
        plafond = PART_MAX_FICHIER * ancre
    else:
        # Corpus trop petit pour qu'une part soit signifiante : aucune mesure
        # n'est refusee sur ce critère.
        plafond = float("inf")
    refuses = {
        rel: valeur for rel, valeur in totaux.items() if valeur > plafond
    }
    for rel in refuses:
        totaux.pop(rel, None)
    if args.corpus_total_seconds is None:
        ancre = sum(totaux.values())
    tabules = {rel: valeur for rel, valeur in totaux.items() if valeur >= SEUIL_TABLE}
    # Le taux du CORPUS : le budget residuel -- la part mesuree que la table
    # ne detaille pas -- reparti sur les octets des fichiers non tabules. Il
    # est inscrit dans la table, pour qu'une portee restreinte ne rafle pas
    # tout le budget du corpus (revue du 23/12 sur #33593).
    budget_residuel = ancre - sum(tabules.values())
    octets_non_tabules = sum(
        _taille(repo_root, rel) for rel in totaux if rel not in tabules
    )
    taux = (
        budget_residuel / octets_non_tabules
        if budget_residuel > 0 and octets_non_tabules > 0
        else None
    )
    effectif = (
        args.corpus_files if args.corpus_files else len(totaux) + len(refuses)
    )
    # Le cout REALISTE d'un fichier ecarte : le cout MOYEN mesure d'un
    # fichier du corpus (ancre / effectif). C'est une mesure, pas un modele,
    # et elle est HORS du budget residuel : les fichiers ambiants ne se
    # repartissent pas le budget des autres.
    cout_ambiant = (ancre / effectif) if effectif else 0.0
    chemin = write_table(
        repo_root,
        tabules,
        source,
        args.cost_table,
        corpus_total_seconds=ancre,
        corpus_files=effectif,
        corpus_total_source=source_ancre,
        excluded_files=exclus,
        ambient_costs={rel: cout_ambiant for rel in exclus} if exclus else None,
        refused_files=refuses,
        taux_par_octet=taux,
    )
    print(
        f"table ecrite : {chemin} ({len(tabules)} fichier(s) tabules, "
        f"{sum(tabules.values()):.1f} s -- ancre {ancre:.1f} s sur "
        f"{effectif} fichier(s)"
        + (f", {len(exclus)} ecarte(s) pour dependance ambiante "
           f"(cout retenu {cout_ambiant:.2f} s par fichier)" if exclus else "")
        + (f", {len(refuses)} mesure(s) refusee(s) au-dela de {plafond:.1f} s"
           if refuses else "")
        + (f", taux du corpus {taux:.3e} s/octet" if taux is not None else "")
        + ")"
    )
    print(f"  provenance de l'ancre : {source_ancre}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
