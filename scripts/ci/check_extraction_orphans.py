"""Garde extraction-orphelins (#13902) : une PR qui supprime ou deplace un
fichier ne doit pas laisser de consommateur pendouillant.

Defaut ferme (dispatch c0023 sur #13902, contrat de maintenance des
sous-modules) : « le controle qui empeche l'extraction d'orphaniser un carnet
consommateur ». Quand une PR retire un fichier de l'arbre -- extraction vers
un sous-module, deplacement de serie, renommage -- chaque fichier restant qui
referencait l'ancien chemin devient un orphelin : lien de navigation mort,
cle de baseline pointant dans le vide, import casse. L'incident fondateur du
cote de la voie rapide : #27119, ou le deplacement 17b-17f a laisse pendre
la baseline de densite pedagogique, le README Actuariat, un doc curriculum
et un deck de slides -- chacun repare a la main dans un commit de rattrapage.

Principe : le verdict est BORNE AU DIFF (base...head). La garde ne regarde
que les chemins SUPPRIMES ou DEPLACES par la PR courante, puis verifie que
l'arbre resultant ne les reference plus. Elle ne peut donc pas heriter d'un
rouge de la base, et une PR qui ne supprime rien est verte par construction.

Formes de reference reconnues, pour un chemin supprime P et un consommateur
C (toutes en slashs POSIX, convention du depot pour liens, cles JSON et
YAML) :
  1. chemin complet          : P tel quel (cles de baseline repo-relatives) ;
  2. chemin relatif          : relpath(dirname(C) -> P), la forme d'un lien
                               markdown entre voisinage (couvre le lien
                               same-dir, qui se reduit au basename) ;
  3. queue deux-composantes  : parent/basename (cles serie-relatives) ;
  4. basename seul           : uniquement si le basename NE RESOUT PAS a un
                               fichier existant relatif a C -- un lien
                               `](X.ipynb)` dont la cible disparait est un
                               orphelin certain, un basename qui resolve
                               (voisin deplace ensemble) n'en est pas un.
                               Une mention de NOM (bare basename hors cible
                               de lien) n'est pas une reference : seule une
                               cible `](basename)` compte.

Couverture par occurrence : pour CHAQUE forme, une occurrence n'est signalee
que si son token -- etendu vers la gauche sur les caracteres valides d'un
chemin -- ne RESOUT PAS (repo-relative ou relative a C) vers un fichier blob
de l'arbre. Ceci ferme la classe de faux positif mesuree en re-jouant la
garde sur la tete REPAREE de #27119 : un consommateur corrige qui porte le
nouveau chemin (`.../GameTheory-17-MultiAgent-RL/GameTheory-17b-....ipynb`)
contient le basename comme suffixe et etait re-signalé a tort.

Resolution par la RACINE DES CARNETS : deux registres portent des valeurs
RELATIVES a MyIA.AI.Notebooks/ (le baseline de couverture de navigation,
les registres de jumeaux) -- leur reference se lit depuis la racine des
carnets, pas depuis la racine du depot. Cette resolution est RESTREINTE :
aux registres concernes, aux tokens de forme CHEMIN (un nom seul ne designe
pas une position) et sans echappement par `..`. Sans ces garde-fous, un
`](README.md)` vers un README SUPPRIME passait pour couvert parce qu'un
README homonyme existait a la racine des carnets (collision mesuree, revue
#30049) ; un `](../README.md)` remontait jusqu'a la racine du depot.

Limites documentees : une mention de PROSE sans extension (le stem du
fichier) n'est pas attrapee ; les formes en backslash ne sont pas cherchees
(le depot ecrit ses chemins en slashs) ; les artefacts derives regeneres par
l'automatisation (COURSE_CATALOG.generated.*, translations/, le frontmatter
Quarto _quarto.yml, les pages de parcours generees par generate_parcours.py,
et le census Pyodide) sont exclus -- leur regeneration a lieu au merge, pas
dans la PR (mesure #27538 ; #29328 : un renommage qui retire un chemin
reference par ces artefacts ne doit pas rougir la PR).

Surface d'un carnet : un .ipynb n'est consommateur que par ce qui s'y REND --
la source de ses cellules et ses sorties de type riche (text/markdown,
text/html). Une sortie `stream` ou `text/plain` est affichee dans un bloc
`<pre>` : le nom de fichier qu'elle contient y est montre, pas suivi (meme
argument que l'exemption basename YAML). Une sortie `error` n'est pas lue non
plus : son traceback est le compte rendu d'une execution PASSEE (revue #30557,
R4). Mesure #30531 : trois constats
portes par des sorties `stream` alors que les sources etaient deja correctes
ou le devenaient, et que les regles C.2 / regle 6 interdisent de rafraichir
une sortie a la main. Un blob illisible rend son texte entier (fail-closed) ;
une cellule malformee rend son JSON brut, cellule par cellule (fail-closed
par cellule, revue #30557, R2).

Sorties : rc=0 propre ; rc=1 orphelins trouves ; rc=2 panne d'instrument
(git injoignable, rev introuvable, trame batch incomplete). --self-test :
pre-controle du moteur (matcher, resolution, exclusions, parsing) sans depot
-- un detecteur qui ne prouve pas qu'il tire est indiscernable d'un detecteur
debranche (lecon #11685/#12817, pattern pre_argv de la TRANCHE54).
"""

from __future__ import annotations

import argparse
import datetime
import json
import os
import posixpath
import re
import subprocess
import sys

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

# Artefacts regeneres par l'automatisation au merge : une PR de renommage les
# laisse volontairement en retard sur la branche (catalogue byte-identique a
# main, cf catalog-pr-hygiene ; traductions derivees, cf #27538).
DERIVED_PREFIXES = ("translations/",)
DERIVED_BASENAME_PREFIXES = ("COURSE_CATALOG.generated", "CURRICULUM.generated")

# Fichiers derives par CHEMIN EXACT ou BASENAME exact (pas de prefixe de
# repertoire, pour garder le temoin negatif du self-test) :
#  - _quarto.yml : le frontmatter Quarto, genere (chaque projet en porte un) ;
#  - les 5 pages de parcours de docs/curriculum/ generees par
#    generate_parcours.py (ids du dictionnaire PARCOURS).
# #29328 : un renommage qui retire un chemin reference par l'un de ces
# artefacts ne doit pas rougir la PR (16 constats sur la tete be77a14b11,
# tous portes par _quarto.yml et docs/curriculum/genai.md).
#
# Census Pyodide (#27538, #30004) : `pyodide-eligibilite.md` et
# `pyodide-refus.tsv` sont GENERES, et leur seul regenerateur designe est
# `derived-pages-cron.yml` sur main (l.180/205 ; `--out` / `--refus-out` de
# `pyodide_eligibility_report.py`). Une branche en porte les octets de main a
# l'identique (decision ai-01 du 2026-12-03, comme COURSE_CATALOG) : elle ne
# peut donc PAS y aligner un renommage de carnet -- c'est le cron, au merge,
# qui les regenere. Les compter comme consommateurs vivants rendait rouge
# toute PR renommant un carnet censé : 4 constats sur la tete 4f398b9bd018 de
# #27538, tous dans `pyodide-refus.tsv`, alors que la PR n'y touche pas.
DERIVED_EXACT_BASENAMES = frozenset({"_quarto.yml"})
DERIVED_EXACT_PATHS = frozenset({
    "docs/curriculum/genai.md",
    "docs/curriculum/ia-classique.md",
    "docs/curriculum/ia-symbolique.md",
    "docs/curriculum/recherche.md",
    "docs/curriculum/trading.md",
    "docs/reference/pyodide-eligibilite.md",
    "docs/reference/pyodide-refus.tsv",
})

# Racine des carnets (classe 1 du rejeu #29851) : les cles/valeurs des
# baselines de navigation (check_notebook_nav_coverage.py) et les etiquettes
# `family:` des registres de jumeaux sont relatives a cette racine, pas a la
# racine du depot ni au dossier du consommateur. Une valeur baseline
# `Physics/Physique-01-X.ipynb` denote `MyIA.AI.Notebooks/Physics/...`.
# Sans cette racine de resolution, la forme `tail` etait tiree alors que le
# nouveau chemin -- resolu par cette racine -- existe.
NOTEBOOKS_ROOT = "MyIA.AI.Notebooks"

# Consommateurs dont les valeurs sont RELATIVES a la racine des carnets :
# le baseline de couverture de navigation (cles/valeurs relatives a
# MyIA.AI.Notebooks/, convention de check_notebook_nav_coverage.py) et les
# registres de jumeaux (etiquette `family:`). La resolution par la racine
# des carnets n'a de sens QUE la : appliquée a tout consommateur et toute
# forme, elle couvrait un lien same-dir vers un README supprime dès qu'un
# README homonyme existait a la racine des carnets (collision, revue #30049).
NOTEBOOKS_RELATIVE_CONSUMERS = frozenset({
    "scripts/tests/baseline_nb_nav_coverage.json",
})
NOTEBOOKS_RELATIVE_PREFIXES = ("scripts/notebook_tools/twin_pairs.d/",)

# Chemins figes (classe 2 du rejeu #29851), alignes sur l'organe sœur
# move_subtree.py (EXCLUDED_PREFIXES + EXCLUDED_FILES, mesure du deplacement
# de Physique, #28764) : des fixtures de test figes et l'organe + son test,
# qui nomment un sous-arbre source qui doit le rester. Ce ne sont pas des
# consommateurs vivants -- les exposer bloquerait tout deplacement.
EXCLUDED_PREFIXES = ("scripts/tests/fixtures/",)
EXCLUDED_FILES = frozenset({
    "scripts/notebook_tools/move_subtree.py",
    "scripts/notebook_tools/tests/test_move_subtree.py",
})

# Deux classes de registres d'historique mesurees sur la tranche Geometry de
# #29533 (tete 9019c037e03 de #30518), 13 constats que la branche ne pouvait
# pas lever honnetement :
#
# - le PLAN DE REALLOCATION (livrable de la PR 1 de #29533 ; chemin exact,
#   voir REALLOCATION_PLANS)
#   est une table « ancien chemin, destination, motif ». Sa premiere colonne
#   est PAR DEFINITION l'ancien chemin : la reecrire vers la destination ferait
#   mentir le plan sur ce qu'il ordonne d'executer -- c'est le rename-ledger
#   sous un autre nom ;
# - l'ARTEFACT DE RESULTAT DATE (`scripts/results/*_<AAAA-MM-JJ>.json`) est
#   une mesure d'un jour donne : un `rescan_date` decrit le depot tel qu'il
#   etait cette date. Re-ecrire les chemins qu'il a lus a la date du scan
#   falsifie la mesure (regle 6 : jamais hand-editer une sortie).
#
# Les deux gardes restent etroites : un autre document de la serie (un README
# qui liste un arbre) reste un consommateur vivant, et un fichier de results
# SANS date reste un consommateur vivant.
#
# Bornage (revue #30557, R1 et R3) :
# - le plan de reallocation et le rapport d'audit gele sont exemptes par CHEMIN
#   EXACT : ils gardent les chemins tels qu'observes et ne sont pas des
#   consommateurs vivants. Un document vivant au meme suffixe ne doit pas
#   echapper silencieusement a la garde ;
# - la date d'un artefact de resultat doit etre une date de CALENDRIER valide
#   et pas dans le futur : `x_2026-13-99.json` n'est pas une mesure d'un jour
#   donne.
REALLOCATION_PLANS = frozenset({
    "MyIA.AI.Notebooks/SymbolicAI/Lean/LEAN_REALLOCATION.md",
    "docs/transients/2026-08-13-10678-interp-positioning-audit.md",
})
DATED_RESULTS_PREFIX = "scripts/results/"
DATED_RESULTS_RE = re.compile(r"^.*_(\d{4}-\d{2}-\d{2})\.\w+$")

# Extensions dont le contenu n'est pas du texte cherchable.
BINARY_SUFFIXES = {
    ".png", ".jpg", ".jpeg", ".gif", ".ico", ".pdf", ".zip", ".7z", ".gz",
    ".wasm", ".exe", ".dll", ".so", ".dylib", ".woff", ".woff2", ".ttf",
    ".otf", ".bin", ".parquet", ".npy", ".npz", ".pkl", ".pt", ".onnx",
    ".svgz", ".mp4", ".webm", ".wav", ".snappy", ".zst",
}

MAX_CONSUMER_BYTES = 10 * 1024 * 1024

# Sorties de carnet RENDUES comme contenu : leur texte est interprete (un lien
# markdown ou un <a href> y est vivant). Les sorties `stream` et `text/plain`
# sont affichees en bloc `<pre>` : un nom de fichier y est du texte montre, pas
# une cible -- meme argument que l'exemption basename des .yaml.
NOTEBOOK_RICH_MIMES = ("text/markdown", "text/html")

# Caracteres sur lesquels un token-chemin s'etend vers la gauche depuis une
# occurrence d'aiguille. Tout caractere hors de ce set (guillemets,
# espaces, parentheses...) borne le token : c'est un delimiteur de contexte.
_PATH_CHARS = set(
    "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789._-/:~")


class InstrumentFailure(Exception):
    """Panne d'instrument : rc=2, distinct d'un orphelin (rc=1).

    La docstring du module annonce rc=2 pour une panne d'instrument ; le
    `SystemExit` d'avant rendait rc=1 -- un instrument casse se faisait
    passer pour un verdict de fond (revue #30049).
    """


def git(*args: str) -> str:
    """git en mode texte ; toute panne leve (rc=2 en amont).

    `core.quotePath=false` (#28809) : le drapeau est ici pour toute la
    famille d'appels, y compris ceux qui emettent des chemins -- un chemin
    accentue sortirait cite, ne correspondrait a aucun consommateur, et la
    garde rendrait un vert muet.
    """
    r = subprocess.run(
        ["git", "-c", "core.quotePath=false", "-C", REPO_ROOT, *args],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    if r.returncode != 0:
        raise InstrumentFailure(
            f"git {' '.join(args)} -> rc={r.returncode}: {r.stderr.strip()}")
    return r.stdout


def is_notebooks_relative_consumer(path: str) -> bool:
    """Vrai pour un registre dont les valeurs sont relatives aux carnets."""
    return (path in NOTEBOOKS_RELATIVE_CONSUMERS
            or any(path.startswith(p) for p in NOTEBOOKS_RELATIVE_PREFIXES))


def resolves_under_notebooks_root(token: str, tree_files: set[str]) -> bool:
    """Vrai si `token` designe un fichier vivant sous MyIA.AI.Notebooks/.

    Trois garde-fous (revue #30049) :
    - FORME DE CHEMIN : le token doit porter un separateur. Un nom seul
      (`README.md`) ne designe pas une position dans l'arborescence des
      carnets ; sans cette condition, un README homonyme a la racine des
      carnets couvrait un lien same-dir vers un README SUPPRIME ;
    - PAS D'ECHAPPEMENT : un token qui remonte sort de la racine des
      carnets (`../README.md` resolvait la racine DU DEPOT) ;
    - la cible doit exister dans l'arbre.
    """
    if "/" not in token:
        return False
    joined = posixpath.normpath(posixpath.join(NOTEBOOKS_ROOT, token))
    if not joined.startswith(NOTEBOOKS_ROOT + "/"):
        return False
    return joined in tree_files


def is_derived(path: str) -> bool:
    name = posixpath.basename(path)
    return (name in DERIVED_EXACT_BASENAMES
            or path in DERIVED_EXACT_PATHS
            or any(path.startswith(p) for p in DERIVED_PREFIXES)
            or any(name.startswith(b) for b in DERIVED_BASENAME_PREFIXES))


def is_dated_results_artifact(path: str) -> bool:
    """Vrai pour un ARTEFACT DE RESULTAT DATE : une mesure d'un jour donne.

    Trois conditions, toutes necessaires (revue #30557, R3) :

    - le chemin est sous `scripts/results/` : un fichier date ailleurs dans
      l'arbre reste un consommateur vivant ;
    - la date du suffixe est une date de CALENDRIER valide -- le motif de nom
      seul acceptait `x_2026-13-99.json` ;
    - elle n'est pas dans le futur : un artefact date d'un jour qui n'est pas
      encore arrive ne decrit pas le depot tel qu'il etait ce jour.

    Portee assume : l'exemption est une CLASSE (tout `scripts/results/*` dont
    le nom porte une date passee), pas une liste de fichiers. Un consommateur
    reellement casse qui porterait un tel nom ne serait pas signale ; c'est le
    prix pour ne pas reecrire une mesure (regle 6).
    """
    if not path.startswith(DATED_RESULTS_PREFIX):
        return False
    m = DATED_RESULTS_RE.match(posixpath.basename(path))
    if not m:
        return False
    try:
        day = datetime.date.fromisoformat(m.group(1))
    except ValueError:
        return False
    return day <= datetime.date.today()


def is_historical_record(path: str) -> bool:
    """Vrai pour un registre d'HISTORIQUE, qui n'est pas un consommateur vivant.

    Un rename-ledger enregistre PAR DEFINITION les anciens chemins (c'est son
    objet), un snapshot de PRs fermées capture un état passé : leurs references
    a un chemin retire ne sont pas des liens morts. Les signaler bloquerait
    tout deplacement (le ledger existe precisement pour garder la trace du
    deplace) -- faux positif mesure en re-jouant la garde sur la tete reparee
    de #27119 : `rename-ledger.tsv` (et `rename-ledger.d/`, #30717) et le snapshot `list_closed_unmerged_prs`.
    Les exclure ne falsifie rien : on ne reecrit pas l'historique pour apaiser
    un linter, on declare qu'un registre n'est pas un consommateur.

    Alignement avec l'organe sœur move_subtree.py (mesure du deplacement de
    Physique, #28764) : les fixtures figes sous `scripts/tests/fixtures/` et
    l'organe + son test -- qui nomment un sous-arbre source qui doit le rester
    -- ne sont pas des consommateurs vivants non plus.

    Records nommes (cf. REALLOCATION_PLANS) et artefact de resultat date
    (cf. is_dated_results_artifact). Voir les constantes et leur motif.
    """
    name = posixpath.basename(path)
    if "rename-ledger" in name or path.startswith("docs/reference/rename-ledger.d/"):
        return True
    if path in REALLOCATION_PLANS:
        return True
    if is_dated_results_artifact(path):
        return True
    if "fixtures" in path.split("/") and "snapshot" in name:
        return True
    if any(path.startswith(p) for p in EXCLUDED_PREFIXES):
        return True
    return path in EXCLUDED_FILES


def notebook_living_text(blob: str) -> str:
    """Surface VIVANTE d'un carnet : ce qui s'y rend comme contenu.

    Un carnet se lit comme un document rendu. Ce qui y fait reference est donc
    ce que le rendu interprete : la SOURCE de chaque cellule (markdown rendu en
    liens, code qui ouvre un fichier) et les sorties de type riche
    (`text/markdown`, `text/html`), affichees telles quelles. Une sortie
    `stream` ou `text/plain` est du texte dans un bloc `<pre>` : le nom de
    fichier qu'elle contient est montre, pas suivi -- meme argument que
    l'exemption basename des .yaml (un `](x)` y est une citation en prose).

    Mesure fondatrice (#30531) : trois constats portes par des sorties
    `stream` recopiees d'une execution anterieure, alors que la SOURCE de ces
    carnets est deja correcte (ou le devient par la PR). Rafraichir la sortie
    n'est pas possible localement (GPU AudioGen pour l'un, service TTS pour
    l'autre), et C.2 / regle 6 interdisent d'editer une sortie a la main : une
    garde qui exige l'impossible rougit pour toujours.

    Fail-closed, PAR CELLULE (revue #30557, R2) : le fail-closed d'avant ne
    valait que par blob -- un carnet JSON VALIDE mais malforme perdait sa
    surface en silence (une cellule non-dict etait sautee, une entree de
    `source` non-str etait jetee : `{"cells": ["open('old/x.txt')"]}` rendait
    un texte vivant VIDE). Desormais une cellule malformee, ou une entree de
    `source` illisible, rend son `json.dumps` : l'absence de lecture d'une
    cellule ne vaut pas exemption.

    Une sortie `error` n'est pas lue non plus (revue #30557, R4) : son
    traceback est le compte rendu d'une execution PASSEE, affiche en bloc et
    jamais suivi -- meme argument que `stream`. La SOURCE de la cellule est,
    elle, lue : c'est par elle qu'un chemin ouvert par le code est signale.
    """
    try:
        nb = json.loads(blob)
    except (json.JSONDecodeError, ValueError):
        return blob
    if not isinstance(nb, dict):
        return blob
    cells = nb.get("cells")
    if not isinstance(cells, list):
        return blob
    parts: list[str] = []

    def rendu(valeur: object) -> str:
        """Texte d'une valeur lue ; une valeur illisible rend son JSON brut."""
        if isinstance(valeur, str):
            return valeur
        return json.dumps(valeur, ensure_ascii=False)

    for cell in cells:
        if not isinstance(cell, dict):
            parts.append(rendu(cell))
            continue
        src = cell.get("source")
        if src is not None:
            if isinstance(src, list):
                parts.extend(rendu(s) for s in src)
            else:
                parts.append(rendu(src))
        outputs = cell.get("outputs")
        if outputs is None:
            continue
        if not isinstance(outputs, list):
            parts.append(rendu(outputs))
            continue
        for out in outputs:
            if not isinstance(out, dict):
                parts.append(rendu(out))
                continue
            data = out.get("data")
            if not isinstance(data, dict):
                continue
            for mime in NOTEBOOK_RICH_MIMES:
                payload = data.get(mime)
                if payload is not None:
                    parts.append(rendu(payload))
    return "\n".join(parts)


def parse_name_status(out: str) -> tuple[set[str], dict[str, str]]:
    """Extrait (supprimes, renommages old->new) d'un `diff --name-status`."""
    removed: set[str] = set()
    renames: dict[str, str] = {}
    for line in out.splitlines():
        if not line.strip():
            continue
        parts = line.split("\t")
        status, rest = parts[0], parts[1:]
        if status.startswith("R") and len(rest) >= 2:
            renames[rest[0]] = rest[1]
            removed.add(rest[0])
        elif status.startswith("D") and rest:
            removed.add(rest[0])
    return removed, renames


def needles_for(removed: str, consumer: str, resolver) -> list[tuple[str, str]]:
    """Formes de reference a `removed` cherchables dans `consumer`.

    Rend les couples (forme, aiguille) ; la forme sert au rendu, l'aiguille au
    match. Le basename est TOUJOURS suffixe de l'aiguille -- c'est le
    pre-filtre du scan.
    """
    base = posixpath.basename(removed)
    out: list[tuple[str, str]] = []
    if removed != consumer:
        out.append(("path", removed))
    cdir = posixpath.dirname(consumer)
    rel = os.path.relpath(removed, cdir if cdir else ".").replace(os.sep, "/")
    if rel != removed:
        out.append(("relpath", rel))
    tail = "/".join(removed.split("/")[-2:])
    if tail != removed and tail != rel:
        out.append(("tail", tail))
    if not resolver(base, consumer):
        out.append(("basename", base))
    return [(f, n) for f, n in out if n]


def occurrence_uncovered(blob: str, needle: str, consumer_dir: str,
                         tree_files: set[str], require_link: bool = False,
                         notebooks_relative: bool = False,
                         live_tails: set[str] | None = None) -> bool:
    """Vrai si AU MOINS une occurrence de `needle` n'est pas couverte.

    Une occurrence est COUVERTE quand son token -- l'aiguille etendue vers
    la gauche sur les caracteres de chemin -- resolve (repo-relative ou
    relative au consommateur) vers un blob vivant de l'arbre. Ferme le faux
    positif mesure sur #27119 tete reparee : le nouveau chemin contient le
    basename comme suffixe, il ne doit pas etre re-signe. Strictement plus
    etroit qu'un test de sous-chaine : aucune occurrence couverte n'ajoute
    de finding, seules les occurrences non couvertes comptent.

    require_link (forme basename seule) : une occurrence ne compte que si elle
    est une CIBLE de lien markdown (precedee de `](`). Un bare basename dans
    la prose est un NOM, pas une reference qui puisse pendre -- ferme la classe
    des mentions de nom mesuree sur #27119 tete reparee (README consommateurs
    du lake, material-map). Limitation declaree : une reference basename hors
    contexte markdown (un open() en Python) est hors scope ; elle est couverte
    par les formes path/relpath/tail des qu'elle porte un chemin.

    notebooks_relative : le consommateur est un registre dont les valeurs
    sont relatives a la racine des carnets (baseline de navigation,
    registres de jumeaux). SEUL cas ou une occurrence peut en outre
    resoudre sous MyIA.AI.Notebooks/ (classe 1, revue #30049).

    live_tails (forme `tail` seule) : les deux derniers segments d'un chemin
    designent le FICHIER, pas son parent. Une citation qui nomme un fichier
    du lac (`Linear/DimensionFinie.lean`) reste exacte quand le lac entier
    demenage : le token ne resout plus depuis le consommateur, mais un blob
    vivant porte toujours cette queue. Mesure fondatrice (tranche LINEAR de
    #29533, PR #30452) : une cellule du carnet Lean-11c cite ce fichier DU
    LAC, qui a suivi le lac vers SciencesCalcul ; la signaler exigerait une
    re-execution Lean pour reformuler une citation que le deplacement n'a
    pas rendue fausse.

    Les queues fournies sont deja BORNEES PAR UNICITE (revue #30452, R1) :
    une queue portee par plusieurs fichiers ne designe pas un fichier et ne
    couvre donc rien. Ici `live_tails` est un ensemble de queues UNIQUES.

    `live_tails` ne s'applique JAMAIS a un consommateur `notebooks_relative` :
    dans un registre dont les valeurs sont relatives a la racine des carnets,
    une valeur dont la cible a demenage est une entree BASELINE PERIMEE, pas
    une citation qui a suivi son parent -- c'est la classe de defaut que
    l'organe existe pour attraper (temoin positif
    `test_baseline_racine_carnets_stale_signalee`).
    """
    start = 0
    while True:
        i = blob.find(needle, start)
        if i < 0:
            return False
        j = i + len(needle)
        if require_link and blob[max(0, i - 2):i] != "](":
            start = j
            continue
        k = i
        while k > 0 and blob[k - 1] in _PATH_CHARS:
            k -= 1
        token = blob[k:j]
        resolved = (posixpath.normpath(token) in tree_files
                    or posixpath.normpath(
                        posixpath.join(consumer_dir, token)) in tree_files)
        if not resolved and notebooks_relative:
            resolved = resolves_under_notebooks_root(token, tree_files)
        if (not resolved and live_tails is not None and not notebooks_relative
                and needle in live_tails):
            resolved = True
        if not resolved:
            return True
        start = j


def parse_batch(data: bytes, shas: list[str]) -> tuple[dict[str, bytes], set[str]]:
    """Parse la sortie `git cat-file --batch` par TAILLE, en octets.

    Chaque enregistrement est `<sha> <type> <size>\n` suivi de <size> octets
    de contenu et d'un `\n`. On avance un curseur d'octets en respectant
    `size` -- jamais un split par lignes : un blob multi-octets (accents) ou
    charge en newlines ne desynchronise pas la trame. C'est ce que la trame
    batch textuelle d'origine cassait (entete nue sur un README de GenAI/Audio)
    ; la lecture par taille en est immune. Un objet absent rend `<sha> missing`
    (deux champs, pas de corps) : il est saute sans interrompre la trame.

    COMPLETUDE (classe 4, revue #30049) : `shas` est enfin UTILISE -- chaque
    SHA demande doit etre soit parse, soit explicitement absent (`missing`).
    Un `break` silencieux sur une trame tronquee rendait un dict partiel et la
    garde terminait en rc=0 avec scanned=0 : un instrument qui ne prouve pas
    qu'il tire est indiscernable d'un instrument debranche (lecon #11685).
    Une trame incomplete est une PANNE D'INSTRUMENT (rc=2), jamais un verdict.

    Rend (blobs, missing) : `missing` nomme les SHA que git a declares
    absents -- ils ne sont ni lus ni comptes dans `scanned`.
    """
    out: dict[str, bytes] = {}
    missing: set[str] = set()
    cur = 0
    n = len(data)
    while cur < n:
        nl = data.find(b"\n", cur)
        if nl < 0:
            raise InstrumentFailure("trame batch tronquee (en-tete sans fin de ligne)")
        parts = data[cur:nl].decode("ascii", "replace").split()
        if not parts:
            # ligne vide : fin de flux toleree, sinon trame illisible
            if nl + 1 >= n:
                break
            raise InstrumentFailure("trame batch illisible (ligne vide)")
        if len(parts) == 2 and parts[1] == "missing":
            out[parts[0]] = b""
            missing.add(parts[0])
            cur = nl + 1
            continue
        if len(parts) < 3:
            raise InstrumentFailure(f"trame batch illisible: {parts!r}")
        try:
            size = int(parts[2])
        except ValueError:
            raise InstrumentFailure(f"taille de blob illisible: {parts!r}")
        body = data[nl + 1:nl + 1 + size]
        if len(body) < size:
            raise InstrumentFailure("corps de blob tronque dans la trame batch")
        out[parts[0]] = body
        cur = nl + 1 + size + 1
    unresolved = [s for s in shas if s not in out]
    if unresolved:
        raise InstrumentFailure(
            f"trame batch incomplete: {len(unresolved)} SHA(s) demande(s) "
            f"non couvert(s) (ex. {unresolved[0]})")
    return out, missing


def self_test() -> int:
    """Pre-controle du moteur, sans depot (pattern pre_argv TRANCHE54)."""
    failures = []

    exists = {"a/b/keep.txt", "new/x.txt", "d/README.md"}

    def resolver(base: str, consumer: str) -> bool:
        cdir = posixpath.dirname(consumer)
        return posixpath.normpath(posixpath.join(cdir, base)) in exists

    # forme path + relpath + queue
    ns = parse_name_status("R100\told/x.ipynb\tnew/x.ipynb\nD\told/y.py\nM\tz.md\n")
    if ns[0] != {"old/x.ipynb", "old/y.py"} or ns[1] != {"old/x.ipynb": "new/x.ipynb"}:
        failures.append(f"parse_name_status: {ns}")
    n = needles_for("old/x.ipynb", "other/dir/c.md", resolver)
    forms = dict(n)
    if forms.get("path") != "old/x.ipynb" or forms.get("relpath") != "../../old/x.ipynb":
        failures.append(f"formes path/relpath: {forms}")
    if "tail" in forms:  # queue == chemin quand removed n'a qu'un etage
        failures.append(f"tail redondant: {forms}")
    # basename : resolu au voisinage -> absent ; non resolu -> present
    n2 = needles_for("a/b/keep.txt", "a/b/c.txt", resolver)
    if "basename" in dict(n2):
        failures.append("basename mal exemptee quand la cible resolve")
    n3 = needles_for("old/x.txt", "old/c.md", resolver)
    if dict(n3).get("basename") != "x.txt":
        failures.append(f"basename non rendue sur cible disparue: {dict(n3)}")
    # basename resolu par un voisin present : consommateur DEPLACE AVEC la
    # cible (old/x.txt et old/c.md partis ensemble vers new/)
    n4 = needles_for("old/x.txt", "new/c.md", resolver)
    if "basename" in dict(n4):
        failures.append("faux positif sur deplacement solidaire")
    # exclusions derivees
    if not is_derived("translations/genai/image.csv"):
        failures.append("translations/ non exclue")
    if not is_derived("docs/COURSE_CATALOG.generated.md"):
        failures.append("COURSE_CATALOG.generated non exclu")
    if not is_derived("MyIA.AI.Notebooks/GenAI/Audio/_quarto.yml"):
        failures.append("_quarto.yml (frontmatter genere) non exclu")
    if not is_derived("docs/curriculum/genai.md"):
        failures.append("page de parcours genai.md (generee) non exclue")
    if not is_derived("docs/curriculum/trading.md"):
        failures.append("page de parcours trading.md (generee) non exclue")
    if is_derived("docs/curriculum/symbolic-formalization.md"):
        failures.append("exclusion trop large")
    # census Pyodide : genere sur main par derived-pages-cron.yml, jamais
    # aligne par une branche (decision ai-01 du 2026-12-03, #30004)
    if not is_derived("docs/reference/pyodide-refus.tsv"):
        failures.append("census Pyodide (pyodide-refus.tsv) non exclu")
    if not is_derived("docs/reference/pyodide-eligibilite.md"):
        failures.append("census Pyodide (pyodide-eligibilite.md) non exclu")
    if is_derived("docs/reference/genai-services.md"):
        failures.append("exclusion du census debordee sur docs/reference/")
    # registres d'historique : pas des consommateurs vivants
    if not all(is_historical_record(f"docs/reference/rename-ledger{s}") for s in (".tsv", ".d/x.tsv")):
        failures.append("rename-ledger (gele ou .d/, #30717) non exclu (historique)")
    if not is_historical_record(
            "scripts/ci/tests/fixtures/list_closed_unmerged_prs_snapshot.json"):
        failures.append("snapshot fixtures non exclu (historique)")
    if not is_historical_record(
            "docs/transients/2026-08-13-10678-interp-positioning-audit.md"):
        failures.append("rapport d'audit gele non exclu (historique)")
    if is_historical_record(
            "docs/transients/2026-08-14-10678-interp-positioning-audit.md"):
        failures.append("l'exemption du rapport historique deborde sur un autre chemin")
    if is_historical_record("docs/curriculum/actuariat.json"):
        failures.append("consommateur vivant confondu avec un registre")
    if is_historical_record("scripts/tests/fixtures_x/notasnapshot.json"):
        failures.append("fixture non-snapshot confondu avec un registre")
    # plan de reallocation : la table « ancien chemin, destination, motif »
    # (tranche Geometry de #29533, #30518)
    if not is_historical_record(
            "MyIA.AI.Notebooks/SymbolicAI/Lean/LEAN_REALLOCATION.md"):
        failures.append("plan de reallocation non exclu (historique)")
    if is_historical_record("MyIA.AI.Notebooks/SymbolicAI/Lean/README.md"):
        failures.append("README de la serie confondu avec un plan de reallocation")
    # R1 (revue #30557) : l'exemption du plan est bornee au CHEMIN EXACT -- le
    # suffixe seul n'exempte rien.
    if is_historical_record("docs/PLAN_REALLOCATION.md"):
        failures.append("suffixe REALLOCATION.md exonere hors du plan mesure")
    if is_historical_record("MyIA/somewhere/notes_REALLOCATION.md"):
        failures.append("suffixe REALLOCATION.md exonere n'importe ou")
    # artefact de resultat date : une mesure d'un jour donne
    if not is_historical_record(
            "scripts/results/arxiv_rescan_2026-09-27.json"):
        failures.append("artefact de resultat date non exclu (historique)")
    if is_historical_record("scripts/results/ict24_gate24_rerun.json"):
        failures.append("artefact de resultat sans date confondu avec une mesure")
    # R3 (revue #30557) : la date doit etre de CALENDRIER et pas dans le futur ;
    # l'exemption reste bornee a scripts/results/.
    if is_historical_record("scripts/results/x_2026-13-99.json"):
        failures.append("date de calendrier impossible acceptee comme mesure")
    if is_historical_record("scripts/results/x_2999-01-01.json"):
        failures.append("date future acceptee comme mesure d'un jour passe")
    if is_historical_record("docs/notes_2026-09-27.json"):
        failures.append("fichier date hors de scripts/results/ exempte")
    # alignement move_subtree.py : fixtures figes + organe/test qui nomment
    # un sous-arbre source qui doit le rester
    if not is_historical_record(
            "scripts/tests/fixtures/tapis_replay_cases.json"):
        failures.append("fixture scripts/tests/fixtures/ non exclu (align #28764)")
    if not is_historical_record(
            "scripts/notebook_tools/tests/test_move_subtree.py"):
        failures.append("test_move_subtree.py non exclu (align #28764)")
    # couverture par occurrence : le nouveau chemin couvre le basename
    tree = {"new/x.txt", "other/keep.txt"}
    if occurrence_uncovered("voir [x](new/x.txt)", "x.txt", "", tree):
        failures.append("occurrence couverte par chemin neuf signalee (repo)")
    if occurrence_uncovered("[x](../new/x.txt)", "x.txt", "src", tree):
        failures.append("occurrence couverte par chemin neuf signalee (relatif)")
    if not occurrence_uncovered("voir x.txt ici", "x.txt", "a/b", tree):
        failures.append("occurrence nue non signalee")
    if not occurrence_uncovered(
            "[x](old/x.txt)", "old/x.txt", "a/b", tree):
        failures.append("occurrence sur ancien chemin non signalee")
    # forme basename : seule une CIBLE de lien `](basename)` compte
    if not occurrence_uncovered("[s](x.txt)", "x.txt", "a/b", tree,
                                require_link=True):
        failures.append("cible de lien basename non signalee")
    if occurrence_uncovered("voir x.txt ici", "x.txt", "a/b", tree,
                            require_link=True):
        failures.append("mention de nom basename signalee a tort")
    # queues vivantes (forme tail, tranche LINEAR de #29533) : une citation
    # lake-relative reste exacte quand le lac demenage en bloc -- un blob
    # vivant porte toujours la queue. Cinq temoins : la queue couverte, la
    # queue MORTE, la queue PARTAGEE (hors de l'ensemble), le registre
    # `notebooks_relative` (la regle ne s'y applique jamais) et l'appel sans
    # bornes (formes path/relpath : aucune couverture additionnelle).
    lake_tree = {
        "SciencesCalcul/AlgebreLineaire/linear_lean/Linear/DimensionFinie.lean",
        "d1/readme/MANIFEST.md", "d2/readme/MANIFEST.md"}
    lake_tails = {"Linear/DimensionFinie.lean"}
    if occurrence_uncovered("ouvre Linear/DimensionFinie.lean dans le lac",
                            "Linear/DimensionFinie.lean", "serie", lake_tree,
                            live_tails=lake_tails):
        failures.append("citation lake-relative couverte signalee (queue vivante)")
    if not occurrence_uncovered("ouvre Linear/Disparu.lean dans le lac",
                                "Linear/Disparu.lean", "serie", lake_tree,
                                live_tails=lake_tails):
        failures.append("queue morte couverte a tort")
    if not occurrence_uncovered("ouvre readme/MANIFEST.md",
                                "readme/MANIFEST.md", "serie", lake_tree,
                                live_tails=lake_tails):
        failures.append("queue partagee couverte a tort")
    if not occurrence_uncovered(
            "ouvre Linear/DimensionFinie.lean dans le lac",
            "Linear/DimensionFinie.lean", "serie", lake_tree,
            notebooks_relative=True, live_tails=lake_tails):
        failures.append("queue vivante appliquee a un registre notebooks_relative")
    if not occurrence_uncovered("ouvre Linear/DimensionFinie.lean dans le lac",
                                "Linear/DimensionFinie.lean", "serie", lake_tree):
        failures.append("queue couverte sans bornes fournies")
    # surface vivante d'un carnet (#30531) : la SOURCE et les sorties RICHES
    # sont rendues (liens vivants) ; `stream`/`text/plain` sont du texte en
    # bloc `<pre>` et ne pendent pas.
    nb_src = json.dumps({"cells": [{
        "cell_type": "markdown", "source": ["voir [x](x.txt)"],
        "outputs": []}]})
    if not occurrence_uncovered(notebook_living_text(nb_src), "x.txt",
                                "a/b", tree, require_link=True):
        failures.append("lien de SOURCE de carnet non signale")
    nb_path_src = json.dumps({"cells": [{
        "cell_type": "code", "source": ["open('old/x.txt')"],
        "outputs": []}]})
    if not occurrence_uncovered(notebook_living_text(nb_path_src),
                                "old/x.txt", "a/b", tree):
        failures.append("chemin ouvert par la SOURCE d'un carnet non signale")
    nb_stream = json.dumps({"cells": [{
        "cell_type": "code", "source": ["print('ok')"],
        "outputs": [{"output_type": "stream", "name": "stdout",
                     "text": ["produit par Audio-04-8-X.ipynb\n"]}]}]})
    if "Audio-04-8-X.ipynb" in notebook_living_text(nb_stream):
        failures.append("sortie stream traitee comme surface vivante")
    nb_plain = json.dumps({"cells": [{
        "cell_type": "code", "source": ["1"],
        "outputs": [{"output_type": "execute_result",
                     "data": {"text/plain": ["old/x.txt"]}}]}]})
    if "x.txt" in notebook_living_text(nb_plain):
        failures.append("sortie text/plain traitee comme surface vivante")
    nb_md_out = json.dumps({"cells": [{
        "cell_type": "code", "source": ["1"],
        "outputs": [{"output_type": "display_data",
                     "data": {"text/markdown": ["[x](x.txt)"]}}]}]})
    if not occurrence_uncovered(notebook_living_text(nb_md_out), "x.txt",
                                "a/b", tree, require_link=True):
        failures.append("lien d'une sortie text/markdown non signale")
    if notebook_living_text("{ pas du json") != "{ pas du json":
        failures.append("blob illisible: le carnet n'est pas fail-closed")
    if notebook_living_text('{"nbformat": 4}') != '{"nbformat": 4}':
        failures.append("dict sans cells: le carnet n'est pas fail-closed")
    # R2 (revue #30557) : le fail-closed est PAR CELLULE -- une cellule non-dict
    # ou une entree de `source` non-str rend son JSON brut au lieu d'etre
    # jetee en silence (`{"cells": ["open('old/x.txt')"]}` rendait un texte VIDE).
    nb_bad_cell = json.dumps({"cells": ["open('old/x.txt')"]})
    if not occurrence_uncovered(notebook_living_text(nb_bad_cell),
                                "old/x.txt", "a/b", tree):
        failures.append("cellule non-dict: surface vivante perdue (fail-open)")
    nb_bad_src = json.dumps({"cells": [{
        "cell_type": "code", "source": ["ok", 42], "outputs": []}]})
    if "42" not in notebook_living_text(nb_bad_src):
        failures.append("entree de source non-str jetee (fail-open)")
    nb_bad_src_path = json.dumps({"cells": [{
        "cell_type": "code", "source": {"path": "old/x.txt"}, "outputs": []}]})
    if not occurrence_uncovered(notebook_living_text(nb_bad_src_path),
                                "old/x.txt", "a/b", tree):
        failures.append("source non-liste illisible: surface vivante perdue")
    # R4 (revue #30557) : une sortie `error` est un traceback d'une execution
    # PASSEE -- affiche, pas suivi (meme argument que `stream`).
    nb_err = json.dumps({"cells": [{
        "cell_type": "code", "source": ["1"],
        "outputs": [{"output_type": "error", "ename": "FileNotFoundError",
                     "evalue": "old/x.txt",
                     "traceback": ["FileNotFoundError: old/x.txt"]}]}]})
    if "old/x.txt" in notebook_living_text(nb_err):
        failures.append("sortie error traitee comme surface vivante")
    # sortie riche en chaine (forme employee par nbformat pour les sorties
    # courtes) : le fail-closed par cellule n'a pas change la surface rendue.
    nb_md_str = json.dumps({"cells": [{
        "cell_type": "code", "source": "1",
        "outputs": [{"output_type": "display_data",
                     "data": {"text/html": "<a href=\"x.txt\">x</a>"}}]}]})
    if "x.txt" not in notebook_living_text(nb_md_str):
        failures.append("sortie text/html en chaine absente de la surface "
                        "vivante")
    # resolution racine carnets (classe 1 du rejeu #29851) : une valeur
    # baseline `Physics/X.ipynb` resolve sous MyIA.AI.Notebooks/
    tree_nb = {"MyIA.AI.Notebooks/Physics/Physique-01-X.ipynb"}
    if occurrence_uncovered('"Physics/Physique-01-X.ipynb"',
                            "Physique-01-X.ipynb", "scripts/tests", tree_nb,
                            notebooks_relative=True):
        failures.append("valeur baseline racine carnets non couverte")
    # classe 1 (revue #30049) -- collision : un `](README.md)` same-dir vers
    # un README SUPPRIME ne doit pas etre couvert par un README homonyme a la
    # racine des carnets ; le token n'est pas de forme CHEMIN.
    tree_collide = {"MyIA.AI.Notebooks/README.md",
                    "MyIA.AI.Notebooks/GenAI/Audio/X.ipynb"}
    if not occurrence_uncovered("[suite](README.md)", "README.md",
                                "MyIA.AI.Notebooks/GenAI/Audio", tree_collide,
                                notebooks_relative=True):
        failures.append("collision: README homonyme a la racine des carnets "
                        "couvre un lien same-dir vers un README supprime")
    # classe 1 (revue #30049) -- echappement : un token qui REMONTE sort de
    # la racine des carnets et ne doit pas y resoudre (il resolvait la racine
    # DU DEPOT).
    tree_esc = {"README.md"}
    if not occurrence_uncovered('"../README.md"', "README.md", "a/b", tree_esc,
                                notebooks_relative=True):
        failures.append("echappement par .. resolu par la racine des carnets")
    # classe 1 -- la resolution par la racine ne s'applique PAS a un
    # consommateur ordinaire (un README de serie ne resout pas sous la
    # racine des carnets) : le lien same-dir reste orphelin.
    if not occurrence_uncovered("[suite](README.md)", "README.md",
                                "MyIA.AI.Notebooks/GenAI/Audio", tree_collide):
        failures.append("resolution par la racine des carnets appliquee a un "
                        "consommateur ordinaire")
    # trame batch parsee par TAILLE (classe 4) : multi-lignes + missing
    frame = (b"abc123 blob 12\nline1\nline2\n\n"
             b"def456 missing\n")
    got, miss = parse_batch(frame, ["abc123", "def456"])
    if got.get("abc123") != b"line1\nline2\n":
        failures.append(f"parse_batch corps multi-lignes: {got!r}")
    if got.get("def456") != b"":
        failures.append("parse_batch missing non absorbe")
    if "def456" not in miss:
        failures.append("parse_batch missing non declare")
    # classe 4 (revue #30049) : trame tronquee ou incomplete = PANNE
    # D'INSTRUMENT (rc=2), jamais un dict partiel -> rc=0 avec scanned=0.
    try:
        parse_batch(b"abc123 blob 12\nline1\n", ["abc123"])
        failures.append("trame batch tronquee non detectee")
    except InstrumentFailure:
        pass
    try:
        parse_batch(b"abc123 blob 3\nabc\n", ["abc123", "def456"])
        failures.append("trame batch incomplete non detectee")
    except InstrumentFailure:
        pass

    for f in failures:
        print(f"SELF-TEST FAIL: {f}")
    print(f"self-test: {len(failures)} echec(s)")
    return 1 if failures else 0


def main(argv: list[str] | None = None) -> int:
    """Point d'entree : rc=0 propre, rc=1 orphelins, rc=2 panne d'instrument.

    La docstring du module annonce rc=2 pour une panne d'instrument ;
    l'ancien code la levait en `SystemExit` (rc=1) -- un instrument casse se
    faisait passer pour un verdict de fond (revue #30049).
    """
    try:
        return _run(argv)
    except InstrumentFailure as exc:
        print(f"INSTRUMENT: {exc}", file=sys.stderr)
        return 2


def _run(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--base", help="rev de base du diff (ex: origin/main)")
    ap.add_argument("--head", default="HEAD", help="rev de tete (defaut: HEAD)")
    ap.add_argument("--json", action="store_true", help="sortie JSON machine")
    ap.add_argument("--self-test", action="store_true",
                    help="pre-controle du moteur sans depot")
    args = ap.parse_args(argv)

    if args.self_test:
        return self_test()
    if not args.base:
        ap.error("--base requis (hors --self-test)")

    base = git("rev-parse", "--verify", args.base).strip()
    head = git("rev-parse", "--verify", args.head).strip()

    removed, renames = parse_name_status(
        git("diff", "--name-status", "-M", f"{base}...{head}"))
    new_sides = set(renames.values())

    if not removed:
        # Cas commun : la PR ne supprime ni ne deplace rien. Sortie immediate --
        # la garde est bornee au diff, il n'existe aucun orphelin a chercher.
        if args.json:
            print(json.dumps({"base": base, "head": head, "removed": [],
                              "scanned": 0, "skipped_oversize": 0,
                              "findings": []}, ensure_ascii=True))
        else:
            print("[extraction-orphans] aucun chemin supprime/deplace : rien "
                  "a verifier.")
        return 0

    # Ensemble de resolution : TOUT fichier blob track a la tete, non filtre
    # (un lien peut resoudre vers un binaire ou un derive -- ce qui compte est
    # que sa cible existe, pas sa nature). `-l` ajoute la TAILLE du blob : le
    # filtre de volume se fait AVANT la lecture (classe 4, revue #30049) --
    # le filtre d'apres lecture payait le transfert pour rien.
    tree_files: set[str] = set()
    blob_sha: dict[str, str] = {}
    blob_size: dict[str, int] = {}
    for line in git("ls-tree", "-r", "-l", head).splitlines():
        meta, _, path = line.partition("\t")
        parts = meta.split()
        if len(parts) >= 3 and parts[1] == "blob":
            tree_files.add(path)
            blob_sha[path] = parts[2]
            if len(parts) >= 4 and parts[3].isdigit():
                blob_size[path] = int(parts[3])

    def resolver(basename: str, consumer: str) -> bool:
        cdir = posixpath.dirname(consumer)
        return posixpath.normpath(posixpath.join(cdir, basename)) in tree_files

    basenames = {posixpath.basename(p) for p in removed}

    # Queues vivantes (deux derniers segments) : une forme `tail` est couverte
    # quand le FICHIER vit encore ailleurs, seul son parent ayant bouge.
    #
    # BORNE PAR UNICITE (revue #30452, R1) : une queue portee par PLUSIEURS
    # fichiers ne designe PAS un fichier -- elle ne prouve donc rien. Mesure
    # du 2026-12-05 : 311 queues sur 20 012 sont partagees sur l'arbre de la
    # tranche LINEAR (`readme/MANIFEST.md` x44, `docs/guide-agent.md` x18,
    # `tests/__init__.py` x14 ...) et 1 485 fichiers de l'arbre portent une
    # queue partagee. Sous la regle non bornee, TOUTE citation pendante
    # portant l'une de ces queues etait silencieusement acceptee, ou qu'elle
    # vive : les queues les plus citees du depot sont justement des README et
    # des MANIFEST. Desormais seule une queue UNIQUE couvre une citation :
    # les queues partagees perdent l'exemption et leurs citations pendantes
    # sont signalees (fail-closed).
    #
    # Le deplacement qui a motive la regle reste couvert : sur cette meme
    # tete, `Linear/DimensionFinie.lean`, `Linear/ApplicationsLineaires.lean`
    # et `Linear/EspacesVectoriels.lean` sont UNIQUES dans l'arbre (x1).
    tail_counts: dict[str, int] = {}
    for p in tree_files:
        seg = p.split("/")
        if len(seg) >= 2:
            tail = "/".join(seg[-2:])
            tail_counts[tail] = tail_counts.get(tail, 0) + 1
    live_tails: set[str] = {t for t, n in tail_counts.items() if n == 1}

    # Pres election native : le basename est suffixe de TOUTES les formes
    # d'aiguille, donc un consommateur possible contient necessairement l'un
    # des basenames. `git grep -F` scanne l'arbre a la vitesse C et ne rend
    # que les fichiers candidats -- la lecture fine (formes, resolution) ne
    # porte plus que sur cette poignee.
    grep_args = ["grep", "-l", "-I", "-F"]
    for b in sorted(basenames):
        grep_args += ["-e", b]
    r = subprocess.run(
        ["git", "-C", REPO_ROOT, *grep_args, head, "--", "."],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    if r.returncode not in (0, 1):
        raise InstrumentFailure(f"git grep -> rc={r.returncode}: {r.stderr.strip()}")
    # git grep prefixe chaque chemin du rev (forme `<rev>:<path>`) ; -l rend
    # un chemin par ligne.
    prefix = f"{head}:"
    candidates = [ln[len(prefix):] for ln in r.stdout.splitlines()
                  if ln.startswith(prefix)]
    consumers = [p for p in candidates
                 if p not in new_sides and p not in removed and not is_derived(p)
                 and not is_historical_record(p)
                 and os.path.splitext(p)[1].lower() not in BINARY_SUFFIXES]

    # Filtrage de VOLUME AVANT la lecture (classe 4, revue #30049) : un blob
    # trop volumineux n'est pas lu du tout ; sa taille est connue depuis le
    # ls-tree ci-dessus.
    oversize = {p for p in consumers if blob_size.get(p, 0) > MAX_CONSUMER_BYTES}
    consumers = [p for p in consumers if p not in oversize]

    # Lecture des contenus candidats en UN SEUL `git cat-file --batch` :
    # un sous-processus par fichier est le goulot d'etouffement mesure sur
    # #29851 (une PR qui retire un README produit ~3000 candidats, > 15 min
    # sans aboutir). Les SHAs sont deja connus (carte path->sha du ls-tree
    # ci-dessus) ; la sortie est parsee par TAILLE en octets (parse_batch),
    # immune a la desynchronisation qui avait casse la trame batch textuelle
    # d'origine (entete nue sur un README de GenAI/Audio).
    shas = [blob_sha[p] for p in consumers if p in blob_sha]
    by_sha: dict[str, bytes] = {}
    missing_shas: set[str] = set()
    if shas:
        proc = subprocess.run(
            ["git", "-C", REPO_ROOT, "cat-file", "--batch"],
            input=("\n".join(shas) + "\n").encode("ascii"),
            stdout=subprocess.PIPE,
        )
        if proc.returncode != 0:
            raise InstrumentFailure(
                f"git cat-file --batch -> rc={proc.returncode}")
        by_sha, missing_shas = parse_batch(proc.stdout, shas)

    findings: list[dict[str, str]] = []
    scanned = 0
    skipped_big = len(oversize)
    for path in consumers:
        sha = blob_sha.get(path, "")
        if sha in missing_shas:
            # Objet que git a declare absent : ni lu ni compte (classe 4,
            # revue #30049) -- un `missing` ne se fait pas passer pour un
            # consommateur scanné.
            continue
        raw = by_sha.get(sha)
        if raw is None:
            # Chemin quote par git (accents) ou absent du batch : sans
            # consequence, la couverture de ce fichier est perdue sans faux
            # verdict.
            continue
        if len(raw) > MAX_CONSUMER_BYTES:
            # filet de securite : le filtre principal est fait avant la
            # lecture (taille issue du ls-tree) ; celui-ci ne mord que si la
            # taille declaree diverge de la taille lue.
            skipped_big += 1
            continue
        blob = raw.decode("utf-8", "replace")
        if path.lower().endswith(".ipynb"):
            # Un carnet n'est consommateur que par ce qui s'y REND (source des
            # cellules + sorties riches) ; une sortie `stream` de texte
            # affiche ne pend pas. Cf. notebook_living_text (#30531).
            blob = notebook_living_text(blob)
        scanned += 1
        if not any(b in blob for b in basenames):
            continue
        cdir = posixpath.dirname(path)
        # YAML n'est pas rendu en markdown : un `](basename)` y est une
        # citation en prose (known_differences des registres de jumeaux), pas
        # une cible de lien vivante. Un nom nu sans structure de chemin
        # (forme basename, et forme relpath qui se reduit au basename pour un
        # consommateur same-dir) n'est pas une reference : il est exclu des
        # consommateurs .yaml/.yml. Les formes path/relpath/tail porteuses
        # d'un vrai chemin restent actives.
        is_yaml = path.lower().endswith((".yaml", ".yml"))
        for rem in sorted(removed):
            if posixpath.basename(rem) not in blob:
                continue
            forms = [form for form, needle in needles_for(rem, path, resolver)
                     if not (is_yaml and needle == posixpath.basename(rem))
                     and occurrence_uncovered(
                         blob, needle, cdir, tree_files,
                         require_link=(form == "basename"),
                         notebooks_relative=is_notebooks_relative_consumer(path),
                         live_tails=(live_tails if form == "tail" else None))]
            if forms:
                findings.append({
                    "consumer": path, "removed": rem,
                    "form": "+".join(forms),
                })

    payload = {
        "base": base, "head": head,
        "removed": sorted(removed), "scanned": scanned,
        "skipped_oversize": skipped_big, "findings": findings,
    }
    if args.json:
        print(json.dumps(payload, ensure_ascii=True, indent=1))
    else:
        print(f"[extraction-orphans] {len(removed)} chemin(s) supprime(s)/deplace(s), "
              f"{scanned} consommateurs scannes ({skipped_big} trop volumineux).")
        for f in findings:
            print(f"ORPHANED-CONSUMER {f['consumer']} -> {f['removed']} "
                  f"(forme: {f['form']})")
        if not findings:
            print("OK: aucun consommateur ne reference un chemin retire par la PR.")
    return 1 if findings else 0


if __name__ == "__main__":
    sys.exit(main())
