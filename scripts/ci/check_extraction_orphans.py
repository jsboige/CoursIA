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
contient le basename comme suffixe et etait re-signalé a tort. Une queue
PARTAGEE (`readme/MANIFEST.md`) citee sans designer le fichier deplace --
glob, etiquette d'un lien, exemple de test -- est neutralisee OCCURRENCE par
OCCURRENCE (jeton exact, forme exacte) : le fichier reste un consommateur
vivant (registre `generic_mentions`). Les valeurs `exposes_ancien` du
contrat de capacite et `reason` des audits append-only de parite sont
masquees du texte avant le scan (#33709) : le champ `exposes`, le YAML de TETE
d'une paire et les autres champs restent vivants.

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

Tranche T7 (#26364) : la COUVERTURE sort dans
`scripts/ci/extraction_orphans_coverage.py` -- un module PUR (ni reseau, ni
disque, ni horloge, ni journal), dont les decisions sont testees sur des
fixtures dans `scripts/tests/test_extraction_orphans_coverage.py`. L'organe
garde les EFFETS (parler a git, lire les blobs) et les codes de sortie ; le
CONTRAT est INCHANGE : memes arguments, memes codes de sortie, memes sorties
sur les memes entrees.
"""

from __future__ import annotations

import argparse
import datetime
import json
import os
import posixpath
import subprocess
import sys
from pathlib import Path

# Tranche T7 (#26364) : la COUVERTURE -- ce qui se DECIDE (la surface vivante
# d'un carnet, la couverture d'une occurrence, les aiguilles a chercher, les
# registres d'historique, les artefacts derives, le parsing de la trame batch)
# -- sort dans `scripts/ci/extraction_orphans_coverage.py`, un module PUR (ni
# reseau, ni disque, ni horloge, ni journal ; verifie sur son ARBRE SYNTAXIQUE).
# L'organe garde les EFFETS : parler a git, lire les blobs, rendre le verdict
# et les codes de sortie.
try:
    import extraction_orphans_coverage
    import extraction_orphans_data
except ImportError:  # meme shim que twin_parity_pair (tests hors scripts/ci/)
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    import extraction_orphans_coverage
    import extraction_orphans_data

from extraction_orphans_coverage import (  # noqa: E402
    InstrumentFailure,
    is_derived,
    is_notebooks_relative_consumer,
    needles_for,
    notebook_living_text,
    occurrence_uncovered,
    parse_batch,
)

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


# Extensions dont le contenu n'est pas du texte cherchable.
BINARY_SUFFIXES = {
    ".png", ".jpg", ".jpeg", ".gif", ".ico", ".pdf", ".zip", ".7z", ".gz",
    ".wasm", ".exe", ".dll", ".so", ".dylib", ".woff", ".woff2", ".ttf",
    ".otf", ".bin", ".parquet", ".npy", ".npz", ".pkl", ".pt", ".onnx",
    ".svgz", ".mp4", ".webm", ".wav", ".snappy", ".zst",
}

MAX_CONSUMER_BYTES = 10 * 1024 * 1024

#: Budget de ligne de commande par lot d'aiguilles `git grep` (#31742). Sous
#: Windows, CreateProcess limite la ligne de commande a 32 767 caracteres ; un
#: appel unique portant ~7 900 `-e <basename>` (registre des jumeaux en
#: arborescence miroir) debordait -- WinError 206. On decoupe les basenames en
#: lots dont la somme des arguments `-e` reste sous cette marge (le reste de la
#: commande -- `git -C <racine> grep -l -I -F <ref> -- .` -- tient dans les
#: ~8 000 caracteres restants). L'UNION des fichiers candidats rendus par les
#: lots est identique a un appel unique : chaque lot cherche un sous-ensemble
#: des memes aiguilles, le tri et la denonbration ne dependent pas du lot.
GREP_ARG_BUDGET = 24000


def is_historical_record(path: str) -> bool:
    """Vrai pour un registre d'HISTORIQUE (la regle est dans le module pur).

    Le module `extraction_orphans_coverage` ne lit pas l'horloge : le jour
    courant lui est INJECTE. L'organe, lui, le lit -- un effet reste un effet.
    Les registres d'exemptions lui sont injectes de meme (cf.
    `extraction_orphans_data.registries`).
    """
    return extraction_orphans_coverage.is_historical_record(
        path, datetime.date.today(), extraction_orphans_data.registries())


def is_dated_results_artifact(path: str) -> bool:
    """Vrai pour un ARTEFACT DE RESULTAT DATE (idem : le jour est injecte)."""
    return extraction_orphans_coverage.is_dated_results_artifact(
        path, datetime.date.today())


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
        elif len(parts) >= 3 and parts[1] == "commit":
            # Sous-module (gitlink) : son chemin EXISTE et se cite, mais il
            # n'a pas de blob a lire. Sans lui, un sous-module deplace rendait
            # orphelines toutes les pages qui citent son nouveau chemin
            # (#32231, 34 faux constats mesures sur #36179).
            tree_files.add(path)

    # Un sous-module retire est un DOSSIER : une citation de son nom peut
    # designer un dossier vivant de meme nom (`Automata/README.md` lu depuis
    # `Informatique/`). Les dossiers comptent donc pour la RESOLUTION, mais
    # pas pour les queues vivantes ci-dessous, qui designent des fichiers.
    resolvable: set[str] = set(tree_files)
    for p in tree_files:
        parent = posixpath.dirname(p)
        while parent and parent not in resolvable:
            resolvable.add(parent)
            parent = posixpath.dirname(parent)

    def resolver(basename: str, consumer: str) -> bool:
        cdir = posixpath.dirname(consumer)
        return posixpath.normpath(posixpath.join(cdir, basename)) in resolvable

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
    #
    # Decoupe en lots (#31742) : sous Windows, un appel unique portant tous
    # les `-e` debordait la limite CreateProcess de 32 767 caracteres
    # (WinError 206, ~7 900 basenames du registre miroir). Chaque lot reste
    # sous GREP_ARG_BUDGET ; l'union des candidats est identique a un appel
    # unique (chaque lot cherche un sous-ensemble des memes aiguilles).
    prefix = f"{head}:"
    candidates: list[str] = []

    def run_batch(names: list[str]) -> None:
        grep_args = ["grep", "-l", "-I", "-F"]
        for b in names:
            grep_args += ["-e", b]
        r = subprocess.run(
            ["git", "-C", REPO_ROOT, *grep_args, head, "--", "."],
            capture_output=True, text=True, encoding="utf-8", errors="replace",
        )
        if r.returncode not in (0, 1):
            raise InstrumentFailure(
                f"git grep -> rc={r.returncode}: {r.stderr.strip()}")
        # git grep prefixe chaque chemin du rev (forme `<rev>:<path>`) ; -l
        # rend un chemin par ligne.
        candidates.extend(ln[len(prefix):] for ln in r.stdout.splitlines()
                          if ln.startswith(prefix))

    batch: list[str] = []
    batch_len = 0
    for b in sorted(basenames):
        cost = len(b) + 4  # "-e " + basename + separateur
        if batch and batch_len + cost > GREP_ARG_BUDGET:
            run_batch(batch)
            batch, batch_len = [], 0
        batch.append(b)
        batch_len += cost
    if batch:
        run_batch(batch)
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
        # Masquage des valeurs historiques voulues (#33709) AVANT le
        # pre-filtre par basename : un chemin vivant hors de ces valeurs
        # (exposes, autre champ, TETE de paire) reste dans le texte scanne.
        blob = extraction_orphans_coverage.strip_historical_values(path, blob)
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
                         blob, needle, cdir, resolvable, require_link=(form == "basename"),
                         notebooks_relative=is_notebooks_relative_consumer(path),
                         live_tails=(live_tails if form == "tail" else None),
                         neutralised=extraction_orphans_coverage.neutralised_mentions(
                             path, form, extraction_orphans_data.registries()))]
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
