#!/usr/bin/env python3
"""La COUVERTURE de la garde extraction-orphelins (#26364, tranche T7).

`scripts/ci/check_extraction_orphans.py` (l'organe) melangeait ce qui parle
au depot (les `git ls-tree`, le `git cat-file --batch`, le `git grep`, les
codes de sortie) et ce qui se DECIDE :

  * la SURFACE VIVANTE d'un carnet -- ce qui s'y rend comme contenu (la source
    des cellules et les sorties de type riche) et ce qui n'y pend pas (une
    sortie `stream`, `text/plain` ou `error`) ;
  * la COUVERTURE d'une occurrence -- un token est couvert quand il resout
    vers un blob vivant de l'arbre (repo-relative, relatif au consommateur, ou
    sous la racine des carnets pour les registres dont les valeurs y sont
    relatives) ;
  * les AIGUILLES a chercher -- les formes de reference (path, relpath, tail,
    basename) et l'aiguille qui les cherche ;
  * les MENTIONS GENERIQUES d'une queue partagee -- neutralisees occurrence
    par occurrence (jeton exact, forme exacte), le fichier restant vivant ;
  * les REFERENCES D'HISTORIQUE de #33709 -- les valeurs `exposes_ancien` du
    contrat de capacite et `reason` des audits de parite append-only, masquees
    du texte avant le scan -- le reste du fichier restant vivant ;
  * les REGISTRES D'HISTORIQUE -- un rename-ledger, un plan de reallocation, un
    artefact de resultat DATE -- qui ne sont pas des consommateurs vivants ;
  * les ARTEFACTS DERIVES -- regeneres par l'automatisation au merge ;
  * le PARSING d'une trame `git cat-file --batch`, par TAILLE en octets.

Cette moitie-la est desormais ici, dans des fonctions PURES : ni reseau, ni
disque, ni horloge, ni journal -- un test le verifie sur son ARBRE SYNTAXIQUE
(`scripts/tests/test_extraction_orphans_coverage.py`). Le jour courant, seule
donnee exterieure dont la regle de l'artefact date a besoin, est un
PARAMETRE : l'organe le lit, le module ne le fait pas.

Un organe propose, il ne fait pas autorite : ce module ne rend AUCUN code de
sortie, ne lit aucun blob et ne dit rien du depot ;
`check_extraction_orphans` reste le seul a parler a git et a appliquer les
decisions.

Les chemins sont ecrits en slashs POSIX (convention du depot) : la forme
relative d'une reference est calculee par `posixpath`, pas par `os.path`.
"""
from __future__ import annotations

import json
import posixpath
import re
from datetime import date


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
    # Les trois pages Lean derivees de docs/reference (#28841 t2, #30822) :
    # regenerees sur main par derived-pages-cron.yml ; une branche qui deplace
    # un carnet ne les aligne pas (meme regle que le census Pyodide). Mesure
    # #17417 : `lean-notebook-lake-map.md` citait encore
    # `SymbolicAI/SymbolicLearning/SL-01b-...` (1 constat). `Lean/README.md`
    # n'est pas ajoute : la garde le garde comme temoin negatif.
    "docs/reference/lean-theorem-duplicates.md",
    "docs/reference/lean-material-map.md",
    "docs/reference/lean-notebook-lake-map.md",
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
    # Le test de l'outil de renommage, et lui seul (l'outil reste un
    # consommateur vivant) : ses fixtures ecrivent, dans un depot temporaire,
    # des carnets qui n'ont jamais existe dans le depot (D2, #24807), par ex.
    # `MyIA.AI.Notebooks/DecInfer/DecInfer-01b-Lean-ExpectedUtility.ipynb`.
    # Faux positif mesure sur #31902 (forme `tail`, 1 constat).
    "scripts/notebook_tools/tests/test_rename_notebooks.py",
    # Le docstring d'un test qui cite, comme mesure HISTORIQUE datee
    # (2026-08-31), un chemin que le renommage SemanticKernel (#31806, PR
    # #32265) deplace : `Créateur de mail personnalisé.ipynb` en forme `tail`.
    # La citation est la preuve du test (48 orphelins -> 47), pas un lien
    # vivant : meme classe que `test_rename_notebooks.py` ci-dessus.
    "scripts/notebook_tools/tests/test_pedagogy_density_orphans.py",
    # Script one-shot ARCHIVE (son en-tete dit `main()` abandonne), pas un
    # consommateur vivant : il nomme `10_LocalLlama.ipynb`, renomme par la
    # tranche 4 du canon GenAI (#32085). Meme argument que les fixtures figes
    # ci-dessus : declarer un registre, ce n'est pas reecrire une archive.
    "scripts/_archive/one_shot_fixes/patch_c917_repli.py",
    # Deux TRACES d'une passe du prouveur du 2026-12-02 : le journal et le
    # resultat JSON nomment le lac et le module tels qu'ils etaient ce jour-la.
    # Les reecrire apres le deplacement du lac (#24183) fausserait la mesure.
    # Chemins exacts : une trace future reste un consommateur vivant.
    "MyIA.AI.Notebooks/SymbolicAI/Lean/agent_tests/traces/pass28_panel_local.log",
    "MyIA.AI.Notebooks/SymbolicAI/Lean/agent_tests/traces/pass28_result.json",
    # Deux REGISTRES, pas des consommateurs (meme classe que le rename-ledger
    # et le plan de reallocation) : le registre d'exemptions de cette garde,
    # dont les commentaires nomment les chemins des faux positifs MESURES (la
    # citation y est la preuve, pas un lien), et la baseline des citations
    # tolerees, qui enumere par construction des cibles NON RESOLUES (un
    # jeton casse fige n'est pas un lien vivant). Les signaler ferait porter a
    # tout deplacement le poids des chemins cites par la garde elle-meme.
    # Faux positif mesure sur #31902 (forme `tail`, 2 constats).
    "scripts/ci/extraction_orphans_coverage.py",
    "scripts/tests/baseline_cited_paths.json",
    # Geste C de #17417 (22/12) : l'eclatement du hub DataScienceWithAgents
    # retire a l'outil de migration Phase 2 (`migrate_dsa_mlpython.py`) les
    # chapitres qu'il decrivait dans NOTEBOOK_MAP. Cette table est un PLAN de
    # reallocation (« ancien chemin relatif au hub -> destination ») : sa cle
    # est PAR DEFINITION le chemin source du hub, comme le plan de
    # REALLOCATION_PLANS. Reecrire ses cles vers les destinations du geste C
    # ferait mentir le plan sur ce qu'il ordonne d'executer. Meme classe que
    # move_subtree.py et son test (un organe et son temoin qui nomment un
    # sous-arbre source) ; le test construit ses plans avec un git simule
    # (_fake_git) sur ces memes sources. Faux positif mesure sur le geste C :
    # 20 constats forme `tail` (migrate_dsa_mlpython.py) + 2 (son test).
    "scripts/notebook_tools/migrate_dsa_mlpython.py",
    "scripts/notebook_tools/tests/test_migrate_dsa_gating.py",
})


# MENTIONS GENERIQUES d'une queue partagee, constatees une a une (mesure
# #17417, deplacement de SymbolicAI/SymbolicLearning : 25 constats sur 24
# fichiers, plus le fichier de temoins de la regle). La queue `readme/MANIFEST.md`
# (ou `_archive/README.md`) est portee par plusieurs fichiers de l'arbre ; ces
# consommateurs la citent SANS designer le fichier deplace : glob
# `**/assets/readme/MANIFEST.md`, etiquette d'un lien dont la CIBLE resout,
# commentaire ou exemple de doc et de test, MANIFEST d'une serie voisine,
# script d'archive, rapport d'audit. Aucune edition honnete ne les fait resoudre.
#
# CLE = le consommateur ; VALEUR = par FORME d'aiguille, les JETONS EXACTS
# (aiguille etendue vers la gauche sur les caracteres de chemin). Seul le
# jeton inscrit est neutralise : le fichier reste un consommateur VIVANT, et
# un chemin plus long qui porte la queue -- un lien complet vers la cible
# retiree -- reste signale (temoins mixtes :
# scripts/tests/test_extraction_orphans_mentions.py).
#
# Revue #32518 : une premiere version classait ces fichiers entiers comme des
# registres d'historique, `MyIA.AI.Notebooks/README.md` compris, et les
# retirait des consommateurs AVANT la recherche des occurrences.
#
# Deux formes, et deux seulement : `tail` (la queue partagee) et, pour un
# seul test a arbre synthetique dont les carnets jouets empruntent des noms
# reels, `basename` (cible de lien dans une chaine, jamais un fichier du
# depot). `path` et `relpath` ne s'y inscrivent jamais : un chemin complet qui
# ne resout pas est un orphelin. Chaque jeton doit rester PRESENT dans son
# fichier (un temoin le relit) : une mention qui disparait desarme son entree.
GENERIC_MENTIONS: dict[str, dict[str, tuple[str, ...]]] = {
    ".github/workflows/manifest-description-visuelle-gate.yml": {
        "tail": ("assets/readme/MANIFEST.md", "/assets/readme/MANIFEST.md")},
    "MyIA.AI.Notebooks/GenAI/Video/assets/readme/MANIFEST.md": {
        "tail": ("01-Foundation/assets/readme/MANIFEST.md",)},
    "MyIA.AI.Notebooks/Probas/assets/readme/MANIFEST.md": {
        "tail": ("DecisionTheory/DecPyMC/assets/readme/MANIFEST.md",)},
    "MyIA.AI.Notebooks/README.md": {
        "tail": ("SocialChoice/assets/readme/MANIFEST.md",
                 "ICT-Series/assets/readme/MANIFEST.md")},
    "MyIA.AI.Notebooks/Search/Part4-Metaheuristics/assets/readme/MANIFEST.md": {
        "tail": ("Part1-Foundations/assets/readme/MANIFEST.md",)},
    "MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/_archive/README.md": {
        "tail": ("_archive/README.md",)},
    "docs/archive/ledgers-reviews/2026-07-11-h4-sweep-5994.md": {
        "tail": ("assets/readme/MANIFEST.md",)},
    "docs/archive/ledgers-reviews/2026-07-11-h4-sweep-6003.md": {
        "tail": ("assets/readme/MANIFEST.md",
                 "GenAI/Image/03-Orchestration/assets/readme/MANIFEST.md")},
    "docs/archive/ledgers-reviews/2026-07-11-h4-sweep-6008.md": {
        "tail": ("assets/readme/MANIFEST.md",)},
    "docs/archive/ledgers-reviews/2026-07-11-h4-sweep-6014.md": {
        "tail": ("assets/readme/MANIFEST.md",)},
    "docs/audit/workflow-path-filters/latest.json": {
        "tail": ("/assets/readme/MANIFEST.md",)},
    "docs/ict/ict14-freenergy-note-de-conception.md": {
        "tail": ("ICT-Series/assets/readme/MANIFEST.md",)},
    "scripts/ci/check_extraction_orphans.py": {
        "tail": ("d1/readme/MANIFEST.md", "d2/readme/MANIFEST.md",
                 "readme/MANIFEST.md")},
    "scripts/notebook_tools/README.md": {
        "tail": ("assets/readme/MANIFEST.md",)},
    # #31804 (PR #32085, renommage au canon de la serie GenAI/Texte) :
    # `MyIA.AI.Notebooks/GenAI/Texte/Texte-22-Evaluating_Generated_Text-Python.ipynb`
    # est le nom canonique. Le self-test du garde d'index duplique cite l'ANCIEN nom comme un
    # carnet JOUET : le scenario epingle la FORME a index nu (`22`), forme que
    # le nom canonique ne peut pas porter (l'INDEX_RE exige un chiffre en
    # tete). La citation ne designe donc pas le fichier deplace -- elle est
    # neutralisee au jeton exact, le fichier reste un consommateur vivant et
    # les autres formes restent signalees.
    "scripts/notebook_tools/check_duplicate_notebook_index.py": {
        "tail": ("g/Texte/22_Evaluating_Generated_Text.ipynb",)},
    # #17417 geste A : le deplacement de RL/ sous ML/ApprentissageParRenforcement
    # retire RL/gateway/requirements.txt et RL/gateway/README.md, dont la queue
    # `gateway/...` est aussi portee par des mentions generiques :
    # - series-environment.md cite `gateway/requirements.txt` de SymbolicAI/SMT ;
    # - naming_canon_exceptions.json cite GameTheory/gateway/README.md dans sa note.
    "docs/reference/series-environment.md": {
        "tail": ("gateway/requirements.txt",)},
    "scripts/notebook_tools/naming_canon_exceptions.json": {
        "tail": ("GameTheory/gateway/README.md",)},
    "scripts/notebook_tools/_archive/c786_insert_lean_descvisuelle.py": {
        "tail": ("C:/dev/CoursIA-2-c786/MyIA.AI.Notebooks/SymbolicAI/Lean/"
                 "assets/readme/MANIFEST.md",)},
    "scripts/notebook_tools/check_prose_quantitative_claims.py": {
        "tail": ("assets/readme/MANIFEST.md",)},
    "scripts/notebook_tools/detect_cjk_residue.py": {
        "tail": ("GenAI/Image/02-Advanced/assets/readme/MANIFEST.md",)},
    "scripts/notebook_tools/detect_manifest_field.py": {
        "tail": ("assets/readme/MANIFEST.md", "/assets/readme/MANIFEST.md")},
    "scripts/notebook_tools/detect_paragraph_length.py": {
        "tail": ("assets/readme/MANIFEST.md",)},
    "scripts/notebook_tools/tests/test_check_readme_series_form.py": {
        "tail": ("MyIA.AI.Notebooks/Other/my_archive/README.md",)},
    "scripts/notebook_tools/tests/test_detect_manifest_field.py": {
        "tail": ("assets/readme/MANIFEST.md", "/assets/readme/MANIFEST.md")},
    # #31806 : ce test lit un carnet a un commit fondateur
    # (`git show <sha>:<chemin>`). Le chemin est celui de l'epoque, anterieur
    # au dossier `Integrations-DotNet/` : seul ce nom existe a ce commit, le
    # reecrire vers le nom canonique casserait la lecture.
    "scripts/notebook_tools/tests/test_detect_degraded_mode.py": {
        "tail": ("MyIA.AI.Notebooks/GenAI/Aspire/02-Aspire-GenAiStack-Reel.ipynb",)},
    "scripts/notebook_tools/tests/test_fix_nav_chain_orphans.py": {
        "basename": ("SL-01-LogicalLearning-Python.ipynb",
                     "SL-02-KnowledgeBasedLearning-Python.ipynb")},
    "scripts/tests/test_check_extraction_orphans.py": {
        "tail": ("readme/MANIFEST.md", "d3/readme/MANIFEST.md")},
    "scripts/tests/test_extraction_orphans_coverage.py": {
        "tail": ("d1/readme/MANIFEST.md", "d2/readme/MANIFEST.md",
                 "readme/MANIFEST.md")},
    # Le fichier de temoins de la regle : ses fixtures citent la queue.
    "scripts/tests/test_extraction_orphans_mentions.py": {
        "tail": ("/assets/readme/MANIFEST.md", "assets/readme/MANIFEST.md")},
    # Citation mot pour mot de la review de #13935 : elle garde l'ancien nom.
    "scripts/tests/test_check_unaddressed_nits.py": {
        "tail": ("_research/e2e_quant_validation.ipynb",)},
}


def neutralised_mentions(consumer: str, form: str) -> frozenset[str]:
    """Jetons de `form`, dans `consumer`, constates comme mentions GENERIQUES.

    Une mention generique cite une queue partagee sans designer le fichier
    deplace (motifs dans GENERIC_MENTIONS). L'organe ne la passe a
    `occurrence_uncovered` que pour la forme concernee : un jeton inscrit pour
    `tail` ne neutralise ni `path`, ni `relpath`, ni `basename`.
    """
    return frozenset(GENERIC_MENTIONS.get(consumer, {}).get(form, ()))


# Deux REFERENCES D'HISTORIQUE mesurees sur la tete 3325c6e87c de #33709
# (37 renommages Search/Part4-Metaheuristics) : deux faux positifs que la
# branche ne peut pas lever en reecrivant les valeurs, qui sont son objet.
#
# - `exposes_ancien` garde l'ancien chemin du carnet dans le CONTRAT DE
#   CAPACITE, pour rattacher le catalogue AVANT sa regeneration au merge
#   (decision de revue #33709 ; `exposes` porte le chemin vivant) ;
# - `reason` d'un audit de parite append-only enregistre le motif mesure a la
#   date de l'audit. La convention d'ecriture de check_twin_parity est
#   `twin_pairs.d/<paire>/<NNNN>-<date>-<lane>.yaml` ; le tri du prefixe
#   sequentiel est l'ordre d'append (#14911).
#
# Le masquage porte sur le TEXTE, avant le scan, et seulement sur ces deux
# valeurs : `exposes`, les autres champs et le YAML de TETE de paire restent
# dans le texte scanne. Le jeton n'est PAS neutralise pour tout le fichier :
# si `exposes` ou un autre champ porte le meme ancien chemin que la valeur
# historique, cette occurrence vivante reste signalee (bascule oubliee).
# Un JSON illisible ou d'une forme inattendue rend le blob inchange.
CAPABILITY_CONTRACTS = "docs/notebook-metadata/capability-contracts.json"

TWIN_AUDIT_PATH_RE = re.compile(
    r"^scripts/notebook_tools/twin_pairs\.d/[^/]+/"
    r"\d{4}-[^/]+\.yaml$")
TWIN_AUDIT_REASON_RE = re.compile(
    r"(?m)^reason:[ \t]*(?P<quote>['\"]?)(?P<value>.*?)(?P=quote)[ \t]*$"
    r"(?:\n(?P<continuation>(?:[ \t]+[^\r\n]*(?:\n|$))*))?")


def is_twin_parity_audit(path: str) -> bool:
    """Vrai pour un audit append-only `<paire>/<NNNN>-*.yaml` (profondeur 2).

    La forme canonique de `check_twin_parity._audit_filename` commence par
    quatre chiffres ; le YAML de TETE `<paire>.yaml` ne remplit jamais cette
    condition et reste un consommateur vivant.
    """
    return TWIN_AUDIT_PATH_RE.match(path) is not None


def strip_historical_values(consumer: str, blob: str) -> str:
    """Texte de `consumer` prive des seules valeurs historiques de #33709.

    Contrat de capacite : `exposes_ancien` est retire de chaque contrat, sans
    toucher a `exposes` ni aux autres champs ; le document est reserialise en
    JSON lisible. JSON illisible ou forme inattendue : blob inchange.

    Audit append-only : la ligne `reason` et sa continuation YAML indentee
    sont retirees ; les autres champs restent dans le texte scanne. Tout autre
    fichier (dont le YAML de TETE) rend son blob inchange.
    """
    if consumer == CAPABILITY_CONTRACTS:
        try:
            document = json.loads(blob)
        except (json.JSONDecodeError, ValueError):
            return blob
        contrats = document.get("contracts") if isinstance(document, dict) else None
        if not isinstance(contrats, list):
            return blob
        for contrat in contrats:
            if isinstance(contrat, dict):
                contrat.pop("exposes_ancien", None)
        return json.dumps(document, indent=1, ensure_ascii=False)
    if is_twin_parity_audit(consumer):
        return TWIN_AUDIT_REASON_RE.sub("", blob)
    return blob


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
    # Rapport d'audit GELE de la tranche 4 du canon GenAI (#32085) : il cite
    # deux carnets deplaces par la tranche (`03d_JEPA`, `13_Agentic`). Meme
    # classe que le rapport ci-dessus -- chemin exact, on ne reecrit pas un
    # document date pour apaiser un linter.
    "docs/transients/2026-12-07-18220-couverture-independante.md",
})


DATED_RESULTS_PREFIX = "scripts/results/"


DATED_RESULTS_RE = re.compile(r"^.*_(\d{4}-\d{2}-\d{2})\.\w+$")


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
    """Vrai pour un artefact DERIVE, regenere par l'automatisation au merge.

    Quatre gardes etroites : un prefixe de repertoire (`translations/`), un
    prefixe de basename (`COURSE_CATALOG.generated`, `CURRICULUM.generated`),
    un basename exact (`_quarto.yml`) et un chemin exact (les pages de
    parcours de `docs/curriculum/`, le census Pyodide). Les deux dernieres
    gardes sont bornees au chemin EXACT : une exclusion large deborderait
    sur un consommateur vivant qui porte le meme suffixe.
    """
    name = posixpath.basename(path)
    return (name in DERIVED_EXACT_BASENAMES
            or path in DERIVED_EXACT_PATHS
            or any(path.startswith(p) for p in DERIVED_PREFIXES)
            or any(name.startswith(b) for b in DERIVED_BASENAME_PREFIXES))


def is_dated_results_artifact(path: str, today: date) -> bool:
    """Vrai pour un ARTEFACT DE RESULTAT DATE : une mesure d'un jour donne.

    Trois conditions, toutes necessaires (revue #30557, R3) :

    - le chemin est sous `scripts/results/` : un fichier date ailleurs dans
      l'arbre reste un consommateur vivant ;
    - la date du suffixe est une date de CALENDRIER valide -- le motif de nom
      seul acceptait `x_2026-13-99.json` ;
    - elle n'est pas dans le futur : un artefact date d'un jour qui n'est pas
      encore arrive ne decrit pas le depot tel qu'il etait ce jour.

    `today` est INJECTE : le module ne lit pas l'horloge -- il ne fait que
    VALIDER une date de calendrier. L'organe lit le jour et le passe.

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
        day = date.fromisoformat(m.group(1))
    except ValueError:
        return False
    return day <= today


def is_historical_record(path: str, today: date) -> bool:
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
    -- ne sont pas des consommateurs vivants non plus, ni, par chemin exact,
    le test de l'outil de renommage, le registre d'exemptions de cette garde
    et la baseline des citations tolerees (motifs dans EXCLUDED_FILES).

    Un fichier porteur d'une MENTION GENERIQUE d'une queue partagee n'est
    PAS un registre : il reste un consommateur vivant, seule l'occurrence
    est neutralisee (cf. neutralised_mentions, revue #32518).

    Records nommes (cf. REALLOCATION_PLANS) et artefact de resultat date
    (cf. is_dated_results_artifact, qui recoit le jour courant -- injecte
    par l'organe, jamais lu ici). Voir les constantes et leur motif.
    """
    name = posixpath.basename(path)
    if "rename-ledger" in name or path.startswith("docs/reference/rename-ledger.d/"):
        return True
    if path in REALLOCATION_PLANS:
        return True
    if is_dated_results_artifact(path, today):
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


def needles_for(removed: str, consumer: str, resolver) -> list[tuple[str, str]]:
    """Formes de reference a `removed` cherchables dans `consumer`.

    Rend les couples (forme, aiguille) ; la forme sert au rendu, l'aiguille au
    match. Le basename est TOUJOURS suffixe de l'aiguille -- c'est le
    pre-filtre du scan.

    La forme relative est calculee par `posixpath` : les chemins du depot
    sont ecrits en slashs (convention du depot), et l'organe remplacait
    `os.sep` par `/` -- sur la voie POSIX, les deux sont identiques.
    """
    base = posixpath.basename(removed)
    out: list[tuple[str, str]] = []
    if removed != consumer:
        out.append(("path", removed))
    cdir = posixpath.dirname(consumer)
    rel = posixpath.relpath(removed, cdir if cdir else ".")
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
                         live_tails: set[str] | None = None,
                         neutralised: frozenset[str] | None = None) -> bool:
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

    neutralised (mentions generiques, revue #32518) : jetons de CETTE forme,
    dans CE consommateur, constates comme cites sans designer le fichier
    deplace (cf. GENERIC_MENTIONS). Une occurrence non couverte dont le jeton
    y figure ne compte pas -- et lui seul : un jeton plus long qui porte la
    queue (un lien complet vers la cible retiree) n'y figure pas et reste
    signale. Le fichier n'est pas retire des consommateurs ; les autres
    formes, les autres occurrences restent gardees.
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
        if not resolved and neutralised and token in neutralised:
            start = j
            continue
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
