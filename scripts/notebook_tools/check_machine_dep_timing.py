#!/usr/bin/env python3
"""Detecteur dedie : temps d'horloge machine-dependants en prose de notebook.

Issu de l'inventaire manquant de l'EPIC #9434 (le quantitatif doit etre tenu
par le CI, pas par la prose manuelle) et de l'organe demande par #10158.

Contrairement a ``check_prose_quantitative_claims.py --class machine`` qui
couvre aussi env/stochastic/artifact/structural et applique une regex unique,
ce detecteur :

  - se limite aux notebooks ``MyIA.AI.Notebooks/**/*.ipynb`` cellules
    **markdown** (sortie structuree TSV/JSON, pas de bruit hors-scope) ;
  - importe ``MACHINE_RE`` du detecteur canonique (single source of truth)
    pour eviter toute divergence de motif ;
  - porte une **semantique de contexte** : un « 15.85 min » dans une cellule
    d'inference bayesienne est un parametre de distribution, pas un temps
    d'horloge -- l'organe distingue wall-clock vs distribution-param par
    trois tests de contexte (``CONTEXT_KEYWORDS``, ``DISTRIBUTION_KEYWORDS``,
    exemption ligne-complete pacing) ;
  - sort un **JSON structure** avec categorisation (wallclock vs ambiguous
    vs distribution_param) pour permettre l'inventaire qui manque a #9434 ;
  - tourne en mode **advisory** (exit 0 meme avec findings), le label/compte
    est le signal.

Usage
-----

    # Inventaire --all (utilise pour poster le compteur sur #9434)
    python check_machine_dep_timing.py --all

    # Inventaire structure (machine-readable)
    python check_machine_dep_timing.py --all --json

    # Filtre par chemin (debug)
    python check_machine_dep_timing.py MyIA.AI.Notebooks/GenAI/Audio

    # CI --check : exit 1 si findings wallclock stricts (futur, post-drain)
    python check_machine_dep_timing.py --check

Acceptance (cf. #10158)
- [x] Script sous ``scripts/notebook_tools/`` (pas a la racine)
- [x] Sortie exploitable (JSON structure par notebook)
- [x] Mode advisory : exit 0 par defaut, --check pour CI bloquant
- [x] Tests qui prouvent le silence sur les 5 familles FP documentees
- [x] Inventaire mesure pour #9434 (commande --all + --json)

Acceptance (cf. CHANGES_REQUESTED #10162, c.1331+59)
- [x] STUDENT_PACING_RE etendu aux deux formes reelles : parenhese "(15 min)"
      et cellule de tableau "| 15 min |".
- [x] Fourchettes et bornes traitees comme soft signals (au meme titre que `~`) :
      `N-M min`, `< N sec`, `<= N sec`, `N+ min` ne sont PAS signalees.
- [x] FP-2 : categorie `domain_quantity` propagee par cellule -- si le notebook
      porte `distribution_param` sur >=1 finding, les findings `wallclock` de
      la meme cellule basculent en `domain_quantity`.
- [x] Tests de silence par classe ci-dessus avec extraits reels.
- [x] Controle positif `Sudoku-13` preserve.
- [x] Inventaire re-mesure : 256 wallclock + 40 distribution_param +
      35 domain_quantity + 0 ambiguous = 331 total (vs 978 avant).

Acceptance (cf. #10169, frontiere residuelle)
- [x] Residu 1 : propagation per-NOTEBOOK ``domain_quantity`` -- si le notebook
      porte >=1 ``distribution_param``, l'unite de temps est son sujet et tous
      les ``wallclock`` residuels basculent (6 findings Infer-2-Gaussian-Mixtures
      dont les moyennes ajustees 15.07 / 26.69 min).
- [x] Residu 2 : ``PROTOCOL_KEYWORDS`` (settle_delay, temps de bloc, finality)
      route les constantes de consensus en ``domain_quantity`` ; tilde detache
      ``~ 2 min`` reconnu comme ordre de grandeur (SC-19, SC-23).
- [x] Residu 3 : ``--all`` resolu depuis la racine git (``git rev-parse
      --show-toplevel``), resultat vide = erreur explicite (exit 1).
- [x] Controle positif `Sudoku-13` preserve (Z3 wall-clock strict reste detecte).

Acceptance (tranche GenAI/Audio #9434, 2026-08-19 -- 04-6/04-11/04-12)
- [x] « de l'ordre de N s » / « de l'ordre de grandeur de N s » reconnus
      comme marqueurs d'ordre de grandeur DETACHES (forme en toutes lettres
      du tilde ; 04-11 c10 : « chaque segment prend de l'ordre de 3 s a
      generer »). Le mandat #9434 sanctionne l'ordre de grandeur -- le
      scanner n'exemptait que la forme tildée.
- [x] Borne inferieure stricte « > N unit » exemptee comme borne superieure
      (symetrique oublie de #10162 ; 04-12 c22 « narration longs (> 10
      secondes) » = seuil d'exercice) -- SAUF le « > » de blockquote en
      debut de ligne (QCResearch-16-M12-HAR-RV-J-Minute-Python c0 « > 25 s... » =
      duree mesuree d'un run, reste wallclock).
- [x] ``PARAM_DURATION_RE`` : parametres de DESIGN d'un pipeline audio
      (silence/fade/crossfade/pause/break SSML/extrait/seuil/rate-limit +
      duree a proximite, fenetre 40 chars sans '.' ni '|') classes
      ``domain_quantity`` -- constante du code, pas une mesure machine.
      ~30 findings wallclock sur les 3 notebooks de la tranche etaient
      exactement cette classe.
- [x] « durée finale » rejoint « durée cible/totale/maximale/optimale » dans
      CONTENT_DURATION_CONSTRAINT_RE (04-12 c12 : duree ffprobe du fichier
      MP3 commite = contenu, pas execution).
- [x] Arithmetique deterministe etendue a la multiplication « N x Mms = K s »
      (04-12 c12/c14/c17 : « 13 x 500ms = 6.5s » = silences d'assemblage).
- [x] Controles positifs preserves : Sudoku-13 (Z3 wall-clock strict),
      Sudoku-18 post-#11512 (0 wallclock attendu, toujours 0), 04-7
      post-#10707 (0 wallclock attendu, toujours 0).

Acceptance (tranche SymbolicAI #9434, 2026-08-19 -- 19 wallclock -> 1)
- [x] ``TIMEOUT_LIMIT_RE`` : timeout/limite de temps POSE sur le pipeline
      (solveur, build, service) = constante de config, classe
      ``domain_quantity``. 5 findings SymbolicAI (Planners-7 c16, Lean-13
      c25, FD-Legacy c3/c14, RDF.Net c69) + 12 findings TN verifies
      firsthand sur d'autres familles (la classe reparait une lacune
      repo-wide : tout timeout de config etait flagge wallclock).
- [x] ``STUDENT_PACING_RE`` etendu au pacing IMPERATIF (« prenez 5 minutes
      pour lire », « (essayez 5 min) ») et a la borne ADVISORY cold-start
      (« peut prendre 30 minutes a plusieurs heures », « Si ca prend plus
      de 15 minutes, interrompez ») -- attente adressee a l'etudiant, pas
      mesure. Le passe mesure « a pris plus de » ne matche pas.
- [x] ``PROTOCOL_KEYWORDS`` etendu aux cadences d'INFRASTRUCTURE
      (cadence/cron/periodicite) -- Lean-20 c7 « 30 min cadence » = periode
      du cron du cluster, constante de config.
- [x] Trois exemptions positionnelles : numero de section DECIMAL dans un
      header (« ### 2.3 MIN (FIN) » = section sur l'axiome MIN de
      Conway-Kochen, Lean-16f c9), conversion d'UNITE parenthetique d'une
      constante primaire (« 500s (8.3 min) », FD-Legacy c9 -- la forme
      entiere etait deja couverte par la parenthese pacing #10162),
      traduction litterale d'un ``sleep()`` du code (« sleep(0.1) ... 100ms
      », Argument_Analysis_UI c22 -- la valeur EST le code).
- [x] Drainage prose reel (le seul) : Z3-Linq2Z3/09 c16 -- 5 epingles
      numeriques dupliquant les sorties committes de la cellule de mesure
      c17 (0,29 s / 8,7 s / 600 s / 0,01-0,03 s / 0,05 s) remplacees par
      des descripteurs + renvoi aux sorties live ; le 600 s devient « la
      borne du protocole de bench » (constante, cf. sortie).
- [x] Controle de non-regression repo-wide : diff base->new sur 1033
      notebooks = 25 findings neutralises (13 cibles + 12 timeouts TN
      verifies ligne par ligne), 0 finding apparu. Sudoku-13-Python etait
      deja a 0 sur la base (draine par une PR anterieure) -- le controle
      positif vit dans les tests unitaires (Z3 25,2 s), tous verts.
- [x] Lean-22 c7 (30 minutes) RESTE wallclock : hors perimetre de cette
      tranche (rework actif po-2024, claim paths Sudoku-18).

Note : `ambiguous=0` est structural (defaut conservateur = wallclock). Aucun
finding ne reste ambigue apres la passe 1 -- le defaut de `_categorize`
classe toute ligne sans mot-cle en wallclock. La categorie `ambiguous`
reste dans la taxonomie pour compatibilite (cf. migrations futures) mais
n'est pas emise en pratique avec l'heuristique courante. Decision #10169 :
on garde la categorie documentee plutot que de la retirer, pour stabilite
du schema ``--json`` consomme par l'inventaire #9434.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

# --------------------------------------------------------------------------- #
#  Single source of truth : la regex canonique vit dans le detecteur generique.
#  On l'importe pour eviter toute divergence de motif (cf. incident ICT-21
#  #9434 angle-mort t2 ou la meme regex avait ete reimplemented et avait
#  diverge de 2 fixes #5101 et 22 verbes reflechis).
# --------------------------------------------------------------------------- #
sys.path.insert(0, str(Path(__file__).resolve().parent))
try:
    from check_prose_quantitative_claims import MACHINE_RE  # noqa: E402
except ImportError:
    # Fallback de survie : replicate inlined pour ne pas casser l'organe si
    # le module parent est absent (rare ; hooks pre-commit par exemple).
    MACHINE_RE = re.compile(
        r"(?<![\w.#])~?\d{1,6}(?:[.,]\d{1,3})?"
        r"(?:"
        r"\s?(?:ms|millisecondes?|sec(?:ondes?)?|min(?:utes?)?)"
        r"|\ss"
        r")"
        r"(?![\w\-’‘'])",  # apostrophes typographiques + ASCII
        re.IGNORECASE,
    )


from machine_dep_timing_analyse import (  # noqa: E402
    CATEGORY_AMBIGUOUS,
    CATEGORY_DISTRIBUTION,
    CATEGORY_DOMAIN_QUANTITY,
    CATEGORY_WALLCLOCK,
    CONTENT_DURATION_CONSTRAINT_RE,
    DISTRIBUTION_KEYWORDS,
    PARAM_DURATION_RE,
    PROTOCOL_KEYWORDS,
    PROVENANCE_ORDER,
    PROVENANCE_SCALES,
    PROVENANCE_TOLERANCE,
    PROVENANCE_UNBACKED,
    TIMEOUT_LIMIT_RE,
    WALLCLOCK_KEYWORDS,
    _NUMBER_RE,
    _OUTPUT_CHAR_BUDGET,
    _categorize,
    _derived_ratios,
    _is_code_constant_translation,
    _is_detached_approximate,
    _is_range_bound,
    _is_section_number,
    _is_unit_conversion,
    _iter_markdown_lines,
    _output_values,
    _parse_numbers,
    _source_values,
    _values_close,
    provenance_for_snippet,
)


# Pacing pedagogique : la cellule H1/H2/H3 documente l'effort demande a
# l'etudiant. Ligne entiere exoneree (cf. arbitrage jsboige 14:05:37Z #9434).
# Le motif "**Notebook** : ... 30-60 min selon niveau" est aussi couvert --
# c'est un format frequent dans la prose de series EPITA/IS (#10158 inventaire).
# CHANGES_REQUESTED #10162 (c.1331+59) : etend aux deux formes reelles observees
# dans l'inventaire 978 findings :
#  - parenhese en fin de titre de section : "## Titre (15 min)" ou "(1-2 min)"
#  - cellule de tableau markdown : "| 15 min |" (sommaire de serie)
STUDENT_PACING_RE = re.compile(
    r"(?:[Dd][uû]r[ée]e\s+(?:estim[ée]e|estim[ée]e|du\s+notebook|approximative)|"
    r"Duree\s*:|Durée\s*:|"
    r"\*\*Notebook\s*:|"
    r"\bDuree\s+du\s+notebook\b|"
    r"\b\d+\s*(?:-\s*\d+)?\s*(?:min(?:utes?)?|h(?:eures?)?)\s+(?:selon|approximativement|approximatif)\b|"
    # Extensions #10162 : parenhese "(15 min)" / "(1-2 min)"
    r"\(\d+\s*(?:-\s*\d+)?\s*(?:min(?:utes?)?|sec(?:ondes?)?|h(?:eures?)?)\)|"
    # Extensions #10162 : cellule de tableau "| 15 min |"
    r"\|\s*\d+\s*(?:-\s*\d+)?\s*(?:min(?:utes?)?|sec(?:ondes?)?|h(?:eures?)?)\s*\|"
    # Frontiere FP (frontier issue) : duree suivi d'un qualificatif d'effort
    # humain entre parentheses -- « 45 min (lecture + execution sequentielle) ».
    # C'est le meme signal que le pacing ci-dessus (effort demande a l'etudiant,
    # arbitrage jsboige 14:05:37Z #9434), mais la duree PRECEDE la parenthese au
    # lieu de s'y trouver (ex ICT-19-EnjeuBattery-Python cell[0], ICT-19b cell[0]).
    # NB : on cible le qualificatif d'effort (lecture/cours/tp) precisement -- la
    # forme « moins de N » / « plus de N » est un signal de borne runtime OU de
    # probabilite de domaine (P(trajet < 18 min)), PAS de pacing, et ne doit PAS
    # etre exemptee (cf. brainstorm G.1 : sur-exemption cassait la propagation
    # per-cell #10162 et flagait des wallclock reels « plus de 4 secondes »).
    r"|\d+\s*(?:min(?:utes?)?|sec(?:ondes?)?|h(?:eures)?)\s*\(\s*(?:lecture|cours|travaux\s+pratiques|tp\b)"
    # Extensions tranche SymbolicAI (#9434, 2026-08-19) : pacing IMPERATIF
    # adresse a l'etudiant (« prenez 5 minutes pour lire », « (essayez 5
    # min) ») et borne ADVISORY de garde cold-start (« peut prendre 30
    # minutes a plusieurs heures », « Si ca prend plus de 15 minutes,
    # interrompez »). L'un et l'autre parlent de l'ATTENTE attendue de
    # l'etudiant, pas d'une mesure d'execution ; la forme passe « a pris
    # plus de N » (mesure) ne matche pas « prend plus de » (present).
    r"|\b(?:essayez|prenez|accordez[\s\-]?vous|consacrez)\b[^.|\n]{0,30}?\d+(?:[.,]\d+)?\s*(?:min(?:utes?)?|sec(?:ondes?)?|s)\b"
    r"|\b(?:peut\s+(?:prendre|durer)|prend\s+plus\s+de|prendre\s+plus\s+de)\b)",
    re.IGNORECASE,
)

# --------------------------------------------------------------------------- #
#  Provenance d'un finding (#9434) -- opt-in, ne change rien par defaut
# --------------------------------------------------------------------------- #
# Mesure du 2026-09-02 (lane myia-po-2024:CoursIA-2, issuecomment-5505846033) :
# sur les 288 findings `wallclock` du depot, 283 citent un nombre que le
# notebook PORTE deja -- dans ses outputs, dans ses cellules de code, ou dans
# un fichier compagnon qu'il pilote. Le compteur ne le voyait pas parce qu'il
# raisonne ligne a ligne, sur du TEXTE.
#
# La consequence est celle qu'ai-01 a nommee sur ce fil : "une metrique
# d'occurrences se satisfait toujours en supprimant, jamais en corrigeant".
# Un drainage pilote par le compteur brut supprimerait de la prose qui LIT
# correctement une sortie -- exactement ce que le test READS-vs-AFFIRMS protege.
#
# Quatre provenances, dans l'ordre de preference :
#   OUT  -- la valeur est dans une sortie de cellule du notebook
#   DER  -- elle est un RATIO de deux valeurs de sortie (« ~72x », « ~40 »)
#   SRC  -- elle est declaree dans une cellule de code (constante, parametre)
#   COMP -- elle est dans un fichier compagnon que le notebook pilote
#           (`Program.cs`, `.csproj`, config...) : c'est une SPECIFICATION
# Aucune des quatre -> `unbacked` : le seul residu qui merite un regard humain.
#
# LIMITE, a lire avant de se fier au chiffre : la tolerance de 5 % sur six
# echelles peut ABSORBER un vrai defaut par coincidence numerique. Le compte
# `unbacked` est donc un PLANCHER du legitime, pas un plafond du defaut. Il
# reduit un tri de 288 lignes a un tri de 5 ; il ne prouve pas que les 283
# autres soient toutes justes.

# Extensions de fichiers compagnons scannes pour la provenance COMP.
_COMPANION_SUFFIXES = (
    ".cs", ".py", ".fs", ".csproj", ".json", ".yml", ".yaml",
    ".ps1", ".sh", ".lean",
)
_COMPANION_SKIP_DIRS = (
    ".ipynb_checkpoints", "bin", "obj", ".lake", "node_modules", "__pycache__",
)
# Budget de lecture des compagnons (caracteres). Une serie comme QuantConnect
# porte des dumps de donnees ; sans borne, `--all --provenance` deviendrait
# quadratique.
_COMPANION_CHAR_BUDGET = 400_000
# Cache par repertoire : plusieurs notebooks d'une meme serie partagent leurs
# compagnons. Sans cache, `--all --provenance` relit `Program.cs` a chaque fois.
_COMPANION_CACHE: dict[str, list[float]] = {}


def _companion_values(nb_path: Path) -> list[float]:
    """Nombres portes par les fichiers compagnons du repertoire du notebook.

    Un notebook qui pilote un `Program.cs` cite legitimement les constantes de
    ce programme : c'est une SPECIFICATION, pas une mesure machine.
    """
    key = str(nb_path.parent)
    cached = _COMPANION_CACHE.get(key)
    if cached is not None:
        return cached

    budget = _COMPANION_CHAR_BUDGET
    chunks: list[str] = []
    try:
        for path in sorted(nb_path.parent.rglob("*")):
            if budget <= 0:
                break
            if not path.is_file() or path.suffix.lower() not in _COMPANION_SUFFIXES:
                continue
            if any(part in _COMPANION_SKIP_DIRS for part in path.parts):
                continue
            try:
                text = path.read_text(encoding="utf-8", errors="ignore")
            except OSError:
                continue
            chunks.append(text[:budget])
            budget -= len(text)
    except OSError:
        pass

    values = _parse_numbers("\n".join(chunks))
    _COMPANION_CACHE[key] = values
    return values


def _annotate_provenance(findings: list[dict], data: dict, nb_path: Path) -> None:
    """Passe 4 (opt-in) : annote chaque finding d'une cle ``provenance``.

    Ne change AUCUNE categorie : la provenance est une lecture ORTHOGONALE a la
    classification. Un `wallclock` reste `wallclock` ; on dit seulement si le
    nombre qu'il pointe est porte par le notebook ou non.

    L'organe MESURE (lecture des sorties, des cellules de code, des fichiers
    compagnons -- paresseusement et une seule fois) ; le module PUR DECIDE via
    `provenance_for_snippet`.
    """
    if not findings:
        return
    outputs = _output_values(data)
    sources = _source_values(data)
    ratios = _derived_ratios(outputs)
    companions: list[float] | None = None  # charge paresseusement (couteux)

    for f in findings:
        found = provenance_for_snippet(f.get("snippet", ""), outputs, ratios, sources, companions)
        if found is None:
            companions = _companion_values(nb_path)
            found = provenance_for_snippet(
                f.get("snippet", ""), outputs, ratios, sources, companions)
        f["provenance"] = found


def _scan_notebook(nb_path: Path, provenance: bool = False) -> list[dict]:
    """Scan un notebook ; retourne la liste des findings structures.

    Chaque finding est un dict ``{cell_index, line_index, snippet, line,
    category}``. Les cellules code + outputs sont SAUTEES (jamais inspectees)
    -- cf. #10158 acceptance : "les cellules de code et les outputs (une
    sortie doit porter la valeur reelle mesuree -- c'est sa fonction)".

    Strategie en 3 passes (FP-2 #10162 + residu 1 #10169) :

    1. **Passe ligne** : pour chaque ligne markdown, on applique les exemptions
       (pacing pedagogique, tilde colle/detache, fourchette/borne, constante de
       protocole) et on classifie selon le contexte de la ligne (wallclock /
       distribution_param / domain_quantity / ambiguous).
    2. **Passe cellule** : si une cellule porte >=1 finding ``distribution_param``,
       tous les autres findings ``wallclock`` de la meme cellule basculent en
       ``domain_quantity`` -- l'unite de temps est le sujet du modele, pas une
       mesure d'execution (cf. FP-2 sur Infer-2-Gaussian-Mixtures).
    3. **Passe notebook** : si le notebook ENTIER porte >=1 ``distribution_param``,
       les ``wallclock`` residuels (cellules sans mot-cle stat) basculent aussi
       en ``domain_quantity`` (residu 1 #10169 : les 6 findings Infer-2 dont les
       moyennes ajustees 15.07 / 26.69 min). La granularite per-cell etait trop
       etroite -- l'unite de temps est le sujet du notebook, pas d'une cellule.
    4. **Passe provenance** (opt-in ``provenance=True``, #9434) : annote chaque
       finding d'une cle ``provenance`` disant si le nombre cite est PORTE par le
       notebook (``OUT`` sortie / ``DER`` ratio de sorties / ``SRC`` cellule de
       code / ``COMP`` fichier compagnon) ou ``unbacked``. Aucune categorie n'est
       modifiee : la provenance est orthogonale a la classification. Par defaut la
       passe ne tourne PAS et la sortie est byte-identique a l'existant.
    """
    try:
        data = json.loads(nb_path.read_text(encoding="utf-8"))
    except (json.JSONDecodeError, UnicodeDecodeError, OSError):
        return []

    # Passe 1 : scan ligne par ligne.
    findings: list[dict] = []
    for ci, cell in enumerate(data.get("cells", [])):
        if cell.get("cell_type") != "markdown":
            continue
        for li, line in enumerate(_iter_markdown_lines(cell)):
            # Pacing pedagogique : ligne entiere exoneree.
            if STUDENT_PACING_RE.search(line):
                continue
            for m in MACHINE_RE.finditer(line):
                snippet = m.group(0)
                # Deja conforme : `~10 s` = ordre de grandeur, conforme au
                # mandat #9434. On ne signale pas (cf. acceptance #10158).
                if snippet.startswith("~"):
                    continue
                # CHANGES_REQUESTED #10162 : fourchette/borne = soft signal
                # (`N-M min`, `< N sec`, `N+ min`). On ne signale pas, comme
                # pour le tilde.
                if _is_range_bound(line, m.start(), m.end()):
                    continue
                # Residu 2 #10169 : tilde DETACHE (`~ 2 min`, marqueur + espace).
                # Ordre de grandeur, comme le tilde colle et la fourchette.
                if _is_detached_approximate(line, m.start()):
                    continue
                # Tranche SymbolicAI #9434 : token derive d'une constante
                # (numero de section decimal, conversion d'unite
                # parenthetique, traduction d'un sleep() du code).
                if _is_section_number(line, m.start(), snippet):
                    continue
                if _is_unit_conversion(line, m.start()):
                    continue
                if _is_code_constant_translation(line, m.start()):
                    continue
                category = _categorize(line, snippet)
                findings.append({
                    "cell_index": ci,
                    "line_index": li,
                    "snippet": snippet,
                    "line": line.strip()[:200],
                    "category": category,
                })

    # Passe 2 : propagation per-cell domain_quantity. Si une cellule porte
    # >=1 finding distribution_param, tous les findings wallclock de cette
    # cellule basculent en domain_quantity (FP-2 #10162).
    by_cell: dict[int, list[dict]] = {}
    for f in findings:
        by_cell.setdefault(f["cell_index"], []).append(f)
    for ci, cell_findings in by_cell.items():
        has_distribution = any(
            f["category"] == CATEGORY_DISTRIBUTION for f in cell_findings
        )
        if not has_distribution:
            continue
        for f in cell_findings:
            if f["category"] == CATEGORY_WALLCLOCK:
                f["category"] = CATEGORY_DOMAIN_QUANTITY

    # Passe 3 : propagation per-NOTEBOOK domain_quantity (residu 1 #10169).
    # La propagation per-cell (passe 2) est trop etroite : 6 findings Infer-2
    # restent wallclock parce que leur cellule ne porte aucun mot-cle statistique,
    # alors que le notebook entier modelise un temps de trajet. Si le notebook
    # porte >=1 finding distribution_param, l'unite de temps est le SUJET du
    # modele -> tous les wallclock residuels basculent en domain_quantity.
    nb_has_distribution = any(
        f["category"] == CATEGORY_DISTRIBUTION for f in findings
    )
    if nb_has_distribution:
        for f in findings:
            if f["category"] == CATEGORY_WALLCLOCK:
                f["category"] = CATEGORY_DOMAIN_QUANTITY

    # Passe 4 : provenance (opt-in). Hors --provenance, on ne paie ni la
    # lecture des outputs ni le scan des compagnons.
    if provenance:
        _annotate_provenance(findings, data, nb_path)

    return findings


def _repo_root() -> Path:
    """Racine du depot : ``git rev-parse --show-toplevel`` (authoritatif),
    fallback ``parents[2]`` du script.

    Residu 3 #10169 : ``parents[2]`` resolu depuis l'emplacement du script
    fonctionne seulement tant que le script vit a ``<root>/scripts/...``. Un
    outil invoque hors du repertoire (le cas d'usage canonique ``--all``)
    doit trouver ses cibles depuis la racine git reelle, pas depuis un
    chemin calcule par hypothese.
    """
    try:
        out = subprocess.check_output(
            ["git", "rev-parse", "--show-toplevel"],
            cwd=str(Path(__file__).resolve().parent),
            stderr=subprocess.DEVNULL,
            text=True, encoding="utf-8", errors="replace",
        ).strip()
        if out:
            return Path(out).resolve()
    except (OSError, subprocess.CalledProcessError, subprocess.SubprocessError):
        pass
    return Path(__file__).resolve().parents[2]


def _collect_targets(args: argparse.Namespace) -> list[Path]:
    """Resout la liste des notebooks a scanner depuis la CLI.

    Precedence (fix #10445 partie b) : des ``paths`` explicites sont TOUJOURS
    honors, meme quand ``--json``/``--check`` sont passes. Avant, ``--json``
    impliquait ``--all`` en silence (``if args.all or args.json or args.check``
    en premiere branche) : un appel ``--json chemin.ipynb`` scannait les 1015
    notebooks du depot et jetait ``chemin.ipynb`` sans un mot -- produisant des
    mesures fausses chez tous les appelants (incident merge-gate #10442 : 215
    timings du repo attribues a 1 notebook GameTheory qui en contribuait 0).
    Un outil qui jette un argument en silence est un bug de correctness, pas
    un defaut d'ergonomie ; on ne l'ignore donc jamais sans prevenir.
    ``--all`` explicite force l'inventaire complet (sa semantique) meme si des
    paths sont aussi donnes -- cas contradictoire qui emet un avertissement
    stderr pour ne pas jeter ``paths`` en silence.
    """
    root = _repo_root()
    if args.paths and not args.all:
        # paths explicites = scan cible, quel que soit --json/--check.
        candidates = []
        for p in args.paths:
            pp = Path(p)
            if pp.is_file() and pp.suffix == ".ipynb":
                candidates.append(pp)
            elif pp.is_dir():
                candidates.extend(sorted(pp.rglob("*.ipynb")))
    elif args.all or args.json or args.check:
        # Cible canonique : notebooks pedagogiques. Les READMEs et `assets/`
        # sont exclus -- le scope de #10158 est uniquement les ``.ipynb``.
        if args.all and args.paths:
            # --all force l'inventaire mais des paths etaient donnes : on ne
            # les jette pas en silence (regle : ne jamais ignorer un argument).
            print(
                "Avertissement : --all force le scan repo-entier ; "
                "les paths fournis sont ignores.",
                file=sys.stderr,
            )
        candidates = sorted(root.glob("MyIA.AI.Notebooks/**/*.ipynb"))
    else:
        return []
    # Filtre sortie : cibles _output.ipynb (artefacts transitoires) et
    # notebooks PII-governed -- le scope de l'inventaire est la prose
    # pedagogique statique.
    out = []
    for c in candidates:
        if "_output.ipynb" in c.name:
            continue
        try:
            data = json.loads(c.read_text(encoding="utf-8"))
        except (json.JSONDecodeError, OSError):
            continue
        if data.get("metadata", {}).get("pii_no_output") is True:
            continue
        out.append(c)
    return out


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description=(
            "Detecteur dedie : temps d'horloge machine-dependants en prose "
            "de notebook (markdown). Sortie JSON/TSV. Mode advisory (exit 0)."
        )
    )
    parser.add_argument(
        "paths",
        nargs="*",
        help="Notebooks ou repertoires a scanner (defaut: --all).",
    )
    parser.add_argument(
        "--all",
        action="store_true",
        help="Scanner tous les .ipynb de MyIA.AI.Notebooks/**.",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Sortie JSON structuree (par defaut: TSV lisible).",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Mode CI : exit 1 si findings wallclock detectes (futur).",
    )
    parser.add_argument(
        "--category",
        choices=[CATEGORY_WALLCLOCK, CATEGORY_DISTRIBUTION, CATEGORY_AMBIGUOUS, CATEGORY_DOMAIN_QUANTITY, "all"],
        default="wallclock",
        help=(
            "Filtre categorie de sortie (defaut: wallclock = cible drainage). "
            "ATTENTION : ce filtre ne s'applique qu'a la sortie TSV. En --json, "
            "`findings` porte TOUTES les categories (c'est `summary` qui les "
            "ventile) -- sommer `findings` en croyant lire une categorie donne "
            "un compte survalue."
        ),
    )
    parser.add_argument(
        "--provenance",
        action="store_true",
        help=(
            "Annote chaque finding d'une provenance (OUT/DER/SRC/COMP/unbacked) : "
            "le nombre cite est-il PORTE par le notebook (sortie, ratio de sorties, "
            "cellule de code, fichier compagnon) ou non ? Sans ce flag, la sortie "
            "est inchangee."
        ),
    )
    args = parser.parse_args(argv)

    targets = _collect_targets(args)
    if not targets:
        # Residu 3 #10169 : un resultat vide sur une invocation explicite
        # (--all/--json/--check ou paths nommes) est une ERREUR bruyante, pas
        # un succes silencieux. Sinon la lane suivante apprend qu'il n'y a
        # rien a faire alors que l'outil a juste rate la racine git.
        explicit_scan = bool(args.all or args.json or args.check or args.paths)
        if explicit_scan:
            print(
                "Aucun notebook a scanner sous la racine git. "
                "Invoque depuis le depot, ou passe des chemins explicites.",
                file=sys.stderr,
            )
            return 1
        parser.print_help(sys.stderr)
        return 1

    repo_root = _repo_root()
    all_findings: dict[str, list[dict]] = {}
    wallclock_count = 0
    distribution_count = 0
    ambiguous_count = 0
    domain_quantity_count = 0
    for nb_path in targets:
        rel = str(nb_path)
        # Afficher le chemin relatif a la racine du depot si possible.
        try:
            rel = str(nb_path.resolve().relative_to(repo_root))
        except ValueError:
            pass
        findings = _scan_notebook(nb_path, provenance=args.provenance)
        if findings:
            all_findings[rel] = findings
        for f in findings:
            if f["category"] == CATEGORY_WALLCLOCK:
                wallclock_count += 1
            elif f["category"] == CATEGORY_DISTRIBUTION:
                distribution_count += 1
            elif f["category"] == CATEGORY_DOMAIN_QUANTITY:
                domain_quantity_count += 1
            else:
                ambiguous_count += 1

    # Ventilation provenance par categorie (uniquement sous --provenance).
    # Elle repond a la question que le compte brut ne posait pas : parmi les
    # findings d'une categorie, combien citent un nombre que le notebook porte
    # deja ? Le residu `unbacked` est le seul tri qui merite un regard humain.
    provenance_summary: dict[str, dict[str, int]] = {}
    if args.provenance:
        for findings in all_findings.values():
            for f in findings:
                bucket = provenance_summary.setdefault(
                    f["category"],
                    {k: 0 for k in PROVENANCE_ORDER + (PROVENANCE_UNBACKED,)},
                )
                bucket[f.get("provenance", PROVENANCE_UNBACKED)] += 1

    if args.json:
        out = {
            "scanned": len(targets),
            "summary": {
                "wallclock": wallclock_count,
                "distribution_param": distribution_count,
                "domain_quantity": domain_quantity_count,
                "ambiguous": ambiguous_count,
                "total": wallclock_count + distribution_count + domain_quantity_count + ambiguous_count,
            },
            "findings": all_findings,
        }
        if args.provenance:
            out["provenance_summary"] = provenance_summary
        print(json.dumps(out, ensure_ascii=False, indent=2))
    else:
        # Mode TSV lisible (par defaut : wallclock = cible drainage).
        cat_filter = None if args.category == "all" else args.category
        print(f"# check_machine_dep_timing -- scanned={len(targets)}")
        print(f"# wallclock={wallclock_count} distribution_param={distribution_count} "
              f"domain_quantity={domain_quantity_count} ambiguous={ambiguous_count}")
        if args.provenance:
            shown = args.category if cat_filter else "all"
            bucket = provenance_summary.get(cat_filter, {}) if cat_filter else {}
            if not cat_filter:  # agrege toutes categories
                bucket = {k: 0 for k in PROVENANCE_ORDER + (PROVENANCE_UNBACKED,)}
                for b in provenance_summary.values():
                    for k, v in b.items():
                        bucket[k] = bucket.get(k, 0) + v
            detail = " ".join(f"{k}={bucket.get(k, 0)}"
                              for k in PROVENANCE_ORDER + (PROVENANCE_UNBACKED,))
            print(f"# provenance[{shown}] {detail}")
        for nb_rel, findings in sorted(all_findings.items()):
            for f in findings:
                if cat_filter and f["category"] != cat_filter:
                    continue
                prov = f"\t{f['provenance']}" if args.provenance else ""
                print(f"{nb_rel}\tcell[{f['cell_index']}]\t{f['snippet']}\t{f['category']}{prov}\t{f['line'][:120]}")

    # Mode advisory par defaut (exit 0). --check reserved pour le futur quand
    # le stock wallclock sera draine (cf. condition de sortie de #9434).
    if args.check and wallclock_count > 0:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
