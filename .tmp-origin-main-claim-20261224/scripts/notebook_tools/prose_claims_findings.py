#!/usr/bin/env python3
"""La COUCHE DE CONSTAT des claims quantitatives en prose (#26364, tranche T7).

``scripts/notebook_tools/check_prose_quantitative_claims.py`` est l'ORGANE :
il parle au depot (il parcourt les fichiers, il lance `git diff`, il lit les
carnets) et il rend un compte rendu. Ce module est la COUCHE DE CONSTAT : il
reçoit du texte -- ou des structures déjà lues -- et rend des CONSTATs : les
compteurs trouves dans une ligne de prose, la carte des lignes d'un carnet qui
ne sont PAS de la prose, les lignes ajoutees d'un diff, le regroupement des
constats par classe.

Ce module est PUR
-----------------
Il ne parle a PERSONNE : ni reseau, ni disque, ni horloge, ni journal, ni
`git`, ni code de sortie. Il n'imprime rien. Un test le vérifie sur son
ARBRE SYNTAXIQUE (comme le module frere `twin_parity_drift.py`) : un module
pur se teste hors ligne, sur des textes enregistres.

Ce qui se DÉCIDE ici
--------------------
* la PROSE d'un carnet : les lignes qui portent une charge utile de sortie,
  ou le `source` d'une cellule CODE, ne sont pas de la prose
  (`non_prose_lines`) ;
* les LIGNES AJOUTEES d'un diff, et leur numérotation dans le fichier
  nouveau (`added_lines`, `is_ipynb_prose_line`) ;
* le CONSTAT ligne a ligne : les compteurs d'artefacts, de durees, de
  versions et de valeurs stochastiques (`findings_in_text`), et le fait
  qu'un compteur decrive un MODÈLE mathématique plutôt qu'un artefact du
  depot (`is_domain_model_quantity`) ;
* le REGROUPEMENT des constats par classe et par fichier (`group_by_class`,
  `group_by_file`), dont `_emit_grouped` tire son rapport.

Ce qui reste dans l'organe
--------------------------
* la MESURE : le parcours du depot (`scan_all`), la lecture des fichiers,
  le `git diff` (`scan_diff`), la lecture d'un carnet ;
* les ARBITRATIONS : l'allowlist motivee `ARTIFACT_EXEMPTIONS` reste dans
  l'organe -- c'est une table de DECISIONS humaines (chaque entrée porte son
  motif et sa raison ecrite), pas un constat. Le module la reçoit en
  parametre et l'applique ;
* les CODES DE SORTIE et l'affichage : ce module ne rend aucun code, il rend
  des constats.

Ce qui change pour l'exterieur : rien. L'organe garde les memes noms dans son
espace de noms (`scan_all`, `scan_diff`, `_findings_in_text`,
`_emit_grouped`, `_ipynb_non_prose_lines`, `_is_domain_model_quantity`) :
les autres scripts du depot importent l'ORGANE, pas ce module.
"""
from __future__ import annotations

import re
from typing import Any, Sequence

# ----------------------------------------------------------------------------
# Classe « artifact » (#9377) -- compteurs d'artefacts du depot
# ----------------------------------------------------------------------------
# Noms d'artefacts du depot. Un nombre colle a l'un d'eux est une mesure d'etat
# du depot, donc perissable. Volontairement restreint : « 4 proprietes de Nash »
# ou « 3 joueurs » sont du contenu pedagogique, pas de l'etat de depot, et ne
# doivent jamais declencher.
ARTIFACT_NOUNS = r"(?:lignes?|lines?|cellules?|cells?|notebooks?|modules?|fichiers?|files?)"

# Formes attrapees : « (140 lignes) », « ~525 lignes », « **224** notebooks »,
# « 87 cellules ». Le nombre doit preceder immediatement le nom d'artefact.
#
# Note fix (#9434 angle-mort t2) : le lookbehind exclut aussi « # » -- un nombre
# precedent immediatement un diese est une référence (issue/PR GitHub « #5101 »,
# couleur hex « #333333 », ancre/titre markdown), jamais une mesure d'artefact.
COUNT_RE = re.compile(
    r"(?<![\w.#])~?\*{0,2}\d{1,6}\*{0,2}\s+" + ARTIFACT_NOUNS + r"(?![\w-])",
    re.IGNORECASE,
)

# Quantites d'un modèle de domaine, pas compteurs d'artefacts du depot.
# Ces motifs sont volontairement relationnels : le nombre doit être lie a la
# grille ou a la matrice de couverture, et l'exemption porte sur cette seule
# occurrence. « 81 cellules de code » et « 729 lignes dans le notebook »
# restent des compteurs d'artefacts, même dans une phrase qui parle aussi du
# Sudoku.
DOMAIN_GRID_CELLS_RE = re.compile(
    r"(?<![\w.#])(?P<count>~?\*{0,2}\d{1,6}\*{0,2}\s+"
    r"(?:cellules?|cells?))\s+"
    r"(?:de\s+la\s+grille(?:\s+de\s+sudoku)?|du\s+sudoku|"
    r"of\s+(?:the\s+)?(?:9\s*[x×]\s*9\s+)?(?:sudoku\s+)?grid)"
    r"(?![\w-])",
    re.IGNORECASE,
)
DOMAIN_GRID_CELLS_REVERSED_RE = re.compile(
    r"\bgrille\s+(?:de\s+)?sudoku\s+de\s+"
    r"(?P<count>~?\*{0,2}\d{1,6}\*{0,2}\s+cellules?)\b",
    re.IGNORECASE,
)
DOMAIN_COVERAGE_FACTOR_RE = re.compile(
    r"(?<![\w.#])(?P<count>~?\*{0,2}\d{1,6}\*{0,2}\s+lignes?)\*{0,2}"
    r"(?:\s+(?:maximum|max))?\s*=\s*"
    r"(?P<dimensions>\d{1,6}\s+(?:lignes?|positions?)\s*[x×]\s*"
    r"\d{1,6}\s+(?:colonnes?|valeurs?)"
    r"(?:\s*[x×]\s*\d{1,6}\s+valeurs?)?)\b",
    re.IGNORECASE,
)
DOMAIN_COVERAGE_MATRIX_DIMENSION_RE = re.compile(
    r"\b(?:matrice|matrix)\b.{0,60}?\b\d{1,6}\s+colonnes?\s*[x×]\s*"
    r"(?<![\w.#])(?P<count>~?\*{0,2}\d{1,6}\*{0,2}\s+lignes?)\*{0,2}"
    r"(?:\s+(?:maximum|max))?\b",
    re.IGNORECASE,
)
DOMAIN_COVERAGE_PAIR_RE = re.compile(
    r"\b(?:matrice|matrix)\b.{0,100}"
    r"(?<![\w.#])(?P<count>~?\*{0,2}\d{1,6}\*{0,2}\s+"
    r"(?:lignes?|lines?))\*{0,2}(?:\s+(?:maximum|max))?"
    r"\s*[,(:]?\s*(?:une\s+par\s+couple\s+cellule[-–]valeur|"
    r"one\s+for\s+each\s+cell[-–]value\s+pair)\b",
    re.IGNORECASE,
)
# Dimensions enumerees d'une structure (grille, plateau, matrice, table de
# vérité) : « (8 lignes, 3 colonnes) », « 9 lignes + 9 colonnes + 9 blocs »,
# « Swordfish (3 lignes, 3 colonnes) », « 6 lignes x 7 colonnes »,
# « 3 lignes/colonnes ». Le nombre est RELATIONNEL : il est suivi d'une
# seconde dimension sur la même enumeration. Un « 140 lignes » seul, un
# « 9 lignes de code » ou un « 64 lignes » sans colonnes restent des
# compteurs d'artefacts -- et un inventaire d'artefact a deux dimensions
# (« le carnet contient N lignes, N colonnes », « le CSV compte N lignes,
# N colonnes ») reste signale par le garde de prefixe de
# is_domain_model_quantity.
DOMAIN_GRID_ENUMERATION_RE = re.compile(
    r"(?<![\w.#])(?P<count>~?\*{0,2}\d{1,6}\*{0,2}\s+lignes?)\*{0,2}"
    r"\s*(?:[,+/]\s*|[x×]\s*|\bet\s+)"
    r"(?:\*{0,2}\d{1,6}\*{0,2}\s+)?(?:colonnes?|columns?)\b",
    re.IGNORECASE,
)


def is_domain_model_quantity(line: str, count: re.Match[str]) -> bool:
    """Dit si cette occurrence décrit explicitement un modèle mathématique."""
    span = count.span()
    patterns = (
        DOMAIN_GRID_CELLS_RE,
        DOMAIN_GRID_CELLS_REVERSED_RE,
        DOMAIN_COVERAGE_FACTOR_RE,
        DOMAIN_COVERAGE_MATRIX_DIMENSION_RE,
        DOMAIN_COVERAGE_PAIR_RE,
        DOMAIN_GRID_ENUMERATION_RE,
    )
    for pattern in patterns:
        for match in pattern.finditer(line):
            # Un inventaire attribue a un artefact reste signale ; une simple
            # mention du carnet presentant un modèle ne suffit pas. Le prefixe
            # est « nom de l'artefact + verbe de denombrement », immediatement
            # avant le compte ; ses chiffres et espaces de fin sont retires,
            # sinon « le CSV compte 51 561 lignes » le laisse finir par « 51 ».
            # Un fichier de données nomme est aussi un artefact : ses
            # « N lignes × M colonnes » decrivent le fichier, pas un modèle.
            prefix = re.sub(
                r"[\d\s]*$", "", line[line.rfind(";", 0, span[0]) + 1:span[0]]
            )
            if re.search(
                r"\b(?:notebook|carnet|fichier|source\s+file|sortie|output|"
                r"registre|ledger|csv|readme|d[ée]p[ôo]t|repo)\s+"
                r"(?:contient|compte|comprend|poss[èe]de|a|fait|affiche|"
                r"documente|annonce|has|contains|counts|lists)"
                r"(?:\s+(?:aussi|également|egalement|also))?\s*$"
                r"|\b(?:matrice|matrix)\s+de\s+donn[ée]es\s+du\s+"
                r"fichier\s+source\s+a\s*$"
                r"|`?[\w./\\-]+\.(?:csv|tsv|json|parquet|dat|txt|xlsx?)`?"
                r"\s*\|?\s*$",
                prefix, re.IGNORECASE,
            ):
                continue
            if match.span("count") == span:
                return True
            if "dimensions" in match.re.groupindex:
                start, end = match.span("dimensions")
                if start <= span[0] and span[1] <= end:
                    return True
    return False


# ----------------------------------------------------------------------------
# Classe « machine » (#9434) -- durees absolues machine-dependantes
# ----------------------------------------------------------------------------
# Formes attrapees : « 24-127 ms », « ~144 ms », « 0.006 ms », « ~1.9 sec »,
# « 0.2 s », « 2 min ». Unite monolettre « s » (secondes) exige un espace
# avant elle pour eviter les collisions (suffixes, abreviations) ; les unites
# multilettres (ms/sec/min/...) tolerent un espace optionnel. Advisory : un FP
# residuel est acceptable, l'arbitrage est humain (cf angle-mort header).
#
# Note fix (#9434 angle-mort t2, incident ICT-21) : le lookbehind exclut « # »
# -- sinon un numéro d'issue « #5101 s'en dérive » (cell26 ICT-21) etait matche
# comme la duree « 5101 s ». Idem pour toute référence « #NNNN » suivie d'un mot
# en s-/m-/ms/sec/min (144 occurrences repertoriees : issues, couleurs hex).
# Une vraie mesure « ~50 s » (precedee de ~, pas de #) reste capturee.
#
# Note fix (#9434 angle-mort t3) : le lookahead final exclut aussi les
# apostrophes (' et '). Sinon « s » (secondes) collidait avec le debut d'un
# verbe reflechi francais : « les annees 80 s'ecoulent », « 3 s'appliquent »
# etaient matches comme les durees « 80 s », « 3 s ». Une mesure reelle n'est
# JAMAIS suivie immediatement d'une apostrophe (toujours espace/fin/ponctuation) ;
# un « s' » est le debut de s'en/s'applique/s'etend, pas l'unite secondes. Les
# vraies mesures (« ~50 s sur GPU », « 12 s ») restent capturees.
MACHINE_RE = re.compile(
    r"(?<![\w.#])~?\d{1,6}(?:[.,]\d{1,3})?"
    r"(?:"
    r"\s?(?:ms|millisecondes?|sec(?:ondes?)?|min(?:utes?)?)"
    r"|\ss"
    r")"
    r"(?![\w\-'’-])",
    re.IGNORECASE,
)

# ----------------------------------------------------------------------------
# Classe « env » (#9434) -- versions de librairie / ecosystem / interprete
# ----------------------------------------------------------------------------
# « NumPy 2.2.6 », « Python 3.13.3 », « PyTorch 2.1.0 », « pandas 2.0.1 »...
# Une version figee en prose dérive quand l'ecosysteme monte : elle doit être
# tenue par le fichier d'environnement (toolchain, requirements), pas la prose.
#
# Formes tolerees : « `numpy` `2.2.6` » compris (le nom ET la version peuvent
# être tranches). Le separateur tolere tout melange espace/pipeline/backtick -- c'est la forme
# reelle d'une ligne de tableau markdown. Un FP residuel (ligne de statistiques
# « | numpy | 2.2.6 | 0.1 | » voisin) est advisory, l'arbitrage est humain.
# Garde anti-FP (le mot le plus courant de la liste) : « X.Y (fois|×) » est un
# multiplicateur, pas une version citee -- « Python 2.5 fois plus rapide » ne
# doit pas matcher comme version d'interpreteur.
ENV_LIBS = (
    r"NumPy|Pandas|PyTorch|TensorFlow|Keras|scikit-learn|sklearn|SciPy|"
    r"Transformers|LangChain|spaCy|OpenCV|cv2|Matplotlib|Seaborn|NetworkX|"
    r"SymPy|PyMC|ArviZ|Statsmodels|XGBoost|LightGBM|ONNX|vLLM|fastembed|"
    r"jpype|Tweety|OpenSpiel|SemanticKernel|Mathlib|JAX|PyPhi|pyphi|Python"
)
ENV_RE = re.compile(
    r"\b(?:" + ENV_LIBS + r")[|`\s]+v?\d+(?:\.\d+){1,3}(?!\s*(?:fois\b|×))\b",
    re.IGNORECASE,
)

# ----------------------------------------------------------------------------
# Classe « stochastic » (#9434) -- valeurs non reproductibles sans seed
# ----------------------------------------------------------------------------
# Une mesure a virgule (>=2 decimales, signature d'un resultat numerique) co-
# occurring avec un mot-cle de metrique stochastique sur la même ligne. Pour
# un .ipynb, on n'accepte le signalement QUE si le carnet ne seme pas (aucun
# seed amont) ; un carnet seme est reproductible, le chiffre est legitime. Pour
# un .md isole (pas de cellule code amont a vérifier), on signale en advisory
# en documentant l'incertitude. Heuristique conservative : un carnet avec un
# seed n'importe ou est suppose reproductible.
STOCHASTIC_KW_RE = re.compile(
    r"\b(?:fitness|accuracy|pr[eé]cision|score|scores|loss|perte|pertes|"
    r"rendement|f1|wer|bleu|entropy|entropie|exactitude|rappel|recall|"
    r"auc|roc|moyenne|moyen)\b",
    re.IGNORECASE,
)
STOCHASTIC_NUM_RE = re.compile(r"(?<![\w.#])~?\*{0,2}\d{1,6}\.\d{2,}\*{0,2}(?![\w])")

# ----------------------------------------------------------------------------
# Classe « structural » (#9434) -- speedup deterministe par taille (LEGITIME)
# ----------------------------------------------------------------------------
# Formes attrapees : « 2.78e24x », « 2.78e24 », « 4x », « 1,5x ». C'est l'ordre
# de grandeur d'un speedup fixe par la taille du probleme : deterministe, ne
# dérive pas. Explicitement EXCLU du signalement (header taxonomie #9434) ;
# ne figure que sur demande explicite ``--class structural``, en banniere LEGITIME.
#
# Note fix (#9434 angle-mort t1) : la forme « 2.78e24x » (notation scientifique
# SUIVIE du suffixe 'x', PR #9427 App-11-Picross-Python) n'etait PAS attrapee par
# l'alternance originale ``(?:e\d+|x)`` : après avoir consomme « e24 », le
# ``\b`` echouait car le 'x' suivant est un caractere mot. La branche est
# desormais ``(?:e\d+x?|x)`` : la notation scientifique peut être suivie d'un
# 'x' optionnel. Les dimensions WxH (ex. « 100x100 », « 1280x720 ») restent
# exclues : le ``\b`` après le premier 'x' echoue (suivi d'un chiffre).
STRUCTURAL_RE = re.compile(
    r"(?<![\w.#])~?\d+(?:[.,]\d+)?(?:e\d+x?|x)\b",
    re.IGNORECASE,
)

# Une ligne de diff .ipynb qui ouvre un champ JSON autre que "source" est une
# metadonnee machine-ecrite, pas de la prose.
JSON_KEY_RE = re.compile(r'"(?!source")[A-Za-z_][A-Za-z0-9_]*"\s*:')

# Blocs générés : le catalogue a le droit de porter des chiffres, c'est son role.
GENERATED_MARKERS = ("CATALOG-STATUS", "COURSE_CATALOG.generated")

# Pacing pedagogique : un « ### Duree estimee : X minutes » (ou son pendant accentue
# « Duree estimee : X minutes ») dans une cellule markdown reflete l'effort
# demande a l'etudiant, pas une mesure machine. Le scanner FP sur l'unite
# « minutes » des qu'elle apparait dans ce contexte. Arbitrage jsboige 14:05:37Z
# sur #9434 : TN structurel/pedagogique, HORS scope drainage, a GARDER. Ligne
# entiere exoneree de la classe ``machine`` : la presence du motif (avec ou
# sans « : » final, entre « ** ** » ou en tete H2/H3 suivant le prefixe) bascule la
# ligne en TN. Les vraies wall-clock measures (sans le mot-cle pacing) restent
# capturees.
#
# Note fix (#9434 angle-mort t4) : la cle d'exemption est le mot-cle
# « (?:Duree|Duree) + estimee? » (avec ou sans accent, en ASCII ou UTF-8). Le
# suffixe (:, **, espace) est optionnel, le mot-cle seul suffit. L'exemption
# est ligne-complet : un « env. 5 min » isole (sans le mot-cle) reste flague.
# Cf test_machine_re_exempts_student_pacing_lines.
STUDENT_PACING_RE = re.compile(
    r"(?:Dur[ée])e\s+estim[ée]e?",
    re.IGNORECASE,
)


def _exempt_spans(exemptions: Sequence[Any], path: str, line: str) -> list[tuple[int, int]]:
    """Spans de la ligne couverts par une exemption motivee propre a ce fichier.

    Le span est ce qui rend l'exemption BORNEE : elle ne protege pas le
    fichier, elle protege une portion de ligne. Un compteur voisin -- même
    ligne, même nom d'artefact -- reste flague.

    ``exemptions`` est la table d'ARBITRAGE de l'organe : chaque entrée
    porte un chemin EXACT (jamais un glob) et un motif de LIGNE. Seules les
    entrées dont le chemin est celui du fichier scanne considerees protegent
    quelque chose.
    """
    spans: list[tuple[int, int]] = []
    for exemption in exemptions:
        if exemption.path != path:
            continue
        spans.extend(m.span() for m in exemption.motif.finditer(line))
    return spans


def findings_in_text(
    text: str,
    location: str,
    classes: set[str],
    exemptions: Sequence[Any] = (),
    path: str | None = None,
) -> list[tuple[str, str, str]]:
    """Rend [(location, classe, snippet)] pour les classes demandees.

    La ligne est l'unite de co-occurrence pour stochastic (mot-clef + nombre sur
    la même ligne) : evite les faux positifs d'un nombre et d'un mot-clef eloignes.
    La ligne est aussi l'unite d'exemption pacing (cf STUDENT_PACING_RE) : un
    « (Duree) (estimee) : X minutes » est TN pedagogique, jamais un compteur
    machine ; la ligne entiere est exoneree de la classe ``machine``.

    ``path`` (defaut : la partie fichier de ``location``, qui porte un suffixe
    `` MD[<i>]`` pour une cellule de carnet) selectionne les exemptions motivees
    de la classe ``artifact`` : la table est une donnée recue de l'organe, c'est
    l'organe qui la POSSEDE (cf ARTIFACT_EXEMPTIONS).
    """
    target = location.split(" MD[")[0] if path is None else path
    out: list[tuple[str, str, str]] = []
    for line in text.splitlines():
        if any(m in line for m in GENERATED_MARKERS):
            continue
        # Student-pacing exemption (arbitrage jsboige 14:05:37Z #9434) :
        # la ligne est TN pedagogique, on ne rapporte pas la duree machine.
        # Les autres classes (artifact, env, structural, stochastic) restent
        # actives : un « ~50 minutes » colle a un artefact (lignes) reste flag.
        is_pacing = STUDENT_PACING_RE.search(line) is not None
        if "artifact" in classes:
            exempt = _exempt_spans(exemptions, target, line)
            for m in COUNT_RE.finditer(line):
                if is_domain_model_quantity(line, m):
                    continue
                if any(start <= m.start() and m.end() <= end for start, end in exempt):
                    continue
                out.append((location, "artifact", m.group(0).strip()))
        if "machine" in classes and not is_pacing:
            for m in MACHINE_RE.finditer(line):
                out.append((location, "machine", m.group(0).strip()))
        if "env" in classes:
            for m in ENV_RE.finditer(line):
                out.append((location, "env", m.group(0).strip()))
        if "structural" in classes:
            for m in STRUCTURAL_RE.finditer(line):
                out.append((location, "structural", m.group(0).strip()))
        if "stochastic" in classes and STOCHASTIC_KW_RE.search(line):
            for m in STOCHASTIC_NUM_RE.finditer(line):
                out.append((location, "stochastic", m.group(0).strip()))
    return out


# ----------------------------------------------------------------------------
# La PROSE d'un carnet : ce qui n'est PAS de la prose
# ----------------------------------------------------------------------------
# Ouverture d'un bloc `outputs` dans un notebook pretty-print. Le `\s*$` final
# est load-bearing : `"outputs": []` (cellule jamais executee) se referme sur sa
# propre ligne, l'ouvrir ferait avaler tout le reste du fichier.
OUTPUTS_OPEN_RE = re.compile(r'^(\s*)"outputs"\s*:\s*\[\s*$')

# Un bloc "source" ouvre sur sa propre ligne : `"source": [` (un tableau vide
# ou mono-ligne ne colle pas au motif et n'ouvre rien, comme `"outputs": []`).
SOURCE_OPEN_RE = re.compile(r'^(\s*)"source"\s*:\s*\[\s*$')

# Type de la cellule courante : le "source" d'une cellule code est du code
# (region non-prose), celui d'une cellule markdown est LA prose visee.
CELL_TYPE_RE = re.compile(r'^\s*"cell_type"\s*:\s*"(\w+)"')

# En-tete de hunk : `@@ -<a>[,<b>] +<c>[,<d>] @@`. Seul <c> (numéro de depart dans
# le fichier NOUVEAU) nous interesse -- c'est lui qui ancre la numérotation.
HUNK_RE = re.compile(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,\d+)? @@")


def non_prose_lines(text: str) -> set[int]:
    """Lignes (1-based) situees dans une region NON-PROSE d'un notebook.

    Deux regions :

    - le bloc ``outputs`` d'une cellule : la prose d'une cellule et une charge
      utile de sortie se ressemblent ligne a ligne (toutes deux sont des
      chaînes nues, `    "print(...)\\n",` contre `      "  Angel.lean   65
      lignes\\n",`), et seul le bloc les separe ;
    - le bloc ``source`` d'une cellule **code** (#22564 D3) : docstrings et
      commentaires compris. « Une cellule code qui compte et affiche ... On
      ne la regarde pas » (en-tete) : un commentaire Python qui décrit un
      appel (« forward 1 ligne ») ou une empreinte memoire (« negligeables
      sur 1 ligne ») est de la prose technique legitime, pas une mesure
      figee en markdown. Le ``source`` d'une cellule markdown reste LA prose
      visee et n'entre pas dans la carte.

    Les champs `"source"` et `"outputs"` sont a la MEME profondeur, et chaque
    bloc se referme sur une ligne dont l'indentation est celle de la cle.
    C'est cette carte qui separe les regions -- le filtre ligne-a-ligne de
    `scan_diff` ne peut pas le faire seul (il ignore ``cell_type``).

    L'organe LIT le fichier et transmet son texte : ce module ne lit rien.
    """
    inside: set[int] = set()
    base: int | None = None
    cell_type: str | None = None
    for num, raw in enumerate(text.splitlines(), start=1):
        indent = len(raw) - len(raw.lstrip(" "))
        if base is None:
            match = CELL_TYPE_RE.match(raw)
            if match:
                cell_type = match.group(1)
            outputs_match = OUTPUTS_OPEN_RE.match(raw)
            if outputs_match:
                base = len(outputs_match.group(1))
                continue
            if cell_type == "code":
                source_match = SOURCE_OPEN_RE.match(raw)
                if source_match:
                    base = len(source_match.group(1))
                    continue
            continue
        if indent == base and raw.strip().startswith("]"):
            base = None
            continue
        inside.add(num)
    return inside


def added_lines(diff: str) -> list[tuple[str, int, str]]:
    """Lignes AJOUTEES d'un diff : (fichier, ligne du fichier NOUVEAU, texte).

    Seul un diff ``--unified=0`` est lisible ainsi : le corps d'un hunk ne
    porte alors que les lignes ajoutees et supprimees, et la premiere ligne
    « + » est la ligne <c> du fichier nouveau (l'en-tete de hunk donne <c>).

    Les lignes ajoutees des fichiers qui ne sont ni `.md` ni `.ipynb` ne sont
    pas rendues : la numérotation, elle, ne s'avance que pour ces deux
    extensions -- c'est la numérotation du FICHIER vise qui compte.
    """
    current = "?"
    new_ln = 0
    out: list[tuple[str, int, str]] = []
    for line in diff.splitlines():
        if line.startswith("+++ b/"):
            current = line[6:]
            new_ln = 0
            continue
        hunk = HUNK_RE.match(line)
        if hunk:
            # ``--unified=0`` : le corps du hunk ne porte que les lignes ajoutees
            # et supprimees, donc la 1re ligne « + » est la ligne <c> du nouveau
            # fichier. On se place juste avant pour que `+= 1` y tombe.
            new_ln = int(hunk.group(1)) - 1
            continue
        if not line.startswith("+") or line.startswith("+++"):
            continue
        if not (current.endswith(".ipynb") or current.endswith(".md")):
            continue
        new_ln += 1
        out.append((current, new_ln, line[1:]))
    return out


def is_ipynb_prose_line(text: str) -> bool:
    """Vrai si cette ligne d'un .ipynb est de la PROSE (donc a constater).

    Dans un .ipynb, seule une valeur de « source » est de la prose. Les
    champs de metadonnees (`"notes": "... 14/14 cells executed."`, ecrit
    par le populateur metadata.cost) sont machine-ecrits : ils portent
    legitimement des chiffres et ne derivent pas en prose.

    ``text`` est le contenu de la ligne, prefixe « + » du diff retire.
    """
    body = text.lstrip()
    if any(k in text for k in ('"output_type"', '"execution_count"', '"outputs"')):
        return False
    if JSON_KEY_RE.match(body):
        return False
    if '"source"' not in text and not body.startswith('"'):
        return False
    return True


# ----------------------------------------------------------------------------
# Le REGROUPEMENT des constats
# ----------------------------------------------------------------------------


def group_by_class(
    findings: list[tuple[str, str, str]],
) -> dict[str, dict[str, list[str]]]:
    """Regroupe les constats par classe, puis par fichier.

    L'ordre d'insertion des classes suit l'ordre des constats : l'affichage
    reste stable d'un constat a l'autre.
    """
    by_class: dict[str, dict[str, list[str]]] = {}
    for loc, klass, snippet in findings:
        by_class.setdefault(klass, {}).setdefault(
            loc.split(" MD[")[0], []
        ).append(snippet)
    return by_class


def group_by_file(findings: list[tuple[str, str, str]]) -> dict[str, list[str]]:
    """Regroupe les constats par fichier.

    La partie fichier de la localisation est le chemin : une cellule de carnet
    porte un suffixe `` MD[<i>]`` qui ne la distingue pas de sa voisine.
    """
    by_file: dict[str, list[str]] = {}
    for loc, _klass, snippet in findings:
        by_file.setdefault(loc.split(" MD[")[0], []).append(snippet)
    return by_file


# ----------------------------------------------------------------------------
# Les fichiers GÉNÉRÉS et les blocs du catalogue
# ----------------------------------------------------------------------------
# Un fichier qui se declare genere a le droit de porter des chiffres : c'est
# precisement le motif vise (« les données quantitatives sont tenues par le
# CI »). L'exemption n'est donc pas une liste de noms a maintenir, mais la
# presence d'un generateur proprietaire, declaree en tete de fichier.
GENERATED_HEADER_RE = re.compile(
    r"fichier\s+g[eé]n[eé]r[eé]"
    r"|ne\s+pas\s+[eé]diter\s+[aà]\s+la\s+main"
    r"|n'est\s+pas\s+maintenu\s+[aà]\s+la\s+main"
    r"|do\s+not\s+edit\s+(?:this\s+file\s+)?(?:by\s+hand|manually)"
    r"|auto(?:matically)?[-\s]generated",
    re.IGNORECASE,
)

# Bloc genere delimite par les marqueurs du catalogue : le contenu du bloc
# est regénéré, ses chiffres ne derivent pas de la prose -- on le neutralise.
CATALOG_BLOCK_RE = re.compile(
    r"<!--\s*CATALOG-STATUS:START.*?CATALOG-STATUS:END\s*-->", re.DOTALL
)


def declares_generated(text: str) -> bool:
    """Vrai si l'en-tete revendique un generateur proprietaire."""
    head = "\n".join(text.splitlines()[:20])
    return bool(GENERATED_HEADER_RE.search(head))


def neutralize_catalog_block(text: str) -> str:
    """Neutralise les blocs générés délimités par les marqueurs du catalogue.

    Le texte rendu est le texte SANS le bloc : un bloc regénéré ne porte pas
    de constat. Un texte sans marqueur est rendu tel quel.
    """
    if "CATALOG-STATUS:START" not in text:
        return text
    return CATALOG_BLOCK_RE.sub("", text)
