"""Couche d'ANALYSE pure du chronometrage dependant de la machine (#26364).

Tranche T7 : la decision de classification, les exemptions positionnelles et la
lecture des nombres portes par un notebook sont sorties de l'organe
`scripts/notebook_tools/check_machine_dep_timing.py` vers ce module PUR.

Contrat de purete : ce module recoit du texte ou des structures DEJA LUES et
rend des structures. Aucune lecture de fichier, aucun appel reseau, aucune
ecriture, aucun code de sortie, aucune lecture de l'horloge, aucune
journalisation, aucun `print`. L'organe mesure (lit le notebook, les sorties,
les fichiers compagnons), ce module decide. Le cache et la lecture des
compagnons restent dans l'organe, qui confie la decision a
`provenance_for_snippet`.
"""

from __future__ import annotations

import re

# --------------------------------------------------------------------------- #
#  Heuristiques de contexte -- distinguent wall-clock d'un parametre de domaine
# --------------------------------------------------------------------------- #
# Mot-cle qui signale un contexte d'execution wall-clock dans la MEME LIGNE
# (ex : "duree d'execution : 2.4 s", "wall-clock time ~50 ms"). Si absent, on
# ne peut pas affirmer que le chiffre est wall-clock -- il reste "ambiguous".
WALLCLOCK_KEYWORDS = re.compile(
    r"\b(?:wall[\s\-]?clock|temps\s+d['’]ex[ée]cution|dur[ée]e\s+d['’]ex[ée]cution|"
    r"r[ée]sol(?:u|ution|vant)|solve|infer(?:red|ence)?|compute[ds]?|"
    r"elapsed|timing|benchmark(?:\w*)?|latency|throughput|"
    r"performance|mesure|mesur[ée]|performa?nce?)\b",
    re.IGNORECASE,
)

# Mot-cle qui signale un contexte parametre de distribution (bayesien,
# statistique) -- le chiffre est une variable continue du domaine, pas une
# duree machine. Exempt.
DISTRIBUTION_KEYWORDS = re.compile(
    r"\b(?:Gaussian|Normal|prior|posterior|posteriori|likelihood|vraisemblance|"
    r"moyenne|mean|std|sigma|sigma[_\s]?2|variance|precision|"
    r"distribution|mu_|sigma_|mixture|Dirichlet|Gamma|Beta|"
    r"intervalle?\s+de\s+confiance|IC\s+\d|probabilit[ée]?|"
    # #10178 Classe 5 (proposée po-2024, c.66 firsthand) : discriminants
    # bayesiens qui signalent qu'une durée (N min / N minutes) est une
    # quantité de domaine (composante de mélange, observation, trajet,
    # écart-type de la postérieure) et NON un wallclock machine. Sans
    # cette liste, les notebooks de Probas qui modélisent des grandeurs
    # temporelles (durée trajet vélo, durée décision) sont flaggés à tort
    # et un drain détruirait des paramètres du modèle (anti-regression §D).
    r"composantes?|observations?|trajets?|ecarts?[\-\s]?types?)\b",
    re.IGNORECASE,
)

# Mot-cle qui signale une CONSTANTE DE PROTOCOLE (consensus blockchain, canal
# de paiement) -- le chiffre est un parametre du domaine modifie, pas une
# duree machine. Exempt en tant que ``domain_quantity`` (cf. residu 2 #10169) :
# un ``settle_delay`` de canal XRP (3600 s) ou un temps de bloc Ethereum
# (12 blocs ~ 2 min) ne derivent pas d'une machine a l'autre -- ils ne derivent
# pas du tout, ce sont des parametres de consensus.
PROTOCOL_KEYWORDS = re.compile(
    r"\b(?:settle[\s\-_]?delay|settlement|temps\s+de\s+bloc|block[\s\-]?time|"
    r"blocs?(?:\s+(?:d['Ee]thereum|ethereum|de\s+bitcoin|bitcoin))?|"
    r"finalit[ée]|epoch|slot|confirmation|consensus|"
    r"canal\s+de\s+paiement|payment\s+channel|"
    # Tranche SymbolicAI #9434 (2026-08-19) : cadence d'INFRASTRUCTURE
    # (« Cluster CoursIA (4 workers, 30 min cadence) » -- Lean-20 c7).
    # La duree est la periode du cron, constante de configuration du
    # cluster, pas une mesure machine.
    r"cadences?|crons?|p[ée]riodicit[ée]|intervalle\s+de\s+r[ée]veil)\b",
    re.IGNORECASE,
)

# Contrainte de duree de CONTENU (longueur cible d'un media produit) : le chiffre
# est une borne du domaine (longueur max d'une video YouTube Shorts, duree cible
# d'un module de cours), pas une duree machine. Exempt en tant que
# ``domain_quantity`` (#10178 Classe 4). Discriminant : un wallclock strict ne
# s'encadre JAMAIS comme « contrainte de duree » / « duree cible » / « YouTube
# Shorts » / « module de cours » -- ce sont des descripteurs de CONTENU, pas
# d'execution. Verifie firsthand : GenAI/Video cell[12] « contraintes de duree
# (ex: moins de 5 minutes pour YouTube Shorts, ou exactement 10 minutes pour un
# module de cours) » = 2 FP wallclock -> domain_quantity ; le controle positif
# GenAI/Texte/10 cell[56] « Temps : 1M / 40 = 25,000 secondes » (vrai throughput
# compute) ne matche AUCUN de ces signaux et reste wallclock.
CONTENT_DURATION_CONSTRAINT_RE = re.compile(
    r"(?:\bcontrainte[s]?\s+(?:de\s+)?dur[ée]e\b"
    r"|\bdur[ée]e\s+(?:cible|totale|maximale|optimale|finale)\b"
    r"|\bdur[ée]e\s+de\s+la\s+vid[ée]o\b"
    r"|\bYouTube\s+Shorts\b"
    r"|\bmodule\s+de\s+cours\b)",
    re.IGNORECASE,
)

# Parametre de DESIGN d'un pipeline audio/mediatique : silence, fade,
# crossfade, pause, break SSML, extrait -- la duree est une CONSTANTE
# choisie par l'auteur du pipeline (visible dans le code), pas une mesure
# d'execution. Elle ne derive ni de la machine ni d'un re-run. Mesure du
# 2026-08-19 sur la tranche GenAI/Audio (#9434) : ~30 findings wallclock
# sur 3 notebooks (04-6/04-11/04-12) sont exactement cette classe
# (« Silence inter-segment: 500ms », « fade in/out de 200ms », « silences
# de 0.5 s generes par anullsrc », « <break time="500ms"/> », « un extrait
# de 30 s », « rate-limit de 0.2 s »). Proximite exigee (fenetre de 40
# chars sans '.' ni '|' : fin de phrase ou changement de cellule de table
# coupent le lien) pour ne pas exempter une duree qui cotoie le mot param
# par hasard.
PARAM_DURATION_RE = re.compile(
    r"\b(?:silences?|fades?|crossfades?|pauses?|breaks?|interludes?"
    r"|extraits?|seuils?|th?resholds?|rate[\s\-]?limits?)\b"
    r"[^.|]{0,40}?"
    r"\d+(?:[.,]\d+)?\s*(?:ms|millisecondes?|sec(?:ondes?)?|min(?:utes?)?|s)\b",
    re.IGNORECASE,
)

# Constante de CONFIG d'execution : timeout / limite de temps POSE sur le
# pipeline (solveur, build, service externe) -- le chiffre est un parametre
# choisi par l'auteur (visible dans le code qui le pose), pas une mesure
# machine. Mesure du 2026-08-19 sur la tranche SymbolicAI (#9434) : 5
# findings wallclock sur 5 notebooks etaient exactement cette classe
# (« Lancons le solveur CP-SAT avec un timeout de 30 secondes », « timeout
# de 15 minutes » via wsl_papermill, « Un timeout de 30 minutes est
# configure », « Le temps total est limite a 30 minutes », « Timeout =
# 30000, // 30 secondes » dans un listing C# en markdown). Proximite 40
# chars sans '.' ni '|' comme PARAM_DURATION_RE. NB : « limite a N » sans
# mot temps/timeout reste volontairement ABSENT de cette classe -- la forme
# « limitee a N requetes » est un quota de domaine, pas notre sujet ici.
TIMEOUT_LIMIT_RE = re.compile(
    r"\b(?:time[\s\-]?outs?|temps\s+total\s+(?:est\s+)?limit[ée]\s+(?:a|à)\b)"
    r"[^.|]{0,40}?"
    r"\d+(?:[.,]\d+)?\s*(?:ms|millisecondes?|sec(?:ondes?)?|min(?:utes?)?|s)\b",
    re.IGNORECASE,
)

# --------------------------------------------------------------------------- #
#  Taxonomie de sortie
# --------------------------------------------------------------------------- #
# On categorise chaque finding en 4 classes :
# - ``wallclock`` : duree machine-dependante reelle (regex + contexte wall-clock
#   present ou absence de mot-cle distribution). Cible du drainage #9434.
# - ``distribution_param`` : la regex matche mais le contexte est distribution
#   bayesienne/stat (parametre de modele, pas une duree machine). TN dur.
# - ``ambiguous`` : aucun mot-cle de contexte. Le reviewer humain arbitre.
# - ``domain_quantity`` : la duree EST la variable modelisee par le notebook
#   (cf. FP-2 #10162). Propagation per-cell : si le notebook porte
#   distribution_param sur >=1 finding, les autres findings de la meme cellule
#   basculent en domain_quantity plutot qu'en wallclock -- l'unite de temps
#   est le sujet du modele, pas une mesure d'execution.

CATEGORY_WALLCLOCK = "wallclock"
CATEGORY_DISTRIBUTION = "distribution_param"
CATEGORY_AMBIGUOUS = "ambiguous"
CATEGORY_DOMAIN_QUANTITY = "domain_quantity"


# Fourchette / borne : comme `~`, c'est un signal d'ordre de grandeur et NON
# une mesure precise. Conforme au mandat #9434. CHANGES_REQUESTED #10162
# (c.1331+59) : `N-M min`, `< N sec`, `<= N sec`, `N+ min` ne sont PAS des
# wallclock -- ce sont des estimations, donc des soft signals.
def _is_range_bound(line: str, match_start: int, match_end: int) -> bool:
    """Detecte si le match MACHINE_RE est un soft signal (fourchette/borne).

    On regarde une fenetre de 8 chars AVANT match_start + le PREMIER char du
    match (= la borne haute N2 d'une fourchette 'N1-N2 unit'). Renvoie True
    si le match est une fourchette (`N-M`), une borne superieure (`< N`),
    ou une borne inferieure (`N+`).
    """
    # Fenetre de recherche : 8 chars avant match_start + le 1er char du match.
    # NB : on inclut le 1er char du match parce que la fourchette 'N1-N2'
    # a son digit N2 (= debut du match MACHINE_RE) a match_start, et le '-'
    # juste avant. Sans inclure le debut du match, on ne verrait que 'N1-'
    # (et la regex '\d-\d$' ne matche pas, parce qu'on n'a pas N2).
    lo = max(0, match_start - 8)
    hi = min(len(line), match_start + 1)
    window = line[lo:hi]
    # Test 1 : fourchette 'N1-N2 unit' -- '\d-\d' en fin de la fenetre.
    if re.search(r"\d\s*-\s*\d\s*$", window):
        return True
    # Test 2 : borne '< N' ou '<= N' / borne '> N' ou '>= N' -- la borne en
    # fin de fenetre. La borne inferieure stricte est le symetrique oublie
    # de #10162 (Audio-04-12-Compilation-Audio-Python c22 : « narration longs (> 10
    # secondes) » = seuil de classification d'exercice, pas une mesure).
    # NB : un '>' en DEBUT de ligne est un BLOCKQUOTE markdown, pas une
    # borne mathematique -- « > 25 s, zero barre minute chargee »
    # (QCResearch-16-M12-HAR-RV-J-Minute-Python c0, duree mesuree d'un run) reste
    # wallclock. On exige donc du contenu non-blanc AVANT la borne.
    m2 = re.search(r"([<>])\s*=?\s*\d\s*$", window)
    if m2:
        bound_pos = line.rfind(m2.group(1), 0, match_start)
        if bound_pos > 0 and line[:bound_pos].strip():
            return True
    # Test 3 : borne inferieure 'N+' -> le match est 'N X' et le caractere
    # APRES le debut du nombre est '+'. Ex : '5+ min' -> match = '5 min',
    # match_start pointe sur '5', line[match_start:match_start+3] = '5+ '.
    if match_end > match_start and re.match(r"\d\s*\+", line[match_start:match_end + 3]):
        return True
    return False


def _is_detached_approximate(line: str, match_start: int) -> bool:
    """Detecte un marqueur d'ordre de grandeur DETACHE : ``~ 2 min`` (espace).

    Le ``MACHINE_RE`` accolé ``~2 min`` est deja gere (le ``~?`` optionnel
    inclus dans le match -> ``snippet.startswith('~')`` -> skip). Ce helper
    couvre la forme avec espace, ou le ``~`` (ou ``≈``) precede le chiffre
    d'une espace -- cas reel SC-23-Cross-Chain-Python : « 12 blocs Ethereum ~ 2 min »
    (residu 2 #10169). Conforme au mandat #9434 : ordre de grandeur, pas
    mesure precise -> on ne signale pas.
    """
    # Fenetre de 3 chars avant le match : le marqueur + eventuelle espace.
    lo = max(0, match_start - 3)
    window = line[lo:match_start]
    if re.search(r"[~≈]\s*$", window):
        return True
    # Forme FRANCAISE du marqueur d'ordre de grandeur : « de l'ordre de N s »,
    # « de l'ordre de grandeur de N s » (Audio-04-11-Generation-TTS-Python c10 : « chaque
    # segment prend de l'ordre de 3 s a generer » -- deja le traitement
    # sanctionne par le mandat, mais ecrit en toutes lettres la ou le tilde
    # etait attendu). Fenetre elargie a 25 chars : le marqueur le plus long
    # est « ordre de grandeur de ~ ».
    lo2 = max(0, match_start - 25)
    window2 = line[lo2:match_start]
    return bool(re.search(
        r"(?:l['’]\s*)?ordre(?:\s+de\s+grandeur)?\s+de\s*~?\s*$", window2,
        re.IGNORECASE,
    ))


# --- Exemptions positionnelles tranche SymbolicAI (#9434, 2026-08-19) ----- #
# Trois formes ou le match MACHINE_RE n'est PAS une duree mais un token
# derive d'une constante : numero de section decimal, conversion d'unite
# parenthetique, traduction litterale d'un sleep() du code.


def _is_section_number(line: str, match_start: int, snippet: str) -> bool:
    """Numero de section DECIMAL dans un header markdown.

    « ### 2.3 MIN (FIN) -- l'independance des choix » (Lean-16f cell[9]) :
    le match « 2.3 MIN » est le titre de la section 2.3 portant sur l'axiome
    MIN de Conway-Kochen -- pas « 2,3 minutes ». Discriminant double : le
    snippet COMMENCE par un decimal (une vraie duree s'ecrit « 2,3 min » ou
    « 2 min 30 », jamais en position de titre) et un header markdown
    (#..######) precede immediatement le match.
    """
    if not re.match(r"\d+[.,]\d+", snippet):
        return False
    lo = max(0, match_start - 8)
    return bool(re.search(r"#{2,6}\s*$", line[lo:match_start]))


def _is_unit_conversion(line: str, match_start: int) -> bool:
    """Conversion D'UNITE entre parentheses d'une constante primaire.

    « | Recherche | 500s (8.3 min) | 8000 MB | » (Fast-Downward-Legacy
    cell[9]) : le match « 8.3 min » derive arithmetiquement de la borne de
    config 500s posee par l'auteur de la table -- c'est la meme constante
    convertie, pas une mesure machine. Discriminant : une valeur+unite de
    temps ouvre la parenthese immediatement avant le match. (La forme
    entiere « (5 min) » etait deja exoneree par la parenthese pacing
    #10162 ; seul le decimal lui echappait.)
    """
    lo = max(0, match_start - 16)
    return bool(re.search(
        r"\d+(?:[.,]\d+)?\s*(?:ms|s|sec(?:ondes?)?)\s*\(\s*$", line[lo:match_start],
        re.IGNORECASE,
    ))


def _is_code_constant_translation(line: str, match_start: int) -> bool:
    """Traduction litterale d'une constante sleep() du code, meme ligne.

    « `ui_events().poll(10)` avec `sleep(0.1)` = polling toutes les 100ms »
    (Argument_Analysis_UI cell[22]) : le 100ms est la conversion affichee de
    la constante `sleep(0.1)` visible dans la ligne -- il ne peut pas
    deriver d'une machine a l'autre puisqu'il EST le code. Discriminant :
    un appel sleep(N) apparait AVANT le match dans la meme ligne.
    """
    return bool(re.search(
        r"\bsleep\s*\(\s*\d+(?:[.,]\d+)?\s*\)", line[:match_start],
    ))


def _categorize(line: str, snippet: str) -> str:
    """Classifie un finding selon le contexte de la ligne qui le contient.

    Heuristique : on regarde la LIGNE ENTIERE, pas le snippet isole, parce que
    le mot-cle est generalement a proximite du chiffre (« Gaussian(15.33, 1.32)
    -> moyenne 15.33 min, ecart type 1.32 min »). Si la ligne contient un mot
    distribution, on classe en distribution_param. Sinon, si elle contient un
    mot wall-clock ou si le snippet n'a PAS de marqueur `~`, on classe en
    wallclock. Sinon : ambiguous (a arbitrer).
    """
    if DISTRIBUTION_KEYWORDS.search(line):
        return CATEGORY_DISTRIBUTION
    # Constante de protocole (consensus blockchain / canal de paiement) :
    # parametre du domaine, pas une duree machine. Residu 2 #10169.
    if PROTOCOL_KEYWORDS.search(line):
        return CATEGORY_DOMAIN_QUANTITY
    # Contrainte de duree de CONTENU (#10178 Classe 4) : longueur cible d'un
    # media produit (YouTube Shorts, module de cours, duree cible de video).
    # Borne du domaine, pas une duree machine -- les 2 FP GenAI/Video cell[12].
    if CONTENT_DURATION_CONSTRAINT_RE.search(line):
        return CATEGORY_DOMAIN_QUANTITY
    # Parametre de design d'un pipeline audio (silence/fade/pause/extrait...)
    # -- constante du code, pas une duree machine. Cf. PARAM_DURATION_RE.
    if PARAM_DURATION_RE.search(line):
        return CATEGORY_DOMAIN_QUANTITY
    # Constante de CONFIG d'execution (timeout/limite pose sur le pipeline)
    # -- cf. TIMEOUT_LIMIT_RE. Parametre du code, pas une mesure machine.
    if TIMEOUT_LIMIT_RE.search(line):
        return CATEGORY_DOMAIN_QUANTITY
    # Frontiere FP (frontier issue) : cout d'action dans une table de plan.
    # La duree est le RESULTAT d'une arithmetique « N + M = K unit » (ex
    # Planners-08-Temporal-Python cell[37] « 5 + 4 = 9 min » = duree d'une livraison
    # drone). C'est un parametre DETERMINISTE du domaine planifie, pas une
    # duree machine. Le motif est precis (un vrai wallclock ne se rend presque
    # jamais comme une somme explicite `a + b = c unit`) -- Sudoku-13 (controle
    # positif) n'a aucune ligne de cette forme, donc reste detecte.
    # « 13 x 500ms = 6.5s » (04-12 c12/c14/c17, silences d'assemblage) est
    # la meme classe deterministe en multiplication -- l'unite interne du
    # facteur droit (500ms) est acceptee.
    if re.search(
        r"\d+\s*[+×x*]\s*\d+\s*(?:ms|millisecondes?|sec(?:ondes?)?|min(?:utes?)?|s)?\s*=\s*\d+(?:[.,]\d+)?\s*"
        r"(?:min(?:utes?)?|sec(?:ondes?)?|s\b|h(?:eures)?)", line):
        return CATEGORY_DOMAIN_QUANTITY
    if WALLCLOCK_KEYWORDS.search(line):
        return CATEGORY_WALLCLOCK
    # Pas de mot-cle de contexte : on considere que la presence de la regex
    # seule (sans `~`) est un signal wallclock, parce que le drainage #9434
    # assume que les chiffres machine-dep sont ecrits tels quels.
    # L'echec de cette hypothese = FP que le reviewer peut flagger comme
    # TN via une exemption contextuelle.
    return CATEGORY_WALLCLOCK


def _iter_markdown_lines(cell: dict) -> list[str]:
    """Yield les lignes d'une cellule markdown."""
    src = cell.get("source", "")
    if isinstance(src, list):
        src = "".join(src)
    return src.splitlines() if src else []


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
PROVENANCE_TOLERANCE = 0.05

# Echelles admises entre le nombre en prose et la valeur portee par le
# notebook. Mesurees sur les cas reels du depot :
#   1.0     identite (« 2,97 » <- 2.9682, arrondi)
#   1000.0  s -> ms (« ~60 ms » <- 0.0587 s)
#   0.001   ms -> s
#   60.0    min -> s   /  1/60  s -> min
#   0.01    fraction -> pourcentage (« 4,1 % » <- 0.0410)
PROVENANCE_SCALES = (1.0, 1000.0, 0.001, 60.0, 1.0 / 60.0, 0.01)

PROVENANCE_ORDER = ("OUT", "DER", "SRC", "COMP")
PROVENANCE_UNBACKED = "unbacked"

# Budget de lecture des outputs d'un notebook. Les blobs base64 d'images sont
# exclus AVANT ce compte (ils n'apportent aucun nombre lisible et saturaient la
# mesure -- FP observe pendant la calibration).
_OUTPUT_CHAR_BUDGET = 2_000_000

_NUMBER_RE = re.compile(r"[0-9][0-9]*(?:[.,][0-9]+)?")


def _parse_numbers(text: str) -> list[float]:
    """Extrait les nombres d'un texte, virgule decimale francaise comprise.

    « 2,97 » et « 2.97 » rendent tous deux 2.97. C'est le point ou une premiere
    version de cet outil s'est trompee : elle normalisait en SUPPRIMANT la
    virgule, ce qui transformait « 0,041 » en 41.
    """
    out: list[float] = []
    for tok in _NUMBER_RE.findall(text):
        try:
            out.append(float(tok.replace(",", ".")))
        except ValueError:
            continue
    return out


def _values_close(prose: float, carried: float) -> bool:
    """Le nombre en prose correspond-il a une valeur portee, a une echelle pres ?

    La comparaison est RELATIVE (5 %) parce que la prose arrondit : « 2,97 »
    pour 2.9682, « ~60 ms » pour 0.0587 s. Une comparaison exacte ne
    reconnaitrait aucun de ces deux cas, qui sont pourtant la lecture correcte
    d'une sortie.
    """
    for scale in PROVENANCE_SCALES:
        scaled = carried * scale
        if not scaled:
            continue
        if abs(scaled - prose) <= PROVENANCE_TOLERANCE * max(abs(scaled), abs(prose)):
            return True
    return False


def _output_values(data: dict) -> list[float]:
    """Nombres portes par les SORTIES de cellules du notebook.

    Les blobs `image/*` sont exclus : ils ne portent aucun nombre lisible et
    leur base64 produisait des correspondances fortuites.
    """
    budget = _OUTPUT_CHAR_BUDGET
    chunks: list[str] = []
    for cell in data.get("cells", []):
        for out in cell.get("outputs", []) or []:
            if not isinstance(out, dict):
                continue
            texts: list = []
            if "text" in out:
                texts.append(out["text"])
            payload = out.get("data") or {}
            if isinstance(payload, dict):
                for mime, val in payload.items():
                    if mime.startswith("image/"):
                        continue
                    texts.append(val)
            for t in texts:
                if isinstance(t, list):
                    t = "".join(str(x) for x in t)
                if not isinstance(t, str):
                    continue
                chunks.append(t[:budget])
                budget -= len(t)
                if budget <= 0:
                    return _parse_numbers("\n".join(chunks))
    return _parse_numbers("\n".join(chunks))


def _source_values(data: dict) -> list[float]:
    """Nombres declares dans les cellules de CODE (constantes, parametres).

    Une prose qui cite `Thread.Sleep(500)` en disant « 500 ms » ne fabrique
    rien : elle lit une specification du notebook lui-meme.
    """
    chunks: list[str] = []
    for cell in data.get("cells", []):
        if cell.get("cell_type") != "code":
            continue
        src = cell.get("source", "")
        if isinstance(src, list):
            src = "".join(src)
        if isinstance(src, str):
            chunks.append(src)
    return _parse_numbers("\n".join(chunks))


def _derived_ratios(values: list[float], top_n: int = 60, cap: int = 4000) -> list[float]:
    """Ratios entre valeurs de sortie -- les facteurs « ~72x », « ~40 ».

    Un notebook qui mesure 2.97 s et 0.041 s et ecrit « ~72x plus rapide »
    n'affirme rien qui ne soit dans ses sorties : le facteur EST la lecture.
    Bornes (`top_n`, `cap`) : le produit cartesien est quadratique.
    """
    top = sorted({v for v in values if v}, reverse=True)[:top_n]
    ratios: list[float] = []
    for a in top:
        for b in top:
            if not b:
                continue
            r = a / b
            if 1.0 < r < 100_000.0:
                ratios.append(r)
                if len(ratios) >= cap:
                    return ratios
    return ratios


def provenance_for_snippet(
    snippet: str,
    outputs: list[float],
    ratios: list[float],
    sources: list[float],
    companions: list[float] | None = None,
) -> str | None:
    """Decision pure de provenance pour un snippet de finding.

    Reproduit l'ordre de preference OUT > DER > SRC > COMP > unbacked de
    l'organe. Renvoie `None` quand la decision exige les valeurs des fichiers
    compagnons et que l'appelant ne les a pas encore fournies (`companions`
    vaut `None`) : l'organe decide alors de les charger, puis rappelle cette
    fonction. Sans nombre lisible dans le snippet, la provenance est
    `unbacked` sans rien charger.
    """
    prose = _parse_numbers(snippet)
    if not prose:
        return PROVENANCE_UNBACKED
    if any(_values_close(p, o) for p in prose for o in outputs):
        return "OUT"
    if any(_values_close(p, r) for p in prose for r in ratios):
        return "DER"
    if any(_values_close(p, s) for p in prose for s in sources):
        return "SRC"
    if companions is None:
        return None
    if any(_values_close(p, c) for p in prose for c in companions):
        return "COMP"
    return PROVENANCE_UNBACKED
