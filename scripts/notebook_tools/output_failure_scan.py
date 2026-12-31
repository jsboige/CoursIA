"""Balayage pur des echecs de sortie (#26364, tranche T7).

Couche de DECISION extraite de ``check_output_failure_text.py`` : elle recoit
du texte ou des structures deja lues (carnets, sorties, metadonnees) et rend
des structures (rapports de scan, couples de capacite). Aucune lecture de
fichier, aucun appel reseau, aucune ecriture, aucun code de sortie, aucune
lecture de l'horloge, aucune journalisation, aucun print.

Les constantes de motifs vivent ici avec les fonctions qui les lisent ;
l'organe ``check_output_failure_text`` les reexporte dans son espace de noms,
si bien que le comportement observable ne change pas. Le raisonnement de
chaque motif reste attache a sa definition ci-dessous.
"""

import re


# Backslash built by codepoint: a literal one does not survive every transport
# intact (heredoc, quoting), and a pattern that arrives half-escaped matches
# nothing WITHOUT raising -- the silent-undercount failure this file exists to
# close would reappear inside the detector itself.
BS = chr(92)


# --- class 1: an external tool could not be started -------------------------
# Every pattern here has a witness in _PATTERN_WITNESSES below. Adding one
# without its witness is how a pattern set starts lying.
#
# DEGRADED_HINT_PATTERNS are the two soft motifs inherited unmeasured from
# check_render_volume_delta._UNAVAILABLE_PATTERNS (#11692): on a fresh sweep
# they are ~93% of the absolute hits, and they are overwhelmingly DELIBERATE
# outputs -- the secrets-hygiene "'configuree' if key else '(non configuree)'"
# shape and designed batch-mode fallbacks. They stay inside
# TOOL_FAILURE_PATTERNS because the GATE counts them in delta (0 -> N on a
# branch is still a signal worth seeing) and the founding-commit replay
# depends on that; the --all SWEEP alone ventilates them out so an advisory
# total does not read as a cleanup backlog that is 93% noise.
DEGRADED_HINT_PATTERNS = (
    re.compile(r"non\s+disponible", re.IGNORECASE),
    re.compile(r"not\s+available", re.IGNORECASE),
)
TOOL_FAILURE_PATTERNS = (
    re.compile(r"problem with converting", re.IGNORECASE),
    re.compile(r"an error occurred trying to start process", re.IGNORECASE),
    re.compile(r"is not installed,\s*install", re.IGNORECASE),
    re.compile(r"add a path to .{0,20} to the path", re.IGNORECASE),
    re.compile(r"executablenotfound", re.IGNORECASE),
    re.compile(r"modulenotfounderror", re.IGNORECASE),
    # FileNotFoundError (#24051), meme regime que ImportError ci-dessous : la
    # FORME d'une exception levee, pas le mot nu. La prose pedagogique cite la
    # classe -- « Attraper des exceptions precises (except FileNotFoundError:)
    # plutot qu'un except Exception nu » -- et cette citation a ete mesuree en
    # delta 0 -> 1 sur une re-execution de 01-Claude-CLI-Bases (grain #24049,
    # reponse LLM stochastique). Trois gardes, dont deux suffisent chacune :
    #   - un nom entre backticks est une citation (`(?<!`)) ;
    #   - un nom precede du mot-cle `except` est un extrait de code : une levee
    #     reelle n'est jamais precedee de `except` (PEP 8 impose une seule
    #     espace, d'ou les deux largeurs epinglees) ;
    #   - il faut un message apres les deux-points (`: ` + jeton), ou une
    #     derniere ligne de trace qui ne porte que le nom. La prose mesuree
    #     s'arrete sur `:)`, sans espace apres le deux-points.
    # `search` saute une citation et rend la levee qui la suit dans le meme
    # flux : la troisieme garde n'absout pas le reste du texte.
    re.compile(r"(?<!`)(?<!except )(?<!except\t)"
               r"fileNotFound(?:Error|Exception)"
               r"(?:\x1b\[[0-9;]*m)*:[ \t]+\S+"
               r"|^[ \t]*(?:\x1b\[[0-9;]*m)*fileNotFound(?:Error|Exception)"
               r"(?:\x1b\[[0-9;]*m)*[ \t\r]*$",
               re.IGNORECASE | re.MULTILINE),
    re.compile(r"command not found", re.IGNORECASE),
    re.compile(r"is not recognized as an internal or external command",
               re.IGNORECASE),
    re.compile(r"n.est pas reconnu en tant que commande", re.IGNORECASE),
    re.compile(r"fichier .{0,12} est introuvable", re.IGNORECASE),
    re.compile(r"no such file or directory", re.IGNORECASE),
    # inherited from check_render_volume_delta._UNAVAILABLE_PATTERNS
    *DEGRADED_HINT_PATTERNS,
    # Interpreteur Lean (#21578) : un `@[extern]` de la Storage TorchLean n'est
    # resolu que par le binaire lie ; dans l'interpreteur, l'evaluation meurt sur
    # ce message, qui atterrit tel quel dans les outputs committes du carnet. La
    # classe est OUTIL (le runtime ne fournit pas la primitive), pas MACHINE : le
    # message ne nomme ni OS, ni repertoire, ni binaire externe. Meme regime que
    # le motif ImportError ci-dessous — la FORME de l'erreur, pas le symbole
    # TorchLean particulier : tout paquet a `@[extern]` produit la meme classe.
    re.compile(r"could not find native implementation of external declaration",
               re.IGNORECASE),
    # ImportError (#20701) : la FORME d'une exception levee (le nom, son
    # deux-points et un message), et non le mot nu. Une reponse de LLM cite la
    # classe dans sa prose (« `ImportError` si la CLI est lancee ... ») : une
    # citation n'est pas un echec. La trace Jupyter colore le nom
    # (ESC[0;31m ... ESC[0m) avant son deux-points, d'ou la reinitialisation
    # facultative. La seconde alternative garde une derniere ligne de trace qui
    # ne porte aucun message. Un gestionnaire qui imprime « Erreur: ImportError:
    # <msg> » en milieu de ligne reste detecte. Le motif ne consomme qu'un jeton
    # apres le deux-points : _is_degraded_hint lit ainsi l'extrait fidelement.
    re.compile(r"(?<!`)ImportError(?:\x1b\[[0-9;]*m)*:[ \t]+\S+"
               r"|^[ \t]*(?:\x1b\[[0-9;]*m)*ImportError(?:\x1b\[[0-9;]*m)*"
               r"[ \t\r]*$",
               re.IGNORECASE | re.MULTILINE),
    # Echec de workflow ComfyUI (#21816). Le service de generation repond une
    # erreur et le carnet commite son repli a la place de l'illustration :
    # exactement le degat C.2 que ce ratchet existe pour voir (#3473 /
    # #11685). Les trois formes sont mesurees sur le blob d'avant #21815 de
    # Barbie-Schreck (commit 0dbdd963ec) : la premiere est la levee du client
    # partage (comfyui_client.py:233), les deux autres sont les lignes que la
    # cellule journalise en repli, une par tour de generation.
    #
    # Ils sont DURS, pas doux : une banniere qui a remplace un rendu n'est pas
    # un mode demo declare, et l'exemption de #18916/#19697 ne doit pas
    # l'absoudre (mesure du 2026-10-24 : sur le blob degrade les trois rendent
    # 4 hits en dur, sur le blob restaure 0). La classe est OUTIL -- un
    # service externe a echoue -- jamais MACHINE : aucun des trois ne nomme un
    # chemin, un OS ou un repertoire.
    #
    # `erreur generation image` est redondant avec `workflow execution failed`
    # SUR CETTE INSTANCE (les deux rendent les memes 2 flux) ; il est garde
    # parce que la cellule journalise ce prefixe quelle que soit l'exception :
    # un delai d'attente produit le meme message sans la levee du client.
    # Ce troisieme motif est EPINGLE A L'INSTANCE : il porte l'orthographe de
    # cette cellule, sans accents. La forme PORTEUSE est la premiere
    # (`workflow execution failed`), independante de l'orthographe -- c'est elle
    # qui couvre tout autre carnet. Un carnet ecrivant « Erreur generation
    # image » avec ses accents demanderait son propre motif mesure : aucune
    # occurrence accentuee n'existe dans les sorties commitees (recherche du
    # 2026-10-24), donc rien n'est devine ici.
    re.compile(r"workflow execution failed", re.IGNORECASE),
    re.compile(r"erreur generation image", re.IGNORECASE),
    re.compile(r"illustration indisponible", re.IGNORECASE),
    # Bandeau de repli du carnet LTX-2 (02-5) -- meme famille ComfyUI que
    # #21816, meme regime : DUR. La cellule attrape toute exception de
    # soumission / polling / recuperation et imprime un bandeau en MAJUSCULES
    # a la place de la sortie reelle (le MP4). Ce bandeau ne portait aucun
    # marqueur reconnu par l'organe : une re-execution faite sur un poste
    # sans le conteneur `comfyui-video` committerait le repli en silence et
    # la CI resterait verte.
    #
    # Mesure (revue Hermes du 05/11 sur #24645) : le mutant du head -- sorties
    # reelles remplacees par ce bandeau -- rend `TOOL_FAILURE 0 -> 0`,
    # `DECLARED_FALLBACK 0 -> 0`, `capability_downgrades: []`,
    # `regressed: false`. Les cinq variantes d'exception realistes
    # (URLError / connection refused / TimeoutError / HTTPError 401 / timeout
    # de polling / RuntimeError de validation de graphe) etaient toutes
    # silencieuses : le motif doit porter sur le MARQUEUR, pas sur le type
    # d'exception.
    #
    # Le motif est epingle au marqueur en MAJUSCULES, SANS IGNORECASE : c'est
    # un marqueur machine, et la forme francaise accentuee
    # (`generation non executee` dans une prose) ne doit pas le declencher.
    #
    # ECART ASSUME ET TRACE (#24780, critere 5) : la forme francaise GENERALE
    # `<service> indisponible` n'est PAS couverte par ce motif. Mesure : le
    # mot `indisponible` apparait dans 125 carnets du depot, dont des replis
    # declares legitimes (`non configuree`, `non disponible`) qui ne doivent
    # pas devenir du bruit -- la rendre bloquante transformerait une
    # famille de replis assumes en rouge de flotte. Le motif couvre donc la
    # forme BANNERE (marqueur en majuscules, une par cellule), pas la forme
    # MOT (n'importe quelle prose ou sortie qui cite un service indisponible).
    # La forme a couvrir est tracee et assumee ici ; la voie complementaire --
    # un jeton porte par le carnet lui-meme -- est suivie cote carnet dans
    # #24786.
    re.compile(r"GENERATION NON EXECUTEE"),
)


# --- benign banners: matched above, and NOT a tool failure -----------------
# The emitter says in the same breath that it fell back to a WORKING
# implementation. The transformers fast-path banner is a PERFORMANCE notice
# -- identical outputs, slower kernel -- and it is already committed on main
# in PT_03 and PT_05, merged as the normal state of the PostTraining series
# (2 occurrences repo-wide, measured 2026-08-19). Blocking PT_02 for carrying
# the same line would send an author to build a CUDA kernel in order to
# silence a warning that changed nothing in the notebook (render-volume delta
# base -> head on #11439: zero loss, PT_02 gains 440 B of widget output).
#
# The exception is LITERAL and narrow on purpose. A general "falling back"
# allowlist would swallow the founding incident itself: its .NET helper ALSO
# fell back -- to a path that destroyed the SVG. Banners are stripped from a
# COPY of the text before matching, so a genuine failure sharing the same
# stream still fires (asserted by --self-test).
BENIGN_BANNERS = (
    re.compile(
        r"\[transformers\]\s*The fast path is not available because one of "
        r"the required library is not installed\.\s*"
        r"Falling back to torch implementation\.",
        re.IGNORECASE),
    # Sandbox interception report (GenAI/Texte 12/13/14, #12508): the confined
    # executor DEMONSTRATES the interception of an import outside its
    # whitelist, and the demo's committed output carries the intercepted
    # exception's class name as DATA -- the word "ImportError" printed by the
    # report line, not a tool that failed to load. The prefix is emitted only
    # by the sandbox runner itself (executer_tests_detaille in 12/13/14); a
    # genuine missing-module failure never carries it. Same regime as the
    # transformers banner: literal, narrow, and a real failure in the same
    # stream still fires (asserted by --self-test).
    re.compile(
        r"echec de chargement intercepte : ImportError: module non autorise"
        r" dans le bac a sable : \S+[^\n]*",
        re.IGNORECASE),
)


# --- class 2: absolute path of the executing machine ------------------------
MACHINE_PATH_PATTERNS = (
    # Windows drive-letter path with at least two segments: D:\dev\CoursIA
    # A >=2-char first segment kills the escaped-newline FP -- an LLM answer
    # carrying a literal backslash-n pair after "n:" read as a Windows path
    # (its first "segment" was the single letter n). Real drive paths never
    # have a one-character segment.
    # BS + BS is the regex source for "one literal backslash": a single BS
    # here would escape the following brace and require a literal "{1,2}"
    # in the text -- a pattern that matches nothing and raises nothing. The
    # witness below is what caught exactly that, before this shipped.
    re.compile("[A-Za-z]:" + BS + BS + "{1,2}"
               + "[^" + BS + BS + '"\\s]{2,60}'
               + BS + BS + "{1,2}"
               + "[^" + BS + BS + '"\\s]{2,60}'),
    re.compile(r"/home/[A-Za-z0-9_.-]{2,32}/"),
    re.compile(r"/Users/[A-Za-z0-9_.-]{2,32}/"),
    re.compile(r"/mnt/[a-z]/[A-Za-z0-9_.-]{2,32}/"),
)

# A web URL is data, not a path of the executing machine. University
# personal pages live under /home/<user>/ on the SERVER
# (https://www.ccs.neu.edu/home/<user>/...), and an LLM answer that cites one
# carries it verbatim: measured on #18567, GenAI/Texte 06, where a web-search
# summary cited a course PDF and the gate reported a machine path. URLs are
# removed from a COPY of the text before path matching, as banners are before
# failure matching. Two forms stay visible on purpose: file:// URLs (they ARE
# local paths) and URLs of a local server (localhost, 127.0.0.1, 0.0.0.0),
# whose path can mirror the executing machine's tree.
_WEB_URL = re.compile(
    r"https?://(?!(?:localhost|127\.0\.0\.1|0\.0\.0\.0)(?:[:/]|$))"
    r"[^\s\"'<>)\]]+",
    re.IGNORECASE)


def _path_probe(text):
    """Copy of ``text`` without its web URLs, for MACHINE_PATH matching."""
    return _WEB_URL.sub(" ", text)


# --- class 4: private address of the executing network (#33244) -----------
# An address of a private network (``192.168.``, ``10.``, ``172.16.`` to
# ``172.31.``) committed in a notebook source or output describes the
# executing machine's LAN -- it does not reproduce on any other machine and
# the secrets-hygiene rule forbids inline environment literals. The founding
# instance was the vLLM inference service (``192.168.1.10:5002``) hard-coded
# as an ``os.environ.get(..., <address>)`` default in seven notebooks and
# echoed by ``httpx`` INFO lines in their committed outputs. This class scans
# BOTH surfaces the other classes miss: cell SOURCES (code and markdown --
# the default-value literal lives there) and raw output text (``httpx``
# lines carry the address inside a URL, which ``_path_probe`` would erase
# before matching).
#
# Docker-internal ranges are exempt, measured on the corpus: ``172.17.`` and
# ``172.18.`` (default bridges, Aspire/Orleans/KernelMemory) and
# ``192.168.112.`` describe no real network. ``10.`` requires a port or a
# path after the last octet: a bare ``10.0.0.0`` is a version string in .NET
# compiler warnings (measured in Texte-10), not an address. The bound that
# leaves: a bare ``10.x.y.z`` in prose, with neither port nor path, is not
# flagged -- the manual sweep of #33244 covers it, the ratchet covers the
# forms that actually leak machine topology.
PRIVATE_ADDRESS_RE = re.compile(
    r"(?<!\d)(?:192\.168\.(?!112\.)"
    r"|172\.(?!17\.|18\.)(?:1[6-9]|2[0-9]|3[01])\.)\d{1,3}\.\d{1,3}"
    r"|(?<!\d)10\.\d{1,3}\.\d{1,3}\.\d{1,3}(?=(?::\d+|/))"
)


# --- MACHINE_PATH : texte de programme affiche (#20120) ----------------------
# Un chemin est une valeur EMISE PAR LE RUNTIME (il change avec la machine qui
# a execute le carnet : le defaut) ou du TEXTE DE PROGRAMME que la cellule
# affiche (un littéral stable, voulu : une cible de montage ecrite dans le
# code montre). Le discriminant retenu -- decision du proprietaire de l'organe
# (ai-01, c.6262311553) sur la mesure po-2024 (c.6086700118) -- est la forme
# OPEN_LITERAL : le chemin ouvre un littéral de chaîne sur sa ligne de sortie,
# c'est-a-dire que le caractere immediatement a sa gauche est un guillemet
# (simple ou double). Sur le corpus de la mesure, la forme separe exactement
# les 2 faux positifs Aspire des 5 occurrences Orleans, avec 0 occurrence
# touchee sur les hote/env.
#
# Bornes assumees, epinglees par --self-test (le comportement EST la limite,
# dite plutot que cachee) :
#   - faux negatif : une ligne runtime qui CITE le chemin entre guillemets
#     (`Serving from "/home/u/x"`, un repr Python) ouvre un littéral et est
#     exemptee ;
#   - faux positif : un chemin nu dans un commentaire de code affiche
#     (`// /home/u/x`) n'ouvre rien et reste signale.
# Les occurrences exemptees sont comptees dans la classe PROGRAM_LITERAL de
# --all : jamais un silence.
#
# #21444 resserre la borne faux negatif sur les lignes de TRACE ou
# D'EXCEPTION : la forme la plus frequente de la fuite de chemin machine
# (secrets-hygiene regle 6, classe B -- le chemin dans une exception, le
# mecanisme meme de l'Epic #21424) est un runtime qui cite son chemin entre
# guillemets dans une traceback. Sur une telle ligne, OPEN_LITERAL n'exempte
# plus : le chemin reste MACHINE_PATH. La limite conservee : une ligne runtime
# citante HORS trace (`Serving from "/home/u/x"`, `Exception message: ...
# 'D:\...'` au style .NET) reste exempte -- epinglee par --self-test.


def _is_program_literal(probe, start, end):
    """True si le chemin ``probe[start:end]`` ouvre un littéral de chaîne --
    le caractere immediatement a sa gauche est un guillemet (forme OPEN_LITERAL
    de la decision ai-01 c.6262311553)."""
    return start > 0 and probe[start - 1] in ('"', "'")


# --- #21444 : lignes de trace/exception, non-exemptibles ---------------------
# Une traceback Python cite ses chemins entre guillemets (`File "/home/u/x"`,
# `FileNotFoundError: [Errno 2] No such file or directory: '/home/u/x'`) : la
# forme OPEN_LITERAL les exempterait, aveuglant le ratchet sur la classe de
# fuite la plus frequente. Sur ces lignes le chemin reste MACHINE_PATH :
#   - ligne de frame de traceback : commence par `File "` (indentation toleree) ;
#   - message errno du runtime : porte `[Errno ` ;
#   - en-tete d'exception : `<Nom>Error: ` / `<Nom>Exception: ` (nom CamelCase
#     colle au deux-points -- `Exception message:` au style .NET ne matche pas,
#     epingle comme borne conservée) ;
#   - en-tete d'avertissement : contient `Warning: `.
_TRACE_LINE_MARKERS = (
    re.compile(r'^\s*File\s+"'),
    re.compile(r'\[Errno '),
    re.compile(r'\b[A-Za-z_][A-Za-z0-9_]*(?:Error|Exception)\s*:'),
    re.compile(r'Warning\s*:'),
)


def _is_trace_line(probe, start):
    """True si la ligne de ``probe`` contenant la position ``start`` est une
    ligne de trace ou d'exception (#21444) -- non exemptible OPEN_LITERAL."""
    line_start = probe.rfind("\n", 0, start) + 1
    line_end = probe.find("\n", start)
    if line_end == -1:
        line_end = len(probe)
    line = probe[line_start:line_end]
    return any(marker.search(line) for marker in _TRACE_LINE_MARKERS)


# --- class 3 (ADVISORY, never gates): capability downgrade -------------------
# #14603. Each half of the couple alone is legitimate: a value can move on a
# same-tier machine swap, a witness line can vanish in an honest output
# change reviewed as code. Only the couple on an UNCHANGED-SOURCE cell says
# "same code, executed elsewhere, with less capability".
#
# Closed, witnessed order table. cuda > cpu is the measured instance
# (#14262); fp16 -> fp32 and device-count -> 0 are the same FORM but have no
# witnessed pair in the repo yet -- extend only with a witness + its replay
# (the pattern-set philosophy above: a class that cannot be shown to fire is
# indistinguishable from one that is unplugged).
CAPABILITY_VALUE_RE = re.compile(
    r"\bdevice\s*[:=]\s*['\"]?(cuda(?:\s*:\s*\d+)?|cpu)\b", re.IGNORECASE)
CAPABILITY_ORDER = {"cuda": 2, "cpu": 1}

# Witness lines: measured on origin/main 2026-09-04 ("VRAM utilisee" x53,
# "GB VRAM" x144 inside GPU-name lines, "GPU : <Cap>" x36). The issue also
# names "CUDA device" / "Using device": zero committed occurrences -- not
# shipped without a witness.
CAPABILITY_WITNESS_PATTERNS = (
    re.compile(r"VRAM\s+utilis.e", re.IGNORECASE),
    re.compile(r"\d+(?:\.\d+)?\s*GB\s+VRAM", re.IGNORECASE),
    re.compile(r"GPU\s*[:=]\s*[A-Z]"),
)


def _cell_output_text(cell):
    """Concatenated textual output of one code cell (stream, text/plain,
    traceback) -- the per-cell view of what output_texts yields per output."""
    parts = []
    for out in cell.get("outputs", []) or []:
        kind = out.get("output_type")
        if kind == "stream":
            text = out.get("text", "")
            parts.append("".join(text) if isinstance(text, list) else str(text))
        elif kind in ("execute_result", "display_data"):
            plain = (out.get("data", {}) or {}).get("text/plain")
            if plain is not None:
                parts.append("".join(plain) if isinstance(plain, list)
                             else str(plain))
        elif kind == "error":
            parts.append("\n".join(str(x) for x in (out.get("traceback", [])
                                                    or [])))
    return "\n".join(parts)


def _cell_source(cell):
    src = cell.get("source", "")
    return "".join(src) if isinstance(src, list) else str(src)


def _capability_values(text):
    """Set of normalised capability values named in an output text
    (subset of CAPABILITY_ORDER keys)."""
    values = set()
    for m in CAPABILITY_VALUE_RE.finditer(text):
        values.add(m.group(1).lower().split(":")[0].strip())
    return {v for v in values if v in CAPABILITY_ORDER}


def _witness_count(text):
    return sum(len(p.findall(text)) for p in CAPABILITY_WITNESS_PATTERNS)


def capability_downgrades(base_nb, head_nb):
    """Advisory findings (#14603): one per cell whose source is byte-identical
    between base and head, whose best capability class strictly DROPPED, and
    from which every witness line vanished. See the class-3 block above for
    why the couple -- not either half -- is the finding."""
    findings = []
    if not base_nb or not head_nb:
        return findings
    base_cells = base_nb.get("cells", []) or []
    head_cells = head_nb.get("cells", []) or []
    for i in range(min(len(base_cells), len(head_cells))):
        b_cell, h_cell = base_cells[i], head_cells[i]
        if b_cell.get("cell_type") != "code" or h_cell.get("cell_type") != "code":
            continue
        if _cell_source(b_cell) != _cell_source(h_cell):
            continue
        b_text, h_text = _cell_output_text(b_cell), _cell_output_text(h_cell)
        b_best = max((CAPABILITY_ORDER[v]
                      for v in _capability_values(b_text)), default=0)
        h_best = max((CAPABILITY_ORDER[v]
                      for v in _capability_values(h_text)), default=0)
        if not b_best > h_best:
            continue
        b_wit, h_wit = _witness_count(b_text), _witness_count(h_text)
        if b_wit > 0 and h_wit == 0:
            findings.append({
                "cell": i,
                "base": "/".join(sorted(_capability_values(b_text))) or "(absent)",
                "head": "/".join(sorted(_capability_values(h_text))) or "(absent)",
                "witness_lost": b_wit,
            })
    return findings


def output_texts(nb):
    """Yield (cell_index, text) for every textual output of every code cell.

    Covers stream (stdout AND stderr) plus the text/plain of execute_result
    and display_data, and error tracebacks. text/html is deliberately
    excluded: an inline SVG is rendered deliverable, and its markup routinely
    contains strings that read like paths.
    """
    for i, cell in enumerate(nb.get("cells", []) or []):
        if cell.get("cell_type") != "code":
            continue
        for out in cell.get("outputs", []) or []:
            kind = out.get("output_type")
            if kind == "stream":
                text = out.get("text", "")
                yield i, ("".join(text) if isinstance(text, list)
                          else str(text))
            elif kind in ("execute_result", "display_data"):
                plain = (out.get("data", {}) or {}).get("text/plain")
                if plain is not None:
                    yield i, ("".join(plain) if isinstance(plain, list)
                              else str(plain))
            elif kind == "error":
                tb = out.get("traceback", []) or []
                yield i, "\n".join(str(x) for x in tb)


def metadata_texts(nb):
    """Yield (location_label, text) for every string-valued metadata key.

    Document-level and cell-level surfaces the output-only scan cannot see.
    A key is scanned because its VALUE is a string -- no name whitelist -- so
    the next metadata key a re-execution leaks is caught the first time it is
    introduced, not after somebody names it.

    ``metadata.papermill.input_path`` / ``output_path`` are repo-relative or
    basename (a pre-commit hook + secrets-hygiene rule 6) and so never match
    the machine-path patterns (verified on the 1234 notebooks, issue #14513
    precaution 1).

    location_label: ``doc:<key>`` for document metadata, ``cell[<i>]:<key>``
    for cell metadata.
    """
    md = nb.get("metadata", {}) or {}
    if isinstance(md, dict):
        for k, v in md.items():
            if isinstance(v, str) and v:
                yield "doc:" + str(k), v
    for i, cell in enumerate(nb.get("cells", []) or []):
        cmd = cell.get("metadata", {}) or {}
        if isinstance(cmd, dict):
            for k, v in cmd.items():
                if isinstance(v, str) and v:
                    yield "cell[%d]:%s" % (i, str(k)), v


def scan(nb, base_nb=None):
    """{class: [(location, matched_text), ...]} for one notebook.

    ``base_nb`` is the same notebook at the merge base, when one exists. It is
    consulted only by the DECLARED_FALLBACK exemption (#18916): a declared
    banner whose base cell carried a substantial output is a capability loss,
    not a demo fallback. The BASE side is never scanned with a base of its own
    (see ``compare``), so the ratchet's base counts keep their historical
    classification and cannot be inflated by the branch under judgement.

    ``location`` is a cell index for output hits, or a metadata descriptor
    (``doc:<key>`` / ``cell[<i>]:<key>``) for metadata hits. Only
    MACHINE_PATH is extended to metadata (issue #14513): metadata does not
    carry tool-failure banners, and the machine-path metadata class is what a
    re-execution leaks. PRIVATE_ADDRESS (#33244) is the one class that also
    scans cell SOURCES (code and markdown): a default-value literal sits
    there, invisible to every output surface.
    """
    found = {"TOOL_FAILURE": [], "MACHINE_PATH": [], "DECLARED_FALLBACK": [],
             "PROGRAM_LITERAL": [], "PRIVATE_ADDRESS": []}
    if not nb:
        return found
    for idx, text in output_texts(nb):
        if not text:
            continue
        probe = text
        for _ban in BENIGN_BANNERS:
            probe = _ban.sub(" ", probe)
        # A hard pattern fires FIRST and is never exemptible (#18916): a real
        # tool failure in the same stream as a declared demo banner stays a
        # TOOL_FAILURE -- including ImportError, which sits AFTER the soft
        # motifs in the tuple and would otherwise be masked by the exemption.
        soft_hit = hard_hit = None
        for pat in TOOL_FAILURE_PATTERNS:
            m = pat.search(probe)
            if not m:
                continue
            if pat in DEGRADED_HINT_PATTERNS:
                if soft_hit is None:
                    soft_hit = m.group(0)
            else:
                hard_hit = m.group(0)
                break
        if hard_hit:
            found["TOOL_FAILURE"].append((idx, hard_hit[:120]))
        elif soft_hit:
            if _declared_fallback(nb, idx, text, soft_hit, base_nb):
                found["DECLARED_FALLBACK"].append((idx, soft_hit[:120]))
            else:
                found["TOOL_FAILURE"].append((idx, soft_hit[:120]))
        path_probe = _path_probe(text)
        for pat in MACHINE_PATH_PATTERNS:
            for m in pat.finditer(path_probe):
                # #20120: program text the cell prints is not a runtime path.
                # Exempted hits stay visible in their own class (never silent).
                # #21444: a trace/exception line never qualifies -- the
                # runtime citing its own path between quotes is the leak,
                # not program text.
                if (_is_program_literal(path_probe, m.start(), m.end())
                        and not _is_trace_line(path_probe, m.start())):
                    found["PROGRAM_LITERAL"].append((idx, m.group(0)[:120]))
                else:
                    found["MACHINE_PATH"].append((idx, m.group(0)[:120]))
        # #33244: a private address inside an output (an ``httpx`` INFO line
        # echoing the request URL). Matched on the RAW text: ``_path_probe``
        # would erase the URL -- and the address with it -- before matching.
        for m in PRIVATE_ADDRESS_RE.finditer(text):
            found["PRIVATE_ADDRESS"].append((idx, m.group(0)[:120]))
    # #33244: the default-value literal lives in the cell SOURCE, which the
    # output loop never sees. Every cell type is scanned (code and markdown):
    # the founding debt sat in a code default and in descriptive prose.
    for idx, cell in enumerate(nb.get("cells", []) or []):
        if not isinstance(cell, dict):
            continue
        src = _cell_source(cell)
        if not src:
            continue
        for m in PRIVATE_ADDRESS_RE.finditer(src):
            found["PRIVATE_ADDRESS"].append((idx, m.group(0)[:120]))
    # #14513: a machine path can also sit in document/cell metadata, invisible
    # to the output-only loop above -- the exact hole that let PT_11c's
    # metadata.path pass the gate green while the branch still carried the
    # path (#14272 / #13891). Scan string-valued metadata too, so the gate
    # sees the surface the convention (secrets-hygiene rule 6) allows fixing.
    for loc, text in metadata_texts(nb):
        path_probe = _path_probe(text)
        for pat in MACHINE_PATH_PATTERNS:
            for m in pat.finditer(path_probe):
                found["MACHINE_PATH"].append((loc, m.group(0)[:120]))
    return found


def _is_degraded_hint(match_text):
    """Ventilation --all (#11692): True if a TOOL_FAILURE hit's extracted
    text IS one of the two soft motifs. The extract is the match of the
    FIRST pattern that fired, and no substantial pattern's match contains a
    soft motif as substring, so this is a faithful discriminator. Used by
    the sweep only -- the gate keeps both classes merged by design."""
    return any(p.search(match_text) for p in DEGRADED_HINT_PATTERNS)


# Demo-mode stub marker (#18916): Lean-10 prints its deliberate skips under a
# literal [SKIP] prefix, both from literal banners and from f-strings that
# interpolate the caught exception -- the form a literal anchor cannot see.
SKIP_MARK = "[SKIP]"


def _base_cell_for(base_nb, cell):
    """La meme cellule (par ``id``) dans le carnet de base, ou None.

    L'``id`` est la cle stable entre deux revisions d'un carnet ; l'index ne
    l'est pas (une cellule inseree decale tout ce qui suit). Une cellule sans
    ``id`` -- ou absente de la base -- rend None : la base n'apporte alors
    aucune preuve, et l'exemption garde son sens historique.
    """
    cid = cell.get("id") if isinstance(cell, dict) else None
    if not cid or not base_nb:
        return None
    for other in base_nb.get("cells", []) or []:
        if isinstance(other, dict) and other.get("id") == cid:
            return other
    return None


def _preserves_base_render(base_cell, head_cell, matched):
    """True si la tete preserve le rendu substantiel de la base (#19640 review).

    Le critere `_substantial_output` ne dit qu'« il y a quelque chose »,
    pas « le rendu specifique de la base survit a la tete ». Le
    contre-exemple fondateur : base = SVG + ligne d'info, tete =
    banniere + ligne d'info. Les deux cellules sont substantielles
    (l'info passe les deux tests), et l'ancien code classait la tete DF
    par `_declared_fallback` -- alors que le SVG a ete REMPLACE par la
    banniere, c'est la classe de degat exacte (#3473 / #11685) que la
    condition de base existe pour attraper.

    Deux formes de preservation, chacune suffit :

    1. **Types MIME non textuels de la base, tous dans la tete.**
       ``image/svg+xml``, ``image/png``, ``text/html``, etc. -- un
       rendu graphique n'a pas toujours de replique ``text/plain``,
       et l'ignorer rouvrirait le trou. Le test est ensembliste : si
       la tete a au moins les memes MIMEs non textuels que la base, le
       rendu n'est pas perdu.

    2. **La banniere matchee figurait deja dans la sortie de la base.**
       Elle n'est alors pas nouvelle, donc ce n'est pas une
       substitution -- c'est une decoration stable, portee par les
       deux cellules. Le predicat est textuel : ``matched in
       _cell_output_text(base_cell)``.

    Le predicat est OR : l'un OU l'autre suffit, parce que les deux
    formes disent la meme chose sous des angles differents (mime
    binaire vs contenu textuel). Une cellule de base SANS MIME non
    textuel et SANS la banniere n'a aucun critere applicable : c'est
    un appel a la forme (1) reussie par vacuite, et la forme (2) qui
    tranche -- et donc la preservation ne tient pas, la tete est
    suspecte.

    Cas vide (base_cell sans outputs, ou sans MIME/text pertinent) :
    on rend ``False`` -- la preservation ne peut pas etre affirmee,
    la prudence l'emporte.
    """
    base_mimes: set[str] = set()
    for out in base_cell.get("outputs", []) or []:
        for mime in (out.get("data") or {}).keys():
            if mime != "text/plain":
                base_mimes.add(mime)
    if base_mimes:
        head_mimes: set[str] = set()
        for out in head_cell.get("outputs", []) or []:
            for mime in (out.get("data") or {}).keys():
                if mime != "text/plain":
                    head_mimes.add(mime)
        if base_mimes <= head_mimes:
            return True
    if matched:
        base_text = _cell_output_text(base_cell)
        if matched in base_text:
            return True
    return False


def _substantial_output(cell):
    """True si la cellule porte une sortie qui n'est pas qu'une banniere.

    Test employe par la condition de base de ``_declared_fallback``. Deux
    formes de contenu comptent :

    - du texte dont au moins une LIGNE ne porte aucun des motifs doux -- une
      banniere ``Graphviz non disponible : rendu du graphe saute`` est donc
      ecartee **ligne a ligne**, pas par suppression du seul motif (qui
      laisserait ``Graphviz  : rendu du graphe saute``, non vide) ;
    - une donnee non textuelle (``image/svg+xml``, ``image/png``, ``text/html``)
      -- un rendu n'a pas toujours de replique ``text/plain``, et l'ignorer
      rouvrirait le trou sur les seules figures.
    """
    for out in cell.get("outputs", []) or []:
        data = out.get("data") or {}
        for mime, value in data.items():
            if mime == "text/plain":
                continue
            if value:
                return True
    kept = []
    for line in _cell_output_text(cell).splitlines():
        if not line.strip():
            continue
        if any(p.search(line) for p in DEGRADED_HINT_PATTERNS):
            continue
        kept.append(line)
    probe = "\n".join(kept)
    for ban in BENIGN_BANNERS:
        probe = ban.sub(" ", probe)
    return bool(probe.strip())


def _in_fallback(cell):
    """True si la cellule porte deja un motif doux en sortie (#19697).

    Une cellule de repli execute son chemin normal AVANT d'echouer : ses
    lignes d'echo (``Inpainting: '...'``, ``Soumission du workflow...``)
    rendent sa sortie ``substantial`` au sens du test ci-dessus sans que ce
    soient des rendus remplaces. La condition de base de ``_declared_fallback``
    ne peut donc pas se lire seule : repli a la base = exemption conservee.
    """
    return any(p.search(_cell_output_text(cell))
               for p in DEGRADED_HINT_PATTERNS)


def _declared_fallback(nb, idx, out_text, matched, base_nb=None):
    """True si une occurrence DOUCE est un fallback DECLARE par la cellule (#18916).

    Le mode demo de Lean-10 (#18893) stubbe lean_dojo absent : chaque cellule
    stubbee imprime une banniere 'non disponible' / 'not available' DELIBEREE,
    et le ratchet la comptait comme TOOL_FAILURE 0 -> N. Le diagnostic C.4 de
    la PR etait CAUSE_DOCUMENTED_ONLY : la sortie dit exactement ce que la
    source declare. Deux ancres, chacune suffit :

    (a) la sous-chaine matchee vit en LITTERAL dans la source -- le print de
        garde du stub l'imprime depuis la source ;
    (b) la source imprime le marqueur [SKIP] et la sortie le porte -- le cas
        d'un stub qui interpole l'exception (``print(f"[SKIP] ...: {e}")``),
        dont la banniere n'est pas un litteral de la source.

    Fail-safe conservateur : toute divergence (chaine absente de la source,
    marqueur absent d'un cote) laisse le hit en TOOL_FAILURE. Les motifs DURS
    ne passent jamais ici -- scan() leur donne priorite meme dans un stream
    stubbe, donc une vraie panne a cote d'une banniere demo reste visible.

    Condition de base (review ai-01 sur #19038, affinee #19697). Les deux
    ancres ci-dessus ne distinguent pas un mode demo DECLARE d'une degradation
    SUBIE a la re-execution : toute cellule a ``try/except`` porte sa banniere
    en litteral dans sa source, les deux tiennent dans la meme ligne. Quand
    ``base_nb`` est fourni et que la meme cellule (par ``id``) portait une
    sortie substantielle ET hors repli a la base, le hit reste TOOL_FAILURE :
    la banniere a REMPLACE un rendu, c'est une perte de capacite (#3473 /
    #11685), pas un repli documente. Une cellule nouvelle, ou deja en repli
    a la base, garde l'exemption -- y compris quand la sortie de repli de la
    base porte des lignes d'echo pre-echec (``Inpainting: '...'``, soumission
    du workflow) : ce sont la sortie normale du chemin de repli, pas des
    rendus remplaces (#19697, faux positif mesure sur 01-5b-Qwen-Image-Edit).
    """
    cells = nb.get("cells", []) or []
    if not (0 <= idx < len(cells)):
        return False
    cell = cells[idx]
    src = _cell_source(cell)
    declared = ((matched and matched in src)
                or (SKIP_MARK in src and SKIP_MARK in out_text))
    if not declared:
        return False
    base_cell = _base_cell_for(base_nb, cell)
# Coexistence (#19638 + #19640): si la cellule porte une sortie
    # substantielle a la fois en base et en head, la banniere est
    # decoration, pas remplacement -- mais seulement si la cellule
    # head preserve le rendu de la base (#19640). La simple
    # substantialite est insuffisante : "try/except: print(banner);
    # print(info)" est substantial des deux cotes via la ligne info,
    # mais le SVG derriere display(...) est perdu -- c'est la
    # substitution que la garde doit attraper. La branche main
    # utilise _in_fallback pour distinguer decoration d'un fallback
    # declare.
    if (base_cell is not None and _substantial_output(base_cell)
            and not _in_fallback(base_cell)
            and not _substantial_output(cell)):
        return False
    if (base_cell is not None and _substantial_output(base_cell)
            and _substantial_output(cell)):
        if _preserves_base_render(base_cell, cell, matched):
            return True
        return False
    return True


def _sample_location(loc):
    """Rend la localisation d'un echantillon telle qu'elle a ete produite.

    Un hit d'output porte un index de cellule entier -> ``cell[7]``. Un hit de
    metadata porte deja son propre label (``doc:<cle>`` ou ``cell[<i>]:<cle>``,
    cf. ``metadata_texts()``) -> l'imprimer verbatim. Sans ce tri, un hit
    metadata de document sortait ``cell[doc:path]`` et un hit metadata de
    cellule ``cell[cell[3]:papermill]`` : lisible, mais mal etiquete.
    """
    if isinstance(loc, str):
        return loc
    return "cell[" + str(loc) + "]"
