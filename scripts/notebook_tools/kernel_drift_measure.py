"""La COUCHE DE MESURE de la dérive de noyau, et la DÉCISION du verdict.

L'organe 'scripts/notebook_tools/check_kernel_drift.py' compare le noyau et
les sorties des carnets modifiés entre la base et la tête (#16043, #26364).
Sa logique de mesure et de décision y vivait, mêlée à la lecture des blobs
git, à la lecture du corps de PR et au rendu de la sortie.

Ce module ne parle à PERSONNE : ni réseau, ni disque, ni horloge, ni
journal, ni code de sortie. Il ne lit aucun carnet et n'écrit aucun
fichier : il reçoit des structures DÉJÀ LUES (les deux carnets, leurs
signatures de sortie, les déclarations de la tête) et rend des STRUCTURES
(les dérives retenues, le finding, les causes mécaniques, le hint
d'environnement). Seule la bibliothèque standard est importée ('math',
're') : rien d'autre n'a de prise sur lui.

L'organe garde ce qui lui appartient : la LECTURE (les blobs git, le corps
de PR dans 'PR_BODY_FILE', l'artefact d'environnement sur disque ou dans
l'object store), les EFFETS (sortie texte, sortie JSON, codes de sortie) et
la branche '--explain', dont la SOURCE est vérifiée par un test
('test_check_kernel_drift_env_hint.py') : elle reste donc dans l'organe.

Ce qui est décidé ici
----------------------
* la lecture des marqueurs '# kernel-drift: <classe>' d'un carnet, et les
  erreurs qu'ils portent (classe inconnue, cellule sans id) ;
* la comparaison des signatures de sortie, alignée par identifiant de
  cellule, et le partage entre dérive RÉELLE et simple ADDITION de sortie ;
* la FORME de la signature d'une cellule déclarée non reproductible (nombre
  d'array, arité, motif réel/complexe) ;
* la comparaison d'un intervalle 'requires-python' à l'interpréteur de la
  base, et le CONFLIT de version qui en sort ;
* le hint d'environnement épinglé rendu à partir du TEXTE d'un artefact
  ('requires-python', pin numpy, table d'env de série) ;
* les exemptions de déclaration appliquées à une dérive, et le FINDING
  rendu pour un carnet.

Aucun code de sortie n'est rendu ici, aucun carnet n'est lu : l'organe
garde la lecture et les effets.
"""

import math
import re


# --- Declared non-reproducible measurements (#29907) ---------------------
#
# Some cells print values no correct re-execution can reproduce: wall-clock
# timings and unseeded stochastic estimates. Their float signature differs on
# every run by construction, so ``_signatures_equivalent`` can never accept
# them and a healthy notebook reddens every PR that re-executes it (C.2
# imposes the re-execution as soon as one code cell changes). The cell
# declares itself in its own source, so the declaration travels in the same
# diff as the measurement and stays visible to review:
#
#     # kernel-drift: machine -- temps d'horloge murale, non reproductible
#
# Only the SHAPE of a declared cell's signature is compared (number of
# arrays, arity of each, real/complex pattern): that much is reproducible,
# and a genuine representation change still blocks. The declarations are
# reported on every run in ``non_reproducible_cells`` -- never a silent skip.
# An unknown class exempts nothing (fail-closed), is reported in
# ``declaration_errors``, and fails the run.

NON_REPRODUCIBLE_CLASSES = ("machine", "stochastic")

#: ``# kernel-drift: <class> [-- justification]`` anywhere in a code cell.
NON_REPRODUCIBLE_MARKER_RE = re.compile(
    r"^[ \t]*#[ \t]*kernel-drift[ \t]*:[ \t]*([A-Za-z][A-Za-z_-]*)([^\n]*)$",
    re.MULTILINE,
)


def _array_shape(array_text):
    """Shape of one matched float array: arity + real/complex pattern."""
    inner = array_text.strip().lstrip("[(").rstrip("])")
    tokens = [token.strip() for token in inner.split(",")]
    return (len(tokens), tuple(token.endswith("j") for token in tokens))


def signature_shape(sig):
    """Reproducible part of a cell signature: arrays, arity, kinds.

    The values of a declared non-reproducible cell change at every run; the
    count of printed arrays, the arity of each and the real/complex pattern
    do not. Comparing them keeps a representation change detectable while
    the measurement itself is free to vary.
    """
    return (len(sig), tuple(_array_shape(array) for array in sig))


def declared_non_reproducible_cells(nb):
    """Read ``# kernel-drift: <class>`` markers from a notebook's code cells.

    Returns ``(declarations, errors)``:
      * ``declarations``: code-cell id -> ``{"class", "justification"}``;
      * ``errors``: list of ``{"cell", "class", "reason"}`` for markers that
        exempt nothing -- unknown class, or a cell carrying no id (a
        declaration is addressed by id; without one it cannot apply).
    """
    declarations = {}
    errors = []
    for cell in nb.get("cells", []):
        if cell.get("cell_type") != "code":
            continue
        source = cell.get("source", "")
        if isinstance(source, list):
            source = "".join(source)
        cid = cell.get("id")
        for match in NON_REPRODUCIBLE_MARKER_RE.finditer(source):
            raw_class = match.group(1).strip().lower()
            tail = (match.group(2) or "").strip()
            justification = tail.lstrip("-—–").strip()
            if raw_class not in NON_REPRODUCIBLE_CLASSES:
                errors.append({
                    "cell": cid,
                    "class": raw_class,
                    "reason": ("classe inconnue (attendu: "
                               + " | ".join(NON_REPRODUCIBLE_CLASSES) + ")"),
                })
                continue
            if not cid:
                errors.append({
                    "cell": None,
                    "class": raw_class,
                    "reason": "cellule sans id : declaration non applicable",
                })
                continue
            declarations[cid] = {"class": raw_class,
                                 "justification": justification}
    return declarations, errors


def _parse_array_values(array_text):
    """Parse one matched array string into a tuple of numbers.

    Returns None when ANY token fails to parse (fail-closed: the caller
    then falls back to textual comparison, never to a false equivalence).
    Complex tokens (trailing ``j``) are parsed with ``complex()``.
    """
    inner = array_text.strip().lstrip("[(").rstrip("])")
    values = []
    for token in inner.split(","):
        token = token.strip()
        try:
            values.append(complex(token) if token.endswith("j") else float(token))
        except ValueError:
            return None
    return tuple(values)


def _within_ulp(a, b, max_ulp=1):
    """Vrai quand a et b sont egaux a ``max_ulp`` ULP pres (#19961).

    Reels : marche ``nextafter`` bornee a ``max_ulp`` pas (exactitude de la
    mesure, pas une approximation ``isclose``). Complexes : chaque partie
    dans la meme tolerance. NaN == NaN est accepte (deux executions du meme
    calcul non-branche produisent NaN toutes deux) ; infini exige l'egalite
    exacte et le meme signe.
    """
    if isinstance(a, complex) or isinstance(b, complex):
        try:
            ar, ai = (a.real, a.imag) if isinstance(a, complex) else (a, 0.0)
            br, bi = (b.real, b.imag) if isinstance(b, complex) else (b, 0.0)
        except AttributeError:
            return False
        return (_within_ulp(ar, br, max_ulp) and _within_ulp(ai, bi, max_ulp))
    if math.isnan(a) and math.isnan(b):
        return True
    if math.isnan(a) or math.isnan(b):
        return False
    if math.isinf(a) or math.isinf(b):
        return a == b
    if a == b:
        return True
    lo, hi = (a, b) if a < b else (b, a)
    # La marche nextafter couvre aussi les sous-normaux depuis 0.0 :
    # nextafter(0.0, inf) est le plus petit sous-normal, et chaque pas
    # suivant avance d'un sous-normal -- pas de cas special.
    current = lo
    for _ in range(max_ulp):
        current = math.nextafter(current, math.inf)
        if current >= hi:
            return True
    return current >= hi


def _signatures_equivalent(base_sig, head_sig, max_ulp=1):
    """Compare deux signatures float au sens de la decision #19961.

    Bruit assume : deux signatures dont les valeurs sont egales a 1 ULP pres
    ne sont PAS un drift -- c'est l'extension a la signature float de la
    doctrine #17371 (le drift de patch ne change pas la semantique, les
    re-execs cross-machines de la flotte produisent des byte-repr differents
    a 1 ULP pres, mesure #19961 : base 3.13.13 vs head 3.13.3 sur ICT-23).
    Un token qui ne parse pas retombe sur l'egalite TEXTUELLE de la paire
    (fail-closed) : on ne fabrique jamais une equivalence non mesuree.
    """
    if len(base_sig) != len(head_sig):
        return False
    for b_text, h_text in zip(base_sig, head_sig):
        if b_text == h_text:
            continue
        b_vals = _parse_array_values(b_text)
        h_vals = _parse_array_values(h_text)
        if b_vals is None or h_vals is None:
            return False
        if len(b_vals) != len(h_vals):
            return False
        if not all(_within_ulp(b, h, max_ulp) for b, h in zip(b_vals, h_vals)):
            return False
    return True


def _code_index_by_id(nb):
    """Build a mapping cell_id -> ordinal index for code cells only.

    PR #16466 review (NanoClaw, exact-head 637a64ca): the previous
    ``_cell_index_by_id`` walked ALL cells (markdown + code), but
    ``float_signatures`` only emits one tuple per code cell. Mixing
    those two spaces produced two pathologies at once:

      * Markdown cells appeared as drift entries because their ordinal
        in ``_cell_index_by_id`` resolved to a code cell's signature in
        ``float_signatures`` (false positive on markdown).
      * Code cells with shifted ordinals (after a markdown insertion)
        compared their base/head signatures against the wrong code cell
        (true code drift missed, markdown phantom listed instead).

    Fix: walk code cells only, build the id->code-index map in the same
    order as ``float_signatures`` consumes them. New markdown cells
    (markdown present in head but absent in base) are simply absent from
    ``base_ids`` and never enter the diff set; only new code cells
    (``head_ids - base_ids``) are reported as added cells.

    Defect 2 (PR #16082 review) original ordinal-vs-id alignment is
    preserved: when at least one notebook has any id, alignment is by
    id within the code-cell space; when neither notebook carries ids,
    we fall back to ordinal (``_diff_signatures_ordinal``).
    """
    result = {}
    code_idx = 0
    for cell in nb.get("cells", []):
        if cell.get("cell_type") != "code":
            continue
        cid = cell.get("id") or None
        if cid:
            result[cid] = code_idx
        code_idx += 1
    return result


def _code_source_by_id(nb):
    """Map code-cell id -> its source text, whitespace-stripped.

    The source is the stable identity of a cell across base and head: a
    re-serialisation regenerates the nbformat ids and touches nothing else,
    so an id-only comparison cannot tell "this cell was replaced" from
    "this cell is new".
    """
    out = {}
    for cell in nb.get("cells", []):
        if cell.get("cell_type") != "code":
            continue
        cid = cell.get("id")
        if not cid:
            continue
        src = cell.get("source", "")
        if isinstance(src, list):
            src = "".join(src)
        out[cid] = src.strip()
    return out


def _diff_signatures_raw(base_sig, head_sig, base_nb=None, head_nb=None):
    """Return a list of cell identifiers whose float signature changed.

    Defect 2 fix: aligns by code-cell id when notebooks are provided
    (stable under insertions of either markdown or new code cells);
    falls back to ordinal otherwise (legacy). Returns a list of ids
    (str) when aligned by id, or ints (legacy).

    PR #16466 review (NanoClaw, exact-head 637a64ca): the id->index map
    is built from CODE cells only (``_code_index_by_id``), so the
    ordinals match ``float_signatures``' own code-only ordinals.
    Markdown cells are invisible to this map: they neither drift
    themselves nor shift code cells' indices.

    #17232: added code cells are no longer reported unconditionally --
    only those carrying a non-empty float signature are.
    #23364: and, among those, only when a base-only cell carries the same
    source, i.e. when the cell was re-identified rather than added. A
    genuinely added cell has no base signature to drift from (see the loop
    in the id-aligned branch below).
    """
    # If we have notebooks with cell ids, align by id
    if base_nb is not None and head_nb is not None:
        base_ids = _code_index_by_id(base_nb)
        head_ids = _code_index_by_id(head_nb)
        # Only consider cells present in BOTH (intersection), plus
        # report new code cells (in head but not base) as drifts.
        common = set(base_ids.keys()) & set(head_ids.keys())
        if not common:
            # No common ids (either both legacy/no-id notebooks, or only
            # one side has ids and the other has none) -> fall back to
            # ordinal (legacy code cells). Fix c.681: cover the case
            # where base_ids and head_ids are both empty (notebooks
            # without any cell ids) -- jsboige CONCERNS d008d8b8fa.
            return _diff_signatures_ordinal_raw(base_sig, head_sig)
        diffs = []
        # Common code cells: compare signatures by code-ordinal
        for cid in sorted(common):
            b_idx = base_ids[cid]
            h_idx = head_ids[cid]
            b = base_sig[b_idx] if b_idx < len(base_sig) else ()
            h = head_sig[h_idx] if h_idx < len(head_sig) else ()
            if b != h and not _signatures_equivalent(b, h):
                diffs.append(cid)
        # Added code cells: a cell present only in head. Two very different
        # things hide here, and only one of them can drift.
        #
        #   * A cell RE-IDENTIFIED by a re-serialisation: nbformat hands it a
        #     fresh id while its source is untouched (#17232 -- papermill's
        #     `injected-parameters` cell is the measured case). Its source
        #     still matches a base cell that disappeared, so a base signature
        #     exists and the comparison is meaningful.
        #   * A cell genuinely ADDED by the PR. It has no base counterpart and
        #     therefore nothing to drift FROM. Reporting it unconditionally
        #     reddened every PR whose new cell printed numbers shaped like a
        #     float array -- Wilson intervals such as `[0.57,1.00]`, which
        #     FLOAT_ARRAY_RE cannot tell from a 2-element ndarray (#23364,
        #     measured on PR #23273: 8 -> 10 code cells, 0 id lost, the two
        #     flagged cells had no base cell with the same source).
        #
        # So an added cell is reported ONLY when a base-only cell carries the
        # same source; otherwise it is new content, not drift.
        base_only = set(base_ids.keys()) - set(head_ids.keys())
        base_src = _code_source_by_id(base_nb)
        head_src = _code_source_by_id(head_nb)
        for cid in sorted(set(head_ids.keys()) - set(base_ids.keys())):
            h_idx = head_ids[cid]
            if not (h_idx < len(head_sig) and head_sig[h_idx]):
                continue
            twin = next((b for b in sorted(base_only)
                         if base_src.get(b) == head_src.get(cid)), None)
            if twin is None:
                continue
            b_idx = base_ids[twin]
            b = base_sig[b_idx] if b_idx < len(base_sig) else ()
            if (b != head_sig[h_idx]
                    and not _signatures_equivalent(b, head_sig[h_idx])):
                diffs.append(cid)
        return diffs
    return _diff_signatures_ordinal_raw(base_sig, head_sig)


def _diff_signatures_ordinal_raw(base_sig, head_sig):
    """Legacy ordinal alignment: returns int indices.

    #25413 : une cellule PRESENTE a la base (i < len(base_sig)) qui y etait
    vide (base_sig[i] == ()) et porte une sortie a la tete est une addition
    de contenu, pas une derive. Au-dela de la base (i >= len(base_sig)) il
    s'agit d'une cellule NOUVELLE, qui reste rapportee.
    """
    diffs = []
    n = max(len(base_sig), len(head_sig))
    for i in range(n):
        b = base_sig[i] if i < len(base_sig) else ()
        h = head_sig[i] if i < len(head_sig) else ()
        if b != h and not _signatures_equivalent(b, h):
            diffs.append(i)
    return diffs


def _cell_output_text(cell):
    """Concatenated text of a cell's outputs (stream + text/plain data)."""
    parts = []
    for o in cell.get("outputs", []):
        t = o.get("text")
        if t is None and isinstance(o.get("data"), dict):
            t = o["data"].get("text/plain")
        if t:
            parts.append("".join(t) if isinstance(t, list) else t)
    return "".join(parts)


def _output_text_survives(base_cell, head_cell):
    """True quand le texte de sortie de la base est encore present en tete.

    Distingue l'ADDITION d'un print (le contenu de base survit, une ligne
    float s'ajoute apres lui -- PR #27915) du REMPLACEMENT de sortie (le
    texte de base a disparu, cas ``test_existing_non_float_output_is_not_
    treated_as_empty`` : la, il existe bien une valeur de reference qui a
    derive et le verdict drift se maintient).
    """
    b = _cell_output_text(base_cell)
    return bool(b) and b in _cell_output_text(head_cell)


def _partition_output_added(diffs, base_nb, head_nb, base_sig=None):
    """Separate signatures introduced by a first output from actual drift.

    #25413 etendu (cas mesure PR #27915, cellule c371d193) : la classe
    ``added`` couvre aussi une cellule commune dont la sortie de base
    EXISTAIT mais ne portait aucun texte float-array, ET dont le texte
    de base survit dans la sortie de tete -- une PR qui ajoute un print
    de valeurs mesurees a une cellule existante produit exactement ce
    profil (signature de base vide, signature de tete neuve), qui n'est
    pas une derive de repr mais une addition de contenu. Si le texte de
    base a disparu (remplacement de sortie), le verdict drift se
    maintient. Les additions partent en advisory ``output_added_cells``,
    jamais en ``signature_drift_cells`` bloquant.
    """
    base_cells = [c for c in base_nb.get("cells", [])
                  if c.get("cell_type") == "code"]
    head_cells = [c for c in head_nb.get("cells", [])
                  if c.get("cell_type") == "code"]
    base_ids = _code_index_by_id(base_nb)
    head_ids = _code_index_by_id(head_nb)
    base_sources = _code_source_by_id(base_nb)
    head_sources = _code_source_by_id(head_nb)
    base_only = set(base_ids) - set(head_ids)
    head_only = set(head_ids) - set(base_ids)
    added, drift = [], []
    for cell in diffs:
        if isinstance(cell, int):
            b_idx = h_idx = cell
        else:
            h_idx = head_ids[cell]
            twin = cell if cell in base_ids else None
            if twin is None:
                source = head_sources.get(cell)
                candidates = [b for b in base_only
                              if base_sources.get(b) == source]
                head_candidates = [h for h in head_only
                                   if head_sources.get(h) == source]
                if len(candidates) == len(head_candidates) == 1:
                    twin = candidates[0]
            b_idx = base_ids.get(twin, -1)
        base_sig_empty = (base_sig is not None
                          and 0 <= b_idx < len(base_sig)
                          and base_sig[b_idx] == ())
        base_survives = (base_sig_empty
                         and 0 <= b_idx < len(base_cells)
                         and 0 <= h_idx < len(head_cells)
                         and _output_text_survives(base_cells[b_idx],
                                                   head_cells[h_idx]))
        if (0 <= b_idx < len(base_cells) and 0 <= h_idx < len(head_cells)
                and (base_cells[b_idx].get("outputs") == [] or base_survives)
                and head_cells[h_idx].get("outputs")):
            added.append(cell)
        else:
            drift.append(cell)
    return drift, added


_REQUIRES_PYTHON_RE = re.compile(r"""requires-python\s*=\s*["']([^"']+)["']""")
_NUMPY_PIN_RE = re.compile(r"numpy\s*([<>=!~][0-9A-Za-z.,<>=!~*]*)")
# #25381 : table d'env de serie, prefereree aux champs project generiques
# quand elle existe (le plancher d'installation du coeur n'est pas l'env
# dans lequel re-executer les notebooks de la serie).
_SERIES_PIN_TABLE_RE = re.compile(
    r"\[tool\.coursia\.pinned_env\](.*?)(?=\n\[|\Z)", re.S)
_SERIES_NUMPY_RE = re.compile(r"""numpy\s*=\s*["']([^"']+)["']""")


_VERSION_HEAD_RE = re.compile(r"^(\d+)(?:\.(\d+))?(?:\.(\d+))?")
_CLAUSE_RE = re.compile(r"^(>=|<=|==|!=|>|<)\s*(.+)$")


def _version_tuple(text):
    """``"3.9.25"`` -> ``(3, 9, 25)`` ; ``"3.13"`` -> ``(3, 13)``.

    Rend les composants REELLEMENT ecrits, sans remplissage : ``==3.9`` est une
    correspondance de prefixe (PEP 440), pas l'egalite avec ``3.9.0``. Le
    remplissage se fait au moment de la comparaison d'ordre, dans
    ``_cmp_pad``. ``None`` quand le texte ne commence pas par un numero.
    """
    match = _VERSION_HEAD_RE.match(str(text or "").strip())
    if not match:
        return None
    return tuple(int(part) for part in match.groups() if part is not None)


def _cmp_pad(left, right):
    """Deux tuples de version ramenes a la meme longueur, remplis de zeros."""
    width = max(len(left), len(right))
    return (left + (0,) * (width - len(left)),
            right + (0,) * (width - len(right)))


def _requires_python_allows(spec, version):
    """Le ``requires-python`` epingle peut-il heberger ``version`` ?

    Rend ``True``, ``False``, ou ``None`` quand la comparaison n'est pas
    mesurable (spec absent, borne non numerique, operateur ``~=`` ou joker).
    Le ``None`` est une absence de mesure : l'appelant ne doit pas le rendre
    comme une autorisation -- il n'ajoute simplement aucun conflit.

    #22297 : le garde nommait l'artefact epingle sans verifier que l'intervalle
    qu'il porte peut heberger l'interpreteur de la BASE. Sur la serie ICT,
    ``requires-python = ">=3.9,<3.10"`` est un conseil qu'on ne peut pas suivre
    quand la base enregistre 3.13 : le rejeu sous 3.9 est une descente
    major.minor, que ce meme garde refuse. L'indice produisait donc la panne
    qu'il pretendait resoudre.
    """
    target = _version_tuple(version)
    if target is None:
        return None
    clauses = [c.strip() for c in str(spec or "").split(",") if c.strip()]
    if not clauses:
        return None
    for clause in clauses:
        match = _CLAUSE_RE.match(clause)
        if not match:
            return None
        op, raw = match.group(1), match.group(2).strip()
        bound = _version_tuple(raw)
        if bound is None:
            return None
        padded_target, padded_bound = _cmp_pad(target, bound)
        if op == ">=" and not padded_target >= padded_bound:
            return False
        if op == ">" and not padded_target > padded_bound:
            return False
        if op == "<=" and not padded_target <= padded_bound:
            return False
        if op == "<" and not padded_target < padded_bound:
            return False
        if op == "==" and target[:len(bound)] != bound:
            return False
        if op == "!=" and target[:len(bound)] == bound:
            return False
    return True


def _pinned_range_starts_above_base(spec, version):
    """Whether a supported lower bound requires a higher major.minor.

    A range that excludes an older base is not automatically a downgrade:
    ``>=3.9,<3.10`` can be followed from a Python 3.8 base by upgrading to 3.9.
    Only an explicitly lower-only range should be described as a downgrade.
    """
    target = _version_tuple(version)
    if target is None:
        return False
    target_mm = target[:2]
    clauses = [c.strip() for c in str(spec or "").split(",") if c.strip()]
    for clause in clauses:
        match = _CLAUSE_RE.match(clause)
        if not match:
            return False
        op, raw = match.group(1), match.group(2).strip()
        bound = _version_tuple(raw)
        if bound is None:
            return False
        if op in (">=", ">", "=="):
            padded_bound, padded_target = _cmp_pad(bound[:2], target_mm)
            if padded_bound > padded_target:
                return True
    return False


# ---------------------------------------------------------------------------
# Le HINT d'environnement épinglé : le cœur PUR de 'canonical_env_hint'.
# ---------------------------------------------------------------------------


def env_hint_from_artifact(artifact, text, base_language_version=None,
                            from_object_store=False):
    """Rend le hint d'environnement épinglé à partir du TEXTE de l'artefact.

    Cœur pur de 'canonical_env_hint' : l'organe MESURE (il cherche et lit
    l'artefact, sur disque ou dans l'object store), le module DÉCIDE (il rend
    le hint). Le dict rendu porte 'artifact', et selon le contenu de l'artefact
    'requires_python', 'numpy_pin' et 'version_conflict' ; 'from_object_store'
    signale que le texte vient de l'object store (sparse-checkout, #20868).
    """
    hint = {"artifact": artifact}
    if from_object_store:
        hint["from_object_store"] = True
    # #25381 : un package peut avoir un PLANCHER D'INSTALLATION
    # (project.requires-python -- coeur leger, consommateurs hors
    # serie) ET un ENV DE SERIE plus strict, porte par un extra et
    # declare dans [tool.coursia.pinned_env]. Pour les notebooks
    # DE la serie, l'env a nommer est celui de la serie, pas le
    # plancher : la table, quand elle existe, prime sur les champs
    # project generiques.
    series_block_m = _SERIES_PIN_TABLE_RE.search(text)
    series_block = series_block_m.group(1) if series_block_m else ""
    requires_python = (
        _REQUIRES_PYTHON_RE.search(series_block)
        if series_block else None
    ) or _REQUIRES_PYTHON_RE.search(text)
    if requires_python:
        spec = requires_python.group(1)
        hint["requires_python"] = spec
        # #22297 : une plage épinglée entièrement sous la version de
        # base est un faux remède (suivre la plage rétrograderait le
        # noyau). Une base plus ancienne que la borne basse peut, au
        # contraire, suivre la plage par une montée de version.
        if base_language_version:
            allowed = _requires_python_allows(spec, base_language_version)
            if (allowed is False
                    and not _pinned_range_starts_above_base(
                        spec, base_language_version)):
                hint["version_conflict"] = (
                    f"the pinned range {spec} cannot host the base "
                    f"interpreter {base_language_version}: re-executing "
                    f"there would be a major.minor DOWNGRADE, which "
                    f"this gate refuses -- the pinned environment is "
                    f"not a followable remedy for this notebook")
    numpy_pin = (
        _SERIES_NUMPY_RE.search(series_block)
        if series_block else None
    ) or _NUMPY_PIN_RE.search(text)
    if numpy_pin:
        hint["numpy_pin"] = f"numpy{numpy_pin.group(1)}"
    return hint


# ---------------------------------------------------------------------------
# La DÉCISION : exemptions de déclaration, finding rendu, causes mécaniques.
# ---------------------------------------------------------------------------


def apply_declaration_exemptions(sig_diffs, declarations, base_nb, head_nb,
                                 base_sig, head_sig, nb_path=""):
    """Applique les déclarations non reproductibles à une dérive de signature.

    Rend (sig_diffs_restants, déclarées, formes_changees) :

      * sig_diffs_restants : les dérives qui BLOQUENT encore ;
      * déclarées : les cellules déclarées dont la FORME est préservée
        (elles sont exemptées, et signalées dans 'non_reproducible_cells') ;
      * formes_changees : les cellules déclarées dont la forme a changé
        (elles bloquent toujours : une déclaration n'exempte pas un changement
        de représentation).

    Cœur pur de '_measure' : la décision d'exempter ou non ne dépend que des
    structures déjà lues.
    """
    declared_here = []
    declared_shape_changed = []
    if not (declarations and sig_diffs):
        return sig_diffs, declared_here, declared_shape_changed
    base_ids = _code_index_by_id(base_nb)
    head_ids = _code_index_by_id(head_nb)
    kept = []
    for diff in sig_diffs:
        # Sans id (alignement ordinal), aucune declaration ne peut
        # s'appliquer : le drift reste bloquant (fail-closed).
        if isinstance(diff, int) or diff not in declarations:
            kept.append(diff)
            continue
        b_idx = base_ids.get(diff, -1)
        h_idx = head_ids.get(diff, -1)
        b_sig = base_sig[b_idx] if 0 <= b_idx < len(base_sig) else ()
        h_sig = head_sig[h_idx] if 0 <= h_idx < len(head_sig) else ()
        if signature_shape(b_sig) == signature_shape(h_sig):
            entry = {"notebook": nb_path, "cell": diff}
            entry.update(declarations[diff])
            declared_here.append(entry)
        else:
            kept.append(diff)
            declared_shape_changed.append(diff)
    return kept, declared_here, declared_shape_changed


def build_finding(nb_path, base_kernel, head_kernel, kernel_diffs, sig_diffs,
                  added_cells, declared_here, declared_shape_changed,
                  body_exempts, canonical_transition):
    """Construit le finding d'un carnet (pure).

    Les CLÉS et leur ORDRE sont le contrat du JSON rendu par l'organe : ils
    sont posés ici, une fois, pour que le verdict soit forgé au même endroit
    que la décision.
    """
    finding = {
        "notebook": nb_path,
        "kernel_diffs": kernel_diffs,
        "signature_drift_cells": sig_diffs,
        "output_added_cells": added_cells,
        "declared_non_reproducible_cells": [d["cell"] for d in declared_here],
        "declared_shape_changed_cells": declared_shape_changed,
        "base_kernel": base_kernel,
        "head_kernel": head_kernel,
        "body_exemption": body_exempts,
        "canonical_transition": canonical_transition,
    }
    # Defect 1: if body exempts and drift is documented, downgrade
    if body_exempts and (kernel_diffs or sig_diffs):
        finding["acknowledged"] = True
        finding["acknowledgment_reason"] = (
            "PR body contains '## Diagnostic dérive' (C.4 exemption)"
        )
    return finding


def base_probable_causes(kernel_diffs, sig_diffs):
    """Les causes MÉCANIQUES du drift, sans le pointeur d'environnement.

    Les deux causes nomment le MÉCANISME du drift (autre interpréteur, autre
    repr NumPy) ; le pointeur vers l'environnement à rejouer est ajouté par
    l'organe, qui mesure l'artefact (le module ne lit aucun fichier).
    """
    causes = []
    if kernel_diffs:
        causes.append(
            "kernel or language_version changed between base and "
            "HEAD; re-execution may have used a different Python "
            "interpreter (3.11 -> 3.13) which alters repr() for "
            "floating-point values"
        )
    if sig_diffs:
        causes.append(
            f"{len(sig_diffs)} code cells show float-array repr "
            "drift consistent with a NumPy 1.x -> 2.x upgrade or "
            "a cmath precision change; values are within 1 ULP "
            "but byte-text differs"
        )
    return causes
