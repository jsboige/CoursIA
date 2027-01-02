#!/usr/bin/env python3
"""La couche de PLAN du renommage canonique des carnets (#26364, tranche T7).

`scripts/notebook_tools/rename_notebooks.py` (l'organe) parle au disque
et a git ; ce module ne parle a PERSONNE. Il recoit des faits deja mesures
et rend le PLAN : la cible canonique, les motifs de relecture, la ligne de
table, le verdict de relecture.

Ce que ce module decide : la CIBLE canonique d'un nom (`canonical_target`),
la CIBLE construite d'un index nu/decimal (`prefix_target`, #31801) et sa
conformite (`target_violation`), les MOTIFS de relecture (`build_patterns`),
la LIGNE de table d'un carnet charge (`propose_table`), le VERDICT de
relecture d'un fichier relu (`scan_text`).

Ce qui reste dans l'organe : les effets (disque, `git ls-files`, registre,
rendu, codes de sortie).

Un organe propose, il ne fait pas autorite : ce module ne rend AUCUN code
de sortie et n'ecrit AUCUN fichier. La fleche est a sens unique :
l'organe importe ce module, ce module n'importe jamais l'organe.
"""

from __future__ import annotations

import json
import posixpath
import re
from dataclasses import dataclass, field

from nommage.naming_canon import SERIES_NUM_RE, SERIES_PREFIX_PATTERN  # #31973 : fragment PARTAGE

# --- Grammaire ------------------------------------------------------

    # Familles de noyaux -> suffixe canonique (mesure naming_canon). Un kernelspec
    # absent de la table tombe en `A TRANCHER`. `gsplat310` : `GenAI/3D` (#31805).
    # `py310-gpu` : environnement python de `ML/Vision/4.6c` (#31802), mesure
    # dans le carnet : kernelspec `{"display_name": "Py310-Gpu", "language":
    # "py310-gpu", "name": "py310-gpu"}`, `language_info.name == "python"`.
    # Sans l'entree, la cible `CV-06c-...` tombe en `A TRANCHER` et la tranche
    # `4.N -> CV-NN` ne se renomme pas.
PYTHON_KERNELS = {"python3", "python3-wsl", "python3-coursia2", "python3-lean",
                  "coursia-ml-training", "conda-torch", "pyphi", "global-3.13",
                  "pycharm", "dia-tts", "gsplat310", "py310-gpu"}
CSHARP_KERNELS = {".net-csharp"}
LEAN_KERNELS = {"lean4", "lean4-wsl", "lean4-wsl-conway", "lean4-wsl-groth16200",
                "lean4-wsl-perc"}
    # Le noyau RUST est un noyau de carnet comme les autres : le canon partage
    # leDeclare deja (`naming_canon.KERNEL_LANG_SUFFIXES` porte `-rust`).
RUST_KERNELS = {"rust"}

# Queue de titre legacy a resorber quand le noyau est Lean/Lean-Python, au
# profit du suffixe canonique. Ordre : plus long d'abord, resorption repetee.
LEAN_LEGACY_TAILS = ("-lean-native", "-lean-companion", "-native", "-companion", "-lean")

# Temoin qu'un notebook Python PILOTE reellement Lean (suffixe -Lean-Python).
LEAN_DRIVE_RES = (
    re.compile(r'subprocess\.\w+\([^)]*["\'](?:lake|lean)["\']', re.S),
    re.compile(r'\brun_lake\s*\('),
    re.compile(r'\bfrom\s+lean_dojo\b|\blean_dojo\b|LeanDojo\.'),
    re.compile(r'lean4_repl|LeanREPL|repl_mode', re.I),
    # Appel lake/lean DANS une chaine de commande (f-string incluse) : le
    # pilotage reel est souvent indirect (mesure ai-01 : Tweety-02d/3b/5d/5e).
    re.compile(r'["\'][^"\']*\blake\s+(?:build|env|exe|check)\b', re.S),
    re.compile(r'["\'][^"\']*\blean\s+--run\b', re.S),
)

    # Un nom qui porte une de ces queues pretend piloter Lean ; sous noyau Python
    # SANS preuve citee, la cible ne se devine pas (review #17801 point 2).
    # `-lean-python` en fait partie : le retrait en point fixe l'effacerait (#19157).
LEAN_CLAIM_TAILS = LEAN_LEGACY_TAILS + ("-lean-python",)

# Exclusions EXPLICITES (I4) : jamais devinees par heuristique.
EXCLUDED_BASENAMES = {"research.ipynb"}
EXCLUDED_DIR_PARTS = {"_archive", ".lake", "student", "results", "__pycache__",
                      "node_modules", "_peters"}
EXCLUDED_NAME_SUFFIXES = ("_output.ipynb",)
CATALOG_BASENAME_PREFIX = "COURSE_CATALOG.generated"

# #31973 : prefixe = SEQUENCE de tokens a tiret du canon partage (`QC-Py`, pas un token).
STEM_RE = re.compile(r"^(?P<prefix>" + SERIES_PREFIX_PATTERN + r")-"
                     r"(?P<num>\d+)(?P<accr>[a-z]?)(?P<sep>[-_])(?P<title>.+)$")

    # Forme d'ACCRETION : `Prefix-NN-NN-Titre` (DEUX niveaux numeriques), lue
    # AVANT `STEM_RE` : sinon l'ordinal REEL passe dans le titre et n'est
    # jamais padde (mesure #28827). `dir` est le numero de DOSSIER.
ACCR_RE = re.compile(
    r"^(?P<prefix>[A-Za-z][A-Za-z0-9]*)-(?P<dir>\d+)-(?P<num>\d+)"
    r"(?P<accr>[a-z]?)(?P<sep>[-_])(?P<title>.+)$")
PART_RE = re.compile(r"[-_]Part(\d+)$", re.I)
# Stems hors `STEM_RE` a index de tete (#27170) ou prefixe legacy chiffre (#31805) : formes courtes.
INDEXED_RE = re.compile(r"^\d+(?:\.\d+)?[a-z]?[-_]")
LEGACY_PREFIX_RE = re.compile(r"^\d+[A-Za-z]+-\d+")
# Stem « mot + index » (`Fiche10-Titre`, #31802) : forme nom de fichier seule,
# sous `unique_name` -- voir `build_patterns`.
WORD_INDEX_RE = re.compile(r"^[A-Za-z]+\d+[a-z]?[-_]")

_CAP_MAP = {"python": "Python", "csharp": "CSharp", "lean": "Lean",
            "rust": "Rust"}


def _cap(suffix: str) -> str:
    """python->Python, csharp->CSharp, lean-python->Lean-Python."""
    return "-".join(_CAP_MAP.get(p, p.capitalize()) for p in suffix.split("-"))


# --- Nom canonique -------------------------------------------------

    # Le suffixe de noyau se consomme d'un BLOC : `-Lean-Python` est UN suffixe.
_FINAL_KERNEL_RE = re.compile(r"[-_]+(?:lean-python|lean|python|csharp|rust)$", re.I)

    # Mot de noyau dans le TITRE : la grammaire l'exclut (le suffixe seul nomme
    # le noyau), en infixe comme EN TETE. Une cible qui en porte un sera
    # renommee une seconde fois (review #17801 point 3) : A TRANCHER.
_KERNEL_INFIX_RE = re.compile(r"(?:^|[-_])(?:lean|python|csharp|rust)(?=[-_]|$)", re.I)


def _strip_final_kernel(title: str) -> str:
    """Retire le suffixe de noyau final, EN POINT FIXE et d'un bloc.

    `-Lean-Python` est UN suffixe : n'en retirer que le dernier mot laissait
    `-Lean` dans le titre, que `canonical_target` re-suffixait en
    `-Lean-Lean-Python` (#19157). Le point fixe rend la cible idempotente.
    """
    while True:
        reduit = _FINAL_KERNEL_RE.sub("", title)
        if reduit == title:
            return title
        title = reduit


def canonical_target(filename: str, kernel_suffix: str,
                     pad_ordinal: bool = False) -> str:
    """Nom canonique d'un fichier pour un suffixe de noyau donne.

    Ne renumerote JAMAIS : numero et lettre traversent tels quels, seul le
    zero-pad du numero est appliqué (mise en forme, pas choix d'index).

    `pad_ordinal` ne concerne que la forme d'acccretion : il demande le
    zero-pad de l'ORDINAL DE SERIE (le second niveau), celui dont le tri
    lexicographique casse au-dela de 9. Par defaut il est FAUX.
    """
    stem = re.sub(r"\.ipynb$", "", filename, flags=re.I)
    accr_m = ACCR_RE.match(stem)
    if accr_m:
        # Le dossier garde le zero-pad du premier niveau -- celui que
        # `STEM_RE` appliquait -- pour que la cible soit inchangee.
        prefix = "%s-%s" % (accr_m.group("prefix"), accr_m.group("dir").zfill(2))
        num = accr_m.group("num")
        accr = accr_m.group("accr")
        title = accr_m.group("title")
        num_out = num.zfill(2) if pad_ordinal else num
    else:
        m = STEM_RE.match(stem)
        if not m:
            # Nom hors grammaire de serie (index nu, prefixe absent) : on se
            # borne a apposer le suffixe de noyau, acte minimal sans risque --
            # mais en retirant d'abord un suffixe DEJA present, sinon la cible
            # en empile un second a chaque passage (mesure #19157 : 2824 cas
            # d'idempotence sur l'arbre).
            stem = _strip_final_kernel(stem)
            return f"{stem}-{_cap(kernel_suffix)}.ipynb"
        prefix, num, accr = m.group("prefix"), m.group("num"), m.group("accr")
        title = m.group("title")
        num_out = num.zfill(2)

    part = ""
    pm = PART_RE.search(title)
    if pm:
        part = f"-Part{pm.group(1)}"
        title = title[: pm.start()]

    if kernel_suffix in ("lean", "lean-python"):
        # Resorption en point fixe : l'ordre des queues n'est pas garanti dans
        # le nom d'origine (`-Native-Companion` doit perdre les deux).
        changed = True
        while changed:
            changed = False
            low = title.lower()
            for leg in LEAN_LEGACY_TAILS:
                if low.endswith(leg):
                    title = title[: -len(leg)]
                    changed = True
                    break
        if prefix.lower() == "lean":             # infixe redondant avec le prefixe
            title = re.sub(r"^Lean[-_]", "", title, flags=re.I)
            title = re.sub(r"[-_]Lean(?=[-_]|$)", "", title, flags=re.I)

    # Le titre ne se termine jamais par le suffixe de noyau qu'on va apposer --
    # dans N'IMPORTELLE casse heritee (`-Csharp` compte, mesure de l'arbre :
    # 114 fichiers). Retrait en point fixe : cf `_strip_final_kernel` (#19157).
    title = _strip_final_kernel(title)

    title = title.strip("-_ ")
    body = f"{title}{part}" if title else part.lstrip("-")
    return f"{prefix}-{num_out}{accr}-{body}-{_cap(kernel_suffix)}.ipynb"


    # Index NU ou decimal en tete de nom, SANS prefixe de serie (#31801 livrable 3) :
    # `1-Titre`, `2.11-Titre`, `2.9b-Titre`. La lettre d'accretion est capturee
    # separement et TRAVERSE (cf INDEX_RE du canon : la lettre designe une variante
    # inseree entre deux items, jamais un niveau a supprimer). Separateur `-` ou `_`.
PREFIX_INDEX_RE = re.compile(
    r"^(?P<num>\d+(?:\.\d+)?)(?P<accr>[a-z]?)(?P<sep>[-_])(?P<title>.+)$")


def prefix_target(filename: str, kernel_suffix: str, prefix: str,
                  dossier: int | None = None) -> str | None:
    """Cible `<P>-<NN><lettre>-<Titre>-<Noyau>` d'un index nu ou decimal.

    Livrable 3 de #31801 (option distincte du filtre de serie c0337, qui lui est
    conserve). Renomme la SERIE, jamais les items : le numero -- apres retrait du
    majeur decimal egal au dossier mesure -- et la lettre d'accretion traversent
    tels quels ; seul le zero-pad du numero final s'applique (mise en forme, pas
    renumerotation, cf `canonical_target`).

    Renvoie None si le stem n'est pas un index nu/decimal constructible : la ligne
    garde alors son verdict du filtre (absente du rendu), jamais de cible inventee.

    `dossier` : numero du dossier de serie, MESURE par l'organe (`02-ML-Cours` ->
    2). Pour un index decimal `M.N`, si `M == dossier` le majeur se retire (comme
    `PyDS`/`WS` dans le meme hub) ; sinon l'index est inter-dossiers et n'est pas
    constructible ici (None).
    """
    stem = _strip_final_kernel(re.sub(r"\.ipynb$", "", filename, flags=re.I))
    m = PREFIX_INDEX_RE.match(stem)
    if not m:
        return None
    num = m.group("num")
    if "." in num:
        major, _, rest = num.partition(".")
        if dossier is None or not rest or int(major) != int(dossier):
            return None  # majeur != dossier (index inter-dossiers) : pas de cible sure
        num = rest
    title = m.group("title")
    part = ""
    pm = PART_RE.search(title)
    if pm:
        part = f"-Part{pm.group(1)}"
        title = title[: pm.start()]
    title = _strip_final_kernel(title).strip("-_ ")
    if not title and not part:
        return None
    body = f"{title}{part}" if title else part.lstrip("-")
    return f"{prefix}-{num.zfill(2)}{m.group('accr')}-{body}-{_cap(kernel_suffix)}.ipynb"


def target_violation(new_name: str) -> str | None:
    """Pourquoi la cible calculee ne satisfait PAS elle-meme la grammaire.

    Renvoie None si la cible est canonique (STEM_RE + noyau en dernier, jamais
    repete dans le titre -- ni en infixe, ni EN TETE), sinon la raison. Une
    cible non canonique promet un SECOND renommage : la ligne de la table doit
    tomber en A TRANCHER, pas etre livree. Le basename est extrait avant toute
    analyse : un chemin complet passe a l'appel recevrait a tort la raison
    generique « hors grammaire de serie » (#18192, #18450).
    """
    new_name = new_name.replace("\\", "/").rsplit("/", 1)[-1]
    stem = re.sub(r"\.ipynb$", "", new_name, flags=re.I)
    m = STEM_RE.match(stem)
    if not m:
        return "hors grammaire de serie (prefixe absent, index en tete ou separateur _)"
    # #31973 : prefixe multi-token portant un mot de noyau -> A TRANCHER (review #17801 p. 3).
    prefix = m.group("prefix")
    if "-" in prefix and _KERNEL_INFIX_RE.search(prefix):
        return "mot de noyau en infixe du titre"
    core = _FINAL_KERNEL_RE.sub("", m.group("title"))
    core = PART_RE.sub("", core)
    if _KERNEL_INFIX_RE.search(core):
        return "mot de noyau en infixe du titre"
    return None


# --- Lecture du noyau d'un carnet (sur un carnet DEJA CHARGE) ------

def kernel_of(nb: dict) -> str | None:
    ks = (nb.get("metadata") or {}).get("kernelspec") or {}
    name = ks.get("name")
    return name if isinstance(name, str) else None


def kernel_to_suffix(ks: str | None) -> str | None:
    if not ks:
        return None
    low = ks.strip().lower()
    if low in RUST_KERNELS:
        return "rust"
    if low in CSHARP_KERNELS or "csharp" in low:
        return "csharp"
    if low in LEAN_KERNELS or low.startswith("lean4"):
        return "lean"
    if low in PYTHON_KERNELS or low.startswith("python"):
        return "python"
    return None


def lean_drive_proof(nb: dict) -> tuple[int, str] | None:
    """Premier temoin (index de cellule, extrait) qu'un notebook Python pilote Lean."""
    for i, cell in enumerate(nb.get("cells", [])):
        if cell.get("cell_type") != "code":
            continue
        src = "".join(cell.get("source", []))
        for pat in LEAN_DRIVE_RES:
            m = pat.search(src)
            if m:
                excerpt = src[max(0, m.start() - 15):m.end() + 25].replace("\n", " ")
                return i, excerpt.strip()[:90]
    return None


def is_excluded(rel: str) -> bool:
    parts = rel.split("/")
    name = parts[-1]
    if name in EXCLUDED_BASENAMES or name.startswith(CATALOG_BASENAME_PREFIX):
        return True
    if name.lower().endswith(EXCLUDED_NAME_SUFFIXES):
        return True
    if set(parts[:-1]) & EXCLUDED_DIR_PARTS:
        return True
    return False


# --- Formes de reference -------------------------------------------

_KNOWN_TAILS = ("-lean-python", "-csharp", "-python", "-lean", "-rust", "_en", "_fr")


@dataclass
class RefForms:
    """Formes textuelles sous lesquelles un ancien nom est cite."""
    old_rel: str
    new_rel: str
    full: str
    filename: str
    stem: str
    urlencoded: str
    abbrev: str            # Prefixe-NN<lettre> nu
    # #27170 : basename unique dans l'arbre, pose par le scan (fail-closed).
    unique_name: bool = False


@dataclass
class Row:
    old: str
    new: str
    kernel: str | None
    suffix: str
    verdict: str          # RENOMMAGE | CONFORME | A TRANCHER | EXCLU
    proof: str


@dataclass
class Plan:
    moves: list[tuple[str, str]] = field(default_factory=list)
    rewrites: dict[str, int] = field(default_factory=dict)      # fichier -> nb
    mixed_refused: list[str] = field(default_factory=list)      # ipynb I2/I3 fail-closed
    path_refused: list[tuple[str, str]] = field(default_factory=list)  # fichier, ancien -- #19154
    code_cells: list[tuple[str, int, str]] = field(default_factory=list)
    outputs: list[tuple[str, int, str]] = field(default_factory=list)
    fragmented: list[tuple[str, int]] = field(default_factory=list)
    # #32047 point 6 : fichiers citant le nom nu d'un stem hors grammaire
    # dont le basename n'est PAS unique -- jamais reecrits, liste a traiter
    # a la main, sortie en erreur tant que la liste n'est pas vide.
    bare_name_pending: list[tuple[str, str]] = field(default_factory=list)


def ref_forms(old_rel: str, new_rel: str) -> RefForms:
    filename = old_rel.rsplit("/", 1)[-1]
    stem = re.sub(r"\.ipynb$", "", filename, flags=re.I)
    m = STEM_RE.match(stem)
    abbrev = stem
    if m:
        abbrev = f"{m.group('prefix')}-{m.group('num')}{m.group('accr')}"
    return RefForms(old_rel, new_rel, old_rel, filename, stem,
                    stem.replace(" ", "%20"), abbrev)


def _new_stem(forms: RefForms) -> str:
    return re.sub(r"\.ipynb$", "", forms.new_rel.rsplit("/", 1)[-1], flags=re.I)


def _new_abbrev(forms: RefForms) -> str:
    m = STEM_RE.match(_new_stem(forms))
    return f"{m.group('prefix')}-{m.group('num')}{m.group('accr')}" if m else _new_stem(forms)


def _tail_of(stem: str) -> str:
    """Queue de suffixe de noyau telle qu'ECRITE dans le stem (casse d'origine),
    ou vide."""
    low = stem.lower()
    for t in _KNOWN_TAILS:
        if low.endswith(t):
            return stem[-len(t):]
    return ""


def bare_name_pending(f: RefForms) -> bool:
    """#32047 point 6 : stem hors de toute grammaire porteuse (ni index de
    tete, ni prefixe legacy, ni mot+index) dont le basename n'est pas unique
    dans le depot. Ses formes courtes ne sont ni portantes ni refusables
    par motif : l'organe les liste et sort en erreur (voir scan_referents)."""
    return not f.unique_name and not (
        STEM_RE.match(f.stem) or INDEXED_RE.match(f.stem)
        or LEGACY_PREFIX_RE.match(f.stem) or WORD_INDEX_RE.match(f.stem))


def bare_name_citations(f: RefForms, raw: str) -> bool:
    """#32047 point 6 : le texte cite-t-il le nom de fichier ou le nom nu
    d'un stem en attente (`bare_name_pending`) ? Meme garde de frontieres
    que `build_patterns` (stem nu : ni mot, ni `/` a droite)."""
    if not bare_name_pending(f):
        return False
    return bool(re.search(r"(?<![\w-])" + re.escape(f.filename) + r"(?![\w-])", raw)
                or re.search(r"(?<![\w-])" + re.escape(f.stem) + r"(?![\w/-])", raw))


def note_bare_name_citations(plan: Plan, forms_list: list[RefForms], rel: str,
                             raw: str) -> None:
    """#32047 point 6 : consigne dans le plan les fichiers citant un stem
    en attente (nom de fichier ou nom nu) -- jamais reecrits."""
    for f in forms_list:
        if bare_name_citations(f, raw):
            plan.bare_name_pending.append((rel, f.stem))


def build_patterns(forms_list: list[RefForms]) -> list[tuple[RefForms, re.Pattern[str], str, str]]:
    """(formes, motif, forme_ancienne, forme_nouvelle), alternatives triees par
    longueur decroissante pour que la forme la plus longue gagne (le chemin
    complet avant le nom de fichier avant le stem avant l'abrege)."""
    out: list[tuple[RefForms, re.Pattern[str], str, str]] = []
    for f in forms_list:
        new_stem = _new_stem(f)
        # Abregee PORTANTE du suffixe (defaut #17784 « abrege rate ») : elle
        # n'existe comme forme ANCIENNE que si l'ancien nom portait deja un
        # suffixe. L'abregee nue `Prefixe-NN` est un IDENTIFIANT DE SERIE
        # invariant : un renommage qui ajoute un suffixe ne la touche pas.
        old_tail = _tail_of(f.stem)
        pairs = [
            (f.full, f.new_rel),
        ]
        # #28490 (defaut 1) : les formes filename/stem/urlencoded ne sont
        # portantes QUE si l'ancien basename porte l'identifiant de serie.
        # Pour un basename generique (README.md), elles reconnaissent le mot
        # nu dans tout le corpus : plan inexploitable (1 038 fichiers).
        # Stems indexes / prefixe legacy : formes courtes sous `unique_name` MESUREE (#27170, #31805).
        if STEM_RE.match(f.stem) or (f.unique_name and (
                INDEXED_RE.match(f.stem) or LEGACY_PREFIX_RE.match(f.stem))):
            pairs += [
                (f.filename, new_stem + ".ipynb"),
                (f.stem, new_stem),
                (f.urlencoded, new_stem.replace(" ", "%20")),
            ]
        elif f.unique_name and WORD_INDEX_RE.match(f.stem):
            # « mot + index » (#31802) : le nom de fichier SEUL. Le stem nu y
            # est l'homonyme frequent d'un DOSSIER (`Labs/<nom>/` qui
            # accueille `<nom>.ipynb`) : un referent de dossier termine par
            # le stem (`Path('../<nom>')`) le recoifferait en nom de fichier,
            # chemin mort.
            pairs.append((f.filename, new_stem + ".ipynb"))
        elif f.unique_name and f.stem.count("-") >= 2:
            # #32047 point 6 (decision ai-01 01/01) : stem hors grammaire a
            # au moins trois jetons (ex. `ICT-Life-SubstratCertifie-Python`)
            # -- nom de fichier ET nom nu portants quand le basename est
            # unique dans le depot. Moins de trois jetons (`Introduction`,
            # `Introduction-CSharp`) : le nom nu reste un mot courant, la
            # forme complete seule (#28490). Sans unicite mesuree,
            # `bare_name_pending` liste les fichiers et fait sortir en
            # erreur : jamais de reecriture ambiguë.
            pairs += [
                (f.filename, new_stem + ".ipynb"),
                (f.stem, new_stem),
                (f.urlencoded, new_stem.replace(" ", "%20")),
            ]
        if old_tail:
            pairs.append((f.abbrev + old_tail,
                          _new_abbrev(f) + _tail_of(new_stem)))
        for old, new in sorted({(o, n) for o, n in pairs if o != n},
                               key=lambda p: -len(p[0])):
            # Frontieres mot : le lookbehind n'exclut PAS `/` -- un referent
            # embarque dans un chemin relatif (`](sub/Notebook.ipynb)`,
            # `metadata.papermill.input_path`) est un referent comme un autre.
            # L'alternation triee par longueur decroissante fait que la forme
            # complete gagne avant que le stem ne puisse la recouper.
            #
            # Forme NUE (sans extension) : la frontiere droite exclut AUSSI
            # `/` (D1, #24807). Un stem immediatement suivi d'un separateur de
            # chemin est un COMPOSANT DE DOSSIER, jamais un referent de
            # fichier : le reecrire recoiffe le dossier du meme nom (mesure :
            # 541 remplacements sur iit.csv dont 0 chemin valide apres coup).
            # Les formes avec extension (.ipynb) gardent la frontiere large.
            right = (r"(?![\w/-])" if not old.lower().endswith(".ipynb")
                     else r"(?![\w-])")
            pat = re.compile(r"(?<![\w-])" + re.escape(old) + right)
            out.append((f, pat, old, new))
    return out


def _same_name_detection(
        forms_list: list[RefForms]) -> list[tuple[re.Pattern[str], str]]:
    """Motifs de DETECTION des citations du nom nu pour les renommages qui
    changent de dossier SANS changer de nom (#19173, reserve Hermes sur la
    review de #19154).

    Sur une telle paire, la paire filename est un no-op (`o == n`) : aucune
    reecriture du nom n'est possible. Mais ces citations sont des segments de
    chemin dont le prefixe devient faux apres le deplacement, et sans motif le
    scan les comptait a zero -- le porteur etait saute AVANT la garde
    `_path_context_hits` : ni reecrit, ni refuse, 404 silencieux. Ces motifs
    n'allument QUE le refus.
    """
    out: list[tuple[re.Pattern[str], str]] = []
    for f in forms_list:
        old_dir = f.old_rel.rsplit("/", 1)[0] if "/" in f.old_rel else ""
        new_dir = f.new_rel.rsplit("/", 1)[0] if "/" in f.new_rel else ""
        if old_dir == new_dir:
            continue  # meme dossier : aucun prefixe ne devient faux
        if f.filename != _new_stem(f) + ".ipynb":
            continue  # le nom change : les motifs de reecriture le couvrent
        for literal in {f.filename, f.urlencoded}:
            out.append((re.compile(r"(?<![\w-])" + re.escape(literal)
                                   + r"(?![\w-])"), literal))
    return out


# --- La table de proposition (carnets DEJA CHARGES) ----------------

@dataclass
class NotebookEntry:
    """Un carnet MESURÉ par l'organe, prêt pour la décision du module.

    `exclu` : le chemin est exclu par liste déclarée (I4) -- l'organe ne l'a
    même pas lu. `illisible` : l'organe n'a pas su le lire. Dans les deux
    cas, `nb` est absent.
    """
    rel: str
    nb: dict | None = None
    illisible: bool = False
    exclu: bool = False


def propose_table(entries: list[NotebookEntry], prefix: str | None = None,
                  prefix_build: bool = False,
                  dossier: int | None = None) -> str:
    """La table de proposition, rendue depuis des carnets DEJA CHARGES.

    L'organe mesure (disque, lecture, lecture JSON) ; ce module décide, le
    filtre de serie `prefix` (c0337) compris : `naming_canon.SERIES_NUM_RE`.

    `prefix_build` (True) active la construction de cible pour les index nus et
    decimaux sans prefixe de serie (#31801 livrable 3), avec `dossier` (numero du
    dossier de serie, mesure par l'organe). Le filtre c0337 est conserve pour tout
    le reste ; une cible non constructible reste filtreee, jamais inventee.
    """
    rows: list[Row] = []
    accr_info: dict[str, dict] = {}
    for entry in entries:
        rel = entry.rel
        if entry.exclu:
            rows.append(Row(rel, rel, None, "—", "EXCLU", "exclusion declaree"))
            continue
        if entry.illisible or entry.nb is None:
            rows.append(Row(rel, rel, None, "?", "A TRANCHER", "notebook illisible"))
            continue
        nb = entry.nb
        ks = kernel_of(nb)
        suffix = kernel_to_suffix(ks)
        if suffix is None:
            rows.append(Row(rel, rel, ks, "?", "A TRANCHER", "noyau hors table"))
            continue
        proof = "—"
        final = suffix
        if suffix == "python":
            d = lean_drive_proof(nb)
            if d:
                final = "lean-python"
                proof = f"cell {d[0]} : `{d[1]}`"
        parent, name = rel.rsplit("/", 1) if "/" in rel else ("", rel)
        stem = re.sub(r"\.ipynb$", "", name, flags=re.I)
        if prefix is not None:
            sm = SERIES_NUM_RE.match(stem)
            if sm is None and prefix_build:
                # Index nu/decimal sans prefixe de serie : cible construite
                # (#31801 livrable 3). Le filtre c0337 est conserve pour tout le
                # reste ; un stem qui pretend piloter Lean sans preuve reste
                # filtre (la construction effacerait l'information), et une cible
                # non constructible reste filtree -- jamais de cible inventee.
                if not (final == "python"
                        and stem.lower().endswith(LEAN_CLAIM_TAILS)):
                    built = prefix_target(name, final, prefix, dossier)
                    if built is not None:
                        viol = target_violation(built)
                        if viol:
                            rows.append(Row(rel, rel, ks, final, "A TRANCHER",
                                            f"cible non canonique : {viol}"))
                        else:
                            new_rel = f"{parent}/{built}" if parent else built
                            rows.append(Row(rel, new_rel, ks, final, "RENOMMAGE",
                                            f"index nu/decimal : cible {prefix} construite"))
            if sm is None or sm.group("prefix") != prefix:
                continue  # hors du filtre de serie (c0337)
        accr_m = ACCR_RE.match(stem)
        if accr_m:
            accr_info[rel] = {
                "parent": parent,
                "serie": "%s-%s" % (accr_m.group("prefix"),
                                    accr_m.group("dir").zfill(2)),
                "ordinal": int(accr_m.group("num")),
                "digits": len(accr_m.group("num")),
            }
        if suffix == "python" and final == "python" \
                and stem.lower().endswith(LEAN_CLAIM_TAILS):
            # Le nom ACTUEL pretend piloter Lean ; sans preuve citee, apposer
            # -Python effacerait l'information et promettrait un second
            # renommage -- l'inverse du garde kernel_suffix de cette meme PR
            # (review #17801 point 2). On ne devine pas : on tranche.
            rows.append(Row(rel, rel, ks, "?", "A TRANCHER",
                            "portait -Lean sous noyau python sans preuve de "
                            "pilotage : trancher -Lean-Python (preuve a citer) "
                            "ou -Python"))
            continue
        new_name = canonical_target(name, final)
        viol = target_violation(new_name)
        if viol:
            rows.append(Row(rel, rel, ks, final, "A TRANCHER",
                            f"cible non canonique : {viol}"))
            continue
        new_rel = f"{parent}/{new_name}" if parent else new_name
        verdict = "CONFORME" if new_rel == rel else "RENOMMAGE"
        rows.append(Row(rel, new_rel, ks, final, verdict, proof))

    # --- Padding de l'ordinal de serie, CONNAISSANCE DE SERIE -------------
    # Le defaut du grain #28827 n'est REEL que si la serie franchit 9 dans
    # le MEME DOSSIER : sinon le renommage serait du churn sans benefice.
    series_max: dict[tuple[str, str], int] = {}
    for info in accr_info.values():
        key = (info["parent"], info["serie"])
        series_max[key] = max(series_max.get(key, 0), info["ordinal"])
    for r in rows:
        info = accr_info.get(r.old)
        if not info or r.verdict not in ("CONFORME", "RENOMMAGE") \
                or info["digits"] != 1:
            continue
        mx = series_max.get((info["parent"], info["serie"]), 0)
        if mx <= 9:
            continue
        name = r.old.rsplit("/", 1)[-1]
        new_name = canonical_target(name, r.suffix, pad_ordinal=True)
        current = r.new.rsplit("/", 1)[-1]
        if new_name == current:
            continue
        viol = target_violation(new_name)
        if viol:
            r.verdict = "A TRANCHER"
            r.proof = f"cible non canonique : {viol}"
            continue
        new_rel = f"{info['parent']}/{new_name}" if info["parent"] else new_name
        r.new = new_rel
        r.verdict = "RENOMMAGE"
        # La preuve deja portee (preuve de pilotage Lean) n'est jamais
        # perdue : le padding s'y AJOUTE, il ne la remplace pas.
        note = (f"padding d'ordinal : ordinal a un chiffre, "
                f"serie max = {mx} (> 9)")
        r.proof = note if r.proof in ("", "—") else f"{r.proof} ; {note}"

    seen: dict[str, str] = {}
    for r in rows:
        if r.verdict in ("CONFORME", "EXCLU"):
            continue
        if r.new in seen:
            r.verdict = "A TRANCHER"
            r.proof = f"collision avec {seen[r.new]}"
        seen[r.new] = r.old

    lines = ["| Actuel | Cible | Noyau | Verdict | Preuve / note |",
             "|---|---|---|---|---|"]
    for r in rows:
        lines.append(f"| `{r.old}` | `{r.new}` | {r.kernel} | {r.verdict} | {r.proof} |")
    return "\n".join(lines)


# --- La relecture des referents (textes DEJA RELUS) ---------------

@dataclass
class ScanContext:
    """Le contexte de relecture d'un lot de renommages, calculé UNE fois.

    Les motifs, la liste des renommages qui changent de dossier et le
    préfiltre de littéraux ne dépendent que des FORMES.
    """
    pats: list[tuple[RefForms, re.Pattern[str], str, str]]
    det_pats: list[tuple[re.Pattern[str], str]]
    dir_change: list[RefForms]
    pre: re.Pattern[str]


@dataclass
class FileVerdict:
    """Ce que le module décide d'UN fichier dont le texte a été relu."""
    rewrites: int = 0
    path_refused: str | None = None
    mixed_refused: bool = False
    code_cells: list[tuple[str, int, str]] = field(default_factory=list)
    outputs: list[tuple[str, int, str]] = field(default_factory=list)
    fragmented: list[tuple[str, int]] = field(default_factory=list)


def build_scan_context(forms_list: list[RefForms]) -> ScanContext:
    """Le contexte de relecture d'un lot de renommages (pur)."""
    pats = build_patterns(forms_list)
    # #19154 : la garde path-context ne concerne que les renommages qui
    # changent de dossier ; sans aucun deplacement, cout nul.
    dir_change = [f for f in forms_list
                  if (f.old_rel.rsplit("/", 1)[0] if "/" in f.old_rel else "")
                  != (f.new_rel.rsplit("/", 1)[0] if "/" in f.new_rel else "")]
    # #19173 : motifs de detection des citations du nom nu pour les paires
    # meme-nom changeant de dossier -- sans eux, raw_total = 0 sur ces
    # porteurs et la garde ci-dessous ne les voyait jamais.
    det_pats = _same_name_detection(forms_list)
    # Prefiltre combine : une alternation des litteraux, SANS frontieres. Tout
    # match d'un pattern individuel contient le litteral, donc ce filtre ne
    # peut jamais exclure un fichier porteur -- il ne fait qu'epargner les
    # scans par cellule sur les fichiers sans aucune occurrence (mesure :
    # dry-run GameTheory, >70 min a 100 % CPU sur le chemin non prefiltre).
    pre = re.compile("|".join(sorted(
        {re.escape(old) for _, _, old, _ in pats}
        | {re.escape(lit) for _, lit in det_pats},
        key=len, reverse=True)))
    return ScanContext(pats=pats, det_pats=det_pats, dir_change=dir_change,
                       pre=pre)


def _path_context_hits(raw: str, forms_list: list[RefForms],
                       carrier_rel: str = "") -> list[str]:
    """Occurrences du NOM DE FICHIER ancien employees comme segment de chemin
    -- c'est-a-dire immédiatement precedees de `/` -- pour les paires dont le
    renommage CHANGE DE DOSSIER (#19154).

    Reecriture de leur seul basename fabriquerait un chemin dont le prefixe
    n'est plus valide (lien relatif `../../prefix/OldName.ipynb` -> 404
    silencieux une fois le notebook deplace). Ces occurrences demandent un
    recalcul du prefixe selon l'emplacement du porteur, que l'organe ne fait
    pas : il les REFUSE. Fail-closed assume : un sur-refus ne casse rien, la
    reecriture d'un lien casse la navigation. Les occurrences couvertes par la
    forme COMPLETE (`full`) ne sont pas des hits : leur prefixe est remplace
    en meme temps que le nom. Seul le nom de fichier `foo.ipynb` et sa forme
    urlencodee sont examines -- le stem nu n'est jamais un segment de chemin.
    """
    hits: list[str] = []
    for f in forms_list:
        old_dir = f.old_rel.rsplit("/", 1)[0] if "/" in f.old_rel else ""
        new_dir = f.new_rel.rsplit("/", 1)[0] if "/" in f.new_rel else ""
        if old_dir == new_dir:
            continue  # meme dossier : le prefixe relatif reste valide
        if carrier_rel == f.old_rel:
            # Le fichier RENOMME lui-meme : ses auto-mentions (prose,
            # metadata.papermill au chemin machine) ne sont pas des liens de
            # navigation vers le renomme.
            continue
        covered = list(re.finditer(
            r"(?<![\w-])" + re.escape(f.full) + r"(?![\w-])", raw))
        # Litteraux tries par longueur decroissante : le filename contient le
        # stem (urlencode == stem sans espace), une seule occurrence ne doit
        # produire qu'UN hit -- le literal le plus long.
        seen: list[tuple[int, int]] = []
        for literal in sorted({f.filename, f.urlencoded}, key=len, reverse=True):
            for m in re.finditer(
                    r"/" + re.escape(literal) + r"(?![\w-])", raw):
                span = (m.start() + 1, m.end())      # le literal, sans le `/`
                if any(s <= span[0] and span[1] <= e for s, e in seen):
                    continue                          # deja couvert par un plus long
                if not any(c.start() < m.start() + 1 and
                           m.end() <= c.end() for c in covered):
                    seen.append(span)
                    hits.append(literal)
    return hits


def _resolve_link_hits(raw: str, dir_change: list[RefForms],
                       carrier_rel: str) -> list[str]:
    """Liens relatifs du porteur qui RESOLVENT vers l'emplacement ANCIEN d'un
    fichier deplace, reconstitués DEPUIS le dossier du porteur (#28490,
    reserve ai-01 sur la review de #28495).

    Pour un basename generique (README.md, feuille de sous-serie) la seule
    forme portante est la forme complete -- un lien relatif
    `Ancienne/README.md` d'un porteur d'un autre dossier ne la contient pas.
    Il ne matche donc ni un pattern de reecriture ni `_path_context_hits`, et
    le scan ne le voyait plus : ni reecrit, ni signale, 404 silencieux.

    On reconstitue ici, pour CHAQUE porteur, le chemin relatif exact qui
    mène de son dossier a l'emplacement ANCIEN du fichier deplace. La
    precision est structurelle : un homonyme (un `README.md` dans UN AUTRE
    dossier, NON deplace) n'est pas dans `dir_change`, et un lien vers lui ne
    coincide pas avec le chemin reconstitue vers le fichier VRAIMENT deplace.
    """
    if not dir_change:
        return []
    cdir = carrier_rel.rsplit("/", 1)[0] if "/" in carrier_rel else ""
    out: list[str] = []
    for f in dir_change:
        if carrier_rel == f.old_rel:
            continue  # le fichier deplace lui-meme : auto-mention, pas un lien
        rel = posixpath.relpath(f.old_rel, cdir) if cdir else f.old_rel
        if rel == f.full:
            # Porteur a la RACINE : le chemin reconstitue EST la forme
            # complete, que la reecriture sait deja mettre a jour (prefixe et
            # nom ensemble). Le compter ici ferait refuser un porteur sain --
            # faux refus mesure en ecrivant le temoin.
            continue
        # `rel in raw` = court-circuit C rapide sur les porteurs sans aucune
        # occurrence du chemin reconstitue ; la borne garantit qu'on ne prend
        # pas `X/Ancienne/README.md` (un autre fichier) pour notre cible.
        if rel in raw and re.search(
                r"(?<![\w/])" + re.escape(rel) + r"(?![\w])", raw):
            out.append(rel)
    return out


def scan_text(ctx: ScanContext, rel: str, raw: str) -> FileVerdict:
    """Le verdict de relecture d'UN fichier dont le texte a été RELU.

    Les surfaces sont comptées comme dans l'organe : le markdown et les
    metadonnees sont REESCRIVABLES, le code et les sorties JAMAIS (I2/I3).
    """
    verdict = FileVerdict()
    pats = ctx.pats
    det_pats = ctx.det_pats
    dir_change = ctx.dir_change
    _pre = ctx.pre
    pre_hit = _pre.search(raw) is not None
    raw_total = (sum(len(pat.findall(raw)) for _, pat, _, _ in pats)
                 if pre_hit else 0)
    # #19173 : hits de detection (nom nu d'un renommage meme-nom changeant
    # de dossier) -- ils ne reecrivent rien, ils allument la garde.
    det_total = (sum(len(pat.findall(raw)) for pat, _ in det_pats)
                 if det_pats and pre_hit else 0)

    # #19154 : un referent en CONTEXTE DE CHEMIN ne peut pas etre reecrit sans
    # recalculer son prefixe -- chose que l'organe ne fait pas. Deux
    # signatures : (a) le nom precede de `/` ; (b) le nom NU cite par un
    # porteur du DOSSIER D'ORIGINE. Refus fail-closed, passage manuel.
    path_hits = (_path_context_hits(raw, dir_change, rel)
                 if raw_total or det_total else [])
    cdir = rel.rsplit("/", 1)[0] if "/" in rel else ""
    same_dir = [f for f in dir_change
                if rel != f.old_rel
                and cdir == (f.old_rel.rsplit("/", 1)[0]
                             if "/" in f.old_rel else "")]
        # #28490 (reserve ai-01) : basename generique deplace -- on le signale
        # (refus, passage manuel) au lieu du 404 silencieux.
    resolve_hits = _resolve_link_hits(raw, dir_change, rel)

    if not rel.endswith(".ipynb"):
        if (raw_total or det_total) and (path_hits or same_dir):
            verdict.path_refused = (path_hits[0] if path_hits
                                    else same_dir[0].filename)
        elif resolve_hits:
                # #28490 (reserve ai-01, 2e tour) : ordre conservateur -- le lien
                # relatif prime sur une reecriture par ailleurs possible.
            verdict.path_refused = resolve_hits[0]
        elif raw_total:
            verdict.rewrites = raw_total
        return verdict

    try:
        nb = json.loads(raw)
    except ValueError:
        if raw_total:
            verdict.mixed_refused = True
        return verdict

        # Reference FRAGMENTEE : la source JSON scinde le nom en elements de
        # liste -- la cellule JOINTE cite le nom, le texte brut ne peut pas.
    for i, cell in enumerate(nb.get("cells", [])):
        joined = "".join(cell.get("source", []))
        if not _pre.search(joined):
            continue
        joined_hits = sum(len(pat.findall(joined)) for _, pat, _, _ in pats)
        if not joined_hits:
            continue
        blob_hits = sum(len(pat.findall(json.dumps(cell.get("source", []),
                                                    ensure_ascii=False)))
                        for _, pat, _, _ in pats)
        if blob_hits < joined_hits:
            verdict.fragmented.append((rel, i))
        # #28490 (reserve ai-01, 2e tour) : resolve_hits est calcule AVANT ce
        # saut -- un porteur notebook sans autre referent etait saute sans refus.
    if not raw_total and not det_total and not resolve_hits:
        return verdict

    # Comtage par surface : markdown + metadata top-niveau = REESCRIRE ;
    # code / sorties = JAMAIS (I2/I3). Un nom ne contient aucun caractere
    # echappable en JSON : chaque occurrence vit dans une seule chaine.
    allowed = 0
    for cell in nb.get("cells", []):
        if cell.get("cell_type") == "code":
            continue
        blob = json.dumps(cell, ensure_ascii=False)
        if _pre.search(blob):
            allowed += sum(len(pat.findall(blob)) for _, pat, _, _ in pats)
    meta_blob = json.dumps(nb.get("metadata") or {}, ensure_ascii=False)
    if _pre.search(meta_blob):
        allowed += sum(len(pat.findall(meta_blob)) for _, pat, _, _ in pats)

    if raw_total > allowed:
        # Fail-closed I2/I3 : le fichier melange surfaces reescrivables et
        # protegees, ou porte une occurrence hors zones connues.
        verdict.mixed_refused = True
    elif (allowed or det_total) and (path_hits or same_dir):
        # #19154 : surfaces saines mais lien relatif dont le prefixe
        # deviendrait faux -- refuser plutot que committer un 404. #19173 : un
        # hit de detection seul suffit (allowed = 0, le refus est pourtant du).
        verdict.path_refused = (path_hits[0] if path_hits
                                else same_dir[0].filename)
    elif resolve_hits:
        # #28490 (reserve ai-01, 2e tour) : le lien relatif resolu prime sur
        # la reecriture des surfaces saines (sinon 404 silencieux).
        verdict.path_refused = resolve_hits[0]
    elif allowed:
        verdict.rewrites = allowed

    for i, cell in enumerate(nb.get("cells", [])):
        joined = "".join(cell.get("source", []))
        if _pre.search(joined):
            cell_hit = [old for _, pat, old, _ in pats if pat.search(joined)]
            for old in cell_hit[:1]:
                if cell.get("cell_type") == "code":
                    verdict.code_cells.append((rel, i, old))
        for out in cell.get("outputs", []) or []:
            blob = json.dumps(out, ensure_ascii=False)
            if not _pre.search(blob):
                continue
            for _, pat, old, _ in pats:
                if pat.search(blob):
                    verdict.outputs.append((rel, i, old))
                    break
    return verdict
