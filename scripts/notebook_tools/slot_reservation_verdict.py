#!/usr/bin/env python3
"""La couche de VERDICT de la réservation de slot (#26364, tranche T7).

`scripts/notebook_tools/check_slot_reservation.py` (l'organe) parle au MONDE :
il interroge `git`, il lit les PRs ouvertes, il lit la table de réservation
publiée, il imprime son rapport et il rend un code de sortie. Ce module ne
parle à PERSONNE : il ne lit aucun fichier, n'interroge aucun dépôt, ne
consulte aucune horloge et n'écrit aucune ligne de journal -- il DÉCIDE, à
partir des mesures que l'organe lui injecte.

Ce qui est DÉCIDÉ ici
---------------------
* la CLÉ de slot unique du module (`_scan_slot`), et les primitives de
  lecture de nom qu'elle partage avec le reste du chemin de verdict ;
* les RÉCLAMATIONS des PRs ouvertes (`pr_claims`), avec la règle
  d'ancienneté qui laisse la main à la plus ancienne (#26585 contre
  #26710) ;
* le VERDICT d'une cible contre les occupants de son slot (`verdict_for`),
  y compris la collision préexistante de la base, non bloquante (#27576) ;
* les trois CONSTATS d'accretion (#19144) : profondeur de branche, lettre
  posée sans base, table de renommage publiée et non appliquée ;
* le regroupement du balayage de `main` (`scan_main_collisions_in`), qui
  décide quelles paires de carnets sont une collision et lesquelles sont
  des rendus du même item (§7).

Ce qui reste dans l'organe
-------------------------
* la MESURE : la lecture de l'arbre (`git ls-tree`), la lecture des PRs
  ouvertes, la lecture de la table publiée, et l'état de chaque source ;
* les EFFETS : l'impression du rapport et le code de sortie ;
* le VOCABULAIRE des états : les quatre sources, la précédence, l'état
  préexistant et les trois constats d'accretion sont POSÉS ici et
  RÉ-EXPORTÉS par l'organe -- une seule définition, jamais deux ;
* `scan_main_collisions` : elle LIT l'arbre (elle parle à `git`), puis elle
  confie le regroupement et la comparaison au module. L'organe mesure, le
  module décide -- c'est la bonne manière de faire, pas un échec
  d'extraction.

La flèche est à sens unique : ce module n'importe jamais l'organe. Sa seule
dépendance locale est `naming_canon`, la grammaire de nom partagée (#5081),
qui est pure elle aussi. Le contrat de l'organe est INCHANGÉ : mêmes
arguments, mêmes codes de sortie, mêmes sorties sur les mêmes entrées.
"""
from __future__ import annotations

import re
from dataclasses import dataclass

try:  # la grammaire de nom #5081 est UNIQUE et partagée : l'organe et ce
    # module lisent le MEME module, jamais deux copies du même motif.
    from nommage.naming_canon import (
        LANG_SUFFIXES,
        _IPYNB_RE,
        index_key,
        is_from_scratch_accretion,
        parse_name,
        strip_lang,
    )
except ImportError:  # pragma: no cover - même repli que l'organe
    from scripts.notebook_tools.nommage.naming_canon import (
        LANG_SUFFIXES,
        _IPYNB_RE,
        index_key,
        is_from_scratch_accretion,
        parse_name,
        strip_lang,
    )

# --- les sources, la précédence, les états -----------------------------------
#
# Le VOCABULAIRE du verdict est posé ICI, une seule fois. L'organe le
# RÉ-EXPORTE tel quel : son espace de noms ne change pas, et il n'existe
# jamais deux définitions d'un même état.

SOURCE_BASE = "base"
SOURCE_REVISION = "revision"
SOURCE_OPEN_PRS = "open_prs"
SOURCE_DECLARED = "declared"

# Precedence du verdict quand plusieurs sources se disputent le meme slot. Du
# plus local au plus lointain : ce que la revision fait a elle-meme d'abord
# (l'agent peut le corriger immediatement), puis ce qui est en vol cette minute,
# puis l'etat statique de la base, puis une declaration publiee -- la plus
# lente a corriger, et celle qui doit le plus rarement gagner.
VERDICT_PRECEDENCE = (
    "duplicate_within_revision",
    "reserved_by_open_pr",
    "taken_on_base",
    "declared_reserved",
)

# #27576 -- collision PREEXISTANTE de la base : NON bloquante. Quand le
# jumeau de la cible siege deja dans le slot sur la base, les autres
# occupants de la base y etaient AVANT la PR ; les imputer a la PR refusait
# des jumeaux legitimes (mesure : #26603 sur App-02, #26617 sur SL-12b,
# approuvees toutes deux). Hors de VERDICT_PRECEDENCE : cet etat ne participe
# jamais au choix de l'etat bloquant -- il est rappele APRES lui dans la
# liste des conflits, jamais confondu avec lui.
STATE_PREEXISTING_ON_BASE = "preexisting_on_base"



@dataclass(frozen=True)
class Occupant:
    """Un chemin qui tient un slot, et d'ou il vient."""
    path: str
    source: str
    detail: str = ""


# --- les primitives de lecture --------------------------------------------
def split_dir(path):
    """(repertoire, basename) en separateur POSIX -- les chemins git ne connaissent que '/'."""
    if "/" in path:
        d, b = path.rsplit("/", 1)
        return d, b
    return "", path


_KERNEL_SUFFIX_RE = re.compile(r"-(?:python|csharp|lean)$")


def _is_source_ipynb(p: str) -> bool:
    """Le chemin est-il un carnet SOURCE, et non une sortie papermill ?

    Une sortie papermill (`X-output.ipynb`, `X_output.ipynb`) n'est pas un ITEM
    de la serie : c'est le rendu execute d'un carnet source. La definition est
    UNIQUE -- elle sert au balayage `--scan-main` comme au mode revision
    (cibles, occupants de la revision, occupants de la base, PRs ouvertes).
    Sans elle, un `git mv` du carnet ET de sa sortie se lit comme deux prises
    du meme slot -- le faux positif mesure sur #28392 (#28410).

    Le suffixe de noyau peut suivre la marque (`...-output-Python.ipynb`,
    sweep de nomenclature) : la marque n'est alors plus terminale, on retire
    donc le suffixe avant de tester. Variante reprise de #27309 (PR ouverte de
    la lane `myia-po-2023`) : la definition devient ici la definition UNIQUE
    de l'item, et sans elle le mode revision reconnaitrait comme source une
    sortie que `--scan-main` ecarte deja.
    """
    low = p.lower()
    if not low.endswith(".ipynb"):
        return False
    stem = _KERNEL_SUFFIX_RE.sub("", low[: -len(".ipynb")])
    if stem.endswith("_output") or stem.endswith("-output"):
        return False
    return True


# La cle de slot du module est `_scan_slot` (cf #21959 et la section
# « UNE SEULE CLE DE SLOT »). Elle est ROBUSTE là ou `slot_of(index_key)`
# est insuffisant, parce qu'elle confond deux cas que la regle d'accretion
# distingue -- (a) deux carnets a des numeros differents dans une serie
# a prefixe chiffre (`3D-01-...` et `3D-02-...` bucket ensemble sous
# `3d`), (b) deux carnets a prefixe alphabetique (`ICT-48-...`) qui ne
# produisent AUCUN index. La cle utilise `parse_name` quand le prefixe
# est une serie, et decompose manuellement le cas chiffre-lettres
# (cf. tests `test_scan_main_...`). Pour un prefixe PUREMENT chiffre,
# elle rend `index_key` -- c'est la normalisation du zero-pad (`04-2` =
# `4.2`) que la table publiee (`declared`) utilise comme convention, et
# que le zero-pad resorbe rend indispensable.
_SCAN_SLOT_RE = re.compile(
    r"^(\d+[A-Za-z]?)[-_.](\d+)([a-z]?)(?:[-_.]|$)"
)


def _scan_slot(path: str) -> tuple[str, str] | None:
    """Cle (repertoire, position) du module -- la SEULE cle de slot (#21959).

    Pour les fichiers a prefixe de serie alphabetique (`ICT-48-...`,
    `GameTheory-02c-...`, `SL-12b-...`, `Z3-19-...`) la position est
    ``<series>-<number><accr>`` : c'est ce que `parse_name` rend et c'est
    ce que le carnet designe dans sa serie. C'est cette forme qui manquait
    au chemin de verdict -- une serie alphabetique n'a pas d'index, donc
    pas de slot, donc pas de conflit possible.

    Quand le numero de serie est suivi d'un INDEX (`Audio-02-1-...`,
    `Audio-04-13-...`), la serie est numerotee sur deux niveaux --
    categorie.item, la forme que documente `naming_canon`. La position
    est alors celle de l'index, precedee du numero de categorie
    (`2.1`, `4.13`), lue par `index_key` : c'est la position du meme
    carnet ecrit sans prefixe de serie (`02-1-...` -> `2.1`), donc poser
    le prefixe ne deplace pas un carnet, et deux indices distincts d'une
    meme categorie ne se comptent plus ensemble. Une lettre d'accretion
    sur le numero de serie (`SL-12b`) garde la lecture `<series>-<number>`.

    Pour les fichiers a prefixe chiffre ET lettre (`3D-01-...`) on
    decompose en ``<prefix>-<num><accr>`` : `3D-01` et `3D-02` sont
    alors DEUX positions distinctes, ce que `index_key` confond sous
    `3d`.

    Pour un prefixe PUREMENT chiffre (`04-2-...`), la position est celle
    de `index_key` (`4.2`) : c'est la normalisation du zero-pad que la
    table publiee de reservations utilise comme convention, et une suite
    plus longue (`04-2-3`) reste `4.2.3` -- c'est `index_key` qui la
    donne, pas la decomposition.
    """
    d, basename = split_dir(path)
    stem = _IPYNB_RE.sub("", basename)
    name = parse_name(basename)
    if name.series is not None:
        if name.accr is not None:
            return (d, "%s-%s%s" % (name.series, name.number, name.accr))
        idx = index_key(name.title)
        if idx is not None:
            # Numerotation sur deux niveaux : le numero de serie est la
            # categorie, l'index qui le suit est la position du carnet.
            return (d, "%d.%s" % (int(name.number), idx))
        return (d, "%s-%s" % (name.series, name.number))
    m = _SCAN_SLOT_RE.match(stem)
    if m and re.search(r"[A-Za-z]", m.group(1)):
        # prefixe chiffre+lettres : la decomposition est la seule lecture qui
        # distingue `3D-01` de `3D-02` (cf. le cas documente dans la zone de
        # fix mesurable). Un prefixe purement chiffre tombe sur `index_key`.
        prefix, num, accr = m.group(1), m.group(2), m.group(3)
        return (d, "%s-%s%s" % (prefix, num, accr))
    idx = index_key(basename)
    if idx is None:
        return None
    return (d, idx)


# Jetons noyau qui apparaissent APRES le slot et AVANT le titre
# (`SW-10-RDFStar-CSharp` : slot `SW-10`, kernel `CSharp`, titre
# `RDFStar`). `strip_lang` ne les voit pas parce qu'ils sont en milieu
# de nom, pas en suffixe. Le balayage les retire pour comparer deux
# rendus du meme item. Les jetons correspondent aux suffixes noyau
# reconnus par `KERNEL_LANG_SUFFIXES` ; on les cherche case-insensitive
# pour neutraliser la variabilite observee (CSharp/csharp/CSHARP).
_KERNEL_TOKENS = (
    "lean-python",
    "csharp",
    "python",
    "lean",
)
_KERNEL_TOKEN_RE = re.compile(
    r"^(?P<prefix>.+?)[-_.](?P<kernel>" +
    "|".join(re.escape(k) for k in _KERNEL_TOKENS) +
    r")(?:[-_.](?P<rest>.+))?$",
    re.IGNORECASE,
)


def _strip_all_lang(stem: str) -> str:
    """Strip iteratif de TOUS les suffixes de langue reconnus.

    `strip_lang` (canon #5081) ne retire qu'UN suffixe par appel, ce qui
    rate les composes du genre `FT-01-...-Python_en` -- un carnet Python
    ET sa version anglaise portent le suffixe `-Python` et `_en`, et un
    seul strip laisse l'autre. Le balayage main doit considerer ces
    paires comme le MEME item, sinon la moitie du depot remonte en
    fausse collision. Local a ce module, parce que c'est un fix de
    comparaison, pas une refonte de la grammaire #5081.
    """
    low = stem.lower()
    while True:
        for suf in LANG_SUFFIXES:
            if low.endswith(suf):
                stem = stem[: -len(suf)]
                low = stem.lower()
                break
        else:
            return stem


def _strip_kernel_middle(stem: str) -> str:
    """Strip un jeton noyau en milieu de nom (apres le slot, avant le titre).

    Pour `SW-10-RDFStar-CSharp` la cle est `SW-10`, le noyau `CSharp`,
    le titre `RDFStar`. La forme canonique « stem == prefix + '-' +
    kernel + '-' + rest » est ce qu'on retrouve dans toutes les series
    a jumeaux noyau (`SW-10/11/13`, `App-14`, `Tweety-03/04`). La
    comparaison retient le `prefix-rest` pour neutraliser la difference
    Python/CSharp. Echec du pattern (le token apres le slot n'est PAS un
    noyau connu, ex. `App-14-ConnectFour-Adversarial-Python`) : on rend le
    stem inchange, et la collision est le SUJET different, pas un
    jumeau a exclure.
    """
    m = _KERNEL_TOKEN_RE.match(stem)
    if not m:
        return stem
    rest = m.group("rest")
    if rest is None:
        return m.group("prefix")
    return "%s-%s" % (m.group("prefix"), rest)


def _same_item_scan(a: str, b: str) -> bool:
    """Meme item, suffixes de langue et de noyau tous retires (cf. §7).

    L'accretion C# « from scratch » d'un carnet (`<parent>-From-Scratch-CSharp`,
    #34786) compte pour son parent : elle partage sa position par construction.
    """
    d_a, b_a = split_dir(a)
    d_b, b_b = split_dir(b)
    if d_a != d_b:
        return False
    if is_from_scratch_accretion(b_a, b_b):
        return True
    stem_a = _IPYNB_RE.sub("", b_a)
    stem_b = _IPYNB_RE.sub("", b_b)
    # 1. Lang suffix en fin de nom (composes inclus via strip iteratif).
    sa = _strip_all_lang(stem_a)
    sb = _strip_all_lang(stem_b)
    # 2. Kernel en milieu de nom (apres le slot, avant le titre) :
    #    le strip_lang ne le voit pas, on le retire a la main avant
    #    la comparaison. Echec du pattern (le token n'est pas un noyau
    #    connu) -> inchange, et la collision reste un vrai conflit de
    #    sujet (cas historique : `App-14-ConnectFour-Adversarial-Python` vs
    #    `App-14-ConnectFour-CSharp` avant le renommage #12933 ne
    #    SONT PAS jumeaux ; depuis, le jumeau C# porte
    #    `-Adversarial-CSharp` en suffixe et le stem matche).
    sa = _strip_kernel_middle(sa)
    sb = _strip_kernel_middle(sb)
    return sa.lower() == sb.lower()


# --- la couche de VERDICT ------------------------------------------------
def pr_claims(prs, removed=None, examined_pr=None):
    """Slots tenus par les PRs ouvertes.

    `prs` = la charge rendue par ``gh pr list --json number,files``.
    `removed` = ``{numero de PR: {chemins}}``, les chemins REELLEMENT retires --
    la seule chose que `gh pr list --json files` ne sait pas dire (cf docstring).
    `examined_pr` = la PR examinee (en pratique `--exclude-pr`) : une PR ouverte
    ne reserve son numero que contre une PR STRICTEMENT plus jeune qu'elle.

    Anciennete (fix b) : la cle retenue est le NUMERO de PR. GitHub l'alloue
    sequentiellement a la creation, l'ordre des numeros est donc l'ordre
    d'ouverture -- sans appel supplementaire, et lisible hors ligne. Sans cette
    regle, deux PRs ouvertes qui revendiquent le meme numero se bloquaient
    MUTUELLEMENT et aucune des deux ne pouvait merger (mesure : #26585 du
    14/11 contre #26710 du 15/11 sur `02-Advanced/02-11`). Avec elle, l'ainnee
    garde la main et la plus jeune cede -- c'est elle qui renumerote.
    `examined_pr` absent (None) conserve l'ancien comportement : tout claimant
    reserve.

    Une entree n'est donc ecartee que si son chemin figure dans `removed` ou si
    son numero n'est pas STRICTEMENT plus jeune que `examined_pr` (l'egalite
    est l'examinee elle-meme, deja exclue par l'appelant -- la garder en
    reserve serait un auto-blocage).
    `additions == 0` n'est plus un motif d'exclusion : mesure, il recouvre aussi
    la modification qui ne retire que des lignes et le rename byte-identique.
    """
    claims: dict[tuple[str, str], list[Occupant]] = {}
    for pr in prs or []:
        num = pr.get("number")
        if (examined_pr is not None and isinstance(num, int)
                and isinstance(examined_pr, int) and num >= examined_pr):
            continue          # pas strictement plus jeune : ne reserve pas contre elle
        gone = (removed or {}).get(num) or set()
        for f in pr.get("files") or []:
            path = f.get("path") or ""
            if not _is_source_ipynb(path):
                continue          # une sortie papermill ne reserve pas de slot
            if path in gone:
                continue          # suppression PURE : ce slot est libere
            slot = _scan_slot(path)
            if slot is None:
                continue
            claims.setdefault(slot, []).append(Occupant(path, SOURCE_OPEN_PRS, "#%s" % num))
    return claims


def verdict_for(target, occupants, releases):
    """Verdict d'une cible contre l'ensemble des occupants de son slot.

    La cle est `_scan_slot` comme partout ailleurs dans le module (#21959) :
    une cible a prefixe de serie alphabetique a desormais une position, et
    peut donc etre en conflit avec un occupant qui la revendique.

    #27576 -- collision PREEXISTANTE de la base. Quand le jumeau de la cible
    siege deja dans ce slot sur la base (relation `_twin_in_base`, §7), les
    autres occupants de la base y etaient AVANT la PR : leur collision se
    rapporte sous l'etat `preexisting_on_base`, NON bloquant, et n'est pas
    imputee a la PR -- celle-ci ajoute un rendu d'un item deja assis, sans
    introduire ni slot ni lettre. Les conflits des autres sources (revision,
    PR ouverte, table declaree) restent bloquants, et un item NEUF pose sur
    un slot occupe reste `taken_on_base`.
    """
    slot = _scan_slot(target)
    if slot is None:
        return {"target": target, "slot": None, "state": "no_slot",
                "verdict": "ok", "conflicts": []}

    t_base = split_dir(target)[1].lower()
    # Deux lectures : la forme EXACTE d'abord (c'est elle qui porte les
    # occupants de la base et de la revision, dont la cle est la position
    # analysee), puis la forme repliee -- la table declaree est indexee sans
    # egard a la casse, une entree qui ecrit `sl-12b` doit reserver le slot
    # `SL-12b` d'un carnet de serie, et l'inverse aussi.
    occ_list = list(occupants.get(slot, []))
    folded = (slot[0].casefold(), slot[1].casefold())
    if folded != slot:
        occ_list.extend(occupants.get(folded, []))

    def _self_or_released(occ):
        # La cible se reconnait elle-meme UNIQUEMENT parmi les cibles de la
        # revision : en mode revision les deux ensembles sont le meme, et se
        # compter comme occupant de soi-meme ferait rougir chaque ligne. Un
        # occupant de la BASE ou d'une PR OUVERTE qui porte exactement le meme
        # chemin est au contraire la reservation la plus forte qui soit -- il ne
        # doit jamais etre ecarte comme un « soi-meme ».
        if occ.source == SOURCE_REVISION and occ.path == target:
            return True
        return occ.path in releases   # libere par la revision examinee

    def _sibling(occ):
        # Rendu alternatif du meme item (`-Csharp`, `_en`) : legitime, mais
        # SEULEMENT si le nom de fichier differe. Un chemin identique n'est pas
        # un sibling, c'est le meme fichier -- etre passe sous silence ici etait
        # le defaut revele par la mesure sur le pool vivant (target
        # `Texte-01-OpenAI_Intro-Python.ipynb` : la PR qui l'ecrit etait exemptee).
        # La regle d'appariement est `_same_item_scan` (tous les suffixes de
        # langue retires + noyau en milieu de nom), pas `same_item` : depuis
        # que les series alphabetiques ont une position (#21959), un jumeau
        # compose (`-Python_en`) deviendrait sinon un faux conflit.
        return (_same_item_scan(occ.path, target)
                and split_dir(occ.path)[1].lower() != t_base)

    # Le jumeau de la cible siege-t-il deja dans CE slot, sur la base ?
    # C'est la condition du #27576 : les autres occupants de la base forment
    # alors une collision heritee d'un etat deja livre, pas une prise de la
    # PR (mesure : #26603 sur App-02, #26617 sur SL-12b). Passage PREALABLE a
    # la boucle de classification : le jumeau peut arriver apres les autres
    # occupants dans la liste, et l'etat de ceux-ci en depend.
    twin_on_base = any(occ.source == SOURCE_BASE
                       and not _self_or_released(occ) and _sibling(occ)
                       for occ in occ_list)

    conflicts = []
    exempt = False
    for occ in occ_list:
        if _self_or_released(occ):
            continue
        if _sibling(occ):
            exempt = True
            continue
        state = {
            SOURCE_REVISION: "duplicate_within_revision",
            SOURCE_OPEN_PRS: "reserved_by_open_pr",
            SOURCE_BASE: "taken_on_base",
            SOURCE_DECLARED: "declared_reserved",
        }[occ.source]
        if state == "taken_on_base" and twin_on_base:
            state = STATE_PREEXISTING_ON_BASE
        conflicts.append({"state": state, "source": occ.source,
                          "path": occ.path, "detail": occ.detail})

    blocking = [c for c in conflicts if c["state"] != STATE_PREEXISTING_ON_BASE]
    slot_str = "%s%s" % (slot[0] + "/" if slot[0] else "", slot[1])
    if not blocking:
        # Un slot tenu par un sibling n'est pas « libre » : la distinction est
        # imprimee, jamais confondue -- c'est la meme discipline que les etats
        # distincts du garde de suffixes. La collision preexistante suit la
        # meme discipline : rapportee avec ses chemins, jamais imputee a la PR
        # qui n'a fait que rejoindre son jumeau.
        if not conflicts:
            return {"target": target, "slot": slot_str,
                    "state": "exempt_sibling" if exempt else "free",
                    "verdict": "ok", "conflicts": []}
        return {"target": target, "slot": slot_str,
                "state": STATE_PREEXISTING_ON_BASE, "verdict": "ok",
                "conflicts": conflicts}

    blocking.sort(key=lambda c: VERDICT_PRECEDENCE.index(c["state"]))
    # Les preexistants restent rappeles APRES les bloquants : le premier de
    # la liste designe la cause du refus (cf merge_ready, motif
    # `slot-collision-on-merge:<etat>`), les suivants informent.
    return {"target": target, "slot": slot_str,
            "state": blocking[0]["state"], "verdict": "conflict",
            "conflicts": blocking + [c for c in conflicts
                                     if c["state"] == STATE_PREEXISTING_ON_BASE]}


# --------------------------------------------------------------- accretion
#
# Les trois diagnostics d'accretion (#19144). Ils lisent la regle
# `notebook-accretion-numbering.md` sur les notebooks AJOUTES par la revision et
# rendent des **constats**, jamais un verdict : `main` ne lit pas cette liste pour
# son code retour (cf docstring -- un constat mal fonde coute une phrase a
# refuter, un constat tu coute la regle entiere).

ACCRETION_DEPTH = "DEPTH"
ACCRETION_NO_BASE = "NO_BASE"
ACCRETION_PENDING_TABLE = "PENDING_TABLE"

# Plafond de branche de la regle §4. C'est une LETTRE, pas un compte : `03f` est
# la derniere accretion licite de la branche `03`, et la mesure fondatrice est
# exactement `03g` puis `03h` ajoutes a une branche portant deja `03b`..`03f`.
ACCRETION_MAX_LETTER = "f"

# Marqueur d'une entree `declared` annoncant une table de renommage publiee et NON
# appliquee (les deux sources citees par #19144 sont les tables de #16231 pour
# Tweety et de #17802 pour Search). Une telle entree ne porte pas d'`index` : elle
# ne reserve aucun slot, elle declare un ETAT de la serie. C'est pourquoi
# `declared_claims` l'ignore, et pourquoi ce diagnostic la relit pour son compte
# plutot que de lui inventer un index.
PENDING_TABLE_KIND = "pending_table"


def _accretion_of(path):
    """(serie, numero, lettre) d'un chemin a prefixe de serie alphabetique, sinon None.

    Passe par `parse_name` -- la grammaire #5081 partagee. Redefinir `Search-(\\d+)`
    ici ferait deux lectures du meme nom, le defaut 2 de #15489.
    """
    name = parse_name(split_dir(path)[1])
    if not name.series or not name.number:
        return None
    return (name.series, name.number, name.accr)


def _same_render(a, b):
    """Meme repertoire et meme stem delangue : deux rendus du MEME item (§7).

    L'accretion C# « from scratch » d'un carnet deja assis n'introduit ni lettre
    ni numero : elle est lue comme son parent (#34786).
    """
    (d_a, b_a), (d_b, b_b) = split_dir(a), split_dir(b)
    return d_a == d_b and (strip_lang(b_a).lower() == strip_lang(b_b).lower()
                           or is_from_scratch_accretion(b_a, b_b))


def _twin_in_base(path, base_files):
    """Le rendu alternatif de cet item existait DEJA dans la base (§7).

    Exiger la BASE -- et non l'ensemble base+revision -- est ce qui separe deux
    situations que le nom seul confond : « j'ajoute le jumeau C# d'un carnet
    Python existant » (ni lettre ni numero neufs : pas une accretion) et « j'ajoute
    les deux rendus d'un item neuf » (la lettre et le numero sont bel et bien
    introduits par cette PR, et l'exemption les taire tous les deux).
    """
    return any(_same_render(path, b) for b in base_files)


def _has_base(d, series, number, everything):
    """Un notebook sans lettre porte-t-il deja ce numero dans ce repertoire ? (§2)"""
    for o in everything:
        if split_dir(o)[0] != d:
            continue
        info = _accretion_of(o)
        if info and info[0] == series and info[1] == number and info[2] is None:
            return True
    return False


def pending_tables(doc):
    """Repertoires dont une table de renommage est publiee et NON appliquee."""
    out = []
    for entry in (doc or {}).get("reserved") or []:
        if (entry.get("kind") or "").strip().lower() != PENDING_TABLE_KIND:
            continue
        d = (entry.get("dir") or "").strip("/")
        if d:
            out.append((d, (entry.get("note") or "").strip()))
    return out


def _finding(kind, path, detail, slot=None, d=None):
    return {"kind": kind, "path": path, "dir": d if d is not None else split_dir(path)[0],
            "slot": slot, "detail": detail}


def accretion_findings(added, base_files, readmes, doc):
    """Les trois constats d'accretion sur les notebooks ajoutes/renommes (#19144).

    `--no-renames` cote appelant (comme le garde de slot) : un rename arrive donc
    ici comme un ajout, et c'est voulu -- la modification du nom est precisement ce
    que la regle borne.
    """
    base_files = list(base_files or [])
    added = list(added or [])
    everything = base_files + [p for p in added if p not in base_files]
    findings = []

    # PENDING_TABLE -- le seul diagnostic qui porte sur le REPERTOIRE et non sur un
    # slot. Une PR qui n'edite QUE le README d'une serie en renommage doit sortir
    # autant qu'une PR qui y ajoute un carnet : le README est la seconde moitie de
    # l'evenement (les liens qui pointent les noms neufs).
    for d, note in pending_tables(doc):
        touched = [p for p in added + list(readmes or []) if p == d or p.startswith(d + "/")]
        if touched:
            findings.append(_finding(
                ACCRETION_PENDING_TABLE, touched[0], d=d,
                detail=("serie en renommage publie et non applique (%s) : lire la table "
                        "avant d'ajouter un nom ici" % (note or d))))

    # Les constats par carnet, dedoublonnes par ITEM : deux rendus neufs du meme
    # item ne disent pas deux fois la meme chose (`Search-03g-...-Python` et son
    # jumeau `-CSharp` ne font qu'une accretion).
    seen = set()
    for p in added:
        if _twin_in_base(p, base_files):
            continue
        info = _accretion_of(p)
        if info is None:
            continue
        series, number, accr = info
        d = split_dir(p)[0]
        item = (d, strip_lang(split_dir(p)[1]).lower())
        if item in seen:
            continue
        seen.add(item)
        slot = "%s-%s%s" % (series, number, accr or "")

        if accr and accr.lower() > ACCRETION_MAX_LETTER:
            findings.append(_finding(
                ACCRETION_DEPTH, p, slot=slot,
                detail=("lettre `%s` au-dela du plafond `%s` (regle §4) : au-dela, la regle "
                        "demande de FUSIONNER en notebooks plus lourds, pas d'allonger la branche"
                        % (accr, ACCRETION_MAX_LETTER))))

        if accr and not _has_base(d, series, number, everything):
            findings.append(_finding(
                ACCRETION_NO_BASE, p, slot=slot,
                detail=("aucun `%s-%s-*.ipynb` sans lettre dans le repertoire : la base occupe "
                        "le slot `a` (regle §2), une lettre sans base ouvre une branche fantome"
                        % (series, number))))

    return findings


SCAN_MAIN_KIND_COLLISION = "slot_collision_on_main"
SCAN_MAIN_KIND_EMPTY = "empty"



def scan_main_collisions_in(raw, ref: str = "origin/main") -> list[dict]:
    """Les collisions de slot DÉJÀ LIVRÉES sur `ref`, à partir de l'arbre LU.

    `raw` = les lignes rendues par `git ls-tree -r --name-only <ref>`. C'est
    la SEULE entrée qui traverse la frontière : l'organe LIT l'arbre (il
    parle à `git`), le module DÉCIDE de ce qui en sort. Le module ne parle
    ni à `git`, ni au disque, ni à l'horloge.

    Sortie : liste de constats, un par collision. Chaque constat porte la
    serie, le slot, la liste des chemins en collision, et le detail
    minimal pour l'audit. Les jumeaux (meme item sous des suffixes de
    noyau differents) et les freres i18n (`-en`, `_en`) sont apparies par
    `_same_item_scan` et ecartes du verdict -- un meme item sous plusieurs
    rendus n'est pas une collision.

    Les `_output.ipynb` de papermill sont filtres : ils ne sont pas un ITEM
    de la serie, c'est la sortie d'un carnet source.
    """
    # Filtre les sorties papermill : `_output.ipynb` (variante underscore)
    # ET `-output.ipynb` (variante par defaut de papermill, tiret). Les
    # deux formes apparaissent dans le depot -- les ignorer toutes les
    # deux sinon le slot de la source parait occupe par sa propre
    # sortie executee. La definition est celle de `_is_source_ipynb`,
    # partagee avec le mode revision (#28410) : une seule definition
    # d'item.
    notebooks = [p.strip() for p in raw if _is_source_ipynb(p)]
    # Bucket par (repertoire, position) : on elimine tout ce qui ne porte
    # pas de position lisible. La cle est `_scan_slot`, pas `slot_of` :
    # la premiere decompose les prefixes chiffre-lettres (`3D-01` /
    # `3D-02`) que la seconde confond, et la seconde ignore les series
    # alphabetiques (`ICT-48`) que la premiere traite.
    buckets: dict[tuple[str, str], list[str]] = {}
    for p in notebooks:
        slot = _scan_slot(p)
        if slot is None:
            continue
        buckets.setdefault(slot, []).append(p)
    findings: list[dict] = []
    for (d, slot), paths in sorted(buckets.items()):
        if len(paths) < 2:
            continue
        # Appariement pairwise : tous les occupants sont des rendus du meme
        # item ? Si oui, pas de collision (jumeau / frere i18n, y compris
        # les composes `-Python_en` que `same_item` peut rater -- cf.
        # `_same_item_scan`).
        first = paths[0]
        if all(_same_item_scan(first, other) for other in paths[1:]):
            continue
        findings.append({
            "kind": SCAN_MAIN_KIND_COLLISION,
            "dir": d,
            "slot": slot,
            "paths": sorted(paths),
            "ref": ref,
            "detail": ("deux carnets (ou plus) au meme slot avec des sujets "
                       "differents : collision cross-PR deja livree sur "
                       "%s" % ref),
        })
    return findings
