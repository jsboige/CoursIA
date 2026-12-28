"""Canon de nommage des notebooks (#5081) — primitives partagees par les gardes.

Origine — W0 de #5081/#11840 (`guard(#5081): securiser les renames`). Les organes
de nommage se sont ecrits separement et ont chacun leur grammaire : le garde de
collision d'index lit un index multi-niveaux avec lettre d'accretion
(`^\\d+([.\\-]\\d+)*[a-z]?`), le garde de zero-pad lit un numero apres prefixe de
serie (`^GameTheory-(\\d)(?!\\d)`). Deux lectures du meme nom, deux verites
possibles. Ce module est la lecture unique : les deux organes l'importent au lieu
de redefinir leur motif.

PORTEE — ce que ce module certifie, et ce qu'il ne certifie pas
--------------------------------------------------------------
Il couvre les formes **reellement en service** dans le depot, telles que les deux
organes les traitent aujourd'hui :

    GameTheory-04c-NashExistence-CSharp.ipynb   serie + numero + accretion + langue
    Audio-04-01-Educational-Audio-Content-Python.ipynb        index a deux niveaux (categorie.item)
    3.4c-MoE-from-scratch.ipynb                 index decimal + lettre de variante
    22_Evaluating_Generated_Text.ipynb          index nu, separateur underscore
    MGS-26-EquilibriumOptimizer-vs-Mealpy.ipynb serie a prefixe alphabetique
    07-Shapley_en.ipynb                         sibling i18n

Il ne certifie **pas** : la casse canonique des suffixes de langue (`Python` /
`CSharp` / `Lean`), la reservation d'un slot contre les PR ouvertes, ni la
configuration par serie du zero-pad. Ce sont les points 3 a 5 de #15489, laisses
hors de cette tranche — les revendiquer ici sans les implementer ferait passer un
module partiel pour le canon entier. Le point 3 est depuis livre par
`check_kernel_suffix_canon.py`, qui lit `KERNEL_LANG_SUFFIXES` ci-dessous : le
canon fournit la LISTE des suffixes de noyau, le garde juge leur casse. Un
module ne peut pas juger la casse d'un nom qu'il vient de normaliser. Le point 4
est livre par `check_slot_reservation.py`, qui lit `index_key` et `strip_lang`
ci-dessous : le canon dit QUELLE position un nom occupe, le preflight dit si
quelqu'un d'autre l'occupe deja (arbre, revision, PRs ouvertes, table publiee).
Un module de lecture ne peut pas savoir ce qui est en vol. Le point 5
(configuration du zero-pad par serie) reste ouvert.

REGLE DE NON-REGRESSION — extraction a comportement constant
------------------------------------------------------------
Ce module a ete extrait des organes existants, il ne les reinterprete pas. La
preuve n'est pas un raisonnement mais leurs self-tests : `check_duplicate_notebook_index.py
--self-test` et `scripts/tests/test_check_series_zero_pad.py` doivent rester verts
sans qu'aucun de leurs cas ait ete modifie.
"""
from __future__ import annotations

import re
from dataclasses import dataclass

# Suffixes de NOYAU : ceux qui NOMMENT le moteur qui execute le notebook.
#
# ARBITRAGE MAINTENEUR 25/09 (#17784 / #16231 c.5829840595) : `-Lean` et
# `-Lean-Python` deviennent des suffixes de noyau. La mesure qui les excluait
# restait vraie pour l'ANCIEN nommage -- `-Lean` marquait le contenu, le pendant
# reellement Lean portait `-Native`, et 2 des 4 `-Lean` tournaient sous
# `python3` -- mais la decision de nommage inverse la lecture : desormais le
# suffixe de noyau est TOUJOURS present et TOUJOURS en dernier, `-Lean` nomme
# un notebook execute par Lean, `-Lean-Python` un notebook Python qui PILOTE
# Lean (subprocess lake/lean, LeanDojo, REPL). Les ~50 notebooks de
# `SymbolicAI/Lean` prennent leur suffixe canonique par les passes phase 2 de
# #16231 (outil : `rename_notebooks.py`) ; le garde de casse ne jugeant que les
# notebooks AJOUTES, aucun rouge repo-wide n'en sort.
#
# ORDRE : plus long d'abord. `-lean-python` DOIT preceder `-python`, sinon un
# stem en `-Lean-Python` ne stripperait que `-python` et laisserait un `-Lean`
# fantome dans la cle d'appariement.
#
#   130 x -Csharp/-CSharp -> 130 x `.net-csharp`
#    44 x -Python         ->  41 x `python3`, 2 x `coursia-ml-training`,
#                              1 x `.net-csharp` (le defaut, cf le garde)
# `-FSharp` reste absent : aucun kernelspec F# n'existe dans l'arbre et
# `.net-csharp` est partage par les langages .NET. Exclusion mesuree, pas oublie.
# -rust : parite Rust (Epic #26510) — suffixe simple, sans recouvrement avec les
# autres (aucun n'est prefixe/suffixe de -rust) : pas de contrainte d'ordre.
KERNEL_LANG_SUFFIXES = ("-lean-python", "-csharp", "-python", "-lean", "-rust")

# Suffixes marquant un rendu ALTERNATIF du meme item, pas un item concurrent.
# = les noyaux ci-dessus + les siblings i18n (#4980). Ceux-la servent a APPARIER
# deux rendus (`strip_lang`), jamais a juger un moteur.
LANG_SUFFIXES = KERNEL_LANG_SUFFIXES + ("_en", "-en", "_fr", "-fr")

# Index en tete de nom : un ou plusieurs nombres separes par . ou -, suivis d'un
# separateur puis du titre. On capture TOUS les niveaux : "04-1" et non "04".
#   3.1-Retropropagation      -> 3.1
#   04-13-Audiobook           -> 04-13
#   22_Evaluating             -> 22
#   MGS-26-Equilibrium        -> (prefixe alphabetique : aucun index, ignore)
#
# Le suffixe de lettre est CAPTURE separement et fait partie de l'index. La serie
# `02-ML-Cours` porte `2.3b`, `2.5b`, `2.8b`, `2.8c` : la lettre designe une variante
# inseree entre deux items numerotes, c'est un index a part entiere. Sans le groupe
# `[a-z]?`, le moteur retrograde par-dessus la lettre et rend `2` pour les quatre --
# quatre notebooks legitimes deviennent six collisions. Ce faux positif n'a PAS ete
# trouve par les tests unitaires mais par le balayage des 1116 notebooks de `main` :
# un jeu de cas ecrit a la main ne contient que les formes auxquelles on a pense.
#
# Le lookahead negatif borne la lettre a ce role : une lettre SUIVIE d'un niveau
# numerique n'est PAS une variante d'index mais la queue d'un prefixe de serie mixte
# (chiffre + lettre). `3D-01` : le `D` est suivi de `-01`, donc `3D` est un prefixe
# et `01` le vrai index. Sans la borne, `3D-01` et `3D-02` retombent tous deux sur la
# cle `3d` et la comparaison ajoute/ajoute (#22059) en fait un faux positif. La borne
# les rend `None` (hors portee) au lieu d'une collision -- un resserrement de portee,
# pas un elargissement des prefixes. Trouve par la revue independante de #22118
# (lane po-2025), temoin f46403eb25b (3D-01 + 3D-02 ajoutes ensemble).
INDEX_RE = re.compile(r"^(\d+(?:[.\-]\d+)*)([a-z]?)(?![.\-]\d)[._\-\s]", re.I)

# Numero d'un notebook a prefixe de serie alphabetique : `Prefixe-NN` (+ lettre
# d'accretion). Le `(?!\d)` distingue le premier chiffre d'un numero a deux
# chiffres (`GameTheory-22` : le `2` suit le `2`, pas de coupure) du chiffre
# unique (`GameTheory-3a` : le `a` suit le `3`, coupure).
#
# #31801 / c0337 -- le prefixe est une SEQUENCE de tokens a tiret, chacun
# demarrant par une lettre (`QC-Py`, `QC-Py-Cloud`, `Argumentation-Obs`,
# `Evaluation-Livraison` : 79 carnets). Le `(?:-[A-Za-z][A-Za-z0-9]*)*` est
# borne par la lettre d'ouverture de chaque token : un token qui commence par
# un CHIFFRE ne fait pas partie du prefixe, donc `Audio-04-01` reste
# `prefix=Audio, num=04` (le `04`/`01` sont des niveaux d'index, pas des
# tokens de serie) et `3D-01` reste hors portee (le `3` ouvre le nom).
#
# #31973 -- le fragment de prefixe est PARTAGE, jamais recopie. Deux organes
# jugent la grammaire d'un nom de serie (`SERIES_NUM_RE` ici, `STEM_RE` dans
# `rename_notebooks.py`) : deux copies du fragment avaient diverge, la seconde
# etant restee au token unique (`QC-Py` accepte par l'un, refuse par l'autre).
# Un seul fragment, deux consommateurs.
SERIES_PREFIX_PATTERN = r"[A-Za-z][A-Za-z0-9]*(?:-[A-Za-z][A-Za-z0-9]*)*"

SERIES_NUM_RE = re.compile(
    r"^(?P<prefix>" + SERIES_PREFIX_PATTERN + r")-"
    r"(?P<num>\d+)(?P<accr>[a-z])?(?!\d)"
)

_IPYNB_RE = re.compile(r"\.ipynb$", re.I)

# Accretion C# « from scratch » d'un carnet parent (#34786).
_FROM_SCRATCH_CSHARP_RE = re.compile(r"-from-scratch-csharp$", re.I)


@dataclass(frozen=True)
class NotebookName:
    """Lecture structuree d'un nom de notebook. Champs optionnels : `None` = absent.

    `number` et `index` ne repondent pas a la meme question et ne sont donc pas
    redondants : `number` est le numero tel qu'ecrit apres le prefixe de serie
    (`04`, `26`), `index` est la position de navigation normalisee, zero-pad et
    separateurs resorbes (`4.1`, `2.3b`). Un notebook sans prefixe de serie porte
    un `index` et pas de `number` ; un notebook a prefixe porte les deux quand son
    numero est en tete.
    """

    stem: str
    series: str | None
    number: str | None
    accr: str | None
    index: str | None
    lang: str | None
    title: str


def strip_lang(filename: str) -> str:
    """Nom sans son suffixe de langue, pour apparier les rendus d'un meme item."""
    stem = _IPYNB_RE.sub("", filename)
    low = stem.lower()
    for suf in LANG_SUFFIXES:
        if low.endswith(suf):
            return stem[: -len(suf)]
    return stem


def strip_all_langs(filename: str) -> str:
    """Nom sans AUCUN de ses suffixes de langue (`-Lean-Python`, `-Python_en`)."""
    stem = _IPYNB_RE.sub("", filename)
    while True:
        shorter = strip_lang(stem)
        if shorter == stem:
            return stem
        stem = shorter


def is_from_scratch_accretion(a: str, b: str) -> bool:
    """L'un des deux noms est-il l'accretion C# « from scratch » de l'autre ?

    La forme est celle de docs/reference/dotnet-ecosystem-map.md (§ Accretion
    « from scratch ») : `<nom du carnet parent>-From-Scratch-CSharp.ipynb`, range
    derriere le parent et donc sur SA position. Les deux conditions sont exactes :
    le suffixe est terminal, et ce qui le precede est le nom du parent, langues
    retirees. Un sujet different, ou un `-From-Scratch` sans `-CSharp` (l'incident
    fondateur #12753 : `3.1-Retropropagation` contre
    `3.1-Retropropagation-From-Scratch`), reste une collision.
    """
    stems = [_IPYNB_RE.sub("", n) for n in (a, b)]
    heads = [_FROM_SCRATCH_CSHARP_RE.sub("", s) for s in stems]
    if (heads[0] == stems[0]) == (heads[1] == stems[1]):
        return False  # aucune des deux n'est une accretion, ou les deux le sont
    return strip_all_langs(heads[0]).lower() == strip_all_langs(heads[1]).lower()


def index_key(filename: str) -> str | None:
    """Index de serie d'un nom de fichier, ou None s'il n'en porte pas."""
    stem = _IPYNB_RE.sub("", filename)
    m = INDEX_RE.match(stem)
    if not m:
        return None
    # Normalise separateurs de niveau et zero-padding : 04-1 et 4.1 sont le meme
    # index. Sans cette normalisation, un zero-pad partiel ouvrirait une porte de
    # contournement silencieuse.
    parts = re.split(r"[.\-]", m.group(1))
    return ".".join(str(int(p)) for p in parts) + m.group(2).lower()


def lang_of(filename: str) -> str | None:
    """Suffixe de langue d'un nom, normalise sans son separateur, ou None."""
    stem = _IPYNB_RE.sub("", filename)
    low = stem.lower()
    for suf in LANG_SUFFIXES:
        if low.endswith(suf):
            return suf.lstrip("-_")
    return None


def parse_name(filename: str) -> NotebookName:
    """Lecture structuree d'un nom de notebook selon le canon #5081.

    La langue est retiree en premier : `01-Arrow-Csharp` doit livrer son index `1`
    et non un index faussé par le suffixe. Le prefixe de serie est ensuite teste
    sur le nom deja delangue, puis l'index en tete.
    """
    stem = _IPYNB_RE.sub("", filename)
    lang = lang_of(stem)
    base = strip_lang(stem) if lang else stem

    series = number = accr = None
    m = SERIES_NUM_RE.match(base)
    if m:
        series = m.group("prefix")
        number = m.group("num")
        accr = m.group("accr")

    idx = index_key(base)
    if m:
        title = base[m.end():].lstrip("-_ ")
    else:
        mm = INDEX_RE.match(base)
        title = base[mm.end():] if mm else base
    return NotebookName(stem=stem, series=series, number=number, accr=accr,
                        index=idx, lang=lang, title=title)
