"""Numérotation de Gödel d'un énoncé non trivial -- le théorème de Pythagore en Tarski.

Outille la cellule ajoutée au notebook Lean-34 (cycle 26, grain #19351 du plan #19333).

Le module materialize l'exemple de l'article *The Gödel Number of a Non-Trivial
Sentence* (Sheydvasser, 04/07/2026, https://derangedmathematician.substack.com/p/
the-godel-number-of-a-non-trivial) : la numérotation de Gödel du **théorème de
Pythagore** formule -- en **paraphrase informelle** inspiree de la notation de
Tarski (B3 "entre", C4 "congruence"). Les versions 2 a 4 ne sont **pas** des
formulations rigoureuses du langage de Tarski (la congruence y est 4-aire, pas
une fonction binaire ; il n'y a pas de symbole de fonction), mais des
**schémas pedagogiques** qui montrent la croissance de complexite. La version
5 **s'auto-refere** (la diagonale de Gödel) -- sa longueur explose par
auto-substitution, et son nombre de Gödel depasse les bornes du representable
en Python (on n'affiche que l'ordre de grandeur log10).

L'operation de Gödel sous-jacente est la **substitution** : encoder une chaîne
s sur alphabet ASCII comme un entier N par

    N = Π_{i=0}^{len(s)-1}  p_i ^ (ord(s[i]) + 1)

où p_i est le i-ème nombre premier. C'est l'encodage historique (Gödel 1931),
avant les variantes binaires modernes. L'injectivité repose sur le théorème
fondamental de l'arithmétique.

La fonction `godel_pythagore(version: int) -> str` matérialise les 5 versions.
La fonction `godel_number(s: str) -> int` (decomposition factorielle) calcule le
nombre ; pour la version 5, le nombre est astronomique et on n'affiche que
l'ordre de grandeur (log10).


Une seconde partie rejoue la **numerotation symbolique** de l'article -- le
nombre de Godel de la formule stricte de Tarski, numerotee symbole par symbole :
`pythagore_tarski_symboles` reconstruit la formule, `nombre_godel_symbolique`
calcule son nombre, `nombre_chiffres` et `chiffres_extremes` le lisent sans
conversion en chaine, `decode_nombre` retrouve la formule par factorisation.
La convention `"article"` rejoue la **figure finale** de l'article, et
`symboles_depuis_texte` lit une formule ecrite dans la typographie de cette
figure pour la comparer au rejeu symbole par symbole.
Cette partie est le rejeu calcule du volet F de #19333 ; la premiere (les cinq
versions ASCII) n'est pas modifiee.
"""

from __future__ import annotations

import decimal
import math
import re
from math import log10


def _is_prime_stream(n: int):
    """Flux lazy de nombres premiers jusqu'a n (crible d'Eratosthene)."""
    sieve = [True] * (n + 1)
    sieve[0] = sieve[1] = False
    for p in range(2, int(n ** 0.5) + 1):
        if sieve[p]:
            for k in range(p * p, n + 1, p):
                sieve[k] = False
    return [i for i in range(2, n + 1) if sieve[i]]


_PRIMES_10K = _is_prime_stream(10000)


def godel_pythagore(version: int) -> str:
    """Le theoreme de Pythagore en Tarski, dans sa version 1..5.

    Version 1 : enonce concis (le theoreme, point).
    Version 2 : enonce developpe (avec quantification universelle explicite).
    Version 3 : enonce formel (operateurs B3, C4 nommes).
    Version 4 : enonce enonce (commentaires et lemmes intermediaires).
    Version 5 : l'enonce **s'auto-reference** -- sa longueur explose par
        iteration de la diagonale de Gödel.
    """
    if version < 1 or version > 5:
        raise ValueError(f"version doit etre dans 1..5 (recu {version})")
    if version == 1:
        return "for any right triangle, a^2 + b^2 = c^2"
    if version == 2:
        # Paraphrase informelle inspiree de la notation Tarski.
        # La notation stricte de Tarski n'a pas de symbole de fonction (Cong
        # est 4-aire, et il n'y a pas de predicat "right angle" -- le
        # triangle rectangle est un cas particulier hors du langage nu).
        # Cette version sert d'echelle de complexite, pas d'encodage formel.
        return (
            "forall triangle ABC with right angle at C, "
            "if B3(A, C, B) "  # C entre A et B (segment AB)
            "then the segment AB has length equal to the sum of lengths of AC and BC squared"
        )
    if version == 3:
        return (
            "Informal paraphrase (not strict Tarski language): "
            "B3(x, y, z) means 'y is between x and z'. "
            "Theorem (Pythagoras): For any points A, B, C such that B3(A, C, B) "
            "and AC perpendicular to BC, "
            "the squared length of AB equals the sum of squared lengths of AC and BC."
        )
    if version == 4:
        # Version developpee avec preuve informelle
        return (
            "Informal paraphrase (not strict Tarski language): "
            "B3(x, y, z) means 'y is between x and z'. "
            "Axioms of betweenness (Tarski 1959): "
            "B3(x, y, z) implies B3(z, y, x). "
            "B3(x, y, z) and B3(x, z, y) imply y = z. "
            "Lemma (existence of right angle): there exist points A, B, C "
            "such that B3(A, C, B) and AC perpendicular to BC. "
            "Theorem (Pythagoras): For any such points A, B, C, "
            "AB^2 = AC^2 + BC^2. "
            "Proof sketch: by the area argument of Euclid's Elements I.47. "
            "QED."
        )
    # version 5 : l'enonce s'auto-reference -- c'est la diagonale de Gödel.
    # On itere k fois la substitution @ <- repr(s). A chaque iteration, le
    # nombre de @ dans s est **carre** (chaque @ est remplace par une copie
    # de s qui contient elle-meme plusieurs @), donc la longueur explose
    # super-lineairement. Mesure (base ci-dessous, 1783 chars, 2 @) :
    # 4 iterations -> 256 @ remplaces, chaine de 120 938 591 chars,
    # len(repr(s)) = 125 661 783 > 10^8 (construction ~0,4 s). La base est
    # developpee en matiere Tarski reelle (langage, axiomes nommes, definition
    # Tarski-Gupta de l'angle droit par reflexion) d'apres Sheydvasser : le
    # seuil 10^8 n'est franchissable qu'a la 4e iteration, et uniquement si
    # la base depasse ~1500 chars -- l'escalier des longueurs (les seuils
    # accessibles sont ~1e5, ~2,7e7 puis ~1,7e12 chars) ne permet aucune
    # valeur intermediaire.
    base = (
        "Informal paraphrase (not strict Tarski language), developed per Sheydvasser "
        "(The Godel Number of a Non-Trivial Sentence, 04/07/2026). "
        "Language of Tarski: equality, betweenness B3(x, y, z) read as 'y lies between "
        "x and z, possibly at an endpoint', and congruence Cong(x, y, z, w) read as "
        "'segment xy has the same length as segment zw'. There is no distance function "
        "and no angle predicate in the bare language: everything is expressed through "
        "B3 and Cong, the two geometric primitives of Tarski's axiom system (1959). "
        "Axioms invoked upstream: reflexivity of congruence, Cong(x, y, y, x); "
        "transitivity of congruence; identity of segments; segment construction; "
        "the outer Pasch axiom; and the Euclidean axiom handling parallels. "
        "Right angle (Tarski-Gupta definition, by reflection): angle BAC is right "
        "when C has a mirror image C' through point A, that is B3(C, A, C') with "
        "Cong(A, C, A, C'), such that C' lies on the ray of B; perpendicularity of "
        "AC and BC is then expressed by B3 and Cong alone, without any appeal to "
        "angles or distances. "
        "Theorem (Pythagoras, self-referential encoding v5): for any points A, B, C "
        "such that B3(A, C, B) holds and AC is perpendicular to BC in the sense of "
        "the Tarski-Gupta reflection definition above, the squared length of AB "
        "equals the sum of the squared lengths of AC and BC, the squaring and the "
        "sum being themselves paraphrased through iterated congruences. "
        "Encoded statement: <@> "
        "Note: <@> refers to the Godel code of THIS very sentence, obtained by "
        "substituting the sentence for its own placeholder -- the diagonal lemma "
        "of Godel guarantees that such a self-referential encoding exists, and "
        "Sheydvasser's article carries the analogous computation through, showing "
        "that the Godel number of the plain Pythagoras sentence already exceeds "
        "10^212077."
    )
    s = base
    n_iter = 4  # 4 iterations -> 256 @ remplaces, ~1,21e8 chars (mesure)
    for _ in range(n_iter):
        s = s.replace("@", repr(s))
    return s


def godel_number(s: str, n_primes: int | None = None) -> int:
    """Nombre de Gödel d'une chaîne sur alphabet ASCII.

    N(s) = Π_{i=0}^{len(s)-1}  p_i ^ (ord(s[i]) + 1)

    Le +1 evite l'exposant 0 (qui ferait disparaitre le facteur premier).
    Les premiers sont pre-calcules (_PRIMES_10K en fournit 1229). Pour des
    chaînes plus longues, il faut etendre le crible -- pour la version 5
    (longueur ~1,2e8), le crible serait de plusieurs GB : la fonction
    renvoie alors la sentinelle -1, et les bornes vivent dans
    godel_number_log10_bounds.
    """
    if n_primes is None:
        n_primes = len(_PRIMES_10K)
    if len(s) > n_primes:
        # Trop long pour un calcul exact -- sentinelle.
        return -1  # voir godel_number_log10 et godel_number_log10_bounds
    prod = 1
    for i, c in enumerate(s):
        prod *= _PRIMES_10K[i] ** (ord(c) + 1)
    return prod


def godel_number_log10(s: str) -> float:
    """log10 du nombre de Gödel, robuste aux chaînes très longues.

    log10(N) = Σ_{i=0}^{len(s)-1}  (ord(s[i]) + 1) * log10(p_i)

    Garantit que `_PRIMES_10K` contient au moins `len(s)` premiers avant la
    somme. L'extension utilise un criblage complet jusqu'a une borne derivee
    du PNT (pi(x) ~ x / ln x) -- suffisant pour ne pas tronquer la somme sur
    des chaines de ~10^6 caracteres.
    """
    needed = len(s)
    if len(_PRIMES_10K) < needed:
        # Borne : pi(x) >= n pour x >= n * (ln n + ln ln n) (Rosser + Schoenfeld).
        # On prend une marge +100 pour absorber les fluctuations.
        if needed < 6:
            bound = 15
        else:
            bound = int(needed * (math.log(needed) + math.log(math.log(needed)))) + 100
        _PRIMES_10K.clear()
        _PRIMES_10K.extend(_is_prime_stream(bound))
    return sum((ord(c) + 1) * log10(p) for i, (c, p) in enumerate(zip(s, _PRIMES_10K)))


def godel_number_log10_bounds(s: str) -> tuple[float, float]:
    """Bornes exactes de log10(N) SANS crible, robustes aux chaines enormes.

    log10(N) = Σ_{i=0}^{len(s)-1}  (ord(s[i]) + 1) * log10(p_i)

    Borne inferieure : p_i >= 2 pour tout i, donc log10(N) >= S * log10(2)
    avec S = Σ (ord(s[i]) + 1). Borne superieure : Rosser-Schoenfeld,
    p_n < n * (ln n + ln ln n) pour n >= 6 (la meme borne que celle utilisee
    par godel_number_log10 pour dimensionner son crible). Pour la version 5
    (~1,2e8 chars), le calcul exact exigerait les 1,2e8 premiers nombres
    premiers (crible de plusieurs GB) : ces bornes O(n) sans memoire sont la
    verification independante du meme ordre de grandeur.
    """
    total = sum(ord(c) + 1 for c in s)
    n = len(s)
    if n < 6:
        p_max_log10 = log10(15)
    else:
        p_max = n * (math.log(n) + math.log(math.log(n)))
        p_max_log10 = log10(p_max)
    return total * log10(2), total * p_max_log10



# ---------------------------------------------------------------------------
# Numerotation symbolique -- rejeu calcule de l'article (#19333)
#
# Le volet F.1 de #19333 (#20703) rejoue la **paraphrase ASCII** de l'article.
# Il ne rejoue pas la numerotation **symbolique** -- celle que l'article donne
# dans sa section sur le calcul, ou la formule stricte de Tarski est numerotee
# symbole par symbole :
#
#     g("(") = 3    g(")") = 5    g(",") = 7
#     g(neg) = 9    g(conj) = 11  g(impl) = 13
#     g(forall) = 15   g(exists) = 17
#     g(x_k) = 15 + 4k
#     g(A^n_k) = 1 + 4 * 2^n * 3^k
#
# et l'expression s_1 ... s_r est numerotee par
#
#     g(s_1 ... s_r) = 2^{g(s_1)} * 3^{g(s_2)} * ... * p_r^{g(s_r)}
#
# (p_r = r-ieme nombre premier).
#
# Ce que la section ajoute :
#
# 1. la table de codage et son **inverse** (decodage par le reste modulo 4) ;
# 2. la reconstruction de la formule stricte -- les 5 variables universelles
#    i, j, a, b, c, le temoin d de l'antecedent et les 37 temoins du
#    consequent, renommes x_1 ... x_43 "simplement dans l'ordre ou ils
#    apparaissent" ;
# 3. le nombre de Godel **exact**, son nombre de chiffres exact (sans
#    conversion en chaine), ses premiers et derniers chiffres ;
# 4. les **deux conventions de parenthesage** de la conjonction (plate et
#    binaire), et la position du seuil annonce par l'article (10^212077)
#    entre les deux ;
# 5. la convention **"article"**, qui rejoue la figure finale : le
#    parenthesage et l'ordre des blocs de cette figure, et dont le nombre
#    reproduit **les 993 facteurs** affiches par l'article.
#
# Ce que les deux premieres conventions ne disent pas : l'article ne donne
# la formule finale que par une **image**. La reconstruction "plate" rejoue
# donc le fragment textuel (le prefixe "(forall x_1)...(forall x_5)(((" et
# l'ordre des atomes) -- les deux conventions couvrent le parametre libre
# qui subsiste, l'imbrication des parentheses de la conjonction. La
# convention "article" leve ce parametre : elle lit la figure.
# ---------------------------------------------------------------------------

# --- Table de codage de l'article ------------------------------------------

_G_PONCTUATION = {"(": 3, ")": 5, ",": 7}
_G_CONNECTEURS = {"¬": 9, "∧": 11, "⇒": 13, "∀": 15, "∃": 17}
_G_PONCTUATION_INV = {code: car for car, code in _G_PONCTUATION.items()}
_G_CONNECTEURS_INV = {code: car for car, code in _G_CONNECTEURS.items()}

PARENTHESE_OUVRANTE = ("ponctuation", "(")
PARENTHESE_FERMANTE = ("ponctuation", ")")
VIRGULE = ("ponctuation", ",")
NEGATION = ("connecteur", "¬")
CONJONCTION = ("connecteur", "∧")
IMPLICATION = ("connecteur", "⇒")
QUANTIFICATEUR_UNIVERSEL = ("connecteur", "∀")
QUANTIFICATEUR_EXISTENTIEL = ("connecteur", "∃")

# Predicats standardises de l'article : B3 -> A^3_1, C4 -> A^4_2, = -> A^2_3.
# Le couple porte (arite, indice) ; le code vaut 1 + 4 * 2^arite * 3^indice.
EGALITE = ("predicat", 2, 3)
ENTRE = ("predicat", 3, 1)
CONGRUENCE = ("predicat", 4, 2)

# Seuil annonce par l'article : le nombre de Godel de la formule stricte
# depasse 10^212077.
SEUIL_ARTICLE = 212077

# Mesure de reference (rejeu du 2026-12-06, ce module). Toute modification
# des constructeurs ci-dessous qui deplace l'une de ces valeurs est une
# regression du rejeu, pas une amelioration.
MESURE_REFERENCE = {
    "plat": {
        "symboles": 991,
        "chiffres": 211839,
        "tete": "133132841490",
        "queue": "404296875000",
    },
    "binaire": {
        "symboles": 1149,
        "chiffres": 216295,
        "tete": "177947115514",
        "queue": "876953125000",
    },
    "article": {
        "symboles": 993,
        "chiffres": 212078,
        "tete": "225561193503",
        "queue": "048828125000",
    },
}

# Variables de la formule, dans l'ordre de la quantificacion de l'article :
# les 5 universelles, le temoin d de l'antecedent, puis les 37 temoins du
# consequent. Les noms a primes de l'article sont ici ecrits sans prime
# (u1 = u', u2 = u'', r1p = r'1, ...) ; la correspondance est dans le
# commentaire de _VARIABLES.
_VARIABLES = (
    "i", "j", "a", "b", "c", "d",
    "u", "u1", "u2", "v", "v2", "w", "w3", "w4", "x", "x4", "y", "y5", "y6",
    "z", "z6", "t",
    "r1", "r1p", "s1", "s1p",
    "r2", "r2p", "s2", "s2p",
    "r3", "r3p", "s3", "s3p",
    "a2", "a5", "a6", "b3", "b4", "b6", "c1", "c2", "c4",
)

# x_1 ... x_43 : le rang de premiere apparition, comme dans l'article.
_INDEX = {nom: rang for rang, nom in enumerate(_VARIABLES, start=1)}

_UNIVERSELLES = ("i", "j", "a", "b", "c")
_EXISTENTIELS = _VARIABLES[6:]

# Les six angles du triangle, avec leurs points primés :
# (a, b, c, x, y, z, a', c', x', z').
_SIX_ANGLES = (
    ("u", "v", "r1", "c", "a", "s1", "u1", "r1p", "c1", "s1p"),
    ("v", "r1", "u", "a", "s1", "c", "v2", "u2", "a2", "c2"),
    ("w", "x", "r2", "b", "c", "s2", "w3", "r2p", "b3", "s2p"),
    ("x", "r2", "w", "c", "s2", "b", "x4", "w4", "c4", "b4"),
    ("y", "z", "r3", "a", "b", "s3", "y5", "r3p", "a5", "s3p"),
    ("z", "r3", "y", "b", "s3", "a", "z6", "y6", "b6", "a6"),
)

# Les inegalites des six angles, dans l'ordre et avec l'orientation exacte de
# la figure finale de l'article (24 atomes). L'orientation generique
# `_angle_inegalites` donne neg(z, y) pour la quatrieme inegalite de chaque
# angle ; la figure ecrit neg(b, s3) pour celle de l'angle 4 -- le predicat
# d'egalite est symetrique, la formule est equivalente, le nombre de Godel
# non.
_INEGALITES_ARTICLE = (
    (("u", "v"), ("r1", "v"), ("c", "a"), ("s1", "a")),
    (("v", "r1"), ("u", "r1"), ("a", "s1"), ("c", "s1")),
    (("w", "x"), ("r2", "x"), ("b", "c"), ("s2", "c")),
    (("x", "r2"), ("w", "r2"), ("c", "s2"), ("b", "s2")),
    (("y", "z"), ("r3", "z"), ("a", "b"), ("b", "s3")),
    (("z", "r3"), ("y", "r3"), ("b", "s3"), ("a", "s3")),
)


def code_symbole(symbole) -> int:
    """Code de Godel d'un symbole, selon la table de l'article.

    Les symboles sont des tuples :
    ``("ponctuation", car)``, ``("connecteur", car)``, ``("variable", rang)``,
    ``("predicat", arite, indice)``.
    """
    categorie = symbole[0]
    if categorie == "ponctuation":
        return _G_PONCTUATION[symbole[1]]
    if categorie == "connecteur":
        return _G_CONNECTEURS[symbole[1]]
    if categorie == "variable":
        return 15 + 4 * symbole[1]
    if categorie == "predicat":
        arite, indice = symbole[1], symbole[2]
        return 1 + 4 * (2 ** arite) * (3 ** indice)
    raise ValueError(f"symbole inconnu : {symbole!r}")


def decode_symbole(code: int):
    """Symbole de code `code`, ou None si le code n'est pas dans la table.

    Regles de decodage de l'article :
      - code > 17 et code ≡ 3 (mod 4) -> variable x_k, avec k = (code - 15) / 4 ;
      - code > 17 et code ≡ 1 (mod 4) -> predicat A^n_k, avec
        (code - 1) / 4 = 2^n * 3^k (puissance de 2 = arite, puissance de 3 =
        indice).
    Les codes 3, 5, 7, 9, 11, 13, 15, 17 sont ceux de la ponctuation et des
    connecteurs ; ils sont lus par la table, pas par les regles de decodage.
    """
    if code in _G_PONCTUATION_INV:
        return ("ponctuation", _G_PONCTUATION_INV[code])
    if code in _G_CONNECTEURS_INV:
        return ("connecteur", _G_CONNECTEURS_INV[code])
    if code > 17 and code % 4 == 3:
        return ("variable", (code - 15) // 4)
    if code > 17 and code % 4 == 1:
        reste = (code - 1) // 4
        arite = 0
        while reste % 2 == 0:
            reste //= 2
            arite += 1
        indice = 0
        while reste % 3 == 0:
            reste //= 3
            indice += 1
        if reste != 1:
            return None
        return ("predicat", arite, indice)
    return None


def symbole_texte(symbole, ascii: bool = False) -> str:
    """Texte d'un symbole ; `ascii=True` donne la variante sans caractere accent."""
    categorie = symbole[0]
    if categorie == "ponctuation":
        return symbole[1]
    if categorie == "connecteur":
        if ascii:
            return {"¬": "~", "∧": "&", "⇒": "->", "∀": "forall ", "∃": "exists "}[symbole[1]]
        return symbole[1]
    if categorie == "variable":
        return f"x_{symbole[1]}"
    if categorie == "predicat":
        # L'article ecrit A_indice^arite (A_3^2 pour l'egalite) ; l'organe
        # garde cette typographie pour que le fragment de l'article et le
        # rejeu soit comparables caractere par caractere.
        return f"A_{symbole[2]}^{symbole[1]}"
    raise ValueError(f"symbole inconnu : {symbole!r}")


def texte_formule(symboles, ascii: bool = False) -> str:
    """Texte de l'expression, dans la notation de l'article (sans espaces)."""
    return "".join(symbole_texte(symbole, ascii=ascii) for symbole in symboles)


# Motif de lecture d'une formule ecrite dans la typographie de l'article.
# Deux formes sont acceptees pour les variables et les predicats :
#   - la typographie de la figure  : x1, A^2_3 ;
#   - la typographie du rejeu       : x_1, A_3^2.
_MOTIF_FORMULE = re.compile(
    r"A(?:\^(\d+)_(\d+)|_(\d+)\^(\d+))|x_?(\d+)|[(),∀∃∧⇒¬]"
)


def symboles_depuis_texte(texte: str) -> list:
    """Symboles d'une formule ecrite dans la typographie de l'article.

    Accepte les deux formes rencontrees : `x1` et `A^2_3` (figure de
    l'article), `x_1` et `A_3^2` (rejeu). Le predicat est lu dans l'ordre
    (arite, indice) -- l'article ecrit A_indice^arite dans son texte, et
    A^arite_indice dans sa figure ; les deux se ramènent au meme couple.

    C'est cette fonction qui permet de comparer le rejeu a la figure de
    l'article symbole par symbole, sans passer par une comparaison de
    chaines.
    """
    symboles: list = []
    position = 0
    while position < len(texte):
        trouve = _MOTIF_FORMULE.match(texte, position)
        if not trouve:
            extrait = texte[position:position + 20]
            raise ValueError(
                f"caractere inattendu a la position {position} : {extrait!r}"
            )
        arite, indice, indice2, arite2, variable = trouve.groups()
        if arite is not None:
            symboles.append(("predicat", int(arite), int(indice)))
        elif indice2 is not None:
            symboles.append(("predicat", int(arite2), int(indice2)))
        elif variable is not None:
            symboles.append(("variable", int(variable)))
        elif trouve.group(0) in "(,)":
            symboles.append(("ponctuation", trouve.group(0)))
        else:
            symboles.append(("connecteur", trouve.group(0)))
        position = trouve.end()
    return symboles


def _atome(predicat, variables) -> list:
    """A^n_k(x_1, ..., x_m) -- predicat applique a ses arguments."""
    atome = [predicat, PARENTHESE_OUVRANTE]
    for indice, variable in enumerate(variables):
        if indice:
            atome.append(VIRGULE)
        atome.append(("variable", _INDEX[variable]))
    atome.append(PARENTHESE_FERMANTE)
    return atome


def _atome_neg(predicat, variables) -> list:
    """Negation d'un atome : (neg A^n_k(...))."""
    return (
        [PARENTHESE_OUVRANTE, NEGATION]
        + _atome(predicat, variables)
        + [PARENTHESE_FERMANTE]
    )


def _conjonction(membres, convention: str = "plat") -> list:
    """Conjonction de `membres` (liste de listes de symboles).

    Deux conventions, parce que l'article ne dit pas comment la conjonction
    est parenthesee :

    - ``"plat"`` : m1 ∧ m2 ∧ m3 ... -- les connecteurs sont poses a plat ;
    - ``"binaire"`` : m1 ∧ (m2 ∧ (m3 ∧ ...)) -- arbre binaire complet a droite.
    """
    if convention == "plat":
        sortie: list = []
        for indice, membre in enumerate(membres):
            if indice:
                sortie.append(CONJONCTION)
            sortie.extend(membre)
        return sortie
    if convention == "binaire":
        if len(membres) == 1:
            return list(membres[0])
        return (
            list(membres[0])
            + [CONJONCTION, PARENTHESE_OUVRANTE]
            + _conjonction(membres[1:], convention)
            + [PARENTHESE_FERMANTE]
        )
    raise ValueError(f"convention inconnue : {convention!r}")


def _quantifie(quantificateur, variables, portee) -> list:
    """(Q x_1)(Q x_2)... portee -- quantificateur et sa variable sont deux symboles."""
    sortie: list = []
    for variable in variables:
        sortie.append(PARENTHESE_OUVRANTE)
        sortie.append(quantificateur)
        sortie.append(("variable", _INDEX[variable]))
        sortie.append(PARENTHESE_FERMANTE)
    sortie.append(PARENTHESE_OUVRANTE)
    sortie.extend(portee)
    sortie.append(PARENTHESE_FERMANTE)
    return sortie


def _angle_congruence(angles) -> list:
    """Decomposition d'un angle en 4 atomes d'entre et 3 de congruence."""
    a, b, c, x, y, z, a_p, c_p, x_p, z_p = angles
    return [
        _atome(ENTRE, [a_p, a, b]),
        _atome(ENTRE, [c_p, c, b]),
        _atome(ENTRE, [x_p, x, y]),
        _atome(ENTRE, [z_p, z, y]),
        _atome(CONGRUENCE, [a_p, b, x_p, y]),
        _atome(CONGRUENCE, [c_p, b, z_p, y]),
        _atome(CONGRUENCE, [a_p, c_p, x_p, z_p]),
    ]


def _angle_inegalites(angles) -> list:
    """Les 4 inegalites d'un angle (les points sont distincts deux a deux)."""
    a, b, c, x, y, z = angles[:6]
    return [
        _atome_neg(EGALITE, [a, b]),
        _atome_neg(EGALITE, [c, b]),
        _atome_neg(EGALITE, [x, y]),
        _atome_neg(EGALITE, [z, y]),
    ]


def _corps_consequent_article() -> list:
    """Le consequent de l'article : les 81 atomes, dans l'ordre de la figure.

    L'ordre differe de celui de la convention "plat" sur deux points :

    - la figure enchaine les six blocs de decomposition des angles dans
      l'ordre des angles (0, 1, 2, 3, 4, 5), et les deux paires de
      congruences supplementaires -- `C(b, c, r2, x)`, `C(i, j, s2, c)` puis
      `C(a, b, r3, z)`, `C(i, j, s3, b)` -- precedent l'angle auquel elles
      se rapportent (l'angle 2, puis l'angle 4) ;
    - la figure ecrit la **quatrieme inegalite de l'angle 4** avec les
      arguments inverses, `neg(b, s3)` au lieu de `neg(s3, b)`. Le predicat
      d'egalite est symetrique : la formule est equivalente, mais le nombre
      de Godel n'est pas le meme -- le rejeu suit la figure.
    """
    corps: list = []
    for inegalites in _INEGALITES_ARTICLE:
        for gauche, droite in inegalites:
            corps.append(_atome_neg(EGALITE, [gauche, droite]))
    corps.extend(
        [
            _atome(ENTRE, ["y", "t", "z"]),
            _atome(CONGRUENCE, ["u", "v", "y", "t"]),
            _atome(CONGRUENCE, ["w", "x", "t", "z"]),
            _atome(CONGRUENCE, ["c", "a", "r1", "v"]),
            _atome(CONGRUENCE, ["i", "j", "s1", "a"]),
        ]
    )
    for index in range(len(_SIX_ANGLES)):
        if index == 2:
            corps.extend(
                [
                    _atome(CONGRUENCE, ["b", "c", "r2", "x"]),
                    _atome(CONGRUENCE, ["i", "j", "s2", "c"]),
                ]
            )
        if index == 4:
            corps.extend(
                [
                    _atome(CONGRUENCE, ["a", "b", "r3", "z"]),
                    _atome(CONGRUENCE, ["i", "j", "s3", "b"]),
                ]
            )
        corps.extend(_angle_congruence(_SIX_ANGLES[index]))
    return corps


def _pythagore_tarski_article() -> list:
    """La formule finale de l'article, dans le parenthesage de sa figure.

    Cinq ecarts avec la convention "plat", mesures sur la figure (993
    symboles contre 991 : quatre parentheses de plus, deux de moins) :

    1. l'antecedent est mis entre parentheses ;
    2. le bloc `(exists d)` est lui-meme mis entre parentheses ;
    3. la figure n'ouvre qu'une seule paire de parentheses autour de
       l'implication, celle du quantificateur universel, ou "plat" en ouvre
       deux ;
    4. les blocs de decomposition des angles suivent l'ordre des angles ;
    5. la quatrieme inegalite de l'angle 4 a ses arguments inverses.

    Les deux derniers ecarts portent sur le consequent et sont decrits dans
    `_corps_consequent_article`. Les atomes neges sont parentheses par
    `_atome_neg` ; les atomes positifs ne le sont pas.
    """
    bloc_d = _quantifie(
        QUANTIFICATEUR_EXISTENTIEL,
        ["d"],
        _conjonction(
            [
                _atome(ENTRE, ["d", "c", "b"]),
                _atome(CONGRUENCE, ["a", "b", "a", "d"]),
                _atome(CONGRUENCE, ["c", "b", "c", "d"]),
            ],
            "plat",
        ),
    )
    antecedent = [PARENTHESE_OUVRANTE] + _conjonction(
        [
            _atome_neg(EGALITE, ["i", "j"]),
            _atome_neg(EGALITE, ["a", "c"]),
            _atome_neg(EGALITE, ["b", "c"]),
            [PARENTHESE_OUVRANTE] + bloc_d + [PARENTHESE_FERMANTE],
        ],
        "plat",
    ) + [PARENTHESE_FERMANTE]
    consequent = _quantifie(
        QUANTIFICATEUR_EXISTENTIEL,
        list(_EXISTENTIELS),
        _conjonction(_corps_consequent_article(), "plat"),
    )
    # La figure n'a qu'une seule paire de parentheses autour de
    # l'implication : elle est ouverte par le quantificateur universel.
    implication = antecedent + [IMPLICATION] + consequent
    return _quantifie(QUANTIFICATEUR_UNIVERSEL, list(_UNIVERSELLES), implication)


def pythagore_tarski_symboles(convention: str = "plat") -> list:
    """La formule stricte de Tarski (5e version de l'article), en symboles.

    Reconstruction de la formule que l'article presente comme "Pythagorean
    Theorem, final version" : 5 variables universelles (i, j, a, b, c), un
    antecedent sur le triangle (i, j) et le temoin d de l'angle droit, puis un
    consequent existentiel de 37 temoins -- les 24 inegalites des six angles,
    les 5 atomes de liaison, et la decomposition des six angles en entre et
    congruence.

    L'ordre des atomes suit celui de l'article ; les inegalites en
    `b ≠ s3` apparaissent deux fois dans l'article, et sont donc reproduites
    deux fois.

    Trois conventions de mise en forme :

    - ``"plat"`` : la conjonction est posee a plat (reconstruction du
      fragment textuel de l'article) ;
    - ``"binaire"`` : la conjonction est un arbre binaire complet a droite ;
    - ``"article"`` : le parenthesage et l'ordre des blocs de la **figure**
      finale de l'article (voir `_pythagore_tarski_article`).
    """
    if convention == "article":
        return _pythagore_tarski_article()
    antecedent = _conjonction(
        [
            _atome_neg(EGALITE, ["i", "j"]),
            _atome_neg(EGALITE, ["a", "c"]),
            _atome_neg(EGALITE, ["b", "c"]),
            _quantifie(
                QUANTIFICATEUR_EXISTENTIEL,
                ["d"],
                _conjonction(
                    [
                        _atome(ENTRE, ["d", "c", "b"]),
                        _atome(CONGRUENCE, ["a", "b", "a", "d"]),
                        _atome(CONGRUENCE, ["c", "b", "c", "d"]),
                    ],
                    convention,
                ),
            ),
        ],
        convention,
    )

    corps: list = []
    for angles in _SIX_ANGLES:
        corps.extend(_angle_inegalites(angles))
    corps.extend(
        [
            _atome(ENTRE, ["y", "t", "z"]),
            _atome(CONGRUENCE, ["u", "v", "y", "t"]),
            _atome(CONGRUENCE, ["w", "x", "t", "z"]),
            _atome(CONGRUENCE, ["c", "a", "r1", "v"]),
            _atome(CONGRUENCE, ["i", "j", "s1", "a"]),
        ]
    )
    corps.extend(_angle_congruence(_SIX_ANGLES[0]))
    corps.extend(
        [_atome(CONGRUENCE, ["b", "c", "r2", "x"]), _atome(CONGRUENCE, ["i", "j", "s2", "c"])]
    )
    corps.extend(_angle_congruence(_SIX_ANGLES[2]))
    corps.extend(
        [_atome(CONGRUENCE, ["a", "b", "r3", "z"]), _atome(CONGRUENCE, ["i", "j", "s3", "b"])]
    )
    corps.extend(_angle_congruence(_SIX_ANGLES[4]))
    for premier in (1, 3, 5):
        corps.extend(_angle_congruence(_SIX_ANGLES[premier]))

    consequent = _quantifie(
        QUANTIFICATEUR_EXISTENTIEL, list(_EXISTENTIELS), _conjonction(corps, convention)
    )
    implication = (
        [PARENTHESE_OUVRANTE]
        + antecedent
        + [IMPLICATION]
        + consequent
        + [PARENTHESE_FERMANTE]
    )
    return _quantifie(QUANTIFICATEUR_UNIVERSEL, list(_UNIVERSELLES), implication)


def _premiers_suffisants(nombre: int) -> list:
    """Les `nombre` premiers nombres premiers (table interne du module)."""
    if len(_PRIMES_10K) >= nombre:
        return _PRIMES_10K[:nombre]
    # Borne de Rosser-Schoenfeld, comme dans godel_number_log10.
    if nombre < 6:
        borne = 15
    else:
        borne = int(nombre * (math.log(nombre) + math.log(math.log(nombre)))) + 100
    _PRIMES_10K.clear()
    _PRIMES_10K.extend(_is_prime_stream(borne))
    return _PRIMES_10K[:nombre]


def nombre_godel_symbolique(symboles) -> int:
    """Nombre de Godel d'une expression symbolique.

    g(s_1 ... s_r) = Π_{r} p_r^{g(s_r)}, p_r = r-ieme nombre premier.
    Le produit est fait par arbre equilibre : le resultat fait ~700 000 bits,
    et un produit cumulatif multiplierait a chaque pas un grand entier par un
    petit -- l'arbre garde les intermediaires de taille comparee.
    """
    premiers = _premiers_suffisants(len(symboles))
    facteurs = [
        premier ** code_symbole(symbole)
        for premier, symbole in zip(premiers, symboles)
    ]
    return _produit_arbre(facteurs)


def _produit_arbre(facteurs) -> int:
    """Produit des facteurs par arbre equilibre (divise la taille des intermediaires)."""
    if len(facteurs) == 1:
        return facteurs[0]
    milieu = len(facteurs) // 2
    return _produit_arbre(facteurs[:milieu]) * _produit_arbre(facteurs[milieu:])


def nombre_chiffres(nombre: int) -> int:
    """Nombre de chiffres exact d'un entier positif, sans passer par `str()`.

    `str()` d'un entier de 211 839 chiffres est quadratique et interdit par
    la limite de conversion de CPython 3.11+ ; `Decimal(nombre).adjusted()`
    donne le meme resultat en temps lineaire.
    """
    if nombre <= 0:
        raise ValueError("le nombre doit etre strictement positif")
    return decimal.Decimal(nombre).adjusted() + 1


def log10_nombre_godel(symboles) -> float:
    """log10 du nombre de Godel, par somme des termes (methode independiente).

    log10(N) = Σ_r g(s_r) * log10(p_r). La somme utilise `fsum`, qui est
    exacte au dernier bit : le resultat est donc un temoin independant du
    nombre de chiffres calcule par `nombre_chiffres`.
    """
    premiers = _premiers_suffisants(len(symboles))
    return math.fsum(
        code_symbole(symbole) * log10(premier)
        for symbole, premier in zip(symboles, premiers)
    )


def chiffres_extremes(nombre: int, k: int = 12):
    """Premiers et derniers `k` chiffres d'un entier positif.

    La tete est lue par `Decimal` en precision `k` avec arrondi vers le bas
    (aucune conversion en chaine de l'entier complet) ; la queue par le
    reste modulo 10^k.
    """
    total = nombre_chiffres(nombre)
    queue = nombre % (10 ** k)
    with decimal.localcontext() as contexte:
        contexte.prec = k
        contexte.rounding = decimal.ROUND_DOWN
        approximation = +decimal.Decimal(nombre)
    tete = format(approximation, "f").split(".")[0][:k]
    if len(tete) < k:
        tete = tete.rjust(k, "0")
    return tete, f"{queue:0{k}d}"


def decode_nombre(nombre: int) -> list:
    """Retrouve la suite des symboles depuis le nombre de Godel.

    Le nombre de Godel d'une expression est le produit des puissances des
    premiers nombres premiers -- la factorisation le rend reversible. Les
    exposants sont extraits par divisions successives (la valuation
    p-adique), ce qui evite toute recherche d'exposant par modulos sur un
    entier de 700 000 bits.
    """
    if nombre < 2 or nombre % 2:
        raise ValueError("un nombre de Godel est pair et >= 2")
    premiers = _premiers_suffisants(len(_PRIMES_10K))
    reste = nombre
    symboles: list = []
    rang = 0
    while reste > 1:
        if rang >= len(premiers):
            raise ValueError("table de nombres premiers insuffisante")
        premier = premiers[rang]
        if reste % premier:
            raise ValueError(
                f"ce nombre n'est pas un nombre de Godel : {premier} ne divise pas le reste"
            )
        exposant = 0
        while reste % premier == 0:
            reste //= premier
            exposant += 1
        symbole = decode_symbole(exposant)
        if symbole is None:
            raise ValueError(f"exposant {exposant} : symbole hors de la table")
        symboles.append(symbole)
        rang += 1
    return symboles


def depasse_seuil_article(nombre: int) -> bool:
    """Vrai si le nombre depasse 10^212077, le seuil annonce par l'article."""
    return nombre_chiffres(nombre) > SEUIL_ARTICLE


def mesure_pythagore_symbolique(convention: str = "plat") -> dict:
    """Mesure complete du rejeu symbolique pour une convention de parenthesage.

    Renvoie le nombre de symboles, le nombre de chiffres, log10, les
    premiers et derniers chiffres, et la position du seuil de l'article.
    """
    symboles = pythagore_tarski_symboles(convention)
    nombre = nombre_godel_symbolique(symboles)
    tete, queue = chiffres_extremes(nombre)
    return {
        "convention": convention,
        "symboles": len(symboles),
        "chiffres": nombre_chiffres(nombre),
        "log10": log10_nombre_godel(symboles),
        "tete": tete,
        "queue": queue,
        "depasse_10_212077": depasse_seuil_article(nombre),
        "nombre": nombre,
    }


if __name__ == "__main__":
    for v in range(1, 6):
        s = godel_pythagore(v)
        if v <= 4:
            n_digits_est = godel_number_log10(s)
            print(f"version {v}: len(s) = {len(s):>12,}  log10(N) ~ {n_digits_est:.3e}")
        else:
            lo, hi = godel_number_log10_bounds(s)
            print(f"version {v}: len(s) = {len(s):>12,}  len(repr(s)) = {len(repr(s)):,}")
            print(f"           log10(N) dans [{lo:.3e}, {hi:.3e}] (bornes Rosser-Schoenfeld)")
    # --- rejeu symbolique : la formule stricte, numerotee symbole par symbole
    for convention in ("plat", "binaire", "article"):
        mesure = mesure_pythagore_symbolique(convention)
        print(
            f"symbolique [{mesure['convention']}] : symboles = {mesure['symboles']}, "
            f"chiffres = {mesure['chiffres']}, log10 = {mesure['log10']:.3f}, "
            f"tete {mesure['tete']}..., queue ...{mesure['queue']}, "
            f"depasse 10^{SEUIL_ARTICLE} : {mesure['depasse_10_212077']}"
        )
