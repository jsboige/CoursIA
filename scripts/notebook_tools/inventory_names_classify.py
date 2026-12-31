#!/usr/bin/env python3
"""La couche de CLASSIFICATION des noms de carnets (#26364, T7).

`scripts/notebook_tools/inventory_notebook_names.py` (l'organe) parle à git,
au disque et à la sortie. Sa fonction `build_inventory` mêlangeait deux
choses : ce qui LIT (la liste des carnets, le contenu de chaque carnet, la
révision mesurée) et ce qui DÉCIDE (la classe d'un carnet, la raison qui la
fonde, son index, son zéro-pad, la famille de son noyau).

Ce module est la moitié qui DÉCIDE. Il ne parle à PERSONNE : ni réseau, ni
disque, ni horloge, ni git, ni journal -- un test le vérifie sur son ARBRE
SYNTAXTIQUE (`scripts/tests/test_inventory_names_classify.py`). Il reçoit les
DONNÉES DÉJÀ LUES -- un chemin de carnet, un kernelspec lu, le fait que le
blob a été lu dans la révision mesurée -- et rend la CLASSIFICATION : la
classe, la raison qui la fonde, l'index, la famille, l'entrée d'inventaire.

Ce qui est décidé ici
---------------------
* la CLASSE d'un carnet : `conforme` / `rename_proposed` / `exception` /
  `ambigu`, et la RAISON qui la fonde (le code ASCII avant `:`) ;
* les EXCEPTIONS de chemin : plateforme, témoin du notebook-runner, vendored,
  externe -- jamais absorbées dans « non conforme » ;
* l'INDEX d'un nom : index en tête (multi-niveaux, lettre d'accrétion), index
  d'une série à préfixe (`SERIES_NUM_RE`), zéro-pad ou non ;
* le SUFFIXE de langue d'un nom ;
* la FAMILLE d'un noyau (la langue qu'il exécute) et le fait qu'un noyau
  soit connu de la table des familles ;
* la LECTURE d'un kernelspec dans les octets d'un carnet -- lecture pure : le
  contenu vient déjà lu de la révision mesurée, jamais du disque local ;
* l'ENTRÉE d'inventaire d'un carnet, et le compte par classe.

Le VOCABULAIRE (les classes, les tables de noyaux, les codes de raison) vit
ICI : l'organe l'import et le ré-expose sous ses noms historiques. Une seule
définition, jamais deux.

Un organe propose, il ne fait pas autorité : ce module ne rend AUCUN code de
sortie à la ligne de commande et ne parle à PERSONNE. L'organe garde la
lecture (git), l'écriture (JSON, sortie humaine) et les effets.

Le contrat est inchangé : mêmes classes, mêmes raisons, mêmes index, même
nombre d'entrées, même ordre.
"""
from __future__ import annotations

import json
import re

from scripts.notebook_tools.nommage.naming_canon import (
    LANG_SUFFIXES,
    SERIES_NUM_RE,
    index_key,
)

# ------------------------------------------------------------------ vocabulaire

# Classification finale -- chaque notebook est classifie dans exactement 1 case.
# La somme `conforme + rename_proposed + exception + ambigu = total`.
CLASSIF_CONFORME = "conforme"
CLASSIF_RENAME = "rename_proposed"
CLASSIF_EXCEPTION = "exception"
CLASSIF_AMBIGU = "ambigu"

# Code de raison (`<code>: <detail>`) admis par classe : la raison d'une
# entree dit la cause de SA classe, jamais une autre.
REASON_CODES = {
    CLASSIF_EXCEPTION: ("plateforme", "temoin", "vendored", "externe"),
    CLASSIF_CONFORME: ("base-implicite", "zero-pad", "nom-canonique"),
    CLASSIF_RENAME: ("sans-zero-pad",),
    CLASSIF_AMBIGU: ("noyau-absent", "noyau-non-lu", "noyau-non-verifie",
                     "noyau-inconnu", "suffixe-inconnu", "zero-pad-indecis"),
}

# Suffixes de plateformes / externes / vendored -- classes en `exception`
# (jamais absorbes silencieusement dans « non conforme »).
PLATFORM_HINTS = ("QuantConnect/projects",)
VENDORED_HINTS = (".lake/packages", "_peters", "foundry-lib", "Z3.Linq")
EXTERNAL_HINTS = ("docs/archive", "docs/ledgers", "jsboigeEPF", "jsboigeECE", "jsboigeEpita")
STUDENT_HINTS = ("jsboigeEPF/", "jsboigeECE/", "jsboigeEpita/")

# Temoins du notebook-runner Docker (`docker-configurations/notebook-runner/
# witness/`). Ces carnets temoignent d'un kernel, ils ne sont pas des
# carnets de cours : ils sortent du corpus pedagogique par une REGLE
# EXPLICITE (chemin), pas par deduction (absence de prefixe de nom).
# Mesure du 2026-11-28 (#29039) : 7 temoins, dont 3 classes `ambigu` par
# kernel inconnu (`.net-fsharp`, `.net-powershell`, `global-3.13`) -- ils
# etaient comptes dans le bucket du canon alors qu'ils sont hors corpus.
WITNESS_HINTS = ("docker-configurations/notebook-runner/witness/",)

# -------------------------------------------------------------- tables de noyaux

# Table des familles de noyaux (#29039, canon #5081).
#
# Un noyau porte une LANGUE (`metadata.language_info.name`, lue dans le
# carnet) : c'est elle que le suffixe de noyau du canon contraint
# (`-Python`, `-CSharp`, `-Lean`, `-Rust`). La table dit, pour chaque nom
# de noyau, a quelle FAMILLE il appartient. Le noyau est « connu » quand
# son nom y est ; un noyau lu et absent de la table reste « inconnu » et
# le carnet tombe en `ambigu` (controle negatif de #15488, conserve).
#
# Historique des ajouts, tous apres MESURE : la liste d'origine ignorait
# `.net-csharp` (245 carnets), `coursia-ml-training` (49) et `pyphi` (10,
# serie IIT) -- lus depuis les kernelspecs mais classes « kernel inconnu »
# (2026-10-29, #23175), alors que `nommage/naming_canon.py` les documentait deja
# comme kernels mesures du depot ; `coursia-py313` (prefixe, couvre le
# `-argu` publie dans kernels-runtime.md ; 2026-11-13, #5081) ; `rust`
# (2026-11-22, #23175 : 26 kernelspec `rust` poses par la vague de portage
# Python->Rust, 18 classes ambigus, l'entree padding-nommage du registre
# anti-entropie passait de 25 a 46 sur ce seul artefact d'instrument).
#
# 2026-11-28 (#29039) : la liste unique de prefixes devient DEUX tables.
# La mesure du corpus (`origin/main` 8c1391e8b7d, 2266 carnets, 39 noms
# de kernelspec distincts) dit que 16 noyaux d'environnement, publies dans
# le depot, manquaient a la table : 23 carnets au nom canonique etaient
# classes `ambigu` pour cette seule raison. Chaque ligne porte la SOURCE
# qui publie le nom -- la table ne s'elargit pas par sympathie, seulement
# par mesure publiee, et un test relit chaque source.
#
# 2026-12-08 (#30552) : `coursia-argumentanalysis`, env conda dedie,
# kernelspec pose par #31140 ; nom publie dans `docs/reference/kernels-runtime.md`.
#
# 2026-12-31 (#23175) : trois noyaux d'environnement, publies dans
# `docs/reference/kernels-runtime.md` et mesures `python` dans leur carnet
# porteur, entrent dans la table : `acestep`, `clipspy-31476`, `coursia-maf`.
# Sur l'arbre aligne ba710e8ce9, `ambigu` passe de 5 a 1.
#
# Familles canoniques : (prefixe, famille). Les langues du depot.
# `conda` est python : l'unique noyau `conda-torch` du corpus declare
# `language_info.name == python` (mesure du 2026-11-28).
KERNEL_FAMILY_PREFIXES = (
    ("python", "python"),
    ("dotnet-interactive", "csharp"),
    (".net-csharp", "csharp"),
    ("csharp", "csharp"),
    (".net-fsharp", "fsharp"),
    ("fsharp", "fsharp"),
    (".net-powershell", "powershell"),
    ("pwsh", "powershell"),
    ("lean", "lean"),
    ("rust", "rust"),
    ("ir", "r"),
    ("julia-", "julia"),
    ("javascript", "javascript"),
    ("java", "java"),
    ("typescript", "typescript"),
    ("sas", "sas"),
    ("sql", "sql"),
    ("soql", "soql"),
    ("xcube", "xcube"),
    ("xeus", "xeus"),
    ("conda", "python"),
)

# Noyaux d'environnement du corpus : (nom, famille, source publiee).
# Leur nom ne dit pas la langue (`gametheory-wsl`, `ict-py313`, ...) : la
# famille a ete MESUREE dans un carnet porteur (`language_info.name`), et
# le nom est PUBLIE dans le document cite. Deux noyaux sont publies par le
# seul catalogue genere (colonne `kernel`), sans rangee de version dans
# `kernels-runtime.md` : `basicpitch-t4` et `coursia-genai-audio`.
# `leandojo-v2` est un noyau PYTHON (mesure), bien que son nom commence
# par `lean` : le plus long prefixe gagne, il n'est plus range a tort
# dans la famille Lean.
KERNEL_LOCAL = (
    ("acestep", "python", "docs/reference/kernels-runtime.md"),
    ("arviz110", "python", "docs/reference/kernels-runtime.md"),
    ("basicpitch-t4", "python", "COURSE_CATALOG.generated.json"),
    ("clipspy-31476", "python", "docs/reference/kernels-runtime.md"),
    ("coursia-argumentanalysis", "python", "docs/reference/kernels-runtime.md"),
    ("coursia-drift", "python", "docs/reference/kernels-runtime.md"),
    ("coursia-genai-audio", "python", "COURSE_CATALOG.generated.json"),
    ("coursia-maf", "python", "docs/reference/kernels-runtime.md"),
    ("coursia-ml-training", "python", "docs/reference/kernels-runtime.md"),
    ("coursia-py313", "python", "docs/reference/kernels-runtime.md"),
    ("dia-tts", "python", "docs/reference/kernels-runtime.md"),
    ("difflogic-sl12", "python", "docs/reference/kernels-runtime.md"),
    ("gametheory-wsl", "python", "docs/reference/kernels-runtime.md"),
    ("global-3.13", "python", "docs/reference/kernels-runtime.md"),
    ("gsplat310", "python", "docs/reference/kernels-runtime.md"),
    ("ict-py313", "python", "docs/reference/kernels-runtime.md"),
    ("leandojo-v2", "python", "MyIA.AI.Notebooks/SymbolicAI/Lean/README.md"),
    ("mert2-gpu", "python", "docs/reference/kernels-runtime.md"),
    ("ml313-cuda", "python", "docs/reference/kernels-runtime.md"),
    ("pipecat-kokoro", "python", "docs/reference/kernels-runtime.md"),
    ("py310-gpu", "python", "docs/reference/launch-buttons.md"),
    ("py311-po2028", "python", "docs/reference/kernels-runtime.md"),
    ("pyphi", "python", "docs/reference/kernels-runtime.md"),
    ("rvc-wsl", "python", "docs/reference/kernels-runtime.md"),
    ("sheetsage2-gpu", "python", "docs/reference/kernels-runtime.md"),
    ("smartcontracts", "python", "docs/reference/kernels-runtime.md"),
)

# Table de recherche : prefixes les plus longs d'abord -- le PREMIER match
# gagne, donc `javascript` l'emporte sur `java` et `leandojo-v2` sur `lean`.
KERNEL_FAMILIES = tuple(sorted(
    list(KERNEL_FAMILY_PREFIXES) + [(n, f) for n, f, _ in KERNEL_LOCAL],
    key=lambda pf: -len(pf[0])))
#: source publiee de chaque noyau local declare : nom -> document.
KERNEL_SOURCES = {nom: source for nom, _famille, source in KERNEL_LOCAL}


# ------------------------------------------------------------------ lectures pures


def family(path: str) -> str:
    """Famille = segment juste apres `MyIA.AI.Notebooks/` (ex: `GenAI`).

    Les chemins hors `MyIA.AI.Notebooks/` recoivent la valeur `'<external>'`
    (QuantConnect/projects/, jsboigeEPF/, etc.).
    """
    parts = path.split("/")
    if len(parts) >= 3 and parts[0] == "MyIA.AI.Notebooks" and parts[1] != "":
        return parts[1]
    return "<external>"


def subseries(path: str) -> tuple[str, str]:
    """(famille, sous-serie) = 2 premiers segments apres `MyIA.AI.Notebooks/`.

    Pour `MyIA.AI.Notebooks/GenAI/Texte/Texte-01-OpenAI_Intro-Python.ipynb` :
        famille = `GenAI`, sous-serie = `Texte`.
    Pour les fichiers a la racine de la famille (`MyIA.AI.Notebooks/GenAI/x.ipynb`) :
        sous-serie = '' (racine de famille).
    """
    parts = path.split("/")
    if len(parts) >= 3 and parts[0] == "MyIA.AI.Notebooks" and parts[1] != "":
        famille = parts[1]
        sub = parts[2] if len(parts) >= 4 else ""
        return famille, sub
    return "<external>", ""


def kernel_family(kernel: str | None) -> str | None:
    """Famille d'un noyau -- la LANGUE qu'il execute -- ou `None` s'il est inconnu.

    Le nom est apparie par PLUS LONG prefixe de `KERNEL_FAMILIES` (familles
    canoniques + noyaux d'environnement declares), sans tenir compte de la
    casse. `None` dit « noyau lu et inconnu de la table » ou « noyau non
    lu » (`kernel` a `None`) : les deux se distinguent par la RAISON rendue
    par `classify_ex`, jamais par ce seul booleen.
    """
    if not kernel:
        return None
    low = kernel.lower().strip()
    for prefix, famille in KERNEL_FAMILIES:
        if low.startswith(prefix):
            return famille
    return None


def kernel_known(kernel: str | None) -> bool:
    """Un kernelspec est « connu » si sa famille est declaree dans la table
    (`python`, `lean`, `dotnet-interactive`, etc.). Retourne False pour None
    ou chaine vide. Prefixe-match et non equality stricte -- Lean 4 publie
    ses kernels sous `lean4`, `lean-4`, `lean` etc.
    """
    return kernel_family(kernel) is not None


def hint_of(path: str, hints: tuple[str, ...]) -> str:
    """Le premier indice d'une famille de chemins present dans `path`."""
    for hint in hints:
        if hint in path:
            return hint
    return ""


def suffix(stem: str) -> str:
    """Suffixe terminal d'un nom de notebook, ou '' si pas de suffixe de langue."""
    low = stem.lower()
    for suf in LANG_SUFFIXES:
        if low.endswith(suf):
            return suf
    return ""


def index_zero_padded(stem: str) -> bool | None:
    """Le stem commence-t-il par un idx deja zero-pade (0N_) ?

    Retourne :
      - True  si le stem commence par `0N_` (idx 0N deja canonique).
      - False si le stem commence par `N_` avec N=1..9 (a zero-pader).
      - None  si le stem n'a pas d'index en tete.

    `INDEX_RE` perd cette info (il rend `7` pour `07-Foo`
    ET pour `7-Foo`). On la recalcule ici a partir du stem brut, sans
    toucher au parseur partage du voisin (cf #15488 : « Le parseur doit
    partager sa grammaire avec les gardes de #5081 »).

    La LETTRE D'ACCRETION fait partie de l'index (`03b_`, `09e_`, `01b-`) :
    la tete reste zero-padee. L'ancien motif exigeait un separateur
    immediatement apres les chiffres et rendait donc `None` -- classe
    `ambigu` -- sur 14 carnets reels de `main` (`03b_Typed_Decisions_System1`,
    `09e_Production_Exploitation`, ...).
    Mesure du 2026-11-05 (#24678) : le bucket `ambigu` passe de 40 a 26,
    sans qu'un seul nom du depot change.

    Le lookahead est celui de `INDEX_RE` (#22059) : une lettre suivie d'un
    niveau numerique (`3D-04`, `3d-01`) est la queue d'un PREFIXE de serie,
    pas une lettre d'accretion -- sans lui, `3d-01` deviendrait « index nu
    non zero-pade », donc `rename_proposed` sur un nom correct.
    """
    m = re.match(r"^(0[1-9])(?:[a-z](?![.\-]\d)|(?=[._\-\s]))[._\-\s]", stem)
    if m:
        return True
    m = re.match(r"^([1-9])(?:[a-z](?![.\-]\d)|(?=[._\-\s]))[._\-\s]", stem)
    if m:
        return False
    return None


def accr_index(basename: str) -> tuple[str | None, bool | None]:
    """Index d'accretion d'un nom de serie a prefixe (`ChoixSocial-01b-…`).

    `SERIES_NUM_RE` (naming_canon) capture deja prefixe/number/lettre sans
    qu'`index_key` ne le voie (INDEX_RE est leading-digits-only). Pour un nom
    a prefixe PORTANT une lettre d'accretion, number+lettre EST l'index au
    sens de la grammaire d'accretion (notebook-accretion-numbering §1 :
    `01b` canonique, `1b` a renommer) -- le suffixe de noyau `-Lean` /
    `-Lean-Python` reste en derniere position et ne change rien ici.

    Sans lettre (`CSP-1-…`, `GameTheory-22-…`), le nom reste la base
    implicite de sa serie : (None, None), doctrine inchangee.

    Retourne (idx normalise, zero_padded) -- idx None hors cas acccretion.

    Mesure 2026-11-13 (#20316 review) : sur `origin/main`, 53 bases
    implicites sans lettre restent conformes, 160 noms pades (`02b`, `01b`)
    restent conformes, et 2 dettes reelles non pades (`SC-7b-…`,
    `SL-1b-…`) deviennent visibles `rename_proposed` -- c'est la convention
    appliquee, pas un effet de bord.
    """
    m = SERIES_NUM_RE.match(basename)
    if not m or not m.group("accr"):
        return None, None
    idx = "%d%s" % (int(m.group("num")), m.group("accr"))
    return idx, m.group("num").startswith("0")


def kernelspec_bytes(data: bytes | None) -> str | None:
    """Kernelspec lu dans les OCTETS d'un carnet -- aucun acces disque.

    Le contenu vient de l'objet git de la revision mesuree : la mesure ne
    depend donc pas du checkout local (#23623). Retourne None si le carnet
    n'a pas de kernelspec (rare mais vu sur archives) ou si le contenu n'est
    pas du JSON lisible.
    """
    if not data:
        return None
    try:
        nb = json.loads(data.decode("utf-8", errors="replace"))
    except ValueError:
        return None
    if not isinstance(nb, dict):
        return None
    spec = nb.get("metadata", {})
    if not isinstance(spec, dict):
        return None
    spec = spec.get("kernelspec", {})
    if not isinstance(spec, dict):
        return None
    name = spec.get("name") or spec.get("display_name")
    return name if isinstance(name, str) and name.strip() else None


# ----------------------------------------------------------------- la décision


def classify_ex(path: str, stem: str, idx: str | None, kernel: str | None,
                suffix: str, zero_padded: bool | None,
                kernel_lu: bool | None = None) -> tuple[str, str]:
    """`(classification, raison)` d'un notebook -- la raison nomme la cause.

    Chaque sortie porte la RAISON qui la fonde, en ASCII (la sortie humaine
    herite de la page de code locale). `kernel_lu` dit si le BLOB du carnet
    a ete lu dans la revision mesuree ; a `None`, il n'est pas connu.

    Les causes d'une entree `ambigu` sont distinctes, chacune nommee par son
    code (le mot avant `:`) :

      * `noyau-absent`      -- nom sans index, blob lu, mais le carnet n'a
                              pas de `metadata.kernelspec` (illisible ou
                              absent) ;
      * `noyau-non-lu`      -- nom sans index, blob non lu dans la revision ;
      * `noyau-non-verifie` -- nom sans index, lecture du blob non connue
                              (cas synthetique : `kernel_lu` a None) ;
      * `noyau-inconnu`     -- noyau LU, absent de la table des familles :
                              le signal « kernel inconnu » de #15488 ;
      * `suffixe-inconnu`   -- suffixe de langue non reconnu ET noyau inconnu
                              (garde defensive heritee : `suffix` ne rend
                              par construction qu'un suffixe reconnu, la
                              branche ne tire pas sur l'inventaire) ;
      * `zero-pad-indecis`  -- index a un chiffre dont le zero-pad ne se lit pas.

    La RAISON est ce qui rend la liste des `ambigu` lisible sans rouvrir
    chaque carnet (#29039 : « chacun nomme avec sa raison »).
    """
    # Exceptions d'abord (jamais absorbees dans « non conforme »).
    if any(h in path for h in PLATFORM_HINTS):
        return CLASSIF_EXCEPTION, "plateforme: chemin sous %s" % hint_of(
            path, PLATFORM_HINTS)
    if any(h in path for h in WITNESS_HINTS):
        return CLASSIF_EXCEPTION, (
            "temoin: carnet temoin du notebook-runner (%s), hors corpus "
            "pedagogique" % hint_of(path, WITNESS_HINTS).rstrip("/"))
    if any(h in path for h in VENDORED_HINTS):
        return CLASSIF_EXCEPTION, "vendored: chemin sous %s" % hint_of(
            path, VENDORED_HINTS)
    if any(h in path for h in EXTERNAL_HINTS):
        return CLASSIF_EXCEPTION, "externe: chemin sous %s" % hint_of(
            path, EXTERNAL_HINTS)
    famille = kernel_family(kernel)
    # Nom non parse : ambigu (sauf base implicite avec kernel connu LU).
    # Un suffixe de langue RECONNU n'exclut pas la conformite -- la docstring
    # du module dit « suffixe reconnu ou absent », et `suffix()` ne retourne
    # par construction qu'un suffixe reconnu ou "" : tout suffixe visible ici
    # est reconnu. L'ancien garde `not suffix` (suffixe ABSENT seulement)
    # classait 475 noms canoniques a prefixe de serie en ambigu (mesure
    # 2026-10-29, #23175 : `Complexity-02b-...-Python.ipynb`, kernel python3
    # connu, suffixe `-python` reconnu -- forme couverte par `nommage/naming_canon.py`).
    if idx is None:
        if kernel is not None and famille is not None:
            return (CLASSIF_CONFORME,
                    "base-implicite: pas d'index, noyau connu (%s)" % famille)
        if kernel is None:
            if kernel_lu is True:
                return (CLASSIF_AMBIGU,
                        "noyau-absent: nom sans index ; metadata.kernelspec "
                        "absent ou illisible dans le carnet (blob lu)")
            if kernel_lu is False:
                return (CLASSIF_AMBIGU,
                        "noyau-non-lu: nom sans index ; blob non lu dans la "
                        "revision mesuree")
            return (CLASSIF_AMBIGU,
                    "noyau-non-verifie: nom sans index ; noyau ni lu ni connu")
        return (CLASSIF_AMBIGU,
                "noyau-inconnu: nom sans index et noyau `%s` absent de la "
                "table des familles" % kernel)
    # Suffixe de langue non reconnu ET kernel LU inconnu = ambigu (le
    # suffixe seul ne suffit pas -- un suffixe non pair peut signaler une
    # langue single-rendering, ex `-Rust` pour un notebook Rust sans
    # twin Python/Csharp). c'est la conjonction
    # « suffixe inconnu ET kernel non confirme » qui pose question.
    if (suffix and suffix.lower() not in LANG_SUFFIXES
            and kernel is not None and famille is None):
        if not (path.startswith("MyIA.AI.Notebooks/QuantConnect/projects/")
                or "/Lean/" in path or "/lean/" in path):
            return (CLASSIF_AMBIGU,
                    "suffixe-inconnu: suffixe `%s` non reconnu et noyau `%s` "
                    "inconnu" % (suffix, kernel))
    # Idx a 1 chiffre : conforme si zero-pad, rename_proposed sinon.
    if re.fullmatch(r"[1-9][a-z]?", idx):
        if zero_padded is True:
            return (CLASSIF_CONFORME,
                    "zero-pad: index a un chiffre zero-pade (0%s)" % idx)
        if zero_padded is False:
            return (CLASSIF_RENAME,
                    "sans-zero-pad: index a un chiffre sans zero-pad (%s), "
                    "cible canonique 0%s" % (idx, idx))
        return (CLASSIF_AMBIGU,
                "zero-pad-indecis: index a un chiffre (%s) dont le zero-pad "
                "ne se lit pas" % idx)
    # Index multi-chiffres : conforme sauf kernel LU explicitement inconnu.
    if kernel is not None and famille is None:
        return (CLASSIF_AMBIGU,
                "noyau-inconnu: nom canonique, noyau `%s` absent de la table "
                "des familles" % kernel)
    if kernel is None:
        return (CLASSIF_CONFORME,
                "nom-canonique: index %s, noyau non verifie" % idx)
    return (CLASSIF_CONFORME,
            "nom-canonique: index %s, noyau connu (%s)" % (idx, famille))


def classify(path: str, stem: str, idx: str | None, kernel: str | None,
             suffix: str, zero_padded: bool | None) -> str:
    """Classification d'un notebook : conforme / rename_proposed / exception / ambigu.

    Rend la CLASSE seule ; la raison qui la fonde est rendue par
    `classify_ex` (meme arbre de decision).

    - `exception` : chemin plateforme / temoin / vendored / externe -- classe
      explicitement, jamais absorbee dans « non conforme ».
    - `ambigu` : nom non parse (hors base implicite) sans kernel connu LU,
      ou suffixe de langue non reconnu conjugue a un noyau inconnu.
    - `rename_proposed` : nom parse en index a 1 chiffre SANS zero-pad
      (`1_OpenAI_Intro`) -- convention `notebook-accretion-numbering.md §1` :
      le zero-pad `01_` est canonique.
    - `conforme` : nom canonique (zero-pad OU multi-chiffres OU base
      implicite), kernel verifie None (= non lu) ou connu, suffixe reconnu
      ou absent.

    kernel `None` = "non verifie sur disque" (chemin
    fictif ou I/O impossible) != kernel LU et explicitement hors liste
    connue. La classification reste au naming quand le kernel est None.
    """
    return classify_ex(path, stem, idx, kernel, suffix, zero_padded)[0]


def build_entries(paths: list[str], specs: dict[str, str | None],
                  lus: set[str]) -> tuple[dict[str, int], list[dict]]:
    """Les ENTREES d'inventaire et le compte par classe -- la DECISION.

    Reçoit des DONNEES DEJA LUES : la liste des chemins (lue par l'organe
    dans la revision mesuree), les kernelspecs lus (nom ou `None`) et
    l'ensemble des chemins dont le BLOB a ete lu. N'en lit aucun.

    Rend `(by_classification, entries)` : le compte par classe et la liste
    d'une entree par carnet -- chacune porte sa classe, la raison qui la
    fonde, sa famille, sa sous-serie et le fait que son blob a ete lu.
    """
    by_class: dict[str, int] = {
        CLASSIF_CONFORME: 0,
        CLASSIF_RENAME: 0,
        CLASSIF_EXCEPTION: 0,
        CLASSIF_AMBIGU: 0,
    }
    entries = []
    for p in paths:
        stem = re.sub(r"\.ipynb$", "", p, flags=re.I)
        # Les chemins viennent de `git ls-tree` : ils sont POSIX. Le nom de
        # fichier est donc ce qui suit le dernier `/` -- pas une lecture de
        # disque, ni un `os.path` qui dependrait de la plate-forme.
        basename = p.rsplit("/", 1)[-1]
        idx = index_key(basename)
        kernel = specs.get(p)
        suf = suffix(stem)
        # zero-pad lu sur le stem (prefixe `0N_` vs `N_`),
        # pas sur l'idx (qui perd l'info).
        zero_padded = index_zero_padded(basename)
        # Serie a prefixe + lettre d'accretion : le numero de serie + lettre
        # EST l'index (#20316) -- `index_zero_padded` rend None sur une tete
        # alphabetique, le zero-pad se lit alors sur le numero ecrit.
        if idx is None:
            accr_idx, accr_zp = accr_index(basename)
            if accr_idx is not None:
                idx = accr_idx
                zero_padded = accr_zp
        kernel_lu = p in lus
        classification, raison = classify_ex(p, stem, idx, kernel, suf,
                                              zero_padded, kernel_lu)
        famille, sub = subseries(p)
        by_class[classification] += 1
        entries.append({
            "path": p,
            "family": famille,
            "subseries": sub,
            "filename": basename,
            "stem": stem,
            "index": idx,
            "kernelspec": kernel,
            "lang_suffix": suf,
            "zero_padded": zero_padded,
            "classification": classification,
            "reason": raison,
            "kernel_family": kernel_family(kernel),
            "kernel_lu": kernel_lu,
        })
    return by_class, entries


# ------------------------------------------------------- les cas de la doctrine

# Cas positifs + negatifs par classification, dont les 7 demandes par
# #15488 : 00, base implicite `a`, `b/c`, sous-serie, variants multi-kernel,
# exception plateforme, suffix ambigu.
#
# (filename, classification_attendue, kernelspec_attendu, index_attendu)
#
# Ces fixtures gardent des stems SANS prefixe de serie : la grammaire lit
# l'index en TETE du nom, et une serie a prefixe sans lettre d'accretion rend
# `None` (base implicite, #20316). Les renommer avec le canon `Texte-NN-...`
# changerait ce qu'elles mesurent -- elles epinglent le parseur, pas les noms
# du depot. Les noms `*_Fixture_SelfTest` sont SYNTHETIQUES : ils n'ont jamais
# existe dans le depot, donc un deplacement de carnets ne peut pas les perimer.
CASES = (
    ("01_Fixture_SelfTest.ipynb", CLASSIF_CONFORME, "python3", "1"),
    ("00_Introduction.ipynb", CLASSIF_CONFORME, "python3", "0"),
    # Base implicite `a` : « Foo.ipynb » sans index = conforme, pas ambigu
    # (le garde voisin ne le classe pas comme collision car pas d'index).
    ("Foo.ipynb", CLASSIF_CONFORME, "python3", None),
    # Variante b/c : « 2.3b-... » est conforme (lettre accolee, cf convention §1).
    ("2.3b-Naive-Bayes.ipynb", CLASSIF_CONFORME, "python3", "2.3b"),
    ("2.8c-Borne-Temoin.ipynb", CLASSIF_CONFORME, "python3", "2.8c"),
    # Sous-serie : `Texte/03_Fixture_SelfTest.ipynb` (idx=3, sous-serie `Texte`).
    # La classification regarde l'idx + le kernelspec -- pas la sous-serie.
    # Le test verifie donc juste que le filename sous-serie est bien parse.
    ("03_Fixture_SelfTest.ipynb", CLASSIF_CONFORME, "python3", "3"),
    # Variant multi-kernel : suffix Csharp (.NET Interactive).
    # le kernelspec simule doit etre un nom CONNU de
    # `KERNEL_FAMILIES` (`dotnet-interactive`, `python`, etc.) --
    # sinon la classification tombe en `ambigu` a cause du kernel, et le
    # test deviendrait circulaire (testerait kernel+classification).
    ("3.1-Retropropagation-Csharp.ipynb", CLASSIF_CONFORME, "dotnet-interactive", "3.1"),
    ("3.1-Retropropagation-Python.ipynb", CLASSIF_CONFORME, "python3", "3.1"),
    # Sibling i18n _en : conforme (suffixe reconnu).
    ("07-Shapley_en.ipynb", CLASSIF_CONFORME, "lean4", "7"),
    # Quadrant non epingle avant #23175 : prefixe de serie + suffixe de
    # noyau RECONNU + kernel connu => conforme, pas ambigu. Mesure
    # 2026-10-29 : 475 noms reels de ce gabarit (`Complexity-02b-...-Python`)
    # etaient faux ambigu via l'ancien garde `not suffix`.
    ("GameTheory-04c-NashExistence-CSharp.ipynb", CLASSIF_CONFORME,
     ".net-csharp", "4c"),
    ("Complexity-02b-SAT-PhaseTransition-Python.ipynb", CLASSIF_CONFORME,
     "python3", "2b"),
    # Controle negatif : kernel LU et hors liste connue reste ambigu,
    # meme avec un nom de forme canonique (exigence #15488 : le signal
    # « kernel inconnu » doit pouvoir tirer sur des donnees reelles).
    ("Search-08-JumpPointSearch-Python.ipynb", CLASSIF_AMBIGU,
     "kernel-inconnu-xyz", None),
    # Index a 1 chiffre sans zero-pad = rename_proposed.
    ("1_Fixture_SelfTest.ipynb", CLASSIF_RENAME, "python3", "1"),
    ("9_Production_Patterns.ipynb", CLASSIF_RENAME, "python3", "9"),
    # Exception plateforme : QuantConnect/projects/.
    # `INDEX_RE` matche un stem qui commence par un chiffre -- `path` n'est
    # PAS parse (seul le basename l'est par `index_key()`). La classification
    # passe par `PLATFORM_HINTS` d'abord (chemin), AVANT de regarder l'idx.
    ("QuantConnect/projects/01-Foo.ipynb", CLASSIF_EXCEPTION, "python3", None),
    # Vendored : foundry-lib/ (cf submodule-maintenance.md).
    ("foundry-lib/lib/foo.ipynb", CLASSIF_EXCEPTION, "python3", None),
    # Externe : docs/archive/.
    ("docs/archive/2026-07-11-foo.ipynb", CLASSIF_EXCEPTION, "python3", None),
    # Ambigu : nom non parse (prefixe alphabetique sans index) + kernel
    # non verifie. avec kernel None (cas synthetique du
    # self-test), la base implicite NE PASSE PAS en conforme -- seul un
    # kernel LU et explicitement connu la hisse. Cette voie garde la
    # distinction semantique « kernel non verifie != kernel connu ».
    ("MGS-26-Equilibrium.ipynb", CLASSIF_AMBIGU, None, None),
    # Ambigu : kernel LU et explicitement hors liste connue (signal
    # exige par body #15488 -- distinct du kernel None).
    ("22_Fixture_SelfTest.ipynb", CLASSIF_AMBIGU, "kernel-inconnu-xyz", "22"),
    # Ambigu : suffixe de langue non reconnu ET kernel LU inconnu.
    # la conjonction est necessaire -- un suffixe non
    # pair (`-Rust`) seul peut signaler un single-rendering sans twin.
    ("3.1-Retropropagation-Rust.ipynb", CLASSIF_AMBIGU, "kernel-inconnu-xyz", "3.1"),
    # --- fixtures du critere 3 de #24678 --------------------------------
    # Les quatre familles nommees par l'issue, epinglees sur le comportement
    # MESURE du 2026-11-05 : prefixe a chiffre suivi d'un suffixe de langue,
    # prefixe alphabetique, tete nue, et un non-parse reel (kernel LU
    # inconnu => ambigu legitime). Aucun de ces noms n'est renomme.
    ("Z3-01-Introduction-Python.ipynb", CLASSIF_CONFORME, "python3", None),
    ("GameTheory-03-Cooperative-Solution.ipynb", CLASSIF_CONFORME,
     "python3", None),
    ("01-Foo.ipynb", CLASSIF_CONFORME, "python3", "1"),
    ("Freeform-Notes.ipynb", CLASSIF_AMBIGU, "kernel-inconnu-xyz", None),
    # Lettre d'accretion : la tete `03` / `09` EST zero-padee. L'ancien motif
    # rendait None => ambigu sur 14 carnets reels (#24678).
    ("03b_Typed_Decisions_System1.ipynb", CLASSIF_CONFORME, "python3", "3b"),
    ("09e_Production_Exploitation.ipynb", CLASSIF_CONFORME, "python3", "9e"),
    # Serie a prefixe + lettre d'accretion : le numero+lettre EST l'index
    # (#20316) -- suffixe de noyau `-Lean` / `-Lean-Python` en derniere
    # position, zero-pad lu sur le numero ecrit. idx appris, conforme.
    ("ChoixSocial-01b-Lean-SocialChoice-Formal-Lean.ipynb", CLASSIF_CONFORME, "lean4", "1b"),
    ("ChoixSocial-06b-Mobius-Coalitions-Lean-Python.ipynb", CLASSIF_CONFORME, "lean4", "6b"),
    # Controle negatif, meme grammaire : accretion a prefixe SANS zero-pad
    # reste a renommer (dettes reelles mesurees sur main : SC-7b, SL-1b).
    ("SC-7b-ERC20-Lean-Verification-Companion.ipynb", CLASSIF_RENAME, "python3", "7b"),
    # Base implicite SANS lettre d'accretion : doctrine inchangee (#20316).
    ("CSP-1-Fundamentals.ipynb", CLASSIF_CONFORME, "python3", None),
    # Controle negatif : sans zero-pad, la meme forme reste a renommer.
    ("3b-Typed-Decisions.ipynb", CLASSIF_RENAME, "python3", "3b"),
    # Controle negatif du lookahead : `3d-01` est un prefixe de serie mixte,
    # pas un index -- il ne doit pas basculer en rename_proposed (#22059).
    ("3d-01-Some-Notebook.ipynb", CLASSIF_CONFORME, "python3", None),
    # --- #29039 : noyaux d'environnement declares, temoins, noyau absent ----
    # Un 5e element facultatif porte `kernel_lu` (le blob a-t-il ete lu).
    # Noyau d'environnement DECLARE dans `KERNEL_LOCAL` (source publiee) :
    # nom a prefixe de serie + noyau connu => conforme, par la base implicite.
    ("GameTheory-13-ImperfectInfo-CFR-Python.ipynb", CLASSIF_CONFORME,
     "gametheory-wsl", None),
    ("SL-12-DifferentiableLogicGateNetworks-Python.ipynb", CLASSIF_CONFORME,
     "difflogic-sl12", None),
    # `leandojo-v2` est un noyau PYTHON bien que son nom commence par `lean`
    # (language_info lue dans son carnet porteur) : le plus long prefixe gagne.
    ("Lean-08-Agentic-Proving-Python.ipynb", CLASSIF_CONFORME,
     "leandojo-v2", None),
    # Les 3 temoins du notebook-runner sortent du corpus par une regle de
    # CHEMIN (exception), quel que soit leur noyau -- connu ou non.
    ("docker-configurations/notebook-runner/witness/witness-rust.ipynb",
     CLASSIF_EXCEPTION, "rust", None),
    ("docker-configurations/notebook-runner/witness/witness-net-fsharp.ipynb",
     CLASSIF_EXCEPTION, ".net-fsharp", None),
    ("docker-configurations/notebook-runner/witness/witness-global-313.ipynb",
     CLASSIF_EXCEPTION, "global-3.13", None),
    # Blob LU sans `metadata.kernelspec` : ambigu, et la raison le dit
    # (les 5 « sans noyau lisible » de #29039 : ICT-38, 4 Kelly_companion).
    ("ICT-38-SLens-SelfLocation-Python.ipynb", CLASSIF_AMBIGU, None, None, True),
    ("Kelly_companion-Fractional-Python.ipynb", CLASSIF_AMBIGU, None, None, True),
    # Controle negatif, conserve (#15488) : un noyau lu et absent de la
    # table reste ambigu, meme declare « lu » -- la table ne s'elargit pas
    # par sympathie.
    ("Search-08-JumpPointSearch-Python.ipynb", CLASSIF_AMBIGU,
     "noyau-fantome-xyz", None, True),
)
