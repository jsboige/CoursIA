#!/usr/bin/env python3
"""La couche de CONSTAT des versions de bibliothèques (#26364, tranche T7).

`scripts/notebook_tools/check_lib_versions.py` (l'organe) parle au disque et
à git ; ce module ne parle à PERSONNE. Il reçoit des faits déjà mesurés (le
carnet chargé en mémoire, le manifeste en mémoire, les chemins relevés par
l'organe) et rend la FORME des constats.

Ce que ce module décide
-----------------------
* les ÉPINGLAGES relevés dans un carnet (`pins_from_payload`) ;
* les DÉCLARATIONS de reproduction portées par un carnet
  (`_declared_reproduction`) ;
* les CONSTATS de mention d'une version périmée (`mention_findings`) ;
* la FORME des constats de binaire chargé depuis un chemin
  (`binary_findings`) ;
* la COMPARAISON de versions dont ces constats ont besoin (`version_key`,
  `compare_versions`).

Ce qui reste dans l'organe
--------------------------
Les effets : la lecture du carnet sur le disque, la lecture du manifeste, les
appels à git (`git ls-files`, `git config --get-regexp`), la résolution des
chemins sur le disque, le rendu et les codes de sortie.

Un organe propose, il ne fait pas autorité : ce module ne rend AUCUN code de
sortie et n'écrit AUCUN fichier. La flèche est à sens unique : l'organe
importe ce module, ce module n'importe jamais l'organe.
"""

from __future__ import annotations

import json
import posixpath
import re
from dataclasses import dataclass
from typing import Protocol


# --- ce que la couche de constat lit du manifeste ----------------------------
#
# Le manifeste appartient à l'organe : ce module n'en possède pas la classe,
# il en lit les seuls champs dont les constats ont besoin. La flèche est donc
# à sens unique aussi pour les données : l'organe passe son manifeste, ce
# module n'en lit que la vue.

class LibraryVue(Protocol):
    """Ce qu'une bibliothèque du manifeste offre à la couche de constat."""

    id: str
    ecosystem: str
    local_symbol: str
    foreign_provisioning: list[dict]
    divergences: dict[str, dict]


class ManifestVue(Protocol):
    """Ce que le manifeste offre à la couche de constat."""

    libraries: dict[str, LibraryVue]
    allowlist: list[dict]


# --- les structures portées par les constats ---------------------------------

@dataclass
class Pin:
    """Un épinglage de version relevé dans une cellule."""

    library: str
    version: str
    ecosystem: str
    cell: int = -1
    line: str = ""
    line_no: int = 0
    cell_type: str = "code"


@dataclass
class LoadedBinary:
    """Un chargement de binaire portant un chemin, et son classement."""

    path: str
    resolved: str
    relative: str
    form: str
    scope: str
    cell: int
    line_no: int
    line: str


# --- la comparaison de versions ----------------------------------------------
#
# La couche de constat compare des versions : elle a donc besoin de la même
# comparaison que l'organe. Elle vit ici, et l'organe l'importe -- une seule
# définition, jamais deux qui divergent.

def _norm_version(value: str) -> str:
    """Normalise une version : espaces retirés, ponctuation terminale retirée."""
    return value.strip().strip(";,)")


# Nombre de composantes comparées : NuGet en utilise quatre (`1.0.0.0`).
# Compléter à cette longueur rend la comparaison totale, donc `8.15` et
# `8.15.0` égales au lieu d'ordonnées par longueur de tuple.
_VERSION_COMPONENTS = 4


def version_key(value: str) -> tuple:
    """Clé de comparaison numérique d'une version.

    `8.14.0` -> (8, 14, 0) ; `9.11.4210` -> (9, 11, 4210). Un segment non
    numérique est comparé comme texte, après les segments numériques. Une
    version pré-publique (`1.0.0-preview`) est **inférieure** à la version
    correspondante sans suffixe (`1.0.0`), comme le veut semver.
    """
    normalized = _norm_version(value)
    # `v8.15.0` est une écriture de `8.15.0`, pas une version supérieure :
    # sans ce retrait, `"v8.15.0" > "8.15.0"` comparait les caractères
    # (relecture #23079 point 7).
    if normalized[:1] in ("v", "V"):
        normalized = normalized[1:]
    parts = []
    for segment in normalized.split("."):
        digits = ""
        for char in segment:
            if char.isdigit():
                digits += char
            else:
                break
        if digits and digits == segment:
            # Segment purement numérique : version publiée.
            parts.append((0, int(digits), 1, ""))
        elif digits:
            # Segment numérique suivi d'un suffixe : version pré-publique.
            parts.append((0, int(digits), 0, segment[len(digits):]))
        else:
            parts.append((1, 0, 0, segment))
    # `8.15` et `8.15.0` sont la MÊME version. Sans complétion, la
    # comparaison de tuples rend le plus court inférieur -- c'était le faux
    # downgrade de `8.15` contre `8.15.0`, et le faux upgrade de `1.0.0.0`
    # contre `1.0.0` (relecture #23079 point 7). NuGet s'arrête à quatre
    # composantes : compléter à quatre rend la comparaison totale.
    while len(parts) < _VERSION_COMPONENTS:
        parts.append((0, 0, 1, ""))
    return tuple(parts)


def compare_versions(left: str, right: str) -> int:
    """-1 si left < right, 0 si égales, +1 si left > right."""
    a, b = version_key(left), version_key(right)
    if a < b:
        return -1
    if a > b:
        return 1
    return 0


# --- les épinglages ----------------------------------------------------------
#
# Épinglages NuGet : `#r "nuget: IKVM, 8.15.0"`. La virgule peut suivre sans
# espace (`nuget:pythonnet,3.1.0`) : le motif l'accepte.
NUGET_PIN_RE = re.compile(
    r'#r\s*"nuget:\s*([^",\s]+)\s*(?:,\s*v?([0-9][^",\s]*))?(?:\s*,\s*[^"]*)?\s*"',
    re.IGNORECASE,
)

# Épinglages pip : la ligne doit être une **COMMANDE** d'installation --
# `pip install x==1.2.3`, `%pip install ...`, `!pip install ...`.
#
# Le motif est ancré sur le début de la ligne (`^`) : une version citée dans
# un commentaire ou dans une chaîne n'est pas un épinglage. Le corpus portait
# exactement ce piège -- `pip install mealpy==3.0.2` dans un commentaire C#
# et dans un `print` Python -- et l'organe les comptait comme les déclarations
# du corpus (relecture #23079, point 2). La version du groupe 2 est
# facultative : `pip install mealpy` (sans version) est un épinglage
# **flottant**, signalé comme tel et non jeté (cf #23086).
#
# Les QUATRE formes écrites par un lecteur sont couvertes (#23104) : `pip`,
# `pip3`, `python -m pip` (et sa variante `python3`), `uv pip`. Le corps
# #23104 nomme l'angle mort -- l'organe ne reconnaissait que la première, donc
# `python -m pip install torch==2.8.0` (6 lignes du corpus) n'était pas une
# déclaration pour lui.
_PIP_INSTALL = (
    r"(?:(?:python3?(?:\.\d+)?\s+-m\s+pip)|(?:uv\s+pip)|(?:pip3?(?:\.\d+)?))"
    r"\s+install\b"
)

# Reconnaisseur de **ligne-commande**, sans capture : il sert à décider si une
# ligne d'une cellule MARKDOWN est une commande d'installation. C'est lui qui
# rend l'extension au markdown sûre -- mesure du corpus : 36 lignes-commandes
# ancrées contre 114 mentions en prose (« installez avec `pip install x` »,
# commentaires, chaînes). Un motif non ancré prendrait les 114 pour des
# déclarations.
PIP_COMMAND_RE = re.compile(
    r"^\s*(?:[%!$]\s*)?" + _PIP_INSTALL,
    re.IGNORECASE,
)

PIP_PIN_RE = re.compile(
    r"^\s*(?:[%!$]\s*)?" + _PIP_INSTALL + r"\s+(?:--?\S+\s+)*([A-Za-z0-9._\-]+)"
    r"(?:\s*==\s*([A-Za-z0-9._\-+!]+))?",
    re.IGNORECASE,
)

# Préfiltres de CELLULE (#25510) : conditions nécessaires, jamais suffisantes.
# Une ligne qui satisfait un lecteur est une sous-chaîne du texte de sa
# cellule ; chercher dans le texte entier un motif que toute ligne
# satisfaisante contient nécessairement (`#r "nuget:` pour NuGet, `pip` et
# `install` pour pip) dit, quand il est absent, qu'aucune ligne de la cellule
# ne peut produire d'épinglage. Les recherches se font au niveau C, une fois
# par cellule, au lieu de dérouler les lecteurs sur chacune de ses lignes.
_NUGET_HINT_RE = re.compile(r'#r\s*"nuget:', re.IGNORECASE)
_PIP_HINT_RE = re.compile(r"pip", re.IGNORECASE)
_INSTALL_HINT_RE = re.compile(r"install", re.IGNORECASE)
# Un motif de provisionnement du manifeste n'a droit au préfiltre sur le
# texte entier que si la recherche sur le texte entier ne peut PAS RATER une
# correspondance que la lecture ligne à ligne trouve. Seules les ANCRES DE
# TEXTE (`\A`, `\Z` et, depuis Python 3.14, `\z`) rompent cette implication :
# elles satisfont une ligne et pas le texte entier. La liste des formes
# admises est donc FERMEE (une liste d'ADMIS, pas une liste d'interdits) :
# toute séquence d'échappement qui n'est pas dans la liste, toute ancre de
# ligne (`^`, `$`) et tout groupe de recherche contextuelle (`(?` autre que
# `(?:` et `(?P<`) font retomber le motif sur la lecture ligne à ligne.
# Une énumération d'interdits aurait laissé passer `\z` -- inerte avant
# Python 3.14, accepté par `re` depuis.
_SAFE_ESCAPE_LETTERS = frozenset("dDwWsSbBntarfvexuUN")
_SAFE_GROUP_PREFIXES = ("(?:", "(?P<")
# Trois caractères dont la minuscule Python ne suit PAS la règle de `re`
# sous IGNORECASE (U+0130 dont `lower` rend `i` + U+0307, U+0131, U+017F),
# et que `lower` garde visibles : leur présence dans le texte fait
# abandonner les préfiltres par minuscules au profit du lecteur exact. (La
# quatrième exception de `re`, le signe Kelvin U+212A, s'accorde avec
# `str.lower`.)
_LOWER_DIVERGENCE_MARKERS = ("\N{COMBINING DOT ABOVE}", "\N{LATIN SMALL LETTER DOTLESS I}", "\N{LATIN SMALL LETTER LONG S}")


def _literal_pattern(source: str) -> str | None:
    """Retourne la minuscule du texte littéral si `source` n'est que lui.

    Un motif dont l'échappement complet redonne la source (`re.escape`)
    reconnaît exactement une chaîne littérale, sans métacaractère ni ancre :
    `tweetyproject\\.org/builds/` -> `tweetyproject.org/builds/`. La chaîne
    rendue est en minuscules, prête pour un préfiltre par sous-chaîne ; un
    motif non littéral ou non ASCII rend `None` (lecteur exact ou recherche
    sur le texte entier).
    """
    literal = re.sub(r"\\(.)", r"\1", source)
    if literal.isascii() and re.escape(literal) == source:
        return literal.lower()
    return None


def _whole_text_eligible(source: str) -> bool:
    """Le motif peut-il être cherché sur le texte entier de la cellule ?

    Vrai si, et seulement si, une correspondance ligne à ligne implique une
    correspondance dans le texte entier de la cellule -- c'est-à-dire si le
    préfiltre ne peut pas rater un épinglage.

    Sont admis : les littéraux, les littéraux échappés (`\\.`), les classes de
    caractères, les quantificateurs, les alternatives, les groupes capturants
    ou non capturants, et les classes d'échappement de `re` sans effet de
    place (`\\d`, `\\s`, `\\b`, `\\u`, `\\x`, `\\N`...). Sont refusés : les
    ancres de texte (`\\A`, `\\Z`, `\\z`), les ancres de ligne (`^`, `$`),
    les recherches contextuelles (`(?=`, `(?!`, `(?<=`, `(?<!`) et toute
    séquence d'échappement hors liste -- dont les ancres qu'une version
    future de `re` pourrait ajouter.
    """
    if "^" in source or "$" in source:
        return False
    for match in re.finditer(r"\\(.)", source, re.DOTALL):
        echappe = match.group(1)
        if echappe.isalpha() and echappe not in _SAFE_ESCAPE_LETTERS:
            return False
    index = 0
    while True:
        index = source.find("(?", index)
        if index < 0:
            return True
        if not source.startswith(_SAFE_GROUP_PREFIXES, index):
            return False
        index += 2


def _cell_text(cell: dict) -> str:
    source = cell.get("source", "")
    if isinstance(source, list):
        return "".join(source)
    return str(source)


def _declaration_cells(payload: dict):
    """Yield (index de cellule, type de cellule, texte) des cellules lues.

    Les cellules **code** et **markdown** sont les seules lues (#23104) ; la
    règle du markdown (lignes-commandes seulement) est appliquée en aval,
    identiquement, par `_declaration_lines` et par `pins_from_payload`.
    """
    for index, cell in enumerate(payload.get("cells", [])):
        cell_type = cell.get("cell_type") or ""
        if cell_type not in ("code", "markdown"):
            continue
        yield index, cell_type, _cell_text(cell)


def _declaration_lines(payload: dict):
    """Yield (index de cellule, numéro de ligne, ligne, type de cellule).

    Deux périmètres, deux règles (#23104) :

    - une cellule **code** est lue entièrement -- une commande peut y être
      préfixée (`!`, `%`, `$`) ou écrite sur une ligne `python -m pip ...` ;
    - une cellule **markdown** n'est lue que sur ses **lignes-commandes**
      (`PIP_COMMAND_RE`, ancre en début de ligne). C'est la restriction qui
      rend l'extension sûre : une déclaration d'installation logée en markdown
      *est* la commande que le lecteur exécute, alors qu'une phrase qui la
      cite ne l'est pas.
    """
    for index, cell_type, text in _declaration_cells(payload):
        for line_number, line in enumerate(text.splitlines(), start=1):
            if cell_type == "markdown" and not PIP_COMMAND_RE.match(line):
                continue
            yield index, line_number, line, cell_type


def pins_from_payload(payload: dict, manifest: ManifestVue) -> list[Pin]:
    """Relève les épinglages dans un carnet déjà chargé en mémoire.

    Les quatre lecteurs (symbole local, NuGet, pip, provisionnement étranger)
    lisent chaque ligne déclarée et rendent leurs `Pin` dans le même ordre
    qu'avant. Sur le corpus (2 751 carnets, ~1,4 M de lignes), la lecture
    coûtait 7 s par recensement, l'essentiel en compilations répétées : le
    motif de chaque symbole et de chaque provisionnement était reconstruit
    puis recompilé à CHAQUE ligne (#25510). Deux corrections, sans toucher
    aux motifs ni à ce qu'ils reconnaissent :

    - les motifs sont compilés une fois par appel ;
    - une cellule ne déroule ses lignes que si son texte porte un candidat
      d'au moins un lecteur (condition nécessaire, jamais suffisante) ;
      markdown sans `pip` ni `install` : aucune ligne-commande possible.
    """
    nuget_ids = {
        lib.id.lower(): lib.id
        for lib in manifest.libraries.values()
        if lib.ecosystem == "nuget"
    }
    pip_ids = {
        lib.id.lower(): lib.id
        for lib in manifest.libraries.values()
        if lib.ecosystem == "pip"
    }
    # Le provisionnement étranger est câblé PAR BIBLIOTHÈQUE : les motifs
    # vivent au manifeste, dans `foreign_provisioning`, quel que soit
    # l'écosystème de la bibliothèque. Un câblage dur sur `ecosystem ==
    # "tweety"` laissait tous les autres motifs muets.
    provisioning_libs = [
        lib for lib in manifest.libraries.values() if lib.foreign_provisioning
    ]
    symbol_owners = {
        lib.local_symbol: lib for lib in manifest.libraries.values() if lib.local_symbol
    }
    symbol_patterns = [
        (
            symbol,
            re.compile(rf"^\s*{re.escape(symbol)}\s*=\s*[\"']([^\"']+)[\"']"),
            lib,
        )
        for symbol, lib in symbol_owners.items()
    ]
    provisioning_patterns = []
    for lib in provisioning_libs:
        for pattern in lib.foreign_provisioning:
            source = pattern["pattern"]
            literal = _literal_pattern(source)
            if literal is not None:
                # Préfiltre par sous-chaîne dans le texte minuscule.
                mode = "literal"
            elif _whole_text_eligible(source):
                # Préfiltre par le motif lui-même sur le texte entier.
                mode = "regex"
            else:
                # Ancre de texte, ancre de ligne ou recherche contextuelle :
                # aucun préfiltre, lecture ligne à ligne.
                mode = "line"
            provisioning_patterns.append(
                (re.compile(source, re.IGNORECASE), lib.id, mode, literal)
            )
    pins: list[Pin] = []
    for cell_index, cell_type, text in _declaration_cells(payload):
        lower = text.lower()
        if any(marker in lower for marker in _LOWER_DIVERGENCE_MARKERS):
            # Cas rare : les préfiltres par minuscules ne sont plus sûrs,
            # les lecteurs exacts décident.
            lower = None
            pip_candidate = (
                _PIP_HINT_RE.search(text) is not None
                and _INSTALL_HINT_RE.search(text) is not None
            )
            nuget_here = _NUGET_HINT_RE.search(text) is not None
        else:
            pip_candidate = "pip" in lower and "install" in lower
            nuget_here = "#r" in lower and "nuget:" in lower
        # Cellule markdown : seules ses lignes-commandes (`PIP_COMMAND_RE`)
        # sont déclarées ; sans `pip` ni `install`, il n'y en a aucune.
        if cell_type == "markdown" and not pip_candidate:
            continue
        symbols_here = [item for item in symbol_patterns if item[0] in text]
        provisioning_here = []
        for regex, lib_id, mode, literal in provisioning_patterns:
            if mode == "literal" and lower is not None:
                candidate = literal in lower
            elif mode == "line":
                candidate = True
            else:
                candidate = regex.search(text) is not None
            if candidate:
                provisioning_here.append((regex, lib_id))
        if not (symbols_here or nuget_here or pip_candidate or provisioning_here):
            continue
        for line_number, line in enumerate(text.splitlines(), start=1):
            if cell_type == "markdown" and not PIP_COMMAND_RE.match(line):
                continue
            # Redéclaration locale d'un symbole que l'organe de série possède.
            for _symbol, regex, lib in symbols_here:
                match = regex.match(line)
                if match:
                    pins.append(
                        Pin(
                            lib.id,
                            _norm_version(match.group(1)),
                            "local_const",
                            cell_index,
                            line.strip(),
                            line_no=line_number,
                        )
                    )
            if nuget_here:
                for match in NUGET_PIN_RE.finditer(line):
                    lib_id = nuget_ids.get(match.group(1).lower())
                    if lib_id is None:
                        continue
                    # Version absente : épinglage flottant. Il est signalé, pas jeté.
                    version = _norm_version(match.group(2)) if match.group(2) else ""
                    pins.append(
                        Pin(
                            lib_id,
                            version,
                            "nuget",
                            cell_index,
                            line.strip(),
                            line_no=line_number,
                        )
                    )
            if pip_candidate:
                for match in PIP_PIN_RE.finditer(line):
                    lib_id = pip_ids.get(match.group(1).lower())
                    if lib_id is None:
                        continue
                    # Version absente : épinglage flottant (`pip install mealpy`),
                    # signalé comme tel -- cf #23086 et la relecture #23079.
                    version = _norm_version(match.group(2) or "")
                    pins.append(
                        Pin(
                            lib_id,
                            version,
                            "pip",
                            cell_index,
                            line.strip(),
                            line_no=line_number,
                            cell_type=cell_type,
                        )
                    )
            for regex, lib_id in provisioning_here:
                match = regex.search(line)
                if match:
                    version = match.group(1) if match.groups() else ""
                    pins.append(
                        Pin(
                            lib_id,
                            _norm_version(version),
                            "provisioning",
                            cell_index,
                            line.strip(),
                            line_no=line_number,
                        )
                    )
    return pins


# --- l'allowlist -------------------------------------------------------------
#
# L'allowlist éteint un constat : elle est lue telle que le manifeste la
# porte, sans réécriture.

def _allowlisted(
    manifest: ManifestVue, lib_id: str, version: str, notebook: str
) -> str | None:
    """Retourne le motif d'allowlist si l'écart est justifié pour ce carnet.

    Une entrée sans motif non vide **n'éteint rien** : #23073 exige « une
    entrée d'allowlist arbitrée, avec son motif écrit ». La validation
    `allowlist_errors` refuse le manifeste en amont (rc 2) ; le retour
    `None` ici est la seconde barrière, pour que le silence ne puisse pas
    revenir si la validation venait d'être contournée (relecture #23079
    point 1).
    """
    for entry in manifest.allowlist:
        if entry.get("library", "").lower() != lib_id.lower():
            continue
        if entry.get("version") and entry["version"] != version:
            continue
        notebooks = entry.get("notebooks") or []
        if notebooks and not any(
            notebook.endswith(n) or n.endswith(notebook) or notebook == n
            for n in notebooks
        ):
            continue
        reason = (entry.get("reason") or "").strip()
        return reason or None
    return None


# --- les mentions de version périmée ----------------------------------------

def _output_texts(cell: dict) -> list[str]:
    """Textes produits par une cellule : flux, résultats, erreurs."""
    texts: list[str] = []
    for output in cell.get("outputs", []) or []:
        kind = output.get("output_type")
        if kind == "stream":
            texts.append("".join(output.get("text", []) or []))
        elif kind in ("execute_result", "display_data"):
            data = output.get("data", {}) or {}
            texts.append("".join(data.get("text/plain", []) or []))
        elif kind == "error":
            texts.append(f"{output.get('ename', '')} {output.get('evalue', '')}")
    return texts


def _version_mentions(text: str, version: str) -> bool:
    """Vrai si `version` apparaît dans `text` comme un jeton de version.

    Les gardes numériques évitent qu'une version soit reconnue dans une
    autre : `3.0.5` ne doit pas matcher `13.0.5` ni `3.0.50`.
    """
    pattern = r"(?<![\d.])" + re.escape(version) + r"(?![\d.])"
    return re.search(pattern, text) is not None


def _mention_finding(
    notebook: str,
    library: str,
    version: str,
    canonical: str | None,
    cell: int,
    where: str,
    text: str,
) -> dict:
    extrait = text.strip()[:160]
    return {
        "notebook": notebook,
        "library": library,
        "kind": "mention_residuelle",
        "version": version,
        "canonical": canonical,
        "cell": cell,
        "line": extrait,
        "reason": (
            f"mention de la version perimee ({where}) : {extrait}"
        ),
    }


def mention_findings(
    notebook: str,
    payload: dict,
    manifest: ManifestVue,
    canonical_map: dict[str, str | None],
) -> list[dict]:
    """Constats sur les MENTIONS de version périmée hors ligne d'épinglage.

    L'organe lit la ligne d'épinglage ; il ne lit pas le reste du carnet. Un
    carnet peut donc être « aligné sur le manifeste » tout en annonçant
    l'ancienne version dans sa prose ou dans ses sorties commitées -- c'est
    exactement ce que la première tranche de convergence a montré (sept carnets
    de la série SemanticWeb, #23083) : l'épinglage était à jour, le corpus
    mentait.

    Le périmètre est borné : une mention n'est signalée que dans un carnet qui
    **déclare un épinglage** de cette bibliothèque, et **toute ligne
    d'épinglage est exclue**, quelle que soit la bibliothèque qu'elle épingle
    (elle porte la version qu'elle fixe, ce n'est pas une mention).
    Les sorties sont en revanche balayées en entier : le bandeau « Installed
    Packages » d'un kernel affiche la version réellement chargée, et c'est
    souvent là que l'écart se lit.
    """
    findings: list[dict] = []
    pins = pins_from_payload(payload, manifest)
    declared = {pin.library for pin in pins}
    if not declared:
        return findings

    # Versions divergentes susceptibles d'apparaître en prose.
    targets: dict[str, set[str]] = {}
    for lib_id, lib in manifest.libraries.items():
        if lib_id not in declared:
            continue
        canonical = canonical_map.get(lib_id)
        versions = {
            version
            for version in lib.divergences
            if canonical is None or compare_versions(version, canonical) != 0
        }
        if versions:
            targets[lib_id] = versions
    if not targets:
        return findings

    # Lignes d'épinglage : exclues du balayage des sources -- **toutes
    # bibliothèques confondues**. Une ligne d'épinglage porte la version
    # qu'elle épingle ; la rapporter comme une « mention » de la version
    # périmée d'une AUTRE bibliothèque est un faux positif. Cas mesuré : deux
    # épinglages voisins dans la même cellule (`#r "nuget: IKVM, 8.14.0"` et
    # `#r "nuget: IKVM.Image, 8.14.0"`) faisaient deux constats
    # `mention_residuelle` qui étaient précisément les lignes d'épinglage
    # (relecture #23079, point 1). La clé de l'exclusion est donc le couple
    # (cellule, ligne), sans le nom de la bibliothèque.
    pin_lines: set[tuple[int, int]] = set()
    for pin in pins:
        pin_lines.add((pin.cell, pin.line_no))

    for lib_id, versions in sorted(targets.items()):
        canonical = canonical_map.get(lib_id)
        for version in sorted(versions, key=version_key):
            if _allowlisted(manifest, lib_id, version, notebook):
                continue
            for index, cell in enumerate(payload.get("cells", []) or []):
                for line_number, line in enumerate(
                    _cell_text(cell).splitlines(), start=1
                ):
                    if (index, line_number) in pin_lines:
                        continue
                    if _version_mentions(line, version):
                        findings.append(
                            _mention_finding(
                                notebook, lib_id, version, canonical,
                                index, "source", line,
                            )
                        )
                for text in _output_texts(cell):
                    for line in text.splitlines():
                        if _version_mentions(line, version):
                            findings.append(
                                _mention_finding(
                                    notebook, lib_id, version, canonical,
                                    index, "sortie", line,
                                )
                            )
    return findings

# --- les déclarations de reproduction ----------------------------------------
#
# Mécanisme de reproduction déclaré dans le carnet (#23103, point 3).
_URL_RE = re.compile(r"https?://[^\s\"'<>)\]\`]+", re.IGNORECASE)
_CHECKSUM_RE = re.compile(
    r"sha-?256|sha256|Get-FileHash|hashlib\.(?:sha256|sha1|md5)|--checksum",
    re.IGNORECASE,
)
_SHA256_HEX_RE = re.compile(r"^[0-9a-fA-F]{64}$")
# Même digest, mais cherché dans le texte libre d'une cellule (la forme
# historique #24520 le déclare à côté de l'URL, pas dans un champ JSON).
_SHA256_DIGEST_RE = re.compile(r"(?<![0-9a-fA-F])[0-9a-fA-F]{64}(?![0-9a-fA-F])")
_REPRODUCTION_DIRECTIVE_RE = re.compile(
    r"<!--\s*reproduction\s*:\s*(\{.*?\})\s*-->", re.DOTALL
)
_REPRODUCTION_ARTIFACT_RE = re.compile(r"^[^\s/]+/[^\s]+$")


def _declared_reproduction(payload: dict) -> dict[str, dict]:
    """Déclarations de reproduction, avec empreinte par artefact.

    Trois formes coexistent, toutes rendues par clé de nom d'artefact :

    - URL dont la queue nomme l'artefact, avec empreinte dans la même cellule
      (contrat de #24520). Cette forme historique exige désormais **les deux** :
      un marqueur de mécanisme (``sha256``, ``Get-FileHash``, ``hashlib.sha256``,
      ``--checksum``) **et** un digest de 64 hexadécimaux. Sans le digest, un
      ``SHA256 = "abc123"`` satisfaisait la forme faible et court-circuitait la
      directive ``archive``, qui exige un SHA-256 valide (#24943) ;
    - directive ``<!-- reproduction: {...} -->`` de type ``archive`` : URL,
      version, ``entry`` et SHA-256 de l'entrée extraite ;
    - directive de type ``build`` : ``command`` et ``project`` versionné.

    ``artifact`` vaut ``<classe>/<nom>`` : ``archive/QuikGraph.dll`` ou
    ``build/MyIA.AI.Shared.dll``. Cette clé explicite évite d'apparier une
    archive par la queue de son URL. Une directive mal formée ne rend jamais
    l'artefact reproductible.
    """
    declarations: dict[str, dict] = {}
    for cell in payload.get("cells", []) or []:
        if (cell.get("cell_type") or "") not in ("code", "markdown"):
            continue
        text = _cell_text(cell)
        # Forme historique (#24520) : le marqueur seul ne suffit pas, il doit
        # être accompagné d'un digest. ``SHA256 = "abc123"`` déclarait sinon
        # une empreinte sans en porter une, et la forme faible contournait la
        # directive ``archive`` qui, elle, exige 64 hexadécimaux (#24943).
        has_checksum = bool(_CHECKSUM_RE.search(text)) and bool(
            _SHA256_DIGEST_RE.search(text)
        )
        for match in _URL_RE.finditer(text):
            url = match.group(0).rstrip(".,;:")
            tail = url.rsplit("/", 1)[-1].split("?", 1)[0].split("#", 1)[0]
            if tail:
                declarations[tail] = {
                    "kind": "url",
                    "declared": True,
                    "checksum": declarations.get(tail, {}).get("checksum", False)
                    or has_checksum,
                    "reproducible": has_checksum
                    or declarations.get(tail, {}).get("reproducible", False),
                }
        for match in _REPRODUCTION_DIRECTIVE_RE.finditer(text):
            try:
                directive = json.loads(match.group(1))
            except json.JSONDecodeError:
                continue
            if not isinstance(directive, dict):
                continue
            kind = directive.get("kind")
            key = directive.get("artifact", "")
            if kind not in ("archive", "build") or not _REPRODUCTION_ARTIFACT_RE.fullmatch(key):
                continue
            declared = False
            reproducible = False
            command = ""
            project = ""
            if kind == "archive":
                url = directive.get("url", "")
                entry = directive.get("entry", "")
                checksum = directive.get("sha256", "")
                declared = bool(
                    isinstance(url, str)
                    and url.startswith(("https://", "http://"))
                    and isinstance(entry, str)
                    and entry
                    and directive.get("version")
                )
                reproducible = bool(
                    declared
                    and isinstance(checksum, str)
                    and _SHA256_HEX_RE.fullmatch(checksum)
                    and key.rsplit("/", 1)[-1] == entry.rsplit("/", 1)[-1]
                )
            else:
                command = directive.get("command", "")
                project = directive.get("project", "")
                declared = bool(command and project)
                # Le suivi par git est vérifié dans binary_findings, qui
                # connaît repo_root ; une recette hors du dépôt n'est jamais
                # une preuve de reproductibilité.
                reproducible = declared
            previous = declarations.get(key, {})
            # Une recette incomplète postérieure ne doit pas casser une preuve
            # complète déjà lue ; dans le cas inverse, la nouvelle preuve
            # gagne.
            if not previous.get("reproducible", False) or reproducible:
                declarations[key] = {
                    "kind": kind,
                    "declared": declared or previous.get("declared", False),
                    "checksum": reproducible or previous.get("checksum", False),
                    "reproducible": reproducible
                    or previous.get("reproducible", False),
                    "project": project if kind == "build" else "",
                    "directive": directive,
                }
    return declarations


# --- les binaires chargés depuis un chemin -----------------------------------
#
# Le vocabulaire des binaires : ce qui fait d'un argument un chemin, et ce
# qu'on appelle l'artefact qu'il charge.

# Extensions qui font d'un argument nu un chemin sans séparateur
# (`#r "Tweety.jar"`). Un argument sans séparateur ni extension est un nom
# d'assembly, pas un fichier.
_BINARY_EXTENSIONS = (".dll", ".exe", ".jar", ".so", ".dylib", ".whl", ".nupkg")

# Extensions de source. `#load` charge aussi des fichiers source
# (`./Init.csx`) : la non-reproductibilité est la même, mais le motif ne doit
# pas annoncer un binaire là où le lecteur exécute un fichier C#.
_SOURCE_EXTENSIONS = (".cs", ".csx", ".fs", ".fsx", ".py", ".lean", ".jl")


def _looks_like_a_path(value: str) -> bool:
    """L'argument est-il un chemin, ou un nom d'assembly ?

    `#r "System.Text.Json"` référence une assembly par son nom : ce n'est pas
    un chargement depuis un chemin, et l'organe n'a rien à en dire.
    `#r "./libs/Tweety.jar"` en est un.
    """
    text = value.strip()
    if not text:
        return False
    if "/" in text or "\\" in text:
        return True
    return text.lower().endswith(_BINARY_EXTENSIONS)


def _artifact_label(name: str) -> str:
    """Nomme l'artefact chargé : « fichier source » ou « binaire ».

    `#load` charge les deux (`./Init.csx` autant que `./lib.dll`). Le constat
    reste le même -- le chemin n'est pas reproductible -- mais annoncer « le
    binaire » pour un fichier C# serait faux dans le rapport.
    """
    return "fichier source" if name.lower().endswith(_SOURCE_EXTENSIONS) else "binaire"


def _reproduction_matches(
    name: str, declarations: dict[str, dict], tracked: set[str]
) -> tuple[bool, bool]:
    """Retourne ``(déclaré, reproductible)`` sans confondre les classes."""
    direct = declarations.get(name)
    if direct and direct.get("reproducible", False):
        return True, True
    for prefix in ("archive", "build"):
        key = f"{prefix}/{name}"
        candidate = declarations.get(key)
        if not candidate:
            continue
        if prefix == "build":
            project = candidate.get("project", "")
            normalized = posixpath.normpath(project).strip("/")
            if normalized.startswith("../") or normalized not in tracked:
                return True, False
        return candidate.get("declared", False), candidate.get("reproducible", False)
    if direct:
        return direct.get("declared", False), False
    return False, False


def reproduction_projects(declared_names: dict[str, dict]) -> list[str]:
    """Les projets **versionnés** que les recettes de build nomment.

    Les recettes nomment un projet qui doit être versionné. Il n'est pas
    nécessairement chargé par le carnet : cette liste complète donc les
    chemins de chargement utilisés plus haut.
    """
    return [
        value.get("project", "")
        for key, value in declared_names.items()
        if key.startswith("build/") and value.get("project")
    ]


def binary_findings(
    notebook: str,
    loads: list[LoadedBinary],
    declared_names: dict[str, dict],
    tracked_projects: set[str],
) -> list[dict]:
    """Constats sur les binaires chargés depuis un chemin (#23103).

    Ce module ne parle ni au disque ni à git : l'organe mesure (il relève les
    chargements, classe leur scope, et interroge git pour les fichiers
    versionnés), puis passe ici les MESURES : les chargements classés
    (`loads`), les déclarations de reproduction (`declared_names`) et les
    projets suivis par git (`tracked_projects`).
    """
    findings: list[dict] = []
    seen: set[tuple] = set()
    for load in loads:
        if load.scope in ("sous-module", "versionne"):
            continue
        name = load.resolved.rsplit("/", 1)[-1] or load.path
        declared, reproducible = _reproduction_matches(
            name, declared_names, tracked_projects
        )
        if declared and reproducible:
            # Mécanisme de reproduction déclaré : rien à signaler.
            continue
        reproduction_hint = (
            "declarer une URL et l'empreinte de l'artefact, ou une directive "
            "structuree : URL + version + entree + empreinte pour une archive, "
            "commande + projet suivi par git pour un build"
        )
        incomplete_reason = (
            f"une reproduction de `{name}` est declaree, mais sa preuve est "
            "incomplete : une archive exige URL, version, entree et empreinte "
            "de cette entree ; un build exige une commande et son projet suivi "
            "par git ; l'ancienne forme exige une URL et une empreinte dans la "
            "meme cellule"
        )
        if load.scope == "hors-depot":
            kind = "binary_hors_depot" if not declared else "binary_sans_empreinte"
            reason = (
                f"chargement depuis `{load.resolved}` par `{load.form}` : hors du "
                f"depot, le {_artifact_label(name)} n'existe pas apres un clone et la "
                f"re-execution n'est pas reproductible ; aucun sous-module ne le porte, "
                f"et il faut {reproduction_hint}"
                if not declared
                else (
                    f"chargement depuis `{load.resolved}` par `{load.form}` : "
                    f"{incomplete_reason}"
                )
            )
        else:
            kind = "binary_non_versionne" if not declared else "binary_sans_empreinte"
            reason = (
                f"chargement depuis `{load.relative}` par `{load.form}` : le "
                f"{_artifact_label(name)} est dans le depot mais ignore par git, donc "
                f"absent apres un clone ; versionner l'artefact, ou {reproduction_hint}"
                if not declared
                else (
                    f"chargement depuis `{load.relative}` par `{load.form}` : "
                    f"{incomplete_reason}"
                )
            )
        key = (kind, load.resolved or load.path, load.form)
        if key in seen:
            continue
        seen.add(key)
        findings.append(
            {
                "notebook": notebook,
                "library": name,
                "kind": kind,
                "version": "",
                "canonical": "",
                "cell": load.cell,
                "line": load.line,
                "reason": reason,
                "path": load.resolved or load.path,
                "form": load.form,
            }
        )
    return findings
