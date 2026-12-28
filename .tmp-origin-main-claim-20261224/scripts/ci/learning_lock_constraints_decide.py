#!/usr/bin/env python3
"""Les DECISIONS du garde-fou du verrou d'exigences (#31519, #32215).

Ce module est une **moitie pure** de l'organe
`scripts/ci/check_learning_lock_constraints.py` : il ne parle ni au disque,
ni a l'horloge, ni au reseau, ni a la politique de l'image. Les lectures lui
sont **injectees** par l'organe (l'epinglage du verrou, les empreintes
enregistrees, les exigences, les empreintes courantes, les exemptions) : le
module ne lit rien lui-meme, il ne fait que decider.

Trois decisions y vivent :

1. `parse_lock`, `parse_requirements`, `parse_recorded_fingerprints` -- les
   lectures de forme du verrou et de ses sources (les **extras** sont un
   decor du nom ; une ligne non lue est **rendue**, jamais ignoree en
   silence).
2. `classify_drift` -- la derive du verrou par rapport a ses sources (R5,
   R6, R7). R7 compare **toutes** les formes de specificateur, pas les
   seules `==` : une borne (`>=1.24,<2.0`) contraint l'epinglage.
3. `_classify` -- les regles R1 a R4, sur le triplet surveille.

Pourquoi la scission : l'organe de cette PR mesurait **887 lignes** sur le
plafond des 800 (`scripts/tests/test_script_size_ratchet.py`), sans marge
pour les corrections que la revue demandeait. La scission sort les
decisions dans un module pur : l'organe garde les **effets** (lectures,
politique, ligne de commande), le module garde les **decisions**. Le module
n'importe JAMAIS l'organe : la dependance va dans un seul sens.

Comparaison de versions : par l'organe des versions de la bibliotheque
(`compare_versions`), jamais par une comparaison de chaines.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]

# L'organe des versions de bibliotheques (#23073) : la comparaison de versions
# passe par lui, jamais par une comparaison de chaines.
sys.path.insert(0, str(REPO_ROOT / "scripts" / "notebook_tools"))
from check_lib_versions import compare_versions  # noqa: E402


MEASURED_ON = "2026-12-11"

OPENAPI_0195_WERKZEUGG_UPPER = "3.1.2"

OPENAPI_0200_WERKZEUGG_LOWER = "2.1.0"

WERKZEUGG_CVE_FIXED_IN = "3.1.4"

SEMANTIC_KERNEL_OPENAPI_UPPER = "0.20"

OPENAPI_BOUND_CHANGE = "0.20.0"

WATCHED = ("werkzeug", "openapi-core", "semantic-kernel")

_PIN = re.compile(r"^(?P<name>[A-Za-z0-9][A-Za-z0-9._-]*)==(?P<version>[^\s\\]+)")

_REQ = re.compile(
    r"^(?P<name>[A-Za-z0-9][A-Za-z0-9._-]*)"
    r"(?:\[[^\]]*\])?"
    r"\s*(?P<spec>[<>=!~].*)?$"
)

_FINGERPRINT = re.compile(
    r"^#\s*(?P<what>[A-Za-z0-9][A-Za-z0-9._-]*)\s+sha256\s*:\s*(?P<digest>[0-9a-f]{64})\s*$"
)


def _normalize(name: str) -> str:
    """Nom de paquet normalise (PEP 503)."""
    return re.sub(r"[-_.]+", "-", name).lower()


def parse_lock(text: str) -> dict[str, str]:
    """Extrait les epinglages `nom==version` d'un verrou uv.

    Le verrou uv ecrit une epinglage par paquet, suivi de ses empreintes :

        werkzeug==3.1.1 \\
            --hash=sha256:...

    Les lignes de continuation (`\\` puis `--hash=`) sont ignorees : seule la
    premiere ligne d'un epinglage porte le couple nom/version.
    """
    pinned: dict[str, str] = {}
    for line in text.splitlines():
        match = _PIN.match(line)
        if match:
            pinned[_normalize(match.group("name"))] = match.group("version")
    return pinned


def parse_requirements_report(text: str) -> tuple[dict[str, str], list[str]]:
    """Exigences directes d'un fichier d'exigences, et les lignes non lues.

    Les commentaires (`#`), les options de pip (`--index-url`, `-r ...`) et
    les lignes vides sont ignores ; le nom est normalise (PEP 503). Le
    specificateur est vide quand l'exigence n'en porte pas.

    Les **extras** (`nom[extra]`) sont un decor du nom : le paquet reste
    `nom`. Une ligne que le parseur ne reconnait pas n'est pas ignoree en
    silence : elle est rendue avec les autres, pour que R6 ne soit pas
    mesuree sur une exigence invisible.
    """
    requirements: dict[str, str] = {}
    unread: list[str] = []
    for raw in text.splitlines():
        line = raw.split("#", 1)[0].strip()
        if not line or line.startswith("-"):
            continue
        match = _REQ.match(line)
        if not match:
            unread.append(line)
            continue
        requirements[_normalize(match.group("name"))] = (match.group("spec") or "").strip()
    return requirements, unread


def parse_requirements(text: str) -> dict[str, str]:
    """Exigences directes d'un fichier d'exigences : nom -> specificateur.

    Les commentaires (`#`), les options de pip (`--index-url`, `-r ...`) et
    les lignes vides sont ignores ; le nom est normalise (PEP 503). Le
    specificateur est vide quand l'exigence n'en porte pas.
    """
    return parse_requirements_report(text)[0]


def _segments_release(version: str) -> list[int]:
    """Segments numeriques de release d'une version : `1.4.2` -> [1, 4, 2]."""
    segments: list[int] = []
    for part in version.split("."):
        digits = ""
        for char in part:
            if not char.isdigit():
                break
            digits += char
        if not digits:
            break
        segments.append(int(digits))
    return segments


def _prefixe_compatible(borne: str, version: str) -> bool:
    """`~=borne` : meme prefixe de release que `borne` (PEP 440).

    `~=1.4.2` accepte `1.4.x` ; `~=1.4` accepte `1.x`.
    """
    segments_borne = _segments_release(borne)
    segments_version = _segments_release(version)
    communs = len(segments_borne) - 1
    if communs < 1:
        return False
    return segments_version[:communs] == segments_borne[:communs]


def _version_satisfait(spec: str, version: str) -> bool | None:
    """`version` satisfait-elle `spec` ? `None` si la forme n'est pas comprise.

    La comparaison passe par `compare_versions` (l'organe des versions de la
    bibliotheque), jamais par une comparaison de chaines.
    """
    parties = [partie.strip() for partie in spec.split(",") if partie.strip()]
    if not parties:
        return None
    for partie in parties:
        match = re.match(r"^(==|!=|>=|<=|>|<|~=)\s*(.+)$", partie)
        if not match:
            return None
        operateur, borne = match.group(1), match.group(2).strip()
        if operateur == "==":
            if compare_versions(version, borne) != 0:
                return False
        elif operateur == "!=":
            if compare_versions(version, borne) == 0:
                return False
        elif operateur == ">=":
            if compare_versions(version, borne) < 0:
                return False
        elif operateur == "<=":
            if compare_versions(version, borne) > 0:
                return False
        elif operateur == ">":
            if compare_versions(version, borne) <= 0:
                return False
        elif operateur == "<":
            if compare_versions(version, borne) >= 0:
                return False
        else:  # `~=` : version compatible
            if compare_versions(version, borne) < 0:
                return False
            if not _prefixe_compatible(borne, version):
                return False
    return True


def parse_recorded_fingerprints(text: str) -> dict[str, str]:
    """Empreintes que le verrou **enregistre** pour ses sources.

    Le verrou porte dans son en-tete une ligne par source :

        # requirements-learning.txt   sha256 : 0fa2aafd...

    Aucun outil du depot ne les ecrit aujourd'hui : la regeneration par
    `uv pip compile` (recette du §7) les perdrait. C'est la declaration meme
    du contrat « le verrou est la projection de ces sources » : sans ces
    lignes, le verrou n'est comparable a rien — et son etat n'est pas
    verifie (N3).
    """
    recorded: dict[str, str] = {}
    for line in text.splitlines():
        match = _FINGERPRINT.match(line.strip())
        if match:
            recorded[match.group("what")] = match.group("digest")
    return recorded


def _note_empreintes_absentes() -> dict:
    """N3 : le verrou n'enregistre aucune empreinte de ses sources.

    Un seul endroit pour ce texte : l'entree est produite par `classify_drift`
    quand elle est appelee avec un en-tete vide, et par `_drift_verdict` quand
    elle s'arrete avant.

    **C'est une ERREUR, pas une note** (arbitrage de la revue NanoClaw du
    2026-12-17, « note ou erreur a trancher ») : le generateur du depot
    (`emit_learning_requirements.py`, `check_lock`) tranche deja dans ce sens
    -- « une empreinte absente = une verification absente, pas une
    verification reussie ». Un verrou sans empreintes n'est compare a rien :
    son etat n'est pas verifie, il ne peut donc pas etre declare conforme.
    """
    return {
        "rule": "N3",
        "summary": (
            "le verrou n'enregistre pas les empreintes de ses sources : "
            "derive non mesuree"
        ),
        "detail": (
            "l'en-tete ne porte aucune ligne `sha256` : ce verrou n'est pas "
            "comparable a ses sources, la derive n'est donc pas mesuree "
            "(elle n'est pas pour autant absente). Une verification absente "
            "n'est pas une verification reussie : le garde bloque."
        ),
    }


def classify_drift(
    pinned: dict[str, str],
    recorded: dict[str, str],
    requirements: dict[str, str],
    current_digests: dict[str, str],
    exempt: set[str],
    *,
    unread: tuple[str, ...] = (),
) -> dict:
    """Verdict de derive du verrou par rapport a ses sources. Fonction pure.

    Trois classes, jamais melangees :

    * **R5** -- l'empreinte d'une source enregistree dans l'en-tete du
      verrou ne correspond plus au fichier courant : le verrou n'est plus
      la projection de ses sources.
    * **R6** -- une exigence du fichier d'exigences n'a pas d'epinglage
      dans le verrou : l'image n'installera pas ce paquet.
    * **R7** -- le verrou epingle une version que le fichier d'exigences
      fixe autrement : les deux ne decrivent pas le meme etat. La comparaison
      porte sur toutes les formes de specificateur (`==`, mais aussi les
      bornes `>=1.24,<2.0`), pas sur les seules `==`.

    Retourne `{"errors": [...], "warnings": [...], "notes": [...]}`.
    """
    errors: list[dict] = []
    warnings: list[dict] = []
    notes: list[dict] = []

    # R5 -- derive des sources.
    for name in sorted(recorded):
        current = current_digests.get(name)
        if current is None:
            errors.append(
                {
                    "rule": "R5",
                    "summary": f"source `{name}` introuvable : derive non mesurable",
                    "detail": (
                        f"l'en-tete du verrou enregistre l'empreinte de `{name}`, "
                        "mais le fichier n'est pas a la place attendue : la derive "
                        "ne peut pas etre mesuree, elle n'est pas pour autant "
                        "absente. Une verification absente n'est pas une "
                        "verification reussie : le garde bloque."
                    ),
                }
            )
            continue
        if current != recorded[name]:
            errors.append(
                {
                    "rule": "R5",
                    "summary": (
                        f"le verrou n'est plus la projection de `{name}` "
                        "(empreinte perimee)"
                    ),
                    "detail": (
                        f"l'en-tete du verrou enregistre `{name}` = "
                        f"`{recorded[name]}`, le fichier courant vaut `{current}`. "
                        "Le verrou a ete regenere avant la derniere modification de "
                        "sa source : l'image installe un etat qui n'est plus celui "
                        "du fichier d'exigences."
                    ),
                }
            )

    # R6 -- exigences non epinglees.
    missing = sorted(
        name for name in requirements if name not in pinned and name not in exempt
    )
    if missing:
        errors.append(
            {
                "rule": "R6",
                "summary": (
                    f"{len(missing)} exigence(s) du fichier d'exigences sans "
                    "epinglage dans le verrou"
                ),
                "detail": (
                    "paquets absents du verrou : " + ", ".join(missing) + ". "
                    "L'image installe le verrou : ces paquets n'y seront pas, et "
                    "les carnets qui les importent s'arretent a la premiere cellule "
                    "qui les utilise."
                ),
            }
        )

    # R7 -- epinglage contredit par le fichier d'exigences.
    contradicted = []
    hors_bornes = []
    incomprehensibles = []
    for name, spec in sorted(requirements.items()):
        if not spec or name not in pinned or name in exempt:
            continue
        if spec.startswith("=="):
            wanted = spec[2:].strip()
            if pinned[name] != wanted:
                contradicted.append((name, wanted, pinned[name]))
            continue
        # Le fichier d'exigences borne la version (`>=1.24,<2.0`) : l'epinglage
        # doit tomber DANS ces bornes, pas seulement differer d'un `==`.
        satisfaction = _version_satisfait(spec, pinned[name])
        if satisfaction is False:
            hors_bornes.append((name, spec, pinned[name]))
        elif satisfaction is None:
            incomprehensibles.append((name, spec))
    if contradicted:
        detail = ", ".join(
            f"`{name}` exige `=={wanted}`, le verrou epingle `=={got}`"
            for name, wanted, got in contradicted
        )
        errors.append(
            {
                "rule": "R7",
                "summary": (
                    f"{len(contradicted)} version(s) epinglee(s) contredite(s) par "
                    "le fichier d'exigences"
                ),
                "detail": detail + ". Le verrou et le fichier d'exigences ne decrivent pas le meme etat.",
            }
        )
    if hors_bornes:
        detail = ", ".join(
            f"`{name}` exige `{spec}`, le verrou epingle `=={got}` (hors bornes)"
            for name, spec, got in hors_bornes
        )
        errors.append(
            {
                "rule": "R7",
                "summary": (
                    f"{len(hors_bornes)} version(s) epinglee(s) hors des bornes "
                    "demandees par le fichier d'exigences"
                ),
                "detail": detail + ". L'image installe une version que le fichier d'exigences interdit.",
            }
        )
    if incomprehensibles:
        detail = ", ".join(
            f"`{name}` (`{spec}`)" for name, spec in incomprehensibles
        )
        warnings.append(
            {
                "rule": "R7",
                "summary": (
                    f"{len(incomprehensibles)} forme(s) de specificateur non "
                    "comprise(s) : la contrainte n'est pas mesuree pour ces "
                    "exigences"
                ),
                "detail": detail + ". Ces formes ne sont pas comparees ; elles sont nommees, pas ignorees.",
            }
        )

    if not recorded:
        errors.append(_note_empreintes_absentes())

    if unread:
        errors.append(
            {
                "rule": "R6",
                "summary": (
                    f"{len(unread)} ligne(s) d'exigences non lue(s) : R6 n'est "
                    "pas mesuree sur elles"
                ),
                "detail": (
                    "lignes non lues : " + " ; ".join(unread[:10]) + ". "
                    "Le parseur ne reconnait pas ces formes : les exigences "
                    "qu'elles portent sont invisibles pour R6 et pour R7. "
                    "Une contrainte non mesuree n'est pas une contrainte "
                    "satisfaite : le garde bloque."
                ),
            }
        )

    return {"errors": errors, "warnings": warnings, "notes": notes}


def _classify(pinned: dict[str, str]) -> dict:
    """Verdict sur un epinglage donne. Fonction pure : aucun acces disque.

    Retourne `{"errors": [...], "warnings": [...], "notes": [...]}` ; chaque
    entree est un dict `{"rule", "summary", "detail"}`.
    """
    errors: list[dict] = []
    warnings: list[dict] = []
    notes: list[dict] = []

    werkzeug = pinned.get("werkzeug")
    openapi = pinned.get("openapi-core")
    semantic = pinned.get("semantic-kernel")

    # R3 -- `semantic-kernel` et `openapi-core>=0.20` ne coexistent pas.
    if semantic is not None and openapi is not None:
        if compare_versions(openapi, OPENAPI_BOUND_CHANGE) >= 0:
            errors.append(
                {
                    "rule": "R3",
                    "summary": (
                        f"le verrou associe `semantic-kernel=={semantic}` et "
                        f"`openapi-core=={openapi}`"
                    ),
                    "detail": (
                        "aucune version publiee de `semantic-kernel` n'admet "
                        f"`openapi_core>={SEMANTIC_KERNEL_OPENAPI_UPPER}` "
                        f"(mesure exhaustive des 141 versions publiees le {MEASURED_ON}) ; "
                        "la resolution echoue. Il faut soit une `semantic-kernel` qui "
                        f"admet `openapi-core>={OPENAPI_BOUND_CHANGE}`, soit retirer "
                        "`semantic-kernel` du projet de l'image."
                    ),
                }
            )

    # R1 -- `openapi-core 0.19.5` borne `werkzeug` : la resolution echoue.
    if openapi is not None and werkzeug is not None:
        if compare_versions(openapi, "0.19.5") == 0:
            if compare_versions(werkzeug, OPENAPI_0195_WERKZEUGG_UPPER) >= 0:
                errors.append(
                    {
                        "rule": "R1",
                        "summary": (
                            f"`openapi-core==0.19.5` exige "
                            f"`werkzeug<{OPENAPI_0195_WERKZEUGG_UPPER}`, le verrou "
                            f"porte `werkzeug=={werkzeug}`"
                        ),
                        "detail": (
                            "la resolution echoue exactement comme le dit dependabot "
                            "(#27673) : « your requirements are unsatisfiable ». "
                            "La borne `werkzeug<3.1.2` a ete posee en amont par "
                            "`python-openapi/openapi-core#971` (2025-03-12, issue "
                            "`#938`) parce que `openapi-core 0.19.x` ne supporte pas les "
                            "changements de types de `werkzeug` 3.1.4."
                        ),
                    }
                )
        # R2 -- `openapi-core<0.20` + `werkzeug>=3.1.4` : se resout, casse a
        # l'execution.
        elif compare_versions(openapi, OPENAPI_BOUND_CHANGE) < 0:
            if compare_versions(werkzeug, WERKZEUGG_CVE_FIXED_IN) >= 0:
                errors.append(
                    {
                        "rule": "R2",
                        "summary": (
                            f"`openapi-core=={openapi}` ne supporte pas "
                            f"`werkzeug=={werkzeug}` a l'execution"
                        ),
                        "detail": (
                            "la resolution aboutit (lOlder version d'`openapi-core` "
                            "n'a pas de borne sur `werkzeug`), mais le code casse : "
                            "l'accommodation des changements de types de `werkzeug` "
                            "3.1.4 n'est arrivee qu'en `openapi-core 0.20.0` "
                            "(`python-openapi/openapi-core#1041`). C'est precisement "
                            "ce que la borne de 0.19.5 (`#971`) pretendait empecher."
                        ),
                    }
                )

    # R4 -- exposition connue : `werkzeug` avant la version qui corrige la CVE.
    if werkzeug is not None and compare_versions(werkzeug, WERKZEUGG_CVE_FIXED_IN) < 0:
        warnings.append(
            {
                "rule": "R4",
                "summary": (
                    f"`werkzeug=={werkzeug}` est expose a `CVE-2025-66221` "
                    "(`GHSA-hgf8-39gv-g3f2`)"
                ),
                "detail": (
                    f"`safe_join()` accepte les noms de peripheriques speciaux "
                    f"Windows ; le correctif est en `werkzeug "
                    f"{WERKZEUGG_CVE_FIXED_IN}`. "
                    "Portee reelle : le chemin vulnerable suppose une application "
                    "Windows qui sert un chemin demande par l'utilisateur ; l'image "
                    "d'apprentissage est une Ubuntu 24.04, l'exposition y est "
                    "theorique, elle est reelle sur les postes Windows des "
                    "etudiants qui installent ce verrou hors image. "
                    "Corriger exige `werkzeug>=3.1.4`, donc `openapi-core>=0.20.0`, "
                    "donc une `semantic-kernel` qui l'admet : la voie est fermee "
                    "aujourd'hui (voir R3)."
                ),
            }
        )

    # Notes -- l'etat mesure, sans jugement.
    if openapi is None and semantic is None:
        notes.append(
            {
                "rule": "N1",
                "summary": "ni `openapi-core` ni `semantic-kernel` dans le verrou",
                "detail": "la chaine `semantic-kernel -> openapi-core -> werkzeug` "
                "ne s'applique pas a ce verrou ; seules les bornes directes de "
                "`werkzeug` restent a verifier.",
            }
        )
    if semantic is not None and werkzeug is not None:
        if compare_versions(werkzeug, WERKZEUGG_CVE_FIXED_IN) < 0:
            notes.append(
                {
                    "rule": "N2",
                    "summary": (
                        "l'impasse est mesuree : `semantic-kernel` "
                        f"({semantic}) interdit `openapi-core>="
                        f"{SEMANTIC_KERNEL_OPENAPI_UPPER}`, et `openapi-core 0.19.5` "
                        f"interdit `werkzeug>={OPENAPI_0195_WERKZEUGG_UPPER}` ; "
                        f"`werkzeug>={WERKZEUGG_CVE_FIXED_IN}` est donc inatteignable "
                        "tant que `semantic-kernel` est installe"
                    ),
                    "detail": (
                        "deux voies de sortie existent, aucune n'est un geste de "
                        "resolution : (a) retirer `semantic-kernel` du projet de "
                        "l'image (decision de contenu, pas de resolution) ; (b) "
                        "attendre une `semantic-kernel` qui admette "
                        f"`openapi-core>={OPENAPI_BOUND_CHANGE}`. La voie (a) "
                        "s'ecrit dans `learning_image_policy.json` (exclusion "
                        "motivée et sourcée)."
                    ),
                }
            )

    return {"errors": errors, "warnings": warnings, "notes": notes}
