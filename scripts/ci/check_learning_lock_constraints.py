#!/usr/bin/env python3
"""Garde-fou du verrou d'exigences de l'image d'apprentissage (#31519).

Classe d'echec couverte
-----------------------
La jambe « Construire et executer les 7 temoins » (job `construire-temoins`
de `.github/workflows/learning-image-ghcr.yml`) echoue a la **resolution**
quand le verrou `docker-configurations/notebook-runner/requirements-learning.lock.txt`
associe `werkzeug>=3.1.2` a un `openapi-core<0.20`. Dependabot (#27673)
propose `werkzeug 3.1.9` ; le resolveur echoue avec « your requirements are
unsatisfiable », sans nommer la cause : elle vient de la chaine
`semantic-kernel -> openapi-core -> werkzeug`.

Ce garde-fou lit le verrou et **nomme** la contrainte qui le tient. Il
distingue deux classes, jamais melangees :

* **ERREUR** -- le verrou est incoherent : il ne se resout pas (R1, R3), ou il
  se resout mais casse a l'execution (R2). Exit 1.
* **AVERTISSEMENT** -- le verrou est coherent mais porte une exposition
  connue (R4), signalee avec sa source et sa portee reelle. Exit 0.

Il ne juge pas la politique de l'image (faut-il garder `semantic-kernel` ?) :
il constate l'etat du verrou et rend la contrainte explicite. La decision
d'architecture appartient au coordinateur et a l'user.

Second axe : la derive du verrou par rapport a ses sources (#32215)
--------------------------------------------------------------------
Les regles R1 a R4 portent sur **un triplet de paquets** du verrou
(`semantic-kernel -> openapi-core -> werkzeug`). Elles ne disent rien du
reste du verrou, et en particulier rien de sa **fidelite a ses sources** :
le verrou s'enregistre lui-meme dans son en-tete

    # requirements-learning.txt   sha256 : 0fa2aafd...
    # manifeste-dependances.json sha256 : 83a68b8c...

c'est-a-dire qu'il **declare** etre la projection de ces deux fichiers.
Mesure du 2026-12-16 sur les fichiers de `main` (`bf83e7170a1a`) : les
deux empreintes enregistrees sont perimees, et **huit** exigences du
fichier d'exigences n'ont aucun epinglage dans le verrou
(`flipper`, `folium`, `geopandas`, `pyproj`, `rasterio`, `realalg`,
`shapely`, `xgboost`) — les trois derniers etant importes par les carnets
SIG, qui s'arretent a la cellule 1 dans l'image construite le 2026-12-15.
Le garde-fou rendait `VERDICT : OK` sur ce verrou : il etait aveugle a la
derive, parce qu'il ne la regardait pas.

Trois classes de derive, ajoutees a la meme lecture :

* **R5** -- l'empreinte d'une source enregistree ne correspond plus au
  fichier courant : le verrou n'est plus la projection de ses sources.
* **R6** -- une exigence du fichier d'exigences n'a pas d'epinglage dans
  le verrou : l'image n'installera pas ce paquet.
* **R7** -- le verrou epingle une version que le fichier d'exigences fixe
  autrement : les deux ne decrivent pas le meme etat.

Ces trois lectures sont **hermetiques** (empreintes et versions epinglees
seules, aucun acces reseau) et **rejouables** : les temoins sont dans
`scripts/tests/test_check_learning_lock_constraints.py`.

La matrice des bornes amont
----------------------------
Toutes les bornes ci-dessous sont **mesurees**, pas supposees : elles sont
lues dans le `requires_dist` publie sur PyPI le 2026-12-11.

| Paquet                | Borne amont mesuree                          | Source |
| --------------------- | -------------------------------------------- | ------ |
| `openapi-core` 0.19.0-0.19.4 | `werkzeug` (sans borne)              | PyPI `requires_dist` |
| `openapi-core` 0.19.5 | `werkzeug<3.1.2`                             | PyPI `requires_dist` ; amont : `python-openapi/openapi-core#971` (borne posee le 2025-03-12, issue `#938`) |
| `openapi-core` >= 0.20.0 | `werkzeug>=2.1.0`                         | PyPI `requires_dist` ; amont : `python-openapi/openapi-core#1041` (accommodation des types de `werkzeug` 3.1.4 + resolution de la CVE, publiee en 0.20.0) |
| `semantic-kernel` (les 141 versions publiees, 1.48.0 la derniere) | `openapi_core<0.20,>=0.18` | PyPI `requires_dist`, mesure exhaustive sur les 141 versions |
| `werkzeug` >= 3.1.4 | corrige `CVE-2025-66221` (`GHSA-hgf8-39gv-g3f2`) | `pallets/werkzeug` 3.1.4 ; OSV |

Consequence mesuree : **aucune version publiee de `semantic-kernel` n'admet
`openapi-core>=0.20`** (la borne haute est `<0.20` sur les 123 versions qui
dependent d'`openapi-core` ; les 18 autres sont des `dev` sans dependance).
Comme `openapi-core 0.19.5` est la seule version de la serie 0.19 qui borne
`werkzeug`, et que `openapi-core>=0.20.0` n'est accessible qu'avec une
`semantic-kernel` qui l'admet, la combination demandee par #31519
(`werkzeug>=3.1.9` **et** `semantic-kernel`) est **insatisfiable en amont
aujourd'hui**. Ce n'est pas une hypothese de travail : c'est le resultat du
recensement.

USAGE
-----
    python scripts/ci/check_learning_lock_constraints.py
    python scripts/ci/check_learning_lock_constraints.py --json
    python scripts/ci/check_learning_lock_constraints.py --matrix
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
DEFAULT_LOCK = (
    REPO_ROOT / "docker-configurations" / "notebook-runner" / "requirements-learning.lock.txt"
)

# L'organe des versions de bibliotheques (#23073) : la comparaison de versions
# passe par lui, jamais par une comparaison de chaines.
sys.path.insert(0, str(REPO_ROOT / "scripts" / "notebook_tools"))
from check_lib_versions import compare_versions  # noqa: E402

MEASURED_ON = "2026-12-11"

#: `openapi-core` 0.19.5 borne `werkzeug` a cette version exclusive.
OPENAPI_0195_WERKZEUGG_UPPER = "3.1.2"
#: `openapi-core>=0.20.0` accepte `werkzeug` a partir de cette version.
OPENAPI_0200_WERKZEUGG_LOWER = "2.1.0"
#: `werkzeug` corrige `CVE-2025-66221` a partir de cette version.
WERKZEUGG_CVE_FIXED_IN = "3.1.4"
#: Borne haute que TOUTE version publiee de `semantic-kernel` impose a
#: `openapi-core` (mesure exhaustive des 141 versions publiees).
SEMANTIC_KERNEL_OPENAPI_UPPER = "0.20"
#: Version d'`openapi-core` a partir de laquelle la borne `werkzeug` change.
OPENAPI_BOUND_CHANGE = "0.20.0"

#: Paquets dont la presence retreint le verrou.
WATCHED = ("werkzeug", "openapi-core", "semantic-kernel")

_PIN = re.compile(r"^(?P<name>[A-Za-z0-9][A-Za-z0-9._-]*)==(?P<version>[^\s\\]+)")

#: Les deux sources dont le verrou **enregistre l'empreinte** dans son
#: en-tete : c'est le contrat meme du verrou (« GENERE par uv, a partir de
#: requirements-learning.txt, lui-meme projection du manifeste consolide »).
#: Un verrou qui ne declare pas ses sources n'est pas comparable a elles.
SOURCE_ROOTS = {
    "requirements-learning.txt": REPO_ROOT / "docker-configurations" / "notebook-runner",
    "manifeste-dependances.json": REPO_ROOT / "docs" / "curriculum",
}

#: Politique declaree de l'image : les paquets installes par un pas `pip`
#: separe sont **absents du verrou** par construction -- ils ne doivent pas
#: etre comptes comme des exigences non epinglees.
DEFAULT_POLICY = (
    REPO_ROOT / "docker-configurations" / "notebook-runner" / "learning_image_policy.json"
)

#: Une exigence du fichier d'exigences : `nom` puis, facultativement, le
#: specificateur (`>=1.0`, `==1.26.0`).
_REQ = re.compile(r"^(?P<name>[A-Za-z0-9][A-Za-z0-9._-]*)\s*(?P<spec>[<>=!~].*)?$")

#: Une ligne d'en-tete du verrou : `# <fichier> sha256 : <empreinte>`.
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


def parse_requirements(text: str) -> dict[str, str]:
    """Exigences directes d'un fichier d'exigences : nom -> specificateur.

    Les commentaires (`#`), les options de pip (`--index-url`, `-r ...`) et
    les lignes vides sont ignores ; le nom est normalise (PEP 503). Le
    specificateur est vide quand l'exigence n'en porte pas.
    """
    requirements: dict[str, str] = {}
    for raw in text.splitlines():
        line = raw.split("#", 1)[0].strip()
        if not line or line.startswith("-"):
            continue
        match = _REQ.match(line)
        if not match:
            continue
        requirements[_normalize(match.group("name"))] = (match.group("spec") or "").strip()
    return requirements


def parse_recorded_fingerprints(text: str) -> dict[str, str]:
    """Empreintes que le verrou **enregistre** pour ses sources.

    Le verrou uv ecrit dans son en-tete une ligne par source :

        # requirements-learning.txt   sha256 : 0fa2aafd...

    C'est la declaration meme du contrat « le verrou est la projection de
    ces sources » : sans ces lignes, le verrou n'est comparable a rien.
    """
    recorded: dict[str, str] = {}
    for line in text.splitlines():
        match = _FINGERPRINT.match(line.strip())
        if match:
            recorded[match.group("what")] = match.group("digest")
    return recorded


def _sha256_of_file(path: Path) -> str:
    """SHA-256 du contenu d'un fichier (lecture par blocs)."""
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def _resolve_source(name: str) -> Path | None:
    """Retrouve le chemin d'une source nommee dans l'en-tete du verrou."""
    root = SOURCE_ROOTS.get(name)
    if root is not None:
        candidate = root / name
        return candidate if candidate.is_file() else None
    for directory in SOURCE_ROOTS.values():
        candidate = directory / name
        if candidate.is_file():
            return candidate
    return None


def _policy_exemptions(policy_path: Path) -> set[str]:
    """Paquets dont l'absence dans le verrou est **voulue** par la politique.

    `pip_installed` : installes par un pas `pip` separe, donc absents du
    verrou par construction. `exclude` : ecarte du manifeste, donc absents
    du fichier d'exigences.
    """
    exempt: set[str] = set()
    if not policy_path.is_file():
        return exempt
    try:
        policy = json.loads(policy_path.read_text(encoding="utf-8"))
    except (json.JSONDecodeError, OSError):
        return exempt
    for section in ("pip_installed", "exclude"):
        for entry in policy.get(section, []):
            package = entry.get("package")
            if package:
                exempt.add(_normalize(package))
    return exempt


def _note_empreintes_absentes() -> dict:
    """Note N3 : le verrou n'enregistre aucune empreinte de ses sources.

    Un seul endroit pour ce texte : la note est produite par `classify_drift`
    quand elle est appelee avec un en-tete vide, et par `_drift_verdict` quand
    elle s'arrete avant. Elle dit ce qui n'est **pas** mesure : l'absence
    d'empreinte ne prouve pas l'absence de derive.
    """
    return {
        "rule": "N3",
        "summary": "le verrou n'enregistre pas les empreintes de ses sources",
        "detail": (
            "l'en-tete ne porte aucune ligne `sha256` : ce verrou n'est pas "
            "comparable a ses sources, la derive n'est donc pas mesuree "
            "(elle n'est pas pour autant absente)."
        ),
    }


def classify_drift(
    pinned: dict[str, str],
    recorded: dict[str, str],
    requirements: dict[str, str],
    current_digests: dict[str, str],
    exempt: set[str],
) -> dict:
    """Verdict de derive du verrou par rapport a ses sources. Fonction pure.

    Trois classes, jamais melangees :

    * **R5** -- l'empreinte d'une source enregistree dans l'en-tete du
      verrou ne correspond plus au fichier courant : le verrou n'est plus
      la projection de ses sources.
    * **R6** -- une exigence du fichier d'exigences n'a pas d'epinglage
      dans le verrou : l'image n'installera pas ce paquet.
    * **R7** -- le verrou epingle une version que le fichier d'exigences
      fixe autrement : les deux ne decrivent pas le meme etat.

    Retourne `{"errors": [...], "warnings": [...], "notes": [...]}`.
    """
    errors: list[dict] = []
    warnings: list[dict] = []
    notes: list[dict] = []

    # R5 -- derive des sources.
    for name in sorted(recorded):
        current = current_digests.get(name)
        if current is None:
            warnings.append(
                {
                    "rule": "R5",
                    "summary": f"source `{name}` introuvable : derive non mesurable",
                    "detail": (
                        f"l'en-tete du verrou enregistre l'empreinte de `{name}`, "
                        "mais le fichier n'est pas a la place attendue : la derive "
                        "ne peut pas etre mesuree, elle n'est pas pour autant "
                        "absente."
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
    for name, spec in sorted(requirements.items()):
        if not spec.startswith("==") or name not in pinned or name in exempt:
            continue
        wanted = spec[2:].strip()
        if pinned[name] != wanted:
            contradicted.append((name, wanted, pinned[name]))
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

    if not recorded:
        notes.append(_note_empreintes_absentes())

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


def _drift_verdict(lock_text: str, pinned: dict[str, str]) -> dict:
    """Verdict de derive du verrou, mesure sur disque.

    Le verrou declare ses sources dans son en-tete (empreintes) ; ce sont ces
    sources, et elles seules, qui sont comparees au courant. Un verrou qui
    ne declare rien n'est compare a rien : le verdict est vide, et une note
    le dit.
    """
    recorded = parse_recorded_fingerprints(lock_text)
    if not recorded:
        # Rien a comparer : le verdict de derive est vide, mais la note N3 le
        # dit. Sans elle, une en-tete absent ou mal forme se lirait comme une
        # derive mesuree et saine (#32490).
        return {"errors": [], "warnings": [], "notes": [_note_empreintes_absentes()]}

    current_digests: dict[str, str] = {}
    requirements: dict[str, str] = {}
    for name in recorded:
        path = _resolve_source(name)
        if path is None:
            continue
        current_digests[name] = _sha256_of_file(path)
        if name.endswith(".txt"):
            requirements = parse_requirements(path.read_text(encoding="utf-8"))

    exempt = _policy_exemptions(DEFAULT_POLICY)
    return classify_drift(pinned, recorded, requirements, current_digests, exempt)


def _matrix_rows() -> list[dict]:
    """La matrice des bornes amont, avec sa source, pour l'affichage."""
    return [
        {
            "package": "openapi-core",
            "versions": "0.19.0 - 0.19.4",
            "bound": "werkzeug (sans borne)",
            "source": "PyPI `requires_dist` (mesure 2026-12-11)",
        },
        {
            "package": "openapi-core",
            "versions": "0.19.5",
            "bound": f"werkzeug<{OPENAPI_0195_WERKZEUGG_UPPER}",
            "source": "PyPI ; amont `python-openapi/openapi-core#971` (2025-03-12, "
            "issue `#938`)",
        },
        {
            "package": "openapi-core",
            "versions": ">= 0.20.0",
            "bound": f"werkzeug>={OPENAPI_0200_WERKZEUGG_LOWER}",
            "source": "PyPI ; amont `python-openapi/openapi-core#1041` (types "
            "`werkzeug` 3.1.4 + CVE-2025-66221)",
        },
        {
            "package": "semantic-kernel",
            "versions": "les 141 versions publiees (1.48.0 la derniere)",
            "bound": f"openapi_core<{SEMANTIC_KERNEL_OPENAPI_UPPER},>=0.18",
            "source": "PyPI `requires_dist`, mesure exhaustive du 2026-12-11",
        },
        {
            "package": "werkzeug",
            "versions": ">= 3.1.4",
            "bound": "corrige CVE-2025-66221 (GHSA-hgf8-39gv-g3f2)",
            "source": "`pallets/werkzeug` 3.1.4 ; OSV",
        },
    ]


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Garde-fou des contraintes du verrou d'exigences de l'image "
        "d'apprentissage (#31519)."
    )
    parser.add_argument(
        "--lock",
        type=Path,
        default=DEFAULT_LOCK,
        help="chemin du verrou a verifier (defaut : requirements-learning.lock.txt)",
    )
    parser.add_argument("--json", action="store_true", help="sortie machine (JSON)")
    parser.add_argument(
        "--matrix",
        action="store_true",
        help="affiche la matrice des bornes amont mesuree et sort",
    )
    args = parser.parse_args(argv)

    if args.matrix:
        if args.json:
            print(json.dumps({"measured_on": MEASURED_ON, "matrix": _matrix_rows()}, indent=2))
        else:
            print(f"Matrice des bornes amont mesuree le {MEASURED_ON} :")
            for row in _matrix_rows():
                print(f"  - {row['package']} {row['versions']} -> {row['bound']}")
                print(f"      source : {row['source']}")
        return 0

    if not args.lock.is_file():
        print(f"ERREUR : verrou introuvable : {args.lock}", file=sys.stderr)
        return 2

    pinned = parse_lock(args.lock.read_text(encoding="utf-8"))
    verdict = _classify(pinned)
    drift = _drift_verdict(args.lock.read_text(encoding="utf-8"), pinned)
    verdict["errors"].extend(drift["errors"])
    verdict["warnings"].extend(drift["warnings"])
    verdict["notes"].extend(drift["notes"])
    facts = {name: pinned.get(name) for name in WATCHED}

    if args.json:
        print(
            json.dumps(
                {
                    "lock": str(args.lock),
                    "measured_on": MEASURED_ON,
                    "pinned": facts,
                    "errors": verdict["errors"],
                    "warnings": verdict["warnings"],
                    "notes": verdict["notes"],
                    "status": "KO" if verdict["errors"] else "OK",
                },
                indent=2,
            )
        )
        return 1 if verdict["errors"] else 0

    print(f"Verrou : {args.lock}")
    print(f"Epinglages surveilles : {facts}")
    for entry in verdict["notes"]:
        print(f"  [note {entry['rule']}] {entry['summary']}")
        print(f"      {entry['detail']}")
    for entry in verdict["warnings"]:
        print(f"  [AVERTISSEMENT {entry['rule']}] {entry['summary']}")
        print(f"      {entry['detail']}")
    for entry in verdict["errors"]:
        print(f"  [ERREUR {entry['rule']}] {entry['summary']}")
        print(f"      {entry['detail']}")
    if verdict["errors"]:
        print(
            f"VERDICT : KO -- {len(verdict['errors'])} contrainte(s) non satisfaite(s) "
            "dans le verrou."
        )
        return 1
    print(
        f"VERDICT : OK -- le verrou est coherent "
        f"({len(verdict['warnings'])} avertissement(s))."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
