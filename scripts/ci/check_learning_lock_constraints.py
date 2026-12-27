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
`shapely`, `xgboost`) — dont `geopandas`, `pyproj` et `shapely`, importes par
les carnets SIG de #32215, qui s'arretent a la cellule 1 dans l'image
construite le 2026-12-15.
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

La scission (cible T7 de #26364)
---------------------------------
Les **decisions** de ce garde-fou vivent dans un module pur,
`scripts/ci/learning_lock_constraints_decide.py` : il ne parle ni au disque,
ni a l'horloge, ni au reseau, ni a la politique de l'image -- les lectures
lui sont injectees. L'organe garde les **effets** (lecture du verrou, de ses
sources, de la politique, ligne de commande). Le module n'importe jamais
l'organe : la dependance va dans un seul sens.

Pourquoi : l'organe de cette PR mesurait **887 lignes** sur le plafond des
800 (`scripts/tests/test_script_size_ratchet.py`), sans marge pour les
corrections que la revue demandait. La scission sort les decisions : l'organe
passe a **402 lignes**, le module en fait 568.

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
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]

DEFAULT_LOCK = (
    REPO_ROOT / "docker-configurations" / "notebook-runner" / "requirements-learning.lock.txt"
)

SOURCE_ROOTS = {
    "requirements-learning.txt": REPO_ROOT / "docker-configurations" / "notebook-runner",
    "manifeste-dependances.json": REPO_ROOT / "docs" / "curriculum",
}

DEFAULT_POLICY = (
    REPO_ROOT / "docker-configurations" / "notebook-runner" / "learning_image_policy.json"
)

# Le module pur des DECISIONS (cible T7 de #26364) : la dependance va dans
# un seul sens -- le module n'importe jamais l'organe. Les lectures (verrou,
# sources, politique) restent ici ; les decisions sont la-bas.
_CI_DIR = Path(__file__).resolve().parent
if str(_CI_DIR) not in sys.path:
    sys.path.insert(0, str(_CI_DIR))

try:
    import learning_lock_constraints_decide as _decide
except ImportError:  # pragma: no cover - repli quand le module est importe en paquet
    from scripts.ci import learning_lock_constraints_decide as _decide  # type: ignore[no-redef]

#: Re-exports : les appelants (et les temoins) continuent de nommer les
#: decisions par leur nom, sans savoir ou elles vivent.
MEASURED_ON = _decide.MEASURED_ON
WATCHED = _decide.WATCHED
OPENAPI_0195_WERKZEUGG_UPPER = _decide.OPENAPI_0195_WERKZEUGG_UPPER
OPENAPI_0200_WERKZEUGG_LOWER = _decide.OPENAPI_0200_WERKZEUGG_LOWER
WERKZEUGG_CVE_FIXED_IN = _decide.WERKZEUGG_CVE_FIXED_IN
SEMANTIC_KERNEL_OPENAPI_UPPER = _decide.SEMANTIC_KERNEL_OPENAPI_UPPER
OPENAPI_BOUND_CHANGE = _decide.OPENAPI_BOUND_CHANGE
_normalize = _decide._normalize
parse_lock = _decide.parse_lock
parse_requirements = _decide.parse_requirements
parse_requirements_report = _decide.parse_requirements_report
parse_recorded_fingerprints = _decide.parse_recorded_fingerprints
classify_drift = _decide.classify_drift
_classify = _decide._classify
_note_empreintes_absentes = _decide._note_empreintes_absentes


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


def _policy_illisible(policy_path: Path) -> bool:
    """La politique declaree de l'image est-elle lisible ?

    Une politique absente ou mal formee laisse les exemptions **inconnues** :
    les paquets installes par un pas `pip` separe paraitraient alors des
    exigences sans epinglage. Le verdict le dit (R6) plutot que de rendre
    un KO muet sur une politique qu'il n'a pas lue.
    """
    if not policy_path.is_file():
        return True
    try:
        json.loads(policy_path.read_text(encoding="utf-8"))
    except (json.JSONDecodeError, OSError):
        return True
    return False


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


def _drift_verdict(lock_text: str, pinned: dict[str, str]) -> dict:
    """Verdict de derive du verrou, mesure sur disque.

    Le verrou declare ses sources dans son en-tete (empreintes) ; ce sont ces
    sources, et elles seules, qui sont comparees au courant. Un verrou qui
    ne declare rien n'est compare a rien : son etat n'est pas verifie, et le
    garde le dit (N3, une **erreur**).
    """
    recorded = parse_recorded_fingerprints(lock_text)
    if not recorded:
        # Rien a comparer : le verdict de derive ne peut pas etre etabli.
        # L'absence d'empreinte est une verification absente, pas une
        # verification reussie : l'entree N3 **bloque** (#32490).
        return {"errors": [_note_empreintes_absentes()], "warnings": [], "notes": []}

    current_digests: dict[str, str] = {}
    requirements: dict[str, str] = {}
    unread: tuple[str, ...] = ()
    for name in recorded:
        path = _resolve_source(name)
        if path is None:
            continue
        current_digests[name] = _sha256_of_file(path)
        if name.endswith(".txt"):
            requirements, unread_lines = parse_requirements_report(
                path.read_text(encoding="utf-8")
            )
            unread = tuple(unread_lines)

    exempt = _policy_exemptions(DEFAULT_POLICY)
    verdict = classify_drift(
        pinned, recorded, requirements, current_digests, exempt, unread=unread
    )
    if _policy_illisible(DEFAULT_POLICY):
        verdict["errors"].append(
            {
                "rule": "R6",
                "summary": "la politique de l'image n'a pas ete lue : les exemptions sont inconnues",
                "detail": (
                    f"{DEFAULT_POLICY} est absent ou illisible : les paquets "
                    "installes par un pas `pip` separe ne sont plus exemptes, "
                    "et R6 n'a plus de base pour conclure. La lecture de la "
                    "politique fait partie du verdict."
                ),
            }
        )
    return verdict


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

    lock_text = args.lock.read_text(encoding="utf-8")
    pinned = parse_lock(lock_text)
    verdict = _classify(pinned)
    drift = _drift_verdict(lock_text, pinned)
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
        f"VERDICT : OK -- le verrou est coherent (derive mesuree, "
        f"{len(verdict['warnings'])} avertissement(s))."
    )
    return 0


# Le module pur des DECISIONS (cible T7 de #26364) : la dependance va dans
# un seul sens -- le module n'importe jamais l'organe. Les lectures (verrou,
# sources, politique) restent ici ; les decisions sont la-bas.
_CI_DIR = Path(__file__).resolve().parent
if str(_CI_DIR) not in sys.path:
    sys.path.insert(0, str(_CI_DIR))

try:
    import learning_lock_constraints_decide as _decide
except ImportError:  # pragma: no cover - repli quand le module est importe en paquet
    from scripts.ci import learning_lock_constraints_decide as _decide  # type: ignore[no-redef]

#: Re-exports : les appelants (et les temoins) continuent de nommer les
#: decisions par leur nom, sans savoir ou elles vivent.
MEASURED_ON = _decide.MEASURED_ON
WATCHED = _decide.WATCHED
_normalize = _decide._normalize
parse_lock = _decide.parse_lock
parse_requirements = _decide.parse_requirements
parse_requirements_report = _decide.parse_requirements_report
parse_recorded_fingerprints = _decide.parse_recorded_fingerprints
classify_drift = _decide.classify_drift
_classify = _decide._classify
_note_empreintes_absentes = _decide._note_empreintes_absentes


if __name__ == "__main__":
    sys.exit(main())
