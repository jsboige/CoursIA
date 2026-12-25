#!/usr/bin/env python
"""Module construction de l'organe manifeste des dependances (#27544).

Scission du 20/11 (#26364, cliquet de taille des scripts) : le module
d'origine depassait le plafond des scripts neufs. Les responsabilites
sont separees, la facade `dependency_manifest.py` garde le chemin
d'appel et re-expose l'API.

Tranche T7 (second passage, #26364) : la COUCHE DE DECISION de la
construction du manifeste sort dans `dependency_manifest_build.py`. Cet
organe garde ce qui parle au MONDE -- la lecture de la politique versionnee,
`git ls-files`, la lecture des carnets, des fichiers de dependances, des
fichiers de code compagnon et des `pyproject.toml`, le SHA de HEAD, le
recensement #23073 -- et appelle le module pour tout ce qui se DECIDE.

Les noms de la facade (`is_dependency_file`, `_specifier_bounds`,
`_specifiers_compatible`, `_propose_resolution`, `_record_endpoints`,
`_record_service_calls`) sont re-exposes ici : ils sont desormais decides
par le module, mais la facade n a pas change de chemin d'appel.
"""
from __future__ import annotations

import sys
from pathlib import Path

_TOOLS_DIR = Path(__file__).resolve().parent.parent
if str(_TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(_TOOLS_DIR))

from dependances import dependency_manifest_build as manifest_build
from dependances.dependency_manifest_build import (  # noqa: F401 - re-exports pour la facade
    _propose_resolution,
    _record_endpoints,
    _record_service_calls,
    _specifier_bounds,
    _specifiers_compatible,
    is_dependency_file,
)
from dependances.dependency_manifest_lecture import (
    _LIB_VERSIONS_IMPORT_ERROR,
    _REPO_ROOT,
    _VERSION_FALLBACK_CALLS,
    _companion_sources,
    _notebook_payload,
    _python_constraints,
    git_ls_files,
    git_sha,
    load_lib_manifest,
    load_policy,
    read_requirements,
    run_census,
)
from dependances.dependency_manifest_rendu import _census_summary


def _census(repo_root: Path) -> tuple[dict | None, str]:
    """Le recensement #23073 des versions chargees par les carnets.

    C'est une MESURE, pas une decision : elle est lue ici et passee au
    module. Une degrade est signalee, jamais avalee.
    """
    if run_census is None or load_lib_manifest is None:
        return None, (
            "check_lib_versions indisponible : "
            f"{_LIB_VERSIONS_IMPORT_ERROR}"
        )
    try:
        manifest = load_lib_manifest(
            _REPO_ROOT / "scripts/notebook_tools/lib_versions_manifest.json"
        )
        return run_census(repo_root, manifest), ""
    except Exception as exc:  # noqa: BLE001 - la degrade du recensement est signalee
        return None, f"{type(exc).__name__}: {exc}"


def build_manifest(repo_root: Path) -> dict:
    """Construit le manifeste complet (donnees brutes, sans rendu).

    L'organe LIT le monde, le module DECIDE : ce qui se decide vit dans
    `dependency_manifest_build.py`, ce qui se mesure vit ici.
    """
    _VERSION_FALLBACK_CALLS.clear()
    policy = load_policy(repo_root)
    tracked = git_ls_files(repo_root)

    def _recensement() -> tuple[dict | None, str]:
        """Le recensement et son resume, lus quand le module les demande."""
        census, census_error = _census(repo_root)
        return _census_summary(census), census_error

    manifest = manifest_build.build_manifest(
        policy=policy,
        tracked=tracked,
        read_notebook=lambda relative: _notebook_payload(repo_root / relative),
        read_companions=lambda names: _companion_sources(repo_root, names),
        read_requirements=lambda relative, group: read_requirements(
            repo_root, relative, group
        ),
        read_constraints=lambda relative: _python_constraints(repo_root, relative),
        # #26364 (T7) : le recensement puis le SHA de HEAD sont LUS quand le
        # module les demande, une fois toutes les lectures faites -- l'ordre de
        # l'organe d'avant l'extraction. Une lecture qui leve court avant eux.
        generated_from=lambda: git_sha(repo_root),
        read_census=_recensement,
    )
    # Le nombre de replis de normalisation est une MESURE : le compteur vit
    # dans l'organe natif des versions, il est lu apres la decision.
    manifest["counts"]["version_normalization_fallbacks"] = len(
        _VERSION_FALLBACK_CALLS
    )
    return manifest

