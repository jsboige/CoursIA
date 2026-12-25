#!/usr/bin/env python
"""Module de DECISION de la construction du manifeste des dependances (#26364, T7).

L'organe `dependency_manifest_construction.py` parle au MONDE : il lit la
politique, interroge git, lit les carnets, les fichiers de dependances, les
fichiers de code compagnon et les `pyproject.toml`, il lit le SHA de HEAD et
lance le recensement #23073. Ce module ne parle a PERSONNE : il ne lit aucun
fichier, n'interroge aucun depot, ne consulte aucune horloge, n'ecrit aucune
ligne de journal -- il DECIDE, a partir des mesures que l organe lui injecte.

Il decide du CLASSEMENT des fichiers de dependances, du REGROUPEMENT par
repertoire et de l'HERITAGE des dependances, de l'UNICITE des noms de code
compagnon, des FAITS d'un carnet, du VERDICT d'un groupe et de ses MOTIFS,
des CONFLITS de versions et de leur RESOLUTION, du MANIFESTE CONSOLIDE et des
COMPTEURS. Il ne rend aucun code de sortie, n'ecrit aucun fichier et
n'imprime aucune ligne : il n'importe jamais l'organe.
"""
from __future__ import annotations

import re
from collections import defaultdict
from pathlib import PurePath, PurePosixPath
from typing import Callable

from dependances import dependency_manifest_lecture as lecture
from dependances import dependency_manifest_rendu as rendu

#: Extensions des fichiers de dependances, toutes conventions de nom confondues.
_DEPENDENCY_FILE_SUFFIXES = (".txt", ".yml", ".yaml")

#: Convention `<Carnet>-requirements.txt` (serie `SciencesCalcul/Mathematiques/Noeuds`), avec
#: ses variantes suffixees et sa forme conda. Le nom du carnet precede un tiret.
_NOTEBOOK_PREFIXED_DEPENDENCY = re.compile(
    r"-(?:requirements|environment)(?:-[A-Za-z0-9_.]+)?\.(?:txt|ya?ml)$"
)


def is_dependency_file(path: str) -> bool:
    """Vrai si ``path`` declare des dependances, quelle que soit sa convention.

    Deux conventions coexistent : le fichier de serie et le fichier rattache a
    un carnet. Lire l'une sans l'autre laisse une serie hors du manifeste
    (#28878) : les deux sont lues ici, en un seul endroit.

    ``path`` vient parfois d'un appelant qui l'ecrit avec le separateur de
    sa plateforme : le nom du fichier se lit avec le separateur de la
    PLATEFORME (``PurePath``), comme l'organe d'avant l'extraction lisait
    ``Path(path).name``. ``PurePosixPath`` y est aveugle sous Windows.
    """
    name = PurePath(path).name
    if not name.endswith(_DEPENDENCY_FILE_SUFFIXES):
        return False
    if name.startswith(("requirements", "environment")):
        return True
    return _NOTEBOOK_PREFIXED_DEPENDENCY.search(name) is not None


def _record_endpoints(
    entry: lecture.Group, source: str, local_ports: dict, services: dict
) -> None:
    """Note les endpoints vises et les services qu'ils nomment."""
    for host, port in lecture._endpoints(source):
        endpoint = f"{host}:{port}" if port else host
        if host.lower() in lecture.LOCAL_HOSTS:
            if endpoint not in entry.local_endpoints:
                entry.local_endpoints.append(endpoint)
            if port and port in local_ports:
                service = local_ports[port]
                if service not in entry.network_services:
                    entry.network_services.append(service)
            continue
        service = services.get(host.lower())
        if service and service not in entry.network_services:
            entry.network_services.append(service)


def _record_service_calls(entry: lecture.Group, source: str) -> None:
    """Note les appels de service et ceux dont la cible n'est pas lisible."""
    total, dynamic = lecture._service_calls(source)
    entry.service_calls += total
    entry.dynamic_service_calls += dynamic


def _specifier_bounds(spec: str) -> dict:
    """Decoupe un specification PEP 440 en bornes elementaires.

    Les bornes gardent leur **exclusivite** : `>=2.0` contre `<2.0` est un
    intervalle **vide** (#27544).
    """
    bounds: dict = {
        "lower": "",
        "upper": "",
        "exact": "",
        "excludes": [],
        "lower_inclusive": True,
        "upper_inclusive": True,
    }
    for part in (spec or "").split(","):
        part = part.strip()
        if not part:
            continue
        match = re.match(r"^(==|!=|>=|<=|~=|>|<)\s*([^\s,]+)$", part)
        if not match:
            continue
        operator, version = match.groups()
        if operator == "==":
            bounds["exact"] = version
        elif operator == "!=":
            bounds["excludes"].append(version)
        elif operator in (">=", ">"):
            bounds["lower"], bounds["lower_inclusive"] = _tighter_lower(
                bounds["lower"],
                bounds["lower_inclusive"],
                version,
                operator == ">=",
            )
        elif operator in ("<=", "<"):
            bounds["upper"], bounds["upper_inclusive"] = _tighter_upper(
                bounds["upper"],
                bounds["upper_inclusive"],
                version,
                operator == "<=",
            )
        elif operator == "~=":
            bounds["lower"], bounds["lower_inclusive"] = _tighter_lower(
                bounds["lower"], bounds["lower_inclusive"], version, True
            )
    return bounds


def _bounds_key(bound: dict) -> tuple:
    """Cle d'equivalence de deux specifications : memes bornes EFFECTIVES.

    La normalisation de version vient de l'organe natif (#23073) ; l'exclusivite
    des bornes en fait partie : `>=2.0` et `>2.0` different.
    """
    return (
        lecture._norm_ver(bound["exact"]),
        lecture._norm_ver(bound["lower"]),
        bound.get("lower_inclusive", True),
        lecture._norm_ver(bound["upper"]),
        bound.get("upper_inclusive", True),
        tuple(sorted(lecture._norm_ver(item) for item in bound["excludes"])),
    )


def _tighter_lower(
    current: str, current_inclusive: bool, candidate: str, candidate_inclusive: bool
) -> tuple[str, bool]:
    """La borne inferieure la plus stricte, exclusivite comprise.

    A version egale, la borne **exclusive** l'emporte : `>2.0` est plus
    stricte que `>=2.0`.
    """
    if not candidate:
        return current, current_inclusive
    if not current:
        return candidate, candidate_inclusive
    order = lecture._compare(candidate, current)
    if order > 0:
        return candidate, candidate_inclusive
    if order == 0 and not candidate_inclusive:
        return current, False
    return current, current_inclusive


def _tighter_upper(
    current: str, current_inclusive: bool, candidate: str, candidate_inclusive: bool
) -> tuple[str, bool]:
    """La borne superieure la plus stricte, exclusivite comprise."""
    if not candidate:
        return current, current_inclusive
    if not current:
        return candidate, candidate_inclusive
    order = lecture._compare(candidate, current)
    if order < 0:
        return candidate, candidate_inclusive
    if order == 0 and not candidate_inclusive:
        return current, False
    return current, current_inclusive


def _strictest_lower(bounds: dict[str, dict], distinct: list[str]) -> tuple[str, bool]:
    """La borne inferieure la plus stricte du lot, exclusivite comprise.

    Reprend `_tighter_lower` sur chaque jeu de bornes : la valeur la plus
    haute l'emporte, et a version egale la borne **exclusive** l'emporte.
    """
    lower, inclusive = "", True
    for spec in distinct:
        bound = bounds[spec]
        if not bound["lower"]:
            continue
        lower, inclusive = _tighter_lower(
            lower,
            inclusive,
            bound["lower"],
            bound.get("lower_inclusive", True),
        )
    return lower, inclusive


def _strictest_upper(bounds: dict[str, dict], distinct: list[str]) -> tuple[str, bool]:
    """La borne superieure la plus stricte du lot, exclusivite comprise."""
    upper, inclusive = "", True
    for spec in distinct:
        bound = bounds[spec]
        if not bound["upper"]:
            continue
        upper, inclusive = _tighter_upper(
            upper,
            inclusive,
            bound["upper"],
            bound.get("upper_inclusive", True),
        )
    return upper, inclusive


def _specifiers_compatible(left: dict, right: dict) -> bool:
    """Deux jeux de bornes ont-ils une intersection non vide ?"""
    if left["exact"] and right["exact"]:
        return lecture._compare(left["exact"], right["exact"]) == 0
    exact = left["exact"] or right["exact"]
    lower, lower_inclusive = _tighter_lower(
        left["lower"],
        left.get("lower_inclusive", True),
        right["lower"],
        right.get("lower_inclusive", True),
    )
    upper, upper_inclusive = _tighter_upper(
        left["upper"],
        left.get("upper_inclusive", True),
        right["upper"],
        right.get("upper_inclusive", True),
    )
    if lower and upper:
        order = lecture._compare(lower, upper)
        if order > 0:
            return False
        if order == 0 and not (lower_inclusive and upper_inclusive):
            # Intervalle VIDE : `>=2.0` contre `<2.0` ne laisse aucune
            # version ; `>2.0` contre `>=2.0` n'est pas un vide (#27544).
            return False
    if exact:
        if lower and lecture._compare(exact, lower) < 0:
            return False
        if upper and lecture._compare(exact, upper) > 0:
            return False
        if lower and lecture._compare(exact, lower) == 0 and not lower_inclusive:
            return False
        if upper and lecture._compare(exact, upper) == 0 and not upper_inclusive:
            return False
        for excluded in left["excludes"] + right["excludes"]:
            if excluded == exact:
                return False
    return True


def build_manifest(
    policy: dict,
    tracked: list[str],
    read_notebook: Callable[[str], dict | None],
    read_companions: Callable[[set[str]], list[tuple[str, str]]],
    read_requirements: Callable[[str, str], list[lecture.Requirement]],
    read_constraints: Callable[[str], list[tuple[str, str]]],
    generated_from: Callable[[], str],
    read_census: Callable[[], tuple[dict | None, str]],
) -> dict:
    """Construit le manifeste complet (donnees brutes, sans rendu).

    Les lecteurs read_notebook, read_companions, read_requirements et
    read_constraints sont ceux de l organe : ils lisent le monde et rendent la
    mesure ; ce module n en fait qu un usage.

    L ORDRE des mesures est celui de l organe d avant l extraction :
    ``read_census`` (le recensement et son erreur) puis ``generated_from``
    (le SHA de HEAD) sont des APPELABLES, demandes une fois toutes les
    lectures faites -- une lecture qui leve court avant eux.
    """
    gpu_re = re.compile("|".join(policy["gpu"]["markers"]), re.IGNORECASE)
    heavy = policy["heavy_distributions"]["entries"]
    licensed = policy["licenses"]["entries"]
    optional_markers = policy["optional_file_markers"]["markers"]
    services = policy["container_services"]["entries"]
    local_ports = policy["local_ports"]["entries"]
    canonical_python = policy["canonical_python_by_kernelspec"]["entries"]
    ambiguous_python = policy["canonical_python_by_kernelspec"].get("ambiguous", {})

    notebooks = [f for f in tracked if f.endswith(".ipynb")]
    dependency_files = [f for f in tracked if is_dependency_file(f)]

    # --- groupes (repertoires qui portent directement des carnets ou deps) ---
    groups: dict[str, lecture.Group] = {}

    def group_entry(path: str) -> lecture.Group:
        directory = str(PurePosixPath(path).parent).replace("\\", "/")
        if directory not in groups:
            series, subseries = lecture._split_series(directory)
            groups[directory] = lecture.Group(
                path=directory, series=series, subseries=subseries
            )
        return groups[directory]

    notebook_groups: dict[str, str] = {}
    for relative in notebooks:
        if not relative.startswith(lecture.NOTEBOOKS_ROOT + "/"):
            continue
        entry = group_entry(relative)
        notebook_groups[relative] = entry.path

    dep_groups: dict[str, str] = {}
    for relative in dependency_files:
        if not relative.startswith(lecture.NOTEBOOKS_ROOT + "/"):
            continue
        entry = group_entry(relative)
        dep_groups[relative] = entry.path

    # --- fichiers de code candidats au role de compagnon --------------------
    # Un carnet cite parfois son moteur par son nom de fichier : on ne retient
    # que les noms **uniques** -- un nom ambigu (`utils.py`) ne designe aucun
    # moteur et ne doit pas etre lu comme tel.
    code_files: dict[str, list[str]] = defaultdict(list)
    for relative in tracked:
        if not relative.startswith(lecture.NOTEBOOKS_ROOT + "/"):
            continue
        if not relative.endswith(lecture.COMPANION_CODE_SUFFIXES):
            continue
        name = PurePosixPath(relative).name
        code_files[name].append(relative)
        code_files[name[: -len(PurePosixPath(name).suffix)]].append(relative)
    companion_by_name = {
        name: paths[0] for name, paths in code_files.items() if len(paths) == 1
    }

    # --- carnets : famille de noyau et besoins -------------------------------
    for relative in notebooks:
        entry = groups.get(notebook_groups.get(relative, ""))
        if entry is None:
            continue
        payload = read_notebook(relative)
        if payload is None:
            continue
        entry.notebooks.append(relative)
        kernelspec = (payload.get("metadata", {}) or {}).get("kernelspec", {}) or {}
        language = (kernelspec.get("language") or "").strip()
        name = (kernelspec.get("name") or language or "inconnu").strip()
        entry.kernelspecs[name] = entry.kernelspecs.get(name, 0) + 1
        joined = "\n".join(lecture._cell_sources(payload))
        for first, second in lecture.IMPORT_RE.findall(joined):
            module = (first or second or "").split(".")[0]
            if module:
                entry.imports.add(module)
        if gpu_re.search(joined):
            entry.gpu_notebooks.append(relative)
        for variable in lecture.ENV_READ_RE.findall(joined):
            if lecture.ENV_SECRET_NAME_RE.search(variable) and variable not in entry.api_keys:
                entry.api_keys.append(variable)
        _record_endpoints(entry, joined, local_ports, services)
        _record_service_calls(entry, joined)
        for token in lecture.CODE_MENTION_RE.findall(joined):
            companion = companion_by_name.get(token)
            if companion and companion not in entry.companion_files:
                entry.companion_files.append(companion)

    # --- fichiers de code compagnon : les services qu'ils appellent ---------
    # Le carnet appelle son moteur : le service que ce fichier appelle est un
    # besoin du carnet, pas un detail du fichier.
    for entry in groups.values():
        for _relative, source in read_companions(set(entry.companion_files)):
            _record_endpoints(entry, source, local_ports, services)
            _record_service_calls(entry, source)

    # --- fichiers de dependances (heritage des repertoires ancetres) ---------
    for relative, group_path in dep_groups.items():
        groups[group_path].dependency_files.append(relative)
    for group_path, entry in groups.items():
        applicable: list[str] = []
        for relative, dep_group in dep_groups.items():
            if group_path == dep_group or group_path.startswith(dep_group + "/"):
                applicable.append(relative)
        for relative in sorted(applicable):
            entry.requirements.extend(read_requirements(relative, group_path))

    # --- contraintes d'interpreteur -----------------------------------------
    # Deux champs peuvent declarer une contrainte : le plancher d'installation
    # du paquet (`project.requires-python`) et l'env de la serie
    # (`tool.coursia.pinned_env.requires-python`). C'est l'env de la serie qui
    # prime : c'est elle que les carnets traversent.
    for relative in tracked:
        if not relative.endswith("pyproject.toml"):
            continue
        if not relative.startswith(lecture.NOTEBOOKS_ROOT + "/"):
            continue
        constraints = read_constraints(relative)
        if not constraints:
            continue
        directory = str(PurePosixPath(relative).parent).replace("\\", "/")
        target = groups.get(directory)
        if target is None:
            continue
        target.requires_python_constraints = [
            {"field": name, "constraint": value} for name, value in constraints
        ]
        effective_field, effective = constraints[-1]
        target.requires_python = effective
        target.requires_python_source = f"{relative} [{effective_field}]"

    # --- verdicts ------------------------------------------------------------
    import_aliases = {
        lecture._norm_name(module): lecture._norm_name(package)
        for module, package in policy["import_aliases"]["entries"].items()
    }
    for entry in groups.values():
        motifs: list[dict] = []
        verdict = "inclus"
        declared = {requirement.name for requirement in entry.requirements}
        for module in sorted(entry.imports):
            package = import_aliases.get(module)
            if package and package not in declared:
                entry.gaps.append(package)

        families: list[str] = []
        for kernelspec in entry.kernelspecs:
            family = lecture._kernel_family(kernelspec)
            if family not in families:
                families.append(family)
        families_source = "direct" if families else ""
        if not families:
            # Le groupe ne porte directement aucun carnet : sa famille se lit
            # dans ses sous-repertoires (mesure) ; sinon elle reste
            # **inconnue**, ce qui ne vaut pas une exclusion.
            inherited = lecture._descendant_families(entry.path, groups)
            if inherited:
                families = inherited
                families_source = "herite"
        entry.kernel_families = families
        entry.kernel_families_source = families_source or "non mesure"

        if entry.gpu_notebooks:
            motifs.append({
                "origin": "mesure",
                "policy": "gpu",
                "text": (
                    f"GPU requis : marqueur mesure dans {len(entry.gpu_notebooks)} "
                    "carnet(s) de la serie"
                ),
            })
        heavy_found = sorted(
            {
                heavy[req.name]
                for req in entry.requirements
                if req.name in heavy
            }
        )
        if heavy_found:
            motifs.append({
                "origin": "declaration",
                "policy": "heavy_distributions",
                "text": (
                    "taille : distribution(s) lourde(s) hors image CPU legere ("
                    + ", ".join(heavy_found)
                    + ")"
                ),
            })
        licensed_found = sorted(
            {
                licensed[req.name]
                for req in entry.requirements
                if req.name in licensed
            }
        )
        if licensed_found:
            motifs.append({
                "origin": "declaration",
                "policy": "licenses",
                "text": "licence : " + ", ".join(licensed_found),
            })
        optional_files = [
            f
            for f in entry.dependency_files
            if any(
                marker in PurePosixPath(f).name.lower() for marker in optional_markers
            )
        ]
        if optional_files:
            motifs.append({
                "origin": "declaration",
                "policy": "optional_file_markers",
                "text": "fichier de dependances optionnel : "
                + ", ".join(optional_files),
            })
        if entry.network_services:
            motifs.append({
                "origin": "declaration",
                "policy": "container_services",
                "text": "service conteneurise requis (patron Planners) : "
                + ", ".join(sorted(entry.network_services)),
            })
        if not families:
            # Aucune famille observee : c'est une **absence de mesure**, pas une
            # mesure de non-Python. Exclure sur cette base ferait disparaitre
            # des paquets reellement declares (`cross-series/matching-cv`).
            motifs.append({
                "origin": "declaration",
                "policy": "kernel_family_unmeasured",
                "text": (
                    "aucun carnet dans ce groupe ni dans ses sous-repertoires : "
                    "famille de noyau non mesurable ; l'absence de mesure "
                    "n'exclut pas le groupe"
                ),
            })
        elif all(family != "Python" for family in families):
            motifs.append({
                "origin": "mesure",
                "policy": "kernel_family",
                "text": (
                    "noyau non-Python ("
                    + ", ".join(families)
                    + ") : hors image CPU Python"
                ),
            })
        # Conflit de version d'interpreteur : la contrainte effective de la
        # serie vs la version Python canonique de ses noyaux. Le conflit est
        # declare des qu'UN noyau canonique est incompatible.
        if entry.requires_python and entry.kernelspecs:
            bounds = _specifier_bounds(entry.requires_python)
            for kernel in sorted(entry.kernelspecs):
                canonical = canonical_python.get(kernel.lower())
                if canonical is None:
                    note = ambiguous_python.get(kernel.lower())
                    if note:
                        motifs.append({
                            "origin": "declaration",
                            "policy": "canonical_python_by_kernelspec",
                            "text": (
                                "version Python canonique ambigue pour le noyau "
                                f"{kernel} ({note}) : aucun conflit declare"
                            ),
                        })
                    continue
                allowed = _specifiers_compatible(
                    {"exact": "", "lower": canonical, "upper": "", "excludes": []},
                    {
                        "exact": "",
                        "lower": bounds["lower"],
                        "upper": bounds["upper"],
                        "excludes": bounds["excludes"],
                    },
                )
                if not allowed:
                    motifs.append({
                        "origin": "mesure",
                        "policy": "requires_python",
                        "text": (
                            "conflit de versions d'interpreteur : "
                            f"{entry.requires_python_source} exige "
                            f"Python {entry.requires_python}, le noyau "
                            f"canonique {kernel} est Python {canonical}"
                        ),
                    })
                    break
        # Appel de service dont la cible n'est pas lisible : le service ne peut
        # pas etre nomme, donc la serie n'est pas prouvee autonome.
        if entry.dynamic_service_calls:
            motifs.append({
                "origin": "mesure",
                "policy": "dynamic_service_calls",
                "text": (
                    "appel(s) de service dont l'URL n'est pas lisible sur la "
                    f"ligne de l'appel : {entry.dynamic_service_calls}"
                ),
            })
        # Le verdict est la **consequence** des motifs : une exclusion l'emporte
        # sur un service optionnel, tous les motifs restent affiches.
        policies = {motif["policy"] for motif in motifs}
        if policies & lecture.EXCLUSION_POLICIES:
            verdict = "exclu"
        elif policies & lecture.OPTIONAL_POLICIES:
            verdict = "service optionnel"
        else:
            verdict = "inclus"
        entry.verdict = verdict
        entry.motifs = motifs

    # --- conflits de versions ------------------------------------------------
    specs: dict[str, list[lecture.Requirement]] = defaultdict(list)
    for entry in groups.values():
        for requirement in entry.requirements:
            if requirement.spec:
                specs[requirement.name].append(requirement)
    conflicts: list[dict] = []
    # Arbitrages **declares** (politique versionnee) : ils ne s'appliquent
    # qu'aux conflits que l'organe ne sait pas resoudre.
    arbitrations = (policy.get("conflict_resolutions") or {}).get("entries") or {}
    for name in sorted(specs):
        by_spec: dict[str, list[lecture.Requirement]] = defaultdict(list)
        for requirement in specs[name]:
            by_spec[requirement.spec].append(requirement)
        # Deux specifications qui disent la meme chose (`>=0.29` et
        # `>=0.29.0`) ne sont pas un conflit : le conflit se mesure sur les
        # **bornes effectives**, pas sur l'ecriture.
        by_bounds: dict[tuple, list[str]] = defaultdict(list)
        bounds: dict[str, dict] = {}
        for spec in sorted(by_spec):
            bound = _specifier_bounds(spec)
            bounds[spec] = bound
            by_bounds[_bounds_key(bound)].append(spec)
        if len(by_bounds) < 2:
            continue
        representatives = sorted(spells[0] for spells in by_bounds.values())
        distinct = representatives
        incompatible = False
        for index, left in enumerate(distinct):
            for right in distinct[index + 1 :]:
                if not _specifiers_compatible(bounds[left], bounds[right]):
                    incompatible = True
        exact_pins = {
            spec: bound["exact"] for spec, bound in bounds.items() if bound["exact"]
        }
        if len({lecture._norm_ver(value) for value in exact_pins.values()}) > 1:
            klass = "pin_exact_divergent"
        elif incompatible:
            klass = "incompatible"
        else:
            klass = "specifier_divergent"
        sources = []
        for spec in distinct:
            spec_key = _bounds_key(bounds[spec])
            equivalent = sorted(
                spell
                for spells in by_bounds.values()
                for spell in spells
                if _bounds_key(_specifier_bounds(spell)) == spec_key
            )
            sources.append(
                {
                    "spec": spec,
                    "equivalent_spellings": equivalent,
                    "file": by_spec[spec][0].source_file,
                    "series": by_spec[spec][0].group,
                    "occurrences": len(by_spec[spec]),
                }
            )
        conflicts.append(
            {
                "package": name,
                "class": klass,
                "specifiers": distinct,
                "sources": sources,
                "resolution": _propose_resolution(
                    name, klass, bounds, distinct, arbitrations.get(name)
                ),
            }
        )

    # --- manifeste consolide -------------------------------------------------
    included = [g for g in groups.values() if g.verdict == "inclus"]
    consolidated: dict[str, dict] = {}
    for entry in included:
        for requirement in entry.requirements:
            record = consolidated.setdefault(
                requirement.name,
                {
                    "package": requirement.name,
                    "version": "",
                    "specs": [],
                    "groups": [],
                    "conflict": False,
                },
            )
            if requirement.spec and requirement.spec not in record["specs"]:
                record["specs"].append(requirement.spec)
            if entry.path not in record["groups"]:
                record["groups"].append(entry.path)
    conflict_names = {conflict["package"] for conflict in conflicts}
    for name, record in consolidated.items():
        record["conflict"] = name in conflict_names
        pins = sorted(
            {
                requirement.pinned
                for entry in included
                for requirement in entry.requirements
                if requirement.name == name and requirement.pinned
            },
            key=lecture._version_sort_key,
        )
        if len(pins) == 1:
            record["version"] = pins[0]
        elif len(pins) > 1:
            record["version"] = ""
        else:
            record["version"] = ""
    consolidated_list = sorted(consolidated.values(), key=lambda r: r["package"])

    # --- divergences canonique/observe (organe #23073) ----------------------
    # Le recensement est une MESURE de l organe (#23073) : il ne decide rien.
    # L organe le lit et le passe ici -- APRES les lectures.
    library_census, library_census_error = read_census()

    infra_files = [
        f
        for f in dependency_files
        if not f.startswith(lecture.NOTEBOOKS_ROOT + "/")
    ]

    return {
        "schema_version": lecture.SCHEMA_VERSION,
        "generated_from": generated_from(),
        "policy": lecture.POLICY_RELPATH,
        "counts": {
            "tracked_files": len(tracked),
            "notebooks": len(notebooks),
            "dependency_files": len(dependency_files),
            "curriculum_dependency_files": len(dependency_files) - len(infra_files),
            "infra_dependency_files": len(infra_files),
            "groups": len(groups),
            # La racine du cursus ne **nomme** aucune serie : la compter
            # gonflerait le total d'une serie fantome.
            "series": len({g.series for g in groups.values() if g.series}),
            "included": len(included),
            "conflicts": len(conflicts),
            # Le nombre de replis de normalisation est une MESURE de l organe
            # (le compteur vit dans l organe natif des versions) : il est
            # ajoute par l organe, apres la decision.
        },
        "groups": [rendu._group_dict(g) for g in sorted(groups.values(), key=lambda g: g.path)],
        "conflicts": conflicts,
        "consolidated_manifest": consolidated_list,
        "infra_dependency_files": sorted(infra_files),
        "library_census": library_census,
        "library_census_error": library_census_error,
    }


def _propose_resolution(
    name: str,
    klass: str,
    bounds: dict[str, dict],
    distinct: list[str],
    declared: dict | None = None,
) -> dict:
    """Propose une resolution de conflit, version par version.

    `declared` est l'arbitrage **declare** de la politique versionnee : il ne
    vaut que pour un conflit sans version commune, et n'ecrase jamais une
    resolution calculable.
    """
    if declared and klass == "incompatible":
        return {
            "policy": "arbitrage declare (aucune version commune aux bornes declarees)",
            "version": str(declared.get("spec") or ""),
            "note": str(declared.get("motif") or ""),
            "source": str(declared.get("source") or ""),
            "origin": "declaration",
        }
    if klass == "pin_exact_divergent":
        pins = sorted(
            {bounds[spec]["exact"] for spec in distinct}, key=lecture._version_sort_key
        )
        return {
            "policy": "retenir le pin le plus haut, puis aligner les series en aval",
            "version": pins[-1],
            "note": (
                f"aligner les series qui epinglent une version inferieure sur "
                f"{name}=={pins[-1]} (verifier la compatibilite du noyau)"
            ),
        }
    if klass == "incompatible":
        lowers = [bounds[spec]["lower"] for spec in distinct if bounds[spec]["lower"]]
        uppers = [bounds[spec]["upper"] for spec in distinct if bounds[spec]["upper"]]
        lower = lecture._max_version("", "") if not lowers else lowers[0]
        for candidate in lowers[1:]:
            lower = lecture._max_version(lower, candidate)
        upper = uppers[0] if uppers else ""
        for candidate in uppers[1:]:
            upper = lecture._min_version(upper, candidate)
        return {
            "policy": "aucune version commune : le paquet est ecarte du manifeste consolide",
            "version": "",
            "note": (
                "bornes en presence : "
                + (f"lower={lower} " if lower else "")
                + (f"upper={upper} " if upper else "")
                + " ; aligner les series sur une borne unique avant de reinclure "
                f"{name}"
            ),
        }
    lower, lower_inclusive = _strictest_lower(bounds, distinct)
    upper, upper_inclusive = _strictest_upper(bounds, distinct)
    parts: list[str] = []
    if lower:
        parts.append(f">={lower}" if lower_inclusive else f">{lower}")
    if upper:
        parts.append(f"<={upper}" if upper_inclusive else f"<{upper}")
    return {
        "policy": "retenir l'intersection des bornes (la plus stricte)",
        "version": ",".join(parts),
        "note": (
            f"bornes communes : lower={lower or '-'} upper={upper or '-'}"
        ),
    }
