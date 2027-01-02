#!/usr/bin/env python3
"""Registre des jumeaux Rust : lister les absents, ecrire l'entree, cliquet (#34240).

Ce que cet organe fait
----------------------
Le registre des jumeaux est ``scripts/notebook_tools/twin_pairs.d/`` (une fiche
YAML par paire, cles ``python`` / ``csharp`` / ``rust``). Chaque portage Rust doit
s'y inscrire par la cle ``rust:`` d'une fiche. Mesure de l'issue #34240 sur
``main`` : 240 carnets ``*-Rust.ipynb`` sur 445 n'y figurent pas. Sans fiche,
rien ne dit qu'un jumeau Rust doit etre relu quand la prose ou le code de son
jumeau Python change.

Trois modes :

``list``   mesure : les carnets Rust suivis sous ``MyIA.AI.Notebooks/`` qu'aucune
           fiche ne declare par ``rust:``, avec pour chacun le jumeau Python (lu
           dans ``rust_conformance.d/`` -- le registre de conformite couvre
           tous les carnets Rust -- sinon le frere de nom) et le geste propose :
           ``add-rust`` (une fiche Python/C# existe deja : lui ajouter ``rust:``)
           ou ``new-pair`` (aucune fiche : en creer une). ``no-python`` nomme
           un carnet dont aucun jumeau Python ne se laisse etablir : c'est une
           exception nommee, jamais un silence.
``write``  ecrit l'entree manquante d'UN carnet : ``rust:`` ajoute a la fiche
           existante (chirurgicale : le reste du fichier est conserve et relu
           apres ecriture), ou fiche nouvelle. La phrase de ``known_differences``
           se DONNE (``--note``) : sans elle l'organe propose une phrase
           MESUREE dans les carnets et n'ecrit rien -- un gabarit unique ne
           vaut pas une phrase vraie.
``check``  le cliquet de la voie rapide : un carnet Rust AJOUTE entre une base
           et une tete, qu'aucune fiche ne declare a la tete, fait echouer
           (rc 1). Le stock anterieur n'est jamais rappele : il se rattrape par
           fournees, et ``list`` dit lesquelles.

Regles fail-CLOSED
------------------
- un scan qui ne voit AUCUN carnet Rust -> rc 2 : dans un depot qui en compte
  des centaines, une liste vide est une panne d'instrument, pas un registre
  complet ;
- registre illisible, git muet, fiche ambigue (deux fiches pour un meme
  jumeau Python) -> rc 2, rien n'est ecrit ;
- une ecriture est relue : si la fiche relue n'est pas la fiche attendue, le
  fichier d'origine est restaure et l'organe rend rc 2 ;
- le code de retour porte le sens : 0 = mesure et conforme, 1 = constat,
  2 = instrument muet.

Usage
-----
    python scripts/notebook_tools/rust_twin_registry.py list [--json]
    python scripts/notebook_tools/rust_twin_registry.py write --rust <chemin> --note "<phrase>"
    python scripts/notebook_tools/rust_twin_registry.py check --base <ref> --head <ref>
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from pathlib import Path, PurePosixPath

try:
    import yaml
except ImportError:  # pragma: no cover - dependance de l'instrument
    print("YAML manquant : `pip install pyyaml` (l'organe lit un registre YAML)",
          file=sys.stderr)
    raise

TOOLS_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(TOOLS_DIR))
from jumeaux import twin_parity_base  # noqa: E402
from rust_twin_page_analyse import patch_pair  # noqa: E402  # ecriture chirurgicale

REPO_ROOT = TOOLS_DIR.parent.parent
TWIN_REGISTRY = TOOLS_DIR / "twin_pairs.d"
CONFORMANCE_REGISTRY = TOOLS_DIR / "rust_conformance.d"
NOTEBOOKS = "MyIA.AI.Notebooks"
RUST_SUFFIX = "-Rust.ipynb"

RC_OK = 0
RC_FINDING = 1
RC_INSTRUMENT = 2

STDLIB_PY = getattr(sys, "stdlib_module_names", frozenset())
#: Une crate Rust declaree en tete de carnet : `:dep nom = ...`. Le nom peut
#: porter un tiret (`num-rational`) : il est alors ecrit avec des SOULIGNES
#: dans le code (`num_rational::Ratio`) (#36447).
DEP_CRATE = re.compile(r"^\s*:dep\s+([A-Za-z_][A-Za-z0-9_-]*)", re.M)
MOTEUR_STD = {
    "python": "bibliotheque standard Python",
    "csharp": "bibliotheque de classes .NET",
    "rust": "bibliotheque standard Rust",
}


class InstrumentError(Exception):
    """L'organe n'a pas pu mesurer : rien n'est affirme (rc 2)."""


class Refus(Exception):
    """Le geste demande n'est pas possible : le motif est nomme (rc 2)."""


# ---------------------------------------------------------------------------
# lecture des registres

def charger_registre(registry_dir: Path) -> list[tuple[Path, dict]]:
    """Entrees d'un registre file-per-entry, avec le fichier qui les porte.

    Regle du lecteur canonique (`check_twin_parity.load_registry`) : une fiche
    est un dict (une entree) ou une liste de dicts (tranches verbatim de
    l'ancien mono-fichier). Fiche illisible -> `InstrumentError`.
    """
    if not registry_dir.is_dir():
        raise InstrumentError(f"registre absent : {registry_dir}")
    entrees: list[tuple[Path, dict]] = []
    for fiche in twin_parity_base.discover_fiches(registry_dir):
        try:
            data = yaml.safe_load(fiche.read_text(encoding="utf-8"))
        except (yaml.YAMLError, UnicodeDecodeError) as exc:
            raise InstrumentError(f"fiche illisible {fiche} : {exc}") from exc
        if isinstance(data, dict):
            entrees.append((fiche, data))
        elif isinstance(data, list):
            entrees.extend((fiche, item) for item in data if isinstance(item, dict))
    return entrees


def index_par_cote(entrees: list[tuple[Path, dict]], cote: str) -> dict[str, list[tuple[Path, dict]]]:
    """Table `{chemin: [(fiche, entree)]}` des cotes declares (egalite stricte).

    L'egalite est stricte : une cle prefixee `./`, une casse differente ou un
    separateur Windows ne sont PAS le meme carnet. Une cle qui ne correspond a
    aucun chemin suivi est un autre defaut, traite comme tel.
    """
    table: dict[str, list[tuple[Path, dict]]] = {}
    for fiche, entree in entrees:
        valeur = entree.get(cote)
        if isinstance(valeur, str) and valeur.strip():
            table.setdefault(valeur.strip(), []).append((fiche, entree))
    return table


def slug(nom: str) -> str:
    """Slug stable du `name` d'une paire -> nom de fichier (regle du registre)."""
    return re.sub(r"[^a-z0-9]+", "-", str(nom).lower()).strip("-")


# ---------------------------------------------------------------------------
# carnets

def carnets_rust(repo_root: Path) -> list[str]:
    """Chemins POSIX des carnets `*-Rust.ipynb` sous `MyIA.AI.Notebooks/`."""
    racine = repo_root / NOTEBOOKS
    if not racine.is_dir():
        raise InstrumentError(f"racine des carnets absente : {racine}")
    return sorted(p.relative_to(repo_root).as_posix()
                  for p in racine.rglob(f"*{RUST_SUFFIX}"))


def frere(rust: str, langage: str) -> str:
    """Chemin du carnet jumeau de nom (`...-Rust.ipynb` -> `...-<langage>.ipynb`)."""
    return str(PurePosixPath(rust).with_name(
        PurePosixPath(rust).name[:-len(RUST_SUFFIX)] + f"-{langage}.ipynb"))


def _git(repo_root: Path, args: list[str]) -> str:
    # Sans core.quotePath=false, git cite un nom accentue ("Cr\303\251...") : le
    # chemin ne finit plus par `-Rust.ipynb` et le cliquet le perdrait sans rien dire.
    proc = subprocess.run(["git", "-c", "core.quotePath=false", "-C", str(repo_root), *args],
                          capture_output=True, text=True, encoding="utf-8",
                          errors="replace", timeout=180)
    if proc.returncode != 0:
        raise InstrumentError(f"git {' '.join(args)} : rc={proc.returncode} "
                              f"{proc.stderr.strip()[:300]}")
    return proc.stdout


# ---------------------------------------------------------------------------
# lecture des carnets (faits mesures)

def _source_carnet(nb: dict) -> str:
    morceaux = []
    for cellule in nb.get("cells", []):
        if cellule.get("cell_type") != "code":
            continue
        src = cellule.get("source", "")
        morceaux.append("".join(src) if isinstance(src, list) else str(src))
    return "\n".join(morceaux)


def faits_carnet(chemin: Path) -> dict:
    """Faits lus dans un carnet : cellules, code, erreurs, moteur, langage."""
    try:
        nb = json.loads(chemin.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        raise InstrumentError(f"carnet illisible {chemin} : {exc}") from exc
    cellules = nb.get("cells", [])
    code = [c for c in cellules if c.get("cell_type") == "code"]
    erreurs = sum(1 for c in code
                  for o in (c.get("outputs") or []) if o.get("output_type") == "error")
    meta = nb.get("metadata", {}) or {}
    langage = ((meta.get("language_info") or {}).get("name")
               or (meta.get("kernelspec") or {}).get("name") or "")
    src = _source_carnet(nb)
    return {"cellules": len(cellules), "code": len(code), "erreurs": erreurs,
            "langage": langage, "moteurs": moteurs_du_code(langage, src)}


def moteurs_du_code(langage: str, src: str) -> dict:
    """Moteurs et points d'entree lus DANS le code du carnet (jamais en prose).

    Rust : les crates `:dep nom = ...` de la tete de carnet. Python : les
    modules tiers importes (la bibliotheque standard est ecartee). C# : les
    paquets NuGet references (`#r "nuget: ..."`).
    """
    cote = (langage or "").strip().lower()
    if cote.startswith("rust") or ":dep " in src:
        crates = sorted(set(DEP_CRATE.findall(src)))
        crates = [c for c in crates if c != "myia_nb"]  # aide d'affichage du depot
        entrees = {}
        for crate in crates:
            # Une crate a tiret s'ecrit avec des soulignes dans le code
            # (`num-rational` -> `num_rational::Ratio`) : le point d'entree
            # nomme le chemin REELLEMENT utilise, jamais le nom tronque
            # (`num`), qui ne se trouve dans aucun carnet (#36447).
            ident = crate.replace("-", "_")
            trouve = re.search(rf"\b{re.escape(ident)}::([A-Za-z_][A-Za-z0-9_:]*)", src)
            entrees[crate] = f"{ident}::{trouve.group(1)}" if trouve else ident
        return {"engine": ", ".join(crates) if crates else MOTEUR_STD["rust"],
                "entry": ", ".join(entrees.values()) if entrees
                else "implementation ecrite dans le carnet (aucun moteur externe)",
                "crates": crates}
    # Le nom de noyau `.net-csharp` est le seul signal de langage des carnets
    # C# qui n'ont pas de `language_info` : sans cette condition, ils
    # tombaient dans la branche Python et l'organe leur attribuait le moteur
    # Python (#36564). Le noyau F# n'est pas C# : il reste exclu.
    if ("nuget:" in src or cote.startswith("c#") or cote.startswith("dotnet")
            or cote.startswith(".net-csharp")):
        # Le nom du paquet s'arrete a la virgule ou au point-virgule qui le
        # sépare de sa version (`#r "nuget: MathNet.Numerics, 5.0.0"`) : la
        # valeur écrite dans le registre ne doit pas porter la virgule.
        paquets = sorted(set(re.findall(r'#r\s+"nuget:\s*([^"/\s,;]+)', src)))
        return {"engine": ", ".join(paquets) if paquets else MOTEUR_STD["csharp"],
                "entry": ", ".join(paquets) if paquets
                else "implementation ecrite dans le carnet (aucun moteur externe)",
                "crates": paquets}
    modules: set[str] = set()
    alias: dict[str, str] = {}
    for trouve in re.finditer(r"^\s*from\s+([A-Za-z_][\w.]*)\s+import\s+([^\n]+)",
                              src, re.M):
        racine = trouve.group(1).split(".")[0]
        if racine and racine not in STDLIB_PY:
            modules.add(racine)
    for trouve in re.finditer(r"^\s*import\s+([A-Za-z_][\w.]*)(?:\s+as\s+(\w+))?",
                              src, re.M):
        racine = trouve.group(1).split(".")[0]
        if racine and racine not in STDLIB_PY:
            modules.add(racine)
            if trouve.group(2):
                alias[racine] = trouve.group(2)
    entrees = []
    for module in sorted(modules):
        trouve = re.search(rf"\b{re.escape(module)}\.([A-Za-z_][\w.]*)", src)
        if trouve:
            entrees.append(f"{module}.{trouve.group(1)}")
            continue
        nom = alias.get(module)
        if nom:
            trouve = re.search(rf"\b{re.escape(nom)}\.([A-Za-z_][\w.]*)", src)
            if trouve:
                entrees.append(f"{module}.{trouve.group(1)}")
                continue
        entrees.append(module)
    return {"engine": ", ".join(sorted(modules)) if modules else MOTEUR_STD["python"],
            "entry": ", ".join(entrees) if entrees
            else "implementation ecrite dans le carnet (aucun moteur externe)",
            "crates": sorted(modules)}


# ---------------------------------------------------------------------------
# mode list

def mesurer(repo_root: Path, twin_dir: Path = TWIN_REGISTRY,
            conf_dir: Path = CONFORMANCE_REGISTRY) -> dict:
    """Les carnets Rust que le registre des jumeaux ne declare pas."""
    jumeaux = charger_registre(twin_dir)
    declares = index_par_cote(jumeaux, "rust")
    par_python = index_par_cote(jumeaux, "python")
    conformite = index_par_cote(charger_registre(conf_dir), "rust") \
        if conf_dir.is_dir() else {}
    carnets = carnets_rust(repo_root)
    if not carnets:
        raise InstrumentError("aucun carnet Rust suivi : couverture non mesurable")
    absents = []
    for rust in carnets:
        if rust in declares:
            continue
        fiche_conf = conformite.get(rust, [])
        python = fiche_conf[0][1].get("python") if fiche_conf else None
        source = "rust_conformance.d"
        if not python:
            candidat = frere(rust, "Python")
            if (repo_root / candidat).is_file():
                python, source = candidat, "frere de nom"
        csharp = frere(rust, "CSharp")
        if not (repo_root / csharp).is_file():
            csharp = None
        if python is None:
            action, raison = "no-python", "aucun jumeau Python etabli"
        elif python in par_python:
            action, raison = "add-rust", "la fiche du jumeau Python existe"
        else:
            action, raison = "new-pair", "aucune fiche pour ce jumeau Python"
        absents.append({"rust": rust, "serie": str(PurePosixPath(rust).parent),
                        "python": python, "source_python": source if python else None,
                        "csharp": csharp, "action": action, "raison": raison})
    return {"total": len(carnets), "declares": len(carnets) - len(absents),
            "absents": absents}


# ---------------------------------------------------------------------------
# mode write

def _fiche_du_jumeau(python: str, par_python: dict) -> tuple[Path, dict] | None:
    """Fiche unique qui declare ce jumeau Python (ambiguite -> `Refus`)."""
    trouvees = par_python.get(python, [])
    if not trouvees:
        return None
    if len(trouvees) > 1:
        chemins = ", ".join(str(f) for f, _ in trouvees)
        raise Refus(f"deux fiches declarent le jumeau Python {python} ({chemins}) : "
                    "ambiguite a resoudre a la main")
    return trouvees[0]


def _fiche_conforme(entree: dict) -> list[str]:
    """Erreurs de schema d'une entree (moteurs, cotes) -- vide = conforme."""
    erreurs = list(twin_parity_base.erreurs_moteurs(entree))
    try:
        twin_parity_base.cotes_declarees(entree)
    except ValueError as exc:
        erreurs.append(str(exc))
    return erreurs


def ecrire(repo_root: Path, rust: str, note: str | None, by: str,
            twin_dir: Path = TWIN_REGISTRY, conf_dir: Path = CONFORMANCE_REGISTRY,
            parity_level: str = "semantic", dry_run: bool = False) -> dict:
    """Inscrit un carnet Rust au registre des jumeaux.

    `note` est la phrase de `known_differences` : elle se donne. Sans elle,
    l'organe rend une proposition MESUREE dans les carnets et n'ecrit rien.
    """
    jumeaux = charger_registre(twin_dir)
    par_rust = index_par_cote(jumeaux, "rust")
    par_python = index_par_cote(jumeaux, "python")
    conformite = index_par_cote(charger_registre(conf_dir), "rust") \
        if conf_dir.is_dir() else {}
    if rust in par_rust:
        return {"action": "deja-declare", "rust": rust,
                "fiche": str(par_rust[rust][0][0])}
    fiche_conf = conformite.get(rust, [])
    python = fiche_conf[0][1].get("python") if fiche_conf else None
    if not python:
        candidat = frere(rust, "Python")
        if (repo_root / candidat).is_file():
            python = candidat
    if not python:
        raise Refus(f"aucun jumeau Python pour {rust} : rien a inscrire")
    csharp = frere(rust, "CSharp")
    if not (repo_root / csharp).is_file():
        csharp = None
    entree_conf = fiche_conf[0][1] if fiche_conf else {}
    nom = entree_conf.get("name") or PurePosixPath(python).name[:-len("-Python.ipynb")]
    famille = entree_conf.get("family") or \
        str(PurePosixPath(python).parent).replace(f"{NOTEBOOKS}/", "")
    if csharp is None and nom.endswith(" C#"):
        nom = nom[:-3].strip()
    fiche = _fiche_du_jumeau(python, par_python)
    if note is None:
        return {"action": "proposition", "rust": rust, "python": python,
                "fiche": str(fiche[0]) if fiche else None,
                "proposition": _proposition(repo_root, rust, python, by)}
    if len(note.strip()) < 40:
        raise Refus("phrase trop courte : une phrase vraie de la paire, "
                    "tiree du carnet, pas un gabarit")
    if fiche is not None:
        chemin, avant = fiche
        if note not in (avant.get("known_differences") or []):
            brut = chemin.read_bytes()
            # Une fiche qui porte deja `engines.rust` sans la cle `rust:` de
            # premier niveau nomme un moteur Rust pour un cote qu'elle ne
            # declare pas : c'est un conflit a trancher a la main, pas une
            # valeur a ecraser (#36447).
            moteurs_avant = avant.get("engines")
            if isinstance(moteurs_avant, dict) and "rust" in moteurs_avant:
                raise Refus(
                    f"{chemin} porte deja `engines.rust` sans la cle `rust:` "
                    f"de premier niveau : la fiche nomme un moteur Rust "
                    f"(ecrit : {json.dumps(moteurs_avant['rust'], ensure_ascii=False)}) "
                    f"pour un cote qu'elle ne declare pas. L'organe n'ecrase pas "
                    f"cette valeur : ajouter a la main `rust: {rust}` (le carnet "
                    f"de ce cote) ou corriger `engines.rust` a la main")
            # Une fiche qui porte un bloc `engines:` exige un moteur pour chaque
            # cote declare (#34219) : `engines.rust` se lit dans le carnet, comme
            # pour une paire neuve (#36429).
            engines_rust = (_moteur_du_carnet(repo_root, rust)
                            if avant.get("engines") is not None else None)
            if avant.get("engines") is not None and engines_rust is None:
                raise Refus(f"carnet Rust introuvable ({rust}) : le moteur de "
                            "`engines.rust` ne peut pas etre lu")
            patche = patch_pair(brut, rust, note, engines_rust)
            # L'essai a blanc compare la fiche PATCHEE EN MEMOIRE : le fichier
            # sur le disque n'est pas ecrit, le relire verrait l'ancienne
            # version et signalerait un ecart qui n'existe pas (#36429).
            apres = _entree_dans_texte(patche.decode("utf-8", errors="replace"), python)
            if apres is None:
                raise InstrumentError(f"fiche illisible apres patch : {chemin}")
            if engines_rust is not None and \
                    (apres.get("engines") or {}).get("rust") != engines_rust:
                raise Refus(
                    f"`engines.rust` n'a pas pu etre ecrit dans {chemin} (bloc "
                    "`engines:` inline) : ajouter a la main la ligne "
                    f"`rust: {json.dumps(engines_rust, ensure_ascii=False)}` sous `engines:`")
            ecarts = _ecarts(avant, apres, rust, note, engines_rust)
            if ecarts:
                raise InstrumentError(f"ecart inattendu dans {chemin} : {ecarts}")
            erreurs = _fiche_conforme(apres)
            if erreurs:
                # La valeur lue ne passe pas le schema de la fiche (par exemple
                # `same-engine` declare et deux crates cote Rust) : elle est
                # nommee pour un geste a la main -- l'organe n'invente pas une
                # valeur qui conviendrait (#36447).
                lu = (f" ; `engines.rust` lu dans le carnet : "
                      f"{json.dumps(engines_rust, ensure_ascii=False)} -- a ecrire "
                      "a la main avec une valeur conforme au schema, ou a decider "
                      "en revoyant `implementation_independence`"
                      if engines_rust is not None else "")
                raise Refus(f"fiche non conforme apres l'ajout du cote Rust "
                            f"({'; '.join(erreurs)}){lu} : {chemin}")
            if not dry_run:
                chemin.write_bytes(patche)
                relue = _relire(chemin, python)
                if relue is None or relue != apres:
                    chemin.write_bytes(brut)
                    raise InstrumentError(f"fiche relue differente apres ecriture : {chemin}")
            return {"action": "add-rust", "rust": rust, "fiche": str(chemin),
                    "python": python, "csharp": csharp, "note": note}
        return {"action": "deja-declare", "rust": rust, "fiche": str(chemin)}
    # Paire nouvelle : on ecrit la fiche, avec les moteurs lus dans les carnets.
    chemin = _destination(twin_dir, nom)
    if chemin.exists():
        existant = _relire(chemin, python)
        if existant is None:
            raise Refus(f"une fiche porte deja ce nom ({chemin}) pour un autre "
                        "jumeau : collision a resoudre a la main")
    if dry_run:
        return {"action": "new-pair", "rust": rust, "python": python,
                "csharp": csharp, "fiche": str(chemin), "note": note}
    contenu = _fiche_neuve(twin_dir, nom, famille, python, csharp, rust,
                            parity_level, note, repo_root)
    chemin.parent.mkdir(parents=True, exist_ok=True)
    chemin.write_text(contenu, encoding="utf-8")
    apres = _relire(chemin, python)
    erreurs = _fiche_conforme(apres) if apres else ["fiche relue illisible"]
    if apres is None or erreurs:
        chemin.unlink()
        raise InstrumentError(f"fiche neuve non conforme ({erreurs}) : {nom}")
    return {"action": "new-pair", "rust": rust, "python": python, "csharp": csharp,
            "fiche": str(chemin), "note": note}


def _destination(twin_dir: Path, nom: str) -> Path:
    """Emplacement d'une fiche neuve : la forme PLATE du registre.

    Le registre vit a plat (`twin_pairs.d/<slug>.yaml`) et la garde
    d'integrite du depot (`test_one_file_per_pair_and_slug_roundtrip`)
    exige cette forme pour TOUTE entree : les dispositions miroir que le
    resolveur sait lire (#31742) sont un heritage, pas une cible d'ecriture.

    Un slug deja porte par une fiche existante resout vers CETTE fiche --
    on n'en cree jamais une seconde.
    """
    slug_fiche = slug(nom)
    try:
        connues = twin_parity_base.descriptor_map(twin_dir)
    except ValueError as exc:
        raise Refus(f"destination de la fiche indeterminable : {exc}") from exc
    if slug_fiche in connues:
        return connues[slug_fiche]
    return twin_dir / f"{slug_fiche}.yaml"


def _entree_dans_texte(texte: str, python: str) -> dict | None:
    """L'entree de la fiche qui declare ce jumeau Python, lue depuis son texte."""
    try:
        data = yaml.safe_load(texte)
    except yaml.YAMLError:
        return None
    if isinstance(data, dict):
        data = [data]
    if not isinstance(data, list):
        return None
    for item in data:
        if isinstance(item, dict) and item.get("python") == python:
            return item
    return None


def _relire(chemin: Path, python: str) -> dict | None:
    """L'entree de la fiche qui declare ce jumeau Python, relue du disque."""
    try:
        texte = chemin.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError):
        return None
    return _entree_dans_texte(texte, python)


def _moteur_du_carnet(repo_root: Path, rust: str) -> dict | None:
    """`engines.rust` lu dans le carnet (meme source que `_fiche_neuve`)."""
    chemin = repo_root / rust
    if not chemin.is_file():
        return None
    moteurs = faits_carnet(chemin)["moteurs"]
    return {"engine": moteurs["engine"], "entry": moteurs["entry"]}


def _ecarts(avant: dict, apres: dict, rust: str, note: str,
            engines_rust: dict | None = None) -> list[str]:
    """Ecarts entre l'entree avant et apres ecriture (hors `rust:` et la note)."""
    ecarts = []
    for cle in sorted(set(avant) | set(apres)):
        if cle == "rust":
            if apres.get(cle) != rust:
                ecarts.append(f"rust: {apres.get(cle)!r} au lieu de {rust!r}")
            continue
        if cle == "engines":
            attendu = dict(avant.get(cle) or {})
            if engines_rust is not None:
                attendu["rust"] = engines_rust
            if apres.get(cle) != attendu:
                ecarts.append(f"engines : {apres.get(cle)!r} au lieu de {attendu!r}")
            continue
        if cle == "known_differences":
            differences = list(avant.get(cle) or [])
            nouvelles = list(apres.get(cle) or [])
            if nouvelles[:len(differences)] != differences:
                ecarts.append("known_differences : les phrases d'avant ont bouge")
            elif len(nouvelles) != len(differences) + 1:
                ecarts.append("known_differences : une phrase de plus attendue")
            elif nouvelles[-1] != note:
                ecarts.append("known_differences : la phrase ajoutee n'est pas celle demandee")
            continue
        if avant.get(cle) != apres.get(cle):
            ecarts.append(f"{cle} : {apres.get(cle)!r} au lieu de {avant.get(cle)!r}")
    return ecarts


def _fiche_neuve(twin_dir: Path, nom: str, famille: str, python: str,
                 csharp: str | None, rust: str, parity_level: str, note: str,
                 repo_root: Path) -> str:
    """Texte de la fiche neuve (moteurs lus dans les carnets, cf #34219)."""
    faits = {}
    for cote, chemin in (("python", python), ("csharp", csharp), ("rust", rust)):
        if chemin and (repo_root / chemin).is_file():
            faits[cote] = faits_carnet(repo_root / chemin)["moteurs"]
    moteurs = {}
    for cote in ("python", "csharp", "rust"):
        if cote in faits:
            moteurs[cote] = {"engine": faits[cote]["engine"],
                             "entry": faits[cote]["entry"]}
    noms = {v["engine"].strip().casefold() for v in moteurs.values()}
    if len(moteurs) >= 2 and len(noms) == 1:
        independance = "same-engine"
    elif len(moteurs) >= 2 and all(v["engine"] == MOTEUR_STD.get(cote, v["engine"])
                                   for cote, v in moteurs.items()):
        independance = "independent-rewrite"
    else:
        independance = "distinct-engines"
    q = lambda s: json.dumps(s, ensure_ascii=False)  # noqa: E731
    lignes = [f"- name: {q(nom)}", f"  family: {q(famille)}", f"  python: {python}"]
    if csharp:
        lignes.append(f"  csharp: {csharp}")
    lignes.append(f"  rust: {rust}")
    lignes.append(f"  parity_level: {parity_level}")
    lignes.append("  known_differences:")
    lignes.append(f"    - {q(note)}")
    lignes.append("  engines:")
    for cote in ("python", "csharp", "rust"):
        if cote in moteurs:
            lignes.append(f"    {cote}: {{engine: {q(moteurs[cote]['engine'])}, "
                          f"entry: {q(moteurs[cote]['entry'])}}}")
    lignes.append(f"  implementation_independence: {independance}")
    return "\n".join(lignes) + "\n"


def _proposition(repo_root: Path, rust: str, python: str, by: str) -> str:
    """Phrase proposee, MESUREE dans les carnets (a relire, pas un gabarit)."""
    faits_rust = faits_carnet(repo_root / rust)
    faits_py = faits_carnet(repo_root / python) if (repo_root / python).is_file() \
        else None
    morceaux = [f"cote Rust ajoute : {PurePosixPath(rust).name}"]
    morceaux.append(f"{faits_rust['cellules']} cellules dont {faits_rust['code']} "
                    f"de code, {faits_rust['erreurs']} en erreur")
    morceaux.append(f"moteur Rust : {faits_rust['moteurs']['engine']}")
    if faits_py:
        morceaux.append(f"jumeau Python : {PurePosixPath(python).name}, "
                        f"{faits_py['code']} cellules de code, moteur "
                        f"{faits_py['moteurs']['engine']}")
    return (" ; ".join(morceaux) + f" (ecart de forme a decrire, auteur {by})")


# ---------------------------------------------------------------------------
# mode check (cliquet)

def cliquet(repo_root: Path, base: str, head: str = "HEAD",
            twin_dir: Path = TWIN_REGISTRY) -> dict:
    """Carnets Rust AJOUTES entre `base` et `head` qu'aucune fiche ne declare."""
    if not carnets_rust(repo_root):
        raise InstrumentError("aucun carnet Rust suivi : couverture non mesurable")
    sortie = _git(repo_root, ["diff", "--name-status", "-M", base, head,
                               "--", NOTEBOOKS])
    ajoutes = []
    for ligne in sortie.splitlines():
        parties = ligne.split("\t")
        if len(parties) < 2:
            continue
        statut, nouveau = parties[0], parties[-1]
        if statut[:1] in ("A", "R") and nouveau.endswith(RUST_SUFFIX):
            ajoutes.append(nouveau)
    if not ajoutes:
        return {"ajoutes": [], "manquants": [], "total_rust": len(carnets_rust(repo_root))}
    declares = index_par_cote(charger_registre(twin_dir), "rust")
    manquants = [p for p in ajoutes if p not in declares]
    return {"ajoutes": ajoutes, "manquants": manquants,
            "total_rust": len(carnets_rust(repo_root))}


# ---------------------------------------------------------------------------
# CLI

def _mode_list(args) -> int:
    rapport = mesurer(args.repo_root, args.registry, args.conformance_registry)
    if args.json:
        print(json.dumps(rapport, ensure_ascii=False, indent=2))
    else:
        for item in rapport["absents"]:
            print(f"{item['action']:9s} {item['rust']} "
                  f"(python: {item['python'] or 'aucun'} ; {item['raison']})")
        print(f"carnets Rust suivis : {rapport['total']} ; declares : "
              f"{rapport['declares']} ; absents : {len(rapport['absents'])}")
    return RC_OK


def _mode_write(args) -> int:
    resultat = ecrire(args.repo_root, args.rust, args.note, args.by,
                      twin_dir=args.registry, conf_dir=args.conformance_registry,
                      parity_level=args.parity_level, dry_run=args.dry_run)
    if resultat["action"] == "proposition":
        print("aucune ecriture : la phrase de known_differences se donne "
              "(--note). Proposition mesuree dans les carnets :")
        print(resultat["proposition"])
        return RC_INSTRUMENT
    if args.dry_run:
        print(f"[dry-run] {resultat['action']} : {resultat['fiche']}")
    else:
        print(f"{resultat['action']} : {resultat['fiche']}")
    return RC_OK


def _mode_check(args) -> int:
    rapport = cliquet(args.repo_root, args.base, args.head, args.registry)
    if args.json:
        print(json.dumps(rapport, ensure_ascii=False, indent=2))
    elif rapport["manquants"]:
        print("carnets Rust ajoutes sans entree au registre des jumeaux :")
        for chemin in rapport["manquants"]:
            print(f"  {chemin}")
        print("inscription : python scripts/notebook_tools/rust_twin_registry.py "
              "write --rust <chemin> --note \"<phrase>\"")
    else:
        print(f"carnets Rust ajoutes : {len(rapport['ajoutes'])} ; "
              "tous declares au registre des jumeaux")
    return RC_FINDING if rapport["manquants"] else RC_OK


def main(argv: list[str] | None = None) -> int:
    parseur = argparse.ArgumentParser(
        prog="rust_twin_registry.py",
        description="Registre des jumeaux Rust : lister les absents, ecrire "
                    "l'entree manquante, cliquet de la voie rapide (#34240).")
    parseur.add_argument("--repo-root", default=str(REPO_ROOT),
                          help="racine du depot (defaut : la racine du depot)")
    parseur.add_argument("--registry", default=str(TWIN_REGISTRY),
                          help="registre des jumeaux (defaut : twin_pairs.d)")
    parseur.add_argument("--conformance-registry", default=str(CONFORMANCE_REGISTRY),
                          help="registre de conformite Rust (defaut : rust_conformance.d)")
    sous = parseur.add_subparsers(dest="mode", required=True)
    p_list = sous.add_parser("list", help="les carnets Rust absents du registre")
    p_list.add_argument("--json", action="store_true")
    p_write = sous.add_parser("write", help="inscrire un carnet Rust au registre")
    p_write.add_argument("--rust", required=True, help="chemin du carnet Rust")
    p_write.add_argument("--note", default=None,
                         help="phrase de known_differences (une phrase vraie)")
    p_write.add_argument("--by", default=os.environ.get("RUST_TWIN_LANE", "manual"),
                         help="lane qui inscrit (trace dans la phrase)")
    p_write.add_argument("--parity-level", default="semantic",
                         choices=("surface", "semantic", "native-both"))
    p_write.add_argument("--dry-run", action="store_true")
    p_check = sous.add_parser("check", help="cliquet : un carnet Rust ajoute sans entree")
    p_check.add_argument("--base", required=True, help="ref de base")
    p_check.add_argument("--head", default="HEAD", help="ref de tete")
    p_check.add_argument("--json", action="store_true")
    args = parseur.parse_args(argv)
    args.repo_root = Path(args.repo_root).resolve()
    args.registry = Path(args.registry)
    args.conformance_registry = Path(args.conformance_registry)
    try:
        if args.mode == "list":
            return _mode_list(args)
        if args.mode == "write":
            return _mode_write(args)
        return _mode_check(args)
    except (InstrumentError, Refus) as exc:
        print(f"refus : {exc}", file=sys.stderr)
        return RC_INSTRUMENT


if __name__ == "__main__":
    sys.exit(main())
