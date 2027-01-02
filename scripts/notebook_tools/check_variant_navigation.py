#!/usr/bin/env python3
"""Certifie la navigation des variantes d'une famille contre le registre des jumeaux.

Pourquoi cet outil existe
-------------------------
L'EPIC #28763 (« cohérence multilangage des carnets ») demande que la navigation
annonce, avant ouverture, les variantes d'une même notion, avec le **type de
correspondance**, la **différence utile**, le **noyau** et les **liens** — et
qu'elle « n'annonce pas d'équivalence non démontrée ».

Le registre des jumeaux (`scripts/notebook_tools/twin_pairs.d/`) porte déjà la
preuve : pour chaque paire, `parity_level`, `bridge_verdict` et un enregistrement
d'audit. Mais la navigation (README de série, `index.qmd`, en-tête d'un carnet)
est de la **prose** : rien ne garantissait qu'une paire annoncée y soit
attestée, ni que le type de correspondance annoncé corresponde à l'attestation.
Un lien mort ou une équivalence affirmée sans preuve passaient inaperçus.

Ce tool relie les deux : il lit les registres, il lit les surfaces de navigation,
et il signale l'écart.

Deux registres sont lus :
- `scripts/notebook_tools/twin_pairs.d/` — le registre des jumeaux (`parity_level`,
  `bridge_verdict`, enregistrement d'audit) ;
- `scripts/notebook_tools/rust_conformance.d/` — le registre de conformité Rust
  (mesures cellule par cellule entre le port Rust et son modèle).

La certification porte sur la **notion**, pas sur la paire : le pivot est le
carnet Python, et chaque cote se rattache à cette notion. Une notion peut ainsi
porter plus de deux cotes (triplet Python / C# / Rust) : un lien entre le
carnet C# et le carnet Rust est attesté dès lors que les deux appartiennent à
la même notion — formulation de l'EPIC #28763 (« notion commune, variantes
réellement disponibles »).

Les contrôles
-------------
1. `BROKEN_LINK`      — la cible annoncée n'existe pas sur le disque.
2. `UNATTESTED_PAIR`  — la navigation annonce une variante que le registre
                        n'atteste pas (équivalence annoncée sans démonstration).
3. `TYPE_MISMATCH`    — le type de correspondance annoncé diffère de celui que
                        l'attestation du registre permet de déduire.
4. `KERNEL_MISMATCH`  — le noyau annoncé diffère du kernelspec réel du carnet.
5. `MISSING_VARIANT`  — une notion existe d'un seul côté de la famille (variante
                        absente) : elle ne peut pas se dire « équivalence vérifiée ».
                        Finding consultatif : il nomme l'asymétrie, il ne bloque pas.

Le type de correspondance est une propriété de la **relation** entre deux
variantes, pas de la notion : une même notion peut porter une relation
« équivalence vérifiée » (deux moteurs de production) et une relation
« même progression » (un portage réécrit à la main). L'en-tête d'un carnet
est donc confronté au type déduit de l'**entrée de registre qui porte les deux
côtés** ; le type de la notion ne sert que de repli quand aucune entrée ne
porte les deux côtés.

La déclaration « **Variante jumelle** : aucune » (forme négative de l'en-tête)
vaut déclaration de l'absence de jumeau : le carnet déclare lui-même qu'il
n'en a pas. Aucune cible n'est alors contrôlée, et ce carnet ne peut pas être
l'ancre d'une annonce de paire — la navigation ne peut pas déduire une
correspondance que le carnet refuse.

Limite de lecture du comptage `MISSING_VARIANT`
------------------------------------------------
La clé de notion est dérivée du **nom de fichier** (voir `notion_key`) et le
suffixe de noyau y est normalisé via `naming_canon.strip_lang` : les rendus
d'une même notion partagent la clé, quelle que soit leur langue. Le compteur
est donc exact **sous cette convention** ; un `MISSING_VARIANT` portant sur
ces noms signale une variante réellement absente du côté scanné, pas un
artefact de nommage.

Le type de correspondance est **dérivé** du registre, jamais déclaré à la main :

    deux côtés + parity_level semantic/native-both + bridge_verdict SOTA-OK
        + un enregistrement d'audit  ->  « équivalence vérifiée »
    deux côtés + parity_level surface ->  « même progression »
    registre Rust : mesures à tolérance nulle ->  « équivalence vérifiée »
    registre Rust : mesures tolérées     ->  « même progression »
    un seul côté                     ->  « complément »
    sinon                            ->  indéterminé (l'organe le signale)

Modes
-----
    python check_variant_navigation.py                 # surfaces par defaut
    python check_variant_navigation.py --json          # sortie machine
    python check_variant_navigation.py --check         # exit 1 si finding bloquant
    python check_variant_navigation.py --surface <f>   # une surface de plus
    python check_variant_navigation.py --family <f>    # une famille de plus
    python check_variant_navigation.py --all-families  # toutes les familles
    python check_variant_navigation.py --list-families

Read-only : ne modifie aucun carnet, aucun registre, aucune documentation.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
import unicodedata
from pathlib import Path

from nommage.naming_canon import strip_lang

try:  # PyYAML est requis par le registre ; on l'importe via le module voisin.
    import yaml
except ImportError:  # pragma: no cover
    yaml = None

REPO_ROOT_DEFAULT = Path(__file__).resolve().parents[2]
REGISTRY_DEFAULT = "scripts/notebook_tools/twin_pairs.d"
RUST_REGISTRY_DEFAULT = "scripts/notebook_tools/rust_conformance.d"

# Familles de navigation couvertes par defaut : les deux familles de variantes
# de la serie Probas (inference probabiliste + theorie de la decision).
DEFAULT_FAMILIES = ("Probas/Infer.NET-PyMC", "Probas/DecisionTheory-Infer.NET-PyMC")

# Surfaces de navigation lues par defaut (relatives au depot).
DEFAULT_SURFACES = (
    "MyIA.AI.Notebooks/Probas/README.md",
    "MyIA.AI.Notebooks/Probas/index.qmd",
    "MyIA.AI.Notebooks/Probas/Infer/README.md",
    "MyIA.AI.Notebooks/Probas/PyMC/README.md",
    "MyIA.AI.Notebooks/Probas/DecisionTheory/README.md",
    "MyIA.AI.Notebooks/Probas/DecisionTheory/DecInfer/README.md",
    "MyIA.AI.Notebooks/Probas/DecisionTheory/DecPyMC/README.md",
)

SIDE_KEYS = ("python", "csharp", "rust")

# En-tete canonique d'une variante, dans une cellule markdown de carnet :
#   **Variante jumelle** : [<label>](../<Serie>/<Nom>-<Langue>.ipynb)
#   — correspondance : équivalence verifiee · noyau : `python3` (PyMC)
#
# Forme NÉGATIVE (aucune variante) : le carnet declare lui-meme qu'il n'a
# pas de jumeau. Elle vaut declaration de l absences de correspondance :
#   **Variante jumelle** : aucune — ce carnet est sans paire ...
# Un carnet qui la porte ne peut pas etre l'ancre d'une annonce de paire
# (le lecteur ne peut pas en deduire une correspondance que le carnet
# refuse) ; l'organe ne controle donc pas de lien pour ce carnet.
HEADER_RE = re.compile(
    r"^\*\*Variante jumelle\*\*\s*:\s*"
    r"(?:\[(?P<label>[^\]]+)\]\((?P<path>[^)]+)\)|(?P<none>aucune))"
    r"(?P<rest>.*)$",
    re.MULTILINE,
)
CORRESPONDENCE_RE = re.compile(r"correspondance\s*:\s*(?P<value>[^·—\n]+)", re.IGNORECASE)
KERNEL_RE = re.compile(r"noyau\s*:\s*`(?P<value>[^`]+)`", re.IGNORECASE)

MD_LINK_RE = re.compile(r"\[(?P<label>[^\]]+)\]\((?P<target>[^)]+)\)")

TYPE_EQUIVALENCE = "équivalence vérifiée"
TYPE_PROGRESSION = "même progression"
TYPE_COMPLEMENT = "complément"


def strip_accents(text: str) -> str:
    return "".join(
        ch for ch in unicodedata.normalize("NFKD", text) if not unicodedata.combining(ch)
    )


def norm(text: str) -> str:
    return " ".join(strip_accents(text or "").lower().split())


# ---------------------------------------------------------------------------
# Registre
# ---------------------------------------------------------------------------


def load_registry(path: Path) -> list:
    """Charge le registre file-per-entry (meme contrat que check_twin_parity.py)."""
    if yaml is None:
        raise SystemExit("Erreur : PyYAML requis (pip install pyyaml).")
    if not path.exists():
        raise SystemExit(f"Erreur : registre introuvable : {path}")
    from jumeaux.twin_pairs_layout import discover_fiches  # noqa: E402
    entries: list = []
    if path.is_dir():
        # discover_fiches (#31742) : plat ou arborescence miroir, meme regle.
        for f in discover_fiches(path):
            data = yaml.safe_load(f.read_text(encoding="utf-8"))
            items = data if isinstance(data, list) else [data]
            for item in items:
                if not isinstance(item, dict):
                    continue
                item = dict(item)
                audits = _load_audits_from_files(path, f.stem)
                if audits:
                    item["audits"] = audits
                entries.append(item)
        return entries
    data = yaml.safe_load(path.read_text(encoding="utf-8"))
    if not isinstance(data, list):
        raise SystemExit("Erreur : le registre (fichier) doit etre une liste de paires.")
    return data


def _load_audits_from_files(registry_dir: Path, slug: str) -> list:
    """Reconstruit `audits:` depuis les dossiers d'attestation de la paire
    (cf #14911). Disposition (#31742) : le dossier adjacent au descripteur,
    plat ou miroir, plus la forme plate pendant la transition."""
    from jumeaux.twin_pairs_layout import AUDIT_NAME_RE, audit_dirs_for  # noqa: E402
    audits = []
    seen: set[Path] = set()
    files: list[Path] = []
    for d in audit_dirs_for(registry_dir, slug):
        if not d.is_dir():
            continue
        for f in d.glob("*.yaml"):
            if not AUDIT_NAME_RE.match(f.name):
                continue
            if f not in seen:
                seen.add(f)
                files.append(f)
    for f in sorted(files, key=lambda p: (p.name, p.as_posix())):
        data = yaml.safe_load(f.read_text(encoding="utf-8"))
        if isinstance(data, dict):
            audits.append(data)
        elif isinstance(data, list):
            audits.extend(x for x in data if isinstance(x, dict))
    return audits


def has_audit(entry: dict) -> bool:
    return bool(entry.get("audits") or entry.get("last_audit"))


def sides_of(entry: dict) -> list:
    return [entry[k] for k in SIDE_KEYS if entry.get(k)]


def derive_correspondence(entry: dict) -> str | None:
    """Type de correspondance **deduit** de l'attestation du registre.

    Deux registres sont lus :
    - le registre des jumeaux (`twin_pairs.d`), qui porte `parity_level`,
      `bridge_verdict` et un enregistrement d'audit ;
    - le registre de conformite Rust (`rust_conformance.d`), qui porte des
      **mesures** cellule par cellule entre le port Rust et son modele.

    Regle de derivation :

        un seul cote                      -> « complement »
        `parity_level: surface`           -> « meme progression »
        semantic/native-both + SOTA-OK
          + un enregistrement d'audit     -> « equivalence verifiee »
        registre Rust : toutes les
          mesures a tolerance nulle       -> « equivalence verifiee »
          (egalite stricte des sorties declarees)
        registre Rust : mesures tolerees  -> « meme progression »
        sinon                             -> indetermine (l'organe le signale)
    """
    sides = sides_of(entry)
    if len(sides) < 2:
        return TYPE_COMPLEMENT
    level = entry.get("parity_level")
    if level == "surface":
        return TYPE_PROGRESSION
    if level in ("semantic", "native-both") and entry.get("bridge_verdict") == "SOTA-OK":
        if has_audit(entry):
            return TYPE_EQUIVALENCE
    measures = entry.get("measures")
    if measures:
        tolerances = [m.get("tolerance", 0) for m in measures if isinstance(m, dict)]
        if tolerances and all(t == 0 for t in tolerances):
            return TYPE_EQUIVALENCE
        return TYPE_PROGRESSION
    return None


# ---------------------------------------------------------------------------
# Lecture des surfaces
# ---------------------------------------------------------------------------


def read_text(path: Path) -> str:
    return path.read_text(encoding="utf-8")


def parent_dir(path: str) -> str:
    """Repertoire parent d'un chemin, normalise en slashes (comparaison portable)."""
    return str(Path(path).parent).replace("\\", "/")


def resolve_target(base_dir: Path, target: str, repo_root: Path) -> str | None:
    """Resout un lien relatif vers un chemin repo-relative, ou None si non pertinent."""
    target = (target or "").strip()
    if not target or target.startswith(("http://", "https://", "mailto:", "#")):
        return None
    target = target.split("#", 1)[0]
    if not target:
        return None
    candidate = (base_dir / target).resolve()
    try:
        rel = candidate.relative_to(Path(repo_root).resolve())
    except ValueError:
        return None
    return rel.as_posix()


def scan_surface_pairs(surface: Path, dir_pairs: dict, repo_root: Path) -> list:
    """Paires de carnets annoncees par une surface (README / index.qmd).

    Une ligne de tableau qui lie **la meme notion** dans les deux repertoires
    d'une famille de variantes est une **annonce de paire** : elle doit etre
    attestee au registre.

    La correspondance se fait par **cle de notion** (le numero et le libelle
    apres le prefixe de famille), pas par simple proximite dans la ligne : une
    ligne lie souvent une notion *et* son extension (`01` et `01b`), qui ne
    sont pas deux variantes du meme carnet.
    """
    text = read_text(surface)
    base_dir = surface.parent
    claims = []
    for lineno, line in enumerate(text.splitlines(), start=1):
        if "|" not in line:
            continue
        targets = []
        for m in MD_LINK_RE.finditer(line):
            resolved = resolve_target(base_dir, m.group("target"), repo_root)
            if resolved and resolved.endswith(".ipynb"):
                targets.append(resolved)
        if len(targets) < 2:
            continue
        for dirs in dir_pairs.values():
            dpy, dcs = dirs
            left = [t for t in targets if parent_dir(t) == dpy]
            right = [t for t in targets if parent_dir(t) == dcs]
            for a in left:
                for b in right:
                    if a == b:
                        continue
                    if notion_key(a, dirs) and notion_key(a, dirs) == notion_key(b, dirs):
                        claims.append(
                            {
                                "surface": surface.as_posix(),
                                "line": lineno,
                                "a": a,
                                "b": b,
                            }
                        )
    return claims


def scan_notebook_headers(notebook: Path) -> list:
    """En-tetes « Variante jumelle » d'un carnet."""
    try:
        nb = json.loads(read_text(notebook))
    except (json.JSONDecodeError, UnicodeDecodeError):
        return []
    headers = []
    for cell in nb.get("cells", []):
        if cell.get("cell_type") != "markdown":
            continue
        source = "".join(cell.get("source", []))
        for m in HEADER_RE.finditer(source):
            rest = m.group("rest")
            corr = CORRESPONDENCE_RE.search(rest)
            kern = KERNEL_RE.search(rest)
            headers.append(
                {
                    "notebook": notebook.as_posix(),
                    "label": m.group("label"),
                    "target": m.group("path"),
                    "sans_variante": m.group("none") is not None,
                    "correspondence": corr.group("value").strip() if corr else None,
                    "kernel": kern.group("value").strip() if kern else None,
                }
            )
    return headers


def notebook_kernel(notebook: Path) -> str | None:
    try:
        nb = json.loads(read_text(notebook))
    except (json.JSONDecodeError, UnicodeDecodeError):
        return None
    meta = nb.get("metadata", {})
    ks = (meta.get("kernelspec") or {}).get("name")
    if ks:
        return ks
    return (meta.get("language_info") or {}).get("name")


def notion_key(path: str, dirs: tuple) -> str | None:
    """Cle de notion = nom du fichier sans le prefixe de famille.

    `Infer-01-Setup-CSharp.ipynb` et `PyMC-01-Setup-Python.ipynb` partagent la cle
    `01-Setup` ; `DecInfer-01-Utility-Foundations-CSharp` et
    `DecPyMC-01-Utility-Foundations-Python` partagent `01-Utility-Foundations`.

    Le suffixe de noyau est normalise via `naming_canon.strip_lang`
    (`-Python`, `-CSharp`, `-Lean`, `-Rust`, `-Lean-Python`, plus les
    rendus i18n `_en`/`-en`/`_fr`/`-fr`) : deux rendus de la meme notion
    partagent la cle, quelle que soit leur langue. Sans cette normalisation,
    le renommage canonique #31809 (suffixe de noyau toujours present)
    faisait diverger les cles d'un meme couple.
    """
    for d in dirs:
        prefix = d.rsplit("/", 1)[-1]
        if path.startswith(d + "/"):
            name = path[len(d) + 1 :]
            for sep in ("-", "_"):
                if name.startswith(prefix + sep):
                    return strip_lang(name[len(prefix) + 1 :])
            return strip_lang(name)
    return None


# ---------------------------------------------------------------------------
# Verification
# ---------------------------------------------------------------------------


def verify(repo_root: Path, registry_paths, families, surfaces, extra_surfaces):
    entries = []
    for reg_path in registry_paths:
        entries.extend(load_registry(reg_path))
    fam_entries = [e for e in entries if e.get("family") in families]

    # Index par **notion** : le pivot est le carnet Python ; chaque cote
    # rattachee a cette notion. Une notion peut avoir plus de deux cotes
    # (triplet Python / C# / Rust) : l'attestation porte alors sur la notion,
    # pas sur la paire -- c'est la formulation de l'EPIC #28763 (« notion
    # commune, variantes reellement disponibles »).
    groups = {}
    side_group = {}
    dir_pairs = {}
    for e in fam_entries:
        sides = sides_of(e)
        if len(sides) < 2:
            continue
        pivot = e.get("python") or sides[0]
        g = groups.setdefault(pivot, {"sides": set(), "entries": []})
        g["sides"].update(sides)
        g["entries"].append(e)
        dpy = parent_dir(pivot)
        dcs = parent_dir(sides[1])
        if dpy != dcs:
            # famille a repertoire unique (les cotes sont voisines) : ce n'est
            # pas une famille de variantes « cote a cote », mais les carnets
            # restent scannes (un triplet Rust tient dans un seul dossier).
            dir_pairs[frozenset((dpy, dcs))] = (dpy, dcs)
    for g in groups.values():
        for s in g["sides"]:
            side_group[s] = g

    def group_type(g) -> str | None:
        """Type deduit du groupe : unique s'il est coherent, sinon indetermine."""
        types = {t for t in (derive_correspondence(e) for e in g["entries"]) if t}
        if len(types) == 1:
            return types.pop()
        return None

    def relation_type(a: str, b: str):
        """Type deduit de la RELATION qui porte les deux cotes.

        Le type de correspondance est une propriete de la relation entre deux
        variantes, pas de la notion : une meme notion peut porter une relation
        « equivalence verifiee » (deux moteurs de production) ET une relation
        « meme progression » (un portage reecrit a la main). L'organe lit donc
        l'entree de registre qui porte LES DEUX cotes ; le type de la notion
        ne sert que de repli quand aucune entree ne porte les deux cotes.

        Rend (trouvee, type) : `trouvee` dit si une entree porte les deux
        cotes ; `type` vaut None quand les entrees qui les portent se
        contredisent (type indetermine).
        """
        types = set()
        found = False
        for e in fam_entries:
            sides = sides_of(e)
            if a in sides and b in sides:
                found = True
                t = derive_correspondence(e)
                if t:
                    types.add(t)
        if not found:
            return False, None
        if len(types) == 1:
            return True, types.pop()
        return True, None

    findings = []
    stats = {
        "pairs_announced": 0,
        "pairs_attested": 0,
        "pairs_declares_sans_jumeau": 0,
        "headers": 0,
        "notions": len(groups),
        "notions_multi_cotes": sum(1 for g in groups.values() if len(g["sides"]) >= 3),
    }

    # --- Surface A : en-tetes de variante dans les carnets -------------------
    sans_variante = set()
    notebook_dirs = sorted({parent_dir(s) for s in side_group})
    for d in notebook_dirs:
        abs_dir = repo_root / d
        if not abs_dir.is_dir():
            continue
        for nb_path in sorted(abs_dir.glob("*.ipynb")):
            rel_nb = nb_path.relative_to(repo_root).as_posix()
            for header in scan_notebook_headers(nb_path):
                stats["headers"] += 1
                if header.get("sans_variante"):
                    # Declaration « Variante jumelle : aucune » : le carnet
                    # declare lui-meme etre sans jumeau. Aucune cible a
                    # controler, et ce carnet ne peut pas etre l'ancre d'une
                    # annonce de paire : il n'y a rien a quoi rattacher un
                    # type de correspondance.
                    sans_variante.add(rel_nb)
                    continue
                target = resolve_target(nb_path.parent, header["target"], repo_root)
                if target is None or not (repo_root / target).exists():
                    findings.append(
                        {
                            "kind": "BROKEN_LINK",
                            "surface": rel_nb,
                            "detail": f"cible inexistante : {header['target']}",
                        }
                    )
                    continue
                g = side_group.get(rel_nb)
                g_other = side_group.get(target)
                if g is None or g_other is None or g is not g_other:
                    findings.append(
                        {
                            "kind": "UNATTESTED_PAIR",
                            "surface": rel_nb,
                            "detail": f"{rel_nb} <-> {target} : aucune entree de registre",
                        }
                    )
                    continue
                stats["pairs_attested"] += 1
                trouvee, derived = relation_type(rel_nb, target)
                if not trouvee:
                    derived = group_type(g)
                declared = header.get("correspondence")
                if declared is None:
                    findings.append(
                        {
                            "kind": "TYPE_MISMATCH",
                            "surface": rel_nb,
                            "detail": "type de correspondance absent de l'en-tete",
                        }
                    )
                elif norm(declared) != norm(derived or ""):
                    findings.append(
                        {
                            "kind": "TYPE_MISMATCH",
                            "surface": rel_nb,
                            "detail": (
                                f"annonce « {declared} » ; registre -> "
                                f"« {derived or 'indetermine'} »"
                            ),
                        }
                    )
                kernel = notebook_kernel(nb_path)
                declared_kernel = header.get("kernel")
                if declared_kernel and kernel and declared_kernel != kernel:
                    findings.append(
                        {
                            "kind": "KERNEL_MISMATCH",
                            "surface": rel_nb,
                            "detail": f"annonce « {declared_kernel} » ; kernelspec « {kernel} »",
                        }
                    )

    # --- Surface B : tables de navigation des series ------------------------
    all_surfaces = list(surfaces) + list(extra_surfaces)
    for surf_rel in all_surfaces:
        surf = repo_root / surf_rel
        if not surf.exists():
            findings.append(
                {"kind": "BROKEN_LINK", "surface": surf_rel, "detail": "surface absente"}
            )
            continue
        for claim in scan_surface_pairs(surf, dir_pairs, repo_root):
            a, b = claim["a"], claim["b"]
            if a in sans_variante or b in sans_variante:
                # Un des deux carnets declare « Variante jumelle : aucune » :
                # la navigation ne peut pas en deduire une correspondance que
                # le carnet refuse. Ce n'est pas une annonce de paire.
                stats["pairs_declares_sans_jumeau"] += 1
                continue
            stats["pairs_announced"] += 1
            g = side_group.get(a)
            if g is not None and g is side_group.get(b):
                stats["pairs_attested"] += 1
            else:
                findings.append(
                    {
                        "kind": "UNATTESTED_PAIR",
                        "surface": f"{claim['surface']}:{claim['line']}",
                        "detail": f"{a} <-> {b} : aucune entree de registre",
                    }
                )

    # --- Variantes absentes (une notion d'un seul cote) ---------------------
    missing = []
    for dirs in dir_pairs.values():
        dpy, dcs = dirs
        keys_py = set()
        keys_cs = set()
        for d, acc in ((dpy, keys_py), (dcs, keys_cs)):
            abs_dir = repo_root / d
            if not abs_dir.is_dir():
                continue
            for nb_path in sorted(abs_dir.glob("*.ipynb")):
                key = notion_key(nb_path.relative_to(repo_root).as_posix(), dirs)
                if key:
                    acc.add(key)
        for key in sorted(keys_py - keys_cs):
            missing.append(f"{dpy} : {key} sans pendant cote {dcs}")
        for key in sorted(keys_cs - keys_py):
            missing.append(f"{dcs} : {key} sans pendant cote {dpy}")
    for item in missing:
        findings.append({"kind": "MISSING_VARIANT", "surface": "famille", "detail": item})

    return findings, stats, fam_entries


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--repo-root", default=str(REPO_ROOT_DEFAULT))
    ap.add_argument(
        "--registry",
        action="append",
        default=None,
        help=f"registre lu (repetable) ; defaut : {REGISTRY_DEFAULT} + {RUST_REGISTRY_DEFAULT}",
    )
    ap.add_argument("--family", action="append", default=[])
    ap.add_argument("--surface", action="append", default=[])
    ap.add_argument("--all-families", action="store_true")
    ap.add_argument("--list-families", action="store_true")
    ap.add_argument("--check", action="store_true", help="exit 1 si finding bloquant")
    ap.add_argument("--json", action="store_true")
    args = ap.parse_args(argv)

    repo_root = Path(args.repo_root).resolve()
    registry_paths = args.registry or [REGISTRY_DEFAULT, RUST_REGISTRY_DEFAULT]
    registry_paths = [
        p if Path(p).is_absolute() else repo_root / p for p in registry_paths
    ]

    if args.list_families:
        fams = set()
        for reg_path in registry_paths:
            fams |= {str(e.get("family")) for e in load_registry(reg_path)}
        for fam in sorted(fams):
            print(fam)
        return 0

    families = tuple(args.family) if args.family else DEFAULT_FAMILIES
    if args.all_families:
        fams = set()
        for reg_path in registry_paths:
            fams |= {str(e.get("family")) for e in load_registry(reg_path)}
        families = tuple(sorted(fams))

    findings, stats, fam_entries = verify(
        repo_root, registry_paths, families, DEFAULT_SURFACES, args.surface
    )

    blocking = [f for f in findings if f["kind"] != "MISSING_VARIANT"]
    if args.json:
        print(
            json.dumps(
                {
                    "families": list(families),
                    "entries": len(fam_entries),
                    "stats": stats,
                    "findings": findings,
                    "blocking": len(blocking),
                },
                ensure_ascii=False,
                indent=2,
            )
        )
    else:
        print(f"familles : {', '.join(families)}")
        print(f"entrees de registre : {len(fam_entries)}")
        print(
            "notions : {notions} (dont {notions_multi_cotes} a plus de deux cotes) | "
            "paires annoncees : {pairs_announced} | "
            "attestees : {pairs_attested} | en-tetes de variante : {headers}".format(**stats)
        )
        for f in findings:
            print(f"[{f['kind']}] {f['surface']} — {f['detail']}")
        if not findings:
            print("OK — aucune anomalie de navigation des variantes.")
    if args.check and blocking:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
