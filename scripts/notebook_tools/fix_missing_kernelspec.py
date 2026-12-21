#!/usr/bin/env python
"""kernelspec manquant -- le fixer canonique des carnets sans noyau (#16231).

`inventory_notebook_names.py` classe un carnet sans `metadata.kernelspec`
en `ambigu` (raison `noyau-absent`). Aucun organe ne savait ecrire cette
cle : le MCP `jupyter-papermill` ne touche que la source des cellules, et
l'edition manuelle du JSON d'un carnet est ecartee (sorties, identifiants
de cellule, kernelspecs).

Cet organe comble ce trou :

- sans argument : recense les carnets sans `kernelspec` dont la
  technologie est resolue, et les carnets dont le noyau est un alias
  mesure d'un canon (`a-aligner`, #33432) ; code de sortie 1 s'il y en a
  (c'est une garde, pas un inventaire de confort) ;
- `--apply CHEMIN...` : ecrit `metadata.kernelspec` sur les seuls chemins
  nommes, et **rien d'autre** ;
- `--align-alias CHEMIN...` (#33432) : remplace le bloc `kernelspec`
  ALIAS par le bloc canonique de sa technologie, sur les seuls chemins
  nommes.

Perimetre : la cle `kernelspec` ABSENTE (pose) et le noyau ALIAS d'un
canon mesure (alignement). Un noyau present mais inconnu de la table des
familles (`arviz110`, ...) releve de la table des noyaux d'environnement
de l'inventaire, pas d'ici.

Garde-fous, tous fail-closed :

- le noyau n'est pose que si la technologie est resolue ET mesuree
  (`_CANONICAL_KERNESPEC`) ; sinon refus `technologie-non-mesuree`, jamais
  un noyau devine ;
- **un dossier qui porte un noyau d'ENVIRONNEMENT dedie** pour la meme
  technologie n'est pas tranche ici : refus `noyau-dedie-dans-la-serie`,
  les candidats etant nommes. Le noyau d'un carnet dedie n'est pas
  devinable depuis sa technologie (mesure : 82 carnets de la serie IIT
  importent `ict` sous `python3`, un seul sous `ict-py313`) ;
- **la ligne d'interpreteur du carnet doit etre la ligne canonique** de
  sa technologie : refus `version-incompatible-avec-le-noyau-canonique`
  (mesure : `python3` 3.13 pour 1350 carnets sur 1472 ; un carnet produit
  sous 3.10 n'a pas ete produit par le noyau `python3` de la flotte) ;
- le round-trip JSON doit etre byte-identique avant mutation ; sinon refus
  `round-trip-non-fidele` -- reecrire un carnet au mauvais style
  produirait un diff de tout le fichier ;
- un carnet dont le `kernelspec` n'est pas absent est refuse par la pose
  (`kernelspec-deja-present`) : l'organe ne remplace jamais un noyau
  qu'il ne reconnait pas comme alias ;
- en alignement, le nom du noyau doit etre dans `_KERNELSPEC_ALIASES`
  (sinon refus `alias-inconnu`), et la technologie lue du carnet doit
  etre celle du canon vise (sinon refus `alias-d-une-autre-technologie`) ;
  les gardes de ligne d'interpreteur et de round-trip s'appliquent comme
  a la pose. L'inverse (canon -> alias) n'a pas d'entree : il est refuse.

Les sorties, les `execution_count` et les sources des cellules sont
preserves octet pour octet : a la pose, le seul ajout est la cle
`kernelspec`, en tete de `metadata`, comme l'ecrit nbformat ; a
l'alignement, la cle garde sa place et seuls ses trois champs changent.

Ce que l'organe ne sait PAS : quel environnement un carnet attend. Il pose
le noyau le plus frequent de la technologie, mesure sur l'arbre ; un carnet
qui importe un paquet d'environnement (`torch` sous un noyau dedie, ...)
doit etre tranche par le proprietaire de sa serie, pas par cet organe.
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

if __package__:  # pragma: no cover - chemin d'import en paquet
    from .catalog_technologies import resolve_technology
else:  # pragma: no cover - chemin d'import direct (outillage)
    from catalog_technologies import resolve_technology

#: Corpus des carnets du depot, relatif a la racine.
DEFAULT_ROOT = "MyIA.AI.Notebooks"

#: Noyau canonique par technologie. Chaque ligne est le triple le plus
#: frequent de sa technologie, MESURE sur `origin/main` (`b38a682418c`,
#: 2411 carnets, 2026-12-04) : Python 1294, .NET (C#) 597, Rust 119,
#: Lean 4 61. `display_name` est un nom d'environnement, pas un langage
#: (86 carnets portent `Python 3 (ipykernel)`, 62 `Python3`) : la table
#: dit le MODE mesure, elle ne l'invente pas.
_CANONICAL_KERNESPEC: dict[str, dict[str, str]] = {
    "Python": {"display_name": "Python 3", "language": "python", "name": "python3"},
    ".NET (C#)": {"display_name": ".NET (C#)", "language": "C#", "name": ".net-csharp"},
    "Rust": {"display_name": "Rust", "language": "rust", "name": "rust"},
    "Lean 4": {"display_name": "Lean 4 (WSL)", "language": "lean4", "name": "lean4-wsl"},
}

#: Ligne d'interpreteur canonique par technologie, MESURE sur le meme
#: arbre (`language_info.version` des carnets qui portent deja un noyau) :
#: `python3` 3.13 pour 1350 carnets sur 1472, `.net-csharp` 13.0 pour 584
#: sur 602. Rust et Lean 4 ne portent pas de `language_info.version` : la
#: regle ne les concerne pas.
_CANONICAL_VERSION_LINE: dict[str, str] = {
    "Python": "3.13",
    ".NET (C#)": "13.0",
}

#: Bloc canonique indexe par nom de noyau (l'inverse de la table par
#: technologie) : un alias vise un nom, pas une technologie devinee.
_CANONICAL_BY_NAME: dict[str, tuple[str, dict[str, str]]] = {
    spec["name"]: (technology, spec)
    for technology, spec in _CANONICAL_KERNESPEC.items()
}

#: Alias de nom de noyau mesures dans l'arbre, -> nom canonique (#33432).
#: Mesure du 21/12 sur les 2736 carnets suivis (`main` `a478505aa4a3`,
#: branche de la tranche 5 fusionnee) : `.net-csharp` sur 731 carnets,
#: deux ecarts et deux seulement. Un alias est un NOM : `display_name` et
#: `language` du bloc alias sont faux aussi (`" .Net-Csharp"`,
#: `" .net-csharp"` comme langage), le bloc entier est remplace. Tout nom
#: hors table est refuse (`alias-inconnu`) : la table dit le mode mesure,
#: elle ne corrige pas au juge.
_KERNELSPEC_ALIASES: dict[str, str] = {
    " .net-csharp": ".net-csharp",  # espace initial : PyDS-06 (C#)
    "dotnet-csharp": ".net-csharp",  # Evolution-03 (C#)
}

#: Motifs de refus, lisibles dans le compte rendu.
REFUS_NON_RESOLU = "technologie-non-resolue"
REFUS_NON_MESUREE = "technologie-non-mesuree"
REFUS_DEJA_PRESENT = "kernelspec-deja-present"
REFUS_ROUND_TRIP = "round-trip-non-fidele"
REFUS_ILLISIBLE = "carnet-illisible"
REFUS_ENV_DEDIE = "noyau-dedie-dans-la-serie"
REFUS_VERSION = "version-incompatible-avec-le-noyau-canonique"
REFUS_ALIAS_INCONNU = "alias-inconnu"
REFUS_ALIAS_TECHNO = "alias-d-une-autre-technologie"
REFUS_ABSENT = "kernelspec-absent"
MOTIF_ALIAS = "alias-de-noyau"
ACTION_A_POSE = "a-poser"
ACTION_POSE = "pose"
ACTION_A_ALIGNER = "a-aligner"
ACTION_ALIGNE = "aligne"
ACTION_DEJA_CANONIQUE = "deja-canonique"

#: Voisins d'un dossier, mis en cache : un carnet sans noyau est decide
#: par le milieu qui l'entoure, et le milieu se lit une fois par dossier.
_SIBLINGS_CACHE: dict[str, list[dict]] = {}


def _dump(notebook: dict) -> bytes:
    """Serialisation nbformat du depot : indent 1, UTF-8, clefs en ordre."""
    return json.dumps(notebook, ensure_ascii=False, indent=1).encode("utf-8")


def _roundtrip_faithful(raw: bytes, notebook: dict) -> bool:
    """Vrai si reecrire le carnet redonne octet pour octet le fichier lu.

    Les deux fins de fichier rencontrees dans le depot sont admises :
    avec et sans newline final.
    """
    out = _dump(notebook)
    return raw in (out, out + b"\n")


def _trailing_newline(raw: bytes) -> bytes:
    return b"\n" if raw.endswith(b"\n") else b""


def _notebooks(root: Path):
    """Carnets du corpus, tries par chemin (sortie deterministe)."""
    return sorted(p for p in root.rglob("*.ipynb") if p.is_file())


def _metadata(notebook: dict) -> dict:
    meta = notebook.get("metadata")
    return meta if isinstance(meta, dict) else {}


def _language_info(notebook: dict) -> dict:
    li = _metadata(notebook).get("language_info")
    return li if isinstance(li, dict) else {}


def _version_line(version: str) -> str:
    """`3.13.16` -> `3.13` ; la ligne majeure.mineure suffit."""
    return ".".join(str(version).split(".")[:2])


def _sibling_kernels(directory: Path) -> list[dict]:
    """Noyaux portes par les carnets voisins du meme dossier.

    Chaque entree porte le nom du noyau et la technologie du carnet qui
    le porte : un noyau dedie n'a d'interet que pour la technologie qui
    l'emploie (un `.net-csharp-r10` dans le dossier n'a rien a dire du
    noyau d'un carnet Python).
    """
    cle = str(directory)
    if cle in _SIBLINGS_CACHE:
        return _SIBLINGS_CACHE[cle]
    entrees = []
    for p in sorted(directory.glob("*.ipynb")):
        try:
            nb = json.loads(p.read_text(encoding="utf-8"))
        except (OSError, ValueError, UnicodeDecodeError):
            continue
        if not isinstance(nb, dict):
            continue
        ks = _metadata(nb).get("kernelspec")
        if not (isinstance(ks, dict) and ks.get("name")):
            continue
        technologie, _ = resolve_technology(nb)
        entrees.append({"kernel": str(ks.get("name")), "technology": technologie})
    _SIBLINGS_CACHE[cle] = entrees
    return entrees


def _dedicated_siblings(path: Path, technology: str) -> list[str]:
    """Noyaux d'ENVIRONNEMENT dedies a la technologie, dans le dossier.

    Dedie = porte par un voisin de la meme technologie, et different du
    noyau canonique de cette technologie.
    """
    canon = _CANONICAL_KERNESPEC.get(technology, {}).get("name")
    return sorted({e["kernel"] for e in _sibling_kernels(path.parent)
                   if e["technology"] == technology and e["kernel"] != canon})


def examine(path: Path) -> dict:
    """Verdict d'un carnet sans rien ecrire.

    `action` vaut `a-poser` quand l'organe peut poser le noyau,
    `a-aligner` quand le noyau present est un alias mesure d'un canon
    (#33432, le recensement le signale ; l'ecriture passe par
    `--align-alias`), `deja-pourvu` quand la cle existe deja ; sinon
    `refus`, et `reason` nomme le motif.
    """
    verdict = {"path": str(path).replace("\\", "/"), "technology": "",
               "source": "", "kernel": "", "action": "refus", "reason": "",
               "detail": ""}
    try:
        raw = path.read_bytes()
        notebook = json.loads(raw.decode("utf-8"))
    except (OSError, ValueError, UnicodeDecodeError):
        verdict["reason"] = REFUS_ILLISIBLE
        return verdict
    if not isinstance(notebook, dict):
        verdict["reason"] = REFUS_ILLISIBLE
        return verdict

    kernelspec = _metadata(notebook).get("kernelspec")
    if isinstance(kernelspec, dict) and kernelspec.get("name"):
        nom = str(kernelspec.get("name"))
        verdict["kernel"] = nom
        if nom in _KERNELSPEC_ALIASES:
            # Alias mesure d'un canon : la pose n'en veut pas, le
            # recensement le signale pour l'alignement (#33432).
            lue, source = resolve_technology(notebook)
            verdict["technology"], verdict["source"] = lue, source
            verdict["action"] = ACTION_A_ALIGNER
            verdict["reason"] = MOTIF_ALIAS
            verdict["detail"] = _detail_alias(nom)
            return verdict
        verdict["action"] = "deja-pourvu"
        verdict["reason"] = REFUS_DEJA_PRESENT
        return verdict

    technology, source = resolve_technology(notebook)
    verdict["technology"] = technology
    verdict["source"] = source
    canon = _CANONICAL_KERNESPEC.get(technology)
    if canon is None:
        verdict["reason"] = REFUS_NON_RESOLU if technology == "unknown" else REFUS_NON_MESUREE
        return verdict
    verdict["kernel"] = canon["name"]

    dedies = _dedicated_siblings(path, technology)
    if dedies:
        verdict["reason"] = REFUS_ENV_DEDIE
        verdict["detail"] = "noyaux dedies dans le dossier : " + ", ".join(dedies)
        return verdict

    ligne = _CANONICAL_VERSION_LINE.get(technology)
    version = _language_info(notebook).get("version")
    if ligne and version and _version_line(version) != ligne:
        verdict["reason"] = REFUS_VERSION
        verdict["detail"] = "version %s, ligne canonique %s" % (
            _version_line(version), ligne)
        return verdict

    if not _roundtrip_faithful(raw, notebook):
        verdict["reason"] = REFUS_ROUND_TRIP
        return verdict
    verdict["action"] = ACTION_A_POSE
    return verdict


def apply(path: Path) -> dict:
    """Pose `metadata.kernelspec` sur un carnet, d'apres le verdict d'`examine`.

    Rien n'est ecrit sur un refus : le verdict est rendu tel quel.
    """
    verdict = examine(path)
    if verdict["action"] != ACTION_A_POSE:
        return verdict

    raw = path.read_bytes()
    notebook = json.loads(raw.decode("utf-8"))
    canon = _CANONICAL_KERNESPEC[verdict["technology"]]
    meta = _metadata(notebook)
    if not notebook.get("metadata") or not isinstance(notebook["metadata"], dict):
        notebook["metadata"] = meta
    # En tete de `metadata`, comme nbformat (`kernelspec` < `language_info`).
    # Une cle `kernelspec` vide ou nulle est ecrasee, jamais recopiee : le
    # verdict l'a comptee absente, la pose doit l'emporter.
    pose = {"kernelspec": dict(canon)}
    for key, value in meta.items():
        if key != "kernelspec":
            pose[key] = value
    notebook["metadata"] = pose
    path.write_bytes(_dump(notebook) + _trailing_newline(raw))

    done = dict(verdict)
    done["action"] = ACTION_POSE
    done["reason"] = ""
    return done


def _detail_alias(nom: str) -> str:
    return "alias %r -> %s" % (nom, _KERNELSPEC_ALIASES[nom])


def examine_alias(path: Path) -> dict:
    """Verdict d'alignement d'un carnet sans rien ecrire (#33432).

    `action` vaut `a-aligner` quand l'organe peut remplacer le bloc alias
    par le bloc canonique, `deja-canonique` quand le bloc est deja le
    canon (rien a faire) ; sinon `refus`, et `reason` nomme le motif.
    """
    verdict = {"path": str(path).replace("\\", "/"), "technology": "",
               "source": "", "kernel": "", "action": "refus", "reason": "",
               "detail": ""}
    try:
        raw = path.read_bytes()
        notebook = json.loads(raw.decode("utf-8"))
    except (OSError, ValueError, UnicodeDecodeError):
        verdict["reason"] = REFUS_ILLISIBLE
        return verdict
    if not isinstance(notebook, dict):
        verdict["reason"] = REFUS_ILLISIBLE
        return verdict

    kernelspec = _metadata(notebook).get("kernelspec")
    if not (isinstance(kernelspec, dict) and kernelspec.get("name")):
        verdict["reason"] = REFUS_ABSENT
        verdict["detail"] = "la pose d'un noyau absent passe par --apply"
        return verdict
    nom = str(kernelspec.get("name"))
    verdict["kernel"] = nom
    cible = _KERNELSPEC_ALIASES.get(nom)
    if cible is None:
        # Hors table : canon deja en place, ou un bloc que l'organe ne
        # connait pas. Dans les deux cas rien n'est ecrit.
        canon = _CANONICAL_BY_NAME.get(nom)
        if canon and dict(kernelspec) == dict(canon[1]):
            verdict["action"] = ACTION_DEJA_CANONIQUE
            verdict["technology"] = canon[0]
            return verdict
        verdict["reason"] = REFUS_ALIAS_INCONNU
        verdict["detail"] = "bloc lu %s" % json.dumps(
            kernelspec, ensure_ascii=False, sort_keys=True)
        return verdict

    technology, canon = _CANONICAL_BY_NAME[cible]
    verdict["detail"] = _detail_alias(nom)
    lue, source = resolve_technology(notebook)
    verdict["technology"], verdict["source"] = lue, source
    if lue != technology:
        verdict["reason"] = REFUS_ALIAS_TECHNO
        verdict["detail"] += " ; technologie lue %s, canon %s" % (
            lue, technology)
        return verdict

    ligne = _CANONICAL_VERSION_LINE.get(technology)
    version = _language_info(notebook).get("version")
    if ligne and version and _version_line(version) != ligne:
        verdict["reason"] = REFUS_VERSION
        verdict["detail"] = "version %s, ligne canonique %s" % (
            _version_line(version), ligne)
        return verdict

    if not _roundtrip_faithful(raw, notebook):
        verdict["reason"] = REFUS_ROUND_TRIP
        return verdict
    verdict["action"] = ACTION_A_ALIGNER
    verdict["reason"] = MOTIF_ALIAS
    return verdict


def align_alias(path: Path) -> dict:
    """Remplace le bloc `kernelspec` ALIAS par le canon, d'apres `examine_alias`.

    La cle garde sa place dans `metadata` (affectation d'une cle
    existante) : hors ses trois champs, le fichier est reecrit octet pour
    octet. Rien n'est ecrit sur un refus ni sur un bloc deja canonique.
    """
    verdict = examine_alias(path)
    if verdict["action"] != ACTION_A_ALIGNER:
        return verdict

    raw = path.read_bytes()
    notebook = json.loads(raw.decode("utf-8"))
    _, canon = _CANONICAL_BY_NAME[_KERNELSPEC_ALIASES[verdict["kernel"]]]
    notebook["metadata"]["kernelspec"] = dict(canon)
    path.write_bytes(_dump(notebook) + _trailing_newline(raw))

    done = dict(verdict)
    done["action"] = ACTION_ALIGNE
    done["reason"] = ""
    done["kernel"] = canon["name"]
    return done


def _report(verdicts, as_json: bool) -> None:
    if as_json:
        if hasattr(sys.stdout, "reconfigure"):
            sys.stdout.reconfigure(encoding="utf-8")
        sys.stdout.write(json.dumps(verdicts, indent=2, ensure_ascii=False, sort_keys=True))
        sys.stdout.write("\n")
        return
    for v in verdicts:
        if v["action"] == "deja-pourvu":
            continue
        tech = v["technology"] or "-"
        detail = v["detail"] or v["reason"] or "noyau %s (%s)" % (v["kernel"], v["source"])
        sys.stdout.write("%-9s %-8s %s -- %s\n" % (v["action"], tech, v["path"], detail))


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Poser metadata.kernelspec sur un carnet qui n'en a pas (#16231).")
    ap.add_argument("--root", default=DEFAULT_ROOT,
                    help="corpus a recenser (defaut: %s)" % DEFAULT_ROOT)
    ap.add_argument("--apply", nargs="+", metavar="CHEMIN",
                    help="ecrire le kernelspec sur ces chemins seulement")
    ap.add_argument("--align-alias", nargs="+", metavar="CHEMIN",
                    help="remplacer un noyau ALIAS par le bloc canonique, "
                         "sur ces chemins seulement (#33432)")
    ap.add_argument("--json", action="store_true", help="sortie JSON machine")
    a = ap.parse_args(argv)

    if a.apply and a.align_alias:
        ap.error("--apply et --align-alias s'excluent : un carnet a un noyau "
                 "absent ou un noyau alias, jamais les deux")

    # Le cache des voisins vaut pour une execution : une pose ecrit dans
    # le dossier, il ne doit pas survivre a l'ecriture.
    _SIBLINGS_CACHE.clear()

    if a.align_alias:
        verdicts = [align_alias(Path(p)) for p in a.align_alias]
        _report(verdicts, a.json)
        # Reussi seulement si CHAQUE chemin demande a ete aligne : un bloc
        # deja canonique, absent ou un refus n'est pas un succes silencieux.
        return 0 if all(v["action"] == ACTION_ALIGNE for v in verdicts) else 2

    if a.apply:
        verdicts = [apply(Path(p)) for p in a.apply]
        _report(verdicts, a.json)
        # Reussi seulement si CHAQUE chemin demande a ete pose : un noyau
        # deja present ou un refus n'est pas un succes silencieux.
        return 0 if all(v["action"] == ACTION_POSE for v in verdicts) else 2

    verdicts = [v for v in (examine(p) for p in _notebooks(Path(a.root)))
                if v["action"] != "deja-pourvu"]
    _report(verdicts, a.json)
    poses = [v for v in verdicts if v["action"] == ACTION_A_POSE]
    if poses:
        sys.stderr.write("%d carnet(s) sans kernelspec, noyau mesurable -- "
                         "`--apply <chemins>` pour les poser\n" % len(poses))
    alias = [v for v in verdicts if v["action"] == ACTION_A_ALIGNER]
    if alias:
        sys.stderr.write("%d carnet(s) a noyau alias d'un canon -- "
                         "`--align-alias <chemins>` pour les aligner\n" % len(alias))
    refuses = [v for v in verdicts if v["action"] == "refus"]
    if refuses:
        sys.stderr.write("%d carnet(s) a tranche hors organe (%s)\n"
                         % (len(refuses), ", ".join(sorted({v["reason"] for v in refuses}))))
    return 1 if verdicts else 0


if __name__ == "__main__":
    sys.exit(main())
