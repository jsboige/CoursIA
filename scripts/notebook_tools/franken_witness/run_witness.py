#!/usr/bin/env python3
"""Temoin d'execution de la famille `fnp-*` (FrankenNumPy) contre NumPy.

Ce script est l'organe du temoin : il compile et execute les trois cotes sur
les **memes entrees** (`entrees.txt`), puis compare.

Trois cotes :

- `fnp-*` (FrankenNumPy, crates.io) : le temoin Rust `src/main.rs` ;
- `nalgebra` / `ndarray` : les alternatives deja retenues par le cluster ;
- `numpy` : la bibliotheque source, qui fait reference.

Deux lectures du temoin Rust, parce que `fnp-linalg` exige une toolchain
nightly (`#![feature(portable_simd)]`) : la partie numerique tourne en nightly
(feature `linalg`), la partie disposition (`fnp-ndarray`) tourne en stable.
Les deux sont rejouees ici, et la seconde prouve que la partie stable
n'exige pas de changement de toolchain.

Le rapport produit porte les commandes exactes, les sorties brutes des trois
cotes, les tolerances declarees et le verdict par metrique.

Usage :
    python -I run_witness.py                       # rapport sur stdout
    python -I run_witness.py --rapport sortie.txt   # rapport ecrit dans un fichier
    python -I run_witness.py --cargo /chemin/cargo --cible /chemin/cible

Code de retour :
    0 : toutes les comparaisons attendues sont conformes (divergences declarees exclues)
    1 : au moins un ecart inattendu (mesure non conforme, mesure absente, comparaison impossible)
    2 : le temoin n'a pas pu etre execute (compilation, execution ou reference NumPy)
"""

from __future__ import annotations

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field
from pathlib import Path

#: Repertoire du temoin (le script vit a cote du crate Rust).
ICI = Path(__file__).resolve().parent

#: Racine du depot (le temoin est dans `scripts/notebook_tools/`).
RACINE = ICI.parents[2]


def relativiser(chemin: Path | str) -> str:
    """Rend un chemin relatif a la racine du depot quand il y est, sinon absolu."""
    chemin = Path(chemin)
    try:
        return str(chemin.resolve().relative_to(RACINE)).replace("\\", "/")
    except ValueError:
        return str(chemin)

#: Fichier d'entrees, source unique des trois cotes.
ENTREES = ICI / "entrees.txt"

#: Tolérance relative par defaut (comparaison de valeurs "ordinaires").
TOLERANCE_RELATIVE = 1e-12

#: Tolérance absolue par defaut (comparaison de valeurs "ordinaires").
TOLERANCE_ABSOLUE = 1e-12

#: Tolerance des valeurs propres et des valeurs singulieres : la condensation
#: spectrale est moins stable que la resolution d'un systeme.
TOLERANCE_SPECTRALE = 1e-9

#: Ligne de mesure : `CAS <cas> <metrique> <source> OK <valeurs...>` ou
#: `CAS <cas> <metrique> <source> ERR:<code>`.
LIGNE = re.compile(r"^CAS\s+(?P<cas>\S+)\s+(?P<metrique>\S+)\s+(?P<source>\S+)\s+(?P<suite>.*)$")


@dataclass
class Mesure:
    """Une mesure produite par un cote du temoin."""

    cas: str
    metrique: str
    source: str
    statut: str
    valeurs: list[float] = field(default_factory=list)
    code: str = ""

    @property
    def cle(self) -> tuple[str, str, str]:
        """La cle de la mesure dans la table des mesures."""
        return (self.cas, self.metrique, self.source)

    def rendu(self) -> str:
        """La mesure rendue comme dans les sorties brutes."""
        if self.statut == "OK":
            valeurs = " ".join(f"{v:.17e}" for v in self.valeurs)
            return f"OK {valeurs}".rstrip()
        return f"ERR:{self.code}"


@dataclass
class Attente:
    """Ce qui est attendu pour une metrique, et comment le comparer."""

    cas: str
    metrique: str
    comparaison: str
    sources: list[str]
    forme: list[int] = field(default_factory=list)
    tri: str = ""
    dispositions: dict[str, str] = field(default_factory=dict)
    tolerance_relative: float = TOLERANCE_RELATIVE
    tolerance_absolue: float = TOLERANCE_ABSOLUE
    divergents: list[str] = field(default_factory=list)
    note: str = ""


#: Les attentes, declarees : une par metrique mesuree.
#:
#: `comparaison` vaut :
#: - `valeurs` : chaque source listee doit egaler la reference NumPy ;
#: - `echec_attendu` : la reference et chaque source listee doivent echouer
#:   (temoin negatif) ;
#: - `divergence_declaree` : les sources listees dans `divergents` peuvent
#:   s'ecarter de la reference, et l'ecart est declare et reporte.
ATTENTES: list[Attente] = [
    Attente(
        cas="solve4",
        metrique="solve",
        comparaison="valeurs",
        sources=["fnp", "nalgebra"],
        forme=[4],
        note="témoin positif : résolution LU d'un système 4x4 non symétrique",
    ),
    Attente(
        cas="solve4",
        metrique="det",
        comparaison="valeurs",
        sources=["fnp", "nalgebra"],
        note="témoin positif : déterminant par la même décomposition LU",
    ),
    Attente(
        cas="sym4",
        metrique="eigvalsh",
        comparaison="valeurs",
        sources=["fnp", "nalgebra"],
        forme=[4],
        tri="croissant",
        tolerance_relative=TOLERANCE_SPECTRALE,
        tolerance_absolue=TOLERANCE_SPECTRALE,
        note="témoin positif : valeurs propres d'une matrice symétrique définie positive",
    ),
    Attente(
        cas="sym4",
        metrique="cholesky",
        comparaison="valeurs",
        sources=["fnp", "nalgebra"],
        forme=[4, 4],
        dispositions={"fnp": "rangee", "nalgebra": "colonne", "numpy": "rangee"},
        note=(
            "témoin positif : facteur de Cholesky ; fnp et NumPy rendent le "
            "facteur en rangée-major, nalgebra en colonne-major (stockage DMatrix)"
        ),
    ),
    Attente(
        cas="sym4",
        metrique="norme_fro",
        comparaison="valeurs",
        sources=["fnp", "nalgebra"],
        note="témoin positif : norme de Frobenius",
    ),
    Attente(
        cas="rect53",
        metrique="lstsq",
        comparaison="valeurs",
        sources=["fnp", "nalgebra"],
        forme=[3],
        note="témoin positif : moindres carrés d'un système surdimensionné 5x3",
    ),
    Attente(
        cas="svd43",
        metrique="valeurs_singulieres",
        comparaison="valeurs",
        sources=["fnp", "nalgebra"],
        forme=[3],
        tri="croissant",
        tolerance_relative=TOLERANCE_SPECTRALE,
        tolerance_absolue=TOLERANCE_SPECTRALE,
        note="témoin positif : valeurs singulières d'une matrice 4x3",
    ),
    Attente(
        cas="sing2",
        metrique="solve",
        comparaison="echec_attendu",
        sources=["fnp", "nalgebra"],
        note="témoin négatif : matrice de rang 1, le système n'est pas résoluble",
    ),
    Attente(
        cas="nonspd2",
        metrique="cholesky",
        comparaison="echec_attendu",
        sources=["fnp", "nalgebra"],
        note="témoin négatif : matrice symétrique non définie positive",
    ),
    Attente(
        cas="badsolve",
        metrique="solve",
        comparaison="echec_attendu",
        sources=["fnp", "nalgebra"],
        note="témoin négatif : second membre de longueur 2 pour une matrice 3x3",
    ),
    Attente(
        cas="nonsym3",
        metrique="eigvalsh",
        comparaison="divergence_declaree",
        sources=["fnp", "nalgebra"],
        divergents=["fnp"],
        forme=[3],
        tri="croissant",
        tolerance_relative=TOLERANCE_SPECTRALE,
        tolerance_absolue=TOLERANCE_SPECTRALE,
        note=(
            "cas limite déclaré : la matrice n'est pas symétrique ; NumPy et "
            "nalgebra lisent le triangle inférieur, fnp lit la matrice entière"
        ),
    ),
    Attente(
        cas="layout",
        metrique="broadcast_shape_ok",
        comparaison="valeurs",
        sources=["fnp", "ndarray"],
        forme=[2],
        tolerance_relative=0.0,
        tolerance_absolue=0.0,
        note="partie disposition : diffusion (3,1) x (1,4)",
    ),
    Attente(
        cas="layout",
        metrique="broadcast_shape_ko",
        comparaison="echec_attendu",
        sources=["fnp", "ndarray"],
        note="partie disposition : diffusion refusée pour (3,) et (4,)",
    ),
    Attente(
        cas="layout",
        metrique="strides_c",
        comparaison="valeurs",
        sources=["fnp", "ndarray"],
        forme=[2],
        tolerance_relative=0.0,
        tolerance_absolue=0.0,
        note="partie disposition : strides d'un tableau 3x4 en ordre C (octets)",
    ),
    Attente(
        cas="layout",
        metrique="strides_f",
        comparaison="valeurs",
        sources=["fnp", "ndarray"],
        forme=[2],
        tolerance_relative=0.0,
        tolerance_absolue=0.0,
        note="partie disposition : strides d'un tableau 3x4 en ordre F (octets)",
    ),
    Attente(
        cas="layout",
        metrique="broadcast_strides",
        comparaison="valeurs",
        sources=["fnp", "ndarray"],
        forme=[2],
        tolerance_relative=0.0,
        tolerance_absolue=0.0,
        note="partie disposition : strides de la vue diffusée (3,1) -> (3,4)",
    ),
]


def lire_mesures(texte: str) -> dict[tuple[str, str, str], Mesure]:
    """Lit les lignes de mesure d'une sortie de temoin."""
    mesures: dict[tuple[str, str, str], Mesure] = {}
    for ligne in texte.splitlines():
        ligne = ligne.strip()
        if not ligne:
            continue
        trouve = LIGNE.match(ligne)
        if trouve is None:
            continue
        suite = trouve.group("suite").strip()
        if suite.startswith("OK"):
            valeurs = [float(v) for v in suite[2:].split()]
            mesure = Mesure(trouve.group("cas"), trouve.group("metrique"), trouve.group("source"), "OK", valeurs)
        else:
            code = suite[4:] if suite.startswith("ERR:") else suite
            mesure = Mesure(trouve.group("cas"), trouve.group("metrique"), trouve.group("source"), "ERR", code=code)
        mesures[mesure.cle] = mesure
    return mesures


def canonique(valeurs: list[float], forme: list[int], disposition: str) -> list[float]:
    """Met des valeurs à plat dans l'ordre rangée-major, quelle que soit la disposition source."""
    if not forme or disposition == "rangee":
        return list(valeurs)
    lignes, colonnes = forme[0], forme[1]
    if len(valeurs) != lignes * colonnes:
        return list(valeurs)
    # Disposition colonne-major : l'element (i, j) est a l'indice j * lignes + i.
    rang: list[float] = []
    for i in range(lignes):
        for j in range(colonnes):
            rang.append(valeurs[j * lignes + i])
    return rang


def ecart(a: list[float], b: list[float]) -> tuple[float, float]:
    """Le plus grand ecart absolu et le plus grand ecart relatif entre deux listes."""
    if len(a) != len(b):
        return (float("inf"), float("inf"))
    absolu = 0.0
    relatif = 0.0
    for x, y in zip(a, b):
        ecart_absolu = abs(x - y)
        absolu = max(absolu, ecart_absolu)
        echelle = max(abs(x), abs(y))
        if echelle > 0.0:
            relatif = max(relatif, ecart_absolu / echelle)
        elif ecart_absolu > 0.0:
            relatif = float("inf")
    return (absolu, relatif)


def dans_tolerance(
    a: list[float], b: list[float], tolerance_relative: float, tolerance_absolue: float
) -> bool:
    """Vrai si deux listes sont egales a la tolerance declaree."""
    absolu, relatif = ecart(a, b)
    if not (absolu <= tolerance_absolue or relatif <= tolerance_relative):
        return False
    return True


def executer(commande: list[str], env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
    """Execute une commande et rend son resultat complet (texte conserve)."""
    return subprocess.run(
        commande,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        env=env,
        check=False,
    )


def version(commande: list[str], env: dict[str, str] | None = None) -> str:
    """La version d'un outil de la toolchain, ou une mention d'echec."""
    resultat = executer(commande, env=env)
    if resultat.returncode != 0:
        return "indisponible"
    return resultat.stdout.strip() or "indisponible"


def chemin_rustc(cargo: str) -> str:
    """Le binaire `rustc` qui accompagne `cargo` dans la meme arborescence."""
    candidat = Path(cargo).with_name("rustc.exe")
    if candidat.is_file():
        return str(candidat)
    candidat = Path(cargo).with_name("rustc")
    return str(candidat) if candidat.is_file() else "rustc"


def comparer(
    attente: Attente, mesures: dict[tuple[str, str, str], Mesure]
) -> tuple[str, list[str], str]:
    """Compare une metrique a l'attente declaree.

    Rend (verdict, lignes de detail, code d'ecart) :
    - `CONFORME`, `DIVERGENCE DECLAREE`, `ECART INATTENDU` ou `MESURE ABSENTE`.
    """
    lignes: list[str] = []
    reference = mesures.get((attente.cas, attente.metrique, "numpy"))
    if reference is None:
        return ("MESURE ABSENTE", lignes, "reference numpy absente")

    if attente.comparaison == "echec_attendu":
        if reference.statut != "ERR":
            return ("ECART INATTENDU", lignes, "la reference numpy n'a pas echoue")
        lignes.append(f"  {'numpy':<10} {reference.rendu()}  (echec attendu)")
        for source in attente.sources:
            mesure = mesures.get((attente.cas, attente.metrique, source))
            if mesure is None:
                return ("MESURE ABSENTE", lignes, f"mesure absente : {source}")
            lignes.append(f"  {source:<10} {mesure.rendu()}")
            if mesure.statut != "ERR":
                return ("ECART INATTENDU", lignes, f"{source} n'a pas echoue")
        return ("CONFORME", lignes, "")

    # Comparaison de valeurs.
    if reference.statut != "OK":
        return ("ECART INATTENDU", lignes, "la reference numpy a echoue")
    reference_valeurs = canonique(reference.valeurs, attente.forme, attente.dispositions.get("numpy", "rangee"))
    if attente.tri == "croissant":
        reference_valeurs = sorted(reference_valeurs)
    lignes.append(f"  {'numpy':<10} {reference.rendu()}  (reference)")

    ecart_inattendu = ""
    for source in attente.sources:
        mesure = mesures.get((attente.cas, attente.metrique, source))
        if mesure is None:
            return ("MESURE ABSENTE", lignes, f"mesure absente : {source}")
        lignes.append(f"  {source:<10} {mesure.rendu()}")
        if mesure.statut != "OK":
            if source in attente.divergents:
                lignes.append(f"  {'':<10} divergence declaree : {source} a echoue")
                continue
            ecart_inattendu = f"{source} a echoue"
            break
        valeurs = canonique(mesure.valeurs, attente.forme, attente.dispositions.get(source, "rangee"))
        if attente.tri == "croissant":
            valeurs = sorted(valeurs)
        absolu, relatif = ecart(valeurs, reference_valeurs)
        if source in attente.divergents:
            lignes.append(
                f"  {'':<10} divergence declaree : ecart absolu {absolu:.3e}, relatif {relatif:.3e}"
            )
            continue
        if not dans_tolerance(valeurs, reference_valeurs, attente.tolerance_relative, attente.tolerance_absolue):
            ecart_inattendu = (
                f"{source} s'ecarte de la reference (absolu {absolu:.3e}, relatif {relatif:.3e})"
            )
            break
        lignes.append(
            f"  {'':<10} conforme : ecart absolu {absolu:.3e}, relatif {relatif:.3e}"
        )

    if ecart_inattendu:
        return ("ECART INATTENDU", lignes, ecart_inattendu)
    if attente.divergents:
        return ("DIVERGENCE DECLAREE", lignes, "")
    return ("CONFORME", lignes, "")


def executer_temoin(
    cargo: str,
    cible: Path,
    entrees: Path,
    rustup_stable: str,
) -> dict[str, object]:
    """Compile et execute les deux lectures du temoin Rust, puis la reference NumPy.

    Rend un dictionnaire : les sorties brutes, les commandes, les versions et
    les mesures des trois cotes.
    """
    manifeste = ICI / "Cargo.toml"
    commandes: list[str] = []
    sorties: dict[str, str] = {}
    versions: dict[str, str] = {}
    manifeste_relatif = relativiser(manifeste)
    entrees_relatif = relativiser(entrees)

    env_stable = dict(os.environ)
    env_stable["RUSTUP_TOOLCHAIN"] = rustup_stable
    env_stable["CARGO_TARGET_DIR"] = str(cible / "stable")

    commandes.append(
        f"RUSTUP_TOOLCHAIN={rustup_stable} cargo build --release --target-dir <cible>/stable "
        f"--manifest-path {manifeste_relatif}"
    )
    build_stable = executer(
        [cargo, "build", "--release", "--target-dir", str(cible / "stable"), "--manifest-path", str(manifeste)],
        env=env_stable,
    )
    if build_stable.returncode != 0:
        return {"echec": "la compilation stable a échoué", "detail": build_stable.stderr}

    commandes.append(
        f"RUSTUP_TOOLCHAIN={rustup_stable} cargo run --release --target-dir <cible>/stable "
        f"--manifest-path {manifeste_relatif} -- {entrees_relatif}"
    )
    run_stable = executer(
        [
            cargo,
            "run",
            "--release",
            "--quiet",
            "--target-dir",
            str(cible / "stable"),
            "--manifest-path",
            str(manifeste),
            "--",
            str(entrees),
        ],
        env=env_stable,
    )
    sorties["stable"] = run_stable.stdout
    versions["rustc_stable"] = version([chemin_rustc(cargo), "--version"], env=env_stable)
    if run_stable.returncode != 0:
        return {"echec": "l'exécution stable a échoué", "detail": run_stable.stderr}

    commandes.append(
        f"cargo +nightly build --release --features linalg --target-dir <cible>/nightly "
        f"--manifest-path {manifeste_relatif}"
    )
    build_nightly = executer(
        [
            cargo,
            "+nightly",
            "build",
            "--release",
            "--features",
            "linalg",
            "--target-dir",
            str(cible / "nightly"),
            "--manifest-path",
            str(manifeste),
        ],
    )
    if build_nightly.returncode != 0:
        return {"echec": "la compilation nightly a échoué", "detail": build_nightly.stderr}

    commandes.append(
        f"cargo +nightly run --release --quiet --features linalg --target-dir <cible>/nightly "
        f"--manifest-path {manifeste_relatif} -- {entrees_relatif}"
    )
    run_nightly = executer(
        [
            cargo,
            "+nightly",
            "run",
            "--release",
            "--quiet",
            "--features",
            "linalg",
            "--target-dir",
            str(cible / "nightly"),
            "--manifest-path",
            str(manifeste),
            "--",
            str(entrees),
        ],
    )
    sorties["nightly"] = run_nightly.stdout
    versions["rustc_nightly"] = version([chemin_rustc(cargo), "+nightly", "--version"])
    if run_nightly.returncode != 0:
        return {"echec": "l'exécution nightly a échoué", "detail": run_nightly.stderr}

    commandes.append(f"python -I {relativiser(ICI / 'reference_numpy.py')} {entrees_relatif}")
    reference = executer([sys.executable, "-I", str(ICI / "reference_numpy.py"), str(entrees)])
    sorties["numpy"] = reference.stdout
    if reference.returncode != 0:
        return {"echec": "la référence NumPy a échoué", "detail": reference.stderr}

    versions["python"] = sys.version.split()[0]
    try:
        import numpy  # noqa: PLC0415 - import tardif : le témoin NumPy est optionnel

        versions["numpy"] = numpy.__version__
    except Exception:  # pragma: no cover - l'absence de numpy est un echec d'execution
        versions["numpy"] = "absente"

    mesures = {}
    mesures.update(lire_mesures(sorties["nightly"]))
    mesures.update(lire_mesures(sorties["numpy"]))
    # La lecture stable ne mesure que la partie disposition : on la garde pour
    # montrer que la partie stable rend les memes valeurs que la lecture nightly.
    mesures_stable = lire_mesures(sorties["stable"])

    return {
        "commandes": commandes,
        "sorties": sorties,
        "versions": versions,
        "mesures": mesures,
        "mesures_stable": mesures_stable,
    }


def rendre_rapport(
    resultat: dict[str, object],
    entrees: Path,
    cargo: str,
) -> tuple[str, int]:
    """Rend le rapport du temoin ; rend le rapport et le code de retour."""
    lignes: list[str] = []
    lignes.append("Temoin d'execution fnp-* (FrankenNumPy) contre NumPy")
    lignes.append("=" * 78)
    lignes.append("")
    lignes.append(f"Entrees    : {relativiser(entrees)}")
    lignes.append(f"Comparateur: {relativiser(ICI / 'run_witness.py')}")
    lignes.append("")
    lignes.append("Commandes rejouees (<cible> = repertoire de compilation cargo)")
    lignes.append("-" * 78)
    for commande in resultat["commandes"]:  # type: ignore[index]
        lignes.append(f"  {commande}")
    lignes.append("")
    lignes.append("Versions")
    lignes.append("-" * 78)
    for nom, valeur in resultat["versions"].items():  # type: ignore[union-attr]
        lignes.append(f"  {nom:<16} {valeur}")
    lignes.append("")
    lignes.append("Tolerances declarees")
    lignes.append("-" * 78)
    lignes.append(f"  valeurs ordinaires : relative {TOLERANCE_RELATIVE:g}, absolue {TOLERANCE_ABSOLUE:g}")
    lignes.append(f"  valeurs spectrales : relative {TOLERANCE_SPECTRALE:g}, absolue {TOLERANCE_SPECTRALE:g}")
    lignes.append("  dispositions        : exact (0) pour les strides et les formes")
    lignes.append("")

    for nom, contenu in resultat["sorties"].items():  # type: ignore[union-attr]
        lignes.append(f"Sortie brute -- {nom}")
        lignes.append("-" * 78)
        lignes.extend(f"  {ligne}" for ligne in contenu.rstrip("\n").splitlines())
        lignes.append("")

    lignes.append("Comparaison")
    lignes.append("-" * 78)
    mesures = resultat["mesures"]  # type: ignore[assignment]
    conformes = 0
    divergentes = 0
    problemes: list[str] = []
    for attente in ATTENTES:
        verdict, detail, code = comparer(attente, mesures)
        lignes.append(f"[{verdict}] {attente.cas} / {attente.metrique}  ({attente.comparaison})")
        if attente.note:
            lignes.append(f"  note : {attente.note}")
        lignes.extend(detail)
        if verdict == "CONFORME":
            conformes += 1
        elif verdict == "DIVERGENCE DECLAREE":
            divergentes += 1
        else:
            problemes.append(f"{attente.cas}/{attente.metrique} : {code or verdict}")
    lignes.append("")

    # La lecture stable doit rendre les memes valeurs de disposition.
    lignes.append("Lecture stable (partie disposition, sans la feature linalg)")
    lines_stable = resultat["mesures_stable"]  # type: ignore[assignment]
    ecarts_stable = []
    for (cas, metrique, source), mesure in sorted(lines_stable.items()):
        if source not in ("fnp", "ndarray"):
            continue
        reference = mesures.get((cas, metrique, "numpy"))
        if reference is None or mesure.statut != "OK" or reference.statut != "OK":
            continue
        if len(mesure.valeurs) != len(reference.valeurs):
            ecarts_stable.append(f"{cas}/{metrique} : nombre de valeurs different")
            continue
        absolu, relatif = ecart(mesure.valeurs, reference.valeurs)
        if not dans_tolerance(mesure.valeurs, reference.valeurs, 0.0, 0.0):
            ecarts_stable.append(
                f"{cas}/{metrique} : ecart absolu {absolu:.3e}, relatif {relatif:.3e}"
            )
    if ecarts_stable:
        lignes.append("  écarts : " + " ; ".join(ecarts_stable))
        problemes.extend(ecarts_stable)
    else:
        lignes.append("  les valeurs de disposition sont identiques à la lecture nightly.")
    lignes.append("")

    lignes.append("Verdict")
    lignes.append("-" * 78)
    lignes.append(f"  conformes              : {conformes}/{len(ATTENTES)}")
    lignes.append(f"  divergences declarees  : {divergentes}")
    lignes.append(f"  ecarts inattendus      : {len(problemes)}")
    for probleme in problemes:
        lignes.append(f"    - {probleme}")
    lignes.append("")
    lignes.append(
        "VERDICT: " + ("OK" if not problemes else "ECART INATTENDU")
    )
    lignes.append("")
    return ("\n".join(lignes), 1 if problemes else 0)


def main(argv: list[str] | None = None) -> int:
    """Point d'entree : execute le temoin et rend son rapport."""
    analyseur = argparse.ArgumentParser(
        description=(
            "Execute le temoin fnp-* (FrankenNumPy) contre la reference NumPy "
            "et rend le rapport des comparaisons."
        )
    )
    analyseur.add_argument(
        "--cargo",
        default=shutil.which("cargo") or "cargo",
        help="chemin de l'executable cargo (defaut : cargo du PATH)",
    )
    analyseur.add_argument(
        "--cible",
        default="",
        help="repertoire de compilation cargo (defaut : repertoire temporaire)",
    )
    analyseur.add_argument(
        "--entrees",
        default=str(ENTREES),
        help="fichier d'entrees commun aux trois cotes (defaut : entrees.txt)",
    )
    analyseur.add_argument(
        "--rustup-stable",
        default="stable",
        help="toolchain stable utilise pour la partie disposition (defaut : stable)",
    )
    analyseur.add_argument(
        "--rapport",
        default="",
        help="fichier ou ecrire le rapport (defaut : stdout)",
    )
    arguments = analyseur.parse_args(argv)

    entrees = Path(arguments.entrees).resolve()
    if not entrees.is_file():
        print(f"fichier d'entrees absent : {entrees}", file=sys.stderr)
        return 2

    with tempfile.TemporaryDirectory(prefix="franken_witness_") as temporaire:
        cible = Path(arguments.cible) if arguments.cible else Path(temporaire)
        cible.mkdir(parents=True, exist_ok=True)
        resultat = executer_temoin(arguments.cargo, cible, entrees, arguments.rustup_stable)

    if "echec" in resultat:
        print(f"temoin non exécuté : {resultat['echec']}", file=sys.stderr)
        print(resultat.get("detail", ""), file=sys.stderr)
        return 2

    rapport, code = rendre_rapport(resultat, entrees, arguments.cargo)
    if arguments.rapport:
        Path(arguments.rapport).write_text(rapport, encoding="utf-8")
        print(f"rapport écrit : {arguments.rapport}")
    else:
        print(rapport)
    return code


if __name__ == "__main__":
    raise SystemExit(main())
