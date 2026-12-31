#!/usr/bin/env python3
"""Provenance des corpus herites de la serie Sudoku : origine, droits, identite.

Le dossier `MyIA.AI.Notebooks/Sudoku/Puzzles/` compte six corpus. Trois sont
herites d'ailleurs -- `Sudoku_Easy51.txt`, `Sudoku_hardest.txt` et
`Sudoku_top95.txt` -- et le depot ne disait rien de leur origine ni de leurs
droits. `PROVENANCE.md`, dans ce dossier, le dit en prose ; le present module
rend ses affirmations d'identite **executables** :

- `PROVENANCES` -- pour chacun des trois corpus : nombre de grilles, taille,
  empreinte du fichier, empreinte du contenu et **partition en segments
  d'origine** (`Sudoku_Easy51.txt` en porte deux : une grille isolee, puis
  les cinquante grilles du probleme 96 de Project Euler) ;
- `verifier` -- les ecarts entre un fichier et ce qui est epingle ;
- `lire` -- la lecture des grilles, dans le format du depot (une grille par
  ligne) comme dans ceux des sources (en-tetes `Grid NN` du fichier Euler ;
  neuf rangees et separateur `========` chez Norvig) ;
- `comparer` -- la comparaison d'un corpus, ou d'un de ses segments, avec une
  copie amont, grille a grille et dans l'ordre.

**Organe, pas second lecteur.** La liste des corpus herites et leur
repertoire viennent de `corpus.py` (`CORPUS_FILES`, `PUZZLE_DIR`). L'empreinte
canonique d'un fichier est celle de `path_profile.fingerprint` : `sha256` des
octets, fins de ligne CRLF reduites en LF -- la valeur publiee au paragraphe
10.2 de `docs/research/sudoku-frontiere-inference-pre-enregistrement.md`. Ce
module n'ajoute que deux choses : la partition en segments et la comparaison
amont. Il ne certifie pas les grilles (unicite de la solution, difficulte :
voir `corpus.py`), ne compte pas les doublons (`symmetry.py`) et ne remplace
pas `Puzzles/effort_labels.csv`, qui epingle deja chaque grille par son
`sha256`.

Deux empreintes, deux usages. L'**empreinte du fichier** dit si les octets
ont change. L'**empreinte du contenu** (`empreinte_bloc`) dit si les grilles
ont change : chaque grille en notation `0` (le point devient un zero), une
par ligne, saut de ligne final. Elle ne depend ni de la notation ni des fins
de ligne, c'est donc elle qui compare le depot a une copie amont.

Convention d'indice : celle du depot -- **indice 0 de la ligne** du fichier,
lignes vides et commentees (`#`) passees. C'est l'indice de
`effort_labels.csv` et de `frontier_v2.charger_corpus`.

Point d'entree :

    python scripts/sudoku/core/provenance.py               # audit des trois corpus
    python scripts/sudoku/core/provenance.py --json        # sortie machine
    python scripts/sudoku/core/provenance.py --compare top95=copie.txt
    python scripts/sudoku/core/provenance.py --compare easy51/euler96=sudoku.txt

Sortie 0 si tout est conforme, 1 sinon. Dependances : `stdlib` seule a
l'import ; `numpy` n'est requis que pour l'audit du depot, qui passe par
`corpus.py`.
"""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import re
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Iterable, Sequence

_ICI = Path(__file__).resolve().parent
_RACINE = _ICI.parents[2]

# Formats reconnus dans un fichier de grilles.
LIGNES = "lignes"  # une grille de 81 caracteres par ligne (format du depot)
EULER = "euler"  # en-tete `Grid NN` puis neuf rangees de neuf (Project Euler)
NORVIG = "norvig"  # neuf rangees de neuf, separateur `========` (easy50.txt)
RANGEES = "rangees"  # neuf rangees de neuf, sans en-tete ni separateur

_GRILLE = re.compile(r"[0-9.]{81}")
_RANGEE = re.compile(r"[0-9.]{9}")
_EN_TETE = re.compile(r"Grid\s+\d+", re.IGNORECASE)
_SEPARATEUR = re.compile(r"={3,}")


# --------------------------------------------------------------------------
# Lecture des grilles
# --------------------------------------------------------------------------


def normalise(grille: str) -> str:
    """Grille en notation `0` : le point de Norvig et de magictour devient un zero."""
    if not _GRILLE.fullmatch(grille):
        raise ValueError(
            f"grille mal formee ({len(grille)} caracteres au lieu de 81) : {grille[:24]!r}"
        )
    return grille.replace(".", "0")


def empreinte_bloc(grilles: Iterable[str]) -> str:
    """`sha256` du **contenu** : grilles normalisees, une par ligne, LF final.

    Pour un fichier du depot (une grille par ligne, fins de ligne LF), le
    contenu est exactement ce que rend `tr . 0 < fichier` : l'empreinte se
    reproduit donc aussi par `tr . 0 < fichier | sha256sum`.
    """
    texte = "".join(normalise(grille) + "\n" for grille in grilles)
    return hashlib.sha256(texte.encode("ascii")).hexdigest()


def _charger(cle: str, chemin: Path, ajouter: Path | None) -> Any:
    """Module charge par son chemin de fichier, sous un nom prive.

    Le nom nu ne suffit pas dans une suite complete : des que `scripts/` est
    sur `sys.path`, un homonyme peut resoudre ailleurs, et `sys.modules`
    conserve la premiere resolution pour tout le processus. `ajouter` est le
    repertoire que le module importe par nom nu (`corpus.py` importe
    `solvers`) ; `sys.path` est rendu tel qu'il a ete trouve, pour ne rien
    changer a la session qui importe le present module.
    """
    module = sys.modules.get(cle)
    if module is None:
        avant = list(sys.path)
        try:
            if ajouter is not None and str(ajouter) not in sys.path:
                sys.path.insert(0, str(ajouter))
            spec = importlib.util.spec_from_file_location(cle, chemin)
            if spec is None or spec.loader is None:
                raise ImportError(f"impossible de charger {chemin}")
            module = importlib.util.module_from_spec(spec)
            sys.modules[cle] = module
            spec.loader.exec_module(module)
        finally:
            sys.path[:] = avant
    return module


def empreinte_fichier(brut: bytes) -> str:
    """Empreinte canonique d'un fichier, deleguee a `path_profile.fingerprint`.

    `path_profile.py` ajoute deux repertoires de la serie a `sys.path` a son
    import ; `_charger` les retire.
    """
    chemin = _RACINE / "MyIA.AI.Notebooks" / "Sudoku" / "scripts" / "path_profile.py"
    fingerprint = _charger("_sudoku_serie_path_profile", chemin, None).fingerprint
    return str(fingerprint(brut))


def repertoire_des_puzzles() -> Path:
    """Repertoire des corpus : celui que nomme `corpus.py` (source unique)."""
    module = _charger("_sudoku_core_corpus", _ICI / "corpus.py", ajouter=_ICI)
    return Path(module.PUZZLE_DIR)


def corpus_herites() -> tuple[str, ...]:
    """Noms des corpus herites, dans l'ordre de `corpus.py`."""
    module = _charger("_sudoku_core_corpus", _ICI / "corpus.py", ajouter=_ICI)
    return tuple(module.CORPUS_FILES)


def _fermer(rangs: list[str], grilles: list[str], nom: str, numero: int) -> list[str]:
    """Referme les rangees de la grille en cours ; neuf rangees, ou aucune."""
    if len(rangs) not in (0, 9):
        raise ValueError(f"{nom}:{numero} : {len(rangs)} rangees de neuf, neuf attendues")
    if rangs:
        grilles.append("".join(rangs))
    return []


def lire(chemin: Path) -> tuple[list[str], str]:
    """Grilles d'un fichier (notation d'origine) et format reconnu.

    Reconnait les quatre formats decrits en tete de module ; un fichier qui
    les melange est refuse, jamais lu en partie. La marque de fin de fichier
    DOS (`Ctrl-Z`, dernier octet de `http://magictour.free.fr/top95`) est
    toleree en fin de fichier.
    """
    texte = chemin.read_bytes().decode("utf-8-sig")
    if texte.endswith("\x1a"):
        texte = texte[:-1]
    grilles: list[str] = []
    rangs: list[str] = []
    en_tetes = separateurs = longues = courtes = 0
    grille_attendue = False
    for numero, ligne in enumerate(texte.splitlines(), start=1):
        s = ligne.strip()
        if not s or s.startswith("#"):
            continue
        if _EN_TETE.fullmatch(s):
            rangs = _fermer(rangs, grilles, chemin.name, numero)
            if grille_attendue:
                raise ValueError(f"{chemin.name}:{numero} : en-tete sans grille")
            en_tetes += 1
            grille_attendue = True
            continue
        if _SEPARATEUR.fullmatch(s):
            rangs = _fermer(rangs, grilles, chemin.name, numero)
            separateurs += 1
            continue
        if len(s) == 81:
            normalise(s)
            rangs = _fermer(rangs, grilles, chemin.name, numero)
            grilles.append(s)
            longues += 1
            continue
        if _RANGEE.fullmatch(s):
            rangs.append(s)
            courtes += 1
            if len(rangs) == 9:
                grilles.append("".join(rangs))
                rangs = []
                grille_attendue = False
            continue
        raise ValueError(
            f"{chemin.name}:{numero} : ni grille de 81 caracteres ni rangee de neuf"
        )
    rangs = _fermer(rangs, grilles, chemin.name, len(texte.splitlines()))
    if grille_attendue:
        raise ValueError(f"{chemin.name} : en-tete sans grille en fin de fichier")
    if longues and courtes:
        raise ValueError(
            f"{chemin.name} : formats melanges ({longues} lignes, {courtes} rangees)"
        )
    if (en_tetes or separateurs) and longues:
        raise ValueError(
            f"{chemin.name} : marqueur de format dans un fichier une-grille-par-ligne"
        )
    if en_tetes:
        format_ = EULER
    elif separateurs:
        format_ = NORVIG
    elif courtes:
        format_ = RANGEES
    else:
        format_ = LIGNES
    return grilles, format_


# --------------------------------------------------------------------------
# Ce qui est epingle
# --------------------------------------------------------------------------


@dataclass(frozen=True)
class Segment:
    """Une tranche de grilles d'un corpus qui partagent une meme origine."""

    cle: str
    nom: str
    indices: range
    empreinte: str
    origine: str
    url: str
    droits: str

    def parmi(self, grilles: Sequence[str]) -> list[str]:
        """Les grilles du segment, prises dans une suite lue par `lire`."""
        return list(grilles[self.indices.start : self.indices.stop])


@dataclass(frozen=True)
class Corpus:
    """Ce qui est epingle pour un corpus herite."""

    fichier: str
    nb_grilles: int
    octets: int
    empreinte: str
    contenu: str
    origine: str
    url: str
    droits: str
    segments: tuple[Segment, ...] = ()

    @property
    def cle(self) -> str:
        """Nom court du corpus : `easy51`, `hardest`, `top95`."""
        return self.fichier.removeprefix("Sudoku_").removesuffix(".txt").lower()


_EASY51_ISOLEE = Segment(
    cle="isolee",
    nom="grille isolee",
    indices=range(0, 1),
    empreinte="c2a9acea64a5b8ce8c7f2aae6e2af45b60849f24acd93017f7af50ec23559685",
    origine="auteur inconnu",
    url="https://github.com/jsboige/MSMIN4IN32-22-MIN1-Sudoku",
    droits="non etablis",
)

_EASY51_EULER = Segment(
    cle="euler96",
    nom="bloc Project Euler 96",
    indices=range(1, 51),
    empreinte="42e6745e6dad9c8a35e73254b9e3b5fcfb203995a72f87f5df6cf598f1c47d05",
    origine="Project Euler, probleme 96 (publie le 27 mai 2005), fichier sudoku.txt, meme ordre",
    url="https://projecteuler.net/project/resources/p096_sudoku.txt",
    droits="CC BY-NC-SA 4.0 (page copyright de Project Euler)",
)

PROVENANCES: dict[str, Corpus] = {
    "Sudoku_Easy51.txt": Corpus(
        fichier="Sudoku_Easy51.txt",
        nb_grilles=51,
        octets=4182,
        empreinte="95e49fd71fabfb916d0d586a554e0b9fca4b339fb0b54ad853456e885c3dc593",
        contenu="95e49fd71fabfb916d0d586a554e0b9fca4b339fb0b54ad853456e885c3dc593",
        origine="deux origines : une grille isolee, puis le bloc Project Euler 96",
        url="https://github.com/jsboige/MSMIN4IN32-22-MIN1-Sudoku",
        droits="voir segment par segment",
        segments=(_EASY51_ISOLEE, _EASY51_EULER),
    ),
    "Sudoku_hardest.txt": Corpus(
        fichier="Sudoku_hardest.txt",
        nb_grilles=11,
        octets=902,
        empreinte="398e1e5df4f50723078e3b510e00ea7eb9e104c521a9a186b4c20cd066c0459f",
        contenu="81d040bf4531135725efbb9066373af7aa2119808c91ca02b3b4607d17e4c6e2",
        origine="compilation de onze grilles publiee par Peter Norvig",
        url="https://norvig.com/hardest.txt",
        droits="aucune licence declaree par l'auteur",
    ),
    "Sudoku_top95.txt": Corpus(
        fichier="Sudoku_top95.txt",
        nb_grilles=95,
        octets=7790,
        empreinte="b16eff35fbe41fb7b122f21c5c6ba30b85861b47946d33257070df1a69cddd36",
        contenu="2f0dba64ec5d250bb6239189dcc134b099281619ab8ee1c1620bfeeb9f362367",
        origine="liste top95 de magictour (G. Stertenbrink), http://magictour.free.fr/top95",
        url="https://norvig.com/top95.txt",
        droits="domaine public declare par le distributeur",
    ),
}


def _corpus(cle: str) -> Corpus:
    """Corpus epingle, designe par son fichier (`Sudoku_top95.txt`) ou son nom court."""
    for corpus in PROVENANCES.values():
        if cle == corpus.fichier or cle.lower() == corpus.cle:
            return corpus
    connus = ", ".join(sorted(corpus.cle for corpus in PROVENANCES.values()))
    raise KeyError(f"corpus inconnu : {cle!r} (connus : {connus})")


def _segment(corpus: Corpus, cle: str) -> Segment:
    for segment in corpus.segments:
        if segment.cle == cle:
            return segment
    connus = ", ".join(segment.cle for segment in corpus.segments) or "aucun"
    raise KeyError(f"segment inconnu : {cle!r} pour {corpus.cle} (connus : {connus})")


# --------------------------------------------------------------------------
# Verification
# --------------------------------------------------------------------------


def verifier(chemin: Path, corpus: Corpus) -> list[str]:
    """Ecarts entre un fichier et ce qui est epingle ; vide = conforme.

    L'empreinte du fichier dit si les octets ont change ; celles du contenu et
    des segments disent **quoi**. Deux lignes echangees laissent le contenu
    intact et le fichier different ; un point change en zero laisse le fichier
    different et le contenu intact.
    """
    if not chemin.is_file():
        return [f"{corpus.fichier} : fichier absent"]
    brut = chemin.read_bytes()
    ecarts: list[str] = []
    nb_octets = len(brut.replace(b"\r\n", b"\n"))
    if nb_octets != corpus.octets:
        ecarts.append(f"{corpus.fichier} : {nb_octets} octets, {corpus.octets} attendus")
    empreinte = empreinte_fichier(brut)
    if empreinte != corpus.empreinte:
        ecarts.append(
            f"{corpus.fichier} : empreinte du fichier {empreinte}, "
            f"{corpus.empreinte} attendue"
        )
    try:
        grilles, _ = lire(chemin)
    except ValueError as exc:
        return ecarts + [str(exc)]
    if len(grilles) != corpus.nb_grilles:
        ecarts.append(f"{corpus.fichier} : {len(grilles)} grilles, {corpus.nb_grilles} attendues")
    contenu = empreinte_bloc(grilles)
    if contenu != corpus.contenu:
        ecarts.append(
            f"{corpus.fichier} : empreinte du contenu {contenu}, {corpus.contenu} attendue"
        )
    for segment in corpus.segments:
        tranche = segment.parmi(grilles)
        if len(tranche) != len(segment.indices) or empreinte_bloc(tranche) != segment.empreinte:
            ecarts.append(
                f"{corpus.fichier} : segment '{segment.nom}' non conforme "
                f"(indices {segment.indices.start} a {segment.indices.stop - 1})"
            )
    return ecarts


def audit(repertoire: Path | None = None) -> dict[str, list[str]]:
    """Verifie les trois corpus herites d'un repertoire ; liste vide = conforme."""
    repertoire = repertoire_des_puzzles() if repertoire is None else Path(repertoire)
    return {
        fichier: verifier(repertoire / fichier, corpus) for fichier, corpus in PROVENANCES.items()
    }


def comparer(locales: Sequence[str], amont: Sequence[str]) -> dict[str, Any]:
    """Compare deux suites de grilles, normalisees, dans l'ordre de lecture."""
    a = [normalise(grille) for grille in locales]
    b = [normalise(grille) for grille in amont]
    differents = [i for i, (x, y) in enumerate(zip(a, b)) if x != y]
    return {
        "identique": a == b,
        "nb_local": len(a),
        "nb_amont": len(b),
        "nb_ecarts": len(differents) + abs(len(a) - len(b)),
        "premiers_ecarts": [{"indice": i, "local": a[i], "amont": b[i]} for i in differents[:3]],
    }


def comparer_amont(
    repertoire: Path, cle_corpus: str, cle_segment: str, chemin_amont: Path
) -> dict[str, Any]:
    """Compare un corpus du depot, ou l'un de ses segments, avec un fichier amont.

    Le fichier amont est lu dans son format propre (voir `lire`) ; la
    comparaison porte sur les grilles normalisees, jamais sur les octets.
    """
    corpus = _corpus(cle_corpus)
    locales, _ = lire(Path(repertoire) / corpus.fichier)
    cible = _segment(corpus, cle_segment).parmi(locales) if cle_segment else locales
    amont, format_ = lire(chemin_amont)
    resultat = comparer(cible, amont)
    resultat.update(
        {
            "corpus": corpus.fichier,
            "segment": cle_segment or None,
            "amont": str(chemin_amont),
            "format_amont": format_,
            "empreinte_amont": empreinte_fichier(Path(chemin_amont).read_bytes()),
        }
    )
    return resultat


# --------------------------------------------------------------------------
# Entree de commande
# --------------------------------------------------------------------------


def _texte_audit(ecarts: dict[str, list[str]]) -> str:
    lignes: list[str] = []
    for corpus in PROVENANCES.values():
        notes = ecarts[corpus.fichier]
        if not notes:
            lignes.append(
                f"{corpus.fichier} : conforme -- {corpus.nb_grilles} grilles, "
                f"{corpus.octets} octets"
            )
            for segment in corpus.segments:
                lignes.append(
                    f"  {segment.nom} (indices {segment.indices.start} a "
                    f"{segment.indices.stop - 1}) : conforme"
                )
        else:
            lignes.append(f"{corpus.fichier} : NON CONFORME")
            lignes.extend(f"  - {note}" for note in notes)
    return "\n".join(lignes)


def _texte_compare(cible: str, resultat: dict[str, Any]) -> str:
    etat = "identique" if resultat["identique"] else f"{resultat['nb_ecarts']} ecarts"
    return (
        f"compare {cible} : {etat} -- local {resultat['nb_local']} grilles, "
        f"amont {resultat['nb_amont']} grilles (format {resultat['format_amont']})"
    )


def main(argv: Iterable[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Provenance des corpus herites de la serie Sudoku : audit des epingles "
        "et comparaison avec une copie amont."
    )
    parser.add_argument("--json", action="store_true", help="sortie machine")
    parser.add_argument(
        "--repertoire",
        type=Path,
        default=None,
        help="dossier des corpus (par defaut : celui que nomme corpus.py)",
    )
    parser.add_argument(
        "--compare",
        action="append",
        default=[],
        metavar="CLE[/SEGMENT]=FICHIER",
        help="compare un corpus (easy51, hardest, top95) ou un segment "
        "(easy51/isolee, easy51/euler96) avec un fichier amont ; repetable",
    )
    options = parser.parse_args(list(argv) if argv is not None else None)

    repertoire = options.repertoire
    if repertoire is None:
        try:
            repertoire = repertoire_des_puzzles()
        except ImportError as exc:
            parser.error(
                f"repertoire par defaut indisponible ({exc}) : "
                "installer numpy, ou passer --repertoire"
            )
    ecarts = audit(repertoire)
    conforme = all(not notes for notes in ecarts.values())

    comparaisons: list[tuple[str, dict[str, Any]]] = []
    for cible in options.compare:
        cle, signe, chemin = cible.partition("=")
        if not signe or not chemin:
            parser.error(f"--compare attend CLE[/SEGMENT]=FICHIER, lu : {cible!r}")
        nom, _, cle_segment = cle.strip().partition("/")
        try:
            resultat = comparer_amont(repertoire, nom, cle_segment, Path(chemin))
        except KeyError as exc:
            parser.error(str(exc).strip("'"))
        comparaisons.append((cible, resultat))
        conforme = conforme and bool(resultat["identique"])

    rapport: dict[str, Any] = {
        "repertoire": str(repertoire),
        "corpora": {
            fichier: {"conforme": not notes, "ecarts": notes}
            for fichier, notes in ecarts.items()
        },
        "comparaisons": [resultat for _, resultat in comparaisons],
        "conforme": conforme,
    }
    if options.json:
        print(json.dumps(rapport, ensure_ascii=True, indent=2))
    else:
        print(_texte_audit(ecarts))
        for cible, resultat in comparaisons:
            print(_texte_compare(cible, resultat))
    return 0 if conforme else 1


if __name__ == "__main__":
    sys.exit(main())
