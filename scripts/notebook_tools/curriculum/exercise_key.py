#!/usr/bin/env python3
"""Cle unique d'exercice : l'identite d'un exercice de TP, partageable entre classes.

Issue #31232 (escalade EPF des soutenances du 08/12) : deux classes peuvent
reserver le meme exercice parce que l'exclusivite vit dans UN classeur. La
cle ci-dessous est l'identite de l'exercice, hors classe et hors numerotation
de classe, pour qu'une reserve prise dans une classe se voie dans l'autre.

Deux regles de fond :

1. L'ancre de l'exercice est son CONTENU, pas son numero. Le catalogue de
   cohorte compte 93 titres sur 700 dont le numero differe de l'ordinal
   (`ordinal_in_notebook`), et les codes `EX-` sont remintes a chaque
   rafraichissement : ni l'un ni l'autre ne peut porter une identite.
2. L'ancre du carnet est son identifiant stable (`metadata.coursia.id`,
   organe `notebook_ids.py`) quand il existe, sinon son chemin. Mesure du
   08/12 : aucun des 199 carnets de cohorte portes sur cette machine n'en
   porte ; d'ou la migration nommee (frappe des identifiants) et le repli sur
   le chemin, resolu par le registre des renommages.

Aucune ecriture : cet organ lit l'arbre, les catalogues et le registre des
renommages, et rend des cles.

USAGE
-----
    # les cles des exercices d'un carnet :
    python scripts/notebook_tools/curriculum/exercise_key.py key --carnet <chemin>
    # la cle d'un exercice precis (rang ou numero de titre) :
    python scripts/notebook_tools/curriculum/exercise_key.py key --carnet <chemin> --exercice 3
    # les cles d'un catalogue de cohorte (dump JSON ou TSV a 9 colonnes) :
    python scripts/notebook_tools/curriculum/exercise_key.py catalogue --fichier cat.json
    # la cle d'une ligne de reservation (code d'abord, puis chemin + numero) :
    python scripts/notebook_tools/curriculum/exercise_key.py resolve --catalogue cat.json --code EX-1750
    # l'etat du catalogue : ancres en collision, chemins perimes, ids absents :
    python scripts/notebook_tools/curriculum/exercise_key.py check --fichier cat.json

Sortie : 0 = rien a signaler ; 1 = constats ; 2 = lecture impossible.
"""
from __future__ import annotations

import argparse
import csv
import json
import re
import sys
import unicodedata
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[3]
NOTEBOOKS_ROOT = "MyIA.AI.Notebooks"

# titre markdown d'un carnet, comme dans l'outil de cohorte qui extrait les
# exercices (`extract.py`) : c'est cette regle-la qui produit le catalogue.
TITRE_MD_RE = re.compile(r"^\s{0,3}#{1,6}\s+(.+?)\s*#*\s*$", re.M)
# un titre d'exercice commence par (eventuellement) un numero, puis
# « exercice » / « exercise ».
PREFIXE_EXERCICE_RE = re.compile(r"^(?:\d+[a-z]?\s+)?(?:exercice|exercise)\b")
# meme prefixe, numero compris : c'est lui qu'on retire pour l'ancre. Le
# numero peut porter plusieurs lettres (« 1bis »), d'ou `[a-z]*`.
PREFIXE_ORDINAL_RE = re.compile(r"^(?:\d+[a-z]*\s+)?(?:exercice|exercise)\s+(?:\d+[a-z]*\s+)?")
IDENT_STABLE_RE = re.compile(r"^nb-[0-9a-f]{10}$")
MD_POIDS_RE = re.compile(r"\*\*|__|`|(?<!\w)[*_]|[*_](?!\w)")

COLONNES_CATALOGUE = ("ex_code", "selection_label", "ex_title", "ordinal_in_notebook",
                      "cell_index", "notebook_code", "famille", "notebook_title", "path")
ANCRE_AUCUN = "aucun-exercice"


# ---------------------------------------------------------------------------
# Normalisation
# ---------------------------------------------------------------------------

def norm_texte(texte: str) -> str:
    """Minuscules, accents retires, non-alphanumeriques en espaces.

    Meme regle que la normalisation du catalogue de cohorte : deux cles ne
    doivent pas differer par la casse ou par les accents d'un copier-coller.
    """
    t = unicodedata.normalize("NFKD", (texte or "").casefold())
    t = "".join(c for c in t if not unicodedata.combining(c))
    return re.sub(r"[^a-z0-9]+", " ", t).strip()


def sans_md(texte: str) -> str:
    """Le titre d'un exercice sans ses marqueurs de emphase."""
    return MD_POIDS_RE.sub("", texte or "").strip()


def ancre_titre(titre: str) -> str:
    """L'ancre de contenu d'un exercice : son titre normalise, prefixe ordinal retire.

    « Exercice 1 : Verifier l'axiome de continuite » -> « verifier l axiome de
    continuite ». Le numero disparait : il change a chaque renumerotation
    (l'exercice « 1bis » insere plus haut), alors que le contenu ne change
    que si l'on reecrit l'enonce.
    """
    n = norm_texte(titre)
    if PREFIXE_EXERCICE_RE.match(n):
        n = PREFIXE_ORDINAL_RE.sub("", n, count=1).strip()
    return n or norm_texte(titre)


# ---------------------------------------------------------------------------
# Extraction des exercices d'un carnet
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Exercice:
    """Un exercice d'un carnet : son titre, son rang, sa cellule."""

    titre: str
    ordinal: int
    cell_index: int


def _source(cellule: dict) -> str:
    src = cellule.get("source")
    return "".join(src) if isinstance(src, list) else (src or "")


def exercices_du_carnet(chemin: Path) -> list[Exercice]:
    """Les exercices d'un carnet : (titre, rang, index de cellule).

    Meme regle que l'outil de cohorte : un titre markdown qui commence par
    « exercice » (un numero eventuel devant ou derriere), dedoublonne par
    titre normalise. Le rang est le rang parmi les exercices reels : la
    place-holder « Aucun exercice explicite » du catalogue ne le consomme pas.
    """
    carnet = json.loads(chemin.read_text(encoding="utf-8"))
    exercices: list[Exercice] = []
    vus: set[str] = set()
    for index, cellule in enumerate(carnet.get("cells", [])):
        if cellule.get("cell_type") != "markdown":
            continue
        for m in TITRE_MD_RE.finditer(_source(cellule)):
            titre = sans_md(m.group(1))
            n = norm_texte(titre)
            if not PREFIXE_EXERCICE_RE.match(n) or n in vus:
                continue
            vus.add(n)
            exercices.append(Exercice(titre, len(exercices) + 1, index))
    return exercices


def ancres(carnet: list[Exercice]) -> dict[int, str]:
    """L'ancre de chaque exercice (par rang), desambiguisee quand deux exercices la partagent.

    Deux exercices de meme carnet de meme contenu (le « 1bis » du catalogue)
    partagent l'ancre : le rang les separe alors (`...~2`). Sans ce
    suffixe, la reservation d'un des deux prendrait l'autre.
    """
    bases = {ex.ordinal: ancre_titre(ex.titre) for ex in carnet}
    compte = Counter(bases.values())
    return {rang: (ancre if compte[ancre] == 1 else f"{ancre}~{rang}")
            for rang, ancre in bases.items()}


# ---------------------------------------------------------------------------
# Ancre du carnet
# ---------------------------------------------------------------------------

def identifiant_stable(chemin: Path) -> str | None:
    """`metadata.coursia.id` du carnet, s'il en porte un de format valide."""
    try:
        carnet = json.loads(chemin.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None
    meta = carnet.get("metadata")
    coursia = meta.get("coursia") if isinstance(meta, dict) else None
    ident = coursia.get("id") if isinstance(coursia, dict) else None
    return ident if isinstance(ident, str) and IDENT_STABLE_RE.match(ident) else None


_MAPPING_CACHE: dict[str, dict[str, str]] = {}


def _mapping_renommages(repo_root: Path) -> dict[str, str]:
    """Table `ancien chemin -> nouveau chemin` du registre des renommages."""
    cle = str(repo_root)
    if cle not in _MAPPING_CACHE:
        try:
            sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
            from nommage import rename_ledger_io  # noqa: PLC0415
            _MAPPING_CACHE[cle] = rename_ledger_io.read_mapping(repo_root)
        except Exception:  # pragma: no cover - registre absent ou illisible
            _MAPPING_CACHE[cle] = {}
    return _MAPPING_CACHE[cle]


def chemin_actuel(chemin_rel: str, repo_root: Path = REPO_ROOT, profondeur: int = 0) -> str:
    """Le chemin courant d'un carnet : suivi dans le registre des renommages.

    Un catalogue porte des chemins perimes (70 des 269 au 08/12) ; le
    registre dit ou chaque carnet vit desormais. Le chemin n'est PAS
    reecrit sur le disque : seule l'identite est rendue.
    """
    if not chemin_rel:
        return chemin_rel
    if (repo_root / chemin_rel).is_file():
        return chemin_rel
    if profondeur >= 10:
        return chemin_rel
    nouveau = _mapping_renommages(repo_root).get(chemin_rel)
    if nouveau and nouveau != chemin_rel:
        return chemin_actuel(nouveau, repo_root, profondeur + 1)
    return chemin_rel


def ancre_carnet(chemin_rel: str, ident: str | None = None) -> str:
    """L'ancre du carnet : son identifiant stable s'il en a un, sinon son chemin."""
    if ident and IDENT_STABLE_RE.match(ident):
        return ident
    return f"p:{chemin_rel}"


def cle(ancre_carnet_: str, ancre_exercice: str) -> str:
    """La cle complete d'un exercice."""
    return f"{ancre_carnet_}/{ancre_exercice}"


def cle_d_exercice(chemin_rel: str, exercice: Exercice, ancres_: dict[int, str],
                   repo_root: Path = REPO_ROOT) -> str:
    """La cle d'un exercice d'un carnet donne (chemin relatif au depot)."""
    courant = chemin_actuel(chemin_rel, repo_root)
    ident = None
    fichier = repo_root / courant
    if fichier.is_file():
        ident = identifiant_stable(fichier)
    return cle(ancre_carnet(courant, ident), ancres_.get(exercice.ordinal, ancre_titre(exercice.titre)))


# ---------------------------------------------------------------------------
# Catalogue
# ---------------------------------------------------------------------------

@dataclass
class LigneCatalogue:
    """Une ligne du catalogue d'exercices (9 colonnes)."""

    code: str
    titre: str
    ordinal: str
    notebook_code: str
    chemin: str
    ligne: list[str]


def lire_catalogue(fichier: Path) -> tuple[list[str], list[LigneCatalogue]]:
    """Le catalogue d'exercices : entete et lignes.

    Deux formes lues : le dump JSON de l'outil de cohorte (`{"ex": [...]}`)
    et un TSV a 9 colonnes. L'entete nomme les colonnes, donc l'ordre n'est
    pas suppose.
    """
    if fichier.suffix.lower() == ".json":
        donnees = json.loads(fichier.read_text(encoding="utf-8"))
        if isinstance(donnees, dict):
            lignes_brutes = donnees.get("ex") or []
        elif isinstance(donnees, list):
            lignes_brutes = donnees
        else:
            raise ValueError("catalogue JSON de forme inconnue")
    else:
        with open(fichier, encoding="utf-8", newline="") as fh:
            lignes_brutes = [row for row in csv.reader(fh, delimiter="\t")]

    lignes_brutes = [r for r in lignes_brutes if r and any(str(c).strip() for c in r)]
    if not lignes_brutes:
        return list(COLONNES_CATALOGUE), []
    entete = [str(c).strip() for c in lignes_brutes[0]]
    if not set(COLONNES_CATALOGUE) <= set(entete):
        raise ValueError("entete de catalogue inattendue : " + " | ".join(entete))
    index = {nom: entete.index(nom) for nom in COLONNES_CATALOGUE}

    lignes: list[LigneCatalogue] = []
    for brute in lignes_brutes[1:]:
        def champ(nom: str) -> str:
            i = index[nom]
            return str(brute[i]).strip() if i < len(brute) else ""
        lignes.append(LigneCatalogue(
            code=champ("ex_code"),
            titre=champ("ex_title"),
            ordinal=champ("ordinal_in_notebook"),
            notebook_code=champ("notebook_code"),
            chemin=champ("path"),
            ligne=[str(c).strip() for c in brute],
        ))
    return entete, lignes


def cles_du_catalogue(lignes: list[LigneCatalogue], repo_root: Path = REPO_ROOT) -> list[dict]:
    """La cle de chaque ligne du catalogue, avec son etat de resolution.

    L'etat porte trois faits distincts : le chemin est-il encore bon, la
    ligne a-t-elle un identifiant stable, l'ancre est-elle partagee avec une
    autre ligne du meme carnet (desambiguisee par le rang).
    """
    par_carnet: dict[str, list[LigneCatalogue]] = defaultdict(list)
    for ligne in lignes:
        par_carnet[ligne.notebook_code or ligne.chemin].append(ligne)

    resultat: list[dict] = []
    for carnet, lignes_carnet in par_carnet.items():
        bases = [ancre_titre(ligne.titre) for ligne in lignes_carnet]
        compte = Counter(bases)
        for ligne, base in zip(lignes_carnet, bases):
            courant = chemin_actuel(ligne.chemin, repo_root)
            existe = (repo_root / courant).is_file()
            ident = identifiant_stable(repo_root / courant) if existe else None
            ancre = base if compte[base] == 1 else f"{base}~{ligne.ordinal}"
            etat = "RESOLU"
            if not existe:
                etat = "CHEMIN PERIME" if courant != ligne.chemin else "CHEMIN ABSENT"
            elif ident is None:
                etat = "RESOLU SANS ID"
            resultat.append({
                "code": ligne.code,
                "titre": ligne.titre,
                "ordinal": ligne.ordinal,
                "notebook_code": ligne.notebook_code,
                "chemin_catalogue": ligne.chemin,
                "chemin_courant": courant,
                "identifiant_stable": ident,
                "ancre": ancre,
                "cle": cle(ancre_carnet(courant, ident), ancre),
                "etat": etat,
            })
    return resultat


def resoudre_reservation(code: str | None = None, chemin: str | None = None,
                         numero: int | None = None,
                         cles: list[dict] | None = None) -> dict | None:
    """La cle d'une ligne de reservation, resolue par code d'abord.

    Le code d'abord : c'est le seul lien fiable vers l'exercice du catalogue.
    Le chemin et le numero ne servent qu'a defaut, et ne suffisent pas a
    distinguer deux exercices de meme rang d'un carnet renumerote. Si rien
    ne resout, on rend `None` : une correspondance silencieuse vaut mieux
    qu'un faux verdict.
    """
    if cles is None:
        return None
    if code:
        for entree in cles:
            if entree["code"] and entree["code"] == code:
                return entree
    if chemin is not None and numero is not None:
        for entree in cles:
            if entree["ordinal"] != str(numero):
                continue
            if entree["chemin_catalogue"] == chemin or entree["chemin_courant"] == chemin:
                return entree
    return None


# ---------------------------------------------------------------------------
# Commandes
# ---------------------------------------------------------------------------

def _cmd_key(args: argparse.Namespace) -> int:
    chemin_rel = args.carnet.replace("\\", "/")
    fichier = REPO_ROOT / chemin_rel
    if not fichier.is_file():
        courant = chemin_actuel(chemin_rel)
        fichier = REPO_ROOT / courant
        if not fichier.is_file():
            print(f"carnet introuvable : {chemin_rel}", file=sys.stderr)
            return 2
        chemin_rel = courant
    exercices = exercices_du_carnet(fichier)
    table = ancres(exercices)
    courant = chemin_actuel(chemin_rel)
    ident = identifiant_stable(REPO_ROOT / courant)
    ancre_c = ancre_carnet(courant, ident)
    if not exercices:
        entree = {"ancre_carnet": ancre_c, "ancre_exercice": ANCRE_AUCUN,
                  "cle": cle(ancre_c, ANCRE_AUCUN), "titre": "", "ordinal": "", "cell_index": -1}
        print(json.dumps([entree], ensure_ascii=False, indent=1) if args.json
              else f"{entree['cle']}")
        return 0
    sorties = []
    for ex in exercices:
        if args.exercice is not None and ex.ordinal != args.exercice:
            continue
        ancre = table[ex.ordinal]
        sorties.append({
            "ancre_carnet": ancre_c,
            "ancre_exercice": ancre,
            "cle": cle(ancre_c, ancre),
            "titre": ex.titre,
            "ordinal": ex.ordinal,
            "cell_index": ex.cell_index,
        })
    if not sorties:
        print(f"exercice {args.exercice} absent de {chemin_rel}", file=sys.stderr)
        return 2
    if args.json:
        print(json.dumps(sorties, ensure_ascii=False, indent=1))
    else:
        for entree in sorties:
            print(f"{entree['cle']}\t{entree['titre']}")
    return 0


def _charger_catalogue(fichier: Path) -> list[dict]:
    _, lignes = lire_catalogue(fichier)
    return cles_du_catalogue(lignes)


def _cmd_catalogue(args: argparse.Namespace) -> int:
    cles = _charger_catalogue(args.fichier)
    if args.json:
        print(json.dumps(cles, ensure_ascii=False, indent=1))
        return 0
    for entree in cles:
        print(f"{entree['code']}\t{entree['cle']}\t{entree['etat']}\t{entree['titre'][:70]}")
    return 0


def _cmd_resolve(args: argparse.Namespace) -> int:
    cles = _charger_catalogue(args.catalogue)
    entree = resoudre_reservation(code=args.code, chemin=args.carnet,
                                  numero=args.exercice, cles=cles)
    if entree is None:
        print("NON RESOLU", file=sys.stderr)
        return 1
    if args.json:
        print(json.dumps(entree, ensure_ascii=False, indent=1))
    else:
        print(entree["cle"])
    return 0


def _cmd_check(args: argparse.Namespace) -> int:
    cles = _charger_catalogue(args.fichier)
    perimes = [e for e in cles if e["etat"] in ("CHEMIN PERIME", "CHEMIN ABSENT")]
    sans_id = [e for e in cles if e["etat"] == "RESOLU SANS ID"]
    par_cle: dict[str, list[dict]] = defaultdict(list)
    for entree in cles:
        par_cle[entree["cle"]].append(entree)
    collisions = {k: v for k, v in par_cle.items() if len({e["code"] for e in v}) > 1}
    rapport = {
        "lignes": len(cles),
        "chemins_perimes": len(perimes),
        "sans_identifiant_stable": len(sans_id),
        "collisions_d_ancre": len(collisions),
        "exemples_perimes": [e["chemin_catalogue"] for e in perimes[:5]],
        "exemples_collision": [c for c in list(collisions)[:5]],
    }
    if args.json:
        print(json.dumps(rapport, ensure_ascii=False, indent=1))
    else:
        print(f"lignes {rapport['lignes']} | chemins perimes {rapport['chemins_perimes']} "
              f"| sans identifiant stable {rapport['sans_identifiant_stable']} "
              f"| collisions d'ancre {rapport['collisions_d_ancre']}")
        for chemin in rapport["exemples_perimes"]:
            print("  chemin perime :", chemin)
        for c in rapport["exemples_collision"]:
            print("  collision :", c)
    return 1 if (perimes or collisions) else 0


def main(argv: list[str] | None = None) -> int:
    analyseur = argparse.ArgumentParser(description=__doc__,
                                         formatter_class=argparse.RawDescriptionHelpFormatter)
    sous = analyseur.add_subparsers(dest="commande", required=True)

    p_key = sous.add_parser("key", help="les cles des exercices d'un carnet")
    p_key.add_argument("--carnet", required=True, help="chemin du carnet, relatif au depot")
    p_key.add_argument("--exercice", type=int, default=None, help="rang de l'exercice")
    p_key.add_argument("--json", action="store_true")
    p_key.set_defaults(func=_cmd_key)

    p_cat = sous.add_parser("catalogue", help="les cles d'un catalogue")
    p_cat.add_argument("--fichier", required=True, type=Path, help="dump JSON ou TSV")
    p_cat.add_argument("--json", action="store_true")
    p_cat.set_defaults(func=_cmd_catalogue)

    p_res = sous.add_parser("resolve", help="la cle d'une ligne de reservation")
    p_res.add_argument("--catalogue", required=True, type=Path)
    p_res.add_argument("--code", default=None, help="code d'exercice du catalogue")
    p_res.add_argument("--carnet", default=None, help="chemin du carnet")
    p_res.add_argument("--exercice", type=int, default=None, help="rang de l'exercice")
    p_res.add_argument("--json", action="store_true")
    p_res.set_defaults(func=_cmd_resolve)

    p_chk = sous.add_parser("check", help="l'etat d'un catalogue")
    p_chk.add_argument("--fichier", required=True, type=Path)
    p_chk.add_argument("--json", action="store_true")
    p_chk.set_defaults(func=_cmd_check)

    args = analyseur.parse_args(argv)
    try:
        return args.func(args)
    except (OSError, ValueError, json.JSONDecodeError) as exc:
        print(f"ERREUR : {type(exc).__name__} : {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
