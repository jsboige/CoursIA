#!/usr/bin/env python3
"""Les cinq criteres de lecture de l'issue #27589 — la MESURE, hors carnet.

Pourquoi ce script existe
-------------------------
La mesure du tableau des cinq criteres (deux sources nommees par le body de
l'issue #27589, plus le compagnon Lean du depot) vivait dans le carnet
``MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/14-deux-annonces-grh-meme-jour.ipynb``
(cellule 42, section 11). Deux gestes distincts y etaient melanges : la
**synthese pedagogique** (le tableau, les statuts, la lecture) et la **mesure
reproductible** (lecture d'archives, empreintes, inspection de l'arbre Lean).

Ce script est le livrable technique distinct : il porte la mesure, il se
rejoue hors du carnet, et le carnet ne garde que la synthese, ses statuts et
ses sources.

Ce qui est mesure
------------------
* Les deux sources nommees : leur copie archivee au gisement partage
  (fichier, rayon, sha256, taille). Les **comptes de marqueurs sont un releve**
  (06/12/2026, sur les copies de reference) : le script en **verifie l'empreinte**
  sha256 de la copie archivee — l'integrite de la source de record — et ne
  pretend pas recalculer un compte qu'il ne sait pas recompter de facon
  equivalente (le compte de la note PDF suppose une extraction de texte).
* Le compagnon Lean du depot, mesure **vivant** dans l'arbre : le lac
  ``gkdim_lean`` (fichiers .lean, lignes, ``sorry``, axiomes declares,
  empreintes) et le carnet ``GROTH-07-Capacity-Lean`` (cellules executees,
  anomalies, certificats d'axiomes cites dans les sorties).

Usage
-----
    python scripts/audit/rh_27589_cinq_criteres.py
    python scripts/audit/rh_27589_cinq_criteres.py --json
    python scripts/audit/rh_27589_cinq_criteres.py --gisement "G:/Mon Drive/MyIA/IA/Bibliographie IA"

Codes de sortie : 0 (rapport produit), 2 (incident d'entree : gisement ou
depot introuvable). Un rapport produit n'est jamais un verdict : les statuts
sont derives des mesures, la lecture reste celle du carnet.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import sys
from pathlib import Path
from typing import Any

# L'organe Lean est un script, pas un paquet : il s'importe a plat, comme les
# quatre autres consommateurs de `count_code_sorry` dans l'arbre
# (`scripts/lean/check_certified_sorry.py`, `check_manifest_target_gap.py`,
# `lean_material_map.py`, `check_added_axioms_cliquet.py`). Le chemin est derive
# de `__file__` : la commande documentee doit tourner depuis la racine du depot
# (`python scripts/audit/rh_27589_cinq_criteres.py`), ou `sys.path[0]` vaut le
# repertoire du script et non la racine -- l'import de paquet
# `from scripts.lean...` echouait alors en `ModuleNotFoundError`.
_LEAN_UTILS_DIR = Path(__file__).resolve().parents[1] / "lean"
if str(_LEAN_UTILS_DIR) not in sys.path:
    sys.path.insert(0, str(_LEAN_UTILS_DIR))

from count_code_sorry import scan_lake, strip_lean_comments  # noqa: E402

#: La DECLARATION d'un axiome : les modificateurs de l'organe
#: (`count_code_sorry._DECL_MODIFIERS`) -- `unsafe`, `partial`, `private`,
#: `protected`, `noncomputable` -- et les attributs `@[...]`.
#:
#: Les deux familles ne separement PAS le blanc : l'ATTRIBUT est suivi de son
#: propre `\s*`, le MOT-CLE de son propre `\s+`. Un seul blanc entre l'attribut
#: et le mot-cle a deux lectures possibles (le `\s*` de l'attribut ou le `\s+`
#: commun), et la repetition du groupe rendait l'analyse exponentielle sur une
#: ligne `@[] @[] @[] ...` -- l'alerte CodeQL « Inefficient regular
#: expression » sur ce motif. Separe, il n'y a plus qu'une facon de decouper.
RE_AXIOME = re.compile(
    r"\s*(?:@\[[^\]]*\]\s*|(?:private|protected|noncomputable|partial|unsafe)\s+)*"
    r"axiom\s+([A-Za-z0-9_.]+)"
)


def axiome_de(ligne: str) -> str | None:
    """Le nom de l'axiome declare par cette ligne, ou ``None``."""
    trouve = RE_AXIOME.match(ligne)
    return trouve.group(1) if trouve else None


CRITERES = (
    "C1_rejeu_par_noyau",
    "C2_axiomes",
    "C3_sorry",
    "C4_enonce_publie",
    "C5_relecture",
)

LIBELLES = {
    "C1_rejeu_par_noyau": "rejeu par noyau",
    "C2_axiomes": "certificats d'axiomes",
    "C3_sorry": "absence de sorry",
    "C4_enonce_publie": "equivalence avec l'enonce publie",
    "C5_relecture": "etat de relecture",
}

# Releve du 06/12/2026 sur les copies archivees du gisement partage.
# `sha256` et `octets` decrivent la copie de reference : le script en verifie
# l'empreinte sur la copie reellement presente. `marqueurs` : (motif, compte,
# statut), ou le statut est un jugement de relecture :
#   "atteste"      le passage etablit que le critere est couvert par la source ;
#   "consultation" la source parle d'un conseil, sans relecture de la preuve ;
#   "incidental"   le marqueur est present, mais parle d'autre chose.
SOURCES_ARCHIVEES: dict[str, dict[str, Any]] = {
    "Stavrianos (18/11/2026)": {
        "fichier": "2026 - Stavrianos - GPT-6.2 Astra Formalizes Smoktunowicz's Gap Theorem (web).md",
        "rayon": "Symbolic/Automated Theorem Proving and Lean",
        "sha256": "805dd53157aa4640adfdb9aac374b9e6b28e13491f907e39abafd3ecf26ea56a",
        "octets": 25303,
        "releve_le": "2026-12-06",
        "marqueurs": {
            "C1_rejeu_par_noyau": [("clean[- ]room", 1, "atteste"), ("independent kernel", 1, "atteste"), ("replay", 1, "atteste"), ("independently", 1, "atteste"), ("kernel", 1, "atteste")],
            "C2_axiomes": [("propext", 1, "atteste"), (r"quot\.sound", 1, "atteste"), (r"classical\.choice", 1, "atteste"), ("standard axioms", 2, "atteste"), (r"\baxioms?\b", 3, "atteste")],
            "C3_sorry": [(r"\bsorry\b", 2, "atteste")],
            "C4_enonce_publie": [("statement matches", 1, "atteste"), ("theorem 1", 1, "atteste"), (r"\bstatement\b", 5, "atteste")],
            "C5_relecture": [("by hand", 1, "atteste"), ("only language model", 1, "incidental")],
        },
    },
    "Alpoge (note de novembre 2026)": {
        "fichier": "2026 - Alpöge - Remark on the Riemann Hypothesis - a proof with Claude.pdf",
        "rayon": "NumberTheory",
        "sha256": "b244a8da8131fe2dcec09815677f6e08c4b2906594d1e61a4f184a2e7f0c5a09",
        "octets": 245114,
        "releve_le": "2026-12-06",
        "marqueurs": {
            "C1_rejeu_par_noyau": [],
            "C2_axiomes": [],
            "C3_sorry": [],
            "C4_enonce_publie": [("theorem 1", 1, "incidental"), (r"\bcorresponding\b", 3, "incidental")],
            "C5_relecture": [("trusted mathematician", 2, "consultation"), ("consulted", 1, "consultation"), ("advised me", 1, "consultation"), ("leadership", 1, "consultation")],
        },
    },
}


def racine_depot(depart: Path) -> Path:
    """Racine du depot : le dossier qui contient ``MyIA.AI.Notebooks``."""
    for candidat in (depart, *depart.parents):
        if (candidat / "MyIA.AI.Notebooks").is_dir():
            return candidat
    raise RuntimeError("racine du depot introuvable : executer depuis le depot")


def sha256_fichier(chemin: Path) -> str:
    """Empreinte sha256 du contenu d'un fichier."""
    return hashlib.sha256(chemin.read_bytes()).hexdigest()


def verifier_archive(source: dict[str, Any], gisement: Path) -> dict[str, Any]:
    """Verifie la copie archivee d'une source : presence, empreinte, taille."""
    chemin = gisement / source["rayon"] / source["fichier"]
    verdict: dict[str, Any] = {
        "fichier": source["fichier"],
        "rayon": source["rayon"],
        "sha256_attendu": source["sha256"],
        "releve_le": source["releve_le"],
        "chemin": str(chemin),
        "statut": "absente",
    }
    if not chemin.is_file():
        verdict["raison"] = "copie archivee absente du gisement"
        return verdict
    empreinte = sha256_fichier(chemin)
    taille = chemin.stat().st_size
    verdict["sha256_releve"] = empreinte
    verdict["octets_releves"] = taille
    if empreinte == source["sha256"]:
        verdict["statut"] = "empreinte conforme"
    elif taille != source["octets"]:
        verdict["statut"] = "ecart"
        verdict["raison"] = "taille et empreinte differentes du releve"
    else:
        verdict["statut"] = "ecart"
        verdict["raison"] = "empreinte differente, taille identique"
    return verdict


def mesure_lac(racine: Path) -> dict[str, Any]:
    """Fichiers .lean du lac : ``sorry``, axiomes declares, lignes, empreintes."""
    lac = racine / "MyIA.AI.Notebooks" / "SciencesCalcul" / "Mathematiques" / "Grothendieck" / "gkdim_lean"
    if not lac.is_dir():
        raise RuntimeError(f"lac introuvable : {lac}")

    fichiers = sorted(p for p in lac.rglob("*.lean") if ".lake" not in p.parts)
    mesure_sorry = scan_lake(lac, racine)
    lignes = 0
    axiomes: list[str] = []
    for fichier in fichiers:
        texte = fichier.read_text(encoding="utf-8", errors="replace")
        lignes += len(texte.splitlines())
        # Les commentaires sont blanchis par l'organe (positions preservees) :
        # un `axiom` ecrit dans un commentaire `/- ... -/` ou `-- ...` n'est
        # pas une declaration. Les modificateurs sont ceux de l'organe
        # (`count_code_sorry._DECL_MODIFIERS`) : `unsafe`, `partial`, `private`,
        # `protected`, `noncomputable` et les attributs `@[...]`.
        for ligne in strip_lean_comments(texte).splitlines():
            nom = axiome_de(ligne)
            if nom:
                axiomes.append(nom)
    sorry = mesure_sorry.distinct_code_sorry
    return {
        "fichiers": len(fichiers),
        "lignes": lignes,
        "sorry": sorry,
        "axiomes": sorted(set(axiomes)),
        "empreintes": {
            str(f.relative_to(racine)).replace("\\", "/"): sha256_fichier(f)
            for f in fichiers
        },
    }


def mesure_carnet_lean(racine: Path) -> dict[str, Any]:
    """Sorties committées du carnet Lean : la preuve de rejeu par noyau.

    On lit le carnet tel qu'il est dans l'arbre : la preuve publiee par le
    depot, et non une affirmation de ce script.
    """
    carnet = racine / "MyIA.AI.Notebooks" / "SciencesCalcul" / "Mathematiques" / "Grothendieck" / "GROTH-07-Capacity-Lean.ipynb"
    if not carnet.is_file():
        raise RuntimeError(f"carnet Lean introuvable : {carnet}")
    contenu = json.loads(carnet.read_text(encoding="utf-8"))
    code = [c for c in contenu["cells"] if c.get("cell_type") == "code"]
    executees = [c for c in code if c.get("execution_count") is not None]
    commandes = 0
    certificats: set[str] = set()
    anomalies = 0
    for cellule in code:
        source = "".join(cellule.get("source") or [])
        commandes += source.count("#print axioms")
        # La sortie brute du noyau rejoue le texte dans son JSON : on ne
        # compte donc pas les occurrences, on garde le jeu d'axiomes.
        for sortie in cellule.get("outputs") or []:
            if sortie.get("output_type") == "error":
                anomalies += 1
            donnees = sortie.get("data") or {}
            texte = donnees.get("text/plain", "")
            texte = "".join(texte) if isinstance(texte, list) else texte
            certificats |= set(re.findall(r"depends on axioms: \[([^\]]*)\]", texte))
    return {
        "cellules_code": len(code),
        "cellules_executees": len(executees),
        "anomalies": anomalies,
        "commandes_axiomes": commandes,
        "certificats": sorted(certificats),
    }


def statut_source(marqueurs: list[tuple[str, int, str]]) -> tuple[str, int]:
    """Statut d'un critere pour une source archivee, derive des marqueurs."""
    pertinents = [m for m in marqueurs if m[2] == "atteste"]
    if pertinents:
        return "declare par la source", len(pertinents)
    if any(m[2] == "consultation" for m in marqueurs):
        return "mentionne, sans relecture", 0
    return "non etabli", 0


def statuts_locaux(mesure_lac_: dict[str, Any], mesure_lean: dict[str, Any],
                   hors_perimetre: bool) -> dict[str, str]:
    """Statut de chaque critere pour le compagnon Lean, derive des mesures."""
    return {
        "C1_rejeu_par_noyau": (
            "verifie par nous"
            if (mesure_lean["cellules_executees"] == mesure_lean["cellules_code"]
                and mesure_lean["anomalies"] == 0)
            else "partiellement verifie"
        ),
        "C2_axiomes": (
            "verifie par nous"
            if (mesure_lean["certificats"]
                and not any("sorryAx" in c for c in mesure_lean["certificats"]))
            else "non etabli"
        ),
        "C3_sorry": ("verifie par nous" if mesure_lac_["sorry"] == 0 else "non verifie"),
        "C4_enonce_publie": (
            "hors perimetre : le compagnon ne formalise pas le trou"
            if hors_perimetre
            else "a verifier"
        ),
        "C5_relecture": "non etabli : rejouabilite publiee, pas de relecture",
    }


def compiler(racine: Path, gisement: Path) -> dict[str, Any]:
    """Assemble le rapport complet : sources verifiees + compagnon mesure."""
    lac = racine / "MyIA.AI.Notebooks" / "SciencesCalcul" / "Mathematiques" / "Grothendieck" / "gkdim_lean"
    en_tete = (lac / "GKdim" / "Core.lean").read_text(encoding="utf-8", errors="replace")[:1500]
    hors_perimetre = ("ne formalise pas" in en_tete) and ("Smoktunowicz" in en_tete)
    mesure = mesure_lac(racine)
    mesure_lean = mesure_carnet_lean(racine)
    noms = list(SOURCES_ARCHIVEES)
    lignes = []
    for cle in CRITERES:
        cellules = []
        for nom in noms:
            statut, nombre = statut_source(SOURCES_ARCHIVEES[nom]["marqueurs"][cle])
            cellules.append(statut + (f" ({nombre} marqueurs)" if nombre else ""))
        lignes.append({
            "critere": cle,
            "libelle": LIBELLES[cle],
            "sources": dict(zip(noms, cellules)),
            "compagnon_lean": statuts_locaux(mesure, mesure_lean, hors_perimetre)[cle],
        })
    return {
        "issue": 27589,
        "sources": [verifier_archive(SOURCES_ARCHIVEES[nom], gisement) for nom in noms],
        "lignes": lignes,
        "lac": mesure,
        "carnet_lean": mesure_lean,
        "hors_perimetre": hors_perimetre,
    }


def rapport_texte(rapport: dict[str, Any]) -> str:
    """Le rapport lisible, identique en fond a celui de la cellule extraite."""
    noms = list(SOURCES_ARCHIVEES)
    sortie: list[str] = []
    sortie.append("=" * 100)
    sortie.append("LES CINQ CRITERES DE LECTURE (#27589)")
    sortie.append("=" * 100)
    for source in rapport["sources"]:
        sortie.append("")
        sortie.append("-- " + source["fichier"])
        sortie.append("   rayon   : " + source["rayon"])
        sortie.append("   sha256  : " + source["sha256_attendu"])
        sortie.append("   releve  : " + source["releve_le"])
        sortie.append("   archive : " + source["statut"]
                      + ("" if "raison" not in source else " (" + source["raison"] + ")"))
    sortie.append("")
    sortie.append("critere | " + " | ".join(noms) + " | notre compagnon Lean")
    sortie.append("-" * 116)
    for ligne in rapport["lignes"]:
        cellules = [ligne["sources"][nom] for nom in noms]
        sortie.append("{:<26} | {:<30} | {:<26} | {}".format(
            ligne["libelle"], cellules[0], cellules[1], ligne["compagnon_lean"]))
    lac = rapport["lac"]
    lean = rapport["carnet_lean"]
    sortie.append("")
    sortie.append("-- notre compagnon Lean, mesure dans cet arbre --")
    sortie.append(f"   lac gkdim_lean : {lac['fichiers']} fichiers .lean, {lac['lignes']} lignes")
    sortie.append(f"   `sorry` dans les .lean : {lac['sorry']}")
    sortie.append("   axiomes declares dans les .lean : "
                  + (", ".join(lac["axiomes"]) if lac["axiomes"] else "aucun"))
    sortie.append(f"   carnet Lean : {lean['cellules_executees']}/{lean['cellules_code']} "
                  f"cellules de code executees, {lean['anomalies']} anomalie(s)")
    sortie.append(f"   commandes `#print axioms` du carnet : {lean['commandes_axiomes']}"
                  + " ; axiomes cites dans les sorties : "
                  + (", ".join("[" + c + "]" for c in lean["certificats"]) or "aucun"))
    sortie.append("   empreintes des .lean :")
    for chemin, empreinte in lac["empreintes"].items():
        sortie.append(f"     {empreinte[:16]}  {chemin}")
    sortie.append("")
    sortie.append("-- la preuve du point 1 : ce que l'archive annonce, ce que le depot porte --")
    sortie.append("   objet annonce  : trou de Smoktunowicz (theoreme de 2006 sur la croissance des algebres graduees)")
    sortie.append("   objet du depot : dimension de Gelfand-Kirillov de K[X] = 1 (croissance lineaire)")
    sortie.append("   volume annonce : ~1 800 lignes de Lean, 94 minutes de calcul (source du 18/11)")
    sortie.append(f"   volume mesure : {lac['lignes']} lignes de Lean, {lac['fichiers']} fichiers .lean")
    sortie.append("   en-tete du compagnon : "
                  + ("il dit lui-meme qu'il ne formalise pas le trou"
                     if rapport["hors_perimetre"] else "a verifier"))
    return "\n".join(sortie)


def main(argv: list[str] | None = None) -> int:
    """Point d'entree : compile le rapport et l'ecrit en humain ou en JSON."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gisement", default=None,
                        help="racine du gisement partage (defaut : RH27589_GISEMENT)")
    parser.add_argument("--repo-root", default=None,
                        help="racine du depot (defaut : deduite du repertoire courant)")
    parser.add_argument("--json", action="store_true", help="sortie machine")
    args = parser.parse_args(argv)

    gisement_brut = args.gisement or os.environ.get("RH27589_GISEMENT")
    if not gisement_brut:
        print(
            "ERREUR : RH27589_GISEMENT n'est pas définie : indiquez la racine du "
            "gisement bibliographique partagé, ou passer --gisement.",
            file=sys.stderr,
        )
        return 2
    try:
        racine = Path(args.repo_root).resolve() if args.repo_root else racine_depot(Path.cwd().resolve())
        gisement = Path(gisement_brut)
        rapport = compiler(racine, gisement)
    except (RuntimeError, OSError) as exc:
        print(f"ERREUR : {exc}", file=sys.stderr)
        return 2

    if args.json:
        print(json.dumps(rapport, ensure_ascii=False, indent=2))
    else:
        print(rapport_texte(rapport))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
