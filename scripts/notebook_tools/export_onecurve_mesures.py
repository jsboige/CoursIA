"""Regroupe les mesures d'entrainement OneCurve-GS dans un artefact compact pour le carnet Gen3D-15.

Les entrainements du moteur (OneCurve-GS, projet d'etude de Bart, McMaster ECE 701) sont faits hors
carnet, sur GPU : ce script ne lance rien, il lit les dossiers de runs deja produits et en fait un
fichier .npz que le carnet lit ensuite. Les images jointes sont celles de la scene synthetique
« atelier » (produite par le carnet lui-meme) ; aucune image du jeu LOM n'est jointe, les droits de
redistribution de ce jeu n'etant pas etablis.

Usage :
    python export_onecurve_mesures.py --runs-root <dossier> [--runs-root <dossier> ...] \
        --out <fichier.npz> [--image-groups atelier,atelier_surex] \
        [--image-runs atelier_official_seed0,...] [--image-stems val_0000_enh] \
        [--ecrasement-json <ecrasement.json>]

Le fichier produit contient :
  - "manifest" : JSON (env, amont, liste des runs, notes) ;
  - par run : "val", "loss", "expo", "pseudo" (tableaux 2D + colonnes en JSON), "rung2_state" (JSON) ;
  - par image : "<run>/img_<nom>" (octets JPEG) et la liste des images dans le manifeste ;
  - "ecrasement" (optionnel) : JSON de la part de signal ecrase des photos du jeu LOM, produite
    par mesure_ecrasement_images.py la ou sont les images ; des nombres, jamais une image.

Purement bibliotheque standard + numpy + pillow ; aucun import du moteur amont.
"""

from __future__ import annotations

import argparse
import csv
import io
import json
import re
from pathlib import Path
from typing import Any

import numpy as np
from PIL import Image

NOM_RUN = re.compile(r"^(?P<groupe>.+)_(?P<variante>rung2id|rung2|detach|official)_seed(?P<graine>\d+)$")
VARIANTES = ("official", "detach", "rung2", "rung2id")


def lire_json(chemin: Path) -> Any:
    try:
        return json.loads(chemin.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None


def lire_csv(chemin: Path) -> tuple[list[str], list[list[str]]]:
    """Entetes et lignes d'un CSV ; renvoie ([], []) si le fichier est absent."""
    if not chemin.exists():
        return [], []
    with open(chemin, newline="", encoding="utf-8") as f:
        lecteur = csv.reader(f)
        lignes = list(lecteur)
    if not lignes:
        return [], []
    return lignes[0], lignes[1:]


def en_numeros(entetes: list[str], lignes: list[list[str]]) -> np.ndarray:
    """Un CSV textuel en tableau de flottants ; les colonnes non numeriques deviennent NaN."""
    if not entetes or not lignes:
        return np.zeros((0, 0))
    largeur = len(entetes)
    matrice = np.full((len(lignes), largeur), np.nan)
    for i, ligne in enumerate(lignes):
        for j in range(min(largeur, len(ligne))):
            try:
                matrice[i, j] = float(ligne[j])
            except ValueError:
                continue
    return matrice


CHEMIN_WINDOWS = re.compile(r"^[A-Za-z]:[\\/]")


def sans_chemins_machines(bloc: Any) -> Any:
    """Remplace les chemins absolus d'un bloc JSON par leur dernier segment.

    L'artefact est versionne : il ne doit pas porter le chemin d'un poste. Un resume de run
    contient les chemins absolus du dossier de runs et du checkpoint (``run``, ``ckpt``) ;
    on n'en garde que le nom, qui identifie le run aussi bien. Les deux ecritures sont
    reconnues (POSIX et Windows), pour que le resultat ne depende pas du poste d'export.
    """
    if isinstance(bloc, dict):
        return {cle: sans_chemins_machines(valeur) for cle, valeur in bloc.items()}
    if isinstance(bloc, list):
        return [sans_chemins_machines(item) for item in bloc]
    if isinstance(bloc, str) and (bloc.startswith("/") or CHEMIN_WINDOWS.match(bloc)):
        return bloc.replace("\\", "/").rsplit("/", 1)[-1]
    return bloc


def collecter_runs(racines: list[Path]) -> list[dict[str, Any]]:
    """Un dossier par run : nom, groupe, variante, graine, configuration, mesures."""
    runs: list[dict[str, Any]] = []
    for racine in racines:
        if not racine.is_dir():
            continue
        for dossier in sorted(racine.iterdir()):
            if not dossier.is_dir():
                continue
            correspondance = NOM_RUN.match(dossier.name)
            if correspondance is None:
                continue
            cfg = lire_json(dossier / "cfg.json") or {}
            resume = lire_json(dossier / "rescore" / "val_summary.json")
            stats = sorted((dossier / "stats").glob("train_step*.json")) if (dossier / "stats").is_dir() else []
            dernier_stats = lire_json(stats[-1]) if stats else {}
            entetes_val, lignes_val = lire_csv(dossier / "rescore" / "val_metrics.csv")
            entetes_loss, lignes_loss = lire_csv(dossier / "diagnostics" / "loss_log.csv")
            entetes_expo, lignes_expo = lire_csv(dossier / "diagnostics" / "exposures_by_step.csv")
            entetes_pseudo, lignes_pseudo = lire_csv(dossier / "diagnostics" / "pseudo_targets.csv")
            runs.append(
                {
                    "nom": dossier.name,
                    "chemin": str(dossier),
                    "groupe": correspondance.group("groupe"),
                    "variante": correspondance.group("variante"),
                    "graine": int(correspondance.group("graine")),
                    "cfg": {
                        "seed": cfg.get("seed"),
                        "exp_name": cfg.get("exp_name"),
                        "curve_model": cfg.get("curve_model"),
                        "rung2_F_init": cfg.get("rung2_F_init"),
                        "detach_pseudo_target": cfg.get("detach_pseudo_target"),
                        "max_steps": cfg.get("max_steps"),
                        "sh_degree": cfg.get("sh_degree"),
                        "ssim_lambda": cfg.get("ssim_lambda"),
                        "rung2_attach": cfg.get("rung2_attach"),
                        "rung2_color": cfg.get("rung2_color"),
                        "dark_branch": cfg.get("dark_branch"),
                        "donnees": Path(str(cfg.get("data_dir", ""))).name,
                    },
                    "resume": sans_chemins_machines(resume),
                    "temps_entrainement_s": dernier_stats.get("ellipse_time"),
                    "memoire_gb": dernier_stats.get("mem"),
                    "nb_gaussiennes": dernier_stats.get("num_GS"),
                    "val": (entetes_val, en_numeros(entetes_val, lignes_val)),
                    "loss": (entetes_loss, en_numeros(entetes_loss, lignes_loss)),
                    "expo": (entetes_expo, en_numeros(entetes_expo, lignes_expo)),
                    "pseudo": (entetes_pseudo, en_numeros(entetes_pseudo, lignes_pseudo)),
                    "rung2_state": lire_json(dossier / "diagnostics" / "rung2_state.json"),
                    "dossier": dossier,
                }
            )
    return runs


def images_du_run(dossier: Path, qualite: int, stems: set[str] | None = None) -> list[dict[str, Any]]:
    """Rendus PNG du run, re-encodes en JPEG (qualite reglee) pour l'artefact.

    ``stems`` limite l'export a certains noms de rendu (par exemple ``val_0000_enh``) ;
    sans filtre, tous les rendus du run sont exportes.
    """
    dossier_rendus = dossier / "renders"
    if not dossier_rendus.is_dir():
        return []
    images = []
    for png in sorted(dossier_rendus.glob("*.png")):
        if stems is not None and png.stem not in stems:
            continue
        with Image.open(png) as image:
            image = image.convert("RGB")
            tampon = io.BytesIO()
            image.save(tampon, format="JPEG", quality=qualite)
            donnees = tampon.getvalue()
            taille = [image.height, image.width]
        images.append({"nom": png.stem, "octets": len(donnees), "taille": taille})
    return images


def main() -> int:
    analyseur = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    analyseur.add_argument("--runs-root", action="append", required=True, help="dossier de runs (repetable)")
    analyseur.add_argument("--out", required=True, help="fichier .npz a ecrire")
    analyseur.add_argument(
        "--image-groups",
        default="atelier,atelier_surex",
        help="groupes de runs dont les rendus sont joints (aucune image de LOM n'est redistribuee)",
    )
    analyseur.add_argument("--jpeg-quality", type=int, default=90)
    analyseur.add_argument(
        "--image-runs",
        default="",
        help="noms de runs dont les rendus sont joints (vide = tous les runs des groupes) ; "
        "permet de ne pas joindre les rendus d'un run que le carnet n'affiche pas",
    )
    analyseur.add_argument(
        "--image-stems",
        default="",
        help="noms de rendus a joindre, separes par des virgules (vide = tous les rendus)",
    )
    analyseur.add_argument("--upstream-commit", default="")
    analyseur.add_argument("--upstream-tag", default="v2.0")
    analyseur.add_argument("--note", default="")
    analyseur.add_argument(
        "--notes-file",
        default="",
        help="JSON (environnement, commandes, materiel) ajoute au manifeste sous la cle 'notes'",
    )
    analyseur.add_argument(
        "--ecrasement-json",
        default="",
        help="JSON de mesure_ecrasement_images.py (part de pixels au plafond dans les dossiers "
        "du jeu LOM), joint a l'artefact sous la cle 'ecrasement'",
    )
    arguments = analyseur.parse_args()

    racines = [Path(racine) for racine in arguments.runs_root]
    groupes_images = {g.strip() for g in arguments.image_groups.split(",") if g.strip()}
    runs_images = {r.strip() for r in arguments.image_runs.split(",") if r.strip()}
    stems_images = {s.strip() for s in arguments.image_stems.split(",") if s.strip()} or None
    runs = collecter_runs(racines)
    if not runs:
        print("aucun run trouve dans", ", ".join(str(r) for r in racines))
        return 1

    donnees: dict[str, np.ndarray] = {}
    manifeste: dict[str, Any] = {
        "note": arguments.note,
        "amont": {
            "projet": "OneCurve-GS (Bart, ECE 701, McMaster)",
            "commit": arguments.upstream_commit,
            "tag": arguments.upstream_tag,
            "licence": "Apache-2.0 (composants Luminance-GS et OneCurve-GS)",
        },
        "runs": [],
    }
    if arguments.notes_file:
        notes = lire_json(Path(arguments.notes_file))
        if notes is not None:
            manifeste["notes"] = notes
    if arguments.ecrasement_json:
        ecrasement = lire_json(Path(arguments.ecrasement_json))
        if ecrasement is None:
            print("fichier d'ecrasement illisible :", arguments.ecrasement_json)
            return 1
        manifeste["ecrasement"] = {
            "outil": "scripts/notebook_tools/mesure_ecrasement_images.py",
            "fichier": Path(arguments.ecrasement_json).name,
        }
        donnees["ecrasement"] = np.array(json.dumps(ecrasement, ensure_ascii=False, indent=1))

    for run in runs:
        nom = run["nom"]
        entete = {"nom": nom, "groupe": run["groupe"], "variante": run["variante"], "graine": run["graine"]}
        entete.update(run["cfg"])
        entete["mesures"] = run["resume"]
        entete["temps_entrainement_s"] = run["temps_entrainement_s"]
        entete["memoire_gb"] = run["memoire_gb"]
        entete["nb_gaussiennes"] = run["nb_gaussiennes"]
        manifeste["runs"].append(entete)

        for cle, (entetes, tableau) in (
            ("val", run["val"]),
            ("loss", run["loss"]),
            ("expo", run["expo"]),
            ("pseudo", run["pseudo"]),
        ):
            if tableau.size:
                donnees[f"{nom}/{cle}"] = tableau
                donnees[f"{nom}/{cle}_cols"] = np.array(json.dumps(entetes, ensure_ascii=False))
        if run["rung2_state"] is not None:
            donnees[f"{nom}/rung2_state"] = np.array(json.dumps(run["rung2_state"], ensure_ascii=False))
        if run["groupe"] in groupes_images and (not runs_images or nom in runs_images):
            images = images_du_run(run["dossier"], arguments.jpeg_quality, stems_images)
            if images:
                entete["images"] = []
                for image in images:
                    with Image.open(run["dossier"] / "renders" / f"{image['nom']}.png") as source:
                        converti = source.convert("RGB")
                        tampon = io.BytesIO()
                        converti.save(tampon, format="JPEG", quality=arguments.jpeg_quality)
                        octets = tampon.getvalue()
                    cle = f"{nom}/img_{image['nom']}"
                    donnees[cle] = np.frombuffer(octets, dtype=np.uint8)
                    entete["images"].append({"cle": cle, "taille": image["taille"], "octets": len(octets)})

    donnees["manifest"] = np.array(json.dumps(manifeste, ensure_ascii=False, indent=1))
    sortie = Path(arguments.out)
    sortie.parent.mkdir(parents=True, exist_ok=True)
    np.savez_compressed(sortie, **donnees)
    taille_mo = sortie.stat().st_size / (1024 * 1024)
    print(f"{len(runs)} runs exportes dans {sortie} ({taille_mo:.2f} Mo)")
    for run in runs:
        resume = run["resume"] or {}
        mesure = "non note" if not resume else (
            f"PSNR {resume.get('psnr'):.2f} / bm {resume.get('psnr_gtmean'):.2f} dB"
        )
        print(f"  {run['nom']:32s} {mesure}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
