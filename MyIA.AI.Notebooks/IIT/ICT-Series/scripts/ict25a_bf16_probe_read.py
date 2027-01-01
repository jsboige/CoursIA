"""Lecture bf16 des activations d'un adaptateur fusionne (ICT-25a, #5105, Gate 21).

Ce que fait ce script
---------------------
Le rejeu d'entrainement (QLoRA : base gelee 4-bit + adaptateurs bf16) **ne peut
pas** servir au readout : un readout en 4-bit mesurerait l'arrondi NF4, pas
l'effet du post-training. Le rebasculement bf16 est donc un **besoin
d'instrument distinct** (cf `ict25a_merge_bf16.py` et
`docs/ict/ict25a-2b-pre-enregistrement.md`, section 1).

Ce script enchaîne les deux moities du rebasculement, **sur le device qui a
produit les adaptateurs** :

  1. `ict25a_merge_bf16.fusionner` fusionne l'adaptateur PEFT dans la base
     chargee en bf16, et certifie le resultat (empreinte SHA-256 des poids,
     dtype observe, identite de la base et de l'adaptateur) ;
  2. la **batterie de sondes** (`ict25a_probe_battery`) est echantillonnee sur
     le modele fusionne, et le `.npz` + son manifeste sont ecrits -- le
     manifeste porte les SHA-256 du `.npz` et de **chaque** vecteur, donc une
     activation qui derive d'un adaptateur a l'autre se voit sans rien
     reexecuter.

Il n'implemente **aucune** des deux mecaniques : la fusion vient de
`ict25a_merge_bf16`, l'echantillonnage et le manifeste de
`ict25a_probe_battery`. Le script ne fait que les **enchainer** et **certifier**
le resultat.

Ce que ce script ne fait pas
----------------------------

  * il ne garde **aucune copie des poids** fusionnes : le repertoire fusionne
    est ecrit, lu, puis supprime (option `--keep-merged` pour une inspection
    manuelle). Les poids fusionnes sont **regenerables** a partir de la base
    et de l'adaptateur ; ce qui n'est pas regenerable, ce sont les
    activations, et elles sont conservees ;
  * il ne compare rien et ne tient aucun verdict : il ecrit des faits
    (empreintes, vecteurs, dtype observe) ;
  * il ne lit que la **batterie du depot** (`ict25a_probe_battery.BATTERIE`),
    ecrite sur disque puis relue depuis le disque, comme le contrat du module
    l'exige : deux lectures qui lisent deux fichiers differents ne sont pas
    comparables.

Usage (carte de `myia-ai-01` designee par son **identite** ; la charge de
commit de l'hote doit passer sous la barre d'admission avant le lancement) :

    CUDA_DEVICE_ORDER=PCI_BUS_ID \
      CUDA_VISIBLE_DEVICES=GPU-b2d7d542-280b-79f8-2d92-56e57409784d \
      python ict25a_bf16_probe_read.py --base Qwen/Qwen3.5-2B-Base \
        --adapters D:/Dev/ict25a_adapters \
        --out D:/Dev/ict25a_probe/N \
        --summary D:/Dev/ict25a_probe/N/ict25a_bf16_probe_read_N.json

L'identite est preferee a l'index : un echange physique de cartes renumerote
les index sans changer les identites. Mesure du 2026-12-29 sur cette
machine : `CUDA_VISIBLE_DEVICES=2` n'en designait **aucune** (le runtime
CUDA ne voyait que les cartes saines, deux par ordre de bus PCI, et l'ordinal
2 tombait hors bornes).
"""
from __future__ import annotations

import argparse
import json
import re
import shutil
import sys
import traceback
from datetime import datetime, timezone
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from ict25a_merge_bf16 import fusionner  # noqa: E402
from ict25a_probe_battery import (  # noqa: E402
    BATTERIE,
    chemin_artefact,
    charger_batterie,
    echantillonner,
    ecrire_batterie,
    ecrire_manifeste,
    ecrire_npz,
    forward_transformers,
    plan_instrumentation,
)

#: Nom d'un adaptateur : `<bras>_s<graine>` (ex. `N_s0`, `Np_s42`).
NOM_ADAPTATEUR = re.compile(r"^(?P<bras>.+)_s(?P<graine>\d+)$")

#: Etape du checkpoint lue dans le readout : le nombre de pas du run qui a
#: produit l'adaptateur. L'adaptateur ecrit a la fin du run est le checkpoint
#: final ; le parametre est declare plutot que devine.
ETAPE_DEFAUT = 120


def lister_adaptateurs(racine: Path) -> list[tuple[str, Path, str, int]]:
    """Les adaptateurs presents, tries par (bras, graine).

    Un repertoire qui n'est pas un adaptateur (`adapter_config.json` absent) est
    ignore : le runner ecrit d'autres choses a cote des adaptateurs. Une
    **racine absente** n'est pas une erreur : c'est le cas "aucun adaptateur a
    lire", et le lecteur doit le dire sur une ligne, pas lever une
    `FileNotFoundError` (le cas mesure : la racine 0.8B du rejeu n'existe pas
    sur ce siege).
    """
    trouves: list[tuple[str, Path, str, int]] = []
    if not racine.is_dir():
        return trouves
    for dossier in sorted(racine.iterdir()):
        if not dossier.is_dir():
            continue
        if not (dossier / "adapter_config.json").is_file():
            continue
        trouve = NOM_ADAPTATEUR.match(dossier.name)
        if trouve is None:
            raise ValueError(
                f"nom d'adaptateur non conforme : {dossier.name} "
                f"(attendu <bras>_s<graine>, ex. N_s0)")
        trouves.append((dossier.name, dossier, trouve.group("bras"),
                        int(trouve.group("graine"))))
    trouves.sort(key=lambda item: (item[2], item[3]))
    return trouves


class _ModeleSansGradient:
    """Enveloppe le modele et coupe le gradient **au moment de l'appel**.

    Le gradient est coupe ici plutot que dans l'appelant : le module reste
    importable et testable **sans torch** (la suite de tests de la serie
    tourne sur CPU, sans torch), et le contrat de la batterie -- « le
    gradient est coupe par l'appelant » -- reste tenu par ce module.
    """

    def __init__(self, modele):
        self._modele = modele

    def __call__(self, **kwargs):
        import torch  # noqa: PLC0415  (import local : le module reste testable)
        with torch.no_grad():
            return self._modele(**kwargs)

    def __getattr__(self, nom):
        return getattr(self._modele, nom)


def charger_modele(fusionne: Path):
    """Charge le modele fusionne en bf16 sur le device, et son tokenizer.

    Le device est celui que le processus voit : sous une designation par
    identite, `cuda:0` **est** la carte designee, quel que soit son rang
    physique sur la machine. Le modele est charge en bf16 et
    jamais quantifie : un readout en 4-bit mesurerait l'arrondi NF4, pas
    l'effet du post-training.
    """
    import torch  # noqa: PLC0415  (import local : le module reste testable)
    from transformers import (  # noqa: PLC0415
        AutoModelForCausalLM,
        AutoTokenizer,
    )

    modele = AutoModelForCausalLM.from_pretrained(
        str(fusionne), dtype=torch.bfloat16)
    modele.to("cuda")
    modele.eval()
    tokenizer = AutoTokenizer.from_pretrained(str(fusionne))
    return _ModeleSansGradient(modele), tokenizer


def liberer_memoire(modele) -> None:
    """Rend la memoire du device au run (le run lit plusieurs adaptateurs)."""
    import torch  # noqa: PLC0415  (import local : le module reste testable)
    del modele
    torch.cuda.empty_cache()


def lire_et_ecrire(racine: Path, adaptateur: str, fusionne: Path, bras: str,
                    graine: int, etape: int, couche: str, position: str,
                    plan: dict, modele_base: str) -> tuple[Path, Path]:
    """Echantillonne la batterie sur le modele fusionne, ecrit `.npz` + manifeste.

    Le champ `modele` du manifeste porte l'identifiant du **modele de base**
    (`--base`), comme les manifestes de la campagne de reference ; c'est
    l'adaptateur qui distingue deux lectures, et il est identifie par le nom
    du fichier (`ict25a_<bras>_s<graine>_step120.npz`) et par la synthese.
    Ecrire a la place le nom de l'adaptateur dans `modele` ferait diverger le
    manifeste de la campagne d'un seul champ, et le lecteur qui compare deux
    campagnes lirait un modele la ou il y a un adaptateur.
    """
    modele, tokenizer = charger_modele(fusionne)

    index = None if couche == "last" else int(couche)

    def forward(prompt: str):
        return forward_transformers(modele, tokenizer, prompt, couche=index)

    echantillons = echantillonner(forward, plan["batterie"], plan["position"])

    npz = ecrire_npz(
        chemin_artefact(racine, bras, graine, etape, ".npz"),
        echantillons,
        couche=plan["couche"], position=plan["position"],
        empreinte=str(plan["empreinte_batterie"]))
    manifeste = ecrire_manifeste(
        chemin_artefact(racine, bras, graine, etape, ".manifeste.json"),
        echantillons, npz,
        bras=bras, graine=graine, etape=etape, modele=modele_base,
        couche=plan["couche"], position=plan["position"],
        empreinte=str(plan["empreinte_batterie"]))

    liberer_memoire(modele)
    return npz, manifeste


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("--base", required=True,
                   help="identifiant HF ou chemin du modele de base (bf16)")
    p.add_argument("--adapters", required=True,
                   help="racine des adaptateurs (un repertoire par adaptateur)")
    p.add_argument("--out", required=True,
                   help="racine stable des artefacts de la lecture")
    p.add_argument("--merged-root", default=None,
                   help="racine des modeles fusionnes (ecrits puis supprimes) ; "
                        "par defaut, un frere de --out, pour qu'aucun poids "
                        "fusionne n'entre dans l'arbre d'artefacts")
    p.add_argument("--summary", default=None,
                   help="chemin du JSON de synthese (liste des adaptateurs lus)")
    p.add_argument("--etape", type=int, default=ETAPE_DEFAUT,
                   help=f"pas du checkpoint lu (defaut : {ETAPE_DEFAUT})")
    p.add_argument("--couche", default="last",
                   help="couche lue : 'last' ou un index (defaut : last)")
    p.add_argument("--position", default="last",
                   help="position lue : 'last' ou 'mean' (defaut : last)")
    p.add_argument("--base-artefact", default=None,
                   help="racine a partir de laquelle publier les chemins")
    p.add_argument("--keep-merged", action="store_true",
                   help="conserver les modeles fusionnes (inspection manuelle)")
    args = p.parse_args(argv)

    racine = Path(args.out).expanduser().resolve()
    racine.mkdir(parents=True, exist_ok=True)
    fusionnes = (Path(args.merged_root).expanduser().resolve()
                 if args.merged_root else racine.parent / (racine.name + "_merged"))
    fusionnes.mkdir(parents=True, exist_ok=True)

    # La batterie est ecrite sur disque puis relue depuis le disque : le run
    # lit un fichier, jamais une variable en memoire.
    chemin_batterie = ecrire_batterie(racine, BATTERIE)
    prompts, graine_batterie = charger_batterie(chemin_batterie)
    plan = plan_instrumentation(racine, chemin_batterie,
                                couche=args.couche, position=args.position)
    print(f"[read] batterie={chemin_batterie.name} "
          f"empreinte={plan['empreinte_batterie'][:12]} "
          f"graine={graine_batterie} prompts={len(prompts)}")

    adaptateurs = lister_adaptateurs(Path(args.adapters).expanduser().resolve())
    if not adaptateurs:
        print("[read] aucun adaptateur trouve", file=sys.stderr)
        return 1

    synthese: list[dict] = []
    echecs = 0
    for nom, dossier, bras, graine in adaptateurs:
        depart = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
        cible = fusionnes / nom
        entree: dict = {"adaptateur": nom, "bras": bras, "graine": graine,
                        "etape": args.etape, "debut_utc": depart}
        try:
            certificat = fusionner(args.base, str(dossier), str(cible),
                                   args.base_artefact)
            npz, manifeste = lire_et_ecrire(
                racine, nom, cible, bras, graine, args.etape,
                args.couche, args.position, plan, args.base)
            entree.update({
                "statut": "ok",
                "fusion": {
                    "base": certificat["base"],
                    "dtype_observe": certificat.get("dtype_observe"),
                    "sha256_dossier": certificat["sha256_dossier"],
                    "sha256_poids": certificat["sha256_poids"],
                },
                "npz": {"chemin": npz.name,
                        "sha256": json.loads(
                            manifeste.read_text(encoding="utf-8")
                        )["npz"]["sha256"]},
                "manifeste": manifeste.name,
                "empreinte_batterie": plan["empreinte_batterie"],
            })
            print(f"[read] {nom} : ok dtype={certificat.get('dtype_observe')} "
                  f"poids={certificat['sha256_dossier'][:12]} "
                  f"npz={npz.name}")
        except Exception as erreur:  # noqa: BLE001  (un echec porte son etat)
            echecs += 1
            entree.update({"statut": "echec", "erreur": str(erreur),
                           "trace": traceback.format_exc(limit=8)})
            print(f"[read] {nom} : ECHEC {erreur}", file=sys.stderr)
        finally:
            if not args.keep_merged and cible.is_dir():
                shutil.rmtree(cible, ignore_errors=True)
        synthese.append(entree)

    charge = {
        "schema": 1,
        "cree_le_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "base": args.base,
        "couche": args.couche,
        "position": args.position,
        "etape": args.etape,
        "batterie": {"fichier": chemin_batterie.name,
                     "graine": graine_batterie,
                     "empreinte": plan["empreinte_batterie"],
                     "prompts": len(prompts)},
        "adaptateurs": synthese,
        "echecs": echecs,
    }
    if args.summary:
        chemin = Path(args.summary).expanduser().resolve()
        chemin.parent.mkdir(parents=True, exist_ok=True)
        chemin.write_text(json.dumps(charge, ensure_ascii=False, indent=2) + "\n",
                          encoding="utf-8")
        print(f"[read] synthese -> {chemin}")
    print(f"[read] {len(synthese) - echecs}/{len(synthese)} adaptateurs lus")
    return 1 if echecs else 0


if __name__ == "__main__":
    raise SystemExit(main())
