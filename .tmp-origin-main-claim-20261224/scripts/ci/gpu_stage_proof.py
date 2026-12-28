#!/usr/bin/env python3
"""Preuve des trois etages de la ventilation GPU, d'un run a l'autre.

Le mecanisme de ventilation a trois etages est **code** dans le lanceur
`scripts/ci/run_guarded.py` : le gate du ledger (`check_pending`) est consulte,
puis l'observation `held` est ecrite **avant** le premier appel CUDA, puis
l'observation `released` est ecrite au teardown. Ce que le mecanisme n'etait
PAS capable de prouver, c'est qu'un run donne **est passe par les trois
etages, dans cet ordre**. Un run lance par un script a la main (bash, appel
direct de la sonde) contourne le lanceur : il occupe le device, et le registre
continue d'annoncer l'etat d'avant -- c'est le defaut mesure sur la campagne
#15293 du 2026-12-23 (le ledger portait `released` du 2026-12-22T18:19:03Z
pendant qu'un run GRPO occupait la carte 2 depuis le 2026-12-23T17:46:09Z).

Cet organe lit le **journal** du lanceur et rend une preuve, etage par etage :

1. **gate d'admission** -- `admission GPU : verdict <V> pour <entite>` ;
2. **reservation pre-run** -- `gpu-reservation : held ecrit pour <entite>` ;
3. **liberation** -- `gpu-reservation : released ecrit pour <entite>`.

L'**ordre** est etabli par la **position des lignes** dans le journal, pas par
les horodatages : `_say` y ecrit `[%H:%M:%S]` en heure **locale** et sans
date, donc deux lignes a cheval sur minuit se lisaient de facon trompeuse.
La position, elle, est l'ordre reel d'ecriture.

Le registre produit par l'organe de mesure (`scripts/ci/gpu_register.py`) se
controle en meme temps : `--registre` rend exit 1 si le registre publie
contredit sa propre paire (engagement / plafond / marge). C'est la preuve que
le texte cite bien la grandeur qu'il publie.

Sorties : 0 preuve complete · 1 au moins un etage manque, hors ordre, ou le
registre est incoherent · 2 usage invalide ou journal illisible.

Usage :
    python scripts/ci/gpu_stage_proof.py --journal run.log
    python scripts/ci/gpu_stage_proof.py --journal run.log --registre registre.md
    python scripts/ci/gpu_stage_proof.py --journal run.log --json
"""
from __future__ import annotations

import argparse
import json
import sys
from dataclasses import dataclass, field
from pathlib import Path

CI_DIR = Path(__file__).resolve().parent

#: Les trois etages, dans l'ordre ou ils doivent se trouver. Chaque etage est
#: un marqueur litteral du journal du lanceur : le marqueur EST la preuve, il
#: n'est pas deduit d'une autre ligne.
ETAGES = (
    {
        "num": 1,
        "nom": "gate d'admission",
        "marqueur": "admission GPU : verdict ",
        "detail": "le ledger a ete consulte avant le lancement",
    },
    {
        "num": 2,
        "nom": "reservation pre-run",
        "marqueur": "gpu-reservation : held ecrit pour ",
        "detail": "l'observation `held` existe avant le premier appel CUDA",
    },
    {
        "num": 3,
        "nom": "liberation",
        "marqueur": "gpu-reservation : released ecrit pour ",
        "detail": "l'observation `released` ferme la fenetre de reservation",
    },
)

#: Marqueur de publication du `held` : la flotte doit voir la reservation. Le
#: lanceur REFUSE le lancement si la publication echoue, donc un journal qui
#: porte l'ecriture mais pas la publication ne peut pas decrire un run lance.
MARQUEUR_PUBLICATION = "gpu-reservation : held PUBLIE sur "

#: Refus du lanceur : la presence d'un refus explique l'absence d'un etage.
MARQUEUR_REFUS = "REFUS : "


@dataclass
class Etage:
    """Un etage du mecanisme, lu dans le journal du lanceur."""

    num: int
    nom: str
    detail: str
    present: bool = False
    ligne: str = ""
    index: int = -1

    @property
    def verdict(self) -> str:
        return "PRESENT" if self.present else "ABSENT"

    def rendre(self) -> dict:
        return {
            "num": self.num,
            "nom": self.nom,
            "detail": self.detail,
            "verdict": self.verdict,
            "ligne": self.ligne,
        }


@dataclass
class Preuve:
    """La preuve rendue : les etages, l'ordre, le registre."""

    etages: list[Etage] = field(default_factory=list)
    publie: bool = False
    refus: str = ""
    ordre_ok: bool = False
    registre_liste: bool = False
    registre_ecarts: list[str] = field(default_factory=list)
    journal_illisible: bool = False

    @property
    def complet(self) -> bool:
        """Le run est-il passe par les trois etages, dans l'ordre ?"""
        if not all(etage.present for etage in self.etages):
            return False
        if not self.ordre_ok:
            return False
        if self.refus:
            return False
        return True

    @property
    def registre_ok(self) -> bool:
        """Le registre produit est-il coherent ? (absent = non controle)"""
        if not self.registre_liste:
            return False
        return not self.registre_ecarts

    def ecarts(self) -> list[str]:
        """Les raisons pour lesquelles la preuve n'est pas complete."""
        manques: list[str] = []
        for etage in self.etages:
            if not etage.present:
                manques.append(
                    f"etage {etage.num} ({etage.nom}) absent du journal : "
                    f"{etage.detail}")
        if self.etages and all(e.present for e in self.etages) \
                and not self.ordre_ok:
            manques.append(
                "les etages ne sont pas dans l'ordre : le journal porte "
                + ", ".join(str(e.num) for e in self.etages)
                + " dans un autre ordre que 1, 2, 3")
        if self.refus:
            manques.append(f"le lanceur a refuse : {self.refus}")
        if self.registre_liste and self.registre_ecarts:
            manques.extend(self.registre_ecarts)
        return manques


def _charger_gpu_register():
    """Importe l'organe de mesure `scripts/ci/gpu_register.py`."""
    if str(CI_DIR) not in sys.path:
        sys.path.insert(0, str(CI_DIR))
    import gpu_register  # noqa: PLC0415 - import tardif, chemin ajoute ci-dessus
    return gpu_register


def lire_etages(texte: str) -> list[Etage]:
    """Lit les trois etages dans le journal, avec la position de leur ligne."""
    lignes = texte.splitlines()
    etages: list[Etage] = []
    for modele in ETAGES:
        etage = Etage(num=modele["num"], nom=modele["nom"],
                      detail=modele["detail"])
        for index, ligne in enumerate(lignes):
            if modele["marqueur"] in ligne:
                etage.present = True
                etage.ligne = ligne.strip()
                etage.index = index
                break
        etages.append(etage)
    return etages


def lire_refus(texte: str) -> str:
    """Rend le premier refus du lanceur, s'il y en a un."""
    for ligne in texte.splitlines():
        if MARQUEUR_REFUS in ligne:
            return ligne.strip()
    return ""


def verifier_ordre(etages: list[Etage]) -> bool:
    """Les etages sont-ils dans l'ordre 1, 2, 3 ?

    L'ordre est etabli par la **position des lignes**, pas par les
    horodatages du journal : ceux-ci sont en heure locale et sans date.
    """
    indices = [etage.index for etage in etages if etage.present]
    return indices == sorted(indices) and len(indices) == len(etages)


def prouver(journal: str, registre: str | None = None) -> Preuve:
    """Rend la preuve a partir du journal (et, optionnellement, du registre)."""
    etages = lire_etages(journal)
    preuve = Preuve(
        etages=etages,
        publie=MARQUEUR_PUBLICATION in journal,
        refus=lire_refus(journal),
        ordre_ok=verifier_ordre(etages),
    )
    if registre is not None:
        preuve.registre_liste = True
        gpu_register = _charger_gpu_register()
        preuve.registre_ecarts = list(gpu_register.divergences(registre))
    return preuve


def rendre(preuve: Preuve, journal: str = "") -> str:
    """Rend la preuve en francais, etage par etage."""
    lignes: list[str] = []
    if journal:
        lignes.append(f"Journal : {journal}")
        lignes.append("")
    lignes.append("Preuve des trois etages de la ventilation GPU")
    lignes.append("")
    for etage in preuve.etages:
        marque = "PRESENT" if etage.present else "ABSENT"
        ligne = (f"- etage {etage.num} -- **{etage.nom}** : {marque}"
                 f" -- {etage.detail}")
        if etage.present:
            ligne += f"\n  > {etage.ligne}"
        lignes.append(ligne)
    lignes.append("")
    lignes.append(
        f"- publication du `held` a la flotte : "
        f"{'PUBLIE' if preuve.publie else 'ABSENT'}")
    if preuve.refus:
        lignes.append(f"- refus du lanceur : {preuve.refus}")
    lignes.append(
        f"- ordre des etages : {'CONFORME (1, 2, 3)' if preuve.ordre_ok else 'NON CONFORME'}")
    if preuve.registre_liste:
        lignes.append(
            f"- registre produit par l'organe : "
            f"{'COHERENT' if preuve.registre_ok else 'INCOHERENT'}")
        for ecart in preuve.registre_ecarts:
            lignes.append(f"  > {ecart}")
    lignes.append("")
    if preuve.complet and (not preuve.registre_liste or preuve.registre_ok):
        lignes.append("VERDICT : le run est passe par les trois etages, "
                      "dans l'ordre.")
    else:
        lignes.append("VERDICT : la preuve n'est pas complete.")
        for ecart in preuve.ecarts():
            lignes.append(f"- {ecart}")
    return "\n".join(lignes)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Preuve des trois etages de la ventilation GPU.")
    parser.add_argument("--journal", required=True,
                        help="journal du lanceur (run_guarded.py --log)")
    parser.add_argument("--registre", default=None,
                        help="registre produit par gpu_register.py, a controler")
    parser.add_argument("--json", action="store_true",
                        help="rend la preuve en JSON au lieu du texte")
    args = parser.parse_args(argv)

    try:
        journal = Path(args.journal).read_text(encoding="utf-8")
    except OSError as exc:
        print(f"REFUS : journal illisible ({exc})", file=sys.stderr)
        return 2
    registre = None
    if args.registre:
        try:
            registre = Path(args.registre).read_text(encoding="utf-8")
        except OSError as exc:
            print(f"REFUS : registre illisible ({exc})", file=sys.stderr)
            return 2

    preuve = prouver(journal, registre)
    if args.json:
        print(json.dumps({
            "complet": preuve.complet,
            "ordre_ok": preuve.ordre_ok,
            "publie": preuve.publie,
            "refus": preuve.refus,
            "registre_liste": preuve.registre_liste,
            "registre_ok": preuve.registre_ok,
            "registre_ecarts": preuve.registre_ecarts,
            "etages": [etage.rendre() for etage in preuve.etages],
            "ecarts": preuve.ecarts(),
        }, ensure_ascii=False, indent=2))
    else:
        print(rendre(preuve, args.journal))
    if preuve.complet and (not preuve.registre_liste or preuve.registre_ok):
        return 0
    return 1


if __name__ == "__main__":
    sys.exit(main())
