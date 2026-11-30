#!/usr/bin/env python3
"""memory_consolidation_arm.py -- produit un bras du pilote de consolidation
des memoires : UNE completion, aucun outil.

Le protocole scelle (`docs/genai/pt16-sleep-dreaming-memoire-pre-enregistrement.md`,
section 4) exige « un modele, une passe » : le prompt rendu par
`memory_consolidation_pilot.py --print-prompt` est envoye tel quel, en un seul
message, sans prompt systeme et sans outil. Ce lanceur fait exactement cela.

Ce qu'il ecrit, et uniquement sous `--run-dir` :

  `arm_<bras>.md`         la reponse, non retouchee
  `arm_<bras>.meta.json`  moteur demande et servi, raison d'arret, usage,
                          duree, empreinte du prompt, budget de sortie

Ce qu'il ne fait jamais : tronquer, reecrire, relancer pour obtenir une autre
sortie, afficher une cle. Le plafond de 900 mots est un **critere** juge par
l'organe, pas un controle : le budget `--max-tokens` doit donc etre assez large
pour que la sortie soit complete. Une sortie coupee par le budget est une
sortie fausse (`stop_reason` = `max_tokens`), et une sortie tronquee a la main
serait une sortie falsifiee.

Un bras deja present n'est pas ecrase : le lanceur refuse (code 2) sauf
`--remplace` explicite. Ecraser une sortie deja mesuree detruirait la trace.

Les identifiants et en-tetes sont lus dans l'environnement et **jamais** ecrits
dans les metadonnees : `ANTHROPIC_BASE_URL`, `ANTHROPIC_CUSTOM_HEADERS`. Les
metadonnees decrivent la *forme* de la requete (un message, aucun prompt
systeme, aucun outil, budget de sortie) et le moteur reellement servi ; ni
l'adresse du proxy ni aucune valeur d'en-tete n'y figurent.

Usage :
    memory_consolidation_arm.py --bras B --run-dir <rep> --prompt <prompt_B.md>
    memory_consolidation_arm.py --bras C --run-dir <rep> --prompt <prompt_C.md> \\
        --modele <id_epingle> --max-tokens 16384
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import pathlib
import sys
import time
import urllib.error
import urllib.request

VERSION_ANTHROPIC = "2023-06-01"
DELAI_PAR_DEFAUT = 900


class ErreurLanceur(Exception):
    """Panne explicite du lanceur : le lanceur ne devine jamais."""


def en_tetes(environ: dict) -> tuple[str, dict]:
    """Base et en-tetes du siege, a partir d'un environnement.

    La cle du proxy vit dans `ANTHROPIC_CUSTOM_HEADERS` : elle est placee dans
    les en-tetes de la requete et n'est jamais retournee, ni ecrite, ni
    affichee.
    """
    base = (environ.get("ANTHROPIC_BASE_URL") or "").strip().rstrip("/")
    if not base:
        raise ErreurLanceur("ANTHROPIC_BASE_URL est absent de l'environnement")
    entetes = {"content-type": "application/json",
               "anthropic-version": VERSION_ANTHROPIC}
    for ligne in (environ.get("ANTHROPIC_CUSTOM_HEADERS") or "").splitlines():
        if ":" in ligne:
            nom, valeur = ligne.split(":", 1)
            entetes[nom.strip()] = valeur.strip()
    return base, entetes


def texte_de(charge: dict) -> str:
    """Texte de la reponse : seuls les blocs de type texte sont retenus."""
    morceaux = (bloc.get("text", "") for bloc in charge.get("content", [])
                if bloc.get("type") == "text")
    return "".join(morceaux)


def appeler(base: str, entetes: dict, corps: dict,
            delai: int = DELAI_PAR_DEFAUT) -> tuple[dict, float]:
    """POST sur `<base>/v1/messages` ; rend la charge et la duree en secondes."""
    requete = urllib.request.Request(
        f"{base}/v1/messages",
        data=json.dumps(corps).encode("utf-8"),
        headers=entetes, method="POST")
    debut = time.perf_counter()
    try:
        with urllib.request.urlopen(requete, timeout=delai) as reponse:
            charge = json.loads(reponse.read().decode("utf-8"))
    except urllib.error.HTTPError as exc:
        detail = exc.read().decode("utf-8", errors="replace")[:300]
        raise ErreurLanceur(f"HTTP {exc.code} : {detail}") from exc
    return charge, round(time.perf_counter() - debut, 3)


def metadonnees(bras: str, modele: str, charge: dict, duree: float,
                empreinte_prompt: str, max_tokens: int, texte: str) -> dict:
    """Metadonnees d'une production : forme de la requete et moteur servi.

    Rien de l'environnement n'y entre : ni l'adresse du proxy, ni les valeurs
    d'en-tetes. La forme de la requete est ce qui prouve la conformite au
    protocole (« un modele, une passe ») : un message, aucun prompt systeme,
    aucun outil, un budget de sortie identique pour tous les bras.
    """
    return {
        "bras": bras,
        "modele_demande": modele,
        "modele_servi": charge.get("model"),
        "stop_reason": charge.get("stop_reason"),
        "usage": charge.get("usage"),
        "duree_s": duree,
        "prompt_sha256": empreinte_prompt,
        "requete": {
            "messages": 1,
            "system": None,
            "tools": None,
            "max_tokens": max_tokens,
        },
        "sortie_octets": len(texte.encode("utf-8")),
        "sortie_mots": len(texte.split()),
    }


def chemins_bras(run_dir: pathlib.Path, bras: str) -> tuple[pathlib.Path,
                                                           pathlib.Path]:
    """Chemin du texte et des metadonnees d'un bras."""
    return (run_dir / f"arm_{bras}.md",
            run_dir / f"arm_{bras}.meta.json")


def ecrire_bras(run_dir: pathlib.Path, bras: str, texte: str, meta: dict,
                remplace: bool = False) -> tuple[pathlib.Path, pathlib.Path]:
    """Ecrit la sortie et ses metadonnees. Refuse d'ecraser une sortie mesuree."""
    chemin_texte, chemin_meta = chemins_bras(run_dir, bras)
    if not remplace and (chemin_texte.exists() or chemin_meta.exists()):
        raise ErreurLanceur(
            f"le bras {bras} existe deja dans {run_dir} : une sortie mesuree "
            "ne s'ecrase pas (passer --remplace si c'est voulu)")
    run_dir.mkdir(parents=True, exist_ok=True)
    chemin_texte.write_text(texte, encoding="utf-8", newline="\n")
    chemin_meta.write_text(json.dumps(meta, ensure_ascii=False, indent=2) + "\n",
                            encoding="utf-8", newline="\n")
    return chemin_texte, chemin_meta


def main(argv: list[str]) -> int:
    analyseur = argparse.ArgumentParser(
        description="Produit un bras du pilote (une completion, aucun outil).")
    analyseur.add_argument("--bras", required=True,
                           help="identifiant du bras (B, C ou D)")
    analyseur.add_argument("--run-dir", required=True,
                           help="repertoire de passe : seul lieu ou ecrire")
    analyseur.add_argument("--prompt", required=True,
                           help="prompt rendu par l'organe (--print-prompt)")
    analyseur.add_argument("--modele", default=None,
                           help="identifiant de modele epingle ; par defaut "
                                "l'alias de la session, qui est un bassin a "
                                "basculement et ne garantit pas le meme moteur "
                                "d'un bras a l'autre")
    analyseur.add_argument("--max-tokens", type=int, default=8192,
                           help="budget de sortie, identique pour tous les bras ; "
                                "assez large pour qu'aucune sortie ne soit "
                                "tronquee")
    analyseur.add_argument("--remplace", action="store_true",
                           help="autorise l'ecrasement d'un bras deja present")
    arguments = analyseur.parse_args(argv[1:])

    try:
        base, entetes = en_tetes(dict(os.environ))
        modele = arguments.modele or os.environ.get(
            "ANTHROPIC_DEFAULT_SONNET_MODEL", "sonnet")
        prompt_chemin = pathlib.Path(arguments.prompt)
        octets_prompt = prompt_chemin.read_bytes()
        prompt = octets_prompt.decode("utf-8")
        corps = {"model": modele, "max_tokens": arguments.max_tokens,
                 "messages": [{"role": "user", "content": prompt}]}
        charge, duree = appeler(base, entetes, corps)
        texte = texte_de(charge)
        if not texte.strip():
            raise ErreurLanceur("reponse vide : rien n'est ecrit")
        meta = metadonnees(arguments.bras, modele, charge, duree,
                           hashlib.sha256(octets_prompt).hexdigest(),
                           arguments.max_tokens, texte)
        chemin_texte, _ = ecrire_bras(pathlib.Path(arguments.run_dir),
                                      arguments.bras, texte, meta,
                                      remplace=arguments.remplace)
    except ErreurLanceur as exc:
        print(f"lanceur : {exc}")
        return 2
    except OSError as exc:
        print(f"lanceur : {type(exc).__name__} : {exc}")
        return 3

    print(f"bras {arguments.bras} : moteur servi = {meta['modele_servi']} | "
          f"arret = {meta['stop_reason']} | duree = {meta['duree_s']} s | "
          f"mots = {meta['sortie_mots']} | octets = {meta['sortie_octets']} | "
          f"ecrit = {chemin_texte}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
