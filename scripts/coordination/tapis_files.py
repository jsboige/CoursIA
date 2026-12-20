#!/usr/bin/env python3
"""Files d'actions par role (#29540, T4-a) -- D.5 du plan de consolidation.

Une tete bloquee recoit une action, jamais un saut (S4, S5, S7, S14). La
section D.5 de ``docs/reference/tapis-historique.md`` attribue a chaque issue
de la tete le role responsable de son prochain pas :

- un grain qui a une PR ouverte qui le cite -> **revue** : finir, rebaser,
  fusionner la PR (ai-01 APPROVE ; le secretaire pour les rouges) ;
- un claim d'une autre lane de plus de 2 cycles **sans PR creee depuis le
  claim** -> **relance** : le secretaire renvoie au porteur de finaliser, ou
  de pousser une branche de reprise + ``[RELEASED]`` (sortie de
  ``claims_sans_avancee.py claims``) ;
- un claim en service (moins de 2 cycles, ou avec une PR creee depuis) ->
  **en service** : rien a faire ;
- un grain libre -> **worker** : tirage dans la file d'une lane capable ;
- un conteneur (EPIC, umbrella) -> **adjoint** : verifier la cadence des
  filles, decouper une fille mesuree (une tranche, ses chemins) ;
- une issue de l'urne de cloture -> **adjoint** : statuer (fermer, ou retirer
  le label).

La classification est **pure** : elle compose deux sorties deja produites par
les organes, sans appel reseau ni etat global :

- ``python scripts/coordination/tapis_simple.py tirer --json`` -> ``tirage``
  (``grains``, ``conteneurs``, ``urne_plus_vieilles``) ;
- ``python scripts/coordination/claims_sans_avancee.py claims --cycles 0 --json``
  -> ``claims``. Avec ``--cycles 0`` l'organe rend **tous** les claims actifs :
  c'est la sortie a lui passer, sinon un claim recent (moins de 2 cycles) est
  absent et son grain retombe dans ``worker`` -- le champ ``claims_lus`` et le
  compteur ``sans_claims`` disent cet angle mort, ils ne le taisent pas.

Le seuil des 2 cycles est celui de la convention de
``scripts/diagnostic/check-degraded-escalations.py`` : 2 x 4 h = 8 h par
defaut (``--cycles`` / ``--cycle-heures``).

Usage ::

    python scripts/coordination/tapis_files.py --tirage t.json [--claims c.json] [--json]

Depuis T4-b (#29540), ``tapis_simple.py tirer`` branche ce classement dans sa
propre sortie (bloc ``files_actions``, claims lus en groupe par l'organe) ;
le CLI ci-dessus reste la voie manuelle, memes entrees, memes roles.

Sortie : 0 toujours (classement en lecture seule) ; 2 si le tirage est illisible.
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

ROLES = ("revue", "relance", "en_service", "worker", "adjoint")
CYCLES_DEFAUT = 2.0
HEURES_CYCLE_DEFAUT = 4.0


def _numero(v) -> int | None:
    try:
        return int(v)
    except (TypeError, ValueError):
        return None


def _index_claims(claims: dict | None) -> dict[int, dict]:
    """Par issue, le claim actif le plus ancien : lane, age, avancee ou non."""
    index: dict[int, dict] = {}
    if not isinstance(claims, dict):
        return index
    for cle, avec_avancee in (("claims", False), ("claims_avec_avancee", True)):
        for entree in claims.get(cle) or []:
            if not isinstance(entree, dict):
                continue
            num = _numero(entree.get("issue"))
            if num is None:
                continue
            age = entree.get("age_heures")
            age = float(age) if isinstance(age, (int, float)) else None
            courant = index.get(num)
            if courant is not None and (courant["age_heures"] or 0) >= (age or 0):
                continue
            index[num] = {"lane": entree.get("lane") or "?",
                          "age_heures": age,
                          "avec_avancee": avec_avancee,
                          "chaine_depuis": entree.get("chaine_depuis")}
    return index


def _grain(numero: int, titre: str, prs: list[int], claim: dict | None,
           seuil: float) -> dict:
    base = {"numero": numero, "titre": titre}
    if prs:
        cites = ", ".join(f"#{p}" for p in prs)
        return {**base, "role": "revue", "pour": "revue (ai-01 APPROVE ; secretaire pour les rouges)",
                "action": f"finir, rebaser, fusionner la PR {cites}",
                "prs_ouvertes": prs}
    if claim is not None:
        age = claim["age_heures"]
        age_txt = f"{age:.1f} h" if age is not None else "age inconnu"
        if not claim["avec_avancee"] and age is not None and age > seuil:
            return {**base, "role": "relance", "pour": "secretaire",
                    "action": (f"relancer {claim['lane']} : finaliser, ou pousser une branche de "
                               "reprise + [RELEASED]"),
                    "lane": claim["lane"], "age_heures": age,
                    "chaine_depuis": claim.get("chaine_depuis")}
        return {**base, "role": "en_service", "pour": "aucun (en service)",
                "action": f"rien : claim de {claim['lane']} depuis {age_txt}",
                "lane": claim["lane"], "age_heures": age}
    return {**base, "role": "worker", "pour": "tirage",
            "action": "grain libre : tirage dans la file d'une lane capable"}


def classer(tirage: dict, claims: dict | None = None, maintenant: str | None = None,
            cycles: float = CYCLES_DEFAUT,
            heures_cycle: float = HEURES_CYCLE_DEFAUT) -> dict:
    """Range la tete d'un tirage en files d'actions par role (D.5).

    ``tirage`` : la sortie JSON de ``tapis_simple.py tirer --json`` (``grains``,
    ``conteneurs``, ``urne_plus_vieilles``, ``maintenant``). ``claims`` : la
    sortie JSON de ``claims_sans_avancee.py claims --cycles 0 --json`` ; sans
    elle, les regles ``revue``, ``adjoint`` et ``worker`` restent decidees, et
    ``relance``/``en_service`` sont vides (``claims_lus`` le dit).
    """
    if not isinstance(tirage, dict):
        raise ValueError("tirage doit etre un objet JSON")
    seuil = float(cycles) * float(heures_cycle)
    index = _index_claims(claims)
    roles: dict[str, list[dict]] = {r: [] for r in ROLES}
    maintenant = maintenant or tirage.get("maintenant")

    for grain in tirage.get("grains") or []:
        if not isinstance(grain, dict):
            continue
        num = _numero(grain.get("numero"))
        if num is None:
            continue
        prs = sorted(n for n in (_numero(x) for x in grain.get("prs_ouvertes") or [])
                     if n is not None)
        entree = _grain(num, grain.get("titre") or "", prs, index.get(num), seuil)
        roles[entree["role"]].append(entree)

    for conteneur in tirage.get("conteneurs") or []:
        if not isinstance(conteneur, dict):
            continue
        num = _numero(conteneur.get("numero"))
        if num is None:
            continue
        roles["adjoint"].append({
            "numero": num, "titre": conteneur.get("titre") or "",
            "role": "adjoint", "objet": "conteneur", "pour": "adjoint",
            "action": ("verifier la cadence des filles ; decouper une fille mesuree "
                       "(une tranche, ses chemins)")})

    for item in tirage.get("urne_plus_vieilles") or []:
        if not isinstance(item, dict):
            continue
        num = _numero(item.get("numero"))
        if num is None:
            continue
        roles["adjoint"].append({
            "numero": num, "titre": item.get("titre") or "",
            "role": "adjoint", "objet": "urne", "pour": "adjoint",
            "action": "statuer : fermer, ou retirer le label (coordinateur, adjoint ou secretaire)"})

    compte = {r: len(roles[r]) for r in ROLES}
    grains_total = sum(compte[r] for r in ("revue", "relance", "en_service", "worker"))
    return {"maintenant": maintenant, "seuil_heures": seuil,
            "claims_lus": isinstance(claims, dict),
            "sans_claims": compte["worker"] if not isinstance(claims, dict) else 0,
            "roles": roles, "compte": compte,
            "total_grains": grains_total,
            "total_conteneurs_urne": len(roles["adjoint"])}


def texte(resultat: dict) -> str:
    """Rendu compact d'un classement : une ligne par role non vide.

    ``claims_lecture`` (champ optionnel, pose par l'organe qui branche ce
    module -- T4-b) precise l'origine des claims quand ils manquent :
    ``ILLISIBLE`` ne dit pas « sans claim », il dit lecture echouee.
    """
    origine = resultat.get("claims_lecture")
    etat = ("claims lus" if resultat["claims_lus"]
            else (origine or "claims NON fournis"))
    lignes = [f"Files d'actions -- tete du {resultat.get('maintenant') or '?'} "
              f"(seuil claim {resultat['seuil_heures']:.1f} h ; {etat})"]
    for role in ROLES:
        items = resultat["roles"][role]
        if not items:
            continue
        num = ", ".join(f"#{it['numero']}" for it in items)
        lignes.append(f"  {role} ({len(items)}) : {num}")
        for it in items:
            lignes.append(f"    #{it['numero']} -- {it['pour']} -- {it['action']}")
    if not any(resultat["compte"].values()):
        lignes.append("  (tete vide)")
    return "\n".join(lignes)


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    p.add_argument("--tirage", required=True, help="JSON de tapis_simple.py tirer --json")
    p.add_argument("--claims", help="JSON de claims_sans_avancee.py claims --cycles 0 --json")
    p.add_argument("--maintenant", help="instant ISO du classement (defaut : celui du tirage)")
    p.add_argument("--cycles", type=float, default=CYCLES_DEFAUT,
                   help="seuil de relance en cycles (defaut 2)")
    p.add_argument("--cycle-heures", type=float, default=HEURES_CYCLE_DEFAUT,
                   help="heures par cycle (defaut 4, convention des escalades degradees)")
    p.add_argument("--json", action="store_true")
    args = p.parse_args(argv)
    try:
        tirage = json.loads(Path(args.tirage).read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        print(f"tirage illisible : {exc}", file=sys.stderr)
        return 2
    claims = None
    if args.claims:
        try:
            claims = json.loads(Path(args.claims).read_text(encoding="utf-8"))
        except (OSError, ValueError) as exc:
            print(f"claims illisibles : {exc}", file=sys.stderr)
            return 2
    resultat = classer(tirage, claims, args.maintenant, args.cycles, args.cycle_heures)
    if args.json:
        print(json.dumps(resultat, ensure_ascii=False, indent=1))
    else:
        print(texte(resultat))
    return 0


if __name__ == "__main__":
    sys.exit(main())
