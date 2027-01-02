#!/usr/bin/env python3
"""Tableau de flotte : la production de chaque lane a cote des autres, a poster.

Demande du mainteneur (2026-12-01) : qu'une lane lise sur le dashboard, dans un
resume, sa productivite a cote de celle des autres sur 48 h, 24 h et 6 h, les
exigences du moment, et un tableau des issues en souffrance a piocher -- pour
qu'elle s'ajuste seule, sans DM individuel du coordinateur.

L'organe est volontairement simple (consigne du 30/11 : pas d'usine a gaz) :

- les PR des 48 dernieres heures (ouvertes et fusionnees) viennent de deux
  appels `gh pr list --search` ; la lane se lit dans le tag `Grain:` du body
  par le lecteur unique `grain_tag.extract_lane` ;
- les producteurs bonus (branches `nbcoder/` et `wt/vibe-relay-`, lanes
  `myia-ai-01:vllm` et `myia-po-2028:claudish`) sont comptes a part et sortis
  des totaux de sante ;
- les issues en souffrance sont la tete d'un tirage du tapis
  (`tapis_simple.py tirer --json`, cle `grains`, deja triee par attente), avec
  la lane qui l'a en file d'apres le dernier enregistrement
  `belt_queues.py record`.

Il n'ecrit rien : il imprime du markdown, que le coordinateur poste.

Usage :
    python scripts/coordination/tableau_flotte.py --belt-json belt.json
    python scripts/coordination/tableau_flotte.py --prs-json prs.json --belt-json belt.json --now 2026-12-01T20:00:00Z
    python scripts/coordination/tableau_flotte.py --prs-json prs.json --belt-json belt.json --hors-flotte 24913,26628 --now 2026-12-01T20:00:00Z

En rejeu (`--prs-json`), les exemptions hors flotte ne sont pas lues par `gh` : elles
doivent etre passees par `--hors-flotte` (numeros d'issues separes par des virgules).
Sans ce drapeau en rejeu, aucune exemption n'est appliquee et une issue exemptee
s'affiche comme `libre` ou portee par sa lane.
"""
from __future__ import annotations

import argparse
import glob
import json
import os
import subprocess
import sys
from datetime import datetime, timedelta, timezone
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from grain_tag import extract_lane  # noqa: E402

sys.path.insert(0, str(Path(__file__).resolve().parent))
from tapis_hors_flotte import hors_flotte_declaration  # noqa: E402

FENETRES_H = (6, 24, 48)
SEUIL_FINE = 100  # lignes ajoutees + supprimees (fiche productivite du 30/11)
CIBLE_OUVERTES_PAR_H = 10  # flotte locale hors bonus
PLANCHER_FUSIONS_4H = 20
BRANCHES_BONUS = ("nbcoder/", "wt/vibe-relay-")
LANES_BONUS = {"myia-ai-01:vllm", "myia-po-2028:claudish"}
SANS_TAG = "(sans tag)"
BONUS = "(bonus nb_coder / Vibe)"
CHAMPS = "number,body,createdAt,mergedAt,state,additions,deletions,headRefName"

EXIGENCES = (
    "Une PR rapproche **substantiellement** son issue de l'objectif : un geste de "
    "campagne part en fournee d'une sous-serie, le carnet touche est traite en entier, une fois.",
    "**Enchainer sans attendre** : une review en attente ou un `main` rouge ne sont pas "
    "du travail ; la file de la lane continue pendant ce temps.",
    "Un rouge **herite de main** se regle en fusionnant `origin/main` dans la branche, "
    "pas par un diagnostic sur la PR.",
    "Avant d'editer : `python scripts/check_lane_claim.py N`, puis `[CLAIMED]` sur l'issue.",
    "File vide : piocher dans le tableau ci-dessous, colonne `File` = `libre` d'abord "
    "(jamais une issue `hors flotte`).",
)


def _parse_ts(ts: str | None) -> datetime | None:
    if not ts:
        return None
    return datetime.fromisoformat(ts.replace("Z", "+00:00"))


def _normalise_lane(lane: str) -> str:
    if lane.startswith(("po-", "ai-")):
        return "myia-" + lane
    return lane


def classer(pr: dict) -> str:
    """Rend la colonne de la PR : une lane, le seau bonus ou le seau sans tag."""
    branche = pr.get("headRefName") or ""
    if branche.startswith(BRANCHES_BONUS):
        return BONUS
    lane = extract_lane(pr.get("body"))
    if not lane:
        return SANS_TAG
    lane = _normalise_lane(lane)
    return BONUS if lane in LANES_BONUS else lane


def compter(prs: list[dict], maintenant: datetime) -> dict[str, dict]:
    """Par colonne : ouvertes et fusionnees par fenetre, fines sur 24 h."""
    stats: dict[str, dict] = {}
    for pr in prs:
        col = classer(pr)
        s = stats.setdefault(col, {"ouv": {h: 0 for h in FENETRES_H},
                                    "fus": {h: 0 for h in FENETRES_H},
                                    "fines24": 0, "fus4": 0})
        cree = _parse_ts(pr.get("createdAt"))
        fusion = _parse_ts(pr.get("mergedAt"))
        for h in FENETRES_H:
            borne = maintenant - timedelta(hours=h)
            if cree and cree >= borne:
                s["ouv"][h] += 1
            if fusion and fusion >= borne:
                s["fus"][h] += 1
        if cree and cree >= maintenant - timedelta(hours=24):
            if (pr.get("additions") or 0) + (pr.get("deletions") or 0) < SEUIL_FINE:
                s["fines24"] += 1
        if fusion and fusion >= maintenant - timedelta(hours=4):
            s["fus4"] += 1
    return stats


def lanes_en_file(draw: dict | None) -> dict[int, str]:
    """Issue -> lane qui l'a en file, d'apres un enregistrement `belt_queues record`."""
    if not draw:
        return {}
    porteur: dict[int, str] = {}
    for lane, bloc in (draw.get("lanes") or {}).items():
        # Claims puis reservations : un grain reserve est porte par sa lane,
        # pas libre (revue G5).
        for item in (bloc.get("queue") or []) + (bloc.get("reservations") or []):
            num = item.get("number")
            if isinstance(num, int):
                porteur.setdefault(num, lane)
    return porteur


def _court(lane: str) -> str:
    return lane.replace("myia-", "")


def rendre(stats: dict[str, dict], grains: list[dict], porteur: dict[int, str],
           maintenant: datetime, top: int, couverture: dict | None,
           hors_flotte: set[int] | None = None) -> str:
    l: list[str] = []
    l.append(f"## Tableau de flotte -- {maintenant.strftime('%Y-%m-%dT%H:%MZ')}")
    l.append("")
    l.append("Production par lane, lue dans le tag `Grain:` des PR (ouvertes / fusionnees). "
             f"`fines` = PR ouvertes sur 24 h de moins de {SEUIL_FINE} lignes.")
    l.append("")
    l.append("| Lane | 6 h | 24 h | 48 h | fines 24 h |")
    l.append("|---|---:|---:|---:|---:|")
    sante = [c for c in stats if c not in (BONUS,)]
    sante.sort(key=lambda c: (c == SANS_TAG, -stats[c]["ouv"][24], -stats[c]["fus"][24], c))
    ordre = sante + ([BONUS] if BONUS in stats else [])
    for col in ordre:
        s = stats[col]
        cells = [f"{s['ouv'][h]} / {s['fus'][h]}" for h in FENETRES_H]
        l.append(f"| {_court(col)} | " + " | ".join(cells) + f" | {s['fines24']} |")
    tot_ouv6 = sum(stats[c]["ouv"][6] for c in sante)
    tot_ouv24 = sum(stats[c]["ouv"][24] for c in sante)
    tot_fus4 = sum(stats[c]["fus4"] for c in stats)
    l.append("")
    l.append(f"**Flotte hors bonus** : {tot_ouv6 / 6:.1f} PR ouvertes/h sur 6 h, "
             f"{tot_ouv24 / 24:.1f}/h sur 24 h (cible {CIBLE_OUVERTES_PAR_H}/h). "
             f"**Fusions sur 4 h, toutes origines** : {tot_fus4} (plancher {PLANCHER_FUSIONS_4H}).")
    l.append("")
    l.append("### Exigences")
    l.append("")
    for e in EXIGENCES:
        l.append(f"- {e}")
    l.append("")
    l.append(f"### Issues en souffrance (tete du tapis, {min(top, len(grains))} sur {len(grains)} tirees)")
    l.append("")
    if couverture:
        l.append(f"Attente de plus de 14 j : {couverture.get('attente_plus_de_14j')} issues ; "
                 f"actives : {couverture.get('actives')}.")
        l.append("")
    l.append("| Issue | Attente (j) | PR ouvertes | File | Titre |")
    l.append("|---|---:|---:|---|---|")
    for g in grains[:top]:
        num = g.get("numero")
        titre = (g.get("titre") or "").replace("|", "/")
        if len(titre) > 70:
            titre = titre[:67] + "..."
        if num in (hors_flotte or set()):
            file_ = "hors flotte"
        elif num in porteur:
            file_ = _court(porteur[num])
        else:
            file_ = "libre"
        prs = g.get("prs_ouvertes") or []
        l.append(f"| #{num} | {g.get('attente_jours')} | {len(prs)} | {file_} | {titre} |")
    l.append("")
    return "\n".join(l)


def _gh_prs(maintenant: datetime) -> list[dict]:
    depuis = (maintenant - timedelta(hours=max(FENETRES_H))).strftime("%Y-%m-%dT%H:%M:%SZ")
    vus: dict[int, dict] = {}
    for etat, cle in (("all", "created"), ("merged", "merged")):
        sortie = subprocess.run(
            ["gh", "pr", "list", "--repo", "jsboige/CoursIA", "--state", etat,
             "--limit", "1000", "--search", f"{cle}:>={depuis}", "--json", CHAMPS],
            capture_output=True, text=True, encoding="utf-8", check=True).stdout
        for pr in json.loads(sortie or "[]"):
            vus[pr["number"]] = pr
    return list(vus.values())


def _hors_flotte(nums: list[int]) -> set[int]:
    """Les issues affichees dont le body declare l'exemption (#17713), en un appel."""
    if not nums:
        return set()
    champs = " ".join(f"i{n}: issue(number: {n}) {{ number body }}" for n in nums)
    requete = f'query {{ repository(owner: "jsboige", name: "CoursIA") {{ {champs} }} }}'
    sortie = subprocess.run(["gh", "api", "graphql", "-f", f"query={requete}"],
                            capture_output=True, text=True, encoding="utf-8", check=True).stdout
    depot = (json.loads(sortie).get("data") or {}).get("repository") or {}
    return {v["number"] for v in depot.values()
            if v and hors_flotte_declaration(v.get("body"))}


def _dernier_draw() -> dict | None:
    base = os.path.join(os.environ.get("LOCALAPPDATA", ""), "CoursIA", "belt_queues")
    fichiers = sorted(glob.glob(os.path.join(base, "draw-*.json")))
    if not fichiers:
        return None
    return json.loads(Path(fichiers[-1]).read_text(encoding="utf-8"))


def _nums(chaine: str) -> set[int]:
    """`24913,26628` -> {24913, 26628} ; argparse rapporte proprement un nombre mal ecrit."""
    return {int(n) for n in chaine.split(",") if n.strip()}


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("--belt-json", required=True, help="sortie de tapis_simple.py tirer --json")
    p.add_argument("--draw-json", help="enregistrement belt_queues (defaut : le dernier draw-*.json)")
    p.add_argument("--prs-json", help="liste de PR deja lue (sinon : gh pr list)")
    p.add_argument("--hors-flotte", type=_nums,
                   help="issues hors flotte (#17713), separees par des virgules ; "
                        "en rejeu --prs-json, sans ce drapeau aucune exemption n'est appliquee")
    p.add_argument("--now", help="instant de reference ISO (defaut : maintenant UTC)")
    p.add_argument("--top", type=int, default=25)
    a = p.parse_args(argv)

    maintenant = _parse_ts(a.now) if a.now else datetime.now(timezone.utc)
    prs = (json.loads(Path(a.prs_json).read_text(encoding="utf-8"))
           if a.prs_json else _gh_prs(maintenant))
    belt = json.loads(Path(a.belt_json).read_text(encoding="utf-8"))
    draw = (json.loads(Path(a.draw_json).read_text(encoding="utf-8"))
            if a.draw_json else _dernier_draw())
    grains = belt.get("grains") or []
    if a.hors_flotte is not None:
        exemptes = a.hors_flotte
    elif a.prs_json:
        exemptes = set()
    else:
        exemptes = _hors_flotte([g["numero"] for g in grains[:a.top] if "numero" in g])
    print(rendre(compter(prs, maintenant), grains, lanes_en_file(draw), maintenant,
                 a.top, belt.get("couverture"), exemptes))
    return 0


if __name__ == "__main__":
    sys.exit(main())
