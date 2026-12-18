"""Alarme de monoculture (#29540, T3-b) -- D.4 point 4 du plan de consolidation.

La mesure porte sur les fusions de PR effectives d'une fenetre glissante (24 h
par defaut), **hors producteurs bonus** (``myia-ai-01:vllm``,
``myia-po-2028:claudish``, ``myia-ai-01:nb-coder`` et les sieges de role
``bonus``/``bonus nb_coder`` derives de ``seat_production``) : ce qui se mesure
est la flotte, pas les lots nb_coder.

Trois seuils (D.4, point 4 ; table D.7) :

- une issue en tete (top 1) au-dessus de 10 % des fusions de la fenetre ;
- le top 10 au-dessus de 40 % ;
- une famille (parent EPIC) au-dessus de 20 %.

En alarme, le tirage suivant exclut l'issue ou la famille fautive jusqu'au
retour sous le seuil : l'etat est persiste dans ``alarme.json`` a cote de
``historique.json`` et re-mesure a chaque tirage -- une fenetre glissee sous le
seuil vide la liste d'exclusion d'elle-meme. L'exclusion porte sur le **tirage**,
jamais sur la fusion d'une PR deja faite.

L'attribution des sieges est le canon de ``seat_production.pr_seat`` (tag
``Grain:``, trailer ``Lane:``, prefixe de branche), jamais devine. Les entrees
de cache ``recentes`` sans siege (formes anterieures a T3-b) comptent au
denominateur : elles ne portent aucune preuve de bonus, et le compte est rendu
dans ``sieges_inconnus``.
"""
from __future__ import annotations

import json
from collections import Counter
from datetime import datetime, timedelta
from pathlib import Path

try:
    import seat_production
except ImportError:  # importe en paquet : coordination.tapis_alarme
    from coordination import seat_production

#: Producteurs bonus nommes par le plan (D.4, point 4).
SIEGES_BONUS = {"myia-ai-01:vllm", "myia-po-2028:claudish", "myia-ai-01:nb-coder"}
#: Roles derives du siege canon (branches ``bonus:*``).
ROLES_BONUS = {"bonus", "bonus nb_coder"}

SEUIL_TOP1 = 0.10
SEUIL_TOP10 = 0.40
SEUIL_FAMILLE = 0.20

FICHIER = "alarme.json"


def est_producteur_bonus(siege: str | None) -> bool:
    """Vrai si le siege est un producteur bonus -- nomme par le plan, ou de role
    derive ``bonus``/``bonus nb_coder`` (``seat_production.role_of``)."""
    if not siege:
        return False
    if siege in SIEGES_BONUS:
        return True
    return seat_production.role_of(siege) in ROLES_BONUS


def _moins_heures(iso: str, heures: int) -> str:
    d = datetime.strptime(iso[:19], "%Y-%m-%dT%H:%M:%S") - timedelta(hours=int(heures))
    return d.strftime("%Y-%m-%dT%H:%M:%SZ")


def mesurer(recentes: dict, maintenant: str, heures: int = 24,
            parents: dict[int, int | None] | None = None) -> dict:
    """Mesure la concentration sur ``heures`` et rend le verdict d'alarme.

    ``recentes`` : le cache de ``tapis_simple`` -- entrees ``[quand, cibles]``
    (forme anterieure a T3-b) ou ``[quand, cibles, siege]``. ``parents`` : la
    table fille -> parent, pour la mesure par famille (EPIC).
    """
    seuil = _moins_heures(maintenant, heures)
    compte: Counter = Counter()
    total = 0
    bonus = 0
    inconnus = 0
    for entree in recentes.values():
        if entree[0] < seuil:
            continue
        total += 1
        siege = entree[2] if len(entree) > 2 else None
        if siege is None:
            inconnus += 1
        elif est_producteur_bonus(siege):
            bonus += 1
            continue
        compte.update(entree[1])
    denom = total - bonus
    parts = [{"numero": n, "fusions": k, "part": round(k / denom, 3)}
             for n, k in compte.most_common(10)] if denom else []
    top1 = parts[0]["part"] if parts else 0.0
    top10 = round(sum(p["part"] for p in parts), 3)
    par_famille: Counter = Counter()
    for n, k in compte.items():
        parent = (parents or {}).get(n)
        if parent:
            par_famille[parent] += k
    famille = None
    if par_famille and denom:
        parent, k = par_famille.most_common(1)[0]
        famille = {"parent": parent, "fusions": k, "part": round(k / denom, 3)}
    motifs: list[str] = []
    fautifs: dict[str, list[int]] = {"issues": [], "familles": []}
    if parts and top1 > SEUIL_TOP1:
        motifs.append(f"top 1 #{parts[0]['numero']} : {top1:.0%} > {SEUIL_TOP1:.0%}")
        fautifs["issues"].append(parts[0]["numero"])
    if parts and top10 > SEUIL_TOP10:
        motifs.append(f"top 10 : {top10:.0%} > {SEUIL_TOP10:.0%}")
        fautifs["issues"].extend(p["numero"] for p in parts
                                 if p["numero"] not in fautifs["issues"])
    if famille and famille["part"] > SEUIL_FAMILLE:
        motifs.append(f"famille #{famille['parent']} : {famille['part']:.0%} "
                      f"> {SEUIL_FAMILLE:.0%}")
        fautifs["familles"].append(famille["parent"])
    return {"heures": heures, "fusions": total, "hors_bonus": denom,
            "bonus_ecartes": bonus, "sieges_inconnus": inconnus,
            "top": parts, "top1": top1, "top10": top10, "famille": famille,
            "active": bool(motifs), "motifs": motifs, "fautifs": fautifs}


def _entiers(v) -> list[int]:
    return sorted({int(n) for n in (v or []) if isinstance(n, (int, float))})


def charger(dossier: Path) -> dict:
    """Les exclusions en vigueur, persistees par le tirage precedent.

    Absent ou illisible : liste vide (le tapis ne se souvient que de ce qu'il
    a ecrit lui-meme ; une panne de lecture n'exclut jamais).
    """
    chemin = Path(dossier) / FICHIER
    try:
        brut = json.loads(chemin.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {"issues": [], "familles": []}
    if not isinstance(brut, dict):
        return {"issues": [], "familles": []}
    return {"issues": _entiers(brut.get("issues")),
            "familles": _entiers(brut.get("familles"))}


def sauver(dossier: Path, mesure: dict, maintenant: str) -> None:
    """Persiste la mesure de ce tirage pour le suivant (semantique d'exclusion)."""
    dossier = Path(dossier)
    dossier.mkdir(parents=True, exist_ok=True)
    fautifs = mesure.get("fautifs") or {}
    sortie = {"version": 1, "pose_le": maintenant,
              "issues": fautifs.get("issues") or [],
              "familles": fautifs.get("familles") or []}
    tmp = dossier / (FICHIER + ".tmp")
    tmp.write_text(json.dumps(sortie, ensure_ascii=False, indent=1), encoding="utf-8")
    tmp.replace(dossier / FICHIER)


def membres_famille(parents: dict[int, int | None] | None, familles: list[int],
                    numeros: list[int]) -> list[int]:
    """Les membres du pool dont le parent figure dans les familles fautives."""
    if not parents or not familles:
        return []
    cibles = set(familles)
    return [n for n in numeros if parents.get(n) in cibles]