"""Ligne de couverture D.7 du tapis simple (#29540, T5) -- metriques et seuils.

Le plan de consolidation (``docs/reference/tapis-historique.md``, D.7) demande
qu'a chaque tirage une ligne soit publiee sur le dashboard, calculee sur les
seules PR effectives fusionnees, avec un seuil orange et un seuil rouge par
metrique. Ce module la mesure : il recoit les structures deja lues par
``tapis_simple.tirer`` et rend un verdict par metrique, puis un verdict global.

Module PUR : ni disque, ni reseau, ni horloge, ni journalisation, ni ``print``.
La date d'un tirage est toujours passee (``maintenant``) ; les fonctions d'attente
et d'echeance sont injectees par la couche de decision (``tapis_simple_decision``),
qui reste leur seule source -- la fleche va de la decision vers ce module.

Definitions (D.7 et C.3 de ``tapis-historique.md``) :

- actives non retenues : les servables du tirage, moins les retenues du tampon ;
- echeance d'une issue : ``max(tampon.prochain, base + cadence)`` ; un tampon
  deplace l'echeance, il ne compte jamais comme avancee ;
- actives echues : echeance depassee (``<= maintenant``) ;
- retard : jours entiers ecoules depuis l'echeance (a minuit) jusqu'a maintenant ;
  le retard maximal est le plus grand retard des echues, le median est publie
  sans seuil (information de C.3) ;
- avancees en moins de 7 j : actives dont la derniere PR effective -- la sienne
  ou celle d'une fille -- est datee des 7 derniers jours ;
- jamais servies depuis 7 j ou plus : aucune PR effective et creee il y a
  7 jours ou plus ;
- concentration 24 h hors bonus : mesure de ``tapis_alarme.mesurer`` (top 1, top 10) ;
- repetitions 7 j sur actives : citations des PR effectives fusionnees des
  7 derniers jours (cache ``etat['recentes']``) sur une active, moins les issues
  actives distinctes citees.

Deux metriques de D.7 dont la source n'est pas dans le rapport de couverture
sont rendues ``non_mesuree`` avec leur motif, jamais devinees : la tete bloquee
(60 premieres, hors « en service » -- claims et remises de main, source
``claims_sans_avancee`` / ``visit_coverage``) et les tampons echus non relus
(journal des tampons).
"""
from __future__ import annotations

from datetime import datetime, timedelta

#: Seuils de D.7 (docs/reference/tapis-historique.md, tableau de la section D.7).
SEUIL_ECHUES_ORANGE = 0.10
SEUIL_ECHUES_ROUGE = 0.20
SEUIL_RETARD_ORANGE_J = 7
SEUIL_RETARD_ROUGE_J = 14
SEUIL_AVANCEES_ORANGE = 0.80
SEUIL_AVANCEES_ROUGE = 0.60
SEUIL_JAMAIS_ORANGE = 5
SEUIL_JAMAIS_ROUGE = 15
SEUIL_TOP1_ORANGE = 0.10
SEUIL_TOP1_ROUGE = 0.20
SEUIL_TOP10_ORANGE = 0.40
SEUIL_TOP10_ROUGE = 0.50
SEUIL_REPETITIONS_ORANGE = 0.50

FENETRE_J = 7
BORNE_LIGNE = 240

NOMS_COURTS = {"tete_bloquee": "tete bloquee",
               "tampons_echus_non_relus": "tampons echus"}


def _dt(iso: str) -> datetime:
    return datetime.strptime((iso or "")[:19], "%Y-%m-%dT%H:%M:%S")


def jours_ecoules(debut: str, fin: str) -> float:
    return round((_dt(fin) - _dt(debut)).total_seconds() / 86400.0, 1)


def _moins_jours(iso: str, jours: int) -> str:
    d = datetime.strptime(iso[:10], "%Y-%m-%d") - timedelta(days=int(jours))
    return d.strftime("%Y-%m-%dT00:00:00Z")


def _haut(valeur: float, orange: float, rouge: float) -> str:
    """Verdict d'un seuil « au-dessus de » (strictement)."""
    if valeur > rouge:
        return "rouge"
    if valeur > orange:
        return "orange"
    return "vert"


def _bas(valeur: float, orange: float, rouge: float) -> str:
    """Verdict d'un seuil « en dessous de » (strictement) : rouge sous rouge."""
    if valeur < rouge:
        return "rouge"
    if valeur < orange:
        return "orange"
    return "vert"


def _part(n: int, sur: int) -> float:
    return round(n / sur, 3) if sur else 0.0


def _pire(a: str, b: str) -> str:
    rang = {"vert": 0, "orange": 1, "rouge": 2}
    return a if rang[a] >= rang[b] else b


def mesurer(actives: list[dict], etat: dict, decisions: dict[int, dict] | None,
            parents: dict[int, int | None] | None, maintenant: str,
            concentration: dict | None, *, attente, echeance_de) -> dict:
    """Les metriques de D.7 et leur verdict, sur les actives non retenues.

    ``attente(issue, par_issue, parents) -> (depuis, pr)`` et
    ``echeance_de(issue, par_issue, parents, decision) -> iso`` sont fournies
    par ``tapis_simple_decision`` : la decision reste a une seule source.
    ``concentration`` est le rendu de ``tapis_alarme.mesurer`` (ou un dict sans
    ``top1``/``top10`` : la metrique est alors ``non_mesuree``).
    """
    par_issue = etat.get("par_issue") or {}
    decisions = decisions or {}
    limite = _moins_jours(maintenant, FENETRE_J)
    echues = 0
    retards: list[int] = []
    avancees = 0
    jamais = 0
    for it in actives:
        num = int(it["number"])
        depuis, pr = attente(it, par_issue, parents)
        ech = echeance_de(it, par_issue, parents, decisions.get(num))
        if ech <= maintenant:
            echues += 1
            retards.append(int(jours_ecoules(ech, maintenant)))
        if pr is not None and depuis >= limite:
            avancees += 1
        if pr is None and (it.get("createdAt") or "") <= limite:
            jamais += 1

    n = len(actives)
    metriques: dict[str, dict] = {}
    part_ech = _part(echues, n)
    metriques["actives_echues"] = {
        "valeur": echues, "sur": n, "part": part_ech,
        "verdict": _haut(part_ech, SEUIL_ECHUES_ORANGE, SEUIL_ECHUES_ROUGE) if n else "vert",
    }
    retard_max = max(retards) if retards else 0
    metriques["retard_maximal_j"] = {
        "valeur": retard_max,
        "verdict": _haut(retard_max, SEUIL_RETARD_ORANGE_J, SEUIL_RETARD_ROUGE_J),
    }
    retard_median = sorted(retards)[len(retards) // 2] if retards else 0
    part_av = _part(avancees, n)
    metriques["avancees_moins_7j"] = {
        "valeur": avancees, "sur": n, "part": part_av,
        "verdict": _bas(part_av, SEUIL_AVANCEES_ORANGE, SEUIL_AVANCEES_ROUGE) if n else "vert",
    }
    metriques["jamais_servies_7j"] = {
        "valeur": jamais,
        "verdict": _haut(jamais, SEUIL_JAMAIS_ORANGE, SEUIL_JAMAIS_ROUGE),
    }

    if isinstance(concentration, dict) and "top1" in concentration and "top10" in concentration:
        top1, top10 = concentration["top1"], concentration["top10"]
        metriques["concentration_24h"] = {
            "top1": top1, "top10": top10, "heures": concentration.get("heures", 24),
            "verdict": _pire(_haut(top1, SEUIL_TOP1_ORANGE, SEUIL_TOP1_ROUGE),
                             _haut(top10, SEUIL_TOP10_ORANGE, SEUIL_TOP10_ROUGE)),
        }
    else:
        metriques["concentration_24h"] = {
            "verdict": "non_mesuree",
            "motif": "mesure de concentration absente (top 1 / top 10 non lus)",
        }

    actifs = {int(it["number"]) for it in actives}
    citations = 0
    citees: set[int] = set()
    for entree in (etat.get("recentes") or {}).values():
        if not entree or len(entree) < 2 or not entree[0] or entree[0] < limite:
            continue
        for cible in entree[1]:
            if int(cible) in actifs:
                citations += 1
                citees.add(int(cible))
    repetitions = citations - len(citees)
    part_rep = _part(repetitions, citations)
    metriques["repetitions_7j"] = {
        "valeur": repetitions, "citations": citations, "distinctes": len(citees),
        "part": part_rep,
        "verdict": "orange" if part_rep > SEUIL_REPETITIONS_ORANGE else "vert",
    }

    metriques["tete_bloquee"] = {
        "verdict": "non_mesuree",
        "motif": "claims et remises de main : source hors du rapport de couverture",
    }
    metriques["tampons_echus_non_relus"] = {
        "verdict": "non_mesuree",
        "motif": "journal des tampons : source hors du rapport de couverture",
    }

    rouges = [nom for nom, m in metriques.items() if m["verdict"] == "rouge"]
    oranges = [nom for nom, m in metriques.items() if m["verdict"] == "orange"]
    non_mesurees = [nom for nom, m in metriques.items() if m["verdict"] == "non_mesuree"]
    verdict = "rouge" if rouges else ("orange" if oranges else "vert")
    return {"maintenant": maintenant, "actives": n, "metriques": metriques,
            "retard_median_j": retard_median, "verdict": verdict,
            "rouges": rouges, "oranges": oranges, "non_mesurees": non_mesurees}


def _pct(x: float) -> str:
    return f"{round(100 * x)} %"


def ligne(r: dict) -> str:
    """La ligne de tableau de bord (<= 240 caracteres), verdict global en tete.

    Les valeurs sont celles de D.7 ; le detail par metrique et son verdict
    vivent dans le rapport JSON (``couverture.d7``). Si la ligne deborde, la
    queue des metriques non mesurees part la premiere ; le verdict reste.
    """
    m = r["metriques"]
    morceaux = [
        f"echues {m['actives_echues']['valeur']}/{m['actives_echues']['sur']} "
        f"({_pct(m['actives_echues']['part'])})",
        f"retard max {m['retard_maximal_j']['valeur']} j",
        f"avancees <7j {_pct(m['avancees_moins_7j']['part'])}",
        f"jamais servies >=7j {m['jamais_servies_7j']['valeur']}",
    ]
    c = m["concentration_24h"]
    morceaux.append(f"conc. 24h top1 {_pct(c['top1'])} / top10 {_pct(c['top10'])}"
                    if c["verdict"] != "non_mesuree" else "conc. 24h non mesuree")
    rep = m["repetitions_7j"]
    if rep["verdict"] != "non_mesuree":
        morceaux.append(f"repetitions 7j {_pct(rep['part'])}")
    tete = f"Couverture D.7 [{r['verdict'].upper()}] : " + " ; ".join(morceaux)
    nm = [NOMS_COURTS.get(nom, nom) for nom in r["non_mesurees"]]
    queue = f" ; non mesurees : {', '.join(nm)}" if nm else ""
    total = tete + queue
    if len(total) > BORNE_LIGNE:
        total = tete
    return total if len(total) <= BORNE_LIGNE else total[:BORNE_LIGNE - 3] + "..."