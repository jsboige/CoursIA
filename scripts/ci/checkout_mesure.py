"""La couche PURE de la mesure du checkout (#22469, #29743).

Ce module ne parle a personne : il ne lit ni l'API, ni le rapport, ni le
disque. Il porte les **definitions** que l'instrument
`scripts/ci/measure_checkout_p90.py` applique -- conversions temporelles,
criteres de conclusion, statistiques, pools de runners.

Il a ete extrait de l'instrument pour une raison mecanique : le cliquet de
taille des scripts neufs (#26364) plafonne a 800 lignes, et l'instrument en
comptait 939. La scission est faite **par copie du code**, sans changer une
regle : les blocs deplaces sont ceux-la, octet pour octet.

Un seul organe possede chaque definition : `measure_ci_two_tier.py` continue
d'importer `step_minutes` par l'instrument, qui le rend toujours.
"""
from __future__ import annotations

import random
import statistics
from datetime import datetime, timezone

#: Le format d'horodatage que rend l'API Actions.
FMT = "%Y-%m-%dT%H:%M:%SZ"

#: Les noms d'etape que portent les jobs qui clonent le depot.
CHECKOUT_NAMES = ("checkout repository", "actions/checkout")

#: L'etape de heal du work dir reutilise, presente dans les quatre
#: workflows `always-on-*` ("Purger un work dir reutilise au graphe
#: incomplet (#15387)"). Le marqueur est le debut du nom : la queue du nom
#: (le numero d'issue) peut changer sans que la mesure perde son objet.
HEAL_NAMES = ("purger un work dir",)

#: Les pools de runners que la flotte utilise, et le cas des jobs dont l'API
#: ne dit rien. `self-hosted` = parc local (work dir chaud) ; le reste =
#: offre hebergee (clone froid a chaque job) ; `inconnu` = labels absents.
POOL_SELF_HOSTED = "self-hosted"
POOL_HEBERGE = "hebergement"
POOL_INCONNU = "inconnu"


def ts(value: str | None) -> datetime | None:
    if not value:
        return None
    return datetime.strptime(value, FMT).replace(tzinfo=timezone.utc)


def minutes(start: str | None, end: str | None) -> float | None:
    a, b = ts(start), ts(end)
    if not a or not b or b < a:
        return None
    return (b - a).total_seconds() / 60.0


def percentile(values: list[float], fraction: float) -> float:
    ordered = sorted(values)
    if not ordered:
        return 0.0
    index = int(fraction * (len(ordered) - 1))
    return ordered[index]


def pool_de_job(job: dict) -> str:
    """Le pool de runners demande par le job, d'apres ses `labels`.

    `self-hosted` dans les labels -> le parc local, ou le work dir est chaud ;
    tout autre label (`ubuntu-latest`) -> l'offre hebergee, ou chaque job paie
    un clone froid ; labels absents -> inconnu.

    Le signal est le `labels` du job et non son `runner_name` : il porte la
    requete de runner, donc ce que le job a demande, et il reste lisible
    pour un job qui n'a pas demarre.

    Fonction pure : elle lit le job rendu par l'API, elle ne l'appelle pas.
    """
    labels = [str(label).strip().lower() for label in (job.get("labels") or [])]
    if not labels:
        return POOL_INCONNU
    if any(label == "self-hosted" for label in labels):
        return POOL_SELF_HOSTED
    return POOL_HEBERGE


def verdict_critere(
    mediane: float | None,
    seuil: float,
    ic95: list[float] | None = None,
    population_exhaustive: bool = False,
    taille_population: int | None = None,
) -> dict:
    """Le verdict du critere de sortie, et ce qu'il vaut comme preuve.

    Le verdict porte sur la mediane ponctuelle ; l'intervalle a 95 % dit si
    la conclusion tient : un intervalle qui EXCLUT le seuil rend le verdict
    solide, un intervalle qui le CONTIENT ne permet pas de conclure dans un
    sens ou dans l'autre.

    L'absence d'intervalle a deux lectures OPPOSEES, que le verdict seul ne
    distinguait pas : une population EXHAUSTIVE (le critere est decidable,
    aucun IC95 n'est requis) et une population TROP PETITE (le critere n'est
    pas etabli). La fonction rend donc trois choses :
    - `verdict` : ce que dit la mediane ponctuelle ;
    - `statut_conclusion` : `ETABLI`, `NON ETABLI` ou `INDETERMINABLE` ;
    - `robustesse` : la phrase qui dit laquelle des deux, jamais absente
      quand une part a ete mesuree.

    `lecture_mediane_seule` porte ce que la mediane dit, pour les cas ou la
    conclusion n'est pas etablie : le lecteur voit la mesure sans qu'elle se
    fasse passer pour une conclusion.

    Fonction pure : elle ne lit ni l'API ni le rapport.
    """
    if mediane is None:
        return {
            "verdict": "INDETERMINABLE",
            "statut_conclusion": "INDETERMINABLE",
            "robustesse": "aucune part mesuree",
        }
    lecture = "ATTEINT" if mediane < seuil else "NON ATTEINT"
    if ic95 and len(ic95) == 2:
        bas, haut = ic95
        if bas >= seuil:
            robustesse = "l'IC95 exclut le seuil par le haut : le verdict tient"
            statut = "ETABLI"
        elif haut <= seuil:
            robustesse = "l'IC95 exclut le seuil par le bas : le verdict tient"
            statut = "ETABLI"
        else:
            robustesse = "l'IC95 contient le seuil : le verdict ne tient pas"
            statut = "NON ETABLI"
        verdict = {
            "verdict": lecture,
            "statut_conclusion": statut,
            "robustesse": robustesse,
        }
        if statut != "ETABLI":
            verdict["lecture_mediane_seule"] = lecture
        return verdict
    if population_exhaustive:
        return {
            "verdict": lecture,
            "statut_conclusion": "ETABLI",
            "robustesse": (
                "population exhaustive : la mediane est celle de toute la"
                " population ; aucun IC95 n'est requis"
            ),
        }
    if taille_population is not None and taille_population < 2:
        return {
            "verdict": "INDETERMINABLE",
            "statut_conclusion": "NON ETABLI",
            "robustesse": (
                f"population trop petite pour un IC95 ({taille_population} part(s)) :"
                " le critere n'est pas etabli"
            ),
            "lecture_mediane_seule": lecture,
        }
    return {
        "verdict": lecture,
        "statut_conclusion": "NON ETABLI",
        "robustesse": (
            "aucun IC95 calcule : le verdict repose sur la mediane ponctuelle"
            " et n'est pas etabli"
        ),
        "lecture_mediane_seule": lecture,
    }


def step_minutes(steps: list[dict] | None, markers: tuple[str, ...]) -> float | None:
    """Duree de la premiere etape dont le nom porte un des marqueurs.

    Fonction pure : elle raisonne sur les etapes rendues par l'API, sans
    les appeler. `None` signifie « aucune etape reconnue » — ce qui n'est
    pas « une etape de duree nulle ».
    """
    for step in steps or []:
        name = (step.get("name") or "").strip().lower()
        if any(marker in name for marker in markers):
            return minutes(step.get("started_at"), step.get("completed_at"))
    return None


def draw_sample(runs: list[dict], size: int, seed: int) -> list[dict]:
    """Tirage uniforme sans remise, reproductible par la graine.

    Fonction pure. Un tirage plus grand que la population rend toute la
    population. Les runs sont tries par le serveur du plus recent au plus
    ancien : l'ordre de la liste ne doit pas influencer le resultat au-dela
    de ce que la graine fixe.
    """
    if size >= len(runs):
        return list(runs)
    return random.Random(seed).sample(runs, size)


def bootstrap_median_ci(
    per_run: list[list[float]], seed: int, resamples: int = 1000
) -> list[float] | None:
    """Intervalle a 95 % de la mediane des parts, par bootstrap au niveau du run.

    Les jobs d'un meme run ne sont pas independants (meme commit, memes
    conditions de runner) : tirer les runs avec remise et mettre en commun
    leurs jobs respecte cette structure, la ou un tirage de jobs la nie.
    Fonction pure, reproductible par la graine ; `None` sous deux valeurs.
    """
    values = [value for group in per_run for value in group]
    if len(values) < 2:
        return None
    rng = random.Random(seed)
    medians: list[float] = []
    for _ in range(resamples):
        drawn = rng.choices(per_run, k=len(per_run))
        pooled = [value for group in drawn for value in group]
        if pooled:
            medians.append(statistics.median(pooled))
    if not medians:
        return None
    return [round(percentile(medians, 0.025), 3), round(percentile(medians, 0.975), 3)]


def resume_parts(values: list[float], checkout_min_somme: float, job_min_somme: float) -> dict:
    """Mediane, p90 et part du temps total d'une population de parts par job.

    La part du temps total est la somme des checkouts sur la somme des durees
    de job : elle differe de la moyenne des parts des qu'un job long pese plus
    qu'un job court.
    """
    return {
        "jobs": len(values),
        "mediane": round(statistics.median(values), 3) if values else None,
        "p90": round(percentile(values, 0.9), 3) if values else None,
        "checkout_min_somme": round(checkout_min_somme, 2),
        "job_min_somme": round(job_min_somme, 2),
        "part_du_temps_total": round(checkout_min_somme / job_min_somme, 3) if job_min_somme > 0 else None,
    }


def mediane(values: list[float]) -> float | None:
    return round(statistics.median(values), 2) if values else None


def p90(values: list[float]) -> float | None:
    if not values:
        return None
    return round(percentile(values, 0.9), 2)


def maxi(values: list[float]) -> float | None:
    return round(max(values), 2) if values else None
