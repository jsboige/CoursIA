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

#: Le runner qui a porte le job, quand l'API ne le dit pas. Le POOL dit ce
#: que le job a DEMANDE ; le runner dit QUI l'a porte -- les deux reponses
#: different, et c'est le runner qui identifie un hote lent.
RUNNER_INCONNU = "inconnu"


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


def runner_de_job(job: dict) -> str:
    """Le runner qui a PORTE le job, d'apres son `runner_name`.

    Contrepoint de `pool_de_job` : le pool dit ce que le job a demande
    (ses labels), le runner dit qui l'a reellement porte. Un pool peut
    contenir un runner lent et des runners rapides -- la question « quel
    hote est le point chaud » n'a pas de reponse au niveau du pool.

    Un job qui n'a jamais demarre n'a pas de runner : il compte comme
    `inconnu`, ce qui est une MESURE (le runner manque), pas une duree nulle.

    Fonction pure : elle lit le job rendu par l'API, elle ne l'appelle pas.
    """
    nom = str(job.get("runner_name") or "").strip()
    return nom or RUNNER_INCONNU


def hote_de_runner(nom: str) -> str:
    """La famille de slots a laquelle appartient un runner.

    `myia-po-2026-wsl-3` -> `myia-po-2026-wsl` : le suffixe numerique est
    l'unite de slot, pas l'identite de la machine. Un nom sans suffixe
    numerique reste tel quel (un runner unique sur son hote).

    Cette famille est l'echelle a laquelle un geste se prend : sortir un
    runner d'un label se decide au niveau de la machine, pas du slot.

    Fonction pure.
    """
    tete, _, queue = nom.rpartition("-")
    if tete and queue.isdigit():
        return tete
    return nom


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


def resume_par_cle(
    parties: dict[str, list[list[float]]],
    sommes: dict[str, list[float]],
    jobs_vus: dict[str, int] | None = None,
    durees: dict[str, list[float]] | None = None,
    graine: int | None = None,
) -> list[dict]:
    """Une ligne de resume par cle (runner, ou famille de slots).

    `parties` range les parts de checkout par run (le bootstrap tire des
    runs, pas des jobs : la meme structure que `par_pool`). `sommes` porte
    les sommes de minutes de checkout et de minutes de job, par cle.
    `durees` porte les minutes de checkout brutes, par cle -- c'est la
    grandeur que la question « quel runner est lent » regarde, la part
    n'etant qu'un rapport au job.

    Les cles sont classees par temps total consomme, decroissant : c'est
    l'ordre qui rend la liste decidable sans la trier a la main.

    Fonction pure : aucune lecture d'API, aucun appel reseau.
    """
    cles = set(parties) | set(sommes) | set(jobs_vus or {}) | set(durees or {})
    lignes = []
    for index, cle in enumerate(sorted(cles)):
        groupes = parties.get(cle, [])
        valeurs = [part for groupe in groupes for part in groupe]
        somme = sommes.get(cle, [0.0, 0.0])
        resume = resume_parts(valeurs, somme[0], somme[1])
        if graine is not None:
            resume["ic95_mediane"] = bootstrap_median_ci(groupes, graine + index)
        else:
            # Population EXHAUSTIVE : aucun intervalle n'est requis, mais la
            # cle reste presente pour que le lecteur ne croie pas a une
            # mesure oubliee.
            resume["ic95_mediane"] = None
        ligne = {
            "cle": cle,
            "jobs_vus": (jobs_vus or {}).get(cle, 0),
            **resume,
        }
        if durees is not None:
            valeurs_duree = durees.get(cle, [])
            ligne["checkout_med_min"] = mediane(valeurs_duree)
            ligne["checkout_p90_min"] = p90(valeurs_duree)
            ligne["checkout_max_min"] = maxi(valeurs_duree)
        lignes.append(ligne)
    lignes.sort(key=lambda ligne: -(ligne["part_du_temps_total"] or 0.0))
    return lignes


def bloc_ventilation_runner(
    parts_par_runner: dict[str, list[list[float]]],
    somme_par_runner: dict[str, list[float]],
    jobs_par_runner: dict[str, int],
    durees_par_runner: dict[str, list[float]],
    parts_par_hote: dict[str, list[list[float]]],
    somme_par_hote: dict[str, list[float]],
    jobs_par_hote: dict[str, int],
    durees_par_hote: dict[str, list[float]],
    graine: int | None = None,
) -> dict:
    """Le bloc `ventilation_par_runner` du rapport, en entier.

    Il repond a une question que le pool ne peut pas porter : un pool peut
    melanger un runner lent et des runners rapides, et c'est le runner qui
    identifie l'hote lent -- l'echelle a laquelle un geste se prend (sortir
    un runner d'un label se decide par machine).

    Meme population que `par_pool` (les jobs AVEC une etape de checkout),
    re-agregee par runner : aucun appel API supplementaire.

    La graine du second axe est decalee de 1000 pour que les deux bootstrap
    n'exploitent pas le meme tirage.
    """
    return {
        "definition": (
            "ventilation par runner (le slot qui a porte le job) et par"
            " famille de slots (l'hote) : meme population que `par_pool`"
            " (jobs AVEC une etape de checkout), re-agregees par runner ;"
            " aucun appel API supplementaire, les donnees sont celles du"
            " meme passage"
        ),
        "note": (
            "`checkout_med_min`/`checkout_p90_min`/`checkout_max_min` sont"
            " les minutes BRUTES de l'etape de checkout ; `mediane`/`p90`"
            " sont la PART du checkout dans le job. Un job qui n'a jamais"
            " demarre n'a pas de runner : il compte `inconnu`."
        ),
        "colonnes": [
            "cle", "jobs_vus", "jobs", "mediane", "p90", "checkout_min_somme",
            "job_min_somme", "part_du_temps_total", "ic95_mediane",
            "checkout_med_min", "checkout_p90_min", "checkout_max_min",
        ],
        "par_runner": resume_par_cle(
            parts_par_runner, somme_par_runner, jobs_par_runner,
            durees_par_runner, graine,
        ),
        "par_hote": resume_par_cle(
            parts_par_hote, somme_par_hote, jobs_par_hote,
            durees_par_hote, None if graine is None else graine + 1000,
        ),
    }
