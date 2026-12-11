#!/usr/bin/env python3
"""Les decisions d'un run de l'organe d'execution Lean, en fonctions PURES.

`scripts/lean/lean_exec.py` garde ce qui parle au monde : le verrou
d'admission, le lease d'arbre, le registre des backends, les sondes de
ressources et de population, le spawn de l'enfant, l'horloge, le journal.
Ce module garde ce qui se DECIDE :

* le CHOIX du backend d'un lake (l'epingle, les backends disponibles, la
  bascule demandee, le cache d'origine inconnue) et la FORME de ses refus ;
* la CLASSE d'un refus d'admission (terminale, rejouable, definitive) ;
* le BUDGET de threads accorde a l'enfant ;
* la FORME des messages de la file (file pleine, attente echouee).

Aucune regle neuve, aucun texte reecrit : les messages sont ceux de
l'organe, au caractere pres, et les decisions sont celles de l'organe, dans
le meme ORDRE. Un refus nomme la meme cause qu'avant, pour le meme etat de
la machine.

Le module est PUR : ni reseau, ni disque, ni horloge, ni journal, ni import
de l'organe -- un test le verifie sur son ARBRE SYNTAXTIQUE.

Le module propose, il ne fait pas autorite : il ne lit AUCUN etat et ne
rend AUCUN code de sortie. `lean_exec.resolve_backend` reste la seule a
lire le registre et a poser l'epinglage ; `lean_exec.run_command` reste
la seule a verrouiller, a poser le lease et a lancer l'enfant.
"""

from __future__ import annotations

from dataclasses import dataclass


# ---------------------------------------------------------------------------
# Le choix du backend d'un lake
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class BackendVerdict:
    """Verdict du choix du backend d'un lake.

    `backend` vaut le backend choisi, ou `None` quand le run est refuse ;
    `detail` est la raison, au caractere pres.

    `epingle_a_poser` porte l'INTENTION d'ecriture : le couple (backend,
    origine) que l'organe doit inscrire au registre. `None` : rien a
    ecrire.

    `sonde_unique` vaut `True` quand la decision a besoin du backend
    UNIQUE de la machine. C'est une SONDE -- donc un effet : l'organe la
    fait, puis rappelle la decision avec la reponse. Elle ne vaut jamais
    `True` en meme temps qu'un `epingle_a_poser`.
    """

    backend: str | None = None
    detail: str = ""
    epingle_a_poser: tuple[str, str] | None = None
    sonde_unique: bool = False


def decider_backend(
    *,
    racine_lake: bool,
    demande: str,
    disponibles: list[str],
    epingle: str | None,
    repin: bool,
    cache_present: bool,
    unique: str | None = None,
    unique_sonde: bool = False,
    registre_chemin: str = "",
    registre_erreur: str | None = None,
    dry: bool = False,
) -> BackendVerdict:
    """Tranche le backend d'un run sur des faits DEJA lus.

    Les faits sont : le lake a-t-il une racine englobante, quel backend est
    demande, quels backends sont disponibles, quel backend est deja epingle
    pour ce lake, la bascule est-elle demandee, le cache d'origine est-il
    present, le backend unique de la machine est-il connu, et le registre
    des backends est-il lisible.

    L'ORDRE des paliers est celui de l'organe : pas de racine de lake, puis
    registre illisible (fail-closed), puis le choix lui-meme -- demande
    automatique ou backend nomme, epingle conforme ou non, bascule refusee
    ou acceptee, cache d'origine inconnue ou connu.

    Les textes de refus sont ceux de l'organe, au caractere pres : ce sont
    eux que lisent les runs refuses et leurs journaux.

    Fonction **pure** : aucune lecture, aucune ecriture, aucune horloge. La
    SONDE du backend unique reste a l'organe -- d'ou `sonde_unique`, que
    l'appelant leve en redonnant la decision avec `unique` et
    `unique_sonde` a vrai.
    """
    if not racine_lake:
        return BackendVerdict(
            "native", "no lake root (pas de lakefile englobant)")
    if registre_erreur is not None:
        return BackendVerdict(
            None,
            f"registre backends illisible ({registre_chemin}) : "
            f"{registre_erreur} — aucun epinglage n'est decide ni reecrit "
            "tant que le registre n'est pas repare (fail-closed, patron "
            "#16281)",
        )
    if demande == "auto":
        if epingle:
            if epingle not in disponibles:
                return BackendVerdict(
                    None,
                    f"backend epingle={epingle} mais indisponible : "
                    f"{disponibles} — purgez le cache (.lake/build) et "
                    "--repin, ou retablissez le toolchain",
                )
            return BackendVerdict(epingle, f"epingle={epingle}")
        if not disponibles:
            return BackendVerdict(
                None,
                "aucun backend lake disponible (wsl, native) : sondez "
                "`lean_exec backends` pour le detail",
            )
        if cache_present:
            # Cache d'origine INCONNUE : l'auto-epinglage ne tranche pas
            # entre plusieurs candidats, car la bascule coute des heures de
            # recompilation. Exception : une machine a backend UNIQUE, ou
            # rien a trancher.
            if not unique_sonde:
                # La sonde est un effet : l'organe la fait et rappelle.
                return BackendVerdict(sonde_unique=True)
            if unique is not None:
                return BackendVerdict(
                    unique,
                    f"cache origine inconnue, backend unique {unique} : "
                    + ("auto-epinglage sans ambiguite" if not dry
                       else "dry-run : NON epingle"),
                    epingle_a_poser=(
                        unique, "sole-backend (cache origine inconnue)"),
                )
            return BackendVerdict(
                None,
                "cache .lake/build present sans epingle connue : origine "
                "inconnue, l'auto-epinglage ne tranche pas — epinglez "
                "explicitement --backend (assume la bascule) ou purgez le "
                "cache avant l'auto-epinglage",
            )
        backend = disponibles[0]
        return BackendVerdict(
            backend,
            f"default-policy -> {backend} (epingle posee)" if not dry
            else f"default-policy -> {backend} (dry-run : NON epingle)",
            epingle_a_poser=(backend, "default-policy"),
        )
    if epingle and epingle != demande:
        if not repin:
            return BackendVerdict(
                None,
                f"backend epingle={epingle}, demande={demande} : changer "
                "exige --repin ET un cache purge (rm -rf .lake/build) — "
                "bascule implicite = 1-2 h de recompilation Mathlib "
                "(lean_server.py:86-89, #15666 decision 2)",
            )
        if demande not in disponibles:
            return BackendVerdict(
                None,
                f"--repin vers {demande} mais ce backend est indisponible : "
                f"{disponibles}",
            )
        if cache_present:
            return BackendVerdict(
                None,
                f"--repin ({epingle} -> {demande}) refuse : le cache "
                ".lake/build existe encore — purgez-le d'abord, l'organe ne "
                "purge JAMAIS lui-meme",
            )
        return BackendVerdict(
            demande,
            f"repin {epingle}->{demande} (cache purge verifie)" if not dry
            else f"repin {epingle}->{demande} (dry-run : NON repose)",
            epingle_a_poser=(demande, f"repin {epingle}->{demande} apres purge"),
        )
    if not epingle:
        if demande not in disponibles:
            return BackendVerdict(
                None,
                f"backend {demande} demande mais indisponible : "
                f"{disponibles}",
            )
        return BackendVerdict(
            demande,
            "explicit-first-writer (epingle posee)" if not dry
            else "explicit-first-writer (dry-run : NON epingle)",
            epingle_a_poser=(demande, "explicit-first-writer"),
        )
    return BackendVerdict(
        epingle, f"epingle={epingle} (conforme a la demande)")


# ---------------------------------------------------------------------------
# La classe d'un refus d'admission
# ---------------------------------------------------------------------------

#: Refus TERMINAUX : le run s'arrete la. `internal` (la racine n'a pas ete
#: reprise), `spawn` (l'enfant n'a pas demarre) et `backend` (aucun
#: backend ne convient) ne dependent d'aucune attente : les retenter ne
#: changerait rien.
REFUS_TERMINAUX = ("internal", "spawn", "backend")

#: Refus d'OCCUPATION : le run peut attendre que la place se libere.
REFUS_OCCUPATION = ("cap", "tree")

#: Refus de MEMOIRE : il ne se rejoue que si la contention peut se liberer
#: (le run tient dans la borne a lui seul).
REFUS_MEMOIRE = "memory"

#: Les trois classes d'un refus d'admission.
CLASSE_TERMINALE = "terminale"
CLASSE_REJOUABLE = "rejouable"
CLASSE_DEFINITIVE = "definitive"


def classer_refus(kind: str, memory_transient: bool) -> str:
    """Classe un refus d'admission : terminale, rejouable ou definitive.

    L'ordre des paliers est une REGLE, pas un detail : le refus se nomme
    par sa cause d'abord, et le refus de memoire ne se rejoue que quand la
    contention peut se liberer.

    `kind` est le nom du refus que l'organe rend ; `memory_transient`
    est l'indicateur d'admission qui dit si l'attente peut resorber la
    contention -- il ne vaut quelque chose que pour le refus de memoire.

    Fonction **pure** : elle se teste sans Windows, sans Lake, sans
    toolchain.
    """
    if kind in REFUS_TERMINAUX:
        return CLASSE_TERMINALE
    if kind in REFUS_OCCUPATION:
        return CLASSE_REJOUABLE
    if kind == REFUS_MEMOIRE and memory_transient:
        return CLASSE_REJOUABLE
    return CLASSE_DEFINITIVE


# ---------------------------------------------------------------------------
# Le budget de threads de l'enfant
# ---------------------------------------------------------------------------


def threads_effectifs(declares: str | None, granted: int) -> int:
    """Nombre de threads accorde a l'enfant.

    Jamais plus de threads declares que le parallelisme accorde ; la
    demande explicite de l'appelant reste respectee en dessous. Une
    declaration ILLISIBLE (un texte qui n'est pas un entier) retombe sur le
    parallelisme accorde : une declaration de l'appelant ne doit pas
    pouvoir decrever le budget du run.

    Fonction **pure** : elle ne lit ni l'environnement ni l'horloge.
    """
    if not declares:
        return granted
    try:
        return min(int(declares), granted)
    except ValueError:
        return granted


# ---------------------------------------------------------------------------
# La borne de temps de l'attente
# ---------------------------------------------------------------------------


def attente_possible(wait_s: float) -> bool:
    """Le demandeur accepte-t-il d'attendre une place ?

    Un delai nul ou negatif ne donne PAS d'attente : le refus est rendu
    aussitot, sans passer par la file. Un delai positif donne une borne
    de temps, et l'organe mesure l'instant.

    Fonction **pure** : elle ne lit ni l'horloge ni l'etat.
    """
    return bool(wait_s and wait_s > 0)


# ---------------------------------------------------------------------------
# La forme des messages de la file
# ---------------------------------------------------------------------------


def message_file_pleine(raison: str) -> str:
    """Message de refus quand la file d'attente est pleine.

    Fonction **pure** : la forme du message est un contrat, la raison est
    rendue par l'organe.
    """
    return f"queue full: {raison}"


def message_attente_echouee(wait_s: float, kind: str) -> str:
    """Message de refus quand l'attente depasse le delai demande.

    Fonction **pure** : la forme du message est un contrat.
    """
    return (f"wait timeout: {wait_s:.0f}s elapsed without admission "
            f"({kind})")
