"""Lecture des PRs ouvertes par le cache partage, sans re-payer le credit gh.

Residuel de #22630 (issue #29027) : le tirage (`tapis_rapide.py`) lit les PRs
ouvertes **une seule fois par machine et par instant** -- le cache de lecture
`lecture-<N>j.json` est partage et verrouille, et il contient deja la liste des
PRs. La qualification (`tapis_prise_en_charge.py`) appelait
`gh_bulk.lire_prs_ouvertes` **directement** : une pagination REST complete a
chaque invocation, sans cache et sans verrou. Le credit gh etait donc paye deux
fois pour le meme contenu -- et la qualification, la seconde passe, etait celle
qui tombait sur `rate limit exceeded` quand le seau etait court (mesure du
28/11 : la qualification echouait sur la page 1 d'une pagination que le tirage
venait de payer vingt secondes plus tot).

Ce module fait lire les PRs a la qualification **par le cache partage**, en
trois etages :

1. le cache de lecture du tapis (`lecture-<N>j.json`), s'il est **frais** : les
   PRs y sont deja -- **zero appel gh** (lecture seule, sans verrou : le tirage
   l'a deja pose) ;
2. sinon le cache PRs dedie (`prs-ouvertes.json`), lu sous le verrou partage ;
3. sinon le reseau, **une fois**, puis ecrit dans le cache PRs dedie.

`gh_bulk.lire_prs_ouvertes` n'est **pas** remplace : il porte l'etage 3 (le
reseau) et decide *ce que la liste contient* ; ce module decide seulement *ou*
elle est lue, pour ne plus la re-payer.
"""
from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path

from coordination import gh_bulk, gh_cache, gh_cache_fichier

Run = Callable[[list[str], int], str]


@dataclass
class CachePrs:
    """Enveloppe de l'etage 2/3.

    Le `ecrire` du cache (`gh_cache_fichier`) serialise via `asdict`, qui ne
    s'applique qu'a un dataclass : la liste brute des PRs serait ecrasée sans
    trace. La porte sous la cle `prs` rend l'aller-retour etable.
    """
    prs: list


def lire_prs_partagees(run: Run = gh_bulk.run_defaut, depot: str = gh_bulk.DEPOT_GH,
                       jours: int = 45, echeance: float | None = None,
                       cache_s: int = 300,
                       dossier_cache: Path | None = None) -> list[dict]:
    """Les PRs ouvertes par le cache partage, trois etages (cf docstring).

    `jours` selectionne le cache de lecture du tapis a relire en etage 1
    (`lecture-<N>j.json`) ; par defaut 45, comme le tirage.
    """
    dossier = dossier_cache or gh_bulk.dossier_cache_defaut()

    # Etage 1 : le cache de lecture du tapis, s'il est frais -- lecture seule.
    tape = dossier / f"lecture-{jours}j.json"
    brut = gh_cache_fichier.frais(tape, cache_s)
    if brut is not None:
        prs = brut.get("prs")
        if isinstance(prs, list):
            return prs

    # Etages 2 + 3 : le cache PRs dedie, sous le verrou partage.
    def _reseau() -> CachePrs:
        return CachePrs(prs=gh_bulk.lire_prs_ouvertes(run, depot, echeance))

    def _depuis_cache(brut: dict) -> CachePrs:
        prs = brut["prs"]
        if not isinstance(prs, list):
            raise ValueError("cache prs mal forme")
        return CachePrs(prs=prs)

    return gh_cache.lire_unique(
        dossier / "prs-ouvertes.json", cache_s, _reseau, _depuis_cache).prs


def ouverts_du_cache(jours: int = 45, cache_s: int = 300,
                     dossier_cache: Path | None = None) -> set[int] | None:
    """Les numeros encore ouverts (issues ET PRs) d'une lecture FRAICHE du
    tirage sur cette machine, ou None -- lecture seule, JAMAIS le reseau.

    Pour une porte qui ne paie aucun appel (`tapis_qualification_fil`) mais
    doit mesurer l'etat d'une cible citee par une pause (#30613) : la mesure
    se fait sur la lecture que le tirage vient de faire, tant qu'elle est
    fraiche. Sans lecture fraiche, l'etat est INCONNU -- il appartient a
    l'appelant d'en decider, jamais de le supposer.
    """
    dossier = dossier_cache or gh_bulk.dossier_cache_defaut()
    brut = gh_cache_fichier.frais(dossier / f"lecture-{jours}j.json", cache_s)
    if brut is None:
        return None
    listes = [brut.get(cle) for cle in ("issues", "prs")]
    if not all(isinstance(l, list) for l in listes):
        return None  # forme inattendue : l'etat reste inconnu, jamais « ferme »
    return {int(x["number"]) for l in listes for x in l
            if isinstance(x, dict) and x.get("number")}
