"""Selection des PRs qui composent le prochain lot de tests mutualises."""

from __future__ import annotations

from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from typing import Protocol

A_JUGER = ("sautee", "interrompue")


class ForgeSelection(Protocol):
    def prs_ouvertes(self) -> list[dict]: ...

    def jambes(self, tete: str) -> list[dict]: ...


def eligibles(prs: list[dict], depot: str, coordinateur: str) -> list[dict]:
    """Les PRs du depot, vers `main`, sans verdict de lot ; les approuvees d'abord."""
    retenues = []
    for pr in prs:
        commits = pr["commits"]["nodes"]
        statut = (commits[0]["commit"].get("status") or {}) if commits else {}
        auteur = ((statut.get("context") or {}).get("creator") or {}).get("login")
        if (
            pr["isDraft"]
            or pr["baseRefName"] != "main"
            or pr["mergeable"] == "CONFLICTING"
            or (pr["headRepository"] or {}).get("nameWithOwner") != depot
            or auteur == coordinateur
        ):
            continue
        approuvee = any(r["commit"]["oid"] == pr["headRefOid"]
                        for r in pr["reviews"]["nodes"] if r.get("commit"))
        retenues.append({"pr": pr["number"], "tete": pr["headRefOid"], "approuvee": approuvee})
    return sorted(retenues, key=lambda p: (not p["approuvee"], p["pr"]))


def choisir(forge: ForgeSelection, etat: dict, seules: list[int],
            suite_lourde: Callable[[list[dict]], str],
            taille_max: int, depot: str, coordinateur: str) -> tuple[list[dict], int]:
    """Rend le prochain lot et le nombre d'approuvees a juger laisse hors lot."""
    candidates = eligibles(forge.prs_ouvertes(), depot, coordinateur)
    if seules:
        return [p for p in candidates if p["pr"] in seules], 0
    # Deux pannes de suite a cette tete : une troisieme n'apprendrait rien. Un push,
    # ou `--pr`, la remet en jeu.
    deja = etat.get("sans_verdict", {})
    etat["sans_verdict"] = {str(p["pr"]): p["tete"] for p in candidates
                            if deja.get(str(p["pr"])) == p["tete"]}
    candidates = [p for p in candidates if str(p["pr"]) not in etat["sans_verdict"]]
    with ThreadPoolExecutor(max_workers=8) as pool:
        etats = pool.map(lambda pr: suite_lourde(forge.jambes(pr["tete"])), candidates)
        a_juger = [pr for pr, etat_pr in zip(candidates, etats) if etat_pr in A_JUGER]

    # Une entree issue de `liberer_sans_execution` n'a rien mesure et peut etre
    # completee. Une entree issue de `decider` est une vraie moitie de dichotomie :
    # la completer reintroduirait les PRs exclues et empecherait toute convergence.
    moitie_a_juger: list[dict] = []
    origine = "dichotomie"  # anciens etats : origine inconnue, rester conservateur
    while etat["a_scinder"] and not moitie_a_juger:
        entree = etat["a_scinder"].pop(0)
        if isinstance(entree, dict):
            numeros = entree.get("prs", [])
            origine = entree.get("origine", "dichotomie")
        else:
            # Compatibilite avec les listes deja presentes dans etat.json.
            numeros = entree
            origine = "dichotomie"
        moitie = set(numeros)
        moitie_a_juger = [pr for pr in a_juger if pr["pr"] in moitie]

    if moitie_a_juger and origine == "sans_execution":
        ids_moitie = {pr["pr"] for pr in moitie_a_juger}
        remplissage = [pr for pr in a_juger if pr["pr"] not in ids_moitie]
        selection = (moitie_a_juger + remplissage)[:taille_max]
    elif moitie_a_juger:
        selection = moitie_a_juger[:taille_max]
        if len(moitie_a_juger) > taille_max:
            etat["a_scinder"].insert(0, {
                "prs": [pr["pr"] for pr in moitie_a_juger[taille_max:]],
                "origine": origine,
            })
    else:
        selection = a_juger[:taille_max]

    ids_selection = {pr["pr"] for pr in selection}
    approuvees_hors_lot = sum(
        pr["approuvee"] for pr in a_juger if pr["pr"] not in ids_selection
    )
    return selection, approuvees_hors_lot
