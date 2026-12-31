"""Selection des PRs qui composent le prochain lot de tests mutualises.

Deux filtres se partagent ici, tous deux demandes par le coordinateur le
31/12 (#34919) :

* la **derniere revue** decide : une PR dont la derniere revue, posee sur la
  tete courante, est un refus n'entre pas dans un lot -- l'approbation posee
  avant ce refus ne vaut plus rien ;
* les **sujets que le lot seul joue** : depuis #25510, la CI d'une PR seule
  saute la suite lourde ; quatre tests n'y jouaient donc jamais, et le lot
  les joue. Une PR qui touche le sujet de l'un d'eux peut le rougir sans que
  sa propre CI l'ait vu : elle est ecartee du lot, avec un motif lisible.
"""

from __future__ import annotations

from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from typing import Protocol

A_JUGER = ("sautee", "interrompue")

#: L'etat d'une revue qui refuse la tete.
REFUS = "CHANGES_REQUESTED"

#: Le registre des paires jumelles : une PR qui le touche peut porter une
#: attestation qui ne decrit plus l'arbre de fusion (`twin-attestation-mismatch`).
PREFIXE_REGISTRE_TWIN = "scripts/notebook_tools/twin_pairs.d/"

#: Les sujets des tests que la CI d'une PR seule ne joue JAMAIS.
#:
#: Chacun est (motif, chemins exacts, couples (prefixe, suffixe)) : un chemin
#: touche le sujet s'il est l'un des chemins exacts, ou s'il commence par un
#: prefixe ET finit par le suffixe du couple (un suffixe vide = le prefixe
#: seul). Les sujets sont ecrits ici, a la main, d'apres ce que chaque test
#: LIT : ces tests traversent le depot, et une traversee ne se predit pas --
#: la regle donne une cause lisible, pas une preuve.
SUJETS_JAMAIS_SEULS: tuple[tuple[str, tuple[str, ...], tuple[tuple[str, str], ...]], ...] = (
    # L'inventaire des copies C# de MT19937 : tout fichier C# suivi, tout
    # carnet C# (le nom `-CSharp` est la convention des compagnes), et les
    # deux organes qui declarent les copies.
    (
        "test-jamais-seul:scripts/notebook_tools/tests/test_mt19937_confrontation.py",
        (
            "scripts/notebook_tools/mt19937_confrontation.py",
            "scripts/notebook_tools/mt19937_inventaire.py",
            "scripts/notebook_tools/tests/test_mt19937_confrontation.py",
        ),
        (
            ("MyIA.AI.Notebooks/", ".cs"),
            ("MyIA.AI.Notebooks/", ".csx"),
            ("dotnet/", ".cs"),
            ("dotnet/", ".csx"),
            ("scripts/", ".cs"),
            ("scripts/", ".csx"),
            ("MyIA.AI.Notebooks/", "-CSharp.ipynb"),
        ),
    ),
    # Le manifeste du curriculum : il doit decrire EXACTEMENT les carnets
    # presents dans chaque serie (le glob est non recursif : le dossier de la
    # serie, pas ses sous-dossiers).
    (
        "test-jamais-seul:scripts/tests/test_curriculum_qualification.py"
        "::test_manifeste_livre_est_valide",
        (
            "docs/curriculum/qualification/manifest.json",
            "scripts/notebook_tools/curriculum/curriculum_qualification.py",
            "scripts/tests/test_curriculum_qualification.py",
        ),
        (
            ("MyIA.AI.Notebooks/NLP/", ".ipynb"),
            ("MyIA.AI.Notebooks/IIT/", ".ipynb"),
        ),
    ),
    # La fraicheur des organes du tirage : la fermeture d'import des points
    # d'entree doit rester dans la liste `ORGANES`. Toute retouche de
    # `scripts/coordination/` peut y ajouter un module.
    (
        "test-jamais-seul:scripts/tests/test_main_freshness_organes.py",
        (
            "scripts/pick_idle_grain.py",
            "docs/reference/tapis-rapide.md",
            "scripts/tests/test_main_freshness_organes.py",
        ),
        (("scripts/coordination/", ""),),
    ),
)


class ForgeSelection(Protocol):
    def prs_ouvertes(self) -> list[dict]: ...

    def jambes(self, tete: str) -> list[dict]: ...


def _fichiers(pr: dict) -> list[str]:
    """Les chemins que la PR touche (la liste est bornee par la requete)."""
    noeuds = (pr.get("files") or {}).get("nodes") or []
    return [str(n.get("path") or "") for n in noeuds if isinstance(n, dict)]


def _derniere_revue_sur_la_tete(pr: dict, tete: str) -> dict | None:
    """La revue la plus recente posee sur CETTE tete, toutes voix confondues.

    Une approbation posee sur une tete, puis un refus sur la meme tete : le
    refus est la derniere voix. Une revue posee sur une tete plus ancienne ne
    parle pas de la tete courante. Un noeud sans `state` n'est pas un refus --
    une revue sans etat ne dit rien du droit de fusionner.
    """
    voix: list[dict] = []
    for cle in ("toutes", "refus"):
        for noeud in (pr.get(cle) or {}).get("nodes") or []:
            if not isinstance(noeud, dict):
                continue
            commit = noeud.get("commit") or {}
            if commit.get("oid") != tete:
                continue
            voix.append(noeud)
    if not voix:
        return None
    return max(voix, key=lambda v: str(v.get("submittedAt") or ""))


def eligibles(prs: list[dict], depot: str, coordinateur: str) -> list[dict]:
    """Les PRs du depot, vers `main`, sans verdict de lot ; les approuvees d'abord.

    Une PR dont la **derniere** revue est un refus sur la tete courante n'entre
    pas dans un lot : elle attend d'etre corrigee, et son approbation -- posee
    avant le refus -- ne vaut plus rien (#34919, point 3 du coordinateur).
    """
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
        tete = pr["headRefOid"]
        derniere = _derniere_revue_sur_la_tete(pr, tete)
        if derniere is not None and derniere.get("state") == REFUS:
            continue
        approuvee = any(r["commit"]["oid"] == tete
                        for r in pr["reviews"]["nodes"] if r.get("commit"))
        retenues.append({"pr": pr["number"], "tete": tete, "approuvee": approuvee,
                         "fichiers": _fichiers(pr)})
    return sorted(retenues, key=lambda p: (not p["approuvee"], p["pr"]))


def _touche(chemin: str, exact: tuple[str, ...],
            couples: tuple[tuple[str, str], ...]) -> bool:
    if chemin in exact:
        return True
    for prefixe, suffixe in couples:
        if chemin.startswith(prefixe) and (not suffixe or chemin.endswith(suffixe)):
            return True
    return False


def motif_sujet(fichiers: list[str]) -> str | None:
    """Le motif du sujet qu'une PR touche parmi ceux que le lot seul joue.

    `None` : la PR ne touche aucun de ces sujets -- elle peut entrer dans un
    lot sans que le lot rouge pour une cause qu'elle seule porte.
    """
    for motif, exact, couples in SUJETS_JAMAIS_SEULS:
        for chemin in fichiers:
            if _touche(chemin, exact, couples):
                return motif
    return None


def touche_le_registre_twin(fichiers: list[str]) -> bool:
    """La PR touche-t-elle le registre des paires jumelles ?

    C'est la seule famille qui demande une MESURE : l'attestation d'une paire
    decrit l'arbre de fusion, et le verdict n'est publie nulle part sur
    GitHub -- il se calcule ici, sur l'arbre de fusion.
    """
    return any(str(chemin).startswith(PREFIXE_REGISTRE_TWIN) for chemin in fichiers)


def ecarter(candidates: list[dict],
            attestation_twin: Callable[[dict], str | None] | None = None
            ) -> tuple[list[dict], list[tuple[int, str]]]:
    """Les PRs qui n'entrent pas dans un lot, et le motif de chacune.

    Deux causes, toutes deux lisibles d'avance :

    * un **test que la CI de la PR ne joue pas** : la PR touche son sujet,
      sa propre suite lourde est sautee (#25510), et le lot joue le test --
      dont l'echec ne serait pas le verdict de la PR ;
    * une **attestation jumelle perimee** : la PR touche le registre des
      paires, et l'attestation qu'elle porte ne decrit plus l'arbre de fusion.
      Le verdict est demande a l'appelant (`attestation_twin`), qui sait le
      calculer sur l'arbre de fusion ; `None` = rien a signaler.
    """
    retenues: list[dict] = []
    ecartees: list[tuple[int, str]] = []
    for pr in candidates:
        fichiers = pr.get("fichiers") or []
        motif = motif_sujet(fichiers)
        if (motif is None and attestation_twin is not None
                and touche_le_registre_twin(fichiers)):
            motif = attestation_twin(pr)
        if motif:
            ecartees.append((pr["pr"], motif))
        else:
            retenues.append(pr)
    return retenues, ecartees


def choisir(forge: ForgeSelection, etat: dict, seules: list[int],
            suite_lourde: Callable[[list[dict]], str],
            taille_max: int, depot: str, coordinateur: str,
            attestation_twin: Callable[[dict], str | None] | None = None
            ) -> tuple[list[dict], int]:
    """Rend le prochain lot et le nombre d'approuvees a juger laisse hors lot."""
    candidates = eligibles(forge.prs_ouvertes(), depot, coordinateur)
    if seules:
        # Un lot demandé PR par PR est une decision de l'operateur : les
        # ecarlements automatiques ne s'y appliquent pas.
        etat["ecartees"] = {}
        return [p for p in candidates if p["pr"] in seules], 0
    # Les PRs ecartees leaves le lot AVANT le comptage des pannes : une PR
    # ecartee n'a pas ete jugee, elle ne peut pas non plus compter comme telle.
    candidates, ecartees = ecarter(candidates, attestation_twin)
    etat["ecartees"] = {str(numero): motif for numero, motif in ecartees}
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
    # la completer introduirait les PRs exclues et empecherait toute convergence.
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
