"""Selection des PRs qui composent le prochain lot de tests mutualises.

Deux filtres se partagent ici, tous deux demandes par le coordinateur le
31/12 (#34919) :

* la **derniere revue de verdict** decide : une PR dont la derniere revue
  *de verdict* posee sur la tete courante est un refus n'entre pas dans un
  lot -- l'approbation posee avant ce refus ne vaut plus rien. Une revue sans
  verdict (un simple commentaire) ne parle pas du droit de fusionner : elle
  n'efface pas un refus ;
* l'**attestation jumelle perimee** : la PR touche le registre des paires, et
  l'attestation qu'elle porte ne decrit plus l'arbre de fusion. Le verdict est
  demande a l'appelant, qui sait le calculer sur l'arbre de fusion.

Les **sujets que la CI d'une PR seule ne joue pas** ne sont plus une liste
d'exclusion : une PR ecartee n'a aucune sortie, et 21 PRs -- dont tous les
carnets `-CSharp` -- n'auraient jamais ete mergees par le robot (revue du
coordinateur, 31/12). Le test de confrontation des copies C# de MT19937 est
donc **mesure PR par PR** (`fautif_mt19937`) : on ne lit que les fichiers de
la PR qui peuvent porter une copie, et on n'ecarte que si la comparaison
echoue, en nommant le fichier fautif. Les deux autres sujets -- le manifeste
du curriculum et la fraicheur des organes -- sont mesures sur l'arbre de
fusion, par le lot lui-meme.
"""

from __future__ import annotations

import json
import re
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Protocol

A_JUGER = ("sautee", "interrompue")

#: L'etat d'une revue qui refuse la tete.
REFUS = "CHANGES_REQUESTED"

#: Les etats de revue qui portent un VERDICT. Une revue qui n'en est pas un
#: (un simple commentaire) ne parle pas du droit de fusionner.
VERDICTS = ("APPROVED", "CHANGES_REQUESTED")

#: Le registre des paires jumelles : une PR qui le touche peut porter une
#: attestation qui ne decrit plus l'arbre de fusion (`twin-attestation-mismatch`).
PREFIXE_REGISTRE_TWIN = "scripts/notebook_tools/twin_pairs.d/"

#: Le motif des copies de MT19937 : les memes trois formes que l'inventaire
#: (`scripts/notebook_tools/mt19937_inventaire.py`). Recopie ici pour que la
#: partie pure ne depende pas du module -- et pour que la mesure soit
#: exactement celle du test qu'elle remplace.
MT_RE = re.compile(r"9908_?b0df|1812433253|2567483615", re.I)

#: Les suffixes des fichiers qui peuvent porter une copie de MT19937.
SUFFIXES_MT = (".cs", ".csx")

#: La convention des carnets C# : le nom de la compagne porte `-CSharp`.
MARQUEUR_CARNET_MT = "-CSharp.ipynb"

#: Le module qui declare les copies de MT19937. Une PR qui le touche peut
#: declarer une copie qu'elle ajoute dans la meme PR : l'inventaire du robot
#: est lu sur `main`, il ne porte pas encore cette declaration (cas #36022).
INVENTAIRE_MT19937 = "scripts/notebook_tools/mt19937_inventaire.py"

#: Le motif rappele quand la comparaison echoue : le test que la mesure
#: remplace, et le nom du fichier fautif.
MOTIF_MT = "test-jamais-seul:scripts/notebook_tools/tests/test_mt19937_confrontation.py"


class ForgeSelection(Protocol):
    def prs_ouvertes(self) -> list[dict]: ...

    def jambes(self, tete: str) -> list[dict]: ...


def _fichiers(pr: dict) -> list[str]:
    """Les chemins que la PR touche (la liste est bornee par la requete)."""
    noeuds = (pr.get("files") or {}).get("nodes") or []
    return [str(n.get("path") or "") for n in noeuds if isinstance(n, dict)]


def fichier_peut_porter_mt(chemin: str) -> bool:
    """Le fichier peut-il porter une copie de MT19937 ?

    L'inventaire ne regarde que les carnets `.net-csharp` et les `.cs`/`.csx`
    suivis ; les `.ipynb` dont le noyau n'est pas `.net-csharp` ne comptent
    pas, meme s'ils citent la constante.
    """
    return chemin.endswith(SUFFIXES_MT) or chemin.endswith(MARQUEUR_CARNET_MT)


def _sources_code(texte: str) -> str:
    """Les sources des cellules de code d'un carnet, concatenees."""
    try:
        donnees = json.loads(texte)
    except (ValueError, TypeError):
        return ""
    morceaux = []
    for cellule in donnees.get("cells") or []:
        if not isinstance(cellule, dict) or cellule.get("cell_type") != "code":
            continue
        source = cellule.get("source")
        if isinstance(source, list):
            morceaux.append("".join(str(part) for part in source))
        else:
            morceaux.append(str(source or ""))
    return "\n".join(morceaux)


def porte_mt(chemin: str, texte: str) -> bool:
    """Le fichier porte-t-il une copie de MT19937 ?

    Meme regle que l'inventaire : un `.cs`/`.csx` par la constante dans son
    texte, un carnet par la constante dans une cellule de code ET un noyau
    `.net-csharp`.
    """
    if chemin.endswith(SUFFIXES_MT):
        return bool(MT_RE.search(texte))
    if chemin.endswith(MARQUEUR_CARNET_MT):
        try:
            donnees = json.loads(texte)
        except (ValueError, TypeError):
            return False
        noyau = (donnees.get("metadata") or {}).get("kernelspec") or {}
        if noyau.get("name") != ".net-csharp":
            return False
        return bool(MT_RE.search(_sources_code(texte)))
    return False


def touches_de(fichiers: list[dict]) -> list[dict]:
    """Les touches de la PR : un renommage ajoute l'ancien nom comme retire.

    `fichiers` : une entree par fichier de l'API REST --
    `{"chemin", "statut", "precedent"}`. `statut` vaut ``"renamed"`` pour un
    deplacement, et `precedent` porte alors l'ancien chemin.
    """
    touches: list[dict] = []
    for fichier in fichiers:
        chemin = str(fichier.get("chemin") or "")
        statut = str(fichier.get("statut") or "")
        precedent = str(fichier.get("precedent") or "")
        if statut == "renamed" and precedent:
            touches.append({"chemin": precedent, "statut": "removed"})
        touches.append({"chemin": chemin, "statut": statut})
    return touches


def _nom_de_fichier(chemin: str) -> str:
    """Le nom du fichier, chemin de depot compris."""
    return Path(chemin).name


def declarations_de_la_pr(touches: list[dict], texte_inventaire: str) -> frozenset[str]:
    """Les copies que la PR declare elle-meme dans l'inventaire, a sa tete.

    `touches` : une entree par fichier touche par la PR --
    `{"chemin", "statut"}`. `statut` vaut ``"removed"`` pour un fichier
    supprime.

    Le robot lit l'inventaire sur `main`. Une PR qui **ajoute** une copie ET
    la declare dans la meme PR verrait sa copie mesuree « non declaree »
    (cas #36022) : on lit donc l'inventaire a la tete de la PR, et on y
    cherche les noms de fichiers que la PR touche.
    """
    declares: set[str] = set()
    for entree in touches:
        chemin = str(entree.get("chemin") or "")
        if entree.get("statut") == "removed":
            continue
        nom = _nom_de_fichier(chemin)
        if nom and nom in texte_inventaire:
            declares.add(chemin)
    return frozenset(declares)


def declarations_retirees_de_la_pr(touches: list[dict],
                                   texte_inventaire: str) -> frozenset[str]:
    """Les copies dont la PR retire la declaration en meme temps que le fichier.

    Le fichier a disparu et son nom ne figure plus dans l'inventaire a la
    tete : l'arbre de fusion est coherent, la copie n'y est plus declaree.
    """
    retires: set[str] = set()
    for entree in touches:
        chemin = str(entree.get("chemin") or "")
        if entree.get("statut") != "removed":
            continue
        nom = _nom_de_fichier(chemin)
        if nom and nom not in texte_inventaire:
            retires.add(chemin)
    return frozenset(retires)


def fautif_mt19937(entrees: list[dict],
                  copies_declarees: frozenset[str]) -> tuple[str, str] | None:
    """Le fichier fautif et la raison, ou None si la PR ne rompt pas l'inventaire.

    La comparaison est celle du test `test_inventaire_du_depot_egal_aux_copies_declarees`
    de l'organe de confrontation : l'inventaire du depot doit etre exactement
    l'ensemble des copies declarees. Une PR le rompt de deux facons :

    * elle **ajoute** une copie qui n'est pas declaree ;
    * elle **retire** une copie declaree -- le fichier est supprime, ou son
      marqueur a disparu de son code.

    `entrees` : une entree par fichier touche par la PR --
    `{"chemin", "statut", "texte"}`. `statut` vaut ``"removed"`` pour un
    fichier supprime ; `texte` est le contenu a la tete de la PR (vide pour un
    fichier supprime).
    """
    for entree in entrees:
        chemin = str(entree.get("chemin") or "")
        if entree.get("statut") == "removed":
            if chemin in copies_declarees:
                return chemin, "copie declaree retiree"
            continue
        if not fichier_peut_porter_mt(chemin):
            continue
        porte = porte_mt(chemin, str(entree.get("texte") or ""))
        if chemin in copies_declarees:
            # une copie declaree : elle doit toujours porter le marqueur
            if not porte:
                return chemin, "copie declaree sans son marqueur"
        elif porte:
            # une copie qui n'est pas declaree
            return chemin, "copie non declaree"
    return None


def _derniere_revue_sur_la_tete(pr: dict, tete: str) -> dict | None:
    """La revue de VERDICT la plus recente posee sur CETTE tete.

    Seules `APPROVED` et `CHANGES_REQUESTED` sont des verdicts : un simple
    commentaire ne dit rien du droit de fusionner et n'efface donc pas un
    refus (revue du coordinateur, 31/12).

    Une approbation posee sur une tete, puis un refus sur la meme tete : le
    refus est la derniere voix. Une revue posee sur une tete plus ancienne ne
    parle pas de la tete courante.
    """
    voix: list[dict] = []
    for cle in ("toutes", "refus"):
        for noeud in (pr.get(cle) or {}).get("nodes") or []:
            if not isinstance(noeud, dict):
                continue
            if noeud.get("state") not in VERDICTS:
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


def touche_le_registre_twin(fichiers: list[str]) -> bool:
    """La PR touche-t-elle le registre des paires jumelles ?

    C'est la seule famille qui demande une MESURE : l'attestation d'une paire
    decrit l'arbre de fusion, et le verdict n'est publie nulle part sur
    GitHub -- il se calcule ici, sur l'arbre de fusion.
    """
    return any(str(chemin).startswith(PREFIXE_REGISTRE_TWIN) for chemin in fichiers)


def ecarter(candidates: list[dict],
            attestation_twin: Callable[[dict], str | None] | None = None,
            mesure_mt19937: Callable[[dict], str | None] | None = None
            ) -> tuple[list[dict], list[tuple[int, str]]]:
    """Les PRs qui n'entrent pas dans un lot, et le motif de chacune.

    Deux causes, toutes deux **mesurees** -- jamais devinees par la liste des
    fichiers touche :

    * une **copie de MT19937** que la PR ajoute ou retire : la comparaison
      avec les copies declarees est faite sur les seuls fichiers de la PR
      (`mesure_mt19937`), et le motif nomme le fichier fautif ;
    * une **attestation jumelle perimee** : la PR touche le registre des
      paires, et l'attestation qu'elle porte ne decrit plus l'arbre de fusion.
      Le verdict est demande a l'appelant (`attestation_twin`), qui sait le
      calculer sur l'arbre de fusion ; `None` = rien a signaler.
    """
    retenues: list[dict] = []
    ecartees: list[tuple[int, str]] = []
    for pr in candidates:
        fichiers = pr.get("fichiers") or []
        motif = None
        if mesure_mt19937 is not None:
            motif = mesure_mt19937(pr)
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
            attestation_twin: Callable[[dict], str | None] | None = None,
            mesure_mt19937: Callable[[dict], str | None] | None = None
            ) -> tuple[list[dict], int]:
    """Rend le prochain lot et le nombre d'approuvees a juger laisse hors lot."""
    candidates = eligibles(forge.prs_ouvertes(), depot, coordinateur)
    if seules:
        # Un lot demandé PR par PR est une decision de l'operateur : les
        # ecartements automatiques ne s'y appliquent pas.
        etat["ecartees"] = {}
        return [p for p in candidates if p["pr"] in seules], 0
    # Les PRs ecartees laissent le lot AVANT le comptage des pannes : une PR
    # ecartee n'a pas ete jugee, elle ne peut pas non plus compter comme telle.
    candidates, ecartees = ecarter(candidates, attestation_twin, mesure_mt19937)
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
    # la completer reintroduirait les PRs ecartees et empecherait toute convergence.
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
