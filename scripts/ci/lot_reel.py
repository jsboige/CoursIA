#!/usr/bin/env python3
"""Les tests lourds, une fois par lot de PRs au lieu d'une fois par push (#25510).

Avec la variable de depot `CI_HEAVY_IN_LOT` a `true`, `scripts-tests.yml` ne
joue plus la suite complete sur chaque PR : ses jobs y sont sautes. Cet organe
la joue a leur place, pour un lot :

1. il pose les PRs ouvertes sur `main` (`lot_arbre.construire_lot`) ;
2. il pousse l'arbre sur une branche `lot/<horodatage>` et y lance le VRAI
   workflow `scripts-tests.yml` -- meme environnement que `main` ;
3. au passage suivant il lit le resultat et pose un statut de commit
   `Lot (tests mutualises)` sur chaque tete testee ; sa description nomme la base
   du lot et l'empreinte de ses tetes (`lot_statut`), et `statut_du_lot` refuse un
   statut que l'organe peut contredire.

Lot vert : toutes les PRs sont vertes. Lot rouge : le job `Lot -- recherche du
coupable` a deja rejoue les seuls tests rouges PR par PR ; les coupables nommes
sont rouges des qu'ils sont nommes, verdict complet ou partiel. Attribution
complete, les autres sont vertes ; attribution partielle, elles sont coupees en
deux. Sans coupable nomme : une relance, puis le lot est coupe en deux.

Une PR dont la suite lourde a ete annulee ou morte par delai avant de conclure
(`pr_gate.CONCLUSION_UNCONCLUDED`) entre aussi dans le lot : `PR gate` lit son
statut a la place des jambes non conclues, et l'organe rejoue cette porte des
que le lot est vert. Aucune branche n'est modifiee.

`merge_ready.py` ne fusionne une PR dont la suite lourde a ete SAUTEE que si ce
statut est vert a sa tete (`porte_de_merge`). Une suite annulee reste l'affaire du
`PR gate`, qui est rouge tant que le lot ne l'a pas jugee.

L'organe tourne sur ai-01, avant chaque passe de `merge_ready` (`tour --auto`). Il
ne peut pas tourner dans GitHub Actions : le jeton d'un job n'a pas le droit de
pousser une branche qui modifie `.github/workflows/`.

L'interrupteur est la variable de depot. Tant qu'elle ne vaut pas `true`, `tour
--auto` ne lance rien : il conclut seulement un lot deja parti. `tour` sans
`--auto` est un geste de l'operateur, et marche variable eteinte. Eteindre rend a
chaque PR sa suite lourde au prochain push ; celles deja sautees veulent un
`update-branch`, car `merge_ready` ne les retient plus.

`main` passe avant. Un lot et un push sur `main` prennent les memes runners
reserves ; tant que le dernier push de `main` attend son verdict, `tour --auto` ne
lance ni ne relance de lot -- au plus `TOURS_RETENUS_MAX` tours de suite, apres
quoi le lot part quand meme. Sans verdict de `main`, `merge_ready` ne fusionne rien.
Un lot deja parti est conclu avant toute lecture de `main` : une lecture en panne
ne perd pas des verdicts deja gagnes.

Usage :
    python scripts/ci/lot_reel.py tour --auto         # la boucle : obeit a l'interrupteur
    python scripts/ci/lot_reel.py tour                # a la main : un pas ; ne bloque pas
    python scripts/ci/lot_reel.py tour --maintenant   # sans attendre l'intervalle
    python scripts/ci/lot_reel.py tour --pr 123 --maintenant   # un lot d'une PR
    python scripts/ci/lot_reel.py tour --a-blanc      # dit ce qu'il ferait
"""

from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from collections.abc import Callable, Iterator
from contextlib import contextmanager
from datetime import datetime, timezone
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
# `merge_ready` (l'echantillon de l'attestation jumelle) habite le dossier
# voisin : il est ajoute EN DERNIER, pour ne rien masquer (rien de ce
# dossier ne porte le nom d'un module de `scripts/ci`).
sys.path.append(str(Path(__file__).resolve().parents[1] / "coordination"))
import lot_arbre  # noqa: E402
import lot_reel_selection  # noqa: E402
import lot_statut  # noqa: E402
import matrix_legs  # noqa: E402
import pr_gate  # noqa: E402 -- un seul vocabulaire pour une jambe non conclue (#33864)

DEPOT = "jsboige/CoursIA"
RACINE = Path(__file__).resolve().parents[2]
COORDINATEUR = matrix_legs.COORDINATEUR
WORKFLOW = "scripts-tests.yml"
PORTE = "pr-gate.yml"
#: Variable de depot qui met le lot en service. Absente = eteint.
INTERRUPTEUR = "CI_HEAVY_IN_LOT"
JOB_LOURD = "Scripts Tests (CPU)"
CONTEXTE = matrix_legs.CONTEXTE_DU_LOT
ARTEFACT = "lot-attribution"
#: Etats de la suite lourde (`suite_lourde`) dont le verdict revient au lot.
A_JUGER = lot_reel_selection.A_JUGER

#: Taille max du lot : borne le nombre de rejeux individuels que la recherche
#: du coupable peut imposer apres le test commun (la suite complete, elle, est
#: fixe). Porte a 80 le 31/12 (#34919) : un lot de 96 PR est passe (run
#: 52871329985) dans la limite de 60 min du job ; un lot de 25 et un lot de 96
#: occupent les deux memes machines une seule fois -- la taille ne coute
#: presque rien, l'attente coute tout.
TAILLE_MAX = 80
#: La borne de la connexion GraphQL sur les fichiers d'une PR. Une liste
#: pleine peut etre tronquee : la mesure relit alors la liste complete.
BORNE_FICHIERS_GRAPHQL = 100
#: Ecart minimal entre deux departs : laisse le temps au lot de se remplir.
INTERVALLE_S = 90 * 60
#: Un lot sans resultat au bout de ce delai est abandonne ; ses PRs repartent. Le
#: delai couvre l'attente d'une place autant que les tests : le 22/12, jour de
#: tempete, la derniere jambe a attendu 2 h 15 avant de partir, pour 44 min au plus
#: de tests. Un abandon jette le travail fait et remet les memes PRs en file.
ABANDON_S = 6 * 3600
#: Un lancement accepte cree son execution dans la seconde. Au-dela de ce delai, il n'a
#: jamais eu lieu (refus, ou poste coupe entre l'ecriture de l'etat et l'appel).
SANS_RUN_S = 10 * 60
#: Un appel `gh` muet au-dela de ce delai est une panne : sans borne, il retiendrait
#: la passe de `merge_ready` qui attend ce tour.
DELAI_GH_S = 120
#: Ce que dit un lot retenu. Le 23/12, la relance d'un lot rouge a tenu les deux
#: runners reserves pendant que `main` attendait : aucune fusion pendant 1 h 30.
MAIN_D_ABORD = "`main` attend son verdict, il passe avant"
#: Tours `--auto` consecutifs ou `main` retient un depart ou une relance. Une salve
#: de pushes peut laisser `main` sans verdict des heures : sans borne, aucun lot ne
#: partait plus (revue de #34159). Six tours = 2 h a un tour toutes les 20 min ; le
#: compte vit dans l'etat (`TOURS_RETENUS`), il repart a zero des qu'un tour n'est
#: pas retenu ou qu'un lot part.
TOURS_RETENUS_MAX = 6
TOURS_RETENUS = "tours_retenu_par_main"
#: Combien de temps l'organe se souvient d'un lot qu'il a juge : assez pour couvrir
#: l'attente de fusion d'une PR. Au-dela, un statut est inconnu, donc accepte.
MEMOIRE_LOTS_S = 7 * 24 * 3600
#: Etat rendu par `statut_du_lot` pour un statut vert que l'organe contredit.
COMPOSITION_REFUSEE = "composition-refusee"
#: Un verrou plus vieux vient d'un tour tue : le lanceur coupe le sien a 10 min.
VERROU_S = 15 * 60

ETAT = (
    Path(os.environ.get("LOCALAPPDATA", str(Path.home() / ".local" / "state")))
    / "CoursIA" / "lot_reel" / "etat.json"
)
#: Sans ces trois champs, un fichier d'etat n'en est pas un : il vaut l'etat par defaut.
CLES_ETAT = frozenset({"en_cours", "a_scinder", "dernier_depart"})


# --- gh --------------------------------------------------------------------------

#: Lance une commande `gh` et rend (code, sortie) : le runner de l'appelant, avec son
#: identite et son delai.
Lecteur = Callable[[list[str]], tuple[int, str]]


def interrupteur(lire: Lecteur) -> bool | None:
    """Le lot est-il en service ? None quand la variable de depot ne se lit pas.

    La liste est lue, pas la variable seule : GitHub rend le meme 404 pour une
    variable absente et pour un jeton sans droit.
    """
    code, sortie = lire(["gh", "api", f"repos/{DEPOT}/actions/variables?per_page=30", "--paginate",
                         "--jq", f'.variables[] | select(.name == "{INTERRUPTEUR}") | .value'])
    return sortie.strip() == "true" if code == 0 else None


def _env_gh() -> dict[str, str]:
    """L'identite du coordinateur, resolue sans toucher au compte actif."""
    env = {k: v for k, v in os.environ.items() if k not in ("GH_TOKEN", "GITHUB_TOKEN")}
    res = subprocess.run(["gh", "auth", "token", "--user", COORDINATEUR],
                         capture_output=True, text=True, encoding="utf-8", errors="replace",
                         env=env)
    if res.returncode != 0:
        raise RuntimeError(f"jeton de {COORDINATEUR} introuvable")
    return {**env, "GH_TOKEN": res.stdout.strip()}


class Forge:
    """Les seuls appels a GitHub de l'organe."""

    def __init__(self) -> None:
        self.env = _env_gh()

    def gh(self, *args: str, entree: dict | None = None) -> str:
        try:
            res = subprocess.run(
                ["gh", *args], capture_output=True, text=True, encoding="utf-8", errors="replace",
                env=self.env, input=json.dumps(entree) if entree is not None else None,
                timeout=DELAI_GH_S,
            )
        except subprocess.TimeoutExpired as exc:
            raise RuntimeError(f"gh {' '.join(args[:3])} : muet depuis {DELAI_GH_S} s") from exc
        if res.returncode != 0:
            raise RuntimeError(f"gh {' '.join(args[:3])} : {res.stderr.strip()[:300]}")
        return res.stdout

    def api(self, chemin: str, *args: str, entree: dict | None = None):
        if entree is not None:
            args = (*args, "--input", "-")
        sortie = self.gh("api", f"repos/{DEPOT}/{chemin}", *args, entree=entree)
        return json.loads(sortie) if sortie.strip() else None

    def en_service(self) -> bool | None:
        def lire(cmd: list[str]) -> tuple[int, str]:
            try:
                return 0, self.gh(*cmd[1:])
            except RuntimeError:
                return 1, ""
        return interrupteur(lire)

    def prs_ouvertes(self) -> list[dict]:
        """Les PRs ouvertes, avec le statut de lot a leur tete et ma derniere voix."""
        requete = """query($apres: String) { repository(owner: "jsboige", name: "CoursIA") {
          pullRequests(states: OPEN, first: 50, after: $apres,
                       orderBy: {field: CREATED_AT, direction: ASC}) {
            pageInfo { hasNextPage endCursor }
            nodes { number isDraft baseRefName headRefOid mergeable
              headRepository { nameWithOwner }
              reviews(last: 5, author: "%s", states: [APPROVED]) { nodes { commit { oid } } }
              toutes: reviews(last: 20, states: [APPROVED, CHANGES_REQUESTED]) {
                nodes { state submittedAt commit { oid } } }
              refus: reviews(last: 10, states: [CHANGES_REQUESTED]) { nodes {
                state submittedAt commit { oid } } }
              files(first: 100) { nodes { path } }
              commits(last: 1) { nodes { commit { status {
                context(name: "%s") { state creator { login } } } } } } } } } }""" % (
            COORDINATEUR, CONTEXTE)
        prs: list[dict] = []
        apres = None
        while True:
            args = ["api", "graphql", "-f", f"query={requete}"]
            if apres:
                args += ["-f", f"apres={apres}"]
            page = json.loads(self.gh(*args))["data"]["repository"]["pullRequests"]
            prs += page["nodes"]
            if not page["pageInfo"]["hasNextPage"]:
                return prs
            apres = page["pageInfo"]["endCursor"]

    def jambes(self, tete: str) -> list[dict]:
        """Les check-runs d'une tete, nom et conclusion."""
        sortie = self.gh(
            "api", f"repos/{DEPOT}/commits/{tete}/check-runs?per_page=100", "--paginate",
            "--jq", ".check_runs[] | {name, conclusion} | tojson",
        )
        return [json.loads(ligne) for ligne in sortie.splitlines() if ligne.strip()]

    def attestation_twin(self, pr: dict) -> str | None:
        """L'attestation jumelle de cette PR decrit-elle l'arbre de fusion ?

        Personne ne publie ce verdict sur GitHub : `merge_ready` le calcule au
        moment du merge, sur l'arbre de fusion. Le lot doit le calculer
        lui-meme, AVANT de composer -- une PR dont l'attestation est perimee
        rouge le lot pour une cause qui n'est pas son verdict (#34919).

        La mesure est celle de `merge_ready` : meme organe, meme arbre, meme
        motif. L'import est local -- `merge_ready` importe `lot_reel`, et le
        sens inverse se bouclerait au niveau du module.
        """
        import merge_ready  # noqa: PLC0415 -- import tardif : merge_ready importe lot_reel

        runner = merge_ready.SubprocessRunner()
        fichiers = [{"path": chemin} for chemin in pr.get("fichiers") or []]
        return merge_ready.twin_attestation_reason(
            runner, pr["pr"], pr["tete"], fichiers)

    def fichiers_de(self, numero: int) -> list[dict]:
        """Les fichiers touches par une PR, avec leur statut.

        L'API REST porte le statut (`added`, `modified`, `removed`,
        `renamed`) que la requete GraphQL ne donne pas. La liste est paginee :
        une PR qui touche plus de cent fichiers n'en cache aucun.
        """
        fichiers: list[dict] = []
        page = 1
        while True:
            lot = self.api(f"pulls/{numero}/files?per_page=100&page={page}") or []
            fichiers += [{"chemin": str(f.get("filename") or ""),
                          "statut": str(f.get("status") or ""),
                          "precedent": str(f.get("previous_filename") or "")}
                         for f in lot]
            if len(lot) < 100:
                return fichiers
            page += 1

    def contenu_a(self, chemin: str, tete: str) -> tuple[bool, str]:
        """Le contenu d'un fichier a la tete donnee ; (present, texte).

        Le contenu brut est demande : un carnet `CSharp` peut depasser la
        limite de l'API `contents`, qui refuse alors de repondre.
        """
        res = subprocess.run(
            ["gh", "api", "-H", "Accept: application/vnd.github.raw",
             f"repos/{DEPOT}/contents/{chemin}?ref={tete}"],
            capture_output=True, text=True, encoding="utf-8", errors="replace",
            env=self.env, timeout=DELAI_GH_S)
        if res.returncode != 0:
            if "404" in res.stderr or "Not Found" in res.stderr:
                return False, ""
            raise RuntimeError(f"gh api contents {chemin} : {res.stderr.strip()[:300]}")
        return True, res.stdout

    @staticmethod
    def _inventaire_mt19937():
        """Le module d'inventaire des copies, charge par son chemin.

        `scripts/notebook_tools` n'est pas un paquet : le dossier n'est ajoute a
        `sys.path` que le temps de l'import, puis retire -- sinon le script
        `notebook_tools.py` du meme dossier deviendrait importable et
        masquerait le paquet de `scripts/`.
        """
        import importlib  # noqa: PLC0415 -- import tardif : le module n'est lu qu'ici

        dossier = str(Path(__file__).resolve().parents[1] / "notebook_tools")
        sys.path.insert(0, dossier)
        try:
            return importlib.import_module("mt19937_inventaire")
        finally:
            sys.path.remove(dossier)

    def mesure_mt19937(self, pr: dict) -> str | None:
        """La PR rompt-elle l'inventaire des copies de MT19937 ?

        Le test que le lot seul joue (`test_mt19937_confrontation.py`) compare
        l'inventaire du depot a la liste des copies declarees. On mesure donc
        la PR -- ses seuls fichiers qui peuvent porter une copie -- et on ne
        l'ecarte que si la comparaison echoue, en nommant le fichier fautif.
        Exclure les PRs d'apres leurs chemins n'aurait aucune sortie : les 21
        PRs ouvertes, dont tous les carnets `-CSharp`, n'auraient jamais ete
        mergees par le robot (revue du coordinateur, 31/12).
        """
        declares = frozenset(copie.carnet
                             for copie in self._inventaire_mt19937().COPIES)
        # La liste des fichiers vient de la requete GraphQL, bornee a cent
        # entrees : si elle est complete, un seul fichier qui peut porter une
        # copie suffit a dire que la PR doit etre mesuree, et une PR qui n'en
        # touche aucun n'a rien a faire passer. Une liste pleine peut etre
        # tronquee : la mesure relit alors la liste complete par l'API REST.
        fichiers = [str(chemin) for chemin in (pr.get("fichiers") or [])]
        if not any(lot_reel_selection.fichier_peut_porter_mt(c) for c in fichiers) \
                and len(fichiers) < BORNE_FICHIERS_GRAPHQL:
            return None
        entrees: list[dict] = []
        complets = self.fichiers_de(pr["pr"])
        # L'inventaire du robot est lu sur `main` : une PR qui ajoute une copie
        # ET la declare dans la meme PR verrait sa copie mesuree « non declaree »
        # (cas #36022). On lit donc l'inventaire a la tete de la PR : les
        # declarations qu'elle y porte s'ajoutent aux copies declarees, et une
        # declaration retiree dans la meme PR cesse de compter.
        if any(f["chemin"] == lot_reel_selection.INVENTAIRE_MT19937 for f in complets):
            present, texte = self.contenu_a(lot_reel_selection.INVENTAIRE_MT19937,
                                            pr["tete"])
            if present:
                touches = lot_reel_selection.touches_de(complets)
                declares = ((declares
                             - lot_reel_selection.declarations_retirees_de_la_pr(
                                 touches, texte))
                            | lot_reel_selection.declarations_de_la_pr(touches, texte))
        for fichier in complets:
            chemin, statut = fichier["chemin"], fichier["statut"]
            if statut == "renamed" and fichier["precedent"] in declares:
                # le nom precedent d'une copie declaree : elle a quitte le depot
                entrees.append({"chemin": fichier["precedent"], "statut": "removed",
                                 "texte": ""})
            if not lot_reel_selection.fichier_peut_porter_mt(chemin):
                continue
            texte = "" if statut == "removed" \
                else self.contenu_a(chemin, pr["tete"])[1]
            entrees.append({"chemin": chemin, "statut": statut, "texte": texte})
        fautif = lot_reel_selection.fautif_mt19937(entrees, declares)
        if fautif is None:
            return None
        chemin, raison = fautif
        return f"{lot_reel_selection.MOTIF_MT} : {raison} : {chemin}"

    def statut(self, tete: str, vert: bool, description: str, url: str) -> None:
        self.api(f"statuses/{tete}", entree={
            "state": "success" if vert else "failure", "context": CONTEXTE,
            "description": description[:lot_statut.LONGUEUR], "target_url": url,
        })

    def lancer(self, branche: str) -> None:
        self.api(f"actions/workflows/{WORKFLOW}/dispatches", entree={"ref": branche})

    def main_attend(self) -> bool:
        """Le dernier push de `main` attend-il encore le verdict de sa suite lourde ?

        Seuls les runs `push` comptent (`&event=push`) : un lancement manuel de la
        suite sur `main` (`workflow_dispatch`) n'est pas vu par cette garde.
        """
        runs = self.api(f"actions/workflows/{WORKFLOW}/runs?branch=main"
                        "&event=push&per_page=1")["workflow_runs"]
        return bool(runs) and runs[0]["status"] != "completed"

    def run_du_lot(self, branche: str) -> dict | None:
        runs = self.api(f"actions/workflows/{WORKFLOW}/runs?branch={branche}"
                        "&event=workflow_dispatch&per_page=1")["workflow_runs"]
        return runs[0] if runs else None

    def rejouer_porte(self, tete: str) -> bool:
        """Relance le dernier `PR gate` de cette tete s'il a conclu sans etre vert."""
        runs = self.api(f"actions/workflows/{PORTE}/runs?head_sha={tete}")["workflow_runs"]
        dernier = max(runs, key=lambda r: r["created_at"], default=None)
        if not dernier or dernier["status"] != "completed" or dernier["conclusion"] == "success":
            return False
        self.api(f"actions/runs/{dernier['id']}/rerun", "--method", "POST")
        return True

    def attribution(self, run_id: int) -> dict:
        with tempfile.TemporaryDirectory(prefix="lot-") as dossier:
            try:
                self.gh("run", "download", str(run_id), "--repo", DEPOT,
                        "--name", ARTEFACT, "--dir", dossier)
                return json.loads((Path(dossier) / "attribution.json").read_text("utf-8"))
            except (RuntimeError, OSError, ValueError) as exc:
                return {"verdict": "non-attribue", "motif": f"artefact illisible : {exc}"[:300]}


# --- la suite lourde a-t-elle tourne a cette tete ? -----------------------------------


def suite_lourde(jambes: list[dict]) -> str:
    """`verte`, `sautee`, `interrompue`, `absente` (la PR ne la declenche pas) ou `autre`.

    Un job de matrice saute porte le nom du job sans suffixe ; un job joue porte
    une jambe par valeur. Une modification du titre de la PR ajoute un saut a
    cote des jambes jouees : les jambes jouees l'emportent. `interrompue` : des
    jambes non conclues -- annulees, ou mortes par delai (`pr_gate.
    CONCLUSION_UNCONCLUDED` : delai depasse, obsolete, demarrage rate) -- et
    aucune rouge ni en cours -- la PR n'a pas ete jugee.
    """
    noms = [j for j in jambes if matrix_legs.est_du_lot(j["name"])]
    jouees = [j for j in noms if j.get("conclusion") != "skipped"]
    if not noms:
        return "absente"
    if not jouees:
        return "sautee"
    vertes = {j["name"] for j in jouees if j.get("conclusion") == "success"}
    restantes = {j.get("conclusion") for j in jouees if j["name"] not in vertes}
    if not restantes:
        return "verte"
    return "interrompue" if restantes <= pr_gate.CONCLUSION_UNCONCLUDED else "autre"


def statut_valable(description: str | None, tete: str) -> bool:
    """Le statut vert lu a cette tete vient-il d'un lot que cet organe a joue ?

    La description nomme la composition du lot ; l'organe la compare aux lots qu'il
    sait avoir lances (fichier d'etat). Une description sans composition ne lit pas
    l'etat : ses statuts restent acceptes (choix transitoire, cf
    `lot_statut.composition_valide`).
    """
    composition = lot_statut.composition_du_statut(description)
    if composition is None:
        return True
    return lot_statut.composition_valide(composition, tete,
                                         lot_statut.lots_lances(lire_etat()))


def statut_du_lot(lire: Lecteur, tete: str) -> str | None:
    """Le dernier etat pose par le coordinateur a cette tete, "" s'il n'y en a pas, None
    s'il ne se lit pas.

    Tout jeton qui ecrit des statuts peut en poser un de ce nom : seul compte celui de
    `COORDINATEUR`. La liste `/statuses` (la plus recente d'abord) nomme l'auteur ; le
    resume `/status` ne le rend pas. Un statut vert dont la composition est contredite
    par l'organe rend `COMPOSITION_REFUSEE`, pas `success` (#33864).
    """
    code, sortie = lire(["gh", "api", f"repos/{DEPOT}/commits/{tete}/statuses?per_page=100",
                         "--jq",
                         ".[] | {context, state, description, auteur: .creator.login} | tojson"])
    if code != 0:
        return None
    try:
        statuts = [json.loads(ligne) for ligne in sortie.splitlines() if ligne.strip()]
    except ValueError:
        return None
    statut = next((s for s in statuts
                   if s["context"] == CONTEXTE and s["auteur"] == COORDINATEUR), None)
    if statut is None:
        return ""
    if statut["state"] == "success" and not statut_valable(statut.get("description"), tete):
        return COMPOSITION_REFUSEE
    return statut["state"]


def porte_de_merge(lire: Lecteur, tete: str) -> str | None:
    """Pourquoi `merge_ready` ne fusionne pas encore cette tete, ou None.

    A n'appeler que lot en service. Seule une suite SAUTEE depend du lot : jouee, ou
    jamais declenchee, elle est jugee par le `PR gate`, comme une suite annulee, qui
    le laisse rouge. Le statut n'est donc lu, et ne peut manquer, que pour une PR
    dont les tests lourds n'ont pas tourne. Un statut vert que l'organe contredit
    (`lot:composition-refusee`) ne vaut pas un vert.
    """
    code, sortie = lire(["gh", "api", f"repos/{DEPOT}/commits/{tete}/check-runs?per_page=100",
                         "--paginate", "--jq", ".check_runs[] | {name, conclusion} | tojson"])
    try:
        jambes = [json.loads(ligne) for ligne in sortie.splitlines() if ligne.strip()]
    except ValueError:
        code = 1
    if code != 0:
        return "lot:illisible"
    if suite_lourde(jambes) != "sautee":
        return None
    statut = statut_du_lot(lire, tete)
    if statut is None:
        return "lot:illisible"
    if statut == "success":
        return None
    if statut == COMPOSITION_REFUSEE:
        return "lot:composition-refusee"
    return "lot:rouge" if statut in ("failure", "error") else "lot:en-attente"


# --- choix des PRs ---------------------------------------------------------------------


def eligibles(prs: list[dict]) -> list[dict]:
    return lot_reel_selection.eligibles(prs, DEPOT, COORDINATEUR)


def choisir(forge: Forge, etat: dict, seules: list[int]) -> tuple[list[dict], int]:
    """Rend le prochain lot et le nombre d'approuvees a juger laisse hors lot."""
    return lot_reel_selection.choisir(
        forge, etat, seules, suite_lourde, TAILLE_MAX, DEPOT, COORDINATEUR,
        attestation_twin=forge.attestation_twin,
        mesure_mt19937=forge.mesure_mt19937)


# --- le tour ---------------------------------------------------------------------------


def etat_par_defaut() -> dict:
    return {"en_cours": None, "a_scinder": [], "dernier_depart": 0}


def lire_etat() -> dict:
    """L'etat du lot ; l'etat par defaut s'il manque, se coupe ou ne se lit pas.

    Un JSON tronque (poste coupe pendant l'ecriture) arretait tous les lots sans le
    dire (#33539, P3-2). L'illisible est recopie a cote et nomme sur stderr, et
    l'organe repart de l'etat par defaut.
    """
    try:
        etat = json.loads(ETAT.read_text(encoding="utf-8"))
    except FileNotFoundError:
        return etat_par_defaut()
    except (OSError, ValueError) as exc:
        return _etat_illisible(exc)
    if not isinstance(etat, dict):
        return _etat_illisible(ValueError("pas un objet JSON"))
    absents = sorted(CLES_ETAT - etat.keys())
    if absents:
        return _etat_illisible(ValueError(f"champs absents : {absents}"))
    return etat


def _etat_illisible(exc: Exception) -> dict:
    """Met de cote l'etat illisible, le dit, et rend l'etat par defaut."""
    copie = ETAT.with_name(f"{ETAT.stem}.illisible{ETAT.suffix}")
    try:
        shutil.copyfile(ETAT, copie)
    except OSError:
        copie = None
    ou = f", copie conservee dans {copie.name}" if copie else ""
    print(f"[lot] {ETAT.name} illisible ({exc}){ou} : etat par defaut", file=sys.stderr)
    return etat_par_defaut()


def ecrire_etat(etat: dict) -> None:
    """Ecrit l'etat d'un bloc : un fichier temporaire voisin, puis `os.replace`.

    Un poste coupe pendant l'ecriture laissait un JSON tronque. Le remplacement
    est atomique : le fichier d'etat est l'ancien ou le nouveau, jamais un melange.
    """
    ETAT.parent.mkdir(parents=True, exist_ok=True)
    fd, temporaire = tempfile.mkstemp(prefix=f"{ETAT.stem}-", suffix=".tmp",
                                      dir=str(ETAT.parent))
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as flux:
            flux.write(json.dumps(etat, ensure_ascii=False, indent=1))
            flux.flush()
            os.fsync(flux.fileno())
        os.replace(temporaire, ETAT)
    except BaseException:
        Path(temporaire).unlink(missing_ok=True)
        raise


def _coupables_nommees(rapport: dict, numeros: list[int]) -> dict[int, list[str]]:
    """Les coupables nommes du rapport, restreints au lot et aux listes non vides."""
    brut = rapport.get("coupables")
    if not isinstance(brut, dict):
        return {}
    nommees: dict[int, list[str]] = {}
    for numero, tests in brut.items():
        if isinstance(numero, int):
            cle = numero
        elif isinstance(numero, str) and numero.isdigit():
            cle = int(numero)
        else:
            continue
        if cle in numeros and isinstance(tests, list) and tests:
            nommees[cle] = list(tests)
    return nommees


def _paires_interaction(rapport: dict) -> set[frozenset[int]]:
    """Paires connues dont l'interaction seule fait echouer un test inexplique.

    Une paire est connue si une mesure a deux PRs est rouge sur un test
    inexplique, alors que les deux mesures a une PR et la mesure de `main`
    sont vertes sur ce test. Sans paire mesuree, aucune coupe n'est imposee.
    """
    mesures = rapport.get("mesures")
    inexpliques = set(rapport.get("inexpliques") or [])
    if not isinstance(mesures, list) or not inexpliques:
        return set()

    def rouges_de(groupe: set[int]) -> set[str] | None:
        for mesure in mesures:
            if isinstance(mesure, dict) and isinstance(mesure.get("prs"), list) \
                    and set(mesure["prs"]) == groupe:
                return set(mesure.get("rouges") or [])
        return None

    sur_main = rouges_de(set()) or set()
    paires: set[frozenset[int]] = set()
    for mesure in mesures:
        if not isinstance(mesure, dict) or not isinstance(mesure.get("prs"), list) \
                or len(mesure["prs"]) != 2:
            continue
        if not set(mesure.get("rouges") or []) & (inexpliques - sur_main):
            continue
        for singleton in ({mesure["prs"][0]}, {mesure["prs"][1]}):
            rouges = rouges_de(singleton)
            if rouges is None or rouges & inexpliques:
                break
        else:
            paires.add(frozenset(mesure["prs"]))
    return paires


def _couper(restantes: list[int], paires: set[frozenset[int]]) -> list[dict]:
    """Coupe le reste en deux moities equilibrees, en separant chaque paire
    d'interaction connue. Une seule PR restante se rejoue telle quelle."""
    if not restantes:
        return []
    if len(restantes) == 1:
        return [{"prs": restantes, "origine": "dichotomie"}]
    moities: list[list[int]] = [[], []]
    for numero in restantes:
        cible = 0 if len(moities[0]) <= len(moities[1]) else 1
        if any(paire - {numero} <= set(moities[cible]) for paire in paires):
            cible = 1 - cible
        moities[cible].append(numero)
    return [{"prs": moities[0], "origine": "dichotomie"},
            {"prs": moities[1], "origine": "dichotomie"}]


def decider(lot: dict, run: dict, rapport: dict | None) -> dict:
    """Ce qu'un lot termine entraine. Pure : aucune lecture, aucune ecriture.

    Rend `verts`, `rouges` ({pr: tests}), `sans_verdict` ({pr: motif}, quand aucun
    test n'est nomme), `relancer`, et `scinder` (deux moities).

    Les coupables nommes sont exploites des que le rapport les donne, verdict
    complet ou non : le verdict `non-attribue` ne veut dire que des echecs
    restent inexpliques, pas que les coupables connus sont a douter. Attribution
    complete, les autres sont vertes ; attribution partielle, elles sont
    rejouees en moities et seules les nominees sont rouges, des le premier
    essai. Sans coupable nomme, une relance puis la dichotomie ordinaire.
    """
    numeros = [p["pr"] for p in lot["prs"]]
    rapport = rapport or {}
    suite: dict = {"verts": [], "rouges": {}, "sans_verdict": {}, "relancer": False, "scinder": []}
    if run["conclusion"] == "success":
        return {**suite, "verts": numeros}
    nommees = _coupables_nommees(rapport, numeros)
    if rapport.get("verdict") == "attribue":
        # Attribution complete, coupables ou rouge deja sur `main` : les PRs
        # non nominees sont vertes, meme quand aucune n'est nommee.
        return {**suite, "verts": [n for n in numeros if n not in nommees],
                "rouges": nommees}
    if nommees:
        restantes = [n for n in numeros if n not in nommees]
        return {**suite, "rouges": nommees,
                "scinder": _couper(restantes, _paires_interaction(rapport))}
    if run["run_attempt"] < 2:
        return {**suite, "relancer": True}
    if len(numeros) == 1:
        if rapport.get("inexpliques"):
            return {**suite, "rouges": {numeros[0]: rapport["inexpliques"]}}
        return {**suite, "sans_verdict": {numeros[0]: rapport.get("motif", "voir le run")}}
    milieu = len(numeros) // 2
    moities = [
        {"prs": numeros[:milieu], "origine": "dichotomie"},
        {"prs": numeros[milieu:], "origine": "dichotomie"},
    ]
    return {**suite, "scinder": moities}


def commentaire(tete: str, tests: list[str], url: str) -> str:
    # Une apostrophe inversee dans un nom de test fermerait la mise en forme.
    liste = "\n".join("- `{}`".format(t.replace("`", "'")) for t in tests[:15])
    reste = f"\n- et {len(tests) - 15} autre(s)" if len(tests) > 15 else ""
    return (
        f"[ACTION] Cette PR fait echouer les tests mutualises, a la tete `{tete[:10]}`.\n\n"
        f"{liste}{reste}\n\n"
        "Ces tests passent sur `main` seul et echouent sur `main` + cette PR. "
        f"Detail : {url}\n\n"
        "A faire : corriger et pousser. Le lot suivant reprend la nouvelle tete, "
        "il n'y a rien a relancer.\n"
    )


def commentaire_sans_verdict(tete: str, motif: str, url: str) -> str:
    """Aucun test n'est nomme : la PR n'est ni accusee ni jugee, et rien ne la rougit."""
    return (
        f"[ACTION] Les tests mutualises n'ont pas pu juger cette PR, a la tete `{tete[:10]}`.\n\n"
        f"Motif, deux fois de suite : {motif}\n\n"
        "Aucun test en echec n'est nomme et aucun statut n'est pose. La cause peut etre la "
        f"machine, ou une suite que le lot ne detaille pas : le run le dit. Detail : {url}\n\n"
        "A faire : lire le run. Si la PR est en cause, corriger et pousser. Sinon, un "
        "`update-branch` suffit : le lot suivant reprend la nouvelle tete.\n"
    )


def conclure(forge: Forge, etat: dict, run: dict,
             place: Callable[[], str] | None = None) -> str:
    """Pose les verdicts d'un lot termine et libere la place.

    Une `place` (interrupteur eteint, `main` en attente) n'est demandee que pour une
    relance : un lot a rejouer la garde alors, un prochain `tour` le rejoue. Les
    verdicts d'un lot fini, eux, ne dependent pas de `main`.
    """
    lot = etat["en_cours"]
    rouge = run["conclusion"] != "success"
    rapport = forge.attribution(run["id"]) if rouge else None
    suite = decider(lot, run, rapport)
    if suite["relancer"]:
        retenue = place() if place else ""
        if retenue:
            return f"lot {lot['branche']} : rouge sans coupable nomme, {retenue}"
        forge.gh("run", "rerun", str(run["id"]), "--repo", DEPOT, "--failed")
        # La relance reprend la file a zero : son delai d'abandon aussi.
        lot["depart"] = time.time()
        return f"lot {lot['branche']} : rouge sans coupable nomme, relance"
    if suite["verts"]:
        # Note avant de poser : un statut pose se relit des la passe suivante.
        etat["juges"] = lot_statut.juges_a_jour(etat.get("juges"), lot, time.time(),
                                                MEMOIRE_LOTS_S)
    tetes = {p["pr"]: p["tete"] for p in lot["prs"]}
    url = run["html_url"]
    description = lot_statut.description_verte(len(tetes), rapport, lot.get("base", ""),
                                               lot["prs"])
    for numero in suite["verts"]:
        forge.statut(tetes[numero], True, description, url)
    for numero, tests in suite["rouges"].items():
        forge.statut(tetes[numero], False, f"{len(tests)} echec(s) : {tests[0]}", url)
        forge.api(f"issues/{numero}/comments",
                  entree={"body": commentaire(tetes[numero], tests, url)})
    for numero, motif in suite["sans_verdict"].items():
        # Pas de statut : un rouge ferait echouer `PR gate` pour une panne de machine.
        etat.setdefault("sans_verdict", {})[str(numero)] = tetes[numero]
        forge.api(f"issues/{numero}/comments",
                  entree={"body": commentaire_sans_verdict(tetes[numero], motif, url)})
    rejouees = rejouer_les_portes(forge, [tetes[n] for n in suite["verts"]])
    etat["a_scinder"] = suite["scinder"] + etat["a_scinder"]
    etat["en_cours"] = None
    supprimer_branche(lot["branche"])
    return (f"lot {lot['branche']} : {len(suite['verts'])} verte(s), "
            f"rouges {sorted(suite['rouges']) or 'aucune'}, "
            f"sans verdict {sorted(suite['sans_verdict']) or 'aucune'}, "
            f"{len(suite['scinder'])} moitie(s) a rejouer, {rejouees} porte(s) relancee(s) -- {url}")


def rejouer_les_portes(forge: Forge, tetes: list[str]) -> int:
    """Rejoue la porte des PRs que leurs jambes annulees retenaient.

    La porte avait conclu rouge avant le lot ; rien d'autre ne la relance. Un
    refus de GitHub ne defait pas le verdict deja pose : il se compte, il se dit.
    """
    relancees = 0
    for tete in tetes:
        try:
            if suite_lourde(forge.jambes(tete)) == "interrompue":
                relancees += forge.rejouer_porte(tete)
        except RuntimeError as exc:
            print(f"[lot] porte de {tete[:10]} non relancee : {exc}")
    return relancees


def pousser(*args: str, ok: tuple[int, ...] = (0,)) -> None:
    """Pousse sans le balayage de git-lfs.

    Un lot est fait de tetes deja sur GitHub : aucun objet LFS a envoyer. Le crochet
    `pre-push` relit pourtant tout ce qui separe la branche du serveur -- 18 min
    mesurees le 22/12, plus que `LOT_TIMEOUT_S`, contre 13 a 21 s sans lui.
    """
    lot_arbre.git(RACINE, "push", "--quiet", "origin", *args, ok=ok,
                  env={"GIT_LFS_SKIP_PUSH": "1"})


def supprimer_branche(branche: str) -> None:
    pousser("--delete", f"refs/heads/{branche}", ok=(0, 1))


def liberer_sans_execution(etat: dict) -> None:
    """Rend la place d'un lot que GitHub n'a jamais execute.

    Tant que `en_cours` est rempli, aucun lot ne part et `merge_ready` attend. Rien
    n'a ete mesure : les memes PRs repartent des le tour suivant, sans l'intervalle.
    L'etat est ecrit avant le retrait de la branche, qui peut echouer lui aussi.
    """
    lot = etat["en_cours"]
    etat["a_scinder"].insert(0, {
        "prs": [p["pr"] for p in lot["prs"]],
        "origine": "sans_execution",
    })
    etat["en_cours"] = None
    ecrire_etat(etat)
    supprimer_branche(lot["branche"])


def partir(forge: Forge, etat: dict, prs: list[dict], a_blanc: bool) -> str:
    """Construit, pousse et lance un lot."""
    refs = [f"+refs/pull/{p['pr']}/head:refs/lot/{p['pr']}" for p in prs]
    lot_arbre.git(RACINE, "fetch", "--quiet", "--no-tags", "origin",
                  "+refs/heads/main:refs/remotes/origin/main", *refs)
    base = lot_arbre.git(RACINE, "rev-parse", "origin/main")[1].strip()
    lot = lot_arbre.construire_lot(RACINE, base, [(p["pr"], p["tete"]) for p in prs])
    for p in prs:
        lot_arbre.git(RACINE, "update-ref", "-d", f"refs/lot/{p['pr']}")
    numeros = [p["pr"] for p in lot["prs"]]
    dehors = f" ; en conflit, au lot suivant : {lot['conflits']}" if lot["conflits"] else ""
    if not numeros:
        return f"aucune PR ne se pose sur main{dehors}"
    if a_blanc:
        return f"a blanc : {len(numeros)} PR(s) {numeros}{dehors}"
    branche = f"lot/{datetime.now(timezone.utc):%Y%m%dT%H%M%SZ}"
    pousser(f"{lot['bout']}:refs/heads/{branche}")
    # L'etat est ecrit AVANT le lancement : si le poste est coupe entre les deux, le
    # tour suivant voit un lot sans execution et le libere (`SANS_RUN_S`). La base est
    # notee : la description du statut la nomme (#33864).
    etat["en_cours"] = {"branche": branche, "prs": lot["prs"], "depart": time.time(),
                        "base": lot["base"]}
    etat["dernier_depart"] = time.time()
    etat.pop(TOURS_RETENUS, None)  # un lot part : la retenue de `main` est finie
    ecrire_etat(etat)
    try:
        forge.lancer(branche)
    except RuntimeError as exc:
        liberer_sans_execution(etat)
        raise RuntimeError(f"lancement refuse, place liberee : {exc}") from exc
    return f"lot {branche} parti avec {len(numeros)} PR(s) {numeros}{dehors}"


@contextmanager
def un_seul_tour() -> Iterator[None]:
    """La boucle et un `tour` a la main partagent `etat.json` : le second passe son tour.

    Sans quoi celui qui finit le dernier efface le lot que l'autre vient de lancer.
    """
    verrou = ETAT.with_name("tour.verrou")
    verrou.parent.mkdir(parents=True, exist_ok=True)
    if verrou.exists() and time.time() - verrou.stat().st_mtime > VERROU_S:
        verrou.unlink(missing_ok=True)
    try:
        os.close(os.open(verrou, os.O_CREAT | os.O_EXCL))
    except FileExistsError:
        raise RuntimeError(f"un autre tour est en cours ({verrou})") from None
    try:
        yield
    finally:
        verrou.unlink(missing_ok=True)


def retenue_de_main(forge: Forge, etat: dict, memoriser: bool = True) -> tuple[str, str]:
    """`main` retient-il ce depart, ou cette relance ? Rend (motif de retenue, note).

    Le compte des tours `--auto` retenus d'affilee vit dans l'etat (`TOURS_RETENUS`)
    et se dit a chaque tour retenu. Il repart a zero des qu'un tour n'est pas retenu,
    ou qu'un lot part. Un depart retenu `TOURS_RETENUS_MAX` fois de suite part : la
    note dit pourquoi. `memoriser` faux (tour a blanc) : l'etat n'est pas ecrit.
    """
    def efface() -> None:
        if memoriser and etat.pop(TOURS_RETENUS, None) is not None:
            ecrire_etat(etat)

    if not forge.main_attend():
        efface()
        return "", ""
    retenus = etat.get(TOURS_RETENUS)
    retenus = retenus if isinstance(retenus, int) and retenus > 0 else 0
    if retenus >= TOURS_RETENUS_MAX:
        efface()
        return "", (f"`main` attend son verdict depuis {retenus} tours retenu(s) d'affilee : "
                    f"borne de {TOURS_RETENUS_MAX}, le lot part quand meme")
    if memoriser:
        etat[TOURS_RETENUS] = retenus + 1
        ecrire_etat(etat)
    return f"{MAIN_D_ABORD} ({retenus + 1}/{TOURS_RETENUS_MAX})", ""


def tour(maintenant: bool = False, a_blanc: bool = False, seules: list[int] | None = None,
         auto: bool = False) -> str:
    """Un pas : conclure le lot termine, puis lancer le suivant s'il est temps.

    `auto` obeit a l'interrupteur, puis cede la place a `main` : eteint, illisible, ou
    `main` en attente de son verdict, rien ne part -- ni lot, ni relance -- au plus
    `TOURS_RETENUS_MAX` tours de suite. Un lot deja parti est conclu d'abord, SANS
    lire `main` : une lecture en panne ne doit pas perdre des verdicts deja gagnes.
    """
    etat = lire_etat()
    forge = Forge()
    dit: list[str] = []
    lot = etat["en_cours"]
    service = forge.en_service() if auto else True
    eteint = "" if service else (
        f"eteint, aucun lot ne part : {INTERRUPTEUR} "
        + ("illisible" if service is None else "ne vaut pas true"))
    if eteint and not lot:
        return eteint

    def la_place() -> str:
        """Ce qui retient un depart ou une relance : lit `main` ici, et seulement ici."""
        if eteint:
            return "a rejouer a la main (`tour`)"
        if not auto:
            return ""
        retenue, franchie = retenue_de_main(forge, etat, memoriser=not a_blanc)
        if franchie:
            dit.append(franchie)
        return retenue

    if lot:
        run = forge.run_du_lot(lot["branche"])
        if run and run["status"] == "completed":
            if a_blanc:
                return f"a blanc : lot {lot['branche']} termine, {run['conclusion']}"
            dit.append(conclure(forge, etat, run, la_place))
            ecrire_etat(etat)
        elif run is None and time.time() - lot["depart"] > SANS_RUN_S and not a_blanc:
            liberer_sans_execution(etat)
            dit.append(f"lot {lot['branche']} sans execution apres {SANS_RUN_S // 60} min, abandonne")
        elif time.time() - lot["depart"] > ABANDON_S and not a_blanc:
            forge.api(f"actions/runs/{run['id']}/cancel", "--method", "POST")
            supprimer_branche(lot["branche"])
            etat["en_cours"] = None
            ecrire_etat(etat)
            dit.append(f"lot {lot['branche']} abandonne apres {ABANDON_S // 3600} h")
    if etat["en_cours"]:
        return " | ".join([*dit, f"lot {etat['en_cours']['branche']} en cours"])
    if eteint:
        return " | ".join([*dit, eteint])
    cede = la_place()
    if cede:
        return " | ".join([*dit, f"aucun lot ne part : {cede}"])
    attente = INTERVALLE_S - (time.time() - etat["dernier_depart"])
    if attente > 0 and not maintenant and not etat["a_scinder"]:
        return " | ".join([*dit, f"prochain lot dans {int(attente // 60)} min"])
    prs, approuvees_hors_lot = choisir(forge, etat, seules or [])
    dit.append(partir(forge, etat, prs, a_blanc) if prs else "aucune PR a tester")
    dit.append(f"{approuvees_hors_lot} PR approuvee(s) restent hors du lot")
    ecartees = etat.get("ecartees") or {}
    if ecartees:
        dit.append("PR(s) ecartee(s) du lot : "
                   + ", ".join(f"{numero} ({motif})" for numero, motif in sorted(ecartees.items())))
    return " | ".join(dit)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = parser.add_subparsers(dest="commande", required=True)
    p = sub.add_parser("tour", help="conclure le lot termine, lancer le suivant")
    p.add_argument("--auto", action="store_true",
                   help=f"obeir a la variable {INTERRUPTEUR} : eteinte, ne rien lancer")
    p.add_argument("--maintenant", action="store_true", help="sans attendre l'intervalle")
    p.add_argument("--a-blanc", action="store_true", help="ne rien pousser, ne rien poster")
    p.add_argument("--pr", type=int, action="append", default=[], help="limiter le lot a ces PRs")
    args = parser.parse_args(argv)
    try:
        with un_seul_tour():
            print(f"[lot] {tour(args.maintenant, args.a_blanc, args.pr, args.auto)}")
    except RuntimeError as exc:
        print(f"[lot] ERREUR : {exc}")
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
