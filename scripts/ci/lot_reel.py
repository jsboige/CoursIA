#!/usr/bin/env python3
"""Les tests lourds, une fois par lot de PRs au lieu d'une fois par push (#25510).

Avec la variable de depot `CI_HEAVY_IN_LOT` a `true`, `scripts-tests.yml` ne
joue plus la suite complete sur chaque PR : ses jobs y sont sautes. Cet organe
la joue a leur place, pour un lot :

1. il pose les PRs ouvertes sur `main` (`lot_arbre.construire_lot`) ;
2. il pousse l'arbre sur une branche `lot/<horodatage>` et y lance le VRAI
   workflow `scripts-tests.yml` -- meme environnement que `main` ;
3. au passage suivant il lit le resultat et pose un statut de commit
   `Lot (tests mutualises)` sur chaque tete testee.

Lot vert : toutes les PRs sont vertes. Lot rouge : le job `Lot -- recherche du
coupable` a deja rejoue les seuls tests rouges PR par PR ; la ou les coupables
sont rouges, les autres vertes. Si le coupable n'est pas nomme : une relance,
puis le lot est coupe en deux.

Une PR dont la suite lourde a ete annulee avant de conclure entre aussi dans le
lot : `PR gate` lit son statut a la place des jambes annulees, et l'organe
rejoue cette porte des que le lot est vert. Aucune branche n'est modifiee.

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
lance ni ne relance de lot. Sans verdict de `main`, `merge_ready` ne fusionne rien.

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
import subprocess
import sys
import tempfile
import time
from collections.abc import Callable, Iterator
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from datetime import datetime, timezone
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lot_arbre  # noqa: E402
import matrix_legs  # noqa: E402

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
A_JUGER = ("sautee", "interrompue")

#: Taille d'un lot. La suite coute le meme temps pour une PR ou pour vingt-cinq ;
#: seule la recherche du coupable grandit avec le lot (un rejeu par PR).
TAILLE_MAX = 25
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
#: Un verrou plus vieux vient d'un tour tue : le lanceur coupe le sien a 10 min.
VERROU_S = 15 * 60

ETAT = (
    Path(os.environ.get("LOCALAPPDATA", str(Path.home() / ".local" / "state")))
    / "CoursIA" / "lot_reel" / "etat.json"
)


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

    def statut(self, tete: str, vert: bool, description: str, url: str) -> None:
        self.api(f"statuses/{tete}", entree={
            "state": "success" if vert else "failure", "context": CONTEXTE,
            "description": description[:140], "target_url": url,
        })

    def lancer(self, branche: str) -> None:
        self.api(f"actions/workflows/{WORKFLOW}/dispatches", entree={"ref": branche})

    def main_attend(self) -> bool:
        """Le dernier push de `main` attend-il encore le verdict de sa suite lourde ?"""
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
    jambes annulees et aucune rouge ni en cours -- la PR n'a pas ete jugee.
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
    return "interrompue" if restantes == {"cancelled"} else "autre"


def statut_du_lot(lire: Lecteur, tete: str) -> str | None:
    """Le dernier etat pose par le coordinateur a cette tete, "" s'il n'y en a pas, None
    s'il ne se lit pas.

    Tout jeton qui ecrit des statuts peut en poser un de ce nom : seul compte celui de
    `COORDINATEUR`. La liste `/statuses` (la plus recente d'abord) nomme l'auteur ; le
    resume `/status` ne le rend pas.
    """
    code, sortie = lire(["gh", "api", f"repos/{DEPOT}/commits/{tete}/statuses?per_page=100",
                         "--jq", ".[] | {context, state, auteur: .creator.login} | tojson"])
    if code != 0:
        return None
    try:
        statuts = [json.loads(ligne) for ligne in sortie.splitlines() if ligne.strip()]
    except ValueError:
        return None
    return next((s["state"] for s in statuts
                 if s["context"] == CONTEXTE and s["auteur"] == COORDINATEUR), "")


def porte_de_merge(lire: Lecteur, tete: str) -> str | None:
    """Pourquoi `merge_ready` ne fusionne pas encore cette tete, ou None.

    A n'appeler que lot en service. Seule une suite SAUTEE depend du lot : jouee, ou
    jamais declenchee, elle est jugee par le `PR gate`, comme une suite annulee, qui
    le laisse rouge. Le statut n'est donc lu, et ne peut manquer, que pour une PR
    dont les tests lourds n'ont pas tourne.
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
    return "lot:rouge" if statut in ("failure", "error") else "lot:en-attente"


# --- choix des PRs ---------------------------------------------------------------------


def eligibles(prs: list[dict]) -> list[dict]:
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
            or (pr["headRepository"] or {}).get("nameWithOwner") != DEPOT
            or auteur == COORDINATEUR
        ):
            continue
        approuvee = any(r["commit"]["oid"] == pr["headRefOid"]
                        for r in pr["reviews"]["nodes"] if r.get("commit"))
        retenues.append({"pr": pr["number"], "tete": pr["headRefOid"], "approuvee": approuvee})
    return sorted(retenues, key=lambda p: (not p["approuvee"], p["pr"]))


def choisir(forge: Forge, etat: dict, seules: list[int]) -> list[dict]:
    """La composition du prochain lot : une moitie en attente, sinon les PRs a tester."""
    candidates = eligibles(forge.prs_ouvertes())
    if seules:
        return [p for p in candidates if p["pr"] in seules]
    # Deux pannes de suite a cette tete : une troisieme n'apprendrait rien. Un push,
    # ou `--pr`, la remet en jeu.
    deja = etat.get("sans_verdict", {})
    etat["sans_verdict"] = {str(p["pr"]): p["tete"] for p in candidates
                            if deja.get(str(p["pr"])) == p["tete"]}
    candidates = [p for p in candidates if str(p["pr"]) not in etat["sans_verdict"]]
    while etat["a_scinder"]:
        moitie = set(etat["a_scinder"].pop(0))
        restantes = [p for p in candidates if p["pr"] in moitie]
        if restantes:
            return restantes
    with ThreadPoolExecutor(max_workers=8) as pool:
        etats = pool.map(lambda pr: suite_lourde(forge.jambes(pr["tete"])), candidates)
        a_juger = [pr for pr, etat in zip(candidates, etats) if etat in A_JUGER]
    return a_juger[:TAILLE_MAX]


# --- le tour ---------------------------------------------------------------------------


def lire_etat() -> dict:
    try:
        return json.loads(ETAT.read_text(encoding="utf-8"))
    except FileNotFoundError:
        return {"en_cours": None, "a_scinder": [], "dernier_depart": 0}


def ecrire_etat(etat: dict) -> None:
    ETAT.parent.mkdir(parents=True, exist_ok=True)
    ETAT.write_text(json.dumps(etat, ensure_ascii=False, indent=1), encoding="utf-8")


def decider(lot: dict, run: dict, rapport: dict | None) -> dict:
    """Ce qu'un lot termine entraine. Pure : aucune lecture, aucune ecriture.

    Rend `verts`, `rouges` ({pr: tests}), `sans_verdict` ({pr: motif}, quand aucun
    test n'est nomme), `relancer`, et `scinder` (deux moities).
    """
    numeros = [p["pr"] for p in lot["prs"]]
    rapport = rapport or {}
    suite: dict = {"verts": [], "rouges": {}, "sans_verdict": {}, "relancer": False, "scinder": []}
    if run["conclusion"] == "success":
        return {**suite, "verts": numeros}
    if rapport.get("verdict") == "attribue":
        rouges = {int(n): t for n, t in rapport["coupables"].items()}
        return {**suite, "verts": [n for n in numeros if n not in rouges], "rouges": rouges}
    if run["run_attempt"] < 2:
        return {**suite, "relancer": True}
    if len(numeros) == 1:
        if rapport.get("inexpliques"):
            return {**suite, "rouges": {numeros[0]: rapport["inexpliques"]}}
        return {**suite, "sans_verdict": {numeros[0]: rapport.get("motif", "voir le run")}}
    milieu = len(numeros) // 2
    return {**suite, "scinder": [numeros[:milieu], numeros[milieu:]]}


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


def description_verte(taille: int, rapport: dict | None) -> str:
    """Le run peut etre rouge sans qu'aucune PR y soit pour quelque chose : le dire."""
    sur_main = len((rapport or {}).get("rouges_sur_main", []))
    reserve = f" ; run rouge : {sur_main} echec(s) deja sur main" if sur_main else ""
    return f"verte dans un lot de {taille} PRs{reserve}"


def conclure(forge: Forge, etat: dict, run: dict, retenue: str = "") -> str:
    """Pose les verdicts d'un lot termine et libere la place.

    Avec une `retenue` (interrupteur eteint, `main` en attente), un lot a rejouer
    garde sa place : un prochain `tour` le rejoue.
    """
    lot = etat["en_cours"]
    rouge = run["conclusion"] != "success"
    rapport = forge.attribution(run["id"]) if rouge else None
    suite = decider(lot, run, rapport)
    if suite["relancer"] and retenue:
        return f"lot {lot['branche']} : rouge sans coupable nomme, {retenue}"
    if suite["relancer"]:
        forge.gh("run", "rerun", str(run["id"]), "--repo", DEPOT, "--failed")
        # La relance reprend la file a zero : son delai d'abandon aussi.
        lot["depart"] = time.time()
        return f"lot {lot['branche']} : rouge sans coupable nomme, relance"
    tetes = {p["pr"]: p["tete"] for p in lot["prs"]}
    url = run["html_url"]
    for numero in suite["verts"]:
        forge.statut(tetes[numero], True, description_verte(len(tetes), rapport), url)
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
    etat["a_scinder"].insert(0, [p["pr"] for p in lot["prs"]])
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
    # tour suivant voit un lot sans execution et le libere (`SANS_RUN_S`).
    etat["en_cours"] = {"branche": branche, "prs": lot["prs"], "depart": time.time()}
    etat["dernier_depart"] = time.time()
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


def tour(maintenant: bool = False, a_blanc: bool = False, seules: list[int] | None = None,
         auto: bool = False) -> str:
    """Un pas : conclure le lot termine, puis lancer le suivant s'il est temps.

    `auto` obeit a l'interrupteur, puis cede la place a `main` : eteint, illisible, ou
    `main` en attente de son verdict, rien ne part -- ni lot, ni relance. Un lot deja
    parti est conclu, sinon ses PRs attendraient sans verdict.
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
    cede = MAIN_D_ABORD if auto and not eteint and forge.main_attend() else ""
    retenue = "a rejouer a la main (`tour`)" if eteint else cede
    if lot:
        run = forge.run_du_lot(lot["branche"])
        if run and run["status"] == "completed":
            if a_blanc:
                return f"a blanc : lot {lot['branche']} termine, {run['conclusion']}"
            dit.append(conclure(forge, etat, run, retenue))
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
    if eteint or cede:
        return " | ".join([*dit, eteint or f"aucun lot ne part : {cede}"])
    attente = INTERVALLE_S - (time.time() - etat["dernier_depart"])
    if attente > 0 and not maintenant and not etat["a_scinder"]:
        return " | ".join([*dit, f"prochain lot dans {int(attente // 60)} min"])
    prs = choisir(forge, etat, seules or [])
    dit.append(partir(forge, etat, prs, a_blanc) if prs else "aucune PR a tester")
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
