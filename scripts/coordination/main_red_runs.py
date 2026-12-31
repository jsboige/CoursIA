"""Le listing des runs du workflow CI -- une lecture pour N commits.

La sentinelle `main-red` remonte l'historique de `main` jusqu'au dernier
commit qui porte un VERDICT DE CODE de `Scripts Tests (CPU)`. Le chemin
court lit les check-runs de CHAQUE commit de la fenetre, un par un.

Ce chemin est cher quand la fenetre est pleine de commits sans verdict.
Mesure du 31/12 (#25510, revue ai-01) : chaque poussee annule le run du
commit precedent AVANT qu'il ne demarre (concurrence du workflow, run
annule en ~2 min, ZERO job -- 60 runs lus sur 265, tous sans job). Le
check-run `Scripts Tests (CPU)` n'existe donc pas pour ces commits, et la
sentinelle doit les traverser un par un pour decouvrir que rien n'y est
jugeable. A 03:00Z, le verdict jugeable etait au 59e commit de 60 : 57
lectures paginees, ~200 requetes, a chaque passage (trois par heure).

Le listing des runs repond a la meme question en une lecture par page :
`actions/workflows/<workflow>/runs?branch=main&per_page=100` dit, pour
chaque commit, s'il existe un run et comment il s'est termine.

Ce module ne LIT AUCUN check-run et ne PREND AUCUN VERDICT : il ecarte,
sans lecture, les commits dont le verdict ne peut pas etre un verdict de
code. Tout ce qui reste passe par la lecture d today's check-runs, donc
par le chemin deja eprouve. Le verdict de la sentinelle ne change pas.

Trois garde-fous, tous fail-closed :

1. **La couverture.** L'absence d'un commit dans le listing ne prouve rien
   tant que le listing n'a pas depasse ce commit. Le listing est ordonne du
   plus recent au plus ancien : un commit atteint par le listing couvre
   tous les commits plus recents -- leur absence du listing est alors un
   fait, pas une ignorance. Un commit plus ancien que le dernier atteint
   n'est PAS couvert : il faut le lire.
2. **L'annulation.** Un commit dont TOUS les runs sont annules est ecarte
   sans lecture. Mesure du 31/12 : un run annule de ce workflow n'a AUCUN
   job -- donc aucune jambe, donc aucun verdict de code a y lire. Un run
   annule qui aurait une jambe rouge est ecarte par une garde
   supplementaire : voir `ecart`.
3. **La panne de lecture.** Un listing illisible rend la couverture nulle :
   l'appelant retombe sur la lecture d today's check-runs, qui est plus
   chere mais exactement la meme. On ne perd jamais un verdict.
"""
from __future__ import annotations

import json
from typing import Protocol

REPO = "jsboige/CoursIA"

#: Le workflow qui porte le check `Scripts Tests (CPU)`.
WORKFLOW = "scripts-tests.yml"

#: Taille d'une page du listing (l'API des runs rend 100 runs par page).
PER_PAGE = 100

#: Bornes de pagination. Le listing est lu jusqu'a couvrir la fenetre, ou
#: jusqu'a cette borne : au-dela, on n'a pas mesure la fenetre, donc on lit
#: les check-runs comme avant.
PAGES_MAX = 3

#: Motif d'ecart : le check n'existe pas sur ce commit.
ECART_ABSENT = "check-absent"

#: Motif d'ecart : le run a ete annule -- de l'infrastructure, pas du code.
ECART_ANNULE = "infra(cancelled)"


class RunResult(Protocol):
    """Ce que le runner rend : un code de retour et une sortie."""

    returncode: int
    stdout: str
    stderr: str


class RunnerLike(Protocol):
    """Contrat d'execution : un sous-processus capture."""

    def run(self, cmd: list[str], env: dict[str, str] | None = None) -> RunResult: ...


def _page(
    runner: RunnerLike, gh_env: dict[str, str], workflow: str, page: int
) -> list[dict] | None:
    """Une page de runs, ou None si la lecture est impossible."""
    result = runner.run(
        [
            "gh", "api",
            f"repos/{REPO}/actions/workflows/{workflow}/runs"
            f"?branch=main&per_page={PER_PAGE}&page={page}",
            "--jq",
            ".workflow_runs[] | {sha: .head_sha, conclusion, status} | tojson",
        ],
        env=gh_env,
    )
    if result.returncode != 0:
        return None
    sortie = result.stdout
    if not isinstance(sortie, str):
        # Un runner qui ne rend pas une chaine ne rend pas un listing.
        return None
    lignes = []
    for ligne in sortie.splitlines():
        if not ligne.strip():
            continue
        try:
            row = json.loads(ligne)
        except ValueError:
            # Une ligne illisible invalide la page : mieux vaut un listing
            # incomplet qu'un listing faux.
            return None
        if not isinstance(row, dict):
            # Une ligne qui n'est pas un objet n'est pas un run : la page
            # est invalide (meme conclusion que plus haut).
            return None
        lignes.append(row)
    return lignes


def listing(
    runner: RunnerLike, gh_env: dict[str, str], shas: list[str],
    *, workflow: str = WORKFLOW, pages_max: int = PAGES_MAX,
) -> tuple[dict[str, list[dict]], int]:
    """Les runs du workflow, groupes par commit, et la couverture obtenue.

    Rend ``(runs_par_sha, couvert_jusqua)`` :

    - ``runs_par_sha[sha]`` : les runs du workflow pour ce commit ;
    - ``couvert_jusqua`` : l'index, dans ``shas``, du plus ancien commit
      atteint par le listing, ou ``-1`` si le listing n'a atteint aucun
      commit de la fenetre.

    Un index de commit est COUVERT quand il est ``<= couvert_jusqua`` : le
    listing passe devant lui, donc son absence du listing est un fait.

    Une lecture impossible rend ``({}, -1)`` : l'appelant lit alors les
    check-runs de chaque commit, comme avant.
    """
    position = {sha: index for index, sha in enumerate(shas)}
    runs: dict[str, list[dict]] = {}
    couvert = -1
    for page in range(1, pages_max + 1):
        lignes = _page(runner, gh_env, workflow, page)
        if lignes is None:
            return {}, -1
        if not lignes:
            break
        dans_la_fenetre = False
        for run in lignes:
            sha = run.get("sha")
            if not sha:
                continue
            runs.setdefault(sha, []).append(run)
            index = position.get(sha)
            if index is not None:
                dans_la_fenetre = True
                if index > couvert:
                    couvert = index
        if couvert >= len(shas) - 1:
            # La fenetre entiere est couverte : inutile de lire la suite.
            break
        if not dans_la_fenetre:
            # Le listing est passe devant la fenetre : il n'y a plus rien a
            # y lire, et les commits plus anciens ne sont pas couverts.
            break
    return runs, couvert


def ecart(
    sha: str, index: int, runs: dict[str, list[dict]], couvert: int
) -> str | None:
    """Le motif d'ecart de ce commit, ou None s'il faut lire ses check-runs.

    - ``check-absent`` : le commit est couvert et n'a AUCUN run -- le check
      n'existe pas, la lecture de ses check-runs ne rendrait rien ;
    - ``infra(cancelled)`` : tous les runs du commit sont ANNULES. Un run
      annule de ce workflow n'a aucun job (mesure du 31/12 : 60 runs annules
      lus sur 265, tous sans job) : il n'y a donc aucune jambe a lire. La
      garde : si un des runs porte une conclusion de CODE, le commit n'est
      PAS ecarte -- un run annule peut avoir eu une jambe rouge, et
      l'ecarter sans lire serait un fail-OPEN ;
    - None : il faut lire les check-runs (run en cours, run vert, run rouge,
      ou commit que le listing n'a pas atteint).
    """
    if index > couvert:
        return None
    mes_runs = runs.get(sha) or []
    if not mes_runs:
        return ECART_ABSENT
    conclusions = {str(run.get("conclusion") or "").lower() for run in mes_runs}
    if conclusions == {"cancelled"}:
        return ECART_ANNULE
    return None
