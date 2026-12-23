"""Tests de ``coordination/check_hidden_prs.py`` : PR invisibles au jeton courant.

Aucun reseau, aucun vrai depot : ``run`` (git) et ``fetch`` (API) sont injectes.
Les cas reproduisent les faits mesures le 2026-12-22 sur les 34 PR invisibles
du depot : copie de branche ayant recu des commits, sonde de CI fermee non
fusionnee, PR soeur ouverte, tete absente du clone, tete deja dans main.
"""
from __future__ import annotations

import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from coordination import check_hidden_prs as chp

pytestmark = pytest.mark.usefixtures("forbid_shell_escape")


def _proc(rc: int = 0, out: str = "", err: str = "") -> subprocess.CompletedProcess:
    return subprocess.CompletedProcess(args=["git"], returncode=rc, stdout=out, stderr=err)


def _pr(numero: int, branche: str, sha: str = "f" * 40, state: str = "open",
        merged_at: str | None = None, titre: str = "feat(x): sujet") -> dict:
    return {"number": numero, "head": {"ref": branche, "sha": sha}, "state": state,
            "merged_at": merged_at, "title": titre, "user": {"login": "coursia-lane[bot]"}}


class FauxGit:
    """Repond aux lectures git par motif ; tout appel inconnu est un echec."""

    def __init__(self, refs: dict[int, str] | None = None,
                 points_at: dict[str, list[str]] | None = None,
                 contains: dict[str, list[str]] | None = None,
                 absents: set[str] | None = None,
                 ancetres_main: set[str] | None = None,
                 base_absente: bool = False):
        self.refs = refs or {}
        self.points_at = points_at or {}
        self.contains = contains or {}
        self.absents = absents or set()
        self.ancetres_main = ancetres_main or set()
        self.base_absente = base_absente
        self.appels: list[list[str]] = []

    def __call__(self, argv: list[str], *args, **kwargs) -> subprocess.CompletedProcess:
        self.appels.append(list(argv))
        if argv[:3] == ["git", "ls-remote", "origin"]:
            out = "".join(f"{sha}\trefs/pull/{n}/head\n" for n, sha in self.refs.items())
            out += f"{'a' * 40}\trefs/pull/99999/merge\n"   # fantome de fusion : ignore
            return _proc(0, out)
        if argv[:3] == ["git", "cat-file", "-e"]:
            cible = argv[3].split("^")[0]
            if cible == "origin/main":
                return _proc(128, err="base absente") if self.base_absente else _proc(0)
            return _proc(128, err="Not a valid object name") if cible in self.absents else _proc(0)
        if argv[:3] == ["git", "merge-base", "--is-ancestor"]:
            sha = argv[3]
            if self.base_absente or sha in self.absents:
                return _proc(128, err="fatal: Not a valid object name")
            return _proc(0 if sha in self.ancetres_main else 1)
        if argv[:2] == ["git", "for-each-ref"]:
            motif = argv[2]
            if motif.startswith("--points-at="):
                return _proc(0, "".join(f"refs/remotes/origin/{b}\n"
                                        for b in self.points_at.get(motif[12:], [])))
            if motif.startswith("--contains="):
                sha = motif[11:]
                if sha in self.absents:
                    return _proc(129, err="error: malformed object name")
                return _proc(0, "".join(f"refs/remotes/origin/{b}\n"
                                        for b in self.contains.get(sha, [])))
        raise AssertionError(f"appel git non simule : {argv}")


def _fetch_de(pages: dict[int, list[dict]]):
    def fetch(url: str):
        page = int(url.rsplit("page=", 1)[1])
        return pages.get(page, [])
    return fetch


SHA_A = "a" * 40
SHA_B = "b" * 40
SHA_C = "c" * 40


def test_lire_refs_pull_ignore_merge_et_lignes_sans_tab():
    git = FauxGit(refs={101: SHA_A, 102: SHA_B})
    refs = chp.lire_refs_pull(run=git)
    assert refs == {101: SHA_A, 102: SHA_B}      # la ref /merge n'entre pas


def test_lire_refs_pull_echec_git_est_une_lecture_incomplete():
    def run(argv, *a, **k):
        return _proc(128, err="could not read from remote")
    with pytest.raises(chp.LectureIncomplete):
        chp.lire_refs_pull(run=run)


def test_pagination_s_arrete_sur_page_courte_et_dedoublonne_par_numero():
    pages = {1: [_pr(n, f"feature/{n}") for n in range(1, 101)],
             2: [_pr(101, "feature/101")]}
    visibles = chp.lire_prs_visibles(fetch=_fetch_de(pages))
    assert len(visibles) == 101
    assert visibles[101]["branche"] == "feature/101"
    assert visibles[101]["merged_at"] is None


def test_pagination_tronquee_leve_au_lieu_de_rendre_une_liste_partielle():
    pages = {p: [_pr(p * 100 + i, "feature/x") for i in range(100)] for p in (1, 2, 3)}
    with pytest.raises(chp.LectureIncomplete):
        chp.lire_prs_visibles(pages_max=2, fetch=_fetch_de(pages))


def test_replacante_sur_copie_de_branche_ayant_recu_des_commits():
    """#32551 : tete differente, branche repub/ qui contient la tete, PR ouverte."""
    git = FauxGit(refs={32551: SHA_A},
                  points_at={SHA_A: ["feature/32049-qbf-strategy-followup"]},
                  contains={SHA_A: ["feature/32049-qbf-strategy-followup",
                                    "repub/32551", "repub/32905-app"]})
    visibles = {p["number"]: p for p in (
        chp.lire_prs_visibles(fetch=_fetch_de({1: [
            _pr(32905, "repub/32551", SHA_B, state="closed"),
            _pr(33351, "repub/32905-app", SHA_C, state="open"),
        ]})).values())}
    rapport = chp.analyser(git.refs, visibles, run=git)
    (entree,) = rapport["invisibles"]
    assert entree["branches"] == ["feature/32049-qbf-strategy-followup"]
    assert [r["number"] for r in entree["remplacantes"]] == [33351]
    assert entree["candidates_rejetees"][0]["number"] == 32905
    assert "fermee sans fusion" in entree["candidates_rejetees"][0]["motif"]
    assert rapport["sans_remplacante"] == []
    assert rapport["verdict"] == "PROPRE"


def test_sonde_de_ci_fermee_n_est_pas_une_remplacante():
    """#32685 : seule couverture = #32773, sonde d'existence de la CI fermee."""
    git = FauxGit(refs={32685: SHA_A},
                  points_at={SHA_A: ["feature/reprise-pool-refresh-20261217"]},
                  contains={SHA_A: ["feature/reprise-pool-refresh-20261217",
                                    "probe/jsboige-ci-20261218"]})
    visibles = chp.lire_prs_visibles(fetch=_fetch_de({1: [
        _pr(32773, "probe/jsboige-ci-20261218", SHA_B, state="closed",
            titre="chore(probe): CI existence probe (jsboige)")]}))
    rapport = chp.analyser(git.refs, visibles, run=git)
    (entree,) = rapport["invisibles"]
    assert entree["remplacantes"] == []
    assert entree["candidates_rejetees"][0]["motif"].startswith("sonde de CI")
    assert entree["sans_remplacante"] is True
    assert rapport["verdict"] == "SANS_REMPLACANTE"


def test_sonde_de_ci_meme_ouverte_n_est_pas_une_remplacante():
    git = FauxGit(refs={32685: SHA_A}, contains={SHA_A: ["probe/x"]})
    visibles = chp.lire_prs_visibles(fetch=_fetch_de({1: [
        _pr(40000, "probe/x", SHA_A, state="open",
            titre="chore(probe): CI existence probe")]}))
    rapport = chp.analyser(git.refs, visibles, run=git)
    assert rapport["sans_remplacante"] == [32685]


def test_pr_visible_sur_la_branche_d_origine_sans_autre_copie():
    """La branche d'origine porte elle-meme une PR visible : c'est la preuve."""
    git = FauxGit(refs={32534: SHA_A}, points_at={SHA_A: ["feature/30836-ict19b"]},
                  contains={SHA_A: ["feature/30836-ict19b", "repub/32534-20261218"]})
    visibles = chp.lire_prs_visibles(fetch=_fetch_de({1: [
        _pr(32908, "repub/32534-20261218", SHA_B, state="closed",
            merged_at="2026-12-20T01:12:00Z")]}))
    rapport = chp.analyser(git.refs, visibles, run=git)
    (entree,) = rapport["invisibles"]
    assert [r["number"] for r in entree["remplacantes"]] == [32908]
    assert entree["remplacantes"][0]["preuve"] == "branche repub/32534-20261218 contient la tete"


def test_meme_tete_est_la_preuve_la_plus_courte():
    git = FauxGit(refs={33089: SHA_A}, contains={SHA_A: ["feature/lean-48-morph-app"]})
    visibles = chp.lire_prs_visibles(fetch=_fetch_de({1: [
        _pr(33854, "feature/lean-48-morph-app", SHA_A)]}))
    rapport = chp.analyser(git.refs, visibles, run=git)
    assert rapport["invisibles"][0]["remplacantes"][0]["preuve"] == "meme tete"


def test_tete_absente_du_clone_est_un_angle_mort_declare_pas_une_panne():
    """#33089 avant fetch : aucune ascendance mesurable, mais la PR reste listee."""
    git = FauxGit(refs={33833: SHA_C}, absents={SHA_C},
                  points_at={SHA_C: ["docs/32134-pilot-epoch-20261222"]})
    rapport = chp.analyser(git.refs, {}, run=git)
    (entree,) = rapport["invisibles"]
    assert entree["tete_presente"] is False
    assert entree["branches"] == ["docs/32134-pilot-epoch-20261222"]
    assert entree["branches_contenant"] == []
    assert "ascendance non mesuree" in entree["note"]
    assert entree["sans_remplacante"] is True


def test_tete_deja_dans_main_est_livree_pas_a_rouvrir():
    git = FauxGit(refs={33788: SHA_B}, ancetres_main={SHA_B})
    rapport = chp.analyser(git.refs, {}, run=git)
    (entree,) = rapport["invisibles"]
    assert entree["livree"] is True
    assert entree["sans_remplacante"] is False
    assert rapport["verdict"] == "PROPRE"
    assert "LIVREE" in chp.rendre_texte(rapport)


def test_base_absente_du_clone_est_une_lecture_incomplete_pas_un_angle_mort():
    git = FauxGit(refs={33788: SHA_B}, base_absente=True)
    with pytest.raises(chp.LectureIncomplete):
        chp.analyser(git.refs, {}, run=git)


def test_aucune_invisible_quand_les_deux_surfaces_se_rejoignent():
    git = FauxGit(refs={101: SHA_A})
    visibles = chp.lire_prs_visibles(fetch=_fetch_de({1: [_pr(101, "feature/101", SHA_A)]}))
    rapport = chp.analyser(git.refs, visibles, run=git)
    assert rapport["nb_invisibles"] == 0
    assert rapport["verdict"] == "PROPRE"


def test_main_sortie_1_quand_une_invisible_n_a_pas_de_remplacante(capsys):
    git = FauxGit(refs={33044: SHA_A}, points_at={SHA_A: ["feature/31418-constructeur"]},
                  contains={SHA_A: ["feature/31418-constructeur"]})
    rc = chp.main(["--json"], run=git, fetch=_fetch_de({1: []}))
    assert rc == 1
    assert '"sans_remplacante": [\n    33044' in capsys.readouterr().out


def test_main_sortie_0_quand_tout_est_couvert(capsys):
    git = FauxGit(refs={101: SHA_A})
    rc = chp.main([], run=git, fetch=_fetch_de({1: [_pr(101, "feature/101", SHA_A)]}))
    assert rc == 0
    assert "VERDICT : PROPRE" in capsys.readouterr().out


def test_main_sortie_2_quand_l_api_est_injoignable(capsys):
    git = FauxGit(refs={101: SHA_A})

    def fetch(url: str):
        raise chp.LectureIncomplete("gh api a echoue (rc=1) : HTTP 403")

    rc = chp.main([], run=git, fetch=fetch)
    assert rc == 2
    assert "LECTURE INCOMPLETE" in capsys.readouterr().err


def test_main_fetch_avant_la_mesure(capsys):
    class GitAvecFetch(FauxGit):
        def __call__(self, argv, *args, **kwargs):
            if argv[:2] == ["git", "fetch"]:
                self.appels.append(list(argv))
                return _proc(0)
            return super().__call__(argv, *args, **kwargs)

    git = GitAvecFetch(refs={101: SHA_A})
    rc = chp.main(["--fetch"], run=git, fetch=_fetch_de({1: [_pr(101, "b", SHA_A)]}))
    assert rc == 0
    assert git.appels[0][:3] == ["git", "fetch", "--prune"]
