"""Tests de la mesure d'identite sur `main` (#31403, critere 2).

Le produit n'est pas son verificateur : la part attendue d'un depot temoin se
compte ici a la main, commit par commit. Le temoin vise le faux zero du 29/12
sur #31403 -- un auteur au nom affiche, a l'adresse du compte partage, doit
etre compte ; sans ancrage, un zero mesure ne rend jamais TENU.
"""

from __future__ import annotations

import importlib.util
import json
import os
import shutil
import subprocess
import sys
from datetime import datetime, timedelta, timezone
from pathlib import Path

import pytest

MODULE_PATH = Path(__file__).resolve().parents[1] / "ci" / "lane_identity_share.py"

ADRESSE_PARTAGE = "compte-partage@example.invalid"
ADRESSE_SIEGE = "siege@example.invalid"
ADRESSE_APP = "app@example.invalid"
ADRESSE_TIERS = "tiers@example.invalid"

LANE_MOI = "myia-po-2026:CoursIA"
LANE_EXEMPTEE = "myia-ai-01:CoursIA-2"
LANE_AUTRE = "myia-po-2028:CoursIA"

SIEGE = "myia-po-2025"
APP = "coursia-lane-po-2025[bot]"
LOGIN_BRUT = "jsboige"
NOM_AFFICHE = "Nom Affiché"

TAG_GRAIN = f"Grain: MED/tooling — lane {LANE_MOI} — prev: DEEP/notebook-python #36103"
FENETRE = ("--since", "2026-01-01T00:00:00Z")


def _load_module():
    spec = importlib.util.spec_from_file_location("lane_identity_share", MODULE_PATH)
    module = importlib.util.module_from_spec(spec)
    assert spec.loader is not None
    # Un module charge par chemin doit etre inscrit dans `sys.modules` : la
    # classe `Commit` est une dataclass a annotations differees, et leur
    # resolution lit le dictionnaire du module inscrit.
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


organ = _load_module()


# --- fonctions pures ------------------------------------------------------------


def test_lanes_of_lit_le_trailer_et_dedoublonne():
    message = (
        "feat: un\n\n"
        f"Lane: {LANE_MOI}\n"
        f"Lane: {LANE_MOI}\n"
        "Co-Authored-By: Claude Code <noreply@anthropic.com>\n"
    )
    assert organ.lanes_of(message) == (LANE_MOI,)


def test_lanes_of_garde_plusieurs_lanes_dans_l_ordre():
    message = f"feat: un\n\nLane: {LANE_EXEMPTEE}\nLane: {LANE_MOI}\n"
    assert organ.lanes_of(message) == (LANE_EXEMPTEE, LANE_MOI)


def test_lanes_of_lit_le_tag_grain_et_rien_sans_marqueur():
    assert organ.lanes_of(TAG_GRAIN + "\n\nSuite du corps.\n") == (LANE_MOI,)
    assert organ.lanes_of("fix: sans marqueur\n\nUn corps ordinaire.\n") == ()


def test_classify_author_compte_de_siege_et_app_de_siege():
    flotte = organ.fleet_logins()
    assert organ.classify_author(SIEGE, ADRESSE_SIEGE, flotte, set()) == "IDENTITE-LANE"
    assert organ.classify_author(APP, ADRESSE_APP, flotte, set()) == "IDENTITE-LANE"


def test_classify_author_reconnait_le_login_brut_sans_ancrage():
    flotte = organ.fleet_logins()
    classe = organ.classify_author(LOGIN_BRUT, ADRESSE_PARTAGE, flotte, set())
    assert classe == "SHARED-LOGIN"


def test_classify_author_reconnait_le_nom_affiche_a_l_adresse_ancree():
    """Le temoin du 29/12 : le nom affiche a change, l'adresse du compte non."""
    classe = organ.classify_author(
        NOM_AFFICHE, ADRESSE_PARTAGE, organ.fleet_logins(), {ADRESSE_PARTAGE}
    )
    assert classe == "SHARED-LOGIN"


def test_classify_author_reconnait_un_nom_declare():
    classe = organ.classify_author(
        NOM_AFFICHE,
        ADRESSE_TIERS,
        organ.fleet_logins(),
        set(),
        frozenset({NOM_AFFICHE.lower()}),
    )
    assert classe == "SHARED-LOGIN"


def test_classify_author_ne_suppose_rien_sur_un_tiers():
    """Sans ancrage, un nom affiche inconnu n'est attribue a personne."""
    flotte = organ.fleet_logins()
    assert organ.classify_author(NOM_AFFICHE, ADRESSE_PARTAGE, flotte, set()) == "AUTRE"
    assert organ.classify_author("tiers", ADRESSE_TIERS, flotte, set()) == "AUTRE"


def test_exempt_reason_cite_la_decision_de_chaque_classe():
    assert organ.exempt_reason(LANE_EXEMPTEE) is not None
    assert "#19308" in organ.exempt_reason(LANE_EXEMPTEE)
    assert "#17713" in organ.exempt_reason("mcode-cloud-12:CoursIA")
    assert "#17713" in organ.exempt_reason("astra:CoursIA")
    assert organ.exempt_reason(LANE_MOI) is None


def _commit(auteur: str, adresse: str, *lanes: str, sha: str = "0" * 40):
    return organ.Commit(
        sha=sha,
        date="2026-12-24T12:00:00+00:00",
        auteur=auteur,
        adresse=adresse,
        lanes=lanes,
    )


def _mesurer(commits, **kwargs):
    kwargs.setdefault("fleet", organ.fleet_logins())
    kwargs.setdefault("anchors", set())
    return organ.measure(commits, **kwargs)


def test_measure_un_commit_multi_lanes_reste_en_base_si_une_lane_est_mesuree():
    """Fail-closed : une lane exemtee n'exempte pas la lane mesuree qui la cotoie."""
    rapport = _mesurer(
        [_commit(NOM_AFFICHE, ADRESSE_PARTAGE, LANE_EXEMPTEE, LANE_AUTRE)],
        anchors={ADRESSE_PARTAGE},
    )
    assert rapport["base_mesuree"] == 1
    assert rapport["commits_toutes_lanes_exemptees"] == 0
    assert rapport["classes"]["SHARED-LOGIN"] == 1
    # Une lane exemtee plus une lane mesuree : le commit ne compte qu'une fois.
    assert rapport["commits_multi_lanes"] == 0
    assert [ligne["lane"] for ligne in rapport["lanes"]] == [LANE_AUTRE]


def test_measure_compte_multi_lanes_seulement_pour_les_lanes_mesurees():
    rapport = _mesurer(
        [_commit(SIEGE, ADRESSE_SIEGE, LANE_EXEMPTEE, LANE_MOI, LANE_AUTRE)]
    )
    assert rapport["commits_multi_lanes"] == 1
    assert {ligne["lane"] for ligne in rapport["lanes"]} == {LANE_MOI, LANE_AUTRE}


def test_measure_sort_les_commits_dont_toutes_les_lanes_sont_exemptees():
    commits = [
        _commit(NOM_AFFICHE, ADRESSE_PARTAGE, LANE_EXEMPTEE),
        _commit(NOM_AFFICHE, ADRESSE_PARTAGE, "mcode-cloud-12:CoursIA", sha="1" * 40),
        _commit(NOM_AFFICHE, ADRESSE_PARTAGE, "astra:CoursIA", sha="2" * 40),
    ]
    rapport = _mesurer(commits)
    assert rapport["commits_de_lane"] == 3
    assert rapport["commits_toutes_lanes_exemptees"] == 3
    assert rapport["base_mesuree"] == 0
    assert rapport["verdict"] == "INCONNU"


def _population(partages: int, identites: int, autres: int):
    commits = [
        _commit(LOGIN_BRUT, ADRESSE_PARTAGE, LANE_MOI, sha=f"a{i:039d}")
        for i in range(partages)
    ]
    commits += [
        _commit(SIEGE, ADRESSE_SIEGE, LANE_MOI, sha=f"b{i:039d}")
        for i in range(identites)
    ]
    commits += [
        _commit("tiers", ADRESSE_TIERS, LANE_MOI, sha=f"c{i:039d}")
        for i in range(autres)
    ]
    return commits


def test_measure_verdict_sous_le_seuil():
    rapport = _mesurer(_population(9, 91, 0))
    assert rapport["part_login_partage"] == pytest.approx(9.0)
    assert rapport["verdict"] == "TENU"


def test_measure_verdict_au_seuil_exact():
    """Le critere est « moins de 10 % » : 10,0 % est NON-TENU, 9,9 % est TENU."""
    assert _mesurer(_population(10, 90, 0))["verdict"] == "NON-TENU"
    assert _mesurer(_population(99, 901, 0))["verdict"] == "TENU"


def test_measure_inconnu_quand_un_seul_auteur_non_identifie_atteint_le_seuil():
    """9,9 % mesures : un seul auteur non identifie suffit a atteindre 10,0 %."""
    rapport = _mesurer(_population(99, 900, 1))
    assert rapport["part_login_partage"] == pytest.approx(9.9)
    assert rapport["part_hors_identite_de_lane"] == pytest.approx(10.0)
    assert rapport["verdict"] == "INCONNU"


def test_measure_inconnu_quand_les_auteurs_non_identifies_peuvent_basculer():
    """9 % mesures, 5 % non identifies : la part est entre 9 et 14 %."""
    rapport = _mesurer(_population(9, 86, 5))
    assert rapport["verdict"] == "INCONNU"
    assert rapport["part_login_partage"] == pytest.approx(9.0)
    assert rapport["part_hors_identite_de_lane"] == pytest.approx(14.0)
    assert rapport["raisons"]


def test_measure_conclut_quand_les_deux_bornes_depasse_le_seuil():
    """12 % mesures, 20 % non identifies : NON-TENU quelle que soit leur nature."""
    rapport = _mesurer(_population(12, 68, 20))
    assert rapport["verdict"] == "NON-TENU"
    assert rapport["autres_auteurs"] == {"tiers": 20}


def test_measure_un_zero_sans_ancrage_n_est_jamais_tenu():
    """Le faux zero du 29/12 : le nom affiche a change, la part mesuree tombe a 0."""
    commits = [
        _commit(NOM_AFFICHE, ADRESSE_PARTAGE, LANE_MOI, sha=f"d{i:039d}")
        for i in range(40)
    ]
    commits += [
        _commit(SIEGE, ADRESSE_SIEGE, LANE_MOI, sha=f"e{i:039d}") for i in range(60)
    ]
    rapport = _mesurer(commits)
    assert rapport["part_login_partage"] == 0.0
    assert rapport["verdict"] == "INCONNU"
    assert any("ancrage" in raison for raison in rapport["raisons"])


def test_measure_compte_un_commit_multi_lanes_dans_chaque_lane_mesuree():
    commits = [
        _commit(SIEGE, ADRESSE_SIEGE, LANE_MOI, LANE_AUTRE, sha="1" * 40),
        _commit(LOGIN_BRUT, ADRESSE_PARTAGE, LANE_MOI, sha="2" * 40),
    ]
    rapport = _mesurer(commits)
    lignes = {ligne["lane"]: ligne for ligne in rapport["lanes"]}
    assert lignes[LANE_MOI]["commits"] == 2
    assert lignes[LANE_MOI]["login_partage"] == 1
    assert lignes[LANE_AUTRE]["commits"] == 1
    assert lignes[LANE_AUTRE]["part"] == 0.0


# --- depot temoin, bati commit par commit ----------------------------------------


class Depot:
    """Un depot git temoin dans un dossier temporaire, sans configuration globale."""

    def __init__(self, root: Path):
        self.root = root
        self.config_global = root.parent / "gitconfig-vide"
        self.config_global.write_text("", encoding="utf-8")
        self.nb_commits = 0
        root.mkdir(parents=True)
        self._git("init", "-q")
        self._git("symbolic-ref", "HEAD", "refs/heads/main")

    def _git(self, *args: str, env: dict[str, str] | None = None) -> str:
        proc = subprocess.run(
            ["git", "-C", str(self.root), "-c", "commit.gpgsign=false", *args],
            capture_output=True,
            check=False,
            encoding="utf-8",
            env={
                **os.environ,
                "GIT_CONFIG_GLOBAL": str(self.config_global),
                "GIT_CONFIG_NOSYSTEM": "1",
                **(env or {}),
            },
        )
        assert proc.returncode == 0, f"git {' '.join(args)} : {proc.stderr}"
        return proc.stdout

    def commit(self, auteur: str, adresse: str, *lignes: str) -> None:
        self.nb_commits += 1
        date = datetime(2026, 12, 24, 12, 0, tzinfo=timezone.utc)
        date += timedelta(minutes=self.nb_commits)
        (self.root / f"f{self.nb_commits}.txt").write_text(
            str(self.nb_commits), encoding="utf-8"
        )
        self._git("add", ".")
        self._git(
            "-c",
            f"user.name={auteur}",
            "-c",
            f"user.email={adresse}",
            "commit",
            "-q",
            "-m",
            "\n".join(lignes),
            env={
                "GIT_AUTHOR_DATE": date.isoformat(),
                "GIT_COMMITTER_DATE": date.isoformat(),
            },
        )


def _depot_temoin(root: Path, avec_ancrage: bool = True) -> Depot:
    """Un depot de treize commits (douze sans ancrage), un par cas d'auteur.

    Base mesuree avec ancrage : 11 commits -- 6 identites de lane, 4 comptes
    partages, 1 auteur non identifie. Hors base : un commit de lane exempee
    (n. 6) et un commit sans marqueur (n. 8).
    """
    depot = Depot(root / "depot")
    depot.commit(SIEGE, ADRESSE_SIEGE, "feat: un", "", f"Lane: {LANE_MOI}")          # 1
    depot.commit(APP, ADRESSE_APP, "feat: deux", "", f"Lane: {LANE_MOI}")            # 2
    if avec_ancrage:                                                                  # 3
        depot.commit(LOGIN_BRUT, ADRESSE_PARTAGE, "feat: trois", "", f"Lane: {LANE_MOI}")
    depot.commit(NOM_AFFICHE, ADRESSE_PARTAGE, "feat: quatre", "", f"Lane: {LANE_MOI}")    # 4
    depot.commit("tiers", ADRESSE_TIERS, "feat: cinq", "", f"Lane: {LANE_MOI}")      # 5
    depot.commit(NOM_AFFICHE, ADRESSE_PARTAGE, "feat: six", "", f"Lane: {LANE_EXEMPTEE}")  # 6
    depot.commit(                                                                       # 7
        NOM_AFFICHE,
        ADRESSE_PARTAGE,
        "feat: sept",
        "",
        f"Lane: {LANE_EXEMPTEE}",
        f"Lane: {LANE_AUTRE}",
    )
    depot.commit(NOM_AFFICHE, ADRESSE_PARTAGE, "chore: huit")                            # 8
    depot.commit(SIEGE, ADRESSE_SIEGE, "feat: neuf", "", f"Lane: {LANE_MOI}")        # 9
    depot.commit(SIEGE, ADRESSE_SIEGE, "feat: dix", "", TAG_GRAIN)                   # 10
    depot.commit(APP, ADRESSE_APP, "feat: onze", "", f"Lane: {LANE_AUTRE}")          # 11
    depot.commit(NOM_AFFICHE, ADRESSE_PARTAGE, "feat: douze", "", TAG_GRAIN)         # 12
    depot.commit(SIEGE, ADRESSE_SIEGE, "feat: treize", "", f"Lane: {LANE_AUTRE}")    # 13
    return depot


@pytest.fixture
def depot_temoin(tmp_path: Path) -> Depot:
    if shutil.which("git") is None:
        pytest.skip("git absent : le depot temoin ne peut pas etre bati")
    return _depot_temoin(tmp_path)


def _lancer(depot: Depot, capsys, *arguments: str) -> tuple[int, dict]:
    code = organ.main(
        ["--repo", str(depot.root), "--rev", "main", "--json", *arguments]
    )
    return code, json.loads(capsys.readouterr().out)


def test_depot_temoin_compte_la_part_attendue(depot_temoin, capsys):
    code, rapport = _lancer(depot_temoin, capsys, *FENETRE)
    assert rapport["commits_lus"] == 13
    assert rapport["commits_de_lane"] == 12
    assert rapport["commits_toutes_lanes_exemptees"] == 1
    # Le commit 7 est signe d'une lane exemtee et d'une lane mesuree : une seule.
    assert rapport["commits_multi_lanes"] == 0
    assert rapport["base_mesuree"] == 11
    assert rapport["classes"] == {
        "IDENTITE-LANE": 6,
        "SHARED-LOGIN": 4,
        "AUTRE": 1,
    }
    assert rapport["part_login_partage"] == pytest.approx(100.0 * 4 / 11)
    assert rapport["tous_commits_sous_login_partage"] == 6
    assert rapport["ancrage"] == {"commits": 1, "adresses": 1}
    assert rapport["autres_auteurs"] == {"tiers": 1}
    assert rapport["verdict"] == "NON-TENU"
    assert code == 1


def test_depot_temoin_par_lane(depot_temoin, capsys):
    _, rapport = _lancer(depot_temoin, capsys, *FENETRE)
    lignes = {ligne["lane"]: ligne for ligne in rapport["lanes"]}
    assert set(lignes) == {LANE_MOI, LANE_AUTRE}
    assert lignes[LANE_MOI]["commits"] == 8
    assert lignes[LANE_MOI]["login_partage"] == 3
    assert lignes[LANE_AUTRE]["commits"] == 3
    assert lignes[LANE_AUTRE]["login_partage"] == 1


def test_depot_temoin_seuil_releve_rend_tenu(depot_temoin, capsys):
    code, rapport = _lancer(depot_temoin, capsys, *FENETRE, "--threshold", "50")
    assert rapport["verdict"] == "TENU"
    assert code == 0


def test_depot_temoin_seuil_dans_l_intervalle_rend_inconnu(depot_temoin, capsys):
    """Part entre 36,4 % (mesuree) et 45,5 % (avec l'auteur non identifie)."""
    code, rapport = _lancer(depot_temoin, capsys, *FENETRE, "--threshold", "40")
    assert rapport["verdict"] == "INCONNU"
    assert code == 2


def test_depot_sans_ancrage_un_zero_mesure_n_est_pas_un_verdict(tmp_path, capsys):
    if shutil.which("git") is None:
        pytest.skip("git absent : le depot temoin ne peut pas etre bati")
    depot = _depot_temoin(tmp_path, avec_ancrage=False)
    code, rapport = _lancer(depot, capsys, *FENETRE)
    assert rapport["ancrage"] == {"commits": 0, "adresses": 0}
    assert rapport["base_mesuree"] == 10
    assert rapport["classes"]["SHARED-LOGIN"] == 0
    assert rapport["part_login_partage"] == 0.0
    assert rapport["verdict"] == "INCONNU"
    assert code == 2


def test_depot_sans_ancrage_un_nom_declare_rend_la_mesure_conclusive(tmp_path, capsys):
    if shutil.which("git") is None:
        pytest.skip("git absent : le depot temoin ne peut pas etre bati")
    depot = _depot_temoin(tmp_path, avec_ancrage=False)
    code, rapport = _lancer(depot, capsys, *FENETRE, "--shared-name", NOM_AFFICHE)
    assert rapport["ancrage"]["adresses"] == 0
    assert rapport["classes"]["SHARED-LOGIN"] == 3
    assert rapport["verdict"] == "NON-TENU"
    assert code == 1


def test_depot_last_mesure_les_n_derniers_commits(depot_temoin, capsys):
    code, rapport = _lancer(depot_temoin, capsys, "--last", "2")
    assert rapport["commits_lus"] == 2
    assert rapport["base_mesuree"] == 2
    assert rapport["classes"]["SHARED-LOGIN"] == 1
    assert code == 1


def test_depot_fenetre_sans_commit_rend_inconnu(depot_temoin, capsys):
    code, rapport = _lancer(depot_temoin, capsys, "--since", "2027-01-01T00:00:00Z")
    assert rapport["commits_lus"] == 0
    assert rapport["verdict"] == "INCONNU"
    assert code == 2


def test_depot_fenetre_au_dela_des_dates_coupe_les_commits(depot_temoin, capsys):
    """Les dates portent sur le commit : seuls les commits 1 et 2 sont avant 12:03."""
    _, rapport = _lancer(
        depot_temoin,
        capsys,
        "--since",
        "2026-12-24T12:00:00Z",
        "--until",
        "2026-12-24T12:02:59Z",
    )
    assert rapport["commits_lus"] == 2
    assert rapport["base_mesuree"] == 2
    assert rapport["classes"] == {"IDENTITE-LANE": 2, "SHARED-LOGIN": 0, "AUTRE": 0}
    assert rapport["verdict"] == "TENU"


def test_depot_revision_inconnue_rend_inconnu(depot_temoin, capsys):
    code = organ.main(
        [
            "--repo",
            str(depot_temoin.root),
            "--rev",
            "branche-inexistante",
            "--json",
            *FENETRE,
        ]
    )
    rapport = json.loads(capsys.readouterr().out)
    assert rapport["verdict"] == "INCONNU"
    assert rapport["raisons"]
    assert code == 2


def test_depot_sortie_texte_nomme_les_classes_sans_adresse(depot_temoin, capsys):
    organ.main(["--repo", str(depot_temoin.root), "--rev", "main", *FENETRE])
    sortie = capsys.readouterr().out
    assert "Verdict : NON-TENU" in sortie
    assert "@" not in sortie
    assert "tiers 1" in sortie
    assert f"{LANE_MOI}" in sortie


def test_depot_json_est_en_ascii_brut(depot_temoin, capsys):
    organ.main(["--repo", str(depot_temoin.root), "--rev", "main", "--json", *FENETRE])
    sortie = capsys.readouterr().out
    assert sortie.isascii()
    rapport = json.loads(sortie)
    head = subprocess.run(
        ["git", "-C", str(depot_temoin.root), "rev-parse", "main"],
        capture_output=True,
        check=False,
        encoding="utf-8",
    )
    assert rapport["rev_resolu"] == head.stdout.strip()


def test_cli_last_et_since_s_excluent():
    with pytest.raises(SystemExit) as excinfo:
        organ.main(["--repo", ".", "--last", "3", *FENETRE])
    assert excinfo.value.code == 2


def test_cli_since_est_requis_sans_last():
    with pytest.raises(SystemExit) as excinfo:
        organ.main(["--repo", "."])
    assert excinfo.value.code == 2


def test_cli_until_sans_since_est_refuse():
    with pytest.raises(SystemExit) as excinfo:
        organ.main(["--repo", ".", "--until", "2026-12-31T00:00:00Z"])
    assert excinfo.value.code == 2
