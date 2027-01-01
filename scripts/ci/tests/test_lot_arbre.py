"""L'arbre du lot et la recherche du coupable (#25510), sur un vrai depot git."""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import lot_arbre  # noqa: E402
import lot_reel  # noqa: E402

WORKFLOW = Path(__file__).resolve().parents[3] / ".github" / "workflows" / "scripts-tests.yml"
TEST_VALEUR = (
    "from pathlib import Path\n"
    "def test_valeur():\n"
    "    assert Path('valeur.txt').read_text().strip() == '1'\n"
)


def _git(depot: Path, *args: str) -> str:
    return lot_arbre.git(depot, *args)[1].strip()


def _commit(depot: Path, fichiers: dict[str, str], message: str) -> str:
    for chemin, texte in fichiers.items():
        cible = depot / chemin
        cible.parent.mkdir(parents=True, exist_ok=True)
        cible.write_bytes(texte.encode("utf-8"))
    _git(depot, "add", "--all")
    _git(depot, "commit", "--quiet", "-m", message)
    return _git(depot, "rev-parse", "HEAD")


def _pr(depot: Path, nom: str, fichiers: dict[str, str]) -> str:
    _git(depot, "checkout", "--quiet", "-b", nom, "main")
    tete = _commit(depot, fichiers, nom)
    _git(depot, "checkout", "--quiet", "main")
    return tete


@pytest.fixture()
def depot(tmp_path: Path) -> Path:
    racine = tmp_path / "depot"
    racine.mkdir()
    _git(racine, "init", "--quiet", "-b", "main")
    _git(racine, "config", "core.autocrlf", "false")
    _commit(racine, {"valeur.txt": "1\n", "tests/test_valeur.py": TEST_VALEUR}, "base")
    return racine


# --- l'arbre ---------------------------------------------------------------------


def test_un_commit_par_pr_a_un_seul_parent(depot: Path) -> None:
    un = _pr(depot, "un", {"un.txt": "1\n"})
    deux = _pr(depot, "deux", {"deux.txt": "2\n"})
    base = _git(depot, "rev-parse", "main")
    lot = lot_arbre.construire_lot(depot, base, [(1, un), (2, deux)])
    assert [p["pr"] for p in lot["prs"]] == [1, 2] and lot["conflits"] == []
    parents = _git(depot, "log", "--format=%P", f"{base}..{lot['bout']}").splitlines()
    assert [len(ligne.split()) for ligne in parents] == [1, 1]
    assert set(_git(depot, "ls-tree", "--name-only", lot["bout"]).split()) == {
        "un.txt", "deux.txt", "valeur.txt", "tests",
    }
    assert _git(depot, "status", "--porcelain") == ""


def test_une_pr_en_conflit_reste_dehors(depot: Path) -> None:
    un = _pr(depot, "un", {"valeur.txt": "un\n"})
    deux = _pr(depot, "deux", {"valeur.txt": "deux\n"})
    trois = _pr(depot, "trois", {"trois.txt": "3\n"})
    lot = lot_arbre.construire_lot(depot, "main", [(1, un), (2, deux), (3, trois)])
    assert [p["pr"] for p in lot["prs"]] == [1, 3] and lot["conflits"] == [2]


def test_le_lot_se_relit_quand_main_a_avance(depot: Path) -> None:
    un = _pr(depot, "un", {"un.txt": "1\n"})
    base = _git(depot, "rev-parse", "main")
    lot = lot_arbre.construire_lot(depot, base, [(1, un)])
    _commit(depot, {"apres.txt": "x\n"}, "main avance")
    relu = lot_arbre.lire_lot(depot, base="main", bout=lot["bout"])
    assert relu == {"base": base, "prs": lot["prs"]}


def test_un_commit_etranger_au_lot_est_refuse(depot: Path) -> None:
    base = _git(depot, "rev-parse", "main")
    _commit(depot, {"x.txt": "x\n"}, "pas une PR")
    with pytest.raises(lot_arbre.Illisible, match="hors lot"):
        lot_arbre.lire_lot(depot, base=base, bout="HEAD")


def test_composer_garde_les_seules_prs_demandees(depot: Path) -> None:
    prs = [(n, _pr(depot, f"pr{n}", {f"f{n}.txt": f"{n}\n"})) for n in (1, 2, 3)]
    lot = lot_arbre.construire_lot(depot, _git(depot, "rev-parse", "main"), prs)
    bout = lot_arbre.composer(depot, lot, [1, 3])
    noms = set(_git(depot, "ls-tree", "--name-only", bout).split())
    assert {"f1.txt", "f3.txt"} <= noms and "f2.txt" not in noms
    assert lot_arbre.composer(depot, lot, []) == lot["base"]


# --- le coupable -------------------------------------------------------------------


def _joueur(rouges_par_pr: dict[int, set[str]], main: set[str] = frozenset()):
    def jouer(prs: list[int], verifs: set[str]) -> set[str]:
        rouges = set(main).union(*(rouges_par_pr.get(n, set()) for n in prs))
        return rouges & verifs
    return jouer


def test_chaque_rouge_va_a_sa_pr() -> None:
    rapport = lot_arbre.attribuer(
        [1, 2, 3], {"t1", "t2", "t3"}, _joueur({1: {"t1"}, 3: {"t2", "t3"}})
    )
    assert rapport["verdict"] == "attribue"
    assert rapport["coupables"] == {"1": ["t1"], "3": ["t2", "t3"]}


def test_un_rouge_de_main_n_accuse_personne() -> None:
    rapport = lot_arbre.attribuer([1, 2], {"t"}, _joueur({}, main={"t"}))
    assert rapport["verdict"] == "attribue" and rapport["coupables"] == {}
    assert rapport["rouges_sur_main"] == ["t"]


def test_un_test_instable_n_accuse_personne() -> None:
    rapport = lot_arbre.attribuer([1, 2], {"t"}, _joueur({}))
    assert rapport["verdict"] == "attribue" and rapport["instables"] == ["t"]


def test_un_rouge_de_combinaison_n_est_pas_attribue() -> None:
    """Deux PRs vertes seules, rouges ensemble : aucune n'est nommee a tort."""
    def jouer(prs: list[int], verifs: set[str]) -> set[str]:
        return verifs if {1, 2} <= set(prs) else set()
    rapport = lot_arbre.attribuer([1, 2, 3], {"t"}, jouer)
    assert rapport["verdict"] == "non-attribue" and rapport["coupables"] == {}


def test_un_residu_apres_retrait_du_coupable_n_est_pas_attribue() -> None:
    """La PR 1 est rouge, mais 2 + 3 le sont aussi ensemble : 2 et 3 ne sont pas vertes."""
    def jouer(prs: list[int], verifs: set[str]) -> set[str]:
        return verifs if 1 in prs or {2, 3} <= set(prs) else set()
    assert lot_arbre.attribuer([1, 2, 3], {"t"}, jouer)["verdict"] == "non-attribue"


def test_une_pr_empilee_ne_masque_pas_le_coupable_du_groupe() -> None:
    appels: list[list[int]] = []

    def jouer(prs: list[int], verifs: set[str]) -> set[str] | None:
        appels.append(prs)
        # La PR 8 est empilée sur la 2 : elle ne se construit pas seule,
        # mais le lot complet et tout groupe contenant 2 se construisent.
        if 8 in prs and 2 not in prs:
            return None
        return verifs if 11 in prs else set()

    rapport = lot_arbre.attribuer(list(range(1, 13)), {"t"}, jouer)
    assert rapport["verdict"] == "non-attribue", rapport
    assert rapport["coupables"] == {"11": ["t"]}
    assert rapport["dependantes"] == [8]
    decision = lot_reel.decider(
        {"prs": [{"pr": n} for n in range(1, 13)]},
        {"conclusion": "failure", "run_attempt": 2}, rapport,
    )
    assert decision["verts"] == [], decision
    assert len(appels) < 15, appels


def test_une_pr_empilee_sur_le_coupable_n_est_pas_declaree_verte() -> None:
    appels: list[list[int]] = []

    def jouer(prs: list[int], verifs: set[str]) -> set[str] | None:
        appels.append(prs)
        # La PR 8 ne se construit que si sa dépendance coupable 11 est présente.
        if 8 in prs and 11 not in prs:
            return None
        return verifs if 11 in prs else set()

    rapport = lot_arbre.attribuer(list(range(1, 13)), {"t"}, jouer)

    assert rapport["verdict"] == "non-attribue", rapport
    assert rapport["coupables"] == {"11": ["t"]}
    assert rapport["dependantes"] == [8]
    assert len(appels) < 15, appels


def test_une_attribution_sauvegarde_chaque_mesure_et_cherche_par_groupes() -> None:
    appels: list[list[int]] = []
    checkpoints: list[dict] = []

    def jouer(prs: list[int], verifs: set[str]) -> set[str]:
        appels.append(prs)
        return verifs if 7 in prs else set()

    rapport = lot_arbre.attribuer(
        list(range(1, 9)), {"t"}, jouer, checkpoint=checkpoints.append,
        lot={"base": "base", "tetes": []}, run_id="run-1",
    )
    assert rapport["verdict"] == "attribue"
    assert rapport["coupables"] == {"7": ["t"]}
    assert len(appels) < 11  # full + main + 8 probes individuelles + validation
    assert len(checkpoints) > 1
    assert all(c["schema"] == lot_arbre.SCHEMA_ATTRIBUTION for c in checkpoints)
    assert checkpoints[-1]["status"] == "complete"
    assert checkpoints[0]["status"] == "partial"


def test_une_interaction_reste_non_attribuee_et_est_checkpointable() -> None:
    checkpoints: list[dict] = []

    def jouer(prs: list[int], verifs: set[str]) -> set[str]:
        return verifs if {2, 3} <= set(prs) else set()

    rapport = lot_arbre.attribuer([1, 2, 3, 4], {"t"}, jouer,
                                   checkpoint=checkpoints.append)
    assert rapport["verdict"] == "non-attribue"
    assert rapport["coupables"] == {}
    assert rapport["inexpliques"] == ["t"]
    assert checkpoints[-1]["status"] == "complete"


def test_un_checkpoint_reprend_sans_rejouer_une_mesure_deja_acquise() -> None:
    mesures = [{"prs": [1, 2], "verifications": ["t"],
                "constructible": True, "rouges": ["t"]}]
    appels: list[list[int]] = []

    def jouer(prs: list[int], verifs: set[str]) -> set[str]:
        appels.append(prs)
        return verifs if 1 in prs else set()

    rapport = lot_arbre.attribuer([1, 2], {"t"}, jouer,
                                   mesures_initiales=mesures)
    assert rapport["verdict"] == "attribue"
    assert [1, 2] not in appels


def test_une_reprise_interrompue_preserve_les_mesures_deja_acquises(
    tmp_path: Path, monkeypatch,
) -> None:
    lot = {"base": "base", "prs": [{"pr": 1, "tete": "t1"},
                                      {"pr": 2, "tete": "t2"}]}
    checkpoint = {
        "schema": lot_arbre.SCHEMA_ATTRIBUTION,
        "status": "partial",
        "run_id": "run-1",
        "lot": {"base": lot["base"], "tetes": lot["prs"]},
        "prs": [1, 2],
        "verifications": ["t"],
        "mesures": [{"prs": [1, 2], "verifications": ["t"],
                     "constructible": True, "rouges": ["t"]}],
        "coupables": {},
        "inexpliques": [],
        "dependantes": [],
    }
    sortie = tmp_path / "attribution.json"
    sortie.write_text(json.dumps(checkpoint), encoding="utf-8")
    monkeypatch.setattr(lot_arbre, "exiger_git", lambda _depot: None)
    monkeypatch.setattr(lot_arbre, "lire_lot", lambda _depot: lot)
    monkeypatch.setattr(lot_arbre, "lire_echecs", lambda *_args: {"t"})

    def interrompre(*_args):
        raise RuntimeError("interruption avant nouvelle mesure")

    monkeypatch.setattr(lot_arbre, "composer", interrompre)
    assert lot_arbre.main([
        "attribuer", "--echecs", str(tmp_path / "echecs"), "--jambes", "1",
        "--sortie", str(sortie), "--reprendre",
    ]) == 0

    rapport = json.loads(sortie.read_text(encoding="utf-8"))
    assert rapport["status"] == "incomplete"
    assert rapport["mesures"] == checkpoint["mesures"]
    assert rapport["run_id"] == "run-1"
    assert rapport["motif"] == "interruption avant nouvelle mesure"


def test_le_resume_du_job_donne_le_chemin_du_checkpoint(
    tmp_path: Path, monkeypatch,
) -> None:
    """Le resume doit dire OUV se trouve le checkpoint, pas seulement combien
    de verdicts sont acquis (#34944, item 2 de la tranche du 28/12).

    Le criterion 5 du body exige « au minimum le chemin et le nombre de
    resultats acquis » : sans le chemin, un job interrompu laisse un
    resume qui ne dit rien de ce qu'il faut relire.
    """
    lot = {"base": "base", "prs": [{"pr": 1, "tete": "t1"}]}
    monkeypatch.setattr(lot_arbre, "exiger_git", lambda _depot: None)
    monkeypatch.setattr(lot_arbre, "lire_lot", lambda _depot: lot)
    monkeypatch.setattr(lot_arbre, "lire_echecs", lambda *_args: {"t"})
    resume = tmp_path / "resume.md"
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(resume))
    sortie = tmp_path / "attribution.json"

    def interrompre(*_args):
        raise RuntimeError("interruption avant la premiere mesure")

    monkeypatch.setattr(lot_arbre, "composer", interrompre)
    lot_arbre.main([
        "attribuer", "--echecs", str(tmp_path / "e"), "--jambes", "1",
        "--sortie", str(sortie),
    ])
    texte = resume.read_text(encoding="utf-8")
    assert str(sortie) in texte
    assert "mesure(s) conservee(s)" in texte


# --- les jambes --------------------------------------------------------------------


def _jambe(dossier: Path, numero: int, etat: str, rouges: list[str]) -> None:
    dossier.mkdir(exist_ok=True)
    (dossier / f"{numero}.json").write_text(
        json.dumps({"jambe": numero, "etat": etat, "rouges": rouges}), encoding="utf-8")


def test_les_echecs_des_jambes_sont_reunis(tmp_path: Path) -> None:
    _jambe(tmp_path, 1, "failure", ["a"])
    _jambe(tmp_path, 2, "success", [])
    assert lot_arbre.lire_echecs(tmp_path, 2) == {"a"}


@pytest.mark.parametrize("jambes, motif", [
    ([(1, "failure", ["a"])], "1 jambe"),
    ([(1, "failure", ["a"]), (2, "failure", [])], "sans verification nommee"),
    ([(1, "success", []), (2, "success", [])], "aucune verification rouge"),
])
def test_une_jambe_muette_rend_le_lot_illisible(tmp_path: Path, jambes, motif) -> None:
    for jambe in jambes:
        _jambe(tmp_path, *jambe)
    with pytest.raises(lot_arbre.Illisible, match=motif):
        lot_arbre.lire_echecs(tmp_path, 2)


def test_le_plafond_de_tests_rouges_est_epingle(tmp_path: Path) -> None:
    """#33864 : au-dela du plafond, l'environnement est casse -- pas une PR coupable.

    Retirer le controle, ou relever le plafond sans le dire, rougit ici.
    """
    assert lot_arbre.PLAFOND_TESTS_ROUGES == 200
    plafond = lot_arbre.PLAFOND_TESTS_ROUGES
    _jambe(tmp_path, 1, "failure", [f"t{n}" for n in range(plafond)])
    assert len(lot_arbre.lire_echecs(tmp_path, 1)) == plafond
    _jambe(tmp_path, 2, "failure", [f"t{n}" for n in range(plafond + 1)])
    with pytest.raises(lot_arbre.Illisible, match=f"{plafond + 1} verifications rouges"):
        lot_arbre.lire_echecs(tmp_path, 2)


def test_une_jambe_note_ses_tests_et_ses_controles_rouges(tmp_path: Path, monkeypatch) -> None:
    cache = tmp_path / ".pytest_cache" / "v" / "cache"
    cache.mkdir(parents=True)
    (cache / "lastfailed").write_text('{"tests/t.py::t": true}', encoding="utf-8")
    monkeypatch.chdir(tmp_path)
    monkeypatch.setenv("ETAPES", json.dumps({
        "guard_test_root": {"outcome": "failure"}, "jvm_census": {"outcome": "success"}}))
    lot_arbre.main(["echecs", "--jambe", "2", "--etat", "failure", "--sortie", "e/2.json"])
    assert json.loads((tmp_path / "e" / "2.json").read_text(encoding="utf-8")) == {
        "jambe": 2, "etat": "failure", "rouges": ["controle:guard_test_root", "tests/t.py::t"]}


# --- de bout en bout ----------------------------------------------------------------


def _poser_le_lot(depot: Path, prs: list[tuple[int, str]]) -> None:
    lot = lot_arbre.construire_lot(depot, _git(depot, "rev-parse", "main"), prs)
    _git(depot, "update-ref", "refs/remotes/origin/main", "main")
    _git(depot, "checkout", "--quiet", "--detach", lot["bout"])


def test_le_coupable_est_nomme_par_un_vrai_rejeu(depot: Path, tmp_path: Path, monkeypatch) -> None:
    """Temoin positif : une PR casse un test de `main`, une autre apporte le sien."""
    casse = _pr(depot, "casse", {"valeur.txt": "2\n"})
    sienne = _pr(depot, "sienne", {
        "tests/test_neuf.py": "def test_neuf():\n    assert False\n"})
    saine = _pr(depot, "saine", {"note.txt": "ok\n"})
    _poser_le_lot(depot, [(1, casse), (2, sienne), (3, saine)])
    valeur, neuf = "tests/test_valeur.py::test_valeur", "tests/test_neuf.py::test_neuf"
    _jambe(tmp_path / "echecs", 1, "failure", [valeur, neuf])
    sortie = tmp_path / "attribution.json"
    resume = tmp_path / "summary.md"
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(resume))
    monkeypatch.chdir(depot)
    lot_arbre.main(["attribuer", "--echecs", str(tmp_path / "echecs"), "--jambes", "1",
                    "--autre-suite", "adk-contracts=success", "--sortie", str(sortie)])
    rapport = json.loads(sortie.read_text(encoding="utf-8"))
    assert rapport["status"] == "complete"
    assert rapport["verdict"] == "attribue", rapport
    assert "mesure(s) conservee(s)" in resume.read_text(encoding="utf-8")
    assert rapport["coupables"] == {"1": [valeur], "2": [neuf]}


def test_une_erreur_de_collecte_est_attribuee(depot: Path, tmp_path: Path, monkeypatch) -> None:
    casse = _pr(depot, "casse", {"tests/test_valeur.py": "import module_absent\n"})
    saine = _pr(depot, "saine", {"note.txt": "ok\n"})
    _poser_le_lot(depot, [(1, saine), (2, casse)])
    _jambe(tmp_path / "echecs", 1, "failure", ["tests/test_valeur.py"])
    sortie = tmp_path / "attribution.json"
    monkeypatch.chdir(depot)
    lot_arbre.main(["attribuer", "--echecs", str(tmp_path / "echecs"), "--jambes", "1",
                    "--sortie", str(sortie)])
    rapport = json.loads(sortie.read_text(encoding="utf-8"))
    assert rapport["coupables"] == {"2": ["tests/test_valeur.py"]}, rapport


@pytest.mark.parametrize("version, assez", [
    ("git version 2.39.5", False),
    ("git version 2.40.0", True),
    ("git version 2.50.1.windows.1", True),
    ("git version 3.0.0", True),
    ("inconnue", False),
])
def test_un_git_trop_ancien_est_le_motif_du_rapport(tmp_path, monkeypatch, version, assez) -> None:
    monkeypatch.setattr(lot_arbre, "git", lambda *a, **k: (0, version + "\n"))
    monkeypatch.setattr(lot_arbre, "lire_lot", lambda _d: (_ for _ in ()).throw(lot_arbre.Illisible("suite")))
    sortie = tmp_path / "attribution.json"
    assert lot_arbre.main(["attribuer", "--echecs", str(tmp_path), "--jambes", "3",
                           "--sortie", str(sortie)]) == 0
    motif = json.loads(sortie.read_text(encoding="utf-8"))["motif"]
    assert motif == ("suite" if assez else f"{version} : il faut git 2.40 ou plus")


def test_une_autre_suite_rouge_rend_le_lot_illisible(depot: Path, tmp_path: Path, monkeypatch) -> None:
    _poser_le_lot(depot, [(1, _pr(depot, "un", {"un.txt": "1\n"}))])
    _jambe(tmp_path / "e", 1, "failure", ["tests/test_valeur.py::test_valeur"])
    monkeypatch.chdir(depot)
    lot_arbre.main(["attribuer", "--echecs", str(tmp_path / "e"), "--jambes", "1",
                    "--autre-suite", "adk-contracts=failure", "--sortie", str(tmp_path / "s.json")])
    rapport = json.loads((tmp_path / "s.json").read_text(encoding="utf-8"))
    assert rapport["verdict"] == "non-attribue" and "adk-contracts" in rapport["motif"]


# --- le workflow ---------------------------------------------------------------------


def _texte_du_workflow() -> str:
    """Le YAML, une commande par ligne et un seul espace entre les mots."""
    texte = WORKFLOW.read_text(encoding="utf-8").replace("\\\n", " ")
    return re.sub(r"[ \t]+", " ", texte)


@pytest.mark.parametrize("nom", sorted(lot_arbre.CONTROLES))
def test_les_controles_sont_ceux_du_workflow(nom: str) -> None:
    texte = _texte_du_workflow()
    assert f"id: {nom}\n" in texte
    assert lot_arbre.CONTROLES[nom] in texte
    assert (WORKFLOW.parents[2] / lot_arbre.CONTROLES[nom].split()[1]).is_file()


def test_le_workflow_attend_autant_de_jambes_qu_il_en_lance() -> None:
    texte = _texte_du_workflow()
    jambes = re.search(r"shard: \[([\d, ]+)\]", texte).group(1).split(",")
    assert f"--jambes {len(jambes)}\n" in texte


def test_le_checkpoint_d_attribution_est_publie_meme_si_le_job_est_interrompu() -> None:
    """Une annulation ne doit pas sauter la publication du checkpoint.

    L'annulation peut survenir avant la creation du premier checkpoint : le
    fichier absent est donc un avertissement, pas un echec du job.
    """
    texte = _texte_du_workflow()
    pos = texte.index("name: lot-attribution")
    etape = texte[texte.rfind("- uses: actions/upload-artifact@v4", 0, pos):
                  texte.index("retention-days: 7", pos)]
    assert "if: always()" in etape
    assert "if-no-files-found: warn" in etape
