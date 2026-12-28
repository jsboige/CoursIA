"""Tests du temoin des agregats geles (#30822, voie 1, arbitrage c0274).

Le temoin est un detecteur : il se valide par ses controles. Le controle
POSITIF prouve qu'un diff qui ecrit un fichier gele rend le verdict rouge ;
les controles negatifs prouvent que les depots de fragments (le chemin
sanctionne par la convention gele + union), les diffs vides et les diffs
etrangers restent verts ; le controle de bornage prouve sur un depot
factice que la PR n'est chargee que de ce qu'ELLE change (merge-base, pas
l'avancement de la base apres le branchement).
"""
import json
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
CI_DIR = REPO_ROOT / "scripts" / "ci"
ORGAN = CI_DIR / "check_frozen_aggregates.py"
WORKFLOW = REPO_ROOT / ".github" / "workflows" / "frozen-aggregates-witness.yml"

sys.path.insert(0, str(CI_DIR))
import check_frozen_aggregates as w  # noqa: E402


def test_frozen_set_pinned():
    """L'ensemble geles est EXACTEMENT les trois agregats de la voie 1."""
    assert set(w.FROZEN_AGGREGATES) == {
        "scripts/notebook_tools/live_read_registry.json",
        "scripts/tests/baseline_nb_nav_coverage.json",
        "scripts/notebook_tools/pedagogy_density_baseline.json",
    }


@pytest.mark.parametrize("frozen", sorted(w.FROZEN_AGGREGATES))
def test_controle_positif_un_gele_dans_le_diff(frozen):
    """Controle positif : un diff qui ecrit UN fichier gele est rouge."""
    assert w.offending([frozen, "README.md"]) == [frozen]


def test_controles_negatifs():
    """Fragments seuls (le chemin sanctionne), vide et etranger : vert."""
    fragments = [f"{d}2026-12-11-branche.json" for d in w.FROZEN_AGGREGATES.values()]
    assert w.offending(fragments) == []
    assert w.offending([]) == []
    assert w.offending(["README.md", "MyIA.AI.Notebooks/Foo.ipynb"]) == []


def test_rapport_nomme_le_dossier_de_fragments():
    """Le verdict rouge dit le geste a faire : deposer dans le .d/."""
    text, rc = w.report(["scripts/tests/baseline_nb_nav_coverage.json"])
    assert rc == w.EXIT_FROZEN_WRITE
    assert "FROZEN WRITE" in text
    assert "baseline_nb_nav_coverage.d/" in text


def test_self_test_sortie_zero():
    """Le self-test (controles positif + negatif) passe en l'etat."""
    proc = subprocess.run([sys.executable, str(ORGAN), "--self-test"],
                          capture_output=True, text=True,
                          encoding="utf-8", errors="replace")
    assert proc.returncode == 0, proc.stdout + proc.stderr


def _git(repo: Path, *args: str) -> None:
    subprocess.run(["git", "-C", str(repo), *args],
                   check=True, capture_output=True, text=True,
                   encoding="utf-8", errors="replace")


def test_diff_borne_au_merge_base(tmp_path):
    """La PR n'est chargee que de SON diff, pas de l'avancement de main.

    Depot factice : l'agregat existe a la base ; main l'ecrit APRES le
    branchement ; la PR (qui ne le touche pas) doit rester verte, puis la
    PR qui l'ecrit est chargee de son ecriture.
    """
    _git(tmp_path, "init", "-q", "-b", "main")
    _git(tmp_path, "config", "user.email", "temoin@test")
    _git(tmp_path, "config", "user.name", "temoin")
    agg = tmp_path / "scripts" / "tests" / "baseline_nb_nav_coverage.json"
    agg.parent.mkdir(parents=True)
    agg.write_text("{}", encoding="utf-8")
    _git(tmp_path, "add", "-A")
    _git(tmp_path, "commit", "-q", "-m", "base")
    _git(tmp_path, "branch", "pr")
    # main avance et ecrase l'agregat, APRES le point de branchement.
    agg.write_text("{\"derive-main\": true}", encoding="utf-8")
    _git(tmp_path, "commit", "-q", "-am", "main avance")
    _git(tmp_path, "checkout", "-q", "pr")
    (tmp_path / "autre.md").write_text("x", encoding="utf-8")
    _git(tmp_path, "add", "-A")
    _git(tmp_path, "commit", "-q", "-m", "pr sans ecris dans l'agregat")
    changed = w.changed_files("main", "pr", tmp_path)
    assert changed is not None
    assert w.offending(changed) == []
    # La PR ecrit l'agregat : elle est chargee de son ecriture.
    agg.write_text("{\"entree-pr\": true}", encoding="utf-8")
    _git(tmp_path, "commit", "-q", "-am", "pr ecrit l'agregat")
    changed = w.changed_files("main", "pr", tmp_path)
    assert changed is not None
    assert w.offending(changed) == ["scripts/tests/baseline_nb_nav_coverage.json"]


NOM_GARDE = "No writes to frozen aggregates (#30822)"


def _garde_du_registre() -> dict:
    """La garde des agregats geles telle que le registre de la voie rapide la
    declare -- c'est cet argv, substitue par ``fast_lane.substitute``, qui est
    la forme d'appel REELLE de la CI."""
    yaml = pytest.importorskip("yaml")
    registre = CI_DIR / "fast_lane_registry.d"
    gardes = yaml.safe_load((registre / "tranche61.yaml").read_text(encoding="utf-8"))["guards"]
    (garde,) = [g for g in gardes if g["name"] == NOM_GARDE]
    return garde


def test_garde_cablee_sur_les_trois_geles():
    """Structurelle : la garde de la voie rapide se declenche sur les trois
    geles et invoque le temoin -- un temoin non cable est un temoin absent.
    Sur les PR elle y tourne depuis la tranche 61 de #25510 ; le workflow
    autonome garde la relance manuelle et doit invoquer le meme organe."""
    garde = _garde_du_registre()
    for frozen in w.FROZEN_AGGREGATES:
        assert frozen in garde["paths"], f"chemin gele absent des paths: {frozen}"
    assert garde["blocking"] and not garde.get("warn_rc")
    assert "scripts/ci/check_frozen_aggregates.py" in garde["argv"]
    assert garde["argv"][garde["argv"].index("--base") + 1] == "{base_ref}"
    text = WORKFLOW.read_text(encoding="utf-8")
    assert "check_frozen_aggregates.py" in text
    assert "origin/" in text and "--head HEAD" in text


def test_registre_passe_la_tete_de_pr_et_se_rejoue_sur_son_organe():
    """CABLAGE : le registre passe la TETE DE PR a ``--head`` (jeton
    ``{head_sha}`` = ``FAST_LANE_HEAD_SHA``), jamais le litteral ``HEAD`` --
    en CI, ``HEAD`` est le commit de fusion de la PR. Une PR qui touche
    l'organe ou son test rejoue la garde."""
    garde = _garde_du_registre()
    assert garde["argv"][garde["argv"].index("--head") + 1] == "{head_sha}"
    assert "HEAD" not in garde["argv"]
    for chemin in ("scripts/ci/check_frozen_aggregates.py",
                   "scripts/tests/test_check_frozen_aggregates.py"):
        assert chemin in garde["paths"], f"absent des paths: {chemin}"


# ---------------------------------------------------------------------------
# Exception du deplacement de cle atteste (reco (a) de la revue #31546)
# ---------------------------------------------------------------------------

def test_rejoue_renommage_reel_b08a483ebd3b():
    """Le renommage reel b08a483ebd3b (ICT-17 -> 13/13b/13c, #28195) ecrivant
    la baseline de densite pedagogique est EXCUSE : le temoin est vert.

    Rejoue le cas nomme par la revue CHANGES_REQUESTED : avant la reco (a),
    cette ecriture d'agregat gele n'avait aucun chemin vert (un renommage ne
    peut pas passer par un fragment).
    """
    text, rc = w.verdict("b08a483ebd3b^", "b08a483ebd3b", REPO_ROOT)
    assert rc == w.EXIT_CLEAN, text


def _make_rename_repo(tmp_path: Path) -> Path:
    """Depot factice : un agregat gele cle par le chemin d'un carnet + le carnet.

    Renvoie le chemin (absolu) du carnet a la base. La baseline est un
    dictionnaire plat ``{chemin_carnet: valeur}``, comme
    ``pedagogy_density_baseline.json``.
    """
    _git(tmp_path, "init", "-q", "-b", "main")
    _git(tmp_path, "config", "user.email", "temoin@test")
    _git(tmp_path, "config", "user.name", "temoin")
    nb_old = tmp_path / "MyIA.AI.Notebooks" / "Foo" / "Foo-01-Python.ipynb"
    nb_old.parent.mkdir(parents=True)
    # contenu suffisant pour que la detection -M de git reconnaisse le renommage
    nb_old.write_text("cellule-de-contenu-pour-la-similarite " * 20, encoding="utf-8")
    agg = tmp_path / "scripts" / "notebook_tools" / "pedagogy_density_baseline.json"
    agg.parent.mkdir(parents=True)
    key = nb_old.relative_to(tmp_path).as_posix()
    agg.write_text(json.dumps({key: 100.0}, indent=2), encoding="utf-8")
    _git(tmp_path, "add", "-A")
    _git(tmp_path, "commit", "-q", "-m", "base")
    _git(tmp_path, "checkout", "-q", "-b", "pr")  # la PR s'ecrit sur `pr`, pas `main`
    return nb_old


def _commit_pr(tmp_path: Path) -> None:
    _git(tmp_path, "add", "-A")
    _git(tmp_path, "commit", "-q", "-m", "pr")


def test_deplacement_atteste_excuse(tmp_path):
    """Un renommage de carnet (git mv) qui deplace la cle de la baseline, a
    valeur egale, est un deplacement atteste : le temoin est vert."""
    nb_old = _make_rename_repo(tmp_path)
    nb_new = nb_old.parent.parent / "Foo-01-Python.ipynb"  # remontee d'un niveau
    _git(tmp_path, "mv", str(nb_old), str(nb_new))
    agg = tmp_path / "scripts" / "notebook_tools" / "pedagogy_density_baseline.json"
    data = json.loads(agg.read_text(encoding="utf-8"))
    old_key = nb_old.relative_to(tmp_path).as_posix()
    new_key = nb_new.relative_to(tmp_path).as_posix()
    data[new_key] = data.pop(old_key)  # meme valeur, cle renommee
    agg.write_text(json.dumps(data, indent=2), encoding="utf-8")
    _commit_pr(tmp_path)
    text, rc = w.verdict("main", "pr", tmp_path)
    assert rc == w.EXIT_CLEAN, text


def _renomme_sur_pr(tmp_path: Path, nb_old: Path, entree_neuve: bool) -> None:
    """PR qui renomme le carnet et sa cle, puis ``main`` qui avance : un autre
    renommage reecrit la meme baseline entre l'ouverture de la PR et la garde."""
    agg = tmp_path / "scripts" / "notebook_tools" / "pedagogy_density_baseline.json"
    old_key = nb_old.relative_to(tmp_path).as_posix()
    nb_new = nb_old.with_name("Foo-01-Renomme-Python.ipynb")
    _git(tmp_path, "mv", str(nb_old), str(nb_new))
    data = json.loads(agg.read_text(encoding="utf-8"))
    data[nb_new.relative_to(tmp_path).as_posix()] = data.pop(old_key)
    if entree_neuve:
        data["MyIA.AI.Notebooks/Foo/Foo-02-Python.ipynb"] = 55.0
    agg.write_text(json.dumps(data, indent=2), encoding="utf-8")
    _commit_pr(tmp_path)
    _git(tmp_path, "checkout", "-q", "main")
    data = json.loads(agg.read_text(encoding="utf-8"))
    data["MyIA.AI.Notebooks/Bar/Bar-01-Python.ipynb"] = 42.0
    agg.write_text(json.dumps(data, indent=2), encoding="utf-8")
    _commit_pr(tmp_path)


def test_deplacement_excuse_quand_main_a_avance(tmp_path):
    """La preuve se fait contre le point de divergence, pas contre la pointe de
    ``main`` : un autre renommage fusionne entre-temps ne rougit pas la PR
    (faux rouge mesure sur #33726 et #33413 a la fusion de #32580)."""
    _renomme_sur_pr(tmp_path, _make_rename_repo(tmp_path), entree_neuve=False)
    text, rc = w.verdict("main", "pr", tmp_path)
    assert rc == w.EXIT_CLEAN, text


def test_entree_ajoutee_reste_rouge_quand_main_a_avance(tmp_path):
    """TEMOIN NEGATIF : le point de divergence n'excuse pas une entree ajoutee
    a cote du renommage atteste."""
    _renomme_sur_pr(tmp_path, _make_rename_repo(tmp_path), entree_neuve=True)
    text, rc = w.verdict("main", "pr", tmp_path)
    assert rc == w.EXIT_FROZEN_WRITE, text


def test_ecriture_libre_toujours_rouge(tmp_path):
    """Une ecriture de la baseline qui AJOUTE une entree (pas un renommage)
    reste rouge : l'exception ne s'applique qu'a un deplacement attesté."""
    _make_rename_repo(tmp_path)
    agg = tmp_path / "scripts" / "notebook_tools" / "pedagogy_density_baseline.json"
    data = json.loads(agg.read_text(encoding="utf-8"))
    data["MyIA.AI.Notebooks/Foo/Foo-02-Python.ipynb"] = 55.0  # entree neuve
    agg.write_text(json.dumps(data, indent=2), encoding="utf-8")
    _commit_pr(tmp_path)
    text, rc = w.verdict("main", "pr", tmp_path)
    assert rc == w.EXIT_FROZEN_WRITE, text


def test_renommage_non_atteste_toujours_rouge(tmp_path):
    """Changer la cle de la baseline SANS renommer le carnet (aucun renommage
    atteste par git ni par le registre) reste rouge : on n'excuse que le
    deplacement d'un renommage reel."""
    nb_old = _make_rename_repo(tmp_path)
    agg = tmp_path / "scripts" / "notebook_tools" / "pedagogy_density_baseline.json"
    data = json.loads(agg.read_text(encoding="utf-8"))
    old_key = nb_old.relative_to(tmp_path).as_posix()
    data["MyIA.AI.Notebooks/Foo/Foo-99-Python.ipynb"] = data.pop(old_key)
    agg.write_text(json.dumps(data, indent=2), encoding="utf-8")
    _commit_pr(tmp_path)
    text, rc = w.verdict("main", "pr", tmp_path)
    assert rc == w.EXIT_FROZEN_WRITE, text


def test_suppression_de_carnet_excuse_la_perte_de_sa_cle(tmp_path):
    """Un carnet SUPPRIME (git rm) dont la cle est retiree de la baseline,
    sans rien d'autre, est une suppression atteste par le diff : vert."""
    nb_old = _make_rename_repo(tmp_path)
    agg = tmp_path / "scripts" / "notebook_tools" / "pedagogy_density_baseline.json"
    agg.write_text(json.dumps({}, indent=2), encoding="utf-8")
    _git(tmp_path, "rm", "-q", str(nb_old))
    _commit_pr(tmp_path)
    text, rc = w.verdict("main", "pr", tmp_path)
    assert rc == w.EXIT_CLEAN, text


def test_suppression_de_cle_sans_fichier_supprime_reste_rouge(tmp_path):
    """TEMOIN NEGATIF : retirer une cle de la baseline SANS supprimer le
    carnet reste rouge -- la suppression doit etre atteste par le diff."""
    _make_rename_repo(tmp_path)
    agg = tmp_path / "scripts" / "notebook_tools" / "pedagogy_density_baseline.json"
    agg.write_text(json.dumps({"notebooks": {}}, indent=2), encoding="utf-8")
    _commit_pr(tmp_path)
    text, rc = w.verdict("main", "pr", tmp_path)
    assert rc == w.EXIT_FROZEN_WRITE, text


def test_suppression_de_carnet_avec_valeur_modifiee_reste_rouge(tmp_path):
    """TEMOIN NEGATIF : supprimer un carnet mais modifier une autre valeur
    reste rouge -- l'inversion doit redonner EXACTEMENT la base."""
    nb_old = _make_rename_repo(tmp_path)
    agg = tmp_path / "scripts" / "notebook_tools" / "pedagogy_density_baseline.json"
    old_key = nb_old.relative_to(tmp_path).as_posix()
    data = json.loads(agg.read_text(encoding="utf-8"))
    data["notebooks"] = {old_key: 999.0}  # valeur modifiee, cle conservee
    agg.write_text(json.dumps(data, indent=2), encoding="utf-8")
    _git(tmp_path, "rm", "-q", str(nb_old))
    _commit_pr(tmp_path)
    text, rc = w.verdict("main", "pr", tmp_path)
    assert rc == w.EXIT_FROZEN_WRITE, text


# ---------------------------------------------------------------------------
# FORMES de la baseline de navigation : entree et cle de dossier, relatives a
# la racine des carnets (faux positifs mesures sur #31902 et 6dc3b89d6b5)
# ---------------------------------------------------------------------------

NAV_BASELINE = "scripts/tests/baseline_nb_nav_coverage.json"
NAV_CARNETS = ("Foo/Foo-01-Python.ipynb", "Foo/Foo-07-POMDP.ipynb")


def _make_nav_rename_repo(tmp_path: Path) -> Path:
    """Depot factice : baseline de navigation -- entrees et cle de dossier
    RELATIVES a la racine des carnets, comme ``check_notebook_nav_coverage.py``
    les ecrit -- et les deux carnets qu'elle nomme.

    Renvoie la racine des carnets. Forme reelle mesuree sur #31902 : cle
    ``Probas/DecisionTheory/DecPyMC``, entree
    ``Probas/DecisionTheory/DecPyMC/DecPyMC-05-Value-Information-Python.ipynb``
    (nom canonique de la tranche 1a ; le nom d'origine, sans le suffixe
    ``-Python``, a disparu avec ce renommage).
    """
    _git(tmp_path, "init", "-q", "-b", "main")
    _git(tmp_path, "config", "user.email", "temoin@test")
    _git(tmp_path, "config", "user.name", "temoin")
    racine = tmp_path / "MyIA.AI.Notebooks"
    for i, rel in enumerate(NAV_CARNETS):
        nb = racine / rel
        nb.parent.mkdir(parents=True, exist_ok=True)
        # contenu suffisant pour que la detection -M de git reconnaisse le renommage
        nb.write_text(f"cellule-{i}-de-contenu-pour-la-similarite " * 20,
                      encoding="utf-8")
    agg = tmp_path / NAV_BASELINE
    agg.parent.mkdir(parents=True)
    agg.write_text(json.dumps({"deficit": {"Foo": list(NAV_CARNETS)},
                               "instrument": "temoin"}, indent=2),
                   encoding="utf-8")
    _git(tmp_path, "add", "-A")
    _git(tmp_path, "commit", "-q", "-m", "base")
    _git(tmp_path, "checkout", "-q", "-b", "pr")  # la PR s'ecrit sur `pr`, pas `main`
    return racine


def _write_nav_deficit(tmp_path: Path, deficit: dict[str, list[str]]) -> None:
    """Reecrit la partie ``deficit`` de la baseline de navigation."""
    agg = tmp_path / NAV_BASELINE
    data = json.loads(agg.read_text(encoding="utf-8"))
    data["deficit"] = deficit
    agg.write_text(json.dumps(data, indent=2), encoding="utf-8")
    _commit_pr(tmp_path)


def test_entree_relative_d_un_renommage_atteste_est_excusee(tmp_path):
    """Un renommage de carnet qui deplace l'entree RELATIVE de la baseline de
    navigation est un deplacement atteste : le temoin est vert.

    Faux positif mesure sur #31902 : la paire attestee est un chemin complet
    depuis la racine du depot, l'entree un chemin relatif a la racine des
    carnets -- l'inversion ne la remappait pas.
    """
    racine = _make_nav_rename_repo(tmp_path)
    _git(tmp_path, "mv", str(racine / NAV_CARNETS[0]),
         str(racine / "Foo" / "Foo-01.ipynb"))
    _write_nav_deficit(tmp_path, {"Foo": ["Foo/Foo-01.ipynb", NAV_CARNETS[1]]})
    text, rc = w.verdict("main", "pr", tmp_path)
    assert rc == w.EXIT_CLEAN, text


def test_cle_de_dossier_d_un_deplacement_atteste_est_excusee(tmp_path):
    """Un deplacement de dossier ENTIER reecrit la cle de dossier de la
    baseline de navigation comme ses entrees : deplacement atteste, temoin
    vert (cas reel rejoue plus bas sur le depot : 6dc3b89d6b5, #31289)."""
    racine = _make_nav_rename_repo(tmp_path)
    _git(tmp_path, "mv", str(racine / "Foo"), str(racine / "Bar"))
    _write_nav_deficit(tmp_path, {"Bar": [f"Bar/{Path(c).name}" for c in NAV_CARNETS]})
    text, rc = w.verdict("main", "pr", tmp_path)
    assert rc == w.EXIT_CLEAN, text


def test_rejoue_deplacement_dossier_reel_6dc3b89d6b5():
    """Le deplacement de dossier reel 6dc3b89d6b5 (InformationCalcul sous
    SciencesCalcul/Informatique, #31289) reecrivant les TROIS agregats geles
    est EXCUSE : cles de dossier et entrees de la baseline de navigation,
    cles de la baseline de densite et du registre de lecture."""
    text, rc = w.verdict("6dc3b89d6b5^", "6dc3b89d6b5", REPO_ROOT)
    assert rc == w.EXIT_CLEAN, text


def test_entree_relative_ajoutee_reste_rouge(tmp_path):
    """TEMOIN NEGATIF : un renommage atteste ne couvre pas une ENTREE AJOUTEE
    de la baseline de navigation -- l'entree ancienne y reste, l'inversion ne
    retablit pas la base, le temoin est rouge."""
    racine = _make_nav_rename_repo(tmp_path)
    _git(tmp_path, "mv", str(racine / NAV_CARNETS[0]),
         str(racine / "Foo" / "Foo-01.ipynb"))
    _write_nav_deficit(tmp_path, {"Foo": [NAV_CARNETS[0], "Foo/Foo-01.ipynb",
                                          NAV_CARNETS[1]]})
    text, rc = w.verdict("main", "pr", tmp_path)
    assert rc == w.EXIT_FROZEN_WRITE, text


def test_entree_relative_reecrite_sans_renommage_reste_rouge(tmp_path):
    """TEMOIN NEGATIF : reecrire une entree relative SANS renommer le carnet
    (aucun renommage atteste par git ni par le registre) reste rouge."""
    _make_nav_rename_repo(tmp_path)
    _write_nav_deficit(tmp_path, {"Foo": ["Foo/Foo-99.ipynb", NAV_CARNETS[1]]})
    text, rc = w.verdict("main", "pr", tmp_path)
    assert rc == w.EXIT_FROZEN_WRITE, text


def test_ajout_sous_cle_de_dossier_neuf_reste_rouge(tmp_path):
    """TEMOIN NEGATIF : un carnet deplace dont l'entree ancienne RESTE dans la
    baseline, une entree nouvelle s'ajoutant sous la cle du dossier neuf.

    Une fois retablies, les entrees de la tete portent le carnet deux fois :
    c'est un AJOUT, pas un deplacement -- le temoin est rouge."""
    racine = _make_nav_rename_repo(tmp_path)
    (racine / "Bar").mkdir()
    _git(tmp_path, "mv", str(racine / NAV_CARNETS[0]),
         str(racine / "Bar" / Path(NAV_CARNETS[0]).name))
    _write_nav_deficit(tmp_path, {"Foo": list(NAV_CARNETS),
                                  "Bar": [f"Bar/{Path(NAV_CARNETS[0]).name}"]})
    text, rc = w.verdict("main", "pr", tmp_path)
    assert rc == w.EXIT_FROZEN_WRITE, text


def test_deplacement_partiel_recale_est_excuse(tmp_path):
    """Un carnet deplace dans un dossier voisin, son entree rangee sous la cle
    de son nouveau dossier (l'ecriture correcte de la baseline) : deplacement
    atteste, temoin vert -- la carte de dossiers se lit par ses entrees."""
    racine = _make_nav_rename_repo(tmp_path)
    (racine / "Bar").mkdir()
    _git(tmp_path, "mv", str(racine / NAV_CARNETS[0]),
         str(racine / "Bar" / Path(NAV_CARNETS[0]).name))
    _write_nav_deficit(tmp_path, {"Foo": [NAV_CARNETS[1]],
                                  "Bar": [f"Bar/{Path(NAV_CARNETS[0]).name}"]})
    text, rc = w.verdict("main", "pr", tmp_path)
    assert rc == w.EXIT_CLEAN, text


def test_cle_de_dossier_renommee_sans_deplacement_reste_rouge(tmp_path):
    """TEMOIN NEGATIF : une cle de dossier reecrite alors que ses entrees
    restent sous l'ancien dossier (carte mal formee) n'a pas droit a la
    preuve par les entrees : rouge, meme si un renommage atteste existe par
    ailleurs."""
    racine = _make_nav_rename_repo(tmp_path)
    _git(tmp_path, "mv", str(racine / NAV_CARNETS[0]),
         str(racine / "Foo" / "Foo-01.ipynb"))
    _write_nav_deficit(tmp_path, {"Bar": ["Foo/Foo-01.ipynb", NAV_CARNETS[1]]})
    text, rc = w.verdict("main", "pr", tmp_path)
    assert rc == w.EXIT_FROZEN_WRITE, text


def test_formes_relatives_limitees_a_la_racine_des_carnets():
    """Aucune forme relative ne derive d'un renommage hors de la racine des
    carnets."""
    ancien, nouveau = "docs/reference/ancien.md", "docs/reference/nouveau.md"
    assert w.attested_new_to_old({(ancien, nouveau)}) == {nouveau: ancien}


def test_deux_anciens_vers_un_meme_nouveau_refuse():
    """TEMOIN NEGATIF (#34586) : un registre attestant deux anciens
    distincts vers un même nouveau est contradictoire ; la table refuse
    (_DuplicateNew) au lieu de garder un des deux selon l'ordre du set,
    qui change d'un processus à l'autre (PYTHONHASHSEED)."""
    with pytest.raises(w._DuplicateNew):
        w.attested_new_to_old({("Foo/ancien.ipynb", "Foo/nouveau.ipynb"),
                               ("Bar/ancien.ipynb", "Foo/nouveau.ipynb")})


def test_chaine_deux_temps_remonte_a_la_racine():
    """TEMOIN POSITIF : un déplacement en deux temps (racine -> intermédiaire
    -> nouveau) atteste deux paires vers le même nouveau ; la table retient
    la racine, l'ancien qui n'est le nouveau d'aucune paire (rejeu réel
    6dc3b89d6b5, fichiers Complexity-03k)."""
    racine, inter, nouveau = "A/Foo.ipynb", "B/Foo.ipynb", "C/Foo.ipynb"
    assert w.attested_new_to_old({(racine, inter), (inter, nouveau)}) == {
        inter: racine, nouveau: racine}


def test_deux_branches_vers_un_meme_nouveau_une_seule_racine():
    """TEMOIN POSITIF : le registre atteste racine -> final ET la chaine
    racine -> intermediaire -> final (cas réel Complexity-03k du rejeu
    6dc3b89d6b5) : les deux branches remontent à la même racine, la
    table est déterminée."""
    racine, inter, nouveau = "A/Foo.ipynb", "B/Foo.ipynb", "C/Foo.ipynb"
    assert w.attested_new_to_old(
        {(racine, inter), (inter, nouveau), (racine, nouveau)}) == {
            inter: racine, nouveau: racine}


def test_deux_anciens_vers_un_meme_nouveau_forme_relative_refuse():
    """Même doublon, en forme relative : deux anciens sous la racine des
    carnets vers un même nouveau relatif."""
    with pytest.raises(w._DuplicateNew):
        w.attested_new_to_old(
            {(f"{w.NOTEBOOKS_ROOT}Foo/ancien.ipynb",
              f"{w.NOTEBOOKS_ROOT}Foo/nouveau.ipynb"),
             (f"{w.NOTEBOOKS_ROOT}Bar/ancien.ipynb",
              f"{w.NOTEBOOKS_ROOT}Foo/nouveau.ipynb")})


def test_cle_ajoutee_a_cote_de_la_carte_reste_rouge(tmp_path):
    """TEMOIN NEGATIF : sur un deplacement de dossier (carte excusable), une
    cle AJOUTEE a cote de la carte n'est pas couverte par la preuve par les
    entrees -- le reste de l'objet reste soumis a l'inversion stricte."""
    racine = _make_nav_rename_repo(tmp_path)
    _git(tmp_path, "mv", str(racine / "Foo"), str(racine / "Bar"))
    _write_nav_deficit(tmp_path, {"Bar": [f"Bar/{Path(c).name}" for c in NAV_CARNETS]})
    agg = tmp_path / NAV_BASELINE
    data = json.loads(agg.read_text(encoding="utf-8"))
    data["note"] = "cle ajoutee par la PR"  # a cote de la carte
    agg.write_text(json.dumps(data, indent=2), encoding="utf-8")
    _commit_pr(tmp_path)
    text, rc = w.verdict("main", "pr", tmp_path)
    assert rc == w.EXIT_FROZEN_WRITE, text


def test_cle_ajoutee_par_double_attestation_reste_rouge(tmp_path):
    """TEMOIN NEGATIF : deux renommages attestes qui partagent le meme ancien
    chemin (git : ``Foo/Foo-01`` -> ``Foo-01`` ; registre : ``Foo/Foo-01`` ->
    ``Foo-77``) font retomber deux cles de la tete sur la meme ancienne.

    En garder une seule masquait l'autre : la cle AJOUTEE ``Foo-77`` passait
    pour le deplacement. L'inversion refuse, l'ecrit reste rouge."""
    nb_old = _make_rename_repo(tmp_path)
    nb_new = nb_old.parent.parent / "Foo-01-Python.ipynb"
    _git(tmp_path, "mv", str(nb_old), str(nb_new))
    registre = tmp_path / "docs" / "reference" / "rename-ledger.d" / "pr.tsv"
    registre.parent.mkdir(parents=True)
    registre.write_text(
        f"{nb_old.relative_to(tmp_path).as_posix()}\t"
        "MyIA.AI.Notebooks/Foo/Foo-77-Python.ipynb\t2026-12-13\ttemoin\n",
        encoding="utf-8")
    agg = tmp_path / "scripts" / "notebook_tools" / "pedagogy_density_baseline.json"
    data = json.loads(agg.read_text(encoding="utf-8"))
    data[nb_new.relative_to(tmp_path).as_posix()] = (
        data.pop(nb_old.relative_to(tmp_path).as_posix()))
    data["MyIA.AI.Notebooks/Foo/Foo-77-Python.ipynb"] = 100.0  # cle ajoutee
    agg.write_text(json.dumps(data, indent=2), encoding="utf-8")
    _commit_pr(tmp_path)
    text, rc = w.verdict("main", "pr", tmp_path)
    assert rc == w.EXIT_FROZEN_WRITE, text


# ---------------------------------------------------------------------------
# FORME D'APPEL REELLE DE LA CI (#34073) : l'arbre extrait est le commit de
# fusion de la PR, et la tete a mesurer est celle de la PR
# ---------------------------------------------------------------------------

AGG_DENSITE = "scripts/notebook_tools/pedagogy_density_baseline.json"
CLE_FOO = "MyIA.AI.Notebooks/Foo/Foo-01-Python.ipynb"
CLE_RENOMME = "MyIA.AI.Notebooks/Foo/Foo-01-Renomme-Python.ipynb"
CLE_FOO_02 = "MyIA.AI.Notebooks/Foo/Foo-02-Python.ipynb"
CLE_FOO_03 = "MyIA.AI.Notebooks/Foo/Foo-03-Python.ipynb"
CLE_BAR = "MyIA.AI.Notebooks/Bar/Bar-01-Python.ipynb"
#: Deux entrees qui ne bougent jamais : elles tiennent les hunks de la PR et
#: de ``main`` a distance l'un de l'autre, pour que la fusion soit propre.
AGG_BASE = {CLE_FOO: 100.0, CLE_FOO_02: 95.0, CLE_FOO_03: 90.0}


def _rev(repo: Path, rev: str) -> str:
    """SHA d'une revision du depot factice."""
    proc = subprocess.run(["git", "-C", str(repo), "rev-parse", rev],
                          check=True, capture_output=True, text=True,
                          encoding="utf-8", errors="replace")
    return proc.stdout.strip()


def _ecrire_agg(repo: Path, contenu: dict) -> None:
    """Ecrit l'agregat gele de densite (une entree par cle)."""
    agg = repo / AGG_DENSITE
    agg.parent.mkdir(parents=True, exist_ok=True)
    agg.write_text(json.dumps(contenu, indent=2), encoding="utf-8")


def _depot_de_fusion(tmp_path: Path, ecrit_pr: dict, ecrit_main: dict | None = None,
                     renomme: bool = False) -> tuple[str, str, str]:
    """Depot factice sous la FORME du job CI : la PR ecrit dans un agregat
    gele, ``main`` ecrit de son cote, et la PR est fusionnee dans ``main`` par
    un commit a DEUX PARENTS -- ce que GitHub met dans ``refs/pull/<N>/merge``
    et que le job extrait.

    ``renomme`` : la PR renomme en plus le carnet ``Foo-01-Python`` (``git
    mv``), si bien que le deplacement de sa cle est atteste par le diff.
    ``ecrit_main`` a ``None`` : ``main`` avance sur un autre fichier et laisse
    l'agregat gele intact.
    Renvoie ``(tete de PR, commit de fusion, pointe de main)`` ; ``HEAD`` est
    le commit de fusion et ``main`` reste a sa pointe (comme ``origin/main``
    d'un depot ou la PR n'est pas encore fusionnee).
    """
    _git(tmp_path, "init", "-q", "-b", "main")
    _git(tmp_path, "config", "user.email", "temoin@test")
    _git(tmp_path, "config", "user.name", "temoin")
    nb_old = tmp_path / CLE_FOO
    nb_old.parent.mkdir(parents=True)
    # contenu suffisant pour que la detection -M de git reconnaisse le renommage
    nb_old.write_text("cellule-de-contenu-pour-la-similarite " * 20, encoding="utf-8")
    _ecrire_agg(tmp_path, AGG_BASE)
    _git(tmp_path, "add", "-A")
    _git(tmp_path, "commit", "-q", "-m", "base")
    _git(tmp_path, "checkout", "-q", "-b", "pr")
    if renomme:
        _git(tmp_path, "mv", str(nb_old), str(tmp_path / CLE_RENOMME))
    _ecrire_agg(tmp_path, ecrit_pr)
    # Les messages different : deux commits de meme contenu, de meme message
    # et de meme seconde ont le meme SHA, et la fusion n'aurait rien a fusionner.
    _git(tmp_path, "add", "-A")
    _git(tmp_path, "commit", "-q", "-m", "la PR ecrit l'agregat")
    tete = _rev(tmp_path, "HEAD")
    _git(tmp_path, "checkout", "-q", "main")
    if ecrit_main is None:
        (tmp_path / "autre.md").write_text("x", encoding="utf-8")
    else:
        _ecrire_agg(tmp_path, ecrit_main)
    _git(tmp_path, "add", "-A")
    _git(tmp_path, "commit", "-q", "-m", "main ecrit l'agregat")
    pointe = _rev(tmp_path, "main")
    # La fusion de GitHub : commit a deux parents, sur une tete DETACHEE (la
    # branche `main` ne bouge pas -- la PR n'est pas fusionnee).
    _git(tmp_path, "checkout", "-q", "--detach", "main")
    _git(tmp_path, "merge", "--no-ff", "-q", "-m", "Merge pr into main", "pr")
    return tete, _rev(tmp_path, "HEAD"), pointe


def _assert_commit_de_fusion(tmp_path: Path, tete: str, fusion: str, pointe: str) -> None:
    """``HEAD`` est un commit a deux parents : la pointe de ``main``, puis la
    tete de PR -- la forme de ``refs/pull/<N>/merge``."""
    parents = subprocess.run(["git", "-C", str(tmp_path), "rev-list",
                              "--parents", "-n", "1", fusion],
                             check=True, capture_output=True, text=True,
                             encoding="utf-8", errors="replace").stdout.split()
    assert parents == [fusion, pointe, tete], "le commit de fusion n'a pas deux parents"
    assert _rev(tmp_path, "HEAD") == fusion


def _comme_le_registre(repo: Path, base: str, head_sha: str) -> tuple[int, str]:
    """Lance l'organe du depot factice avec l'argv DU REGISTRE, substitue par
    ``fast_lane.substitute`` comme le fait le moteur de la voie rapide
    (``head_sha`` = ``FAST_LANE_HEAD_SHA``, vide hors CI).

    L'organe est copie dans le depot factice : sa racine est le parent de son
    dossier ``scripts/ci``, donc le depot factice lui-meme.
    """
    fast_lane = pytest.importorskip("fast_lane")
    copie = repo / "scripts" / "ci" / ORGAN.name
    copie.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(ORGAN, copie)
    ctx = {"base_ref": base, "base_sha": "", "head_sha": head_sha,
           "pr_number": "", "repo": "", "base_json": "", "head_json": "",
           "merge_base": "", "pr_body_file": "", "name_status_file": ""}
    argv = fast_lane.substitute(_garde_du_registre()["argv"], ctx)
    argv = [sys.executable if tok == "python" else tok for tok in argv]
    proc = subprocess.run(argv, cwd=repo, capture_output=True, text=True,
                          encoding="utf-8", errors="replace")
    return proc.returncode, proc.stdout + proc.stderr


def test_forme_ci_mesure_la_pr_pas_l_arbre_de_fusion(tmp_path):
    """FORME D'APPEL REELLE DE LA CI : ``HEAD`` est le commit de fusion a deux
    parents que le job extrait.

    La PR ecrit une entree dans un agregat gele que ``main`` porte deja : dans
    l'arbre de fusion l'agregat est celui de la base et l'ecriture de la PR y
    est invisible. L'argv du registre doit donc passer la TETE DE PR -- sinon
    la garde ne voit pas ce que la PR ecrit."""
    ecrit = {**AGG_BASE, CLE_BAR: 7.0}
    tete, fusion, pointe = _depot_de_fusion(tmp_path, ecrit_pr=ecrit, ecrit_main=ecrit)
    _assert_commit_de_fusion(tmp_path, tete, fusion, pointe)
    # Temoin du defaut : mesure sur le commit de fusion, l'ecriture de la PR
    # est invisible (l'agregat de la fusion est celui de la base).
    rc_fusion, sortie_fusion = _comme_le_registre(tmp_path, "main", fusion)
    assert rc_fusion == w.EXIT_CLEAN, sortie_fusion
    # La forme du registre : la tete de PR -- l'ecriture de la PR est vue.
    rc, sortie = _comme_le_registre(tmp_path, "main", tete)
    assert rc == w.EXIT_FROZEN_WRITE, sortie
    assert AGG_DENSITE in sortie


def test_forme_ci_le_renommage_atteste_reste_vert(tmp_path):
    """La forme d'appel de la CI (``HEAD`` = fusion, ``--head`` = tete de PR)
    excuse un renommage atteste : la reference de la preuve est le point de
    divergence de la PR, imprime dans le verdict."""
    tete, fusion, pointe = _depot_de_fusion(
        tmp_path, renomme=True,
        ecrit_pr={CLE_RENOMME: 100.0, CLE_FOO_02: 95.0, CLE_FOO_03: 90.0},
        ecrit_main={**AGG_BASE, CLE_BAR: 7.0})
    _assert_commit_de_fusion(tmp_path, tete, fusion, pointe)
    rc, sortie = _comme_le_registre(tmp_path, "main", tete)
    assert rc == w.EXIT_CLEAN, sortie
    divergence = subprocess.run(["git", "-C", str(tmp_path), "merge-base",
                                 "--all", "main", tete], check=True,
                                capture_output=True, text=True,
                                encoding="utf-8", errors="replace").stdout.split()
    assert len(divergence) == 1 and divergence[0] not in (pointe, tete)
    assert f"reference de la preuve : {divergence[0]}" in sortie


def test_forme_ci_entree_ajoutee_reste_rouge(tmp_path):
    """TEMOIN NEGATIF, forme d'appel de la CI : une entree AJOUTEE a cote du
    renommage atteste reste rouge -- passer la tete de PR n'excuse rien."""
    tete, fusion, pointe = _depot_de_fusion(
        tmp_path, renomme=True,
        ecrit_pr={CLE_RENOMME: 100.0, CLE_FOO_02: 95.0, CLE_FOO_03: 90.0,
                  CLE_BAR: 7.0},
        ecrit_main=None)
    _assert_commit_de_fusion(tmp_path, tete, fusion, pointe)
    rc, sortie = _comme_le_registre(tmp_path, "main", tete)
    assert rc == w.EXIT_FROZEN_WRITE, sortie


def test_hors_ci_sans_tete_l_organe_lit_head(tmp_path):
    """Hors CI, ``FAST_LANE_HEAD_SHA`` est vide : le registre retire le
    drapeau et l'organe lit ``HEAD`` -- la forme de l'appel local."""
    nb_old = _make_rename_repo(tmp_path)
    _renomme_sur_pr(tmp_path, nb_old, entree_neuve=False)
    _git(tmp_path, "checkout", "-q", "--detach", "pr")
    rc, sortie = _comme_le_registre(tmp_path, "main", "")
    assert rc == w.EXIT_CLEAN, sortie


def test_reference_employee_est_imprimee_dans_le_verdict(tmp_path):
    """La reference employee (le point de divergence) est IMPRIMEE : un
    verdict sans sa reference n'est pas auditable."""
    (tmp_path / "cas_vert").mkdir()
    (tmp_path / "cas_rouge").mkdir()
    _renomme_sur_pr(tmp_path / "cas_vert", _make_rename_repo(tmp_path / "cas_vert"),
                    entree_neuve=False)
    divergence = subprocess.run(["git", "-C", str(tmp_path / "cas_vert"),
                                  "merge-base", "--all", "main", "pr"], check=True,
                                 capture_output=True, text=True,
                                 encoding="utf-8", errors="replace").stdout.split()
    assert len(divergence) == 1
    texte_vert, rc = w.verdict("main", "pr", tmp_path / "cas_vert")
    assert rc == w.EXIT_CLEAN, texte_vert
    assert f"reference de la preuve : {divergence[0]}" in texte_vert
    _renomme_sur_pr(tmp_path / "cas_rouge",
                    _make_rename_repo(tmp_path / "cas_rouge"), entree_neuve=True)
    texte_rouge, rc = w.verdict("main", "pr", tmp_path / "cas_rouge")
    assert rc == w.EXIT_FROZEN_WRITE, texte_rouge
    assert "reference de la preuve :" in texte_rouge


def test_point_de_divergence_illisible_refuse_et_ne_se_rabat_pas(tmp_path):
    """P2-1 : quand git ne rend aucun point de divergence, la garde REFUSE
    (EXIT_UNREADABLE) et le dit. Elle ne se rabat pas en silence sur la
    pointe de la base -- repli qui rougissait la PR sans rien dire."""
    _renomme_sur_pr(tmp_path, _make_rename_repo(tmp_path), entree_neuve=False)

    def runner_sans_merge_base(cmd, timeout=None):
        if "merge-base" in cmd:
            return 1, "", "fatal: Not a valid object name pr"
        return w.run_subprocess(cmd, timeout=timeout)

    assert w.common_bases("main", "pr", tmp_path, runner_sans_merge_base) is None
    texte, rc = w.verdict("main", "pr", tmp_path, runner_sans_merge_base)
    assert rc == w.EXIT_UNREADABLE, texte
    assert "UNREADABLE" in texte and "merge-base" in texte


def test_plusieurs_points_de_divergence_refuses(tmp_path):
    """P2-2 : un historique croise (les deux branches fusionnees l'une avec
    l'autre) donne DEUX points de divergence. La garde n'en choisit aucun :
    elle refuse, et nomme les deux."""
    nb_old = _make_rename_repo(tmp_path)
    nb_new = nb_old.with_name("Foo-01-Renomme-Python.ipynb")
    _git(tmp_path, "mv", str(nb_old), str(nb_new))
    agg = tmp_path / AGG_DENSITE
    data = json.loads(agg.read_text(encoding="utf-8"))
    data[nb_new.relative_to(tmp_path).as_posix()] = data.pop(
        nb_old.relative_to(tmp_path).as_posix())
    agg.write_text(json.dumps(data, indent=2), encoding="utf-8")
    _commit_pr(tmp_path)
    pr1 = _rev(tmp_path, "pr")
    _git(tmp_path, "checkout", "-q", "main")
    (tmp_path / "autre.md").write_text("x", encoding="utf-8")
    _commit_pr(tmp_path)
    main1 = _rev(tmp_path, "main")
    # Croise : `main` fusionne la PR, la PR fusionne le commit de `main`.
    _git(tmp_path, "merge", "--no-ff", "-q", "-m", "main fusionne pr", "pr")
    croise_main = _rev(tmp_path, "HEAD")
    _git(tmp_path, "checkout", "-q", "pr")
    _git(tmp_path, "merge", "--no-ff", "-q", "-m", "pr fusionne main", main1)
    data = json.loads(agg.read_text(encoding="utf-8"))
    data["MyIA.AI.Notebooks/Foo/Foo-02-Python.ipynb"] = 55.0
    agg.write_text(json.dumps(data, indent=2), encoding="utf-8")
    _commit_pr(tmp_path)
    croise_pr = _rev(tmp_path, "HEAD")
    bases = w.common_bases(croise_main, croise_pr, tmp_path)
    assert sorted(bases or []) == sorted([pr1, main1])
    texte, rc = w.verdict(croise_main, croise_pr, tmp_path)
    assert rc == w.EXIT_UNREADABLE, texte
    assert "2 points de divergence" in texte
