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


def test_garde_cablee_sur_les_trois_geles():
    """Structurelle : la garde de la voie rapide se declenche sur les trois
    geles et invoque le temoin -- un temoin non cable est un temoin absent.
    Sur les PR elle y tourne depuis la tranche 61 de #25510 ; le workflow
    autonome garde la relance manuelle et doit invoquer le meme organe."""
    yaml = pytest.importorskip("yaml")
    registre = CI_DIR / "fast_lane_registry.d"
    gardes = yaml.safe_load((registre / "tranche61.yaml").read_text(encoding="utf-8"))["guards"]
    (garde,) = [g for g in gardes if g["name"] == "No writes to frozen aggregates (#30822)"]
    for frozen in w.FROZEN_AGGREGATES:
        assert frozen in garde["paths"], f"chemin gele absent des paths: {frozen}"
    assert garde["blocking"] and not garde.get("warn_rc")
    assert "scripts/ci/check_frozen_aggregates.py" in garde["argv"]
    assert garde["argv"][garde["argv"].index("--base") + 1] == "{base_ref}"
    text = WORKFLOW.read_text(encoding="utf-8")
    assert "check_frozen_aggregates.py" in text
    assert "origin/" in text and "--head HEAD" in text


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
