#!/usr/bin/env python3
"""Tests du garde des pages derivees de l'arbre Lean (#24183, #23097).

Le garde est **lui-meme** un predicat de derive : il doit donc etre teste sur
des **jeux synthetiques** (un faux generateur dans un depot temporaire), et
non sur l'etat live du depot. Un test qui verifie l'etat live n'a pas de
valeur : il reproduirait exactement le defaut qu'on veut supprimer (un test
global qui rougit selon l'etat de `main`).

Les cas couverts :
  * une page conforme ne derive pas ;
  * une page divergente derive, et le motif est nomme ;
  * un generateur absent, une page absente : « je n'ai pas pu lire » n'est pas
    « c'est conforme » ;
  * un generateur qui expire est traite comme une divergence, pas comme un
    succes ;
  * sur un clone **shallow**, la mesure est `non_mesurable` pour les
    generateurs qui lisent l'historique -- et pour eux seuls (mesure du
    2026-11-05 : la page et sa verification partagent la troncature, donc le
    `--check` local s'auto-confirme pendant que la porte CI rougit).

Usage :
    python scripts/lean/tests/test_check_lean_derived_pages.py
    python -m pytest scripts/lean/tests/test_check_lean_derived_pages.py -q
"""

from __future__ import annotations

import contextlib
import importlib.util
import io
import json
import subprocess
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[3]


def _load_module():
    """Charge le garde par son chemin (le script vit hors du paquet)."""
    path = REPO_ROOT / "scripts" / "lean" / "check_lean_derived_pages.py"
    spec = importlib.util.spec_from_file_location("check_lean_derived_pages", path)
    module = importlib.util.module_from_spec(spec)
    sys.modules["check_lean_derived_pages"] = module
    spec.loader.exec_module(module)
    return module


mod = _load_module()

GEN = "scripts/lean/lean_theorem_duplicates.py"
PAGE = "docs/reference/lean-theorem-duplicates.md"


def _fake_repo(tmp_path: Path, *, rc: int, with_page: bool = True,
               with_generator: bool = True) -> Path:
    """Depot temporaire avec un faux generateur et (ou non) sa page."""
    repo = tmp_path / "repo"
    repo.mkdir()
    if with_generator:
        gen = repo / GEN
        gen.parent.mkdir(parents=True, exist_ok=True)
        gen.write_text(
            "import sys\n"
            "sys.exit(%d)\n" % rc,
            encoding="utf-8")
    if with_page:
        page = repo / PAGE
        page.parent.mkdir(parents=True, exist_ok=True)
        page.write_text("page de test\n", encoding="utf-8")
    return repo


def test_une_page_conforme_ne_derive_pas(tmp_path):
    repo = _fake_repo(tmp_path, rc=0)
    got = mod._run_check(GEN, timeout=30, repo_root=repo)
    assert got["drifted"] is False
    assert got["rc"] == 0
    assert got["page"].endswith("lean-theorem-duplicates.md")


def test_une_page_divergente_derive_et_le_motif_est_nomme(tmp_path):
    repo = _fake_repo(tmp_path, rc=1)
    got = mod._run_check(GEN, timeout=30, repo_root=repo)
    assert got["drifted"] is True
    assert got["rc"] == 1
    assert got["detail"], "le motif de la divergence doit etre nomme"


def test_un_generateur_absent_n_est_pas_conforme(tmp_path):
    """« je n'ai pas pu lire » n'est pas « c'est conforme » : un generateur
    absent ne rend pas la page conforme."""
    repo = _fake_repo(tmp_path, rc=0, with_generator=False)
    got = mod._run_check(GEN, timeout=30, repo_root=repo)
    assert got["drifted"] is True
    assert "absent" in got["detail"]


def test_une_page_absente_derive(tmp_path):
    repo = _fake_repo(tmp_path, rc=0, with_page=False)
    got = mod._run_check(GEN, timeout=30, repo_root=repo)
    assert got["drifted"] is True
    assert "absente" in got["detail"]


def test_un_generateur_qui_expire_est_signale_sans_bloquer(tmp_path):
    """Un generateur qui depasse le delai n'est PAS un defaut de la page : le
    verdict doit dire qu'il n'a pas pu verifier, sans condamner la PR. C'est
    la distinction entre « la page diverge » et « la machine n'a pas eu le
    temps » -- sans elle, une page lente bloquerait les PRs Lean sans dire
    pourquoi."""
    repo = _fake_repo(tmp_path, rc=0)
    # Un generateur qui dort plus longtemps que le delai accorde.
    gen = repo / GEN
    gen.write_text("import time\ntime.sleep(30)\n", encoding="utf-8")
    got = mod._run_check(GEN, timeout=1, repo_root=repo)
    assert got["status"] == "expiree"
    assert got["drifted"] is False
    assert "expiree" in got["detail"]


# --- le prealable d'historique : un clone shallow ne mesure rien -------------

IMMUNE = "scripts/lean/lean_theorem_duplicates.py"


def _git(cwd: Path, *args: str) -> None:
    subprocess.run(["git", "-C", str(cwd), *args], capture_output=True,
                   text=True, encoding="utf-8", errors="replace", check=True)


def _git_repo_with_history(tmp_path: Path, name: str = "origin") -> Path:
    """Un depot git a deux commits (donc clonable en profondeur 1)."""
    ident = ("-c", "user.email=test@example.invalid", "-c", "user.name=test")
    repo = tmp_path / name
    repo.mkdir()
    _git(repo, "init", "-q", "-b", "main")
    _git(repo, *ident, "commit", "-q", "--allow-empty", "-m", "premier")
    (repo / "trace.txt").write_text("x\n", encoding="utf-8")
    _git(repo, "add", "trace.txt")
    _git(repo, *ident, "commit", "-q", "-m", "second")
    return repo


def _shallow_clone(origin: Path, dest: Path) -> Path:
    subprocess.run(["git", "clone", "--depth", "1", "-q",
                    origin.as_uri(), str(dest)],
                   capture_output=True, text=True, encoding="utf-8",
                   errors="replace", check=True)
    return dest


def _write_page_pair(root: Path, generator: str, rc: int = 0) -> None:
    gen = root / generator
    gen.parent.mkdir(parents=True, exist_ok=True)
    gen.write_text("import sys\nsys.exit(%d)\n" % rc, encoding="utf-8")
    page = root / dict(mod.PAGES)[generator]
    page.parent.mkdir(parents=True, exist_ok=True)
    page.write_text("page de test\n", encoding="utf-8")


def test_un_clone_shallow_rend_la_mesure_non_mesurable(tmp_path):
    """Mesure du 2026-11-05 : une page regeneree sur un clone shallow portait
    35 fois la date de frontiere a la place des vraies dates de naissance, et
    le `--check` local rendait CONFORME -- le generateur et la page partageaient
    la troncature. Le garde doit refuser de conclure, et nommer la reparation
    (reparer l'historique, pas regenerer la page)."""
    origin = _git_repo_with_history(tmp_path)
    assert mod.shallow_clone_detail(origin) is None, \
        "un historique complet ne doit pas etre declare tronque"
    shallow = _shallow_clone(origin, tmp_path / "shallow")
    assert mod.shallow_clone_detail(shallow) is not None

    by_gen = {r["generator"]: r for r in
              mod.check_all(timeout=30, repo_root=shallow)}
    assert mod.READS_HISTORY, "au moins un generateur lit l'historique"
    for generator in mod.READS_HISTORY:
        got = by_gen[generator]
        assert got["status"] == "non_mesurable"
        assert got["drifted"] is True, "« je n'ai pas pu mesurer » bloque"
        assert "unshallow" in got["detail"], \
            "le motif doit nommer la reparation"


def test_un_clone_shallow_ne_bloque_que_les_generateurs_qui_lisent_l_historique(
        tmp_path):
    """La troncature ne rend fausse que la lecture de `git log` : un generateur
    qui ne lit que `git ls-files` reste mesurable et ne doit pas etre bloque --
    le garde ne dit jamais plus fort que ce qu'il a mesure."""
    origin = _git_repo_with_history(tmp_path)
    shallow = _shallow_clone(origin, tmp_path / "shallow")
    _write_page_pair(shallow, IMMUNE, rc=0)
    _write_page_pair(shallow, "scripts/lean/lean_material_map.py", rc=0)

    by_gen = {r["generator"]: r for r in
              mod.check_all(timeout=30, repo_root=shallow)}
    assert by_gen[IMMUNE]["status"] == "conforme"
    assert by_gen[IMMUNE]["drifted"] is False
    assert by_gen["scripts/lean/lean_material_map.py"]["status"] == \
        "non_mesurable"


def test_un_depot_non_git_laisse_les_generateurs_conclure(tmp_path):
    """« je n'ai pas pu lire l'historique » n'est pas « l'historique est
    tronque » : hors depot git, la mesure revient aux generateurs."""
    repo = _fake_repo(tmp_path, rc=0)
    assert mod.shallow_clone_detail(repo) is None


def test_le_verdict_d_un_historique_tronque_n_accuse_pas_la_page():
    """Le verdict doit dire ce qui a ete mesure. « DIVERGENCE » accuserait la
    page d'un defaut dont la seule cause mesuree est la troncature -- et le
    geste `--write` enverrait la lane ecrire des dates fabriquees."""
    tronquee = [{"generator": "scripts/lean/lean_material_map.py",
                 "page": "docs/reference/lean-material-map.md",
                 "status": "non_mesurable", "drifted": True, "rc": None,
                 "duration_s": 0.0,
                 "detail": "historique TRONQUE : clone shallow -- `git fetch "
                           "--unshallow`, puis regenere la page."}]
    rc, out, err = _run_main([], tronquee)
    assert rc == 1
    assert "VERDICT: NON MESURABLE" in out
    assert "DIVERGENCE" not in out
    assert "--write" not in out, "ne jamais envoyer la lane regenerer ici"
    assert "unshallow" in out


def test_le_garde_couvre_les_pages_attendues():
    """Le garde doit couvrir les pages derivees de l'arbre Lean : une page
    ajoutee sans etre cablee ne serait jamais verifiee."""
    covered = {page for _, page in mod.PAGES}
    assert "docs/reference/lean-theorem-duplicates.md" in covered
    assert "docs/reference/lean-material-map.md" in covered
    # La table de maturite vit dans le README de la serie, pas dans
    # `docs/reference/` : une page derivee n'est pas forcement un document de
    # reference. Ce qui compte est qu'elle soit produite par un generateur.
    assert "MyIA.AI.Notebooks/SymbolicAI/Lean/README.md" in covered
    for generator, page in mod.PAGES:
        assert generator.endswith(".py")
        assert (page.startswith("docs/reference/")
                or (page.startswith("MyIA.AI.Notebooks/")
                    and page.endswith("/README.md"))), (
            "page derivee hors des deux emplacements canoniques : %s" % page)


# --- la sortie machine doit etre un FICHIER, pas un flux melange -----------

def _run_main(argv, monkeypatched_results):
    """Lance `main()` sur des resultats synthetiques.

    Les generateurs reels ne sont pas appeles : le test porte sur la FORME de
    la sortie, pas sur l'etat de l'arbre.
    """
    saved = mod.check_all
    mod.check_all = lambda timeout=900, repo_root=None: monkeypatched_results
    out, err = io.StringIO(), io.StringIO()
    try:
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            rc = mod.main(list(argv))
    finally:
        mod.check_all = saved
    return rc, out.getvalue(), err.getvalue()


def _one_conforme():
    return [{"generator": GEN, "page": PAGE, "status": "conforme",
             "drifted": False, "rc": 0, "duration_s": 0.1,
             "detail": "A JOUR : 41 lacs"}]


def test_le_mode_json_ecrit_un_json_PARSABLE_sur_stdout():
    """Regression (mesure du 2026-11-03) : la porte CI a echoue sur un
    `json.load` alors que le verdict etait « CONFORME (2 pages) » -- la ligne
    de verdict sortait sur stdout, APRES le JSON. Le rapport ecrit sur disque
    etait donc un fichier casse : un garde vert, une porte rouge.

    stdout doit etre un JSON parsable, et rien d'autre."""
    rc, out, err = _run_main(["--json"], _one_conforme())
    assert rc == 0
    data = json.loads(out)  # leve si stdout est contamine
    assert data["n_pages"] == 1
    assert data["drifted"] is False
    assert "VERDICT" not in out
    assert "VERDICT" in err, "le verdict reste lisible (stderr)"


def test_le_verdict_dune_divergence_part_sur_stderr_en_mode_json():
    """Meme contrat pour le verdict bloquant : il ne doit jamais contaminer
    le rapport machine."""
    divergente = [{"generator": GEN, "page": PAGE, "status": "divergente",
                   "drifted": True, "rc": 1, "duration_s": 0.1,
                   "detail": "la page ne suit plus l'arbre"}]
    rc, out, err = _run_main(["--json"], divergente)
    assert rc == 1
    data = json.loads(out)
    assert data["drifted"] is True
    assert "DIVERGENCE" in err
    assert "DIVERGENCE" not in out


def test_le_mode_humain_ecrit_le_verdict_sur_stdout():
    """Hors mode `--json`, le verdict reste sur stdout : c'est la sortie
    lue par un humain."""
    rc, out, err = _run_main([], _one_conforme())
    assert rc == 0
    assert "VERDICT: CONFORME" in out
    assert err == ""


def test_un_generateur_qui_ne_pas_mesurer_est_classe_mesure_impossible(tmp_path):
    """rc=2 : le generateur a dit « je n'ai pas pu mesurer » (organe amont
    injoignable). Ce n'est PAS une divergence de l'arbre.

    Le geste propose compte autant que la classification : la page sur disque
    n'a pas ete modifiee, donc la regeneree y ecrirait une MESURE DEGRADEE
    (colonne de couverture a `hors matrice` pour tous les lacs). Nommer
    `--write` ici renverrait la lane droit dans le piege."""
    repo = _fake_repo(tmp_path, rc=2)
    got = mod._run_check(GEN, timeout=30, repo_root=repo)
    assert got["status"] == "mesure_impossible"
    assert got["drifted"] is True
    assert got["rc"] == 2


def test_le_verdict_n_accuse_pas_l_arbre_quand_la_mesure_est_impossible():
    """Une mesure impossible ne se lit pas comme une divergence : le verdict
    doit nommer la machine, pas la page."""
    impossible = [{"generator": GEN, "page": PAGE,
                   "status": "mesure_impossible", "drifted": True, "rc": 2,
                   "duration_s": 0.1,
                   "detail": "Cause : timeout de 1800 s"}]
    rc, out, err = _run_main(["--json"], impossible)
    assert rc == 1
    data = json.loads(out)
    assert data["mesure_impossible"] is True
    assert "MESURE IMPOSSIBLE" in err
    assert "DIVERGENCE" not in err
    assert "NON MESURABLE" not in err, "le clone shallow n'est pas la cause"


def test_le_mode_humain_propose_le_bon_geste_quand_la_mesure_est_impossible():
    """Le geste doit etre « ne pas regenerer ici », jamais `--write`."""
    impossible = [{"generator": GEN, "page": PAGE,
                   "status": "mesure_impossible", "drifted": True, "rc": 2,
                   "duration_s": 0.1,
                   "detail": "Cause : timeout de 1800 s"}]
    rc, out, err = _run_main([], impossible)
    assert rc == 1
    assert "MESURE IMPOSSIBLE" in out
    assert err == "", "en mode humain, le verdict reste sur stdout"
    assert "--write" not in out, "ne jamais envoyer la lane regenerer ici"
    assert "NE PAS regenerer" in out


# --- le mode detecteur (#30822) : nommer, jamais rougir -----------------------
#
# Les pages derivees appartiennent au bot de regeneration. Sur une branche de
# PR, l'organe ne dit plus « regenere ici » -- c'est precisement ce qui mettait
# deux PR en conflit sur la meme page -- il nomme le proprietaire et le geste.
# Chaque test tient un cas reel du scan de #30822.

PAGE_MIXTE = "MyIA.AI.Notebooks/SymbolicAI/Lean/README.md"
LAKE = "MyIA.AI.Notebooks/Sudoku/sudoku_lean/Sudoku/Uniqueness.lean"
GENERATEUR = "scripts/lean/lean_material_map.py"


def _resultat(status: str, page: str = PAGE,
              drifted: bool | None = None) -> dict:
    """Une verification synthetique, dans la forme exacte de `_run_check`."""
    if drifted is None:
        drifted = status != "conforme" and status != "expiree"
    return {"generator": GEN, "page": page, "status": status,
            "drifted": drifted, "rc": None if status != "conforme" else 0,
            "duration_s": 0.1, "detail": "detail de test"}


def _run_advisory(argv, fichiers, results):
    """Lance `main()` en mode advisory sur des fichiers propres synthetiques.

    Rend `(rc, stdout, stderr, generateurs_interroges)`. Le dernier terme est
    le temoin du cout : une PR qui n'a rien a mesurer ne doit pas payer les
    generateurs (`lean_material_map.py --check` depasse les 397 s).
    """
    appeles = []
    saved_check, saved_fichiers = mod.check_all, mod.fichiers_propres

    def _check(timeout=900, repo_root=None):
        appeles.append(timeout)
        return results

    mod.check_all = _check
    mod.fichiers_propres = lambda repo, base: fichiers
    out, err = io.StringIO(), io.StringIO()
    try:
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            rc = mod.main(list(argv))
    finally:
        mod.check_all, mod.fichiers_propres = saved_check, saved_fichiers
    return rc, out.getvalue(), err.getvalue(), bool(appeles)


def _lignes_annotation(sortie: str) -> list:
    return [ligne for ligne in sortie.splitlines() if ligne.startswith("::")]


def test_advisory_sort_toujours_zero_quelle_que_soit_la_derivee():
    """Un detecteur advisory ne peut pas rougir : ni la derive causee (qui
    bloquait avant #30822), ni un statut de machine (qui bloque encore en mode
    fail-closed, celui du cron) ne rendent un code de sortie non nul."""
    cas = [
        [_resultat("conforme")],
        [_resultat("divergente")],
        [_resultat("non_mesurable")],
        [_resultat("mesure_impossible")],
        [_resultat("illisible")],
        [_resultat("expiree")],
    ]
    for results in cas:
        rc, out, err, _ = _run_advisory(
            ["--advisory", "--base", "origin/main"], [GENERATEUR], results)
        assert rc == 0, (results[0]["status"], rc)
        assert _lignes_annotation(out), (
            "un detecteur muet se lirait comme une verification : %s"
            % results[0]["status"])
        assert err == ""


def test_le_mode_fail_closed_bloque_toujours_une_derivee_causee():
    """Le contrat du cron ne bouge pas : sans `--advisory`, une derivee causee
    rend 1. C'est ce mode que `derived-pages-cron.yml` interroge en
    post-condition, sur l'arbre regenere, avant de pousser."""
    causee = _resultat("divergente")
    causee["attribution"] = {"verdict": "causee", "bloquant": True,
                             "fichiers_entree": [LAKE]}
    rc, out, err = _run_main([], [causee])
    assert rc == 1
    assert "VERDICT: DIVERGENCE" in out


def test_une_pr_qui_ecrit_une_page_generee_est_invitee_a_la_retirer():
    """Le cas qui mettait les PR en conflit : la branche porte la page
    regeneree. L'organe nomme la page, le proprietaire et le geste -- et
    n'interroge aucun generateur : la reponse ne depend pas de la mesure."""
    rc, out, err, interroges = _run_advisory(
        ["--advisory", "--base", "origin/main"], [PAGE, LAKE], [])
    assert rc == 0
    assert interroges is False
    assert "::warning" in out
    assert "ecrites par cette PR" in out
    assert PAGE in out
    assert "#30822" in out and "derived-pages-cron.yml" in out
    assert "Retirez-la de la branche" in out
    assert "--write" not in out, "ne jamais envoyer la branche regenerer ici"
    # La seconde annonce ne doit pas contredire la premiere : elle dit ce qui
    # n'a pas ete mesure, pas ce que la PR n'ecrit pas (elle l'ecrit).
    assert "n'ecrit ni les pages" not in out
    assert "rien a mesurer" in out


def test_une_page_mixte_ne_recoit_pas_l_ordre_de_retirer_la_page():
    """Le README de la serie Lean est un fichier MIXTE : le generateur n'y
    reecrit que la table de maturite, le reste est edite a la main -- un carnet
    neuf y ajoute sa ligne de navigation. « Retirez la page » jetterait cette
    ligne avec la table."""
    assert mod.PAGE_MIXTE == PAGE_MIXTE
    rc, out, err, interroges = _run_advisory(
        ["--advisory", "--base", "origin/main"], [PAGE_MIXTE], [])
    assert rc == 0
    assert interroges is False
    assert "::warning" in out
    assert "table regeneree sur la branche" in out
    assert "MIXTE" in out
    assert "remettez cette section a l'etat de la base" in out
    assert "Retirez-la de la branche" not in out


def test_une_pr_qui_ne_touche_que_des_entrees_n_est_pas_mesuree():
    """Le cas le plus frequent de la tour Sudoku : la PR ajoute une preuve.
    La derive de la carte est attendue par construction, et le bot la repare
    sur `main` -- l'organe rend une annotation et ne paie pas la mesure."""
    rc, out, err, interroges = _run_advisory(
        ["--advisory", "--base", "origin/main"], [LAKE], [])
    assert rc == 0
    assert interroges is False, "une PR sans generateur ni page n'a rien a mesurer"
    annotations = _lignes_annotation(out)
    assert len(annotations) == 1
    assert annotations[0].startswith("::notice")
    assert "rien a faire sur cette branche" in out
    assert "Ne pas les regenerer sur la branche" in out
    assert "derived-pages-cron.yml" in out
    # « non mesure » ne se dit jamais « conforme ».
    assert "conforme" not in out


def test_une_pr_qui_touche_un_generateur_fait_mesurer_les_pages():
    """Controle du GENERATEUR : une PR qui modifie `lean_*.py` est la seule
    pour laquelle interroger la page sur la branche apprend quelque chose."""
    rc, out, err, interroges = _run_advisory(
        ["--advisory", "--base", "origin/main"],
        [GENERATEUR, LAKE], [_resultat("divergente")])
    assert rc == 0
    assert interroges is True
    assert "derive causee par cette PR" in out
    assert "ne pas la regenerer sur la branche" in out


def test_une_derivee_heritee_est_nommee_sans_etre_imputee():
    """Le vocabulaire d'attribution reste couvert : une derive `heritee` rendue
    par la mesure est nommee pour telle -- la branche n'en est pas accusee.
    (Sur le chemin de `_advisory`, un generateur touche est une entree, donc
    la derive y est `causee` ; le cas herite se teste au niveau de la fonction
    qui fabrique les annotations.)"""
    heritee = _resultat("divergente")
    heritee["attribution"] = {"verdict": "heritee", "bloquant": False,
                              "fichiers_entree": []}
    annotations = mod.notices_advisory([heritee], [GENERATEUR])
    assert len(annotations) == 1
    niveau, titre, corps = annotations[0]
    assert niveau == "notice"
    assert "derive heritee" in titre
    assert "heritee de la base" in corps


def test_advisory_sans_base_mesure_et_rend_le_verdict_absolu():
    """`workflow_dispatch` : pas de base, donc pas d'attribution -- on mesure
    quand même, et l'annotation dit « non attribuable » au lieu de se taire."""
    rc, out, err, interroges = _run_advisory(
        ["--advisory"], None, [_resultat("divergente")])
    assert rc == 0
    assert interroges is True
    assert "derive nommee" in out


def test_une_base_illisible_ne_se_lit_pas_comme_rien_a_faire():
    """`fichiers_propres` rend `None` quand la base n'a pas pu etre lue.
    Confondre « je n'ai pas pu lire » avec « la PR n'ecrit rien » passerait
    une page ecrite pour une page saine : l'organe mesure et le dit."""
    rc, out, err, interroges = _run_advisory(
        ["--advisory", "--base", "origin/inexistante"], None,
        [_resultat("conforme")])
    assert rc == 0
    assert interroges is True
    assert "base illisible" in out
    assert "rien a faire sur cette branche" not in out


def test_les_pages_conformes_donnent_une_seule_annotation():
    rc, out, err, _ = _run_advisory(
        ["--advisory", "--base", "origin/main"],
        [GENERATEUR], [_resultat("conforme"), _resultat("conforme")])
    assert rc == 0
    annotations = _lignes_annotation(out)
    assert len(annotations) == 1
    assert annotations[0].startswith("::notice")
    assert "2 page(s) derivee(s) conforme(s)" in out


def test_une_page_non_mesuree_est_annoncee_pour_telle():
    """« je n'ai pas pu mesurer » n'est jamais « conforme » : un statut de
    machine reste une annotation `warning`, meme sans effet de blocage."""
    for status in ("non_mesurable", "mesure_impossible", "illisible"):
        rc, out, err, _ = _run_advisory(
            ["--advisory", "--base", "origin/main"],
            [GENERATEUR], [_resultat(status)])
        assert rc == 0
        assert "::warning" in out, status
        assert "non mesuree" in out, status
        assert "conforme" not in out, status
        assert "post-condition du cron reste, elle, bloquante" in out


def test_les_annotations_tiennent_sur_une_ligne_et_sont_echappees():
    """Un `%` ou un retour ligne dans un detail casserait la commande de
    workflow : chaque annotation est une ligne, et les caracteres sont codes."""
    detail = "100 % des lacs\nsur deux lignes"
    results = [{"generator": GEN, "page": PAGE, "status": "non_mesurable",
                "drifted": True, "rc": None, "duration_s": 0.1,
                "detail": detail}]
    rc, out, err, _ = _run_advisory(
        ["--advisory", "--base", "origin/main"], [GENERATEUR], results)
    assert rc == 0
    annotations = _lignes_annotation(out)
    assert len(annotations) == 1
    assert "%25" in annotations[0] and "%0A" in annotations[0]
    assert "\n" not in annotations[0]
    assert "100 % des lacs" not in out


def test_advisory_et_json_sont_exclusifs():
    """Le rapport JSON est le mode fail-closed du cron (stdout = un fichier) ;
    le detecteur parle au runner par stdout. Melanger les deux redonnait le
    defaut du 2026-11-03 : un rapport casse, un garde vert, une porte rouge."""
    try:
        mod.main(["--json", "--advisory"])
    except SystemExit as exc:
        assert exc.code == 2
    else:
        raise AssertionError("argparse devait refuser --json avec --advisory")


def test_advisory_figure_dans_l_aide_que_le_workflow_sonde():
    """Le workflow sonde `--help` pour `--advisory` (#30004) : le drapeau doit
    y paraître, sinon le sondage croit a une tete anterieure et ne mesure
    jamais rien -- sur toutes les PR."""
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        try:
            mod.main(["--help"])
        except SystemExit as exc:
            assert exc.code == 0
    assert "--advisory" in out.getvalue()


# --- casse contre derive (#30869) -------------------------------------------
#
# Un `--check` non nul ne dit pas si la page a derive ou si le generateur
# s'est casse : les deux rendent rc=1. Les deux temoins ci-dessous sont
# falsifiables dans les deux sens : une derive simple doit rester `divergente`
# (sinon le job bloquant rougirait toute page perimee), et un generateur qui
# leve doit etre `casse` (sinon la PR mergerait verte avec un outil casse).

DERIVE = """import json, sys
if "--help" in sys.argv:
    print("--json  --check"); sys.exit(0)
if "--json" in sys.argv:
    print(json.dumps({"mesure": 1})); sys.exit(0)
print("PERIMEE : la page diverge"); sys.exit(1)
"""

CASSE = """import sys
if "--help" in sys.argv:
    print("--json  --check"); sys.exit(0)
raise RuntimeError("boum du generateur")
"""

CASSE_SANS_JSON = """import sys
if "--help" in sys.argv:
    print("--check"); sys.exit(0)
raise RuntimeError("boum sans mode machine")
"""


def _fake_repo_avec_script(tmp_path: Path, source: str) -> Path:
    """Depot temporaire dont le generateur suit un contrat scripte."""
    repo = tmp_path / "repo"
    repo.mkdir()
    gen = repo / GEN
    gen.parent.mkdir(parents=True, exist_ok=True)
    gen.write_text(source, encoding="utf-8")
    page = repo / PAGE
    page.parent.mkdir(parents=True, exist_ok=True)
    page.write_text("page de test\n", encoding="utf-8")
    return repo


def test_une_derive_reste_divergente_et_n_est_pas_une_casse(tmp_path):
    repo = _fake_repo_avec_script(tmp_path, DERIVE)
    got = mod._run_check(GEN, timeout=30, repo_root=repo)
    assert got["status"] == "divergente"
    assert got["casse"] is False
    assert got["drifted"] is True


def test_la_sonde_json_lit_la_mesure_meme_quand_la_page_derive(tmp_path):
    """La sonde ne juge pas la page : elle publie le modele. Un JSON lisible
    veut dire « la mesure est faite », donc la derive n'est pas une casse."""
    repo = _fake_repo_avec_script(tmp_path, DERIVE)
    mesure, detail = mod._sonde_mesure(
        GEN, repo / GEN, repo, timeout=30)
    assert mesure is True
    assert detail == ""


def test_un_generateur_qui_leve_est_une_casse_pas_une_derive(tmp_path):
    repo = _fake_repo_avec_script(tmp_path, CASSE)
    got = mod._run_check(GEN, timeout=30, repo_root=repo)
    assert got["status"] == "casse", (
        "un traceback classe `divergente` blanchirait la casse (#30869)")
    assert got["casse"] is True
    assert "boum" in got["detail"]


def test_un_generateur_sans_mode_json_est_casse_au_traceback(tmp_path):
    """Repli : un generateur qui n'annonce pas `--json` ne peut pas etre sonde
    par le mode machine -- un traceback reste un temoin suffisant."""
    repo = _fake_repo_avec_script(tmp_path, CASSE_SANS_JSON)
    got = mod._run_check(GEN, timeout=30, repo_root=repo)
    assert got["status"] == "casse"
    assert got["casse"] is True


def test_un_generateur_absent_compte_comme_une_casse(tmp_path):
    """Le generateur attendu a disparu : l'organe ne peut plus mesurer du tout.
    Ce n'est pas une derive de page."""
    repo = _fake_repo(tmp_path, rc=0, with_generator=False)
    got = mod._run_check(GEN, timeout=30, repo_root=repo)
    assert got["casse"] is True


def test_une_page_absente_n_est_pas_une_casse_de_generateur(tmp_path):
    repo = _fake_repo(tmp_path, rc=0, with_page=False)
    got = mod._run_check(GEN, timeout=30, repo_root=repo)
    assert got["casse"] is False


def _run_generateur_casse(argv, fichiers, results):
    """Lance `main()` dans le mode bloquant sur des fichiers synthetiques."""
    appeles = []
    saved_check, saved_fichiers = mod.check_all, mod.fichiers_propres

    def _check(timeout=900, repo_root=None):
        appeles.append(timeout)
        return results

    mod.check_all = _check
    mod.fichiers_propres = lambda repo, base: fichiers
    out, err = io.StringIO(), io.StringIO()
    try:
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            rc = mod.main(list(argv))
    finally:
        mod.check_all, mod.fichiers_propres = saved_check, saved_fichiers
    return rc, out.getvalue(), err.getvalue(), bool(appeles)


def test_une_casse_est_nommee_par_le_detecteur_sans_le_faire_rougir():
    """Le job advisory nomme la casse (elle a son job bloquant a cote), mais
    son contrat de sortie 0 ne bouge pas : il ne peut pas rougir."""
    casse = _resultat("casse")
    casse["casse"] = True
    rc, out, err, _ = _run_advisory(
        ["--advisory", "--base", "origin/main"], [GENERATEUR], [casse])
    assert rc == 0
    assert "casse" in out.lower()
    assert err == ""


def test_le_mode_bloquant_rougit_sur_la_casse():
    casse = _resultat("casse")
    casse["casse"] = True
    rc, out, err, _ = _run_generateur_casse(
        ["--generateur-casse", "--base", "origin/main"], [GENERATEUR], [casse])
    assert rc == 1, "une casse doit rougir le job bloquant"
    assert "::error" in out
    assert err == ""


def test_le_mode_bloquant_laisse_vert_une_derive_simple():
    """Le temoin symetrique : la derive reste advisory, elle ne doit jamais
    rougir ce job -- sinon les PR d'arbre Lean seraient bloquees de nouveau."""
    derive = _resultat("divergente")
    rc, out, err, _ = _run_generateur_casse(
        ["--generateur-casse", "--base", "origin/main"], [GENERATEUR], [derive])
    assert rc == 0
    assert "::error" not in out


def test_le_mode_bloquant_ne_paie_pas_la_mesure_sur_une_pr_d_entrees():
    """Une PR qui ne touche aucun generateur ne paie pas les 397 s."""
    rc, out, err, interroges = _run_generateur_casse(
        ["--generateur-casse", "--base", "origin/main"], [LAKE], [])
    assert rc == 0
    assert interroges is False, "aucune mesure ne doit etre lancee"


def test_le_mode_bloquant_mesure_quand_la_base_est_illisible():
    """Une panne de lecture ne doit pas blanchir une casse : on mesure."""
    casse = _resultat("casse")
    casse["casse"] = True
    rc, out, err, interroges = _run_generateur_casse(
        ["--generateur-casse", "--base", "origin/inexistante"], None, [casse])
    assert rc == 1
    assert interroges is True


def test_le_mode_bloquant_figure_dans_l_aide_que_le_workflow_sonde():
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        try:
            mod.main(["--help"])
        except SystemExit as exc:
            assert exc.code == 0
    assert "--generateur-casse" in out.getvalue()


def test_le_mode_json_expose_la_casse_au_niveau_racine():
    casse = _resultat("casse")
    casse["casse"] = True
    rc, out, err = _run_main(["--json"], [casse])
    assert rc == 1
    data = json.loads(out)
    assert data["casse"] is True
    assert data["casses"] == [GEN]
    assert data["bloquant"] is True
    assert "GENERATEUR CASSE" in err


def main() -> int:
    import inspect
    import tempfile

    failures = []
    tests = [v for k, v in sorted(globals().items()) if k.startswith("test_")]
    for test in tests:
        # Les tests qui demandent un `tmp_path` (fixture pytest) en recoivent un
        # equivalent dans le runner direct ; ceux qui n'en veulent pas sont
        # appeles tels quels.
        kwargs = {}
        if "tmp_path" in inspect.signature(test).parameters:
            kwargs["tmp_path"] = Path(tempfile.mkdtemp())
        try:
            test(**kwargs)
        except AssertionError as exc:
            failures.append((test.__name__, str(exc)))
            print("ECHEC %s : %s" % (test.__name__, exc))
        else:
            print("OK    %s" % test.__name__)
    print("")
    print("%d/%d tests passent." % (len(tests) - len(failures), len(tests)))
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
