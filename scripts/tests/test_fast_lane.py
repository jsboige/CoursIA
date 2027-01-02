"""Tests du moteur de voie rapide (#11835).

Trois proprietes sont sous test, et deux d'entre elles existent parce que le
depot a deja paye leur violation ailleurs :

1. **La selection par chemin ne doit pas SOUS-selectionner.** Un motif qui
   rate ne leve pas d'erreur : il rend moins de gardes, donc un CI plus vert
   et plus rapide. C'est la forme de defaut la plus difficile a voir, et
   `**/*.ipynb` contre un fichier a la racine en est le cas exact.
2. **Un garde advisory ne doit JAMAIS rougir**, et ne doit pas non plus etre
   blanchi en `success` : son verdict est `neutral`, sinon on perd le signal
   dans un sens ou dans l'autre.
3. **La restauration de l'arbre apres la bascule de base est verifiee**, et
   son echec interrompt tout plutot que de publier des verdicts calcules sur
   un arbre inconnu.

Les cas positifs (un garde qui echoue doit produire `failure`) sont aussi
couverts : une suite ou tout passe serait indiscernable d'un moteur debranche.
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

CI_DIR = Path(__file__).resolve().parents[1] / "ci"
REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(CI_DIR))

import fast_lane  # noqa: E402
from fast_lane_registry import (  # noqa: E402
    FAST_LANE_NATIVE, PILOT, TRANCHE1, TRANCHE2, TRANCHE3, TRANCHE4,
    TRANCHE5, TRANCHE8, TRANCHE12, TRANCHE13, TRANCHE14, TRANCHE20, TRANCHE22,
    TRANCHE25, TRANCHE27, Guard, LIVE_READ_WILDCARD, live_read_guard_paths,
    live_read_source_paths,
)
import fast_lane_registry  # noqa: E402


@pytest.fixture(autouse=True)
def _isolate_verdict_cache(monkeypatch, tmp_path):
    """Chaque test recoit un `RUNNER_TEMP` neuf : le cache de verdicts
    (#27012 point 2b) ne doit jamais fuir d'un test a l'autre.

    Les cles de cache sont derivees d'un `git` mocke qui rend une constante
    (`"sha"` / `"deadbeef"`), donc deux tests different peuvent produire la
    MEME cle ; un PASS mis en cache par l'un serait reutilise par l'autre et
    ferait passer un garde qui doit echouer (mesure : `canonique-bloquant`
    rendu `success` au lieu de `failure` dans
    `test_mixed_emission_absorbed_is_canonical_and_blocking`, et
    `cmd-scan` jamais appelle dans `test_pre_argv_success_chains_into_the_scan`).
    En CI comme en local, `RUNNER_TEMP` est partagé par tous les tests d'un
    meme job : l'isolation doit donc etre PAR TEST, pas par job.
    """
    monkeypatch.setenv("RUNNER_TEMP", str(tmp_path))


# Lot PILOTE absorbe a l'etape 3 de #12856 (programme #12567) : comparaison
# conclue pour ces neuf gardes -- job renomme byte-identique au `guard.name`
# + declencheur `pull_request` retire du workflow source dans le meme commit.
# Les gardes NATIFS n'ont pas de workflow d'origine : leur comparaison
# porte sur le critere de bascule du lot pilote (l'absorption).
# Epingler le lot ici rend toute absorption/desabsorption ulterieure d'un
# garde PILOT visible : c'est un geste trace, jamais un effet de bord.
PILOT_ABSORBED_LOT_12856 = frozenset({
    "probeAddresses banner guard (main-repo notebooks)",
    "!pip install HIGH delta guard (#6314)",
    "prose-counts",
    "No bare cross-dir #load in changed notebooks",
    "check-navlinks",
    "check-nav-chain",
    "Audit README -> .ipynb links",
    "check_interp_positioning.py",
    "markdown-rendering guard (main-repo notebooks)",
    # DIXIEME garde du lot pilote absorbe (#25510, tranche T-A/2 du
    # 2026-11-12) : `solution-leak-guard` passe en absorption --
    # declencheur `pull_request` retire dans le meme commit. Le nom du
    # garde est byte-identique au nom de check-run RENDU par le workflow
    # (`Solution-leak HIGH delta (advisory, WARN phase, #8053)`) : le mot
    # `advisory` y est PORTANT (pr_gate.py classe les checks non bloquants
    # par ce mot, #12389), donc c'est le garde qui a ete renomme sur le
    # nom rendu, et non l'inverse.
    "Solution-leak HIGH delta (advisory, WARN phase, #8053)",
    # ONZIEME garde du lot pilote absorbe (#29359, 2026-11-29) :
    # `rename-ledger integrity (union merge guard)` -- garde NATIVE
    # (aucun workflow d'origine, donc aucun job a renommer ni declencheur
    # `pull_request` a retirer ; les controles d'identite, de parite des
    # chemins et de perimetre d'argv exemptent les gardes natifs). Son
    # critere de bascule est l'absorption elle-meme : en ombre, la garde
    # publiait son verdict en `neutral` et un doublon de cle source a
    # atteint `main` sans etre signale (constat de #29359).
    "rename-ledger integrity (union merge guard)",
    # DOUZIEME garde du lot pilote absorbe (#24224, 2026-12-01) :
    # `check-nav-coverage (advisory, #24224)` -- troisieme garde de navigation
    # (deficit de BARRE par dossier), advisory, borne au diff
    # (`--diff-base`). Son workflow d'origine
    # (`notebook-nav-coverage-advisory.yml`) ne porte QUE le declencheur
    # `workflow_dispatch` : le declencheur `pull_request` n'a jamais ete
    # pose sur ce workflow (le garde est ne ABSORBE, donc la voie rapide
    # execute son argv ; un `pull_request` l'aurait double). L'absorption
    # n'exige donc AUCUN retrait de declencheur ici -- contrairement aux
    # gardes de la tranche 1, dont le workflow portait `pull_request`
    # avant absorption.
    "check-nav-coverage (advisory, #24224)",
    # DOUZIEME garde du lot pilote absorbe (#25510, 2026-12-22) : le garde
    # de perimetre, dans la voie du corps (`body_lane`) -- son workflow perd
    # `pull_request` ET `pull_request_review` dans le meme commit.
    "perimeter review guard (#11268)",
})


def _blank_other_tranches(monkeypatch, keep=()):
    """Vide toutes les tranches du moteur sauf celles nommees dans `keep`.

    Patcher une liste figee (`TRANCHE2/4/5`) laissait tourner les gardes
    REELLES des tranches oubliees : leur rc, injecte par un `run_argv`
    simule, faisait rougir le job et le test mesurait le registre au lieu du
    comportement vise. Le depot a paye ce defaut le 2026-10-05 (absorption
    des tranches 15/16 #19168 puis 17 #19118) et de nouveau le 2026-10-09
    (`TRANCHE20`, garde live-read bloquant) : la bonne forme est de blanker
    par ENUMERATION du module, pas par liste apprise.
    """
    import fast_lane as fl
    for _name in sorted(n for n in vars(fl) if n.startswith("TRANCHE")):
        if _name not in keep:
            monkeypatch.setattr(fl, _name, [])


# ---------------------------------------------------------------------------
# 1. Selection par chemin
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("path,pattern,expected", [
    # le cas qui motive la fonction : `**/` couvre AUSSI la racine chez GitHub
    ("a.ipynb", "**/*.ipynb", True),
    ("MyIA.AI.Notebooks/x/y.ipynb", "**/*.ipynb", True),
    ("docs/z.md", "**/*.md", True),
    ("README.md", "**/*.md", True),
    # negatifs : le filtre doit rester un filtre
    ("scripts/foo.py", "**/*.ipynb", False),
    ("a.ipynbx", "**/*.ipynb", False),
    # chemin exact
    ("scripts/notebook_tools/environnement/strip_probe_banner.py",
     "scripts/notebook_tools/environnement/strip_probe_banner.py", True),
    ("scripts/notebook_tools/other.py",
     "scripts/notebook_tools/environnement/strip_probe_banner.py", False),
    # segment `**/` MEDIAN : chez GitHub il matche aussi zero repertoire --
    # `MyIA.AI.Notebooks/GradeBook.ipynb` vit exactement ce cas, et la
    # tranche 1 (exercise-leak) porte ce pattern : sans la variante repliee,
    # un notebook a la racine du sous-dossier echappait au garde absorbe
    # alors que le workflow d'origine le couvrait.
    ("MyIA.AI.Notebooks/x.ipynb",
     "MyIA.AI.Notebooks/**/*.ipynb", True),
    ("MyIA.AI.Notebooks/x/y.ipynb",
     "MyIA.AI.Notebooks/**/*.ipynb", True),
    ("scripts/x.ipynb",
     "MyIA.AI.Notebooks/**/*.ipynb", False),
])
def test_path_matches(path, pattern, expected):
    assert fast_lane.path_matches(path, pattern) is expected


def test_path_matches_accepts_windows_separators():
    """Le diff peut arriver avec des separateurs natifs selon l'appelant."""
    assert fast_lane.path_matches("MyIA.AI.Notebooks\\x\\y.ipynb", "**/*.ipynb")


def test_tranche40_selection_inventory_only_diff():
    guard = next(
        g for g in fast_lane_registry.TRANCHE40
        if "Harness autoloaded weight ratchet" in g.name
    )
    assert fast_lane.guard_applies(
        guard, ["docs/reference/claude-code-config.md"]
    )


def test_guard_without_paths_always_applies():
    guard = Guard(name="g", argv=["true"], source="s", paths=[])
    assert fast_lane.guard_applies(guard, []) is True
    assert fast_lane.guard_applies(guard, ["n/importe/quoi.txt"]) is True


def test_guard_with_paths_is_skipped_when_nothing_matches():
    guard = Guard(name="g", argv=["true"], source="s", paths=["**/*.ipynb"])
    assert fast_lane.guard_applies(guard, ["docs/a.md"]) is False
    assert fast_lane.guard_applies(guard, ["docs/a.md", "x/b.ipynb"]) is True


def test_notebook_guards_select_a_root_level_notebook():
    """Controle de bout en bout du piege `**/` sur le registre reel."""
    changed = ["Notebook-A-La-Racine.ipynb"]
    selected = [g.name for g in PILOT if fast_lane.guard_applies(g, changed)]
    for expected in ("probeAddresses banner guard (main-repo notebooks)", "!pip install HIGH delta guard (#6314)",
                     "Solution-leak HIGH delta (advisory, WARN phase, #8053)",
                     "prose-counts"):
        assert expected in selected, (
            f"{expected} devrait couvrir un notebook a la racine "
            "(motif `**/*.ipynb`)"
        )


# ---------------------------------------------------------------------------
# 1 bis. Le garde Live-read doit se selectionner sur la SOURCE lue (#22001)
# ---------------------------------------------------------------------------

LIVE_READ_GUARD = TRANCHE20[0]
LIVE_READ_REGISTRY = REPO_ROOT / "scripts" / "notebook_tools" / "live_read_registry.json"


def _live_read_cells() -> list[dict]:
    from check_live_read_freshness import load_registry

    return load_registry(LIVE_READ_REGISTRY)["cells"]


def test_le_garde_live_read_declenche_sur_un_fragment():
    fragment = "scripts/notebook_tools/live_read_registry.d/2026-12-10-lane.json"
    assert fast_lane.guard_applies(LIVE_READ_GUARD, [fragment])


def test_le_garde_live_read_declenche_sur_la_seule_source_lue():
    """Invariant : une revision qui ne touche que la SOURCE lue selectionne le garde.

    Avant #22001, les `paths` du garde ne portaient que `**.ipynb` et ses
    propres fichiers : la revision #21899, qui reecrivait `Pillars.lean`
    sans toucher un carnet, ne declenchait rien.
    """
    sources = [cell["source"] for cell in _live_read_cells()
               if cell.get("source_kind", "repo") != "external"]
    assert sources, "registre live-read vide : l'invariant ne serait pas epingle"
    for source in sources:
        assert fast_lane.guard_applies(LIVE_READ_GUARD, [source]), source


def test_une_source_externe_declenche_le_garde_sur_le_carnet(tmp_path):
    """Une lecture EXTERNE (clone Lake amont epingle) n'a pas de fichier a
    surveiller dans le depot : le declencheur est le CARNET, ou vit la sortie
    commitee. Declarer le chemin amont comme declencheur rendrait le garde
    eteint en silence sur ce carnet (#23499)."""
    registre = tmp_path / "registre.json"
    registre.write_text(json.dumps({"version": 1, "cells": [
        {"notebook": "MyIA.AI.Notebooks/Serie/Carnet.ipynb", "cell_id": "abc",
         "source": "DifferentialGeometry/Topology/ThreeManifold/Poincare.lean",
         "source_kind": "external", "pin": "amont@v0.1.3", "sha256": "a" * 64}]}),
        encoding="utf-8")
    assert live_read_source_paths(registre) == [
        "MyIA.AI.Notebooks/Serie/Carnet.ipynb"]


def test_une_entree_externe_sans_notebook_echoue_ferme(tmp_path):
    """Fail-closed : une entree externe sans carnet ne peut pas dire ce que le
    garde doit surveiller -- elle leve plutot que de rendre le garde muet."""
    registre = tmp_path / "registre.json"
    registre.write_text(json.dumps({"version": 1, "cells": [
        {"cell_id": "abc", "source": "amont/Poincare.lean",
         "source_kind": "external"}]}), encoding="utf-8")
    with pytest.raises(RuntimeError):
        live_read_source_paths(registre)


def test_controle_positif_le_controle_negatif_un_lean_voisin_non_declare():
    """Controle positif : `Pillars.lean` seul. Negatif : un `.lean` voisin non declare.

    Le voisin se choisit PARMI LES FICHIERS REELS du dossier, en excluant les
    sources declarees : le test reste valide si le registre evolue.
    """
    declares = {cell["source"] for cell in _live_read_cells()}
    dossier = REPO_ROOT / "MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/conway_lean/Conway/Life"
    voisins = sorted(
        p.relative_to(REPO_ROOT).as_posix()
        for p in dossier.glob("*.lean")
        if p.relative_to(REPO_ROOT).as_posix() not in declares
    )
    assert voisins, "aucun .lean voisin non declare : le controle negatif serait vide"
    assert fast_lane.guard_applies(LIVE_READ_GUARD, ["MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/conway_lean/Conway/Life/Pillars.lean"])
    assert not fast_lane.guard_applies(LIVE_READ_GUARD, [voisins[0]])


def test_les_chemins_du_garde_sont_derives_du_registre(tmp_path):
    """La derivation est prouvee : un registre temporaire suffit a elargir le declencheur."""
    registre = tmp_path / "registre.json"
    registre.write_text(json.dumps({"version": 1, "cells": [
        {"notebook": "N.ipynb", "cell_id": "abc", "source": "chemin/lu/ici.lean"}]}),
        encoding="utf-8")
    assert live_read_source_paths(registre) == ["chemin/lu/ici.lean"]
    assert set(live_read_source_paths()) <= set(LIVE_READ_GUARD.paths)


def test_un_registre_illisible_echoue_ferme(tmp_path):
    """Fail-closed : un registre illisible ne doit pas rendre le garde muet."""
    with pytest.raises(RuntimeError):
        live_read_source_paths(tmp_path / "absent.json")


def test_le_registre_se_charge_dans_le_chemin_du_job_sans_import_par_nom():
    """Le chemin d'execution REEL du job doit rendre les sources `.lean`.

    Le job (`always-on-guards.yml`) n'a que `scripts/ci` dans son `sys.path` :
    l'organe live-read, qui vit dans `scripts/notebook_tools/`, n'y est donc pas
    importable PAR SON NOM. Un `from check_live_read_freshness import
    load_registry` echoue alors, l'`ImportError` est rattrape par l'appelant,
    et le garde retombe sur `MyIA.AI.Notebooks/**/*.ipynb` -- qui ne selectionne
    AUCUNE des sources `.lean` du registre : le vecteur du bug fondateur #22001
    revenait par la porte du chargement (mesure Hermes du 06/12, log du job
    `146230081784`).

    Le test rejoue ce chemin-la dans un sous-processus ou
    `scripts/notebook_tools` est RETIRE du `sys.path` : le garde doit malgre
    tout rendre ses sources, sans jamais retomber sur le motif large.
    """
    code = (
        "import json, sys\n"
        "sys.path = [p for p in sys.path if 'notebook_tools' not in p]\n"
        f"sys.path.insert(0, {str(CI_DIR)!r})\n"
        "import importlib.util\n"
        "try:\n"
        "    spec = importlib.util.find_spec('check_live_read_freshness')\n"
        "except ImportError:\n"
        "    spec = None\n"
        "import fast_lane_registry as r\n"
        "print(json.dumps({'par_nom': spec is not None, 'paths': r.TRANCHE20[0].paths}))\n"
    )
    proc = subprocess.run([sys.executable, "-c", code],
                          capture_output=True, text=True, encoding="utf-8")
    assert proc.returncode == 0, proc.stderr
    payload = json.loads(proc.stdout)
    assert payload["par_nom"] is False, (
        "le sous-processus doitReproduire le job : l'organe n'y est pas "
        "importable par son nom")
    assert LIVE_READ_WILDCARD not in payload["paths"], (
        "le garde a retombe sur le motif large : les sources declarees ne sont "
        "pas selectionnees")
    assert any(p.endswith(".lean") for p in payload["paths"]), payload["paths"]


def test_un_registre_illisible_ne_rend_que_le_garde_live_read_bavard(tmp_path, monkeypatch, capsys):
    """Reserve 1 de #22041 : la panne est LOCALISEE, pas silencieuse.

    `TRANCHE20` porte ces chemins au chargement du module : laisser filer
    l'exception rendait `fast_lane_registry` inimportable, donc les 30+ gardes
    avec lui (mesure : registre absent -> `import fast_lane` meurt sur
    RuntimeError, aucun check-run emis). Le repli elargit a tous les carnets --
    un SUPERSET -- et le dit sur stderr ; le rouge vient ensuite du garde
    lui-meme, qui ne peut pas lire le registre manquant.
    """
    monkeypatch.setattr(fast_lane_registry, "LIVE_READ_REGISTRY",
                        tmp_path / "absent.json")
    assert live_read_guard_paths() == [LIVE_READ_WILDCARD]
    assert "registre live-read illisible" in capsys.readouterr().err
    assert fast_lane.guard_applies(
        LIVE_READ_GUARD, ["MyIA.AI.Notebooks/Serie/Carnet.ipynb"])


def test_registre_absent_le_module_reste_importable(tmp_path):
    """Preuve de bout en bout, sur un arbre copie : l'import ne meurt pas.

    Le test ci-dessus mesure le repli ; celui-ci mesure ce qu'il achete -- un
    registre absent ne rend plus TOUT le registre inimportable. Le module est
    copie dans un arbre temporaire ou `scripts/notebook_tools/` existe mais ou
    le registre est absent : c'est l'etat exact qui tuait `fast_lane.py`.
    """
    import shutil

    ci = tmp_path / "scripts" / "ci"
    ci.mkdir(parents=True)
    (tmp_path / "scripts" / "notebook_tools").mkdir()
    shutil.copyfile(CI_DIR / "fast_lane_registry.py", ci / "fast_lane_registry.py")
    # Les corps des commentaires vivent dans un module voisin (#27572) :
    # l'arbre copie doit le porter, sinon l'import du registre meurt.
    shutil.copyfile(CI_DIR / "fast_lane_commenters.py", ci / "fast_lane_commenters.py")
    # Les gardes vivent en donnees YAML (#28117) : l'arbre copie doit porter
    # le dossier fast_lane_registry.d/, sinon le chargeur meurt a l'import.
    shutil.copytree(CI_DIR / "fast_lane_registry.d", ci / "fast_lane_registry.d")
    code = (
        "import json, sys\n"
        f"sys.path.insert(0, {str(ci)!r})\n"
        "import fast_lane_registry as r\n"
        "print(json.dumps(r.TRANCHE20[0].paths))\n"
    )
    proc = subprocess.run([sys.executable, "-c", code],
                          capture_output=True, text=True, encoding="utf-8")
    assert proc.returncode == 0, proc.stderr
    assert LIVE_READ_WILDCARD in json.loads(proc.stdout)
    assert "registre live-read illisible" in proc.stderr


# ---------------------------------------------------------------------------
# 2. Conclusions -- controle positif ET negatif
# ---------------------------------------------------------------------------

def test_blocking_guard_failure_is_a_failure():
    guard = Guard(name="g", argv=["true"], source="s", blocking=True)
    assert fast_lane.conclusion_for(guard, 1) == "failure"


def test_advisory_guard_failure_is_neutral_not_failure_nor_success():
    guard = Guard(name="g", argv=["true"], source="s", blocking=False)
    concl = fast_lane.conclusion_for(guard, 1)
    assert concl == "neutral"
    assert concl != "failure", "un advisory ne doit jamais rougir la PR"
    assert concl != "success", "un advisory en echec ne doit pas etre blanchi"


def test_success_is_success_for_both_kinds():
    for blocking in (True, False):
        guard = Guard(name="g", argv=["true"], source="s", blocking=blocking)
        assert fast_lane.conclusion_for(guard, 0) == "success"


def test_shadow_failure_cannot_block_the_required_pr_gate():
    """Le check ombre ne doit pas pouvoir bloquer le gate REQUIS.

    `pr_gate` ne traite en advisory que les check-runs dont le NOM contient
    `advisory` ; le prefixe ombre n'en contient pas. Un `failure` publie en
    mode ombre entrait donc dans `bad` et rendait rouge un gate requis, alors
    que le job, lui, rendait 0. Mesure du 2026-08-25 : 2 PR ouvertes (#12791,
    #12820) n'avaient pour seul rouge qu'un check ombre.

    Le test verifie les DEUX polarites. Sans le controle positif, un patch qui
    neutraliserait aussi le mode reel desarmerait le gate et passerait ici
    pour un correctif.
    """
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    import pr_gate

    guard = Guard(name="g", argv=["true"], source="s", blocking=True)

    # le nom ombre n'est pas advisory : c'est bien la conclusion qui portait
    # le defaut, pas seulement le libelle.
    assert not pr_gate.is_advisory(fast_lane.SHADOW_PREFIX + guard.name)

    ombre = fast_lane.conclusion_for(guard, 1, shadow=True)
    reel = fast_lane.conclusion_for(guard, 1, shadow=False)

    assert ombre in pr_gate.CONCLUSION_OK, (
        "un echec en mode ombre ne doit plus bloquer le gate requis")
    assert reel not in pr_gate.CONCLUSION_OK, (
        "CONTROLE POSITIF : hors ombre, un garde bloquant doit toujours "
        "rougir -- sinon le correctif a desarme le gate")
    assert fast_lane.conclusion_for(guard, 0, shadow=True) == "success"

# ---------------------------------------------------------------------------
# 2bis. Panne interne de la voie ombre -- ne publie rien, ne bloque pas
# ---------------------------------------------------------------------------

def _arm_unrestorable_tree(monkeypatch, published):
    """Amene `main()` jusqu'a l'arbre non restaure, sans depot reel.

    On neutralise ce qui precede (fichiers changes, execution des gardes,
    appels git) et on force `tree_is_clean` a repondre faux -- la situation
    exacte du run 32774643069 sur #12820.
    """
    delta = [g for g in fast_lane.PILOT if g.delta_argv]
    assert delta, ("le registre ne porte plus aucun garde delta : ce test "
                   "n'exerce plus rien, le corriger plutot que le supprimer")
    cible = delta[0]

    monkeypatch.setattr(fast_lane, "changed_files", lambda _ref: ["x.ipynb"])
    monkeypatch.setattr(fast_lane, "guard_applies", lambda g, c: True)
    monkeypatch.setattr(fast_lane, "run_argv", lambda argv, ctx: (0, "{}"))
    monkeypatch.setattr(fast_lane, "run_iter",
                        lambda argv, paths, ctx, warn_rc=(), fail_on_all_warn=False: (0, "{}"))
    monkeypatch.setattr(fast_lane, "git",
                        lambda *a: subprocess.CompletedProcess(a, 0, "", ""))
    monkeypatch.setattr(fast_lane, "stale_added_paths", lambda _p: [])
    monkeypatch.setattr(fast_lane, "tree_is_clean",
                        lambda _paths: (False, "  M scripts/fantome.py"))
    monkeypatch.setattr(fast_lane, "emit_check_run",
                        lambda *a, **k: published.append(a))
    return cible


def test_shadow_internal_failure_publishes_nothing_and_does_not_block(
        monkeypatch, tmp_path):
    """Une panne de la voie ombre ne doit pas retenir une PR saine.

    Le check du job s'appelle `Fast lane (ombre) -- N gardes, 1 checkout` : il
    ne contient pas `advisory`, donc `pr_gate` le compte comme un defaut. Un
    job rouge ici BLOQUE la PR, alors que la phase se declare observationnelle.
    Mesure du 2026-08-25 : #12820 etait retenue par ce seul chemin.

    Les deux moities comptent :
      - ne publie RIEN (le fail-closed est preserve : les verdicts porteraient
        sur un arbre inconnu) ;
      - rend 0 (l'ombre ne juge pas).
    Un test qui ne verifierait que le code de retour laisserait passer un
    correctif qui publierait des verdicts faux en silence.
    """
    monkeypatch.setenv("RUNNER_TEMP", str(tmp_path))
    published = []
    _arm_unrestorable_tree(monkeypatch, published)

    rc = fast_lane.main(["--base-ref", "main", "--base-sha", "dead" * 10,
                         "--head-sha", "beef" * 10, "--pr-number", "12820",
                         "--repo", "jsboige/CoursIA"])

    assert rc == 0, "en ombre, une panne interne ne doit pas rougir le job"
    assert published == [], (
        "aucun verdict ne doit etre publie sur un arbre non restaure -- "
        "le fail-closed prime sur le deblocage")


def test_non_shadow_internal_failure_still_stops_hard(monkeypatch, tmp_path):
    """CONTROLE POSITIF : hors ombre, la panne doit toujours arreter net.

    Sans lui, un correctif qui rendrait 0 dans les DEUX modes desarmerait la
    voie rapide le jour de sa bascule, et passerait pour un deblocage.
    """
    monkeypatch.setenv("RUNNER_TEMP", str(tmp_path))
    published = []
    _arm_unrestorable_tree(monkeypatch, published)

    with pytest.raises(SystemExit) as exc:
        fast_lane.main(["--base-ref", "main", "--base-sha", "dead" * 10,
                        "--head-sha", "beef" * 10, "--pr-number", "12820",
                        "--repo", "jsboige/CoursIA", "--no-shadow"])
    assert "PAS revenu" in str(exc.value)
    assert published == []


# ---------------------------------------------------------------------------
# 3. Coherence du registre avec les workflows d'origine
# ---------------------------------------------------------------------------

WORKFLOWS = Path(__file__).resolve().parents[2] / ".github" / "workflows"


def test_every_pilot_guard_names_an_existing_workflow():
    """Tracabilite : chaque garde dit quel workflow il dedouble -- ou qu'il n'en
    dedouble aucun.

    L'assertion reste STRICTE : seule la valeur exacte `FAST_LANE_NATIVE` est
    admise comme "pas de workflow d'origine". Un `source` libre ou une faute de
    frappe dans un nom de workflow echoue toujours, sinon la garantie de
    tracabilite s'evaporerait a la premiere valeur fantaisiste.
    """
    for guard in PILOT:
        if guard.source == FAST_LANE_NATIVE:
            continue
        assert (WORKFLOWS / guard.source).is_file(), (
            f"{guard.name} declare provenir de {guard.source}, absent du depot"
        )


def test_native_guards_are_declared_with_the_exact_sentinel():
    """Controle positif du test precedent : sans lui, remplacer la sentinelle
    par une chaine voisine ferait passer la tracabilite a la trappe en silence.
    """
    natifs = [g for g in PILOT if g.source == FAST_LANE_NATIVE]
    assert natifs, "aucun garde natif : ce test ne mesure rien, le supprimer"
    for guard in PILOT:
        est_workflow = (WORKFLOWS / guard.source).is_file()
        assert est_workflow or guard.source == FAST_LANE_NATIVE, (
            f"{guard.name} : source ni workflow existant ni sentinelle exacte"
        )


def test_aucun_garde_bloquant_n_est_inert_sans_declaration():
    """Un garde `blocking=True` non absorbe ne bloque RIEN (#19168).

    Le job « Always-on guards » lance `fast_lane.py --shadow`, et le moteur
    calcule `effective_shadow = args.shadow and not guard.absorbed` : un garde
    non absorbe emet sous `fast-lane (ombre): ` avec une conclusion NEUTRE et
    n'entre pas dans `blocking_failed`. Son `blocking=True` est alors une
    declaration sans effet, invisible partout -- le registre dit « bloquant »,
    le rollup dit « ombre ».

    Deux etats sont legitimes, et deux seulement : absorbe (il bloque
    vraiment), ou volontairement en ombre avec un motif ET un critere de
    bascule ecrits dans `shadow_reason`. Tout le reste est la classe que cette
    issue ferme.

    Mesure fondatrice : sur la tete `34e045d3` de #19098, le check-run sortait
    sous `fast-lane (ombre): control-chars-in-cells-guard` alors que TRANCHE16
    le declare bloquant.
    """
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    import fast_lane_registry

    guards = {}
    for value in vars(fast_lane_registry).values():
        if isinstance(value, list) and value and all(
                isinstance(item, Guard) for item in value):
            for guard in value:
                guards[guard.name] = guard
    assert len(guards) >= 30, f"registre lu partiellement : {len(guards)}"

    inertes, contradictoires, declares, absorbes = [], [], [], []
    for name, guard in sorted(guards.items()):
        if not guard.blocking:
            continue
        if guard.absorbed:
            absorbes.append(name)
            if guard.shadow_reason:
                contradictoires.append(name)
        elif guard.shadow_reason:
            declares.append(name)
        else:
            inertes.append(name)

    assert inertes == [], (
        "gardes bloquants ni absorbes ni declares en ombre : leur "
        "`blocking=True` ne bloque rien (le moteur les emet sous "
        "`fast-lane (ombre): ` avec une conclusion neutre). Les absorber, ou "
        "leur ecrire un `shadow_reason` avec son critere de bascule : "
        f"{inertes}")
    assert contradictoires == [], (
        "gardes absorbes qui portent encore un motif d'ombre : la declaration "
        "est perimee, l'absorbe rend le motif faux : "
        f"{contradictoires}")
    # Controle positif : sans lui, vider le registre rendrait ce test vrai en
    # silence -- il ne mesurerait plus rien.
    assert absorbes, "aucun garde absorbe : le controle serait aveugle"
    assert declares, "aucune ombre declaree : le controle serait aveugle"


def test_delta_guards_declare_what_they_swap():
    """Sans `swap_paths`, la phase 2 basculerait un ensemble vide et le delta
    comparerait HEAD a lui-meme -- un vert silencieux."""
    for guard in PILOT:
        if guard.delta_argv:
            assert guard.swap_paths, (
                f"{guard.name} est un delta sans swap_paths : sa phase base "
                "scannerait HEAD et le delta serait toujours vide"
            )


def test_delta_placeholders_are_resolvable():
    ctx = {"base_ref": "origin/main", "base_sha": "abc", "head_sha": "def",
           "pr_number": "1", "base_json": "/tmp/b.json",
           "head_json": "/tmp/h.json"}
    for guard in PILOT:
        fast_lane.substitute(guard.argv, ctx)
        if guard.delta_argv:
            resolved = fast_lane.substitute(guard.delta_argv, ctx)
            assert "/tmp/b.json" in resolved and "/tmp/h.json" in resolved


def test_no_blocking_guard_is_read_as_advisory_by_pr_gate():
    """Un garde BLOQUANT ne doit pas etre classe advisory par `pr_gate`.

    `pr_gate` range en advisory tout check-run dont le nom de job contient
    `advisory`, OU dont le workflow d'origine sur disque porte `advisory` dans
    son `name:` (`derive_advisory_jobs`). Un garde absorbe garde son workflow
    d'origine comme cible d'identite (`job.name == Guard.name`) : si ce
    workflow s'appelle encore « ... advisory » apres la promotion du garde en
    bloquant, `pr_gate` range son rouge dans le seau advisory. Le merge reste
    bloque par le job agrege de la voie rapide, mais le resume du gate nomme
    ce job opaque au lieu du vrai garde, et classe le vrai garde comme un
    simple signal. Mesure du 2026-09-26 : `Split-reading ratchet (base vs PR)`,
    promu bloquant par #17044, sorti de `split-reading-advisory.yml` (workflow
    `Split-reading advisory`) -- seule instance sur 40 gardes.
    """
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    import fast_lane_registry
    import pr_gate

    advisory_jobs = pr_gate.derive_advisory_jobs()
    assert advisory_jobs, "roster advisory vide : le controle serait aveugle"

    guards = {}
    for value in vars(fast_lane_registry).values():
        if isinstance(value, list) and value and all(
                isinstance(item, Guard) for item in value):
            for guard in value:
                guards[guard.name] = guard
    assert len(guards) >= 30, f"registre lu partiellement : {len(guards)}"

    misread = sorted(
        name for name, guard in guards.items()
        if guard.blocking and pr_gate._is_advisory_name(name, advisory_jobs))
    assert misread == [], (
        "gardes bloquants classes advisory par pr_gate (renommer le `name:` "
        f"du workflow d'origine) : {misread}")

    # controle positif : un garde advisory reste bien reconnu comme tel
    advisory = [name for name, guard in guards.items() if not guard.blocking
                and pr_gate._is_advisory_name(name, advisory_jobs)]
    assert advisory, "aucun garde advisory reconnu : le predicat est muet"


def test_advisory_flags_match_the_source_workflows():
    """Le caractere advisory est une propriete du garde, pas du moteur.

    `solution-leak-guard` est annonce advisory dans l'en-tete de son workflow ;
    l'inverser ici ferait rougir la flotte sur un stock que le depot a
    explicitement decide de ne pas bloquer. `prose-counts-guard` est passe
    BLOQUANT (#17636, critere de sortie #9377) : son argv porte --strict et le
    garde ne juge que les lignes AJOUTEES -- le stock de 65 notebooks ne fait
    echouer personne, seule une PR qui rouvre la veine rougit.
    """
    by_name = {g.name: g for g in PILOT}
    assert by_name["Solution-leak HIGH delta (advisory, WARN phase, #8053)"].blocking is False
    assert by_name["prose-counts"].blocking is True
    assert "--strict" in by_name["prose-counts"].argv
    assert by_name["probeAddresses banner guard (main-repo notebooks)"].blocking is True
    assert by_name["!pip install HIGH delta guard (#6314)"].blocking is True
    assert by_name["perimeter review guard (#11268)"].blocking is True
    # 5 gardes ajoutees (extension 5 -> 10) -- bloquer par defaut
    assert by_name["No bare cross-dir #load in changed notebooks"].blocking is True
    assert by_name["check-navlinks"].blocking is True
    # nav-chain reachability (#17284) : bloquant sur le NOUVEAU seulement,
    # le baseline porte la dette assumee (450 entrees a ce head -- compte
    # informatif, le JSON fait foi ; rollout par serie)
    assert by_name["check-nav-chain"].blocking is True
    assert by_name["check_interp_positioning.py"].blocking is True
    assert by_name["markdown-rendering guard (main-repo notebooks)"].blocking is True
    assert by_name["self-hosted-runner-policy"].blocking is True


def test_perimeter_registry_runs_in_the_body_lane():
    """Le garde de perimetre vit dans le job qui ecoute `edited`, et bloque
    sous son nom reel (#25510)."""
    guard = {g.name: g for g in PILOT}["perimeter review guard (#11268)"]
    assert guard.source == "perimeter-review-guard.yml"
    assert guard.body_lane is True
    assert guard.absorbed is True
    assert guard.paths == []
    assert guard.blocking is True
    assert "scripts/check_pr_perimeter.py" in guard.argv
    assert "--scan-thread" in guard.argv


def test_check_nav_chain_argv_carries_the_pr_diff_scope_issue_20303():
    """#20303 : la garde absorbee doit garder la portee de son workflow d'origine.

    Le workflow d'origine passait `--diff-files pr_files.txt` (diff base...HEAD).
    L'argv absorbe n'avait que `--check` : tout NEW du graphe global, meme hors
    de la PR, rougissait la PR. La portee passe par `{base_ref}` (comme
    split-reading, prose-counts, md-content-loss) : le checker calcule le diff.
    Un finding NEW hors diff ne bloque pas ; dans le diff, il bloque (controle
    positif et negatif de bout en bout : test_notebook_tools_check_notebook_nav_chain.py).
    """
    by_name = {g.name: g for g in PILOT}
    guard = by_name["check-nav-chain"]
    assert "--check" in guard.argv
    assert "--diff-base" in guard.argv
    i = guard.argv.index("--diff-base")
    assert guard.argv[i + 1] == "{base_ref}", "la base vient de la lane, pas en dur"
    resolved = fast_lane.substitute(guard.argv, {"base_ref": "origin/main"})
    assert resolved[resolved.index("--diff-base") + 1] == "origin/main"
    assert guard.needs_base and guard.diff_bounded


def test_check_navlinks_argv_carries_the_pr_diff_scope_issue_21016():
    """#21016 : la garde absorbee check-navlinks doit garder la portee de son
    workflow d'origine (symetrique de check-nav-chain, #20303/#20582).

    Le workflow d'origine passait `--diff-files pr_files.txt` (diff base...HEAD).
    L'argv absorbe n'avait que `--check` : tout NEW du graphe global, meme hors
    de la PR, rougissait la PR. La portee passe par `{base_ref}` (comme
    split-reading, prose-counts, md-content-loss, nav-chain) : le checker
    calcule le diff lui-meme. Un finding NEW hors diff ne bloque pas ; dans
    le diff, il bloque (controle positif et negatif de bout en bout :
    test_notebook_tools_check_notebook_navlinks.py).
    """
    by_name = {g.name: g for g in PILOT}
    guard = by_name["check-navlinks"]
    assert "--check" in guard.argv
    assert "--diff-base" in guard.argv
    i = guard.argv.index("--diff-base")
    assert guard.argv[i + 1] == "{base_ref}", "la base vient de la lane, pas en dur"
    resolved = fast_lane.substitute(guard.argv, {"base_ref": "origin/main"})
    assert resolved[resolved.index("--diff-base") + 1] == "origin/main"
    assert guard.needs_base and guard.diff_bounded

def test_self_hosted_policy_guard_is_wired_fail_closed():
    guard = {item.name: item for item in PILOT}["self-hosted-runner-policy"]
    assert guard.source == "fast-lane-shadow.yml"
    # #23349 (tranche finale) : le cliquet des bornes de job est le DEFAUT du
    # CLI du garde. L'argv est ici en egalite stricte pour que la seule sortie
    # -- un `--no-check-timeouts` explicite -- soit un rouge, pas une
    # desactivation silencieuse du cliquet.
    assert guard.argv == [
        "python",
        "scripts/ci/check_self_hosted_runner_policy.py",
        "--check",
    ]
    assert "--no-check-timeouts" not in guard.argv
    assert ".github/workflows/*.yml" in guard.paths
    assert ".github/workflows/*.yaml" in guard.paths
    assert "scripts/ci/check_self_hosted_runner_policy.py" in guard.paths
    assert "scripts/ci/fast_lane_registry.py" in guard.paths


def test_iterates_paths_guards_carry_the_placeholder():
    """Le Pattern 1 (boucle bash absorbee) repose sur `{changed_paths}` dans
    argv. Si un garde `iterates_paths=True` ne porte pas ce placeholder,
    `run_iter` ne ferait qu'un seul appel avec un placeholder non-substitue
    -- un faux vert silencieux que ce test empeche."""
    for g in PILOT:
        if g.iterates_paths:
            assert "{changed_paths}" in g.argv, (
                f"{g.name} est iterates_paths=True mais argv ne porte pas "
                "le placeholder {changed_paths} -- run_iter ne ferait rien "
                "d'utile."
            )


def test_non_iterate_guards_have_no_paths_placeholder():
    """Inverse de la precedente : un garde non-iter ne devrait pas avoir
    `{changed_paths}` dans argv (le placeholder n'aurait pas de sens). On
    verifie au moins que les 5 gardes existants en sont exempts."""
    by_name = {g.name: g for g in PILOT}
    for name in ("probeAddresses banner guard (main-repo notebooks)", "!pip install HIGH delta guard (#6314)",
                 "Solution-leak HIGH delta (advisory, WARN phase, #8053)",
                 "prose-counts", "perimeter review guard (#11268)"):
        assert "{changed_paths}" not in by_name[name].argv, (
            f"{name} n'est pas iterates_paths mais porte le placeholder"
        )


# ---------------------------------------------------------------------------
# 7. iterates_paths : `expand_paths_token` + `run_iter`
# ---------------------------------------------------------------------------

def test_expand_paths_token_inserts_one_token_per_path():
    """Chaque chemin produit un token dans l'argv, les autres places sont
    preservees. C'est ce qui permet au Pattern 1 d'origine (boucle bash
    `while ... ; do python detector "$nb" --check ; done`) d'etre absorbe
    en un seul appel `run_iter`."""
    argv = ["python", "x.py", "{changed_paths}", "--check"]
    out = fast_lane.expand_paths_token(argv, ["a.ipynb", "b.ipynb"])
    assert out == ["python", "x.py", "a.ipynb", "b.ipynb", "--check"]


def test_expand_paths_token_preserves_when_no_placeholder():
    """Sans `{changed_paths}`, l'argv est inchange (no-op). Aucun garde
    non-iter ne devrait subir cette substitution accidentelle."""
    out = fast_lane.expand_paths_token(["python", "x.py", "--check"], ["a"])
    assert out == ["python", "x.py", "--check"]


def test_run_iter_empty_paths_is_a_zero_no_op():
    """Un CI sans chemin est un vert silencieux, pas un garde qui a travaille.
    Le rc=0 explicite + log temoin distingue ce cas d'un garde reussi."""
    rc, log = fast_lane.run_iter(["python", "x.py", "{changed_paths}"], [], {})
    assert rc == 0
    assert "iterates_paths vide" in log


def test_run_iter_aggregates_zero_for_all_success():
    """Si chaque iteration rend 0, l'agregat est 0 (succes global)."""
    argv = [sys.executable, "-c", "import sys; sys.exit(0)"]
    rc, log = fast_lane.run_iter(argv, ["a", "b", "c"], {})
    assert rc == 0
    assert "--- a ---" in log
    assert "--- b ---" in log
    assert "--- c ---" in log


def test_run_iter_aggregates_first_failure_to_one():
    """Au moins une iteration echoue => rc agrege > 0. Le moteur traduit
    ensuite `rc != 0` en conclusion `failure` (pour les gardes `blocking`).
    On verifie juste l'agregat > 0 ici."""
    argv = [sys.executable, "-c",
            "import sys; sys.exit(1 if '{changed_paths}' == 'b' else 0)"]
    rc, log = fast_lane.run_iter(argv, ["a", "b", "c"], {})
    assert rc == 1
    assert "exit 1" in log


# ---------------------------------------------------------------------------
# 4. Execution et capture
# ---------------------------------------------------------------------------

def test_run_argv_captures_exit_code_and_output():
    rc, log = fast_lane.run_argv(
        [sys.executable, "-c", "import sys; print('bonjour'); sys.exit(3)"], {})
    assert rc == 3
    assert "bonjour" in log
    assert "exit 3" in log


def test_payload_of_strips_the_header_added_by_run_argv():
    rc, log = fast_lane.run_argv(
        [sys.executable, "-c", "print('{\"k\": 1}')"], {})
    assert rc == 0
    assert fast_lane.payload_of(log).strip() == '{"k": 1}'


def test_substitute_leaves_unknown_braces_alone():
    """Regression : `str.format` aurait leve KeyError sur ces trois formes.

    Aucune n'est dans le registre pilote ; toutes apparaitront quand il
    grossira (filtre jq, quantificateur regex, litteral JSON). L'echec serait
    une panne d'infrastructure que le log rendrait indiscernable d'un verdict.
    """
    ctx = {"pr_number": "42", "base_ref": "origin/main"}
    argv = ['.workflow_runs[] | {n: .name}', 'a{2,3}b', '{"k": 1}',
            '--pr', '{pr_number}']
    assert fast_lane.substitute(argv, ctx) == [
        '.workflow_runs[] | {n: .name}', 'a{2,3}b', '{"k": 1}', '--pr', '42']


def test_run_argv_reports_timeout_as_a_verdict_not_an_exception(monkeypatch):
    monkeypatch.setattr(fast_lane, "GUARD_TIMEOUT_S", 1)
    rc, log = fast_lane.run_argv(
        [sys.executable, "-c", "import time; time.sleep(30)"], {})
    assert rc == 124
    assert "delai depasse" in log


# ---------------------------------------------------------------------------
# 5. Verification de restauration d'arbre
# ---------------------------------------------------------------------------

def test_tree_is_clean_detects_a_dirty_path(tmp_path, monkeypatch):
    subprocess.run(["git", "init", "-q", str(tmp_path)], check=True)
    (tmp_path / "f.txt").write_text("un", encoding="utf-8")
    subprocess.run(["git", "-C", str(tmp_path), "add", "f.txt"], check=True)
    subprocess.run(["git", "-C", str(tmp_path), "-c", "user.email=t@t",
                    "-c", "user.name=t", "commit", "-qm", "init"], check=True)
    monkeypatch.setattr(fast_lane, "REPO_ROOT", tmp_path)

    clean, dirt = fast_lane.tree_is_clean(["f.txt"])
    assert clean is True and dirt == ""

    (tmp_path / "f.txt").write_text("deux", encoding="utf-8")
    clean, dirt = fast_lane.tree_is_clean(["f.txt"])
    assert clean is False
    assert "f.txt" in dirt


# ---------------------------------------------------------------------------
# 6. Emission
# ---------------------------------------------------------------------------

def test_dry_run_publishes_nothing(capsys, monkeypatch):
    def explode(*a, **k):  # pragma: no cover - doit rester non appele
        raise AssertionError("aucun appel reseau ne doit avoir lieu a blanc")
    monkeypatch.setattr(subprocess, "run", explode)
    fast_lane.emit_check_run("o/r", "sha", "n", "success", "t", "s",
                             dry_run=True)
    assert "a-blanc" in capsys.readouterr().out


def test_summary_is_truncated_below_the_api_limit(monkeypatch):
    captured = {}

    class Fake:
        returncode = 0
        stdout = ""
        stderr = ""

    def fake_run(cmd, **kwargs):
        captured["payload"] = kwargs.get("input", "")
        return Fake()

    monkeypatch.setattr(subprocess, "run", fake_run)
    fast_lane.emit_check_run("o/r", "sha", "n", "success", "t", "x" * 200000,
                             dry_run=False)
    assert len(captured["payload"]) < 70000


# ---------------------------------------------------------------------------
# 5. Bascule rename-safe : purge des additions fantomes
# ---------------------------------------------------------------------------

def test_stale_added_paths_extrait_les_additions_staged():
    porcelain = (
        "A  MyIA.AI.Notebooks/GameTheory/GameTheory-1-Setup.ipynb\n"
        "A  MyIA.AI.Notebooks/GameTheory/GameTheory-2-NormalForm.ipynb\n"
        "?? .fast-lane-tmp/ecrit-par-un-garde.json\n"
        "M  scripts/ci/fast_lane.py\n"
    )
    assert fast_lane.stale_added_paths(porcelain) == [
        "MyIA.AI.Notebooks/GameTheory/GameTheory-1-Setup.ipynb",
        "MyIA.AI.Notebooks/GameTheory/GameTheory-2-NormalForm.ipynb",
    ]


def test_stale_added_paths_dequote_les_chemins_porcelain():
    # porcelain C-quotte les chemins avec caracteres speciaux
    porcelain = 'A  "MyIA.AI.Notebooks/GenAI/fig\303\251e.png"\n'
    assert fast_lane.stale_added_paths(porcelain) == [
        "MyIA.AI.Notebooks/GenAI/fig\303\251e.png"]


def test_stale_added_paths_vide_sur_arbre_propre():
    assert fast_lane.stale_added_paths("") == []


def test_bascule_rename_safe_sur_mini_depot(tmp_path):
    """Le cas exact de la PR zero-pad : base contient l'ancien nom, HEAD le
    nouveau. Deux bascules laissaient l'ancien en addition staged ; la purge
    doit restaurer l'arbre exact de HEAD."""
    def g(*args):
        return subprocess.run(["git", *args], cwd=tmp_path,
                              encoding="utf-8", errors="replace",
                              capture_output=True, text=True)
    g("init", "-q", ".")
    g("config", "user.email", "t@example.com")
    g("config", "user.name", "t")
    (tmp_path / "dir").mkdir()
    (tmp_path / "dir" / "old-name.txt").write_text("v1", encoding="utf-8")
    g("add", "-A")
    g("commit", "-qm", "base: old-name")
    base_sha = g("rev-parse", "HEAD").stdout.strip()
    (tmp_path / "dir" / "old-name.txt").rename(tmp_path / "dir" / "new-name.txt")
    g("add", "-A")
    g("commit", "-qm", "head: renamed")
    # -- bascule puis restauration, comme en phase 2 ----------------------
    assert g("checkout", base_sha, "--", "dir").returncode == 0
    assert g("checkout", "HEAD", "--", "dir").returncode == 0
    st = g("status", "--porcelain", "--", "dir")
    stale = fast_lane.stale_added_paths(st.stdout)
    assert stale == ["dir/old-name.txt"], (
        "le fantome doit etre detecte ; sans lui la bascule n'est pas "
        "rename-safe")
    assert g("rm", "-fq", "--", *stale).returncode == 0
    clean, dirt = fast_lane.tree_is_clean(["dir"]) if hasattr(
        fast_lane, "tree_is_clean") else (None, None)
    # tree_is_clean est bien expose : l'arbre doit etre revenu exact
    assert (tmp_path / "dir" / "new-name.txt").exists()
    assert not (tmp_path / "dir" / "old-name.txt").exists()
    assert clean is True, dirt


# ---------------------------------------------------------------------------
# 5. Tranche 1 d'absorption (#12567) -- mode mixte ombre/canonique
# ---------------------------------------------------------------------------

def test_tranche1_guards_are_absorbed_and_pilot_is_not():
    """Le flag `absorbed` est le contrat de la tranche : un garde absorbe
    rend son verdict sous son nom canonique (donc rougissant), un garde du
    pilote reste en observation. Si les deux lots se melangent, soit le
    pilote bloque sans preuve de comparaison, soit la tranche absorbee est
    neutralisee et son garde d'origine parti sans remplacement.

    Lot PILOTE absorbe (#12856 etape 3, programme #12567) : les DOUZE gardes
    de PILOT_ABSORBED_LOT_12856 ont conclu leur comparaison -- job renomme
    byte-identique + declencheur `pull_request` retire dans le meme commit,
    pour les gardes a workflow ; absorption seule, pour le garde natif.
    Le lot est EPINGLE par intention : absorber un treizieme garde PILOT sans
    mettre a jour cette liste (ni le checker d'identite) doit rougir ici --
    chaque absorption du pilote est un geste trace, pas un effet de bord."""
    assert TRANCHE1, "la tranche 1 est vide : ce test n'exerce plus rien"
    for guard in TRANCHE1:
        assert guard.absorbed, f"{guard.name} doit porter absorbed=True"
    absorbes_pilote = {g.name for g in PILOT if g.absorbed}
    assert absorbes_pilote == PILOT_ABSORBED_LOT_12856, (
        f"gardes PILOT absorbes = {sorted(absorbes_pilote)} != lot epingle "
        f"{sorted(PILOT_ABSORBED_LOT_12856)} : absorption ou desabsorption "
        "non tracee -- mettre a jour le lot ET verifier que le workflow "
        "concerne a perdu son declencheur pull_request")


def test_absorbed_workflows_no_longer_trigger_on_pull_request():
    """Chaque garde absorbe voit son workflow d'origine retire du
    declenchement `pull_request` -- sinon le garde tourne deux fois (une
    fois canonique par la voie rapide, une fois par son workflow) et la
    mutualisation ne sauve aucun run. Verification textuelle ancre'e :
    `pull_request:` en debut d'indentation sous `on:`.

    Depuis l'etape 3 de #12856 le contrat couvre TOUT garde absorbe du
    registre (decouverte dynamique des listes de Guard), y compris le lot
    PILOTE absorbe -- pas seulement TRANCHE1. Les tranches declarees dans
    `TRANCHE_ALIGNMENT_EN_COURS` restent exemptees : leur absorption est
    faite par declaration mais le geste de bascule (rename + retrait du
    trigger) est encore en cours, exactement l'exemption du checker
    d'identite."""
    import re as _re
    import fast_lane_registry
    align_set = set()
    for tranche_name in fast_lane_registry.TRANCHE_ALIGNMENT_EN_COURS:
        align_set.update(
            id(g) for g in getattr(fast_lane_registry, tranche_name, []))
    absorbes = []
    for value in vars(fast_lane_registry).values():
        if isinstance(value, list) and value and all(
                isinstance(item, Guard) for item in value):
            absorbes.extend(
                g for g in value
                if g.absorbed and g.source != FAST_LANE_NATIVE
                and id(g) not in align_set)
    assert absorbes, "aucun garde absorbe : ce test ne mesurerait rien"
    for guard in absorbes:
        wf = WORKFLOWS / guard.source
        assert wf.is_file(), f"{guard.source} absent du depot"
        txt = wf.read_text(encoding="utf-8")
        assert not _re.search(r"^\s+pull_request:", txt, _re.M), (
            f"{guard.source} declenche encore sur pull_request alors que "
            f"{guard.name} est absorbe : double execution + zero run sauve")


def _drive_mixed_emission(monkeypatch, pilot_rc, tranche_rc):
    """Fait tourner main() en mode ombre avec un garde pilote et un garde
    absorbe, tous deux en echec, et capture les check-runs publies."""
    import fast_lane as fl
    pilot = Guard(name="pilote-bloquant", argv=["cmd-pilote"], source="s",
                  blocking=True)
    tranche = Guard(name="canonique-bloquant", argv=["cmd-tranche"], source="s",
                    blocking=True, paths=["**/*.ipynb"], absorbed=True)
    monkeypatch.setattr(fl, "PILOT", [pilot])
    monkeypatch.setattr(fl, "TRANCHE1", [tranche])
    # Toutes les AUTRES tranches doivent etre videes : n'en vider que quelques-unes
    # laissait tourner les gardes REELLES des tranches oubliees. Leur rc etait
    # injecte par le faux `run_argv` ci-dessous (`pilot_rc` pour tout argv autre
    # que `cmd-tranche`), donc absorber une garde de tranche bloquante rendait
    # `rc=1` et faisait rougir le job : le test de contraste du pilote mesurait
    # alors le registre au lieu de la lane a deux gardes. Mesure du 2026-10-05 :
    # l'absorption des tranches 15/16 (#19168) et 17 (#19118) a fait echouer ce
    # test, qui passait par accident tant qu'aucune tranche oubliee n'etait
    # absorbe et bloquante.
    _blank_other_tranches(monkeypatch, keep={"TRANCHE1"})
    monkeypatch.setattr(fl, "changed_files", lambda _ref: ["x.ipynb"])
    monkeypatch.setattr(
        fl, "run_argv",
        lambda argv, ctx: (tranche_rc if argv == ["cmd-tranche"]
                           else pilot_rc, "sortie"))
    monkeypatch.setattr(fl, "run_iter",
                        lambda a, p, c, warn_rc=(), fail_on_all_warn=False: (0, ""))
    monkeypatch.setattr(
        fl, "git",
        lambda *a: subprocess.CompletedProcess(a, 0, "sha", ""))
    published = []
    monkeypatch.setattr(fl, "emit_check_run",
                        lambda *a, **k: published.append(a))
    rc = fl.main(["--shadow", "--base-sha", "abc"])
    return rc, published


def test_mixed_emission_absorbed_is_canonical_and_blocking(monkeypatch):
    """Le coeur du basculement #12567 : dans une lane qui tourne en ombre,
    un garde absorbe en echec rend (a) son nom SANS prefixe ombre, (b) une
    conclusion `failure` non neutralisee, (c) fait rougir le job -- sinon la
    voie rapide publierait des verdicts que personne ne peut voir."""
    rc, published = _drive_mixed_emission(monkeypatch, pilot_rc=1,
                                          tranche_rc=1)
    by_name = {args[2]: args for args in published}
    assert "canonique-bloquant" in by_name, (
        "le garde absorbe doit porter son nom exact, sans prefixe ombre")
    assert by_name["canonique-bloquant"][3] == "failure", (
        "un bloquant absorbe en echec doit rendre failure, pas neutral")
    assert rc == 1, (
        "l'echec d'un garde absorbe doit faire rougir le job de la voie "
        "rapide -- sinon le verdict existe mais rien ne bloque")


def test_mixed_emission_pilot_stays_shadowed_and_non_blocking(monkeypatch):
    """Contraste : dans la MEME lane, le garde pilote en echec reste prefixe,
    neutralise, et ne fait pas rougir le job -- la comparaison ombre n'est
    pas conclue et ne doit pas se mettre a bloquer par effet de bord."""
    rc, published = _drive_mixed_emission(monkeypatch, pilot_rc=1,
                                          tranche_rc=0)
    names = {args[2] for args in published}
    ombre = [n for n in names if n.startswith(fast_lane.SHADOW_PREFIX)]
    assert any("pilote-bloquant" in n for n in ombre), (
        "le garde pilote doit rester sous prefixe ombre")
    for args in published:
        if "pilote-bloquant" in args[2]:
            assert args[3] == "neutral", (
                "le pilote en echec doit rester neutralise")
    assert rc == 0, (
        "un echec purement ombre ne doit pas rougir le job")


# ---------------------------------------------------------------------------
# 6. Tranche 2 d'absorption (#12567) -- ratchet autonome + warn_rc + skip
# ---------------------------------------------------------------------------

def test_tranche2_guards_are_absorbed_and_declare_their_warn_rc():
    """Meme contrat que la tranche 1, plus une clause : les detecteurs de la
    serie figure/texte rendent rc=2 sur fichier introuvable, saute par leur
    workflow d'origine -- le garde absorbe doit le declarer sous peine
    d'etre plus strict que ce qu'il remplace. Le ratchet, lui, porte un
    pre-contrôle self-test."""
    from fast_lane_registry import TRANCHE2
    assert len(TRANCHE2) == 6, (
        "la tranche 2 documente trois formes moteur portees par cinq "
        "gardes (deux ratchets autonomes bloquants -- failure-text, "
        "output-flood -- puis le ratchet autonome advisory output-collapse "
        "#15327 ; deux gardes d'iteration figure/texte ; le ratchet "
        "autonome advisory translation hot-drift #15322) ; si le nombre "
        "change, le commentaire du registre et ce test suivent")
    for guard in TRANCHE2:
        assert guard.absorbed, f"{guard.name} doit porter absorbed=True"
    warners = {g.name for g in TRANCHE2 if g.warn_rc}
    assert warners == {
        "No fabricated text output in changed notebooks",
        "No degenerate figure in changed notebooks",
    }, ("seuls les detecteurs figure/texte portent un warn_rc ; le ratchet "
        "est binaire et ne doit pas en declarer")
    ratchet = next(g for g in TRANCHE2 if g.pre_argv)
    assert "--self-test" in " ".join(ratchet.pre_argv)


def test_pre_argv_failure_short_circuits_the_guard(monkeypatch):
    """Un self-test en echec est LE verdict du garde : le scan ne tourne pas
    (un detecteur debranche ne doit pas rendre vert par son silence), le
    check-run porte l'echec, et le job rougit -- garde absorbe bloquant."""
    import fast_lane as fl
    guard = Guard(name="ratchet-test", argv=["cmd-scan"],
                  pre_argv=["cmd-selftest"], source="s",
                  blocking=True, absorbed=True, paths=["**/*.ipynb"])
    calls = []
    monkeypatch.setattr(fl, "PILOT", [])
    monkeypatch.setattr(fl, "TRANCHE1", [guard])
    _blank_other_tranches(monkeypatch, keep={"TRANCHE1"})
    monkeypatch.setattr(fl, "changed_files", lambda _ref: ["x.ipynb"])

    def fake_run_argv(argv, ctx):
        calls.append(list(argv))
        return (3, "witness non matche") if argv == ["cmd-selftest"] else (0, "")
    monkeypatch.setattr(fl, "run_argv", fake_run_argv)
    monkeypatch.setattr(
        fl, "git",
        lambda *a: subprocess.CompletedProcess(a, 0, "sha", ""))
    published = []
    monkeypatch.setattr(fl, "emit_check_run",
                        lambda *a, **k: published.append(a))
    rc = fl.main(["--shadow", "--base-sha", "abc"])
    assert ["cmd-selftest"] in calls, "le pre-contrôle doit etre execute"
    assert ["cmd-scan"] not in calls, (
        "un self-test en echec doit court-circuiter le scan")
    assert rc == 1, "l'echec du pre-contrôle d'un absorbe bloquant rougit"
    assert published[0][3] == "failure"


def test_pre_argv_success_chains_into_the_scan(monkeypatch):
    import fast_lane as fl
    guard = Guard(name="ratchet-ok", argv=["cmd-scan"],
                  pre_argv=["cmd-selftest"], source="s",
                  blocking=True, absorbed=True, paths=["**/*.ipynb"])
    calls = []
    monkeypatch.setattr(fl, "PILOT", [])
    monkeypatch.setattr(fl, "TRANCHE1", [guard])
    _blank_other_tranches(monkeypatch, keep={"TRANCHE1"})
    monkeypatch.setattr(fl, "changed_files", lambda _ref: ["x.ipynb"])

    def fake_run_argv(argv, ctx):
        calls.append(list(argv))
        return (0, "SELF-TEST OK")
    monkeypatch.setattr(fl, "run_argv", fake_run_argv)
    monkeypatch.setattr(
        fl, "git",
        lambda *a: subprocess.CompletedProcess(a, 0, "sha", ""))
    monkeypatch.setattr(fl, "emit_check_run", lambda *a, **k: None)
    rc = fl.main(["--shadow", "--base-sha", "abc"])
    assert ["cmd-selftest"] in calls and ["cmd-scan"] in calls
    assert rc == 0


def test_absorbed_workflows_of_tranche2_no_longer_trigger_on_pull_request():
    import re as _re
    from fast_lane_registry import TRANCHE2
    for guard in TRANCHE2:
        wf = WORKFLOWS / guard.source
        assert wf.is_file(), f"{guard.source} absent du depot"
        txt = wf.read_text(encoding="utf-8")
        assert not _re.search(r"^\s+pull_request:", txt, _re.M), (
            f"{guard.source} declenche encore sur pull_request alors que "
            f"{guard.name} est absorbe : double execution + zero run sauve")


def test_every_tranche_in_the_registry_is_run_by_the_engine():
    """Incident de cablage #14469 (constate 2026-09-05, corrige avec
    TRANCHE7) : TRANCHE6 etait definie dans fast_lane_registry.py mais
    JAMAIS importee ni agregree par fast_lane.py -- le garde deaccent
    etait enregistre, `absorbed=True`, workflow dispatch-only... et muet
    sur toutes les PRs. Un organe enregistre mais non branche est
    indiscernable d'un organe absent (lecon #11685). Ce test epingle la
    parite registre -> moteur sur les DEUX moities du cablage : l'import
    (hasattr) ET l'agregat de selection dans main()."""
    import re as _re
    import fast_lane_registry as registry
    engine_src = Path(fast_lane.__file__).read_text(encoding="utf-8")
    names = sorted(k for k in vars(registry)
                   if _re.fullmatch(r"TRANCHE\d+", k))
    assert names, "aucune TRANCHE trouvee : introspection cassee"
    m = _re.search(r"guards = \[g for g in ([^\]]+)\]", engine_src, _re.S)
    assert m, "agregat `guards = [g for g in ...]` introuvable dans main()"
    aggregate = m.group(1)
    for name in names:
        assert hasattr(fast_lane, name), (
            f"{name} est definie dans fast_lane_registry.py mais pas "
            f"importee par fast_lane.py : garde enregistre et muet "
            f"(incident #14469)")
        assert _re.search(rf"\b{name}\b", aggregate), (
            f"{name} est importee mais absente de l'agregat de main() : "
            f"ses gardes ne tournent jamais")


def test_no_module_level_name_is_assigned_twice_in_the_registry():
    """Incident #19374 (suivi d'integration, mesure 2026-10-08) : la tranche
    eol-blob a pris le nom module-level ``TRANCHE18`` deja porte plus bas
    par la tranche docs-index (#19260). Python execute le module de haut en
    bas : la seconde affectation ecrasait la premiere, ``eol-blob-guard``
    etait enregistree mais muette -- et
    ``test_every_tranche_in_the_registry_is_run_by_the_engine`` passait
    quand meme, car ``vars()`` ne voit que la valeur FINALE du nom. Ce test
    ferme la classe : aucun nom du registre n'est affecte deux fois au
    niveau module (TRANCHE ou constante -- l'ecrasement d'une constante
    serait le meme defaut, plus silencieux encore). Seules les formes qui
    RE-LIENT le nom comptent (``Assign``/``AnnAssign``) : ``X += [...]``
    etend la valeur au lieu de la remplacer, ce n'est pas l'ombre
    silencieuse mesuree ici."""
    import ast
    import fast_lane_registry as registry

    def double_assignments(tree):
        seen = {}
        for node in tree.body:
            targets = []
            if isinstance(node, ast.Assign):
                targets = node.targets
            elif isinstance(node, ast.AnnAssign):
                targets = [node.target]
            for target in targets:
                if isinstance(target, ast.Name):
                    seen.setdefault(target.id, []).append(target.lineno)
        return {n: lines for n, lines in seen.items() if len(lines) > 1}

    src = Path(registry.__file__).read_text(encoding="utf-8")
    duplicates = double_assignments(ast.parse(src))
    assert not duplicates, (
        f"noms module-level affectes plusieurs fois dans "
        f"fast_lane_registry.py (lignes {duplicates}) : la derniere "
        f"affectation ecrase les precedentes -- garde enregistree, muette "
        f"(incident #19374)")

    # Controle positif du detecteur sur la forme exacte de l'incident
    # (deux affectations du meme nom annote, la seconde gagne) : sans lui,
    # un futur refactor du collecteur pourrait rendre le filet muet sans
    # jamais rougir -- un motif de detection se valide par ses faux
    # negatifs.
    synthetic = ast.parse(
        "TRANCHE18: list[int] = [1]\n"
        "TRANCHE18: list[int] = [2]\n"
        "SINGLE: int = 3\n"
    )
    assert set(double_assignments(synthetic)) == {"TRANCHE18"}


def test_smartcontract_guards_are_native_blocking_deltas():
    assert {guard.name for guard in TRANCHE8} == {
        "Smart-contract engine proof ratchet",
        "Smart-contract standards and execution ratchet",
    }
    for guard in TRANCHE8:
        assert guard.source == FAST_LANE_NATIVE
        assert guard.blocking is True
        assert guard.absorbed is True
        assert guard.needs_base is True
        assert guard.delta_argv
        assert guard.swap_paths == [
            "MyIA.AI.Notebooks/SymbolicAI/SmartContracts"
        ]
        assert "{base_json}" in guard.delta_argv
        assert "{head_json}" in guard.delta_argv


def test_warn_rc_incident_coherent_on_all_three_surfaces(monkeypatch):
    """Un rc=2 declare en warn_rc doit etre COHERANT sur les TROIS surfaces :
    conclusion du check-run, titre, et rouge du job. Depuis #17941, un rc
    warn qui ATTEINT l'emission est un incident du garde (Pattern 0 : gh/git
    en echec avant toute analyse) -- la coherence est neutral + titre
    distinct + job non rouge, PAS un success silencieux : un quitus vert
    sur une panne serait un auto-desarmement du garde (#8655/#8656).
    conclusion_for garde le mapping warn_rc -> 0 pour les usages internes
    (les gardes Pattern 1 absorbe leurs warn fichier-par-fichier dans
    run_iter et n'atteignent jamais l'emission avec un rc warn)."""
    guard = Guard(name="warneur", argv=["cmd-w"], source="s",
                  blocking=True, absorbed=True,
                  warn_rc=(2,), paths=["**/*.ipynb"])
    assert fast_lane.conclusion_for(guard, 2) == "success"
    assert fast_lane.conclusion_for(guard, 1) == "failure"
    assert fast_lane.conclusion_for(guard, 0) == "success"

    import fast_lane as fl
    monkeypatch.setattr(fl, "PILOT", [])
    monkeypatch.setattr(fl, "TRANCHE1", [guard])
    _blank_other_tranches(monkeypatch, keep={"TRANCHE1"})
    monkeypatch.setattr(fl, "changed_files", lambda _ref: ["x.ipynb"])
    monkeypatch.setattr(fl, "run_argv", lambda argv, ctx: (2, "illisible"))
    monkeypatch.setattr(
        fl, "git",
        lambda *a: subprocess.CompletedProcess(a, 0, "sha", ""))
    published = []
    monkeypatch.setattr(fl, "emit_check_run",
                        lambda *a, **k: published.append(a))
    rc = fl.main(["--shadow", "--base-sha", "abc"])
    assert rc == 0, "un rc warn ne doit pas rougir le job"
    assert published[0][3] == "neutral", (
        "#17941 : incident du garde = verdict inconnu, pas success silencieux")
    assert "verdict inconnu" in published[0][4], published[0][4]


def test_iter_paths_skips_files_deleted_by_the_pr(monkeypatch):
    """Fidelite au `[ -f \"$nb\" ] || continue` des workflows d'origine : un
    notebook SUPPRIME par la PR ne doit jamais atteindre le detecteur -- sinon
    son code \"illisible\" (rc=2) deviendrait un verdict sur un fichier que
    l'original n'examinait pas."""
    import fast_lane as fl
    from fast_lane_registry import TRANCHE2
    seen_paths: list[list[str]] = []
    real_iter = fl.run_iter

    def spy_iter(argv, paths, ctx, warn_rc=(), fail_on_all_warn=False):
        seen_paths.append(list(paths))
        return real_iter(argv, paths, ctx, warn_rc=warn_rc,
                         fail_on_all_warn=fail_on_all_warn)

    fig = next(g for g in TRANCHE2
               if g.name.startswith("No degenerate figure"))
    monkeypatch.setattr(fl, "PILOT", [])
    monkeypatch.setattr(fl, "TRANCHE1", [])
    monkeypatch.setattr(fl, "TRANCHE2", [fig])
    _blank_other_tranches(monkeypatch, keep={"TRANCHE2"})

    # Un notebook REEL (pour le cas here) + un chemin absent (gone) : le
    # filtre doit garder le premier et ecarter le second.
    import os as _os
    real_nb = None
    for root, dirs, files in _os.walk(fl.REPO_ROOT / "MyIA.AI.Notebooks"):
        for f in files:
            if f.endswith(".ipynb"):
                real_nb = _os.path.relpath(
                    _os.path.join(root, f), fl.REPO_ROOT).replace(_os.sep, "/")
                break
        if real_nb:
            break
        dirs[:] = dirs[:3]  # profondeur bornee : le premier trouve suffit
    assert real_nb, "l'arbre de test ne porte aucun notebook"

    gone = "MyIA.AI.Notebooks/B/gone.ipynb"
    monkeypatch.setattr(fl, "changed_files", lambda _ref: [real_nb, gone])
    monkeypatch.setattr(fl, "run_iter", spy_iter)
    monkeypatch.setattr(
        fl, "git",
        lambda *a: subprocess.CompletedProcess(a, 0, "sha", ""))
    monkeypatch.setattr(fl, "emit_check_run", lambda *a, **k: None)
    fl.main(["--shadow", "--base-sha", "abc"])

    examined = seen_paths[0] if seen_paths else []
    assert real_nb in examined, (
        f"le notebook existant {real_nb} doit etre examine")
    assert gone not in examined, (
        "un fichier supprime par la PR ne doit pas atteindre le detecteur")


# ---------------------------------------------------------------------------
# 7. Tranche 4 (#12396) -- gates SVG absorbes + controle positif d'identite
# ---------------------------------------------------------------------------

def test_tranche4_guards_are_absorbed_svg_and_declare_warn_rc():
    """Le noyau du grain #12396 -- le gate MARKDOWN md-content-loss (noyau de
    la tranche, seul "advisory markdown" a verdict check-run encore en
    workflow dedie) -- plus les 4 gates SVG de la serie #6959/#6971/#7008
    (#12384), absorbes avec EXACTEMENT la forme eprouvee de degenerate-figure
    (tranche 2) : iter par notebook change, rc=1 defaut / rc=2 illisible
    declare en warn_rc, bloquant."""
    from fast_lane_registry import TRANCHE4
    assert len(TRANCHE4) == 5, (
        "la tranche 4 documente 5 gates (1 markdown + 4 SVG) ; si le nombre "
        "change, le commentaire du registre et ce test suivent")
    for guard in TRANCHE4:
        assert guard.absorbed, f"{guard.name} doit porter absorbed=True"
        assert guard.blocking, (
            f"{guard.name} remplace un gate qui rougit le job : il doit "
            "rougir aussi")
        assert guard.iterates_paths, (
            f"{guard.name} remplace une boucle par notebook : il doit "
            "iterer les chemins")
        assert guard.warn_rc == (2,), (
            f"{guard.name} doit declarer rc=2 illisible comme les sources")
    svg = {g.name for g in TRANCHE4 if "SVG" in g.name}
    assert svg == {
        "No SVG broken-geometry (negative-dim) defect in changed notebooks",
        "No SVG decimal-comma defect in changed notebooks",
        "No SVG empty-display defect in changed notebooks",
        "No offscreen-flat SVG in changed notebooks",
    }, "les noms canoniques doivent etre ceux des jobs des workflows sources"
    md = next(g for g in TRANCHE4 if "markdown" in g.name)
    assert md.needs_base, (
        "md-content-loss diffe contre la base git (`--base {base_ref}`) : "
        "il doit declarer needs_base")
    assert md.fail_on_all_warn, (
        "md-content-loss porte l'anti-auto-desarmement AGREGE (#8655/#8656) : "
        "il doit le declarer -- sinon un detecteur casse rendrait un quitus "
        "vert par silence")


def test_absorbed_workflows_of_tranche4_no_longer_trigger_on_pull_request():
    import re as _re
    from fast_lane_registry import TRANCHE4
    for guard in TRANCHE4:
        wf = WORKFLOWS / guard.source
        assert wf.is_file(), f"{guard.source} absent du depot"
        txt = wf.read_text(encoding="utf-8")
        assert not _re.search(r"^\s+pull_request:", txt, _re.M), (
            f"{guard.source} declenche encore sur pull_request alors que "
            f"{guard.name} est absorbe : double execution + zero run sauve")


def test_tranche4_iterate_paths_restricted_to_asset_glob():
    """Regression #13220 : les gardes TRANCHE4 portent, comme le workflow
    d'origine, le detecteur + le workflow dans `paths` (le declencheur, pour
    que la garde reparte quand ils changent) -- mais leur boucle interne
    itere UNIQUEMENT le glob d'actifs. Si `iteration` tombait sur `paths`
    en entier, un `.yml`/`.py` change serait passe au detecteur de
    notebooks -> rc=2 -> faux echec sur une PR qui ne touche AUCUN notebook
    (incident : la PR qui ajoute la tranche echouait sur ses propres gardes).
    `iterate_paths` doit donc restreindre a l'actif et exclure tout
    non-notebook present dans `paths`."""
    from fast_lane_registry import TRANCHE4
    ASSET = "MyIA.AI.Notebooks/**/*.ipynb"
    for guard in TRANCHE4:
        assert guard.iterate_paths, (
            f"{guard.name} doit restreindre l'iteration a l'actif"
            " (`iterate_paths`) -- sinon une PR workflow/detecteur seule "
            "echoue a tort (incident #13220)")
        assert guard.iterate_paths == [ASSET], (
            f"{guard.name} doit iterer UNIQUEMENT {ASSET}, got "
            f"{guard.iterate_paths}")
        extras = set(guard.paths) - set(guard.iterate_paths)
        assert extras, (
            f"{guard.name} : sans declencheur distinct de l'iteration, "
            "le detecteur/workflow ne serait jamais dans `paths` et la garde "
            "ne repartirait pas quand ils changent")
        assert all("*" in e or e.endswith((".py", ".yml")) for e in extras), (
            f"{guard.name} : les entrees de `paths` hors iteration devraient "
            f"etre detecteur/workflow, got {extras}")


def test_absorbed_names_are_byte_identical_to_source_job_names():
    """Le livrable propre de #12396 : le controle positif que les tranches
    1/2 n'ont jamais eu. `guard.name` doit etre byte-identique au nom de
    check-run rendu par le workflow source (`job.name` ou la cle du job) --
    sinon le rename casse la protection de branche : le check requis porte
    l'ancien nom, l'emission sous un nom different ne le satisfait ni le
    rougit (incident #12175)."""
    import check_absorbed_check_run_identity as ident
    problems = ident.mismatches()
    assert problems == [], (
        "identite byte-a-byte des gardes absorbes cassee :\n"
        + "\n".join(problems))


def test_absorbed_identity_control_detects_a_rename(monkeypatch):
    """CONTROLE POSITIF DU CONTROLE : si `guard.name` diverge de la source,
    le verificateur doit le voir -- sinon il mesurerait rien et le test
    precedent deviendrait du theater."""
    import dataclasses
    import check_absorbed_check_run_identity as ident
    premier = ident.reg.TRANCHE1[0]
    renomme = dataclasses.replace(premier, name="renomme-oubli-canonique")
    monkeypatch.setattr(ident.reg, "TRANCHE1", [renomme])
    problems = ident.mismatches()
    assert any("renomme-oubli-canonique" in p for p in problems), problems


def test_absorbed_identity_control_detects_a_missing_source(monkeypatch):
    import dataclasses
    import check_absorbed_check_run_identity as ident
    premier = ident.reg.TRANCHE1[0]
    fantome = dataclasses.replace(premier, source="workflow-fantome.yml")
    monkeypatch.setattr(ident.reg, "TRANCHE1", [fantome])
    problems = ident.mismatches()
    assert any("workflow-fantome.yml" in p for p in problems), problems


def test_run_iter_fail_on_all_warn_returns_failure_when_every_file_warns(
        monkeypatch):
    """Anti-auto-desarmement AGREGE (#8655/#8656) : si CHAQUE fichier rend un
    rc de `warn_rc`, run_iter doit rendre 1 (fail loud) -- un detecteur casse
    ne produit pas la bonne conclusion par silence. Sans ce flag, le warn_rc
    lisserait la panne en succes et absorber muterait la propriete du
    workflow d'origine."""
    import fast_lane as fl
    monkeypatch.setattr(fl, "run_argv",
                        lambda argv, ctx: (2, "illisible"))
    rc, log = fl.run_iter(["python", "x.py", "{changed_paths}"],
                          ["a.ipynb", "b.ipynb"], {},
                          warn_rc=(2,), fail_on_all_warn=True)
    assert rc == 1, (
        "tous les fichiers a l'etat illisible doit rougir le garde")
    assert "anti-auto-desarmement" in log


def test_run_iter_fail_on_all_warn_does_not_fire_on_mixed_results(
        monkeypatch):
    """Le flag ne doit se declencher que si TOUS les fichiers ont ete
    illisibles. Un seul illisible parmi des fichiers sains = la panne est
    locale, le garde a bien travaille ailleurs -> agregat normal (le warn_rc
    lisse l'illisible en succes, pas de fail loud)."""
    import fast_lane as fl

    def fake(argv, ctx):
        return (2, "illisible") if ctx["changed_paths"] == "a.ipynb" else (0, "ok")
    monkeypatch.setattr(fl, "run_argv", fake)
    rc, log = fl.run_iter(["python", "x.py", "{changed_paths}"],
                          ["a.ipynb", "b.ipynb"], {},
                          warn_rc=(2,), fail_on_all_warn=True)
    assert rc == 0, (
        "un mixte (1 illisible + 1 sain) ne doit pas fail loud : le garde a "
        "bien travaille ailleurs")


def test_run_iter_fail_on_all_warn_ignores_empty_paths():
    """Vide = aucun fichier a examiner, pas un detecteur casse : le no-op
    reste 0, meme avec le flag arme (aucune iteration => aucun warn)."""
    rc, log = fast_lane.run_iter(["python", "x.py", "{changed_paths}"],
                                 [], {}, warn_rc=(2,), fail_on_all_warn=True)
    assert rc == 0
    assert "iterates_paths vide" in log
# 9. TRANCHE 3 (#13097 remede A) : absorption de regression-guard
# ---------------------------------------------------------------------------

def test_tranche3_registry_integrity():
    """Le garde absorbe doit reproduire le contrat du workflow d'origine :
    nom canonique du check-run, advisory jamais bloquant, iteration par
    notebook change, rc=2 (import casse) mappe comme l'original."""
    assert len(TRANCHE3) == 1
    guard = TRANCHE3[0]
    assert guard.name == "No notebook health regression"
    assert guard.source == "regression-guard.yml"
    assert guard.absorbed is True
    # ADVISORY (user 2026-06-20) : le workflow d'origine sort TOUJOURS 0 --
    # le caractere report-only doit survivre a l'absorption.
    assert guard.blocking is False
    assert guard.iterates_paths is True
    assert "{changed_paths}" in guard.argv
    assert guard.warn_rc == (2,)
    assert guard.needs_base is True


def test_absorbed_guards_sources_never_fire_on_pull_request():
    """Contrat d'absorption (TRANCHE1/2/3) : un garde absorbe rend son
    verdict dans la lane ; si son workflow source se declenchait encore sur
    `pull_request`, la PR recevrait DEUX check-runs du meme nom (le job
    d'origine + la lane) et toute divergence entre les deux deviendrait un
    faux signal. Le fichier source doit garder `workflow_dispatch` (maintien
    manuel) mais plus jamais `pull_request`."""
    import re as _re
    workflows = Path(__file__).resolve().parents[2] / ".github" / "workflows"
    for guard in TRANCHE1 + TRANCHE2 + TRANCHE3:
        wf = workflows / guard.source
        assert wf.is_file(), f"{guard.source} absent du depot"
        content = wf.read_text(encoding="utf-8")
        assert "pull_request:" not in content, (
            f"{guard.source} porte encore un declencheur pull_request alors "
            f"que {guard.name} est absorbe (double verdict)"
        )
        assert "workflow_dispatch" in content, (
            f"{guard.source} doit garder workflow_dispatch (maintien manuel)"
        )


def test_tranche3_scan_paths_cover_the_scanner_itself():
    """Une edition DU SCANNER (regression_scan.py ou ses siblings) doit
    re-declencher le garde -- sinon un scanner casse ne serait plus jamais
    re-examine sur les PR qui le reparent."""
    guard = TRANCHE3[0]
    for needle in (
        "scripts/notebook_tools/regression_scan.py",
        "scripts/notebook_tools/regression_allowlist.json",
        "scripts/notebook_tools/diagnose_broken.py",
        "scripts/notebook_tools/forensic_scan.py",
    ):
        assert needle in guard.paths, f"{needle} absent des paths du garde"


# ---------------------------------------------------------------------------
# 8. Tranche 5 d'absorption (#12567) -- testpaths vs CI coverage
# ---------------------------------------------------------------------------

def test_tranche5_guards_are_absorbed_single_testpaths_guard():
    """Tranche 5 = un seul garde : `testpaths vs CI coverage` (derniere mono-script
    absorbable restant apres exclusion PR-write, cf commentaire registre). Forme
    simple : scan global, pas de base, pas d'iter_paths, pas de warn_rc, bloquant.
    Meme squelette que la forme 1 de la tranche 1 (check-links), mais avec un
    filtre `paths:` restrictif pour preserver le declenchement d'origine (la
    garde ne sert que si pytest.ini ou les workflows declares bougent).
    """
    assert len(TRANCHE5) == 1, (
        "la tranche 5 documente 1 seul garde (testpaths-coverage-guard) ; "
        "si le nombre change, le commentaire du registre et ce test suivent"
    )
    guard = TRANCHE5[0]
    assert guard.name == "testpaths vs CI coverage", (
        f"nom canonique = nom de job du workflow source : "
        f"attendu `testpaths vs CI coverage`, obtenu `{guard.name}`"
    )
    assert guard.absorbed, f"{guard.name} doit porter absorbed=True"
    assert guard.blocking, (
        f"{guard.name} remplace un gate qui rougit le job d'origine"
    )
    assert guard.source == "testpaths-coverage-guard.yml"
    # Forme : pas d'iter_paths, pas de delta, pas de pre_argv, pas de warn_rc
    # -- scan global simple comme la tranche 1 forme 1.
    assert not guard.iterates_paths, (
        f"{guard.name} est un scan global, pas une boucle par fichier"
    )
    assert not guard.delta_argv, (
        f"{guard.name} ne delta pas vs la base (lit pytest.ini + workflows)"
    )
    assert not guard.pre_argv
    assert guard.warn_rc == ()
    # Filtre paths reporte tel quel depuis le workflow d'origine : pytest.ini
    # + les 5 workflows declares comme sources de verite + le script lui-meme.
    for needle in (
        "pytest.ini",
        "scripts/check_testpaths_coverage.py",
        ".github/workflows/scripts-tests.yml",
        ".github/workflows/ml-tests.yml",
        ".github/workflows/secret-scan.yml",
        ".github/workflows/secret-scan-controls.yml",
        ".github/workflows/ict-tests.yml",
        ".github/workflows/testpaths-coverage-guard.yml",
    ):
        assert needle in guard.paths, (
            f"{needle} doit figurer dans les paths du garde (declenchement "
            f"d'origine a preserver)"
        )


def test_le_registre_passe_l_inventaire_et_la_baseline_du_ratchet():
    """#26773 : le ratchet de dette n'existe que si l'argv porte ses deux drapeaux.

    Le garde est absorbe : son argv vient de ce registre, pas du workflow
    source. Deux pannes y sont muettes, et aucune n'est visible depuis le
    script :

    - sans `--inventory`, le script retombe sur ses quatre sens historiques
      (`testpaths` declares) et ne calcule plus aucun sens d'inventaire : le
      ratchet de dette cesse de mesurer quoi que ce soit, en vert ;
    - sans `--baseline`, l'inventaire juge contre une dette vide, donc toute
      la dette enregistree redevient du NOUVEAU et chaque PR rougit pour des
      findings que `main` porte deja.

    La seconde panne est bruyante, la premiere ne l'est pas : c'est elle que
    cette epingle existe pour rendre visible.

    Les deux chemins de declenchement T4 (`**/tests/**`, `**/test_*.py`) sont
    epingles ici pour la meme raison : sans eux le ratchet reste juste mais
    ne tourne plus sur les PR qui le concernent, et rien d'autre ne le dit --
    la liste de `paths` du test d'absorption ne les couvre pas.
    """
    guard = TRANCHE5[0]
    import run_testpaths_and_scripts_root_guards as combined_guard

    assert guard.argv == [
        "python",
        "scripts/ci/run_testpaths_and_scripts_root_guards.py",
    ], f"le garde doit lancer son wrapper fusionné, obtenu {guard.argv}"
    testpaths_args = combined_guard.TESTPATHS_ARGS
    assert "--inventory" in testpaths_args, (
        f"`{guard.name}` sans --inventory : les sens d'inventaire ne sont "
        f"plus calcules et le ratchet de dette devient muet "
        f"(args={testpaths_args})"
    )
    assert "--baseline" in testpaths_args, (
        f"`{guard.name}` sans --baseline : la dette connue redevient du "
        f"NOUVEAU et chaque PR rougit sur les findings deja enregistres"
    )
    i = testpaths_args.index("--baseline")
    baseline_rel = testpaths_args[i + 1]
    assert baseline_rel == "scripts/tests/baseline_testpaths_inventory.json", (
        f"le ratchet doit lire la baseline de dette enregistree, obtenu "
        f"`{baseline_rel}`"
    )
    # Le chemin est relatif : le script le resout depuis la racine du depot.
    # Un renommage de la baseline sans mise a jour du registre laisserait un
    # argv qui pointe un fichier absent — rouge a chaque execution, jamais un
    # vert silencieux (load_inventory_baseline est fail-closed).
    assert (REPO_ROOT / baseline_rel).is_file(), (
        f"la baseline citee par l'argv du registre est absente du depot : "
        f"{REPO_ROOT / baseline_rel}"
    )
    # Les deux chemins de declenchement ajoutes par T4: sans eux le ratchet
    # ne tourne plus sur les PR qui touchent un dossier de tests ou un module
    # de test hors `scripts/**` et `tests/**`, ou vit l'essentiel de la dette.
    for motif in ("**/tests/**", "**/test_*.py", baseline_rel):
        assert motif in guard.paths, (
            f"`{motif}` doit figurer dans les paths du garde, sinon une PR "
            f"qui touche ce que le ratchet mesure ne le declenche pas "
            f"(paths={guard.paths})"
        )


def test_absorbed_workflows_of_tranche5_no_longer_trigger_on_pull_request():
    """Meme contrat que les tranches 1/2/4 : un garde absorbe voit son workflow
    d'origine retirer de `pull_request` (sinon double execution). Le fichier
    garde `workflow_dispatch` pour le maintien manuel.
    """
    import re as _re
    for guard in TRANCHE5:
        wf = WORKFLOWS / guard.source
        assert wf.is_file(), f"{guard.source} absent du depot"
        txt = wf.read_text(encoding="utf-8")
        assert not _re.search(r"^\s+pull_request:", txt, _re.M), (
            f"{guard.source} declenche encore sur pull_request alors que "
            f"{guard.name} est absorbe : double execution + zero run sauve"
        )
        assert "workflow_dispatch" in txt, (
            f"{guard.source} doit garder workflow_dispatch (maintien manuel)"
        )


def test_tranche5_identity_byte_check_passes():
    """L'organe de controle positif (check_absorbed_check_run_identity) doit
    cimenter que `guard.name` == nom rendu par le workflow source. Tranche 5
    ajoute TRANCHE5 a la liste des gardes absorbes a verifier ; si la liaison
    est cassee (workflow retire trop tot, ou nom diverge), l'organe rougit."""
    import subprocess as _sp
    r = _sp.run(
        ["python", "scripts/ci/check_absorbed_check_run_identity.py", "--check"],
        capture_output=True, text=True, cwd=Path(__file__).resolve().parents[2],
        encoding="utf-8", errors="replace",
    )
    assert r.returncode == 0, (
        f"identity byte-check a echoue (rc={r.returncode}) : \n"
        f"stdout={r.stdout}\nstderr={r.stderr}"
    )


def test_tranche12_link_label_agreement_advisory():
    """#16645 : link-label agreement (le libelle nomme un notebook different de
    la cible, incident fondateur #13645 + extension scope decks #15867).
    Advisory jamais bloquant : la dette repo-wide mesuree au cablage est de 0
    finding sur main (scan 2198 fichiers), promouvoir blocking serait strict
    sur du vide -- on demarre en advisory pour calibration avant promotion."""
    assert len(TRANCHE12) == 1
    guard = TRANCHE12[0]
    # Identite et clause de surface : check-run advisory (le nom porte
    # `advisory` pour que `pr_gate.is_advisory` matche, voir TRANCHE6/11).
    assert guard.name == "Link-label agreement (per-notebook, advisory)"
    assert "advisory" in guard.name
    # Garde natif : aucun workflow d'origine a absorber (issue #16645 precise
    # que le script n'avait aucun workflow dedie -- d'ou la tranche de
    # cablage plutot qu'une absorption).
    assert guard.source == FAST_LANE_NATIVE
    assert guard.absorbed is True
    # ADVISORY : la voie rapide ne rougit JAMAIS sur ce garde. Le caractere
    # report-only doit survivre a l'absorption (cf TRANCHE3 test pattern).
    assert guard.blocking is False
    # Pas de base : le script compare libelle a cible dans chaque document,
    # pas a une version de reference. Meme contrat que check-links (TRANCHE1
    # forme 1).
    assert guard.needs_base is False
    # Pas iteratif : le script scanne tous les globs en une seule invocation
    # (SCAN_GLOBS + DECK_GLOB), il n'accepte pas de path unique en argument.
    # La voie rapide lance argv tel quel, sans {changed_paths}.
    assert guard.iterates_paths is False
    assert "{changed_paths}" not in guard.argv
    # --fail pour transformer le verdict "0 desaccord" en rc=0 / N desaccord
    # en rc=1. Le moteur agrege en neutral via blocking=False.
    assert "--fail" in guard.argv
    # Le scanner lui-meme + ses tests + le registre figurent dans paths, sinon
    # une revision qui touche le script ou le registre ne rejouerait pas le
    # garde dont elle change la portee (clause #15489, voir TRANCHE4 et 11).
    expected_paths = {
        "scripts/notebook_tools/check_link_label_agreement.py",
        "scripts/notebook_tools/tests/test_check_link_label_agreement.py",
        "scripts/ci/fast_lane_registry.py",
    }
    for needle in expected_paths:
        assert needle in guard.paths, (
            f"{needle} absent des paths : une edition ne rejouerait pas le "
            f"garde dont elle change la portee"
        )
    # Le scope inclut decks (l'extension #15867) : sans `slides/**/slides.md`
    # dans paths, un deck-only PR comme #15865 (17 liens morts) ne lancerait
    # jamais le garde.
    assert "slides/**/slides.md" in guard.paths


def test_tranche13_reading_anchor_advisory_guard_is_wired():
    """Tranche 13 = garde d'ancrage de lecture (#16695), advisory bloquant a
    zero FP mesure. Contrat : native, absorbe, non bloquant (#15327), delta vs
    base, self-test pre-control (lecon #11685), et le detecteur DOIT exister
    et tirer sur ses controles positifs (un organe qui ne dit jamais rien est
    indiscernable d'un organe debranche).
    """
    assert len(TRANCHE13) == 1, (
        "la tranche 13 documente 1 seul garde (reading-anchor) ; si le nombre "
        "change, ce test et le registre suivent"
    )
    guard = TRANCHE13[0]
    assert guard.name == "Reading-anchor advisory (lecture sans output, #16695)"
    assert guard.source == FAST_LANE_NATIVE
    assert guard.absorbed, f"{guard.name} doit porter absorbed=True"
    assert not guard.blocking, (
        f"{guard.name} est advisory (precedent check_output_collapse #15327) : "
        f"promotion au bloquant seulement apres FP mesure a zero sur un lot reel"
    )
    assert guard.needs_base, f"{guard.name} est un delta vs base (cellules AJOUTEES)"
    assert guard.pre_argv and guard.pre_argv[-1] == "--self-test", (
        f"{guard.name} doit se pre-controler par --self-test (lecon #11685)"
    )
    assert "{base_ref}" in " ".join(guard.argv), (
        f"{guard.name} doit recevoir la base de la PR"
    )
    assert "--fail" in guard.argv and "--json" in guard.argv
    for needle in (
        "**.ipynb",
        "scripts/notebook_tools/check_reading_anchor.py",
        "scripts/notebook_tools/tests/test_check_reading_anchor.py",
        "scripts/ci/fast_lane_registry.py",
    ):
        assert needle in guard.paths, f"{needle} doit figurer dans les paths"
    # Le detecteur existe ET tire : self-test rc=0 avec controles positifs.
    r = subprocess.run(
        ["python", "scripts/notebook_tools/check_reading_anchor.py", "--self-test"],
        capture_output=True, text=True, cwd=Path(__file__).resolve().parents[2],
        encoding="utf-8", errors="replace",
    )
    assert r.returncode == 0, f"self-test du detecteur en echec : {r.stdout}"
    assert "positif" in r.stdout and "PASS" in r.stdout


def test_tranche14_split_reading_guard_is_wired():
    """Tranche 14 = garde split-reading-cells (#16762/#17031), cliquet #17044.

    Cable a l'origine comme deuxieme TRANCHE13, il ecrasait silencieusement
    le garde reading-anchor de #16704 (redefinition Python) : le postieur
    cede l'index (cf. registre, commentaire TRANCHE14).

    Forme CLIQUET depuis #17044 : ratchet autonome (le script fait son propre
    diff base...HEAD -- d'ou `{base_ref}` et `needs_base`), self-test en
    PRE-CONTROLE, et `blocking=True`. La bascule advisory -> bloquant ne tient
    que parce que le cliquet ne regarde QUE l'ajout : un plancher absolu aurait
    rougi les 91 findings herites de toute PR touchant un carnet porteur.
    """
    assert len(TRANCHE14) == 1
    guard = TRANCHE14[0]
    assert guard.name == "Split-reading ratchet (base vs PR)"
    assert guard.blocking, "cliquet #17044 : l'AJOUT de lecture scindee doit rougir"
    assert guard.needs_base, f"{guard.name} compare HEAD a la base"
    assert guard.absorbed, f"{guard.name} doit porter absorbed=True"
    assert "--self-test" in " ".join(guard.pre_argv)
    assert "{base_ref}" in guard.argv, "ratchet autonome : la lane fournit la base"
    assert "--json" in guard.argv and "--fail-on-findings" in guard.argv
    # Forme ratchet : plus d'iteration par chemin (le script choisit lui-meme
    # les carnets du diff), donc plus de {changed_paths} ni de warn_rc.
    assert not guard.iterates_paths
    assert "{changed_paths}" not in guard.argv
    assert not guard.warn_rc


def test_both_reading_guards_alive_after_tranche14_split():
    """Controle du bug de collision : les DEUX gardes vivent dans DEUX tranches.

    La redefinition silencieuse de TRANCHE13 par #17031 faisait disparaitre
    reading-anchor du registre sans aucun message (le nom pointait sur la
    seule liste split-reading). Ce controle aurait ete rouge le jour du
    merge : il epingle les DEUX noms, distincts, un garde par tranche.
    """
    assert len(TRANCHE13) == 1 and len(TRANCHE14) == 1
    assert TRANCHE13[0].name != TRANCHE14[0].name
    assert {g.name for g in TRANCHE13 + TRANCHE14} == {
        "Reading-anchor advisory (lecture sans output, #16695)",
        "Split-reading ratchet (base vs PR)",
    }


# ---------------------------------------------------------------------------
# #17941 -- incident gh du garde (warn_rc) : verdict inconnu, pas une faute
# ---------------------------------------------------------------------------

def test_hr_substitution_guard_declares_incident_warn_rc():
    """Le registre doit dire la verite sur le script : il sort rc=2 sur
    incident gh/git (l.59-60/74-75/85 de check_hr_substitution.py), et
    warn_rc=(2,) fait de cet incident un verdict inconnu NON bloquant
    (#17941 option a). L'ancien commentaire affirmait « rc=0/1 seulement »
    et l'absence de warn_rc rendait une panne reseau rouge et bloquante
    sur n'importe quelle PR notebook."""
    matches = [g for g in PILOT if g.name == "hr-substitution-guard"]
    assert matches, "hr-substitution-guard absent de PILOT"
    guard = matches[0]
    assert guard.blocking, "le verdict REEL du garde doit rester bloquant"
    assert guard.warn_rc == (2,), (
        "l'incident gh (rc=2) doit etre declare warn_rc : verdict inconnu, "
        "pas une faute de la PR")


def test_warn_rc_incident_emits_neutral_distinct_title_not_blocking(monkeypatch):
    """Un garde bloquant dont l'execution rend un rc de warn_rc (incident
    gh : le garde n'a RIEN analyse) emet neutral + titre distinct, et le
    job ne rougit PAS -- sinon une panne reseau accuse la PR (#17941)."""
    import fast_lane as fl
    guard = Guard(name="canonique-incident", argv=["cmd-incident"], source="s",
                  blocking=True, paths=["**/*.ipynb"], absorbed=True,
                  warn_rc=(2,))
    monkeypatch.setattr(fl, "PILOT", [guard])
    _blank_other_tranches(monkeypatch)
    monkeypatch.setattr(fl, "changed_files", lambda _ref: ["x.ipynb"])
    monkeypatch.setattr(fl, "run_argv",
                        lambda argv, ctx: (2, "gh pr diff failed: rate limit"))
    monkeypatch.setattr(fl, "run_iter",
                        lambda a, p, c, warn_rc=(), fail_on_all_warn=False: (0, ""))
    monkeypatch.setattr(fl, "git",
                        lambda *a: subprocess.CompletedProcess(a, 0, "sha", ""))
    published = []
    monkeypatch.setattr(fl, "emit_check_run",
                        lambda *a, **k: published.append(a))
    rc = fl.main(["--shadow", "--base-sha", "abc"])
    by_name = {a[2]: a for a in published}
    assert "canonique-incident" in by_name
    name, _, _, conclusion, title = by_name["canonique-incident"][:5]
    assert conclusion == "neutral", (
        "un incident gh doit emettre neutral -- pas failure (la PR n'est pas "
        "accusee) ni success (un quitus vert serait un auto-desarmement)")
    assert "verdict inconnu" in title, (
        "le titre du check-run doit NOMMER l'incident pour rester lisible")
    assert rc == 0, "l'incident ne doit pas faire rougir le job"


def test_warn_rc_verdict_zero_stays_plain_success(monkeypatch):
    """Contraste : rc=0 reste un OK ordinaire -- le titre distinct ne doit
    apparaitre QUE pour l'incident, pas polluer les quitus reels."""
    import fast_lane as fl
    guard = Guard(name="canonique-ok", argv=["cmd-ok"], source="s",
                  blocking=True, paths=["**/*.ipynb"], absorbed=True,
                  warn_rc=(2,))
    monkeypatch.setattr(fl, "PILOT", [guard])
    _blank_other_tranches(monkeypatch)
    monkeypatch.setattr(fl, "changed_files", lambda _ref: ["x.ipynb"])
    monkeypatch.setattr(fl, "run_argv", lambda argv, ctx: (0, "clean"))
    monkeypatch.setattr(fl, "run_iter",
                        lambda a, p, c, warn_rc=(), fail_on_all_warn=False: (0, ""))
    monkeypatch.setattr(fl, "git",
                        lambda *a: subprocess.CompletedProcess(a, 0, "sha", ""))
    published = []
    monkeypatch.setattr(fl, "emit_check_run",
                        lambda *a, **k: published.append(a))
    rc = fl.main(["--shadow", "--base-sha", "abc"])
    by_name = {a[2]: a for a in published}
    assert by_name["canonique-ok"][3] == "success"
    assert by_name["canonique-ok"][4].endswith("OK")
    assert rc == 0


def test_check_hr_substitution_gh_failure_exits_two(monkeypatch):
    """Controle positif du code d'incident : get_pr_diff en echec gh rend
    SystemExit(2) -- le contrat que warn_rc=(2,) du registre consomme. Sans
    lui, une regression silencieuse vers exit(1) retransformerait l'incident
    en faute bloquante de la PR."""
    import check_hr_substitution as chs

    class _Fail:
        returncode = 1
        stdout = ""
        stderr = "gh: GraphQL: API rate limit exceeded"

    monkeypatch.setattr(chs.subprocess, "run", lambda *a, **k: _Fail())
    with pytest.raises(SystemExit) as excinfo:
        chs.get_pr_diff(12345)
    assert excinfo.value.code == 2, (
        "l'echec gh doit sortir rc=2 (incident), pas rc=1 (verdict)"
    )


def test_tranche22_markdown_schema_ratchet_guard_is_wired():
    """Tranche 22 = ratchet de schema des cellules markdown (#24090).
    Contrat : native, absorbe, bloquant et compare chaque carnet modifie a sa
    version sur la base PR; les dettes preexistantes restent tolerées.
    """
    import json
    import tempfile

    assert len(TRANCHE22) == 1, "la tranche 22 documente 1 seul garde (#20167)"
    guard = TRANCHE22[0]
    assert guard.source == FAST_LANE_NATIVE
    assert guard.absorbed, f"{guard.name} doit porter absorbed=True"
    assert guard.blocking, f"{guard.name} doit bloquer toute hausse de la classe cible"
    assert guard.iterates_paths and "{changed_paths}" in guard.argv
    assert "--base-ref" in guard.argv and "{base_ref}" in guard.argv
    assert "MyIA.AI.Notebooks/**/*.ipynb" in guard.iterate_paths
    for needle in (
        "scripts/notebook_tools/reparation/fix_markdown_cell_schema.py",
        "scripts/notebook_tools/check_markdown_cell_schema_ratchet.py",
        "scripts/notebook_tools/tests/test_check_markdown_cell_schema_ratchet.py",
        "scripts/notebook_tools/tests/test_fix_markdown_cell_schema.py",
        "scripts/ci/fast_lane_registry.py",
    ):
        assert needle in guard.paths, f"{needle} doit figurer dans les paths"

    # Controle positif et negatif du detecteur, sur de vrais fichiers.
    root = Path(__file__).resolve().parents[2]
    script = root / "scripts" / "notebook_tools" / "reparation" / "fix_markdown_cell_schema.py"
    nb_defect = {
        "cells": [{"cell_type": "markdown", "id": "a", "metadata": {},
                   "source": ["x\n"], "outputs": []}],
        "metadata": {}, "nbformat": 4, "nbformat_minor": 5,
    }
    nb_clean = {
        "cells": [{"cell_type": "markdown", "id": "a", "metadata": {},
                   "source": ["x\n"]}],
        "metadata": {}, "nbformat": 4, "nbformat_minor": 5,
    }
    with tempfile.TemporaryDirectory() as tmp:
        bad = Path(tmp) / "bad.ipynb"
        good = Path(tmp) / "good.ipynb"
        bad.write_text(json.dumps(nb_defect), encoding="utf-8")
        good.write_text(json.dumps(nb_clean), encoding="utf-8")
        rc_bad = subprocess.run(
            ["python", str(script), "--check", str(bad)],
            capture_output=True, text=True, encoding="utf-8",
        ).returncode
        rc_good = subprocess.run(
            ["python", str(script), "--check", str(good)],
            capture_output=True, text=True, encoding="utf-8",
        ).returncode
    assert rc_bad == 1, "le detecteur doit tirer (rc=1) sur un carnet fautif"
    assert rc_good == 0, "le detecteur doit rester muet (rc=0) sur un carnet propre"


def test_tranche25_added_axioms_cliquet_guard_is_wired():
    """Tranche 25 (#21390) = cliquet `native_decide`/`sorry`/`admit` ajoute
    dans un diff `*.lean`.

    Contrat : garde NATIF (aucun workflow d'origine), BLOQUANT et ABSORBE
    (sans `absorbed`, un `blocking=True` ne bloque rien -- incident #19168),
    base resolue par `{base_ref}` (`origin/<base_ref>` dans le job
    `Always-on guards`, qui fait `git fetch origin "<base_ref>"` avec un
    checkout en `fetch-depth: 0`), et **rc=2 (incident d'entree) qui n'est
    pas lu comme un vert** : `warn_rc` est vide, donc `conclusion_for` rend
    `failure` et le garde arme `blocking_failed`.
    """
    assert len(TRANCHE25) == 1, "la tranche 25 porte 1 seul garde (#21390)"
    guard = TRANCHE25[0]
    assert guard.source == FAST_LANE_NATIVE
    assert guard.blocking, (
        f"{guard.name} doit bloquer : une ancre ajoutee dans une declaration "
        "nommee est deja interdite par pr-review-discipline §B"
    )
    assert guard.absorbed, (
        f"{guard.name} doit porter absorbed=True, sans quoi blocking=True ne "
        "bloque rien (incident #19168)"
    )
    assert guard.needs_base, "le garde compare HEAD a la base"
    assert guard.warn_rc == (), (
        "warn_rc vide : un rc=2 (base/tete non resolue) doit rester un rouge, "
        "pas etre lu comme un vert"
    )
    assert "**/*.lean" in guard.paths, "le cliquet doit porter sur les .lean modifies"
    for needle in (
        "scripts/lean/check_added_axioms_cliquet.py",
        "scripts/lean/tests/test_check_added_axioms_cliquet.py",
        "scripts/ci/fast_lane.py",
        "scripts/ci/fast_lane_registry.py",
    ):
        assert needle in guard.paths, f"{needle} doit figurer dans les paths"
    assert guard.argv[0] == "python"
    assert "scripts/lean/check_added_axioms_cliquet.py" in guard.argv
    assert "--base" in guard.argv and "{base_ref}" in guard.argv
    assert "--head" in guard.argv and "HEAD" in guard.argv

    # Le rc=2 ne doit pas produire un vert : conclusion reelle du moteur.
    assert fast_lane.conclusion_for(guard, 2) == "failure"
    assert fast_lane.conclusion_for(guard, 1) == "failure"
    assert fast_lane.conclusion_for(guard, 0) == "success"

    # La tranche doit etre branchee dans la liste executee par fast_lane.py.
    root = Path(__file__).resolve().parents[2]
    source = (root / "scripts" / "ci" / "fast_lane.py").read_text(encoding="utf-8")
    assert "TRANCHE25" in source, (
        "TRANCHE25 doit etre importee ET agregee par fast_lane.py"
    )


def test_tranche25_cliquet_detector_rougit_toute_ancre_non_declaree_meme_en_example(tmp_path):
    """Controle de bout en bout du detecteur **via sa CLI**, dans les quatre
    sens du cliquet declaratif #21387 : une ancre `native_decide` ajoutee
    dans un `theorem` nomme NON declaree fait sortir rc=1 (rouge), une ancre
    dans un `example` NON declaree rougit AUSSI (residu #21387 : check_axioms
    est aveugle aux examples par construction, le rouge declaratif est la
    seule gate qui les voit), la MEME ancre declaree par une ligne
    [LEAN-ANCHOR-DECLARED] du corps passe rc=0 (le jugement du motif reste
    au reviewer), et une base qui ne resout pas rc=2 (incident d'entree,
    fail-closed)."""
    repo = tmp_path / "repo"
    repo.mkdir()

    def _git(*args):
        return subprocess.run(
            ["git", *args], cwd=repo, capture_output=True, text=True,
            encoding="utf-8", check=True,
        )

    _git("init", "-q", "-b", "main")
    _git("config", "user.email", "test@test")
    _git("config", "user.name", "test")
    (repo / "Base.lean").write_text(
        "theorem base_ok : True := by trivial" + chr(10), encoding="utf-8")
    _git("add", "-A")
    _git("commit", "-q", "-m", "base")

    detector = (Path(__file__).resolve().parents[2] / "scripts" / "lean"
                / "check_added_axioms_cliquet.py")

    def _run(base, declared=None):
        cmd = ["python", str(detector), "--base", base, "--head", "HEAD"]
        if declared is not None:
            body_path = repo / "body.md"
            body_path.write_text(
                chr(10).join(
                    "[LEAN-ANCHOR-DECLARED] " + d for d in declared) + chr(10),
                encoding="utf-8")
            cmd += ["--body-file", str(body_path)]
        # Le job fast-lane exporte LEAN_CLIQUET_PR_BODY (corps de la PR en
        # cours) et le detecteur le privilegie sur --body-file : sans
        # effacement, le test lit le corps ambiant au lieu du sien et echoue
        # en CI alors qu'il passe en local (#35108).
        env = {k: v for k, v in __import__("os").environ.items()
               if k != "LEAN_CLIQUET_PR_BODY"}
        return subprocess.run(
            cmd, cwd=repo, capture_output=True, text=True, encoding="utf-8",
            env=env,
        ).returncode

    # 1. ancre dans une declaration NOMMEE, non declaree -> rc=1 (rouge)
    (repo / "Base.lean").write_text(
        "theorem base_ok : True := by trivial" + chr(10)
        + "theoremAdded : True := by native_decide" + chr(10), encoding="utf-8")
    _git("add", "-A")
    _git("commit", "-q", "-m", "named anchor")
    assert _run("HEAD~1") == 1, "une ancre dans un theorem nomme doit rougir"

    # 2. ancre dans un `example`, non declaree -> rc=1 : le residu #21387 --
    # check_axioms ne voit pas les examples, le rouge declaratif est la
    # seule gate qui les voit.
    (repo / "Base.lean").write_text(
        "theorem base_ok : True := by trivial" + chr(10)
        + "example : True := by native_decide" + chr(10), encoding="utf-8")
    _git("add", "-A")
    _git("commit", "-q", "-m", "example anchor")
    assert _run("HEAD~1") == 1, "une ancre dans un example doit rougir sans declaration"

    # 3. la MEME ancre, declaree dans le corps -> rc=0 : la declaration
    # l'acquitte, le jugement du motif reste au reviewer.
    assert _run(
        "HEAD~1", declared=["Base.lean:example -- motif de test"]) == 0, (
        "une ancre declaree par une ligne [LEAN-ANCHOR-DECLARED] doit passer")

    # 4. base qui ne resout pas -> rc=2 (fail-closed, jamais un vert)
    assert _run("ref-qui-nexiste-pas") == 2, "une base non resolue doit sortir 2"


def test_tranche27_absorbe_les_trois_label_posers_advisory():
    """Tranche 27 (#22209 tranche 1, volet 1a) = les trois advisories dont
    la payload PR-time est un LABEL, absorbes selon le precedent TRANCHE6
    (deaccent) : advisory (jamais rouge), iter par fichier change,
    absorbed=True (nom canonique + conclusion reelle), et le declencheur
    `pull_request` retire du workflow source dans le meme commit.
    """
    assert len(TRANCHE27) == 3, "la tranche 27 porte les trois label-posers"
    by_source = {g.source: g for g in TRANCHE27}
    assert set(by_source) == {
        "consecutive-code-cells-advisory.yml",
        "mermaid-fill-color-advisory.yml",
        "markdown-table-guard.yml",
    }
    for guard in TRANCHE27:
        assert not guard.blocking, (
            f"{guard.name} doit rester advisory : le workflow d'origine ne "
            "rougissait JAMAIS la PR, l'absorption ne doit pas la durcir"
        )
        assert guard.absorbed, (
            f"{guard.name} doit porter absorbed=True : sans lui, le job "
            "always-on rendrait une conclusion neutre sous le prefixe d'ombre"
        )
        assert guard.iterates_paths, "forme per-PR : iter par fichier change"
        assert guard.argv[0] == "python" and "--json" in guard.argv, (
            "la payload absorbee est le JSON du detecteur, comme le workflow "
            "d'origine qui lisait son verdict dans le JSON"
        )
        assert "--check" not in guard.argv and "--fail-on-findings" not in guard.argv, (
            "pas de drapeau rouge : le workflow d'origine n'en portait pas "
            "(toujours vert, label = payload)"
        )
        assert "{changed_paths}" in guard.argv

    # Identite byte-a-byte : guard.name == ligne `name:` du job du workflow
    # source (contrat check_absorbed_check_run_identity.py, #12175).
    root = Path(__file__).resolve().parents[2]
    for guard in TRANCHE27:
        wf = (root / ".github" / "workflows" / guard.source).read_text(encoding="utf-8")
        needle = f'name: "{guard.name}"'
        assert needle in wf, (
            f"{guard.source} doit porter byte-identique la ligne {needle!r} "
            "(contrat d'identite des gardes absorbees)"
        )
        # Le trigger pull_request doit avoir ete retire du workflow source :
        # sinon la PR payerait la mesure DEUX fois (workflow + fast lane).
        on_block = wf.split("\non:\n", 1)[1].split("\n\npermissions:", 1)[0]
        assert "pull_request:" not in on_block, (
            f"{guard.source} : le declencheur pull_request doit etre retire "
            "dans le meme commit que l'absorption (doublon de mesure sinon)"
        )

    # warn_rc : mermaid (rc=2 = cible introuvable) et table (rc=2 = rien a
    # scanner) coercent ce rc en succes ; consecutive n'a pas de rc non nul.
    assert by_source["mermaid-fill-color-advisory.yml"].warn_rc == (2,)
    assert by_source["markdown-table-guard.yml"].warn_rc == (2,)
    assert by_source["consecutive-code-cells-advisory.yml"].warn_rc == ()

    # pre_argv : seul mermaid porte le self-test (le workflow d'origine en
    # avait un step -- lecon #11685).
    mermaid_pre = by_source["mermaid-fill-color-advisory.yml"].pre_argv
    assert mermaid_pre and mermaid_pre[-1] == "--self-test", (
        "pre_argv mermaid = self-test du detecteur"
    )
    for src in ("consecutive-code-cells-advisory.yml", "markdown-table-guard.yml"):
        assert not by_source[src].pre_argv, f"{src} n'avait pas de self-test"

    # Semantique advisory : rc=0 -> success ; un rc de panne (hors warn_rc)
    # -> neutral, JAMAIS failure.
    for guard in TRANCHE27:
        assert fast_lane.conclusion_for(guard, 0) == "success"
        assert fast_lane.conclusion_for(guard, 3) == "neutral", (
            "un advisory ne rougit pas la PR, meme sur un rc de panne"
        )

    # La tranche doit etre branchee dans la liste executee par fast_lane.py.
    source = (root / "scripts" / "ci" / "fast_lane.py").read_text(encoding="utf-8")
    assert "TRANCHE27" in source, "TRANCHE27 doit etre importee ET agregee"

    # La selection declenche sur les arbres d'origine, et le filtre
    # d'iteration ne passe PAS les fichiers de cablage au detecteur
    # (incident #13220).
    ccc = by_source["consecutive-code-cells-advisory.yml"]
    assert fast_lane.guard_applies(ccc, ["MyIA.AI.Notebooks/Search/a.ipynb"])
    assert not any(
        fast_lane.path_matches(
            ".github/workflows/consecutive-code-cells-advisory.yml", p)
        for p in ccc.iterate_paths
    ), "le workflow lui-meme ne doit pas etre passe au detecteur"


def test_tranche27_detecteurs_tirent_via_la_forme_argv_de_la_garde(tmp_path):
    """Controle de bout en bout des TROIS detecteurs via la forme argv exacte
    enregistree dans TRANCHE27 (controle positif : chaque detecteur doit
    tirer sur un temoin fautif -- un detecteur qu'on ne peut pas montrer en
    train de tirer est indiscernable d'un detecteur debranche, lecon #11685).
    """
    import json as _json
    import subprocess as _sp

    root = Path(__file__).resolve().parents[2]

    def _det(script: str, *extra: str) -> _sp.CompletedProcess:
        return _sp.run(
            [sys.executable, f"scripts/notebook_tools/{script}", "--json", *extra],
            cwd=root, capture_output=True, text=True, encoding="utf-8",
        )

    # 1. consecutive-code-cells : la forme argv s'execute, rend rc=0 et un
    # JSON parseable avec summary (la detection elle-meme est couverte par
    # les tests propres du detecteur, corpus-dependante).
    nb = {
        "cells": [
            {"cell_type": "code", "source": "print(1)", "metadata": {},
             "outputs": [], "execution_count": 1},
            {"cell_type": "code", "source": "print(2)", "metadata": {},
             "outputs": [], "execution_count": 2},
        ],
        "metadata": {}, "nbformat": 4, "nbformat_minor": 5,
    }
    f = tmp_path / "T_tranche27.ipynb"
    f.write_text(_json.dumps(nb), encoding="utf-8")
    proc = _det("detect_consecutive_code_cells.py", str(f))
    assert proc.returncode == 0, proc.stderr
    assert "summary" in _json.loads(proc.stdout)

    # 2. mermaid : pre_argv --self-test d'abord, puis temoin fautif
    # (fill: sans color:) -> total_hits >= 1 en restant rc=0.
    proc = _sp.run(
        [sys.executable,
         "scripts/notebook_tools/detect_mermaid_fill_without_color.py",
         "--self-test"],
        cwd=root, capture_output=True, text=True, encoding="utf-8")
    assert proc.returncode == 0, "self-test mermaid (pre_argv) doit passer"
    bad = tmp_path / "bad_mermaid.md"
    bad.write_text("```mermaid\nflowchart TD\n  A[Question] --> B{Oui}\n"
                   "  style A fill:#f9f\n```\n", encoding="utf-8")
    proc = _sp.run(
        [sys.executable,
         "scripts/notebook_tools/detect_mermaid_fill_without_color.py",
         "--json", "--root", ".", str(bad)],
        cwd=root, capture_output=True, text=True, encoding="utf-8")
    assert proc.returncode == 0, "advisory : toujours vert (payload = JSON)"
    payload = _json.loads(proc.stdout)
    assert payload["total_hits"] >= 1, "le temoin fill:-sans-color: doit tirer"

    # 3. table scan : temoin NO_SEP (lignes pipe sans separateur) ->
    # total_findings >= 1, forme argv = --json <path>.
    tbl = tmp_path / "table_controle.md"
    tbl.write_text("| a | b |\n| c | d |\n| e | f |\n", encoding="utf-8")
    proc = _det("scan_md_table_syntax.py", str(tbl))
    assert proc.returncode == 0, proc.stderr
    assert _json.loads(proc.stdout)["total_findings"] >= 1, (
        "le temoin NO_SEP doit tirer"
    )


# ---------------------------------------------------------------------------
# 12. Tranche 28 (#22209, voie A) : gardes a effets de bord PR
# ---------------------------------------------------------------------------

# Les `paths:` retires des trois workflows sources par la tranche 1b. Ils sont
# EPINGLES ici parce que la source ne les porte plus (son declencheur
# `pull_request` est retire) : sans cette epingle, un elargissement silencieux
# du perimetre du garde ne serait plus confronte a rien.
_TRANCHE33_PATHS = {
    "Markdown claims anchored to previous output (#11435 advisory)": [
        "MyIA.AI.Notebooks/**/*.ipynb",
        "scripts/check_markdown_claims_output.py",
        "scripts/tests/test_check_markdown_claims_output.py",
        "scripts/ci/check_factual_mislabel.py",
        "scripts/tests/test_check_factual_mislabel.py",
        # #23394 : le quatrieme detecteur frere vit dans le meme job, donc son
        # propre code et ses tests elargissent le perimetre du garde -- epingle
        # ici pour que l'elargissement reste confronte au declencheur.
        "scripts/check_listing_coherence.py",
        "scripts/tests/test_check_listing_coherence.py",
        ".github/workflows/markdown-claims-output-advisory.yml",
    ],
    "Organ-duplication advisory (non-blocking)": [
        "**/*.py",
        "**/*.ipynb",
        "**/*.lean",
        "scripts/audit/detect_organ_duplication.py",
        "scripts/audit/organ_api_index.yaml",
        ".github/workflows/organ-duplication-advisory.yml",
    ],
    "scan_md_hierarchy drift (advisory)": [
        "MyIA.AI.Notebooks/**/*.ipynb",
        "scripts/notebook_tools/scan_md_hierarchy.py",
        "scripts/notebook_tools/md_hierarchy_baseline.json",
    ],
}


def test_tranche28_paths_are_reproduced_and_absorbed():
    from fast_lane_registry import TRANCHE33

    assert len(TRANCHE33) == 3, "la tranche 1b porte trois advisories"
    for guard in TRANCHE33:
        assert guard.absorbed, f"{guard.name} doit porter absorbed=True"
        assert guard.blocking is False, (
            f"{guard.name} est advisory a la source : le bloquer changerait "
            "sa semantique de merge")
        assert guard.commenters, (
            f"{guard.name} sans `commenters` serait un garde muet : son "
            "verdict EST son commentaire")
        assert guard.paths == _TRANCHE33_PATHS[guard.name], (
            f"{guard.name} : perimetre derive du declencheur source")
        assert guard.argv == [], (
            f"{guard.name} : le verdict est rendu par `commenters` ; un argv "
            "en plus produirait un second emetteur")


def test_tranche39_cell_order_gate_est_absorbe_avec_sa_semantique():
    """#22209 : le Cell-order gate (bloquant, >= 800 runs/7 j) rejoint la voie
    rapide. La semantique de REGRESSION seule est portee par le detecteur
    (--base-ref) ; le perimetre doit COUVRIR le declencheur retire (garde de
    migration #12567 : sinon le garde cesse d'etre selectionne sur les
    fichiers qu'il surveillait)."""
    from fast_lane_registry import TRANCHE39

    assert len(TRANCHE39) == 1, "la tranche 39 porte le seul Cell-order gate"
    g = TRANCHE39[0]
    assert g.absorbed, "le garde doit porter absorbed=True (blocage reel)"
    assert g.blocking, "le gate source est bloquant : ne pas le bloquer changerait sa semantique"
    assert g.needs_base, "le gate compare base vs tete : sans base, pas de regression mesurable"
    assert g.iterates_paths, "le gate source boucle par carnet change"
    assert g.iterate_paths == ["MyIA.AI.Notebooks/**/*.ipynb"], (
        "l'iteration doit etre restreinte au glob d'actifs de la boucle "
        "d'origine (le detecteur .py du declencheur ne doit pas y passer, #13220)")
    assert "--base-ref" in g.argv and "{base_ref}" in g.argv
    assert "{changed_paths}" in g.argv
    for p in ("MyIA.AI.Notebooks/**/*.ipynb",
              "scripts/notebook_tools/scan_cell_ordering.py",
              "scripts/notebook_tools/cell_order_ci.py"):
        assert p in g.paths, (
            f"le declencheur retire couvrait {p} : Guard.paths doit le "
            "reprendre, sinon le garde perd ces fichiers (garde #12567)")
    assert any("test_scan_cell_ordering.py" in tok for tok in g.pre_argv), (
        "pre_argv doit prouver que le scanner tire (lecon #11685/#12817)")


def test_tranche42_plan_loss_gate_est_absorbe_avec_sa_semantique():
    """#22209 : le Notebook plan-loss gate (#14532, complement PLAN de
    TRANCHE4 md-content-loss) rejoint la voie rapide. La semantique
    rc=1/rc=2 + anti-auto-desarmement AGREGE de la boucle d'origine doit
    etre portee par le moteur, pas perdue a l'absorption."""
    from fast_lane_registry import TRANCHE45

    assert len(TRANCHE45) == 1, "la tranche 42 porte le seul plan-loss gate"
    g = TRANCHE45[0]
    assert g.absorbed, "le garde doit porter absorbed=True (blocage reel)"
    assert g.blocking, "le gate source est bloquant : ne pas le bloquer changerait sa semantique"
    assert g.needs_base, "le gate compare base vs tete : sans base, pas de perte mesurable"
    assert g.iterates_paths, "le gate source boucle par carnet change"
    assert g.iterate_paths == ["MyIA.AI.Notebooks/**/*.ipynb"], (
        "l'iteration doit etre restreinte au glob d'actifs de la boucle "
        "d'origine (le detecteur .py du declencheur ne doit pas y passer, #13220)")
    assert g.paths == [], (
        "le declencheur d'origine etait SANS filtre (« PAS de paths: ici : un "
        "seul evenement manquant = la garde ne protege rien ») : le registre "
        "reste sans filtre (contrat check_absorbed_path_parity)")
    assert "--base" in g.argv and "{base_ref}" in g.argv
    assert "--check" in g.argv and "{changed_paths}" in g.argv
    assert g.warn_rc == (2,), (
        "rc=2 par carnet = illisible = WARNING dans la boucle d'origine, pas "
        "un rouge : l'agreger en echec rendrait la lane plus stricte que ce "
        "qu'elle absorbe")
    assert g.fail_on_all_warn, (
        "anti-auto-desarmement AGREGE (reserve ai-01 c.28 sur #8656, "
        "transposee #14532) : si CHAQUE carnet tente etait illisible, le "
        "workflow d'origine exit 1 -- le moteur doit rendre 1 aussi")
    assert any("test_detect_notebook_plan_loss.py" in tok for tok in g.pre_argv), (
        "pre_argv doit prouver que le detecteur tire (lecon #11685/#12817)")


def test_every_commenter_header_is_a_known_bot_sticky():
    """Le marqueur doit etre reconnu par le dossier de prevalidation.

    Un en-tete inconnu ferait lire la mise a jour du sticky comme une surface
    de discussion modifiee par un tiers : le dossier exact-head serait perime
    a chaque passage du garde.
    """
    import re as _re
    sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
    import check_adjoint_prevalidation as cap
    from fast_lane_registry import TRANCHE33

    headers = [c.header for g in TRANCHE33 for c in g.commenters]
    assert len(headers) == len(set(headers)), (
        f"en-tetes dupliques = upsert croise entre deux gardes : {headers}")
    for header in headers:
        assert header in cap._BOT_STICKY_ADVISORY_HEADERS, (
            f"{header!r} absent de _BOT_STICKY_ADVISORY_HEADERS")
        marker = fast_lane.sticky_marker(header)
        assert cap._STICKY_MARKER_RE.search("corps\n\n" + marker), (
            f"le marqueur de {header!r} n'est pas reconnu par le parseur")


def test_sticky_marker_is_byte_identical_to_the_source_action():
    """Forme exacte de `marocchino/sticky-pull-request-comment@v2`.

    Le marqueur est la CLE d'upsert : un espace de trop et le garde repose un
    commentaire neuf a chaque push au lieu de mettre a jour le sien.
    """
    assert (fast_lane.sticky_marker("organ-duplication-advisory")
            == "<!-- Sticky Pull Request Commentorgan-duplication-advisory -->")
    assert fast_lane.STICKY_MARKER.count("{h}") == 1


def _sticky_api(monkeypatch, comments, patch_rc=0):
    """Remplace `gh` : rend la liste `comments` et enregistre les ecritures."""
    calls = []

    def fake(paginate, *args, stdin=None):
        calls.append({"paginate": paginate, "args": args, "stdin": stdin})
        if paginate:
            return subprocess.CompletedProcess(
                args, 0, __import__("json").dumps([comments]), "")
        return subprocess.CompletedProcess(
            args, patch_rc, "{}", "" if patch_rc == 0 else "boom")

    monkeypatch.setattr(fast_lane, "_gh_api", fake)
    return calls


class _FakeOrgan:
    """Doublure de l'organe partage : enregistre les ecritures, ne parle pas."""

    FORWARD_MARKER = "<!-- coursia:advisory-sticky:forwarded -->"

    def __init__(self, upsert_exc=None):
        self.upserts, self.clears = [], []
        self._upsert_exc = upsert_exc

    def upsert_section(self, organ, body, pr, repo, **kw):
        self.upserts.append((organ, body, pr, repo))
        if self._upsert_exc:
            raise self._upsert_exc
        return {"action": "created", "comment_id": 1, "verified": True}

    def clear_section(self, organ, pr, repo, **kw):
        self.clears.append((organ, pr, repo))
        return {"action": "silent", "comment_id": None}


def test_publish_advisory_section_upserts_the_signal(monkeypatch):
    organ = _FakeOrgan()
    monkeypatch.setattr(fast_lane, "advisory_sticky", organ)
    action = fast_lane.publish_advisory_section(
        "o/r", "7", "stale-claim-advisory", "corps du constat", False)
    assert action == "created"
    assert organ.upserts == [
        ("stale-claim-advisory", "corps du constat", 7, "o/r")]
    assert not organ.clears


def test_publish_advisory_section_clears_on_green_without_creating(monkeypatch):
    """#24514 : un corps vide ne cree RIEN et RETIRE la section d'un signal
    passe -- le succes ne parle pas."""
    organ = _FakeOrgan()
    monkeypatch.setattr(fast_lane, "advisory_sticky", organ)
    action = fast_lane.publish_advisory_section(
        "o/r", "7", "claims-output-advisory", "", False)
    assert action == "silent"
    assert not organ.upserts, "le vert ne doit jamais creer de commentaire"
    assert organ.clears == [("claims-output-advisory", 7, "o/r")]


def test_publish_advisory_failure_is_cosmetic(monkeypatch):
    """Une erreur d'API ne rougit pas le job : le verdict vit dans le
    check-run nomme, le commentaire n'est qu'un resume (#24441)."""
    organ = _FakeOrgan(upsert_exc=RuntimeError("quota epuise"))
    monkeypatch.setattr(fast_lane, "advisory_sticky", organ)
    assert fast_lane.publish_advisory_section(
        "o/r", "7", "md-hierarchy-drift-advisory", "derive", False) == "error"


def test_retire_legacy_sticky_rewrites_the_marocchino_comment(monkeypatch):
    """Le sticky pose avant le branchement devient un RENVOI, jamais un
    delete (#15372) -- et la forme de renvoi reste lisible par le dossier de
    prevalidation."""
    header = "stale-claim-advisory"
    marker = fast_lane.sticky_marker(header)
    calls = _sticky_api(monkeypatch, [
        {"id": 11, "body": "un autre bot"},
        {"id": 42, "body": "phrase de succes d'avant le branchement\n\n" + marker},
    ])
    assert fast_lane.retire_legacy_sticky("o/r", "7", header, False) == "retired"
    writes = [c for c in calls if not c["paginate"]]
    assert len(writes) == 1 and "PATCH" in writes[0]["args"], (
        f"reecriture EN PLACE attendue, vu {writes}")
    assert "repos/o/r/issues/comments/42" in writes[0]["args"]
    body = json.loads(writes[0]["stdin"])["body"]
    assert body.startswith(fast_lane.advisory_sticky.FORWARD_MARKER)
    assert marker not in body, "le marqueur d'origine doit disparaitre du corps"


def test_retire_legacy_sticky_est_idempotent(monkeypatch):
    """Un corps deja reecrit ne se termine plus par le marqueur : il n'est
    ni retrouve ni re-ecrit."""
    header = "organ-duplication-advisory"
    tombstone = (fast_lane.advisory_sticky.FORWARD_MARKER
                 + "\n\nrenevoi vers le commentaire unique.")
    calls = _sticky_api(monkeypatch, [{"id": 42, "body": tombstone}])
    assert fast_lane.retire_legacy_sticky("o/r", "7", header, False) == "noop"
    assert not [c for c in calls if not c["paginate"]]


def test_post_perime_le_legacy_apres_une_publication_reussie(monkeypatch):
    from fast_lane_registry import TRANCHE33

    guard = TRANCHE33[0]
    ctx = {"repo": "o/r", "pr_number": "7", "merge_base": "",
           "pr_body_file": "", "name_status_file": "", "base_sha": "abc",
           "head_sha": "def", "base_ref": "origin/main"}
    retired = []
    monkeypatch.setattr(fast_lane, "run_argv",
                        lambda a, c: (_ for _ in ()).throw(
                            AssertionError("le detecteur ne doit pas tourner")))
    monkeypatch.setattr(fast_lane, "publish_advisory_section",
                        lambda *a: "created")
    monkeypatch.setattr(fast_lane, "retire_legacy_sticky",
                        lambda *a: retired.append(a) or "retired")
    fast_lane.run_effects(guard, ctx, dry_run=False)
    assert len(retired) == len(guard.commenters), (
        "chaque emetteur perime son ancien support apres publication")


def test_post_ne_perime_pas_le_legacy_si_la_publication_echoue(monkeypatch):
    """Sans publication reussie, perimer l'ancien sticky effacerait le seul
    endroit ou le signal vit encore."""
    from fast_lane_registry import TRANCHE33

    guard = TRANCHE33[0]
    ctx = {"repo": "o/r", "pr_number": "7", "merge_base": "",
           "pr_body_file": "", "name_status_file": "", "base_sha": "abc",
           "head_sha": "def", "base_ref": "origin/main"}
    retired = []
    monkeypatch.setattr(fast_lane, "run_argv",
                        lambda a, c: (_ for _ in ()).throw(
                            AssertionError("le detecteur ne doit pas tourner")))
    monkeypatch.setattr(fast_lane, "publish_advisory_section",
                        lambda *a: "error")
    monkeypatch.setattr(fast_lane, "retire_legacy_sticky",
                        lambda *a: retired.append(a) or "retired")
    fast_lane.run_effects(guard, ctx, dry_run=False)
    assert not retired


def test_les_corps_de_succes_sont_vides():
    """#24514, critere 2 : le succes ne parle pas -- chaque builder rend une
    chaine vide sur vert, et la phrase n'est recopiee NULLE PART."""
    vert = {"merge_base": "abc", "trunc_note": ""}
    assert fast_lane_registry._body_claims_output(0, "", dict(vert)) == ""
    assert fast_lane_registry._body_stale_claim(0, "", dict(vert)) == ""
    assert fast_lane_registry._body_factual_mislabel(0, "", dict(vert)) == ""
    assert fast_lane_registry._body_listing_coherence(0, "{}", dict(vert)) == ""
    assert fast_lane_registry._body_organ_duplication(0, "CLEAN", dict(vert)) == ""
    assert fast_lane_registry._body_md_hierarchy(0, "", dict(vert)) == ""


def test_couverture_tronquee_reste_visible_sans_succes_bruyant():
    note = fast_lane.trunc_note(51, 50)
    ctx = {"merge_base": "abc", "trunc_note": note}
    for fn in (fast_lane_registry._body_claims_output,
               fast_lane_registry._body_stale_claim,
               fast_lane_registry._body_factual_mislabel,
               fast_lane_registry._body_listing_coherence):
        assert fn(0, "{}", ctx) == note
    assert note in fast_lane_registry._body_listing_coherence(0, '{"non_lus": 2}', ctx)


def test_le_vert_tronque_ne_passe_pas_pour_integral():
    """WARN adjoint 2026-11-10 (#24514 / livre par #25286) : un vert TRONQUE
    (borne 50 carnets atteinte, rc=0, note de couverture presente) n'est pas
    un vert integral. Les quatre builders de la famille prose conservent la
    note de couverture SEULE -- pas de phrase de succes, pas de trailer."""
    note = "51 notebooks changed; only first 50 were scanned"
    tronque = {"merge_base": "abc", "trunc_note": note}
    assert fast_lane_registry._body_claims_output(0, "", dict(tronque)) == note
    assert fast_lane_registry._body_stale_claim(0, "", dict(tronque)) == note
    assert fast_lane_registry._body_factual_mislabel(0, "", dict(tronque)) == note
    assert fast_lane_registry._body_listing_coherence(0, "{}", dict(tronque)) == note


def test_les_signaux_non_verts_parlent_toujours():
    """Abstention, panne d'usage, constat, exemption, vert PARTIEL : chacun
    reste un signal et garde la parole."""
    vert = {"merge_base": "abc", "trunc_note": ""}
    cas = [
        (fast_lane_registry._body_claims_output, 0, "", dict(vert, merge_base="")),
        (fast_lane_registry._body_claims_output, 2, "", dict(vert)),
        (fast_lane_registry._body_claims_output, 1, "", dict(vert)),
        (fast_lane_registry._body_stale_claim, 1, "", dict(vert)),
        (fast_lane_registry._body_factual_mislabel, 1, "", dict(vert)),
        (fast_lane_registry._body_listing_coherence, 1, "{}", dict(vert)),
        (fast_lane_registry._body_listing_coherence, 2, "{}", dict(vert)),
        # Vert PARTIEL : les carnets non lus gardent la parole (#23394 r.1)
        (fast_lane_registry._body_listing_coherence, 0, '{"non_lus": 2}', dict(vert)),
        (fast_lane_registry._body_organ_duplication, 0, "EXEMPTED: copie declaree", dict(vert)),
        (fast_lane_registry._body_organ_duplication, 0, "BLOCKED: x", dict(vert)),
        (fast_lane_registry._body_organ_duplication, 0, "", dict(vert)),
        (fast_lane_registry._body_md_hierarchy, 2, "", dict(vert, base_sha="deadbeef99")),
    ]
    for fn, rc, payload, ctx in cas:
        corps = fn(rc, payload, dict(ctx))
        assert corps, f"{fn.__name__}(rc={rc}) doit parler, rendu vide"


def test_effect_guards_run_only_in_the_effects_job(monkeypatch):
    """Un seul emetteur par garde : `--effects` OU le job principal, jamais les deux."""
    from fast_lane_registry import TRANCHE33

    names = {g.name for g in TRANCHE33}
    _blank_other_tranches(monkeypatch, keep={"TRANCHE33"})
    seen_effects, emitted = [], []
    monkeypatch.setattr(fast_lane, "changed_files",
                        lambda _ref: ["MyIA.AI.Notebooks/GameTheory/x.ipynb"])
    monkeypatch.setattr(
        fast_lane, "run_effects",
        lambda guard, ctx, dry_run: (seen_effects.append(guard.name) or (0, "", [])))
    monkeypatch.setattr(fast_lane, "run_argv", lambda a, c: (0, ""))
    monkeypatch.setattr(
        fast_lane, "run_iter",
        lambda a, p, c, warn_rc=(), fail_on_all_warn=False: (0, ""))
    monkeypatch.setattr(
        fast_lane, "git",
        lambda *a: subprocess.CompletedProcess(a, 0, "deadbeef", ""))
    monkeypatch.setattr(fast_lane, "emit_check_run",
                        lambda *a, **k: emitted.append(a[2]))

    rc = fast_lane.main(["--effects", "--shadow", "--dry-run", "--repo", "o/r",
                         "--pr-number", "7", "--base-sha", "deadbeef",
                         "--head-sha", "deadbeef"])
    assert rc == 0
    assert set(seen_effects) == names, (
        "le job d'effets doit lancer les trois gardes, et eux seuls")
    assert names <= set(emitted), "chaque garde garde son check-run canonique"

    seen_effects.clear()
    emitted.clear()
    rc = fast_lane.main(["--no-effects", "--shadow", "--dry-run", "--repo",
                         "o/r", "--pr-number", "7", "--base-sha", "deadbeef",
                         "--head-sha", "deadbeef"])
    assert rc == 0
    assert not seen_effects, (
        "sans `--effects` le moteur ne doit RIEN ecrire sur la PR")
    assert not (names & set(emitted)), (
        "sans `--effects` ces gardes n'ont pas d'emetteur dans ce job : "
        "les emettre ici creerait un second emetteur")


def test_fatal_rc_rougit_le_job_meme_en_mode_ombre(monkeypatch):
    """Une panne de detecteur n'est pas un verdict : elle doit etre visible."""
    from fast_lane_registry import TRANCHE33

    c = TRANCHE33[2].commenters[0]
    ctx = {"repo": "o/r", "pr_number": "7", "merge_base": "abc",
           "pr_body_file": "", "name_status_file": "", "base_sha": "abc",
           "head_sha": "def", "base_ref": "origin/main"}
    monkeypatch.setattr(fast_lane, "run_argv", lambda a, c2: (1, "hdr\n\nboom"))
    monkeypatch.setattr(fast_lane, "publish_advisory_section",
                        lambda *a, **k: "created")
    monkeypatch.setattr(fast_lane, "git",
                        lambda *a: subprocess.CompletedProcess(a, 0, "", ""))
    rc, log, failures = fast_lane.run_effects(
        type("G", (), {"commenters": (c,)})(), ctx, dry_run=True)
    assert failures and rc == 1, (
        "rc=1 du scanner est une panne (baseline illisible), pas un constat")
    assert "boom" in log


def test_abstention_sans_merge_base_ne_lance_pas_le_detecteur(monkeypatch):
    """« rien regarde » et « rien trouve » restent distinguables (#11754)."""
    from fast_lane_registry import TRANCHE33

    guard = TRANCHE33[0]
    ctx = {"repo": "o/r", "pr_number": "7", "merge_base": "",
           "pr_body_file": "", "name_status_file": "", "base_sha": "abc",
           "head_sha": "def", "base_ref": "origin/main"}
    bodies = []
    monkeypatch.setattr(fast_lane, "run_argv",
                        lambda a, c: (_ for _ in ()).throw(
                            AssertionError("le detecteur ne doit pas tourner")))
    monkeypatch.setattr(fast_lane, "publish_advisory_section",
                        lambda repo, pr, header, body, dry: bodies.append(body))
    rc, _, failures = fast_lane.run_effects(guard, ctx, dry_run=True)
    assert rc == 0 and not failures
    # #23394 : les detecteurs de prose partagent ce job depuis l'arrivee de
    # `listing-coherence`. #33843 : le detecteur stale-claims est retire de
    # la tranche 1b, il en reste trois. L'assertion porte sur le NOMBRE DE
    # DETECTEURS, pas sur un litteral : elle se lit contre le registre.
    assert len(bodies) == len(guard.commenters), (
        "un sticky par detecteur, meme en abstention")
    assert len(bodies) == 3, "les trois detecteurs de prose de la tranche 1b"
    for body in bodies:
        assert "abstained" in body, f"corps d'abstention attendu, vu {body[:60]!r}"


def test_trunc_note_says_the_real_coverage_gap():
    """#18503 : une borne silencieuse ferait croire a une couverture pleine."""
    assert fast_lane.trunc_note(3, 3) == ""
    note = fast_lane.trunc_note(120, 50)
    assert "120" in note and "50" in note


def test_drop_empty_pairs_retire_le_drapeau_et_sa_valeur_vide():
    """Sans `base_sha`, `--reference-base ""` ferait echouer le scanner."""
    assert fast_lane.drop_empty_pairs(
        ["python", "x.py", "--baseline", "--diff",
         "--reference-base", "", "--name-status", ""]) == [
        "python", "x.py", "--baseline", "--diff"]
