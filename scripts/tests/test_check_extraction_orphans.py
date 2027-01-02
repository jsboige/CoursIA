"""Tests de la garde extraction-orphelins (#13902).

Chaque test monte un depot jouet en tmp_path, y rejoue un scenario
suppression/deplacement, et confronte le verdict de l'organe. Les scenarios
sont les formes mesurees sur l'incident fondateur (#27119) : lien same-dir
pendouillant, cle de baseline repo-relative, lien relatif ../, deplacement
solidaire exempt de faux positif, artefact derive exclu.
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ci"))
import check_extraction_orphans as mod  # noqa: E402


def _git(repo: Path, *args: str) -> None:
    r = subprocess.run(
        ["git", "-C", str(repo), *args],
        capture_output=True, text=True, encoding="utf-8",
    )
    assert r.returncode == 0, f"git {args}: {r.stderr}"


def _commit_all(repo: Path, msg: str) -> None:
    _git(repo, "add", "-A")
    _git(repo, "-c", "user.email=t@t.t", "-c", "user.name=t", "commit", "-m", msg)


def _run(repo: Path, monkeypatch, head: str = "HEAD",
         base: str = "HEAD~1") -> tuple[int, dict]:
    monkeypatch.setattr(mod, "REPO_ROOT", str(repo))
    import io
    import contextlib
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        rc = mod.main(["--base", base, "--head", head, "--json"])
    return rc, json.loads(buf.getvalue())


def test_lien_same_dir_orphelin(tmp_path, monkeypatch):
    """Deplacement d'un carnet, voisin non deplace qui pointe dessus."""
    repo = tmp_path / "r1"
    repo.mkdir()
    _git(repo, "init", "-q")
    (repo / "serie").mkdir()
    (repo / "serie" / "A-Python.ipynb").write_text('{"cells": []}', encoding="utf-8")
    (repo / "serie" / "B-Python.ipynb").write_text(
        '[suite](A-Python.ipynb) et voici la suite', encoding="utf-8")
    _commit_all(repo, "base")
    (repo / "serie" / "sous").mkdir()
    _git(repo, "mv", "serie/A-Python.ipynb", "serie/sous/A-Python.ipynb")
    _commit_all(repo, "move")
    rc, out = _run(repo, monkeypatch)
    assert rc == 1
    hits = [f for f in out["findings"] if f["consumer"].endswith("B-Python.ipynb")]
    assert hits and "basename" in hits[0]["form"]


def test_cle_baseline_repo_relative(tmp_path, monkeypatch):
    """Cle JSON pleine longueur vers le chemin retire (baseline)."""
    repo = tmp_path / "r2"
    repo.mkdir()
    _git(repo, "init", "-q")
    (repo / "nb").mkdir()
    (repo / "nb" / "X.ipynb").write_text("{}", encoding="utf-8")
    (repo / "tools").mkdir()
    (repo / "tools" / "baseline.json").write_text(
        '{"MyIA/nb/X.ipynb": 3}', encoding="utf-8")
    _commit_all(repo, "base")
    (repo / "nb" / "X.ipynb").unlink()
    _commit_all(repo, "drop")
    rc, out = _run(repo, monkeypatch)
    assert rc == 1
    hits = [f for f in out["findings"] if f["consumer"].endswith("baseline.json")]
    assert hits and "path" in hits[0]["form"]


def test_lien_relatif_parent(tmp_path, monkeypatch):
    """Lien ../chemin vers un fichier retire d'un autre dossier."""
    repo = tmp_path / "r3"
    repo.mkdir()
    _git(repo, "init", "-q")
    (repo / "a").mkdir()
    (repo / "b").mkdir()
    (repo / "a" / "cible.md").write_text("x", encoding="utf-8")
    (repo / "b" / "page.md").write_text("[voir](../a/cible.md)", encoding="utf-8")
    _commit_all(repo, "base")
    (repo / "a" / "cible.md").unlink()
    _commit_all(repo, "drop")
    rc, out = _run(repo, monkeypatch)
    assert rc == 1
    hits = [f for f in out["findings"] if f["consumer"].endswith("page.md")]
    assert hits


def test_deplacement_solaire_exempt(tmp_path, monkeypatch):
    """Voisin deplace AVEC la cible : son lien same-dir resolve, pas d'orphelin."""
    repo = tmp_path / "r4"
    repo.mkdir()
    _git(repo, "init", "-q")
    (repo / "serie").mkdir()
    (repo / "serie" / "A.ipynb").write_text("{}", encoding="utf-8")
    (repo / "serie" / "B.ipynb").write_text("[suite](A.ipynb)", encoding="utf-8")
    _commit_all(repo, "base")
    (repo / "serie" / "new").mkdir()
    (repo / "serie" / "A.ipynb").rename(repo / "serie" / "new" / "A.ipynb")
    (repo / "serie" / "B.ipynb").rename(repo / "serie" / "new" / "B.ipynb")
    _commit_all(repo, "move both")
    rc, out = _run(repo, monkeypatch)
    assert rc == 0, out["findings"]


def test_derives_exclus(tmp_path, monkeypatch):
    """Catalogue genere et traductions ne comptent pas comme consommateurs."""
    repo = tmp_path / "r5"
    repo.mkdir()
    _git(repo, "init", "-q")
    (repo / "nb").mkdir()
    (repo / "nb" / "X.ipynb").write_text("{}", encoding="utf-8")
    (repo / "COURSE_CATALOG.generated.md").write_text(
        "- [X](nb/X.ipynb)", encoding="utf-8")
    (repo / "translations").mkdir()
    (repo / "translations" / "gen.csv").write_text("nb/X.ipynb,ok", encoding="utf-8")
    _commit_all(repo, "base")
    (repo / "nb" / "X.ipynb").unlink()
    _commit_all(repo, "drop")
    rc, out = _run(repo, monkeypatch)
    assert rc == 0, out["findings"]


def test_aucune_suppression_verte(tmp_path, monkeypatch):
    """Une PR qui ne retire rien est verte par construction (borne au diff)."""
    repo = tmp_path / "r6"
    repo.mkdir()
    _git(repo, "init", "-q")
    (repo / "a.md").write_text("x", encoding="utf-8")
    _commit_all(repo, "base")
    (repo / "b.md").write_text("y", encoding="utf-8")
    _commit_all(repo, "add")
    rc, out = _run(repo, monkeypatch)
    assert rc == 0 and out["removed"] == []


def test_deja_repare_nouveau_chemin_non_signale(tmp_path, monkeypatch):
    """Consommateur CORRIGE qui porte le nouveau chemin (le basename y est
    suffixe) : la couverture par occurrence ne doit pas le re-signaler.

    Forme mesuree sur #27119 tete reparee : pedagogy_density_baseline.json
    et le README Actuariat portent GameTheory-17-MultiAgent-RL/<basename>.
    """
    repo = tmp_path / "r7"
    repo.mkdir()
    _git(repo, "init", "-q")
    (repo / "serie").mkdir()
    (repo / "tools").mkdir()
    (repo / "serie" / "A.ipynb").write_text("{}", encoding="utf-8")
    (repo / "tools" / "base.json").write_text('{"serie/A.ipynb": 1}', encoding="utf-8")
    (repo / "other").mkdir()
    (repo / "other" / "page.md").write_text(
        "[a](../serie/new/A.ipynb) et cle new/serie", encoding="utf-8")
    _commit_all(repo, "base")
    (repo / "serie" / "new").mkdir()
    _git(repo, "mv", "serie/A.ipynb", "serie/new/A.ipynb")
    (repo / "tools" / "base.json").write_text(
        '{"serie/new/A.ipynb": 1}', encoding="utf-8")
    _commit_all(repo, "move + liens realignes")
    rc, out = _run(repo, monkeypatch)
    assert rc == 0, out["findings"]


def test_mention_prose_non_signalee(tmp_path, monkeypatch):
    """Un bare basename dans la prose est un NOM, pas une reference : seule
    une CIBLE de lien `](basename)` compte pour la forme basename. Le fichier
    porte un lien valide vers le nouveau chemin ET une mention de nom -- rc 0
    (classe des mentions de nom mesuree sur #27119 tete reparee : README
    consommateurs du lake, material-map)."""
    repo = tmp_path / "r8"
    repo.mkdir()
    _git(repo, "init", "-q")
    (repo / "serie").mkdir()
    (repo / "serie" / "A.ipynb").write_text("{}", encoding="utf-8")
    (repo / "other").mkdir()
    (repo / "other" / "page.md").write_text(
        "[a](../serie/new/A.ipynb) et le carnet A.ipynb", encoding="utf-8")
    _commit_all(repo, "base")
    (repo / "serie" / "new").mkdir()
    _git(repo, "mv", "serie/A.ipynb", "serie/new/A.ipynb")
    _commit_all(repo, "move")
    rc, out = _run(repo, monkeypatch)
    assert rc == 0, out["findings"]


def test_historique_non_signale(tmp_path, monkeypatch):
    """Un rename-ledger, un snapshot et un rapport gele portent l'historique.

    Ils ne sont pas des consommateurs vivants et ne doivent pas etre signales.
    Un consommateur vivant (baseline) sur le meme chemin reste signale.
    """
    repo = tmp_path / "r9"
    repo.mkdir()
    _git(repo, "init", "-q")
    (repo / "serie").mkdir()
    (repo / "serie" / "A.ipynb").write_text("{}", encoding="utf-8")
    (repo / "tools").mkdir()
    (repo / "tools" / "base.json").write_text('{"serie/A.ipynb": 1}', encoding="utf-8")
    (repo / "docs").mkdir()
    (repo / "docs" / "reference").mkdir()
    (repo / "docs" / "reference" / "rename-ledger.tsv").write_text(
        "serie/A.ipynb\tserie/old-A.ipynb\t2026-01-01\tlane", encoding="utf-8")
    (repo / "scripts").mkdir()
    (repo / "scripts" / "ci" / "tests" / "fixtures").mkdir(parents=True)
    (repo / "scripts" / "ci" / "tests" / "fixtures" /
     "list_closed_unmerged_prs_snapshot.json").write_text(
        '{"x": {"files": [{"path": "serie/A.ipynb"}]}}', encoding="utf-8")
    (repo / "docs" / "transients").mkdir(parents=True)
    (repo / "docs" / "transients" /
     "2026-08-13-10678-interp-positioning-audit.md").write_text(
        "Rapport fige du scan du 13 aout : serie/A.ipynb", encoding="utf-8")
    _commit_all(repo, "base")
    (repo / "serie" / "new").mkdir()
    _git(repo, "mv", "serie/A.ipynb", "serie/new/A.ipynb")
    _commit_all(repo, "move")
    rc, out = _run(repo, monkeypatch)
    # seul le consommateur vivant (base.json) est signale ; ledger + snapshot non
    consumers = {f["consumer"] for f in out["findings"]}
    assert any(c.endswith("base.json") for c in consumers), out["findings"]
    assert not any("rename-ledger" in c for c in consumers), out["findings"]
    assert not any("snapshot" in c for c in consumers), out["findings"]
    assert not any("10678-interp-positioning-audit" in c for c in consumers), out["findings"]


LEAN = "MyIA.AI.Notebooks/SymbolicAI/Lean"
PLAN = LEAN + "/LEAN_REALLOCATION.md"


def _depot_lean_avec_registres(
        repo: Path, plan: str = "LEAN_REALLOCATION.md",
        artefacts: tuple[str, ...] = ()) -> str:
    """Depot jouet : un carnet de la serie Lean, un plan de reallocation, un
    README de serie, un artefact de resultat date et un fichier de results SANS
    date -- tous citant le carnet -- puis le deplacement du carnet (commit de
    tete, le seul que la garde rejoue). `artefacts` ajoute des fichiers cites
    supplementaires, ecrits des le commit de base. Renvoie le chemin du plan."""
    _git(repo, "init", "-q")
    (repo / LEAN).mkdir(parents=True)
    (repo / LEAN / "A.ipynb").write_text("{}", encoding="utf-8")
    plan_path = f"{LEAN}/{plan}"
    (repo / plan_path).write_text(
        "| ancien chemin | destination | motif |\n"
        "|---|---|---|\n"
        f"| `{LEAN}/A.ipynb` | `{LEAN}/new/A.ipynb` | densite |\n",
        encoding="utf-8")
    (repo / LEAN / "README.md").write_text("[suite](A.ipynb)", encoding="utf-8")
    for chemin in ("scripts/results/scan_2026-09-27.json",
                   "scripts/results/rerun.json", *artefacts):
        cible = repo / chemin
        cible.parent.mkdir(parents=True, exist_ok=True)
        cible.write_text(
            f'{{"notebooks": ["{LEAN}/A.ipynb"]}}', encoding="utf-8")
    _commit_all(repo, "base")
    (repo / LEAN / "new").mkdir()
    _git(repo, "mv", f"{LEAN}/A.ipynb", f"{LEAN}/new/A.ipynb")
    _commit_all(repo, "move")
    return plan_path


def test_plan_reallocation_chemin_exact_et_resultat_date_non_signales(
        tmp_path, monkeypatch):
    """Deux registres d'historique mesures sur la tranche Geometry de #29533
    (#30518) : le plan de reallocation (table ancien chemin -> destination) et
    l'artefact de resultat date (mesure d'un jour donne). Ni l'un ni l'autre
    n'est un consommateur vivant. Deux temoins negatifs restent signales dans
    la meme PR : le README de la serie et un fichier de results SANS date.

    Le plan est exempte par CHEMIN EXACT (revue #30557, R1) : l'exemption par
    suffixe seul exonerait tout document vivant a venir nomme ainsi."""
    repo = tmp_path / "r9b"
    repo.mkdir()
    _depot_lean_avec_registres(repo)
    rc, out = _run(repo, monkeypatch)
    assert rc == 1, out["findings"]
    consumers = {f["consumer"] for f in out["findings"]}
    # temoins negatifs : la garde tire encore sur le meme scenario
    assert any(c.endswith("README.md") for c in consumers), out["findings"]
    assert any(c.endswith("rerun.json") for c in consumers), out["findings"]
    # registres d'historique : non signales
    assert PLAN not in consumers, out["findings"]
    assert not any(c.endswith("scan_2026-09-27.json") for c in consumers), out["findings"]


def test_plan_reallocation_hors_chemin_exact_signale(tmp_path, monkeypatch):
    """Temoin NEGATIF du bornage (revue #30557, R1) : un fichier qui ne porte
    que le SUFFIXE `REALLOCATION.md`, hors du chemin exact mesure, est un
    consommateur vivant -- il est signale comme n'importe quel document."""
    repo = tmp_path / "r9c"
    repo.mkdir()
    plan = _depot_lean_avec_registres(repo, plan="AUTRE_REALLOCATION.md")
    rc, out = _run(repo, monkeypatch)
    assert rc == 1, out["findings"]
    consumers = {f["consumer"] for f in out["findings"]}
    assert plan in consumers, out["findings"]


def test_resultat_date_impossible_future_ou_hors_results_signale(
        tmp_path, monkeypatch):
    """Temoin NEGATIF du bornage (revue #30557, R3) : l'exemption de l'artefact
    date exige une date de CALENDRIER valide, pas dans le futur, et un chemin
    sous `scripts/results/`."""
    repo = tmp_path / "r9d"
    repo.mkdir()
    artefacts = ("scripts/results/x_2026-13-99.json",
                 "scripts/results/x_2999-01-01.json",
                 "docs/notes_2026-09-27.json")
    _depot_lean_avec_registres(repo, artefacts=artefacts)
    rc, out = _run(repo, monkeypatch)
    assert rc == 1, out["findings"]
    consumers = {f["consumer"] for f in out["findings"]}
    for chemin in artefacts:
        assert chemin in consumers, (chemin, out["findings"])
    # l'artefact date valide reste exempte dans le meme scenario
    assert "scripts/results/scan_2026-09-27.json" not in consumers, out["findings"]


def test_baseline_racine_carnets_nouveau_chemin(tmp_path, monkeypatch):
    """Classe 1 (#29851) : cles/valeurs de baseline relatives a
    MyIA.AI.Notebooks (convention de check_notebook_nav_coverage). La
    baseline REALIGNEE porte le nouveau chemin -- dont la forme `tail`
    retiree est un suffixe -- et ce chemin resout par la racine des carnets :
    pas d'orphelin (avant le fix : la forme `tail` etait tiree a tort)."""
    repo = tmp_path / "r10"
    repo.mkdir()
    _git(repo, "init", "-q")
    nb = repo / "MyIA.AI.Notebooks" / "Physique"
    nb.mkdir(parents=True)
    (nb / "Physique-01-X.ipynb").write_text("{}", encoding="utf-8")
    (repo / "scripts" / "tests").mkdir(parents=True)
    (repo / "scripts" / "tests" / "baseline_nb_nav_coverage.json").write_text(
        '{"Physique": ["Physique/Physique-01-X.ipynb"]}', encoding="utf-8")
    _commit_all(repo, "base")
    (repo / "MyIA.AI.Notebooks" / "SciencesCalcul" / "Physique").mkdir(parents=True)
    _git(repo, "mv", "MyIA.AI.Notebooks/Physique/Physique-01-X.ipynb",
         "MyIA.AI.Notebooks/SciencesCalcul/Physique/Physique-01-X.ipynb")
    (repo / "scripts" / "tests" / "baseline_nb_nav_coverage.json").write_text(
        '{"SciencesCalcul/Physique": '
        '["SciencesCalcul/Physique/Physique-01-X.ipynb"]}', encoding="utf-8")
    _commit_all(repo, "move + baseline realignee")
    rc, out = _run(repo, monkeypatch)
    assert rc == 0, out["findings"]


def test_baseline_racine_carnets_stale_signalee(tmp_path, monkeypatch):
    """Classe 1, temoin positif : la baseline NON realignee porte l'ancienne
    valeur racine-carnets dont la cible a ete deplacee : le vrai orphelin
    reste attrape (la resolution par la racine ne couvre que l'existant)."""
    repo = tmp_path / "r11"
    repo.mkdir()
    _git(repo, "init", "-q")
    nb = repo / "MyIA.AI.Notebooks" / "Physique"
    nb.mkdir(parents=True)
    (nb / "Physique-01-X.ipynb").write_text("{}", encoding="utf-8")
    (repo / "scripts" / "tests").mkdir(parents=True)
    (repo / "scripts" / "tests" / "baseline_nb_nav_coverage.json").write_text(
        '{"Physique": ["Physique/Physique-01-X.ipynb"]}', encoding="utf-8")
    _commit_all(repo, "base")
    (repo / "MyIA.AI.Notebooks" / "SciencesCalcul" / "Physique").mkdir(parents=True)
    _git(repo, "mv", "MyIA.AI.Notebooks/Physique/Physique-01-X.ipynb",
         "MyIA.AI.Notebooks/SciencesCalcul/Physique/Physique-01-X.ipynb")
    _commit_all(repo, "move (baseline non realignee)")
    rc, out = _run(repo, monkeypatch)
    assert rc == 1
    hits = [f for f in out["findings"]
            if f["consumer"].endswith("baseline_nb_nav_coverage.json")]
    assert hits, out["findings"]


# Ancien et nouveau chemins du carnet JOUET de #33709 (renommage canonique de
# #31808) : donnees d'essai, aucun ne designe un fichier vivant du depot.
# L'ancien est construit par concatenation, pas ecrit d'un tenant -- la garde
# releverait sinon, dans ce fichier, le chemin entier comme la reference d'un
# consommateur vivant au carnet retire. Les valeurs sont celles d'avant.
DOSSIER_33709 = "MyIA.AI.Notebooks/Search/Part4-Metaheuristics"
ANCIEN_33709 = DOSSIER_33709 + "/MGS-07-" + "TSP.ipynb"
NOUVEAU_33709 = DOSSIER_33709 + "/MGS-07-TSP-" + "CSharp.ipynb"


def _depot_references_historiques_33709(
        repo: Path, deplacer: bool = True) -> tuple[str, str]:
    """Rejoue les deux faux positifs de #33709 sur un depot jouet.

    Le contrat porte l'ancien chemin dans `exposes_ancien` et le nouvel dans
    `exposes` ; l'audit append-only porte l'ancien chemin dans son `reason`.
    Le deplacement de la tete retire l'ancien carnet. Renvoie les deux chemins
    de consommateurs historiques. `deplacer=False` laisse la suppression en
    dernier commit pour y ajouter un consommateur vivant dans le meme diff.
    """
    ancien = ANCIEN_33709
    nouveau = NOUVEAU_33709
    contrat = "docs/notebook-metadata/capability-contracts.json"
    audit = ("scripts/notebook_tools/twin_pairs.d/mgs-20-langage-de-composition/"
             "0006-2026-12-22-myia-ai-01-vllm.yaml")
    _git(repo, "init", "-q")
    cible = repo / ancien
    cible.parent.mkdir(parents=True)
    cible.write_text("{}", encoding="utf-8")
    document = repo / contrat
    document.parent.mkdir(parents=True)
    document.write_text(json.dumps({"contracts": [{
        "exposes": [nouveau], "exposes_ancien": [ancien],
    }]}), encoding="utf-8")
    enregistrement = repo / audit
    enregistrement.parent.mkdir(parents=True)
    enregistrement.write_text(
        f"date: '2026-12-22'\nreason: 'ancien jumeau {ancien}\n"
        "  conserve pour la mesure de cette date.'\n", encoding="utf-8")
    _commit_all(repo, "base")
    if deplacer:
        (repo / nouveau).parent.mkdir(parents=True, exist_ok=True)
        _git(repo, "mv", ancien, nouveau)
        _commit_all(repo, "renommage canonique")
    return contrat, audit


def _deplacer_ancien_33709(repo: Path) -> str:
    """Deplace le carnet jouet ; renvoie son ancien chemin."""
    ancien = ANCIEN_33709
    _git(repo, "mv", ancien, NOUVEAU_33709)
    return ancien


def test_33709_exposes_ancien_et_audit_reason_non_signales(tmp_path, monkeypatch):
    """CONTROLE POSITIF de bout en bout : les deux references historiques de
    #33709 ne sont plus des orphelins, sans retirer leurs fichiers du scan."""
    repo = tmp_path / "r33709-positif"
    repo.mkdir()
    contrat, audit = _depot_references_historiques_33709(repo)
    rc, out = _run(repo, monkeypatch)
    assert rc == 0, out["findings"]
    assert out["scanned"] == 2
    assert not {contrat, audit} & {f["consumer"] for f in out["findings"]}


def test_33709_exposes_vivant_et_autre_champ_restent_signales(tmp_path, monkeypatch):
    """CONTROLES NEGATIFS : l'ancien chemin sous `exposes`, puis dans un autre
    champ du contrat, reste un orphelin malgre la presence d'`exposes_ancien`."""
    for champ in ("exposes", "note"):
        repo = tmp_path / ("r33709-" + champ)
        repo.mkdir()
        _depot_references_historiques_33709(repo, deplacer=False)
        ancien = _deplacer_ancien_33709(repo)
        contrat = "docs/notebook-metadata/capability-contracts.json"
        chemin = repo / contrat
        document = json.loads(chemin.read_text(encoding="utf-8"))
        document["contracts"][0][champ] = [ancien]
        chemin.write_text(json.dumps(document), encoding="utf-8")
        _commit_all(repo, "renommage et ancien chemin dans un champ vivant")
        rc, out = _run(repo, monkeypatch)
        assert rc == 1, (champ, out["findings"])
        assert any(f["consumer"] == contrat for f in out["findings"])


def test_33709_yaml_de_tete_et_autre_champ_audit_restent_signales(
        tmp_path, monkeypatch):
    """CONTROLES NEGATIFS : la TETE de paire porte les chemins vivants, et un
    champ `note` d'un audit n'herite pas de l'exemption de `reason`."""
    repo = tmp_path / "r33709-tete"
    repo.mkdir()
    _contrat, audit = _depot_references_historiques_33709(repo, deplacer=False)
    ancien = _deplacer_ancien_33709(repo)
    tete = "scripts/notebook_tools/twin_pairs.d/mgs-20-langage-de-composition.yaml"
    (repo / tete).write_text(f"python: {ancien}\n", encoding="utf-8")
    (repo / audit).write_text(
        f"reason: 'ancien jumeau {ancien}'\nnote: {ancien}\n", encoding="utf-8")
    _commit_all(repo, "renommage et chemins vivants dans les registres")
    rc, out = _run(repo, monkeypatch)
    assert rc == 1, out["findings"]
    constates = {f["consumer"] for f in out["findings"]}
    assert tete in constates
    assert audit in constates


def test_33709_autre_fichier_reste_signale(tmp_path, monkeypatch):
    """CONTROLE NEGATIF : un autre fichier citant l'ancien chemin ne recoit
    aucune des exemptions, meme quand les deux registres sont presents."""
    repo = tmp_path / "r33709-autre"
    repo.mkdir()
    _depot_references_historiques_33709(repo, deplacer=False)
    ancien = _deplacer_ancien_33709(repo)
    autre = "docs/autre.json"
    (repo / autre).write_text(json.dumps({"note": ancien}), encoding="utf-8")
    _commit_all(repo, "renommage et reference vivante hors registres")
    rc, out = _run(repo, monkeypatch)
    assert rc == 1
    assert any(f["consumer"] == autre for f in out["findings"])


def test_33709_sans_masquage_des_valeurs_les_deux_cas_rougissent(
        tmp_path, monkeypatch):
    """CONTROLE NEGATIF de l'instrument : en retirant le masquage du texte,
    les deux cas historiques redeviennent des constats. Cela prouve que le
    test positif mesure bien le changement, et non une garde deja aveugle."""
    repo = tmp_path / "r33709-controle"
    repo.mkdir()
    contrat, audit = _depot_references_historiques_33709(repo)
    monkeypatch.setattr(mod.extraction_orphans_coverage,
                        "strip_historical_values",
                        lambda consumer, blob: blob)
    rc, out = _run(repo, monkeypatch)
    assert rc == 1
    assert {contrat, audit} <= {f["consumer"] for f in out["findings"]}


def test_fixtures_figes_non_signales(tmp_path, monkeypatch):
    """Classe 2 (#29851) : les fixtures figes sous `scripts/tests/fixtures/`
    et l'organe + son test move_subtree (alignement avec move_subtree.py,
    #28764) nomment un sous-arbre source qui doit le rester : ce ne sont pas
    des consommateurs vivants."""
    repo = tmp_path / "r12"
    repo.mkdir()
    _git(repo, "init", "-q")
    nb = repo / "MyIA.AI.Notebooks" / "Physique"
    nb.mkdir(parents=True)
    (nb / "A.ipynb").write_text("{}", encoding="utf-8")
    (repo / "scripts" / "tests" / "fixtures").mkdir(parents=True)
    (repo / "scripts" / "tests" / "fixtures" /
     "tapis_replay_cases.json").write_text(
        '{"fil": ["MyIA.AI.Notebooks/Physique/A.ipynb"]}', encoding="utf-8")
    (repo / "scripts" / "notebook_tools" / "tests").mkdir(parents=True)
    (repo / "scripts" / "notebook_tools" / "tests" /
     "test_move_subtree.py").write_text(
        'SOURCE = "MyIA.AI.Notebooks/Physique/A.ipynb"\n', encoding="utf-8")
    _commit_all(repo, "base")
    (repo / "MyIA.AI.Notebooks" / "SciencesCalcul" / "Physique").mkdir(parents=True)
    _git(repo, "mv", "MyIA.AI.Notebooks/Physique/A.ipynb",
         "MyIA.AI.Notebooks/SciencesCalcul/Physique/A.ipynb")
    _commit_all(repo, "move")
    rc, out = _run(repo, monkeypatch)
    assert rc == 0, out["findings"]


def test_fixture_exclu_consommateur_vivant_signale(tmp_path, monkeypatch):
    """Classe 2, temoin positif : dans le meme arbre, un consommateur vivant
    (baseline) sur le chemin retire reste signe quand les fixtures sont
    exclus -- l'exclusion n'etend pas la grace a toute la branche scripts/."""
    repo = tmp_path / "r13"
    repo.mkdir()
    _git(repo, "init", "-q")
    nb = repo / "MyIA.AI.Notebooks" / "Physique"
    nb.mkdir(parents=True)
    (nb / "A.ipynb").write_text("{}", encoding="utf-8")
    (repo / "scripts" / "tests" / "fixtures").mkdir(parents=True)
    (repo / "scripts" / "tests" / "fixtures" /
     "tapis_replay_cases.json").write_text(
        '{"fil": ["MyIA.AI.Notebooks/Physique/A.ipynb"]}', encoding="utf-8")
    (repo / "scripts" / "tests" /
     "baseline_nb_nav_coverage.json").write_text(
        '{"MyIA.AI.Notebooks/Physique/A.ipynb": 3}', encoding="utf-8")
    _commit_all(repo, "base")
    (repo / "MyIA.AI.Notebooks" / "SciencesCalcul" / "Physique").mkdir(parents=True)
    _git(repo, "mv", "MyIA.AI.Notebooks/Physique/A.ipynb",
         "MyIA.AI.Notebooks/SciencesCalcul/Physique/A.ipynb")
    _commit_all(repo, "move")
    rc, out = _run(repo, monkeypatch)
    assert rc == 1
    consumers = {f["consumer"] for f in out["findings"]}
    assert any(c.endswith("baseline_nb_nav_coverage.json") for c in consumers)
    assert not any("fixtures" in c for c in consumers), out["findings"]


def test_yaml_citation_prose_non_signalee(tmp_path, monkeypatch):
    """Classe 3 (#29851) : un `](basename)` dans un .yaml est une citation en
    prose (known_differences d'un registre de jumeaux), pas une cible de lien
    vivante : les formes au nom nu sont exclues des consommateurs YAML."""
    repo = tmp_path / "r14"
    repo.mkdir()
    _git(repo, "init", "-q")
    ch = repo / "MyIA.AI.Notebooks" / "Chaines"
    ch.mkdir(parents=True)
    (ch / "Chaines-10-X-Rust.ipynb").write_text("{}", encoding="utf-8")
    (ch / "audit.yaml").write_text(
        "known_differences:\n"
        "  - \"le jumeau porte le lien "
        "`| [jumeau Rust](Chaines-10-X-Rust.ipynb)`\"\n", encoding="utf-8")
    _commit_all(repo, "base")
    (ch / "Chaines-10-X-Rust.ipynb").unlink()
    _commit_all(repo, "extract")
    rc, out = _run(repo, monkeypatch)
    assert rc == 0, out["findings"]


def test_yaml_chemin_complet_signale(tmp_path, monkeypatch):
    """Classe 3, temoin positif : une reference a chemin complet dans un .yaml
    (une cible reelle, pas un nom nu) reste signalee -- seule la reference
    au nom nu est exclue."""
    repo = tmp_path / "r15"
    repo.mkdir()
    _git(repo, "init", "-q")
    ch = repo / "MyIA.AI.Notebooks" / "Chaines"
    ch.mkdir(parents=True)
    (ch / "Chaines-10-X-Rust.ipynb").write_text("{}", encoding="utf-8")
    (repo / "configs").mkdir()
    (repo / "configs" / "nav.yaml").write_text(
        "cible: MyIA.AI.Notebooks/Chaines/Chaines-10-X-Rust.ipynb\n",
        encoding="utf-8")
    _commit_all(repo, "base")
    (ch / "Chaines-10-X-Rust.ipynb").unlink()
    _commit_all(repo, "extract")
    rc, out = _run(repo, monkeypatch)
    assert rc == 1
    hits = [f for f in out["findings"] if f["consumer"].endswith("nav.yaml")]
    assert hits and "path" in hits[0]["form"], out["findings"]


def test_batch_lecture_accents_multilignes(tmp_path, monkeypatch):
    """Classe 4 : la lecture batch par TAILLE (octets) capture un
    consommateur multi-lignes a contenu accentue UTF-8 -- le cas de la
    desynchronisation d'origine (entete nue sur un README de GenAI/Audio).
    Le lien en fin de fichier doit survivre au parse par taille."""
    repo = tmp_path / "r16"
    repo.mkdir()
    _git(repo, "init", "-q")
    au = repo / "MyIA.AI.Notebooks" / "GenAI" / "Audio"
    au.mkdir(parents=True)
    (au / "X.ipynb").write_text("{}", encoding="utf-8")
    lines = ["# Audio — génération de chansons", ""]
    lines += [f"voix {i} : mélodie naïve à cánticos" for i in range(50)]
    lines.append("[suite](X.ipynb)")
    (au / "README.md").write_text("\n".join(lines) + "\n", encoding="utf-8")
    _commit_all(repo, "base")
    (au / "X.ipynb").unlink()
    _commit_all(repo, "extract")
    rc, out = _run(repo, monkeypatch)
    assert rc == 1
    hits = [f for f in out["findings"] if f["consumer"].endswith("README.md")]
    assert hits, out["findings"]


def test_collision_readme_racine_carnets_signale(tmp_path, monkeypatch):
    """Classe 1, temoin POSITIF (revue #30049) : un `](README.md)` same-dir
    vers un README SUPPRIME doit rester signe alors qu'un README homonyme
    existe a la racine des carnets. Avant le fix : la branche NOTEBOOKS_ROOT
    (appliquee a tout consommateur) resolvait le token vers le README de la
    racine et la PR passait rc=0."""
    repo = tmp_path / "r19"
    repo.mkdir()
    _git(repo, "init", "-q")
    audio = repo / "MyIA.AI.Notebooks" / "GenAI" / "Audio"
    audio.mkdir(parents=True)
    (repo / "MyIA.AI.Notebooks" / "README.md").write_text("index", encoding="utf-8")
    (audio / "README.md").write_text("x", encoding="utf-8")
    (audio / "NOTE.md").write_text("[suite](README.md)", encoding="utf-8")
    _commit_all(repo, "base")
    (audio / "README.md").unlink()
    _commit_all(repo, "drop audio readme")
    rc, out = _run(repo, monkeypatch)
    assert rc == 1, out["findings"]
    hits = [f for f in out["findings"] if f["consumer"].endswith("NOTE.md")]
    assert hits, out["findings"]


def test_trame_batch_tronquee_panne_instrument():
    """Classe 4, temoin NEGATIF (revue #30049) : une trame batch tronquee
    (corps plus court que la taille declaree) est une PANNE D'INSTRUMENT,
    pas un dict partiel qui mène a un rc=0 avec scanned=0."""
    with pytest.raises(mod.InstrumentFailure):
        mod.parse_batch(b"abc123 blob 12\nline1\n", ["abc123"])


def test_trame_batch_incomplete_panne_instrument():
    """Classe 4 : un SHA demande qui n'est ni parse ni `missing` est une
    panne d'instrument (parse_batch utilise enfin `shas`)."""
    with pytest.raises(mod.InstrumentFailure):
        mod.parse_batch(b"abc123 blob 3\nabc\n", ["abc123", "def456"])


def test_rev_introuvable_panne_instrument_rc2(tmp_path, monkeypatch):
    """Panne d'instrument = rc=2 (distinct d'un orphelin : rc=1)."""
    repo = tmp_path / "r17"
    repo.mkdir()
    _git(repo, "init", "-q")
    (repo / "a.md").write_text("x", encoding="utf-8")
    _commit_all(repo, "base")
    monkeypatch.setattr(mod, "REPO_ROOT", str(repo))
    rc = mod.main(["--base", "refs/heads/absent", "--head", "HEAD"])
    assert rc == 2


def test_filtre_volume_avant_lecture(tmp_path, monkeypatch):
    """Classe 4 : le filtre de volume porte sur la TAILLE issue du ls-tree,
    AVANT la lecture batch -- un blob trop volumineux n'est ni lu ni compte,
    il se compte dans `skipped_oversize`."""
    repo = tmp_path / "r18"
    repo.mkdir()
    _git(repo, "init", "-q")
    (repo / "serie").mkdir()
    (repo / "serie" / "A.md").write_text("x", encoding="utf-8")
    (repo / "serie" / "B.md").write_text("[suite](A.md)\n" + "y" * 50,
                                         encoding="utf-8")
    _commit_all(repo, "base")
    (repo / "serie" / "A.md").unlink()
    _commit_all(repo, "drop")
    monkeypatch.setattr(mod, "MAX_CONSUMER_BYTES", 10)
    rc, out = _run(repo, monkeypatch)
    assert out["skipped_oversize"] == 1, out
    assert out["scanned"] == 0, out
    assert rc == 0, out["findings"]


def _nb(cells: list[dict]) -> str:
    return json.dumps({"cells": cells, "nbformat": 4, "nbformat_minor": 5})


def test_carnet_sortie_stream_ne_pend_pas(tmp_path, monkeypatch):
    """Surface vivante (#30531) : un carnet qui ne nomme le chemin retire que
    dans une sortie `stream` n'est pas un consommateur. La sortie est du texte
    affiche en `<pre>` ; la rafraichir localement est impossible et la regle 6
    interdit de l'editer a la main -- la garde ne doit pas exiger l'impossible."""
    repo = tmp_path / "r20"
    repo.mkdir()
    _git(repo, "init", "-q")
    (repo / "serie").mkdir()
    (repo / "serie" / "A.ipynb").write_text(_nb([]), encoding="utf-8")
    (repo / "serie" / "B.ipynb").write_text(_nb([{
        "cell_type": "code", "source": ["print('ok')"],
        "outputs": [{"output_type": "stream", "name": "stdout",
                     "text": ["produit par A.ipynb\n"]}],
    }]), encoding="utf-8")
    _commit_all(repo, "base")
    (repo / "serie" / "A.ipynb").unlink()
    _commit_all(repo, "drop")
    rc, out = _run(repo, monkeypatch)
    assert rc == 0, out["findings"]


def test_carnet_lien_markdown_source_signale(tmp_path, monkeypatch):
    """Temoin POSITIF de la surface vivante : un lien markdown dans la SOURCE
    d'une cellule est rendu par le carnet et pend quand sa cible disparait."""
    repo = tmp_path / "r21"
    repo.mkdir()
    _git(repo, "init", "-q")
    (repo / "serie").mkdir()
    (repo / "serie" / "A.ipynb").write_text(_nb([]), encoding="utf-8")
    (repo / "serie" / "B.ipynb").write_text(_nb([{
        "cell_type": "markdown", "source": ["[suite](A.ipynb)"],
        "outputs": [],
    }]), encoding="utf-8")
    _commit_all(repo, "base")
    (repo / "serie" / "A.ipynb").unlink()
    _commit_all(repo, "drop")
    rc, out = _run(repo, monkeypatch)
    assert rc == 1, out["findings"]
    hits = [f for f in out["findings"] if f["consumer"].endswith("B.ipynb")]
    assert hits and "basename" in hits[0]["form"], out["findings"]


def test_carnet_sortie_markdown_riche_signale(tmp_path, monkeypatch):
    """Temoin POSITIF : une sortie `text/markdown` est rendue, donc un lien
    qu'elle porte est vivant -- contrairement a `text/plain`."""
    repo = tmp_path / "r22"
    repo.mkdir()
    _git(repo, "init", "-q")
    (repo / "serie").mkdir()
    (repo / "serie" / "A.ipynb").write_text(_nb([]), encoding="utf-8")
    (repo / "serie" / "B.ipynb").write_text(_nb([{
        "cell_type": "code", "source": ["1"],
        "outputs": [{"output_type": "display_data",
                     "data": {"text/markdown": ["[suite](A.ipynb)"]}}],
    }]), encoding="utf-8")
    _commit_all(repo, "base")
    (repo / "serie" / "A.ipynb").unlink()
    _commit_all(repo, "drop")
    rc, out = _run(repo, monkeypatch)
    assert rc == 1, out["findings"]
    hits = [f for f in out["findings"] if f["consumer"].endswith("B.ipynb")]
    assert hits, out["findings"]


def test_carnet_sortie_error_ne_pend_pas(tmp_path, monkeypatch):
    """Une sortie `error` n'est pas lue (revue #30557, R4) : son traceback est
    le compte rendu d'une execution PASSEE, affiche en bloc et jamais suivi --
    meme argument que `stream`. La SOURCE de la cellule ne nomme pas le
    chemin retire : le carnet n'est pas un consommateur."""
    repo = tmp_path / "r23"
    repo.mkdir()
    _git(repo, "init", "-q")
    (repo / "old").mkdir()
    (repo / "old" / "x.txt").write_text("x", encoding="utf-8")
    (repo / "B.ipynb").write_text(_nb([{
        "cell_type": "code", "source": ["1"],
        "outputs": [{"output_type": "error", "ename": "FileNotFoundError",
                     "evalue": "No such file or directory: 'old/x.txt'",
                     "traceback": ["FileNotFoundError: old/x.txt"]}],
    }]), encoding="utf-8")
    _commit_all(repo, "base")
    (repo / "old" / "x.txt").unlink()
    _commit_all(repo, "drop")
    rc, out = _run(repo, monkeypatch)
    assert rc == 0, out["findings"]


@pytest.mark.parametrize("contenu", [
    # cellule non-dict : le JSON du carnet est valide, sa structure non
    '{"cells": ["open(\'old/x.txt\')"]}',
    # entree de `source` non-str
    '{"cells": [{"cell_type": "code", '
    '"source": ["open(", {"path": "old/x.txt"}, ")"], "outputs": []}]}',
    # `source` ni chaine ni liste
    '{"cells": [{"cell_type": "code", '
    '"source": {"path": "old/x.txt"}, "outputs": []}]}',
], ids=["cellule-non-dict", "entree-source-non-str", "source-illisible"])
def test_carnet_malforme_est_fail_closed(tmp_path, monkeypatch, contenu):
    """Temoin NEGATIF du fail-closed PAR CELLULE (revue #30557, R2) : avant,
    une cellule non-dict etait sautee et une entree de `source` non-str jetee
    -- un carnet JSON valide mais malforme perdait toute sa surface et
    rendait un texte vivant VIDE (fail-open : rc=0). Il est desormais signale."""
    repo = tmp_path / "r24"
    repo.mkdir()
    _git(repo, "init", "-q")
    (repo / "old").mkdir()
    (repo / "old" / "x.txt").write_text("x", encoding="utf-8")
    (repo / "B.ipynb").write_text(contenu, encoding="utf-8")
    _commit_all(repo, "base")
    (repo / "old" / "x.txt").unlink()
    _commit_all(repo, "drop")
    rc, out = _run(repo, monkeypatch)
    assert rc == 1, out["findings"]
    consumers = {f["consumer"] for f in out["findings"]}
    assert "B.ipynb" in consumers, out["findings"]


def test_queue_vivante_apres_deplacement_non_signalee(tmp_path, monkeypatch):
    """Une citation qui nomme un FICHIER du lac par ses deux derniers segments
    reste exacte quand le lac demenage en bloc : le token ne resout plus
    depuis le consommateur, mais un blob vivant porte la meme queue. Mesure
    fondatrice (tranche LINEAR de #29533, #30452) : `Linear/DimensionFinie.lean`
    cite dans une cellule du carnet Lean-11c, alors que le lac a suivi vers
    SciencesCalcul."""
    repo = tmp_path / "lake1"
    repo.mkdir()
    _git(repo, "init", "-q")
    (repo / "serie" / "LINEAR" / "linear_lean" / "Linear").mkdir(parents=True)
    (repo / "serie" / "LINEAR" / "linear_lean" / "Linear" /
     "DimensionFinie.lean").write_text("theorem x : True := trivial" + chr(10),
                                       encoding="utf-8")
    (repo / "serie" / "N.ipynb").write_text(_nb([{
        "cell_type": "markdown",
        "source": ["ouvre Linear/DimensionFinie.lean dans le lac"],
        "outputs": []}]), encoding="utf-8")
    _commit_all(repo, "base")
    (repo / "serie" / "new" / "linear_lean" / "Linear").mkdir(parents=True)
    _git(repo, "mv", "serie/LINEAR/linear_lean/Linear/DimensionFinie.lean",
         "serie/new/linear_lean/Linear/DimensionFinie.lean")
    _commit_all(repo, "move")
    rc, out = _run(repo, monkeypatch)
    assert out["findings"] == [], out["findings"]
    assert rc == 0, out


def test_queue_morte_signalee(tmp_path, monkeypatch):
    """Controle negatif : une queue qui ne vit NULLE PART reste signalee --
    la regle ne couvre que le fichier qui a suivi son parent."""
    repo = tmp_path / "lake2"
    repo.mkdir()
    _git(repo, "init", "-q")
    (repo / "serie" / "LINEAR" / "linear_lean" / "Linear").mkdir(parents=True)
    (repo / "serie" / "LINEAR" / "linear_lean" / "Linear" /
     "Disparu.lean").write_text("x" + chr(10), encoding="utf-8")
    (repo / "serie" / "N.ipynb").write_text(_nb([{
        "cell_type": "markdown",
        "source": ["ouvre Linear/Disparu.lean dans le lac"],
        "outputs": []}]), encoding="utf-8")
    _commit_all(repo, "base")
    (repo / "serie" / "LINEAR" / "linear_lean" / "Linear" /
     "Disparu.lean").unlink()
    _commit_all(repo, "drop")
    rc, out = _run(repo, monkeypatch)
    consumers = {f["consumer"] for f in out["findings"]}
    assert any(c.endswith("N.ipynb") for c in consumers), out["findings"]
    assert rc == 1, out


def test_queue_partagee_signalee(tmp_path, monkeypatch):
    """TEMOIN NEGATIF de la borne par unicite (revue #30452, R1) : une queue
    portee par PLUSIEURS fichiers ne designe pas un fichier -- la citation
    pendante reste donc signalee.

    Mesure du 2026-12-05 sur l'arbre de la tranche LINEAR : 311 queues sur
    20 012 sont partagees entre repertoires distincts (`readme/MANIFEST.md`
    x44, `docs/guide-agent.md` x18, `tests/__init__.py` x14), et 1 485
    fichiers de l'arbre portent une queue partagee. Sous la regle non bornee,
    toute citation pendante portant l'une de ces queues etait silencieusement
    acceptee, ou qu'elle vive."""
    repo = tmp_path / "lake3"
    repo.mkdir()
    _git(repo, "init", "-q")
    for d in ("d1", "d2", "d3"):
        (repo / d / "readme").mkdir(parents=True)
        (repo / d / "readme" / "MANIFEST.md").write_text(
            "x" + chr(10), encoding="utf-8")
    (repo / "serie").mkdir()
    (repo / "serie" / "N.ipynb").write_text(_nb([{
        "cell_type": "markdown",
        "source": ["ouvre readme/MANIFEST.md"],
        "outputs": []}]), encoding="utf-8")
    _commit_all(repo, "base")
    _git(repo, "rm", "-q", "d3/readme/MANIFEST.md")
    _commit_all(repo, "drop")
    rc, out = _run(repo, monkeypatch)
    consumers = {f["consumer"] for f in out["findings"]}
    assert any(c.endswith("N.ipynb") for c in consumers), out["findings"]
    assert rc == 1, out


def test_le_registre_des_retraits_declares_nest_pas_signale(tmp_path, monkeypatch):
    """Le registre des RETRAITS DECLARES (#36164) nomme, par construction, les
    images RETIREES de l'arbre : la garde ne doit pas le signaler comme un
    consommateur orphelin (faux positif mesure sur #36165, forme `tail`).

    TEMOIN NEGATIF : le registre VOISIN des DECLARATIONS, qui decrit des
    images VIVANTES, reste un consommateur vivant et reste signale.
    """
    repo = tmp_path / "retraits"
    repo.mkdir()
    _git(repo, "init", "-q")
    (repo / "slides" / "06-apprentissage" / "images").mkdir(parents=True)
    (repo / "slides" / "06-apprentissage" / "images" / "img_fictive.png").write_bytes(
        b"\x89PNG\r\n\x1a\n")
    (repo / "slides" / "_tools").mkdir(parents=True)
    (repo / "slides" / "_tools" / "image_provenance_retirements.tsv").write_text(
        "deck\timage\tdate\tissue\tmotif\n"
        "06-apprentissage\timages/img_fictive.png\t2026-12-31\t#36053\tune equation\n",
        encoding="utf-8")
    (repo / "slides" / "_tools" / "image_provenance_declarations.tsv").write_text(
        "deck\timage\torigine\n"
        "06-apprentissage\timages/img_fictive.png\tgeneree\n", encoding="utf-8")
    _commit_all(repo, "base")
    _git(repo, "rm", "-q", "slides/06-apprentissage/images/img_fictive.png")
    _commit_all(repo, "drop")
    rc, out = _run(repo, monkeypatch)
    consumers = {f["consumer"] for f in out["findings"]}
    assert any(c.endswith("image_provenance_declarations.tsv")
               for c in consumers), out["findings"]
    assert not any(c.endswith("image_provenance_retirements.tsv")
                   for c in consumers), out["findings"]


def _depot_avec_sous_module(repo: Path, citation: str) -> None:
    """Depot jouet : un sous-module `serie/ABC/Machines` deplace vers
    `serie/NouvelABC/Machines`, et un README qui cite `citation`. Les noms
    sont fictifs et gardent la forme du cas reel (#36179) : l'ancien dossier
    est le suffixe du nouveau."""
    repo.mkdir()
    _git(repo, "init", "-q")
    sha = "1" * 40
    _git(repo, "update-index", "--add", "--cacheinfo",
         f"160000,{sha},serie/ABC/Machines")
    _git(repo, "-c", "user.email=t@t.t", "-c", "user.name=t",
         "commit", "-q", "-m", "base")
    (repo / "README.md").write_text(citation + chr(10), encoding="utf-8")
    _git(repo, "add", "README.md")
    _git(repo, "update-index", "--force-remove", "serie/ABC/Machines")
    _git(repo, "update-index", "--add", "--cacheinfo",
         f"160000,{sha},serie/NouvelABC/Machines")
    _git(repo, "-c", "user.email=t@t.t", "-c", "user.name=t",
         "commit", "-q", "-m", "move")


def test_sous_module_deplace_cite_au_nouveau_chemin(tmp_path, monkeypatch):
    """Un sous-module est un objet `commit`, pas un `blob` : son nouveau
    chemin doit compter comme existant (#36179)."""
    repo = tmp_path / "gitlink1"
    _depot_avec_sous_module(
        repo, "[automates](serie/NouvelABC/Machines) et "
              "`serie/NouvelABC/Machines`")
    rc, out = _run(repo, monkeypatch)
    assert "serie/ABC/Machines" in out["removed"], out
    assert out["findings"] == [], out["findings"]
    assert rc == 0, out


def test_sous_module_deplace_cite_a_l_ancien_chemin(tmp_path, monkeypatch):
    """Controle negatif : la citation restee sur l'ancien chemin est
    toujours signalee."""
    repo = tmp_path / "gitlink2"
    _depot_avec_sous_module(repo, "[automates](serie/ABC/Machines)")
    rc, out = _run(repo, monkeypatch)
    assert [f["consumer"] for f in out["findings"]] == ["README.md"], out
    assert rc == 1, out


@pytest.mark.parametrize("citation", [
    "le sous-module `NouvelABC/Machines` (sans la racine)",
    "[carnet 1](Machines-01-AutomatesFinis-Python.ipynb)",
])
def test_aiguille_au_milieu_d_un_nom_non_signalee(
        tmp_path, monkeypatch, citation):
    """`ABC/Machines` dans `NouvelABC/Machines` et `Machines` au debut de
    `Machines-01-...` nomment autre chose que le chemin retire (#36179)."""
    repo = tmp_path / "nom1"
    _depot_avec_sous_module(repo, citation)
    rc, out = _run(repo, monkeypatch)
    assert out["findings"] == [], out["findings"]
    assert rc == 0, out


def test_dossier_vivant_de_meme_nom_non_signale(tmp_path, monkeypatch):
    """`Machines/README.md`, lu depuis un dossier qui porte son propre
    `Machines/`, designe ce dossier vivant et non le sous-module retire."""
    repo = tmp_path / "nom3"
    _depot_avec_sous_module(repo, "[automates](Machines/README.md)")
    (repo / "Machines").mkdir()
    (repo / "Machines" / "README.md").write_text("x" + chr(10),
                                                 encoding="utf-8")
    _commit_all(repo, "dossier voisin")
    rc, out = _run(repo, monkeypatch, base="HEAD~2")
    assert out["findings"] == [], out["findings"]
    assert rc == 0, out


@pytest.mark.parametrize("citation", [
    "le sous-module `ABC/Machines`",
    "voir ABC/Machines.",
    '"texte": "premiere ligne\\nABC/Machines"',
    "`ABC/Machines/README.md`",
    "[automates](Machines)",
])
def test_aiguille_bornee_reste_signalee(tmp_path, monkeypatch, citation):
    """Controle negatif : bornee comme un nom, la citation pendante reste
    signalee, y compris avant un point final, apres un echappement ou quand
    elle se prolonge dans le dossier retire."""
    repo = tmp_path / "nom2"
    _depot_avec_sous_module(repo, citation)
    rc, out = _run(repo, monkeypatch)
    assert [f["consumer"] for f in out["findings"]] == ["README.md"], out
    assert rc == 1, out


def test_self_test_zero_echec():
    assert mod.self_test() == 0
