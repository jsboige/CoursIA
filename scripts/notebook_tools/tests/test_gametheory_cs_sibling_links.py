"""Le CLI compare les liens du Markdown décodé entre deux révisions Git."""
import json
import shutil
import subprocess
import sys
from pathlib import Path

import pytest


SCRIPT = Path(__file__).resolve().parents[1] / "check_gametheory_cs_sibling_links.py"
SERIE = Path("MyIA.AI.Notebooks/GameTheory")
CARNET = "GameTheory-01-Lecture-CSharp.ipynb"
CIBLE = "GameTheory-02-Mesure-Python.ipynb"


def _git(depot, *args):
    return subprocess.run(
        ["git", *args], cwd=depot, text=True, encoding="utf-8", errors="replace",
        capture_output=True, check=True,
    ).stdout.strip()


def _ecrire(depot, nom, source, *, compact=False, metadata=None):
    cellule = {"cell_type": "markdown", "metadata": metadata or {}, "source": source}
    carnet = {"cells": [cellule], "metadata": {}, "nbformat": 4, "nbformat_minor": 4}
    contenu = (json.dumps(carnet, separators=(",", ":")) if compact
               else json.dumps(carnet, ensure_ascii=False, indent=2))
    chemin = depot / SERIE / nom
    chemin.parent.mkdir(parents=True, exist_ok=True)
    chemin.write_text(contenu, encoding="utf-8")


def _commit(depot, message):
    _git(depot, "add", str(SERIE))
    _git(depot, "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
         "-c", "commit.gpgsign=false", "commit", "-qm", message)
    return _git(depot, "rev-parse", "HEAD")


def _cli(depot, *args, code=0):
    commande = depot / "scripts/notebook_tools" / SCRIPT.name
    resultat = subprocess.run(
        [sys.executable, str(commande), *args], cwd=depot, capture_output=True, text=True,
        encoding="utf-8", errors="replace",
    )
    assert resultat.returncode == code, (resultat.stdout, resultat.stderr)
    return resultat.stdout


@pytest.fixture
def depot(tmp_path):
    _git(tmp_path, "init", "-q")
    outils = tmp_path / "scripts/notebook_tools"
    outils.mkdir(parents=True)
    shutil.copyfile(SCRIPT, outils / SCRIPT.name)
    (tmp_path / "scripts/tests").mkdir()
    _ecrire(tmp_path, CIBLE, "Mesure")
    _ecrire(tmp_path, CIBLE.replace("-Python.", "-CSharp."), "Mesure")
    return tmp_path


@pytest.mark.parametrize(
    ("source_tableau", "metadata"),
    [(False, {}), (True, {"version": "1"})],
    ids=["chaine", "tableau-metadonnee-version"],
)
@pytest.mark.parametrize("depuis_compact", [False, True], ids=["vers-compact", "vers-indente"])
def test_format_json_et_metadonnees_sont_sans_effet(depot, source_tableau, metadata, depuis_compact):
    libelle = 'Détail de la "mesure"'
    lien = f"[{libelle}]({CIBLE})"
    source = [lien] if source_tableau else lien
    _ecrire(depot, CARNET, source, metadata=metadata)
    indente = _commit(depot, "indenté")
    _ecrire(depot, CARNET, source, compact=True, metadata=metadata)
    compact = _commit(depot, "compact")
    # Le ref doit rester la seule autorité, même avec un carnet de travail vide.
    _ecrire(depot, CARNET, "")

    avant, apres = (compact, indente) if depuis_compact else (indente, compact)
    _cli(depot, "--ref", avant, "--baseline")
    diagnostic = _cli(depot, "--ref", apres, "--check")
    assert "1 connus, 0 resolu(s)" in diagnostic
    rapport = json.loads(_cli(depot, "--ref", apres, "--json", code=1))
    assert [(f["notebook"], f["target"], f["label"]) for f in rapport["findings"]] == [
        ((SERIE / CARNET).as_posix(), (SERIE / CIBLE).as_posix(), libelle)
    ]


def test_un_nouveau_libelle_bloque_et_sa_disparition_est_resolue(depot):
    ancien = f"[règle]({CIBLE})"
    nouveau = f"[exemple]({CIBLE})"
    _ecrire(depot, CARNET, [ancien])
    base = _commit(depot, "un lien")
    _ecrire(depot, CARNET, [ancien + "\n", nouveau + "\n", nouveau])
    tete = _commit(depot, "nouveau libellé répété")
    _cli(depot, "--ref", base, "--baseline")
    diagnostic = _cli(depot, "--ref", tete, "--check", code=1)
    assert "1 NEW finding" in diagnostic and "«exemple»" in diagnostic
    _cli(depot, "--ref", tete, "--baseline")
    assert "1 connus, 1 resolu(s)" in _cli(depot, "--ref", base, "--check")


def test_liens_hors_perimetre_et_metadonnees_sont_exclus(depot):
    propre = CARNET.replace("-CSharp.", "-Python.")
    _ecrire(depot, propre, "")
    sans_jumeau = "GameTheory-03-Seul-Python.ipynb"
    _ecrire(depot, sans_jumeau, "")
    source = [
        f"[Version Python]({CIBLE})\n", f"[propre jumeau]({propre})\n",
        f"[sans jumeau]({sans_jumeau})\n", f"[autre dossier](GameTheory-archive/{CIBLE})",
    ]
    _ecrire(depot, CARNET, source, metadata={"note": f"[trace]({CIBLE})"})
    ref = _commit(depot, "exclusions")
    rapport = json.loads(_cli(depot, "--ref", ref, "--json"))
    assert rapport["findings"] == []
    assert rapport["stats"]["occurrences"] == 4
    assert rapport["stats"]["dropped"] == {
        "version_label": 1, "own_twin": 1, "no_csharp_twin": 1, "target_not_same_folder": 1,
    }


def test_le_perimetre_est_mesure_sur_la_ref_mesuree_pas_sur_le_head_du_checkout(depot):
    """Le checkout de CI materialise le commit de MERGE : le diff du perimetre
    doit venir de la ref mesuree (tete de la PR), jamais du HEAD du checkout.

    Scenario (#32095) : la PR ne touche pas le carnet du finding ; c'est
    `main` qui l'a change depuis la base. Le diff du commit de merge inclut
    ce changement de `main` et impute a la PR un finding qu'elle ne porte pas.
    """
    # 1. Le carnet existe, sans lien : la baseline ne contient aucun finding.
    _ecrire(depot, CARNET, "mesure")
    amorce = _commit(depot, "carnet sans lien")
    _cli(depot, "--ref", amorce, "--baseline")

    # 2. Le lien entre dans l'etat de la base : le finding existe des la base.
    _ecrire(depot, CARNET, f"[regle]({CIBLE})")
    base = _commit(depot, "lien")

    # 3. La PR ne touche pas le carnet du finding ; elle change un autre carnet.
    _git(depot, "checkout", "-b", "pr", base)
    autre = "GameTheory-16-Autre-CSharp.ipynb"
    _ecrire(depot, autre, "autre")
    tete_pr = _commit(depot, "PR : autre carnet")

    # 4. `main` avance en parallele : le carnet du finding change hors PR.
    _git(depot, "checkout", "-b", "avance-main", base)
    _ecrire(depot, CARNET, f"[regle]({CIBLE})\n[autre regle]({CIBLE})")
    _commit(depot, "main avance")

    # 5. Le checkout de CI : la PR est fusionnee, HEAD est le commit de merge.
    _git(depot, "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
         "-c", "commit.gpgsign=false", "merge", "--no-ff", "-m", "merge PR", "pr")

    # Le finding est NEW (absent de la baseline) mais HORS perimetre de la PR :
    # il ne doit pas bloquer. Avant le correctif, le diff du commit de merge
    # l'impliquait et la porte rendait un rouge sur un contenu non porte.
    diagnostic = _cli(depot, "--ref", tete_pr, "--check", "--diff-base", base)
    assert "WARN: 1 NEW finding(s)" in diagnostic and "«regle»" in diagnostic
    assert "0 NEW finding" in diagnostic

    # Non-regression : quand la PR touche bien le carnet, le finding bloque.
    _cli(depot, "--ref", tete_pr, "--check", "--diff-base", amorce, code=1)


def test_modifier_la_cible_python_n_impute_pas_une_dette_deja_sur_la_base(depot):
    """Le baseline ignore un lien entre sur `main` apres sa capture. Une PR qui
    ne touche que le jumeau Python vise ne l'a pas introduit : avertissement.
    La meme PR reste bloquee des qu'elle ajoute elle-meme un lien de la classe.
    """
    _ecrire(depot, CARNET, "mesure")
    _cli(depot, "--ref", _commit(depot, "carnet sans lien"), "--baseline")
    _ecrire(depot, CARNET, f"[regle]({CIBLE})")
    base = _commit(depot, "lien entre sur main apres la capture")

    _ecrire(depot, CIBLE, "Mesure, relue")
    tete = _commit(depot, "PR : seul le jumeau Python change")
    diagnostic = _cli(depot, "--ref", tete, "--check", "--diff-base", base)
    assert "WARN: 1 NEW finding(s)" in diagnostic and "«regle»" in diagnostic

    _ecrire(depot, CARNET, f"[regle]({CIBLE}) et [exemple]({CIBLE})")
    fautive = _commit(depot, "PR : un lien de plus")
    diagnostic = _cli(depot, "--ref", fautive, "--check", "--diff-base", base, code=1)
    assert "FAIL: 1 NEW finding(s)" in diagnostic
    assert "«exemple»" in diagnostic.split("FAIL:")[1]
    assert "«regle»" not in diagnostic.split("FAIL:")[1]


def test_creer_le_jumeau_csharp_impute_les_liens_qu_il_rend_fautifs(depot):
    """Livrer un jumeau C# rend fautifs les liens qui visaient le Python faute
    de mieux. Ces findings naissent avec la PR : ils restent les siens quand elle
    touche aussi le carnet qui les porte."""
    seul = "GameTheory-03-Seul-Python.ipynb"
    _ecrire(depot, seul, "seul")
    _ecrire(depot, CARNET, f"[seul]({seul})")
    base = _commit(depot, "cible sans jumeau C#")
    _cli(depot, "--ref", base, "--baseline")
    _ecrire(depot, seul.replace("-Python.", "-CSharp."), "jumeau")
    _ecrire(depot, CARNET, f"suite [seul]({seul})")
    tete = _commit(depot, "PR : le jumeau C# arrive")
    diagnostic = _cli(depot, "--ref", tete, "--check", "--diff-base", base, code=1)
    assert "FAIL: 1 NEW finding(s)" in diagnostic


def _fusion(depot, autre, message):
    _git(depot, "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
         "-c", "commit.gpgsign=false", "merge", "--no-ff", "-qm", message, autre)
    return _git(depot, "rev-parse", "HEAD")


def test_sans_ancetre_commun_aucun_lien_n_est_excuse(depot):
    """Deux refs lisibles sans ancetre commun portent le meme lien, absent du
    baseline. Rien ne dit que la PR en a herite : il lui reste impute."""
    _ecrire(depot, CARNET, "mesure")
    _cli(depot, "--ref", _commit(depot, "carnet sans lien"), "--baseline")
    _ecrire(depot, CARNET, f"[regle]({CIBLE})")
    base = _commit(depot, "lien sur la base")

    _git(depot, "checkout", "-q", "--orphan", "pr")
    tete = _commit(depot, "meme arbre, sans ancetre commun")
    diagnostic = _cli(depot, "--ref", tete, "--check", "--diff-base", base, code=1)
    assert "FAIL: 1 NEW finding(s)" in diagnostic and "«regle»" in diagnostic


def test_un_historique_croise_n_excuse_aucun_lien(depot):
    """`main` et la PR se sont fusionnees l'une l'autre : deux bases de fusion,
    dont une seule porte le lien. Le verdict ne depend pas de celle que git
    rendrait en premier."""
    _ecrire(depot, CARNET, "mesure")
    amorce = _commit(depot, "carnet sans lien")
    _cli(depot, "--ref", amorce, "--baseline")

    _git(depot, "checkout", "-q", "-b", "tronc")
    _ecrire(depot, CARNET, f"[regle]({CIBLE})")
    lien = _commit(depot, "tronc : lien")
    _git(depot, "checkout", "-q", "-b", "pr", amorce)
    _ecrire(depot, "GameTheory-16-Autre-CSharp.ipynb", "autre")
    autre = _commit(depot, "PR : autre carnet")
    _fusion(depot, lien, "tronc dans PR")
    _ecrire(depot, CIBLE, "Mesure, relue")
    tete = _commit(depot, "PR : le jumeau Python vise change")
    _git(depot, "checkout", "-q", "tronc")
    base = _fusion(depot, autre, "PR dans tronc")
    assert len(_git(depot, "merge-base", "--all", base, tete).split()) == 2

    diagnostic = _cli(depot, "--ref", tete, "--check", "--diff-base", base, code=1)
    assert "FAIL: 1 NEW finding(s)" in diagnostic and "«regle»" in diagnostic
