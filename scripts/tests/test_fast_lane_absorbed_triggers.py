#!/usr/bin/env python3
"""L'absorption retire le declencheur `pull_request` du workflow d'origine.

**Le probleme.** La voie rapide REMPLACE le workflow qu'elle absorbe, elle ne
s'y ajoute pas : le registre (`scripts/ci/fast_lane_registry.d/`) porte la
garde, et le workflow d'origine perd son declencheur `pull_request`. Si le
workflow le garde, le check-run est emis **deux fois** -- une fois par le
workflow, une fois par la voie rapide -- sous le meme nom (le garde est
nomme a l'octet pres, c'est la cle du portail). Le second verdict ecrase le
premier : celui de la voie rapide, mesure dans le checkout partage, peut
differer de celui du workflow (autre base, autre etat de l'arbre).

Ce temoin est **falsifiable** : remettre un declencheur `pull_request` sur le
workflow d'une garde absorbee le fait echouer. Il porte sur TOUTES les gardes
absorbees (pas une enumeration en dur) : le contrat est celui de l'absorption,
pas celui d'une tranche.

Les gardes **natives** (`source = FAST_LANE_NATIVE`) n'ont pas de workflow
d'origine : elles sont exemptes par construction.
"""
from __future__ import annotations

import sys
from pathlib import Path

import pytest

RACINE = Path(__file__).resolve().parents[2]
CI_DIR = RACINE / "scripts" / "ci"
if str(CI_DIR) not in sys.path:
    sys.path.insert(0, str(CI_DIR))

import fast_lane_registry as reg  # noqa: E402

try:
    import yaml  # noqa: PLC0415
except ImportError:
    yaml = None  # type: ignore[assignment]


def _declencheurs(workflow: dict) -> dict:
    on = workflow.get("on")
    if on is None:
        on = workflow.get(True)  # `on:` est le booleen `True` en YAML 1.1
    return on if isinstance(on, dict) else {}


def _gardes_absorbes() -> list:
    gardes = []
    for groupe in reg._REQUIRED_GROUPS:
        for garde in getattr(reg, groupe):
            if garde.source == reg.FAST_LANE_NATIVE:
                continue
            if garde.source and not garde.absorbed:
                continue
            gardes.append(garde)
    return gardes


@pytest.mark.skipif(yaml is None, reason="PyYAML absent : le test est inexecutable ici")
def test_aucun_workflow_absorbe_ne_garde_de_declencheur_pull_request() -> None:
    """Une garde absorbee et un workflow qui reagit encore a une PR = deux
    verdicts pour le meme check-run ; le second ecrase le premier."""
    fautifs = []
    for garde in _gardes_absorbes():
        fichier = RACINE / ".github" / "workflows" / str(garde.source)
        if not fichier.is_file():
            continue
        document = yaml.safe_load(fichier.read_text(encoding="utf-8"))  # type: ignore[union-attr]
        if not isinstance(document, dict):
            continue
        declencheurs = _declencheurs(document)
        if "pull_request" in declencheurs:
            fautifs.append((garde.name, garde.source))
    assert not fautifs, (
        "workflow(s) absorbe(s) qui repondent encore a une PR : %r" % (fautifs,)
    )


def test_les_advisories_de_label_de_la_tranche_64_sont_des_instruments():
    """Positif de la tranche 64 : les trois gardes absorbees sont des
    instruments REELS, auto-couverts, et le workflow qui les portait ne
    repond plus a une PR.

    Le contrat de l'absorption tient en trois points, verifiables sans git :
    - l'`argv` de chaque garde appelle un script qui EXISTE dans le depot
      (une faute de frappe dans le chemin se verrait ici, pas en CI) ;
    - le `paths` de la garde couvre son PROPRE workflow (auto-couverture :
      une PR qui touche le workflow rejoue le garde) et son organe ;
    - le workflow d'origine ne repond plus a une PR (le verdict unique).

    Ce temoin est falsifiable : un `argv` pointant un script absent, un
    `paths` sans auto-couverture, ou un `pull_request` remis dans le
    workflow le font echouer.
    """
    gardes = list(getattr(reg, "TRANCHE64", []))
    assert gardes, "TRANCHE64 vide : la tranche ne serait pas portee"
    fautifs = []
    for garde in gardes:
        workflow = RACINE / ".github" / "workflows" / str(garde.source)
        assert workflow.is_file(), garde.source
        auto = ".github/workflows/%s" % garde.source
        if auto not in garde.paths:
            fautifs.append((garde.name, "auto-couverture absente"))
        # L'argv appelle un script du depot (le premier argument non-option).
        scripts = [tok for tok in garde.argv if tok.endswith(".py")]
        for script in scripts:
            if not (RACINE / script).is_file():
                fautifs.append((garde.name, "organe absent : %s" % script))
        if not scripts:
            fautifs.append((garde.name, "argv sans script"))
    assert not fautifs, fautifs


def test_l_ancre_du_delta_des_liens_est_la_tete_de_la_pr():
    """La tete comparee est la tete de la PR, jamais `HEAD`.

    Le job hote extrait la REF DE FUSION : sur cette ref, `HEAD` contient
    aussi ce que `main` a recu depuis la naissance de la branche, et ces
    carnets-la seraient comptes CONTRE LA PR. La forme canonique est celle
    de `tranche61.yaml` : `{merge_base}` et `{head_sha}`.
    """
    gardes = list(getattr(reg, "TRANCHE64", []))
    cibles = [g for g in gardes
              if "check_notebook_link_render.py" in " ".join(g.argv)]
    assert cibles, "la garde des liens de README n'est pas dans TRANCHE64"
    for garde in cibles:
        assert "--compare-head" in garde.argv, garde.argv
        i = garde.argv.index("--compare-head")
        assert garde.argv[i + 1] == "{head_sha}", garde.argv
        assert "--compare-base" in garde.argv, garde.argv
        j = garde.argv.index("--compare-base")
        assert garde.argv[j + 1] == "{merge_base}", garde.argv
        assert "HEAD" not in garde.argv, garde.argv


def test_le_delta_des_liens_ignore_l_avancee_de_main(tmp_path, monkeypatch):
    """Fonctiel : avec une base qui a avance, la PR n'est pas chargee.

    Trois etats du meme depot miniature :
      - A (base)   : `Serie/README.md` porte un lien CASSE ;
      - B (tete PR): la PR repare ce lien ;
      - C (main)   : `main` ajoute un lien casse dans un AUTRE README ;
      - M (fusion) : la ref de fusion, ou `HEAD` contient A+B+C.

    Sur l'ancre `{merge_base}` = A, la tete `{head_sha}` = B ne voit que
    l'apport de la PR (0 lien casse). La meme base avec la tete `HEAD` de
    la ref de fusion (M) voit l'avance de `main` (1 lien casse) et le
    compte CONTRE LA PR.
    """
    import subprocess

    sys.path.insert(0, str(RACINE / "scripts" / "notebook_tools"))
    import check_notebook_link_render as liens

    repo = tmp_path / "repo"
    (repo / "MyIA.AI.Notebooks" / "Serie").mkdir(parents=True)
    (repo / "MyIA.AI.Notebooks" / "Autre").mkdir(parents=True)

    def git(*args: str) -> str:
        return subprocess.run(["git", "-C", str(repo), *args],
                              capture_output=True, text=True,
                              encoding="utf-8", check=True).stdout.strip()

    git("init", "-b", "main")
    git("config", "user.email", "temoin@exemple.test")
    git("config", "user.name", "temoin")
    git("config", "commit.gpgsign", "false")
    # L'organe lance `git` dans le repertoire courant : le temoin s'y place.
    monkeypatch.chdir(repo)

    # A : la base, un lien casse (l'organe ne compte que les liens .ipynb).
    (repo / "MyIA.AI.Notebooks" / "Serie" / "README.md").write_text(
        "# Serie\n\n[casse](absent.ipynb)\n", encoding="utf-8")
    git("add", "-A")
    git("commit", "-m", "A")
    base = git("rev-parse", "HEAD")

    # B : la tete de la PR, le lien est repare.
    git("checkout", "-b", "pr")
    (repo / "MyIA.AI.Notebooks" / "Serie" / "present.ipynb").write_text(
        "{}\n", encoding="utf-8")
    (repo / "MyIA.AI.Notebooks" / "Serie" / "README.md").write_text(
        "# Serie\n\n[repare](present.ipynb)\n", encoding="utf-8")
    git("add", "-A")
    git("commit", "-m", "B")
    tete_pr = git("rev-parse", "HEAD")

    # C : l'avance de main, un lien casse dans un AUTRE README.
    git("checkout", "main")
    (repo / "MyIA.AI.Notebooks" / "Autre" / "README.md").write_text(
        "# Autre\n\n[casse](absent.ipynb)\n", encoding="utf-8")
    git("add", "-A")
    git("commit", "-m", "C")

    # M : la ref de fusion -- ce que le job hote extrait.
    git("merge", "--no-ff", "-m", "M", "pr")
    fusion = git("rev-parse", "HEAD")

    sur_pr = liens.compare_revisions(base, tete_pr)
    sur_fusion = liens.compare_revisions(base, fusion)
    assert sur_pr["head_manque"] == 0, sur_pr
    assert sur_fusion["head_manque"] == 1, sur_fusion
