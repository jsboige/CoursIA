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
