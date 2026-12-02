"""Le detecteur de carnets de `notebook-outputs-required.yml` voit les renommages.

Mesure fondatrice : #29283 (renommage TV-2c, le suffixe de noyau part avec le
fichier). Un carnet renomme **et** modifie par la meme PR sort du `git diff` en
`R<score>`, pas en `M` ; un filtre `--diff-filter=ACM` l'ecarte donc d'office, et
la verification des sorties ne le voit jamais. La porte voisine
(`notebook-execution-required.yml`) a ete corrigee par #29423 ; ce fichier-ci
porte le meme filtre a la ligne du diff PR et se corrige de la meme facon.

Ces temoins lisent le TEXTE du workflow, comme ceux de #29423 : la logique vit
dans un bloc `run:` de YAML, il n'y a pas de fonction Python a appeler. Le
controle negatif rejoue les memes predicats sur une copie ou le filtre ancien a
ete reinjecte — un predicat incapable de rougir ne prouve rien.
"""

from __future__ import annotations

from pathlib import Path

WORKFLOW = (
    Path(__file__).resolve().parents[3]
    / ".github"
    / "workflows"
    / "notebook-outputs-required.yml"
)

OLD_FILTER = "--diff-filter=ACM"


def _workflow_text() -> str:
    return WORKFLOW.read_text(encoding="utf-8")


def _filters_read_renames(workflow: str) -> list[str]:
    """Predicats de la correction, rendus sous forme de liste de motifs absents."""
    missing: list[str] = []
    if OLD_FILTER in workflow:
        missing.append("le filtre ancien %s est encore la" % OLD_FILTER)
    if "--find-renames --name-status" not in workflow:
        missing.append("--find-renames --name-status absent")
    if "$1 !~ /^R100$/" not in workflow:
        missing.append("le renommage pur (R100) n'est pas ecarte (#24068)")
    return missing


def test_le_detecteur_de_carnets_lit_les_renommages() -> None:
    """Aucun predicat manquant sur le workflow du depot."""
    assert _filters_read_renames(_workflow_text()) == []


def test_le_controle_negatif_rougit_sur_le_filtre_ancien() -> None:
    """Reinjecter le filtre ancien fait echouer les memes predicats."""
    current = _workflow_text()
    mutated = current.replace(
        "git -c core.quotePath=false diff --find-renames --name-status",
        "git diff --name-only --diff-filter=ACM",
    )
    assert mutated != current, "la mutation n'a rien change : le motif a disparu"
    assert _filters_read_renames(mutated) != []


def test_la_plage_de_comparaison_reste_les_trois_points() -> None:
    """Cette porte compare `base...HEAD` : la correction ne doit pas le changer."""
    workflow = _workflow_text()
    assert "origin/${{ github.base_ref }}...HEAD -- 'MyIA.AI.Notebooks/**/*.ipynb'" in workflow
