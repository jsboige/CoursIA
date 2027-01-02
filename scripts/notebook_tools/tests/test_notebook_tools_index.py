"""Tests du generateur de l'index des outils de `scripts/notebook_tools` (#35660).

La page `docs/reference/notebook-tools-index.md` est une page derivee : elle doit
couvrir 100 % des outils de premier niveau et ne doit JAMAIS perdre une ligne.
Le temoin central de cette suite est le **controle negatif** : un outil sans
docstring apparait dans la page avec la mention `(pas de docstring)` -- il ne
disparait pas. Un index qui efface silencieusement un outil sans description
serait pire que pas d'index.

Les tests sont joues sur un ARBRE DE FIXTURE (arborescence temporaire) : aucun
etat du depot n'est lu ni ecrit. Le dernier test mesure la couverture reelle
sur l'arbre du depot (lecture seule).
"""

from __future__ import annotations

import sys
from pathlib import Path

TOOLS_DIR = Path(__file__).resolve().parent.parent
REPO_ROOT = Path(__file__).resolve().parents[3]

if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import notebook_tools_index as nti  # noqa: E402


def _build_tree(root: Path) -> Path:
    """Arbre de fixture : deux outils (un avec docstring, un sans), un cache."""
    tools = root / nti.TOOLS_DIR
    tools.mkdir(parents=True)
    (root / "docs" / "reference").mkdir(parents=True)
    (tools / "avec_doc.py").write_text(
        '"""Role de l outil avec docstring."""\n\n\ndef run() -> int:\n    return 0\n',
        encoding="utf-8",
    )
    (tools / "sans_doc.py").write_text("def run() -> int:\n    return 0\n", encoding="utf-8")
    (tools / "_cache.py").write_text('"""Ignore : nom prefixe par un tiret bas."""\n', encoding="utf-8")
    return tools


# ---------------------------------------------------------------------------
# 1. Controle negatif -- l'outil sans docstring n'est pas perdu
# ---------------------------------------------------------------------------
def test_sans_docstring_apparait_et_nest_pas_perdu(tmp_path: Path) -> None:
    tools = _build_tree(tmp_path)
    page, stats = nti.render(tmp_path)

    assert "sans_doc.py" in page, "un outil sans docstring doit apparaitre dans la page"
    assert nti.NO_DOCSTRING in page, "il doit etre signale, pas rendu vide"
    assert stats["sans_docstring"] == 1
    # Le controle negatif a un faux positif : le fichier cache ne doit pas compter.
    assert stats["outils"] == 2
    assert "_cache.py" not in page


# ---------------------------------------------------------------------------
# 2. Le role vient de la docstring, verbatim
# ---------------------------------------------------------------------------
def test_role_est_la_premiere_ligne_de_la_docstring(tmp_path: Path) -> None:
    _build_tree(tmp_path)
    page, _ = nti.render(tmp_path)
    assert "Role de l outil avec docstring." in page


# ---------------------------------------------------------------------------
# 3. La reference CI est trouvee, et son absence est ecrite
# ---------------------------------------------------------------------------
def test_reference_ci_nommee_et_absence_explicite(tmp_path: Path) -> None:
    _build_tree(tmp_path)
    workflows = tmp_path / ".github" / "workflows"
    workflows.mkdir(parents=True)
    (workflows / "garde.yml").write_text(
        "steps:\n  - run: python scripts/notebook_tools/avec_doc.py\n",
        encoding="utf-8",
    )
    page, stats = nti.render(tmp_path)

    assert "garde.yml" in page, "le fichier de CI qui cite l outil doit etre nomme"
    assert stats["cites_par_ci"] == 1
    # L'outil sans citation CI porte la mention explicite.
    assert nti.NO_CALLER in page


# ---------------------------------------------------------------------------
# 3 bis. Une mention dans un commentaire est une CITATION, pas un cablage
#        effectif -- la colonne le dit et la page le note (relecture #35685)
# ---------------------------------------------------------------------------
def test_mention_dans_un_commentaire_est_comptee_comme_citation(tmp_path: Path) -> None:
    _build_tree(tmp_path)
    workflows = tmp_path / ".github" / "workflows"
    workflows.mkdir(parents=True)
    (workflows / "garde.yml").write_text(
        "# avec_doc.py mentioned only in a comment\n",
        encoding="utf-8",
    )
    page, stats = nti.render(tmp_path)

    assert stats["cites_par_ci"] == 1, "une mention dans un commentaire compte"
    assert "| Cité par (CI) |" in page, "la colonne est renommee"
    assert "Appelé par (CI)" not in page, "l ancien nom promis un cablage effectif"
    assert "une mention dans un commentaire" in page, "la methode est ecrite"


# ---------------------------------------------------------------------------
# 4. Le mode --check distingue une page conforme d'une page perimee
# ---------------------------------------------------------------------------
def test_check_detecte_la_derive(tmp_path: Path) -> None:
    _build_tree(tmp_path)
    out = tmp_path / nti.DEFAULT_OUT
    out.parent.mkdir(parents=True, exist_ok=True)

    assert nti.main(["--root", str(tmp_path), "--out", str(out), "--write"]) == 0
    assert nti.main(["--root", str(tmp_path), "--out", str(out), "--check"]) == 0

    out.write_text("# page perimee\n", encoding="utf-8")
    assert nti.main(["--root", str(tmp_path), "--out", str(out), "--check"]) == 1


# ---------------------------------------------------------------------------
# 5. Un artefact de build local n'est PAS une citation de CI -- la page
#    derivee ne doit pas dependre de la machine qui l'a regeneree
# ---------------------------------------------------------------------------
def test_artefacts_locaux_ne_sont_pas_comptes_comme_citations(tmp_path: Path) -> None:
    _build_tree(tmp_path)
    ci = tmp_path / "scripts" / "ci"
    (ci / "__pycache__").mkdir(parents=True)
    (ci / "__pycache__" / "avec_doc.cpython-313.pyc").write_bytes(
        b"\x00\x00avec_doc.py\x00 artefact compile localement\x00"
    )
    page, stats = nti.render(tmp_path)

    assert "__pycache__" not in page, "un artefact local ne doit pas etre cite"
    assert ".pyc" not in page, "un artefact local ne doit pas apparaitre dans la page"
    assert stats["cites_par_ci"] == 0, "le .pyc local ne compte pas comme citation"


# ---------------------------------------------------------------------------
# 6. Couverture reelle -- 100 % des outils de premier niveau du depot
# ---------------------------------------------------------------------------
def test_couverture_reelle_de_l_arbre_du_depot() -> None:
    tools = nti.list_tools(REPO_ROOT)
    page, stats = nti.render(REPO_ROOT)

    assert stats["outils"] == len(tools)
    for tool in tools:
        assert f"`{tool.name}`" in page, f"{tool.name} est absent de la page"
