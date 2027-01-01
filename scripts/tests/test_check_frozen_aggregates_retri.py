"""L'exception du retri de la garde des agregats geles (#35531).

Une baseline desordonnee sur ``main`` doit pouvoir etre remise dans l'ordre par
une PR, et rien d'autre ne passe sous ce pretexte.
"""
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ci"))
import check_frozen_aggregates as w  # noqa: E402

BASELINE = "scripts/notebook_tools/pedagogy_density_baseline.json"
DESORDRE = '{"count": 2, "notebooks": {"b.ipynb": 2.0, "a.ipynb": 1.0}}'


def _commit(repo: Path, contenu: str, message: str) -> None:
    agg = repo / BASELINE
    agg.parent.mkdir(parents=True, exist_ok=True)
    agg.write_text(contenu, encoding="utf-8")
    for args in (["add", "-A"], ["-c", "user.name=temoin", "-c", "user.email=temoin@test",
                                 "commit", "-q", "-m", message]):
        subprocess.run(["git", "-C", str(repo), *args], check=True, capture_output=True)


@pytest.mark.parametrize("tete, attendu", [
    ('{"count": 2, "notebooks": {"a.ipynb": 1.0, "b.ipynb": 2.0}}', w.EXIT_CLEAN),
    ('{"count": 2, "notebooks": {"a.ipynb": 1.5, "b.ipynb": 2.0}}', w.EXIT_FROZEN_WRITE),
    ('{"count": 2, "notebooks": {"a.ipynb": 1.0, "b.ipynb": 2.0, "c.ipynb": 3.0}}',
     w.EXIT_FROZEN_WRITE),
    ('{"count": 2, "notebooks": {"a.ipynb": 1.0, "a.ipynb": 1.0, "b.ipynb": 2.0}}',
     w.EXIT_FROZEN_WRITE),
    ('{"notebooks": {"b.ipynb": 2.0, "a.ipynb": 1.0}, "count": 2}', w.EXIT_FROZEN_WRITE),
], ids=["retri-pur", "valeur-changee", "entree-ajoutee", "cle-repetee", "encore-desordonne"])
def test_seul_le_retri_sans_changement_de_contenu_est_excuse(tmp_path, tete, attendu):
    """Le retri pur est vert ; les quatre ecritures voisines restent rouges."""
    subprocess.run(["git", "init", "-q", "-b", "main", str(tmp_path)], check=True)
    _commit(tmp_path, DESORDRE, "baseline desordonnee sur main")
    subprocess.run(["git", "-C", str(tmp_path), "checkout", "-q", "-b", "pr"], check=True)
    _commit(tmp_path, tete, "pr")
    text, rc = w.verdict("main", "pr", tmp_path)
    assert rc == attendu, text
