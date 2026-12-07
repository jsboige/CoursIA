#!/usr/bin/env python3
"""Tests pour check_pyodide_census_fresh.py — issue #27617.

Les tests sont hermetiques : un faux depot (generateur factice) remplace le
depot reel, donc aucun acces reseau et aucune dependance a l'etat de l'arbre.
Le cas le plus important est le **controle positif** : un census deliberement
perime doit rendre l'organe ROUGE.

Depuis #28841 tranche 2, l'organe a deux modes, et les deux sont testes ici :

* le mode par defaut reste **fail-closed** — c'est la post-condition que le
  cron (`derived-pages-cron.yml`) interroge sur l'arbre regenere avant de
  pousser ;
* le mode `--advisory` **nomme** la derive (annotation `::notice`, proprietaire
  nomme) et sort toujours 0 : le detecteur ne peut pas rougir la PR, puisque
  le census appartient au bot.
"""
from __future__ import annotations

import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))

from check_pyodide_census_fresh import (  # noqa: E402
    comparer,
    main,
    notices,
    verifier,
)

GENERATEUR_FACTICE = '''\
#!/usr/bin/env python3
"""Generateur factice : ecrit un contenu derive de l'argument --sortie."""
import argparse
import sys

parser = argparse.ArgumentParser()
parser.add_argument("--format")
parser.add_argument("--out")
parser.add_argument("--refus-out")
parser.add_argument("--pyodide-lock")
parser.add_argument("--wheel-cache")
args = parser.parse_args()

if {echec!r}:
    sys.exit(3)

with open(args.out, "w", encoding="utf-8", newline="\\n") as fh:
    fh.write("# census factice\\n\\nCensus : **1** carnet.\\n")
with open(args.refus_out, "w", encoding="utf-8", newline="\\n") as fh:
    fh.write("chemin\\tserie\\n")
'''


def _faux_depot(tmp_path: Path, contenu_rapport: str = "# census factice\n\nCensus : **1** carnet.\n",
                contenu_refus: str = "chemin\tserie\n", echec: bool = False) -> Path:
    """Construit un depot minimal contenant un generateur factice."""
    repo = tmp_path / "depot"
    generateur = repo / "scripts" / "notebook_tools" / "pyodide_eligibility.py"
    generateur.parent.mkdir(parents=True, exist_ok=True)
    source = GENERATEUR_FACTICE.format(echec=echec)
    generateur.write_text(source, encoding="utf-8")

    docs = repo / "docs" / "reference"
    docs.mkdir(parents=True, exist_ok=True)
    (docs / "pyodide-eligibilite.md").write_text(contenu_rapport, encoding="utf-8")
    (docs / "pyodide-refus.tsv").write_text(contenu_refus, encoding="utf-8")
    (docs / "pyodide-lock.json").write_text("{}", encoding="utf-8")
    (docs / "pyodide-wheel-cache.json").write_text("{}", encoding="utf-8")
    return repo


def test_census_a_jour_rend_vert(tmp_path):
    repo = _faux_depot(tmp_path)
    verdict = verifier(repo)
    assert verdict["ok"] is True
    assert verdict["ecarts"] == []
    assert verdict["regeneration_rc"] == 0


def test_census_perime_rend_rouge(tmp_path):
    """Controle positif : un census stale doit faire echouer l'organe."""
    repo = _faux_depot(tmp_path, contenu_rapport="# census factice\n\nCensus : **999** carnets.\n")
    verdict = verifier(repo)
    assert verdict["ok"] is False
    assert verdict["ecarts"], "un ecart doit etre rapporte"
    assert any("pyodide-eligibilite.md" in ligne for ligne in verdict["ecarts"])


def test_fichier_manquant_rend_rouge(tmp_path):
    repo = _faux_depot(tmp_path)
    (repo / "docs" / "reference" / "pyodide-refus.tsv").unlink()
    verdict = verifier(repo)
    assert verdict["ok"] is False
    assert any("fichier manquant" in ligne for ligne in verdict["ecarts"])


def test_generateur_en_echec_rend_rouge(tmp_path):
    repo = _faux_depot(tmp_path, echec=True)
    verdict = verifier(repo)
    assert verdict["ok"] is False
    assert any("rendu 3" in ligne for ligne in verdict["ecarts"])


def test_comparer_signale_un_ecart_de_contenu(tmp_path):
    a = tmp_path / "a.md"
    b = tmp_path / "b.md"
    a.write_text("ligne 1\n", encoding="utf-8")
    b.write_text("ligne 1\n", encoding="utf-8")
    assert comparer(a, b) == []
    b.write_text("ligne 2\n", encoding="utf-8")
    ecarts = comparer(a, b)
    assert ecarts
    assert any("ligne 2" in ligne for ligne in ecarts)


# --- Mode advisory (#28841 tranche 2) -------------------------------------
#
# Le census appartient au bot de regeneration (`derived-pages-cron.yml`) : les
# PR de feature ne le regenerent plus. L'organe en mode `--advisory` donc
# NOMME la derive et sort toujours 0 ; il ne peut plus rougir la PR.
#
# Ces tests sont le temoin de ce changement : ils echouent si l'organe
# redevient bloquant, et ils prouvent que le mode fail-closed (celui que le
# cron interroge en post-condition) est intact.

VERDICT_PERIME = {"ok": False, "ecarts": ["ecart"], "regeneration_rc": 0, "sortie": ""}
VERDICT_A_JOUR = {"ok": True, "ecarts": [], "regeneration_rc": 0, "sortie": ""}


def test_aucune_notice_si_le_census_est_a_jour():
    assert notices(VERDICT_A_JOUR, None, []) == []


def test_notice_de_possession_quand_la_pr_ecrit_le_census():
    """Une PR qui ecrit les deux fichiers du census n'est pas la proprietaire."""
    liste = notices(
        VERDICT_PERIME,
        None,
        ["docs/reference/pyodide-eligibilite.md",
         "MyIA.AI.Notebooks/Search/Search-01.ipynb"],
    )
    assert len(liste) == 1
    titre, corps = liste[0]
    assert "pyodide-eligibilite.md" in corps
    assert "derived-pages-cron.yml" in corps, "le proprietaire doit etre nomme"
    assert "Retirez ces fichiers" in corps


def test_notice_de_derive_causee_renvoie_au_proprietaire():
    attribution = {"verdict": "causee", "bloquant": True,
                   "fichiers_entree": ["MyIA.AI.Notebooks/Search/Search-01.ipynb"]}
    liste = notices(VERDICT_PERIME, attribution,
                    ["MyIA.AI.Notebooks/Search/Search-01.ipynb"])
    assert len(liste) == 1
    titre, corps = liste[0]
    assert "entrees que cette PR touche" in corps
    assert "derived-pages-cron.yml" in corps
    assert "ne bloque pas la PR" in corps


def test_notice_de_derive_heritee_et_non_attribuable():
    heritee = {"verdict": "heritee", "bloquant": False, "fichiers_entree": []}
    liste = notices(VERDICT_PERIME, heritee, ["README.md"])
    assert "herite" in liste[0][1]
    non_attribuable = {"verdict": "non_attribuable", "bloquant": True,
                       "fichiers_entree": []}
    liste = notices(VERDICT_PERIME, non_attribuable, None)
    assert "n'a pas pu etre attribuee" in liste[0][1]


def test_notice_quand_la_regeneration_est_impossible():
    """Sans regeneration jouable, la derive n'est pas mesurable : on le dit."""
    verdict = {"ok": False, "ecarts": ["fichier manquant : ..."],
               "regeneration_rc": None, "sortie": ""}
    liste = notices(verdict, None, [])
    assert "regeneration impossible" in liste[0][0]
    verdict = {"ok": False, "ecarts": ["le generateur a rendu 3"],
               "regeneration_rc": 3, "sortie": ""}
    liste = notices(verdict, None, [])
    assert "rendu 3" in liste[0][1]


def test_le_mode_advisory_ne_rougit_pas_un_census_perime(tmp_path, monkeypatch, capsys):
    """Temoin du changement : le meme census rouge en mode normal sort 0 en advisory."""
    repo = _faux_depot(tmp_path, contenu_rapport="# census factice\n\nCensus : **999** carnets.\n")
    monkeypatch.setattr(sys, "argv",
                        ["check_pyodide_census_fresh.py", "--repo", str(repo),
                         "--advisory"])
    rc = main()
    sortie = capsys.readouterr().out
    assert rc == 0, "le mode advisory ne doit jamais rougir"
    assert "::notice" in sortie, "la derive doit etre nommee"
    assert "derived-pages-cron.yml" in sortie


def test_le_mode_normal_reste_fail_closed(tmp_path, monkeypatch):
    """Ce qui reste bloquant : la post-condition du cron."""
    repo = _faux_depot(tmp_path, contenu_rapport="# census factice\n\nCensus : **999** carnets.\n")
    monkeypatch.setattr(sys, "argv",
                        ["check_pyodide_census_fresh.py", "--repo", str(repo)])
    assert main() == 1, "sans --advisory, un census perime doit rester rouge"
