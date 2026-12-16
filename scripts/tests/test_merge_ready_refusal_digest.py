"""Tests du condense quotidien des refus de ``merge_ready`` (#32481).

Le journal de ``merge_ready`` est **local a la machine qui porte le harnais**
(202 463 686 octets au 2026-12-16) : le secretaire de la flotte ne le voit
pas. Cet organe en rend un **condense par motif**, qui est la matiere du
rapport quotidien.

Ce que ces tests verrouillent, et pourquoi :

- un **refus** est une ligne dont la PR n'a pas ete fusionnee et dont le
  verdict n'est pas ``unevaluated`` : ``unevaluated`` est un **arret de la
  passe** (budget de duree), pas un refus de la PR -- le melanger ferait
  dire qu'une PR a ete refusee alors qu'elle n'a pas ete vue ;
- une ligne **fusionnee** n'est pas un refus ;
- la **famille** d'un motif groupe les parametres (``sha=``, ``check=``,
  ``test=``) : compter les motifs bruts donnerait une famille par evenement
  et le condense ne dirait rien ;
- la fenetre est bornee : une ligne hors fenetre n'est pas comptee ;
- un journal **tourne** (archives + fichier courant) rend le meme condense
  qu'avant la rotation.

Aucun reseau, aucun journal reel : chaque test ecrit son propre JSONL dans
``tmp_path``.
"""

from __future__ import annotations

import importlib.util
import json
import sys
from datetime import datetime, timezone
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
COORD = HERE.parent / "coordination"
DIGEST_PATH = COORD / "merge_ready_refusal_digest.py"


def _charger(path: Path, nom: str):
    """Charge un module par chemin (les modules voisins ne sont pas des paquets)."""
    spec = importlib.util.spec_from_file_location(nom, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[nom] = module
    spec.loader.exec_module(module)
    return module


digest = _charger(DIGEST_PATH, "merge_ready_refusal_digest_under_test")

JOUR = "2026-12-15"
DEBUT = datetime(2026, 12, 15, 0, 0, 0, tzinfo=timezone.utc)
FIN = datetime(2026, 12, 16, 0, 0, 0, tzinfo=timezone.utc)


def ecrire_journal(path: Path, lignes: list[dict]) -> Path:
    """Ecrit un journal synthetique (une ligne JSON par element de ``lignes``)."""
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(
        "\n".join(json.dumps(entree, ensure_ascii=False) for entree in lignes) + "\n",
        encoding="utf-8",
    )
    return path


def ligne(ts: str, verdict: str, raison: str, **extra) -> dict:
    """Une ligne de journal synthetique."""
    charge = {"ts": ts, "pr": 1234, "verdict": verdict, "reason": raison}
    charge.update(extra)
    return charge


# --- la famille d'un motif -----------------------------------------------------


def test_la_famille_retire_les_parametres_du_motif():
    assert digest.famille("hold:main-red-sentinel sha=85aa check=x test=y") == (
        "hold:main-red-sentinel"
    )


def test_la_famille_garde_une_porte_de_scope_distincte():
    """Le chemin **est** l'information d'un refus de perimetre : il reste."""
    motif = "scope:.claude:.claude/rules/exemple.md"
    assert digest.famille(motif) == motif


def test_la_famille_d_un_motif_vide_est_nommee():
    assert digest.famille("") == "(sans motif)"


def test_une_meme_famille_regroupe_des_motifs_differents():
    """Deux main-red de sha differents : un seul motif au condense."""
    a = digest.famille("hold:main-red-sentinel sha=aaa check=c1 test=t1")
    b = digest.famille("hold:main-red-sentinel sha=bbb check=c2 test=t2")
    assert a == b


# --- ce qui compte comme refus -------------------------------------------------


def test_un_verdict_unevaluated_n_est_pas_un_refus(tmp_path):
    """La passe s'est arretee : la PR n'a pas ete vue, elle n'est pas refusee."""
    journal = ecrire_journal(
        tmp_path / "journal.jsonl",
        [ligne("2026-12-15T10:00:00Z", "unevaluated", "pass-budget-exceeded")],
    )
    condense = digest.condenser(journal, DEBUT, FIN)
    assert condense["refus"] == 0
    assert condense["lignes_lues"] == 1
    assert condense["verdicts"]["unevaluated"] == 1


def test_une_pr_fusionnee_n_est_pas_un_refus(tmp_path):
    journal = ecrire_journal(
        tmp_path / "journal.jsonl",
        [ligne("2026-12-15T10:00:00Z", "merged", "ok", merged=True)],
    )
    condense = digest.condenser(journal, DEBUT, FIN)
    assert condense["refus"] == 0
    assert condense["fusionnees"] == 1


def test_un_refus_est_compte_avec_sa_part(tmp_path):
    journal = ecrire_journal(
        tmp_path / "journal.jsonl",
        [
            ligne("2026-12-15T10:00:00Z", "skipped", "no-coordinator-approval"),
            ligne("2026-12-15T10:01:00Z", "skipped", "no-coordinator-approval"),
            ligne("2026-12-15T10:02:00Z", "skipped", "draft"),
        ],
    )
    condense = digest.condenser(journal, DEBUT, FIN)
    assert condense["refus"] == 3
    motifs = {m["motif"]: m for m in condense["motifs"]}
    assert motifs["no-coordinator-approval"]["refus"] == 2
    assert motifs["no-coordinator-approval"]["part_pct"] == pytest.approx(66.7, abs=0.1)
    assert motifs["draft"]["refus"] == 1


def test_une_ligne_hors_fenetre_n_est_pas_comptee(tmp_path):
    journal = ecrire_journal(
        tmp_path / "journal.jsonl",
        [
            ligne("2026-12-14T23:59:00Z", "skipped", "no-coordinator-approval"),
            ligne("2026-12-15T10:00:00Z", "skipped", "no-coordinator-approval"),
            ligne("2026-12-16T00:00:00Z", "skipped", "no-coordinator-approval"),
        ],
    )
    condense = digest.condenser(journal, DEBUT, FIN)
    assert condense["lignes_lues"] == 1
    assert condense["refus"] == 1


def test_une_ligne_illisible_est_ignoree_sans_faire_echouer(tmp_path):
    path = tmp_path / "journal.jsonl"
    path.write_text(
        "{pas du json}\n"
        + json.dumps(ligne("2026-12-15T10:00:00Z", "skipped", "draft"))
        + "\n",
        encoding="utf-8",
    )
    condense = digest.condenser(path, DEBUT, FIN)
    assert condense["lignes_lues"] == 1
    assert condense["refus"] == 1


# --- le rendu ------------------------------------------------------------------


def test_le_rendu_porte_le_compte_et_la_famille(tmp_path):
    journal = ecrire_journal(
        tmp_path / "journal.jsonl",
        [ligne("2026-12-15T10:00:00Z", "skipped", "hold:main-red-sentinel sha=a")],
    )
    texte = digest.rendre(digest.condenser(journal, DEBUT, FIN))
    assert "refus : 1" in texte
    assert "hold:main-red-sentinel" in texte
    assert "sha=a" not in texte


# --- le journal tourne (#32481) ------------------------------------------------


def test_un_journal_tourne_rend_le_meme_condense(tmp_path, monkeypatch):
    """Archives puis fichier courant : le condense ne change pas."""
    import gzip

    journal = tmp_path / "journal.jsonl"
    lignes = [
        ligne("2026-12-15T10:00:00Z", "skipped", "no-coordinator-approval"),
        ligne("2026-12-15T10:01:00Z", "skipped", "draft"),
    ]
    ecrire_journal(journal, lignes)

    avant = digest.condenser(journal, DEBUT, FIN)

    # rotation simulee : la premiere ligne part en archive, la seconde reste
    archive = tmp_path / "journal-20261216T000000Z.jsonl.gz"
    with gzip.open(archive, "wt", encoding="utf-8") as fh:
        fh.write(json.dumps(lignes[0], ensure_ascii=False) + "\n")
    journal.write_text(json.dumps(lignes[1], ensure_ascii=False) + "\n", encoding="utf-8")

    apres = digest.condenser(journal, DEBUT, FIN)
    assert apres["refus"] == avant["refus"] == 2
    assert apres["lignes_lues"] == avant["lignes_lues"] == 2
    assert [m["motif"] for m in apres["motifs"]] == [
        m["motif"] for m in avant["motifs"]
    ]


# --- la ligne de commande ------------------------------------------------------


def test_un_jour_invalide_rend_le_code_2(tmp_path, capsys):
    code = digest.main(["--journal", str(tmp_path / "journal.jsonl"), "--day", "15-12-2026"])
    assert code == 2


def test_un_journal_absent_rend_le_code_2(tmp_path, capsys):
    vide = tmp_path / "vide"
    vide.mkdir()
    code = digest.main(["--journal", str(vide / "journal.jsonl")])
    assert code == 2


def test_le_json_expose_le_condense(tmp_path, capsys):
    journal = ecrire_journal(
        tmp_path / "journal.jsonl",
        [ligne("2026-12-15T10:00:00Z", "skipped", "draft")],
    )
    code = digest.main(["--journal", str(journal), "--day", JOUR, "--json"])
    assert code == 0
    charge = json.loads(capsys.readouterr().out)
    assert charge["refus"] == 1
    assert charge["debut"] == "2026-12-15T00:00:00Z"
