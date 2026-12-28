"""Tests du condense quotidien des refus de ``merge_ready`` (#32481).

Le journal de ``merge_ready`` est **local a la machine qui porte le harnais**
(205 723 280 octets au 2026-12-18) : le secretaire de la flotte ne le voit
pas. Cet organe en rend un **condense par motif**, qui est la matiere du
rapport quotidien.

Ce que ces tests verrouillent, et pourquoi :

- un **refus** est une ligne dont la PR a ete **evaluee** puis refusee : le
  redacteur dit « une PR ``skipped`` a ete EVALUEE puis refusee ; une PR
  ``unevaluated`` n'a pas ete regardee ». Les PR **passees**
  (``would-merge``, ``replay-ok``), les PR **jamais regardees**
  (``unevaluated``, ``timeout:``, ``base-modified-race``) et les
  **incidents du harnais** (``run-error``) ne sont pas des refus : les
  compter comme tels dirait a une PR qu'elle a ete refusee alors qu'elle
  n'a pas ete vue ;
- une ligne **fusionnee** n'est pas un refus ;
- la **famille** d'un motif groupe les parametres (``sha=``, ``check=``,
  ``test=``) et le numero de PR cite : compter les motifs bruts donnerait
  une famille par evenement et le condense ne dirait rien ;
- la fenetre est bornee : une ligne hors fenetre n'est pas comptee, une
  ligne a la borne basse **est** comptee ;
- ``--include-today`` porte la borne haute a **maintenant**, pas au minuit
  du jour courant ;
- une fenetre **sans ligne lue** se voit (code 3) : un « zero » muet se lit
  comme une journee sans refus ;
- un motif hors page de code ne fait pas disparaitre le rapport ;
- un journal **tourne** (archives + fichier courant) rend le meme condense
  qu'avant la rotation.

Aucun reseau, aucun journal reel : chaque test ecrit son propre JSONL dans
``tmp_path``.
"""

from __future__ import annotations

import importlib.util
import json
import os
import subprocess
import sys
from datetime import datetime, timedelta, timezone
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


def test_la_famille_conserve_les_tetes_apres_un_parametre():
    """Le parametre est **saute**, il n'arrete pas la lecture des tetes.

    Le code coupait au premier parametre (``break``) alors que sa docstring
    annoncait « les tokens qui ne portent pas de ``=`` » : une tete apres un
    parametre disparaissait du nom de la famille.
    """
    assert digest.famille("hold:x sha=abc timeout:3") == "hold:x timeout:3"


def test_la_famille_retire_le_numero_de_pr_cite():
    """Deux incidents de meme cause sur deux PR : **un** incident, pas deux."""
    a = digest.famille("UnexpectedError: quota GitHub epuise (403) sur la PR 32500")
    b = digest.famille("UnexpectedError: quota GitHub epuise (403) sur la PR 32501")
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
    assert condense["non_jugees"] == 1
    assert condense["lignes_lues"] == 1
    assert condense["verdicts"]["unevaluated"] == 1


def test_un_run_error_est_un_incident_pas_un_refus(tmp_path):
    """Le harnais a echoue : la PR n'a pas ete refusee, elle n'a pas ete jugee.

    Avant correction, un ``run-error`` comptait comme un refus : deux
    incidents de meme cause sur deux PR donnaient deux familles, et le
    rapport disait a ces PR qu'elles avaient ete refusees.
    """
    journal = ecrire_journal(
        tmp_path / "journal.jsonl",
        [
            ligne(
                "2026-12-15T10:00:00Z",
                "run-error",
                "UnexpectedError: quota GitHub epuise (403) sur la PR 32500",
            ),
            ligne(
                "2026-12-15T10:01:00Z",
                "run-error",
                "UnexpectedError: quota GitHub epuise (403) sur la PR 32501",
            ),
        ],
    )
    condense = digest.condenser(journal, DEBUT, FIN)
    assert condense["refus"] == 0
    assert condense["incidents"] == 2
    assert condense["verdicts"]["run-error"] == 2


def test_un_delai_depasse_n_est_pas_un_refus(tmp_path):
    """L'evaluation a ete interrompue : la PR n'a pas ete jugee."""
    journal = ecrire_journal(
        tmp_path / "journal.jsonl",
        [ligne("2026-12-15T10:00:00Z", "skipped", "timeout:delai de passe depasse")],
    )
    condense = digest.condenser(journal, DEBUT, FIN)
    assert condense["refus"] == 0
    assert condense["non_jugees"] == 1


def test_une_course_de_base_n_est_pas_un_refus(tmp_path):
    """Le motif est rejouable pour la PR : ce n'est pas un refus."""
    journal = ecrire_journal(
        tmp_path / "journal.jsonl",
        [ligne("2026-12-15T10:00:00Z", "skipped", "base-modified-race")],
    )
    condense = digest.condenser(journal, DEBUT, FIN)
    assert condense["refus"] == 0
    assert condense["non_jugees"] == 1


def test_une_pr_passee_n_est_pas_un_refus(tmp_path):
    """``would-merge`` et ``replay-ok`` sont des succes, pas des refus."""
    journal = ecrire_journal(
        tmp_path / "journal.jsonl",
        [
            ligne("2026-12-15T10:00:00Z", "would-merge", "ok"),
            ligne("2026-12-15T10:01:00Z", "replay-ok", "ok"),
        ],
    )
    condense = digest.condenser(journal, DEBUT, FIN)
    assert condense["refus"] == 0
    assert condense["succes"] == 2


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


def test_le_compte_des_prs_distinctes_est_donne(tmp_path):
    """Le compte est en **evenements** ; le nombre de PRs distinctes aussi.

    « 3 926 refus » ne dit pas combien de PRs attendent : 3 926 evenements
    peuvent ne porter que 1 502 PRs.
    """
    journal = ecrire_journal(
        tmp_path / "journal.jsonl",
        [
            ligne("2026-12-15T10:00:00Z", "skipped", "draft", pr=1),
            ligne("2026-12-15T10:01:00Z", "skipped", "draft", pr=1),
            ligne("2026-12-15T10:02:00Z", "skipped", "draft", pr=2),
        ],
    )
    condense = digest.condenser(journal, DEBUT, FIN)
    assert condense["refus"] == 3
    assert condense["prs_refuses"] == 2
    assert condense["motifs"][0]["prs"] == 2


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


def test_une_ligne_a_la_borne_basse_est_comptee(tmp_path):
    """La fenetre est ``[debut, fin)`` : la borne basse **entre**."""
    journal = ecrire_journal(
        tmp_path / "journal.jsonl",
        [ligne("2026-12-15T00:00:00Z", "skipped", "draft")],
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


def test_le_hors_top_compte_ce_qui_reste(tmp_path):
    journal = ecrire_journal(
        tmp_path / "journal.jsonl",
        [
            ligne("2026-12-15T10:00:00Z", "skipped", "a"),
            ligne("2026-12-15T10:01:00Z", "skipped", "b"),
            ligne("2026-12-15T10:02:00Z", "skipped", "c"),
        ],
    )
    condense = digest.condenser(journal, DEBUT, FIN, top=2)
    assert len(condense["motifs"]) == 2
    assert condense["hors_top"] == 1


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


def test_le_rendu_distingue_une_fenetre_vide_d_une_journee_sans_refus(tmp_path):
    """« rien lu » et « rien refuse » ne sont pas la meme chose."""
    journal = ecrire_journal(
        tmp_path / "journal.jsonl",
        [ligne("2026-12-14T10:00:00Z", "skipped", "draft")],
    )
    vide = digest.rendre(digest.condenser(journal, DEBUT, FIN))
    assert "aucune ligne lue" in vide
    journal2 = ecrire_journal(
        tmp_path / "journal2.jsonl",
        [ligne("2026-12-15T10:00:00Z", "merged", "ok", merged=True)],
    )
    sans_refus = digest.rendre(digest.condenser(journal2, DEBUT, FIN))
    assert "aucun refus sur la fenetre" in sans_refus
    assert "aucune ligne lue" not in sans_refus


# --- le journal tourne (#32481) ------------------------------------------------


def test_un_journal_tourne_rend_le_meme_condense(tmp_path):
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


def test_une_fenetre_sans_ligne_lue_rend_le_code_3(tmp_path, capsys):
    """Un « zero » muet se lit comme une journee sans refus : il doit se voir."""
    journal = ecrire_journal(
        tmp_path / "journal.jsonl",
        [ligne("2026-12-14T10:00:00Z", "skipped", "draft")],
    )
    code = digest.main(["--journal", str(journal), "--day", JOUR])
    assert code == 3
    sortie = capsys.readouterr()
    assert "aucune ligne lue" in sortie.out
    assert "ATTENTION" in sortie.err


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


def test_include_today_porte_la_borne_haute_a_maintenant(tmp_path, capsys):
    """``--include-today`` doit aller jusqu'a maintenant, pas au minuit.

    Avant correction, la borne haute valait le minuit du jour courant dans
    les deux cas : le drapeau ne changeait rien et le jour en cours
    n'entrait jamais.
    """
    maintenant = datetime.now(timezone.utc)
    hier = (maintenant - timedelta(days=1)).strftime("%Y-%m-%dT%H:%M:%SZ")
    journal = ecrire_journal(
        tmp_path / "journal.jsonl",
        [ligne(hier, "skipped", "draft")],
    )
    assert digest.main(["--journal", str(journal), "--include-today", "--json"]) == 0
    avec = json.loads(capsys.readouterr().out)
    assert digest.main(["--journal", str(journal), "--json"]) == 0
    sans = json.loads(capsys.readouterr().out)

    minuit_courant = datetime.now(timezone.utc).strftime("%Y-%m-%dT00:00:00Z")
    assert sans["fin"] == minuit_courant
    assert avec["fin"] > minuit_courant
    borne = datetime.strptime(avec["fin"], "%Y-%m-%dT%H:%M:%SZ").replace(
        tzinfo=timezone.utc
    )
    assert abs((datetime.now(timezone.utc) - borne).total_seconds()) < 60


def test_un_motif_hors_page_de_code_ne_perd_pas_le_rapport(tmp_path):
    """Sur une sortie cp1252, le rapport ne doit pas disparaitre.

    Le motif ``→`` sort de la page de code Windows : sans correction,
    l'affichage levait ``UnicodeEncodeError`` -- traceback, **0 octet emis**,
    au lieu d'un rapport (reserve de la revue NanoClaw).
    """
    journal = ecrire_journal(
        tmp_path / "journal.jsonl",
        [ligne("2026-12-15T10:00:00Z", "skipped", "hold:main-red-sentinel motif → Wheel")],
    )
    env = dict(os.environ, PYTHONIOENCODING="cp1252")
    proc = subprocess.run(
        [
            sys.executable,
            str(DIGEST_PATH),
            "--journal",
            str(journal),
            "--day",
            JOUR,
        ],
        capture_output=True,
        env=env,
        text=True,
        encoding="cp1252",
        errors="replace",
        check=False,
    )
    assert proc.returncode == 0, proc.stderr
    assert "main-red-sentinel" in proc.stdout
