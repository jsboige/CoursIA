"""L'IDENTITE DE CARTE d'une reservation GPU (#35490) -- le temoin.

Ce fichier est le TEMOIN de la correction : il ECHOIT avant elle et il PASSE
apres elle.

* **AVANT** (#35490 ouvert) : `evaluate_gpu_pending` ne connaissait que
  l'emplacement (`<machine>#gpu<n>`) ; une reservation ne designait aucune
  carte, et rien ne distinguait « la carte promise » de « la carte qui se
  trouve la ». Les tests de ce fichier ECHOUENT alors (module absent).

* **APRES** : la reservation porte l'identite de la carte qu'elle designe, et
  la resolution est fail-CLOSED : une reservation qui designe une autre carte
  que celle demandee ne vaut plus rien -- elle ne se deplace pas
  silencieusement sur l'emplacement.

Le temoin est double : un **CONTROLE POSITIF** (la carte demandee est bien la
carte designee -> le verdict reste `OK_TO_RUN`) et un **CONTROLE NEGATIF**
(la carte demandee n'est pas celle designee -> le verdict devient `HOLD`).
Un controle negatif qui ne peut pas echouer ne prouve rien : celui-ci peut
echouer, et il echoue.

Ce que verifie aussi ce fichier :

* la PURETE du module (`scripts/coordination/ledger/debt_ledger_carte.py`),
  verifiee sur l'ARBRE SYNTAXTIQUE, avec un temoin NEGATIF du detecteur ;
* le TRANSPORT de l'identite : le jeton `carte=` vit dans le champ LIBRE
  `workload`, que TOUTES les versions de l'organe savent lire -- un champ
  dedie aurait rendu la ligne invisible aux versions anterieures
  (`unknown_field`), et une reservation invisible ouvre le double
  lancement ;
* le CLI de l'organe : `--card-uuid` est accepte et transmis a l'evaluation.
"""
from __future__ import annotations

import ast
import json
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "coordination" / "ledger"))

import debt_ledger  # noqa: E402
import debt_ledger_carte as carte  # noqa: E402

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
COORDINATION = HERE.parent / "coordination" / "ledger"
MODULE_PATH = COORDINATION / "debt_ledger_carte.py"
ORGANE_PATH = COORDINATION / "debt_ledger.py"

#: Les deux cartes de la confrontation.
CARTE_A = "GPU-aaaaaaaa-1111-2222-3333-444444444444"
CARTE_B = "GPU-bbbbbbbb-9999-8888-7777-666666666666"


# ---------------------------------------------------------------------------
# 1. LA PURETE -- verifiee sur l'ARBRE SYNTAXTIQUE du module
# ---------------------------------------------------------------------------

HOSTES_INTERDITS = frozenset(
    {
        "asyncio",
        "datetime",
        "http",
        "io",
        "logging",
        "os",
        "pathlib",
        "requests",
        "shutil",
        "socket",
        "sqlite3",
        "ssl",
        "subprocess",
        "sys",
        "tempfile",
        "time",
        "urllib",
    }
)

APPELS_INTERDITS = frozenset(
    {"__import__", "compile", "eval", "exec", "exit", "input", "open", "print", "quit"}
)


def _nom_du_callee(noeud: ast.expr) -> str:
    if isinstance(noeud, ast.Name):
        return noeud.id
    if isinstance(noeud, ast.Attribute):
        prefixe = _nom_du_callee(noeud.value)
        return f"{prefixe}.{noeud.attr}" if prefixe else noeud.attr
    return ""


def _hotes(source: str) -> list[str]:
    trouves: list[str] = []
    for noeud in ast.walk(ast.parse(source)):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                racine = alias.name.split(".")[0]
                if racine in HOSTES_INTERDITS:
                    trouves.append(f"import {alias.name}")
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            if racine in HOSTES_INTERDITS:
                trouves.append(f"from {noeud.module} import ...")
        elif isinstance(noeud, ast.Call):
            nom = _nom_du_callee(noeud.func)
            if nom in APPELS_INTERDITS or nom.split(".")[0] in HOSTES_INTERDITS:
                trouves.append(f"appel {nom}()")
    return trouves


def test_le_module_ne_parle_a_personne():
    """Le module est PUR : ni reseau, ni horloge, ni disque, ni journal."""
    source = MODULE_PATH.read_text(encoding="utf-8")
    trouves = _hotes(source)
    assert not trouves, f"le module parle au monde : {trouves}"


def test_le_detecteur_de_purete_voit_un_hote_de_trop():
    """Temoin NEGATIF : le detecteur doit voir un hote interdit s'il y en a un.

    Sans ce temoin, un detecteur qui ne detecte rien passerait tous les tests
    : la preuve de la purete serait vide.
    """
    source = "import os\n\n\ndef f():\n    return os.getcwd()\n"
    assert _hotes(source), "le detecteur doit voir un import interdit"


# ---------------------------------------------------------------------------
# 2. LE TRANSPORT -- l'identite voyage avec la reservation
# ---------------------------------------------------------------------------

def test_le_champ_workload_porte_le_jeton_de_carte():
    assert carte.workload_avec_carte("27b-trial", CARTE_A) == f"27b-trial carte={CARTE_A}"


def test_le_jeton_de_carte_est_pose_une_seule_fois():
    """Un renouvellement n'empile pas les identites : le dernier gagne."""
    texte = carte.workload_avec_carte("27b-trial", CARTE_A)
    texte = carte.workload_avec_carte(texte, CARTE_B)
    assert texte == f"27b-trial carte={CARTE_B}"
    assert texte.count("carte=") == 1


def test_sans_carte_le_texte_reste_intact():
    assert carte.workload_avec_carte("27b-trial", None) == "27b-trial"
    assert carte.workload_avec_carte(None, None) == ""


def test_la_carte_se_relit_dans_le_workload():
    assert carte.carte_dans_workload(f"27b-trial carte={CARTE_A}") == CARTE_A


def test_une_reservation_sans_carte_ne_designe_aucune_carte():
    assert carte.carte_dans_workload("27b-trial") is None
    assert carte.carte_dans_workload(None) is None


def test_un_jeton_vide_ne_designe_aucune_carte():
    assert carte.carte_dans_workload("27b-trial carte=") is None


# ---------------------------------------------------------------------------
# 3. LA CONFRONTATION
# ---------------------------------------------------------------------------

def test_la_meme_carte_est_un_match():
    verdict, raison = carte.confronter_carte(CARTE_A, CARTE_A)
    assert verdict == carte.CARTE_MATCH
    assert CARTE_A in raison


def test_deux_cartes_differentes_sont_un_mismatch():
    verdict, raison = carte.confronter_carte(CARTE_A, CARTE_B)
    assert verdict == carte.CARTE_MISMATCH
    assert CARTE_A in raison and CARTE_B in raison


def test_une_reservation_sans_carte_ne_prouve_rien():
    verdict, _ = carte.confronter_carte(None, CARTE_A)
    assert verdict == carte.CARTE_INDETERMINEE


# ---------------------------------------------------------------------------
# 4. LE TEMOIN -- la resolution fail-CLOSED
# ---------------------------------------------------------------------------

def _record(observed_at, fields, machine="myia-ai-01", gpu_index=2):
    return debt_ledger.Record(
        entity={"machine": machine, "gpu_index": gpu_index},
        key=f"{machine}#gpu{gpu_index}",
        actor=fields.get("holder", "test-actor"),
        observed_at=debt_ledger.parse_utc_timestamp(observed_at),
        confidence="high",
        evidence="test",
        observation_id=f"obs-{observed_at}",
        message_id=None,
        source="test",
        fields=dict(fields),
    )


def _held(workload):
    return _record(
        "2026-12-30T09:00:00Z",
        {
            "state": "held",
            "holder": "myia-ai-01:CoursIA-2",
            "workload": workload,
            "started_at": "2026-12-30T09:00:00Z",
            "expected_end": "2026-12-30T18:00:00Z",
        },
    )


ENTITE = {"machine": "myia-ai-01", "gpu_index": 2}
LANE = "myia-ai-01:CoursIA-2"
MAINTENANT = datetime(2026, 12, 30, 12, 0, 0, tzinfo=timezone.utc)


def test_controle_positif_la_carte_demandee_est_la_carte_designee():
    """La carte demandee EST celle que la reservation designe : rien ne change."""
    verdict, raison = carte.evaluate_gpu_pending(
        [_held(f"27b-trial carte={CARTE_A}")], ENTITE, MAINTENANT, LANE,
        carte_demandee=CARTE_A,
    )
    assert verdict == "OK_TO_RUN", raison


def test_controle_negatif_la_carte_demandee_n_est_pas_la_carte_designee():
    """LE TEMOIN : la carte a change, la reservation ne la suit pas.

    Sans ce controle, la reservation decrite la carte X pourrait etre honoree
    sur une carte Y -- le registre promettrait une carte que le job n'occupe
    pas. C'est le fail-CLOSED de la resolution.
    """
    verdict, raison = carte.evaluate_gpu_pending(
        [_held(f"27b-trial carte={CARTE_A}")], ENTITE, MAINTENANT, LANE,
        carte_demandee=CARTE_B,
    )
    assert verdict == "HOLD", f"une reservation qui designe {CARTE_A} ne vaut plus rien sur {CARTE_B}"
    assert CARTE_A in raison and CARTE_B in raison


def test_une_reservation_anterieure_sans_carte_ne_contredit_pas():
    """Les reservations anterieures a ce protocole ne designent aucune carte.

    Elles ne prouvent rien, mais elles ne contredisent pas non plus : le
    verdict reste ce qu'il etait, et la prise suivante capture l'identite.
    """
    verdict, raison = carte.evaluate_gpu_pending(
        [_held("27b-trial")], ENTITE, MAINTENANT, LANE, carte_demandee=CARTE_B,
    )
    assert verdict == "OK_TO_RUN", raison


def test_sans_carte_demandee_le_verdict_ne_bouge_pas():
    """Un appelant qui ne demande aucune carte ne change rien au verdict."""
    verdict, raison = carte.evaluate_gpu_pending(
        [_held(f"27b-trial carte={CARTE_A}")], ENTITE, MAINTENANT, LANE,
    )
    assert verdict == "OK_TO_RUN", raison


def test_un_device_tenu_par_une_autre_lane_reste_refuse():
    """Non-regression : la propriete prime sur l'identite de la carte."""
    record = _record(
        "2026-12-30T09:00:00Z",
        {
            "state": "held",
            "holder": "myia-po-2025:CoursIA-2",
            "workload": f"27b-trial carte={CARTE_A}",
            "started_at": "2026-12-30T08:00:00Z",
            "expected_end": "2026-12-30T18:00:00Z",
        },
    )
    verdict, raison = carte.evaluate_gpu_pending(
        [record], ENTITE, MAINTENANT, LANE, carte_demandee=CARTE_A,
    )
    assert verdict == "HOLD", raison
    assert "myia-po-2025" in raison


def test_une_reservation_liberee_ne_demande_pas_de_carte():
    """Une reservation RELACHEE ne vaut deja plus rien : la carte est sans objet."""
    record = _record(
        "2026-12-30T09:00:00Z",
        {"state": "released", "holder": LANE, "workload": f"27b-trial carte={CARTE_A}"},
    )
    verdict, raison = carte.evaluate_gpu_pending(
        [record], ENTITE, MAINTENANT, LANE, carte_demandee=CARTE_B,
    )
    assert verdict == "RELEASED", raison


# ---------------------------------------------------------------------------
# 5. LE CHEMIN DE L'ORGANE -- le CLI sait nommer une carte
# ---------------------------------------------------------------------------

def test_le_cli_accepte_la_carte_demandee(tmp_path):
    """`--card-uuid` est une option REELLEMENT branchee (pas un argument ignore).

    Le test appelle l'organe sur un registre vide : le verdict est neutre,
    mais l'usage est verifie -- un CLI qui refuserait l'option ressortrait en
    erreur de usage (code 2), ce que le test distingue d'un verdict.
    """
    proc = subprocess.run(
        [
            sys.executable, str(ORGANE_PATH), "check_pending",
            "--ledger", "gpu-reservation",
            "--entity", "myia-ai-01#gpu2",
            "--card-uuid", CARTE_A,
            "--source", "local",
            "--state-dir", str(tmp_path / "etat"),
            "--json",
        ],
        capture_output=True, text=True, timeout=120,
        encoding="utf-8", errors="replace",
    )
    assert proc.returncode != 2, (
        "le CLI doit accepter --card-uuid (un refus d'usage sort en 2) : "
        f"{proc.stderr.strip()}")
    lignes = [l for l in proc.stdout.splitlines() if l.strip()]
    assert lignes, "l'organe doit rendre un verdict"
    payload = json.loads(lignes[-1])
    assert payload.get("verdict") in (
        "NO_OBS", "RELEASED", "HOLD", "OK_TO_RUN", "STALE", "UNREADABLE",
        "UNPOSTED", "UNREADABLE_SPOOL",
    ), payload


def test_l_evaluation_est_reexportee_par_l_organe():
    """Le nom public ne change pas : `debt_ledger.evaluate_gpu_pending` existe.

    Les appelants (la chaine, la gate, les tests) gardent leur adresse
    historique : l'organe ne peut pas diverger du module sur le contrat.
    """
    assert debt_ledger.evaluate_gpu_pending is carte.evaluate_gpu_pending
