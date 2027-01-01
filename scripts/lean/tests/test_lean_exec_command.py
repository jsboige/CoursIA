#!/usr/bin/env python3
"""Les decisions d'un run de l'organe d'execution Lean — module pur et
temoin de contrat.

Avant cette tranche, les decisions d'un run vivaient dans l'organe
`scripts/lean/lean_exec.py` : le choix du backend d'un lake, la classe
d'un refus d'admission, le budget de threads de l'enfant et la forme des
messages de la file. Elles sont desormais dans
`scripts/lean/lean_exec_command.py`, qui ne lit aucun etat et ne rend
aucun code de sortie.

Ce fichier porte deux temoins :

* les **FONCTIONS PURES**, une par une : le choix du backend (chaque
  branche, chaque texte de refus au caractere pres), la classe d'un refus
  (l'ordre des paliers est une regle), le budget de threads (y compris les
  declarations illisibles) et la forme des messages de la file ;
* le **TEMOIN DE CONTRAT** (`fixtures/lean_exec_command_golden.json`) :
  la sortie OBSERVEE de la commande sur une matriz de cas enregistres,
  ecrite depuis le code d'AVANT la deplacement des decisions. Apres, elle
  se rejoue et doit rendre la meme chose, octet pour octet. Le temoin a
  ete RE-ENREGISTRE apres le changement DELIBERE du contrat du 29/12
  (issue #31773, point 3 ; PR #35554) : le motif de verdict sort sur
  stderr dans les DEUX modes, la sortie JSON restant pure sur stdout.
  Les cinq scenarios en mode ``--json`` portent donc desormais le motif
  sur stderr, la ou le temoin d'avant portait ``stderr`` vide ; les seize
  autres scenarios sont inchanges octet pour octet.

Les valeurs mesurees sur la machine (memoire disponible, commit, espace
disque, identifiant de run, duree, numero de processus) sont masquees :
elles dependentent de l'instant, et le calcul du budget n'est pas ce que
cette tranche touche. Tout le reste — les verdicts, les textes de refus,
l'ordre des refus, le budget de threads — est compare au caractere pres.

**L'hote est neutralise** (mesure du 08/12, PR #31104) : le temoin a ete
enregistre sur une machine a **2 coeurs, sous POSIX**, et son rejeu doit
rendre la meme chose sur n'importe quel runner ou poste de travail.

* le **cap machine-wide** est epingle par ``LEAN_EXEC_CAP=2`` — sans lui il
  vaut ``max(2, min(8, cpu // 2))`` : 2 sur la machine d'enregistrement, 8
  sur un runner a 16 coeurs ;
* le **budget CPU** est derive du compte de coeurs de l'hote
  (``LEAN_EXEC_RESERVE_CORES = coeurs - 2``) pour qu'il vaille 2 coeurs
  partout : c'est ce qui rend ``binding = "cpu"`` et ``granted_jobs = 2``
  identiques a l'enregistrement ;
* le **nom de l'implementation native** (``posix`` / ``windows-job``) est
  masque : c'est le nom de l'OS, pas une decision — la decision reste
  attachee par ``lean_backend`` et ``backend_detail`` ;
* la **population native** est neutralisee : c'est la seule quantite
  ambiante qui entre dans une DECISION (budget CPU et cap machine-wide),
  et le rejeu passe par un sous-processus — un ``ps`` de facade, resolu par
  le PATH, y repond sans lean/lake (mesure du 14/12 : deux ``lean``
  vivants sur le runner ont fait basculer le rejeu en refus, PR #32002).
"""
from __future__ import annotations

import ast
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import pytest

_HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parent))

import lean_exec as le  # noqa: E402
import lean_exec_command as cmd  # noqa: E402

LEAN_EXEC = str(_HERE.parent / "lean_exec.py")
PY = sys.executable
GOLDEN_PATH = _HERE / "fixtures" / "lean_exec_command_golden.json"

#: Le hote est neutralise : la porte des ressources ne teste pas ce que
#: cette tranche touche, et le resultat doit rester le meme sur un runner
#: ou sur un poste de travail.
#:
#: ``LEAN_EXEC_CAP`` epingle le cap machine-wide (le defaut depend du nombre
#: de coeurs : ``max(2, min(8, cpu // 2))``). ``LEAN_EXEC_RESERVE_CORES`` est
#: deduit de l'hote pour que le budget CPU vaille 2 coeurs PARTOUT : le
#: temoin a ete enregistre sur une machine a 2 coeurs, ou le CPU etait la
#: contrainte serrante (``binding = "cpu"``).
BASE_ENV = {
    "LEAN_EXEC_WSL": "off",
    "LEAN_EXEC_CAP": "2",
    "LEAN_EXEC_MEM_PER_JOB_MB": "1",
    "LEAN_EXEC_COMMIT_PER_JOB_MB": "1",
    "LEAN_EXEC_MIN_FREE_GB": "0",
    "LEAN_EXEC_JOBS": "4",
    "LEAN_EXEC_RESERVE_CORES": str(max(0, (os.cpu_count() or 2) - 2)),
}

#: La **population native** est la seule quantite ambiante qui change une
#: DECISION : elle entre dans le budget CPU (``coeurs - reserve - population``)
#: et dans le cap machine-wide. Le test jumeau
#: (``test_lean_exec.py::neutralized_native_pop``) la neutralise en
#: processus ; ici le rejeu passe par un sous-processus, il faut donc une
#: couture de plus : un ``ps`` de facade, resolu par le PATH, qui ne voit
#: aucun lean/lake.
#:
#: Mesure du 14/12 (PR #32002, run 49171603752) : deux ``lean`` vivants sur
#: le runner ont fait passer le budget CPU a zero et le rejeu a rendu un
#: refus au lieu de l'admission enregistree. Le contrat du temoin dit
#: pourtant que son rejeu doit rendre la meme chose sur n'importe quel
#: runner.
_FACADE_PS = """#!/bin/sh
# Facade de "ps" pour le rejeu du temoin : la population native y vaut zero.
# Seule la forme du scan de population est interceptee ; tout le reste
# (arbre de processus, comm d'un pid) est delegue au vrai ps.
if [ "$#" -eq 2 ] && [ "$1" = "-eo" ] && [ "$2" = "stat=,comm=" ]; then
  printf 'S facade\\n'
  exit 0
fi
exec "__PS_REEL__" "$@"
"""


def _facade_ps(bin_dir: Path) -> Path | None:
    """Ecrit un ``ps`` de facade dans ``bin_dir`` et rend le dossier a
    prependre au PATH du rejeu.

    Le scan de population de l'organe est le SEUL point d'entree de cette
    quantite ambiante : la facade y repond une ligne sans lean/lake. Aucun
    code de production n'est touche.
    """
    reel = shutil.which("ps")
    if reel is None:
        return None
    bin_dir.mkdir(parents=True, exist_ok=True)
    script = bin_dir / "ps"
    script.write_text(_FACADE_PS.replace("__PS_REEL__", reel),
                      encoding="utf-8")
    script.chmod(0o755)
    return bin_dir


def _env_rejeu(etat: Path, extra: dict | None = None,
               bin_dir: Path | None = None) -> dict:
    """L'environnement du rejeu : hote neutralise, etat isole."""
    env = dict(os.environ)
    env.update(BASE_ENV)
    env["LEAN_EXEC_STATE_DIR"] = str(etat)
    if extra:
        env.update({k: str(v) for k, v in extra.items()})
    if bin_dir is not None:
        env["PATH"] = f"{bin_dir}{os.pathsep}{env.get('PATH', '')}"
    return env

#: Les valeurs qui dependentent de la machine ou de l'instant.
_NORM = [
    (re.compile(r'"run_id": "[0-9a-f]+"'), '"run_id": "<RUNID>"'),
    (re.compile(r'"duration_s": [\d.]+'), '"duration_s": <DUREE>'),
    (re.compile(r"duration=[\d.]+s"), "duration=<DUREE>s"),
    (re.compile(r'"queue_wait_s": [\d.]+'), '"queue_wait_s": <ATTENTE>'),
    (re.compile(r"\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ"), "<TS>"),
    (re.compile(r'"native": \d+'), '"native": <POP>'),
    (re.compile(r"native population \d+"), "native population <POP>"),
    (re.compile(r"population native \d+"), "population native <POP>"),
    (re.compile(r'"logical_cores": \d+'), '"logical_cores": <CORES>'),
    (re.compile(r'"avail_mb": -?\d+'), '"avail_mb": <MO>'),
    (re.compile(r'"free_gb": [\d.]+'), '"free_gb": <GO>'),
    (re.compile(r'"disk_free_gb": [\d.]+'), '"disk_free_gb": <GO>'),
    (re.compile(r'"cpu": -?\d+'), '"cpu": <N>'),
    (re.compile(r'"ram": \d+'), '"ram": <N>'),
    (re.compile(r'"commit": -?\d+'), '"commit": <N>'),
    (re.compile(r"cpu=-?\d+"), "cpu=<N>"),
    (re.compile(r"ram=\d+"), "ram=<N>"),
    (re.compile(r"commit=-?\d+"), "commit=<N>"),
    (re.compile(r"disk_free=[\d.]+GB"), "disk_free=<GO>GB"),
    (re.compile(r'"pid": \d+'), '"pid": <PID>'),
    (re.compile(r'"host": "[^"]*"'), '"host": "<HOTE>"'),
    # Le nom de l'implementation native est le nom de l'OS (posix /
    # windows-job), pas une decision : la decision reste attachee par
    # ``lean_backend`` et ``backend_detail``.
    (re.compile(r'"backend": "(posix|windows-job)"'), '"backend": "<NATIVE>"'),
    # Le reserve derive de l'hote (neutralisation du budget CPU).
    (re.compile(r'"reserve_cores": -?\d+'), '"reserve_cores": <N>'),
]


def _normaliser(texte: str, state: Path, travail: Path) -> str:
    """Masque les seules valeurs qui dependentent de la machine."""
    t = texte.replace(PY, "<PY>")
    t = t.replace(str(state), "<ETAT>").replace(str(travail), "<TRAVAIL>")
    for motif, remplacant in _NORM:
        t = motif.sub(remplacant, t)
    return t


# ---------------------------------------------------------------------------
# Les fonctions pures
# ---------------------------------------------------------------------------

# -- le choix du backend ----------------------------------------------------


def _backend(**sur):
    """Appel par defaut : un lake neuf, un backend disponible, rien de pose."""
    kwargs = dict(
        racine_lake=True,
        demande="auto",
        disponibles=["native", "wsl"],
        epingle=None,
        repin=False,
        cache_present=False,
    )
    kwargs.update(sur)
    return cmd.decider_backend(**kwargs)


def test_pas_de_racine_de_lake_le_backend_natif_tient():
    verdict = _backend(racine_lake=False)
    assert verdict.backend == "native"
    assert verdict.detail == "no lake root (pas de lakefile englobant)"
    assert verdict.epingle_a_poser is None


def test_registre_illisible_est_un_refus_fail_closed():
    verdict = _backend(registre_chemin="/etat/backends.json",
                       registre_erreur="boom")
    assert verdict.backend is None
    assert verdict.detail == (
        "registre backends illisible (/etat/backends.json) : boom — aucun "
        "epinglage n'est decide ni reecrit tant que le registre n'est pas "
        "repare (fail-closed, patron #16281)")
    assert verdict.epingle_a_poser is None


def test_le_registre_illisible_prime_sur_toute_autre_cause():
    # CONTROLE D'ORDRE : le registre illisible et le refus de bascule sont
    # violes ensemble ; le registre, qui est la MEMOIRE du choix, gagne.
    verdict = _backend(registre_chemin="/etat/backends.json",
                       registre_erreur="boom", demande="wsl", epingle="native",
                       repin=False)
    assert verdict.backend is None
    assert verdict.detail.startswith("registre backends illisible")


def test_epingle_conforme_gagne_sans_ecrire():
    verdict = _backend(epingle="native")
    assert verdict.backend == "native"
    assert verdict.detail == "epingle=native"
    # Une epingle deja posee ne se reecrit pas.
    assert verdict.epingle_a_poser is None


def test_epingle_indisponible_est_refuse():
    verdict = _backend(epingle="wsl", disponibles=["native"])
    assert verdict.backend is None
    assert verdict.detail == (
        "backend epingle=wsl mais indisponible : ['native'] — purgez le "
        "cache (.lake/build) et --repin, ou retablissez le toolchain")


def test_aucun_backend_disponible_est_refuse():
    verdict = _backend(disponibles=[])
    assert verdict.backend is None
    assert verdict.detail == (
        "aucun backend lake disponible (wsl, native) : sondez "
        "`lean_exec backends` pour le detail")


def test_cache_d_origine_inconnue_demande_la_sonde_du_backend_unique():
    # La sonde est un EFFET : la decision la demande et n'invente pas la
    # reponse.
    verdict = _backend(cache_present=True)
    assert verdict.sonde_unique is True
    assert verdict.backend is None
    assert verdict.epingle_a_poser is None


def test_cache_d_origine_inconnue_avec_un_backend_unique_le_pose():
    verdict = _backend(cache_present=True, unique="native", unique_sonde=True)
    assert verdict.backend == "native"
    assert verdict.detail == (
        "cache origine inconnue, backend unique native : "
        "auto-epinglage sans ambiguite")
    assert verdict.epingle_a_poser == (
        "native", "sole-backend (cache origine inconnue)")


def test_cache_d_origine_inconnue_avec_plusieurs_backends_est_refuse():
    verdict = _backend(cache_present=True, unique=None, unique_sonde=True)
    assert verdict.backend is None
    assert verdict.detail == (
        "cache .lake/build present sans epingle connue : origine inconnue, "
        "l'auto-epinglage ne tranche pas — epinglez explicitement --backend "
        "(assume la bascule) ou purgez le cache avant l'auto-epinglage")
    assert verdict.epingle_a_poser is None


def test_la_politique_par_defaut_pose_le_premier_disponible():
    verdict = _backend()
    assert verdict.backend == "native"
    assert verdict.detail == "default-policy -> native (epingle posee)"
    assert verdict.epingle_a_poser == ("native", "default-policy")


def test_la_politique_par_defaut_ne_pose_rien_en_previsualisation():
    verdict = _backend(dry=True)
    assert verdict.backend == "native"
    assert verdict.detail == "default-policy -> native (dry-run : NON epingle)"
    # L'intention reste declaree : c'est l'organe qui decide de ne pas
    # ecrire.
    assert verdict.epingle_a_poser == ("native", "default-policy")


def test_une_bascule_non_demandee_est_refusee():
    verdict = _backend(demande="wsl", epingle="native")
    assert verdict.backend is None
    assert verdict.detail == (
        "backend epingle=native, demande=wsl : changer exige --repin ET un "
        "cache purge (rm -rf .lake/build) — bascule implicite = 1-2 h de "
        "recompilation Mathlib (lean_server.py:86-89, #15666 decision 2)")


def test_une_bascule_vers_un_backend_indisponible_est_refusee():
    verdict = _backend(demande="wsl", epingle="native", repin=True,
                       disponibles=["native"])
    assert verdict.backend is None
    assert verdict.detail == (
        "--repin vers wsl mais ce backend est indisponible : ['native']")


def test_une_bascule_avec_un_cache_present_est_refusee():
    verdict = _backend(demande="wsl", epingle="native", repin=True,
                       cache_present=True)
    assert verdict.backend is None
    assert verdict.detail == (
        "--repin (native -> wsl) refuse : le cache .lake/build existe "
        "encore — purgez-le d'abord, l'organe ne purge JAMAIS lui-meme")


def test_une_bascule_avec_un_cache_purge_est_acceptee():
    verdict = _backend(demande="wsl", epingle="native", repin=True)
    assert verdict.backend == "wsl"
    assert verdict.detail == "repin native->wsl (cache purge verifie)"
    assert verdict.epingle_a_poser == ("wsl", "repin native->wsl apres purge")


def test_un_backend_demande_sans_epingle_est_pose():
    verdict = _backend(demande="native")
    assert verdict.backend == "native"
    assert verdict.detail == "explicit-first-writer (epingle posee)"
    assert verdict.epingle_a_poser == ("native", "explicit-first-writer")


def test_un_backend_demande_indisponible_est_refuse():
    verdict = _backend(demande="native", disponibles=["wsl"])
    assert verdict.backend is None
    assert verdict.detail == (
        "backend native demande mais indisponible : ['wsl']")


def test_une_epingle_conforme_a_la_demande_gagne():
    verdict = _backend(demande="native", epingle="native")
    assert verdict.backend == "native"
    assert verdict.detail == "epingle=native (conforme a la demande)"
    assert verdict.epingle_a_poser is None


# -- la classe d'un refus ----------------------------------------------------


@pytest.mark.parametrize("kind", ["internal", "spawn", "backend"])
def test_les_refus_terminaux_ne_se_rejouent_pas(kind):
    assert cmd.classer_refus(kind, False) == cmd.CLASSE_TERMINALE
    assert cmd.classer_refus(kind, True) == cmd.CLASSE_TERMINALE


@pytest.mark.parametrize("kind", ["cap", "tree"])
def test_les_refus_d_occupation_se_rejouent(kind):
    assert cmd.classer_refus(kind, False) == cmd.CLASSE_REJOUABLE
    assert cmd.classer_refus(kind, True) == cmd.CLASSE_REJOUABLE


def test_le_refus_de_memoire_ne_se_rejoue_que_si_la_contention_part():
    assert cmd.classer_refus("memory", True) == cmd.CLASSE_REJOUABLE
    assert cmd.classer_refus("memory", False) == cmd.CLASSE_DEFINITIVE


@pytest.mark.parametrize("kind", ["telemetry", "insufficient"])
def test_les_refus_definitifs_ne_se_rejouent_pas(kind):
    assert cmd.classer_refus(kind, False) == cmd.CLASSE_DEFINITIVE
    assert cmd.classer_refus(kind, True) == cmd.CLASSE_DEFINITIVE


def test_l_ordre_des_paliers_du_refus_est_une_regle():
    # Une seule cause a la fois : la classe ne depend que du refus nomme.
    # Le refus de memoire se rejoue SI ET SEULEMENT SI la contention peut
    # se liberer.
    assert cmd.classer_refus("memory", True) != cmd.classer_refus(
        "memory", False)
    assert cmd.classer_refus("cap", True) == cmd.CLASSE_REJOUABLE


# -- le budget de threads ----------------------------------------------------


def test_sans_declaration_le_parallelisme_accorde_tient():
    assert cmd.threads_effectifs(None, 4) == 4
    assert cmd.threads_effectifs("", 4) == 4


def test_une_declaration_inferieure_est_respectee():
    assert cmd.threads_effectifs("1", 4) == 1


def test_une_declaration_superieure_est_plafonnee():
    assert cmd.threads_effectifs("8", 4) == 4


def test_une_declaration_illisible_retombe_sur_le_parallelisme_accorde():
    assert cmd.threads_effectifs("beaucoup", 4) == 4
    assert cmd.threads_effectifs("4.5", 4) == 4


def test_une_declaration_nulle_est_respectee_telle_quelle():
    assert cmd.threads_effectifs("0", 4) == 0


def test_une_declaration_negative_est_respectee_telle_quelle():
    # Le budget de l'appelant reste decide par l'appelant : l'organe ne
    # corrige pas une declaration negative.
    assert cmd.threads_effectifs("-1", 4) == -1


# -- la borne de temps de l'attente ---------------------------------------------


def test_un_delai_nul_ou_negatif_ne_donne_pas_d_attente():
    assert cmd.attente_possible(0.0) is False
    assert cmd.attente_possible(-1.0) is False


def test_un_delai_positif_donne_une_attente():
    assert cmd.attente_possible(0.5) is True
    assert cmd.attente_possible(2.0) is True


# -- la forme des messages ----------------------------------------------------


def test_le_message_de_file_pleine_est_forme():
    assert cmd.message_file_pleine("0 waiters >= queue_max 0") == (
        "queue full: 0 waiters >= queue_max 0")


def test_le_message_d_attente_echouee_est_forme():
    assert cmd.message_attente_echouee(2.0, "cap") == (
        "wait timeout: 2s elapsed without admission (cap)")
    assert cmd.message_attente_echouee(2.4, "cap") == (
        "wait timeout: 2s elapsed without admission (cap)")


# ---------------------------------------------------------------------------
# Le module pur
# ---------------------------------------------------------------------------


def _imports_de_premier_niveau(src: str) -> list[str]:
    modules: list[str] = []
    for node in ast.parse(src).body:
        if isinstance(node, ast.Import):
            modules.extend(a.name for a in node.names)
        elif isinstance(node, ast.ImportFrom):
            modules.append(node.module or "")
    return modules


def test_le_module_pur_ne_parle_a_personne():
    """Le module ne fait AUCUN appel exterieur : ni reseau, ni disque, ni
    horloge, ni journal.

    Le garde est sur la SOURCE ; le temoin negatif verifie que le detecteur
    voit un second hote s'il y en a un.
    """
    src = (_HERE.parent / "lean_exec_command.py").read_text(encoding="utf-8")
    imports = _imports_de_premier_niveau(src)
    # Liste BLANCHE : le module pur n'a le droit d'importer QUE ces deux
    # modules (le futur, les dataclasses). Une liste NOIRE laissait passer
    # un `import os` qui sortait des imports inspectes — reserve R1 de la
    # revue Hermes du 08/12. Comme `pathlib` est hors liste, la lecture
    # d'un fichier (`Path(...).read_text()`) ne peut pas apparaitre non
    # plus : le garde sur `open(` n'est plus qu'une ceinture de plus.
    assert set(imports) <= {"__future__", "dataclasses"}, imports
    assert "open(" not in src
    # Temoin negatif : le detecteur doit VOIR un hote de trop.
    temoin = "import subprocess\nimport socket\n"
    assert _imports_de_premier_niveau(temoin) == ["subprocess", "socket"]
    assert not set(_imports_de_premier_niveau(temoin)) <= {"__future__",
                                                           "dataclasses"}


def test_l_organe_appelle_bien_le_module_pur():
    """L'organe ne duplique pas la decision : il appelle le module."""
    assert le.classer_refus is cmd.classer_refus
    assert le.decider_backend is cmd.decider_backend
    assert le.threads_effectifs is cmd.threads_effectifs
    assert le.message_file_pleine is cmd.message_file_pleine
    assert le.message_attente_echouee is cmd.message_attente_echouee


# ---------------------------------------------------------------------------
# Le temoin de contrat
# ---------------------------------------------------------------------------


#: La matrice des cas enregistres : chaque cas est une invocation reelle
#: de la commande, sur un etat isole. Les backends sont forces par
#: l'environnement : la disponibilite d'un backend depend de la machine, la
#: DECISION ne doit pas.
SCENARIOS = [
    {"nom": "run-admis-texte",
     "args": ["run", "--", "{PY}", "-c", "print('bonjour')"]},
    {"nom": "run-admis-json",
     "args": ["run", "--json", "--", "{PY}", "-c", "print('bonjour')"]},
    {"nom": "run-threads-plafonnes",
     "args": ["run", "--", "{PY}", "-c",
              "import os; print('THREADS=' + str(os.environ.get("
              "'LEAN_NUM_THREADS')))"],
     "env": {"LEAN_NUM_THREADS": "8"}},
    {"nom": "run-threads-illisibles",
     "args": ["run", "--", "{PY}", "-c",
              "import os; print('THREADS=' + str(os.environ.get("
              "'LEAN_NUM_THREADS')))"],
     "env": {"LEAN_NUM_THREADS": "beaucoup"}},
    {"nom": "run-threads-demande-explicite",
     "args": ["run", "--", "{PY}", "-c",
              "import os; print('THREADS=' + str(os.environ.get("
              "'LEAN_NUM_THREADS')))"],
     "env": {"LEAN_NUM_THREADS": "1"}},
    {"nom": "run-threads-zero",
     "args": ["run", "--", "{PY}", "-c",
              "import os; print('THREADS=' + str(os.environ.get("
              "'LEAN_NUM_THREADS')))"],
     "env": {"LEAN_NUM_THREADS": "0"}},
    {"nom": "run-refus-cap",
     "args": ["run", "--json", "--", "{PY}", "-c", "print('bonjour')"],
     "env": {"LEAN_EXEC_CAP": "0"}},
    {"nom": "run-refus-cap-attente",
     "args": ["run", "--wait", "2", "--", "{PY}", "-c", "print('bonjour')"],
     "env": {"LEAN_EXEC_CAP": "0"}},
    {"nom": "run-refus-file-pleine",
     "args": ["run", "--wait", "2", "--", "{PY}", "-c", "print('bonjour')"],
     "env": {"LEAN_EXEC_CAP": "0", "LEAN_EXEC_QUEUE_MAX": "0"}},
    {"nom": "run-refus-budget",
     "args": ["run", "--json", "--", "{PY}", "-c", "print('bonjour')"],
     "env": {"LEAN_EXEC_MEM_PER_JOB_MB": "100000000"}},
    {"nom": "dry-run-json-sans-lake", "args": ["dry-run", "--json"]},
    {"nom": "dry-run-texte-sans-lake", "args": ["dry-run"]},
    {"nom": "dry-run-json-lake-neuf",
     "args": ["dry-run", "--json", "--cwd", "{LAKE}"],
     "lake": True, "env": {"LEAN_EXEC_FORCE_BACKENDS": "native"}},
    {"nom": "dry-run-json-lake-cache-seul",
     "args": ["dry-run", "--json", "--cwd", "{LAKE}"],
     "lake": True, "cache": True,
     "env": {"LEAN_EXEC_FORCE_BACKENDS": "native"}},
    {"nom": "dry-run-json-lake-cache-ambigu",
     "args": ["dry-run", "--json", "--cwd", "{LAKE}"],
     "lake": True, "cache": True,
     "env": {"LEAN_EXEC_FORCE_BACKENDS": "native,wsl"}},
    {"nom": "dry-run-json-epingle-conforme",
     "args": ["dry-run", "--json", "--cwd", "{LAKE}"],
     "lake": True, "epingle": "native",
     "env": {"LEAN_EXEC_FORCE_BACKENDS": "native,wsl"}},
    {"nom": "dry-run-json-epingle-conflit",
     "args": ["dry-run", "--json", "--cwd", "{LAKE}", "--backend", "wsl"],
     "lake": True, "epingle": "native",
     "env": {"LEAN_EXEC_FORCE_BACKENDS": "native,wsl"}},
    {"nom": "dry-run-json-repin-cache",
     "args": ["dry-run", "--json", "--cwd", "{LAKE}", "--backend", "wsl",
              "--repin"],
     "lake": True, "cache": True, "epingle": "native",
     "env": {"LEAN_EXEC_FORCE_BACKENDS": "native,wsl"}},
    {"nom": "dry-run-json-repin-purge",
     "args": ["dry-run", "--json", "--cwd", "{LAKE}", "--backend", "wsl",
              "--repin"],
     "lake": True, "epingle": "native",
     "env": {"LEAN_EXEC_FORCE_BACKENDS": "native,wsl"}},
    {"nom": "run-registre-illisible",
     "args": ["run", "--json", "--", "{PY}", "-c", "print('bonjour')"],
     "lake": True, "registre_invalide": True},
    {"nom": "run-lake-epingle-natif",
     "args": ["run", "--json", "--", "{PY}", "-c", "print('bonjour')"],
     "lake": True, "env": {"LEAN_EXEC_FORCE_BACKENDS": "native"}},
]


#: Le temoin decrit le backend natif **POSIX** : l'enfant y herite du
#: stdout du parent, donc sa sortie precede la sortie de l'organe. Sous
#: Windows, l'enfant confine **perd** cette sortie (l'organe le documente :
#: capture par fichier, #15666 case 1) — la sortie observee y est
#: structurellement differente et le rejeu n'y a pas de sens.
POSIX_SEULEMENT = pytest.mark.skipif(
    os.name == "nt",
    reason="le temoin decrit le backend natif POSIX ; sous Windows l'enfant "
           "confine n'herite pas du stdout du parent (#15666 case 1)")


def _lake_key(root: Path) -> str:
    return le._lake_key(root)


def _rejouer(spec: dict) -> dict:
    """Rejoue un scenario enregistre et rend sa sortie normalisee."""
    td = Path(tempfile.mkdtemp(prefix="lean_exec_command-"))
    try:
        state = td / "state"
        state.mkdir(parents=True, exist_ok=True)
        proj = None
        if spec.get("lake"):
            proj = td / "lake"
            proj.mkdir(parents=True, exist_ok=True)
            (proj / "lakefile.toml").write_text(
                'name = "t"\nversion = "0.1.0"\n', encoding="utf-8")
            if spec.get("cache"):
                (proj / ".lake" / "build").mkdir(parents=True, exist_ok=True)
            if spec.get("epingle"):
                (state / "backends.json").write_text(
                    json.dumps({_lake_key(proj): {
                        "backend": spec["epingle"],
                        "pinned_at": "2026-01-01T00:00:00Z",
                        "origin": "fixture"}}, indent=2),
                    encoding="utf-8")
            if spec.get("registre_invalide"):
                (state / "backends.json").write_text(
                    "{pas du json", encoding="utf-8")
        # La population native de l'hote est neutralisee cote sous-processus
        # (facade "ps") : le rejeu doit rendre la meme chose sur un runner
        # charge comme sur un poste de travail inerte.
        bin_dir = None
        if os.name != "nt":
            bin_dir = td / "bin"
            _facade_ps(bin_dir)
        env = _env_rejeu(state, spec.get("env"), bin_dir)
        args = [a.replace("{PY}", PY).replace("{LAKE}", str(proj) if proj
                                           else "") for a in spec["args"]]
        cwd = proj if proj is not None else td
        proc = subprocess.run(
            [PY, LEAN_EXEC, *args], env=env, cwd=str(cwd),
            capture_output=True, text=True, timeout=120,
            encoding="utf-8", errors="replace")
        return {
            "rc": proc.returncode,
            "stdout": _normaliser(proc.stdout, state, td),
            "stderr": _normaliser(proc.stderr, state, td),
        }
    finally:
        shutil.rmtree(td, ignore_errors=True)


@POSIX_SEULEMENT
def test_le_contrat_de_la_commande_est_inchange():
    """Le temoin de contrat : la commande rend la MEME chose qu'au dernier
    enregistrement.

    Les cas sont ceux de la matrice enregistree : admission accordee,
    refus de budget, refus de cap avec attente, file pleine, budget de
    threads, choix de backend (lacune, epingle, bascule, cache d'origine
    inconnue, registre illisible). Le dernier enregistrement est celui du
    29/12 (PR #35554, point 3 de #31773) : le motif de verdict sort sur
    stderr dans les DEUX modes. Un changement du contrat se decide et
    s'ecrit ; il ne se constate pas par un temoin rouge.
    """
    golden = json.loads(GOLDEN_PATH.read_text(encoding="utf-8"))
    attendus = {spec["nom"]: spec for spec in golden["scenarios"]}
    assert set(attendus) == {spec["nom"] for spec in SCENARIOS}, (
        "le temoin ne couvre pas exactement la matrice des cas")
    ecarts = []
    for spec in SCENARIOS:
        obtenu = _rejouer(spec)
        attendu = {
            "rc": attendus[spec["nom"]]["rc"],
            "stdout": attendus[spec["nom"]]["stdout"],
            "stderr": attendus[spec["nom"]]["stderr"],
        }
        if obtenu != attendu:
            ecarts.append({
                "nom": spec["nom"],
                "attendu": attendu,
                "obtenu": obtenu,
            })
    assert not ecarts, "\n".join(
        f"{e['nom']} : {e['obtenu']} != {e['attendu']}" for e in ecarts)


def test_le_temoin_couvre_les_decisions_de_la_tranche():
    """Le temoin n'est pas vide : il porte les refus et les choix nommes."""
    golden = json.loads(GOLDEN_PATH.read_text(encoding="utf-8"))
    noms = {spec["nom"] for spec in golden["scenarios"]}
    assert len(noms) >= 10, noms
    tout = " ".join(
        spec["stdout"] + spec["stderr"] for spec in golden["scenarios"])
    assert "run-lake-epingle-natif" in noms
    for attendu in (
        "wait timeout:",
        "queue full:",
        "machine-wide cap",
        "default-policy",
        "epingle=native",
        "cache origine inconnue",
        "registre backends illisible",
        "THREADS=",
    ):
        assert attendu in tout, attendu


@POSIX_SEULEMENT
def test_le_rejeu_ne_depend_pas_de_la_population_native_de_l_hote():
    """Un ``lean`` vivant sur l'hote ne doit pas changer la decision.

    Temoin du defaut : sur un runner charge (deux ``lean`` vivants, PR
    #32002, run 49171603752), le rejeu rendait un refus au lieu de
    l'admission enregistree. Ici on fait vivre un ``lean`` pendant la
    mesure : le scan reel le voit, l'organe ne doit pas le voir.
    """
    if not Path("/bin/sleep").exists():
        pytest.skip("pas de /bin/sleep pour simuler un lean vivant")
    td = Path(tempfile.mkdtemp(prefix="lean_exec_pop-"))
    proc = None
    try:
        faux = td / "lean"
        shutil.copy("/bin/sleep", faux)
        proc = subprocess.Popen([str(faux), "60"])
        # Témoin négatif : l'hôte est RÉELLEMENT chargé, sinon la mesure
        # ne prouverait rien.
        for _ in range(50):
            brut = subprocess.run(["ps", "-eo", "comm="], capture_output=True,
                                  text=True, timeout=30, encoding="utf-8",
                                  errors="replace").stdout
            if "lean" in brut.split():
                break
            time.sleep(0.1)
        else:
            pytest.fail("le lean simule n'est pas visible par ps : "
                        "la mesure serait vide")
        etat = td / "state"
        etat.mkdir(parents=True, exist_ok=True)
        bin_dir = td / "bin"
        _facade_ps(bin_dir)
        env = _env_rejeu(etat, None, bin_dir)
        obtenu = subprocess.run(
            [PY, LEAN_EXEC, "dry-run", "--json"], env=env, cwd=str(td),
            capture_output=True, text=True, timeout=120,
            encoding="utf-8", errors="replace")
        donnees = json.loads(obtenu.stdout)
        assert donnees["population"]["native"] == 0, (
            "la population native de l'hote fuite dans la decision : "
            f"{donnees['population']}")
        assert donnees["granted_jobs"] == 2, (
            "le budget accorde a change : "
            f"{donnees['granted_jobs']}")
    finally:
        if proc is not None:
            proc.terminate()
            try:
                proc.wait(timeout=10)
            except subprocess.TimeoutExpired:
                proc.kill()
        shutil.rmtree(td, ignore_errors=True)
    golden = json.loads(GOLDEN_PATH.read_text(encoding="utf-8"))
    noms = {spec["nom"] for spec in golden["scenarios"]}
    assert len(noms) >= 10, noms
    tout = " ".join(
        spec["stdout"] + spec["stderr"] for spec in golden["scenarios"])
    assert "run-lake-epingle-natif" in noms
    for attendu in (
        "wait timeout:",
        "queue full:",
        "machine-wide cap",
        "default-policy",
        "epingle=native",
        "cache origine inconnue",
        "registre backends illisible",
        "THREADS=",
    ):
        assert attendu in tout, attendu
