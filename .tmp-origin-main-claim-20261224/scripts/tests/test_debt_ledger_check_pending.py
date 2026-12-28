#!/usr/bin/env python3
"""La couche de DECISION de `check_pending` (`debt_ledger_check_pending.py`).

Ce fichier est le temoin de la decomposition de #26364 (T7, second passage) :
la commande `check_pending` delegue a un module PUR ce qu'elle DECIDE (la
validite de la demande, l'ORDRE des gardes de l'outbox, le routage de la
source, le repli fail-CLOSED, le verdict quand le cache est vide), et l'organe
garde les effets (le disque, le depot git, l'horloge, le journal).

Trois temoins y vivent :

* la PURETE, verifiee sur l'ARBRE SYNTAXIQUE du module : ni reseau, ni
  horloge, ni disque, ni journal -- un test negatif montre que le detecteur
  voit un hote de trop ;
* les DECISIONS, une par une, appelees sur des donnees enregistrees ;
* l'UNICITE DE LA DEFINITION : l'organe ne recopie aucune decision, il la
  RELIT dans le module (une seule definition, deux consommateurs), et le
  module ne depend pas de l'organe.

Le contrat de la COMMANDE (code de sortie, stdout, stderr) n'est pas verifie
ici : il est verifie, octet pour octet, par le temoin de contrat de
`scripts/tests/test_debt_ledger_pending.py`, qui est epingle.
"""
from __future__ import annotations

import ast
import contextlib
import io
import sys
from pathlib import Path
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "coordination" / "ledger"))

import debt_ledger  # noqa: E402
import debt_ledger_check_pending as check_pending  # noqa: E402
import debt_ledger_gate as gate  # noqa: E402

HERE = Path(__file__).resolve().parent
COORDINATION = HERE.parent / "coordination" / "ledger"
MODULE_PATH = COORDINATION / "debt_ledger_check_pending.py"
ORGANE_PATH = COORDINATION / "debt_ledger.py"


def _source(path: Path) -> str:
    return path.read_text(encoding="utf-8")


# ---------------------------------------------------------------------------
# 1. LA PURETE -- verifiee sur l'ARBRE SYNTAXIQUE du module
# ---------------------------------------------------------------------------

#: Les hotes interdits : un module pur ne parle a PERSONNE. Ni reseau, ni
#: horloge, ni disque, ni journal -- un `import` suffit a les appeler.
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

#: Les appels interdits : ils n'ont pas besoin d'import pour agir.
APPELS_INTERDITS = frozenset(
    {
        "__import__",
        "compile",
        "eval",
        "exec",
        "exit",
        "input",
        "open",
        "print",
        "quit",
    }
)


def _nom_du_callee(noeud: ast.expr) -> str:
    """Le nom lisible d'un calleur : `open`, `os.getcwd`, `a.b.c`."""
    if isinstance(noeud, ast.Name):
        return noeud.id
    if isinstance(noeud, ast.Attribute):
        prefixe = _nom_du_callee(noeud.value)
        return f"{prefixe}.{noeud.attr}" if prefixe else noeud.attr
    return ""


def _hotes(source: str) -> list[str]:
    """Les hotes que le source UTILISE -- lus sur l'arbre syntaxique.

    On regarde l'arbre, pas le texte : un appel ecrit avec un espace avant la
    parenthese resterait invisible a une recherche de chaine, et un `print`
    cache dans une constante ne serait pas un appel.
    """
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


def _imports(source: str) -> list[str]:
    """Les imports du module, lus par AST : la frontiere se voit sur le code."""
    trouves: list[str] = []
    for noeud in ast.parse(source).body:
        if isinstance(noeud, ast.Import):
            trouves.extend(alias.name for alias in noeud.names)
        elif isinstance(noeud, ast.ImportFrom):
            trouves.append(noeud.module or "")
    return trouves


def _fonctions_de(source: str) -> set[str]:
    """Les fonctions definies au premier niveau d'un source."""
    return {
        noeud.name
        for noeud in ast.parse(source).body
        if isinstance(noeud, (ast.FunctionDef, ast.AsyncFunctionDef))
    }


def test_le_module_ne_parle_a_personne():
    """Le module est PUR : ni reseau, ni horloge, ni disque, ni journal.

    Le garde est sur l'ARBRE SYNTAXIQUE : un import interdit, ou un appel
    interdit (`open`, `print`...), est vu meme cache dans une constante.
    """
    trouves = _hotes(_source(MODULE_PATH))
    assert not trouves, f"le module parle au monde : {trouves}"


def test_le_detecteur_de_purete_voit_un_hote_de_trop():
    """Temoin NEGATIF : le detecteur doit voir un second hote s'il y en a un.

    Sans ce temoin, un detecteur qui ne detecte rien passerait le test
    precedent -- le garde ne vaudrait rien.
    """
    faux = "import subprocess\nimport socket\nopen('x')\nprint('y')\n"
    trouves = _hotes(faux)
    assert "import subprocess" in trouves
    assert "import socket" in trouves
    assert "appel open()" in trouves
    assert "appel print()" in trouves
    assert not _hotes("x = 1\n")


def test_le_module_ne_depend_pas_de_l_organe():
    """Le module ne doit RIEN attendre de l'organe : il ne l'importe pas.

    Un module qui importerait l'organe aurait un cycle (l'organe l'importe),
    et le test de purete ne vaudrait plus rien.
    """
    imports = _imports(_source(MODULE_PATH))
    assert "debt_ledger" not in imports, imports


def test_le_module_ne_relit_que_le_coeur_pur_de_la_gate():
    """Le module PUR de la gate est sa seule dependance de projet.

    Il le RELIT au lieu de le recopier : une seule definition des verdicts,
    deux consommateurs (l'organe et ce module).
    """
    imports = [
        nom for nom in _imports(_source(MODULE_PATH)) if not nom.startswith("__")
    ]
    projets = [
        nom
        for nom in imports
        if "." not in nom and nom not in {"dataclasses", "typing"}
    ]
    assert projets == ["debt_ledger_gate"], projets
    # Et le coeur de la gate est lui-meme pur : la purete est transitive.
    assert not _hotes(_source(COORDINATION / "debt_ledger_gate.py"))


def test_les_decisions_ont_une_seule_definition():
    """L'organe ne RECOPIE aucune decision : il la RELIT dans le module.

    Si l'organe red definissait une decision, il y aurait deux definitions a
    faire diverger -- c'est exactement ce que la tranche doit supprimer.
    """
    symbols = _fonctions_de(_source(MODULE_PATH))
    assert symbols, "le module ne definit aucune decision"
    organe = _fonctions_de(_source(ORGANE_PATH))
    doublons = symbols & organe
    assert not doublons, (
        f"decision(s) redefinie(s) dans l'organe : {sorted(doublons)}"
    )


def test_l_organe_lit_les_decisions_dans_le_module():
    """L'organe et le test partagent le MEME module : une seule definition.

    Ce n'est pas une copie de code qu'on verrait a l'oeil : c'est l'objet
    `sys.modules` qui est compare.
    """
    assert debt_ledger.check_pending is check_pending


# ---------------------------------------------------------------------------
# 2. LA DEMANDE -- les refus
# ---------------------------------------------------------------------------


def test_un_registre_que_la_commande_ne_sait_pas_lire_est_refuse():
    refus = check_pending.usage_refusal(
        "issue-debt", "gpu-reservation", "myia-ai-01#gpu2"
    )
    assert refus is not None
    assert refus.message == (
        "ERROR: check_pending only supports ledger='gpu-reservation', "
        "got 'issue-debt'"
    )
    assert refus.exit_code == 2


def test_une_entite_absente_est_refusee():
    refus = check_pending.usage_refusal("gpu-reservation", "gpu-reservation", "")
    assert refus is not None
    assert refus.message == "ERROR: --entity is required (e.g. 'myia-ai-01#gpu2')"
    assert refus.exit_code == 2


def test_une_demande_recevable_ne_refuse_rien():
    assert (
        check_pending.usage_refusal(
            "gpu-reservation", "gpu-reservation", "myia-ai-01#gpu2"
        )
        is None
    )


def test_le_refus_de_l_entite_porte_son_motif():
    """Une erreur d'observation porte son motif et son detail."""
    refus = check_pending.entity_refusal(
        SimpleNamespace(
            reason="UNKNOWN_MACHINE", detail="machine 'myia-zz-99' hors roster"
        )
    )
    assert refus.message == "ERROR UNKNOWN_MACHINE: machine 'myia-zz-99' hors roster"
    assert refus.exit_code == 2


def test_le_refus_de_forme_porte_le_motif():
    """Une erreur de FORME n'a pas de motif : elle est nommee comme telle."""
    refus = check_pending.entity_refusal(
        ValueError("entity 'myia-ai-01#gpuX' does not match '<machine>#gpu<n>'")
    )
    assert refus.message == (
        "ERROR entity_mismatch: entity 'myia-ai-01#gpuX' does not match "
        "'<machine>#gpu<n>'"
    )
    assert refus.exit_code == 2


# ---------------------------------------------------------------------------
# 3. LA GARDE DE L'OUTBOX -- l'ORDRE des deux gardes
# ---------------------------------------------------------------------------


def test_un_fichier_illisible_l_emporte_sur_le_compte():
    verdict = check_pending.outbox_verdict(
        [{"path": "/etat/spool/zz-bad.json", "reason": "unparsable_envelope"}],
        lambda: (3, "2026-09-17T18:00:00Z"),
        "/etat/spool",
    )
    assert verdict is not None
    assert verdict.verdict == gate.VERDICT_UNREADABLE_SPOOL
    assert verdict.reason == "/etat/spool/zz-bad.json (unparsable_envelope)"
    assert verdict.exit_code == 1


def test_le_compte_n_est_pas_demande_quand_un_fichier_est_illisible():
    """L'ORDRE EST STRUCTUREL : un decompte qui leve ne masque pas le verdict.

    Compter le spool peut lever sur une enveloppe lisible dont l'horodatage
    ne se lit pas. Le verdict UNREADABLE_SPOOL, qui nomme le fichier a
    reparer, doit alors etre rendu quand meme -- donc le compte n'est pas
    demande du tout.
    """
    demande: list[str] = []

    def _compte() -> tuple[int, str | None]:
        demande.append("compte")
        raise AssertionError("le compte ne doit pas etre demande")

    verdict = check_pending.outbox_verdict(
        [{"path": "/etat/spool/zz-bad.json", "reason": "unparsable_envelope"}],
        _compte,
        "/etat/spool",
    )
    assert verdict is not None
    assert verdict.verdict == gate.VERDICT_UNREADABLE_SPOOL
    assert demande == []


def test_le_backlog_non_poste_parle_quand_l_outbox_est_sain():
    verdict = check_pending.outbox_verdict(
        [], lambda: (2, "2026-09-17T18:00:00Z"), "/etat/spool"
    )
    assert verdict is not None
    assert verdict.verdict == gate.VERDICT_UNPOSTED
    assert verdict.pending == 2
    assert verdict.exit_code == 1


def test_un_outbox_sain_ne_retient_rien():
    assert check_pending.outbox_verdict([], lambda: (0, None), "/etat/spool") is None


# ---------------------------------------------------------------------------
# 4. LE ROUTAGE DE LA SOURCE
# ---------------------------------------------------------------------------


def test_seule_la_source_local_vise_le_cache():
    assert check_pending.source_is_local(check_pending.SOURCE_LOCAL)
    assert not check_pending.source_is_local(check_pending.SOURCE_GIT)
    assert not check_pending.source_is_local(check_pending.SOURCE_AUTO)


def test_la_source_local_n_est_pas_fail_closed():
    """Le comportement historique : sans snapshot, le verdict est NO_OBS."""
    route = check_pending.local_snapshot_route()
    assert route.source == "local"
    assert route.fail_closed is False


# ---------------------------------------------------------------------------
# 5. LA BRANCHE DISTANTE
# ---------------------------------------------------------------------------


def test_le_motif_du_depot_illisible_est_nomme():
    assert check_pending.no_repo() == (
        "aucun depot git lisible (git rev-parse --show-toplevel a echoue)"
    )


def test_l_etat_lu_rend_son_verdict_avec_sa_source():
    verdict = check_pending.branch_verdict("HOLD", "held by x", None, None)
    assert verdict.verdict == "HOLD"
    assert verdict.reason == "held by x"
    assert verdict.source == "git"
    assert verdict.exit_code == 1


def test_un_ref_perime_ne_donne_qu_un_diagnostic():
    """Le fetch a echoue : le ref n'autorise rien, il se nomme."""
    verdict = check_pending.branch_verdict(
        "RELEASED", "last state=released", "fetch impossible", "abc1234"
    )
    assert verdict.verdict == gate.VERDICT_UNREADABLE
    assert verdict.extra["stale_ref"]["verdict"] == "RELEASED"
    assert verdict.extra["stale_ref"]["sha"] == "abc1234"
    assert verdict.exit_code == 1


def test_un_sha_illisible_est_nome_sans_inventer():
    verdict = check_pending.branch_verdict("RELEASED", "r", "fetch impossible", None)
    assert check_pending.UNKNOWN_SHA in verdict.reason


# ---------------------------------------------------------------------------
# 6. LE REPLI -- la branche dediee est illisible
# ---------------------------------------------------------------------------


def test_le_repli_demande_le_git_refuse():
    decision = check_pending.fallback(
        "git", "reseau coupe", gate.REMOTE_UNKNOWN, "gpu-ledger", "ops/gpu-ledger"
    )
    assert decision.verdict is not None
    assert decision.verdict.verdict == gate.VERDICT_UNREADABLE
    assert "source git indisponible" in decision.verdict.reason
    assert decision.route is None


def test_le_repli_auto_refuse_quand_la_branche_existe():
    """La branche porte peut-etre le hold d'une autre machine : fail-CLOSED."""
    decision = check_pending.fallback(
        "auto", "injoignable", gate.REMOTE_EXISTS, "gpu-ledger", "ops/gpu-ledger"
    )
    assert decision.verdict is not None
    assert decision.verdict.verdict == gate.VERDICT_UNREADABLE
    assert "EXISTE" in decision.verdict.reason
    assert decision.route is None


def test_le_repli_auto_refuse_quand_le_remote_est_inconnu():
    decision = check_pending.fallback(
        "auto", "injoignable", gate.REMOTE_UNKNOWN, "gpu-ledger", "ops/gpu-ledger"
    )
    assert decision.verdict is not None
    assert decision.verdict.verdict == gate.VERDICT_UNREADABLE
    assert "est INCONNUE" in decision.verdict.reason
    assert decision.route is None


def test_le_repli_auto_accepte_le_cache_si_la_branche_n_a_jamais_ete_publiee():
    decision = check_pending.fallback(
        "auto",
        "branche gpu-ledger/ops/gpu-ledger absente",
        gate.REMOTE_ABSENT,
        "gpu-ledger",
        "ops/gpu-ledger",
    )
    assert decision.verdict is None
    assert decision.route is not None
    assert decision.route.source == "local (branche gpu-ledger/ops/gpu-ledger absente)"
    assert decision.route.fail_closed is True


# ---------------------------------------------------------------------------
# 7. LE CACHE LOCAL VIDE
# ---------------------------------------------------------------------------


def test_un_cache_vide_est_inconnu_du_repli():
    verdict = check_pending.missing_snapshot(
        "/etat/snapshot.json",
        "local (branche gpu-ledger/ops/gpu-ledger absente)",
        True,
    )
    assert verdict.verdict == gate.VERDICT_UNREADABLE
    assert verdict.reason == "no snapshot at /etat/snapshot.json"
    assert verdict.source == "local (branche gpu-ledger/ops/gpu-ledger absente)"
    assert verdict.exit_code == 1


def test_un_cache_vide_demande_explicitement_reste_neutre():
    verdict = check_pending.missing_snapshot("/etat/snapshot.json", "local", False)
    assert verdict.verdict == "NO_OBS"
    assert verdict.reason == "no snapshot at /etat/snapshot.json"
    assert verdict.exit_code == 0


# ---------------------------------------------------------------------------
# 8. L'ORGANE -- la delegation se voit dans le resultat
# ---------------------------------------------------------------------------


def _run_cli(argv: list[str]) -> tuple[int, str, str]:
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        rc = debt_ledger.main(argv)
    return rc, out.getvalue(), err.getvalue()


def test_l_organe_refuse_le_registre_que_le_module_refuse():
    """Le refus de l'organe vient du module, au mot pres.

    Ce n'est pas le contrat complet (le temoin epingle le verifie octet par
    octet) : c'est le lien entre la decision pure et son effet.
    """
    rc, out, err = _run_cli(
        ["check_pending", "--ledger", "issue-debt", "--entity", "myia-ai-01#gpu2"]
    )
    refus = check_pending.usage_refusal(
        "issue-debt", "gpu-reservation", "myia-ai-01#gpu2"
    )
    assert refus is not None
    assert rc == refus.exit_code
    assert err == refus.message + "\n"
    assert out == ""


def test_le_refus_de_l_entite_passe_par_le_module():
    rc, out, err = _run_cli(["check_pending", "--entity", "myia-ai-01#gpuX"])
    assert rc == 2
    assert err.startswith("ERROR entity_mismatch: ")
    assert out == ""


# ---------------------------------------------------------------------------
# 9. L'ORDRE RESTAURE -- le verdict UNREADABLE_SPOOL passe avant le compte
# ---------------------------------------------------------------------------


def test_le_verdict_illisible_passe_avant_le_compte_du_spool(tmp_path, monkeypatch):
    """Un fichier illisible est nomme MEME si le compte du spool peut lever.

    Le comportement historique : la commande rend le verdict UNREADABLE_SPOOL
    (qui nomme chaque fichier illisible) AVANT de compter les enveloppes
    saines. Compter d'abord peut lever `UNREADABLE_INPUT` sur une enveloppe
    lisible dont l'horodatage ne se lit pas -- le verdict qui nomme le
    fichier a reparer ne serait alors jamais rendu, et l'appelant ne verrait
    qu'une erreur generique.
    """
    spool = tmp_path / "state" / debt_ledger.GPU_RESERVATION / "spool"
    spool.mkdir(parents=True)
    # Un fichier illisible : la garde UNREADABLE_SPOOL doit le nommer.
    (spool / "zz-bad.json").write_text("[OBS] []", encoding="utf-8")
    # Une enveloppe lisible dont l'horodatage ne se lit pas : le compte doit
    # lever sur elle, et le verdict illisible doit quand meme etre rendu.
    (spool / "aa-good.json").write_text(
        '[OBS] {"ledger":"gpu-reservation","observation_id":"obs-1",'
        '"observed_at":"pas-un-horodatage"}',
        encoding="utf-8",
    )

    stat_reel = Path.stat

    def _stat_qui_echoue(chemin, *args, **kwargs):
        if chemin.name == "aa-good.json":
            raise PermissionError(13, "Permission denied", str(chemin))
        return stat_reel(chemin, *args, **kwargs)

    monkeypatch.setattr(Path, "stat", _stat_qui_echoue)

    rc, out, err = _run_cli(
        [
            "check_pending",
            "--ledger",
            debt_ledger.GPU_RESERVATION,
            "--entity",
            "myia-ai-01#gpu2",
            "--state-dir",
            str(tmp_path / "state"),
            "--now",
            "2026-10-09T12:00:00Z",
            "--source",
            "local",
        ]
    )
    assert rc == 1
    assert out.startswith(f"{gate.VERDICT_UNREADABLE_SPOOL}  myia-ai-01#gpu2  ")
    assert "zz-bad.json" in out
    assert "UNREADABLE_INPUT" not in err
    assert err == ""
