"""Tests hermetiques de l'installateur merge_ready (Q40) -- aucun schtasks reel.

La discipline UAC du depot exige que le dry-run imprime la commande schtasks
exacte SANS l'executer : le test verifie les deux moities (la commande est
imprimee, aucun sous-processus n'est lance). Depuis le lanceur masque
(audit de flotte 2026-09-24), le dry-run couvre AUSSI le contenu du .vbs,
sans jamais l'ecrire.
"""

import importlib.util
import json
import subprocess
import sys
import threading
from pathlib import Path, PureWindowsPath

import pytest

HERE = Path(__file__).resolve().parent
INSTALLER_PATH = HERE.parent / "coordination" / "install_merge_ready_task.py"
_spec = importlib.util.spec_from_file_location(
    "install_merge_ready_task_under_test", INSTALLER_PATH
)
imod = importlib.util.module_from_spec(_spec)
sys.modules["install_merge_ready_task_under_test"] = imod
_spec.loader.exec_module(imod)


def _redirect_cablage(monkeypatch, tmp_path):
    """Pointe LOG_DIR/VBS_PATH sous tmp_path : aucun test d'ecriture ne
    touche le vrai %LOCALAPPDATA% de la machine, et aucun lot ne part."""
    base = tmp_path / "cablage"
    monkeypatch.setattr(imod, "LOG_DIR", base / "logs")
    monkeypatch.setattr(imod, "VBS_PATH", base / "run_hidden.vbs")
    monkeypatch.setattr(imod, "tour_de_lot", lambda repo, fh: "[lot] simule")
    return base


def test_build_schtasks_toutes_les_20_minutes():
    # Adapte (audit de flotte 2026-09-24) : ce test affirmait que le /TR
    # executait python.exe (install_merge_ready_task.py --run) ; l'action
    # est desormais wscript + lanceur VBS, la commande python vit dans le
    # .vbs (voir test_vbs_...).
    cmd = imod.build_schtasks_install(imod.task_action(), 20)
    assert cmd[0:3] == ["schtasks", "/Create", "/F"]
    assert cmd[cmd.index("/TN") + 1] == imod.TASK_NAME
    assert cmd[cmd.index("/SC") + 1] == "MINUTE"
    assert cmd[cmd.index("/MO") + 1] == "20"
    tr = cmd[cmd.index("/TR") + 1]
    assert "wscript.exe" in tr
    assert "//B" in tr and "//Nologo" in tr
    assert "run_hidden.vbs" in tr


def test_tr_quote_chaque_element_pas_la_ligne_entiere():
    # Regression mesuree le 2026-09-24 : /TR "python.exe script.py --run ..."
    # enregistrait la ligne ENTIERE comme nom d'executable ; la tache echouait
    # a chaque tour avec 0x80070002 sans rien journaliser.
    cmd = [r"C:\Program Files\Py\python.exe", r"D:\repo\x.py", "--run"]
    line = imod.build_schtasks_install(cmd, 20)
    tr = line[line.index("/TR") + 1]
    assert tr == r'"C:\Program Files\Py\python.exe" D:\repo\x.py --run'
    assert tr != '"' + " ".join(cmd) + '"'


def test_vbs_masque_la_commande_et_remonte_le_code_de_sortie(tmp_path):
    # Un repo AVEC espace force list2cmdline a quoter : les guillemets
    # doivent etre doubles dans le literal VBScript.
    repo = tmp_path / "repo avec espace"
    content = imod.vbs_content(repo)
    cmdline = subprocess.list2cmdline(imod.task_command(repo))
    escaped = cmdline.replace('"', '""')
    assert f'"{escaped}"' in content
    assert ", 0, True)" in content
    assert "WScript.Quit" in content
    content.encode("ascii")  # wscript lit les .vbs en ANSI


def test_vbs_refuse_une_commande_non_ascii(tmp_path):
    # Un .vbs ANSI portant un accent casserait la ligne de commande
    # silencieusement : refus fort plutot que lanceur casse.
    accent = chr(233)  # 'e' accentue
    with pytest.raises(ValueError, match="ASCII"):
        imod.vbs_content(tmp_path / ("depot" + accent))


def test_dry_run_imprime_la_commande_sans_l_executer(tmp_path, capsys, monkeypatch):
    def boom(cmd, **kw):
        raise AssertionError(
            "aucun sous-processus ne doit etre lance en --dry-run : "
            + str(cmd)
        )

    monkeypatch.setattr(imod, "_run", boom)
    monkeypatch.setattr(imod.subprocess, "run", boom)
    base = _redirect_cablage(monkeypatch, tmp_path)
    rc = imod.main(["--dry-run", "--repo", str(tmp_path / "repo")])
    out = capsys.readouterr().out
    assert rc == 0
    assert "schtasks" in out
    assert "/Create" in out
    assert "/SC" in out and "MINUTE" in out
    assert "/MO" in out and " 20" in out
    assert "DRY-RUN" in out
    # le /TR cible wscript (pas python.exe), et le contenu VBS est imprime
    assert "wscript.exe" in out and "//B" in out and "//Nologo" in out
    assert "run_hidden.vbs" in out
    assert ", 0, True)" in out and "WScript.Quit" in out
    assert "install_merge_ready_task.py" in out and "--run" in out
    # RIEN n'est ecrit : ni le lanceur, ni meme son repertoire
    assert not (base / "run_hidden.vbs").exists()
    assert not base.exists()


def test_install_refuse_organe_absent(tmp_path, capsys, monkeypatch):
    def boom(cmd, **kw):
        raise AssertionError("un depot vide ne doit jamais atteindre schtasks")

    monkeypatch.setattr(imod, "_run", boom)
    _redirect_cablage(monkeypatch, tmp_path)
    repo = tmp_path / "vide"  # sans scripts/coordination/merge_ready.py
    rc = imod.main(["--install", "--repo", str(repo)])
    assert rc == 2
    assert "REFUSE" in capsys.readouterr().err
    assert not imod.VBS_PATH.exists()


class _Res:
    def __init__(self, rc=0, out="", err=""):
        self.returncode, self.stdout, self.stderr = rc, out, err


def _scripted(answers):
    calls = []

    def fake(cmd, **kw):
        calls.append(cmd)
        for key, res in answers:
            if key in cmd:
                return res
        return _Res()

    return fake, calls


def test_install_ecrit_le_vbs_puis_enregistre(tmp_path, capsys, monkeypatch):
    repo = tmp_path / "repo"
    organ = repo / "scripts" / "coordination" / "merge_ready.py"
    organ.parent.mkdir(parents=True)
    organ.write_text("# stub d'organe\n", encoding="ascii")
    base = _redirect_cablage(monkeypatch, tmp_path)
    seen = {}

    def fake(cmd, **kw):
        if "schtasks" in cmd:
            seen["tr"] = cmd[cmd.index("/TR") + 1]
            # le lanceur doit exister AVANT l'inscription : la tache ne
            # doit jamais pointer vers un fichier absent
            seen["vbs_premier"] = imod.VBS_PATH.exists()
        return _Res()

    monkeypatch.setattr(imod, "_run", fake)
    rc = imod.main(["--install", "--repo", str(repo)])
    assert rc == 0
    vbs = base / "run_hidden.vbs"
    assert vbs.is_file()
    content = vbs.read_text(encoding="ascii")
    assert "install_merge_ready_task.py" in content and "--run" in content
    assert ", 0, True)" in content and "WScript.Quit" in content
    assert seen["vbs_premier"] is True
    assert "wscript.exe" in seen["tr"]
    assert "//B" in seen["tr"] and "run_hidden.vbs" in seen["tr"]
    # La propriete voulue porte sur le PROGRAMME invoque (wscript, pas
    # python.exe en direct), pas sur la chaine entiere : sur un Python
    # installe via le Store, ``tmp_path`` traverse
    # ``...\PythonSoftwareFoundation.Python.3.13_...``, et chercher "python"
    # dans toute la ligne rougit a tort sur ces machines-la uniquement
    # (constate le 2026-11-01, suite complete sur po-2025 : 2 echecs sur
    # 10926 tests, dont celui-ci).
    assert "python" not in seen["tr"].split()[0].lower()


def test_uninstall_supprime_tache_et_lanceur(tmp_path, capsys, monkeypatch):
    base = _redirect_cablage(monkeypatch, tmp_path)
    base.mkdir(parents=True)
    imod.VBS_PATH.write_text("' stub\n", encoding="ascii")
    fake, calls = _scripted([])
    monkeypatch.setattr(imod, "_run", fake)
    rc = imod.main(["--uninstall"])
    assert rc == 0
    assert any("/Delete" in c for c in calls)
    assert not imod.VBS_PATH.exists()
    assert "lanceur supprime" in capsys.readouterr().out


def test_uninstall_echoue_garde_le_lanceur(tmp_path, monkeypatch):
    # si schtasks /Delete echoue, la tache vit encore : son lanceur aussi.
    base = _redirect_cablage(monkeypatch, tmp_path)
    base.mkdir(parents=True)
    imod.VBS_PATH.write_text("' stub\n", encoding="ascii")
    fake, _ = _scripted([("/Delete", _Res(rc=1, err="acces refuse"))])
    monkeypatch.setattr(imod, "_run", fake)
    rc = imod.main(["--uninstall"])
    assert rc == 2
    assert imod.VBS_PATH.exists()


def test_sync_repo_refuse_hors_main(tmp_path, monkeypatch):
    fake, calls = _scripted([("rev-parse", _Res(out="feat/x"))])
    monkeypatch.setattr(imod, "_run", fake)
    ok, msg = imod.sync_repo(tmp_path)
    assert not ok and "pas sur main" in msg
    assert not any("fetch" in c or "merge" in c for c in calls)


def test_sync_repo_siege_detache_avance_sur_origin_main(tmp_path, monkeypatch):
    # Le worktree dedie d'ai-01 ne peut pas porter `main` (tenue par le
    # checkout principal) : il est detache, et c'est son etat nominal.
    fake, calls = _scripted([("rev-parse", _Res(out="HEAD"))])
    monkeypatch.setattr(imod, "_run", fake)
    ok, _ = imod.sync_repo(tmp_path)
    assert ok
    assert any("fetch" in c for c in calls)
    assert any("--is-ancestor" in c for c in calls)
    assert any("checkout" in c and "--detach" in c for c in calls)
    assert not any("--ff-only" in c for c in calls)


def test_sync_repo_siege_detache_refuse_commits_locaux(tmp_path, monkeypatch):
    # HEAD detache hors d'origin/main : des commits locaux seraient abandonnes.
    fake, calls = _scripted(
        [("rev-parse", _Res(out="HEAD")), ("--is-ancestor", _Res(rc=1))]
    )
    monkeypatch.setattr(imod, "_run", fake)
    ok, msg = imod.sync_repo(tmp_path)
    assert not ok and "is-ancestor" in msg
    assert not any("checkout" in c for c in calls)


def test_sync_repo_refuse_depot_modifie(tmp_path, monkeypatch):
    fake, calls = _scripted(
        [("rev-parse", _Res(out="main")), ("status", _Res(out=" M scripts/x.py"))]
    )
    monkeypatch.setattr(imod, "_run", fake)
    ok, msg = imod.sync_repo(tmp_path)
    assert not ok and "modifications" in msg
    assert not any("merge" in c for c in calls)


def test_sync_repo_fast_forward_sur_main(tmp_path, monkeypatch):
    fake, calls = _scripted([("rev-parse", _Res(out="main"))])
    monkeypatch.setattr(imod, "_run", fake)
    ok, _ = imod.sync_repo(tmp_path)
    assert ok
    assert any("fetch" in c for c in calls)
    assert any("--ff-only" in c for c in calls)


def _no_sleep(_s):
    pass


def test_sync_repo_verrou_puis_succes(tmp_path, monkeypatch):
    # Un verrou de ref suivi d'un succes : le tour est accepte.
    lock = _Res(rc=1, err="cannot lock ref 'refs/remotes/origin/main': is at aaa but expected bbb")
    fake, calls = _scripted([("rev-parse", _Res(out="main")), ("fetch", lock)])
    real_fake = fake
    count = [0]

    def adaptive(cmd, **kw):
        calls.append(cmd)
        for key, res in [("rev-parse", _Res(out="main"))]:
            if key in cmd:
                return res
        if "fetch" in cmd:
            count[0] += 1
            if count[0] == 1:
                return lock
            return _Res()
        return _Res()

    monkeypatch.setattr(imod, "_run", adaptive)
    ok, _ = imod.sync_repo(tmp_path, _sleep=_no_sleep)
    assert ok
    assert count[0] == 2


def test_sync_repo_trois_verrous_refuse(tmp_path, monkeypatch):
    # Trois verrous consecutifs : refus avec le nombre de tentatives.
    lock = _Res(rc=1, err="cannot lock ref 'refs/remotes/origin/main'")
    count = [0]

    def adaptive(cmd, **kw):
        for key, res in [("rev-parse", _Res(out="main"))]:
            if key in cmd:
                return res
        if "fetch" in cmd:
            count[0] += 1
            return lock
        return _Res()

    monkeypatch.setattr(imod, "_run", adaptive)
    ok, msg = imod.sync_repo(tmp_path, _sleep=_no_sleep)
    assert not ok
    assert "3 tentatives" in msg
    assert count[0] == 3


def test_sync_repo_erreur_reseau_refuse_au_premier_essai(tmp_path, monkeypatch):
    # Une erreur reseau (pas un verrou) : refus immediat, une seule tentative.
    net = _Res(rc=1, err="Could not resolve host: github.com")
    count = [0]

    def adaptive(cmd, **kw):
        for key, res in [("rev-parse", _Res(out="main"))]:
            if key in cmd:
                return res
        if "fetch" in cmd:
            count[0] += 1
            return net
        return _Res()

    monkeypatch.setattr(imod, "_run", adaptive)
    ok, msg = imod.sync_repo(tmp_path, _sleep=_no_sleep)
    assert not ok
    assert "Could not resolve" in msg
    assert count[0] == 1


def test_tache_lance_l_installateur_du_depot_cible(tmp_path):
    # La tache doit executer le wrapper du depot synchronise, pas celui du
    # checkout d'ou l'installation a ete lancee.
    cmd = imod.task_command(tmp_path)
    assert cmd[1] == str(tmp_path / "scripts" / "coordination" / "install_merge_ready_task.py")


def test_run_lance_l_organe_depuis_le_depot(tmp_path, monkeypatch):
    # La tache planifiee demarre hors depot ; les organes appeles par
    # merge_ready lisent git sans -C. L'organe doit donc tourner avec
    # cwd=depot, sinon check_slot_reservation sort en rc=2.
    _redirect_cablage(monkeypatch, tmp_path)
    monkeypatch.setattr(imod, "sync_repo", lambda repo: (True, "origin/main"))
    seen = {}

    def fake_popen(cmd, **kw):
        seen.update(kw)
        seen["cmd"] = cmd
        return _FauxPopen(cmd)

    monkeypatch.setattr(imod.subprocess, "Popen", fake_popen)
    assert imod.cmd_run(tmp_path) == 0
    assert seen.get("cwd") == str(tmp_path)


class _FauxPopen:
    """Enfant simule : `wait` leve `TimeoutExpired` une fois (battement de
    coeur), puis rend. Le code de sortie est 0."""

    def __init__(self, cmd, **kw):
        self.cmd = cmd
        self.kw = kw
        self.returncode = 0
        self.waits = 0

    def wait(self, timeout=None):
        self.waits += 1
        if self.waits == 1:
            raise subprocess.TimeoutExpired(cmd=self.cmd, timeout=timeout)
        return self.returncode


def test_l_enfant_est_lance_sans_buffer(tmp_path, monkeypatch):
    # La sortie standard d'un process Python redirigee vers un FICHIER est
    # bufferisee par blocs : sans `-u`, rien n'atteint le journal avant la
    # sortie de l'enfant (mesure du 22/11 : 0 octet a 0,35 s, 27 a la fin ;
    # avec `-u`, 18 octets a 0,35 s). Issue #28005.
    _redirect_cablage(monkeypatch, tmp_path)
    monkeypatch.setattr(imod, "sync_repo", lambda repo: (True, "origin/main"))
    seen = {}

    def fake_popen(cmd, **kw):
        seen["cmd"] = cmd
        return _FauxPopen(cmd)

    monkeypatch.setattr(imod.subprocess, "Popen", fake_popen)
    assert imod.cmd_run(tmp_path) == 0
    assert "-u" in seen["cmd"]


def test_le_journal_avance_pendant_la_passe(tmp_path, monkeypatch):
    # Le controle d'hygiene lit l'AGE du journal : un journal muet pendant
    # une passe de 4 h passe pour muet alors que la passe vit (mesure du
    # 22/11 : « journal muet depuis 256 min », py-spy dans
    # `mergeable_state_and_head` -> `sleep`). Le lanceur ecrit donc un
    # battement de coeur, VIDE, tant que l'enfant tourne.
    _redirect_cablage(monkeypatch, tmp_path)
    monkeypatch.setattr(imod, "sync_repo", lambda repo: (True, "origin/main"))
    monkeypatch.setattr(imod, "HEARTBEAT_S", 0.01)
    monkeypatch.setattr(
        imod.subprocess, "Popen", lambda cmd, **kw: _FauxPopen(cmd)
    )
    assert imod.cmd_run(tmp_path) == 0
    texte = imod.log_path_for().read_text(encoding="utf-8")
    assert "passe en cours" in texte
    # La ligne de fin reste la DERNIERE : le controle d'hygiene la lit.
    derniere = texte.rstrip().splitlines()[-1]
    assert "run end rc=0" in derniere, derniere


# --- le pas de lot avant la passe (#25510) ----------------------------------------


@pytest.mark.parametrize("scenario, attendu", [
    ("rend", "[lot] lot/x parti"),
    ("bloque", "[lot] ERREUR : plus de"),
])
def test_le_pas_de_lot_ecrit_au_journal_et_ne_bloque_pas(tmp_path, monkeypatch, scenario, attendu):
    def fake_run(cmd, **kw):
        # `--auto` : c'est la variable de depot qui decide, pas la tache.
        assert cmd[2:] == [str(tmp_path / "scripts" / "ci" / "lot_reel.py"), "tour", "--auto"]
        assert kw["cwd"] == str(tmp_path)
        if scenario == "bloque":
            raise subprocess.TimeoutExpired(cmd=cmd, timeout=kw["timeout"])
        # Pas de tube : un `gh` survivant au processus coupe retiendrait la passe.
        kw["stdout"].write("[lot] lot/x parti\n")
        return _Res()

    monkeypatch.setattr(imod.subprocess, "run", fake_run)
    journal = tmp_path / "tache.log"
    with journal.open("w", encoding="utf-8") as fh:
        imod.tour_de_lot(tmp_path, fh)
    assert attendu in journal.read_text(encoding="utf-8")


# --- miroir du journal (23/11) ----------------------------------------------------
#
# Mesure du 2026-11-23 : l'organe ecrit son stdout APRES sa boucle (une
# impression par PR, en fin de run). Le run du 23/11 a evalue 191 PRs entre
# 00:36Z et 06:38Z ; le journal de la tache pesait 76 octets a 08:00Z. Le
# miroir lit le journal de l'organe PENDANT le run et ecrit une ligne par PR
# dans le journal de la tache, avec la duree de l'evaluation.


def _ligne_journal(ts: str, pr: int, verdict: str, reason: str) -> str:
    return json.dumps(
        {"ts": ts, "pr": pr, "verdict": verdict, "reason": reason}
    ) + "\n"


def test_le_miroir_ecrit_une_ligne_par_pr_avec_la_duree(tmp_path):
    journal = tmp_path / "journal.jsonl"
    journal.write_text(
        _ligne_journal("2026-11-23T00:36:10Z", 28144, "skipped", "draft")
        + _ligne_journal("2026-11-23T00:38:10Z", 28145, "merged", "")
        + _ligne_journal(
            "2026-11-23T00:39:10Z", 28146, "skipped", "no-coordinator-approval"
        ),
        encoding="utf-8",
    )
    log = tmp_path / "run.log"
    stop = threading.Event()
    stop.set()
    with log.open("a", encoding="utf-8") as fh:
        mirrored = imod.mirror_journal(journal, fh, 0, stop, poll_s=0.01)
    lines = [
        l
        for l in log.read_text(encoding="utf-8").splitlines()
        if l.startswith("journal :")
    ]
    assert mirrored == 3
    assert len(lines) == 3
    assert lines[0].startswith("journal : PR #28144 skipped -- draft")
    # La premiere ligne d'un passage n'a pas de predecesseur : son cout n'est
    # pas mesurable, il n'est pas invente.
    assert "duree n.d." in lines[0]
    assert lines[1].startswith("journal : PR #28145 merged")
    assert "duree 120.0 s" in lines[1]
    assert "duree 60.0 s" in lines[2]


def test_le_miroir_ne_rejoue_pas_les_lignes_precedentes(tmp_path):
    journal = tmp_path / "journal.jsonl"
    journal.write_text(
        _ligne_journal("2026-11-23T00:36:10Z", 28144, "skipped", "draft"),
        encoding="utf-8",
    )
    log = tmp_path / "run.log"
    stop = threading.Event()
    stop.set()
    with log.open("a", encoding="utf-8") as fh:
        assert imod.mirror_journal(journal, fh, 0, stop, poll_s=0.01) == 1
        # Second passage : on repart de la taille du journal, les lignes
        # deja mises en miroir ne sont pas reecrites.
        offset = journal.stat().st_size
        assert imod.mirror_journal(journal, fh, offset, stop, poll_s=0.01) == 0
    lines = [
        l
        for l in log.read_text(encoding="utf-8").splitlines()
        if l.startswith("journal :")
    ]
    assert len(lines) == 1


def test_une_ligne_incomplete_est_attendue_puis_rendue(tmp_path):
    # Le journal ecrit en append : une ligne peut etre lue a moitie. Elle
    # n'est pas rendue telle quelle -- elle attend la fin de ligne.
    journal = tmp_path / "journal.jsonl"
    journal.write_text('{"ts": "2026-11-23T00:36:10Z", "pr": 28144,', encoding="utf-8")
    log = tmp_path / "run.log"
    stop = threading.Event()
    stop.set()
    with log.open("a", encoding="utf-8") as fh:
        assert imod.mirror_journal(journal, fh, 0, stop, poll_s=0.01) == 0
        with journal.open("a", encoding="utf-8") as jf:
            jf.write(' "verdict": "skipped", "reason": "draft"}\n')
        assert imod.mirror_journal(journal, fh, 0, stop, poll_s=0.01) == 1
    lines = [
        l
        for l in log.read_text(encoding="utf-8").splitlines()
        if l.startswith("journal :")
    ]
    assert len(lines) == 1
    assert lines[0].startswith("journal : PR #28144 skipped -- draft")


def test_un_ecart_superieur_au_max_gap_nest_pas_une_duree(tmp_path):
    # Meme convention que l'organe de duree : au-dela du `--max-gap`, deux
    # lignes consecutives n'appartiennent pas au meme passage.
    journal = tmp_path / "journal.jsonl"
    journal.write_text(
        _ligne_journal("2026-11-23T00:36:10Z", 28144, "skipped", "draft")
        + _ligne_journal("2026-11-23T02:00:00Z", 28145, "skipped", "draft"),
        encoding="utf-8",
    )
    log = tmp_path / "run.log"
    stop = threading.Event()
    stop.set()
    with log.open("a", encoding="utf-8") as fh:
        imod.mirror_journal(journal, fh, 0, stop, poll_s=0.01)
    lines = [
        l
        for l in log.read_text(encoding="utf-8").splitlines()
        if l.startswith("journal :")
    ]
    assert "duree n.d." in lines[1]


def test_un_journal_absent_ne_casse_pas_le_miroir(tmp_path):
    log = tmp_path / "run.log"
    stop = threading.Event()
    stop.set()
    with log.open("a", encoding="utf-8") as fh:
        assert (
            imod.mirror_journal(tmp_path / "absent.jsonl", fh, 0, stop, poll_s=0.01)
            == 0
        )


def test_le_chemin_du_journal_est_celuide_l_organe_de_duree(tmp_path, monkeypatch):
    # L'organe de duree recopie deja `merge_ready.default_journal_path` (son
    # propre test verrouille l'egalite) : verrouiller le lanceur sur l'organe
    # ferme la chaine.
    monkeypatch.setattr(imod, "LOG_DIR", tmp_path / "cablage" / "logs")
    timing = imod.timing_module()
    assert timing is not None
    assert imod.journal_path() == tmp_path / "cablage" / "journal.jsonl"


def test_le_chemin_du_journal_vise_le_dossier_de_l_organe():
    # Sur une machine, le chemin vise doit etre celui de l'organe lui-meme.
    timing = imod.timing_module()
    assert timing is not None
    assert imod.journal_path() == timing.default_journal_path()


def test_le_rapport_de_duree_est_ecrit_dans_le_log(tmp_path):
    journal = tmp_path / "journal.jsonl"
    journal.write_text(
        _ligne_journal("2026-11-23T00:36:10Z", 28144, "skipped", "draft")
        + _ligne_journal("2026-11-23T00:38:10Z", 28145, "merged", ""),
        encoding="utf-8",
    )
    log = tmp_path / "run.log"
    with log.open("a", encoding="utf-8") as fh:
        rc = imod.append_pass_timing(HERE.parents[1], journal, fh)
    assert rc == "rc=0"
    text = log.read_text(encoding="utf-8")
    assert "passages" in text


def test_le_rapport_de_duree_signale_un_organe_absent(tmp_path):
    log = tmp_path / "run.log"
    with log.open("a", encoding="utf-8") as fh:
        rc = imod.append_pass_timing(tmp_path, tmp_path / "journal.jsonl", fh)
    assert rc == "absent"
    assert "organe de duree absent" in log.read_text(encoding="utf-8")


def test_le_siege_par_defaut_est_le_scratch_du_clone_principal():
    """Le siege par defaut est un scratch du clone principal (#34120).

    Il ne doit JAMAIS etre a la racine d'un disque : depuis le 23/12, la
    racine des disques des machines est tenue propre. L'ancien siege
    (`D:\\CoursIA-wt-merge-ready`) n'est plus vise par defaut -- la tache
    planifiee doit etre reinstallee pour viser le nouveau.
    """
    # `PureWindowsPath` : le siege est un chemin Windows, le test tourne aussi
    # sous Linux, ou `Path` ne decoupe pas les antislashs.
    siege = PureWindowsPath(str(imod.DEFAULT_REPO))
    assert siege.name == "wt-merge-ready"
    assert siege.parent.name == ".tmp"
    clone = siege.parent.parent
    assert clone != PureWindowsPath(clone.anchor)  # pas la racine du disque
    assert siege != PureWindowsPath(r"D:\CoursIA-wt-merge-ready")


def test_le_dry_run_par_defaut_vise_le_siege_du_scratch(capsys):
    """La commande imprimee vise le siege par defaut -- l'ancien chemin ne
    doit plus apparaitre nulle part."""
    rc = imod.main(["--dry-run"])
    assert rc == 0
    sortie = capsys.readouterr().out
    assert str(imod.DEFAULT_REPO) in sortie
    assert "CoursIA-wt-merge-ready" not in sortie

