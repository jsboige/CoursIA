"""Temoin de bout en bout du naming-canon advisory, avec les outils reels."""

from __future__ import annotations

import inspect
import json
import os
import signal
import subprocess
import sys
import tempfile
import threading
import time
from contextlib import contextmanager
from pathlib import Path

import pytest

from scripts.tests.test_naming_canon_workflow_base_anchor import (
    _FakeGitHubAPI,
    _commit,
    _github_context,
    _git,
    _has_commit,
    _isolated_git_env,
    _repo_root,
    _resolve_step,
    _run_steps,
    _sandbox_env,
    _stale_repo,
    _steps,
    _text,
)


# --- temoin de bout en bout : les quatre blocs, les vrais outils ----------------


_TOOLCHAIN = (
    "check_naming_canon_ratchet.py",
    "inventory_notebook_names.py",
    "inventory_names_classify.py",
    "inventory_names_strict.py",
    "naming_canon.py",
    "check_kernel_suffix_canon.py",
)
_SERIES = Path("MyIA.AI.Notebooks") / "SeriesA"
# Canon strict (#31801) : prefixe de serie, numero paddle, suffixe de noyau.
_CANON = _SERIES / "Demo-01-Alpha-Python.ipynb"
_OFF_CANON_PADDING = _SERIES / "Demo-2-Beta-Python.ipynb"  # numero non paddle
_OFF_CANON_PADDING_RENAMED = _SERIES / "Demo-02-Beta-Python.ipynb"
_OFF_CANON_NEW = _SERIES / "mon_carnet.ipynb"  # ni prefixe, ni suffixe

# (PR, code de sortie du cliquet, comptages `base=N tete=M`, delta, base de fusion attendue)
_ACCEPTANCE = [
    (1, 0, "base=1 tete=1", "+0", "fork_point"),
    (2, 1, "base=1 tete=2", "+1", "fork_point"),
    (3, 0, "base=0 tete=0", "+0", "event_base"),
]

# Duree maximale explicite d'un test de bout en bout (#32709).
# Nominal mesure ici le 17/12 : 2,8 a 3,7 s par test, 6 s pour le bac a sable
# module. Le chien de garde xdist coupe au bout de 480 s de silence : 90 s
# laisse ~24 fois le nominal et reste tres en dessous du seuil de silence.
_BUDGET_TEST_S = 90.0


class BorneDepassee(AssertionError):
    """La borne de temps d'un test est depassee : l'echec nomme la cause."""


def _lire(out_file, err_file) -> tuple[str, str]:
    out_file.seek(0)
    err_file.seek(0)
    return out_file.read(), err_file.read()


def _arreter(proc: subprocess.Popen) -> None:
    """Tue l'arbre du sous-processus : bash, git et python inclus."""
    if os.name == "nt":
        try:
            proc.kill()
        except OSError:
            pass
    else:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except (ProcessLookupError, PermissionError, OSError):
            try:
                proc.kill()
            except OSError:
                pass
    try:
        proc.wait(timeout=5.0)
    except subprocess.TimeoutExpired:
        pass


def _etat_serveur(api: _FakeGitHubAPI) -> str:
    """Resume lisible du serveur local pour le diagnostic de borne."""
    try:
        url = api.url
    except Exception:
        url = "<adresse indisponible>"
    fil = getattr(api, "_thread", None)
    vivant = bool(fil is not None and fil.is_alive())
    try:
        fd = api._server.fileno()
        ecoute = isinstance(fd, int) and fd >= 0
    except Exception:
        ecoute = False
    return "%s (fil de service %s, socket d'ecoute %s, %d requete(s) recue(s))" % (
        url,
        "vivant" if vivant else "arrete",
        "ouverte" if ecoute else "fermee",
        len(api.requests),
    )


class _Borne:
    """Duree maximale explicite d'un test, partagee par ses appels bloquants.

    Une echeance monotone unique est posee au debut du test ; chaque
    sous-processus recoit au plus le temps restant. Une echeance depassee
    leve `BorneDepassee` (une assertion) avec le nom de la phase en cours,
    l'etat des serveurs locaux et le dernier sous-processus lance : le test
    echoue en le disant, il ne laisse pas un worker muet. L'horloge est
    injectable pour qu'un temoin force le depassement sans attendre.
    """

    def __init__(self, budget_s: float, horloge=time.monotonic) -> None:
        self.budget_s = float(budget_s)
        self.horloge = horloge
        self.debut = self.horloge()
        self.phase = "demarrage"
        self.serveurs: list[_FakeGitHubAPI] = []
        self.dernier: dict | None = None
        self._phases: list[str] = []

    def ecoule(self) -> float:
        return self.horloge() - self.debut

    def restant(self) -> float:
        return self.budget_s - self.ecoule()

    @contextmanager
    def pendant(self, phase: str):
        """Nomme la phase en cours, le temps d'un bloc."""
        self._phases.append(self.phase)
        self.phase = phase
        try:
            yield self
        finally:
            self.phase = self._phases.pop()

    def surveiller(self, api: _FakeGitHubAPI) -> _FakeGitHubAPI:
        """Enregistre un serveur local pour que son etat entre au diagnostic."""
        self.serveurs.append(api)
        return api

    def verifier(self, cause: str | None = None) -> None:
        if self.restant() <= 0:
            raise BorneDepassee(
                self.diagnostic(cause or "temps restant epuise avant l'appel suivant")
            )

    def diagnostic(self, cause: str) -> str:
        return (
            "BORNE DE TEST DEPASSEE (#32709) : budget %.1f s, ecoule %.1f s\n"
            "Phase en cours : %s\n"
            "Cause : %s\n"
            "Dernier sous-processus lance : %s\n"
            "Etat des serveurs locaux : %s"
            % (
                self.budget_s,
                self.ecoule(),
                self.phase,
                cause,
                self._dernier_processus(),
                self._etat_serveurs(),
            )
        )

    def _dernier_processus(self) -> str:
        if self.dernier is None:
            return "aucun"
        d = self.dernier
        morceaux = [
            "commande=%s" % (" ".join(d["argv"]),),
            "cwd=%s" % (d["cwd"],),
            "pid=%s" % (d["pid"],),
            "timeout=%.1fs" % d["timeout"],
            "lance_a=+%.2fs" % d["debut"],
            "etat=%s" % (d["etat"],),
        ]
        if d.get("queue"):
            morceaux.append("sortie=%r" % (d["queue"],))
        return " | ".join(morceaux)

    def _etat_serveurs(self) -> str:
        if not self.serveurs:
            return "aucun serveur local enregistre"
        return " ; ".join(_etat_serveur(api) for api in self.serveurs)

    def lancer(
        self,
        argv: list[str],
        *,
        cwd: str | None = None,
        env: dict[str, str] | None = None,
        timeout: float,
        phase: str | None = None,
    ) -> subprocess.CompletedProcess:
        """Lance un sous-processus borne, sortie par FICHIERS (pas de pipe).

        Trois defauts de `subprocess.run(..., capture_output=True, timeout=)`
        sont evites : la sortie par fichiers ne laisse aucun thread lecteur a
        joindre (un descendant qui tient le pipe rendrait la jointure infinie,
        #21436) ; le groupe de processus est tue a l'echeance (bash, git et
        python ne survivent pas) ; et le stdin est un `/dev/null` (aucune
        invite git ne peut attendre une reponse).
        """
        if phase is not None:
            self.phase = phase
        self.verifier()
        delai = min(float(timeout), self.restant())
        self.verifier(
            "temps restant epuise avant le lancement de %s" % (" ".join(argv),)
        )
        out_file = tempfile.TemporaryFile(mode="w+", encoding="utf-8", errors="replace")
        err_file = tempfile.TemporaryFile(mode="w+", encoding="utf-8", errors="replace")
        proc: subprocess.Popen | None = None
        debut = self.ecoule()
        try:
            kwargs: dict = {
                "stdout": out_file,
                "stderr": err_file,
                "stdin": subprocess.DEVNULL,
                "cwd": cwd,
                "env": env,
            }
            if os.name == "nt":
                kwargs["creationflags"] = getattr(subprocess, "CREATE_NEW_PROCESS_GROUP", 0)
            else:
                kwargs["start_new_session"] = True
            proc = subprocess.Popen([str(a) for a in argv], **kwargs)
            self.dernier = {
                "argv": [str(a) for a in argv],
                "cwd": cwd,
                "pid": proc.pid,
                "debut": debut,
                "timeout": delai,
                "etat": "en cours",
            }
            try:
                code = proc.wait(timeout=delai)
            except subprocess.TimeoutExpired:
                _arreter(proc)
                sortie, erreur = _lire(out_file, err_file)
                self.dernier["etat"] = "toujours en cours a l'echeance"
                self.dernier["queue"] = (sortie + erreur)[-400:]
                raise BorneDepassee(
                    self.diagnostic(
                        "le sous-processus n'a pas rendu la main dans sa borne "
                        "(%.1f s) : arbre de processus tue" % delai
                    )
                ) from None
            self.dernier["etat"] = "termine (code=%d)" % code
            sortie, erreur = _lire(out_file, err_file)
            return subprocess.CompletedProcess(
                [str(a) for a in argv], code, sortie, erreur
            )
        finally:
            if proc is not None and proc.poll() is None:
                _arreter(proc)
            out_file.close()
            err_file.close()


@pytest.fixture
def borne() -> _Borne:
    """La borne d'un test de bout en bout : `_BUDGET_TEST_S` au total."""
    return _Borne(_BUDGET_TEST_S)


@pytest.fixture
def fake_api_factory(borne):
    """Ouvre des API locales, les signale a la borne et les ferme."""
    servers: list[_FakeGitHubAPI] = []

    def _open(
        table: dict[str, str | int | None],
        failures: list[int] | None = None,
        failure_headers: list[dict[str, str]] | None = None,
    ) -> _FakeGitHubAPI:
        api = _FakeGitHubAPI(table, failures, failure_headers)
        borne.surveiller(api)
        servers.append(api)
        return api

    yield _open
    for api in servers:
        api.close()


def _notebook() -> str:
    return json.dumps(
        {
            "cells": [],
            "metadata": {
                "kernelspec": {"display_name": "Python 3", "language": "python", "name": "python3"}
            },
            "nbformat": 4,
            "nbformat_minor": 5,
        }
    )


class _Sandbox:
    """Le depot nu qui joue `origin`, et les revisions du scenario."""

    def __init__(
        self, origin: Path, env: dict[str, str], fork_point: str, event_base: str,
        heads: dict[int, str],
    ) -> None:
        self.origin = origin
        self.env = env
        self.fork_point = fork_point
        self.event_base = event_base
        self.heads = heads

    def merge_base(self, pr_number: int, borne: _Borne | None = None) -> str:
        """Ce que `git merge-base` dit sur l'historique complet : la reponse de l'API."""
        return _git(
            self.origin, self.env, "merge-base", self.event_base, self.heads[pr_number],
            borne=borne,
        )


@pytest.fixture(scope="module")
def sandbox(tmp_path_factory) -> _Sandbox:
    """Un `origin` nu ou `main` a renomme APRES le point d'embranchement de la PR.

    Les VRAIS outils de nommage sont commites des la racine (le cliquet, la
    chaine d'inventaire) : le checkout sparse du workflow les voit, et le
    cliquet mesure le canon strict avec l'organe reel. Trois PR :

      1. en retard d'un renommage, un fichier texte de plus -- aucun changement
         de nommage ;
      2. depuis le meme point, ajoute un carnet hors canon ;
      3. comme la 1, apres `gh pr update-branch` (la pointe de `main` est
         ancetre de sa tete).
    """
    root = tmp_path_factory.mktemp("naming-canon-sandbox")
    env = _sandbox_env(root)
    origin = root / "origin.git"
    _git(root, env, "init", "-q", "--bare", "-b", "main", str(origin))
    # Ce que GitHub accepte : filtre de clone partiel, fetch d'un SHA hors ref.
    _git(origin, env, "config", "uploadpack.allowFilter", "true")
    _git(origin, env, "config", "uploadpack.allowAnySHA1InWant", "true")

    build = root / "build"
    build.mkdir()
    _git(build, env, "init", "-q", "-b", "main")
    _git(build, env, "config", "user.email", "t@t")
    _git(build, env, "config", "user.name", "t")
    tools = build / "scripts" / "notebook_tools"
    tools.mkdir(parents=True)
    real_tools = _repo_root() / "scripts" / "notebook_tools"
    for name in _TOOLCHAIN:
        if name == "naming_canon.py":
            # Depuis la fournee 2 de #32982, le canon vit dans le sous-package
            # `nommage/` : la copie a plat cassait `from nommage.naming_canon`.
            dest = tools / "nommage" / name
            dest.parent.mkdir()
            dest.write_bytes((real_tools / "nommage" / name).read_bytes())
        else:
            (tools / name).write_bytes((real_tools / name).read_bytes())
    # `inventory_names_strict.py` lit la liste des langues dans ce module.
    perimetre = Path("scripts") / "translation" / "check_perimeter.py"
    (build / perimetre).parent.mkdir()
    (build / perimetre).write_bytes((_repo_root() / perimetre).read_bytes())
    # Un registre d'exemptions VIDE : la mesure du bac a sable ne depend pas du
    # registre reel (un glob large pourrait exempter un carnet du scenario).
    (tools / "naming_canon_exceptions.json").write_text('{"exceptions": []}\n', encoding="utf-8")
    (build / _SERIES).mkdir(parents=True)
    (build / _CANON).write_text(_notebook(), encoding="utf-8")
    (build / _OFF_CANON_PADDING).write_text(_notebook(), encoding="utf-8")
    _commit(build, env, "racine")
    fork_point = _commit(build, env, "point d'embranchement")

    _git(build, env, "checkout", "-q", "-b", "pr1")
    (build / "notes.txt").write_text("PR en retard\n", encoding="utf-8")
    pr_stale = _commit(build, env, "PR en retard d'un renommage")
    _git(build, env, "checkout", "-q", "main")
    _git(build, env, "mv", str(_OFF_CANON_PADDING), str(_OFF_CANON_PADDING_RENAMED))
    event_base = _commit(build, env, "renommage vers le canon sur main")
    _git(build, env, "checkout", "-q", "-b", "pr2", fork_point)
    (build / _OFF_CANON_NEW).write_text(_notebook(), encoding="utf-8")
    pr_off_canon = _commit(build, env, "PR qui ajoute un carnet hors canon")
    _git(build, env, "checkout", "-q", "-b", "pr3", pr_stale)
    _git(build, env, "merge", "-q", "--no-edit", event_base)
    pr_updated = _commit(build, env, "PR a jour")
    _git(build, env, "remote", "add", "origin", str(origin))
    _git(
        build, env, "push", "-q", "origin", "main",
        "pr1:refs/pull/1/head", "pr2:refs/pull/2/head", "pr3:refs/pull/3/head",
    )
    return _Sandbox(
        origin, env, fork_point, event_base,
        {1: pr_stale, 2: pr_off_canon, 3: pr_updated},
    )


def _chain_steps() -> list[dict]:
    """Les etapes `run:` jouees par un evenement applicable, dans l'ordre du job.

    Les deux gardes (applicabilite, test du cliquet) ne portent pas sur la
    base : elles ne font pas partie du scenario.
    """
    steps = [s for s in _steps(_text()) if "run" in s]
    return [
        s for s in steps
        if s.get("id") != "applicability" and s.get("name") != "Test du cliquet"
    ]


def _play_pr(
    bash, tmp_path: Path, sandbox: _Sandbox, api: _FakeGitHubAPI,
    pr_number: int, env: dict[str, str], borne: _Borne | None = None,
) -> tuple[dict[str, str], list]:
    values = _github_context(api.url, pr_number, sandbox.event_base)
    results = _run_steps(bash, tmp_path, _chain_steps(), values, env, borne=borne)
    return values, results


@pytest.mark.parametrize(
    ("pr_number", "exit_code", "counts", "delta", "expected_base"),
    _ACCEPTANCE,
    ids=["pr-en-retard-sans-renommage", "pr-qui-ajoute-un-hors-canon", "pr-a-jour-apres-update-branch"],
)
def test_bout_en_bout_le_cliquet_jauge_la_pr_contre_sa_base_de_fusion(
    bash, tmp_path, fake_api_factory, sandbox, borne,
    pr_number, exit_code, counts, delta, expected_base,
) -> None:
    """Le controle d'acceptation de l'issue, rejoue avec les blocs reels.

    Une PR en retard d'un renommage et qui ne touche aucun carnet : delta +0,
    code de sortie 0. Une PR qui ajoute un carnet hors canon : delta +1, code
    de sortie 1. Seul le commit de la base de fusion est recupere.
    """
    with borne.pendant("preparation du scenario (bases de fusion et API locale)"):
        table = {
            "%s...%s" % (sandbox.event_base, head): sandbox.merge_base(number, borne=borne)
            for number, head in sandbox.heads.items()
        }
        api = fake_api_factory(table)
        rules = '[url "%s"]\n\tinsteadOf = https://github.com/o/r.git\n' % sandbox.origin.as_posix()
        env = _isolated_git_env(tmp_path, rules)
        runner_temp = tmp_path / "rt"
        runner_temp.mkdir()
        env["RUNNER_TEMP"] = runner_temp.as_posix()
        env["GITHUB_REPOSITORY"] = "o/r"
    with borne.pendant("jeu des etapes du workflow"):
        values, results = _play_pr(bash, tmp_path, sandbox, api, pr_number, env, borne)
    assert [r.returncode for r in results] == [0] * (len(results) - 1) + [exit_code], [
        (r.returncode, r.stderr[-600:]) for r in results
    ]
    last = results[-1]
    assert "Canon strict hors-canon: %s delta=%s" % (counts, delta) in last.stdout, last.stdout
    assert len(results) == len(_chain_steps()), "la chaine s'est arretee avant le cliquet"

    merge_base = sandbox.fork_point if expected_base == "fork_point" else sandbox.event_base
    assert values["steps.merge_base.outputs.sha"] == merge_base
    assert api.requests == [
        (
            "/repos/o/r/compare/%s...%s" % (sandbox.event_base, sandbox.heads[pr_number]),
            "Bearer fake-token",
        )
    ], api.requests
    # Seul le commit de la base de fusion est recupere : l'autre candidat
    # (la pointe de la base, ou le point d'embranchement) n'est pas dans le
    # checkout -- le cliquet n'a pas pu le lire.
    checkout = Path(values["steps.checkout.outputs.path"])
    other = sandbox.event_base if expected_base == "fork_point" else sandbox.fork_point
    assert _has_commit(checkout, merge_base, borne=borne), "la base de fusion n'a pas ete recuperee"
    assert not _has_commit(checkout, other, borne=borne), "un commit qui n'est pas la base de fusion a ete recupere"


def test_bout_en_bout_la_base_de_l_evenement_reproduit_le_faux_rouge(
    bash, tmp_path, fake_api_factory, sandbox, borne
) -> None:
    """CONTROLE NEGATIF de bout en bout : le scenario discrimine.

    La MEME PR en retard, jaugee contre la base de l'evenement -- l'etat
    d'avant #32232 --, rougit d'un delta qui est le renommage de `main`. Sans
    ce temoin, un bac a sable ou les deux bases donnent le meme verdict ne
    prouverait rien.
    """
    with borne.pendant("preparation du controle negatif (base et API locale)"):
        api = fake_api_factory(
            {"%s...%s" % (sandbox.event_base, sandbox.heads[1]): sandbox.merge_base(1, borne=borne)}
        )
        rules = '[url "%s"]\n\tinsteadOf = https://github.com/o/r.git\n' % sandbox.origin.as_posix()
        env = _isolated_git_env(tmp_path, rules)
        runner_temp = tmp_path / "rt"
        runner_temp.mkdir()
        env["RUNNER_TEMP"] = runner_temp.as_posix()
        env["GITHUB_REPOSITORY"] = "o/r"
    checkout, resolve, fetch, ratchet = _chain_steps()
    values = _github_context(api.url, 1, sandbox.event_base)
    with borne.pendant("jeu des deux premieres etapes (checkout et resolution)"):
        first = _run_steps(bash, tmp_path, [checkout, resolve], values, env, borne=borne)
    assert [r.returncode for r in first] == [0, 0], [r.stderr[-600:] for r in first]
    assert values["steps.merge_base.outputs.sha"] == sandbox.fork_point
    # L'etat d'avant : la base de l'evenement prend la place de la base de fusion.
    values["steps.merge_base.outputs.sha"] = sandbox.event_base
    with borne.pendant("jeu des deux dernieres etapes (recuperation et cliquet)"):
        last = _run_steps(bash, tmp_path, [fetch, ratchet], values, env, borne=borne)[-1]
    assert last.returncode == 1, last.stdout + last.stderr
    assert "Canon strict hors-canon: base=0 tete=1 delta=+1" in last.stdout, last.stdout


# --- temoins de la borne (#32709) ---------------------------------------------


def test_la_borne_coupe_un_sous_processus_simule_qui_ne_rend_pas_la_main() -> None:
    """TEMOIN : un sous-processus simule qui dort est tue a l'echeance.

    La borne recoit 1 s et une commande qui dort 60 s : au lieu d'attendre
    le worker, elle tue l'arbre et rend un echec lisible qui nomme la phase,
    le serveur local et le dernier sous-processus.
    """
    borne = _Borne(1.0)
    api = _FakeGitHubAPI({})
    borne.surveiller(api)
    url = api.url
    debut = time.monotonic()
    try:
        with pytest.raises(BorneDepassee) as erreur:
            borne.lancer(
                [sys.executable, "-c", "import time; time.sleep(60)"],
                timeout=60.0,
                phase="etape simulee qui dort",
            )
    finally:
        api.close()
    ecoule = time.monotonic() - debut
    assert ecoule < 15.0, "la borne n'a pas coupe le sous-processus : %.1f s" % ecoule
    message = str(erreur.value)
    assert "BORNE DE TEST DEPASSEE" in message
    assert "Phase en cours : etape simulee qui dort" in message
    assert "Dernier sous-processus lance" in message and "time.sleep(60)" in message
    assert "Etat des serveurs locaux" in message and url in message
    assert "fil de service vivant" in message


def test_une_borne_epuisee_echoue_avant_de_lancer_le_sous_processus_suivant() -> None:
    """TEMOIN : l'horloge injectee force le depassement sans attendre.

    Un objet simule (horloge manuelle) porte l'echeance au-dela du budget :
    la borne refuse de lancer la commande et le dit, phase en tete.
    """
    maintenant = [0.0]
    borne = _Borne(5.0, horloge=lambda: maintenant[0])
    borne.phase = "phase au temps simule"
    maintenant[0] = 5.5
    with pytest.raises(BorneDepassee) as erreur:
        borne.lancer(
            [sys.executable, "-c", "print('jamais lance')"],
            timeout=30.0,
        )
    message = str(erreur.value)
    assert "BORNE DE TEST DEPASSEE" in message
    assert "Phase en cours : phase au temps simule" in message
    assert "Dernier sous-processus lance : aucun" in message
    assert "jamais lance" not in message
    assert "aucun serveur local enregistre" in message


def test_le_chemin_nominal_traverse_la_borne_sans_ralentir() -> None:
    """Le transport borne garde sortie, code et vitesse du chemin nominal."""
    borne = _Borne(60.0)
    debut = time.monotonic()
    proc = borne.lancer(
        [sys.executable, "-c", "import sys; print('out'); print('err', file=sys.stderr)"],
        timeout=30.0,
        phase="commande rapide",
    )
    ecoule = time.monotonic() - debut
    assert proc.returncode == 0
    assert proc.stdout.strip() == "out"
    assert proc.stderr.strip() == "err"
    assert ecoule < 10.0, "la borne a ralenti un sous-processus rapide : %.1f s" % ecoule
    assert borne.restant() > 50.0


def test_la_borne_coupe_une_etape_dont_l_api_locale_ne_repond_pas(bash, tmp_path) -> None:
    """TEMOIN : l'API locale accepte la connexion mais ne repond jamais.

    Sans borne, l'etape de resolution attendrait ses trois essais de 60 s
    (~183 s) sans un octet ; avec la borne, l'echec rend la main en quelques
    secondes et nomme l'etape, le serveur local et le dernier sous-processus.
    """
    shas = _stale_repo(tmp_path)
    api = _FakeGitHubAPI({})
    banque = threading.Event()
    api._answer = lambda key: (banque.wait(30.0), (200, {}, {}))[1]
    api._server.handle_error = lambda *args: None
    url = api.url
    work = tmp_path / "work"
    work.mkdir()
    step = dict(_resolve_step(_steps(_text())) or {})
    values = _github_context(url, 7, shas["tip"])
    values["steps.checkout.outputs.path"] = Path(shas["repo"]).as_posix()
    env = _isolated_git_env(work)
    borne = _Borne(3.0)
    borne.surveiller(api)
    debut = time.monotonic()
    try:
        with pytest.raises(BorneDepassee) as erreur:
            _run_steps(bash, work, [step], values, env, borne=borne)
    finally:
        banque.set()
        api.close()
    ecoule = time.monotonic() - debut
    assert ecoule < 20.0, "la borne n'a pas coupe l'etape bloquee : %.1f s" % ecoule
    message = str(erreur.value)
    assert "BORNE DE TEST DEPASSEE" in message
    assert "Resoudre la base de fusion de la PR" in message
    assert url in message and "fil de service vivant" in message
    assert "Dernier sous-processus lance" in message and "--noprofile" in message


def test_les_temoins_de_bout_en_bout_declarent_la_borne_et_son_budget() -> None:
    """La borne n'est pas un decor : les temoins la demandent et la budgetent."""
    assert 0 < _BUDGET_TEST_S < 480.0, (
        "le budget d'un test doit rester sous le seuil de silence du chien de "
        "garde xdist (480 s), sinon le test peut encore tuer le worker en silence"
    )
    for fonction in (
        test_bout_en_bout_le_cliquet_jauge_la_pr_contre_sa_base_de_fusion,
        test_bout_en_bout_la_base_de_l_evenement_reproduit_le_faux_rouge,
    ):
        assert "borne" in inspect.signature(fonction).parameters, (
            "%s ne demande pas la borne : il retombe en silence si un appel bloque"
            % fonction.__name__
        )
    assert "borne" in inspect.signature(_play_pr).parameters


# --- temoin de la sonde O(1) (#32709) ------------------------------------------


def test_la_sonde_du_commit_interroge_un_seul_objet(monkeypatch) -> None:
    """La sonde ne doit PLUS enumerer le magasin d'objets.

    L'enumeration `git cat-file --batch-all-objects --batch-check` est
    O(store) : elle a lu 255 849 objets en 120,7 s sans finir sur le clone
    de la CI, et 1 151 objets en 30,8 s sur ce clone -- de quoi faire
    franchir la borne de 90 s du temoin de bout en bout, et faire rougir
    des PR dont le diff ne touche pas ce fichier (#32709). La sonde O(1)
    `git cat-file -e <sha>` repond en 2,8 s quand l'objet est present et
    en 0,040 s quand il est absent.

    Le temoin observe la COMMANDE REELLEMENT lancee, dans les DEUX voies
    (directe et bornee) : une lecture de la forme du code ne prouverait
    rien -- un garde qui ne reconnait que les helpers nommes `git` ne voit
    pas un wrapper renomme.
    """
    appels: list[list[str]] = []

    def _run_present(argv, **kwargs):
        appels.append(list(argv))
        return subprocess.CompletedProcess(list(argv), 0, "", "")

    def _run_absent(argv, **kwargs):
        appels.append(list(argv))
        return subprocess.CompletedProcess(
            list(argv), 128, "", "fatal: Not a valid object name"
        )

    sha = "a" * 40
    monkeypatch.setattr(subprocess, "run", _run_present)
    assert _has_commit(Path("."), sha) is True
    assert appels == [["git", "cat-file", "-e", sha]], appels
    assert "--batch-all-objects" not in appels[0]

    monkeypatch.setattr(subprocess, "run", _run_absent)
    assert _has_commit(Path("."), "b" * 40) is False

    class _BorneFactice:
        """Saisit la commande lancee, sans lancer de sous-processus."""

        argv: list[str] = []

        def lancer(self, argv, **kwargs):
            self.argv = list(argv)
            return subprocess.CompletedProcess(list(argv), 0, "", "")

    borne = _BorneFactice()
    assert _has_commit(Path("."), sha, borne=borne) is True
    assert borne.argv == ["git", "cat-file", "-e", sha], borne.argv
    assert "--batch-all-objects" not in borne.argv
