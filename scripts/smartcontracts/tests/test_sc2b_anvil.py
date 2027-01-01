"""Demarrage d'anvil par `sc2b_experience` : WSL sous Windows, natif ailleurs.

Aucun Foundry requis : `anvil` est un faux executable pose dans un dossier
temporaire, et `web3` est remplace par une sonde TCP.
"""
import importlib.util
import os
import signal
import socket
import subprocess
import sys
from pathlib import Path
from types import ModuleType, SimpleNamespace
from urllib.parse import urlparse

import pytest

SOURCE = (Path(__file__).resolve().parents[3] / "MyIA.AI.Notebooks" / "SymbolicAI"
          / "SmartContracts" / "00-Foundations" / "sc2b_experience.py")

FAUX_ANVIL = f"""#!{sys.executable}
import socket, sys
port = int(sys.argv[sys.argv.index("--port") + 1])
serveur = socket.socket()
serveur.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
serveur.bind(("127.0.0.1", port))
serveur.listen()
while True:
    serveur.accept()[0].close()
"""

posix = pytest.mark.skipif(os.name == "nt", reason="le faux anvil est un script a shebang")


class _FauxWeb3:
    @staticmethod
    def HTTPProvider(url):
        return url

    def __init__(self, url):
        self.url = url

    def is_connected(self):
        cible = urlparse(self.url)
        try:
            socket.create_connection((cible.hostname, cible.port), timeout=0.5).close()
        except OSError:
            return False
        return True


@pytest.fixture
def experience(monkeypatch, tmp_path):
    spec = importlib.util.spec_from_file_location("sc2b_experience_anvil", SOURCE)
    module = importlib.util.module_from_spec(spec)
    monkeypatch.setattr(sys, "path", list(sys.path))
    spec.loader.exec_module(module)

    faux = ModuleType("web3")
    faux.Web3 = _FauxWeb3
    monkeypatch.setitem(sys.modules, "web3", faux)

    with socket.socket() as libre:
        libre.bind(("127.0.0.1", 0))
        port = libre.getsockname()[1]
    monkeypatch.setattr(module, "PORT", port)
    monkeypatch.setattr(module, "URL", f"http://127.0.0.1:{port}")

    # PATH et HOME vides : aucun anvil reel de la machine ne peut etre trouve.
    (tmp_path / "bin").mkdir()
    monkeypatch.setenv("PATH", str(tmp_path / "bin"))
    monkeypatch.setenv("HOME", str(tmp_path / "home"))
    yield module
    module.arreter_anvil()


def _poser_anvil(dossier, contenu=FAUX_ANVIL):
    dossier.mkdir(parents=True, exist_ok=True)
    executable = dossier / "anvil"
    executable.write_text(contenu, encoding="utf-8")
    executable.chmod(0o755)
    return executable


def _espionner(monkeypatch, module):
    """Note les commandes lancees sans les empecher."""
    commandes = []
    for nom in ("run", "Popen"):
        reel = getattr(subprocess, nom)

        def espion(commande, *args, _reel=reel, **kwargs):
            commandes.append(commande)
            return _reel(commande, *args, **kwargs)

        monkeypatch.setattr(module.subprocess, nom, espion)
    return commandes


@posix
@pytest.mark.parametrize("systeme", ["linux", "darwin"])
def test_natif_lance_anvil_sans_wsl_puis_arrete_l_enfant(
        experience, monkeypatch, tmp_path, systeme):
    executable = _poser_anvil(tmp_path / "bin")
    commandes = _espionner(monkeypatch, experience)
    monkeypatch.setattr(sys, "platform", systeme)

    w3 = experience.lancer_anvil()

    assert w3.is_connected()
    assert commandes == [[str(executable), "--port", str(experience.PORT),
                          "--host", "127.0.0.1", "--chain-id", "31337",
                          "-m", experience.MNEMONIC]]
    # Le motif du message "port deja pris" designe bien la commande lancee.
    assert f"anvil --port {experience.PORT}" in " ".join(commandes[0])
    processus, journal = experience._ANVIL
    experience.arreter_anvil()
    assert processus.poll() is not None
    assert not journal.exists()
    assert not w3.is_connected()


@posix
def test_relance_remplace_le_seul_processus_lance(experience, monkeypatch, tmp_path):
    _poser_anvil(tmp_path / "bin")
    monkeypatch.setattr(sys, "platform", "linux")

    experience.lancer_anvil()
    premier = experience._ANVIL[0]
    experience.lancer_anvil()

    assert premier.poll() is not None
    assert experience._ANVIL[0].poll() is None


@posix
def test_repli_sur_le_dossier_foundry(experience, monkeypatch, tmp_path):
    executable = _poser_anvil(tmp_path / "home" / ".foundry" / "bin")
    monkeypatch.setattr(sys, "platform", "linux")

    assert experience.trouver_anvil() == str(executable)
    assert experience.lancer_anvil().is_connected()


def test_anvil_absent_dit_quoi_installer(experience, monkeypatch):
    commandes = _espionner(monkeypatch, experience)
    monkeypatch.setattr(sys, "platform", "linux")

    with pytest.raises(RuntimeError, match="foundryup"):
        experience.lancer_anvil()

    assert commandes == []


PILOTE_SIGTERM = """
import asyncio, sys, time
sys.path.insert(0, sys.argv[1])
import test_sc2b_anvil as essais

spec = essais.importlib.util.spec_from_file_location("sc2b_sigterm", essais.SOURCE)
module = essais.importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
faux = essais.ModuleType("web3")
faux.Web3 = essais._FauxWeb3
sys.modules["web3"] = faux
module.PORT = int(sys.argv[2])
module.URL = f"http://127.0.0.1:{module.PORT}"


def mecanique():
    module.lancer_anvil()
    print(module._ANVIL[0].pid, flush=True)
    time.sleep(60)


module.mecanique = mecanique
sys.argv = ["sc2b_experience.py", "--mecanique"]
asyncio.run(module.main())
"""


@posix
def test_sigterm_sort_en_143_et_arrete_anvil(experience, tmp_path):
    _poser_anvil(tmp_path / "bin")
    pilote = subprocess.Popen(
        [sys.executable, "-B", "-c", PILOTE_SIGTERM,
         str(Path(__file__).parent), str(experience.PORT)],
        stdout=subprocess.PIPE, text=True, encoding="utf-8", errors="replace")
    pid_anvil = None
    try:
        pid_anvil = int(pilote.stdout.readline())
        pilote.send_signal(signal.SIGTERM)
        assert pilote.wait(timeout=20) == 143
        with pytest.raises(ProcessLookupError):
            os.kill(pid_anvil, 0)
    finally:
        pilote.kill()
        pilote.wait()
        pilote.stdout.close()
        if pid_anvil is not None:
            try:
                os.kill(pid_anvil, signal.SIGKILL)  # seulement si l'assertion a echoue
            except ProcessLookupError:
                pass


@posix
def test_port_deja_pris_par_un_autre_est_refuse(experience, monkeypatch, tmp_path):
    _poser_anvil(tmp_path / "bin")
    commandes = _espionner(monkeypatch, experience)
    monkeypatch.setattr(sys, "platform", "linux")

    with socket.socket() as autre:
        autre.bind(("127.0.0.1", experience.PORT))
        autre.listen()
        with pytest.raises(RuntimeError, match="deja pris") as erreur:
            experience.lancer_anvil()

    assert commandes == []
    assert f'pkill -f "anvil --port {experience.PORT}"' in str(erreur.value)


@posix
def test_anvil_qui_meurt_montre_son_erreur(experience, monkeypatch, tmp_path):
    _poser_anvil(tmp_path / "bin", "#!/bin/sh\necho 'erreur du faux anvil' >&2\nexit 3\n")
    monkeypatch.setattr(sys, "platform", "linux")

    with pytest.raises(RuntimeError, match="(?s)code 3.*erreur du faux anvil"):
        experience.lancer_anvil()

    assert experience._ANVIL is None


def test_windows_garde_les_commandes_wsl(experience, monkeypatch):
    lancees = []

    def faux_run(commande, **kwargs):
        lancees.append(commande)
        return SimpleNamespace(stdout="172.20.0.2 \n", returncode=0)

    monkeypatch.setattr(sys, "platform", "win32")
    monkeypatch.setattr(experience.subprocess, "run", faux_run)
    monkeypatch.setattr(experience.subprocess, "Popen",
                        lambda commande, **kwargs: lancees.append(commande))
    monkeypatch.setattr(experience.time, "sleep", lambda _: None)
    monkeypatch.setattr(_FauxWeb3, "is_connected", lambda self: True)

    w3 = experience.lancer_anvil()
    experience.arreter_anvil()

    port = experience.PORT
    assert w3.url == f"http://172.20.0.2:{port}"
    assert lancees == [
        ["wsl", "-d", "Ubuntu", "--", "sh", "-lc", "hostname -I"],
        ["wsl", "-d", "Ubuntu", "--", "sh", "-c",
         f'pkill -f "anvil --port {port}" 2>/dev/null; sleep 1; true'],
        ["wsl", "-d", "Ubuntu", "--", "sh", "-c",
         f"~/.foundry/bin/anvil --port {port} --host 172.20.0.2 "
         f'--chain-id 31337 -m "{experience.MNEMONIC}" '
         "> /tmp/anvil_sandbox.log 2>&1"],
    ]
