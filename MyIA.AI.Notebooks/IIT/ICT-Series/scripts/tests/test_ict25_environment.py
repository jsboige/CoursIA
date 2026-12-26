"""Test du bloc d'environnement fige porte par les artefacts ICT-25 (#5105).

Ce que ce test prouve
---------------------
  1. `environment_block` rend les six sections attendues : horodatage,
     version de Python, versions des paquets, etat CUDA, etat git,
     empreintes du pilote.
  2. Le pilote est reellement empreinte : les SHA-256 correspondent au
     contenu des fichiers sur disque.
  3. Le bloc est stable : deux appels rendent le meme environnement.
  4. `protocol_block` garde son contrat a trois champs : le bloc
     d'environnement est un **frere** du protocole, pas un de ses champs.
  5. `pilot` atteste le **point d'entree reellement execute** (#32134) :
     un runner lance depuis une copie epinglee hors arbre est atteste
     par la copie, pas par le runner de l'arbre checkout.

Le test n'a **aucune dependance lourde** (ni torch, ni transformers) :
il tourne partout, y compris en CI sans GPU.

Issues : #5105, #32134.
"""
import hashlib
import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCRIPTS = HERE.parent
sys.path.insert(0, str(SCRIPTS))

from ict25_records import (  # noqa: E402
    ENV_PACKAGES,
    ENV_PILOT_FILES,
    environment_block,
    protocol_block,
)


def _lancer_hors_arbre(tmp_path, fichiers, pilot_files):
    """Lance un lanceur hors arbre et rend son bloc d'environnement.

    Le lanceur importe `ict25_records` depuis l'arbre (chemin insere en
    tete) et demande le bloc pour `pilot_files` : ce qu'il rend est le
    bloc produit par un point d'entree **situe hors de l'arbre**.
    """
    for nom, contenu in fichiers.items():
        (tmp_path / nom).write_text(contenu, encoding="utf-8")
    lanceur = tmp_path / "lanceur_env_pilot.py"
    lanceur.write_text(
        "import json, sys\n"
        f"sys.path.insert(0, {str(SCRIPTS)!r})\n"
        "from ict25_records import environment_block\n"
        f"print(json.dumps(environment_block(pilot_files={pilot_files!r})))\n",
        encoding="utf-8")
    proc = subprocess.run([sys.executable, str(lanceur)], capture_output=True,
                          text=True, encoding="utf-8", timeout=300)
    assert proc.returncode == 0, proc.stderr
    return json.loads(proc.stdout.strip().splitlines()[-1])


def test_environment_block_carries_the_six_sections():
    env = environment_block()
    assert set(env) == {"captured_at_utc", "python", "packages", "cuda",
                        "git", "pilot"}
    assert env["python"]
    assert env["captured_at_utc"].endswith("Z")
    assert set(env["packages"]) == set(ENV_PACKAGES)
    for name in ("torch", "transformers", "peft", "bitsandbytes"):
        assert name in ENV_PACKAGES
        assert isinstance(env["packages"][name], str)


def test_environment_block_fingerprints_the_pilot():
    env = environment_block()
    assert set(env["pilot"]) == set(ENV_PILOT_FILES)
    for name, fp in env["pilot"].items():
        assert fp.startswith("sha256:"), name
        assert len(fp) == len("sha256:") + 64, name
        attendu = "sha256:" + hashlib.sha256(
            (SCRIPTS / name).read_bytes()).hexdigest()
        assert fp == attendu, name


def test_environment_block_is_stable():
    a = environment_block()
    b = environment_block()
    assert a["packages"] == b["packages"]
    assert a["pilot"] == b["pilot"]
    assert a["git"]["sha"] == b["git"]["sha"]


def test_environment_block_survives_an_unreadable_probe():
    """Un pilote absent ne leve pas : il est note `absent`."""
    env = environment_block(pilot_files=("fichier_absent_ict25.py",))
    assert env["pilot"]["fichier_absent_ict25.py"] == "absent"


def test_pilot_attests_the_executed_entrypoint_not_the_checkout_tree(tmp_path):
    """`pilot` atteste le point d'entree REELLEMENT execute (#32134).

    Temoin du correctif : un runner lance depuis une copie epinglee hors
    arbre doit etre atteste par la copie executee. Avant le correctif, le
    bloc hachait le repertoire du module importe : il attestait le runner
    de l'arbre checkout, qui n'est pas celui qui a tourne.
    """
    copie = "# copie epinglee hors arbre\n"
    env = _lancer_hors_arbre(
        tmp_path, {"ict25a_scaleup_grpo.py": copie},
        ("ict25a_scaleup_grpo.py",))
    # L'empreinte se calcule sur les OCTETS sur disque : `write_text`
    # traduit les fins de ligne sur Windows, la chaine n'est pas le fichier.
    attendu = "sha256:" + hashlib.sha256(
        (tmp_path / "ict25a_scaleup_grpo.py").read_bytes()).hexdigest()
    assert env["pilot"]["ict25a_scaleup_grpo.py"] == attendu


def test_pilot_attests_the_imported_module_where_it_was_imported(tmp_path):
    """Le module importe est atteste depuis l'endroit de l'import.

    Une copie de meme nom qui dort a cote du lanceur n'est pas le module
    utilise : l'attestation doit rester celle du module reellement
    importe, sinon le bloc attesterait un fichier jamais execute.
    """
    env = _lancer_hors_arbre(
        tmp_path, {"ict25_records.py": "# copie\n"},
        ("ict25_records.py",))
    attendu = "sha256:" + hashlib.sha256(
        (SCRIPTS / "ict25_records.py").read_bytes()).hexdigest()
    assert env["pilot"]["ict25_records.py"] == attendu


def test_protocol_block_keeps_its_three_fields():
    proto = protocol_block(max_completion_length=1024, seeds=(0, 1, 42), steps=120)
    assert set(proto) == {"max_completion_length", "seeds", "steps"}


def test_the_runner_writes_the_env_block_next_to_the_protocol():
    source = (SCRIPTS / "ict25a_scaleup_grpo.py").read_text(encoding="utf-8")
    assert "environment_block()" in source
    assert '"env": env' in source
    assert '"protocol": protocol_block' in source


if __name__ == "__main__":
    import inspect
    import tempfile

    failures = 0
    for name, fn in sorted(globals().items()):
        if name.startswith("test_") and callable(fn):
            # Les tests qui demandent `tmp_path` (fixture pytest) recoivent
            # un repertoire jetable equivalent hors du runner.
            params = inspect.signature(fn).parameters
            with tempfile.TemporaryDirectory() as jetable:
                try:
                    if params:
                        fn(Path(jetable))
                    else:
                        fn()
                    print(f"OK   : {name}")
                except AssertionError as exc:
                    failures += 1
                    print(f"ECHEC: {name} -> {exc}")
    print()
    if failures:
        print(f"{failures} TEST(S) EN ECHEC")
        raise SystemExit(1)
    print("TOUS LES TESTS PASSENT")
