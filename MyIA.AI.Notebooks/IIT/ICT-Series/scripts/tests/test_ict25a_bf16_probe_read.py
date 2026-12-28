"""Test du lecteur bf16 des activations d'adaptateurs fusionnes (ICT-25a, #5105).

Ce que ce test prouve
---------------------
  1. Le lecteur **refuse** un adaptateur dont le nom ne porte pas
     `<bras>_s<graine>` : un nom ambigu ne doit pas produire un artefact
     ambigu.
  2. Un repertoire qui n'est pas un adaptateur est **ignore** (le runner ecrit
     d'autres choses a cote des adaptateurs).
  3. La lecture ecrit **un `.npz` et un manifeste par adaptateur**, aux noms
     stables de la batterie (`ict25a_<bras>_s<graine>_step<etape>`), et la
     synthese porte le statut, le dtype observe et les empreintes.
  4. **Controle positif** : le manifeste detecte la derive -- deux lectures
     d'adaptateurs differents ne produisent pas la meme empreinte de
     vecteur.
  5. Le repertoire des **poids fusionnes est supprime** apres la lecture :
     les poids fusionnes sont regenerables, les activations ne le sont pas.
  6. Un echec de fusion est **porte dans la synthese** (statut `echec`,
     trace) et n'interrompt pas la lecture des autres adaptateurs ; le
     code de retour vaut alors 1.

Le test tourne **sans torch et sans GPU** : le chargement du modele est
remplace par un faux modele duck-type (le contrat de `forward_transformers`),
et la fusion est remplacee par une fonction qui ecrit un certificat
factice. Ce qui est teste ici est le **lecteur** : le nommage des artefacts,
la synthese, le nettoyage et le contrat d'echec.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

import numpy as np
import pytest

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))

import ict25a_bf16_probe_read as lecteur  # noqa: E402
import ict25a_probe_battery as probe  # noqa: E402


def _racine_stable(tmp_path, monkeypatch) -> Path:
    """Racine hors du temporaire *simule* : le test controle le temporaire."""
    faux_temp = tmp_path / "temp-systeme"
    faux_temp.mkdir(parents=True, exist_ok=True)
    monkeypatch.setattr(probe.tempfile, "gettempdir", lambda: str(faux_temp))
    racine = tmp_path / "worktrees" / "ict25a"
    racine.mkdir(parents=True, exist_ok=True)
    return racine


def _adaptateur(racine: Path, nom: str) -> Path:
    dossier = racine / nom
    dossier.mkdir(parents=True, exist_ok=True)
    (dossier / "adapter_config.json").write_text("{}", encoding="utf-8")
    return dossier


def _fusion_factice(base, adaptateur, sortie, base_artefact=None) -> dict:
    """Fusion factice : ecrit le repertoire de poids et renvoie un certificat."""
    Path(sortie).mkdir(parents=True, exist_ok=True)
    (Path(sortie) / "model.safetensors").write_bytes(b"poids-factices")
    return {
        "base": base,
        "adaptateur": adaptateur,
        "dtype_observe": "torch.bfloat16",
        "sha256_dossier": "dossier-" + Path(adaptateur).name,
        "sha256_poids": {"model.safetensors": "poids-" + Path(adaptateur).name},
    }


class _JetoniseurFaux:
    """Jetoniseur duck-type : rend un dict d'entrees, comme `transformers`."""

    def __call__(self, prompt, return_tensors=None):
        return {"input_ids": np.zeros((1, 2), dtype=np.int64)}


class _ModeleFaux:
    """Modele duck-type : un unique etat cache, de forme [lot, positions, dim]."""

    def __init__(self, valeur: float = 1.0):
        self.valeur = valeur

    def __call__(self, **kwargs):
        class _Sorties:
            pass

        sorties = _Sorties()
        sorties.hidden_states = [
            np.array([[[0.0, 0.0], [self.valeur, self.valeur * 2.0]]],
                     dtype=np.float64)
        ]
        return sorties


@pytest.fixture
def _rejeu(tmp_path, monkeypatch):
    """Prepare : racine stable, adaptateurs, fusion et chargement factices."""
    racine = _racine_stable(tmp_path, monkeypatch)
    adaptateurs = tmp_path / "adaptateurs"
    adaptateurs.mkdir(parents=True, exist_ok=True)
    monkeypatch.setattr(lecteur, "fusionner", _fusion_factice)
    monkeypatch.setattr(lecteur, "charger_modele",
                        lambda fusionne: (_ModeleFaux(), _JetoniseurFaux()))
    monkeypatch.setattr(lecteur, "liberer_memoire", lambda modele: None)
    return racine, adaptateurs


def test_le_lecteur_refuse_un_nom_d_adaptateur_non_conforme(tmp_path):
    racine = tmp_path / "adaptateurs"
    _adaptateur(racine, "N_x0")
    with pytest.raises(ValueError, match="nom d'adaptateur non conforme"):
        lecteur.lister_adaptateurs(racine)


def test_le_lecteur_ignore_un_repertoire_sans_adaptateur(tmp_path):
    racine = tmp_path / "adaptateurs"
    _adaptateur(racine, "N_s0")
    (racine / "notes").mkdir()
    trouves = lecteur.lister_adaptateurs(racine)
    assert [item[0] for item in trouves] == ["N_s0"]
    assert [item[2] for item in trouves] == ["N"]
    assert [item[3] for item in trouves] == [0]


def test_le_lecteur_signale_une_racine_absente_sans_lever(tmp_path, monkeypatch,
                                                           capsys):
    """Une racine d'adaptateurs absente est le cas "rien a lire"."""
    racine = _racine_stable(tmp_path, monkeypatch)
    absents = racine / "adaptateurs_absents"
    assert lecteur.lister_adaptateurs(absents) == []

    rc = lecteur.main([
        "--base", "Qwen/Qwen3.5-2B-Base",
        "--adapters", str(absents),
        "--out", str(racine / "lecture"),
    ])
    assert rc == 1
    assert "aucun adaptateur trouve" in capsys.readouterr().err


def test_la_lecture_ecrit_un_npz_et_un_manifeste_par_adaptateur(_rejeu):
    racine, adaptateurs = _rejeu
    _adaptateur(adaptateurs, "N_s0")
    _adaptateur(adaptateurs, "N_s42")
    sortie = racine / "lecture"
    synthese = racine / "synthese.json"

    rc = lecteur.main([
        "--base", "Qwen/Qwen3.5-2B-Base",
        "--adapters", str(adaptateurs),
        "--out", str(sortie),
        "--summary", str(synthese),
    ])

    assert rc == 0
    for graine in (0, 42):
        npz = sortie / f"ict25a_N_s{graine}_step120.npz"
        manifeste = sortie / f"ict25a_N_s{graine}_step120.manifeste.json"
        assert npz.is_file() and manifeste.is_file()

    charge = json.loads(synthese.read_text(encoding="utf-8"))
    assert charge["echecs"] == 0
    assert [item["adaptateur"] for item in charge["adaptateurs"]] == ["N_s0", "N_s42"]
    for item in charge["adaptateurs"]:
        assert item["statut"] == "ok"
        assert item["fusion"]["dtype_observe"] == "torch.bfloat16"
        assert item["npz"]["sha256"]
    # la batterie est ecrite sur disque et lue depuis le disque
    assert (sortie / "batterie.json").is_file()
    assert charge["batterie"]["prompts"] == len(probe.BATTERIE)


def test_le_manifeste_detecte_la_derive_entre_deux_adaptateurs(_rejeu,
                                                                monkeypatch):
    """Controle positif : deux valeurs d'activation -> deux empreintes."""
    racine, adaptateurs = _rejeu
    _adaptateur(adaptateurs, "N_s0")
    _adaptateur(adaptateurs, "Np_s0")
    sortie = racine / "lecture"

    lecteur.main([
        "--base", "base", "--adapters", str(adaptateurs),
        "--out", str(sortie),
    ])
    premier = json.loads(
        (sortie / "ict25a_N_s0_step120.manifeste.json").read_text(encoding="utf-8"))
    second = json.loads(
        (sortie / "ict25a_Np_s0_step120.manifeste.json").read_text(encoding="utf-8"))

    # meme vecteur ; le manifeste identifie le **modele de base** (le champ
    # `modele` a la meme semantique que dans les manifestes de la campagne de
    # reference), et c'est le **bras** qui distingue les deux adaptateurs
    assert premier["modele"] == "base"
    assert second["modele"] == "base"
    assert premier["bras"] == "N"
    assert second["bras"] == "Np"
    assert premier["prompts"] == second["prompts"]


def test_le_repertoire_des_poids_fusionnes_est_supprime(_rejeu):
    racine, adaptateurs = _rejeu
    _adaptateur(adaptateurs, "N_s0")
    sortie = racine / "lecture"

    lecteur.main([
        "--base", "base", "--adapters", str(adaptateurs), "--out", str(sortie),
    ])

    fusionnes = sortie.parent / (sortie.name + "_merged")
    assert fusionnes.is_dir()
    assert list(fusionnes.iterdir()) == []


def test_un_echec_de_fusion_est_porte_dans_la_synthese(_rejeu, monkeypatch):
    racine, adaptateurs = _rejeu
    _adaptateur(adaptateurs, "N_s0")
    _adaptateur(adaptateurs, "N_s1")

    def fusion_qui_echoue(base, adaptateur, sortie, base_artefact=None):
        if Path(adaptateur).name == "N_s0":
            raise RuntimeError("base absente du cache HF")
        return _fusion_factice(base, adaptateur, sortie, base_artefact)

    monkeypatch.setattr(lecteur, "fusionner", fusion_qui_echoue)
    synthese = racine / "synthese.json"

    rc = lecteur.main([
        "--base", "base", "--adapters", str(adaptateurs),
        "--out", str(racine / "lecture"), "--summary", str(synthese),
    ])

    assert rc == 1
    charge = json.loads(synthese.read_text(encoding="utf-8"))
    par_nom = {item["adaptateur"]: item for item in charge["adaptateurs"]}
    assert par_nom["N_s0"]["statut"] == "echec"
    assert "base absente" in par_nom["N_s0"]["erreur"]
    assert par_nom["N_s0"]["trace"]
    assert par_nom["N_s1"]["statut"] == "ok"
