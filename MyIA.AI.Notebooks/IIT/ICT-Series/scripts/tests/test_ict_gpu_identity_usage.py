"""Temoin : la serie ICT designe sa carte par IDENTITE, pas par son rang (#35490).

Ce que ce test prouve
---------------------
  1. Aucun des sept scripts de la liste du mainteneur (2026-12-29) ne designe
     une carte par son **rang** (`CUDA_VISIBLE_DEVICES=2`). Un rang est un
     ordinal du runtime CUDA, pas une identite de carte : il depend de
     l'ordre d'enumeration des cartes saines et sort des bornes des qu'une
     machine en a moins que le rang demande. Mesure du 2026-12-29 sur
     `myia-ai-01` : `CUDA_VISIBLE_DEVICES=2` n'en designait **aucune**
     (cf. `scripts/ci/gpu_register.py`, tableau des selecteurs mesures).
  2. Chacun des sept designe la carte par son **identite**
     (`CUDA_VISIBLE_DEVICES=GPU-<uuid>`) et donne la commande qui le lit
     (`nvidia-smi -L`) : la forme vaut sur toute machine.
  3. Aucun identifiant de carte **brit** n'est fige dans ces scripts : le
     placeholder reste un placeholder (pas l'UUID d'une carte de cette
     machine, qui serait obsolete au prochain echange physique).
  4. Les seuls jetons de rang qui subsistent sont des **noms propres declares**
     : le nom du track dans l'issue #7258, et la valeur de la CLI
     `--suite gpu2` qui nomme une fenetre de mesures, pas une carte.

Le temoin **echoue sur `main`** -- les sept scripts y designaient encore la
carte par son rang -- et **passe apres** la correction (#35490).

Le test tourne **sans torch et sans GPU** : il lit des sources, il n'execute
rien.
"""
from __future__ import annotations

import re
from pathlib import Path

#: Racine du depot : le test vit dans <racine>/MyIA.AI.Notebooks/IIT/ICT-Series/
#: scripts/tests/, soit cinq niveaux plus bas.
RACINE = Path(__file__).resolve().parents[5]

#: Les sept scripts de la liste du mainteneur (2026-12-29), en chemins
#: relatifs au depot -- la forme citee dans le corps de #35490.
SCRIPTS_VISES = (
    "MyIA.AI.Notebooks/IIT/ICT-Series/scripts/extract_sae_traces.py",
    "MyIA.AI.Notebooks/IIT/ICT-Series/scripts/extract_jlens_traces.py",
    "MyIA.AI.Notebooks/IIT/ICT-Series/scripts/extract_jlens_trackP_traces.py",
    "MyIA.AI.Notebooks/IIT/ICT-Series/scripts/extract_dense_traces.py",
    "MyIA.AI.Notebooks/IIT/ICT-Series/scripts/train_grok_transformer.py",
    "MyIA.AI.Notebooks/IIT/ICT-Series/scripts/measure_scale_budget.py",
    "MyIA.AI.Notebooks/IIT/ICT-Series/scripts/run_case5bis_live.py",
)

#: Designation par RANG : `CUDA_VISIBLE_DEVICES=2` et toute variante.
RANG = re.compile(r"CUDA_VISIBLE_DEVICES\s*=\s*[0-9]")

#: La forme par IDENTITE attendue.
FORME_IDENTITE = "CUDA_VISIBLE_DEVICES=GPU-<uuid>"

#: La commande qui donne l'identifiant de la carte.
COMMANDE_LECTURE = "nvidia-smi -L"

#: Un identifiant de carte BRIT : le placeholder ne doit pas etre fige.
UUID_BRIT = re.compile(r"GPU-[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-")

#: Un jeton de rang residuel (le placeholder `GPU-<uuid>` n'en est pas un :
#: `GPU-` n'est suivi d'aucun chiffre).
JETON_RANG = re.compile(r"GPU[ -][0-9]|GPU2|gpu2")

#: Contextes admis pour un jeton de rang residuel -- un nom propre declare.
#: Tout jeton de rang qui sort de ces contextes est une designation de carte
#: restee dans le source.
CONTEXTES_ADMIS = ("track", "GPU2_SUITE", "suite gpu2", '"gpu2"')


def _texte(relatif: str) -> str:
    """Le source d'un script vise, lu depuis la racine du depot."""
    chemin = RACINE / relatif
    assert chemin.is_file(), f"script absent du depot : {relatif}"
    return chemin.read_text(encoding="utf-8")


def test_les_sept_scripts_vises_sont_dans_le_depot():
    for relatif in SCRIPTS_VISES:
        assert (RACINE / relatif).is_file(), f"script absent du depot : {relatif}"


def test_aucun_script_ne_designe_la_carte_par_son_rang():
    fautifs = [relatif for relatif in SCRIPTS_VISES
               if RANG.search(_texte(relatif))]
    assert fautifs == [], (
        "designation de carte par RANG (un ordinal du runtime CUDA, pas une "
        f"identite de carte) : {fautifs}")


def test_chaque_script_designe_la_carte_par_son_identite():
    sans_forme = [relatif for relatif in SCRIPTS_VISES
                  if FORME_IDENTITE not in _texte(relatif)]
    assert sans_forme == [], f"forme d'identite absente : {sans_forme}"


def test_chaque_script_donne_la_commande_de_lecture_de_l_identifiant():
    sans_commande = [relatif for relatif in SCRIPTS_VISES
                     if COMMANDE_LECTURE not in _texte(relatif)]
    assert sans_commande == [], (
        f"commande de lecture de l'identifiant absente : {sans_commande}")


def test_aucun_identifiant_de_carte_brit_n_est_fige():
    figes = [relatif for relatif in SCRIPTS_VISES
             if UUID_BRIT.search(_texte(relatif))]
    assert figes == [], (
        "identifiant de carte fige (il expire au prochain echange physique de "
        f"cartes) : {figes}")


def test_les_jetons_de_rang_residuels_sont_des_noms_propres_declares():
    """Un jeton de rang qui subsiste doit etre un nom propre, pas une carte."""
    hors_contexte = []
    for relatif in SCRIPTS_VISES:
        for numero, ligne in enumerate(_texte(relatif).splitlines(), 1):
            if not JETON_RANG.search(ligne):
                continue
            if not any(contexte in ligne for contexte in CONTEXTES_ADMIS):
                hors_contexte.append(f"{relatif}:{numero} : {ligne.strip()}")
    assert hors_contexte == [], (
        "jeton de rang hors d'un nom propre declare : " + " | ".join(hors_contexte))
