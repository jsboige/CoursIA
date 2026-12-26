"""Tests des sondes exploratoires du volet A de PT-16 (#27376) : masques, protection, tables.

Deux couches, pour deux environnements :

* la couche **sans torch** tourne partout : plafond de taille, absence de commentaire
  inerte et d'emoji, constantes lues par AST, presence du calibrage, et le module
  de tables sur des sorties synthetiques ecrites dans un dossier temporaire ;
* la couche **avec torch** est ignoree quand torch manque : la base enregistree,
  les deux sondes jouees a blanc (deux pas de veille, deux pas de sommeil), leur
  determinisme, leurs refus de graine, les masques de positions, l'egalite du
  passage avant reecrit, les reves, les portes et les controles de la sonde de
  protection.

Aucun test n'ecrit dans le depot : les sorties synthetiques et les bases vivent
dans un dossier temporaire ; les deux sondes n'acceptent que les graines pilotes.
"""

from __future__ import annotations

import ast
import importlib.util
import json
import pathlib
import re
import sys

import pytest

try:  # la CI des scripts/tests ne porte pas torch : la couche torch s'ignore alors
    import torch
except ImportError:  # pragma: no cover - depend de l'environnement, pas du code
    torch = None

RACINE = pathlib.Path(__file__).resolve().parents[2]
RESEARCH = RACINE / "scripts" / "research"
PLAFOND_LIGNES = 800
SANS_TORCH = pytest.mark.skipif(torch is None, reason="torch absent de cet environnement")

if torch is not None:
    sys.path.insert(0, str(RESEARCH))

#: Les trois fichiers couverts par ce test.
NOUVEAUX = (
    "sleep_weights_masks.py",
    "sleep_weights_protection.py",
    "sleep_weights_probes_tables.py",
)


def _charger(nom: str, chemin: pathlib.Path):
    """Charge un module par son chemin, sans passer par sys.path."""
    if not chemin.is_file():
        pytest.skip(f"{chemin.name} absent de ce checkout")
    spec = importlib.util.spec_from_file_location(nom, chemin)
    module = importlib.util.module_from_spec(spec)
    assert spec.loader is not None
    spec.loader.exec_module(module)
    return module


def _source(nom: str) -> str:
    chemin = RESEARCH / nom
    if not chemin.is_file():
        pytest.skip(f"{nom} absent de ce checkout")
    return chemin.read_text(encoding="utf-8")


def _constante(nom_module: str, constante: str):
    """Lit une constante de module par AST : importer l'executeur demanderait torch."""
    arbre = ast.parse(_source(nom_module))
    for noeud in arbre.body:
        if isinstance(noeud, ast.Assign) and any(
            isinstance(c, ast.Name) and c.id == constante for c in noeud.targets
        ):
            return ast.literal_eval(noeud.value)
    raise AssertionError(f"{constante} absente de {nom_module}")


def _tables():
    """Le module de tables, charge sans torch : il n'importe que la bibliotheque standard."""
    return _charger("sleep_weights_probes_tables", RESEARCH / "sleep_weights_probes_tables.py")


# --- Couche sans torch ---------------------------------------------------------------


@pytest.mark.parametrize("nom", NOUVEAUX)
def test_plafond_de_taille(nom: str) -> None:
    """Le cliquet du depot plafonne un script neuf a 800 lignes, comptees par `splitlines`."""
    assert len(_source(nom).splitlines()) < PLAFOND_LIGNES


@pytest.mark.parametrize("nom", NOUVEAUX)
def test_pas_de_codeql_inerte_ni_d_emoji(nom: str) -> None:
    """Le depot interdit les commentaires `# codeql[...]` (inerte ici) et les emoji dans le code."""
    texte = _source(nom)
    assert "# codeql[" not in texte
    assert not re.search("[\U0001F300-\U0001FAFF\u2600-\u27bf]", texte)


@pytest.mark.parametrize("nom", NOUVEAUX)
def test_source_ascii_et_fins_de_ligne_lf(nom: str) -> None:
    """Le source est en ASCII, comme les scripts freres, et les fins de ligne sont des LF."""
    brut = (RESEARCH / nom).read_bytes()
    assert b"\r\n" not in brut
    brut.decode("ascii")


@pytest.mark.parametrize("nom", ("sleep_weights_masks.py", "sleep_weights_protection.py"))
def test_graines_pilotes_des_deux_sondes(nom: str) -> None:
    """Les deux sondes ne jouent que les cinq graines pilotes, ni une de plus, ni une de moins."""
    assert _constante(nom, "GRAINES_PILOTES") == (1000, 1001, 1002, 1003, 1004)


def test_les_cinq_variantes_de_protection_dans_l_ordre() -> None:
    """Les variantes de la sonde de protection sont les cinq, dans l'ordre annonce."""
    variantes = _constante("sleep_weights_protection.py", "VARIANTES")
    assert list(variantes) == ["lineaire", "lineaire_garde", "relu", "relu_garde", "routeur"]


def test_le_calibrage_des_sondes_est_present() -> None:
    """Le calibrage que les deux sondes pointent existe, et porte une configuration retenue."""
    chemin = (
        pathlib.Path(RESEARCH / "sleep_weights_masks.py").resolve().parents[1]
        / "results"
        / "pt16-sleep-poids-2026-12-22"
        / "calibration.json"
    )
    assert chemin.is_file()
    retenue = json.loads(chemin.read_text(encoding="utf-8"))["retenue"]
    assert retenue["d_model"] == 64 and retenue["n_layers"] == 2 and retenue["n_experts"] == 3
    # Les deux sondes lisent ce meme fichier.
    for nom in ("sleep_weights_masks.py", "sleep_weights_protection.py"):
        assert "pt16-sleep-poids-2026-12-22" in _source(nom)


# --- Sorties synthetiques, pour le module de tables ------------------------------------

TACHES = ("tache0", "tache1", "tache2", "tache3")


def _mesure(valeurs: dict) -> dict:
    """Une mesure par tache : `val` et `test_id` portent la meme valeur."""
    return {t: {"val": v, "test_id": v} for t, v in valeurs.items()}


def _masques_synthetiques(graine: int) -> dict:
    """Une sortie de la sonde des masques en miniature : quatre taches, deux categories.

    Les valeurs sont choisies pour que la moyenne, le minimum et le maximum se
    distinguent a l'oeil : deux graines, et des `None` la ou une mesure manque.
    """
    if graine == 1000:
        etats = {
            "T0": {"tache0": 0.50, "tache1": 0.20, "tache2": None, "tache3": 0.40},
            "W1": {"tache0": 0.30, "tache1": 0.60, "tache2": 0.50, "tache3": 0.20},
            "S1": {"tache0": 0.35, "tache1": 0.55, "tache2": 0.45, "tache3": 0.25},
            "S3": {"tache0": 0.10, "tache1": 0.20, "tache2": 0.30, "tache3": 0.40},
        }
        sous = {
            "aucun": {"tache0": 0.40, "tache1": 0.20, "tache2": 0.30, "tache3": 0.40},
            "0": {"tache0": 0.30, "tache1": 0.60, "tache2": 0.50, "tache3": 0.20},
            "0,1": {"tache0": 0.35, "tache1": 0.55, "tache2": 0.80, "tache3": 0.25},
            "0,1,2": {"tache0": 0.10, "tache1": 0.20, "tache2": 0.30, "tache3": 1.00},
        }
    else:
        etats = {
            "T0": {"tache0": 0.30, "tache1": None, "tache2": None, "tache3": 0.20},
            "W1": {"tache0": 0.10, "tache1": 0.40, "tache2": 0.30, "tache3": 0.40},
            "S1": {"tache0": 0.15, "tache1": 0.35, "tache2": 0.25, "tache3": 0.45},
            "S3": {"tache0": 0.05, "tache1": 0.15, "tache2": 0.25, "tache3": 0.35},
        }
        sous = {
            "aucun": {"tache0": 0.20, "tache1": 0.10, "tache2": 0.20, "tache3": 0.30},
            "0": {"tache0": 0.10, "tache1": 0.40, "tache2": 0.30, "tache3": 0.40},
            "0,1": {"tache0": 0.15, "tache1": 0.35, "tache2": 0.60, "tache3": 0.45},
            "0,1,2": {"tache0": 0.05, "tache1": 0.15, "tache2": 0.25, "tache3": 0.80},
        }
    points: dict = {}
    for point, valeurs in etats.items():
        bloc: dict = {"etat": _mesure(valeurs)}
        if point.startswith("W"):
            bloc["sans_rapide"] = _mesure(etats["T0"])
            bloc["rapide"] = {"sur_entite": _mesure(valeurs), "sur_valeur": _mesure(valeurs)}
            bloc["amplitude_rapide"] = {t: {"couche0_entite": 2.0, "couche0_valeur": 1.0} for t in TACHES}
        if point.startswith("S"):
            bloc["sans_le_neuf"] = _mesure(etats["T0"])
            bloc["neuf"] = {"sur_entite": _mesure(valeurs), "sur_valeur": _mesure(valeurs)}
            bloc["neuf_seul"] = _mesure(valeurs)
            bloc["amplitude_neuf"] = {t: {"couche0_entite": 3.0, "couche0_valeur": 1.5} for t in TACHES}
        points[point] = bloc
    return {
        "nature": "exploration sur graine pilote, aucun verdict",
        "graine": graine,
        "bras": "sommeil",
        "points": points,
        "controles": {
            "C-a": [True, True, True],
            "C-b": [True, True, True],
            "C-c": [True, True, True, True],
            "C-d": [True] * 7,
            "C-e": [True] * 7,
        },
        "sous_ensembles_S3": {cle: _mesure(valeurs) for cle, valeurs in sous.items()},
        "controles_tous_vrais": True,
    }


def _protection_synthetiques(graine: int) -> dict:
    """Une sortie de la sonde de protection en miniature : deux taches, deux variantes."""
    points: dict = {}
    for point in ("T0", "W1", "S1", "W2", "S2", "W3", "S3"):
        points[point] = {
            "tache0": {"val": 0.50, "test_id": 0.50, "test_ood": None},
            "tache1": {"val": 0.60, "test_id": 0.60, "test_ood": 0.40},
        }
    selectivite = {
        "expert0_couche0_tache0": {"entite": 0.50, "dernier": 0.40},
        "expert0_couche0_tache1": {"entite": 0.60, "dernier": 0.45},
        "expert1_couche0_tache0": {"entite": 0.30, "dernier": 0.20},
        "expert1_couche0_tache1": {"entite": 0.35, "dernier": 0.25},
    }
    variantes = {
        "lineaire": {
            "points": points,
            "K2": [True, True, True],
            "secondes": {"veille": 1.0, "sommeil": 2.0},
            "selectivite_S3": selectivite,
            "portes_S3": None,
            "biais_min_max": None,
        },
        "routeur": {
            "points": points,
            "K2": [True, True, True],
            "secondes": {"veille": 1.5, "sommeil": 2.5},
            "selectivite_S3": selectivite,
            "portes_S3": {"expert0_tache0": 0.50, "expert0_tache1": 0.60},
            "biais_min_max": None,
        },
    }
    return {
        "nature": "exploration sur graine pilote, aucun verdict",
        "graine": graine,
        "variantes": variantes,
        "controles": {"K2": {"lineaire": True, "routeur": True}, "K3": True, "K1": True},
        "controles_tous_vrais": True,
    }


def _ecrire(dossier: pathlib.Path, sonde: str, graine: int, donnee: dict) -> None:
    (dossier / f"{sonde}-{graine}.json").write_text(json.dumps(donnee), encoding="utf-8")


def _section(texte: str, titre: str) -> str:
    """La partie du texte qui suit un titre de section."""
    morceaux = texte.split(titre)
    assert len(morceaux) >= 2, f"section {titre!r} absente"
    return morceaux[1]


def _ligne_de(texte: str, prefixe: str) -> str:
    """La ligne de tableau qui commence par `prefixe`."""
    for ligne in texte.splitlines():
        if ligne.startswith(prefixe):
            return ligne
    raise AssertionError(f"aucune ligne commencant par {prefixe!r}")


def test_une_case_moyenne_min_max_avec_virgule(tmp_path, capsys) -> None:
    """La case porte la moyenne a trois decimales, l'etendue a deux, et la virgule decimal."""
    tables = _tables()
    for graine in (1000, 1001):
        _ecrire(tmp_path, "masques", graine, _masques_synthetiques(graine))
    assert tables.main(["masques", str(tmp_path)]) == 0
    sortie = capsys.readouterr().out
    # tache 0 a T0 : 0,50 et 0,30 -> moyenne 0,40, minimum 0,30, maximum 0,50.
    assert "| 0,400 [0,30-0,50] |" in _ligne_de(sortie, "| T0 |")


def test_une_valeur_absente_est_ignoree_et_une_case_vide_dash(tmp_path, capsys) -> None:
    """Un `None` ne compte pas dans la moyenne ; une case sans valeur porte un tiret."""
    tables = _tables()
    for graine in (1000, 1001):
        _ecrire(tmp_path, "masques", graine, _masques_synthetiques(graine))
    assert tables.main(["masques", str(tmp_path)]) == 0
    ligne = _ligne_de(capsys.readouterr().out, "| T0 |")
    # tache 1 : 0,20 puis `None` ; tache 2 : `None` deux fois.
    assert "| 0,200 [0,20-0,20] |" in ligne
    assert "| - |" in ligne


def test_les_cles_viennent_des_donnees_et_non_des_constantes(tmp_path, capsys) -> None:
    """Categories, amplitudes et sous-ensembles sont lus dans les donnees, pas imposes."""
    tables = _tables()
    for graine in (1000, 1001):
        _ecrire(tmp_path, "masques", graine, _masques_synthetiques(graine))
    assert tables.main(["masques", str(tmp_path)]) == 0
    sortie = capsys.readouterr().out
    # Deux categories et deux amplitudes, dans les donnees ; pas de troisieme.
    assert "sur_entite" in sortie and "sur_valeur" in sortie and "sur_autre" not in sortie
    assert "couche0_entite" in sortie and "couche1_entite" not in sortie
    # Quatre sous-ensembles, dont un a trois experts.
    assert "| 0,1,2 |" in sortie and "| 1,2 |" not in sortie


def test_la_borne_du_routage_parfait_et_son_moyenne(tmp_path, capsys) -> None:
    """La table du routage parfait : par tache, puis la moyenne des taches par graine.

    Controle negatif : la moyenne est prise par graine puis sur les graines, pas sur
    toutes les valeurs melangees, et le minimum ne se confond pas avec le maximum.
    """
    tables = _tables()
    for graine in (1000, 1001):
        _ecrire(tmp_path, "masques", graine, _masques_synthetiques(graine))
    assert tables.main(["masques", str(tmp_path)]) == 0
    section = _section(capsys.readouterr().out, "## Borne du routage parfait a S3")
    assert "| 0,300 [0,20-0,40] |" in _ligne_de(section, "| tache0 |")
    assert "| 0,500 [0,40-0,60] |" in _ligne_de(section, "| tache1 |")
    assert "| 0,700 [0,60-0,80] |" in _ligne_de(section, "| tache2 |")
    assert "| 0,900 [0,80-1,00] |" in _ligne_de(section, "| tache3 |")
    moyenne = _ligne_de(section, "| moyenne |")
    # Par graine : 0,70 et 0,50 -> moyenne 0,60, etendue 0,50-0,70.
    assert "| 0,600 [0,50-0,70] |" in moyenne
    # Melanger toutes les valeurs donnerait 0,20-1,00 ; inverser les bornes, 0,70-0,50.
    assert "| 0,600 [0,20-1,00] |" not in moyenne
    assert "| 0,600 [0,70-0,50] |" not in moyenne


def test_une_graine_manquante_est_toleree(tmp_path, capsys) -> None:
    """Un dossier partiel donne un tableau partiel, sans erreur : la moyenne porte sur ce qui est la."""
    tables = _tables()
    _ecrire(tmp_path, "masques", 1000, _masques_synthetiques(1000))
    assert tables.main(["masques", str(tmp_path)]) == 0
    ligne = _ligne_de(capsys.readouterr().out, "| T0 |")
    assert "| 0,500 [0,50-0,50] |" in ligne


def test_un_dossier_vide_rend_un_code_et_un_message(tmp_path, capsys) -> None:
    """Sans fichier pour la sonde demandee, le module rend 1 et dit pourquoi sur l'erreur."""
    tables = _tables()
    assert tables.main(["masques", str(tmp_path)]) == 1
    assert "masques" in capsys.readouterr().err
    assert tables.main(["protection", str(tmp_path)]) == 1


def test_un_usage_faux_rend_deux(tmp_path) -> None:
    """Un nom de sonde inconnu, ou un argument manquant, rendent le code d'usage."""
    tables = _tables()
    assert tables.main(["inconnu", str(tmp_path)]) == 2
    assert tables.main([]) == 2


def test_les_tables_de_protection_se_lisent(tmp_path, capsys) -> None:
    """Les tables de protection : etat par point, synthese, hors gabarit, selectivite, portes."""
    tables = _tables()
    for graine in (1000, 1001):
        _ecrire(tmp_path, "protection", graine, _protection_synthetiques(graine))
    assert tables.main(["protection", str(tmp_path)]) == 0
    sortie = capsys.readouterr().out
    assert "## lineaire" in sortie and "## routeur" in sortie
    # Synthese : tache 0 a T0, a S1 et a S3, puis acquis, distille, garde, moyenne.
    assert (
        "| lineaire | 0,500 [0,50-0,50] | 0,500 [0,50-0,50] | 0,500 [0,50-0,50] | "
        "0,600 [0,60-0,60] | 0,600 [0,60-0,60] | 0,600 [0,60-0,60] | 0,550 [0,55-0,55] |"
    ) in sortie
    # Hors gabarit : la tache 0 n'en a pas, la case porte un tiret.
    assert "| lineaire | - | 0,400 [0,40-0,40] |" in sortie
    assert "expert0 c0" in sortie and "expert1 c0" in sortie
    assert "## Portes a S3" in sortie and "| expert0 |" in sortie
    # Lectures par graine : l'ecart apparie, les taches deja vues, la tache 0 du routeur.
    assert "| routeur W1 | +0,000 | +0,000 | +0,000 |" in sortie
    assert "| 1001 | 0,500 | 0,500 | 0,500 | 0,500 | 0,500 |" in sortie
    assert "| routeur | 0,500 [0,50-0,50] | 0,500 [0,50-0,50] | 0,000 [0,00-0,00] |" in sortie


# --- Couche avec torch ----------------------------------------------------------------


@pytest.fixture(scope="module")
def toy():
    if torch is None:
        pytest.skip("torch absent")
    import sleep_weights_toy

    torch.set_num_threads(2)
    return sleep_weights_toy


@pytest.fixture(scope="module")
def sonde_probe():
    if torch is None:
        pytest.skip("torch absent")
    import sleep_weights_probe

    return sleep_weights_probe


@pytest.fixture(scope="module")
def sonde_masques():
    if torch is None:
        pytest.skip("torch absent")
    import sleep_weights_masks

    return sleep_weights_masks


@pytest.fixture(scope="module")
def sonde_protection():
    if torch is None:
        pytest.skip("torch absent")
    import sleep_weights_protection

    return sleep_weights_protection


@pytest.fixture(scope="module")
def dossier(tmp_path_factory) -> pathlib.Path:
    """Un dossier partage par la base et les deux sorties des sondes."""
    return tmp_path_factory.mktemp("sondes")


@pytest.fixture(scope="module")
def base(dossier, sonde_probe) -> pathlib.Path:
    """Une base enregistree par la sonde `pre`, deux pas, la graine pilote 1000."""
    chemin = dossier / "base-1000.pt"
    sortie = dossier / "pre-1000.json"
    code = sonde_probe.main(
        [
            "pre",
            "--steps",
            "2",
            "--every",
            "2",
            "--batch",
            "8",
            "--threads",
            "2",
            "--seed",
            "1000",
            "--per-pair",
            "8",
            "--save-base",
            str(chemin),
            "--out",
            str(sortie),
        ]
    )
    assert code == 0
    assert chemin.is_file()
    return chemin


@pytest.fixture(scope="module")
def masques(base, dossier, sonde_masques) -> pathlib.Path:
    """La sortie de la sonde des masques, deux pas de veille et de sommeil."""
    chemin = dossier / "masques-1000.json"
    code = sonde_masques.main(
        [
            "--base",
            str(base),
            "--seed",
            "1000",
            "--out",
            str(chemin),
            "--steps",
            "2",
            "--threads",
            "2",
        ]
    )
    assert code == 0
    return chemin


@pytest.fixture(scope="module")
def protection(base, masques, dossier, sonde_protection) -> pathlib.Path:
    """La sortie de la sonde de protection, les cinq variantes, deux pas."""
    chemin = dossier / "protection-1000.json"
    code = sonde_protection.main(
        [
            "--base",
            str(base),
            "--seed",
            "1000",
            "--reference",
            str(masques),
            "--out",
            str(chemin),
            "--steps",
            "2",
            "--threads",
            "2",
        ]
    )
    assert code == 0
    return chemin


def _modele_non_inerte(modele) -> None:
    """Remplit les matrices de rang faible : par defaut `B` est nulle et la branche est inerte."""
    torch.manual_seed(11)
    for l in range(modele.cfg.n_layers):
        modele.rapide_a[l].data.normal_(std=0.1)
        modele.rapide_b[l].data.normal_(std=0.1)
    for k in range(modele.cfg.n_experts * modele.cfg.n_layers):
        modele.lent_a[k].data.normal_(std=0.1)
        modele.lent_b[k].data.normal_(std=0.1)


@SANS_TORCH
class TestSondes:
    """Les deux sondes exploratoires, jouees a blanc, et le module qui les lit."""

    def test_la_base_se_charge_sous_la_config_du_calibrage(self, base, toy) -> None:
        """La base enregistree par `pre` a les formes de la configuration retenue."""
        chemin = RESEARCH.parents[0] / "results" / "pt16-sleep-poids-2026-12-22" / "calibration.json"
        retenue = json.loads(chemin.read_text(encoding="utf-8"))["retenue"]
        cfg = toy.Config(**retenue)
        modele = toy.ModeleTroisNiveaux(cfg)
        etat = torch.load(base, weights_only=True)
        assert len(etat) == len(modele.params_base())
        for attendu, obtenu in zip(modele.params_base(), etat):
            assert tuple(attendu.shape) == tuple(obtenu.shape)

    def test_la_sonde_des_masques_rend_ses_controles(self, masques) -> None:
        """Tous les controles sont vrais, et chaque liste de controles a la longueur annoncee."""
        rapport = json.loads(masques.read_text(encoding="utf-8"))
        assert rapport["controles_tous_vrais"] is True
        controles = rapport["controles"]
        assert set(controles) == {"C-a", "C-b", "C-c", "C-d", "C-e"}
        for nom, longueur in (("C-a", 3), ("C-b", 3), ("C-c", 4), ("C-d", 7), ("C-e", 7)):
            assert len(controles[nom]) == longueur, nom
            assert all(controles[nom]), nom

    def test_la_sonde_des_masques_publie_les_sept_points(self, masques) -> None:
        """Les points sont nommes et dans l'ordre, et les sous-ensembles ferment la mesure."""
        rapport = json.loads(masques.read_text(encoding="utf-8"))
        assert list(rapport["points"]) == ["T0", "W1", "S1", "W2", "S2", "W3", "S3"]
        sous = rapport["sous_ensembles_S3"]
        assert len(sous) == 8
        # Le sous-ensemble vide redonne l'etat de T0 : c'est le controle C-c.
        assert sous["aucun"] == rapport["points"]["T0"]["etat"]

    def test_deux_sondes_des_masques_identiques(self, sonde_masques, base, dossier, tmp_path) -> None:
        """Rejouer la sonde avec la meme graine et la meme base rend le meme fichier, octet pour octet."""
        sortie = tmp_path / "masques-1000.json"
        code = sonde_masques.main(
            [
                "--base",
                str(base),
                "--seed",
                "1000",
                "--out",
                str(sortie),
                "--steps",
                "2",
                "--threads",
                "2",
            ]
        )
        assert code == 0
        assert sortie.read_bytes() == (dossier / "masques-1000.json").read_bytes()

    @pytest.mark.parametrize("graine", [0, 1, 7, 42, 99, 1005])
    def test_les_sondes_refusent_une_graine_d_etude(
        self, graine, tmp_path, base, sonde_masques, sonde_protection
    ) -> None:
        """Une graine d'etude est refusee par les deux sondes, et rien n'est ecrit."""
        for sonde in (sonde_masques, sonde_protection):
            sortie = tmp_path / "refuse.json"
            with pytest.raises(SystemExit) as erreur:
                sonde.main(
                    [
                        "--base",
                        str(base),
                        "--seed",
                        str(graine),
                        "--out",
                        str(sortie),
                        "--steps",
                        "2",
                        "--threads",
                        "2",
                    ]
                )
            assert erreur.value.code == 2
            assert not sortie.exists()

    def test_les_masques_de_positions_separtissent_le_reste(self, toy, sonde_masques) -> None:
        """Entite, valeur et autre se partagent les positions, et le reste n'en est pas."""
        petit = toy.Config(
            d_model=32,
            n_layers=2,
            n_heads=2,
            d_ff=64,
            n_tasks=1,
            entities_task=24,
            batch_pre=16,
            batch_wake=8,
            batch_sleep=8,
        )
        taches = toy.generer_taches(0, petit)
        items = toy.encoder(taches[1].train[:32], taches[1].correspondance)
        masques = sonde_masques.categories(items.ids, items.length)
        dans = torch.arange(items.ids.shape[1])[None, :] < items.length[:, None]
        assert not (masques["entite"] & masques["valeur"]).any()
        assert not (masques["entite"] & masques["autre"]).any()
        assert not (masques["valeur"] & masques["autre"]).any()
        assert torch.equal(masque_union := masques["entite"] | masques["valeur"] | masques["autre"], dans)
        assert torch.equal(masques["non_entite"], masques["valeur"] | masques["autre"])
        assert masque_union.shape == dans.shape

    def test_le_passage_avant_reecrit_rend_les_memes_logits(self, toy, sonde_masques) -> None:
        """Le passage avant reecrit de la sonde rend les logits du sujet, branche par branche."""
        cfg = toy.Config()
        modele = toy.ModeleTroisNiveaux(cfg)
        _modele_non_inerte(modele)
        ids = torch.randint(0, toy.TAILLE_VOCAB, (4, toy.LARGEUR))
        length = torch.full((4,), toy.LARGEUR - 6, dtype=torch.long)
        branches = [("rapide", None), (0, None), (1, None)]
        mien = sonde_masques.avant(modele, ids, length, branches)
        sien = modele(ids, length, True, (0, 1))
        assert torch.equal(mien, sien), float((mien - sien).abs().max())

    def test_une_branche_masquee_vaut_son_absence(self, toy, sonde_masques) -> None:
        """Une branche dont le masque est partout faux ne change rien ; l'oter non plus."""
        cfg = toy.Config()
        modele = toy.ModeleTroisNiveaux(cfg)
        _modele_non_inerte(modele)
        ids = torch.randint(0, toy.TAILLE_VOCAB, (4, toy.LARGEUR))
        length = torch.full((4,), toy.LARGEUR - 6, dtype=torch.long)
        faux = torch.zeros_like(ids, dtype=torch.bool)
        avec = sonde_masques.avant(modele, ids, length, [("rapide", None), (0, faux), (1, None)])
        sans = sonde_masques.avant(modele, ids, length, [("rapide", None), (1, None)])
        assert torch.equal(avec, sans)
        # Controle negatif : la branche compte vraiment.
        complet = sonde_masques.avant(modele, ids, length, [("rapide", None), (0, None), (1, None)])
        assert not torch.equal(complet, sans)

    def test_la_sonde_de_protection_rend_ses_controles(self, protection) -> None:
        """Les controles de la sonde de protection : K1, K2 et K3 sont vrais."""
        rapport = json.loads(protection.read_text(encoding="utf-8"))
        assert rapport["controles_tous_vrais"] is True
        controles = rapport["controles"]
        assert controles["K1"] is True
        assert controles["K3"] is True
        assert all(controles["K2"].values())
        assert set(controles["K2"]) == {"lineaire", "lineaire_garde", "relu", "relu_garde", "routeur"}

    def test_les_variantes_de_protection_sont_completes(self, protection) -> None:
        """Chaque variante a ses sept points, ses quatre taches et ses trois champs."""
        rapport = json.loads(protection.read_text(encoding="utf-8"))
        assert set(rapport["variantes"]) == {"lineaire", "lineaire_garde", "relu", "relu_garde", "routeur"}
        for nom, variante in rapport["variantes"].items():
            assert list(variante["points"]) == ["T0", "W1", "S1", "W2", "S2", "W3", "S3"], nom
            for point, mesures in variante["points"].items():
                assert sorted(mesures) == ["tache0", "tache1", "tache2", "tache3"], (nom, point)
                for tache, champs in mesures.items():
                    assert sorted(champs) == ["test_id", "test_ood", "val"], (nom, point, tache)

    def test_les_portes_ne_sont_que_de_la_variante_routeur(self, protection) -> None:
        """Les portes ne sont mesurees que pour la variante qui en porte, et restent dans [0, 1]."""
        rapport = json.loads(protection.read_text(encoding="utf-8"))
        for nom, variante in rapport["variantes"].items():
            if nom == "routeur":
                portes = variante["portes_S3"]
                assert isinstance(portes, dict) and portes
                assert all(0.0 <= v <= 1.0 for v in portes.values())
            else:
                assert variante["portes_S3"] is None, nom
            # Le biais n'existe que la ou l'expert est non lineaire.
            assert (variante["biais_min_max"] is not None) == (nom in ("relu", "relu_garde")), nom

    def test_le_controle_k1_echoue_si_la_reference_change(
        self, masques, base, tmp_path, sonde_protection
    ) -> None:
        """Une seule precision changee dans la reference suffit a faire echouer K1."""
        altere = json.loads(masques.read_text(encoding="utf-8"))
        altere["points"]["S1"]["etat"]["tache0"]["test_id"] = 0.123456
        chemin = tmp_path / "reference-alteree.json"
        chemin.write_text(json.dumps(altere), encoding="utf-8")
        sortie = tmp_path / "protection-k1-faux.json"
        code = sonde_protection.main(
            [
                "--base",
                str(base),
                "--seed",
                "1000",
                "--reference",
                str(chemin),
                "--out",
                str(sortie),
                "--variantes",
                "lineaire",
                "--steps",
                "2",
                "--threads",
                "2",
            ]
        )
        assert code == 1
        rapport = json.loads(sortie.read_text(encoding="utf-8"))
        assert rapport["controles"]["K1"] is False

    def test_le_controle_k1_echoue_si_la_reference_manque(self, base, tmp_path, sonde_protection) -> None:
        """Sans reference, K1 n'est pas mesure : il est faux, et la sonde le dit."""
        sortie = tmp_path / "protection-k1-absent.json"
        code = sonde_protection.main(
            [
                "--base",
                str(base),
                "--seed",
                "1000",
                "--reference",
                str(tmp_path / "absent.json"),
                "--out",
                str(sortie),
                "--variantes",
                "lineaire",
                "--steps",
                "2",
                "--threads",
                "2",
            ]
        )
        assert code == 1
        rapport = json.loads(sortie.read_text(encoding="utf-8"))
        assert rapport["controles"]["K1"] is False
        assert "K1_note" in rapport

    def test_les_reves_excluent_l_entite_de_la_tache_courante(
        self, toy, sonde_protection, monkeypatch
    ) -> None:
        """Les reves portent une entite qui n'est pas celle de la tache courante, une seule fois.

        Controle du contrat annonce : la plage des entites de la tache est recalculee
        ici comme `reves_de` la calcule. Les reves sont raccourcies a 256 enonces,
        pour que le test reste court.
        """
        monkeypatch.setattr(sonde_protection, "N_REVES", 256)
        cfg = toy.Config()
        for tache in (1, 2, 3):
            reves = sonde_protection.reves_de(1000, tache, cfg)
            assert reves.ids.shape == (256, toy.LARGEUR)
            debut = toy.ENTITE0 + cfg.entities_pre + (tache - 1) * cfg.entities_task
            courantes = set(range(debut, debut + cfg.entities_task))
            for ligne, lg in zip(reves.ids.tolist(), reves.length.tolist()):
                entites = [j for j in ligne[:lg] if toy.ENTITE0 <= j < toy.MOT0]
                assert len(entites) == 1
                assert entites[0] not in courantes
        # Meme graine, meme tache : meme tirage ; tache differente : tirage different.
        assert torch.equal(
            sonde_protection.reves_de(1000, 1, cfg).ids,
            sonde_protection.reves_de(1000, 1, cfg).ids,
        )
        assert not torch.equal(
            sonde_protection.reves_de(1000, 1, cfg).ids,
            sonde_protection.reves_de(1000, 2, cfg).ids,
        )

    def test_la_porte_reste_une_probabilite(self, toy, sonde_protection) -> None:
        """La porte de l'expert est entre 0 et 1, et sa version logitique en est le logit."""
        cfg = toy.Config()
        sujet = sonde_protection.Sujet(cfg, relu=False, routeur=False)
        ids = torch.randint(0, toy.TAILLE_VOCAB, (5, toy.LARGEUR))
        length = torch.full((5,), toy.LARGEUR - 6, dtype=torch.long)
        porte = sujet.porte(ids, length, 0)
        assert porte.shape == (5,)
        assert torch.all((porte >= 0.0) & (porte <= 1.0))
        logit = sujet.porte(ids, length, 0, logit=True)
        assert torch.equal(torch.sigmoid(logit), porte)

    def test_le_sujet_rend_les_logits_du_modele(self, toy, sonde_protection) -> None:
        """Le sujet de la sonde de protection rend les logits du modele, chemin reecrit compris."""
        cfg = toy.Config()
        sujet = sonde_protection.Sujet(cfg, relu=False, routeur=False)
        _modele_non_inerte(sujet.modele)
        ids = torch.randint(0, toy.TAILLE_VOCAB, (4, toy.LARGEUR))
        length = torch.full((4,), toy.LARGEUR - 6, dtype=torch.long)
        reference = sujet.modele(ids, length, True, (0, 1))
        assert torch.equal(sujet.avant(ids, length, True, (0, 1)), reference)
        # `stats` force le chemin reecrit : les memes logits quand meme.
        stats: dict = {}
        assert torch.equal(sujet.avant(ids, length, True, (0, 1), stats), reference)
        assert stats

    def test_le_module_de_tables_lit_les_sorties_des_sondes(self, masques, protection, dossier, capsys) -> None:
        """Sur le dossier des deux sondes, le module de tables rend ses deux modes."""
        assert masques.parent == dossier and protection.parent == dossier
        tables = _tables()
        assert tables.main(["masques", str(dossier)]) == 0
        sortie = capsys.readouterr().out
        assert "## Etat (test_id)" in sortie
        assert tables.main(["protection", str(dossier)]) == 0
        sortie = capsys.readouterr().out
        for nom in ("lineaire", "lineaire_garde", "relu", "relu_garde", "routeur"):
            assert f"## {nom}" in sortie
