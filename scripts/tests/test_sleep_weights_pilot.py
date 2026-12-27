"""Tests de l'instrument PT-16 (#27376) : scelle, verdicts sans torch, sujet avec torch.

Deux couches, pour deux environnements :

* la couche **sans torch** tourne partout, y compris sur le lanceur de la CI des
  `scripts/tests`, qui ne porte pas torch : empreinte du protocole scelle, plafond
  de taille, et logique de verdict du rapport sur des `runs` synthetiques ;
* la couche **avec torch** est ignoree quand torch manque : tailles et disjonction
  des decoupes, positions de l'encodeur, masque causal et de remplissage, branche
  inerte a `B = 0`, gradient dirige vers le seul expert, egalite des budgets,
  determinisme d'un rejeu, formes de perte des bras.

Aucun test n'ecrit dans le depot : les `runs` synthetiques vivent en memoire.
"""

from __future__ import annotations

import argparse
import ast
import dataclasses
import hashlib
import importlib.util
import json
import pathlib
import re
import subprocess
import sys

import pytest

try:  # la CI des scripts/tests ne porte pas torch : la couche torch s'ignore alors
    import torch
except ImportError:  # pragma: no cover - depend de l'environnement, pas du code
    torch = None

RACINE = pathlib.Path(__file__).resolve().parents[2]
RESEARCH = RACINE / "scripts" / "research"
PROTOCOLE = RACINE / "docs" / "genai" / "pt16-sleep-poids-protocole.md"
PLAFOND_LIGNES = 800
SANS_TORCH = pytest.mark.skipif(torch is None, reason="torch absent de cet environnement")

if torch is not None:
    sys.path.insert(0, str(RESEARCH))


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


def _constante(nom_module: str, constante: str) -> str:
    """Lit une constante de module par AST : importer l'executeur demanderait torch."""
    arbre = ast.parse(_source(nom_module))
    for noeud in arbre.body:
        if isinstance(noeud, ast.Assign) and any(
            isinstance(c, ast.Name) and c.id == constante for c in noeud.targets
        ):
            return ast.literal_eval(noeud.value)
    raise AssertionError(f"{constante} absente de {nom_module}")


# --- Couche sans torch ---------------------------------------------------------------


def test_empreinte_du_protocole_scelle() -> None:
    """L'instrument embarque l'empreinte du document ; le document doit la porter (section 10)."""
    if not PROTOCOLE.is_file():
        pytest.skip("protocole absent de ce checkout")
    attendue = _constante("sleep_weights_pilot.py", "PROTOCOLE_SHA256")
    reelle = hashlib.sha256(PROTOCOLE.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
    assert reelle == attendue, "le document scelle a bouge : nouvelle version datee requise"


def test_scellements_versionnes() -> None:
    """Les quatre scellements sont enregistres, de v1 a v1.3, dans l'ordre."""
    scellements = _constante("sleep_weights_pilot.py", "SCELLEMENTS")
    assert list(scellements) == ["v1", "v1.1", "v1.2", "v1.3"]
    assert len({v for v in scellements.values()}) == 4


SCRIPTS = [
    "sleep_weights_toy.py",
    "sleep_weights_pilot.py",
    "sleep_weights_report.py",
    "sleep_weights_probe.py",
]


@pytest.mark.parametrize("nom", SCRIPTS)
def test_plafond_de_taille(nom: str) -> None:
    """Le cliquet du depot plafonne un script neuf a 800 lignes, comptees par `splitlines`."""
    assert len(_source(nom).splitlines()) < PLAFOND_LIGNES


@pytest.mark.parametrize("nom", SCRIPTS)
def test_pas_de_codeql_inerte_ni_d_emoji(nom: str) -> None:
    """Le depot interdit les commentaires `# codeql[...]` (inertes ici) et les emoji dans le code."""
    texte = _source(nom)
    assert "# codeql[" not in texte
    assert not re.search(r"[\U0001F300-\U0001FAFF☀-➿]", texte)


def test_rapport_sans_torch() -> None:
    """Le rapport doit tourner sans torch : il ne l'importe ni directement ni par l'executeur."""
    texte = _source("sleep_weights_report.py")
    assert "import torch" not in texte
    assert re.search(r"^\s*(import|from)\s+sleep_weights_pilot", texte, re.MULTILINE) is None


def _feuille(valeur: float) -> dict:
    return {"val": valeur, "test_id": valeur, "test_ood": valeur, "test_id_vraie": valeur}


def _runs(par_bras: dict, ecrase: dict | None = None) -> dict:
    """`runs` synthetique : cinq graines, onze bras.

    `par_bras` donne soit une valeur unique, soit un dict par champ (`val`, `test_id`,
    `test_ood`), le reste retombant a 0,5. `ecrase` remplace des cases precises.
    """
    ecrase = ecrase or {}
    rapport = _rapport()
    points = ("T0", "W1", "S1", "W2", "S2", "W3", "S3")
    taches = ("tache0", "tache1", "tache2", "tache3")
    graines = []
    for graine in rapport.GRAINES:
        bras = {}
        for nom in rapport.BRAS:
            reglage = par_bras.get(nom, 0.5)
            mesures = {}
            for point in points:
                mesures[point] = {}
                for tache in taches:
                    base = reglage if isinstance(reglage, dict) else {"val": reglage, "test_id": reglage, "test_ood": reglage}
                    feuille = _feuille(0.0) | base
                    for champ in feuille:
                        if (graine, nom, point, tache, champ) in ecrase:
                            feuille[champ] = ecrase[(graine, nom, point, tache, champ)]
                    mesures[point][tache] = feuille
            bras[nom] = {"pas": {}, "secondes": {}, "reve": [], "mesures": mesures}
        graines.append({"graine": graine, "bras": bras})
    return {"protocole_sha256": "x", "scellements": {}, "graines": graines}


#: Etat sain des bras qui portent une porte : `initial` dans sa bande, `seq` au-dessus de G1.
SAIN = {
    "initial": 0.25,
    "seq": {"val": 0.95, "test_id": 0.95, "test_ood": 0.60},
    "controle_permute": 0.90,
}


def _toutes_les_cases(graine: int, bras: str, champs=("val", "test_id", "test_ood", "test_id_vraie")) -> dict:
    """Ecrase toutes les cases d'un bras pour une graine : sert a fabriquer un ecart de signe."""
    return {
        (graine, bras, point, tache, champ): 0.0
        for point in ("T0", "W1", "S1", "W2", "S2", "W3", "S3")
        for tache in ("tache0", "tache1", "tache2", "tache3")
        for champ in champs
    }


def _rapport() -> object:
    return _charger("rapport_verdicts", RESEARCH / "sleep_weights_report.py")


def _temoin_permute_tenu(rapport) -> dict:
    """Cases du temoin qui passent G2 (i) et (ii) : validation 0,90, vraie cle 0,10."""
    return {
        (g, "controle_permute", point, tache, champ): 0.90
        for g in rapport.GRAINES
        for point in ("T0", "W1", "S1", "W2", "S2", "W3", "S3")
        for tache in ("tache0", "tache1", "tache2", "tache3")
        for champ in ("val", "test_id", "test_ood")
    } | {
        (g, "controle_permute", point, tache, "test_id_vraie"): 0.10
        for g in rapport.GRAINES
        for point in ("T0", "W1", "S1", "W2", "S2", "W3", "S3")
        for tache in ("tache0", "tache1", "tache2", "tache3")
    }


def test_h3_confirme_sur_ecart_unanime() -> None:
    """H3 : `sommeil` devance `seq_calibre` de 0,30 sur chaque graine, portes tenues -> CONFIRME."""
    rapport = _rapport()
    runs = _runs(SAIN | {"sommeil": 0.80, "seq_calibre": 0.50}, _temoin_permute_tenu(rapport))
    resultat = rapport.construire(runs, {})
    assert resultat["portes"]["toutes_ok"], resultat["portes"]
    assert resultat["hypotheses"]["H3"]["verdict"] == rapport.CONFIRME
    assert resultat["hypotheses"]["H3"]["moyenne"] == pytest.approx(0.30)


def test_h3_infirme_si_les_signes_divergent() -> None:
    """Un ecart moyen au seuil mais un signe contraire sur une graine : INFIRME, pas CONFIRME."""
    rapport = _rapport()
    ecrase = _temoin_permute_tenu(rapport) | _toutes_les_cases(0, "sommeil", ("val", "test_id", "test_ood"))
    runs = _runs(SAIN | {"sommeil": 0.80, "seq_calibre": 0.50}, ecrase)
    resultat = rapport.construire(runs, {})
    assert resultat["hypotheses"]["H3"]["verdict"] == rapport.INFIRME
    assert "signes" in resultat["hypotheses"]["H3"]["raison"]


def test_porte_g2_echouee_rend_tout_non_interpretable() -> None:
    """Si le temoin permute garde sa reponse sous la vraie cle, G2 (ii) echoue et tout est nul."""
    rapport = _rapport()
    ecrase = _temoin_permute_tenu(rapport)
    for g in rapport.GRAINES:
        for n, t in enumerate(("tache1", "tache2", "tache3"), start=1):
            ecrase[(g, "controle_permute", f"W{n}", t, "test_id_vraie")] = 0.90
    resultat = rapport.construire(_runs(SAIN | {"sommeil": 0.80, "seq_calibre": 0.50}, ecrase), {})
    assert not resultat["portes"]["G2"]["ok"]
    assert all(
        resultat["hypotheses"][h]["verdict"] == rapport.NON_INTERPRETABLE
        for h in ("H1", "H2", "H3", "H4", "H5", "H6", "H7", "H8")
    )


def test_toutes_les_graines_ecartees_le_rapport_s_affiche() -> None:
    """Une veille ratee partout ecarte les cinq graines : les moyennes manquent, le tableau reste lisible."""
    rapport = _rapport()
    ecrase = {
        (g, "seq", f"W{n}", f"tache{n}", "val"): 0.70 for g in rapport.GRAINES for n in (1, 2, 3)
    } | _temoin_permute_tenu(rapport)
    resultat = rapport.construire(_runs(SAIN | {"sommeil": 0.80, "seq_calibre": 0.50}, ecrase), {})
    assert resultat["graines_ecartees"] == sorted(rapport.GRAINES)
    lignes = rapport.table_hypotheses(resultat).splitlines()[2:]
    assert len(lignes) == 8 and all(rapport.NON_INTERPRETABLE in ligne for ligne in lignes)
    # Les ecarts par graine restent publies, et la raison nomme la porte, pas une mesure manquante.
    h2 = resultat["hypotheses"]["H2"]["retention_vs_acquisition"]
    assert sorted(h2["par_graine"]) == sorted(rapport.GRAINES) and h2["raison"] == rapport.AUCUNE_GRAINE


def test_porte_g0_hors_bande() -> None:
    """`initial` a 0,05 sort de la bande [0,15 ; 0,35] : G0 echoue et la graine est ecartee."""
    rapport = _rapport()
    ecrase = _temoin_permute_tenu(rapport)
    for point in ("T0", "W1", "S1", "W2", "S2", "W3", "S3"):
        for tache in ("tache1", "tache2", "tache3"):
            ecrase[(0, "initial", point, tache, "test_id")] = 0.05
    resultat = rapport.construire(_runs(SAIN | {"initial": 0.25, "sommeil": 0.80, "seq_calibre": 0.50}, ecrase), {})
    assert not resultat["portes"]["G0"]["ok"]
    assert resultat["portes"]["G0"]["graines_ecartees"] == [0]


def test_porte_g0_se_lit_sur_la_moyenne_de_la_graine() -> None:
    """v1.3 : une tache a 0,10 ne suffit plus si la moyenne des trois taches reste dans la bande."""
    rapport = _rapport()
    ecrase = _temoin_permute_tenu(rapport) | {(0, "initial", "T0", "tache1", "test_id"): 0.10}
    porte = rapport.construire(_runs(SAIN, ecrase), {})["portes"]["G0"]
    assert porte["ok"] and porte["graines_ecartees"] == []
    assert porte["detail"][0]["valeurs"][0] == 0.10
    assert porte["detail"][0]["moyenne"] == pytest.approx(0.20)


def _g2_vraie_cle(par_graine: dict, point: str | None = None) -> dict:
    """Porte G2 quand la vraie cle note `par_graine[g]`, a l'issue des veilles ou au point donne."""
    rapport = _rapport()
    ecrase = _temoin_permute_tenu(rapport) | {
        (g, "controle_permute", point or f"W{n}", f"tache{n}", "test_id_vraie"): v
        for g, v in par_graine.items()
        for n in (1, 2, 3)
    }
    return rapport.construire(_runs(SAIN, ecrase), {})["portes"]["G2"]


def test_porte_g2_ne_confond_pas_l_oubli_et_l_echec() -> None:
    """v1.3 : une tache oubliee revient au hasard a S3 sous toute cle ; la porte ne la compte pas."""
    porte = _g2_vraie_cle({g: 0.25 for g in (0, 1, 7, 42, 99)}, "S3")
    assert porte["ok"] and porte["graines_ecartees"] == []
    assert porte["ii"]["detail"][0]["final"] == [0.25, 0.25, 0.25]


def test_porte_g2_plafonne_la_moyenne_et_chaque_graine() -> None:
    """v1.3 : une graine a 0,22 passe si la moyenne tient ; au-dessus de 0,25, ou toutes a 0,22, non."""
    assert _g2_vraie_cle({0: 0.22})["ok"]
    seule = _g2_vraie_cle({7: 0.26})
    assert not seule["ok"] and seule["graines_ecartees"] == [7]
    toutes = _g2_vraie_cle({g: 0.22 for g in (0, 1, 7, 42, 99)})
    assert not toutes["ok"] and toutes["ii"]["moyenne"] == pytest.approx(0.22)


def test_h8_est_une_tolerance() -> None:
    """H8 est une tolerance : 0,03 de perte sur la tache 0 reste dans les 0,05 autorises."""
    rapport = _rapport()
    ecrase = _temoin_permute_tenu(rapport)
    for g in rapport.GRAINES:
        ecrase[(g, "sommeil", "T0", "tache0", "test_id")] = 0.80
        ecrase[(g, "sommeil", "S3", "tache0", "test_id")] = 0.77
    resultat = rapport.construire(_runs(SAIN | {"sommeil": 0.80}, ecrase), {})
    assert resultat["hypotheses"]["H8"]["verdict"] == rapport.CONFIRME
    assert resultat["hypotheses"]["H8"]["moyenne"] == pytest.approx(-0.03)


def test_tolerance_refuse_une_seule_graine_hors_bande() -> None:
    """La tolerance se lit par graine : une seule graine a -0,15 suffit a infirmer H8."""
    rapport = _rapport()
    ecrase = _temoin_permute_tenu(rapport)
    for g in rapport.GRAINES:
        ecrase[(g, "sommeil", "T0", "tache0", "test_id")] = 0.80
        ecrase[(g, "sommeil", "S3", "tache0", "test_id")] = 0.65 if g == 7 else 0.80
    resultat = rapport.construire(_runs(SAIN | {"sommeil": 0.80}, ecrase), {})
    assert resultat["hypotheses"]["H8"]["verdict"] == rapport.INFIRME


# --- Couche avec torch ----------------------------------------------------------------


@pytest.fixture(scope="module")
def toy():
    if torch is None:
        pytest.skip("torch absent")
    import sleep_weights_toy

    torch.set_num_threads(2)
    return sleep_weights_toy


@pytest.fixture(scope="module")
def petit(toy):
    return toy.Config(
        d_model=32, n_layers=2, n_heads=2, d_ff=64, n_tasks=1, entities_task=24,
        batch_pre=16, batch_wake=8, batch_sleep=8, steps_pre=12, steps_wake=6, steps_sleep=3,
        lr_sleep=1e-2, dreams=4, dream_top_k=2, dream_random=1,
        dream_isolated_steps=2, dream_restem_steps=3,
    )


@pytest.fixture(scope="module")
def donnees(toy, petit):
    taches = toy.generer_taches(0, petit)
    return taches, toy.preparer(taches)


def _coupe(items, n: int):
    """Les `n` premiers exemples d'un `Items` (le dataclass ne se decoupe pas lui-meme)."""
    return type(items)(items.ids[:n], items.length[:n], items.letter[:n])


@pytest.mark.usefixtures("toy")
class TestSujetJouet:
    """Le sujet du protocole, verifie sur un modele reduit."""

    @SANS_TORCH
    def test_vocabulaire_et_gabarits(self, toy) -> None:
        """Chaque jeton de gabarit a son identifiant, et tout identifiant tient dans le vocabulaire."""
        assert toy.TAILLE_VOCAB == toy.MOT0 + len(toy.MOTS)
        assert all(mot in toy.ID_MOT for p, s in toy.GABARITS for mot in (*p, *s))
        assert max(toy.ID_MOT.values()) < toy.TAILLE_VOCAB
        assert toy.LARGEUR >= max(len(p) + 1 + len(s) for p, s in toy.GABARITS) + 15

    @SANS_TORCH
    def test_decoupes_tailles_et_disjonction(self, toy, petit) -> None:
        """Tailles de la section 4, et aucun triplet (gabarit, entite, ordre) commun a deux decoupes."""
        taches = toy.generer_taches(0, petit)
        t0, t1 = taches[0], taches[1]
        assert (len(t0.train), len(t0.val), len(t0.test_id), len(t0.test_ood)) == (2304, 288, 288, 0)
        assert (len(t1.train), len(t1.val), len(t1.test_id), len(t1.test_ood)) == (192, 96, 96, 96)
        for decoupe in (t0.train, t0.val, t0.test_id):
            assert len(set(decoupe)) == len(decoupe)
        assert not set(t1.train) & (set(t1.val) | set(t1.test_id) | set(t1.test_ood))
        assert not set(t1.train) & set(t1.test_ood)

    @SANS_TORCH
    def test_extension_v13_tailles_et_decoupes_inchangees(self, toy) -> None:
        """Tailles de la v1.3 ; validation et tests au triplet pres ceux de la v1.2, sans fuite."""
        cfg = toy.Config()
        avant = toy.generer_taches(1000, cfg)
        apres = toy.etendre(avant, 1000, cfg)
        assert [len(t.train) for t in apres] == [18432, 9216, 9216, 9216]
        assert apres[0].train[: len(avant[0].train)] == avant[0].train
        for a, b in zip(avant, apres):
            assert (a.val, a.test_id, a.test_ood, a.correspondance) == (b.val, b.test_id, b.test_ood, b.correspondance)
            vus = toy._triplets(b.train)
            assert len(vus) == len(b.train)
            assert not vus & toy._triplets(b.val, b.test_id, b.test_ood)
        with pytest.raises(ValueError):
            toy.etendre(avant, 1000, dataclasses.replace(cfg, train_pre=4))

    @SANS_TORCH
    def test_identite_n_associe_jamais_entite_et_valeur(self, toy) -> None:
        """L'exercice montre tous les jetons des taches 1 a 3 et aucune de leurs correspondances."""
        train, val_ent, val_val = toy.exercice_identite(1000, toy.Config())
        assert [x.ids.shape[0] for x in (train, val_ent, val_val)] == [5760 + 1536, 720, 192]
        entites = set(range(toy.ENTITE0, toy.ENTITE0 + 120))
        valeurs = set(range(toy.VALEUR0, toy.VALEUR0 + 32))
        montres: set[int] = set()
        for ligne, lg, lettre in zip(train.ids.tolist(), train.length.tolist(), train.letter.tolist()):
            jetons = [j for j in ligne[:lg] if j in entites or j in valeurs]
            assert set(jetons) <= entites or set(jetons) <= valeurs  # jamais les deux familles
            demande, options = jetons[0], jetons[1:]
            assert len(set(options)) == 4 and options[lettre] == demande
            montres.add(demande)
        assert montres == entites | valeurs
        vus = {tuple(x) for x in train.ids.tolist()}
        assert not vus & {tuple(x) for x in val_ent.ids.tolist() + val_val.ids.tolist()}

    @SANS_TORCH
    def test_donnees_d_une_graine(self, toy) -> None:
        """Le pre-entrainement reunit tache 0 et identite ; le temoin s'elargit sous sa propre cle."""
        cfg = toy.Config()
        d = toy.donnees_de(1000, cfg)
        assert d.pre.ids.shape[0] == 18432 + 5760 + 1536
        assert [e.train.ids.shape[0] for e in d.encodees] == [18432, 9216, 9216, 9216]
        assert [e.train.ids.shape[0] for e in d.permutees[1:]] == [9216, 9216, 9216]
        # Memes entites, autre cle : les enonces du temoin ne sont pas ceux de la sequence.
        assert not torch.equal(d.permutees[1].train.ids, d.encodees[1].train.ids)
        assert not torch.equal(d.permutees[1].val.ids, d.encodees[1].val.ids)

    @SANS_TORCH
    def test_options_distinctes_et_correspondance_uniforme(self, toy, petit) -> None:
        """Quatre options distinctes par enonce, et autant d'entites par valeur (chance a 1/4)."""
        t1 = toy.generer_taches(0, petit)[1]
        assert all(len(set(opts)) == 4 for _, _, opts in t1.train)
        valeurs = sorted(t1.correspondance.values())
        assert valeurs.count(valeurs[0]) == len(t1.correspondance) // len(t1.valeurs)

    @SANS_TORCH
    def test_encodeur_positions_de_cible(self, toy, donnees) -> None:
        """`length` est la longueur de l'enonce, la lettre de reponse est au rang `length`."""
        taches, _ = donnees
        t1 = taches[1]
        enc = toy.encoder(t1.train, t1.correspondance)
        for i, (_, entite, opts) in enumerate(t1.train[:20]):
            lg = int(enc.length[i])
            assert int(enc.ids[i, lg]) == toy.LETTRES[int(enc.letter[i])]
            assert int(enc.letter[i]) == opts.index(t1.correspondance[entite])
            assert torch.all(enc.ids[i, lg + 1 :] == toy.PAD)

    @SANS_TORCH
    def test_masque_causal_et_remplissage(self, toy, petit, donnees) -> None:
        """Changer un jeton tardif ne change pas les logits anterieurs ; le remplissage est muet."""
        torch.manual_seed(0)
        modele = toy.ModeleTroisNiveaux(petit)
        _, enc = donnees
        items = _coupe(enc[1].train, 4)
        base = modele(items.ids, items.length, False, ())
        lg = int(items.length[0])
        autre = items.ids.clone()
        autre[0, -1] = (int(autre[0, -1]) + 7) % toy.TAILLE_VOCAB
        assert torch.allclose(base[0, :lg], modele(autre, items.length, False, ())[0, :lg])
        rempli = items.ids.clone()
        for i in range(rempli.shape[0]):
            rempli[i, int(items.length[i]) + 1 :] = toy.PAD
        assert torch.allclose(base[:, :lg], modele(rempli, items.length, False, ())[:, :lg])

    @SANS_TORCH
    def test_branche_inerte_a_b_zero(self, toy, petit, donnees) -> None:
        """Un expert neuf a `B = 0` ne change rien, et son gradient n'arrive qu'a lui."""
        torch.manual_seed(0)
        modele = toy.ModeleTroisNiveaux(petit)
        _, enc = donnees
        items = _coupe(enc[1].train, 4)
        assert torch.allclose(
            modele(items.ids, items.length, False, ()), modele(items.ids, items.length, False, (0,))
        )
        toy.fixer_trainable(modele, modele.params_expert(0))
        for p in modele.parameters():
            p.grad = None
        toy.perte(modele(items.ids, items.length, False, (0,)), items.length, items.letter).backward()
        expert = modele.params_expert(0)
        assert all(p.grad is not None for p in expert)
        # a B = 0, seule la matrice B recoit un gradient non nul ; A reste a zero (init LoRA)
        assert all(float(p.grad.abs().sum()) > 0 for p in expert[1::2])
        assert all(float(p.grad.abs().sum()) == 0 for p in expert[0::2])
        assert all(p.grad is None for p in modele.params_base())

    @SANS_TORCH
    def test_egalite_des_budgets(self, toy, petit, donnees) -> None:
        """`sommeil`, `seq_calibre` et `replay` coutent le meme nombre de pas (section 5)."""
        pilote = _charger("pilote_budgets", RESEARCH / "sleep_weights_pilot.py")
        _, enc = donnees
        modele, etat = pilote.pre_entrainer(0, enc[0].train, petit)
        pas = {}
        for bras in ("sommeil", "seq_calibre", "replay", "seq", "reinitialisation"):
            res = pilote.run_arm(modele, etat, enc, bras, petit, 0)
            pas[bras] = sum(v for k, v in res["pas"].items() if k in ("sommeil", "supplement"))
        assert pas["sommeil"] == pas["seq_calibre"] == pas["replay"] == petit.steps_sleep
        assert pas["seq"] == pas["reinitialisation"] == 0

    @SANS_TORCH
    def test_replay_passe_la_deuxieme_tache(self, toy, petit) -> None:
        """Des la deuxieme tache, `replay` reapprend sur la reunion des exemples deja vus."""
        pilote = _charger("pilote_replay", RESEARCH / "sleep_weights_pilot.py")
        cfg = dataclasses.replace(petit, n_tasks=2)
        enc = toy.preparer(toy.generer_taches(0, cfg))
        reunion = toy.fusionner([enc[1].train, enc[2].train])
        for champ in ("ids", "length", "letter"):
            attendu = torch.cat([getattr(enc[1].train, champ), getattr(enc[2].train, champ)])
            assert torch.equal(getattr(reunion, champ), attendu)
        modele, etat = pilote.pre_entrainer(0, enc[0].train, cfg)
        res = pilote.run_arm(modele, etat, enc, "replay", cfg, 0)
        assert res["pas"]["supplement"] == 2 * cfg.steps_sleep

    @SANS_TORCH
    def test_rejeu_identique(self, toy, petit, donnees) -> None:
        """Deux executions du meme bras sous la meme graine rendent les memes mesures (section 10)."""
        pilote = _charger("pilote_rejeu", RESEARCH / "sleep_weights_pilot.py")
        _, enc = donnees
        modele, etat = pilote.pre_entrainer(0, enc[0].train, petit)
        a = pilote.run_arm(modele, etat, enc, "sommeil", petit, 0)
        b = pilote.run_arm(modele, etat, enc, "sommeil", petit, 0)
        assert a["mesures"] == b["mesures"]
        assert a["pas"] == b["pas"]

    @SANS_TORCH
    def test_controle_permute_apprend_une_autre_cle(self, toy, donnees) -> None:
        """Le temoin permute tire ses exemples sous sa cle, sans point fixe, sans sortir du vocabulaire."""
        taches, _ = donnees
        permutees = toy.taches_permutees(taches, 0)
        assert permutees[0] is taches[0]
        for vraie, permutee in zip(taches[1:], permutees[1:]):
            assert all(permutee.correspondance[e] != vraie.correspondance[e] for e in vraie.correspondance)
            assert all(permutee.correspondance[e] in permutee.valeurs for e in permutee.correspondance)
            enc = toy.encoder(permutee.train[:32], permutee.correspondance)
            assert int(enc.ids.max()) < toy.TAILLE_VOCAB

    @SANS_TORCH
    def test_formes_de_perte_par_bras(self, toy) -> None:
        """Les trois formes de la section 6.2 : complete, sans imitation, hors politique."""
        pilote = _charger("pilote_pertes", RESEARCH / "sleep_weights_pilot.py")
        cfg = toy.Config()
        assert pilote._forme_perte("sommeil", cfg) == {"alpha": cfg.alpha, "lam": cfg.lam, "imite": True}
        assert pilote._forme_perte("sommeil_sans_lti", cfg) == {"alpha": 1.0, "lam": cfg.lam, "imite": False}
        assert pilote._forme_perte("sommeil_hors_politique", cfg) == {
            "alpha": cfg.alpha,
            "lam": 0.0,
            "imite": False,
        }

    @SANS_TORCH
    def test_rever_rend_ses_comptes(self, toy, petit, donnees) -> None:
        """Le dreaming rend ses comptes : reves, retenus, recompenses et pas consommes (section 6.2)."""
        _, enc = donnees
        torch.manual_seed(0)
        modele = toy.ModeleTroisNiveaux(petit)
        modele.remettre_a_zero(None)
        compte = toy.rever(modele, enc[1].val, enc[1].train, 0, (0,), petit)
        assert compte["reves"] == petit.dreams
        assert compte["retenus"] == petit.dream_top_k + petit.dream_random
        assert compte["pas"] >= petit.dream_isolated_steps * compte["retenus"]
        assert compte["importance_max"] >= compte["importance_min"] >= 0


@SANS_TORCH
def test_aucun_gpu_visible_pour_un_processus_neuf(toy) -> None:
    """Une valeur vide supprime la variable sous Windows : le processus fils revoyait le GPU."""
    lecture = "import os, torch; print(os.environ.get('CUDA_VISIBLE_DEVICES'), torch.cuda.is_available())"
    sortie = subprocess.run([sys.executable, "-c", lecture], capture_output=True, text=True, check=True).stdout
    assert sortie.split() == ["-1", "False"]


@SANS_TORCH
def test_meta_omet_la_config_sans_retenue(toy) -> None:
    """Sans configuration retenue, l'en-tete ne publie pas la config par defaut (revue 6252659729)."""
    pilote = _charger("sleep_weights_pilot_meta", RESEARCH / "sleep_weights_pilot.py")
    modele = toy.ModeleTroisNiveaux(pilote.Config())
    entete = pilote._meta(None, modele)
    assert "config" not in entete
    assert "config_absente" in entete and "aucun palier interpretable" in entete["config_absente"]
    assert "memoire_crete_mib" in entete and "memoire_crete_mio" not in entete
    assert all("steps_pre" not in cle for cle in entete)
    avec = pilote._meta(pilote.Config(), modele)
    assert avec["config"]["steps_pre"] == 0 and "config_absente" not in avec


@SANS_TORCH
def test_la_fusion_passe_par_la_ligne_de_commande(toy, tmp_path) -> None:
    """`merge` n'a pas d'option `--threads` : `main` la lisait quand meme et tombait avant d'ecrire."""
    pilote = _charger("sleep_weights_pilot_fusion", RESEARCH / "sleep_weights_pilot.py")
    for g in (0, 1):
        contenu = {"graine": g, "protocole_sha256": pilote.PROTOCOLE_SHA256, "bras": {b: {} for b in pilote.BRAS}}
        (tmp_path / f"etude_graine{g}.json").write_text(json.dumps(contenu), encoding="utf-8")
    assert pilote.main(["merge", "--dir", str(tmp_path), "--seeds", "0,1"]) == 0
    runs = json.loads((tmp_path / "runs.json").read_text(encoding="utf-8"))
    assert [c["graine"] for c in runs["graines"]] == [0, 1]
    with pytest.raises(SystemExit, match="graine 7 absente"):
        pilote.main(["merge", "--dir", str(tmp_path), "--seeds", "0,7"])
    # Seul `runs.json` est verse au depot : l'autocontrole doit pouvoir s'en contenter.
    for g in (0, 1):
        (tmp_path / f"etude_graine{g}.json").unlink()
    assert pilote.lire_graine(tmp_path, 1) == runs["graines"][1]
    with pytest.raises(SystemExit, match="graine 7 absente"):
        pilote.lire_graine(tmp_path, 7)


@pytest.fixture(scope="module")
def sonde(toy):
    if not (RESEARCH / "sleep_weights_probe.py").is_file():
        pytest.skip("sleep_weights_probe.py absent de ce checkout")
    import sleep_weights_probe

    return sleep_weights_probe


@SANS_TORCH
class TestSondes:
    """La sonde ne joue que des graines pilotes, et sa courbe vaut la grille qu'elle remplace."""

    @pytest.mark.parametrize("graine", [0, 1, 7, 42, 99, 1005])
    def test_refuse_une_graine_d_etude(self, sonde, tmp_path, graine) -> None:
        for commande in (["pre"], ["wake", "--base", "absente.pt"]):
            with pytest.raises(SystemExit) as sortie:
                sonde.main([*commande, "--steps", "1", "--seed", str(graine), "--out", str(tmp_path / "x.json")])
            assert sortie.value.code == 2
        assert not (tmp_path / "x.json").exists()

    def test_deux_graines_pilotes_donnent_deux_bases(self, sonde, toy, tmp_path) -> None:
        """Chaque graine pilote tire ses propres donnees et sa propre base, comme l'instrument."""
        sorties = {}
        for graine in (1000, 1001):
            base = tmp_path / f"{graine}.pt"
            sortie = tmp_path / f"{graine}.json"
            sonde.main(
                ["pre", "--steps", "2", "--every", "2", "--batch", "8", "--threads", "2", "--seed", str(graine),
                 "--per-pair", "8", "--save-base", str(base), "--out", str(sortie)]
            )
            assert json.loads(sortie.read_text(encoding="utf-8"))["graine"] == graine
            sorties[graine] = torch.load(base, weights_only=True)
        assert any(not torch.equal(a, b) for a, b in zip(sorties[1000], sorties[1001]))

    def test_pre_refuse_moins_d_enonces_que_la_v12(self, sonde, tmp_path) -> None:
        with pytest.raises(SystemExit) as sortie:
            sonde.main(["pre", "--steps", "1", "--per-pair", "4", "--out", str(tmp_path / "x.json")])
        assert sortie.value.code == 2

    @pytest.mark.parametrize(("options", "enonces"), [([], 2304), (["--per-pair", "16", "--identity", "2"], 6432)])
    def test_pre_sans_option_garde_les_enonces_de_la_v12(self, sonde, tmp_path, options, enonces) -> None:
        # 48 entites x 6 gabarits x 8 en v1.2 ; 16 par couple, plus (120 + 32) jetons x 6 gabarits x 2.
        out = tmp_path / "pre.json"
        assert sonde.main(["pre", "--steps", "1", "--batch", "8", "--out", str(out), *options]) == 0
        rapport = json.loads(out.read_text(encoding="utf-8"))
        assert rapport["enonces_apprentissage"] == enonces
        assert ("identite_entites" in rapport["points"][0]) == bool(options)

    def test_simulation_de_g2_encadre_un_eleve_qui_sait_et_un_eleve_qui_ignore(self, sonde) -> None:
        loi = sonde.loi_g2(300)
        # La valeur vraie n'est choisie que si la valeur permutee manque (4 fois sur 7), une fois sur quatre.
        assert loi["eleve_parfait"]["moyenne"] == pytest.approx(4 / 7 / 4, abs=0.01)
        assert loi["eleve_au_hasard"]["moyenne"] == pytest.approx(0.25, abs=0.01)
        assert loi["eleve_parfait"]["etude_refusee_a_tort"] < 0.05
        assert loi["eleve_au_hasard"]["etude_acceptee_a_tort"] < 0.05
        # La lecture de la v1.2, graine par graine, refusait bien plus souvent la meme etude.
        assert loi["eleve_parfait"]["etude_avec_une_graine_au_dessus"] > loi["eleve_parfait"]["etude_refusee_a_tort"]

    def test_sonde_des_portes_sur_une_base_enregistree(self, sonde, toy, tmp_path) -> None:
        torch.manual_seed(3)
        modele = toy.ModeleTroisNiveaux(toy.Config())
        torch.save([p.detach().clone() for p in modele.params_base()], tmp_path / "base.pt")
        out = tmp_path / "portes.json"
        tirages = ["--draws-g0", "4", "--draws-g2", "5"]
        assert sonde.main(["gates", "--base", str(tmp_path / "base.pt"), "--out", str(out), *tirages]) == 0
        g0 = json.loads(out.read_text(encoding="utf-8"))["g0"]
        assert g0["tache_seule"]["moyenne"] == pytest.approx(0.25, abs=0.1)
        assert g0["moyenne_des_trois"]["ecart_type"] >= 0

    def test_sans_option_le_sujet_est_celui_du_protocole(self, sonde, toy) -> None:
        scelle = toy.Config()
        assert sonde.sujet(argparse.Namespace(d_model=64, layers=2, entities=48)) == scelle
        elargi = sonde.sujet(argparse.Namespace(d_model=128, layers=4, entities=16))
        assert (elargi.d_model, elargi.n_layers, elargi.d_ff, elargi.entities_pre) == (128, 4, 256, 16)

    def test_separation_distingue_jetons_confondus_et_jetons_propres(self, sonde) -> None:
        orthogonaux = sonde.separation(torch.eye(4))
        assert orthogonaux["cosinus_moyen"] == 0.0
        # Meme direction pour tous, plus un ecart mille fois plus petit : jetons confondus.
        confondus = sonde.separation(torch.ones(4, 4) + 1e-3 * torch.eye(4))
        assert confondus["cosinus_moyen"] > 0.999
        assert confondus["part_propre"] < 1e-2 * orthogonaux["part_propre"]

    def test_sonde_jetons_lit_une_base_enregistree(self, sonde, toy, tmp_path) -> None:
        torch.manual_seed(3)
        modele = toy.ModeleTroisNiveaux(toy.Config())
        torch.save([p.detach().clone() for p in modele.params_base()], tmp_path / "base.pt")
        out = tmp_path / "jetons.json"
        assert sonde.main(["tokens", "--base", str(tmp_path / "base.pt"), "--out", str(out)]) == 0
        rapport = json.loads(out.read_text(encoding="utf-8"))
        # A l'initialisation, un jeton jamais vu est aussi separable qu'un jeton vu.
        vus, neufs = (rapport[k]["part_propre"] for k in ("entites_vues", "entites_jamais_vues"))
        assert 0.8 < neufs / vus < 1.25

    def test_un_point_de_courbe_vaut_un_entrainement_de_meme_longueur(self, sonde, toy) -> None:
        cfg = toy.Config()
        t0 = toy.generer_taches(1000, cfg)[0]
        items = toy.encoder(t0.train, t0.correspondance)

        def base():
            torch.manual_seed(7)
            modele = toy.ModeleTroisNiveaux(cfg)
            toy.fixer_trainable(modele, modele.params_base())
            return modele

        direct = base()
        toy.entrainer(direct, items, 4, cfg.lr_pre, 16, ())
        suivi, releves = base(), {}

        def releve(pas, _perte) -> None:
            toy.evaluer(suivi, items, ())
            releves[pas] = [p.detach().clone() for p in suivi.params_base()]

        sonde.courbe(suivi, items, 6, 2, cfg.lr_pre, 16, releve)
        assert sorted(releves) == [2, 4, 6]
        for attendu, obtenu in zip(direct.params_base(), releves[4]):
            assert torch.equal(attendu, obtenu)
