"""Tests du depot MESURE par la garde de fraicheur du tirage (#30112, c0236).

Constat fonde (DM `c0236-friction-picker-divergent` du 03/12, relayee par
myia-po-2026:CoursIA-2) : depuis un worktree neuf a HEAD = origin/main et
arbre propre, le tirage emettait MAIN_PERIME (-252 commits) et
ORGANE_DIVERGENT. La mesure portait le depot du SCRIPT
(`Path(__file__).resolve().parents[2]`), donc un autre arbre que celui de
l'operateur, quand le tirage est lance depuis un autre worktree.

Ces tests pinnent :

* le depot MESURE est le checkout du LANCEMENT, pas celui du script ;
* un depot qui n'est pas un checkout CoursIA ne remplace jamais le depot
  du script (le repli) ;
* le code EXECUTE different de l'etat MESURE se dit (DEPAS_DU_TIRAGE) :
  mesurer le bon arbre ne doit pas faire perdre le signal sur le code qui
  tourne ;
* le repli, lui, ne dit rien.

Aucun test ne touche le reseau : la garde est mockee sur `mf.garder` et
`mf.garder_et_dire`, et la recherche de la racine ne lance aucun processus.
"""
from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from coordination import main_freshness as mf  # noqa: E402
from coordination import tapis_etat_commit as tec  # noqa: E402
from coordination import tapis_rapide as tr  # noqa: E402
from coordination import tapis_service as ts  # noqa: E402

DEPOT_DU_SCRIPT = tec.depot()


def _checkout(tmp_path: Path, nom: str = "wt", marqueur: bool = True) -> Path:
    """Un checkout CoursIA factice : `.git` + le chemin du tirage."""
    racine = tmp_path / nom
    (racine / ".git").mkdir(parents=True)
    if marqueur:
        cible = racine / tec.MARQUEUR_CHECKOUT
        cible.parent.mkdir(parents=True, exist_ok=True)
        cible.write_bytes((DEPOT_DU_SCRIPT / tec.MARQUEUR_CHECKOUT).read_bytes())
    return racine


def _verdict(refuse: bool = False) -> dict:
    return {"ok": not refuse, "refuse": refuse, "degrade": False, "outre_passe": False,
            "ecart": None, "raisons_dures": [], "raisons_degradees": [],
            "raisons": [{"code": "MESURE_IMPOSSIBLE", "motif": "test",
                         "remede": "test"}] if refuse else []}


def _module_divergent(wt: Path, contenu: str = "# version locale\n") -> str:
    """Ecrit un module du tirage, different dans le checkout factice."""
    rel = mf.ORGANES[0]
    cible = wt / rel
    cible.parent.mkdir(parents=True, exist_ok=True)
    cible.write_text(contenu, encoding="utf-8")
    return rel


def test_le_tirage_mesure_le_checkout_du_lancement(monkeypatch, tmp_path):
    """Le depot mesure est celui d'ou le tirage est lance.

    Temoin du correctif : avant, la garde recevait le depot du SCRIPT, et
    ce test echouait sur l'egalite des deux chemins.
    """
    vus: list[str] = []

    def _garder(depot, allow_stale=False, **kw):
        vus.append(str(depot))
        return _verdict(refuse=True)

    monkeypatch.setattr(mf, "garder", _garder)
    wt = _checkout(tmp_path)
    monkeypatch.chdir(wt)
    rc = tr.main(["--lane", "myia-po-2024:CoursIA-2"])
    assert rc == 4  # la garde refuse : le tirage s'arrete, rien n'est servi
    assert vus, "la garde n'a pas ete appele"
    assert Path(vus[0]).resolve() == wt.resolve(), (
        "la garde a mesure %s, pas le checkout du lancement %s"
        % (vus[0], wt))


def test_un_depot_qui_nest_pas_un_checkout_coursia_ne_remplace_pas_le_depot(
        monkeypatch, tmp_path):
    """Hors checkout CoursIA, la mesure porte le depot du script (le repli)."""
    vus: list[str] = []

    def _garder(depot, allow_stale=False, **kw):
        vus.append(str(depot))
        return _verdict(refuse=True)

    monkeypatch.setattr(mf, "garder", _garder)
    etranger = tmp_path / "ailleurs"
    (etranger / ".git").mkdir(parents=True)
    monkeypatch.chdir(etranger)
    tr.main(["--lane", "myia-po-2024:CoursIA-2"])
    assert Path(vus[0]).resolve() == DEPOT_DU_SCRIPT.resolve()


def test_checkout_de_lancement_reconnait_le_checkout_coursia(monkeypatch, tmp_path):
    wt = _checkout(tmp_path)
    monkeypatch.chdir(wt)
    assert tec.checkout_de_lancement() == wt
    sous = wt / "scripts" / "coordination"
    sous.mkdir(parents=True, exist_ok=True)
    monkeypatch.chdir(sous)
    assert tec.checkout_de_lancement() == wt


def test_checkout_de_lancement_renvoie_none_hors_checkout(monkeypatch, tmp_path):
    etranger = tmp_path / "ailleurs"
    (etranger / ".git").mkdir(parents=True)
    monkeypatch.chdir(etranger)
    assert tec.checkout_de_lancement() is None
    monkeypatch.chdir(tmp_path)
    assert tec.checkout_de_lancement() is None


def test_le_code_execute_different_de_l_etat_mesure_est_dit(monkeypatch, tmp_path):
    """Le code execute n'est pas l'etat mesure : le signal ne se perd pas."""
    wt = _checkout(tmp_path)
    rel = _module_divergent(wt)
    monkeypatch.chdir(wt)
    monkeypatch.setattr(mf, "garder_et_dire", lambda depot, **kw: _verdict())
    rendu = ts.garde_de_fraicheur(DEPOT_DU_SCRIPT)
    assert rendu["depas"] == [rel]


def test_le_repli_ne_declenche_pas_le_depas(monkeypatch, tmp_path):
    """Meme arbre des deux cotes : rien a dire."""
    etranger = tmp_path / "ailleurs"
    (etranger / ".git").mkdir(parents=True)
    monkeypatch.chdir(etranger)
    monkeypatch.setattr(mf, "garder_et_dire", lambda depot, **kw: _verdict())
    rendu = ts.garde_de_fraicheur(DEPOT_DU_SCRIPT)
    assert "depas" not in rendu


def test_le_depas_est_dit_sur_stderr(monkeypatch, capsys):
    """Le DEPAS se dit la ou la lane lit l'avertissement (stderr)."""
    rel = mf.ORGANES[0]
    monkeypatch.setattr(ts, "garde_de_fraicheur",
                        lambda *a, **k: {"refuse": True, "depas": [rel]})
    rc = tr.main(["--lane", "myia-po-2024:CoursIA-2"])
    capture = capsys.readouterr()
    assert rc == 4
    assert "DEPAS_DU_TIRAGE" in capture.err
    assert rel in capture.err


def test_la_divergence_porte_sur_le_contenu_des_modules(monkeypatch, tmp_path):
    """La comparaison porte sur les octets, pas sur la presence du fichier."""
    wt = _checkout(tmp_path)
    rel = _module_divergent(wt, "# version locale\n")
    monkeypatch.chdir(wt)
    monkeypatch.setattr(mf, "garder_et_dire", lambda depot, **kw: _verdict())
    assert ts.garde_de_fraicheur(DEPOT_DU_SCRIPT)["depas"] == [rel]
    # Le MEME contenu des deux cotes : plus rien a dire.
    (wt / rel).write_bytes((DEPOT_DU_SCRIPT / rel).read_bytes())
    assert "depas" not in ts.garde_de_fraicheur(DEPOT_DU_SCRIPT)
