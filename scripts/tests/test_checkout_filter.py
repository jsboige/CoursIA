"""Tests du census des sites de checkout a historique complet (issue #26383).

Ce qui est teste ici n'est pas le nombre de sites du depot -- il bouge a
chaque PR qui touche un workflow -- mais la **decision** de l'organe :

1. un site reel (`fetch-depth: 0` dans une etape `actions/checkout`) sans
   `filter:` est signale, et le code de sortie vaut 1 ;
2. une ligne **commentee** n'est PAS un site : c'est exactement l'erreur de
   mesure que la fenetre de +/- 4 lignes commettait (25 « sans filtre » la
   ou le parsing YAML en donne 0) ;
3. un `fetch-depth: 0` ecrit en chaine (`"0"`) est un site ;
4. un site pourvu d'un `filter:` n'est pas signale ;
5. l'etat reel du depot est sans site sans filtre, **et** le census n'est
   pas vide : un zero de site ne prouverait rien si le census etait vide.

Le depot est lu par parsing YAML : c'est la propriete qui distingue cet
organe d'une fenetre de lignes.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

RACINE = Path(__file__).resolve().parents[2]
CI_DIR = RACINE / "scripts" / "ci"
sys.path.insert(0, str(CI_DIR))

import check_checkout_filter as m  # noqa: E402


def _ecrire_workflow(repertoire: Path, nom: str, corps: str) -> Path:
    """Ecrit un workflow de fixture et renvoie son chemin."""
    chemin = repertoire / nom
    chemin.write_text(corps, encoding="utf-8")
    return chemin


def test_site_sans_filtre_est_signale(tmp_path: Path) -> None:
    """Un site reel sans filtre est signale, et le code de sortie vaut 1."""
    _ecrire_workflow(
        tmp_path,
        "a.yml",
        "name: a\n"
        "on: [push]\n"
        "jobs:\n"
        "  j:\n"
        "    runs-on: ubuntu-latest\n"
        "    steps:\n"
        "      - uses: actions/checkout@v4\n"
        "        with:\n"
        "          fetch-depth: 0\n",
    )
    rapport = m.scanner(tmp_path)
    assert rapport["findings"], "le site sans filtre n'a pas ete signale"
    finding = rapport["findings"][0]
    assert finding["type"] == "site_sans_filtre"
    assert finding["workflow"] == "a.yml"
    assert finding["job"] == "j"
    assert rapport["census"]["sites_historique_complet"] == 1
    assert rapport["census"]["sans_filtre_signale"] == 1
    assert m.main(["--workflows-dir", str(tmp_path)]) == 1


def test_ligne_commentee_nest_pas_un_site(tmp_path: Path) -> None:
    """Une ligne commentee ne compte pas : c'est le piege de la fenetre de lignes."""
    _ecrire_workflow(
        tmp_path,
        "b.yml",
        "name: b\n"
        "on: [push]\n"
        "jobs:\n"
        "  j:\n"
        "    runs-on: ubuntu-latest\n"
        "    steps:\n"
        "      - uses: actions/checkout@v4\n"
        "        with:\n"
        "          # fetch-depth: 0 -- ce site est explique, pas actif\n"
        "          fetch-depth: 1\n"
        "      - uses: actions/checkout@v4\n"
        "        with:\n"
        "          # filter: blob:none\n"
        "          ref: ${{ github.sha }}\n",
    )
    rapport = m.scanner(tmp_path)
    assert rapport["findings"] == [], "une ligne commentee a ete comptee comme un site"
    assert rapport["census"]["sites_historique_complet"] == 0
    assert m.main(["--workflows-dir", str(tmp_path)]) == 0


def test_profondeur_entre_chaine_est_un_site(tmp_path: Path) -> None:
    """`fetch-depth: "0"` telecharge autant que `fetch-depth: 0` : c'est un site."""
    _ecrire_workflow(
        tmp_path,
        "c.yml",
        "name: c\n"
        "on: [push]\n"
        "jobs:\n"
        "  j:\n"
        "    runs-on: ubuntu-latest\n"
        "    steps:\n"
        "      - uses: actions/checkout@v4\n"
        "        with:\n"
        '          fetch-depth: "0"\n',
    )
    rapport = m.scanner(tmp_path)
    assert len(rapport["findings"]) == 1
    assert rapport["census"]["sans_filtre_signale"] == 1


def test_site_avec_filtre_nest_pas_signale(tmp_path: Path) -> None:
    """Un site pourvu d'un filtre passe."""
    _ecrire_workflow(
        tmp_path,
        "d.yml",
        "name: d\n"
        "on: [push]\n"
        "jobs:\n"
        "  j:\n"
        "    runs-on: ubuntu-latest\n"
        "    steps:\n"
        "      - uses: actions/checkout@v4\n"
        "        with:\n"
        "          fetch-depth: 0\n"
        "          filter: blob:none\n",
    )
    rapport = m.scanner(tmp_path)
    assert rapport["findings"] == []
    assert rapport["census"]["avec_filtre"] == 1
    assert rapport["census"]["sites_historique_complet"] == 1
    assert m.main(["--workflows-dir", str(tmp_path)]) == 0


def test_filtre_vide_compte_comme_absent(tmp_path: Path) -> None:
    """`filter:` vide ne filtre rien : le site compte comme sans filtre."""
    _ecrire_workflow(
        tmp_path,
        "e.yml",
        "name: e\n"
        "on: [push]\n"
        "jobs:\n"
        "  j:\n"
        "    runs-on: ubuntu-latest\n"
        "    steps:\n"
        "      - uses: actions/checkout@v4\n"
        "        with:\n"
        "          fetch-depth: 0\n"
        '          filter: ""\n',
    )
    rapport = m.scanner(tmp_path)
    assert len(rapport["findings"]) == 1


def test_sortie_json_expose_le_census(tmp_path: Path, capsys: object) -> None:
    """La sortie JSON porte le census et les findings (mode consomme par la CI)."""
    _ecrire_workflow(
        tmp_path,
        "f.yml",
        "name: f\n"
        "on: [push]\n"
        "jobs:\n"
        "  j:\n"
        "    runs-on: ubuntu-latest\n"
        "    steps:\n"
        "      - uses: actions/checkout@v4\n"
        "        with:\n"
        "          fetch-depth: 0\n",
    )
    code = m.main(["--workflows-dir", str(tmp_path), "--json"])
    assert code == 1
    charge = json.loads(capsys.readouterr().out)  # type: ignore[attr-defined]
    assert charge["census"]["sans_filtre_signale"] == 1
    assert len(charge["findings"]) == 1


def test_marqueur_de_justification_reconnait_le_site(tmp_path: Path) -> None:
    """Un site sans filtre mais justifie par le marqueur n'est pas signale."""
    _ecrire_workflow(
        tmp_path,
        "g.yml",
        "name: g\n"
        "on: [push]\n"
        "jobs:\n"
        "  j:\n"
        "    runs-on: ubuntu-latest\n"
        "    steps:\n"
        "      - uses: actions/checkout@v4\n"
        "        with:\n"
        "          # CHECKOUT-FULL-HISTORY-JUSTIFIED: l'organe lit --diff-filter=A\n"
        "          fetch-depth: 0\n",
    )
    rapport = m.scanner(tmp_path)
    assert rapport["findings"] == [], "un site justifie a ete signale"
    assert len(rapport["justifies"]) == 1
    assert rapport["census"]["sans_filtre_justifie"] == 1
    assert m.main(["--workflows-dir", str(tmp_path)]) == 0


def test_marqueur_sans_raison_ne_justifie_rien(tmp_path: Path) -> None:
    """Un marqueur sans raison ne justifie pas : le site reste signale."""
    _ecrire_workflow(
        tmp_path,
        "h.yml",
        "name: h\n"
        "on: [push]\n"
        "jobs:\n"
        "  j:\n"
        "    runs-on: ubuntu-latest\n"
        "    steps:\n"
        "      - uses: actions/checkout@v4\n"
        "        with:\n"
        "          # CHECKOUT-FULL-HISTORY-JUSTIFIED:\n"
        "          fetch-depth: 0\n",
    )
    rapport = m.scanner(tmp_path)
    assert len(rapport["findings"]) == 1, "un marqueur vide a.justifie le site"
    assert rapport["justifies"] == []


def test_etat_reel_du_depot_sans_site_sans_filtre() -> None:
    """Le depot ne porte aucun site a historique complet sans filtre ni justification.

    Le census n'est pas vide : si les sites n'existaient plus, le zero ne
    prouverait plus rien.
    """
    rapport = m.scanner(m.WORKFLOWS_DEFAUT)
    assert rapport["findings"] == [], (
        "sites a historique complet sans filtre ni justification : "
        f"{[f['workflow'] for f in rapport['findings']]}"
    )
    census = rapport["census"]
    assert census["workflows"] > 100, "le depot lu n'est pas le depot du projet"
    assert census["sites_historique_complet"] > 0, "le census est vide : il ne prouve rien"
    assert census["avec_filtre"] + census["sans_filtre_justifie"] == census[
        "sites_historique_complet"
    ]
