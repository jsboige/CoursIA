"""Tests de l'organe de qualification des crates Rust (#30949).

Toutes les sources sont **simulees** : aucun appel reseau, aucun depot
touche. Les tests verifient trois choses :

1. la lecture d'une licence : MIT nu, MIT + rider, texte vide ;
2. le verdict : chaque fait mesure declenche le verdict qu'il merite ;
3. le regroupement des crates publiees par depot d'origine.

Le test temoin du rider utilise le **texte reel** du LICENSE d'un projet Franken
(empreinte `32a82e0a...`), etoilu dans le gisement partage : le predicat doit
dire vrai sur le texte qu'il reconnait, pas sur un texte arrange.
"""

from __future__ import annotations

import hashlib
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "notebook_tools"))

import rust_crate_qualification as rcq  # noqa: E402

#: Texte MIT minimal, sans rider : la licence de reference.
MIT_NU = """MIT License

Copyright (c) 2026 Quelqu Un

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction.
"""

#: Fragments du rider OpenAI/Anthropic, relevés sur le LICENSE réel.
RIDER = """ADDITIONAL RIDER / RESTRICTION (OpenAI / Anthropic):

This rider is part of the "conditions" of this License. In the event of any
conflict between this rider and any other portion of this License, this rider
controls.

"Restricted Parties" means OpenAI, L.L.C.; Anthropic, PBC; any of their
respective Affiliates; and any person or entity acting directly or indirectly
on behalf of, for the benefit of, or under the direction of any of the foregoing
(including any officer, director, employee, contractor, agent, consultant,
service provider, or representative).

Notwithstanding any other provision of this License, no rights are granted to
any Restricted Party.
"""


def _mesure(**kwargs) -> rcq.Mesure:
    """Construit une mesure avec des valeurs par defaut neutres."""
    defauts = {
        "projet": "Dicklesworthstone/franken_numpy",
        "famille": "numpy",
        "est_mit": True,
    }
    defauts.update(kwargs)
    return rcq.Mesure(**defauts)


class TestLectureDeLicence:
    """Ce que l'organe lit dans un texte de licence."""

    def test_un_mit_nu_ne_donne_pas_de_rider(self):
        analyse = rcq.detecter_rider(MIT_NU)
        assert analyse["est_mit"] is True
        assert analyse["rider"] is False
        assert analyse["bloque_acteurs_ia"] is False

    def test_le_rider_est_reconnu_et_bloque_les_acteurs_ia(self):
        analyse = rcq.detecter_rider(MIT_NU + RIDER)
        assert analyse["est_mit"] is True
        assert analyse["rider"] is True
        assert analyse["bloque_acteurs_ia"] is True

    def test_le_rider_cite_les_clauses_qui_porte_le_verdict(self):
        analyse = rcq.detecter_rider(MIT_NU + RIDER)
        assert analyse["clauses"], "le verdict doit s'appuyer sur un extrait cite"
        assert any("Restricted Party" in c for c in analyse["clauses"])

    def test_un_texte_vide_ne_produit_aucun_verdict(self):
        analyse = rcq.detecter_rider("")
        assert analyse == {
            "est_mit": False,
            "rider": False,
            "bloque_acteurs_ia": False,
            "clauses": [],
        }

    def test_une_licence_sans_mention_des_acteurs_ne_bloque_pas(self):
        # Un rider qui ne vise que des personnes physiques ne restreint pas
        # les agents : le predicat doit distinguer les deux cas.
        analyse = rcq.detecter_rider(MIT_NU + "no rights are granted to any Restricted Party")
        assert analyse["rider"] is True
        assert analyse["bloque_acteurs_ia"] is False


class TestVerdict:
    """Le verdict ne depend que de faits mesures -- et de la porte de droits."""

    def test_en_lecture_stricte_le_rider_bloquant_les_agents_reporte_le_projet(self):
        # Lecture d'avant la decision du mainteneur du 2026-12-21 : le rider
        # suspend l'adoption. Elle reste rejouable.
        verdict, motif = rcq.decider(
            _mesure(rider=True, rider_bloque_acteurs_ia=True), porte_rider_levee=False
        )
        assert verdict == "REPORT"
        assert "droits non etablis" in motif

    def test_la_porte_levee_ne_suspend_plus_l_adoption_sur_le_seul_rider(self):
        # Decision du mainteneur du 2026-12-21 (question Z27) : le rider
        # n'exclut pas les acteurs de la flotte. Un projet distribue passe en
        # qualification fine, et le motif nomme l'escorte de la clause.
        verdict, motif = rcq.decider(
            _mesure(
                rider=True,
                rider_bloque_acteurs_ia=True,
                crates_publiees=[{"nom": "fnp-ndarray", "telechargements": 10}],
            )
        )
        assert verdict == "RETESTER"
        assert "2026-12-21" in motif
        assert "THIRD_PARTY_NOTICES.md" in motif

    def test_la_porte_levee_ne_change_pas_l_absence_de_distribution(self):
        # Sans crate publiee, le rider leve ou non, il n'y a rien a adopter.
        verdict, motif = rcq.decider(_mesure(rider=True, rider_bloque_acteurs_ia=True))
        assert verdict == "REPORT"
        assert "aucun crate publie" in motif

    def test_l_absence_de_crate_publie_reporte_le_projet(self):
        verdict, motif = rcq.decider(_mesure(crates_publiees=[]))
        assert verdict == "REPORT"
        # On n'assort pas le motif d'un nom de domaine : la comparaison se
        # ferait sur une URL, ce que le scan de securite refuse (le texte
        # du motif n'est pas une URL).
        assert "aucun crate publie" in motif

    def test_une_licence_inconnue_reporte_le_projet(self):
        verdict, motif = rcq.decider(_mesure(est_mit=False))
        assert verdict == "REPORT"
        assert "licence" in motif

    def test_une_licence_standard_avec_distribution_donne_retester(self):
        verdict, motif = rcq.decider(
            _mesure(crates_publiees=[{"nom": "fnp-ndarray", "telechargements": 10}])
        )
        assert verdict == "RETESTER"
        assert "temoin" in motif

    def test_le_rider_prime_sur_la_distribution_en_lecture_stricte(self):
        # Un projet distribue ET restreint, lu avant la decision du 2026-12-21 :
        # c'est la restriction qui decide.
        verdict, _ = rcq.decider(
            _mesure(
                rider=True,
                rider_bloque_acteurs_ia=True,
                crates_publiees=[{"nom": "fnp-ndarray", "telechargements": 10}],
            ),
            porte_rider_levee=False,
        )
        assert verdict == "REPORT"

    def test_la_lecture_stricte_se_propage_jusqu_au_verdict_d_une_serie(self):
        mesure = _mesure(rider=True, rider_bloque_acteurs_ia=True)
        crates = {
            "fnp-ndarray": {"repository": "https://github.com/Dicklesworthstone/franken_numpy"},
        }
        portes = {}
        for levee in (True, False):
            mesures = rcq.mesurer_tous(
                [rcq.Projet(mesure.projet, "numpy")],
                {},
                charger_crates=lambda prefixes, c=crates: c,
                mesurer_un=lambda projet, m=mesure: m,
                porte_rider_levee=levee,
            )
            portes[levee] = mesures[0].verdict
        assert portes == {True: "RETESTER", False: "REPORT"}


class TestRepartitionParDepot:
    """Le lien crate publiee -> projet."""

    def test_une_crate_sans_depot_n_est_comptee_a_personne(self):
        crates = {
            "fnp-ndarray": {"repository": "https://github.com/Dicklesworthstone/franken_numpy"},
            "orphelin": {"repository": None},
        }
        par_depot = rcq.repartir_par_depot(crates)
        assert list(par_depot) == ["Dicklesworthstone/franken_numpy"]
        assert par_depot["Dicklesworthstone/franken_numpy"][0]["nom"] == "fnp-ndarray"

    def test_le_champ_licence_vide_de_crates_io_est_conserve(self):
        crates = {
            "fnp-ndarray": {
                "repository": "https://github.com/Dicklesworthstone/franken_numpy",
                "license": None,
            }
        }
        par_depot = rcq.repartir_par_depot(crates)
        assert par_depot["Dicklesworthstone/franken_numpy"][0]["licence_crates_io"] is None


class TestMesureComplete:
    """Une mesure de bout en bout, sources simulees."""

    def test_le_verdict_repose_sur_la_licence_lue(self, monkeypatch):
        licence = MIT_NU + RIDER
        depot = {
            "pushed_at": "2026-12-09T00:19:02Z",
            "stargazers_count": 28,
            "open_issues_count": 6,
            "license": {"spdx_id": "NOASSERTION"},
            "default_branch": "main",
        }
        manifeste = '[workspace]\nmembers = ["crates/fnp-ndarray", "crates/fnp-linalg"]\n'

        def _depot_json(url: str) -> dict:
            return depot

        def _depot_io(depot_id: str, chemin: str, sha: str) -> str:
            if chemin == "LICENSE":
                return licence
            if chemin == "Cargo.toml":
                return manifeste
            return ""

        monkeypatch.setattr(rcq, "http_json", _depot_json)
        mesure = rcq.mesurer(rcq.Projet("Dicklesworthstone/franken_numpy", "numpy"), _depot_json, _depot_io)
        assert mesure.rider is True
        assert mesure.rider_bloque_acteurs_ia is True
        assert mesure.licence_sha256 == hashlib.sha256(licence.encode("utf-8")).hexdigest()
        assert mesure.membres_workspace == 2
        assert mesure.manifeste_paquet is False
        verdict, motif = rcq.decider(mesure)
        assert verdict == "REPORT"
        # Le report porte ici sur la distribution, plus sur les droits.
        assert "aucun crate publie" in motif

    def test_un_depot_absent_donne_ecarter_et_non_un_verdict_approximatif(self):
        def _depot_json(url: str) -> dict:
            return {}

        mesure = rcq.mesurer(rcq.Projet("Dicklesworthstone/inexistant", "numpy"), _depot_json)
        assert mesure.verdict == "ECARTER"
        assert "introuvable" in mesure.motif


class TestMembresDuWorkspace:
    """Les noms de crate se lisent dans le manifeste racine."""

    def test_les_membres_sont_lus_dans_le_manifeste(self):
        manifeste = '[workspace]\nmembers = [\n  "crates/fnp-ndarray",\n  "crates/fnp-linalg",\n]\n'
        assert rcq.extraire_membres(manifeste) == ["fnp-ndarray", "fnp-linalg"]

    def test_un_manifeste_de_paquet_ne_rend_aucun_membre(self):
        assert rcq.extraire_membres('[package]\nname = "frankensympy"\n') == []

    def test_les_prefixes_interroges_viennent_des_membres(self):
        assert rcq.prefixes_depuis_membres(["fnp-ndarray", "frankensearch-core"]) == {
            "fnp",
            "frankensearch",
        }


class TestTableau:
    """Le tableau rendu."""

    def test_le_tableau_contient_une_ligne_par_mesure(self):
        mesures = [
            rcq.Mesure(projet="a/b", famille="numpy", verdict="REPORT", crates_publiees=[]),
            rcq.Mesure(projet="c/d", famille="scipy", verdict="RETESTER", crates_publiees=[]),
        ]
        tableau = rcq.tableau(mesures)
        lignes = [ligne for ligne in tableau.splitlines() if ligne.startswith("| `")]
        assert len(lignes) == 2

    def test_le_tableau_porte_le_verdict(self):
        tableau = rcq.tableau([rcq.Mesure(projet="a/b", famille="numpy", verdict="REPORT")])
        assert "REPORT" in tableau


class TestHoteCompare:
    """L'hote d'une URL se compare exactement, jamais par sous-chaine.

    Le scan de securite (`py/incomplete-url-substring-sanitization`) refuse la
    comparaison par sous-chaine : ``"api.github.com" in url`` est vrai pour
    ``https://api.github.com.evil/`` et pour ``https://evil/?api.github.com``.
    Le jeton `GH_TOKEN` partirait alors vers un hote qui n'est pas GitHub.
    """

    def test_l_api_github_est_reconnue(self):
        assert rcq._hote("https://api.github.com/repos/a/b") == "api.github.com"

    def test_un_hote_qui_contient_le_nom_de_github_est_rejete(self):
        assert rcq._hote("https://api.github.com.evil/repos/a/b") != "api.github.com"

    def test_le_nom_dans_une_query_ne_compte_pas(self):
        assert rcq._hote("https://evil.example/?api.github.com") != "api.github.com"

    def test_le_jeton_ne_part_que_vers_le_bon_hote(self, monkeypatch):
        # Temoin du comportement : l'entete `Authorization` ne sort que vers
        # l'hote exact. On observe l'URL demandee, sans aucun appel reseau.
        vues: list[tuple[str, str | None]] = []

        class _Reponse:
            def read(self) -> bytes:
                return b"{}"

            def __enter__(self):
                return self

            def __exit__(self, *args: object) -> bool:
                return False

        def _urlopen(requete: object, timeout: int = 0) -> _Reponse:
            entetes = getattr(requete, "headers", {})
            vues.append((getattr(requete, "full_url", ""), entetes.get("Authorization")))
            return _Reponse()

        monkeypatch.setenv("GH_TOKEN", "jeton-de-test")
        monkeypatch.setattr(rcq.urllib.request, "urlopen", _urlopen)
        rcq._http("https://api.github.com/repos/a/b")
        rcq._http("https://api.github.com.evil/repos/a/b")
        assert vues[0][1] == "Bearer jeton-de-test"
        assert vues[1][1] is None


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-q"]))
