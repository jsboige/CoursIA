"""Tests de l'organe de qualification des paquets NuGet (#34786).

Toutes les sources sont **simulees** : aucun appel reseau, aucun registre
touche. Les tests verifient trois choses :

1. le choix de la version stable (jamais une prerelease) ;
2. la lecture d'un `.nuspec` : licence, cadres, dependances groupees ou
   non ;
3. la mesure de bout en bout : paquet absent, version absente, version
   epinglee, licence lue a la fiche puis au `.nuspec`.
"""

from __future__ import annotations

import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "notebook_tools"))

import dotnet_package_qualification as dpq  # noqa: E402

#: .nuspec minimal, mono-cadre, dependances sans groupe.
NUSPEC_MONO = """<?xml version="1.0" encoding="utf-8"?>
<package xmlns="http://schemas.microsoft.com/packaging/2013/05/nuspec.xsd">
  <metadata>
    <id>Exemple</id>
    <version>1.2.3</version>
    <authors>A. Autrice</authors>
    <description>Un paquet d'exemple.</description>
    <license>MIT</license>
    <licenseUrl>https://exemple.invalid/licence</licenseUrl>
    <projectUrl>https://exemple.invalid/</projectUrl>
    <dependencies>
      <dependency id="Dependance" version="2.0.0" />
    </dependencies>
  </metadata>
</package>
"""

#: .nuspec multi-cadres : dependances et cadres dans des groupes.
NUSPEC_MULTI = """<?xml version="1.0" encoding="utf-8"?>
<package xmlns="http://schemas.microsoft.com/packaging/2013/05/nuspec.xsd">
  <metadata>
    <id>Multi</id>
    <version>3.0.0</version>
    <authors>B. Auteur</authors>
    <description>Paquet multi-cadres.</description>
    <license type="expression">Apache-2.0</license>
    <dependencies>
      <group targetFramework="netstandard2.0">
        <dependency id="Core" version="[1.0.0, )" />
      </group>
      <group targetFramework="net8.0">
        <dependency id="Core" version="[2.0.0, )" />
        <dependency id="Ui" version="1.0.0" />
      </group>
    </dependencies>
  </metadata>
</package>
"""


class TestVersions:
    """La version par defaut est la plus recente stable."""

    def test_la_prerelease_n_est_jamais_la_version_par_defaut(self):
        versions = ["5.0.0", "6.0.0-beta1", "6.0.0-beta2"]
        assert dpq.version_la_plus_recente_stable(versions) == "5.0.0"

    def test_la_stable_prime_sur_sa_prerelease_a_coeur_egal(self):
        assert dpq._cle_version("5.0.0") > dpq._cle_version("5.0.0-beta1")

    def test_une_liste_sans_stable_rend_vide(self):
        assert dpq.version_la_plus_recente_stable(["1.0.0-alpha1"]) == ""

    def test_la_comparaison_numerique_domine_la_comparaison_lexicale(self):
        # 10.0.0 est apres 9.0.0, alors que "9" > "1" en texte.
        assert dpq.version_la_plus_recente_stable(["9.0.0", "10.0.0"]) == "10.0.0"


class TestNuspec:
    """Ce que l'organe lit dans un .nuspec."""

    def test_un_nuspec_mono_cadre_donne_licence_et_dependance(self):
        analyse = dpq.analyser_nuspec(NUSPEC_MONO)
        assert analyse["licence"] == "MIT"
        assert analyse["licence_url"] == "https://exemple.invalid/licence"
        assert analyse["auteurs"] == "A. Autrice"
        assert analyse["dependances"] == [
            dpq.Dependance(nom="Dependance", plage="2.0.0", cadre="")
        ]

    def test_un_nuspec_multi_cadres_donne_cadres_et_dependances_groupees(self):
        analyse = dpq.analyser_nuspec(NUSPEC_MULTI)
        assert analyse["licence"] == "Apache-2.0"
        assert analyse["cadres_cibles"] == ["netstandard2.0", "net8.0"]
        assert analyse["dependances"] == [
            dpq.Dependance(nom="Core", plage="[1.0.0, )", cadre="netstandard2.0"),
            dpq.Dependance(nom="Core", plage="[2.0.0, )", cadre="net8.0"),
            dpq.Dependance(nom="Ui", plage="1.0.0", cadre="net8.0"),
        ]

    def test_un_texte_qui_n_est_pas_du_xml_rend_vide(self):
        assert dpq.analyser_nuspec("pas du xml") == {}

    def test_un_nom_de_fichier_de_licence_n_est_pas_une_licence(self):
        texte = NUSPEC_MONO.replace("<license>MIT</license>", "<license>LICENSE.md</license>")
        analyse = dpq.analyser_nuspec(texte)
        assert analyse["licence"] == ""
        assert analyse["licence_fichier"] == "LICENSE.md"

    def test_un_nuspec_sans_dependances_rend_des_listes_vides(self):
        texte = NUSPEC_MONO.replace(
            """    <dependencies>
      <dependency id="Dependance" version="2.0.0" />
    </dependencies>
""",
            "",
        )
        analyse = dpq.analyser_nuspec(texte)
        assert analyse["dependances"] == []
        assert analyse["cadres_cibles"] == []


class TestMesureComplete:
    """Une mesure de bout en bout, sources simulees."""

    def _chargeurs(self, versions, fiche, nuspec):
        def _versions_json(url: str) -> dict:
            return {"versions": versions}

        def _fiche_json(url: str) -> dict:
            # La fiche directe : une feuille porteuse de catalogEntry.
            return {"catalogEntry": fiche} if fiche else {}

        def _texte(url: str) -> str:
            return nuspec

        return _versions_json, _fiche_json, _texte

    def test_la_mesure_lit_fiche_puis_nuspec(self):
        fiche = {
            "version": "1.2.3",
            "published": "2026-01-02T03:04:05Z",
            "licenseExpression": "MIT",
            "licenseUrl": "https://exemple.invalid/licence",
        }
        chargeurs = self._chargeurs(["1.2.2", "1.2.3"], fiche, NUSPEC_MONO)
        mesure = dpq.mesurer(dpq.PaquetDemande("Exemple"), *chargeurs)
        assert mesure.trouve is True
        assert mesure.version == "1.2.3"
        assert mesure.date_publication == "2026-01-02T03:04:05Z"
        assert mesure.licence == "MIT"
        assert mesure.versions_publiees == 2
        assert mesure.versions_stables == 2
        assert mesure.dependances == [
            dpq.Dependance(nom="Dependance", plage="2.0.0", cadre="")
        ]

    def test_la_version_epinglee_prime_sur_la_plus_recente(self):
        fiche = {"version": "1.2.2", "published": "2025-05-05T00:00:00Z"}
        chargeurs = self._chargeurs(["1.2.2", "1.2.3"], fiche, NUSPEC_MONO)
        mesure = dpq.mesurer(dpq.PaquetDemande("Exemple", "1.2.2"), *chargeurs)
        assert mesure.version == "1.2.2"
        assert mesure.date_publication == "2025-05-05T00:00:00Z"

    def test_un_paquet_absent_du_registre_est_signale(self):
        chargeurs = self._chargeurs([], {}, "")
        mesure = dpq.mesurer(dpq.PaquetDemande("Inconnu"), *chargeurs)
        assert mesure.trouve is False
        assert "absent du registre" in mesure.motif

    def test_une_version_absente_est_signalee(self):
        chargeurs = self._chargeurs(["1.0.0"], {}, "")
        mesure = dpq.mesurer(dpq.PaquetDemande("Exemple", "9.9.9"), *chargeurs)
        assert mesure.trouve is False
        assert "9.9.9" in mesure.motif

    def test_la_licence_vient_du_nuspec_si_la_fiche_ne_la_porte_pas(self):
        chargeurs = self._chargeurs(["1.2.3"], {"version": "1.2.3"}, NUSPEC_MONO)
        mesure = dpq.mesurer(dpq.PaquetDemande("Exemple"), *chargeurs)
        assert mesure.licence == "MIT"

    def test_un_nom_de_fichier_de_licence_s_affiche_a_lire(self):
        source = "<license>MIT</license>"
        nuspec = NUSPEC_MONO.replace(source, "<license>LICENSE</license>")
        chargeurs = self._chargeurs(["1.2.3"], {"version": "1.2.3"}, nuspec)
        mesure = dpq.mesurer(dpq.PaquetDemande("Exemple"), *chargeurs)
        assert mesure.licence == "fichier LICENSE, à lire"

    def test_aucune_stable_ne_rend_aucune_mesure(self):
        chargeurs = self._chargeurs(["2.0.0-beta1"], {}, "")
        mesure = dpq.mesurer(dpq.PaquetDemande("Exemple"), *chargeurs)
        assert mesure.trouve is False
        assert "aucune version stable" in mesure.motif


class TestFicheDansLesPages:
    """Le registre descend des pages jusqu'a la feuille demandee."""

    def test_la_feuille_est_trouvee_dans_une_page(self):
        pages = {
            "https://api.nuget.org/v3/registration5-semver1/exemple/1.2.3.json": {
                "@id": "page-1",
                "items": [
                    {
                        "catalogEntry": {
                            "version": "1.0.0",
                            "published": "2024-01-01T00:00:00Z",
                        }
                    },
                    {"@id": "page-2"},
                ],
            },
            "page-2": {
                "items": [
                    {
                        "catalogEntry": {
                            "version": "1.2.3",
                            "published": "2026-01-02T03:04:05Z",
                        }
                    }
                ]
            },
        }

        def _charger(url: str) -> dict:
            return pages[url]

        fiche = dpq.fiche_de_version("Exemple", "1.2.3", _charger)
        assert fiche["published"] == "2026-01-02T03:04:05Z"

    def test_une_version_absente_des_pages_rend_vide(self):
        def _charger(url: str) -> dict:
            return {"items": []}

        assert dpq.fiche_de_version("Exemple", "1.2.3", _charger) == {}

    def test_la_feuille_reelle_porte_published_et_catalog_entry_en_url(self):
        # Forme mesuree sur le registre (MathNet.Numerics 5.0.0, 25/12) :
        # `published` sur la feuille, `catalogEntry` une URL a suivre.
        ressources = {
            "https://api.nuget.org/v3/registration5-semver1/exemple/1.2.3.json": {
                "catalogEntry": "https://api.nuget.org/v3/catalog0/data/exemple.1.2.3.json",
                "published": "2026-01-02T03:04:05+00:00",
            },
            "https://api.nuget.org/v3/catalog0/data/exemple.1.2.3.json": {
                "version": "1.2.3",
                "licenseExpression": "MIT",
                "licenseUrl": "https://exemple.invalid/licence",
            },
        }

        def _charger(url: str) -> dict:
            return ressources[url]

        fiche = dpq.fiche_de_version("Exemple", "1.2.3", _charger)
        assert fiche["published"] == "2026-01-02T03:04:05+00:00"
        assert fiche["licenseExpression"] == "MIT"


class TestSorties:
    """Les rendus texte et JSON."""

    def test_le_tableau_contient_une_ligne_par_mesure(self):
        mesures = [
            dpq.Mesure(paquet="A", version="1.0.0", trouve=True),
            dpq.Mesure(paquet="B", trouve=False, motif="absent"),
        ]
        lignes = [ligne for ligne in dpq.tableau(mesures).splitlines() if ligne.startswith("| `")]
        assert len(lignes) == 2

    def test_le_json_serialise_les_dependances(self):
        mesure = dpq.Mesure(
            paquet="A",
            version="1.0.0",
            trouve=True,
            dependances=[dpq.Dependance(nom="Core", plage="1.0.0", cadre="net8.0")],
        )
        donnees = dpq.mesure_json(mesure)
        assert donnees["dependances"] == [
            {"nom": "Core", "plage": "1.0.0", "cadre": "net8.0"}
        ]


class TestMetadonneesDeBuild:
    """Les metadonnees `+...` ne cassent pas le tri des versions."""

    def test_une_version_avec_build_metadata_ne_leve_pas(self):
        assert dpq.version_la_plus_recente_stable(["1.0.0", "1.0.0+build"]) == "1.0.0"
        assert dpq._cle_version("1.0.0+build") == dpq._cle_version("1.0.0")

    def test_le_build_metadata_ne_domine_pas_le_coeur(self):
        assert dpq.version_la_plus_recente_stable(["1.0.0+build", "2.0.0"]) == "2.0.0"

    def test_un_tiret_dans_le_build_metadata_ne_fait_pas_une_prerelease(self):
        assert dpq.est_prerelease("1.0.0+build-x") is False
        # Seule version de la liste, elle est stable : elle est retenue.
        assert dpq.version_la_plus_recente_stable(["1.0.0+build-x"]) == "1.0.0+build-x"


class TestCoeurNonNumerique:
    """Un segment non numerique ne leve plus TypeError au tri."""

    def test_un_segment_alpha_ne_leve_pas_et_cede_a_numerique(self):
        assert dpq._cle_version("1.0.1") > dpq._cle_version("1.0.a")
        assert dpq.version_la_plus_recente_stable(["1.0.a", "1.0.1"]) == "1.0.1"

    def test_deux_segments_alpha_se_comparent_lexicalement(self):
        assert dpq._cle_version("1.0.b") > dpq._cle_version("1.0.a")


class TestNonMesurable:
    """Un delai depasse ou une charge non JSON ne sortent pas en erreur brute."""

    def test_http_json_delai_depasse_leve_non_mesurable(self, monkeypatch):
        import urllib.error

        monkeypatch.setattr(
            dpq, "_http", lambda url: (_ for _ in ()).throw(urllib.error.URLError("timeout"))
        )
        with pytest.raises(dpq.NonMesurable):
            dpq.http_json("https://api.nuget.org/v3-flatcontainer/exemple/index.json")

    def test_http_json_charge_non_json_leve_non_mesurable(self, monkeypatch):
        monkeypatch.setattr(dpq, "_http", lambda url: b"<html>bad gateway</html>")
        with pytest.raises(dpq.NonMesurable):
            dpq.http_json("https://api.nuget.org/v3-flatcontainer/exemple/index.json")

    def test_http_texte_delai_depasse_leve_non_mesurable(self, monkeypatch):
        monkeypatch.setattr(dpq, "_http", lambda url: (_ for _ in ()).throw(TimeoutError("timed out")))
        with pytest.raises(dpq.NonMesurable):
            dpq.http_texte("https://api.nuget.org/v3-flatcontainer/exemple/1.0.0/exemple.nuspec")

    def test_http_json_404_reste_une_charge_vide(self, monkeypatch):
        import urllib.error

        def _leve(url):
            raise urllib.error.HTTPError(url, 404, "Not Found", {}, None)

        monkeypatch.setattr(dpq, "_http", _leve)
        assert dpq.http_json("https://api.nuget.org/v3-flatcontainer/absent/index.json") == {}

    def test_non_mesurable_rend_le_code_3(self, monkeypatch, capsys):
        def _leve(demande):
            raise dpq.NonMesurable("reponse non mesurable")

        monkeypatch.setattr(dpq, "mesurer", _leve)
        assert dpq.main(["--paquets", "Exemple", "--sans-demande"]) == 3
        erreur = capsys.readouterr().err
        assert erreur.count("\n") == 1 and "non mesurable" in erreur


class TestPointEntree:
    """`main()` distingue un registre injoignable d'une mesure faite."""

    def test_registre_injoignable_rend_un_message_et_le_code_3(self, monkeypatch, capsys):
        import urllib.error

        def _leve(demande):
            raise urllib.error.HTTPError(
                "https://api.nuget.org/", 503, "Service Unavailable", {}, None
            )

        monkeypatch.setattr(dpq, "mesurer", _leve)
        assert dpq.main(["--paquets", "Exemple", "--sans-demande"]) == 3
        erreur = capsys.readouterr().err
        assert erreur.count("\n") == 1 and "injoignable" in erreur

    def test_paquet_absent_rend_zero_et_la_motif(self, monkeypatch, capsys):
        monkeypatch.setattr(
            dpq,
            "mesurer",
            lambda demande: dpq.Mesure(
                paquet=demande.nom, trouve=False, motif="paquet absent du registre NuGet"
            ),
        )
        assert dpq.main(["--paquets", "Inconnu", "--sans-demande"]) == 0
        assert "introuvable" in capsys.readouterr().out

    def test_une_demande_vide_rend_le_code_2(self, capsys):
        """Le code 2 (demande vide) est verrouille : il distingue une demande
        vide d'une mesure faite (0) et d'un registre injoignable (3)."""
        assert dpq.main(["--paquets", " , "]) == 2
        erreur = capsys.readouterr().err
        assert "aucun paquet demande" in erreur


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-q"]))
