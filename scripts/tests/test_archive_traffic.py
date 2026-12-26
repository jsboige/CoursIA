"""Tests de l'organe d'archivage de la fréquentation (#30912).

Le périmètre couvre les trois exigences de l'issue :

- l'écriture est en **ajout seul** et **dédoublonnée par horodatage**, ce
  qui permet de rattraper une journée manquée tant qu'elle tombe dans la
  fenêtre de quatorze jours de GitHub ;
- une destination qui résout **à l'intérieur de l'arbre du dépôt** est
  refusée, lien symbolique compris ;
- les **quatre séries** que GitHub efface (vues, clones, sites référents,
  pages populaires) sont archivées, avec les **étoiles et forks** relevés à
  la même date.

Aucun test ne touche le réseau : la couche réseau est doublée par un
"ouvreur" injecté et la couche archivage par une API factice.
"""
from __future__ import annotations

import importlib.util
import json
import os
import sys
import urllib.error
import urllib.request
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any

import pytest

# --- Chargement du module (idem scripts/audit/tests) -------------------------

_MODULE_PATH = Path(__file__).resolve().parents[1] / "audit" / "archive_traffic.py"
_spec = importlib.util.spec_from_file_location("archive_traffic", _MODULE_PATH)
archive = importlib.util.module_from_spec(_spec)
sys.modules["archive_traffic"] = archive
_spec.loader.exec_module(archive)

DEBUT = datetime(2026, 12, 12, 9, 30, tzinfo=timezone.utc)
JOUR = "2026-12-12T00:00:00Z"


def _jour(offset: int) -> str:
    """Horodatage d'une journée décalée de "offset" jours (minuit UTC)."""
    moment = DEBUT + timedelta(days=offset)
    return f"{moment.date().isoformat()}T00:00:00Z"


# --- Doubles ----------------------------------------------------------------


class _ReponseFausse:
    """Réponse HTTP en mémoire."""

    def __init__(self, payload: Any) -> None:
        self._corps = json.dumps(payload).encode("utf-8")

    def read(self) -> bytes:
        return self._corps

    def __enter__(self) -> "_ReponseFausse":
        return self

    def __exit__(self, *exc: Any) -> bool:
        return False


class _OuvreurFaux:
    """Double d'urllib.request.urlopen : aucun réseau.

    Les réponses sont indexées par suffixe d'URL ; une URL non simulée
    échoue bruyamment plutôt que de sortir.
    """

    def __init__(self, reponses: dict[str, Any]) -> None:
        self.reponses = reponses
        self.requetes: list[urllib.request.Request] = []

    def __call__(self, requete: urllib.request.Request, timeout: Any = None) -> Any:
        self.requetes.append(requete)
        for suffixe, payload in self.reponses.items():
            if requete.full_url.endswith(suffixe):
                return _ReponseFausse(payload)
        raise AssertionError(f"point non simulé : {requete.full_url}")

    @property
    def urls(self) -> list[str]:
        return [requete.full_url for requete in self.requetes]


class _ApiFausse:
    """Double de la couche réseau : six séries, aucun appel HTTP."""

    def __init__(
        self,
        vues: list[dict] | None = None,
        clones: list[dict] | None = None,
        referents: list[dict] | None = None,
        pages: list[dict] | None = None,
        compteurs: dict[str, int] | None = None,
        depot: str = "jsboige/CoursIA",
        semaines: list[dict] | None = None,
    ) -> None:
        self.depot = depot
        self._semaines = list(semaines) if semaines is not None else []
        self._vues = list(vues) if vues is not None else []
        self._clones = list(clones) if clones is not None else []
        self._referents = list(referents) if referents is not None else []
        self._pages = list(pages) if pages is not None else []
        self._compteurs = dict(compteurs) if compteurs is not None else {}

    def vues_par_jour(self) -> list[dict]:
        return list(self._vues)

    def vues_par_semaine(self) -> list[dict]:
        return list(self._semaines)

    def clones_par_jour(self) -> list[dict]:
        return list(self._clones)

    def sites_referents(self) -> list[dict]:
        return list(self._referents)

    def pages_populaires(self) -> list[dict]:
        return list(self._pages)

    def etoiles_et_forks(self) -> dict[str, int]:
        return dict(self._compteurs)


def _api_complete() -> _ApiFausse:
    """API factice portant les quatre séries et les compteurs du dépôt."""
    return _ApiFausse(
        vues=[
            {"timestamp": _jour(-2), "count": 30, "uniques": 12},
            {"timestamp": _jour(-1), "count": 44, "uniques": 19},
            {"timestamp": _jour(0), "count": 21, "uniques": 8},
        ],
        clones=[
            {"timestamp": _jour(-1), "count": 7, "uniques": 5},
            {"timestamp": _jour(0), "count": 3, "uniques": 2},
        ],
        referents=[
            {"referrer": "google.com", "count": 9, "uniques": 6},
            {"referrer": "github.com", "count": 4, "uniques": 3},
        ],
        pages=[{"path": "/README.md", "count": 15, "uniques": 10}],
        compteurs={"stargazers_count": 128, "forks_count": 41},
    )


def _lignes(fichier: Path) -> list[dict]:
    """Lit le JSONL d'archive et rend ses enregistrements."""
    texte = fichier.read_text(encoding="utf-8")
    return [json.loads(ligne) for ligne in texte.splitlines() if ligne.strip()]


# --- Garde-fou : destination hors de l'arbre du dépôt ------------------------


def test_une_destination_dans_l_arbre_du_depot_est_refusee() -> None:
    """La preuve exigée par l'issue : l'arbre du dépôt est interdit.

    La cible est calculée depuis la racine réelle de l'arbre qui porte
    l'organe -- le test ne simule donc pas l'interdiction, il l'éprouve.
    """
    destination = archive.RACINE_DU_REPO / "data" / "traffic"
    with pytest.raises(archive.DestinationDansLeDepot):
        archive.resoudre_destination(str(destination))


def test_une_destination_dans_un_arbre_faux_est_refusee(tmp_path: Path) -> None:
    """L'interdiction vaut pour tout arbre, pas seulement le dépôt."""
    racine = tmp_path / "arbre"
    (racine / "scripts").mkdir(parents=True)
    with pytest.raises(archive.DestinationDansLeDepot):
        archive.resoudre_destination(str(racine / "data"), racine)


def test_un_lien_symbolique_vers_l_arbre_est_refuse(tmp_path: Path) -> None:
    """Un lien symbolique qui pointe dans l'arbre ne passe pas."""
    racine = tmp_path / "arbre"
    racine.mkdir()
    lien = tmp_path / "lien"
    try:
        os.symlink(str(racine), str(lien), target_is_directory=True)
    except OSError as exc:  # Windows sans privilege de lien symbolique
        pytest.skip(f"creation de lien symbolique refusee sur ce poste : {exc}")
    with pytest.raises(archive.DestinationDansLeDepot):
        archive.resoudre_destination(str(lien / "traffic"), racine)


def test_la_racine_du_depot_el_meme_est_refusee() -> None:
    """Écrire à la racine de l'arbre est écrire dans l'arbre."""
    with pytest.raises(archive.DestinationDansLeDepot):
        archive.resoudre_destination(str(archive.RACINE_DU_REPO))


def test_une_destination_exterieure_est_acceptee(tmp_path: Path) -> None:
    """Hors de l'arbre, la destination est acceptée et rendue absolue."""
    cible = tmp_path / "archive"
    assert archive.resoudre_destination(str(cible)) == cible.resolve()


# --- Ajout seul et dédoublonnage --------------------------------------------


def test_l_ecriture_est_en_ajout_seul(tmp_path: Path) -> None:
    """Le fichier déjà écrit n'est jamais réécrit : il grandit seulement."""
    fichier = tmp_path / archive.NOM_FICHIER
    fichier.write_text(
        '{"kind": "views", "timestamp": "2026-12-01T00:00:00Z"}\n', encoding="utf-8"
    )
    avant = fichier.read_bytes()
    archive.archiver(_api_complete(), tmp_path, instant=DEBUT)
    apres = fichier.read_bytes()
    assert apres.startswith(avant)
    assert len(apres) > len(avant)


def test_le_dedoublonnage_passe_par_horodatage(tmp_path: Path) -> None:
    """Relancer l'organe le même jour n'ajoute aucune ligne."""
    archive.archiver(_api_complete(), tmp_path, instant=DEBUT)
    fichier = tmp_path / archive.NOM_FICHIER
    premier = fichier.read_text(encoding="utf-8")
    resume = archive.archiver(_api_complete(), tmp_path, instant=DEBUT)
    assert resume["ecrits"] == 0
    assert resume["ignores"] > 0
    assert fichier.read_text(encoding="utf-8") == premier


def test_une_journee_manquee_est_rattrapee(tmp_path: Path) -> None:
    """Un passage manqué se rattrape tant que l'API redonne la journée.

    Le premier passage n'a vu qu'un jour ; le second reçoit les trois
    jours de la fenêtre : seuls les deux jours absents sont ajoutés.
    """
    archive.archiver(
        _ApiFausse(vues=[{"timestamp": _jour(-1), "count": 5, "uniques": 2}]),
        tmp_path,
        instant=DEBUT,
    )
    fichier = tmp_path / archive.NOM_FICHIER
    avant = len(_lignes(fichier))
    archive.archiver(_api_complete(), tmp_path, instant=DEBUT)
    apres = _lignes(fichier)
    vues = {
        enregistrement["timestamp"]
        for enregistrement in apres
        if enregistrement["kind"] == archive.SORTE_VUES
    }
    assert {_jour(-2), _jour(-1), _jour(0)} <= vues
    assert len(apres) > avant


def test_une_simulation_n_ecrit_rien(tmp_path: Path) -> None:
    """La simulation annonce ce qu'elle ferait et n'écrit rien."""
    resume = archive.archiver(_api_complete(), tmp_path, instant=DEBUT, simuler=True)
    assert resume["ecrits"] == 0
    assert resume["candidats"] > 0
    assert not (tmp_path / archive.NOM_FICHIER).exists()


# --- Les quatre séries et les compteurs --------------------------------------


def test_les_quatre_series_et_les_compteurs_sont_archives(tmp_path: Path) -> None:
    """Vues, clones, référents, pages, étoiles et forks : rien ne manque."""
    archive.archiver(_api_complete(), tmp_path, instant=DEBUT)
    lignes = _lignes(tmp_path / archive.NOM_FICHIER)
    kinds = {ligne["kind"] for ligne in lignes}
    assert kinds == {
        archive.SORTE_VUES,
        archive.SORTE_CLONES,
        archive.SORTE_REFERENTS,
        archive.SORTE_PAGES,
        archive.SORTE_COMPTEURS,
    }


def test_les_etoiles_et_les_forks_sont_releves_a_la_meme_date(tmp_path: Path) -> None:
    """Les compteurs portent la date de la lecture, comme les référents."""
    archive.archiver(_api_complete(), tmp_path, instant=DEBUT)
    lignes = _lignes(tmp_path / archive.NOM_FICHIER)
    compteurs = [
        ligne for ligne in lignes if ligne["kind"] == archive.SORTE_COMPTEURS
    ]
    referents = [
        ligne for ligne in lignes if ligne["kind"] == archive.SORTE_REFERENTS
    ]
    assert compteurs and referents
    assert compteurs[0]["timestamp"] == JOUR
    assert compteurs[0]["timestamp"] == referents[0]["timestamp"]
    assert compteurs[0]["data"] == {"stargazers_count": 128, "forks_count": 41}


def test_chaque_ligne_est_un_json_complet(tmp_path: Path) -> None:
    """Chaque ligne est un enregistrement autonome et exploitable."""
    archive.archiver(_api_complete(), tmp_path, instant=DEBUT)
    for ligne in _lignes(tmp_path / archive.NOM_FICHIER):
        assert ligne["schema"] == archive.SCHEMA
        assert ligne["repo"] == "jsboige/CoursIA"
        assert isinstance(ligne["kind"], str)
        assert ligne["timestamp"].endswith("Z")
        assert "data" in ligne


def test_les_vues_par_jour_ported_leur_propre_date(tmp_path: Path) -> None:
    """Chaque jour des séries journalières porte la date de l'API."""
    archive.archiver(_api_complete(), tmp_path, instant=DEBUT)
    lignes = _lignes(tmp_path / archive.NOM_FICHIER)
    vues = [ligne for ligne in lignes if ligne["kind"] == archive.SORTE_VUES]
    assert {ligne["timestamp"] for ligne in vues} == {_jour(-2), _jour(-1), _jour(0)}
    assert vues[0]["data"] == {"count": 30, "uniques": 12}


def _jours_du(debut: str, fin: str) -> list[dict]:
    """Série journalière continue entre deux dates incluses."""
    jour, dernier = datetime.fromisoformat(debut), datetime.fromisoformat(fin)
    serie: list[dict] = []
    while jour <= dernier:
        horodatage = f"{jour.date().isoformat()}T00:00:00Z"
        serie.append({"timestamp": horodatage, "count": 2, "uniques": 1})
        jour += timedelta(days=1)
    return serie


# Réponse de `traffic/views?per=week` relevée le 24/12/2026 : la première
# semaine est coupée par le bord de la fenêtre, la dernière est en cours.
SEMAINES_24_12 = [
    {"timestamp": "2026-12-09T00:00:00Z", "count": 611, "uniques": 185},
    {"timestamp": "2026-12-14T00:00:00Z", "count": 338, "uniques": 200},
    {"timestamp": "2026-12-21T00:00:00Z", "count": 137, "uniques": 95},
]


def _semaines_archivees(dossier: Path) -> list[tuple[str, dict]]:
    return [
        (ligne["timestamp"], ligne["data"])
        for ligne in _lignes(dossier / archive.NOM_FICHIER)
        if ligne["kind"] == archive.SORTE_VUES_SEMAINE
    ]


def test_seules_les_semaines_closes_sont_archivees(tmp_path: Path) -> None:
    """Une semaine coupée ou en cours n'est pas figée dans l'archive."""
    api = _ApiFausse(
        vues=_jours_du("2026-12-09", "2026-12-22"), semaines=SEMAINES_24_12
    )
    archive.archiver(api, tmp_path, instant=datetime(2026, 12, 24, tzinfo=timezone.utc))
    assert _semaines_archivees(tmp_path) == [
        ("2026-12-14T00:00:00Z", {"count": 338, "uniques": 200})
    ]


def test_une_semaine_attend_le_lundi_suivant(tmp_path: Path) -> None:
    """Le dimanche servi ne suffit pas : son compte peut encore bouger."""
    semaines = [{"timestamp": "2026-12-14T00:00:00Z", "count": 300, "uniques": 180}]
    lu_dimanche = _ApiFausse(
        vues=_jours_du("2026-12-07", "2026-12-20"), semaines=semaines
    )
    archive.archiver(lu_dimanche, tmp_path, instant=DEBUT)
    assert _semaines_archivees(tmp_path) == []
    lu_lundi = _ApiFausse(
        vues=_jours_du("2026-12-08", "2026-12-21"),
        semaines=[{"timestamp": "2026-12-14T00:00:00Z", "count": 338, "uniques": 200}],
    )
    archive.archiver(lu_lundi, tmp_path, instant=DEBUT + timedelta(days=1))
    assert _semaines_archivees(tmp_path) == [
        ("2026-12-14T00:00:00Z", {"count": 338, "uniques": 200})
    ]


# --- Couche réseau (sans réseau) --------------------------------------------


def _api_reseau(jeton: str = "jeton-factice") -> tuple[Any, _OuvreurFaux]:
    """Construit une API réelle doublée par un faux urlopen."""
    faux = _OuvreurFaux(
        {
            "/traffic/views": {
                "views": [{"timestamp": _jour(0), "count": 5, "uniques": 2}]
            },
            "/traffic/views?per=week": {
                "views": [{"timestamp": _jour(-5), "count": 9, "uniques": 4}]
            },
            "/traffic/clones": {
                "clones": [{"timestamp": _jour(0), "count": 3, "uniques": 1}]
            },
            "/traffic/popular/referrers": [
                {"referrer": "google.com", "count": 9, "uniques": 6}
            ],
            "/traffic/popular/paths": [
                {"path": "/README.md", "count": 15, "uniques": 10}
            ],
            "repos/jsboige/CoursIA": {
                "stargazers_count": 128,
                "forks_count": 41,
            },
        }
    )
    api = archive.TrafficApi(jeton, "jsboige/CoursIA", ouvreur=faux)
    return api, faux


def test_le_client_lit_les_quatre_points_et_le_point_repos() -> None:
    """La couche réseau vise exactement les six adresses attendues."""
    api, faux = _api_reseau()
    api.vues_par_jour()
    api.vues_par_semaine()
    api.clones_par_jour()
    api.sites_referents()
    api.pages_populaires()
    api.etoiles_et_forks()
    assert faux.urls == [
        "https://api.github.com/repos/jsboige/CoursIA/traffic/views",
        "https://api.github.com/repos/jsboige/CoursIA/traffic/views?per=week",
        "https://api.github.com/repos/jsboige/CoursIA/traffic/clones",
        "https://api.github.com/repos/jsboige/CoursIA/traffic/popular/referrers",
        "https://api.github.com/repos/jsboige/CoursIA/traffic/popular/paths",
        "https://api.github.com/repos/jsboige/CoursIA",
    ]


def test_le_client_transmet_le_jeton_de_l_environnement(monkeypatch) -> None:
    """Le jeton vient de l'environnement et ne sert qu'à l'en-tête HTTP."""
    monkeypatch.setenv("GITHUB_TOKEN", "jeton-factice")
    api, faux = _api_reseau(os.environ["GITHUB_TOKEN"])
    api.vues_par_jour()
    entetes = {cle.lower(): valeur for cle, valeur in faux.requetes[0].headers.items()}
    assert entetes["authorization"] == "Bearer jeton-factice"
    assert entetes["accept"] == "application/vnd.github+json"
    assert entetes["x-github-api-version"] == archive.VERSION_API


def test_une_erreur_http_nomme_le_point_sans_le_jeton() -> None:
    """Un refus de GitHub est nommé, et le jeton n'apparaît pas dedans."""

    def _refuse(requete: Any, timeout: Any = None) -> Any:
        raise urllib.error.HTTPError(
            requete.full_url, 403, "Forbidden", hdrs=None, fp=None
        )

    api = archive.TrafficApi("jeton-factice", "jsboige/CoursIA", ouvreur=_refuse)
    with pytest.raises(archive.ErreurApi) as capture:
        api.vues_par_jour()
    message = str(capture.value)
    assert "/traffic/views" in message
    assert "403" in message
    assert "jeton-factice" not in message


def test_un_horodatage_illisible_est_nomme() -> None:
    """Une série qui porte une date illisible est signalée, pas avalée."""
    api = _ApiFausse(vues=[{"timestamp": "pas-une-date", "count": 1, "uniques": 1}])
    with pytest.raises(archive.ErreurApi):
        archive.enregistrements_depuis_api(api, DEBUT)


def test_une_reponse_illisible_est_nommee() -> None:
    """Une réponse qui n'est pas du JSON est signalée, pas avalée."""

    def _bruit(requete: Any, timeout: Any = None) -> Any:
        class _Bruit:
            def read(self) -> bytes:
                return b"<html>pas du json</html>"

            def __enter__(self) -> Any:
                return self

            def __exit__(self, *exc: Any) -> bool:
                return False

        return _Bruit()

    api = archive.TrafficApi("jeton-factice", "jsboige/CoursIA", ouvreur=_bruit)
    with pytest.raises(archive.ErreurApi):
        api.vues_par_jour()


# --- Interface en ligne de commande -----------------------------------------


class _FabriqueApiFausse:
    """Remplace TrafficApi pour éprouver la CLI sans réseau."""

    def __init__(
        self,
        jeton: str,
        depot: str,
        delai: float = 30.0,
        ouvreur: Any = None,
    ) -> None:
        self.jeton = jeton
        self.depot = depot
        self.delai = delai

    def vues_par_jour(self) -> list[dict]:
        return [{"timestamp": _jour(0), "count": 5, "uniques": 2}]

    def vues_par_semaine(self) -> list[dict]:
        return [{"timestamp": _jour(-12), "count": 9, "uniques": 4}]

    def clones_par_jour(self) -> list[dict]:
        return [{"timestamp": _jour(0), "count": 3, "uniques": 1}]

    def sites_referents(self) -> list[dict]:
        return [{"referrer": "google.com", "count": 9, "uniques": 6}]

    def pages_populaires(self) -> list[dict]:
        return [{"path": "/README.md", "count": 15, "uniques": 10}]

    def etoiles_et_forks(self) -> dict[str, int]:
        return {"stargazers_count": 128, "forks_count": 41}


def test_la_cli_archive_les_series(monkeypatch, tmp_path: Path, capsys) -> None:
    """Un passage complet écrit les six séries dans l'archive."""
    monkeypatch.setenv("GITHUB_TOKEN", "jeton-factice")
    monkeypatch.setattr(archive, "TrafficApi", _FabriqueApiFausse)
    code = archive.main(["--archive-dir", str(tmp_path)])
    assert code == 0
    kinds = {ligne["kind"] for ligne in _lignes(tmp_path / archive.NOM_FICHIER)}
    assert kinds == {
        archive.SORTE_VUES,
        archive.SORTE_VUES_SEMAINE,
        archive.SORTE_CLONES,
        archive.SORTE_REFERENTS,
        archive.SORTE_PAGES,
        archive.SORTE_COMPTEURS,
    }
    assert "archive" in capsys.readouterr().out


def test_la_cli_refuse_la_destination_dans_l_arbre(monkeypatch, capsys) -> None:
    """La CLI applique le same garde-fou que la couche d'archivage."""
    monkeypatch.setenv("GITHUB_TOKEN", "jeton-factice")
    code = archive.main(["--archive-dir", str(archive.RACINE_DU_REPO / "data")])
    assert code == 2
    assert "arbre" in capsys.readouterr().err


def test_la_cli_refuse_une_destination_absente(monkeypatch, capsys) -> None:
    """Sans --archive-dir ni variable d'environnement, la CLI refuse."""
    monkeypatch.delenv(archive.VARIABLE_DESTINATION, raising=False)
    code = archive.main([])
    assert code == 2
    assert "--archive-dir" in capsys.readouterr().err


def test_la_destination_peut_venir_de_l_environnement(
    monkeypatch, tmp_path: Path
) -> None:
    """La destination vient de la variable d'environnement quand elle existe."""
    monkeypatch.setenv("GITHUB_TOKEN", "jeton-factice")
    monkeypatch.setenv(archive.VARIABLE_DESTINATION, str(tmp_path))
    monkeypatch.setattr(archive, "TrafficApi", _FabriqueApiFausse)
    assert archive.main([]) == 0
    assert (tmp_path / archive.NOM_FICHIER).is_file()


def test_un_jeton_absent_donne_une_erreur_de_configuration(
    monkeypatch, tmp_path: Path, capsys
) -> None:
    """Sans jeton dans l'environnement, la CLI s'arrête avant le réseau."""
    monkeypatch.delenv("GITHUB_TOKEN", raising=False)
    code = archive.main(["--archive-dir", str(tmp_path)])
    assert code == 2
    assert "GITHUB_TOKEN" in capsys.readouterr().err


class _FabriqueApiRefusee(_FabriqueApiFausse):
    """API factice dont le premier point est refusé par GitHub."""

    def vues_par_jour(self) -> list[dict]:
        raise archive.ErreurApi("GET /traffic/views : HTTP 403")


def test_une_api_refusee_rend_un_et_n_ecrit_rien(
    monkeypatch, tmp_path: Path, capsys
) -> None:
    """Le chemin de sortie 1 : API refusée, rien n'est écrit."""
    monkeypatch.setenv("GITHUB_TOKEN", "jeton-factice")
    monkeypatch.setattr(archive, "TrafficApi", _FabriqueApiRefusee)
    code = archive.main(["--archive-dir", str(tmp_path)])
    assert code == 1
    assert "403" in capsys.readouterr().err
    assert not (tmp_path / archive.NOM_FICHIER).exists()


def test_le_jeton_n_est_jamais_ecrit_sur_disque_ni_au_journal(
    monkeypatch, tmp_path: Path, capsys
) -> None:
    """Le jeton ne se retrouve ni dans l'archive ni dans la sortie."""
    jeton = "jeton-ne-doit-pas-apparaitre"
    monkeypatch.setenv("GITHUB_TOKEN", jeton)
    monkeypatch.setattr(archive, "TrafficApi", _FabriqueApiFausse)
    archive.main(["--archive-dir", str(tmp_path)])
    capture = capsys.readouterr()
    contenu = (tmp_path / archive.NOM_FICHIER).read_text(encoding="utf-8")
    assert jeton not in contenu
    assert jeton not in capture.out
    assert jeton not in capture.err


# --- Garde-fou du dépôt ------------------------------------------------------


def test_l_organe_reste_sous_le_plafond_des_scripts_neufs() -> None:
    """Le cliquet des scripts neufs plafonne à 800 lignes."""
    texte = _MODULE_PATH.read_text(encoding="utf-8")
    assert len(texte.splitlines()) <= 800
