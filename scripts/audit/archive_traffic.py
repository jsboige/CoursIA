#!/usr/bin/env python3
"""Archive la fréquentation du dépôt hors de son arbre (#30912).

Pourquoi
--------
GitHub ne conserve la fréquentation d'un dépôt que **quatorze jours** : passé
ce délai, les quatre séries qu'il expose sont effacées et ne peuvent plus
être relues.

- `GET /repos/{depot}/traffic/views` -- vues par jour, totales et uniques ;
  lu une seconde fois avec `per=week`, car les visiteurs uniques d'une
  semaine ne se déduisent pas de ceux de ses jours ;
- `GET /repos/{depot}/traffic/clones` -- clones par jour, totaux et uniques ;
- `GET /repos/{depot}/traffic/popular/referrers` -- sites référents ;
- `GET /repos/{depot}/traffic/popular/paths` -- pages populaires.

Le dépôt n'en archive rien : une mesure perdue l'est définitivement. Cet
organe les met à l'abri, **hors de l'arbre** du dépôt -- la règle de
l'issue est explicite, l'archive ne vit pas dans l'historique git.

Deux couches, séparées pour que les tests n'aient besoin d'aucun réseau :
- **couche réseau** (`TrafficApi`) : lit les points `traffic/*` et
  `repos/*` de l'API GitHub ;
- **couche archivage** (`enregistrements_depuis_api`, `archiver`,
  `resoudre_destination`) : dédoublonne par horodatage, n'ajoute que des
  lignes, rattrape les journées manquées.

L'écriture est en **ajout seul** (JSONL) et **dédoublonnée par
horodatage** : la clef est le couple (série, jour). Relancer l'organe le
même jour ne réécrit rien ; relancer l'organe après un passage manqué
ajoute les journées que l'API redonne encore -- c'est-à-dire tant qu'elles
tombent dans la fenêtre de quatorze jours.

Garde-fous
----------
- **Jamais dans l'arbre** : une destination qui résout à l'intérieur de
  l'arbre du dépôt est refusée (`DestinationDansLeDepot`), liens
  symboliques compris. La destination vient de `--archive-dir` ou de la
  variable d'environnement `COURSIA_TRAFFIC_ARCHIVE_DIR`, **jamais** d'un
  chemin par défaut posé dans l'arbre.
- **Jamais de jeton sur disque ni au journal** : le jeton vient de la
  variable d'environnement `GITHUB_TOKEN`, il ne quitte pas l'en-tête
  HTTP et n'apparaît dans aucun enregistrement, aucun message.

Usage
-----
    python scripts/audit/archive_traffic.py --repo jsboige/CoursIA \\
        --archive-dir /var/lib/coursia/traffic

Codes de sortie
---------------
- 0 : archive mise à jour (ou simulation) ;
- 1 : l'API GitHub a refusé ou a été injoignable ;
- 2 : configuration invalide (destination absente, destination dans l'arbre,
  jeton absent).

Hors périmètre (étapes ultérieures de l'issue #30912) : l'archive continue
sur quatre semaines, le résumé hebdomadaire sur le dashboard et la tâche
planifiée. Aucun workflow n'est touché ici.
"""

from __future__ import annotations

import argparse
import json
import os
import sys
import urllib.error
import urllib.request
from collections.abc import Iterable, Sequence
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any

# --- Constantes -------------------------------------------------------------

RACINE_DU_REPO = Path(__file__).resolve().parents[2]
"""Racine de l'arbre qui porte cet organe : toute destination qui y résout
est refusée."""

VARIABLE_JETON = "GITHUB_TOKEN"
"""Variable d'environnement qui porte le jeton (droit d'écriture requis)."""

VARIABLE_DESTINATION = "COURSIA_TRAFFIC_ARCHIVE_DIR"
"""Variable d'environnement qui porte la destination quand l'argument
`--archive-dir` est absent."""

NOM_FICHIER = "traffic.jsonl"
SCHEMA = 1
API_GITHUB = "https://api.github.com"
VERSION_API = "2022-11-28"

SORTE_VUES = "views"
SORTE_VUES_SEMAINE = "views_week"
SORTE_CLONES = "clones"
SORTE_REFERENTS = "referrers"
SORTE_PAGES = "paths"
SORTE_COMPTEURS = "counts"

SORTIES_JOURNALIERES = (SORTE_VUES, SORTE_CLONES)
SORTIES_INSTANT = (SORTE_REFERENTS, SORTE_PAGES, SORTE_COMPTEURS)


# --- Erreurs ----------------------------------------------------------------


class ErreurArchive(Exception):
    """Erreur de l'organe (configuration, destination, API)."""


class ErreurConfiguration(ErreurArchive):
    """Configuration invalide : destination absente ou jeton manquant."""


class DestinationDansLeDepot(ErreurConfiguration):
    """La destination demandée résout à l'intérieur de l'arbre du dépôt."""


class ErreurApi(ErreurArchive):
    """L'API GitHub a refusé la demande ou n'a pas répondu."""


# --- Couche réseau ----------------------------------------------------------


class TrafficApi:
    """Lecture des points `traffic/*` et `repos/*` de l'API GitHub.

    Le jeton vient de l'environnement ; il sert à un seul usage, l'en-tête
    `Authorization`. Il n'est écrit ni sur disque ni dans un message
    d'erreur : les messages nomment le point visé et le statut HTTP.

    `ouvreur` permet d'injecter un double : les tests n'ont ainsi besoin
    d'aucun réseau.
    """

    def __init__(
        self,
        jeton: str,
        depot: str,
        delai: float = 30.0,
        ouvreur: Any = None,
    ) -> None:
        self.jeton = jeton
        self.depot = depot.strip("/")
        self.delai = delai
        self._ouvreur = ouvreur if ouvreur is not None else urllib.request.urlopen

    # -- bas niveau

    def _point(self, chemin: str) -> Any:
        """Lit un point de l'API et rend son JSON décodé."""
        url = f"{API_GITHUB}/repos/{self.depot}{chemin}"
        requete = urllib.request.Request(
            url,
            headers={
                "Authorization": f"Bearer {self.jeton}",
                "Accept": "application/vnd.github+json",
                "X-GitHub-Api-Version": VERSION_API,
                "User-Agent": "coursia-archive-traffic",
            },
        )
        try:
            with self._ouvreur(requete, timeout=self.delai) as reponse:
                corps = reponse.read()
        except urllib.error.HTTPError as exc:
            raise ErreurApi(
                f"GitHub a refusé {chemin} (HTTP {exc.code}) ; "
                "les statistiques de trafic exigent le droit d'écriture "
                "sur le dépôt."
            ) from exc
        except urllib.error.URLError as exc:
            raise ErreurApi(
                f"GitHub est injoignable sur {chemin} : {exc.reason}"
            ) from exc
        try:
            return json.loads(corps.decode("utf-8"))
        except (UnicodeDecodeError, json.JSONDecodeError) as exc:
            raise ErreurApi(f"réponse illisible sur {chemin}") from exc

    def _liste(self, chemin: str) -> list[Any]:
        payload = self._point(chemin)
        if not isinstance(payload, list):
            raise ErreurApi(f"réponse inattendue sur {chemin} : liste attendue")
        return payload

    # -- les quatre séries que GitHub efface

    def vues_par_jour(self) -> list[dict]:
        """Vues par jour (totales et uniques)."""
        payload = self._point("/traffic/views")
        if not isinstance(payload, dict):
            raise ErreurApi("réponse inattendue sur /traffic/views")
        return list(payload.get("views") or [])

    def vues_par_semaine(self) -> list[dict]:
        """Vues par semaine (totales et uniques), du lundi au dimanche."""
        payload = self._point("/traffic/views?per=week")
        if not isinstance(payload, dict):
            raise ErreurApi("réponse inattendue sur /traffic/views?per=week")
        return list(payload.get("views") or [])

    def clones_par_jour(self) -> list[dict]:
        """Clones par jour (totaux et uniques)."""
        payload = self._point("/traffic/clones")
        if not isinstance(payload, dict):
            raise ErreurApi("réponse inattendue sur /traffic/clones")
        return list(payload.get("clones") or [])

    def sites_referents(self) -> list[dict]:
        """Sites référents (fenêtre glissante de quatorze jours)."""
        return list(self._liste("/traffic/popular/referrers"))

    def pages_populaires(self) -> list[dict]:
        """Pages populaires (fenêtre glissante de quatorze jours)."""
        return list(self._liste("/traffic/popular/paths"))

    # -- étoiles et forks, relevés à la même date

    def etoiles_et_forks(self) -> dict[str, int]:
        """Étoiles et forks du dépôt, relevés au même instant que les séries."""
        payload = self._point("")
        if not isinstance(payload, dict):
            raise ErreurApi("réponse inattendue sur /repos/{depot}")
        return {
            "stargazers_count": int(payload.get("stargazers_count") or 0),
            "forks_count": int(payload.get("forks_count") or 0),
        }


# --- Couche archivage -------------------------------------------------------


def resoudre_destination(brute: str, racine: Path = RACINE_DU_REPO) -> Path:
    """Résout la destination et refuse toute cible à l'intérieur de l'arbre.

    La résolution passe par `Path.resolve()` : un lien symbolique qui
    pointe dans l'arbre est refusé lui aussi. Le chemin rendu est absolu.
    """
    if not str(brute).strip():
        raise ErreurConfiguration("destination absente")
    resolue = Path(brute).expanduser().resolve()
    base = Path(racine).resolve()
    if resolue == base or base in resolue.parents:
        raise DestinationDansLeDepot(
            f"la destination {resolue} est à l'intérieur de l'arbre du "
            f"dépôt ({base}) ; l'archive de fréquentation doit vivre hors "
            "de l'arbre."
        )
    return resolue


def _instant_utc(brut: str) -> datetime:
    """Normalise un horodatage GitHub en instant aware en UTC."""
    texte = str(brut).strip()
    if texte.endswith("Z"):
        texte = texte[:-1] + "+00:00"
    try:
        moment = datetime.fromisoformat(texte)
    except ValueError as exc:
        raise ErreurApi(f"horodatage illisible dans la réponse : {brut}") from exc
    if moment.tzinfo is None:
        moment = moment.replace(tzinfo=timezone.utc)
    return moment.astimezone(timezone.utc)


def _jour(moment: datetime) -> str:
    """Clé de journée : horodatage UTC à minuit, au format de GitHub."""
    jour = moment.astimezone(timezone.utc).date()
    return f"{jour.isoformat()}T00:00:00Z"


def _entree_serie(entree: Any) -> dict[str, int] | None:
    """Normalise un point d'une série journalière."""
    if not isinstance(entree, dict):
        return None
    if not entree.get("timestamp"):
        return None
    return {
        "count": int(entree.get("count") or 0),
        "uniques": int(entree.get("uniques") or 0),
    }


def _serie_journaliere(sortie: str, entrees: Iterable[Any]) -> list[dict]:
    """Transforme la série journalière de GitHub en enregistrements."""
    enregistrements: list[dict] = []
    for entree in entrees:
        donnees = _entree_serie(entree)
        if donnees is None:
            continue
        jour = _jour(_instant_utc(entree["timestamp"]))
        enregistrements.append({"kind": sortie, "timestamp": jour, "data": donnees})
    return enregistrements


def _semaines_closes(semaines: list[dict], jours: list[dict]) -> list[dict]:
    """Ne garde que les semaines entières de la série hebdomadaire.

    GitHub rend aussi les semaines coupées par le bord de sa fenêtre : la
    première porte alors la date du premier jour gardé, pas celle d'un
    lundi, et la dernière n'est pas finie. Archiver l'une ou l'autre
    figerait un compte partiel, puisque l'archive est en ajout seul. Une
    semaine est close quand un jour qui la suit est déjà servi.
    """
    if not jours:
        return []
    dernier = max(_instant_utc(jour["timestamp"]) for jour in jours)
    closes: list[dict] = []
    for semaine in semaines:
        debut = _instant_utc(semaine["timestamp"])
        if debut.weekday() == 0 and debut + timedelta(days=7) <= dernier:
            closes.append(semaine)
    return closes


def _liste_nettoyee(entrees: Iterable[Any], champs: Sequence[str]) -> list[dict]:
    """Ne garde que les champs attendus d'une liste (référents, pages)."""
    nettoyes: list[dict] = []
    for entree in entrees:
        if not isinstance(entree, dict):
            continue
        ligne: dict[str, Any] = {}
        for champ in champs:
            if champ not in entree:
                ligne = {}
                break
            valeur = entree[champ]
            ligne[champ] = valeur if isinstance(valeur, int) else str(valeur)
        if ligne:
            nettoyes.append(ligne)
    return nettoyes


def enregistrements_depuis_api(
    api: TrafficApi,
    instant: datetime | None = None,
) -> list[dict]:
    """Construit les enregistrements des six séries pour la journée lue.

    Les deux séries journalières (vues, clones) portent la date de leur
    propre point : l'API redonne toute sa fenêtre, ce qui permet de
    rattraper les journées manquées. La série hebdomadaire porte le lundi
    de chaque semaine close. Les trois séries d'instant (sites
    référents, pages populaires, étoiles et forks) portent la date de la
    lecture.
    """
    maintenant = instant if instant is not None else datetime.now(timezone.utc)
    jour = _jour(maintenant)
    enregistrements: list[dict] = []
    vues = _serie_journaliere(SORTE_VUES, api.vues_par_jour())
    enregistrements += vues
    enregistrements += _semaines_closes(
        _serie_journaliere(SORTE_VUES_SEMAINE, api.vues_par_semaine()), vues
    )
    enregistrements += _serie_journaliere(SORTE_CLONES, api.clones_par_jour())
    enregistrements.append(
        {
            "kind": SORTE_REFERENTS,
            "timestamp": jour,
            "data": _liste_nettoyee(
                api.sites_referents(), ("referrer", "count", "uniques")
            ),
        }
    )
    enregistrements.append(
        {
            "kind": SORTE_PAGES,
            "timestamp": jour,
            "data": _liste_nettoyee(
                api.pages_populaires(), ("path", "count", "uniques")
            ),
        }
    )
    compteurs = api.etoiles_et_forks()
    enregistrements.append(
        {
            "kind": SORTE_COMPTEURS,
            "timestamp": jour,
            "data": {
                "stargazers_count": int(compteurs.get("stargazers_count") or 0),
                "forks_count": int(compteurs.get("forks_count") or 0),
            },
        }
    )
    return enregistrements


def _enveloppe(depot: str, enregistrement: dict) -> dict:
    """Ajoute l'identité du dépôt et le numéro de schéma."""
    return {
        "schema": SCHEMA,
        "repo": depot,
        "kind": enregistrement["kind"],
        "timestamp": enregistrement["timestamp"],
        "data": enregistrement["data"],
    }


def cles_presents(fichier: Path) -> set[tuple[str, str]]:
    """Rend les couples (série, horodatage) déjà archivés.

    Une ligne illisible (écriture interrompue) est ignorée : l'archive
    reste un journal en ajout seul, on ne le réécrit pas pour le réparer.
    """
    cles: set[tuple[str, str]] = set()
    if not fichier.is_file():
        return cles
    with fichier.open("r", encoding="utf-8", errors="replace") as flux:
        for ligne in flux:
            ligne = ligne.strip()
            if not ligne:
                continue
            try:
                objet = json.loads(ligne)
            except json.JSONDecodeError:
                continue
            if not isinstance(objet, dict):
                continue
            kind = objet.get("kind")
            horodatage = objet.get("timestamp")
            if isinstance(kind, str) and isinstance(horodatage, str):
                cles.add((kind, horodatage))
    return cles


def _termine_par_un_saut(fichier: Path) -> bool:
    """Vrai si le fichier se termine par un saut de ligne."""
    if not fichier.is_file() or fichier.stat().st_size == 0:
        return True
    with fichier.open("rb") as sonde:
        sonde.seek(-1, os.SEEK_END)
        return sonde.read(1) == b"\n"


def _ajouter(fichier: Path, lignes: Sequence[str]) -> int:
    """Ajoute les lignes en fin de fichier (ajout seul) et rend leur nombre."""
    if not lignes:
        return 0
    with fichier.open("a", encoding="utf-8", newline="\n") as flux:
        if not _termine_par_un_saut(fichier):
            # Une écriture interrompue a pu laisser une ligne sans saut :
            # on la referme plutôt que de la concatener à la suivante.
            flux.write("\n")
        for ligne in lignes:
            flux.write(ligne + "\n")
    return len(lignes)


def archiver(
    api: TrafficApi,
    dossier: Path,
    instant: datetime | None = None,
    simuler: bool = False,
) -> dict:
    """Archive les six séries et rend un résumé.

    L'écriture est en ajout seul et dédoublonnée par horodatage : les
    enregistrements dont la clef (série, jour) figure déjà dans le fichier
    sont ignorés. Les journées manquées, que l'API redonne tant qu'elles
    tombent dans la fenêtre de quatorze jours, sont donc rattrapées.
    """
    instant = instant if instant is not None else datetime.now(timezone.utc)
    dossier = Path(dossier)
    fichier = dossier / NOM_FICHIER
    enregistrements = [
        _enveloppe(api.depot, enregistrement)
        for enregistrement in enregistrements_depuis_api(api, instant)
    ]
    cles = cles_presents(fichier)
    nouveaux = [
        enregistrement
        for enregistrement in enregistrements
        if (enregistrement["kind"], enregistrement["timestamp"]) not in cles
    ]
    ecrits = 0
    if not simuler:
        dossier.mkdir(parents=True, exist_ok=True)
        lignes = [
            json.dumps(enregistrement, ensure_ascii=False, sort_keys=True)
            for enregistrement in sorted(
                nouveaux, key=lambda e: (e["timestamp"], e["kind"])
            )
        ]
        ecrits = _ajouter(fichier, lignes)
    return {
        "ecrits": ecrits,
        "ignores": len(enregistrements) - len(nouveaux),
        "candidats": len(nouveaux),
        "fichier": str(fichier),
        "simule": simuler,
    }


# --- Interface en ligne de commande -----------------------------------------


def _analyser(argv: Sequence[str] | None) -> argparse.Namespace:
    analyseur = argparse.ArgumentParser(
        description=(
            "Archive la fréquentation du dépôt hors de son arbre "
            "(ajout seul, dédoublonné par horodatage)."
        )
    )
    analyseur.add_argument(
        "--repo",
        default="jsboige/CoursIA",
        help="dépôt GitHub au format propriétaire/nom (défaut : jsboige/CoursIA)",
    )
    analyseur.add_argument(
        "--archive-dir",
        default=None,
        help=(
            "dossier de l'archive, hors de l'arbre du dépôt "
            "(défaut : la variable d'environnement COURSIA_TRAFFIC_ARCHIVE_DIR)"
        ),
    )
    analyseur.add_argument(
        "--delai",
        type=float,
        default=30.0,
        help="délai maximal d'une requête HTTP en secondes (défaut : 30)",
    )
    analyseur.add_argument(
        "--simuler",
        action="store_true",
        help="n'écrit rien : se contente de dire ce qui serait ajouté",
    )
    return analyseur.parse_args(argv)


def main(argv: Sequence[str] | None = None) -> int:
    """Point d'entrée : archive la fréquentation lue sur l'API GitHub."""
    arguments = _analyser(argv)
    brute = arguments.archive_dir or os.environ.get(VARIABLE_DESTINATION)
    if not brute:
        print(
            "ERREUR : destination absente. Passer --archive-dir ou poser "
            "COURSIA_TRAFFIC_ARCHIVE_DIR dans l'environnement.",
            file=sys.stderr,
        )
        return 2
    try:
        dossier = resoudre_destination(brute)
    except DestinationDansLeDepot as exc:
        print(f"ERREUR : {exc}", file=sys.stderr)
        return 2
    except ErreurConfiguration as exc:
        print(f"ERREUR : {exc}", file=sys.stderr)
        return 2
    jeton = os.environ.get(VARIABLE_JETON)
    if not jeton:
        print(
            "ERREUR : variable d'environnement GITHUB_TOKEN absente ; "
            "les statistiques de trafic exigent un jeton de droit d'écriture.",
            file=sys.stderr,
        )
        return 2
    api = TrafficApi(jeton, arguments.repo, delai=arguments.delai)
    try:
        resume = archiver(api, dossier, simuler=arguments.simuler)
    except ErreurApi as exc:
        print(f"ERREUR : {exc}", file=sys.stderr)
        return 1
    action = "simulation" if resume["simule"] else "archive"
    print(
        f"{action} : {resume['ecrits']} enregistrement(s) écrit(s), "
        f"{resume['ignores']} ignoré(s) (déjà archivés) -> {resume['fichier']}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
