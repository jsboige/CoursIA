#!/usr/bin/env python3
"""Le suivi J+7 / J+30 / J+90 des livraisons du pli 1 de l'Origami.

Le pli 1 (#32605) demande, pour chaque dossier de l'echantillon fige :

- une **preuve datee et localisee** (le commit de `main` qui couvre le
  dossier, avec les chemins qu'il a livres) ;
- un **resultat observable** pour le destinataire, mesure a J+7 / J+30 /
  J+90 sur le **dernier etat de `main` disponible a la date**,
  **sans regarder le futur** ;
- une distinction explicite entre une dette **induite** (une reprise qui
  couvre le meme dossier) et une dette **sans lien attribuable** ;
- la mention separee de « non echu », « inconnu » et « sans objet ».

Ce module fait la **mesure** ; il ne conclut pas sur l'effet de la livraison
aupres du destinataire (la lecture humaine reste necessaire). Ce qu'il
etablit, et qu'il faut nommer tel quel, c'est la **stabilite de l'etat
livre** : les chemins livres ont-ils ete modifies apres la livraison ?

Depuis le point 2 de #32606 (#35502), la mesure couvre aussi **le moment de
la fusion (J+0)** -- `mesure_a_la_fusion` : date, commit, nature du lien,
statut de chaque chemin livre (ajout, modification, suppression, renommage),
fichiers de test livres et activite prealable sur les memes chemins (30 jours
avant la fusion, ventilee par attribution).

La **dette** d'une reprise posterieure est ventilee en trois parts
(`etat_de_la_fenetre`) :

- `induites` : la reprise **couvre le dossier livre** (lien canonique ou
  fermeture) -- la livraison a du etre reprise pour le meme dossier ;
- `preexistantes` : la reprise **couvre un autre dossier** -- la dette est
  attribuee a ce dossier, pas a la livraison ;
- `sans_lien` : la reprise ne cite aucun dossier -- l'attribution reste
  inconnue.

La grammaire du lien n'est pas reecrite ici : elle vit dans
`coordination.tapis_canon`, et sa lecture dans
`coordination.tapis_citations_merges`, que ce module appelle.

Quatre lectures `git`, chacune bornee :

1. `git log --grep` sur les numeros des dossiers -- **filtre**, donc petit ;
2. `git show --name-only` sur les commits de livraison -- les chemins livres ;
3. `git show --name-status` sur la livraison -- le statut de chaque chemin ;
4. `git log -- <chemins>` par dossier -- les commits qui ont touche ces
   chemins depuis la livraison (et, pour J+0, dans les 30 jours qui la
   precedent).

Aucune ecriture sur GitHub : ni commentaire, ni notification, ni
reouverture.
"""
from __future__ import annotations

import subprocess
import sys
from dataclasses import dataclass, field
from datetime import UTC, datetime, timedelta
from pathlib import Path

# Rend `coordination` importable aussi lors d'un lancement direct du script
# (`python scripts/coordination/origami_suivi.py`) : seul le dossier du
# script serait alors dans sys.path, et `coordination.*` ne resoudrait pas
# (meme geste que belt_queues.py).
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from coordination.tapis_citations_merges import des_commits_merges  # noqa: E402

#: Les fenetres de suivi, en jours.
FENETRES: tuple[int, ...] = (7, 30, 90)

#: L'etat d'une fenetre, quand elle n'est pas encore echue.
NON_ECHU = "non echu"

#: L'etat d'un temoin ouvert, pour lequel il n'y a rien a suivre.
SANS_OBJET = "sans objet"

#: L'etat d'un dossier dont la mesure n'a pas ete etablie : la livraison
#: est apparee mais ses chemins n'ont pas pu etre lus, ou le dossier est
#: clos sans commit apparie. Un defaut d'appariement ne vaut jamais absence
#: de livraison (#32606) : ces dossiers ne sont ni stables ni sans objet.
INCONNU = "inconnu"

#: La fenetre de lecture du log, en jours (couvre J+90 sur toute l'annee).
JOURS_HISTORIQUE = 700

#: La fenetre d'activite prealable lue a la fusion (J+0), en jours : les
#: commits qui ont touche les chemins livres dans les 30 jours qui precedent
#: la livraison. C'est la dette deja en cours sur ces chemins au moment de
#: la fusion -- ventilee par attribution comme les reprises.
FENETRE_PREALABLE = 30


@dataclass(frozen=True)
class Commit:
    """Un commit de `main`, avec les chemins qu'il a touches."""

    sha: str
    date: datetime
    sujet: str
    corps: str = ""
    chemins: tuple[str, ...] = ()


@dataclass
class Suivi:
    """Le suivi d'un dossier."""

    numero: int
    temoignage: bool = False
    livraison: Commit | None = None
    type_livraison: str = ""
    #: L'etat de la livraison a la fusion (J+0), rendu par
    #: `mesure_a_la_fusion` ; `None` quand aucune livraison n'est appariee.
    fusion: dict | None = None
    fenetres: dict[int, dict] = field(default_factory=dict)

    def en_dict(self) -> dict:
        return {
            "numero": self.numero,
            "temoignage": self.temoignage,
            "livraison": None if self.livraison is None else {
                "sha": self.livraison.sha,
                "date": self.livraison.date.isoformat(),
                "type": self.type_livraison,
                "chemins": list(self.livraison.chemins),
            },
            "fusion": self.fusion,
            "fenetres": {str(j): self.fenetres[j] for j in sorted(self.fenetres)},
        }


def _git(depot: Path, argv: list[str]) -> str:
    """Un `git` dans le depot ; l'echec **leve** (fail-closed)."""
    try:
        proces = subprocess.run(["git", "-C", str(depot),
                                 "-c", "core.quotePath=false", *argv],
                                check=True,
                                capture_output=True, text=True, encoding="utf-8",
                                errors="replace")
    except (subprocess.CalledProcessError, OSError) as exc:
        raise RuntimeError(f"git {' '.join(argv)} : {exc}") from exc
    return proces.stdout


def _de(commits: list[Commit]) -> str:
    """Le texte que l'organe des citations attend."""
    return "\x1e".join(
        f"{c.sha}\x1f{int(c.date.timestamp())}\x1f{c.sujet}\x1f{c.corps}"
        for c in commits)


def _de_la_sortie(texte: str) -> list[Commit]:
    """L'inverse de `_de` : le texte du log vers les commits."""
    commits: list[Commit] = []
    for record in texte.split("\x1e"):
        parts = record.strip("\n").split("\x1f", 3)
        if len(parts) < 3 or not parts[0].strip():
            continue
        try:
            horodatage = int(parts[1])
        except ValueError:
            continue
        commits.append(Commit(sha=parts[0].strip(),
                              date=datetime.fromtimestamp(horodatage, UTC),
                              sujet=parts[2],
                              corps=parts[3] if len(parts) > 3 else ""))
    return commits


def commits_cites(depot: Path, numeros: list[int],
                  jours: int = JOURS_HISTORIQUE,
                  ref: str = "origin/main") -> list[Commit]:
    """Les commits de `main` qui **mentionnent** un des numeros donnes.

    Le filtre est le numero lui-meme : la lecture est **filtree**, donc
    petite. Un commit qui ne cite aucun des dossiers n'a rien a y faire --
    et le dire ici evite de promener tout l'historique.
    """
    if not numeros:
        return []
    motif = "#(" + "|".join(str(n) for n in sorted(set(numeros))) + ")"
    texte = _git(depot, ["log", ref, f"--since={jours}.days", "-E",
                         f"--grep={motif}",
                         "--format=%x1e%H%x1f%ct%x1f%s%x1f%b"])
    return _de_la_sortie(texte)


def chemins_des(depot: Path, shas: list[str]) -> dict[str, tuple[str, ...]]:
    """Les chemins touches par les commits donnes (un `git show` unique).

    `core.quotepath=off` : sans lui, un chemin accentue est rendu cite et
    echappe en octal (`"\\303\\251..."`), et ne correspond plus au chemin
    que `git log -- <chemins>` lit -- la reprise serait manquee.
    """
    if not shas:
        return {}
    texte = _git(depot, ["-c", "core.quotepath=off", "show", "--name-only",
                         "--format=%x1e%H", *shas])
    out: dict[str, tuple[str, ...]] = {}
    for record in texte.split("\x1e"):
        lignes = [l.strip() for l in record.strip("\n").split("\n") if l.strip()]
        if not lignes:
            continue
        out[lignes[0].strip()] = tuple(l for l in lignes[1:] if l)
    return out


def commits_touchant(depot: Path, chemins: list[str], depuis: datetime,
                     jusqu: datetime | None = None,
                     ref: str = "origin/main") -> list[Commit]:
    """Les commits qui ont touche ces chemins depuis `depuis`.

    La lecture est **filtree par chemin** : c'est ce qui la rend tenable
    (mesure : ~2,5 s pour 700 jours et deux chemins, contre ~26 s pour un
    log de noms sur toute l'annee).
    """
    if not chemins:
        return []
    argv = ["-c", "core.quotepath=off", "log", ref, f"--since={depuis.isoformat()}"]
    if jusqu is not None:
        argv.append(f"--until={jusqu.isoformat()}")
    argv += ["--format=%x1e%H%x1f%ct%x1f%s%x1f%b", "--name-only", "--", *chemins]
    texte = _git(depot, argv)
    commits: dict[str, Commit] = {}
    for record in texte.split("\x1e"):
        lignes = [l for l in record.strip("\n").split("\n")]
        while lignes and not lignes[0].strip():
            lignes.pop(0)
        if not lignes or not lignes[0].strip():
            continue
        corps = "\n".join(lignes)
        parties = corps.split("\x1f", 3)
        if len(parties) < 3:
            continue
        try:
            horodatage = int(parties[1])
        except ValueError:
            continue
        sha = parties[0].strip()
        chemins_du = tuple(l.strip() for l in lignes[1:] if l.strip())
        commits[sha] = Commit(sha=sha, date=datetime.fromtimestamp(horodatage, UTC),
                              sujet=parties[2],
                              corps=parties[3] if len(parties) > 3 else "",
                              chemins=chemins_du)
    return list(commits.values())


def est_un_test(chemin: str) -> bool:
    """Le chemin est-il un fichier de test (convention du depot) ?"""
    p = chemin.replace("\\", "/")
    nom = p.rsplit("/", 1)[-1]
    return "/tests/" in "/" + p or nom.startswith("test_") or nom.endswith("_test.py")


def statuts_du_commit(depot: Path, sha: str) -> list[tuple[str, str]]:
    """Le statut de chaque chemin livre : `(statut, chemin final)`.

    `git show --name-status` rend une ligne par chemin : `A` ajout, `M`
    modification, `D` suppression, `R<n>` renommage (le chemin final est
    garde), `C<n>` copie. Les chemins accentues sont lus tels quels
    (`core.quotepath=off`).
    """
    texte = _git(depot, ["-c", "core.quotepath=off", "show", "--name-status",
                         "-M", "--format=", sha])
    statuts: list[tuple[str, str]] = []
    for ligne in texte.splitlines():
        parties = ligne.split("\t")
        if len(parties) < 2 or not parties[0].strip():
            continue
        statut = parties[0].strip()
        chemin = parties[-1].strip()
        if statut[:1] in ("A", "M", "D", "R", "C", "T", "U") and chemin:
            statuts.append((statut[0], chemin))
    return statuts


def activite_prealable(depot: Path, numero: int, livraison: Commit,
                       fenetre_jours: int = FENETRE_PREALABLE,
                       ref: str = "origin/main") -> dict:
    """L'activite sur les chemins livres dans les jours qui precedent la fusion.

    C'est la dette **deja en cours** sur ces chemins au moment de la fusion,
    ventilee comme les reprises : `meme_dossier` (commits qui couvrent le
    dossier livre), `autres_dossiers` (commits qui couvrent un autre dossier
    -- dette preexistante attribuee a ce dossier), `sans_lien` (aucune
    citation). La fenetre est `(date de livraison - jours, date de livraison]` ;
    la livraison elle-meme est exclue du compte.
    """
    if not livraison.chemins:
        return {"fenetre_jours": fenetre_jours, "commits": 0, "meme_dossier": 0,
                "autres_dossiers": 0, "sans_lien": 0, "dossiers": []}
    debut = livraison.date - timedelta(days=fenetre_jours)
    lus = commits_touchant(depot, list(livraison.chemins), debut,
                           jusqu=livraison.date, ref=ref)
    commits = [c for c in lus
               if c.sha != livraison.sha and debut < c.date <= livraison.date]
    attribution = _attribuer(numero, commits)
    return {"fenetre_jours": fenetre_jours, "commits": len(commits),
            "meme_dossier": len(attribution["induits"]),
            "autres_dossiers": len(attribution["preexistants"]),
            "sans_lien": len(attribution["sans_lien"]),
            "dossiers": attribution["dossiers_preexistants"]}


def mesure_a_la_fusion(depot: Path, numero: int, livraison: Commit,
                       nature: str = "", ref: str = "origin/main",
                       fenetre_prealable: int = FENETRE_PREALABLE) -> dict:
    """L'etat de la livraison **au moment de sa fusion** (J+0, #35502).

    Ce que la mesure rend, et rien de plus : la date et le commit de la
    livraison, la nature du lien (`fermeture` ou `lien`), le statut de
    chaque chemin livre (ajout, modification, suppression, renommage,
    copie), le nombre de fichiers de test livres, et l'activite prealable
    sur les memes chemins (dette deja en cours a la fusion, ventilee).
    """
    statuts = statuts_du_commit(depot, livraison.sha)
    compte = {"A": 0, "M": 0, "D": 0, "R": 0, "C": 0, "autre": 0}
    tests = 0
    for statut, chemin in statuts:
        compte[statut if statut in compte else "autre"] += 1
        if statut in ("A", "M", "R", "C") and est_un_test(chemin):
            tests += 1
    return {
        "jours": 0,
        "statut": "livree",
        "date": livraison.date.isoformat(),
        "sha": livraison.sha,
        "nature": nature,
        "chemins_livres": len(statuts),
        "ajoutes": compte["A"],
        "modifies": compte["M"],
        "supprimes": compte["D"],
        "renommes": compte["R"],
        "copies": compte["C"],
        "tests_livres": tests,
        "prealable": activite_prealable(depot, numero, livraison,
                                        fenetre_prealable, ref),
    }


def citations_brutes(commits: list[Commit]) -> dict[int, list[dict]]:
    """La lecture du log par l'organe des citations du depot.

    L'organe (`coordination.tapis_citations_merges`) lit le log brut ; on lui
    rend exactement le texte qu'il attend. Chaque entree porte les deux
    marqueurs de l'organe -- `ferme` (le commit ferme le dossier, par un mot
    de fermeture **ou** par la portee de son sujet) et `canonique` (le lien
    lui-meme) -- et une mention en prose n'y entre pas.
    """
    return des_commits_merges(_de(commits))


def couvertures_par_commit(brutes: dict[int, list[dict]]) -> dict[str, set[int]]:
    """L'inverse : les dossiers que chaque commit couvre.

    Un commit couvre un dossier s'il le **ferme** (mot de fermeture ou
    portee de sujet) ou s'il porte un **lien canonique** vers lui. C'est la
    meme grammaire que celle de l'organe du depot, lue a l'envers.
    """
    out: dict[str, set[int]] = {}
    for numero, entrees in brutes.items():
        for entree in entrees:
            if entree["ferme"] or entree["canonique"]:
                out.setdefault(entree["sha"], set()).add(numero)
    return out


def livraison_du_dossier(commits: list[Commit], numero: int,
                         citations: dict[int, list[dict]]) -> tuple[Commit | None, str]:
    """Le commit qui livre le dossier, et la nature du lien.

    La **fermeture** (le commit ferme le dossier : mot de fermeture ou
    portee de sujet, selon l'organe du depot) prime sur le **lien** (`See
    #N`, `Part of #N`) : la premiere est une preuve de livraison, le second
    un lien de couverture. En l'absence des deux, le dossier n'a pas de
    livraison mesuree.
    """
    par_sha = {c.sha: c for c in commits}
    entrees = citations.get(numero, [])
    fermetures = sorted((par_sha[c["sha"]] for c in entrees
                          if c["ferme"] and c["sha"] in par_sha),
                         key=lambda c: c.date)
    if fermetures:
        return fermetures[0], "fermeture"
    liens = sorted((par_sha[c["sha"]] for c in entrees
                    if c["canonique"] and c["sha"] in par_sha),
                   key=lambda c: c.date)
    if liens:
        return liens[0], "lien"
    return None, ""


def _attribuer(numero: int, reprises: list[Commit]) -> dict:
    """Ventile des commits par **attribution** de la dette.

    L'attribution est lue dans les commits **eux-memes** (`citations_brutes`),
    avec la grammaire de l'organe du depot :

    - `induits` : le commit couvre le dossier livre (lien canonique ou
      fermeture) -- la dette est attribuee a la livraison ;
    - `preexistants` : le commit couvre **un autre** dossier -- la dette est
      attribuee a ce dossier, pas a la livraison ;
    - `sans_lien` : le commit ne cite aucun dossier -- l'attribution reste
      inconnue.

    Un commit qui couvre a la fois le dossier livre et un autre est compte
    `induit` : il appartient au dossier livre en premier.
    """
    if not reprises:
        return {"induits": [], "preexistants": [], "sans_lien": [],
                "dossiers_preexistants": []}
    couverture = couvertures_par_commit(citations_brutes(reprises))
    induits: list[Commit] = []
    preexistants: list[Commit] = []
    sans_lien: list[Commit] = []
    autres: set[int] = set()
    for commit in reprises:
        couverts = couverture.get(commit.sha, set())
        if numero in couverts:
            induits.append(commit)
        elif couverts:
            preexistants.append(commit)
            autres |= set(couverts)
        else:
            sans_lien.append(commit)
    return {"induits": induits, "preexistants": preexistants,
            "sans_lien": sans_lien, "dossiers_preexistants": sorted(autres)}


def etat_de_la_fenetre(numero: int, livraison: Commit, jours: int,
                        commits: list[Commit], maintenant: datetime) -> dict:
    """L'etat des chemins livres a J+`jours` de la livraison.

    La fenetre est **semi-ouverte** : `(date de livraison, date de
    livraison + jours]` -- la livraison est exclue, la borne est incluse.
    Seuls les commits deja dans `main` comptent ; si la borne n'est pas
    encore atteinte, la fenetre est **non echue** -- elle ne se mesure pas,
    elle ne se presume pas. Une livraison apparee dont les chemins n'ont
    pas pu etre lus est **inconnue** : sans chemin, la fenetre ne sort
    jamais « stable », elle n'a rien mesure.

    Les reprises sont ventilees en trois parts par `_attribuer` :
    **induites** (le commit couvre le dossier livre), **preexistantes** (le
    commit couvre un autre dossier) et **sans lien** (aucune citation).
    """
    borne = livraison.date + timedelta(days=jours)
    if borne > maintenant:
        return {"jours": jours, "etat": NON_ECHU, "borne": borne.isoformat(),
                "reprises": 0, "induites": 0, "preexistantes": 0,
                "sans_lien": 0, "dossiers_preexistants": []}
    chemins = set(livraison.chemins)
    if not chemins:
        return {"jours": jours, "etat": INCONNU, "borne": borne.isoformat(),
                "reprises": 0, "induites": 0, "preexistantes": 0,
                "sans_lien": 0, "dossiers_preexistants": []}
    reprises = [c for c in commits
                if livraison.date < c.date <= borne
                and chemins.intersection(c.chemins)]
    attribution = _attribuer(numero, reprises)
    return {"jours": jours, "etat": "stable" if not reprises else "reprise",
            "borne": borne.isoformat(), "reprises": len(reprises),
            "induites": len(attribution["induits"]),
            "preexistantes": len(attribution["preexistants"]),
            "sans_lien": len(attribution["sans_lien"]),
            "dossiers_preexistants": attribution["dossiers_preexistants"],
            "sha_reprises": [c.sha for c in reprises][:10]}


def suivre(depot: Path, dossiers: list[int], temoins: set[int] | None = None,
           maintenant: datetime | None = None,
           fenetres: tuple[int, ...] = FENETRES,
           jours: int = JOURS_HISTORIQUE,
           ref: str = "origin/main") -> list[Suivi]:
    """Le suivi de chaque dossier : livraison, etat a la fusion, puis fenetres.

    Quatre lectures bornees : les commits qui citent les dossiers (filtres),
    les chemins des commits de livraison (un `git show`), leur statut a la
    fusion (`git show --name-status`), et les commits qui ont touche ces
    chemins -- depuis la livraison (fenetres J+7/30/90) et dans les 30 jours
    qui la precedent (activite prealable, J+0). Un dossier clos sans commit
    apparie est « inconnu », jamais « sans objet » : ce dernier etat est
    reserve aux temoins.
    """
    maintenant = maintenant or datetime.now(UTC)
    temoins = temoins or set()
    cites = commits_cites(depot, dossiers, jours=jours, ref=ref)
    brutes = citations_brutes(cites)
    citations = {numero: [c for c in entrees if c["ferme"] or c["canonique"]]
                 for numero, entrees in brutes.items()}
    par_sha = {c.sha: c for c in cites}

    livraisons: dict[int, tuple[Commit | None, str]] = {}
    for numero in dossiers:
        livraisons[numero] = livraison_du_dossier(cites, numero, citations)
    a_completer = sorted({c.sha for c, _ in livraisons.values() if c is not None})
    chemins = chemins_des(depot, a_completer)

    suivis: list[Suivi] = []
    for numero in dossiers:
        suivi = Suivi(numero=numero, temoignage=numero in temoins)
        livraison, nature = livraisons[numero]
        if livraison is None:
            # « sans objet » est reserve aux temoins ouverts : un dossier
            # clos sans commit apparie est **inconnu** -- un defaut
            # d'appariement ne vaut jamais absence de livraison (#32606).
            etat = SANS_OBJET if suivi.temoignage else INCONNU
            for jours_fenetre in fenetres:
                suivi.fenetres[jours_fenetre] = {"jours": jours_fenetre,
                                                "etat": etat, "reprises": 0,
                                                "induites": 0, "preexistantes": 0,
                                                "sans_lien": 0,
                                                "dossiers_preexistants": []}
            suivis.append(suivi)
            continue
        livraison = Commit(sha=livraison.sha, date=livraison.date,
                           sujet=livraison.sujet, corps=livraison.corps,
                           chemins=chemins.get(livraison.sha, ()))
        suivi.livraison = livraison
        suivi.type_livraison = nature
        # J+0 : l'etat de la livraison au moment de sa fusion (#35502).
        suivi.fusion = mesure_a_la_fusion(depot, numero, livraison, nature, ref=ref)
        if livraison.chemins:
            touche = commits_touchant(depot, list(livraison.chemins),
                                       livraison.date, ref=ref)
        else:
            touche = []
        for jours_fenetre in fenetres:
            suivi.fenetres[jours_fenetre] = etat_de_la_fenetre(
                numero, livraison, jours_fenetre, touche, maintenant)
        suivis.append(suivi)
    return suivis


def effectifs(suivis: list[Suivi], jours: int) -> dict:
    """Les effectifs d'une fenetre, **temoins a part**.

    Les temoins ouverts ne sont pas des livraisons : ils ne sont jamais
    comptes comme des reprises ni comme des echecs. `dossiers_clos`
    compte tous les dossiers non temoins, livres ou non ; `par_etat`
    dit combien sont « inconnu » (sans livraison mesuree ou sans chemins
    lus), et `livraisons_mesurees` combien portent un commit apparie.
    """
    clos = [s for s in suivis if not s.temoignage]
    temoins = [s for s in suivis if s.temoignage]
    livres = [s for s in clos if s.livraison is not None]
    par_etat: dict[str, int] = {}
    for s in clos:
        etat = s.fenetres.get(jours, {}).get("etat", SANS_OBJET)
        par_etat[etat] = par_etat.get(etat, 0) + 1
    return {
        "jours": jours,
        "dossiers_clos": len(clos),
        "livraisons_mesurees": len(livres),
        "fusions_mesurees": sum(1 for s in livres if s.fusion),
        "temoins_exclus": len(temoins),
        "par_etat": par_etat,
        "chemins_livres": sum(len(s.livraison.chemins) for s in livres),
        "reprises_induites": sum(s.fenetres.get(jours, {}).get("induites", 0)
                                  for s in clos),
        "reprises_preexistantes": sum(
            s.fenetres.get(jours, {}).get("preexistantes", 0) for s in clos),
        "reprises_sans_lien": sum(s.fenetres.get(jours, {}).get("sans_lien", 0)
                                  for s in clos),
        "livraisons_par_type": {
            type_: sum(1 for s in clos if s.type_livraison == type_)
            for type_ in ("fermeture", "lien")},
    }


def effectifs_fusion(suivis: list[Suivi]) -> dict:
    """Les effectifs de l'etat a la fusion (J+0), temoins a part.

    Compte les livraisons mesurees, le statut des chemins livres et la
    dette prealable a la fusion -- `autres_dossiers` est la dette
    preexistante attribuee a un autre dossier, `meme_dossier` le travail
    anterieur du dossier livre, `sans_lien` ce qui n'est pas attribuable.
    """
    clos = [s for s in suivis if not s.temoignage and s.fusion]
    prealable = [s.fusion.get("prealable", {}) for s in clos]
    return {
        "livraisons_mesurees": len(clos),
        "ajoutes": sum(s.fusion.get("ajoutes", 0) for s in clos),
        "modifies": sum(s.fusion.get("modifies", 0) for s in clos),
        "supprimes": sum(s.fusion.get("supprimes", 0) for s in clos),
        "renommes": sum(s.fusion.get("renommes", 0) for s in clos),
        "tests_livres": sum(s.fusion.get("tests_livres", 0) for s in clos),
        "livraisons_sans_test": sum(1 for s in clos
                                    if not s.fusion.get("tests_livres")),
        "prealable_commits": sum(p.get("commits", 0) for p in prealable),
        "prealable_meme_dossier": sum(p.get("meme_dossier", 0) for p in prealable),
        "prealable_autres_dossiers": sum(p.get("autres_dossiers", 0)
                                         for p in prealable),
        "prealable_sans_lien": sum(p.get("sans_lien", 0) for p in prealable),
    }


def limites(suivis: list[Suivi]) -> list[str]:
    """Les limites de la mesure, en clair."""
    return [
        "La mesure etablit la **stabilite** de l'etat livre (les chemins "
        "livres ont-ils ete modifies apres la livraison) ; elle n'etablit "
        "pas que la livraison a servi le destinataire : l'effet reste une "
        "lecture humaine.",
        "La mesure a la fusion (J+0) decrit la livraison au moment de son "
        "commit (statut des chemins, tests livres, activite prealable) ; "
        "elle ne dit pas si les tests couvrent le comportement livre -- "
        "cette lecture reste humaine.",
        "Une reprise qui couvre **un autre dossier** est comptee "
        "`preexistante` : la dette est attribuee a ce dossier, pas a la "
        "livraison ; la mesure ne prouve pas que ce dossier precede la "
        "livraison, elle l'attribue.",
        "Une reprise qui ne cite **aucun dossier** reste `sans lien` : "
        "l'attribution de la dette demeure inconnue.",
        "Les fenetres non echues ne sont pas mesurees : elles sont notees "
        "« non echu » et ne comptent ni comme stables ni comme reprises.",
        "Les dossiers « inconnu » sont ceux dont la mesure n'a pas ete "
        "etablie : sans commit apparie, ou livraison dont les chemins "
        "n'ont pas pu etre lus ; ils ne comptent ni comme stables ni "
        "comme reprises.",
        "Les temoins ouverts sont exclus des comptes de reprise : ils ne "
        "sont pas des livraisons.",
        "Une livraison qui touche beaucoup de chemins (un catalogue, un "
        "README general) rend la mesure de stabilite peu discriminante : "
        "le nombre de chemins livres est publie avec le compte.",
    ]


def _cli(argv: list[str] | None = None) -> int:
    """Le suivi de l'echantillon fige, en lecture seule.

    ```
    python scripts/coordination/origami_suivi.py --depot . --sortie suivi.json
    ```
    """
    import argparse
    import json

    from coordination.origami_pli1 import ECHANTILLON

    analyseur = argparse.ArgumentParser(description=__doc__)
    analyseur.add_argument("--depot", default=".", help="le clone local")
    analyseur.add_argument("--jours", type=int, default=JOURS_HISTORIQUE,
                            help="la fenetre de lecture du log")
    analyseur.add_argument("--sortie", default=None,
                            help="un fichier JSON de sortie (optionnel)")
    args = analyseur.parse_args(argv)

    clos: list[int] = []
    temoins: set[int] = set()
    for famille in ECHANTILLON.values():
        clos.extend(famille[0])
        temoins.update(famille[1])

    suivis = suivre(Path(args.depot), clos + sorted(temoins), temoins=temoins,
                    jours=args.jours)
    rapport = {
        "dossiers": len(suivis),
        "temoins": len(temoins),
        "fusion": effectifs_fusion(suivis),
        "fenetres": {str(j): effectifs(suivis, j) for j in FENETRES},
        "suivis": [s.en_dict() for s in suivis],
        "limites": limites(suivis),
    }
    if args.sortie:
        Path(args.sortie).write_text(
            json.dumps(rapport, ensure_ascii=False, indent=2), encoding="utf-8")
    fusion = rapport["fusion"]
    print(f"J+0 : {fusion['livraisons_mesurees']} livraisons mesurees "
          f"(ajoutes {fusion['ajoutes']}, modifies {fusion['modifies']}, "
          f"supprimes {fusion['supprimes']}, renommes {fusion['renommes']}, "
          f"tests livres {fusion['tests_livres']}, "
          f"sans test {fusion['livraisons_sans_test']}) ; "
          f"prealable 30 j : {fusion['prealable_commits']} commits "
          f"(meme dossier {fusion['prealable_meme_dossier']}, "
          f"autres dossiers {fusion['prealable_autres_dossiers']}, "
          f"sans lien {fusion['prealable_sans_lien']})")
    for jours in FENETRES:
        compte = rapport["fenetres"][str(jours)]
        print(f"J+{jours} : {compte['par_etat']} "
              f"(livraisons {compte['livraisons_par_type']}, "
              f"reprises induites {compte['reprises_induites']}, "
              f"preexistantes {compte['reprises_preexistantes']}, "
              f"sans lien {compte['reprises_sans_lien']}, "
              f"temoins exclus {compte['temoins_exclus']})")
    return 0


if __name__ == "__main__":
    raise SystemExit(_cli())
