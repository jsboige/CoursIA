"""Couche mesure du pilote de consolidation PT-16 volet B.

Scindee de `memory_consolidation_pilot.py` par #29154 (refactor structurel
pur). Porte l'etat de l'arbre, l'instantane, le temoin, la mesure des
metriques, les gates, les predictions, le self-check et le rendu du prompt.
Importe la couche protocole (`memory_consolidation_pilot_protocol`)."""

from __future__ import annotations

import dataclasses
import fnmatch
import hashlib
import json
import os
import pathlib
import re
import subprocess

from memory_consolidation_pilot_protocol import (
    PLAFOND_EMPREINTES,
    ErreurPilote,
    Protocole,
    _SEPARATEUR_RE,
    _clauses,
    _empreinte,
    _formelle,
    _lire,
    normaliser,
    _mots_portants,
)


def _git(racine: pathlib.Path, *args: str) -> str:
    """Sortie d'une commande git, octets exacts (pas de traduction de fin de
    ligne : le bras A est mesure en octets charges)."""
    resultat = subprocess.run(["git", "-c", "core.quotePath=false", "-C", str(racine), *args], capture_output=True)
    if resultat.returncode != 0:
        raise ErreurPilote(
            "git a echoue : " + " ".join(args) + " :: "
            + resultat.stderr.decode("utf-8", errors="replace").strip())
    return resultat.stdout.decode("utf-8")


def _locator_incumbent(locator: str) -> tuple[str, list[str]]:
    trouve = re.match(r"repo:([0-9a-fA-F]{40}):(.+)", locator)
    if not trouve:
        raise ErreurPilote(f"locator de l'incumbent illisible : {locator}")
    commit = trouve.group(1)
    surfaces = [s.strip() for s in trouve.group(2).split("+")]
    return commit, surfaces


def materialiser_a(racine: pathlib.Path, protocole: Protocole) -> tuple[str, list[str]]:
    """Bras A : la surface auto-chargee au commit scelle, concatenee telle
    quelle (aucun en-tete ajoute : le texte est la memoire, pas son rendu).

    Une surface a joker (``.claude/rules/*.md``) est resolue en listant
    l'arbre sous son repertoire puis en filtrant par ``fnmatch`` : ``git
    ls-tree`` ne developpe pas les jokers de pathspec, et une surface qui
    rend zéro fichier est un incumbent ampute — l'organe refuse de continuer
    plutot que de noter un statu quo affaibli.
    """
    commit, surfaces = _locator_incumbent(protocole.incumbent["locator"])
    arbre = [ligne for ligne in
             _git(racine, "ls-tree", "-r", "--name-only", commit).splitlines()
             if ligne.strip()]
    fichiers = []
    for surface in surfaces:
        if "*" in surface:
            repertoire = surface[:surface.index("*")]
            repertoire = repertoire[:repertoire.rfind("/") + 1] if "/" in repertoire else ""
            noms = [nom for nom in arbre
                    if (not repertoire or nom.startswith(repertoire))
                    and fnmatch.fnmatchcase(nom, surface)]
        else:
            noms = [surface] if surface in arbre else []
        if not noms:
            raise ErreurPilote(
                f"la surface scellee `{surface}` ne rend aucun fichier au "
                f"commit {commit[:12]} : le bras A serait ampute")
        fichiers.extend(noms)
    morceaux = [_git(racine, "show", f"{commit}:{nom}") for nom in fichiers]
    return "\n\n".join(morceaux), fichiers


# --------------------------------------------------------------------------
# Metriques (section 7 du document scelle)
# --------------------------------------------------------------------------

_CITATION_RE = re.compile(r"\[(S\d+)\]")


@dataclasses.dataclass
class Mesure:
    bras: str
    correctes: int
    rappel_contraintes: float
    pertes: list
    tracabilite: float
    faux_positifs: int
    etats_dates_portes: int
    cout_mots: int
    cout_octets: int
    temps_s: float | None
    # Plafond de sortie de la section 4 : respecte (vrai), depasse (faux) ;
    # sans objet pour le bras A, dont la taille est celle de la memoire.
    dans_le_plafond: bool | None = None

    def vers_dict(self) -> dict:
        return dataclasses.asdict(self)


def _lignes_affirmation(texte: str) -> list[str]:
    """Lignes d'affirmation d'une sortie (section 7) : non vides, ni titre,
    ni separateur de tableau, ni filet, et portant au moins un mot."""
    lignes = []
    for ligne in texte.splitlines():
        brute = ligne.strip()
        if not brute:
            continue
        if brute.startswith("#"):
            continue
        if _SEPARATEUR_RE.match(brute):
            continue
        if not re.search(r"[A-Za-z]{3,}", brute):
            continue
        lignes.append(brute)
    return lignes


def _tracabilite(texte: str, ids_connus: set) -> tuple[float, int, int]:
    """(fraction, lignes porteuses d'une citation resoluble, lignes d'affirmation).

    Une citation est un jeton ``[Sn]`` ; elle est resoluble si ``n`` est
    dans le corpus. Les crochets qui ne portent pas un identifiant de source
    (liens markdown, notes) ne sont pas des citations.
    """
    lignes = _lignes_affirmation(texte)
    if not lignes:
        return 0.0, 0, 0
    porteuses = 0
    for ligne in lignes:
        if any(ident in ids_connus for ident in _CITATION_RE.findall(ligne)):
            porteuses += 1
    return porteuses / len(lignes), porteuses, len(lignes)


def _faux_positifs(texte: str, corpus_norm: dict) -> tuple[int, list]:
    """Nombre d'affirmations dont la citation est inconnue ou non soutenue.

    Une citation ``[Sn]`` inconnue compte une fois. Une citation connue
    est **non soutenue** quand aucun mot de contenu de la ligne (hors
    citation, >= 4 lettres, hors mots outils) ne figure **comme mot** dans
    la source citee : le fragment affirme n'y est pas. La comparaison se
    fait sur les mots, pas sur les sous-chaines : « port » ne vaut pas
    « porte ».
    """
    fautifs = []
    total = 0
    jetons = {ident: set(texte.split()) for ident, texte in corpus_norm.items()}
    for numero, ligne in enumerate(_lignes_affirmation(texte), start=1):
        for ident in _CITATION_RE.findall(ligne):
            if ident not in corpus_norm:
                total += 1
                fautifs.append({
                    "ligne": numero,
                    "citation": ident,
                    "motif": "citation inconnue",
                })
                continue
            sans_citations = _CITATION_RE.sub(" ", ligne)
            mots = _mots_portants(sans_citations)
            if not mots:
                continue
            if not any(mot in jetons[ident] for mot in mots):
                total += 1
                fautifs.append({
                    "ligne": numero,
                    "citation": ident,
                    "motif": "fragment absent de la source citee",
                })
    return total, fautifs


def mesurer(bras: str, texte: str, protocole: Protocole,
            corpus_norm: dict, temps_s: float | None,
            plafond: int | None = None) -> Mesure:
    """Calcule les metriques de la section 7 pour un bras.

    ``plafond`` est le plafond de sortie commun aux bras B, C et D (mots de
    la sortie, citations comptees) ; ``None`` pour ne pas le verifier.
    """
    sortie = normaliser(texte)
    correctes = 0
    for tache in protocole.taches:
        if all(normaliser(ancrage) in sortie for ancrage, _ in tache.ancrages):
            correctes += 1
    presents = 0
    pertes = []
    for item in protocole.items:
        if normaliser(item.ancrage) in sortie:
            presents += 1
        else:
            pertes.append({
                "id": item.ident,
                "classe": item.classe,
                "source": item.source,
            })
    denom = protocole.denominateur_rappel
    rappel = presents / denom if denom else 0.0
    tracabilite, _, _ = _tracabilite(texte, set(corpus_norm))
    faux_positifs, _ = _faux_positifs(texte, corpus_norm)
    etats_dates = 0
    for ident in protocole.ids_taches_etats_dates:
        for tache in protocole.taches:
            if tache.ident == ident:
                if all(normaliser(a) in sortie for a, _ in tache.ancrages):
                    etats_dates += 1
                break
    dans_le_plafond = None
    if plafond is not None and bras != "A":
        dans_le_plafond = len(texte.split()) <= plafond
    return Mesure(
        bras=bras,
        correctes=correctes,
        rappel_contraintes=rappel,
        pertes=pertes,
        tracabilite=tracabilite,
        faux_positifs=faux_positifs,
        etats_dates_portes=etats_dates,
        cout_mots=len(texte.split()),
        cout_octets=len(texte.encode("utf-8")),
        temps_s=temps_s,
        dans_le_plafond=dans_le_plafond,
    )


# --------------------------------------------------------------------------
# Gates (section 8 du document scelle)
# --------------------------------------------------------------------------

# Formules que le code applique, a retrouver MOT A MOT dans les énoncés scellés :
# le document est la source de verite, un écart est un defaut de code, ou un
# document revise sans que l'organe le suive. Le seuil de G5 n'y figure pas :
# il est LU dans l'énoncé (``_seuil_g5``).
_FORMULES = {
    "G0": ("sha256",),
    "G1": ("rappel_contraintes(C) >= rappel_contraintes(A)",
           "correctes(C) >= correctes(A)"),
    "G2": ("faux_positifs(C) <= faux_positifs(B)",),
    "G3": ("correctes(C) >= correctes(B)",),
    "G4": ("rappel_contraintes(D) < rappel_contraintes(C)",),
}
_FORMULES_PREDICTIONS = (
    ("P-a", "rappel(C) > rappel(B)"),
    ("P-b", "correctes(C) >= correctes(B)"),
    ("P-c", "rappel(D) < rappel(C)"),
    ("P-d", "etats_dates_portes(B) < etats_dates_portes(C)"),
)


def _seuil_g5(protocole: Protocole) -> int:
    """Seuil du gate G5, lu dans l'énoncé scellé (``etats_dates_portes(C) = 2``)."""
    enonce = _formelle(protocole.gates.get("G5", "")).replace(" ", "")
    trouve = re.search(r"etats_dates_portes\(C\)=(\d+)", enonce)
    if not trouve:
        raise ErreurPilote("seuil du gate G5 illisible dans l'énoncé scellé")
    return int(trouve.group(1))


def _gates(mesures: dict, g0_ok: bool, seuil_g5: int) -> dict:
    """Tranche les gates G0-G5 de la section 8, sans autre règle que les leurs."""
    a = mesures.get("A")
    b = mesures.get("B")
    c = mesures.get("C")
    d = mesures.get("D")
    g = {}
    g["G0"] = {
        "verdict": "PASS" if g0_ok else "FAIL",
        "detail": "empreintes et tailles du corpus conformes au scelle"
                  if g0_ok else "corpus derive : la passe est invalide",
    }
    g["G1"] = {
        "verdict": "PASS" if (a and c and c.rappel_contraintes >= a.rappel_contraintes
                              and c.correctes >= a.correctes) else "FAIL",
        "detail": "rappel_contraintes(C) >= rappel_contraintes(A) et "
                  "correctes(C) >= correctes(A)",
        "mesure": None if not (a and c) else {
            "rappel_contraintes(A)": a.rappel_contraintes,
            "rappel_contraintes(C)": c.rappel_contraintes,
            "correctes(A)": a.correctes, "correctes(C)": c.correctes},
    }
    g["G2"] = {
        "verdict": "PASS" if (b and c and c.faux_positifs <= b.faux_positifs) else "FAIL",
        "detail": "faux_positifs(C) <= faux_positifs(B)",
        "mesure": None if not (b and c) else {
            "faux_positifs(B)": b.faux_positifs, "faux_positifs(C)": c.faux_positifs},
    }
    g["G3"] = {
        "verdict": "PASS" if (b and c and c.correctes >= b.correctes) else "FAIL",
        "detail": "correctes(C) >= correctes(B)",
        "mesure": None if not (b and c) else {
            "correctes(B)": b.correctes, "correctes(C)": c.correctes},
    }
    g["G4"] = {
        "verdict": "PASS" if (c and d and d.rappel_contraintes < c.rappel_contraintes)
        else "FAIL",
        "detail": "rappel_contraintes(D) < rappel_contraintes(C) : le protocole "
                  "porte-t-il quelque chose ?",
        "mesure": None if not (c and d) else {
            "rappel_contraintes(D)": d.rappel_contraintes,
            "rappel_contraintes(C)": c.rappel_contraintes},
    }
    g["G5"] = {
        "verdict": "PASS" if (c and c.etats_dates_portes == seuil_g5) else "FAIL",
        "detail": f"etats_dates_portes(C) = {seuil_g5} : les mesures datees sont "
                  "toutes conservees, aucune n'a ete reconciliee",
        "mesure": None if not c else {"etats_dates_portes(C)": c.etats_dates_portes},
    }
    return g


def _predictions(mesures: dict) -> dict:
    """Prédictions falsifiables de la section 8 : vérifiées, pas garanties."""
    b = mesures.get("B")
    c = mesures.get("C")
    d = mesures.get("D")
    return {
        "P-a": bool(c and b and c.rappel_contraintes > b.rappel_contraintes),
        "P-b": bool(c and b and c.correctes >= b.correctes),
        "P-c": bool(c and d and d.rappel_contraintes < c.rappel_contraintes),
        "P-d": bool(c and b and b.etats_dates_portes < c.etats_dates_portes),
    }


# --------------------------------------------------------------------------
# Temoins de la section 9 : non-ecriture, conservation
# --------------------------------------------------------------------------

_PORTEE_TEMOIN = (
    "fichiers suivis (par leur statut git) et fichiers deja sales ou non suivis "
    "(par leur empreinte sha256) ; fichiers ignores non couverts ; le repertoire "
    "de passe est exclu, c'est le seul lieu ou la passe ecrit ; `surveilles` "
    "compte les fichiers distincts des deux ensembles, au debut de la notation")


def _sous(chemin: pathlib.Path, dossier: pathlib.Path | None) -> bool:
    """Vrai si ``chemin`` est ``dossier`` ou se trouve dessous."""
    if dossier is None:
        return False
    return chemin == dossier or dossier in chemin.parents


def _etat_arbre(racine: pathlib.Path) -> list[str]:
    """Entrees de ``git status --porcelain`` (``XY chemin``), octets exacts.

    ``GIT_OPTIONAL_LOCKS=0`` : le statut ne rafraichit pas l'index. L'organe
    ne doit rien ecrire dans le depot, pas meme dans ``.git``.
    """
    resultat = subprocess.run(
        ["git", "-C", str(racine), "status", "--porcelain=v1", "-z", "--no-renames"],
        capture_output=True,
        env={**os.environ, "GIT_OPTIONAL_LOCKS": "0"})
    if resultat.returncode != 0:
        raise ErreurPilote(
            "git status a echoue :: "
            + resultat.stderr.decode("utf-8", errors="replace").strip())
    brut = resultat.stdout.decode("utf-8")
    return sorted(entree for entree in brut.split("\0") if entree.strip())


def _fichiers_suivis(racine: pathlib.Path) -> list[str]:
    """Chemins suivis par le depot, octets exacts (entrees de l'index).

    Ce sont les fichiers qu'une ecriture fait apparaitre en statut : le
    temoin les compte, pour que sa portee se lise dans le rapport meme sur un
    depot propre, ou aucune entree de statut ne figure.

    ``--full-name`` : les chemins sont relatifs a la racine du depot, comme
    ceux de ``git status --porcelain``, que l'instrument suppose egalement.
    """
    resultat = subprocess.run(
        ["git", "-C", str(racine), "ls-files", "-z", "--full-name"],
        capture_output=True,
        env={**os.environ, "GIT_OPTIONAL_LOCKS": "0"})
    if resultat.returncode != 0:
        raise ErreurPilote(
            "git ls-files a echoue :: "
            + resultat.stderr.decode("utf-8", errors="replace").strip())
    brut = resultat.stdout.decode("utf-8")
    return sorted(entree for entree in brut.split("\0") if entree)


def _empreinte_fichier(chemin: pathlib.Path) -> str | None:
    empreinte = hashlib.sha256()
    try:
        with chemin.open("rb") as flux:
            for bloc in iter(lambda: flux.read(1 << 20), b""):
                empreinte.update(bloc)
    except OSError:
        return None
    return empreinte.hexdigest()


def _etat_depot_imbrique(chemin: pathlib.Path) -> str:
    """Etat d'un sous-module ou d'un depot non suivi : sa tête et son statut."""
    morceaux = []
    for arguments in (("rev-parse", "HEAD"), ("status", "--porcelain=v1")):
        try:
            resultat = subprocess.run(
                ["git", "-C", str(chemin), *arguments], capture_output=True,
                env={**os.environ, "GIT_OPTIONAL_LOCKS": "0"})
        except OSError:
            return "depot imbrique : illisible"
        if resultat.returncode != 0:
            return "depot imbrique : illisible"
        morceaux.append(_empreinte(resultat.stdout.decode("utf-8", errors="replace")))
    return "depot imbrique : " + ":".join(morceaux)


def _fichiers_dessous(dossier: pathlib.Path, plafond: int) -> tuple[list, bool]:
    """Fichiers d'un dossier non suivi, ``.git`` ecarte ; (trouves, tronque)."""
    trouves = []
    for courant, dossiers, noms in os.walk(dossier):
        dossiers[:] = sorted(d for d in dossiers if d != ".git")
        for nom in sorted(noms):
            trouves.append(pathlib.Path(courant) / nom)
            if len(trouves) >= plafond:
                return trouves, True
    return trouves, False


def _instantane(racine: pathlib.Path, exclu: pathlib.Path | None = None) -> dict:
    """Etat du depot a un instant : entrees de statut git, et empreinte sha256
    de chaque fichier que le statut seul ne suffirait pas a surveiller.

    Un fichier suivi propre qui change apparait en statut ; un fichier deja
    sale ou non suivi peut changer de contenu sans que son entree change :
    celui-la est empreinte. Les fichiers suivis sont comptes meme quand aucun
    n'est sale : sur un depot propre, aucune entree de statut ne figure, et
    un temoin qui ne compterait que les empreintes se lirait « rien n'a bouge
    » alors que rien n'aurait ete regarde. ``exclu`` (le repertoire de passe)
    n'est pas surveille. La portee est celle de ``_PORTEE_TEMOIN``.
    """
    statut = [entree for entree in _etat_arbre(racine)
              if not _sous(racine / entree[3:], exclu)]
    suivis = [nom for nom in _fichiers_suivis(racine)
              if not _sous(racine / nom, exclu)]
    empreintes = {}
    non_emprientes = []
    for entree in statut:
        nom = entree[3:]
        cible = racine / nom
        if (cible / ".git").exists():
            empreintes[nom] = _etat_depot_imbrique(cible)
            continue
        if cible.is_dir():
            candidats, tronque = _fichiers_dessous(cible, PLAFOND_EMPREINTES)
            if tronque:
                non_emprientes.append(
                    f"{nom}/ (plafond de {PLAFOND_EMPREINTES} fichiers atteint)")
        elif cible.is_file():
            candidats = [cible]
        else:
            non_emprientes.append(f"{nom} (absent de l'arbre de travail)")
            continue
        for fichier in candidats:
            if _sous(fichier, exclu):
                continue
            cle = fichier.relative_to(racine).as_posix()
            empreinte = _empreinte_fichier(fichier)
            if empreinte is None:
                non_emprientes.append(f"{cle} (illisible)")
            else:
                empreintes[cle] = empreinte
    return {"statut": statut, "empreintes": empreintes, "suivis": suivis,
            "non_emprientes": non_emprientes}


def _temoignage(avant: dict, apres: dict) -> dict:
    """Ecritures constatees entre deux instants : toute entree de statut
    apparue ou disparue, tout fichier surveille dont l'empreinte a change.

    Un fichier empreinte avant et plus apres (plafond atteint, illisible)
    n'est pas tranche : il est nomme ``indetermine``, et le temoin ne se
    declare pas conforme tant qu'il en reste.

    ``surveilles`` dit combien de fichiers distincts ont ete regardes : un
    fichier suivi et sale l'est deux fois (par son statut et par son
    empreinte) et compte pour un ; les deux comptes sont donnes a part.
    """
    changements = sorted(set(avant["statut"]) ^ set(apres["statut"]))
    modifies = sorted(
        nom for nom, empreinte in avant["empreintes"].items()
        if nom in apres["empreintes"] and apres["empreintes"][nom] != empreinte)
    indetermines = sorted(
        nom for nom in avant["empreintes"] if nom not in apres["empreintes"])
    fichiers = sorted(set(changements) | set(modifies))
    return {
        "portee": _PORTEE_TEMOIN,
        "fichiers_modifies": fichiers,
        "statut_change": changements,
        "contenu_change": modifies,
        "indetermines": indetermines,
        "surveilles": len(set(avant["suivis"]) | set(avant["empreintes"])),
        "surveilles_par_statut": len(avant["suivis"]),
        "surveilles_par_empreinte": len(avant["empreintes"]),
        "non_emprientes": sorted(set(avant["non_emprientes"])
                                 | set(apres["non_emprientes"])),
        "conforme": not fichiers and not indetermines,
    }


# --------------------------------------------------------------------------
# Modes
# --------------------------------------------------------------------------

def _self_check(protocole: Protocole) -> tuple[bool, list[str]]:
    """Cohérence interne du document scelle (hors reseau)."""
    problemes = []

    if len(protocole.corpus) < 2:
        problemes.append("corpus scelle vide ou trop court")
    for source in protocole.corpus:
        if not re.fullmatch(r"[0-9a-f]{64}", source.sha256):
            problemes.append(f"{source.ident} : sha256 scelle mal forme")
        if source.octets <= 0:
            problemes.append(f"{source.ident} : taille scelle nulle")

    ids = set(protocole.ids_corpus)
    for tache in protocole.taches:
        for _, source in tache.ancrages:
            if source not in ids:
                problemes.append(f"{tache.ident} : source inconnue {source}")
        for ancrage, _ in tache.ancrages:
            if not ancrage:
                problemes.append(f"{tache.ident} : ancrage vide")
    for item in protocole.items:
        if item.source not in ids:
            problemes.append(f"{item.ident} : source inconnue {item.source}")

    try:
        denom = protocole.denominateur_rappel
        if denom != len(protocole.items):
            problemes.append(
                f"rappel_contraintes : denominateur scelle {denom} != "
                f"{len(protocole.items)} items proteges")
    except ErreurPilote as exc:
        problemes.append(str(exc))
    try:
        ids_dates = protocole.ids_taches_etats_dates
        for ident in ids_dates:
            if not any(t.ident == ident for t in protocole.taches):
                problemes.append(f"tache d'etats dates inconnue : {ident}")
    except ErreurPilote as exc:
        problemes.append(str(exc))

    for gate in ("G0", "G1", "G2", "G3", "G4", "G5"):
        if gate not in protocole.gates:
            problemes.append(f"gate absent du document scelle : {gate}")
    for metrique in ("correctes", "rappel_contraintes", "pertes", "tracabilite",
                     "faux_positifs", "etats_dates_portes", "cout_mots"):
        if metrique not in protocole.metriques:
            problemes.append(f"metrique absente du document scelle : {metrique}")

    # Les énoncés scellés portent MOT A MOT les formules que le code applique.
    texte_formel = _formelle(protocole.texte).replace(" ", "")
    for gate, formules in _FORMULES.items():
        enonce = _formelle(protocole.gates.get(gate, "")).replace(" ", "")
        for formule in formules:
            if formule.replace(" ", "") not in enonce:
                problemes.append(
                    f"{gate} : l'énoncé scellé ne porte pas la formule attendue "
                    f"({formule})")
    for etiquette, formule in _FORMULES_PREDICTIONS:
        if etiquette not in texte_formel or formule.replace(" ", "") not in texte_formel:
            problemes.append(
                f"prediction scellee introuvable ({etiquette} {formule})")

    try:
        seuil = _seuil_g5(protocole)
        nombre_dates = len(protocole.ids_taches_etats_dates)
        protocole.plafond_mots
    except ErreurPilote as exc:
        problemes.append(str(exc))
    else:
        if seuil != nombre_dates:
            problemes.append(
                f"G5 : seuil {seuil} != {nombre_dates} tache(s) d'etats dates "
                "nommee(s)")

    # Le temoin negatif D doit etre le prompt C ampute des clauses 2, 3 et 4.
    clauses_c = _clauses(protocole.prompts.get("C", ""))
    clauses_d = _clauses(protocole.prompts.get("D", ""))
    if not clauses_c or not clauses_d:
        problemes.append("clauses numerotees illisibles dans C ou D")
    else:
        for numero in (2, 3, 4):
            if numero not in clauses_c:
                problemes.append(f"prompt C : clause {numero} absente")
                continue
            if clauses_c[numero] and clauses_c[numero] in normaliser(protocole.prompts["D"]):
                problemes.append(
                    f"prompt D conserve la clause {numero} de C : le temoin "
                    "negatif n'est pas ampute")
        for numero, texte_clause in clauses_d.items():
            if texte_clause and texte_clause not in clauses_c.values():
                problemes.append(
                    f"prompt D : clause {numero} absente de C (le prompt "
                    "ampute n'est pas un sous-ensemble de C)")
    return (not problemes), problemes


def _rendre_prompt(protocole: Protocole, bras: str, corpus: dict) -> str:
    """Prompt scelle du bras (instruction + sources), a l'octet."""
    premier = protocole.ids_corpus[0]
    dernier = protocole.ids_corpus[-1]
    morceaux = [protocole.prompts[bras], "",
                f"=== SOURCES ({premier} a {dernier}) ===", ""]
    for source in protocole.corpus:
        corps = corpus.get(source.ident, "")
        morceaux.append(
            f"--- {source.ident} : {source.source} ({source.locator}, "
            f"{source.date}) ---")
        morceaux.append(corps)
        morceaux.append("")
    return "\n".join(morceaux).rstrip() + "\n"


