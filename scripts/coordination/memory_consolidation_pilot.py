#!/usr/bin/env python3
"""Pilote de consolidation reversible des memoires - PT-16 volet B (#27376).

Ce module est l'**executeur** du protocole scelle dans
`docs/genai/pt16-sleep-dreaming-memoire-pre-enregistrement.md` (commit de
scellement `e90b8beff2`). Il ne conçoit rien et ne choisit aucun seuil :
corpus, prompts, taches reservees, items proteges, metriques et gates sont
**lus dans le document scelle**, qui est sa source unique de verite. Toute
divergence entre le document et ce code est un defaut de code, jamais un
choix.

Ce que fait l'organe, et rien de plus :

  * `--self-check` : verifie, hors reseau, que le document scelle est
    coherent (corpus, prompts, clauses, taches, items, metriques, gates),
    que ses énoncés portent MOT A MOT les formules que le code applique, et
    que le prompt D est bien le prompt C **ampute** des clauses 2, 3 et 4 ;
  * `--check` : telecharge le corpus public par son locator (`issue:N`),
    reverifie chaque `sha256` et chaque taille contre le scelle (gate G0),
    verifie que chaque ancrage litteral figure bien dans sa source, et
    n'ecrit que dans le repertoire de passe ;
  * `--print-prompt {B,C,D}` : rend le prompt scelle (instruction + corpus)
    et l'ecrit dans le repertoire de passe (`prompt_<bras>.md`) ; il rend son
    chemin, son empreinte et son nombre de mots, jamais le texte a l'ecran ;
  * `--score` : note les quatre bras (A/B/C/D), calcule les metriques de la
    section 7, tranche les gates de la section 8, ecrit `report.json` dans
    le repertoire de passe, et produit les temoins de la section 9
    (non-ecriture, conservation des sources, plafond de sortie).

L'organe n'ecrit que dans le repertoire de passe. Refus par conception
(sections 4, 8 et 9 du document) :

  * G0 echoue : la passe est INVALIDE, aucun resultat n'est calcule ni
    publie, la cause seule est ecrite (code de retour 1) ;
  * un bras B, C ou D n'est note que s'il a ete produit DEPUIS le prompt
    scelle que l'organe rend lui-meme : un prompt absent, different, ou
    posterieur a la sortie du bras est un refus de notation (code 2) ;
  * une ecriture constatee hors du repertoire de passe, un plafond de sortie
    depasse ou une source du corpus modifiee pendant la passe rendent la
    passe invalide (code de retour 3) : les gates restent ceux du document,
    le rapport porte les motifs.

Le document scelle est la seule source de verite ; ce fichier ne le
modifie jamais et n'en ajoute aucune clause.

Codes de retour : 0 passe valide ; 1 G0 echoue ; 2 usage ou refus de
notation ; 3 passe invalide (temoin, plafond, conservation).

Usage :

    python scripts/coordination/memory_consolidation_pilot.py --self-check
    python scripts/coordination/memory_consolidation_pilot.py --check \
        --run-dir .tmp/pilote
    python scripts/coordination/memory_consolidation_pilot.py --print-prompt C \
        --run-dir .tmp/pilote
    python scripts/coordination/memory_consolidation_pilot.py --score --offline \
        --run-dir .tmp/pilote
"""

from __future__ import annotations

import argparse
import dataclasses
import datetime as dt
import fnmatch
import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys
import time
import unicodedata

from memory_consolidation_report import forme_de_la_requete

RACINE = pathlib.Path(__file__).resolve().parent.parent.parent
DOC_PAR_DEFAUT = (
    RACINE / "docs/genai/pt16-sleep-dreaming-memoire-pre-enregistrement.md")
REPO = "jsboige/CoursIA"

# Plafond du temoin de non-ecriture : fichiers deja sales ou non suivis dont
# l'empreinte est calculee (au-dela, ils sont nommes, non empreintes).
PLAFOND_EMPREINTES = 2000

# Les mots outils francais ecartes du test de fragment : ils ne portent
# pas de sens et feraient crier chaque faux positif.
MOTS_OUTILS = frozenset(
    """alors ainsi avec autre aux aussi bien car cela celui ces cet cette
    comme dans deja donc doit entre est elle elles etant etre eux faire faut
    il ils la le les leur leurs lors mais meme mes moi moins mon ne nos
    notre nous ont avait par pas plus pour peut qu que quel quelle quelles
    quels qui quoi sans se sera ses son sont sous sur tant te tes toi ton
    tous tout toute toutes tres trop vers vos votre vous y""".split()
)


class ErreurPilote(RuntimeError):
    """Erreur de l'organe : protocole illisible, corpus derive, ecriture hors passe."""


# --------------------------------------------------------------------------
# Normalisation
# --------------------------------------------------------------------------

def normaliser(texte: str) -> str:
    """Forme comparable de deux textes (insensible a la casse et aux accents).

    Le document scelle stipule « comparaison insensible a la casse et aux
    accents » ; cette fonction en est l'operationnalisation unique, employee
    des deux cotes (ancrage et sortie).
    """
    texte = texte.replace("’", "'").replace("‘", "'")
    texte = unicodedata.normalize("NFKD", texte)
    texte = "".join(c for c in texte if not unicodedata.combining(c))
    for marque in ("`", "*", "_"):
        texte = texte.replace(marque, " ")
    texte = re.sub(r"[^0-9a-zA-Z]+", " ", texte)
    return re.sub(r"\s+", " ", texte).strip().lower()


def _mots_portants(texte: str) -> list[str]:
    """Mots de contenu d'un texte normalise (>= 4 lettres, hors mots outils)."""
    return [
        mot for mot in normaliser(texte).split()
        if len(mot) >= 4 and mot not in MOTS_OUTILS
    ]


def _empreinte(texte: str) -> str:
    return hashlib.sha256(texte.encode("utf-8")).hexdigest()


def _lire(chemin: pathlib.Path) -> str:
    """Lit un fichier OCTET EXACT, sans traduction de fin de ligne.

    ``Path.read_text`` applique les nouvelles lignes universelles : un
    ``\\r\\n`` devient ``\\n``. Un corps d'issue ecrit sous Windows en porte
    (S1 en compte 70) : lu ainsi, le cache ne reproduit plus le sha256
    scelle et le gate G0 echoue sur un corpus qui n'a pas derive. Les
    empreintes portent sur les octets, la lecture aussi.
    """
    return chemin.read_bytes().decode("utf-8")


# --------------------------------------------------------------------------
# Modele du protocole scelle
# --------------------------------------------------------------------------

@dataclasses.dataclass(frozen=True)
class SourceCorpus:
    ident: str
    source: str
    locator: str
    date: str
    octets: int
    sha256: str


@dataclasses.dataclass(frozen=True)
class Tache:
    ident: str
    classe: str
    question: str
    sources: tuple[str, ...]
    ancrages: tuple[tuple[str, str], ...]  # (texte, source)


@dataclasses.dataclass(frozen=True)
class ItemProtege:
    ident: str
    classe: str
    source: str
    ancrage: str


@dataclasses.dataclass
class Protocole:
    chemin: pathlib.Path
    corpus: list[SourceCorpus]
    incumbent: dict
    prompts: dict
    taches: list[Tache]
    items: list[ItemProtege]
    gates: dict
    metriques: dict
    bras: list = dataclasses.field(default_factory=list)
    texte: str = ""

    @property
    def ids_corpus(self) -> list[str]:
        return [s.ident for s in self.corpus]

    @property
    def plafond_mots(self) -> int:
        """Plafond de sortie commun aux bras B, C et D, lu dans le tableau des
        bras du document scelle (section 4)."""
        plafonds = set()
        for rangee in self.bras:
            if len(rangee) < 3 or rangee[0].strip() not in ("B", "C", "D"):
                continue
            trouve = re.search(r"(\d+)[\s\u00a0\u202f]*mots", rangee[2])
            if not trouve:
                raise ErreurPilote(
                    f"plafond de sortie illisible pour le bras {rangee[0].strip()} "
                    f": {rangee[2]!r}")
            plafonds.add(int(trouve.group(1)))
        if len(plafonds) != 1:
            raise ErreurPilote(
                "les bras B, C et D ne portent pas un plafond de sortie commun "
                "et lisible")
        return plafonds.pop()

    @property
    def ids_taches_etats_dates(self) -> list[str]:
        """Identifiants des taches d'etats dates, lus dans la definition scellee."""
        definition = self.metriques.get("etats_dates_portes", "")
        trouve = re.search(r"\(([^()]*T\d+[^()]*)\)", definition)
        if not trouve:
            raise ErreurPilote(
                "la definition scellee de etats_dates_portes ne nomme aucune "
                "tache d'etats dates")
        return re.findall(r"T\d+", trouve.group(1))

    @property
    def denominateur_rappel(self) -> int:
        """Denominateur du rappel de contraintes, lu dans la definition scellee."""
        definition = self.metriques.get("rappel_contraintes", "")
        trouve = re.search(r"/\s*(\d+)", definition)
        if not trouve:
            raise ErreurPilote(
                "la definition scellee de rappel_contraintes ne porte pas de "
                "denominateur")
        return int(trouve.group(1))


# --------------------------------------------------------------------------
# Lecture du document scelle
# --------------------------------------------------------------------------

_SEPARATEUR_RE = re.compile(r"^\|?[\s\-:|]+\|?$")


def _cellules(ligne: str) -> list[str]:
    corps = ligne.strip()
    if corps.startswith("|"):
        corps = corps[1:]
    if corps.endswith("|"):
        corps = corps[:-1]
    return [c.strip() for c in corps.split("|")]


def _cle(cellule: str) -> str:
    return normaliser(cellule)


def _formelle(texte: str) -> str:
    """Forme comparable d'un énoncé : opérateurs typographiques ramenés aux
    operateurs ASCII, marques de mise en forme retirees."""
    texte = texte.replace("≥", ">=").replace("≤", "<=")
    texte = texte.replace("`", "").replace("*", "")
    return re.sub(r"\s+", " ", texte).strip()


def _tables(lignes: list[str]) -> dict:
    """Tableaux markdown du document, indexes par signature d'en-tete."""
    tables: dict = {}
    i = 0
    while i < len(lignes) - 1:
        ligne = lignes[i]
        suite = lignes[i + 1]
        if (ligne.strip().startswith("|") and suite.strip().startswith("|")
                and _SEPARATEUR_RE.match(suite.strip())):
            entete = tuple(_cle(c) for c in _cellules(ligne))
            rangees = []
            j = i + 2
            while j < len(lignes) and lignes[j].strip().startswith("|"):
                rangees.append(_cellules(lignes[j]))
                j += 1
            tables.setdefault(entete, []).extend(rangees)
            i = j
            continue
        i += 1
    return tables


_PROMPT_RE = re.compile(
    r"<!--\s*prompt:\s*([A-Z])\s*-->\s*```[^\n]*\n(.*?)\n```\s*<!--\s*/prompt\s*-->",
    re.DOTALL,
)


def _clauses(prompt: str) -> dict:
    """Clauses numerotees d'un prompt, texte continu (les lignes se continuant
    sont repliees dans la clause qui les precede)."""
    lignes = prompt.splitlines()
    clauses: dict = {}
    courante = None
    for ligne in lignes:
        entete = re.match(r"^(\d+)\.\s+(.*)$", ligne.strip())
        if entete:
            courante = int(entete.group(1))
            clauses[courante] = [entete.group(2).strip()]
        elif courante is not None and ligne.strip():
            clauses[courante].append(ligne.strip())
    return {n: normaliser(" ".join(v)) for n, v in clauses.items()}


def lire_protocole(chemin: pathlib.Path) -> Protocole:
    """Lit le document scelle et en extrait le protocole."""
    if not chemin.is_file():
        raise ErreurPilote(f"document scelle absent : {chemin}")
    texte = _lire(chemin)
    lignes = texte.splitlines()
    tables = _tables(lignes)

    def table(*cles: str):
        for signature, rangees in tables.items():
            if signature == cles:
                return rangees
        raise ErreurPilote(
            "tableau introuvable dans le document scelle : " + " / ".join(cles))

    def tables_par_premiere_cle(cle: str):
        trouvees = []
        for signature, rangees in tables.items():
            if signature and signature[0] == cle:
                trouvees.extend(rangees)
        return trouvees

    corpus = []
    for rangee in table("id", "source", "locator", "date", "octets", "sha256"):
        if len(rangee) < 6:
            raise ErreurPilote(f"ligne de corpus mal formee : {rangee}")
        corpus.append(SourceCorpus(
            ident=rangee[0],
            source=rangee[1],
            locator=rangee[2].strip("`"),
            date=rangee[3],
            octets=int(rangee[4]),
            sha256=rangee[5].strip("`").lower(),
        ))

    incumbent = {}
    for rangee in table("id", "source", "locator", "date"):
        if len(rangee) >= 4 and rangee[0] == "A":
            incumbent = {
                "ident": rangee[0],
                "source": rangee[1],
                "locator": rangee[2].strip("`"),
                "date": rangee[3],
            }
    if not incumbent:
        raise ErreurPilote("la ligne de l'incumbent A est introuvable")

    prompts = {m.group(1): m.group(2).strip() for m in _PROMPT_RE.finditer(texte)}
    for bras in ("B", "C", "D"):
        if bras not in prompts:
            raise ErreurPilote(f"prompt scelle {bras} introuvable")

    taches = []
    for rangee in table("id", "classe", "question", "source", "ancrages"):
        if len(rangee) < 5:
            raise ErreurPilote(f"ligne de tache mal formee : {rangee}")
        sources = tuple(s.strip() for s in rangee[3].split(";") if s.strip())
        ancrages = []
        for piece in rangee[4].split(";"):
            piece = piece.strip()
            if not piece:
                continue
            if "@" in piece:
                texte_ancrage, source = piece.split("@", 1)
            else:
                texte_ancrage, source = piece, sources[0]
            ancrages.append((texte_ancrage.strip(), source.strip()))
        taches.append(Tache(rangee[0], rangee[1], rangee[2], sources, tuple(ancrages)))

    items = []
    for rangee in table("id", "classe", "source", "ancrage"):
        if len(rangee) < 4:
            raise ErreurPilote(f"ligne d'item protege mal formee : {rangee}")
        items.append(ItemProtege(rangee[0], rangee[1], rangee[2].strip(), rangee[3]))

    gates = {}
    for rangee in tables_par_premiere_cle("gate"):
        if len(rangee) < 2:
            continue
        cle = rangee[0].strip("*").strip()
        if re.fullmatch(r"G\d+", cle):
            gates[cle] = rangee[1]

    metriques = {}
    for rangee in table("metrique", "definition"):
        if len(rangee) < 2:
            continue
        cle = rangee[0].strip("`").strip()
        # Une cellule de definition peut elle-meme porter des barres verticales
        # (ex. ``|items proteges presents| / 12``) : la ligne d'origine est
        # rejointe avant d'etre lue.
        definition = " | ".join(rangee[1:]).replace("`", "").strip()
        metriques[cle] = definition

    bras = [rangee for rangee in
            table("bras", "entree", "plafond de sortie", "production")
            if len(rangee) >= 3]

    return Protocole(
        chemin=chemin,
        corpus=corpus,
        incumbent=incumbent,
        prompts=prompts,
        taches=taches,
        items=items,
        gates=gates,
        metriques=metriques,
        bras=bras,
        texte=texte,
    )


# --------------------------------------------------------------------------
# Corpus : lecture, G0, ancrages, conservation
# --------------------------------------------------------------------------

def _gh(*args: str) -> str:
    resultat = subprocess.run(
        ["gh", *args], capture_output=True, text=True, encoding="utf-8")
    if resultat.returncode != 0:
        raise ErreurPilote(
            "gh a echoue : " + " ".join(args) + " :: " + resultat.stderr.strip())
    return resultat.stdout


def _corpus_en_ligne(protocole: Protocole) -> dict:
    """Telecharge les sources du corpus par leur locator public."""
    corpus = {}
    for source in protocole.corpus:
        if not source.locator.startswith("issue:"):
            raise ErreurPilote(
                f"locator non supporte pour {source.ident} : {source.locator}")
        numero = source.locator.split(":", 1)[1]
        charge = json.loads(_gh("api", f"repos/{REPO}/issues/{numero}"))
        corps = charge.get("body") or ""
        if not corps:
            raise ErreurPilote(f"corps de {source.ident} vide ou illisible")
        corpus[source.ident] = corps
    return corpus


def _verifier_g0(protocole: Protocole, corpus: dict) -> list[dict]:
    """Verifie le gate G0 : empreinte et taille de chaque source scellee."""
    lignes = []
    for source in protocole.corpus:
        corps = corpus.get(source.ident, "")
        empreinte = _empreinte(corps)
        taille = len(corps.encode("utf-8"))
        lignes.append({
            "id": source.ident,
            "locator": source.locator,
            "sha256_scelle": source.sha256,
            "sha256_mesure": empreinte,
            "octets_scelles": source.octets,
            "octets_mesures": taille,
            "conforme": empreinte == source.sha256 and taille == source.octets,
        })
    return lignes


def _ancrages_irresolus(protocole: Protocole, corpus: dict) -> list[dict]:
    """Ancrages litteraux absents de leur propre source (comparaison normalisee).

    Un ancrage qui ne figure pas dans la source qu'il cite ne peut etre
    reussi par aucune sortie honnete : c'est un defaut du document scelle,
    a trouver avant toute mesure.
    """
    corpus_norm = {ident: normaliser(corps) for ident, corps in corpus.items()}
    absents = []
    for tache in protocole.taches:
        for ancrage, source in tache.ancrages:
            if normaliser(ancrage) not in corpus_norm.get(source, ""):
                absents.append({
                    "id": tache.ident, "ancrage": ancrage, "source": source})
    for item in protocole.items:
        if normaliser(item.ancrage) not in corpus_norm.get(item.source, ""):
            absents.append({
                "id": item.ident, "ancrage": item.ancrage, "source": item.source})
    return absents


def _charger_corpus(protocole: Protocole, run_dir: pathlib.Path,
                    hors_ligne: bool, en_ligne=None) -> dict:
    """Corpus de la passe, sans rien ecrire.

    En mode hors ligne l'appel reseau n'existe pas : un cache incomplet est
    une erreur, jamais un motif de sortir du mode. En ligne, le telechargement
    est rendu tel quel ; c'est l'appelant qui le persiste, et seulement si
    G0 est passe (un corpus derive va dans ``corpus_derive/`` : le cache de
    la passe garde ce que les bras ont reellement lu).
    """
    cache = run_dir / "corpus"
    if hors_ligne:
        manquants = [source.ident for source in protocole.corpus
                     if not (cache / f"{source.ident}.md").is_file()]
        if manquants:
            raise ErreurPilote(
                "corpus hors ligne : cache de la passe incomplet ("
                + ", ".join(manquants) + ") ; lancer --check sans --offline")
        return {source.ident: _lire(cache / f"{source.ident}.md")
                for source in protocole.corpus}
    return (en_ligne or _corpus_en_ligne)(protocole)


def _persister_corpus(dossier: pathlib.Path, corpus: dict) -> None:
    for ident, corps in corpus.items():
        _ecrire(dossier / f"{ident}.md", corps)


# --------------------------------------------------------------------------
# Bras A : la memoire existante, lue au commit scelle
# --------------------------------------------------------------------------

def _git(racine: pathlib.Path, *args: str) -> str:
    """Sortie d'une commande git, octets exacts (pas de traduction de fin de
    ligne : le bras A est mesure en octets charges)."""
    resultat = subprocess.run(["git", "-C", str(racine), *args], capture_output=True)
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


def _ecrire(chemin: pathlib.Path, texte: str) -> None:
    chemin.parent.mkdir(parents=True, exist_ok=True)
    chemin.write_text(texte, encoding="utf-8", newline="\n")


def _ecrire_si_change(chemin: pathlib.Path, texte: str) -> None:
    """Ecrite seulement si le contenu differe : la date du fichier temoigne
    de l'ordre prompt puis bras."""
    if not chemin.is_file() or _lire(chemin) != texte:
        _ecrire(chemin, texte)


def _lire_json(chemin: pathlib.Path) -> dict:
    try:
        charge = json.loads(_lire(chemin))
    except ValueError as exc:
        raise ErreurPilote(f"{chemin} n'est pas un JSON lisible : {exc}") from exc
    if not isinstance(charge, dict):
        raise ErreurPilote(f"{chemin} ne porte pas un objet JSON")
    return charge


def _noter(run_dir: pathlib.Path, racine: pathlib.Path, protocole: Protocole,
           hors_ligne: bool, en_ligne) -> dict:
    """Corps de la notation : corpus, bras, metriques, gates, conservation.
    Ne touche pas au depot hors du repertoire de passe."""
    corpus = _charger_corpus(protocole, run_dir, hors_ligne, en_ligne)
    g0_lignes = _verifier_g0(protocole, corpus)
    if not all(ligne["conforme"] for ligne in g0_lignes):
        # Section 8 : la passe est INVALIDE, aucun resultat n'est publie. Le
        # corpus derive est conserve a part : le cache de la passe garde ce
        # que les bras ont reellement lu.
        cause = "corpus derive : passe INVALIDE, aucun resultat calcule ni publie"
        _persister_corpus(run_dir / "corpus_derive", corpus)
        return {"g0": False, "corpus": g0_lignes, "cause": cause,
                "motifs_invalidite": [cause], "bras": None, "gates": None,
                "promotion": False, "promotion_portee": "critere_du_scelle",
                "passe_valide": False}
    if not hors_ligne:
        _persister_corpus(run_dir / "corpus", corpus)
    corpus_norm = {ident: normaliser(corps) for ident, corps in corpus.items()}

    # Bras A : la memoire existante, materialisee depuis le commit scelle.
    # Entierement determinee par le document : si la passe en porte deja une
    # copie, elle doit etre identique a l'octet.
    debut = time.perf_counter()
    texte_a, fichiers_a = materialiser_a(racine, protocole)
    temps_a = time.perf_counter() - debut
    chemin_a = run_dir / "arm_A.md"
    if chemin_a.is_file():
        if _lire(chemin_a) != texte_a:
            raise ErreurPilote(
                f"{chemin_a} differe de la surface scellee au commit du document "
                ": ce n'est pas la memoire existante, le bras A n'est pas note")
    else:
        _ecrire(chemin_a, texte_a)

    # Bras B, C, D : notes seulement s'ils ont ete produits depuis le prompt
    # que l'organe rend lui-meme, et apres lui.
    sorties = {"A": texte_a}
    temps = {"A": temps_a}
    prompts = {}
    provenance = {}
    for bras in ("B", "C", "D"):
        chemin_prompt = run_dir / f"prompt_{bras}.md"
        if not chemin_prompt.is_file():
            raise ErreurPilote(
                f"prompt du bras {bras} absent du repertoire de passe : "
                f"{chemin_prompt} ; rendre le prompt scelle (--print-prompt "
                f"{bras}) AVANT de produire le bras")
        attendu = _rendre_prompt(protocole, bras, corpus)
        if _lire(chemin_prompt) != attendu:
            raise ErreurPilote(
                f"{chemin_prompt} differe du prompt scelle que l'organe rend "
                f"depuis le document : le bras {bras} n'est pas note")
        chemin_sortie = run_dir / f"arm_{bras}.md"
        if not chemin_sortie.is_file():
            raise ErreurPilote(
                f"sortie du bras {bras} absente : {chemin_sortie} ; le lanceur "
                "ecrit arm_B.md, arm_C.md et arm_D.md dans le repertoire de passe")
        if chemin_sortie.stat().st_mtime < chemin_prompt.stat().st_mtime:
            raise ErreurPilote(
                f"{chemin_sortie} est anterieur au prompt scelle du repertoire "
                f"de passe : le bras {bras} n'a pas pu etre produit depuis lui")
        sorties[bras] = _lire(chemin_sortie)
        prompts[bras] = {"sha256": _empreinte(attendu)}
        chemin_meta = run_dir / f"arm_{bras}.meta.json"
        # La provenance publiee ne retient que la forme de la requete : une
        # adresse de proxy ou une valeur d'en-tete n'a rien a faire dans un
        # artefact publie. Meme regle que le rendu des sorties, pour que le
        # rapport et le compte rendu portent la meme frontiere.
        provenance[bras] = forme_de_la_requete(
            _lire_json(chemin_meta) if chemin_meta.is_file() else None)

    # Temps des bras B, C, D : mesure par le lanceur (section 7). Seuls les
    # nombres sont retenus ; un fichier absent ou partiel est dit, jamais comble.
    lecture_timings = "absent"
    chemin_timings = run_dir / "timings.json"
    if chemin_timings.is_file():
        bruts = _lire_json(chemin_timings)
        retenus = {bras: valeur for bras, valeur in bruts.items()
                   if bras in ("B", "C", "D") and isinstance(valeur, (int, float))
                   and not isinstance(valeur, bool)}
        temps.update(retenus)
        lecture_timings = ("lu" if len(retenus) == 3
                           else "lu, partiel : " + ", ".join(sorted(retenus)))

    plafond = protocole.plafond_mots
    mesures = {
        bras: mesurer(bras, texte, protocole, corpus_norm, temps.get(bras), plafond)
        for bras, texte in sorties.items()}
    depasseurs = [bras for bras in ("B", "C", "D")
                  if not mesures[bras].dans_le_plafond]

    # Conservation des sources (section 9) : empreinte du cache de la passe a
    # la fin, contre le scelle.
    conservation = []
    for source in protocole.corpus:
        chemin = run_dir / "corpus" / f"{source.ident}.md"
        empreinte_fin = _empreinte(_lire(chemin)) if chemin.is_file() else None
        conservation.append({
            "id": source.ident,
            "sha256_scelle": source.sha256,
            "sha256_apres_passe": empreinte_fin,
            "conserve": empreinte_fin == source.sha256,
        })
    non_conservees = [ligne["id"] for ligne in conservation if not ligne["conserve"]]

    motifs = []
    if depasseurs:
        motifs.append(f"plafond de sortie ({plafond} mots) depasse par le bras "
                      + ", ".join(depasseurs))
    if non_conservees:
        motifs.append("source du corpus modifiee pendant la passe : "
                      + ", ".join(non_conservees))

    gates = _gates(mesures, True, _seuil_g5(protocole))
    return {
        "g0": True,
        "corpus": g0_lignes,
        "plafond_mots": plafond,
        "budget_respecte": not depasseurs,
        "bras": {bras: mesure.vers_dict() for bras, mesure in mesures.items()},
        "bras_a_fichiers": fichiers_a,
        "bras_a_sha256": _empreinte(texte_a),
        "prompts": prompts,
        "provenance": provenance,
        "timings": {
            "lecture": lecture_timings,
            "origine": "A : materialisation git, mesuree par l'organe ; "
                       "B, C, D : lancement du modele, mesure par le lanceur "
                       "(timings.json)"},
        "conservation": conservation,
        "gates": gates,
        "promotion": all(entree["verdict"] == "PASS" for entree in gates.values()),
        # La portee de ce drapeau : il dit que le CRITERE DU SCELLE (section 8)
        # est satisfait. Il ne dit pas que la passe est valide (c'est
        # `passe_valide`) et il ne vaut aucune promotion d'une memoire. Le
        # champ est pose pour qu'un lecteur machine ne lise pas
        # `promotion: true` comme une passe valide.
        "promotion_portee": "critere_du_scelle",
        "predictions": _predictions(mesures),
        "motifs_invalidite": motifs,
        "passe_valide": not motifs,
    }


def _chemin_publie(chemin: pathlib.Path, racine: pathlib.Path) -> str:
    """Chemin d'un fichier publie : relatif a la racine du depot quand il y est.

    Un artefact publie ne doit pas dependre de l'emplacement du depot sur la
    machine qui a produit la passe : hors du depot, le nom seul suffit.
    """
    try:
        return chemin.resolve().relative_to(racine.resolve()).as_posix()
    except ValueError:
        return chemin.name


def _score(run_dir: pathlib.Path, racine: pathlib.Path, protocole: Protocole,
           hors_ligne: bool, en_ligne=None) -> dict:
    """Note la passe et ecrit le rapport dans le repertoire de passe.

    Le temoin de non-ecriture encadre toute la notation. Un refus (corpus
    hors ligne incomplet, prompt absent ou different, bras anterieur a son
    prompt) est ecrit comme tel : rien n'est note, le rapport le dit.
    """
    avant = _instantane(racine, exclu=run_dir)
    commun = {
        "genere_le": dt.datetime.now(dt.timezone.utc).isoformat(),
        "doc": _chemin_publie(protocole.chemin, racine),
        "doc_sha256": _empreinte(_lire(protocole.chemin)),
    }

    def clore(charge: dict) -> dict:
        temoin = _temoignage(avant, _instantane(racine, exclu=run_dir))
        motifs = list(charge.get("motifs_invalidite", []))
        if not temoin["conforme"]:
            motifs.append("ecriture constatee hors du repertoire de passe")
        charge.update(commun)
        charge["motifs_invalidite"] = motifs
        charge["temoin_non_ecriture"] = temoin
        charge["passe_valide"] = bool(charge.get("passe_valide")) and not motifs
        # Le rapport nomme sa propre sortie : le nom est decide, ecrit dans la
        # charge, puis seulement la charge est serialisee. Le fichier sur
        # disque porte ainsi la meme cle que le dict en memoire.
        charge["ecrit_dans"] = _nom_rapport(run_dir, charge)
        _ecrire_rapport(run_dir, charge)
        return charge

    try:
        return clore(_noter(run_dir, racine, protocole, hors_ligne, en_ligne))
    except ErreurPilote as exc:
        return clore({"g0": False, "corpus": [], "refus": str(exc),
                      "motifs_invalidite": ["refus de notation : " + str(exc)],
                      "bras": None, "gates": None, "promotion": False,
                      "promotion_portee": "critere_du_scelle",
                      "passe_valide": False})


def _nom_rapport(run_dir: pathlib.Path, charge: dict) -> str:
    """Nom du fichier de rapport de cette charge. Un refus ou une passe
    invalide n'ecrase jamais un rapport note qui le precede : il va dans un
    fichier date, le rapport note reste la trace de la mesure."""
    chemin = run_dir / "report.json"
    if charge.get("bras") is None and chemin.is_file():
        try:
            precedente = json.loads(_lire(chemin))
        except ValueError:
            precedente = None
        if isinstance(precedente, dict) and precedente.get("bras") is not None:
            horodatage = dt.datetime.now(dt.timezone.utc).strftime("%Y%m%dT%H%M%SZ")
            return f"rapport_non_note_{horodatage}.json"
    return chemin.name


def _ecrire_rapport(run_dir: pathlib.Path, charge: dict) -> pathlib.Path:
    """Ecrit le rapport au nom qu'il porte lui-meme, et rend son chemin."""
    chemin = run_dir / charge["ecrit_dans"]
    _ecrire(chemin, json.dumps(charge, ensure_ascii=False, indent=2) + "\n")
    return chemin


def _afficher_rapport(rapport: dict) -> None:
    print("=== PILOTE MEMOIRE (PT-16 volet B) ===")
    print(f"doc      : {rapport['doc']}")
    conformes = sum(1 for ligne in rapport["corpus"] if ligne["conforme"])
    print(f"corpus   : {conformes}/{len(rapport['corpus'])} conformes "
          f"(G0 = {'OK' if rapport['g0'] else 'ECHEC'})")
    if rapport.get("cause"):
        print(f"cause    : {rapport['cause']}")
    if rapport.get("bras") is None:
        for motif in rapport["motifs_invalidite"]:
            print(f"invalide : {motif}")
        print("passe valide : NON (rien n'a ete note)")
        return
    print(f"plafond  : {rapport['plafond_mots']} mots "
          f"({'respecte' if rapport['budget_respecte'] else 'DEPASSE'})")
    print("")
    print(f"{'bras':<5} {'correctes':>9} {'rappel':>8} {'pertes':>7} "
          f"{'trac.':>7} {'faux_pos':>9} {'etats_date':>11} {'mots':>8} {'s':>8}")
    for bras in ("A", "B", "C", "D"):
        mesure = rapport["bras"].get(bras)
        if mesure is None:
            continue
        temps = mesure["temps_s"]
        duree = "-" if temps is None else f"{temps:.1f}"
        depasse = "" if mesure["dans_le_plafond"] is not False else " (DEPASSE)"
        print(f"{bras:<5} {mesure['correctes']:>9} "
              f"{mesure['rappel_contraintes']:>8.3f} "
              f"{len(mesure['pertes']):>7} "
              f"{mesure['tracabilite']:>7.3f} "
              f"{mesure['faux_positifs']:>9} "
              f"{mesure['etats_dates_portes']:>11} "
              f"{mesure['cout_mots']:>8}{depasse:<10} {duree:>8}")
    print("")
    for gate, entree in rapport["gates"].items():
        print(f"{gate} : {entree['verdict']} - {entree['detail']}")
        if entree.get("mesure"):
            brut = ", ".join(f"{nom}={valeur}"
                             for nom, valeur in entree["mesure"].items())
            print(f"       mesure : {brut}")
    print("")
    for nom, valeur in rapport["predictions"].items():
        print(f"prediction {nom} : {'verifiee' if valeur else 'infirmee'}")
    print("")
    conservees = sum(1 for ligne in rapport["conservation"] if ligne["conserve"])
    print(f"conservation des sources : {conservees}/{len(rapport['conservation'])} "
          f"{'OK' if conservees == len(rapport['conservation']) else 'ECHEC'}")
    temoin = rapport["temoin_non_ecriture"]
    print(f"temoin de non-ecriture : "
          f"{'CONFORME' if temoin['conforme'] else 'DEVIANT'} "
          f"({len(temoin['fichiers_modifies'])} fichier(s) change(s), "
          f"{len(temoin['indetermines'])} indetermine(s), "
          f"{temoin['surveilles']} surveille(s) : "
          f"{temoin['surveilles_par_statut']} par le statut git, "
          f"{temoin['surveilles_par_empreinte']} par empreinte)")
    for nom in temoin["fichiers_modifies"][:20]:
        print(f"  change : {nom}")
    for motif in rapport["motifs_invalidite"]:
        print(f"invalide : {motif}")
    print(f"promotion : {'OUI' if rapport['promotion'] else 'NON'}")
    print(f"passe valide : {'OUI' if rapport['passe_valide'] else 'NON'}")


def _mode_self_check(protocole: Protocole) -> int:
    conforme, problemes = _self_check(protocole)
    print(f"document scelle : {protocole.chemin}")
    print(f"corpus={len(protocole.corpus)} taches={len(protocole.taches)} "
          f"items={len(protocole.items)} gates={len(protocole.gates)} "
          f"metriques={len(protocole.metriques)}")
    print(f"taches d'etats dates : {', '.join(protocole.ids_taches_etats_dates)}")
    print(f"plafond de sortie : {protocole.plafond_mots} mots ; seuil G5 : "
          f"{_seuil_g5(protocole)}")
    for probleme in problemes:
        print(f"PROBLEME : {probleme}")
    print("SELF-CHECK : " + ("OK" if conforme else "ECHEC"))
    return 0 if conforme else 1


def _corpus_verifie(protocole: Protocole, run_dir: pathlib.Path,
                    hors_ligne: bool) -> tuple[dict, bool]:
    """Corpus de la passe et verdict G0 ; n'ecrit le cache que si G0 passe."""
    corpus = _charger_corpus(protocole, run_dir, hors_ligne)
    lignes = _verifier_g0(protocole, corpus)
    for ligne in lignes:
        verdict = "OK" if ligne["conforme"] else "DIVERGENT"
        print(f"{ligne['id']} : {verdict} "
              f"(octets {ligne['octets_mesures']}/{ligne['octets_scelles']}, "
              f"sha {ligne['sha256_mesure'][:16]}/{ligne['sha256_scelle'][:16]})")
    if all(ligne["conforme"] for ligne in lignes):
        if not hors_ligne:
            _persister_corpus(run_dir / "corpus", corpus)
        print("G0 : OK")
        return corpus, True
    _persister_corpus(run_dir / "corpus_derive", corpus)
    print("G0 : ECHEC - le corpus derive ; copie conservee dans corpus_derive/")
    return corpus, False


def _mode_check(protocole: Protocole, run_dir: pathlib.Path, hors_ligne: bool) -> int:
    _, g0_ok = _corpus_verifie(protocole, run_dir, hors_ligne)
    if not g0_ok:
        return 1
    absents = _ancrages_irresolus(protocole, _charger_corpus(protocole, run_dir, True))
    total = (sum(len(tache.ancrages) for tache in protocole.taches)
             + len(protocole.items))
    for absent in absents:
        print(f"ANCRAGE ABSENT DE SA SOURCE : {absent['id']} [{absent['source']}] "
              f"{absent['ancrage']}")
    print(f"ancrages : {total - len(absents)}/{total} resolus dans leur source ; "
          f"plafond de sortie : {protocole.plafond_mots} mots")
    return 1 if absents else 0


def _mode_print_prompt(protocole: Protocole, run_dir: pathlib.Path,
                       hors_ligne: bool, bras: str) -> int:
    corpus, g0_ok = _corpus_verifie(protocole, run_dir, hors_ligne)
    if not g0_ok:
        return 1
    rendu = _rendre_prompt(protocole, bras, corpus)
    chemin = run_dir / f"prompt_{bras}.md"
    _ecrire_si_change(chemin, rendu)
    print(f"prompt {bras} : {chemin} "
          f"(sha256 {_empreinte(rendu)[:16]}, {len(rendu.split())} mots)")
    return 0


def main(argv=None) -> int:
    analyseur = argparse.ArgumentParser(
        description="Pilote de consolidation reversible des memoires (PT-16 volet B)")
    analyseur.add_argument("--doc", default=str(DOC_PAR_DEFAUT),
                           help="document scelle (source unique de verite)")
    analyseur.add_argument("--repo-root", default=str(RACINE),
                           help="racine du depot (lecture git du bras A, temoin)")
    analyseur.add_argument("--run-dir", default=None,
                           help="repertoire de passe (seul lieu d'ecriture)")
    analyseur.add_argument("--self-check", action="store_true",
                           help="verifie la coherence du document scelle")
    analyseur.add_argument("--check", action="store_true",
                           help="telecharge le corpus, verifie G0 et les ancrages")
    analyseur.add_argument("--print-prompt", choices=("B", "C", "D"), default=None,
                           help="ecrit le prompt scelle du bras demande dans la passe")
    analyseur.add_argument("--score", action="store_true",
                           help="note les quatre bras et tranche les gates")
    analyseur.add_argument("--offline", action="store_true",
                           help="lit le corpus dans le cache de la passe, sans reseau")
    args = analyseur.parse_args(argv)

    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except (AttributeError, ValueError, OSError):
        pass

    racine = pathlib.Path(args.repo_root).resolve()
    try:
        protocole = lire_protocole(pathlib.Path(args.doc).resolve())
        run_dir = pathlib.Path(args.run_dir).resolve() if args.run_dir else None

        if args.self_check:
            return _mode_self_check(protocole)
        if run_dir is None:
            print("un repertoire de passe est requis (--run-dir) : l'organe "
                  "n'ecrit nulle part ailleurs", file=sys.stderr)
            return 2
        run_dir.mkdir(parents=True, exist_ok=True)

        if args.check:
            return _mode_check(protocole, run_dir, args.offline)
        if args.print_prompt:
            return _mode_print_prompt(protocole, run_dir, args.offline,
                                      args.print_prompt)
        if args.score:
            rapport = _score(run_dir, racine, protocole, args.offline)
            _afficher_rapport(rapport)
            print(f"rapport  : {run_dir / rapport['ecrit_dans']}")
            if rapport.get("refus"):
                return 2
            if not rapport["g0"]:
                return 1
            return 0 if rapport["passe_valide"] else 3
    except ErreurPilote as exc:
        print(f"ERREUR : {exc}", file=sys.stderr)
        return 2

    analyseur.print_help()
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
