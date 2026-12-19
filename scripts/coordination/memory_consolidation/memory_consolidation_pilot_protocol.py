"""Couche protocole du pilote de consolidation PT-16 volet B.

Scindee de `memory_consolidation_pilot.py` par #29154 (refactor structurel
pur : meme code, decoupe en trois modules ; le pilote reste la facade).
Porte les primitives de normalisation, les dataclasses du protocole scelle,
la lecture du document, le corpus public, la gate G0, et les helpers
d'ecriture de fichiers. Ne contient aucun seuil et ne concoit rien : la
source unique de verite reste le document scelle (cf le pilote)."""

from __future__ import annotations

import dataclasses
import hashlib
import json
import pathlib
import re
import subprocess
import unicodedata

RACINE = pathlib.Path(__file__).resolve().parent.parent.parent.parent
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

