#!/usr/bin/env python3
"""Le pli 1 de l'Origami : la procedure REJOUABLE (#32605, #32606).

Le protocole de selection v1 est fige par le parent (#32605) ; l'echantillon
est fige par l'enfant (#32606). Ce module rend la procedure **rejouable** :
a partir d'un echatillon fige et d'un jeu de faits (PR liees, etat de fusion,
marqueurs du fil), il rend pour chaque dossier une **classe** parmi

    occurrence | PR liee | fusion | decision sans code | doublon | abandon | inconnu

avec la preuve qui la motive et l'incertitude qui reste.

Trois regles du protocole sont codees ici, pas laissees au jugement :

1. **Un defaut d'appariement ne vaut jamais absence de livraison.** Un
   dossier dont les PR liees n'ont pas pu etre appairees est `inconnu`, pas
   `non livre` : le classement mesure ce qui est etabli, pas ce qui manque.
2. **Une observation sans changement coute zero nouvelle analyse de fond.**
   La classe `inconnu` porte la raison : la relecture n'a rien ajoute.
3. **La famille reelle se verifie independamment du resultat.** La colonne
   lexicale de l'echantillon est une **strate provisoire** : l'ecart avec la
   famille deduite du titre (les cinq motifs du parent, dans l'ordre) est
   **publie** comme erreur de classement, jamais corrige en silence.

L'echantillon fige est celui de #32606 (capture JSON v1, SHA-256
`661fddd4e31265057f0909bc430b5c02d977bc1e539ff70ff29eb05b95b5a958`) :
**62 dossiers** -- 50 clos et 12 ouverts a la capture -- en cinq familles.
"""

from __future__ import annotations

import json
import re
import subprocess
from dataclasses import dataclass, field
from pathlib import Path

#: Le depot observe.
REPO = "jsboige/CoursIA"

#: L'empreinte de la capture figee de l'echantillon (#32606).
EMPREINTE_CAPTURE = "661fddd4e31265057f0909bc430b5c02d977bc1e539ff70ff29eb05b95b5a958"

#: Les cinq motifs du parent (#32605), **dans l'ordre** : la premiere
#: expression qui correspond gagne.
MOTIFS: tuple[tuple[str, str], ...] = (
    ("Portages", r"rust|jumeau|portage|parite|twin"),
    ("Gouvernance", r"\bci\b|harnais|guard|workflow|ratchet|coordination|lane|"
                    r"picker|preflight|garde|outillage|script"),
    ("Consolidation", r"consolid|renomm|deplac|migration|restruct|doublon|redress|"
                      r"reorganis|reclasse|navigation|scission|decoup"),
    ("Recherche", r"lean|preuve|theoreme|prover|ict|experience|recherche|backtest|"
                  r"ablation|benchmark"),
    ("Creation", r"creat|nouveau|nouvelle|ajout|accretion|capstone|extension|"
                 r"enrich|conception"),
)

#: L'echantillon fige de #32606 : famille -> (clos, ouverts a la capture).
ECHANTILLON: dict[str, tuple[tuple[int, ...], tuple[int, ...]]] = {
    "Portages": ((13616, 12353, 14004, 22334, 21972, 20228, 29982, 30803,
                  28892, 30878), (22267, 31084)),
    "Gouvernance": ((13965, 13870, 14513, 21279, 21318, 22305, 30378, 29743,
                     29929, 30653), (14623, 22297, 30384)),
    "Consolidation": ((14663, 12375, 13757, 21267, 22212, 29411, 29409, 29922,
                       29399, 13747), (14407, 30725)),
    "Recherche": ((14191, 14503, 13735, 21855, 19653, 21854, 27165, 27604,
                   30431, 25006), (14318, 30948)),
    "Creation": ((13934, 13770, 14957, 20238, 21759, 20725, 28958, 30213,
                  30077, 30520), (14525, 21490, 30148)),
}

#: Les classes du protocole, dans l'ordre de decision.
CLASSES = (
    "abandon",
    "doublon",
    "fusion",
    "PR liee",
    "decision sans code",
    "occurrence",
    "inconnu",
)

#: Les marqueurs de fil qui attestent d'une decision explicite.
_MARQUEUR_DOUBLON = re.compile(r"\b(?:doublon|duplicat(?:e|ion)?)\b", re.IGNORECASE)
_MARQUEUR_ABANDON = re.compile(r"\b(?:abandon(?:ne|e|nee)?|laisse\s+tomber|"
                                r"sans\s+suite)\b", re.IGNORECASE)
#: `dropped` est un abandon, en toute casse ; `drop` seul ne l'est qu'en
#: minuscule -- `Drop` est le destructeur de Rust (mesure : le corps de
#: #14004 parlait du « Drop » de `FFIGCHandle`, et le dossier passe de
#: `fusion` a `abandon` sur ce seul mot).
_MARQUEUR_DROP = re.compile(r"\bdropped\b", re.IGNORECASE)
_MARQUEUR_DROP_MINUSCULE = re.compile(r"\bdrop\b")
_MARQUEUR_DECISION = re.compile(r"\b(?:decision|verdict|dossier|note\s+de\s+lecture|"
                                 r"publication|redress)\b", re.IGNORECASE)

#: La negation qui **annule** un marqueur : « aucun doublon de section »,
#: « pas de doublon », « sans doublon ». Sans cette garde, le mot suffit :
#: un compte rendu qui dit « aucun doublon » serait classe comme un doublon
#: -- mesure sur le pilote #13934 (le fil y dit « aucun doublon de section »).
_NEGATION_RE = re.compile(
    r"(?:aucun(?:e)?|pas\s+(?:de|d')|sans|zero|ni\s+\w+\s+ni)\W{0,12}$",
    re.IGNORECASE)

#: Le dossier est **remplace** par un autre : le travail y continue.
_REMPLACE_PAR_RE = re.compile(
    r"\b(?:remplac[ée]\s+par|repris\s+(?:par|dans)|repris\s+dans|"
    r"poursuivi\s+(?:dans|par)|continu[ée]\s+dans)\s+#(\d+)\b",
    re.IGNORECASE)

#: Le dossier **remplace** un autre : c'est lui qui porte la suite.
_REMPLACE_RE = re.compile(
    r"\b(?:remplace|succ[èe]de\s+à|reprend)\s+(?:le\s+dossier\s+)?#(\d+)\b"
    r"|\bsuite\s+de\s+#(\d+)\b",
    re.IGNORECASE)

#: L'echeance annoncee : une date, pas une formule.
_ECHEANCE_RE = re.compile(
    r"(?:[ée]ch[ée]ance(?:s)?|deadline|date\s+limite)[^\n]{0,80}?"
    r"(\d{4}-\d{2}-\d{2}|\d{2}/\d{2}/\d{4})", re.IGNORECASE)


def _marqueurs_du_corps(corps: str) -> list[str]:
    """Les marqueurs **non nieges** d'un corps de commentaire.

    Un marqueur niege ("aucun doublon de section") n'atteste d'aucune
    decision : le dossier n'est pas un doublon, il dit qu'il n'y en a pas.
    """
    trouves: list[str] = []
    for nom, motif in (("doublon", _MARQUEUR_DOUBLON), ("abandon", _MARQUEUR_ABANDON),
                        ("abandon", _MARQUEUR_DROP),
                        ("abandon", _MARQUEUR_DROP_MINUSCULE),
                        ("decision", _MARQUEUR_DECISION)):
        for correspondance in motif.finditer(corps):
            avant = corps[max(0, correspondance.start() - 40):correspondance.start()]
            if _NEGATION_RE.search(avant):
                continue
            if nom not in trouves:
                trouves.append(nom)
            break
    return trouves


def _numeros(motif: re.Pattern, texte: str) -> list[int]:
    """Les numeros d'issues cites par un motif, sans doublon, dans l'ordre."""
    trouves: list[int] = []
    for correspondance in motif.finditer(texte):
        for groupe in correspondance.groups():
            if not groupe:
                continue
            numero = int(groupe)
            if numero not in trouves:
                trouves.append(numero)
    return trouves


def _echeance_de(texte: str) -> str:
    """La date d'echeance annoncee, en ISO ; '' si le texte n'en porte pas."""
    correspondance = _ECHEANCE_RE.search(texte)
    if not correspondance:
        return ""
    brut = correspondance.group(1)
    if "/" in brut:
        jour, mois, annee = brut.split("/")
        return f"{annee}-{mois}-{jour}"
    return brut


@dataclass
class Faits:
    """Ce qui est **etabli** sur un dossier, sans interpretation.

    Les faits sont collectes (reseau) puis classes (pur) : la separation
    permet de rejouer le classement sur des faits deja collectes, et de
    tester le classement sans reseau.
    """

    numero: int
    famille: str
    titre: str = ""
    etat: str = "inconnu"
    cloture: str = "inconnu"  # commit | pr | manuel | inconnu
    cloture_par_pr: int | None = None
    prs: list[dict] = field(default_factory=list)
    marqueurs: list[str] = field(default_factory=list)
    defaut_appariement: str = ""
    #: Les titres anterieurs du dossier : un renommage ne cree pas un ecart.
    titres: list[str] = field(default_factory=list)
    #: Les dossiers qui remplacent celui-ci (le travail y continue).
    remplace_par: list[int] = field(default_factory=list)
    #: Les dossiers que celui-ci remplace.
    remplace: list[int] = field(default_factory=list)
    #: Les faits minimaux des remplacants (livraison etablie ou non).
    remplacements: list[dict] = field(default_factory=list)
    #: L'echeance annoncee, en ISO ; '' si aucune.
    echeance: str = ""
    #: Les lectures qui ont echoue : une source incomplete ne prouve rien.
    sources_incompletes: list[str] = field(default_factory=list)

    @property
    def nombre_lignes(self) -> int:
        return len(self.prs)

    def vers_json(self) -> dict:
        """Les faits, serialisables : la chaine de preuves rejouable."""
        return {
            "numero": self.numero,
            "famille": self.famille,
            "titre": self.titre,
            "etat": self.etat,
            "cloture": self.cloture,
            "cloture_par_pr": self.cloture_par_pr,
            "prs": self.prs,
            "marqueurs": self.marqueurs,
            "defaut_appariement": self.defaut_appariement,
            "titres": self.titres,
            "remplace_par": self.remplace_par,
            "remplace": self.remplace,
            "remplacements": self.remplacements,
            "echeance": self.echeance,
            "sources_incompletes": self.sources_incompletes,
        }

    @classmethod
    def depuis_json(cls, brut: dict) -> "Faits":
        """Les faits relus d'une chaine de preuves."""
        return cls(
            numero=int(brut["numero"]),
            famille=brut["famille"],
            titre=brut.get("titre", ""),
            etat=brut.get("etat", "inconnu"),
            cloture=brut.get("cloture", "inconnu"),
            cloture_par_pr=brut.get("cloture_par_pr"),
            prs=list(brut.get("prs", [])),
            marqueurs=list(brut.get("marqueurs", [])),
            defaut_appariement=brut.get("defaut_appariement", ""),
            titres=list(brut.get("titres", [])),
            remplace_par=list(brut.get("remplace_par", [])),
            remplace=list(brut.get("remplace", [])),
            remplacements=list(brut.get("remplacements", [])),
            echeance=brut.get("echeance", ""),
            sources_incompletes=list(brut.get("sources_incompletes", [])),
        )


def famille_du_titre(titre: str) -> str | None:
    """La famille deduite du titre, par les cinq motifs du parent, dans l'ordre.

    Le titre est mis en minuscules et sans accents, comme le protocole
    l'exige. Aucun motif ne correspond -> ``None`` (hors motif, compte a part).
    """
    plat = _sans_accents(titre.lower())
    for nom, motif in MOTIFS:
        if re.search(motif, plat):
            return nom
    return None


def _sans_accents(texte: str) -> str:
    """Le texte sans accents (le protocole trie sur cette forme)."""
    import unicodedata

    decompose = unicodedata.normalize("NFD", texte)
    return "".join(c for c in decompose if not unicodedata.combining(c))


def _classer(faits: Faits) -> dict:
    """Le classement pur d'un dossier, sans les incertitudes communes.

    L'ordre de decision est fixe : un **remplacement livre** l'emporte (le
    travail a continue ailleurs) ; puis une **decision explicite** du fil
    (abandon, doublon) ; vient ensuite la **fusion** d'une PR liee ; puis
    la simple **PR liee** ; puis une **decision sans code** ; puis une
    **occurrence** (le dossier existe et vit) ; enfin `inconnu`, qui porte
    la raison de l'ignorance.
    """
    preuves: list[str] = []
    incertitude: list[str] = []

    livres = [r for r in faits.remplacements if r.get("prs")]
    if livres and not any(pr.get("fusionnee") for pr in faits.prs):
        for remplacement in livres:
            numeros = ", ".join(f"PR #{pr['numero']}" for pr in remplacement["prs"])
            preuves.append(
                f"remplace par #{remplacement['numero']}, ou la livraison est "
                f"etablie ({numeros})")
        if "abandon" in faits.marqueurs:
            incertitude.append(
                "le fil porte un marqueur d'abandon alors que le remplacant "
                "livre : les deux lectures ne concordent pas")
        return {"classe": "decision sans code", "preuves": preuves,
                "incertitude": incertitude}
    if faits.remplace_par and not livres:
        incertitude.append(
            "remplace par #" + ", #".join(str(n) for n in faits.remplace_par)
            + " sans livraison etablie")

    if "abandon" in faits.marqueurs:
        preuves.append("marqueur d'abandon dans le fil")
        return {"classe": "abandon", "preuves": preuves, "incertitude": incertitude}
    if "doublon" in faits.marqueurs:
        preuves.append("marqueur de doublon dans le fil")
        return {"classe": "doublon", "preuves": preuves, "incertitude": incertitude}

    liees = [pr for pr in faits.prs if pr.get("fusionnee")]
    if liees:
        for pr in liees:
            mention = "fusionnee et cloturante" if pr.get("ferme") else \
                "fusionnee, cloture administrative"
            preuves.append(f"PR #{pr['numero']} {mention} ({pr.get('fusion_le', 'inconnu')})")
        return {"classe": "fusion", "preuves": preuves, "incertitude": incertitude}

    if faits.prs:
        for pr in faits.prs:
            preuves.append(f"PR #{pr['numero']} liee, non fusionnee")
        if faits.defaut_appariement:
            incertitude.append(faits.defaut_appariement)
        return {"classe": "PR liee", "preuves": preuves, "incertitude": incertitude}

    if faits.marqueurs:
        preuves.append("marqueur de decision dans le fil, sans PR liee")
        return {"classe": "decision sans code", "preuves": preuves,
                "incertitude": incertitude}

    if faits.etat == "open":
        preuves.append("dossier encore ouvert a la capture")
        return {"classe": "occurrence", "preuves": preuves, "incertitude": incertitude}

    if faits.cloture in ("commit", "pr", "manuel"):
        preuves.append(f"dossier clos ({faits.cloture}) sans PR liee ni marqueur")
        incertitude.append("aucun element de livraison n'est etabli")
        return {"classe": "decision sans code", "preuves": preuves,
                "incertitude": incertitude}

    incertitude.append(faits.defaut_appariement or "aucun fait collecte")
    return {"classe": "inconnu", "preuves": preuves, "incertitude": incertitude}


def classer(faits: Faits, maintenant: str | None = None) -> dict:
    """La classe d'un dossier, avec sa preuve et son incertitude.

    Deux incertitudes sont **communes** a tous les dossiers et s'ajoutent au
    classement : une **source incomplete** (une lecture a echoue : l'absence
    de livraison n'est pas etablie) et une **echeance depassee** (le dossier
    est encore ouvert et sa date limite est passer).
    """
    verdict = _classer(faits)
    incertitude = list(verdict["incertitude"])
    if faits.sources_incompletes:
        incertitude.append(
            "source incomplete (" + ", ".join(faits.sources_incompletes)
            + ") : l'absence de livraison n'est pas etablie")
    if (maintenant and faits.echeance and faits.etat == "open"
            and faits.echeance < maintenant):
        incertitude.append(
            f"echeance annoncee ({faits.echeance}) depassee, dossier encore ouvert")
    verdict["incertitude"] = incertitude
    return verdict


def ecart_famille(faits: Faits) -> dict:
    """L'ecart entre la strate lexicale figee et la famille du titre.

    La colonne lexicale de l'echantillon est **provisoire** : l'ecart est
    publie, jamais corrige en silence. Un dossier **renomme** est compare
    par son titre **d'origine** : un renommage n'est pas un ecart de
    famille, c'est un changement de titre.
    """
    titres = list(faits.titres)
    if faits.titre:
        titres.append(faits.titre)
    deduites = [famille_du_titre(titre) if titre else None for titre in titres]
    deduite = deduites[-1] if deduites else None
    reference = deduites[0] if faits.titres else deduite
    return {
        "strate": faits.famille,
        "deduite": deduite,
        "reference": reference,
        "ecart": reference is not None and reference != faits.famille,
        "renomme": bool(faits.titres),
        "familles_historique": deduites,
    }


_FERME_RE = re.compile(r"\b(?:close[sd]?|fix(?:e[sd])?|resolve[sd]?)\s*:?\s+#(\d+)\b",
                       re.IGNORECASE)


def _ferme_le_dossier(detail: dict, numero: int) -> bool:
    """La PR ferme-t-elle ce dossier ?

    Le lien de fermeture est **canonique** : `Closes #N`, `Fixes #N`,
    `Resolves #N`. Une simple mention (`#N`) ne cloture rien -- c'est la
    meme grammaire que celle du code de production.
    """
    texte = "\n".join([detail.get("title") or "", detail.get("body") or ""])
    return str(numero) in {m for m in _FERME_RE.findall(texte)}


def _gh(*args: str) -> list[dict]:
    """Un appel `gh api` -- REST, quota separe du GraphQL."""
    sortie = subprocess.run(
        ["gh", "api", *args], capture_output=True, text=True,
        encoding="utf-8", check=True, timeout=120,
    ).stdout
    donnees = json.loads(sortie or "[]")
    return donnees if isinstance(donnees, list) else [donnees]


def collecter(numero: int, famille: str, repo: str = REPO,
              _profondeur: int = 0) -> Faits:
    """Les faits d'un dossier, lus sur GitHub.

    La lecture est **bornee** : l'issue, son **fil** (les commentaires) et
    son **chronologie** (les evenements, dont les PR liees). Aucune
    notification, aucun commentaire n'est ecrit.

    Une lecture qui echoue ne fait pas tomber la collecte : elle est notee
    dans `sources_incompletes` -- une source incomplete ne vaut jamais
    absence de livraison.
    """
    issue: list[dict] = []
    commentaires: list[dict] = []
    evenements: list[dict] = []
    sources_incompletes: list[str] = []
    for cle, cible in (("issue", f"repos/{repo}/issues/{numero}"),
                       ("fil", f"repos/{repo}/issues/{numero}/comments?per_page=100"),
                       ("chronologie",
                        f"repos/{repo}/issues/{numero}/timeline?per_page=100")):
        try:
            lus = _gh(cible)
        except Exception:  # noqa: BLE001 - une source incomplete ne prouve rien
            sources_incompletes.append(cle)
            continue
        if cle == "issue":
            issue = lus
        elif cle == "fil":
            commentaires = lus
        else:
            evenements = lus

    entete = issue[0] if issue else {}
    faits = Faits(
        numero=numero,
        famille=famille,
        titre=entete.get("title", ""),
        etat=entete.get("state", "inconnu"),
        sources_incompletes=sources_incompletes,
    )

    # 1. la cloture : par une PR, par un commit, ou a la main. Et les
    #    renommages : le titre d'origine fait foi pour la famille.
    for evenement in evenements:
        kind = evenement.get("event")
        if kind == "closed":
            source = (evenement.get("source") or {}).get("issue") or {}
            if source.get("pull_request"):
                faits.cloture = "pr"
                faits.cloture_par_pr = source.get("number")
            elif evenement.get("commit_id"):
                faits.cloture = "commit"
            else:
                faits.cloture = "manuel"
        elif kind == "reopened":
            faits.cloture = "inconnu"
        elif kind == "renamed":
            rename = evenement.get("rename") or {}
            precedent = rename.get("from") or ""
            nouveau = rename.get("to") or ""
            if precedent and precedent not in faits.titres:
                faits.titres.append(precedent)
            if nouveau and nouveau != faits.titre:
                faits.titres.append(nouveau)

    # 2. les PR liees : les evenements `cross-referenced` dont la source est
    #    une PR. Le numero est celui de la source ; le champ `pull_request`
    #    ne porte que des URL.
    vus: set[int] = set()
    for evenement in evenements:
        if evenement.get("event") != "cross-referenced":
            continue
        source = (evenement.get("source") or {}).get("issue") or {}
        if not source.get("pull_request"):
            continue
        numero_pr = source.get("number")
        if not numero_pr or numero_pr in vus:
            continue
        vus.add(numero_pr)
        fusionnee = False
        fusion_le = "inconnu"
        ferme = False
        try:
            detail = _gh(f"repos/{repo}/pulls/{numero_pr}")[0]
            fusionnee = bool(detail.get("merged_at"))
            fusion_le = detail.get("merged_at") or ""
            ferme = _ferme_le_dossier(detail, numero)
        except Exception:  # noqa: BLE001 - un defaut d'appariement ne vaut rien
            faits.defaut_appariement = (
                f"PR #{numero_pr} lue sans reponse : appariement incertain"
            )
        # La PR qui a **cloture** le dossier l'a cloture, meme si son corps ne
        # porte plus de lien canonique : une PR sans commentaire qui ferme
        # l'issue est une PR **cloturante**, pas une cloture administrative.
        if numero_pr == faits.cloture_par_pr:
            ferme = True
        faits.prs.append({"numero": numero_pr, "fusionnee": fusionnee,
                           "fusion_le": fusion_le, "liee_par": "cross-referenced",
                           "ferme": ferme})

    # 3. le fil : les marqueurs, les remplacements, l'echeance.
    corps_issue = entete.get("body") or ""
    textes = [corps_issue] + [(commentaire.get("body") or "")
                              for commentaire in commentaires]
    for texte in textes:
        for marqueur in _marqueurs_du_corps(texte):
            if marqueur not in faits.marqueurs:
                faits.marqueurs.append(marqueur)
        for numero_remplace in _numeros(_REMPLACE_PAR_RE, texte):
            if numero_remplace not in faits.remplace_par:
                faits.remplace_par.append(numero_remplace)
        for numero_remplace in _numeros(_REMPLACE_RE, texte):
            if numero_remplace not in faits.remplace:
                faits.remplace.append(numero_remplace)
        if not faits.echeance:
            faits.echeance = _echeance_de(texte)

    # 4. les remplacants : le dossier est suivi jusqu'a la livraison de
    #    celui qui le reprend. La profondeur est bornee a un cran.
    if _profondeur == 0:
        for numero_successeur in faits.remplace_par:
            faits.remplacements.append(_fait_successeur(numero_successeur, repo))
    return faits


def _fait_successeur(numero: int, repo: str) -> dict:
    """Les faits minimaux du dossier qui remplace un autre.

    Seul ce qui dit si la livraison existe y est garde : le classement du
    remplacant ne vaut pas pour le remplace.
    """
    try:
        faits = collecter(numero, "", repo, _profondeur=1)
    except Exception:  # noqa: BLE001 - un remplacant illisible ne livre rien
        return {"numero": numero, "prs": [], "lecture": "incomplete"}
    return {
        "numero": numero,
        "titre": faits.titre,
        "etat": faits.etat,
        "cloture": faits.cloture,
        "prs": faits.prs,
        "lecture": "incomplete" if faits.sources_incompletes else "complete",
    }


def dossiers(pilotes: bool = False) -> list[tuple[int, str]]:
    """La liste des dossiers de l'echantillon fige, dans l'ordre des familles.

    `pilotes=True` ne garde que le **premier numero de chaque ligne** : le
    protocole demande de demontrer la methode sur les pilotes avant
    d'etendre aux 62 dossiers.
    """
    liste: list[tuple[int, str]] = []
    for famille, (clos, ouverts) in ECHANTILLON.items():
        if pilotes:
            liste.append((clos[0], famille))
            continue
        for numero in clos:
            liste.append((numero, famille))
        for numero in ouverts:
            liste.append((numero, famille))
    return liste


def charger_cache(path: Path) -> dict[int, dict]:
    """La chaine de preuves relue d'un cache (les faits deja collectes)."""
    if not path.exists():
        return {}
    brut = json.loads(path.read_text(encoding="utf-8"))
    return {int(numero): faits for numero, faits in (brut.get("faits") or {}).items()}


def ecrire_cache(path: Path, faits: dict[int, "Faits"]) -> None:
    """Ecrit la chaine de preuves : ce que l'audit a reellement observe."""
    path.parent.mkdir(parents=True, exist_ok=True)
    brut = {
        "empreinte_capture": EMPREINTE_CAPTURE,
        "faits": {str(numero): fait.vers_json() for numero, fait in faits.items()},
    }
    path.write_text(json.dumps(brut, ensure_ascii=False, indent=2, sort_keys=True) + "\n",
                    encoding="utf-8")


def limites(resultats: list[dict]) -> list[str]:
    """Ce que la procedure **n'etablit pas**, ecrit.

    Le protocole l'exige : les limites sont rendues avec les effectifs, pas
    laissees implicites. Chaque limite est une phrase qui dit ce qui
    manque -- pas une excuse.
    """
    listed = []
    if any(r["classe"] == "fusion" for r in resultats):
        listed.append(
            "La classe `fusion` dit qu'une PR liee a ete fusionnee ; elle ne dit "
            "pas que le dossier etait le bon objet de cette PR (verification de "
            "fond, lecture humaine)."
        )
    if any(r["ecart_famille"]["ecart"] for r in resultats):
        listed.append(
            "Un ecart de famille est mesure entre la strate lexicale figee et le "
            "motif du parent ; il ne dit pas laquelle des deux est la vraie famille."
        )
    if any(r["incertitude"] for r in resultats):
        listed.append(
            "Les dossiers en `inconnu` portent leur raison : l'appariement n'a pas "
            "pu etre etabli, ce qui n'est pas une absence de livraison."
        )
    if any(r.get("titres") for r in resultats):
        listed.append(
            "Un dossier renomme est compare a la strate figee par son titre "
            "**d'origine** : le renommage n'est pas un ecart de famille."
        )
    if any(r.get("remplace_par") for r in resultats):
        listed.append(
            "Un dossier remplace par un autre est suivi jusqu'a la livraison du "
            "remplacant ; le classement du remplacant ne vaut pas pour le "
            "remplace, et l'absence de livraison y reste une incertitude."
        )
    if any(r.get("sources_incompletes") for r in resultats):
        listed.append(
            "Une lecture incomplete est signalee comme telle : elle ne vaut jamais "
            "absence de livraison."
        )
    listed.append(
        "Les effectifs sont des comptes de dossiers, pas des taux de reussite : "
        "aucun taux n'est extrapole a CoursIA."
    )
    return listed


def auditer(cibles: list[tuple[int, str]], collecter=collecter,
            cache: Path | None = None, depuis_cache: bool = False,
            maintenant: str | None = None) -> dict:
    """L'audit des dossiers : classe, preuve, ecart de famille, effectifs.

    Les effectifs et les denominateurs sont rendus **par etape** : un
    dossier compte dans une classe ne disparait pas du compte des autres.

    `cache` : le fichier de chaine de preuves. Les faits deja collectes y
    sont relus (le rejou ne touche pas le reseau) ; les autres y sont
    ecrits. `depuis_cache=True` refuse le reseau : un dossier absent du
    cache est une **erreur**, pas un dossier vide.
    """
    faits_cache = charger_cache(cache) if cache else {}
    resultats: list[dict] = []
    collectes: dict[int, "Faits"] = {}
    for numero, famille in cibles:
        if numero in faits_cache:
            faits = Faits.depuis_json(faits_cache[numero])
        elif depuis_cache:
            raise KeyError(
                f"dossier #{numero} absent du cache : le rejou sans reseau "
                f"ne peut pas l'etablir"
            )
        else:
            faits = collecter(numero, famille)
            collectes[numero] = faits
        collectes.setdefault(numero, faits)
        verdict = classer(faits, maintenant=maintenant)
        ecart = ecart_famille(faits)
        resultats.append({
            "numero": numero,
            "famille": famille,
            "titre": faits.titre,
            "etat": faits.etat,
            "classe": verdict["classe"],
            "preuves": verdict["preuves"],
            "incertitude": verdict["incertitude"],
            "ecart_famille": ecart,
            "titres": faits.titres,
            "remplace_par": faits.remplace_par,
            "sources_incompletes": faits.sources_incompletes,
        })
    if cache and collectes:
        ecrire_cache(cache, collectes)
    return {
        "echantillon": {"empreinte_capture": EMPREINTE_CAPTURE,
                        "dossiers": len(resultats)},
        "effectifs": effectifs(resultats),
        "limites": limites(resultats),
        "dossiers": resultats,
    }


def effectifs(resultats: list[dict]) -> dict:
    """Les effectifs par classe et par famille, avec les denominateurs."""
    par_classe: dict[str, int] = {}
    par_famille: dict[str, dict[str, int]] = {}
    ecarts = 0
    for resultat in resultats:
        classe = resultat["classe"]
        par_classe[classe] = par_classe.get(classe, 0) + 1
        famille = resultat["famille"]
        compte = par_famille.setdefault(famille, {})
        compte[classe] = compte.get(classe, 0) + 1
        if resultat["ecart_famille"]["ecart"]:
            ecarts += 1
    return {
        "total": len(resultats),
        "par_classe": par_classe,
        "par_famille": par_famille,
        # Le compte des **ecarts de famille** (strate lexicale figee contre le
        # motif du parent) : le nom historique du champ ne doit pas faire
        # croire qu'il compte d'autres erreurs.
        "ecarts_famille": ecarts,
        "erreurs_de_classement": ecarts,
    }


def _cli(argv: list[str] | None = None) -> int:
    import argparse

    parseur = argparse.ArgumentParser(
        description="Le pli 1 de l'Origami : audit de l'echantillon fige."
    )
    parseur.add_argument("--pilotes", action="store_true",
                         help="ne traiter que le premier dossier de chaque famille")
    parseur.add_argument("--famille", action="append", default=None,
                         help="une seule famille (repetable)")
    parseur.add_argument("--sortie", default=None,
                         help="fichier JSON du rapport (defaut : stdout)")
    parseur.add_argument("--cache", default=None,
                         help="fichier de chaine de preuves (ecrit et relu)")
    parseur.add_argument("--depuis-cache", action="store_true",
                         help="rejouer sans reseau : le cache doit tout porter")
    parseur.add_argument("--maintenant", default=None,
                         help="date de reference (ISO) pour les echeances")
    args = parseur.parse_args(argv)

    cibles = dossiers(pilotes=args.pilotes)
    if args.famille:
        cibles = [c for c in cibles if c[1] in args.famille]
    import datetime
    rapport = auditer(cibles,
                      cache=Path(args.cache) if args.cache else None,
                      depuis_cache=args.depuis_cache,
                      maintenant=args.maintenant
                      or datetime.date.today().isoformat())
    texte = json.dumps(rapport, ensure_ascii=False, indent=2, sort_keys=True)
    if args.sortie:
        Path(args.sortie).write_text(texte + "\n", encoding="utf-8")
    else:
        print(texte)
    return 0


if __name__ == "__main__":  # pragma: no cover - point d'entree en ligne de commande
    raise SystemExit(_cli())
