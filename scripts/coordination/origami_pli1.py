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
                                r"drop(?:ped)?|sans\s+suite)\b", re.IGNORECASE)
_MARQUEUR_DECISION = re.compile(r"\b(?:decision|verdict|dossier|note\s+de\s+lecture|"
                                 r"publication|redress)\b", re.IGNORECASE)

#: La negation qui **annule** un marqueur : « aucun doublon de section »,
#: « pas de doublon », « sans doublon ». Sans cette garde, le mot suffit :
#: un compte rendu qui dit « aucun doublon » serait classe comme un doublon
#: -- mesure sur le pilote #13934 (le fil y dit « aucun doublon de section »).
_NEGATION_RE = re.compile(
    r"(?:aucun(?:e)?|pas\s+(?:de|d')|sans|zero|ni\s+\w+\s+ni)\W{0,12}$",
    re.IGNORECASE)


def _marqueurs_du_corps(corps: str) -> list[str]:
    """Les marqueurs **non nieges** d'un corps de commentaire.

    Un marqueur niege ("aucun doublon de section") n'atteste d'aucune
    decision : le dossier n'est pas un doublon, il dit qu'il n'y en a pas.
    """
    trouves: list[str] = []
    for nom, motif in (("doublon", _MARQUEUR_DOUBLON), ("abandon", _MARQUEUR_ABANDON),
                        ("decision", _MARQUEUR_DECISION)):
        for correspondance in motif.finditer(corps):
            avant = corps[max(0, correspondance.start() - 40):correspondance.start()]
            if _NEGATION_RE.search(avant):
                continue
            if nom not in trouves:
                trouves.append(nom)
            break
    return trouves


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


def classer(faits: Faits) -> dict:
    """La classe d'un dossier, avec sa preuve et son incertitude.

    L'ordre de decision est fixe : une **decision explicite** du fil
    (abandon, doublon) l'emporte ; vient ensuite la **fusion** d'une PR
    liee ; puis la simple **PR liee** ; puis une **decision sans code** ;
    puis une **occurrence** (le dossier existe et vit) ; enfin `inconnu`,
    qui porte la raison de l'ignorance.
    """
    preuves: list[str] = []
    incertitude: list[str] = []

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


def ecart_famille(faits: Faits) -> dict:
    """L'ecart entre la strate lexicale figee et la famille du titre.

    La colonne lexicale de l'echantillon est **provisoire** : l'ecart est
    publie, jamais corrige en silence.
    """
    deduite = famille_du_titre(faits.titre) if faits.titre else None
    return {
        "strate": faits.famille,
        "deduite": deduite,
        "ecart": deduite is not None and deduite != faits.famille,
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


def collecter(numero: int, famille: str, repo: str = REPO) -> Faits:
    """Les faits d'un dossier, lus sur GitHub.

    La lecture est **bornee** : l'issue, son **fil** (les commentaires) et
    son **chronologie** (les evenements, dont les PR liees). Aucune
    notification, aucun commentaire n'est ecrit.
    """
    issue = _gh(f"repos/{repo}/issues/{numero}")[0]
    commentaires = _gh(f"repos/{repo}/issues/{numero}/comments?per_page=100")
    evenements = _gh(f"repos/{repo}/issues/{numero}/timeline?per_page=100")

    faits = Faits(
        numero=numero,
        famille=famille,
        titre=issue.get("title", ""),
        etat=issue.get("state", "inconnu"),
    )

    # 1. la cloture : par une PR, par un commit, ou a la main.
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
        faits.prs.append({"numero": numero_pr, "fusionnee": fusionnee,
                           "fusion_le": fusion_le, "liee_par": "cross-referenced",
                           "ferme": ferme})

    for commentaire in commentaires:
        corps = commentaire.get("body") or ""
        for marqueur in _marqueurs_du_corps(corps):
            if marqueur not in faits.marqueurs:
                faits.marqueurs.append(marqueur)
    return faits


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
    """La chaine de preuves relue d'un cache (les faits deja collectes).

    Un cache fige sous une autre empreinte de capture decrit un **autre**
    echantillon : il est refuse, jamais relu -- le rejeu ne melange pas
    deux echantillons.
    """
    if not path.exists():
        return {}
    brut = json.loads(path.read_text(encoding="utf-8"))
    empreinte = brut.get("empreinte_capture")
    if empreinte != EMPREINTE_CAPTURE:
        raise ValueError(
            f"cache {path} : empreinte de capture {empreinte!r}, attendu "
            f"{EMPREINTE_CAPTURE!r} -- l'echantillon n'est pas celui du pli 1"
        )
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
            "Les dossiers avec incertitude portent leur raison : l'appariement "
            "n'a pas pu etre etabli, ce qui n'est pas une absence de livraison."
        )
    negatifs_ouverts = sum(1 for r in resultats
                           if r["classe"] in ("doublon", "abandon")
                           and r.get("etat") == "open")
    if negatifs_ouverts:
        listed.append(
            f"Les classes negatives (`doublon`, `abandon`) comptent {negatifs_ouverts} "
            "dossier(s) encore ouvert(s) a la lecture : ce sont des temoins, pas "
            "des livraisons manquees de dossiers clos ; le compte de classes ne "
            "les separe pas."
        )
    listed.append(
        "Les effectifs sont des comptes de dossiers, pas des taux de reussite : "
        "aucun taux n'est extrapole a CoursIA."
    )
    return listed


def auditer(cibles: list[tuple[int, str]], collecter=collecter,
            cache: Path | None = None, depuis_cache: bool = False) -> dict:
    """L'audit des dossiers : classe, preuve, ecart de famille, effectifs.

    Les effectifs et les denominateurs sont rendus **par etape** : un
    dossier compte dans une classe ne disparait pas du compte des autres.

    `cache` : le fichier de chaine de preuves. Les faits deja collectes y
    sont relus (le rejeu ne touche pas le reseau) ; les autres y sont
    ecrits. Le cache est **cumulatif** : un audit partiel (pilotes, une
    seule famille) conserve les entrees des tours precedents -- un tour
    ne retire jamais les preuves d'un autre. `depuis_cache=True` refuse
    le reseau : un dossier absent du cache est une **erreur**, pas un
    dossier vide, et le cache n'est jamais reecrit.
    """
    faits_relus: dict[int, "Faits"] = {}
    if cache:
        faits_relus = {numero: Faits.depuis_json(brut)
                       for numero, brut in charger_cache(cache).items()}
    resultats: list[dict] = []
    collectes: dict[int, "Faits"] = {}
    for numero, famille in cibles:
        if numero in faits_relus:
            faits = faits_relus[numero]
        elif depuis_cache:
            raise KeyError(
                f"dossier #{numero} absent du cache : le rejeu sans reseau "
                f"ne peut pas l'etablir"
            )
        else:
            faits = collecter(numero, famille)
        collectes[numero] = faits
        verdict = classer(faits)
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
        })
    if cache and not depuis_cache:
        # Cumulatif : les faits du tour (collectes ou relus) ecrasent les
        # anciens du meme numero ; ceux des autres tours restent.
        ecrire_cache(cache, {**faits_relus, **collectes})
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
    args = parseur.parse_args(argv)

    cibles = dossiers(pilotes=args.pilotes)
    if args.famille:
        cibles = [c for c in cibles if c[1] in args.famille]
    rapport = auditer(cibles,
                      cache=Path(args.cache) if args.cache else None,
                      depuis_cache=args.depuis_cache)
    texte = json.dumps(rapport, ensure_ascii=False, indent=2, sort_keys=True)
    if args.sortie:
        Path(args.sortie).write_text(texte + "\n", encoding="utf-8")
    else:
        print(texte)
    return 0


if __name__ == "__main__":  # pragma: no cover - point d'entree en ligne de commande
    raise SystemExit(_cli())
