#!/usr/bin/env python3
"""La famille reelle du pli 1 de l'Origami, verifiee a l'aveugle (#32606, #35502).

Le parent (#32605) demande de « faire verifier la categorie reelle sur le
besoin initial sans voir le resultat ». L'ecart publie par
`origami_pli1.ecart_famille` rejoue les cinq motifs du parent sur le titre :
le controle n'est pas independant du tri. Ce module porte la verification
**independante** :

- le **verdict** d'une lecture a l'aveugle des 62 dossiers de l'echantillon
  fige (capture `661fddd4...`) depuis le **besoin initial** seul (titre +
  corps tronque a 4000 caracteres), dans un ordre tire par une cle
  independante des familles (`sha256("coursia-sante-v1:N")` croissant) ;
  consigne dans `origami_aveugle_32606.json` : famille retenue, citation
  verbatim du corps, justification d'une ligne ;
- la **seconde lecture** independante des cinq pilotes et des dossiers en
  desaccord, et l'**arbitrage** des desaccords, consignes dans le meme
  fichier ;
- la **verification mecanique** de chaque citation (sous-chaine verbatim du
  corps capture), la comparaison strate / motif du titre / famille reelle,
  la matrice des accords et la liste des erreurs de classement.

La regle du pli : la mesure **publie** un ecart, elle ne remplace jamais un
cas. Aucun verdict n'est reecrit par ce module ; il lit, verifie, compare.
"""

from __future__ import annotations

import hashlib
import json
import re
import sys
from pathlib import Path

# Rend `origami_pli1` importable aussi lors d'un lancement direct du script
# (`python scripts/coordination/origami_famille.py`).
_COORDINATION = Path(__file__).resolve().parent
if str(_COORDINATION) not in sys.path:
    sys.path.insert(0, str(_COORDINATION))

import origami_pli1  # noqa: E402

#: Les familles du jugement aveugle : les cinq du parent, plus `Hors motif`
#: (aucune des cinq ne correspond au besoin).
FAMILLES: tuple[str, ...] = tuple(nom for nom, _ in origami_pli1.MOTIFS) + (
    "Hors motif",)

#: La cle de tirage de l'ordre de lecture (independante des familles).
CLE_ORDRE = "coursia-sante-v1"

#: Le libelle de l'ordre de lecture, tel que le lecteur aveugle l'a recu.
LIBELLE_ORDRE = "cle sha256(coursia-sante-v1:N) croissante"

#: L'empreinte du fichier aveugle vu par le lecteur : `sha256` de
#: `json.dumps({"ordre": LIBELLE_ORDRE, "entrees": [...]}, ensure_ascii=False)`.
EMPREINTE_AVEUGLE = "34ad020cae0ea522aea147849e8c79bf6ab01de65e0d0de6cbff9e8def502132"

#: La troncature du corps, comme la passe a l'aveugle du parent.
CORPS_TRONQUE = 4000

#: La longueur minimale d'une citation pour qu'elle atteste du besoin.
LONGUEUR_CITATION_MIN = 30

#: Le fichier du verdict, a cote du module.
VERDICT_PAR_DEFAUT = _COORDINATION / "origami_aveugle_32606.json"


def norm(texte: str) -> str:
    """Le texte a espaces normalises : la comparaison de citation."""
    return re.sub(r"\s+", " ", texte or "").strip()


def cle_de_tirage(numero: int) -> str:
    """La cle de l'ordre de lecture d'un dossier : `sha256(cle:N)`."""
    return hashlib.sha256(f"{CLE_ORDRE}:{numero}".encode("utf-8")).hexdigest()


def strates() -> dict[int, str]:
    """La strate figee de chaque dossier de l'echantillon : numero -> famille."""
    return {
        numero: famille
        for famille, (clos, ouverts) in origami_pli1.ECHANTILLON.items()
        for numero in (*clos, *ouverts)
    }


def charger_verdict(path: Path | str | None = None) -> dict:
    """Le verdict consigne, relu du fichier JSON."""
    source = Path(path) if path is not None else VERDICT_PAR_DEFAUT
    return json.loads(source.read_text(encoding="utf-8"))


def empreinte_aveugle(verdict: dict) -> str:
    """L'empreinte du fichier aveugle que le corpus et l'ordre reconstituent.

    Le fichier vu par le lecteur est `{"ordre": LIBELLE_ORDRE, "entrees":
    [{"ref", "titre", "corps"}, ...]}` dans l'ordre de `ordre`. La
    reconstitution depuis le corpus commite doit rendre la meme empreinte :
    le corpus commite est exactement ce que le lecteur a lu.
    """
    corpus = verdict.get("corpus") or {}
    brut = verdict.get("ordre") or {}
    paires = brut if isinstance(brut, list) else list(brut.items())
    entrees = []
    for ref, numero in paires:
        entree = corpus.get(str(numero)) or {}
        entrees.append({"ref": ref, "titre": entree.get("titre", ""),
                        "corps": entree.get("corps", "")})
    texte = json.dumps({"ordre": LIBELLE_ORDRE, "entrees": entrees},
                       ensure_ascii=False)
    return hashlib.sha256(texte.encode("utf-8")).hexdigest()


def _corps(verdict: dict, numero: int) -> str:
    """Le corps capture d'un dossier (tronque a la lecture aveugle)."""
    entree = (verdict.get("corpus") or {}).get(str(numero)) or {}
    return entree.get("corps") or ""


def _constats_citation(verdict: dict, numero: int, lecture: dict,
                       prefixe: str, cle_justification: str) -> list[dict]:
    """Le contrat d'une lecture, le meme pour toutes : premiere lecture,
    seconde lecture et arbitrage.

    Une citation attestant du besoin est **longue d'au moins**
    `LONGUEUR_CITATION_MIN` caracteres normalises, **presente** dans le corps
    capture (tronque a `CORPS_TRONQUE` caracteres : l'assertion porte sur ce
    que le lecteur a vu, pas sur l'issue entiere), et la lecture dit **pourquoi**
    (`justification` des lectures, `motif` d'un arbitrage).
    """
    citation = lecture.get("citation") or ""
    constats: list[dict] = []
    if len(norm(citation)) < LONGUEUR_CITATION_MIN:
        constats.append({"numero": numero, "motif": f"{prefixe}citation trop courte "
                         f"({len(norm(citation))} caracteres)"})
    elif norm(citation) not in norm(_corps(verdict, numero)):
        constats.append({"numero": numero, "motif": f"{prefixe}citation absente du "
                         f"corps capture (tronque a {CORPS_TRONQUE} caracteres)"})
    if not (lecture.get(cle_justification) or "").strip():
        constats.append({"numero": numero, "motif": f"{prefixe}justification vide"})
    return constats


def verifier(verdict: dict) -> dict:
    """Les controles mecaniques du verdict : couverture, familles, citations.

    Chaque defaut rendu est un **constat**, pas une reecriture : le verdict
    reste tel que la lecture l'a rendu. La premiere lecture, les secondes
    lectures et les arbitrages passent le **meme** contrat de citation.
    """
    findings: list[dict] = []
    corpus = verdict.get("corpus") or {}
    ordre = verdict.get("ordre") or {}
    if isinstance(ordre, list):
        paires = [(ref, numero) for ref, numero in ordre]
    else:
        paires = list(ordre.items())
    attendus = set(strates())

    # 1. l'ordre de lecture : la cle independante, croissante.
    numeros_ordre = [int(numero) for _, numero in paires]
    cles = [cle_de_tirage(numero) for numero in numeros_ordre]
    if cles != sorted(cles):
        findings.append({"ref": "ordre", "motif": "l'ordre de lecture ne suit pas "
                         f"la cle sha256({CLE_ORDRE}:N) croissante"})
    if set(numeros_ordre) != attendus:
        findings.append({"ref": "ordre", "motif": "l'ordre ne couvre pas "
                         "exactement les 62 dossiers de l'echantillon"})

    # 1 bis. l'empreinte : le corpus commite est ce que le lecteur a lu.
    meta = verdict.get("meta") or {}
    if not paires or not corpus:
        pass  # deja signale par les controles de l'ordre et du corpus
    elif empreinte_aveugle(verdict) != meta.get("aveugle_empreinte"):
        findings.append({"ref": "empreinte", "motif": "l'empreinte du corps "
                         "capture reconstitue differe de meta.aveugle_empreinte"})

    # 2. le corpus : les 62 corps captures, tronques a la lecture.
    if set(int(n) for n in corpus) != attendus:
        findings.append({"ref": "corpus", "motif": "le corpus ne porte pas les "
                         "62 dossiers de l'echantillon"})
    for numero, entree in corpus.items():
        if len(entree.get("corps") or "") > CORPS_TRONQUE:
            findings.append({"numero": int(numero), "motif": "corps capture "
                             f"plus long que {CORPS_TRONQUE} caracteres"})

    # 3. les lectures : famille, citation verbatim, couverture.
    vus: set[int] = set()
    for lecture in verdict.get("lectures") or []:
        numero = lecture.get("numero")
        try:
            numero = int(numero)
        except (TypeError, ValueError):
            findings.append({"ref": str(numero), "motif": "numero illisible"})
            continue
        if numero in vus:
            findings.append({"numero": numero, "motif": "dossier lu deux fois"})
        vus.add(numero)
        if lecture.get("famille") not in FAMILLES:
            findings.append({"numero": numero, "motif": "famille inconnue : "
                             f"{lecture.get('famille')!r}"})
        findings.extend(_constats_citation(verdict, numero, lecture, "",
                                           "justification"))

    # 4. les lectures secondaires et les arbitrages portent le meme contrat.
    seconde = verdict.get("seconde_lecture") or {}
    for cle in ("pilotes", "desaccords"):
        for lecture in seconde.get(cle) or []:
            numero = lecture.get("numero")
            try:
                numero = int(numero)
            except (TypeError, ValueError):
                findings.append({"ref": str(numero), "motif": "numero illisible"})
                continue
            if lecture.get("famille") not in FAMILLES:
                findings.append({"numero": numero, "motif": f"seconde lecture ({cle}) : "
                                 "famille inconnue"})
            findings.extend(_constats_citation(
                verdict, numero, lecture, f"seconde lecture ({cle}) : ",
                "justification"))
    premiere: dict[int, str] = {}
    for lecture in verdict.get("lectures") or []:
        try:
            premiere[int(lecture.get("numero"))] = lecture.get("famille")
        except (TypeError, ValueError):
            continue
    divergences: set[int] = set()
    for lecture in seconde.get("desaccords") or []:
        try:
            numero = int(lecture.get("numero"))
        except (TypeError, ValueError):
            continue
        if premiere.get(numero) != lecture.get("famille"):
            divergences.add(numero)
    for arbitrage in verdict.get("arbitrages") or []:
        numero = arbitrage.get("numero")
        try:
            numero = int(numero)
        except (TypeError, ValueError):
            findings.append({"ref": str(numero), "motif": "numero illisible"})
            continue
        if arbitrage.get("famille") not in FAMILLES:
            findings.append({"numero": numero, "motif": "arbitrage : famille inconnue"})
        findings.extend(_constats_citation(verdict, numero, arbitrage,
                                           "arbitrage : ", "motif"))
        if numero not in divergences:
            findings.append({"numero": numero, "motif": "arbitrage hors divergence "
                             "des lectures"})

    manquants = sorted(attendus - vus)
    for numero in manquants:
        findings.append({"numero": numero, "motif": "dossier non lu"})
    return {"ok": not findings, "citations_verifiees": len(vus),
            "findings": findings}


def _matrice(lignes: list[dict], cle: str) -> dict[str, dict[str, int]]:
    """La matrice cle -> famille lue, comptee en dossiers."""
    matrice: dict[str, dict[str, int]] = {}
    for ligne in lignes:
        rang = matrice.setdefault(ligne[cle], {})
        rang[ligne["famille"]] = rang.get(ligne["famille"], 0) + 1
    return matrice


def _seconde_lecture(verdict: dict) -> dict[str, dict]:
    """La comparaison premiere / seconde lecture, par groupe.

    Les pilotes mesurent la repetabilite de la lecture ; les desaccords
    re-lus a l'aveugle mesurent si l'ecart avec la strate tient a la lecture.
    """
    premiere = {int(l["numero"]): l["famille"] for l in verdict.get("lectures") or []}
    resultat: dict[str, dict] = {}
    seconde = verdict.get("seconde_lecture") or {}
    for cle in ("pilotes", "desaccords"):
        lignes = []
        accords = 0
        for lecture in seconde.get(cle) or []:
            numero = int(lecture["numero"])
            fam1 = premiere.get(numero)
            fam2 = lecture.get("famille")
            accord = fam1 == fam2
            accords += 1 if accord else 0
            lignes.append({"numero": numero, "premiere": fam1, "seconde": fam2,
                           "accord": accord})
        resultat[cle] = {"total": len(lignes), "accords": accords,
                         "divergences": [l for l in lignes if not l["accord"]],
                         "lignes": lignes}
    return resultat


def _arbitrages(verdict: dict, lignes: list[dict]) -> dict:
    """Les arbitrages des divergences, compares a la strate et a la lecture.

    L'arbitrage ne remplace pas la lecture : il est publie a part, avec sa
    citation et son motif. Le rapport dit seulement combien d'arbitrages
    rejoignent la strate, la premiere lecture, ou ni l'une ni l'autre.
    """
    par_numero = {ligne["numero"]: ligne for ligne in lignes}
    retenus = []
    for arbitrage in verdict.get("arbitrages") or []:
        numero = int(arbitrage["numero"])
        ligne = par_numero.get(numero) or {}
        famille = arbitrage["famille"]
        retenus.append({
            "numero": numero,
            "titre": ligne.get("titre", ""),
            "strate": ligne.get("strate"),
            "premiere_lecture": ligne.get("famille"),
            "famille": famille,
            "citation": arbitrage.get("citation", ""),
            "motif": arbitrage.get("motif", ""),
            "accord_strate": famille == ligne.get("strate"),
            "accord_premiere_lecture": famille == ligne.get("famille"),
        })
    return {
        "total": len(retenus),
        "accord_strate": sum(1 for a in retenus if a["accord_strate"]),
        "accord_premiere_lecture": sum(1 for a in retenus if a["accord_premiere_lecture"]),
        "lignes": retenus,
    }


def comparer(verdict: dict) -> dict:
    """Compare strate, motif du titre et famille lue, et publie les ecarts.

    Trois colonnes se confrontent pour chaque dossier :

    - `strate` : la famille de l'echantillon fige (tri lexical de #32606) ;
    - `motif_titre` : la famille deduite du titre par les cinq motifs du
      parent (`origami_pli1.famille_du_titre`, `Hors motif` si aucun) ;
    - `famille` : la famille retenue a l'aveugle sur le corps.

    `erreurs_de_classement` liste les dossiers ou la strate differe de la
    famille lue ; `erreurs_du_motif` ceux ou le motif du titre differe de la
    famille lue. Les deux listes sont **publiees**, rien n'est corrige.
    """
    corpus = verdict.get("corpus") or {}
    par_numero = strates()
    lignes: list[dict] = []
    for lecture in verdict.get("lectures") or []:
        numero = int(lecture["numero"])
        titre = (corpus.get(str(numero)) or {}).get("titre") \
            or lecture.get("titre", "")
        lignes.append({
            "numero": numero,
            "titre": titre,
            "strate": par_numero.get(numero),
            "motif_titre": origami_pli1.famille_du_titre(titre) or "Hors motif",
            "famille": lecture["famille"],
            "citation": lecture.get("citation", ""),
            "justification": lecture.get("justification", ""),
        })
    effectifs: dict[str, int] = {}
    for ligne in lignes:
        effectifs[ligne["famille"]] = effectifs.get(ligne["famille"], 0) + 1
    erreurs_de_classement = [l for l in lignes if l["famille"] != l["strate"]]
    erreurs_du_motif = [l for l in lignes if l["famille"] != l["motif_titre"]]
    return {
        "total": len(lignes),
        "effectifs_famille": effectifs,
        "matrice_strate": _matrice(lignes, "strate"),
        "matrice_titre": _matrice(lignes, "motif_titre"),
        "accords": {
            "strate": len(lignes) - len(erreurs_de_classement),
            "motif_du_titre": len(lignes) - len(erreurs_du_motif),
        },
        "erreurs_de_classement": erreurs_de_classement,
        "erreurs_du_motif": erreurs_du_motif,
        "seconde_lecture": _seconde_lecture(verdict),
        "arbitrages": _arbitrages(verdict, lignes),
        "lignes": lignes,
    }


def limites(verdict: dict, rapport: dict) -> list[str]:
    """Ce que la verification **n'etablit pas**, ecrit.

    Chaque limite est une phrase qui dit ce qui manque, pas une excuse.
    """
    liste = [
        "La famille retenue est le jugement d'un lecteur modele sur le corps "
        f"tronque a {CORPS_TRONQUE} caracteres : un besoin exprime plus loin "
        "dans le corps n'est pas vu, et une lecture n'est pas un oracle.",
        "L'ordre de lecture suit une cle sha256 independante des familles ; "
        "il empeche que l'ordre suive le tri, il ne rend pas la lecture "
        "aveugle a qui a construit l'echantillon.",
        "La capture est figee a la date de lecture ; une edition posterieure "
        "d'une issue peut changer son corps, la citation atteste du corps "
        "capture seul.",
        "Un accord entre deux lectures ne prouve pas la famille ; un "
        "desaccord signale une ambiguite du libelle, pas une erreur certaine.",
        "La matrice compte des dossiers, pas des taux : aucun taux de "
        "classement n'est extrapole a CoursIA.",
        "Un ecart strate / famille lue ne dit pas laquelle des deux est "
        "juste : la strate est un tri lexical provisoire, la lecture un "
        "jugement sur la formulation du besoin.",
    ]
    seconde = rapport["seconde_lecture"]
    if not seconde["pilotes"]["total"]:
        liste.append("Aucune seconde lecture des pilotes n'est consignee : la "
                     "repetabilite de la lecture n'est pas mesuree.")
    if not seconde["desaccords"]["total"]:
        liste.append("Aucun dossier en desaccord n'a ete relu : l'ecart avec "
                     "la strate n'a pas ete confronte a une seconde lecture.")
    arbitrages = rapport["arbitrages"]
    if arbitrages["total"]:
        liste.append(
            f"{arbitrages['total']} arbitrage(s) sont poses par la lane : ils "
            "tranchent une divergence entre lectures, ils ne prouvent pas la "
            "famille retenue ; la matrice reste celle de la premiere lecture.")
    return liste


def rapport(verdict: dict) -> dict:
    """Le rapport complet : controles, comparaison, limites."""
    controle = verifier(verdict)
    comparison = comparer(verdict)
    return {
        "meta": verdict.get("meta", {}),
        "verification": {"ok": controle["ok"],
                         "citations_verifiees": controle["citations_verifiees"],
                         "findings": controle["findings"]},
        "comparaison": comparison,
        "limites": limites(verdict, comparison),
    }


def _cli(argv: list[str] | None = None) -> int:
    import argparse

    parseur = argparse.ArgumentParser(
        description="La famille reelle du pli 1 de l'Origami, verifiee a l'aveugle. "
                    "Le code de sortie porte le verdict : 0 quand les controles "
                    "passent, 1 quand au moins un constat est rendu."
    )
    parseur.add_argument("--verdict", default=str(VERDICT_PAR_DEFAUT),
                         help="fichier JSON du verdict consigne")
    parseur.add_argument("--sortie", default=None,
                         help="fichier JSON du rapport (defaut : stdout)")
    args = parseur.parse_args(argv)

    texte = rapport(charger_verdict(args.verdict))
    rendu = json.dumps(texte, ensure_ascii=False, indent=2, sort_keys=True)
    if args.sortie:
        Path(args.sortie).write_text(rendu + "\n", encoding="utf-8")
    else:
        print(rendu)
    # Le rapport est rendu dans tous les cas ; un consommateur shell qui ne le
    # lit pas doit voir l'echec au code de sortie, pas un vert.
    return 0 if texte["verification"]["ok"] else 1


if __name__ == "__main__":  # pragma: no cover - point d'entree en ligne de commande
    raise SystemExit(_cli())
