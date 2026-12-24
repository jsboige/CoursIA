"""endpoint_auth.py — la clé vLLM propagée authentifie-t-elle l'endpoint que les carnets désignent ?

Constat d'origine : issue #28498. Les carnets GenAI lisent `VLLM_API_KEY` et pointent sur
un endpoint vLLM ; lorsque la clé propagée n'authentifie pas cet endpoint, chaque appel
renvoie 401 et le carnet ne le dit pas — la dégradation est silencieuse.

Ce module rend la question **mesurable côté siège** :

  - il découvre les endpoints que les carnets désignent (source : les carnets eux-mêmes,
    pas une liste recopiée qui dériverait) ;
  - il sonde `GET <base>/models` avec la clé propagée ;
  - il rend un verdict par cible, **sans jamais afficher la clé**.

Codes de sortie (voir `commands/auth.py`) :

  0  toutes les cibles sondées sont compatibles ;
  1  au moins une cible refuse la clé (401/403) — le 401 silencieux est confirmé ;
  2  clé absente du `.env` — mesure impossible ;
  3  au moins une cible injoignable — mesure impossible sur cette cible (réseau, pas verdict).
"""

from __future__ import annotations

import ast
import json
import re
import urllib.error
import urllib.request
from pathlib import Path
from typing import Callable, Dict, List, Optional

# Un nom de cible qui désigne une base vLLM : `VLLM_BASE_URL`, `vllm_base`, `base_url`, ...
# Le critère est **sensible au rôle du nom** : `VLLM_MORT` (un port volontairement fermé,
# dans `Texte-09c-Production_Routage_Repli-Python.ipynb`) ne désigne pas une base à sonder.
_IDENTIFIANTS_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")

# Les littéraux d'URL.
_URL_RE = re.compile(r"https?://[^\s'\"()]+")


def _designe_une_base_nom(nom: str) -> bool:
    """Le nom désigne-t-il une **base vLLM** ?

    Il faut le `vllm` *et* le rôle d'endpoint (`base` / `url` / `endpoint`) : sans le
    vllm, une base d'un autre fournisseur (OpenAI, OpenRouter, images) n'est pas une cible
    de ce contrôle — sa clé n'est pas `VLLM_API_KEY`.
    """
    n = nom.lower()
    if "vllm" not in n:
        return False
    return any(marqueur in n for marqueur in ("base", "url", "endpoint"))

VERDICT_COMPATIBLE = "COMPATIBLE"
VERDICT_REFUSEE = "REFUSEE"
VERDICT_INJOIGNABLE = "INJOIGNABLE"
VERDICT_AUTRE = "AUTRE"
VERDICT_MESURE_IMPOSSIBLE = "MESURE_IMPOSSIBLE"

EXIT_OK = 0
EXIT_REFUSEE = 1
EXIT_CLE_ABSENTE = 2
EXIT_INJOIGNABLE = 3


def _sources_du_carnet(chemin: Path) -> List[str]:
    """Les sources des cellules de code d'un carnet (jamais les sorties)."""
    try:
        carnet = json.loads(chemin.read_text(encoding="utf-8"))
    except (json.JSONDecodeError, UnicodeDecodeError):
        return []
    sources: List[str] = []
    for cellule in carnet.get("cells", []):
        if cellule.get("cell_type") != "code":
            continue
        source = cellule.get("source", [])
        sources.append(source if isinstance(source, str) else "".join(source))
    return sources


def _noms_de_cible(noeud: ast.AST) -> List[str]:
    """Les noms désignés par une cible d'affectation (nom, attribut, clé de dict)."""
    if isinstance(noeud, ast.Name):
        return [noeud.id]
    if isinstance(noeud, ast.Attribute):
        return [noeud.attr]
    if isinstance(noeud, ast.Constant) and isinstance(noeud.value, str):
        return [noeud.value]
    if isinstance(noeud, ast.Subscript):
        index = noeud.slice
        if isinstance(index, ast.Constant) and isinstance(index.value, str):
            return [index.value]
        return []
    if isinstance(noeud, (ast.Tuple, ast.List)):
        noms: List[str] = []
        for element in noeud.elts:
            noms.extend(_noms_de_cible(element))
        return noms
    return []


def _designe_une_base(noeud: ast.AST) -> bool:
    """La cible désigne-t-elle une base vLLM ? (`VLLM_BASE_URL`, `vllm_base`, ...)"""
    return any(_designe_une_base_nom(nom) for nom in _noms_de_cible(noeud))


def _mentions_une_base(noeud: ast.AST) -> bool:
    """L'expression mentionne-t-elle une base vLLM ?

    C'est le cas du repli d'un client vLLM rangé sous une clé générique :
    `{"base_url": explicit_values["VLLM_BASE_URL"] or "http://...:5002/v1"}`.
    """
    for element in ast.walk(noeud):
        if isinstance(element, ast.Name):
            noms = [element.id]
        elif isinstance(element, ast.Attribute):
            noms = [element.attr]
        elif isinstance(element, ast.Constant) and isinstance(element.value, str):
            noms = [element.value]
        elif isinstance(element, ast.Subscript):
            noms = _noms_de_cible(element)
        else:
            continue
        if any(_designe_une_base_nom(nom) for nom in noms):
            return True
    return False


def _urls_de(valeur: ast.AST) -> List[str]:
    """Les littéraux d'URL contenus dans une expression (y compris multi-lignes)."""
    urls: List[str] = []
    for noeud in ast.walk(valeur):
        if isinstance(noeud, ast.Constant) and isinstance(noeud.value, str):
            urls.extend(_URL_RE.findall(noeud.value))
    return urls


def _cibles_lexicales(source: str, fenetre: int = 200) -> List[str]:
    """Cibles repérées lexicalement, pour une cellule que l'analyse syntaxique refuse.

    Une URL est retenue si elle suit de près une mention d'une base vLLM : la fenêtre
    couvre la forme `or (\n  "http://...:5002/v1"\n)` (ligne de continuation) que la
    seule recherche sur la ligne ne voit pas.
    """
    urls: List[str] = []
    for correspondance in _IDENTIFIANTS_RE.finditer(source):
        if not _designe_une_base_nom(correspondance.group()):
            continue
        portion = source[correspondance.start(): correspondance.start() + fenetre]
        urls.extend(_URL_RE.findall(portion))
    return urls


def declarer_endpoints(racine: Path) -> Dict[str, List[str]]:
    """Les endpoints désignés par les carnets, avec les carnets qui les désignent.

    La source de vérité est l'arbre des carnets : une liste recopiée dériverait au premier
    carnet ajouté ou corrigé. L'analyse est **syntaxique** (arbre de l'AST), pas lexicale :
    une URL posée sur une ligne de continuation (`or "http://...:5002/v1"`) est rattachée
    à l'affectation qui la porte, et une affectation dont le nom ne désigne pas une base
    (`VLLM_MORT`) n'en est pas.

    Une cellule que l'analyse syntaxique refuse (13 % des cellules de code de l'arbre
    GenAI : pseudo-code, C#, magies) passe par une passe lexicale — une cible ne doit
    pas disparaître parce que la cellule qui la porte ne se parse pas.
    """
    trouves: Dict[str, List[str]] = {}
    for chemin in sorted(Path(racine).rglob("*.ipynb")):
        for source in _sources_du_carnet(chemin):
            try:
                arbre = ast.parse(source)
            except SyntaxError:
                urls = _cibles_lexicales(source)
            else:
                urls = []
                for noeud in ast.walk(arbre):
                    if isinstance(noeud, ast.Assign):
                        cibles, valeur = noeud.targets, noeud.value
                        if valeur is not None and any(
                            _designe_une_base(c) for c in cibles
                        ):
                            urls.extend(_urls_de(valeur))
                    elif isinstance(noeud, ast.AnnAssign):
                        if noeud.value is not None and _designe_une_base(noeud.target):
                            urls.extend(_urls_de(noeud.value))
                    elif isinstance(noeud, ast.Dict):
                        # Une base peut être portée par une clé de dictionnaire, y compris
                        # dans un `return {...}` : `{"base_url": "http://...:5002/v1"}` —
                        # ou par une valeur qui mentionne la base vLLM.
                        for cle, contenu in zip(noeud.keys, noeud.values):
                            if _designe_une_base(cle) or _mentions_une_base(contenu):
                                urls.extend(_urls_de(contenu))
            for url in urls:
                trouves.setdefault(url, []).append(str(chemin))
    return {url: sorted(set(carnets)) for url, carnets in sorted(trouves.items())}


def lire_env(env_file: Path) -> Dict[str, str]:
    """Lit un `.env` : `CLE=valeur`, les commentaires et les lignes vides sont ignorés."""
    valeurs: Dict[str, str] = {}
    for ligne in Path(env_file).read_text(encoding="utf-8").splitlines():
        ligne = ligne.strip()
        if not ligne or ligne.startswith("#") or "=" not in ligne:
            continue
        cle, valeur = ligne.split("=", 1)
        valeurs[cle.strip()] = valeur.strip().strip('"').strip("'")
    return valeurs


def sonder(base: str, cle: str, timeout: float = 30.0) -> Dict[str, Optional[int]]:
    """Sonde `GET <base>/models` avec la clé. Ne lève pas : l'échec est un verdict."""
    requete = urllib.request.Request(
        f"{base.rstrip('/')}/models", headers={"Authorization": f"Bearer {cle}"}
    )
    try:
        with urllib.request.urlopen(requete, timeout=timeout) as reponse:
            corps = reponse.read()
            modeles = None
            try:
                donnees = json.loads(corps)
                modeles = len(donnees.get("data", []))
            except (json.JSONDecodeError, AttributeError, TypeError):
                modeles = None
            return {"statut": reponse.status, "modeles": modeles, "erreur": None}
    except urllib.error.HTTPError as erreur:
        return {"statut": erreur.code, "modeles": None, "erreur": None}
    except Exception as erreur:  # réseau, timeout, DNS, TLS
        return {"statut": None, "modeles": None, "erreur": type(erreur).__name__}


def _verdict(mesure: Dict[str, Optional[int]]) -> str:
    statut = mesure.get("statut")
    if statut is None:
        return VERDICT_INJOIGNABLE
    if statut in (401, 403):
        return VERDICT_REFUSEE
    if 200 <= statut < 300:
        return VERDICT_COMPATIBLE
    return VERDICT_AUTRE


def verifier(
    racine: Path,
    env_file: Path,
    cle_var: str = "VLLM_API_KEY",
    timeout: float = 30.0,
    probe: Callable[[str, str, float], Dict[str, Optional[int]]] = sonder,
) -> Dict:
    """Mesure la compatibilité clé/endpoint pour chaque cible désignée par les carnets."""
    env = lire_env(env_file) if Path(env_file).exists() else {}
    cle = env.get(cle_var, "")
    endpoints = declarer_endpoints(Path(racine))

    cibles: List[Dict] = []
    for base, carnets in endpoints.items():
        entree: Dict = {"base": base, "carnets": carnets}
        if not cle:
            entree.update(
                {
                    "verdict": VERDICT_MESURE_IMPOSSIBLE,
                    "statut": None,
                    "modeles": None,
                    "erreur": None,
                    "cause": "clé absente — sonde non exécutée",
                }
            )
        else:
            mesure = probe(base, cle, timeout)
            entree.update(
                {
                    "verdict": _verdict(mesure),
                    "statut": mesure.get("statut"),
                    "modeles": mesure.get("modeles"),
                    "erreur": mesure.get("erreur"),
                }
            )
        cibles.append(entree)

    return {
        "cle_var": cle_var,
        "cle_presente": bool(cle),
        "env_file": str(env_file),
        "cibles": cibles,
    }


def code_sortie(rapport: Dict) -> int:
    """Le code de sortie du contrôle, à partir du rapport (jamais de rouge forgé)."""
    if not rapport.get("cle_presente"):
        return EXIT_CLE_ABSENTE
    verdicts = {cible.get("verdict") for cible in rapport.get("cibles", [])}
    if VERDICT_REFUSEE in verdicts:
        return EXIT_REFUSEE
    if VERDICT_INJOIGNABLE in verdicts or VERDICT_MESURE_IMPOSSIBLE in verdicts:
        return EXIT_INJOIGNABLE
    return EXIT_OK


def rendre_rapport(rapport: Dict) -> str:
    """Un rapport lisible, sans la clé : ni sa valeur, ni un fragment de celle-ci."""
    lignes = [
        f"Clé propagée : {rapport.get('cle_var')} "
        f"({'présente' if rapport.get('cle_presente') else 'ABSENTE — mesure impossible'})",
        f"Environment   : {rapport.get('env_file')}",
        "",
    ]
    for cible in rapport.get("cibles", []):
        statut = cible.get("statut")
        if statut is not None:
            detail = f"HTTP {statut}"
        else:
            # une cible sans statut n'est pas forcément injoignable : la cause
            # est celle du contrôle (clé absente) quand elle est nommée.
            cause = cible.get("cause")
            detail = cause if cause else f"injoignable ({cible.get('erreur')})"
        if cible.get("modeles") is not None:
            detail += f", {cible['modeles']} modèle(s)"
        lignes.append(f"[{cible.get('verdict')}] {cible.get('base')} — {detail}")
        for carnet in cible.get("carnets", []):
            lignes.append(f"    · {carnet}")
    if not rapport.get("cibles"):
        lignes.append("(aucun endpoint vLLM désigné par les carnets)")
    return "\n".join(lignes)
