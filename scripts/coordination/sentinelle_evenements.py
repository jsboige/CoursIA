#!/usr/bin/env python3
"""Les EVENEMENTS de la sentinelle `main-red` : la retenue posee, la retenue
levee -- en lignes destinees au tableau `workspace`.

**Pourquoi ce module existe** (demande du coordinateur `myia-ai-01:CoursIA`,
30/12/2026) : la sentinelle a arrete toutes les fusions pendant trois heures
sans prevenir personne. La retenue elle-meme est un fichier (`hold.txt`) : un
etat de machine, lisible par les fusions, invisible de tous. Ce module rend
les deux TRANSITIONS observables -- la POSE et la LEVEE -- et les rend
**postables** : une ligne, un seul texte, que la lane copie sur le tableau
`workspace`.

**Ce qu'il ne fait pas** : il ne poste rien. Aucun script du depot n'ecrit
sur un dashboard RooSync -- le canal est le MCP, tenu par les agents. Ce
module produit l'evenement, l'ecrit, et rend la ligne ; l'agent poste, puis
acquitte.

**Ou il vit** : a cote de la retenue (`hold.txt`), donc a cote du journal de
`merge_ready` : meme machine, meme duree de vie. Les acquittements suivent
la meme regle (`evenements.acq`).

**Le contrat de la ligne** : une transition = UNE ligne, et la ligne dit ce
qui s'est passe (le commit, le check, le test), pourquoi elle compte (les
fusions sont retenues / elles reprennent), et ou reparer (`#issue`). La
ligne est le seul texte a poster : ni un rapport, ni un JSON a traduire.
"""
from __future__ import annotations

import argparse
import json
import os
from datetime import UTC, datetime
from pathlib import Path
from typing import Callable, Iterable

#: La retenue est POSEE : `main` est rouge, les fusions sont retenues.
POSE = "pose"
#: La retenue est LEVEE : `main` est vert, les fusions reprennent.
LEVEE = "levee"

#: Le journal des evenements, a cote de la retenue.
EVENEMENTS_FILENAME = "evenements.jsonl"
#: Les ids des evenements deja postes sur le tableau.
ACQUITTEMENTS_FILENAME = "evenements.acq"


def hold_par_defaut() -> Path:
    """La retenue par defaut : a cote du journal de `merge_ready`.

    Le chemin est derive comme celui de `merge_ready.default_journal_path()`
    (meme base, meme dossier). Un test compare les deux : la derive serait
    silencieuse.
    """
    base = Path(os.environ.get("LOCALAPPDATA") or Path.home() / "AppData" / "Local")
    return base / "CoursIA" / "merge_ready" / "hold.txt"


def chemin_evenements(hold_path: Path) -> Path:
    """Le journal des evenements : a cote de la retenue."""
    return hold_path.parent / EVENEMENTS_FILENAME


def chemin_acquittements(hold_path: Path) -> Path:
    """Le fichier des acquittements : a cote de la retenue."""
    return hold_path.parent / ACQUITTEMENTS_FILENAME


def transition(avant: Iterable[str], apres: Iterable[str],
               est_posee: Callable[[str], bool]) -> str | None:
    """La transition de la retenue entre deux etats du fichier.

    `POSE` si une retenue est **apparue**, `LEVEE` si elle a **disparu**,
    `None` si rien n'a bouge (la retenue etait deja posee, ou ne l'a jamais
    ete). La comparaison porte sur les lignes de la retenue seule : les
    retenues des autres (le coordinateur) ne sont pas des evenements de la
    sentinelle.
    """
    a = any(est_posee(ligne) for ligne in avant)
    b = any(est_posee(ligne) for ligne in apres)
    if b and not a:
        return POSE
    if a and not b:
        return LEVEE
    return None


def enregistrer(hold_path: Path, kind: str, **champs: object) -> dict:
    """Ecrit l'evenement (une ligne JSON) et le rend.

    `kind` vaut `POSE` ou `LEVEE`. Les champs libres (sha, check,
    conclusion, test, issue) sont copies tels quels : l'evenement garde la
    trace, la ligne de tableau se lit, mais rien n'est calcule ici.
    """
    ts = datetime.now(UTC).strftime("%Y-%m-%dT%H:%M:%SZ")
    sha = str(champs.get("sha") or "sans-sha")[:9]
    compact = ts.replace("-", "").replace(":", "")
    evenement = {"id": f"{kind}-{compact}-{sha}", "kind": kind, "ts": ts,
                 **champs}
    chemin = chemin_evenements(hold_path)
    chemin.parent.mkdir(parents=True, exist_ok=True)
    with chemin.open("a", encoding="utf-8") as flux:
        flux.write(json.dumps(evenement, ensure_ascii=False, sort_keys=True) + "\n")
    return evenement


def ligne_de_dashboard(evenement: dict) -> str:
    """La ligne UNIQUE a poster sur le tableau `workspace`.

    Le texte porte son marqueur (`[WARN]` a la pose, `[INFO]` a la levee) :
    l'agent la copie telle quelle, et le tag `INFO` du dashboard l'encadre.
    """
    kind = evenement.get("kind")
    sha = str(evenement.get("sha") or "")[:9]
    check = evenement.get("check") or "check non nomme"
    if kind == POSE:
        test = evenement.get("test") or "test non identifie"
        issue = evenement.get("issue")
        ou_reparer = f" ; issue de reparation #{issue}" if issue else ""
        return (f"[WARN] sentinelle main-red -- POSEE -- main rouge au commit "
                f"{sha} (check {check} : {test}) -- les fusions restent "
                f"retenues{ou_reparer}.")
    return (f"[INFO] sentinelle main-red -- LEVEE -- main vert au commit "
            f"{sha} (check {check}) -- la retenue est levee, les fusions "
            f"reprennent.")


def lire_evenements(hold_path: Path) -> list[dict]:
    """Les evenements ecrits, dans l'ordre. Une ligne illisible est ignoree."""
    chemin = chemin_evenements(hold_path)
    if not chemin.exists():
        return []
    evenements = []
    for ligne in chemin.read_text(encoding="utf-8").splitlines():
        ligne = ligne.strip()
        if not ligne:
            continue
        try:
            evenements.append(json.loads(ligne))
        except json.JSONDecodeError:
            continue
    return evenements


def ids_acquittes(hold_path: Path) -> set[str]:
    """Les ids des evenements deja postes (acquittes)."""
    chemin = chemin_acquittements(hold_path)
    if not chemin.exists():
        return set()
    try:
        acquis = json.loads(chemin.read_text(encoding="utf-8"))
    except json.JSONDecodeError:
        return set()
    return {str(x) for x in acquis} if isinstance(acquis, list) else set()


def evenements_en_attente(hold_path: Path) -> list[dict]:
    """Les evenements ecrits et NON acquittes : ceux qui restent a poster."""
    acquis = ids_acquittes(hold_path)
    return [e for e in lire_evenements(hold_path)
            if str(e.get("id")) not in acquis]


def acquitter(hold_path: Path, ids: Iterable[str] | None = None) -> list[str]:
    """Marque des evenements comme POSTES (apres le POST effectif).

    Sans `ids`, acquitte tous les evenements en attente. Un id inconnu du
    journal est ignore : l'acquittement n'invente pas d'evenement.
    """
    connus = {str(e.get("id")) for e in lire_evenements(hold_path)}
    if ids is None:
        a_acquitter = [str(e.get("id")) for e in evenements_en_attente(hold_path)]
    else:
        a_acquitter = [str(i) for i in ids if str(i) in connus]
    if not a_acquitter:
        return []
    acquis = sorted(ids_acquittes(hold_path) | set(a_acquitter))
    chemin = chemin_acquittements(hold_path)
    chemin.parent.mkdir(parents=True, exist_ok=True)
    chemin.write_text(json.dumps(acquis, ensure_ascii=False), encoding="utf-8")
    return a_acquitter


def main(argv: list[str] | None = None) -> int:
    """La CLI : les lignes a poster, ou l'acquittement apres le POST."""
    analyseur = argparse.ArgumentParser(
        description="Evenements de la sentinelle main-red : lignes a poster "
                    "sur le tableau workspace.")
    analyseur.add_argument("--hold", default=None,
                            help="le fichier de retenues (par defaut, celui "
                                 "de la machine)")
    analyseur.add_argument("--acq", action="store_true",
                            help="acquitter les evenements en attente "
                                 "(apres le POST)")
    analyseur.add_argument("--json", action="store_true",
                            help="sortie JSON brute (les evenements)")
    args = analyseur.parse_args(argv)
    hold_path = Path(args.hold) if args.hold else hold_par_defaut()
    if args.acq:
        acquittes = acquitter(hold_path)
        print(f"{len(acquittes)} evenement(s) acquitte(s)")
        return 0
    en_attente = evenements_en_attente(hold_path)
    if args.json:
        print(json.dumps(en_attente, ensure_ascii=False, indent=2))
        return 0
    for evenement in en_attente:
        print(ligne_de_dashboard(evenement))
    return 0


if __name__ == "__main__":  # pragma: no cover
    raise SystemExit(main())
