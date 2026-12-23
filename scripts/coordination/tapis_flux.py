#!/usr/bin/env python3
"""Le flux declare (#29540, T3-c) -- D.4 point 3 du plan de consolidation.

Un flux est un **tampon de type `flux: N%`** pose par un siege de coordination,
avec un motif et une echeance, pour la densite ou un marathon : la ou le
tapis refuse normalement une **file profonde** (des grains hors du tirage), le
flux l'autorise, et **la part qu'il occupe est mesuree sur les fusions**.

Deux choses dans cette tranche, et une qui n'y est pas :

- la **declaration** : la grammaire du marqueur, sa validation (siege de
  coordination, part dans 1..100, motif et echeance presents, date
  existante), et la lecture du fil -- le dernier marqueur gagne, comme pour le
  tampon ;
- la **mesure** : la part du flux sur les fusions de la fenetre (24 h par
  defaut), **hors producteurs bonus** (la meme regle que l'alarme de
  concentration, D.4 point 4), d'apres l'historique des PR effectives ;
- **pas** l'autorisation elle-meme : le tirage qui acceptera la file profonde
  sous flux declare est la tranche suivante, qui lira ce module.

La grammaire du marqueur est celle du tampon -- **une seule source**, jamais une
copie : `tapis_tampon.evenements()` lit les marqueurs `[TAMPON]`, et le flux
en est un cas particulier (un tampon qui porte un champ `flux:`). La liste
blanche des sieges qui posent un tampon est celle de `tapis_tampon` aussi.

Un marqueur de flux **ne retient pas** l'issue : un flux qui porte un champ
`flux:` et **aucun** champ de tampon (`prochain:` / `cadence:` / `attend:` /
`retire`) n'est pas un tampon. `tapis_tampon.decision()` l'**ecarte** : il ne
decide de rien, et pose *apres* une retenue il ne l'annule pas -- le tampon
decide toujours. Un flux qui porte *aussi* un champ de tampon reste un
tampon. Le tapis continue donc de tirer cette issue comme si le flux
n'existait pas -- c'est exactement le comportement voulu : le flux **ajoute**
de la profondeur, il ne retient rien.

Usage :
    # une issue : la declaration lue dans son fil, et la part mesuree
    python scripts/coordination/tapis_flux.py --issue 29540
    # plusieurs issues, sortie machine
    python scripts/coordination/tapis_flux.py --issue 29540 --issue 31742 --json
    # la part seule, sur une fenetre de 48 h
    python scripts/coordination/tapis_flux.py --issue 29540 --fenetre 48

Sortie : 0 = mesure produite et concluante ; 2 = erreur d'invocation (aucun
flux declare, fil illisible) ou mesure impossible (denominateur nul, famille
inconnue).
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from datetime import UTC, datetime, timedelta
from pathlib import Path

try:  # execute comme module de paquet (tests) ou par chemin (CLI)
    import tapis_alarme
    import tapis_tampon
except ImportError:  # pragma: no cover - chemin de paquet
    from coordination import tapis_alarme, tapis_tampon

DEPOT = "jsboige/CoursIA"

#: L'echeance du flux : ``echeance: 2027-01-31``. Le tampon du plan ecrit
#: ``prochain:`` pour la retenue ; un flux a la sienne, sinon la levee est
#: jamais mesuree. L'orthographe accentuee est acceptee aussi : le marqueur
#: est ecrit a la main, par un humain.
_ECHEANCE_RE = re.compile(r"\b[eé]ch[eé]ance\s*:\s*(\d{4})-(\d{2})-(\d{2})", re.IGNORECASE)
#: La part maximale : au-dela, le marqueur est illisible (une faute de frappe).
_PART_MAX = 100


def _iso(d: datetime) -> str:
    return d.astimezone(UTC).strftime("%Y-%m-%dT%H:%M:%SZ")


def _dt(texte: str | None) -> datetime:
    try:
        d = datetime.fromisoformat((texte or "").replace("Z", "+00:00"))
    except ValueError:
        return datetime.min.replace(tzinfo=UTC)
    return d if d.tzinfo else d.replace(tzinfo=UTC)


def _journal(numero: int, ev, verdict: str, motif: str) -> dict:
    return {"numero": numero, "quand": _iso(ev.quand) if ev else None,
            "lane": ev.lane if ev else None, "verdict": verdict, "motif": motif}


def evenements(numero: int, commentaires: list[dict]) -> list:
    """Les marqueurs `[TAMPON]` qui portent un champ `flux:`, dans l'ordre du fil.

    La lecture est celle de `tapis_tampon.evenements()` -- memes fences, meme
    ordre, meme decoration ; seule la selection change.
    """
    return [e for e in tapis_tampon.evenements(numero, commentaires)
            if tapis_tampon.part_flux(e.reste) is not None]


def _part(reste: str) -> int | None:
    return tapis_tampon.part_flux(reste)


def _echeance(reste: str) -> tuple[str | None, str | None]:
    """La date d'echeance du flux, et le motif de son illisibilite."""
    m = _ECHEANCE_RE.search(reste)
    if not m:
        return None, "echeance absente : une levee jamais mesuree n'est pas un flux"
    an, mois, jour = (int(x) for x in m.groups())
    try:
        return datetime(an, mois, jour, tzinfo=UTC).strftime("%Y-%m-%d"), None
    except ValueError:
        return None, f"echeance illisible ({m.group(0)}) : la date n'existe pas"


def decision(evts: list, maintenant: datetime) -> tuple[dict | None, list[dict]]:
    """La decision du dernier marqueur de flux, et le journal (ignore compris).

    Le dernier marqueur gagne, comme pour le tampon : un flux remplace le flux
    qui le precedait, et c'est lui qui vaut.
    """
    if not evts:
        return None, []
    dernier = evts[-1]
    if dernier.lane is None:
        return None, [_journal(dernier.numero, dernier, "ignore",
                               "lane illisible : un flux sans lane ne peut pas etre autorise")]
    if dernier.lane not in tapis_tampon.LANES_AUTORISEES:
        return None, [_journal(dernier.numero, dernier, "ignore",
                               f"lane {dernier.lane} non autorisee : seuls les trois sieges "
                               "de coordination posent un tampon")]

    reste = dernier.reste
    part = _part(reste)
    if part is None:
        return None, [_journal(dernier.numero, dernier, "ignore",
                               "part illisible : le champ flux: ne porte pas de pourcentage")]
    if part > _PART_MAX:
        return None, [_journal(dernier.numero, dernier, "ignore",
                               f"part hors bornes ({part} %) : la part d'un flux est "
                               f" comprise entre 1 et {_PART_MAX} %")]
    motif = tapis_tampon.motif(reste)
    if not motif:
        return None, [_journal(dernier.numero, dernier, "ignore",
                               "motif absent : un flux sans motif n'est pas arbitrable")]
    echeance, pb = _echeance(reste)
    if echeance is None:
        return None, [_journal(dernier.numero, dernier, "ignore", pb or "echeance illisible")]
    if part == 0:
        return None, [_journal(dernier.numero, dernier, "retire",
                               "le dernier flux retire la declaration (part 0 %)")]

    d: dict = {"source": "flux", "lane": dernier.lane, "quand": _iso(dernier.quand),
               "part": part, "part_pct": round(part / 100, 4), "motif": motif,
               "echeance": echeance}
    # Le flux est valable *jusqu'au* jour d'echeance inclus : il expire a la
    # fin de ce jour, pas a son commencement.
    d["expire"] = (_dt(echeance + "T00:00:00Z") + timedelta(days=1)) <= maintenant
    return d, [_journal(dernier.numero, dernier, "lu",
                        f"flux declare a {part} % jusqu'au {echeance}"
                        + (" (echeance passee)" if d["expire"] else ""))]


def decisions(par_issue: dict[int, list[dict]], maintenant: datetime
              ) -> tuple[dict[int, dict], list[dict]]:
    """Les decisions de flux par issue, et le journal de tous les marqueurs lus."""
    out: dict[int, dict] = {}
    journal: list[dict] = []
    for numero, commentaires in par_issue.items():
        d, j = decision(evenements(numero, commentaires), maintenant)
        journal += j
        if d is not None:
            out[int(numero)] = d
    return out, journal


# --- la mesure de la part ------------------------------------------------------

def _moins_heures(maintenant: datetime, heures: int) -> datetime:
    return maintenant - timedelta(hours=int(heures))


def mesurer_part(recentes: dict, maintenant: datetime, heures: int,
                 cibles: set[int]) -> dict:
    """La part du flux sur les fusions de la fenetre.

    ``recentes`` : l'historique du tapis -- entrees ``[quand, cibles]`` (forme
    anterieure a T3-b) ou ``[quand, cibles, siege]`` ; ``cibles`` : les issues
    que le flux couvre (l'issue declaree et sa famille).

    Le denominateur est le meme que celui de l'alarme : les **producteurs
    bonus** sont ecartes, parce que ce qui se mesure est la flotte.
    """
    seuil = _moins_heures(maintenant, heures)
    total = 0
    bonus = 0
    inconnus = 0
    couvertes = 0
    for entree in recentes.values():
        if entree[0] < _iso(seuil):
            continue
        total += 1
        siege = entree[2] if len(entree) > 2 else None
        if siege is None:
            inconnus += 1
        elif tapis_alarme.est_producteur_bonus(siege):
            bonus += 1
            continue
        if cibles & {int(n) for n in entree[1]}:
            couvertes += 1
    denom = total - bonus
    return {"heures": heures, "fusions": total, "hors_bonus": denom,
            "bonus_ecartes": bonus, "sieges_inconnus": inconnus,
            "fusions_du_flux": couvertes,
            "part": round(couvertes / denom, 4) if denom else 0.0}


def famille(parents: dict[int, int | None], numero: int) -> set[int]:
    """L'issue declaree et les issues dont elle est le parent.

    Un flux pose sur un EPIC couvre sa famille ; un flux pose sur une issue
    simple ne couvre qu'elle.
    """
    cibles = {numero}
    cibles |= {n for n, parent in (parents or {}).items() if parent == numero}
    return cibles


def verdict(declaration: dict, mesure: dict, *, famille_complete: bool = True) -> dict:
    """Le verdict : la part mesuree tient-elle sous la part declaree ?

    Une part mesuree **au-dessus** de la part declaree n'est pas un echec de
    mesure : c'est le signal que le flux occupe plus que sa part -- il faut
    alors reduire la profondeur ou lever la declaration.

    Deux etats de non-conclusion, qu'on ne confond jamais avec « dans la
    part » :

    - ``impossible`` : le denominateur est nul (0 fusion sur 0) -- la part
      n'est pas definie, la mesure n'a pas produit de nombre ;
    - ``famille_inconnue`` : la table des parents est illisible, la famille du
      flux n'est pas connue -- la part mesuree est un **minimum**, on ne peut
      pas conclure qu'elle tient sous la part declaree.
    """
    declaree = declaration.get("part_pct") or 0.0
    mesuree = mesure.get("part") or 0.0
    if declaration.get("expire"):
        etat = "expire"
    elif not mesure.get("hors_bonus"):
        etat = "impossible"
    elif mesuree > declaree:
        etat = "au_dessus"
    elif not famille_complete:
        etat = "famille_inconnue"
    else:
        etat = "dans_la_part"
    return {"etat": etat, "part_declaree": declaree, "part_mesuree": mesuree,
            "fusions_du_flux": mesure.get("fusions_du_flux", 0),
            "hors_bonus": mesure.get("hors_bonus", 0),
            "famille_complete": famille_complete}


# --- la lecture du fil ----------------------------------------------------------

def _gh(argv: list[str], timeout: int = 120) -> str:
    p = subprocess.run(["gh", *argv], capture_output=True, text=True, check=False,
                       encoding="utf-8", timeout=timeout)
    if p.returncode != 0:
        raise RuntimeError((p.stderr or p.stdout or "gh").strip()[:300])
    return p.stdout


def commentaires_gh(numero: int, lire=None) -> list[dict]:
    """Les commentaires d'une issue, lus de GitHub."""
    lire = lire or _gh
    brut = lire(["api", "-X", "GET", f"repos/{DEPOT}/issues/{numero}/comments",
                 "-f", "per_page=100", "--paginate", "--slurp"])
    pages = json.loads(brut) or []
    return [c for p in pages for c in (p if isinstance(p, list) else [p])]


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description="Les flux declares du tapis et leur part mesuree.")
    p.add_argument("--issue", type=int, action="append", default=[],
                   help="issue (a repeter) dont le fil porte un flux declare")
    p.add_argument("--fenetre", type=int, default=24,
                   help="fenetre de mesure des fusions, en heures (defaut 24)")
    p.add_argument("--json", action="store_true", help="sortie machine")
    args = p.parse_args(argv)
    if not args.issue:
        p.print_usage()
        print("aucune issue : rien a mesurer", file=sys.stderr)
        return 2

    maintenant = datetime.now(UTC)
    try:
        # noqa: PLC0415 - cycle evite (tapis_simple importe ce module)
        from tapis_simple import lister_parents, lire_historique, store_dir

        dossier = store_dir()
        etat = lire_historique(dossier)
        recentes = etat.get("recentes") or {}
    except (RuntimeError, OSError, ValueError) as exc:
        print(f"historique illisible : {exc}", file=sys.stderr)
        return 2

    # La famille d'un flux (les filles de l'issue declaree) vient de la table
    # fille -> parent des issues ouvertes -- `lire_historique` ne la rend pas.
    # Table illisible : la famille n'est pas connue, la part mesuree sera un
    # minimum, et le verdict le dira (famille_inconnue) au lieu de conclure.
    try:
        table = lister_parents()
    except (RuntimeError, OSError, ValueError, subprocess.SubprocessError) as exc:
        table = None
        print(f"table des parents illisible : {exc}", file=sys.stderr)
    parents = dict(table) if table is not None else {}
    famille_complete = table is not None
    if not famille_complete:
        print("table des parents illisible : la famille du flux n'est pas connue, "
              "la part mesuree sera un minimum", file=sys.stderr)

    par_issue: dict[int, list[dict]] = {}
    pannes: list[dict] = []
    for numero in args.issue:
        try:
            par_issue[numero] = commentaires_gh(numero)
        except (RuntimeError, ValueError, subprocess.SubprocessError, OSError) as exc:
            pannes.append({"numero": numero, "cause": str(exc)})
            continue
    declarations, journal = decisions(par_issue, maintenant)

    sortie = {"mesure_a": _iso(maintenant), "fenetre": args.fenetre,
              "famille_complete": famille_complete,
              "flux": [], "journal": journal, "pannes": pannes}
    for numero in args.issue:
        declaration = declarations.get(numero)
        if not declaration:
            continue
        cibles = famille(parents, numero)
        mesure = mesurer_part(recentes, maintenant, args.fenetre, cibles)
        v = verdict(declaration, mesure, famille_complete=famille_complete)
        sortie["flux"].append({"issue": numero, "declaration": declaration,
                               "cibles": sorted(cibles), "mesure": mesure, "verdict": v})

    if args.json:
        print(json.dumps(sortie, ensure_ascii=False, indent=1))
    else:
        for panne in pannes:
            print(f"fil illisible : #{panne['numero']} ({panne['cause']})")
        if not sortie["flux"]:
            if not pannes:
                print("aucun flux declare sur ces issues")
        for f in sortie["flux"]:
            d, v = f["declaration"], f["verdict"]
            print(f"#{f['issue']} : flux de {d['part']} % jusqu'au {d['echeance']} "
                  f"({d['lane']}) -- {d['motif']}")
            print(f"    mesure sur {args.fenetre} h : {v['fusions_du_flux']} fusions sur "
                  f"{v['hors_bonus']} hors bonus = {v['part_mesuree']:.1%} "
                  f"(declare {v['part_declaree']:.0%}) -> {v['etat']}")
            if v["etat"] == "famille_inconnue":
                print("    famille inconnue : la part mesuree est un minimum, "
                      "on ne peut pas conclure")
            if v["etat"] == "impossible":
                print("    mesure impossible : aucune fusion hors bonus sur la fenetre")
    if not sortie["flux"] or pannes:
        return 2
    if any(f["verdict"]["etat"] in ("impossible", "famille_inconnue")
           for f in sortie["flux"]):
        return 2
    return 0


if __name__ == "__main__":  # pragma: no cover
    sys.exit(main())
