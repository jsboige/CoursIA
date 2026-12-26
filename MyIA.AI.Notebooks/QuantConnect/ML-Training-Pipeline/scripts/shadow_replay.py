"""Suivi en ombre (#18923, experience 5c de #18907) : geler des candidates, les rejouer chaque mois.

Principe (body de #18923) :

1. **Geler** : a une date D, une candidate entre dans le registre avec le SHA du commit, ses
   parametres et D. Son code ne change plus.
2. **Rejouer** : chaque mois, chaque candidate gelee est rejouee de D a la date du passage, avec
   son code gele ; une ligne s'ajoute au CSV.
3. **Ne rien retirer** : une candidate qui perd reste suivie. La modifier cree une **nouvelle**
   candidate (nouvel identifiant, nouveau D) ; l'ancienne continue d'etre rejouee.

Une candidate dont **aucun passage ne peut aboutir** (projet QC dans l'espace sponsorise, fin
de backtest ramenee a J-90 ; contrat de lecture des dates non respecte) n'est pas retiree du
registre -- la regle 3 est intacte -- : elle est exclue du plan par une liste en **ajout seul**,
`shadow/retired.json` (identifiant, motif, reference de l'issue, date de la decision). Le
registre et `passes.csv` ne bougent jamais ; la liste se consulte et se complete (#32179).

Ce module rend ces trois regles mecaniques :

- chaque entree du registre porte une empreinte de ses champs ; `validate` refuse une entree
  modifiee apres coup, un identifiant en double, et une ligne de CSV dont la candidate a disparu
  du registre ;
- le CSV ne s'ecrit qu'en ajout, une ligne par candidate et par mois de passage ;
- le rejeu local execute le point d'entree **tel qu'il etait au SHA gele**, dans un worktree
  detache, jamais le code courant.

Point d'entree d'une candidate locale : `chemin/vers/module.py:fonction`, relatif a la racine du
depot. La fonction recoit `start` et `end` (dates ISO) et les parametres du registre, et rend un
dictionnaire :

- `dates` : les seances, au format ISO ;
- `net_returns` : les rendements journaliers nets de frais, un par seance ;
- `turnover` : la rotation journaliere (fraction de l'equite echangee), un par seance ;
- `fees` : le cout de transaction cumule sur la periode, en fraction de l'equite de depart.

Le module peut aussi declarer `symbols(**params)` : les lignes Yahoo que le passage telecharge.
`freeze` la lit au SHA gele et refuse la candidate si une ligne ne cote plus (`dead_lines`,
#34206).

Sharpe, CAGR et pire baisse viennent de `strategy_metrics.py`, le module partage avec le verdict
de la 5a (`voltarget_strategy_verdict.py`, #18943) :
Sharpe = moyenne / ecart-type (ddof=1) * sqrt(252) des rendements nets, taux sans risque nul ;
CAGR = produit des (1 + r) a la puissance 1 / annees, moins 1, les annees etant les jours
calendaires entre la premiere et la derniere seance divises par 365,25 ; pire baisse = minimum
de equite / maximum courant - 1.

Rejeu QuantConnect, en deux temps autour du MCP (l'API QC ne s'appelle que par lui) :

1. `plan-qc` extrait du depot les fichiers du projet **au SHA gele** (hors tests du depot,
   `qc_project_file`), et ecrit un plan : projet QC dedie, empreintes des fichiers, parametres
   (`start` = D, `end` = date du passage), nom du backtest, plage du graphique a lire ;
2. l'operateur pousse ces fichiers par le MCP, lance le backtest avec ces parametres, attend
   `completed: true`, puis enregistre la sortie de `read_backtest` et le graphique `shadow` lu
   par `read_backtest_chart` (#18939) dans le dossier du plan, avec le graphique `Benchmark`
   qui temoigne de la publication des seances (#27482) ;
3. `ingest-qc` relit ces fichiers et rend la meme ligne de CSV que le rejeu local.

Une candidate QC ne se gele qu'apres un backtest de controle sur son projet, termine a la date
du gel (`qc_freeze_control`) : un projet dont le backtest s'arrete avant ce jour ou ne cote
aucun benchmark produirait des passages tous refuses, et le defaut ne se verrait qu'au premier
passage, un mois apres le gel (#28997).

Point d'entree d'une candidate QC : `chemin/du/projet:identifiant_du_projet_QC`. Contrat de la
candidate : voir `shadow/qc_example/main.py` et `shadow/README.md`.
"""
from __future__ import annotations

import argparse
import csv
import datetime as dt
import functools
import hashlib
import json
import subprocess
import sys
import tempfile
from pathlib import Path
from zoneinfo import ZoneInfo

import numpy as np

from strategy_metrics import cagr, max_drawdown, sharpe

REGISTRY_FIELDS = ("id", "kind", "sha", "frozen_on", "entrypoint", "params", "fee_model")
KINDS = ("local", "qc")
CSV_COLUMNS = ["candidate", "sha", "frozen_on", "pass_date", "period_end", "n_days",
               "sharpe_net", "cagr", "max_drawdown", "turnover", "fees", "fee_model"]
FAILURE_COLUMNS = ["candidate", "sha", "pass_date", "recorded_at", "cause"]


# ---------------------------------------------------------------- registre

def fingerprint(entry: dict) -> str:
    """Empreinte des champs geles d'une entree (16 premiers caracteres du sha256)."""
    frozen = {k: entry[k] for k in REGISTRY_FIELDS}
    blob = json.dumps(frozen, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
    return hashlib.sha256(blob.encode("utf-8")).hexdigest()[:16]


def load_registry(path: Path) -> list[dict]:
    if not path.exists():
        return []
    return json.loads(path.read_text(encoding="utf-8"))["candidates"]


def save_registry(path: Path, candidates: list[dict]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    text = json.dumps({"candidates": candidates}, indent=2, ensure_ascii=False) + "\n"
    path.write_text(text, encoding="utf-8", newline="\n")


def freeze(candidates: list[dict], *, id: str, kind: str, sha: str, frozen_on: str,
           entrypoint: str, params: dict, fee_model: str) -> dict:
    """Ajoute une candidate gelee. Refuse un identifiant deja present : une modification
    est une nouvelle candidate, avec un nouvel identifiant."""
    if kind not in KINDS:
        raise ValueError(f"kind must be one of {KINDS}, got {kind!r}")
    if any(c["id"] == id for c in candidates):
        raise ValueError(f"candidate {id!r} already frozen; a change needs a new id")
    dt.date.fromisoformat(frozen_on)
    entry = {"id": id, "kind": kind, "sha": sha, "frozen_on": frozen_on,
             "entrypoint": entrypoint, "params": params, "fee_model": fee_model}
    entry["fingerprint"] = fingerprint(entry)
    candidates.append(entry)
    return entry


def validate(candidates: list[dict], rows: list[dict]) -> list[str]:
    """Rend la liste des violations (vide = registre et CSV conformes)."""
    problems = []
    seen = set()
    for c in candidates:
        if c["id"] in seen:
            problems.append(f"duplicate id {c['id']!r}")
        seen.add(c["id"])
        if c.get("fingerprint") != fingerprint(c):
            problems.append(f"{c['id']}: fields changed after freezing (fingerprint mismatch)")
    by_id = {c["id"]: c for c in candidates}
    months = set()
    for r in rows:
        c = by_id.get(r["candidate"])
        if c is None:
            problems.append(f"{r['candidate']}: replayed but missing from the registry")
            continue
        if (r["sha"], r["frozen_on"]) != (c["sha"], c["frozen_on"]):
            problems.append(f"{r['candidate']}: CSV row {r['pass_date']} does not match the frozen sha/D")
        key = (r["candidate"], r["pass_date"][:7])
        if key in months:
            problems.append(f"{r['candidate']}: two passes in month {key[1]}")
        months.add(key)
    return problems


# ---------------------------------------------------------------- CSV et echeances

def load_rows(path: Path) -> list[dict]:
    if not path.exists():
        return []
    with path.open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


def append_row(path: Path, row: dict) -> None:
    """Ajoute une ligne ; refuse un second passage de la meme candidate dans le meme mois."""
    month = row["pass_date"][:7]
    if any(r["candidate"] == row["candidate"] and r["pass_date"][:7] == month
           for r in load_rows(path)):
        raise ValueError(f"{row['candidate']} already replayed in {month}")
    _append_csv(path, CSV_COLUMNS, row)


def append_failure(path: Path, candidate: dict, pass_date: str, cause: str) -> None:
    """Ajoute une ligne d'echec : un passage local qui n'a rien rendu laisse ainsi une trace
    lisible par une machine (#34206). Chaque tentative a sa ligne ; un rejeu reussi n'efface rien."""
    now = dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    _append_csv(path, FAILURE_COLUMNS, {"candidate": candidate["id"], "sha": candidate["sha"],
                                        "pass_date": pass_date, "recorded_at": now, "cause": cause})


def _append_csv(path: Path, columns: list[str], row: dict) -> None:
    new = not path.exists()
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("a", encoding="utf-8", newline="") as f:
        w = csv.DictWriter(f, fieldnames=columns, lineterminator="\n")
        if new:
            w.writeheader()
        w.writerow({k: row[k] for k in columns})


def due(candidates: list[dict], rows: list[dict], pass_date: str,
        retired: list[dict] | None = None) -> list[dict]:
    """Candidates a rejouer au passage `pass_date` : gelees avant cette date, sans ligne ce mois-ci.

    Les candidates retirees (liste en ajout seul, `shadow/retired.json`) sont exclues : elles
    restent au registre -- le protocole ne retire jamais rien -- mais aucun passage ne peut
    aboutir (projet QC dans l'espace sponsorise, contrat de lecture des dates) : les planifier
    couterait des appels MCP pour un resultat refuse (#32179).
    """
    month = pass_date[:7]
    done = {r["candidate"] for r in rows if r["pass_date"][:7] == month}
    excluded = {e["id"] for e in (retired or [])}
    return [c for c in candidates
            if c["frozen_on"] < pass_date and c["id"] not in done and c["id"] not in excluded]


# ---------------------------------------------------------------- candidates retirees

# Une candidate gelee ne disparait jamais du registre : le registre ne retire rien (README,
# regle 3). Une candidate qu'aucun passage ne peut aboutir est donc exclue du plan par une liste
# a part, en AJOUT SEUL : `shadow/retired.json` porte, pour chaque candidate exclue, son
# identifiant, son motif, la reference de l'issue qui a etabli le motif, et la date de la
# decision. Le registre et `passes.csv` restent intacts ; la liste se consulte, se complete, ne
# se reecrit jamais (#32179).

RETIRED_FIELDS = ("id", "reason", "issue", "date")


def load_retired(path: Path) -> list[dict]:
    """Liste des candidates exclues du plan. Un fichier absent = liste vide."""
    if not path.exists():
        return []
    data = json.loads(path.read_text(encoding="utf-8"))
    entries = data["retired"] if isinstance(data, dict) else data
    if not isinstance(entries, list):
        raise ValueError(f"{path}: expected a list of retired candidates")
    return entries


def save_retired(path: Path, entries: list[dict]) -> None:
    """Ecrit la liste des candidates retirees (LF, UTF-8 sans BOM)."""
    path.parent.mkdir(parents=True, exist_ok=True)
    text = json.dumps({"retired": entries}, indent=2, ensure_ascii=False) + "\n"
    path.write_text(text, encoding="utf-8", newline="\n")


def validate_retired(retired: list[dict], candidates: list[dict]) -> list[str]:
    """Violations de la liste des candidates retirees (vide = liste conforme).

    Une candidate retiree doit exister au registre : la liste ne peut pas exclure une candidate
    que le registre ignore, sinon l'exclusion planquerait une faute de frappe. Une candidate ne
    peut pas y figurer deux fois, ni porter un champ manquant, ni une date illisible.
    """
    problems = []
    known = {c["id"] for c in candidates}
    seen = set()
    for entry in retired:
        cid = entry.get("id", "<sans identifiant>")
        for field in RETIRED_FIELDS:
            if field not in entry:
                problems.append(f"retrait {cid}: champ manquant {field!r}")
        if cid in seen:
            problems.append(f"retrait {cid}: candidate retiree deux fois")
        seen.add(cid)
        if cid not in known:
            problems.append(f"retrait {cid}: candidate absente du registre")
        if "date" in entry:
            try:
                dt.date.fromisoformat(entry["date"])
            except (TypeError, ValueError):
                problems.append(f"retrait {cid}: date {entry['date']!r} illisible")
    return problems


def append_retired(path: Path, entry: dict, candidates: list[dict]) -> dict:
    """Ajoute une candidate a la liste des retirees (en AJOUT SEUL : rien n'est retire ni modifie).

    Refuse un identifiant absent du registre et un identifiant deja retire.
    """
    problems = validate_retired([entry], candidates)
    if problems:
        raise ValueError("; ".join(problems))
    entries = load_retired(path)
    if any(e.get("id") == entry["id"] for e in entries):
        raise ValueError(f"candidate {entry['id']!r} already retired")
    entries.append(entry)
    save_retired(path, entries)
    return entry


# ---------------------------------------------------------------- metriques

def metrics(dates, net_returns, turnover, fees: float) -> dict:
    r = np.asarray(net_returns, dtype=float)
    if r.size < 2:
        raise ValueError("need at least two daily returns")
    years = (dt.date.fromisoformat(dates[-1]) - dt.date.fromisoformat(dates[0])).days / 365.25
    if years <= 0:
        raise ValueError("dates must span at least one calendar day")
    return {
        "n_days": int(r.size),
        # Ecart-type nul : Sharpe non defini, laisse vide dans le CSV.
        "sharpe_net": round(float(sharpe(r)), 4) if r.std(ddof=1) > 0 else None,
        "cagr": round(cagr(r, years), 4),
        "max_drawdown": round(max_drawdown(r), 4),
        "turnover": round(float(np.mean(np.asarray(turnover, dtype=float))), 6),
        "fees": round(float(fees), 6),
    }


# ---------------------------------------------------------------- rejeu local

def _git(repo: Path, *args: str) -> str:
    return subprocess.run(["git", "-C", str(repo), *args], check=True,
                          capture_output=True, text=True,
                          encoding="utf-8", errors="replace").stdout.strip()


# Le point d'entree tourne dans un processus a part, dont le seul chemin d'import est le dossier
# du module gele : un import voisin (`from realized_variance import ...`) ne peut pas tomber sur
# une version deja chargee du code courant.
_DRIVER = """
import importlib.util, json, os, sys
import numpy as np
req = json.load(sys.stdin)
sys.path.insert(0, os.path.dirname(req["module"]))
spec = importlib.util.spec_from_file_location("shadow_entry", req["module"])
module = importlib.util.module_from_spec(spec)
sys.modules["shadow_entry"] = module
spec.loader.exec_module(module)
function = getattr(module, req["function"], None) if req["optional"] else \
    getattr(module, req["function"])
out = None if function is None else function(**req["kwargs"])
def plain(v):
    if isinstance(v, dict):
        return {k: plain(x) for k, x in v.items()}
    if isinstance(v, np.ndarray):
        return v.tolist()
    if isinstance(v, np.generic):
        return v.item()
    if isinstance(v, (list, tuple)):
        return [plain(x) for x in v]
    return v
json.dump(plain(out), sys.stdout)
"""


def _call_frozen(repo: Path, candidate_id: str, sha: str, rel: str, function: str, kwargs: dict,
                 optional: bool = False):
    """Appelle `function` du module `rel` tel qu'il etait a `sha`, dans un worktree detache.
    `optional` rend None quand le module n'a pas cette fonction."""
    with tempfile.TemporaryDirectory(prefix="shadow-") as tmp:
        wt = Path(tmp) / "wt"
        _git(repo, "worktree", "add", "--detach", str(wt), sha)
        try:
            module_path = wt / rel
            request = {"module": str(module_path), "function": function, "kwargs": kwargs,
                       "optional": optional}
            proc = subprocess.run([sys.executable, "-c", _DRIVER],
                                  cwd=module_path.parent, input=json.dumps(request),
                                  capture_output=True, text=True,
                                  encoding="utf-8", errors="replace")
            if proc.returncode != 0:
                raise RuntimeError(f"{candidate_id}: frozen entrypoint failed:\n{proc.stderr}")
            return json.loads(proc.stdout)
        finally:
            _git(repo, "worktree", "remove", "--force", str(wt))


def run_frozen(repo: Path, candidate: dict, pass_date: str) -> dict:
    """Execute le point d'entree au SHA gele, de D a `pass_date`, dans un worktree detache."""
    if candidate["kind"] != "local":
        raise ValueError(f"{candidate['id']} is a {candidate['kind']} candidate, not local")
    rel, _, func = candidate["entrypoint"].partition(":")
    out = _call_frozen(repo, candidate["id"], candidate["sha"], rel, func,
                       {"start": candidate["frozen_on"], "end": pass_date, **candidate["params"]})
    n = len(out["net_returns"])
    if len(out["dates"]) != n or len(out["turnover"]) != n:
        raise ValueError(f"{candidate['id']}: dates, net_returns and turnover must have the same length")
    return out


def replay_local(repo: Path, candidate: dict, pass_date: str,
                 series_dir: Path | None = None) -> dict:
    """Rejoue une candidate locale et rend sa ligne de CSV (la serie journaliere va hors depot)."""
    out = run_frozen(repo, candidate, pass_date)
    row = {"candidate": candidate["id"], "sha": candidate["sha"],
           "frozen_on": candidate["frozen_on"], "pass_date": pass_date,
           "period_end": out["dates"][-1], "fee_model": candidate["fee_model"],
           **metrics(out["dates"], out["net_returns"], out["turnover"], out["fees"])}
    if series_dir is not None:
        series_dir.mkdir(parents=True, exist_ok=True)
        with (series_dir / f"{candidate['id']}_{pass_date}.csv").open(
                "w", encoding="utf-8", newline="") as f:
            w = csv.writer(f, lineterminator="\n")
            w.writerow(["date", "net_return", "turnover"])
            w.writerows(zip(out["dates"], out["net_returns"], out["turnover"]))
    return row


# ---------------------------------------------------------------- lignes d'une candidate locale

# Une seance est vivante pour une ligne si la ligne s'echange (volume non nul) ou si sa cloture
# change : une paire de change n'a pas de volume, un fonds peu traite n'a pas d'echange chaque
# jour. Yahoo prolonge la serie d'un fonds ferme par des clotures repetees de volume nul.
# Mesure du 2026-12-24 sur les douze lignes vivantes des rotations, 790 seances depuis
# 2023-12-01 : la plus longue suite sans seance vivante est de 3. `EQUA.PA` et `EGRO.PA`, fermees
# fin novembre 2026, avaient leurs cinq dernieres seances mortes au gel du 2026-12-01.
QUOTE_SESSIONS = 5
QUOTE_LEAD_DAYS = 45


def dead_lines(quotes: dict[str, list[tuple[str, float, float]]], frozen_on: str,
               sessions: int = QUOTE_SESSIONS) -> list[str]:
    """Lignes sans seance vivante parmi les `sessions` dernieres seances avant `frozen_on`.

    `quotes` : pour chaque ligne, ses seances triees (date ISO, cloture, volume). Les seances
    comptees sont l'union de celles des lignes : une serie qui s'arrete compte comme morte.
    """
    calendar = sorted({day for rows in quotes.values() for day, _, _ in rows if day < frozen_on})
    if not calendar:
        raise ValueError(f"aucune cotation lue avant {frozen_on}")
    gap = (dt.date.fromisoformat(frozen_on) - dt.date.fromisoformat(calendar[-1])).days
    if gap > QC_MAX_END_GAP_DAYS:
        raise ValueError(f"dernière cotation lue le {calendar[-1]}, {gap} jours avant {frozen_on}")
    window = set(calendar[-sessions:])
    dead = []
    for symbol, rows in quotes.items():
        live, previous = [], None
        for day, close, volume in rows:
            if day >= frozen_on:
                break
            if volume > 0 or (previous is not None and abs(close / previous - 1.0) > 1e-6):
                live.append(day)
            previous = close
        if not window & set(live):
            last = f"dernière séance vivante le {live[-1]}" if live else "aucune séance vivante lue"
            dead.append(f"{symbol} ({last})")
    return dead


def fetch_quotes(symbols: list[str], frozen_on: str) -> dict[str, list[tuple[str, float, float]]]:
    """Clotures et volumes Yahoo des `QUOTE_LEAD_DAYS` jours avant `frozen_on`."""
    from panier_loader import ensure_symbol

    first = (dt.date.fromisoformat(frozen_on) - dt.timedelta(days=QUOTE_LEAD_DAYS)).isoformat()
    quotes = {}
    with tempfile.TemporaryDirectory(prefix="shadow-quotes-") as tmp:
        for symbol in symbols:
            path = ensure_symbol(symbol, first, frozen_on, panier_dir=Path(tmp))
            rows = []
            if path is not None:
                with Path(path).open(encoding="utf-8", newline="") as f:
                    rows = [(r["Date"][:10], float(r["Close"]), float(r.get("Volume") or 0.0))
                            for r in csv.DictReader(f) if r["Close"]]
            quotes[symbol] = sorted(rows)
    return quotes


def check_quotes(repo: Path, candidate_id: str, sha: str, entrypoint: str, params: dict,
                 frozen_on: str) -> list[str] | None:
    """Lignes declarees par la candidate au SHA gele, toutes vivantes a D ; None si elle n'en
    declare pas. Une ligne qui ne cote plus leve ValueError : aucun passage n'aboutirait."""
    symbols = _call_frozen(repo, candidate_id, sha, entrypoint.partition(":")[0], "symbols",
                           params, optional=True)
    if symbols is None:
        return None
    dead = dead_lines(fetch_quotes(symbols, frozen_on), frozen_on)
    if dead:
        raise ValueError(f"{candidate_id}: ligne qui ne cote plus : {', '.join(dead)}")
    return symbols


# ---------------------------------------------------------------- rejeu QuantConnect

QC_CHART = "shadow"
QC_EQUITY_SERIES = [f"e{k}" for k in range(5)]
QC_RESERVED_PARAMS = ("start", "end")
QC_FILE_LIMIT = 64000   # caracteres par fichier de projet QC
# Fenetre maximale sans cloture pour les marches actions US : les fermetures
# consecutives ne depassent pas trois seances (week-end plus jour ferie). Sept jours
# calendaires couvrent le pire calendrier connu en gardant une marge : la derniere
# cloture d'un graphique complet est toujours plus recente que cela avant la date
# de passage (mesure : fs774 termine un vendredi pour un passage le mardi, 4 jours).
QC_MAX_END_GAP_DAYS = 7
# Temoin de la publication des seances : la cloture du benchmark, lue sur le graphique
# du meme nom. Lean recopie vers l'avant une barre journaliere qui n'est pas encore
# publiee, et le backtest mesure alors des seances plates (backtest 273d04de du
# 2026-11-20 : les barres du mercredi 18 et du jeudi 19 n'etaient pas publiees, passage
# accepte puis retire de #27480). Le graphique porte un point par jour de calendrier,
# a minuit New York, et le point du jour J porte la cloture de la derniere seance
# terminee : celui du samedi 14 novembre porte celle du vendredi 13, il n'y a pas de
# cloture du samedi. Un point repete donc celui de la veille apres un samedi, un
# dimanche ou un jour de marche ferme -- cas sains -- ou parce que la barre de la veille
# n'etait pas publiee. Ne comptent que les seances strictement avant la date du passage :
# les jours de semaine ou le marche actions US cote (`us_equity_closures` retire les jours
# feries et les fermetures exceptionnelles). Un jour ferie ne produit aucune barre, une
# barre en retard produit une barre recopiee : le calendrier les distingue, et une seule
# seance recopiee suffit au refus (#30061 -- un passage nominal du 02/12 lance avant la
# publication du 01/12 etait admis sous un seuil de deux).
# Deux ecarts entre points ne se lisent pas de meme : une fermeture connue, qui ne laisse
# passer que des samedis, des dimanches et des jours feries (avec ou sans point),
# continue la suite ; une seance sans point est une rupture de couverture, les seances du
# trou ne se lisent pas et la suite s'interrompt.
QC_BENCHMARK_CHART = "Benchmark"
QC_FROZEN_SESSIONS = 1
# Fermetures exceptionnelles de la NYSE hors calendrier annuel (deuil national) : listees a
# la main, a completer quand la bourse en annonce une.
US_EQUITY_SPECIAL_CLOSURES = frozenset({"2018-12-05", "2025-01-09"})
# Un graphique `Benchmark` a 0.0 sur tous ses points ne cote rien : le projet n'a pas de
# benchmark. C'est le cas, sans exception sur les dix projets QC du registre lus le
# 2026-11-27, de tout projet qui fixe le modele de courtage IB sans appeler `set_benchmark`
# (fs774, splits-lo, levetf-base, levetf-postfix ; x775-lev1 partage le code de fs774).
# `qc_frozen_sessions` y lirait toutes les seances comme figees et refuserait chaque
# passage. Corriger ces projets obligerait a geler de nouvelles candidates. Le temoin vient
# donc d'un autre backtest de la meme passe : le graphique `Benchmark` d'une candidate qui
# cote le marche, lance AVANT celui de la candidate. Une barre publiee quand le temoin l'a
# lue l'etait encore pour la candidate lancee apres : la publication ne se defait pas.
# Reste un recouvrement de quelques minutes, si le temoin lit ses dernieres barres apres
# la candidate ; le defaut que la garde attrape est un retard de jours (backtest
# 273d04de : deux seances non publiees), pas de minutes.


def qc_entrypoint(candidate: dict) -> tuple[str, int]:
    """`chemin/du/projet:identifiant` -> (chemin relatif a la racine du depot, identifiant QC)."""
    if candidate["kind"] != "qc":
        raise ValueError(f"{candidate['id']} is a {candidate['kind']} candidate, not qc")
    path, _, project = candidate["entrypoint"].rpartition(":")
    if not path or not project.isdigit():
        raise ValueError(f"{candidate['id']}: qc entrypoint must be 'project/dir:<QC project id>'")
    return path.rstrip("/"), int(project)


def _unix(day: str) -> int:
    return int(dt.datetime.combine(dt.date.fromisoformat(day), dt.time(),
                                   tzinfo=dt.timezone.utc).timestamp())


def qc_project_file(rel: str) -> bool:
    """Un fichier du dossier de projet fait-il partie du code envoye a QC ?

    Les `.py`, sauf les tests du depot : tout fichier sous un dossier nomme `tests`, a la
    racine du projet comme plus bas (`tests/x.py`, `lib/tests/x.py`), un `test_*.py`, un
    `*_test.py` ou un `conftest.py` ne se lancent que sous pytest, sur la machine de la lane, et le projet
    QC gele ne les porte pas. Les mettre au plan rendait le passage impossible sans ecrire sur
    le projet gele (cas `btc-gate-settled`, passe du 2026-12-01 :
    `tests/test_execution_settled.py` absent du projet 40124387).
    """
    parts = rel.split("/")
    name = parts[-1]
    if not name.endswith(".py") or "tests" in parts[:-1]:
        return False
    return not (name.startswith("test_") or name.endswith("_test.py") or name == "conftest.py")


def plan_qc(repo: Path, candidate: dict, pass_date: str, out_dir: Path) -> dict:
    """Ecrit dans `out_dir/<id>/` les fichiers du projet au SHA gele et le plan du passage."""
    project_dir, project_id = qc_entrypoint(candidate)
    clash = sorted(set(candidate["params"]) & set(QC_RESERVED_PARAMS))
    if clash:
        raise ValueError(f"{candidate['id']}: params {clash} are reserved for the replay dates")
    # --full-tree : le chemin du point d'entree est relatif a la racine du depot, meme quand
    # `repo` est un sous-dossier (la commande se lance depuis ML-Training-Pipeline/).
    names = [n for n in _git(repo, "ls-tree", "-r", "--full-tree", "--name-only", candidate["sha"],
                             "--", project_dir).splitlines()
             if qc_project_file(n[len(project_dir) + 1:])]
    if not names:
        raise ValueError(f"{candidate['id']}: no .py file under {project_dir} at {candidate['sha'][:10]}")
    target = out_dir / candidate["id"]
    files = []
    for name in names:
        content = subprocess.run(["git", "-C", str(repo), "show", f"{candidate['sha']}:{name}"],
                                 check=True, capture_output=True).stdout
        rel = name[len(project_dir) + 1:]
        if len(content.decode("utf-8")) > QC_FILE_LIMIT:
            raise ValueError(f"{candidate['id']}: {rel} exceeds the QC file limit ({QC_FILE_LIMIT})")
        dest = target / "files" / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(content)
        files.append({"name": rel, "sha256": hashlib.sha256(content).hexdigest(),
                      "bytes": len(content)})
    span = (dt.date.fromisoformat(pass_date) - dt.date.fromisoformat(candidate["frozen_on"])).days
    plan = {"candidate": candidate["id"], "sha": candidate["sha"],
            "frozen_on": candidate["frozen_on"], "pass_date": pass_date,
            "qc_project_id": project_id, "project_dir": project_dir, "files": files,
            "parameters": {"start": candidate["frozen_on"], "end": pass_date,
                           **{k: str(v) for k, v in candidate["params"].items()}},
            "backtest_name": f"shadow-{candidate['id']}-{pass_date}",
            "chart": QC_CHART, "chart_start": _unix(candidate["frozen_on"]),
            "chart_end": _unix(pass_date) + 86400, "chart_count": span + 10,
            "benchmark_chart": QC_BENCHMARK_CHART}
    (target / "plan.json").write_text(json.dumps(plan, indent=2) + "\n", encoding="utf-8")
    return plan


def _chart_points(chart: dict, key: str) -> list[tuple[int, float]]:
    """Points [t, v], [t, o, h, l, c] (cloture) ou {x, y} d'une serie, tries par date."""
    s = (chart.get("series") or {}).get(key)
    if not s or not s.get("values"):
        raise ValueError(f"chart {(chart.get('name') or QC_CHART)!r}: missing series {key!r}")
    pts = [(v["x"], v["y"]) if isinstance(v, dict) else (v[0], v[-1]) for v in s["values"]]
    return sorted(pts)


def _session(ts: int) -> str:
    """Date de seance d'un horodatage QC, lue a New York (seances actions US)."""
    return dt.datetime.fromtimestamp(ts, ZoneInfo("America/New_York")).date().isoformat()


def qc_daily_equity(chart: dict,
                    window_start: str | None = None) -> tuple[list[str], list[float]]:
    """Fusionne e0..e4 en une cloture par seance, et verifie l'alternance.

    La candidate trace la seance k dans `e{k % 5}` : rangees par date, les series doivent
    donc se succeder e0, e1, e2, e3, e4, e0... Un point perdu ou en trop casse ce cycle.

    Un decalage CONSTANT du cycle est admis a une condition : le premier point tombe a la
    premiere seance de la fenetre (`window_start`, la date de gel). Le decalage vient alors
    de la facon de tracer -- `self.btc_bars += 1` avant `k = self.btc_bars % 5`, cas
    `btc-voltarget-base` du 2026-11-02 -- donc aucun point n'a pu etre perdu avant le
    premier, et le controle de perte reste entier au-dela : le pas attendu est le meme
    pour tous les points suivants. Sans `window_start` (appel direct,
    `league_correlation`), le cycle doit partir de e0 : fail-CLOSED.

    La premiere seance EST la date de gel, en jours calendaires -- pas en jours ouvrés :
    une candidate crypto cote 7/7 et peut geler un samedi (`btc-voltarget-base`,
    2026-10-17), qu'un calendrier ouvré roulerait au lundi suivant. Une premiere seance
    reellement perdue (premier point = deuxieme seance) reste refusee.

    Une fenetre de moins de cinq seances ne remplit que le debut du cycle : les series
    absentes sont tolerees quand elles ferment le cycle (prefixe contigu du cycle) et
    refusees quand elles le trouent (telechargement tronque). Une troncature de fin, elle,
    laisse le cycle intact : `ingest_qc` l'attrape par la fraicheur de la derniere cloture
    au regard de la date de passage.
    """
    present = [k for k, key in enumerate(QC_EQUITY_SERIES)
               if (chart.get("series") or {}).get(key, {}).get("values")]
    if not present:
        raise ValueError(f"chart {QC_CHART!r}: series e0..e4 must form a contiguous "
                         f"prefix of the cycle, present are {present}")
    points = sorted((t, k, v) for k in present
                    for t, v in _chart_points(chart, QC_EQUITY_SERIES[k]))
    offset = points[0][1]
    # Attendu indice sur len(present) (series distinctes), pas len(points) : une serie
    # portant deux points elargirait l'ensemble attendu et rendrait le message
    # "contiguous prefix" au lieu du "two equity points on the same session" qui suit.
    if set(present) != {(offset + i) % 5 for i in range(len(present))}:
        raise ValueError(f"chart {QC_CHART!r}: series e0..e4 must form a contiguous "
                         f"prefix of the cycle from one offset, present are {present}")
    for i, (t, k, _) in enumerate(points):
        if k != (offset + i) % 5:
            raise ValueError(f"equity interleaving broken at point {i} ({_session(t)}): "
                             f"series e{k}, expected e{(offset + i) % 5}")
    dates = [_session(t) for t, _, _ in points]
    if len(set(dates)) != len(dates):
        raise ValueError("two equity points on the same session")
    if offset != 0:
        # Ancrage calendaire : la premiere seance EST la date de gel. Pas de calendrier
        # ouvré -- `btc-voltarget-base` a gelé un samedi (Bitfinex cote 7/7) et
        # np.busday_offset l'aurait roulée au lundi suivant, refusant sous un autre
        # message le cas même que ce garde doit admettre (revue Hermes #24288) :
        # gel le samedi => admis ; premiere seance reellement perdue => refuse.
        if not window_start or dates[0] != window_start:
            raise ValueError(
                f"equity cycle starts at e{offset} and its first point {dates[0]} is not "
                f"the first session of the window ({window_start or 'unknown'}): a point "
                f"was lost before it")
    return dates, [v for _, _, v in points]


def _easter(year: int) -> dt.date:
    """Dimanche de Paques gregorien (algorithme anonyme de Meeus/Jones/Butcher)."""
    a, b, c = year % 19, year // 100, year % 100
    d, e = divmod(b, 4)
    g = (b - (b + 8) // 25 + 1) // 3
    h = (19 * a + b - d - g + 15) % 30
    i, k = divmod(c, 4)
    m = (32 + 2 * e + 2 * i - h - k) % 7
    n = (a + 11 * h + 22 * m) // 451
    month, day = divmod(h + m - 7 * n + 114, 31)
    return dt.date(year, month, day + 1)


def _nth_weekday(year: int, month: int, weekday: int, n: int) -> dt.date:
    """n-ieme `weekday` (0 = lundi) du mois ; n = -1 rend le dernier."""
    if n > 0:
        first = dt.date(year, month, 1)
        return first + dt.timedelta(days=(weekday - first.weekday()) % 7 + 7 * (n - 1))
    last = dt.date(year + month // 12, month % 12 + 1, 1) - dt.timedelta(days=1)
    return last - dt.timedelta(days=(last.weekday() - weekday) % 7)


@functools.lru_cache(maxsize=None)
def us_equity_closures(year: int) -> frozenset[str]:
    """Jours de semaine ou la NYSE ne cote pas, regles en vigueur depuis 2022 (Juneteenth).

    Un jour ferie fixe qui tombe un dimanche est reporte au lundi, un samedi au vendredi --
    sauf le 1er janvier, que la bourse ne reporte pas sur le 31 decembre (regle 7.2 de la
    NYSE : le 31/12/2021 a cote). S'y ajoutent les fermetures exceptionnelles listees dans
    `US_EQUITY_SPECIAL_CLOSURES`.
    """
    def observed(day: dt.date) -> dt.date:
        return day + dt.timedelta(days={5: -1, 6: 1}.get(day.weekday(), 0))

    days = {
        _nth_weekday(year, 1, 0, 3),               # Martin Luther King Jr. Day
        _nth_weekday(year, 2, 0, 3),               # Washington's Birthday
        _easter(year) - dt.timedelta(days=2),      # Vendredi saint
        _nth_weekday(year, 5, 0, -1),              # Memorial Day
        observed(dt.date(year, 7, 4)),             # Independence Day
        _nth_weekday(year, 9, 0, 1),               # Labor Day
        _nth_weekday(year, 11, 3, 4),              # Thanksgiving
        observed(dt.date(year, 12, 25)),           # Noel
    }
    if dt.date(year, 1, 1).weekday() != 5:
        days.add(observed(dt.date(year, 1, 1)))    # Jour de l'an
    if year >= 2022:
        days.add(observed(dt.date(year, 6, 19)))   # Juneteenth
    return frozenset({d.isoformat() for d in days if d.year == year}
                     | {d for d in US_EQUITY_SPECIAL_CLOSURES if d.startswith(f"{year}-")})


def _is_session(day: dt.date) -> bool:
    """Jour de semaine ou le marche actions US cote."""
    return day.weekday() < 5 and day.isoformat() not in us_equity_closures(day.year)


def _missing_sessions(first: dt.date, day: dt.date) -> list[str]:
    """Seances sans point entre deux dates consecutives du graphique."""
    return [(first + dt.timedelta(days=k)).isoformat()
            for k in range(1, (day - first).days)
            if _is_session(first + dt.timedelta(days=k))]


def qc_frozen_sessions(benchmark: dict, pass_date: str) -> list[str]:
    """Seances de fin dont la barre du benchmark n'etait pas publiee au passage.

    Le temoin est cote par la plateforme, pas par la candidate : une cloture qui ne bouge
    pas alors que le marche cote n'est pas un portefeuille en liquidites, c'est une barre
    que Lean a recopiee. Le point du jour J porte la cloture de la veille (voir
    `QC_BENCHMARK_CHART`) : un point qui repete celui de la veille est attribue a la
    seance de la veille, et la fonction ne rend que la suite consecutive qui termine la
    lecture -- une repetition isolee plus tot n'affecte pas le passage.

    Ne comptent que les seances strictement anterieures a `pass_date` : les jours de
    semaine ou le marche actions US cote (`us_equity_closures`). Un ecart entre deux points
    qui ne laisse passer que des samedis, des dimanches et des jours feries est une
    fermeture connue : le point d'apres porte toujours la cloture de la derniere seance, la
    suite continue, que la fermeture porte des points ou non. Une seance sans point est une
    rupture de couverture : elle ne se lit pas. A travers une rupture, seul le groupe se
    lit -- bornes egales = toutes figees, bornes differentes = au moins une publiee sans
    dire laquelle, chaque seance du trou restant alors non lue ; une seule seance dans la
    fenetre est tranchee par la difference.

    Chaque date se lit par son premier point, celui de son minuit. Un point plus tardif le
    meme jour n'existe qu'a la derniere date : c'est l'echantillon pris a l'arret du
    backtest, apres la cloture de cette seance, qu'il lit (cas mhm676, splits-lo). Il la
    dit publiee s'il differe du point de minuit, figee s'il l'egale -- la regle de
    `_check_last_close_published`.

    Une seance non lue dans la fin rend celle-ci indecidable : le graphique n'y etablit
    ni la consecutivite des seances figees, ni la publication des seances qu'il ne lit
    pas. La fonction leve alors `ValueError` -- le temoin est incomplet, il ne se compte
    pas -- sauf si aucun scenario possible n'atteint le seuil. Une suite etablie d'au
    moins `QC_FROZEN_SESSIONS` seance(s) figee(s) qui termine la lecture est rendue telle
    quelle : elle suffit au refus.
    """
    points = _chart_points(benchmark, QC_BENCHMARK_CHART)
    daily: dict[str, float] = {}
    for t, v in points:
        daily.setdefault(_session(t), float(v))   # premier point de la date : son minuit
    closes = sorted(daily.items())
    limit = dt.date.fromisoformat(pass_date)
    # Statut de chaque seance anterieure au passage, dans l'ordre chronologique :
    # "frozen" (la barre n'etait pas publiee), "published" (elle l'etait), "unread" (le
    # graphique ne la lit pas). `holes` porte, pour une seance non lue, les seances sans
    # point qui l'expliquent -- vide quand le graphique s'arrete.
    statuses: list[tuple[str, str]] = []
    holes: dict[str, list[str]] = {}
    for (before, previous), (day, close) in zip(closes, closes[1:]):
        session, following = dt.date.fromisoformat(before), dt.date.fromisoformat(day)
        missing = _missing_sessions(session, following)
        if not missing:
            if _is_session(session) and session < limit:
                statuses.append((before, "frozen" if close == previous else "published"))
            continue
        window = [before] + missing
        sessions = [d for d in window if _is_session(dt.date.fromisoformat(d))]
        scoped = [d for d in sessions if dt.date.fromisoformat(d) < limit]
        if close == previous:
            read = "frozen"                    # aucune cloture n'est arrivee dans le trou
        elif len(sessions) == 1:
            read = "published"                 # une seule seance a pu faire bouger la cote
        else:
            read = "unread"
        for d in scoped:
            statuses.append((d, read))
            if read == "unread":
                holes[d] = missing
    # La derniere date attend un point suivant qui n'existe pas. L'echantillon d'arret, s'il
    # existe, la lit ; les seances qui suivent jusqu'au passage n'ont aucun point.
    last_day, last_close = closes[-1]
    last = dt.date.fromisoformat(last_day)
    first_unread = last
    if sum(1 for t, _ in points if _session(t) == last_day) > 1:
        first_unread = last + dt.timedelta(days=1)
        if _is_session(last) and last < limit:
            stop = float(points[-1][1])
            statuses.append((last_day, "frozen" if stop == last_close else "published"))
    for k in range((limit - first_unread).days):
        day = first_unread + dt.timedelta(days=k)
        if _is_session(day):
            statuses.append((day.isoformat(), "unread"))
            holes.setdefault(day.isoformat(), [])
    # Verdict depuis la fin : une seance publiee ferme la suite ; une seance non lue la
    # rend indecidable, sauf si aucun scenario ne peut atteindre le seuil.
    trailing: list[str] = []   # seances figees consecutives qui terminent la lecture
    potential = 0              # plus longue suite qu'un scenario possible etablit
    unclear = False            # une seance non lue s'est intercalee depuis la fin
    causes: list[str] = []
    stops = False
    for day, read in reversed(statuses):
        if read == "published":
            break
        potential += 1
        if read == "unread":
            unclear = True
            gap = holes.get(day) or []
            if gap:
                causes.extend(d for d in gap if d not in causes)
            else:
                stops = True
        elif not unclear:
            trailing = [day] + trailing
    if len(trailing) >= QC_FROZEN_SESSIONS:
        return trailing
    if potential >= QC_FROZEN_SESSIONS:
        why = []
        if causes:
            why.append(f"no point on {', '.join(causes)}")
        if stops:
            why.append(f"the chart stops on {last_day}, before the pass date {pass_date}")
        run = (f"the trailing run ({', '.join(trailing)}) is not established" if trailing
               else "no trailing run is established")
        raise ValueError(f"chart {QC_BENCHMARK_CHART!r}: {'; '.join(why)} -- coverage "
                         f"broken inside the tail: the publication of the sessions there "
                         f"cannot be read, {run}")
    return trailing


def qc_benchmark_absent(benchmark: dict) -> bool:
    """Le graphique `Benchmark` vaut 0.0 sur tous ses points : il ne cote aucun marche."""
    return all(float(v) == 0.0 for _, v in _chart_points(benchmark, QC_BENCHMARK_CHART))


# Garde au gel (#28997) : deux defauts de projet rendent tous les passages d'une candidate
# QC refuses, et ne se voient qu'au premier passage, un mois apres le gel. L'espace QC
# sponsorise de l'ecole ramene la fin d'un backtest a J-90 sans erreur ni avertissement
# (projet 40085065, 2026-11-27 : demande jusqu'au 27/11, arrete au 28/08) : `ingest-qc`
# refuse alors la fin tronquee (`QC_MAX_END_GAP_DAYS`). Un projet sans `set_benchmark` cote
# un graphique `Benchmark` a 0.0 partout, et chaque passage demande un temoin. Le controle
# lit un backtest du projet lance avec `end` = D et nomme `control-<id>-<D>` : son graphique
# `Benchmark` doit coter un marche et finir au plus tard a D, a moins de
# `QC_MAX_END_GAP_DAYS` de D. Il ne demande pas de lire de quel espace depend le projet, et
# attrape toute autre troncature. Un graphique qui finit apres D vient d'un controle lance
# avec `end` apres D, contre le nom qu'il porte : il est refuse aussi.
QC_CONTROL_PREFIX = "control"


def qc_control_name(candidate_id: str, frozen_on: str) -> str:
    """Nom du backtest de controle d'une candidate QC gelee a la date `frozen_on`."""
    return f"{QC_CONTROL_PREFIX}-{candidate_id}-{frozen_on}"


def qc_freeze_control(candidate_id: str, frozen_on: str, backtest: dict,
                      benchmark: dict) -> str:
    """Derniere seance publiee du backtest de controle qui autorise le gel, ou refus.

    `backtest` est la sortie de `read_backtest` et `benchmark` le graphique `Benchmark` du
    meme backtest, lance sur le projet du point d'entree avec `end` = `frozen_on`.
    """
    day = dt.date.fromisoformat(frozen_on)
    name = qc_control_name(candidate_id, frozen_on)
    if backtest.get("error"):
        raise ValueError(f"{candidate_id}: control backtest failed: {backtest['error']}")
    if backtest.get("completed") is not True:
        raise ValueError(f"{candidate_id}: control backtest not completed, read it again later")
    if backtest.get("name") != name:
        raise ValueError(f"{candidate_id}: control backtest {backtest.get('name')!r} is not "
                         f"{name!r}")
    points = _chart_points(benchmark, QC_BENCHMARK_CHART)
    if qc_benchmark_absent(benchmark):
        raise ValueError(f"{candidate_id}: chart {QC_BENCHMARK_CHART!r} of the control is 0.0 "
                         f"on its {len(points)} points -- the project sets no benchmark, every "
                         f"pass would need a witness; call `set_benchmark` before freezing")
    last = _session(points[-1][0])
    gap = day - dt.date.fromisoformat(last)
    if gap < dt.timedelta(0):
        raise ValueError(f"{candidate_id}: chart {QC_BENCHMARK_CHART!r} of the control ends on "
                         f"{last}, after the freeze date {frozen_on} -- the control must be "
                         f"run with `end` = {frozen_on}")
    if gap > dt.timedelta(days=QC_MAX_END_GAP_DAYS):
        raise ValueError(f"{candidate_id}: chart {QC_BENCHMARK_CHART!r} of the control ends on "
                         f"{last}, {gap.days} days before the freeze date {frozen_on} -- the "
                         f"backtest end is cut short (sponsored QC space: J-90, #28997), every "
                         f"pass would be refused")
    return last


def _created(backtest: dict, who: str) -> dt.datetime:
    """Heure de lancement d'un backtest (`created` de `read_backtest`, UTC)."""
    created = backtest.get("created")
    try:
        return dt.datetime.fromisoformat(str(created))
    except ValueError:
        raise ValueError(f"{who}: backtest launch time {created!r} is unreadable -- the order "
                         f"of the two backtests cannot be checked") from None


def _before_launch(chart: dict, launch: dt.datetime) -> dict:
    """Copie du graphique sans les points horodates apres le lancement du backtest.

    Un point posterieur au lancement ne porte aucune cloture publiee : c'est une barre
    recopiee (fill-forward) d'une seance qui n'etait pas close quand le backtest a tourne.
    Le cas se produit a chaque passage d'une candidate qui cote 7/7 : sa seance D se clot a
    D+1 00:00 UTC, et le backtest lance le matin de D trace pourtant un point a cette heure-la
    (`btc-voltarget-base`, passe du 2026-12-01 : 46 points pour 45 dates de cotation, le
    dernier horodate le 2 decembre 00:00 UTC pour un lancement le 1er a 07:23).

    La borne est inclusive : un point horodate a l'instant exact du lancement est garde,
    il a ete trace par ce backtest et ne peut pas etre un report posterieur.
    """
    if launch.tzinfo is None:
        launch = launch.replace(tzinfo=dt.timezone.utc)
    cut = launch.timestamp()
    series = {}
    for key, s in (chart.get("series") or {}).items():
        values = [v for v in (s or {}).get("values") or []
                  if (v["x"] if isinstance(v, dict) else v[0]) <= cut]
        series[key] = {**s, "values": values}
    return {**chart, "series": series}


def qc_publication_witness(candidate: dict, plan: dict, backtest: dict, benchmark: dict,
                           witness: dict | None,
                           last_day: str | None = None) -> tuple[dict, str]:
    """Graphique qui temoigne de la publication des dernieres seances, et son auteur.

    La candidate dont le graphique `Benchmark` cote le marche est son propre temoin, et un
    temoin donne en plus est refuse : il n'y a qu'une lecture par passage. Celle dont le
    graphique vaut 0.0 partout en demande un (`QC_BENCHMARK_CHART`) : `witness` porte le
    `plan`, le `backtest` et le `benchmark` d'une autre candidate de la meme date de passage,
    dont le backtest termine a ete lance au plus tard en meme temps que celui-ci.

    Un graphique qui cote le marche sans aucun point apres le minuit de la derniere seance
    `last_day` ne lit pas la cloture de cette seance (cas tw-pit et short-intl-v2 du passage
    du 01/12) : il admet alors un temoin, aux memes conditions. Un graphique qui la lit et la
    trouve recopiee reste son propre temoin : il a mesure la seance non publiee.
    """
    readable = last_day is None or _last_close_readable(benchmark, last_day)
    if not qc_benchmark_absent(benchmark) and (readable or witness is None):
        if witness is not None:
            raise ValueError(f"{candidate['id']}: chart {QC_BENCHMARK_CHART!r} quotes a market, "
                             f"it is its own witness -- a witness is only read for an absent "
                             f"benchmark, or one that cannot read the last close")
        return benchmark, candidate["id"]
    n_points = len(_chart_points(benchmark, QC_BENCHMARK_CHART))
    if witness is None:
        raise ValueError(f"{candidate['id']}: chart {QC_BENCHMARK_CHART!r} is 0.0 on its "
                         f"{n_points} points -- the project sets no benchmark, the publication "
                         f"of the last sessions cannot be read; give as witness another "
                         f"backtest of the same pass")
    w_plan, w_backtest, w_benchmark = witness["plan"], witness["backtest"], witness["benchmark"]
    who = w_plan.get("candidate")
    if who == candidate["id"]:
        raise ValueError(f"{candidate['id']}: the witness is the candidate itself")
    if w_plan.get("pass_date") != plan["pass_date"]:
        raise ValueError(f"{candidate['id']}: witness {who} belongs to the pass of "
                         f"{w_plan.get('pass_date')}, not {plan['pass_date']}")
    if w_backtest.get("error") or w_backtest.get("completed") is not True:
        raise ValueError(f"{candidate['id']}: the backtest of witness {who} is not completed")
    if w_backtest.get("name") != w_plan.get("backtest_name"):
        raise ValueError(f"{candidate['id']}: witness backtest {w_backtest.get('name')!r} is "
                         f"not {w_plan.get('backtest_name')!r}")
    if qc_benchmark_absent(w_benchmark):
        raise ValueError(f"{candidate['id']}: chart {QC_BENCHMARK_CHART!r} of witness {who} is "
                         f"0.0 everywhere too -- it quotes no market")
    if _created(w_backtest, f"{candidate['id']}: witness {who}") > _created(backtest,
                                                                           candidate["id"]):
        raise ValueError(f"{candidate['id']}: witness {who} was launched after the candidate "
                         f"-- a bar published between the two launches would be read as "
                         f"published for the candidate")
    return w_benchmark, who


def _session_midnight(day: str) -> int:
    """Minuit de New York au debut de la seance `day` : l'heure du point quotidien du benchmark."""
    return int(dt.datetime.combine(dt.date.fromisoformat(day), dt.time(0),
                                   tzinfo=ZoneInfo("America/New_York")).timestamp())


def _last_close_readable(benchmark: dict, last_day: str) -> bool:
    """Le benchmark porte-t-il un point qui peut lire la cloture de la seance `last_day` ?

    Le point quotidien d'une seance (son minuit) porte la cloture de la VEILLE. Celui qui
    porte la cloture de `last_day` est donc soit un point d'une seance posterieure, soit un
    echantillon pris dans la seance elle-meme apres son minuit (arret du backtest).
    """
    midnight = _session_midnight(last_day)
    return any(t > midnight for t, _ in _chart_points(benchmark, QC_BENCHMARK_CHART))


def _check_last_close_published(cid: str, benchmark: dict, last_day: str,
                                of_whom: str = "") -> None:
    """Refuse un temoin qui ne porte pas la cloture de la derniere seance tracee.

    La comparaison se fait par seance, pas a l'instant : l'equite et l'echantillon d'arret
    du benchmark ne tombent pas toujours a la meme minute (equite tracee a 16:01, benchmark
    arrete a 16:00, meme seance -- cas splits-lo du passage du 01/12). Un point d'une seance
    posterieure porte la cloture ; a defaut, un echantillon de la seance pris apres son
    minuit la porte, a condition de differer du point precedent.
    """
    points = _chart_points(benchmark, QC_BENCHMARK_CHART)
    if any(_session(t) > last_day for t, _ in points):
        return
    midnight = _session_midnight(last_day)
    same = [v for t, v in points if t > midnight]
    before = [v for t, v in points if t <= midnight]
    if not same:
        raise ValueError(f"{cid}: chart {QC_BENCHMARK_CHART!r}{of_whom} has no point after the "
                         f"last close {last_day} -- the publication of that session cannot "
                         f"be read; give as witness another backtest of the same pass, "
                         f"launched before this one, whose benchmark carries that close")
    if before and same[-1] == before[-1]:
        raise ValueError(f"{cid}: benchmark bar{of_whom} of the last session {last_day} repeats "
                         f"the previous point -- the session was not published, the pass "
                         f"measures a flat session")


def ingest_qc(candidate: dict, plan: dict, backtest: dict, chart: dict, benchmark: dict,
              series_dir: Path | None = None, witness: dict | None = None) -> dict:
    """Ligne de CSV d'un passage QC, a partir de `read_backtest` et de ses deux graphiques.

    `witness` ne sert qu'a une candidate sans benchmark, ou dont le benchmark ne lit pas la
    cloture de la derniere seance (`qc_publication_witness`).
    """
    if (plan["candidate"], plan["sha"], plan["frozen_on"]) != (
            candidate["id"], candidate["sha"], candidate["frozen_on"]):
        raise ValueError(f"plan does not match the frozen candidate {candidate['id']}")
    if backtest.get("error"):
        raise RuntimeError(f"{candidate['id']}: backtest failed: {backtest['error']}")
    if backtest.get("completed") is not True:
        raise ValueError(f"{candidate['id']}: backtest not completed, read it again later")
    if backtest.get("name") != plan["backtest_name"]:
        raise ValueError(f"{candidate['id']}: backtest {backtest.get('name')!r} is not "
                         f"{plan['backtest_name']!r}")
    # Les points traces apres le lancement sont des seances non closes (`_before_launch`) :
    # ils sortent de l'equite ET des couts, avant tout compte. Sans heure de lancement, le
    # graphique est lu tel quel.
    if backtest.get("created"):
        chart = _before_launch(chart, _created(backtest, candidate["id"]))
    # La fenetre du plan est la seule reference qui permette de distinguer un cycle decale
    # d'un point perdu avant le premier (cas btc-voltarget-base, #24153).
    dates, equity = qc_daily_equity(chart, plan["frozen_on"])
    # `tradeableDates` compte toutes les dates ou le backtest a emis des donnees, pas
    # seulement les clotures tracees : une candidate sans univers ni donnee personnalisee
    # expose une date par cloture et le compte est egal (cas mhm676, 14 = 14), mais une
    # candidate avec `add_universe` ou une donnee CBOE expose des dates sans cloture SPY
    # tracee et le compte depasse les clotures (cas fs774 : 15 clotures pour 22 dates).
    # Le compte ne vaut donc plus comme temoin d'egalite ; il reste une borne haute (des
    # clotures en trop = un graphique qui ne correspond pas a ce backtest), et la
    # troncature de fin se lit au calendrier : la derniere cloture tracee doit etre
    # recente au regard de la fin demandee du backtest.
    expected_days = backtest.get("tradeableDates")
    if isinstance(expected_days, int) and len(dates) > expected_days:
        raise ValueError(f"{candidate['id']}: {len(dates)} equity points exceed "
                         f"{expected_days} tradeable dates -- chart does not match this backtest")
    if dates[0] < plan["frozen_on"] or dates[-1] > plan["pass_date"]:
        raise ValueError(f"{candidate['id']}: equity {dates[0]}..{dates[-1]} outside "
                         f"{plan['frozen_on']}..{plan['pass_date']}")
    stale = dt.date.fromisoformat(plan["pass_date"]) - dt.date.fromisoformat(dates[-1])
    if stale > dt.timedelta(days=QC_MAX_END_GAP_DAYS):
        raise ValueError(f"{candidate['id']}: last equity close {dates[-1]} is "
                         f"{stale.days} days before the pass date {plan['pass_date']} "
                         f"-- chart truncated or incomplete")
    # Les dernieres seances sont recentes (controle precedent) mais peuvent n'etre pas
    # encore publiees : l'equite ne distingue pas une seance plate d'un portefeuille en
    # liquidites, la cloture du benchmark, si (#27482). Le temoin doit couvrir la fin de
    # la fenetre : le graphique d'un backtest termine a la date du passage porte un
    # dernier point au minuit de cette date, apres la derniere cloture tracee (mesure :
    # backtest 273d04de). Un jour de semaine sans point autour des dernieres seances est
    # une rupture de couverture : les seances du trou ne se lisent pas, le refus tombe
    # au nom de la candidate. Un graphique a 0.0 partout ne temoigne de rien : la lecture
    # se fait alors sur celui d'un autre backtest de la meme passe.
    benchmark, who = qc_publication_witness(candidate, plan, backtest, benchmark, witness,
                                            dates[-1])
    of_whom = "" if who == candidate["id"] else f" of witness {who}"
    benchmark_days = sorted({_session(t) for t, _ in
                             _chart_points(benchmark, QC_BENCHMARK_CHART)})
    if benchmark_days[-1] < dates[-1]:
        raise ValueError(f"{candidate['id']}: chart {QC_BENCHMARK_CHART!r}{of_whom} ends on "
                         f"{benchmark_days[-1]}, before the last close {dates[-1]} -- "
                         f"truncated or incomplete, the publication of the last sessions "
                         f"cannot be read")
    # Le jour ne suffit pas (#30061) : un point du benchmark porte la cloture de la VEILLE,
    # et celui du minuit d'une seance precede sa cloture. Un passage rejoue apres la cloture
    # de sa date trace cette seance sans point posterieur : le temoin ne la couvre pas, et
    # `qc_frozen_sessions` ne lit pas la seance du passage. Un backtest arrete apres la
    # derniere cloture ajoute un echantillon a cet instant (cas mhm676, passes des 01/12 et
    # 02/12) : s'il repete le point precedent, la derniere seance est recopiee.
    _check_last_close_published(candidate["id"], benchmark, dates[-1], of_whom)
    try:
        frozen = qc_frozen_sessions(benchmark, plan["pass_date"])
    except ValueError as exc:
        prefix = "" if who == candidate["id"] else f"witness {who}: "
        raise ValueError(f"{candidate['id']}: {prefix}{exc}") from exc
    if len(frozen) >= QC_FROZEN_SESSIONS:
        last_sessions = ("the last session" if len(frozen) == 1
                         else f"the last {len(frozen)} sessions")
        raise ValueError(f"{candidate['id']}: benchmark bars{of_whom} of {last_sessions} "
                         f"were not published at the pass date "
                         f"({', '.join(frozen)}) -- the pass measures flat sessions")
    costs = {}
    for key in ("fees", "turnover"):
        t, v = _chart_points(chart, key)[-1]
        if _session(t) != dates[-1]:
            raise ValueError(f"{candidate['id']}: last {key} point {_session(t)} is not on the "
                             f"last session {dates[-1]}")
        costs[key] = v
    eq = np.asarray(equity, dtype=float)
    returns = eq[1:] / eq[:-1] - 1.0
    turnover = np.full(returns.size, costs["turnover"] / max(returns.size, 1))
    row = {"candidate": candidate["id"], "sha": candidate["sha"],
           "frozen_on": candidate["frozen_on"], "pass_date": plan["pass_date"],
           "period_end": dates[-1], "fee_model": candidate["fee_model"],
           **metrics(dates, returns, turnover, costs["fees"])}
    if series_dir is not None:
        series_dir.mkdir(parents=True, exist_ok=True)
        with (series_dir / f"{candidate['id']}_{plan['pass_date']}.csv").open(
                "w", encoding="utf-8", newline="") as f:
            w = csv.writer(f, lineterminator="\n")
            w.writerow(["date", "equity"])
            w.writerows(zip(dates, equity))
    return row


# ---------------------------------------------------------------- CLI

def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--registry", type=Path, required=True)
    ap.add_argument("--csv", type=Path, required=True)
    ap.add_argument("--retired", type=Path, default=None,
                    help="liste des candidates exclues du plan, en ajout seul "
                         "(defaut : <registre>/retired.json)")
    ap.add_argument("--failures", type=Path, default=None,
                    help="journal des passages locaux en echec, en ajout seul "
                         "(defaut : failures.csv a cote du CSV)")
    sub = ap.add_subparsers(dest="cmd", required=True)

    f = sub.add_parser("freeze", help="geler une nouvelle candidate")
    f.add_argument("--id", required=True)
    f.add_argument("--kind", choices=KINDS, required=True)
    f.add_argument("--entrypoint", required=True,
                   help="local : module.py:fonction ; qc : chemin/du/projet:identifiant_du_projet_QC")
    f.add_argument("--sha", required=True, help="commit gele (resolu en SHA complet)")
    f.add_argument("--params", default="{}", help="parametres, en JSON")
    f.add_argument("--fee-model", required=True, help="hypothese de frais, ex. '5bps notional'")
    f.add_argument("--frozen-on", default=dt.date.today().isoformat())
    f.add_argument("--repo", type=Path, default=Path("."))
    f.add_argument("--control-dir", type=Path, default=None,
                   help="qc, obligatoire : dossier du backtest de controle (backtest.json, "
                        "benchmark.json), lance sur le projet du point d'entree avec end = D "
                        "et nomme control-<id>-<D>")

    sub.add_parser("validate", help="verifier registre et CSV")

    t = sub.add_parser("retire", help="exclure une candidate du plan (liste en ajout seul)")
    t.add_argument("--id", required=True)
    t.add_argument("--reason", required=True,
                   help="motif de l'exclusion : pourquoi aucun passage ne peut aboutir")
    t.add_argument("--issue", required=True, help="reference de l'issue qui a etabli le motif")
    t.add_argument("--date", default=dt.date.today().isoformat(),
                   help="date de la decision (defaut : aujourd'hui)")

    d = sub.add_parser("due", help="lister les candidates a rejouer")
    d.add_argument("--pass-date", default=dt.date.today().isoformat())

    r = sub.add_parser("replay-local", help="rejouer les candidates locales dues")
    r.add_argument("--pass-date", default=dt.date.today().isoformat())
    r.add_argument("--repo", type=Path, default=Path("."))
    r.add_argument("--series-dir", type=Path, default=None,
                   help="dossier hors depot pour les series journalieres")

    p = sub.add_parser("plan-qc", help="preparer le rejeu des candidates QC dues")
    p.add_argument("--pass-date", default=dt.date.today().isoformat())
    p.add_argument("--repo", type=Path, default=Path("."))
    p.add_argument("--out-dir", type=Path, required=True,
                   help="dossier hors depot : un sous-dossier par candidate")

    g = sub.add_parser("ingest-qc", help="ajouter la ligne d'un passage QC termine")
    g.add_argument("--plan-dir", type=Path, required=True,
                   help="dossier d'une candidate, avec plan.json, backtest.json, chart.json "
                        "et benchmark.json")
    g.add_argument("--series-dir", type=Path, default=None,
                   help="dossier hors depot pour les series journalieres")
    g.add_argument("--witness-dir", type=Path, default=None,
                   help="pour une candidate dont le graphique Benchmark vaut 0.0 partout : "
                        "dossier d'une autre candidate de la meme passe (plan.json, "
                        "backtest.json, benchmark.json), lancee avant elle")

    a = ap.parse_args(argv)
    # Seul un premier gel part d'un registre absent. Partout ailleurs, un registre introuvable
    # (commande lancee d'un autre dossier) se lirait comme un registre vide : rien de du, code 0.
    if a.cmd != "freeze" and not a.registry.exists():
        print(f"INVALID registre absent : {a.registry} (chemin relatif au dossier courant)")
        return 1
    candidates = load_registry(a.registry)
    rows = load_rows(a.csv)
    retired_path = a.retired or a.registry.parent / "retired.json"
    try:
        retired = load_retired(retired_path)
    except (ValueError, json.JSONDecodeError) as exc:
        retired = []
        retired_problems = [f"liste des candidates retirees illisible ({retired_path}) : {exc}"]
    else:
        retired_problems = validate_retired(retired, candidates)

    problems = validate(candidates, rows) + retired_problems
    if a.cmd == "validate" or problems:
        for p in problems:
            print(f"INVALID {p}")
        if not problems:
            print(f"OK {len(candidates)} candidates, {len(rows)} passes, {len(retired)} retirees")
        return 1 if problems else 0

    if a.cmd == "retire":
        entry = {"id": a.id, "reason": a.reason, "issue": a.issue, "date": a.date}
        try:
            append_retired(retired_path, entry, candidates)
        except ValueError as exc:
            print(f"INVALID {exc}")
            return 1
        print(json.dumps(entry, ensure_ascii=False))
        return 0

    if a.cmd == "freeze":
        control = None
        if a.kind == "qc":
            if a.control_dir is None:
                print(f"INVALID {a.id}: a qc candidate is frozen after a control backtest "
                      f"only -- run {qc_control_name(a.id, a.frozen_on)!r} on its project "
                      f"with end = {a.frozen_on}, then give its dir as --control-dir")
                return 1
            missing = [n for n in ("backtest.json", "benchmark.json")
                       if not (a.control_dir / n).is_file()]
            if missing:
                print(f"INVALID {a.id}: control dir lacks {', '.join(missing)}")
                return 1
            control = json.loads((a.control_dir / "backtest.json").read_text(encoding="utf-8"))
            try:
                published = qc_freeze_control(
                    a.id, a.frozen_on, control,
                    json.loads((a.control_dir / "benchmark.json").read_text(encoding="utf-8")))
            except ValueError as exc:
                print(f"INVALID {exc}")
                return 1
        elif a.control_dir is not None:
            print(f"INVALID {a.id}: --control-dir applies to qc candidates only")
            return 1
        sha = _git(a.repo, "rev-parse", "--verify", f"{a.sha}^{{commit}}")
        params = json.loads(a.params)
        entry = freeze(candidates, id=a.id, kind=a.kind, sha=sha, frozen_on=a.frozen_on,
                       entrypoint=a.entrypoint, params=params, fee_model=a.fee_model)
        if a.kind == "local":
            try:
                symbols = check_quotes(a.repo, a.id, sha, a.entrypoint, params, a.frozen_on)
            except (RuntimeError, ValueError) as exc:
                print(f"INVALID {exc}")
                return 1
            if symbols is None:
                print(f"WARNING {a.id}: le module ne déclare pas symbols(), la cotation de ses "
                      f"lignes n'est pas vérifiée", file=sys.stderr)
        save_registry(a.registry, candidates)
        if control is not None:
            print(f"CONTROL {a.id}: backtest {control.get('backtestId')}, chart "
                  f"{QC_BENCHMARK_CHART!r} published up to {published}")
        print(json.dumps(entry, ensure_ascii=False))
        return 0

    if a.cmd == "ingest-qc":
        plan = json.loads((a.plan_dir / "plan.json").read_text(encoding="utf-8"))
        candidate = next((c for c in candidates if c["id"] == plan["candidate"]), None)
        if candidate is None:
            print(f"INVALID {plan['candidate']}: not in the registry")
            return 1
        benchmark = a.plan_dir / "benchmark.json"
        if not benchmark.is_file():
            print(f"INVALID {plan['candidate']}: {benchmark.name} is missing from the plan "
                  f"dir -- read the chart {plan.get('benchmark_chart', QC_BENCHMARK_CHART)!r} "
                  f"of this backtest first, the pass cannot be checked for unpublished sessions")
            return 1
        witness = None
        if a.witness_dir is not None:
            names = ("plan", "backtest", "benchmark")
            missing = [f"{n}.json" for n in names if not (a.witness_dir / f"{n}.json").is_file()]
            if missing:
                print(f"INVALID {plan['candidate']}: witness dir lacks {', '.join(missing)}")
                return 1
            witness = {n: json.loads((a.witness_dir / f"{n}.json").read_text(encoding="utf-8"))
                       for n in names}
        row = ingest_qc(candidate, plan,
                        json.loads((a.plan_dir / "backtest.json").read_text(encoding="utf-8")),
                        json.loads((a.plan_dir / "chart.json").read_text(encoding="utf-8")),
                        json.loads(benchmark.read_text(encoding="utf-8")),
                        a.series_dir, witness)
        append_row(a.csv, row)
        if witness is not None:
            print(f"WITNESS {plan['candidate']}: publication read on the chart "
                  f"{QC_BENCHMARK_CHART!r} of {witness['plan'].get('candidate')}")
        print(json.dumps(row, ensure_ascii=False))
        return 0

    todo = due(candidates, rows, a.pass_date, retired)
    if a.cmd == "plan-qc":
        for c in (c for c in todo if c["kind"] == "qc"):
            plan = plan_qc(a.repo, c, a.pass_date, a.out_dir)
            print(json.dumps({k: plan[k] for k in ("candidate", "qc_project_id", "backtest_name",
                                                   "parameters")}, ensure_ascii=False))
        return 0

    if a.cmd == "due":
        for c in todo:
            print(f"{c['id']} {c['kind']} frozen_on={c['frozen_on']} sha={c['sha'][:10]}")
        return 0

    failed = []
    for c in (c for c in todo if c["kind"] == "local"):
        # Une candidate en echec (donnees du fournisseur, code gele) n'ecrit aucune ligne et
        # n'empeche pas les suivantes ; elle reste due, donc rejouable plus tard dans le mois.
        try:
            row = replay_local(a.repo, c, a.pass_date, a.series_dir)
        except (RuntimeError, ValueError, KeyError, subprocess.CalledProcessError) as exc:
            print(exc, file=sys.stderr)
            cause = (str(exc).strip().splitlines() or [type(exc).__name__])[-1]
            print(f"FAILED {c['id']}: {cause}")
            append_failure(a.failures or a.csv.parent / "failures.csv", c, a.pass_date, cause)
            failed.append(c["id"])
            continue
        append_row(a.csv, row)
        print(json.dumps(row, ensure_ascii=False))
    skipped = [c["id"] for c in todo if c["kind"] != "local"]
    if skipped:
        print(f"SKIPPED (qc candidates, replay with plan-qc then ingest-qc): {' '.join(skipped)}")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
