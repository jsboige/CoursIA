#!/usr/bin/env python3
"""Simulation des aretes et choix du donneur -- coeur du fixer nav-chain.

Ce module **ne touche pas** aux fichiers : il simule le graphe de navigation
dans une copie, propose une arete, et la verifie contre l'organe avant de la
retenir. La regle du donneur (jumeau / reciproque / chaine, par ordre de
preuve decroissante) est decrite dans `reparation/fix_nav_chain_orphans.py`, qui reste le
point d'entree du fixer ; ce module l'implemente.

Les primitives de cle (notion, ordinal, ancre, conditions d'ecriture)
vivent dans `nav_chain_keys.py`.

Scission de `reparation/fix_nav_chain_orphans.py` (#29348) : le module d'entree
depassait le plafond des 800 lignes fixe pour un script neuf
(`scripts/ci/script_size_ceilings.d/`, `new_script_max_lines`).
"""
from __future__ import annotations

import json
import sys
from collections import defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import check_notebook_nav_chain as cnc  # noqa: E402
from nav_chain_keys import (  # noqa: E402
    LANG_SUFFIXES,
    _canonical,
    find_nav_anchor,
    has_forward_link,
    has_letter_accretion,
    is_artifact,
    is_variant_of,
    language_of_path,
    notion_key,
    ordinal_key,
    ordinal_of,
    writable_reason,
)


def _copy_graph(inbound, outbound):
    """Copie modifiable du graphe : simuler une arete sans la commiter."""
    return ({k: set(v) for k, v in inbound.items()},
            {k: list(v) for k, v in outbound.items()})


def _series_verdict(sim_in, sim_out, sdir, members, baseline_keys):
    """Verdict d'une serie sur un graphe simule.

    Renvoie `(cles_neuves, rapport)`.

    L'analyse **filtrees** sur une serie donne le meme verdict que l'analyse
    globale pour cette serie : mesure sur les 12 series du depot, avant ET
    apres application du plan (cout : 0,001 a 0,36 s par serie, contre 3,2 s
    pour l'analyse globale). L'oracle local est donc **exact** et abordable :
    c'est lui qui permet de verifier chaque proposition d'arete avant de
    l'ecrire, sans rejouer l'analyse globale a chaque fois.
    """
    sub = cnc.analyse(sim_in, sim_out, {sdir: members})
    return cnc._finding_keys(sub) - baseline_keys, sub


def _finding_series(finding: dict) -> str:
    """Serie a laquelle appartient un finding.

    `independent_chain` porte la SERIE dans `notebook` ; les autres findings
    portent le carnet, dont le dossier est la serie.
    """
    rel = finding["notebook"]
    if finding["kind"] == "independent_chain":
        return rel
    return rel.rsplit("/", 1)[0]


def _repair_value(orphan, members, outbound, orphan_set, refusal) -> int:
    """Valeur pedagogique de la reparation d'une orpheline.

    `jumeau` (2) > `reciproque` (1) > `chaine` (0) > aucune (-1).

    Quand il faut choisir l'entree **survivante** (celle qu'on ne repare pas),
    c'est cette valeur qui decide : on ne sacrifie jamais un lien de variante
    (jumeau) ni un lien reciproque (l'arete existante en est la preuve) si une
    simple chaine peut l'etre.
    """
    usable = [s for s in members
              if s != orphan and s not in orphan_set and s not in refusal]
    if any(notion_key(s.stem) == notion_key(orphan.stem) for s in usable):
        return 2
    if any(s in outbound.get(orphan, ()) for s in usable):
        return 1
    if not is_artifact(orphan) and ordinal_of(orphan.stem) is not None:
        ordered = sorted(members, key=lambda p: ordinal_key(p.stem))
        names = [p.stem for p in ordered]
        if orphan.stem in names and names.index(orphan.stem) > 0:
            return 0
    return -1


def _plan_series(orphans, candidates, inbound, outbound, members, baseline_keys,
                 orphan_set, refusal):
    """Plan de reparation d'une serie : reparer TOUT SAUF une entree survivante.

    L'organe ne signale `orphan_entry` que si la serie compte **plus d'une**
    entree. Une serie saine a donc exactement **UNE** entree : reparer toutes
    les orphelines ferait tomber la serie a **zero** entree, ce qui fait
    basculer l'organe dans son mode « chaine bouclee » (la base se resume au
    seul depart le plus couvrant) et fait apparaitre des `unreachable`
    (mesure : `Part3-Cas-pratiques`, 2 `unreachable` neuves).

    Les orphelines **non reparables** (pas de donneur admissible) sont
    conservees et rapportees comme refus motives : elles restent des entrees,
    et une seule suffit a evider le `orphan_entry` de la serie.

    S'il n'y a **aucune** orpheline non reparable, reparer toutes les
    orphelines ferait tomber la serie a zero entree. On designe alors l'une
    d'elles comme **survivante** -- celle qui devient l'entree de la serie.

    Le survivant n'est pas choisi par valeur mais par **COUVERTURE** : c'est
    l'entree, donc il doit atteindre le reste de la serie ; une survivante
    qui n'atteint rien transforme la chaine en « chaine independante » et
    l'organe le signale. A couverture egale, on sacrifie la reparation la
    moins precieuse (valeur), puis le nom decide. Et la **garde tranche** :
    les candidats sont essaies dans cet ordre, et le premier dont le plan
    ne fait apparaitre aucun finding neuf l'emporte.

    Chaque proposition est de plus **verifiee contre l'organe** avant d'etre
    retenue : on simule l'arete, on rejoue l'analyse filtree de la serie, et
    l'arete est refusee si elle fait apparaitre une cle absente de la
    reference (l'analyse globale AVANT plan : un finding deja present n'est
    pas un neuf).
    """
    sdir = members[0].parent
    value = {o: _repair_value(o, members, outbound, orphan_set, refusal)
             for o in orphans}
    coverage = {p: len(cnc._reachable_from([p], outbound) & set(members))
                for p in orphans}

    # Passe seche (ordre de serie) : qu'est-il REPARABLE si on repare les
    # orphelines dans l'ordre ? Une orpheline dont le predecesseur immediat est
    # lui-meme orpheline EST reparable si celui-ci est repare avant elle --
    # la passe seche le sait, une lecture a froid (repare = vide) non plus.
    dry_repaired = set()
    best = {}
    for o in sorted(orphans, key=lambda p: ordinal_key(p.stem)):
        donor, tier, reason = _pick_donor(
            o, candidates[o], outbound, members, dry_repaired)
        best[o] = (donor, tier, reason)
        if donor is not None:
            dry_repaired.add(o)
    unrepairable = [o for o in orphans if best[o][0] is None]
    repairable = [o for o in orphans if best[o][0] is not None]

    def attempt(survivor):
        """Plan de la serie pour un survivant donne ; la garde tranche."""
        sim_in, sim_out = _copy_graph(inbound, outbound)
        accepted, refusals, repaired = [], [], set()
        for o in sorted(unrepairable, key=cnc._rel):
            refusals.append({
                "orphan": cnc._rel(o),
                "reason": best[o][2] or "aucun donneur intra-serie writable",
            })
        to_repair = [o for o in repairable if o != survivor]
        for o in sorted(to_repair, key=lambda p: ordinal_key(p.stem)):
            donor, tier, reason = _pick_donor(
                o, candidates[o], sim_out, members, repaired, survivor)
            if donor is None:
                refusals.append({
                    "orphan": cnc._rel(o),
                    "reason": reason or "aucun donneur intra-serie writable",
                })
                continue
            entry = _propose(donor, o, tier, members)
            if entry.get("refused"):
                refusals.append(entry)
                continue
            # La garde se joue sur le graphe **avec** l'arete proposee :
            # simuler avant l'arete ne prouverait rien.
            probe_in, probe_out = _copy_graph(sim_in, sim_out)
            probe_out.setdefault(donor, []).append(o)
            probe_in.setdefault(o, set()).add(donor)
            new, _ = _series_verdict(probe_in, probe_out, donor.parent,
                                      members, baseline_keys)
            if new:
                refusals.append({
                    "orphan": cnc._rel(o),
                    "target": cnc._rel(o),
                    "reason": ("l'arete fait apparaitre "
                               + ", ".join(sorted(f"{k} [{n}]" for k, n, _ in new))),
                })
                continue
            sim_out.setdefault(donor, []).append(o)
            sim_in.setdefault(o, set()).add(donor)
            repaired.add(o)
            accepted.append(entry)
        new, sub = _series_verdict(sim_in, sim_out, sdir, members, baseline_keys)
        return {
            "survivor": survivor,
            "repairs": accepted,
            "refusals": refusals,
            "new": new,
            "orphans_after": sum(1 for f in sub["findings"]
                                 if f["kind"] == "orphan_entry"),
            "coverage": coverage[survivor] if survivor is not None else 0,
        }

    if unrepairable or not repairable:
        # Une orpheline non reparable reste une entree : une seule suffit, il
        # n'y a donc pas de survivant a designer.
        return attempt(None)

    order = sorted(repairable,
                   key=lambda o: (-coverage[o], value[o], cnc._rel(o)))
    first = None
    fallback = None
    for survivor in order:
        result = attempt(survivor)
        if first is None:
            first = result
        if not result["new"]:
            if result["repairs"]:
                return result
            if fallback is None:
                fallback = result
    # Aucun survivant ne donne un plan qui repare sans casser : on garde le
    # plan stable (aucun finding neuf), sinon le premier plan, que la garde
    # globale ecartera.
    return fallback if fallback is not None else first


def build_plan(notebooks, series_filter=None) -> dict:
    """Construit le plan de reparation.

    Renvoie un dict : `repairs` (liste de propositions), `non_reparable`
    (liste de refus motives), `survivors` (l'entree conservee par serie),
    `orphans` (les orphelines vues par l'organe).
    """
    # Meme perimetre que le controle : les artefacts generes ne sont pas des
    # crans de chaine. Sans ce filtre, un artefact dans le dossier gonfle la
    # serie et fait passer une entree unique au seuil de l'organe (#33215).
    notebooks = cnc.split_artifacts(notebooks)[0]
    inbound, outbound, series = cnc.build_graph(notebooks)
    report = cnc.analyse(inbound, outbound, series)
    baseline_keys = cnc._finding_keys(report)

    by_rel = {cnc._rel(nb): nb for nb in notebooks}
    orphan_rels = [f["notebook"] for f in report["findings"] if f["kind"] == "orphan_entry"]
    orphan_set = {by_rel[r] for r in orphan_rels if r in by_rel}

    # Un donneur non writable ne peut pas porter le lien : on l'ecarte AVANT
    # le classement, sinon le meilleur rapport (le jumeau) serait refuse alors
    # qu'un autre membre de la serie sait recevoir le lien.
    refusal = {}
    for directory, members in series.items():
        for s in members:
            if s in orphan_set:
                continue
            reason = writable_reason(s)
            if reason:
                refusal[s] = reason

    # Candidats par orpheline, une fois pour toutes.
    candidates = {}
    for o in sorted(orphan_set, key=lambda p: cnc._rel(p)):
        members = series.get(o.parent, [])
        cands = []
        for s in members:
            if s == o or s in orphan_set:
                continue
            if o in outbound.get(s, ()):
                continue  # le donneur nomme deja l'orpheline
            if s in refusal:
                continue  # le donneur ne peut pas porter le lien
            cands.append(s)
        candidates[o] = cands

    orphans_by_series = defaultdict(list)
    for o in orphan_set:
        orphans_by_series[cnc._rel(o.parent)].append(o)

    # La garde locale verifie chaque arete serie par serie ; une garde
    # globale re-verifie l'ensemble du plan, parce que l'organe raisonne sur
    # une portee GLOBALE. Si une serie fait apparaitre une cle neuve que la
    # garde locale n'a pas vue, son plan est abandonne et le plan recalcule
    # (au plus trois tours).
    excluded = set()
    repairs, non_reparable, survivors = [], [], []
    new_keys = set()
    for _ in range(3):
        repairs, non_reparable, survivors = [], [], []
        for srel in sorted(orphans_by_series):
            orphans = orphans_by_series[srel]
            if srel in excluded:
                for o in orphans:
                    non_reparable.append({
                        "orphan": cnc._rel(o),
                        "reason": ("garde globale : le plan de cette serie "
                                   "faisait apparaitre un finding neuf, abandonne"),
                    })
                continue
            sdir = orphans[0].parent
            members = series.get(sdir, [])
            choice = _plan_series(
                orphans, candidates, inbound, outbound, members, baseline_keys,
                orphan_set, refusal)
            repairs.extend(choice["repairs"])
            non_reparable.extend(choice["refusals"])
            if choice["survivor"] is not None:
                survivors.append({
                    "series": srel,
                    "survivor": cnc._rel(choice["survivor"]),
                    "coverage": choice["coverage"],
                    "orphans_after": choice["orphans_after"],
                    "new_findings": sorted(f"{k} [{n}]" for k, n, _ in choice["new"]),
                })

        sim_in, sim_out = _copy_graph(inbound, outbound)
        for entry in repairs:
            donor = by_rel[entry["donor"]]
            target = by_rel[entry["target"]]
            sim_out.setdefault(donor, []).append(target)
            sim_in.setdefault(target, set()).add(donor)
        after = cnc.analyse(sim_in, sim_out, series)
        new_keys = cnc._finding_keys(after) - baseline_keys
        if not new_keys:
            break
        for f in after["findings"]:
            if (f["kind"], f["notebook"], f.get("target", "")) in new_keys:
                excluded.add(_finding_series(f))

    if series_filter:
        repairs = [r for r in repairs if _in_series(r, series_filter)]
        non_reparable = [r for r in non_reparable if _in_series(r, series_filter)]
        survivors = [s for s in survivors
                     if s["series"] == series_filter
                     or s["series"].endswith("/" + series_filter)]

    return {
        "repairs": repairs,
        "non_reparable": non_reparable,
        "survivors": survivors,
        "orphans": sorted(cnc._rel(o) for o in orphan_set),
        "series": sorted({cnc._rel(o.parent) for o in orphan_set}),
        # Le RESIDU de la garde globale : les findings NEUVS que le plan
        # laisse derriere lui apres les trois tours. Il est publie (reserve
        # Hermes du 2026-11-29) : un plan qui n'a pas su disparaitre ne doit
        # pas pouvoir etre applique en silence -- `main` refuse `--apply`
        # tant que ce residu n'est pas vide.
        "residual": sorted(f"{k} [{n}]" for k, n, _ in new_keys),
    }


def _in_series(entry: dict, series_filter: str) -> bool:
    """Le carnet vise par une proposition appartient-il a la serie demandee ?

    Le filtre est un chemin repo-relative **suffixe** : `Search/Part1-Foundations`
    selectionne `MyIA.AI.Notebooks/Search/Part1-Foundations`. Un filtre exact
    est aussi accepte.
    """
    rel = entry.get("orphan") or entry.get("target") or entry.get("donor") or ""
    if not rel:
        return False
    parent = rel.rsplit("/", 1)[0]
    return parent == series_filter or parent.endswith("/" + series_filter)


def _pick_donor(orphan, candidates, outbound, members, repaired, survivor=None):
    """Choisit le donneur d'une orpheline.

    Renvoie `(donneur, tier, motif)` ; `(None, "", motif)` quand aucun donneur
    n'est admissible -- le motif est toujours publie.

    L'ordre des criteres est **pedagogique**, pas decoratif :

    1. **Jumeau** d'abord. Quand l'orpheline est la VARIANTE d'un autre carnet
       de la meme serie (`Search-03b-PatternDatabases-CSharp` est la variante
       C# de `Search-03b-PatternDatabases-Python`), le lien qui manque est le lien
       de VARIANTE, et il appartient au jumeau de reference. Le donneur
       reciprocal -- le membre que l'orpheline nomme -- n'est pas
       necesariamente le jumeau : l'orpheline peut nommer son **predecesseur
       de chaine**, et lui rendre la pare alors qu'elle continue vers son
       jumeau -- mecanique, mais faux pour le lecteur.
    2. **Reciproque** ensuite : l'orpheline pointe deja vers le donneur, et le
       donneur ne pointe pas vers elle. L'arete existante PROUVE l'intention.
    3. **Chaine** enfin : le **predecesseur immediat** de l'orpheline dans la
       serie (voir `_chain_donor`).
    """
    # L'arete retour ne manque que si le donneur ne pointe PAS deja vers
    # l'orpheline : l'exclusion est faite en amont, a la construction des
    # candidats (`le donneur nomme deja l'orpheline`).
    aimed = [s for s in candidates if s in outbound.get(orphan, ())]
    twins = [s for s in candidates if notion_key(s.stem) == notion_key(orphan.stem)]
    # Le jumeau peut porter une LETTRE d'accretion (`SL-01b-...-Lean`) :
    # `notion_key` ne voit pas la variante, `is_variant_of` la voit.
    variants = (
        [] if twins else [s for s in candidates if is_variant_of(s, orphan)]
    )
    if twins or variants:
        pool = twins or variants
        # Preference : le jumeau vise par l'orpheline, puis le jumeau sans
        # suffixe (la reference du depot), puis l'ordre alphabetique -- jamais
        # le hasard.
        aimed_twins = [s for s in pool if s in aimed]
        if aimed_twins:
            return sorted(aimed_twins, key=lambda p: p.stem)[0], "jumeau", ""
        if variants and not twins:
            # La REFERENCE -- le nom sans lettre d'accretion -- porte le lien
            # de variante : `SL-01` porte le lien vers son jumeau Lean
            # `SL-01b`, pas l'inverse.
            base = [s for s in variants if not has_letter_accretion(s.stem)]
            pool = base or variants
        return sorted(pool, key=lambda p: (_lang_rank(p), p.stem))[0], "jumeau", ""
    if aimed:
        return sorted(aimed, key=lambda p: p.stem)[0], "reciproque", ""
    return _chain_donor(orphan, candidates, members, repaired, survivor)


def _chain_donor(orphan, candidates, members, repaired, survivor=None):
    """Le **predecesseur immediat** de l'orpheline dans sa serie.

    Renvoie `(donneur, "chaine", motif)`.

    Les quatre conditions sont mesurees, pas supposees. Le plan `chaine` du
    depot produit **16** propositions et **les 16 etaient fausses** (mesure du
    2026-11-29 sur `origin/main`) ; chacune des conditions ci-dessous en
    elimine une famille :

    - l'orpheline et le donneur doivent porter un **ordinal de serie** : sans
      lui, « le plus proche » n'a aucun sens (`Notebook-Generated`,
      `Workbook-Template`, `Semantic-fleet-*`) ;
    - le donneur est le membre d'ordinal **strictement inferieur** le plus
      proche : un donneur eloigne est une fausse arete (`Actuariat-03` ->
      `Actuariat-05` alors que `Actuariat-04` s'intercale ; `PyMC-14` ->
      `PyMC-18` avec trois carnets entre les deux) ;
    - si ce predecesseur est **lui-meme orpheline**, il doit avoir ete
      **repaire dans ce plan** : sinon le lien partirait d'un carnet que le
      lecteur ne peut pas atteindre. Exception : l'orpheline **survivante**
      de la serie -- celle qui reste l'entree -- est atteinte par definition
      (c'est elle qui ouvre la chaine), elle peut donc porter le lien ;
    - le donneur ne doit pas porter **deja un lien de chaine vers l'aval**
      (verifie dans `_propose`) : deux liens « suivant » dans la meme ligne
      rendent la chaine ambigue.
    """
    if is_artifact(orphan):
        return None, "", "carnet genere (artefact) : hors chaine pedagogique"
    if ordinal_of(orphan.stem) is None:
        return None, "", "l'orpheline ne porte pas d'ordinal de serie"
    ordered = sorted(members, key=lambda p: ordinal_key(p.stem))
    names = [p.stem for p in ordered]
    if orphan.stem not in names:
        return None, "", "l'orpheline n'appartient pas a sa serie"
    idx = names.index(orphan.stem)
    if idx == 0:
        return None, "", "l'orpheline est le premier carnet de sa serie"
    pred = ordered[idx - 1]
    if pred == orphan:
        return None, "", "l'orpheline est son propre predecesseur"
    if pred not in candidates:
        # Le predecesseur immediat est une orpheline (donc exclu des
        # candidats) ou un membre qui ne peut pas porter le lien.
        if pred in repaired and not writable_reason(pred):
            return pred, "chaine", ""
        if survivor is not None and pred == survivor and not writable_reason(pred):
            return pred, "chaine", ""
        detail = writable_reason(pred)
        if detail:
            return None, "", (f"le predecesseur immediat ({pred.name}) ne peut pas "
                              f"porter le lien de chaine : {detail}")
        return None, "", (f"le predecesseur immediat ({pred.name}) est lui-meme "
                          "orpheline et n'a pas ete repare dans ce plan")
    return pred, "chaine", ""


def _lang_rank(path: Path) -> tuple:
    """Rang de preference d'un jumeau : le sans-suffixe (la reference) d'abord."""
    stem = path.stem
    suffixed = stem.endswith("_en") or (
        len(stem.split("-")) > 1 and stem.split("-")[-1] in LANG_SUFFIXES)
    return (0 if not suffixed else 1, stem)


def _tier(donor, orphan, outbound) -> str:
    """Tier du lien : la relation qui justifie l'arete qu'on ajoute.

    `jumeau` = le donneur est la reference de la variante de l'orpheline ;
    `reciproque` = l'orpheline nomme deja le donneur (l'arete retour manque) ;
    `chaine` = le donneur est le predecesseur de l'orpheline dans la serie.
    """
    if notion_key(donor.stem) == notion_key(orphan.stem):
        return "jumeau"
    if is_variant_of(donor, orphan):
        return "jumeau"
    if donor in outbound.get(orphan, ()):
        return "reciproque"
    return "chaine"


def _propose(donor: Path, orphan: Path, tier: str, members) -> dict:
    """Prepare l'insertion du lien chez le donneur. Peut refuser."""
    entry = {
        "donor": cnc._rel(donor),
        "target": cnc._rel(orphan),
        "tier": tier,
        "href": orphan.name,
    }
    try:
        raw = donor.read_bytes()
        nb = json.loads(raw.decode("utf-8"))
    except (OSError, json.JSONDecodeError, UnicodeDecodeError) as exc:
        entry["refused"] = f"donneur illisible: {exc}"
        return entry

    if not _canonical(raw, nb):
        entry["refused"] = "donneur non canonique (re-serialisation non identique)"
        return entry

    anchor = find_nav_anchor(nb)
    if anchor is None:
        entry["refused"] = "donneur sans cellule de navigation exploitable"
        return entry
    cell_index, line_index = anchor

    # Le lien de chaine ne s'ecrit que si le donneur n'a pas deja son cran
    # d'aval : deux liens « suivant » dans la meme ligne rendent la chaine
    # ambigue, et le lecteur ne sait plus quel carnet est le prochain.
    if tier == "chaine" and has_forward_link(donor):
        entry["refused"] = ("le donneur porte deja un lien de chaine vers l'aval")
        return entry

    label = _label(donor, orphan, tier, members)
    entry["label"] = label
    entry["cell"] = cell_index
    entry["line"] = line_index
    return entry


def _label(donor: Path, orphan: Path, tier: str, members) -> str:
    """Libelle du lien insere.

    - lien de VARIANTE (le donneur est la reference de la variante) : le
      libelle annonce le **runtime de la cible** -- `Version C#`,
      `Version Rust` -- forme deja dominante dans le depot ;
    - lien de CHAINE vers le **voisin immediat** de la serie : `Suivant >>` ou
      `<< Precedent`, formes deja dominantes aussi ;
    - sinon : le libelle **nomme la cible**, comme le fait deja le depot
      (`[Search-02-Uninformed-Python](Search-02-Uninformed-Python.ipynb)`). Un libelle qui
      ment sur la direction (`Suivant >>` vers un carnet qui n'est pas le
      suivant) serait pire qu'un libelle neutre.
    """
    same_notion = notion_key(donor.stem) == notion_key(orphan.stem)
    if not same_notion:
        # Jumeau a LETTRE d'accretion (`SL-01` / `SL-01b`) : meme sujet,
        # meme rang, deux runtimes -- la variante porte le lien de VARIANTE.
        same_notion = is_variant_of(donor, orphan)
    if same_notion:
        if orphan.stem.endswith("_en"):
            # Variante linguistique : le donneur est la version FR de la cible.
            # Le depot ecrit deja `[English →]` (3 occurrences mesurees).
            return "English →"
        if donor.stem.endswith("_en"):
            # Le DONNEUR est la version anglaise : la cible est son jumeau FR.
            # Un libelle de runtime mentirait ici -- `Version Python` ecrit
            # sur un carnet anglais alors que la cible est l'ORIGINAL, pas
            # une variante (reserve Hermes du 2026-11-29). Deux cas :
            #   - runtime DIFFERENT de celui du donneur : la cible est une
            #     VARIANTE de runtime de la source -> `Version <runtime>` ;
            #   - runtime IDENTIQUE : la cible est l'ORIGINAL -> libelle
            #     neutre (le nom de la cible), seule forme deja dominante au
            #     depot qui ne ment pas sur la relation.
            lang = language_of_path(orphan)
            if lang and lang != language_of_path(donor):
                return f"Version {lang}"
            return orphan.stem
        lang = language_of_path(orphan)
        if lang:
            return f"Version {lang}"
        return orphan.stem
    ordered = sorted(members, key=lambda p: ordinal_key(p.stem))
    if orphan in ordered:
        idx = ordered.index(orphan)
        if idx > 0 and ordered[idx - 1] == donor:
            return "Suivant >>"
        if idx + 1 < len(ordered) and ordered[idx + 1] == donor:
            return "<< Precedent"
    return orphan.stem
