#!/usr/bin/env python3
"""Couche d'analyse pure de la machine a etats de livraison des carnets Rust jumeaux.

``rust_twin_delivery.py`` (l'organe) lit le worktree et le depot, lance git,
les organes et ``gh``, et ecrit les journaux. Ce module-ci ne lit AUCUN disque,
ne touche ni reseau, ni environnement, ni horloge : il recoit des donnees
deja lues (dicts de carnet, textes rendus par git ou gh, options) et rend des
decisions ou des structures.

Ce qui est decide ici
---------------------
* la resolution des options pures (``resolve_branch``, ``resolve_lane`` et
  ``resolve_issue`` recoivent l'environnement en parametre) ;
* la lecture des faits d'execution d'un carnet charge, et le jugement qui
  refuse un carnet non execute ou en erreur (``execution_state``) ;
* la composition des textes : corps de PR (``pr_body``), message du commit 1,
  raisons et arguments de commit d'attestation, ligne « Page de spec » ;
* les gardes post-POST : ``guard_pr_body``, ``body_mismatch``, et la garde
  d'un commentaire de marqueur (``guard_marker_comment``) ;
* le corps et l'entree de manifeste d'un marqueur ``[DELIVERED]``
  (``delivered_item``) a partir des fichiers et textes deja lus ;
* le parsing des reponses CLI (``pr_list_urls``, ``pr_create_url``,
  ``pr_number``, ``pr_from_deliver``, ``comment_id``, ``parse_repo_slug``) ;
* les listes de commandes d'organes et les rapports d'etat formates.

Ce qui reste dans l'organe
--------------------------
* les runners (``CommandRunner``, ``LocalRunner``), git et ``gh`` ;
* les lectures et ecritures de fichiers, le worktree, le mint d'identifiant ;
* la boucle d'etapes (``prepare_page``, ``resume_page``, ``check_page``,
  ``chain``, ``fix_page``, ``marker_prepare``, ``marker_post``), la ligne de
  commande et ``main``.

Un refus leve ``Stop`` (consigne par l'organe) : le module n'ecrit ni ne
journalise rien.
"""
from __future__ import annotations

import dataclasses
import json
import re
from typing import Any

import rust_twin_page_analyse as m


class Stop(Exception):
    """Arret controle de la machine : le motif est consigne, l'etat reste reprendre."""


def need(cond: bool, msg: str) -> None:
    if not cond:
        raise Stop(msg)


# ------------------------------------------------------------------ options

@dataclasses.dataclass
class DeliveryOpts:
    """Parametres d'une livraison de page ; aucune identite reelle n'y est ecrite par defaut."""
    repo: Any
    worktree: Any
    branch: str
    lane: str
    issue: str
    key: str
    scratch: Any
    scope: str | None = None      # famille du commit d'attestation (ex : gametheory)
    campaign: str | None = None    # libelle de campagne (ex : station 3c), facultatif
    tier: str = "DEEP"
    two: bool = False
    no_push: bool = False
    coauthor: str | None = None    # trailer Co-Authored-By eventuel, jamais ecrit par l'outil
    gh_prefix: list[str] = dataclasses.field(default_factory=lambda: ["gh"])


def resolve_lane(cli_value: str | None, environ) -> str:
    """Lane de la page : option CLI, sinon ``RUST_TWIN_LANE`` (environnement fourni par l'organe)."""
    lane = cli_value if cli_value is not None else environ.get("RUST_TWIN_LANE")
    need(bool(lane), "lane absente : --lane ou RUST_TWIN_LANE (identite <machine:workspace>)")
    return lane  # type: ignore[return-value]


def resolve_issue(cli_value: str | None, environ) -> str:
    """Issue umbrella : option CLI, sinon ``RUST_TWIN_ISSUE`` (environnement fourni par l'organe)."""
    issue = cli_value if cli_value is not None else environ.get("RUST_TWIN_ISSUE")
    need(bool(issue), "issue absente : --issue ou RUST_TWIN_ISSUE (numero de l'issue umbrella)")
    return issue  # type: ignore[return-value]


def resolve_branch(branch: str | None, issue: str, key: str) -> str:
    return branch or f"feature/{issue}-{key}-rust"


# ------------------------------------------------------------------ chemins et libelles

def basename(path: str) -> str:
    """Dernier segment d'un chemin (``/`` ou ``\\``), comme ``Path.name``."""
    return str(path).replace("\\", "/").rsplit("/", 1)[-1]


def page_paths(spec: dict, opts: DeliveryOpts) -> dict:
    """Chemins et derivees d'une page : carnets, dossier d'attestations, lane fichier, scope."""
    series, stem = spec["series"], spec["stem"]
    pair_rel = spec["pair_rel"]
    last = pair_rel.rsplit("/", 1)[-1]
    att_dir = pair_rel.rsplit(".", 1)[0] if "." in last else pair_rel
    return {
        "series": series,
        "py_rel": f"{series}/{stem}-Python.ipynb",
        "rs_rel": f"{series}/{stem}-Rust.ipynb",
        "att_dir": att_dir,
        "lane_file": opts.lane.replace(":", "-"),
        "scope_prefix": f"{opts.scope},#{opts.issue}" if opts.scope else f"#{opts.issue}",
    }


def see_text(spec: dict, issue: str) -> str:
    """Reference ``See #N`` et ``see`` de la specification."""
    return f"See #{issue}" + "".join(f", #{n}" for n in spec.get("see", []))


def default_py_note(spec: dict) -> str:
    """Note de la PR sur le cote Python, fournie par la spec ou par defaut."""
    return spec.get("py_note") or (
        "seul le lien `jumeau Rust` de la navigation est ajoute (markdown seul, "
        "0 cellule de code, 0 sortie, 0 execution_count)")


def coauthor_trailer(coauthor: str | None) -> str:
    return f"Co-Authored-By: {coauthor}\n" if coauthor else ""


def measure_tolerance(measures: list) -> tuple[int, int, str]:
    """(nombre de mesures, nombre a tolerance declaree, texte de tolerance) d'une spec."""
    n_meas = len(measures)
    n_tol = sum(1 for meas in measures if float(meas.get("tolerance") or 0) > 0)
    tol_txt = "tolerance 0" if n_tol == 0 else f"dont {n_tol} a tolerance declaree, les autres a tolerance 0"
    return n_meas, n_tol, tol_txt


def parse_repo_slug(url: str) -> str:
    """Slug ``owner/repo`` tire de l'URL d'origine d'un depot."""
    match = re.search(r"[:/]([^/:]+)/([^/]+?)(?:\.git)?/?$", url)
    need(match is not None, f"origine illisible pour en tirer le slug : {url!r}")
    return f"{match.group(1)}/{match.group(2)}"


# ------------------------------------------------------------------ corps de PR et gardes

def pr_body(mod, prev: str, nb: dict, counts: list, att_name: str, opts: DeliveryOpts) -> str:
    """Corps de PR d'une page, determine par la specification et le carnet execute du worktree."""
    spec = mod.SPEC
    n_code = len(m.code_cells(nb))
    idx = "/".join(str(i) for i in m.code_cells(nb))
    dur_total = nb["metadata"]["papermill"]["duration"]
    durs = [round(c["metadata"]["papermill"]["duration"], 1) for c in nb["cells"] if c["cell_type"] == "code"]
    durees = ", ".join(f"{d:g}" for d in durs)
    n_meas, _, tol_txt = measure_tolerance(mod.measures())
    see_txt = see_text(spec, opts.issue)
    py_note = default_py_note(spec)
    what = "\n".join(f"- {w}" for w in spec["what"])
    confront = "\n".join(spec["confront"])
    diffs = "\n".join(f"{i + 1}. {d}" for i, d in enumerate(spec["differences"]))
    return (
        f"Grain: {opts.tier}/notebook-python — lane {opts.lane} — prev: {prev}\n\n"
        f"{spec['one_line']}\n\n"
        "## Ce que fait la PR\n\n"
        f"- **Nouveau carnet Rust** : {len(nb['cells'])} cellules, {n_code} de code (indices {idx}).\n"
        f"{what}\n"
        "- **Cote Python** : " + py_note + ".\n"
        f"- **README de la serie** : lien `Rust` sur la ligne du carnet.\n"
        f"- **Registres** : cle `rust:` et difference connue dans `{spec['pair_rel']}` ; entree\n"
        f"  `{spec['conf_rel']}` ({n_meas} mesures, {tol_txt}) ; attestation\n"
        f"  {att_name[:4]} (`audit_kind: measured`, `--update` en derniere operation).\n\n"
        "## Execution reelle\n\n"
        "Via le MCP `jupyter-papermill` (tool `execute_notebook`, noyau Rust) dans le worktree :\n"
        f"**{n_code}/{n_code} cellules executees, 0 erreur, {dur_total:.1f} s** (papermill\n"
        f"{nb['metadata']['papermill'].get('version', '?')}). Compteurs {counts[0]} a {counts[-1]}, sorties commitees.\n"
        f"Durees des blocs (s) : {durees}.\n\n"
        f"## {spec.get('confront_title', 'Confrontation au Python (sorties commitees)')}\n\n"
        "| Cellule | Constat |\n|---|---|\n"
        f"{confront}\n\n"
        "## Ecarts declares\n\n"
        f"{diffs}\n\n"
        "## Organes (worktree, apres le dernier commit)\n\n"
        "- `check_rust_notebook_contract.py <carnet>` : 0 finding.\n"
        f"- `check_rust_conformance.py --entry {basename(spec['conf_rel'])}` : {n_meas} mesures conformes, 0 divergence.\n"
        f"- `check_twin_parity.py --pair \"{spec['pair_name']}\"` : OK (DRIFT=0, MISSING=0).\n"
        "- `check_twin_attestation_squash.py --base origin/main --head HEAD` : verdict OK.\n"
        "- `check_notebook_navlinks.py` (carnet Rust, carnet Python) : 0 lien casse.\n"
        + getattr(mod, "EXTRA_ORGANS", "- Pre-commit : hooks passes ; `scrub-papermill-paths` ramene les chemins papermill absolus au\n"
                                       "  nom de fichier (normalisation toleree, ou tool MCP `normalize_papermill_paths`).\n\n")
        + "Le genre declare est pris dans l'enumeration close (pas de genre `notebook-rust` dans l'organe).\n\n"
        + f"{see_txt}\n"
    )


def guard_pr_body(body: str) -> None:
    """Garde pre-POST : corps assez long et qui n'est pas un objet JSON deguise."""
    need(len(body) > 500 and "\n{\n" not in body[:50], "garde post-POST : corps de PR suspect")


def published_length(got_body: str | None) -> int:
    """Longueur du corps publie, fins de ligne CRLF de l'API ramenees a LF."""
    return len((got_body or "").replace("\r\n", "\n"))


def body_mismatch(sent: str, got_body: str | None) -> str | None:
    """Garde post-POST : motif d'ecart de longueur publiee, None si la longueur concorde."""
    blen = published_length(got_body)
    if blen != len(sent):
        return f"garde post-POST : corps publie {blen} caracteres pour {len(sent)} envoyes"
    return None


def body_looks_json(got_body: str | None) -> bool:
    """Vrai si le corps publie ressemble a un objet JSON (debut par ``{``)."""
    return (got_body or "").lstrip().startswith("{")


# ------------------------------------------------------------------ faits d'execution

def execution_state(nb: dict) -> dict:
    """Juge l'execution d'un carnet deja charge et rend ses faits.

    Refuse (``Stop``) une sortie d'erreur, une cellule de code sans compteur,
    ou un carnet sans duree papermill. Rend cellules de code, compteurs,
    duree totale et durees des blocs.
    """
    code = m.code_cells(nb)
    n_code = len(code)
    errs = [o for c in nb["cells"] for o in c.get("outputs", []) if o.get("output_type") == "error"]
    counts = [c.get("execution_count") for c in nb["cells"] if c["cell_type"] == "code"]
    need(not errs and None not in counts and len(counts) == n_code,
         f"execution : erreurs={len(errs)} compteurs={counts}")
    pm = (nb.get("metadata") or {}).get("papermill") or {}
    need(pm.get("duration") is not None,
         "carnet non execute (metadata.papermill.duration absent) : execute-le via le MCP "
         "jupyter-papermill puis relance resume")
    dur_total = nb["metadata"]["papermill"]["duration"]
    durs = [round(c["metadata"]["papermill"]["duration"], 1) for c in nb["cells"] if c["cell_type"] == "code"]
    return {"code_cells": n_code, "counts": counts, "duration": dur_total, "durations": durs}


def execution_state_label(nb: dict | None) -> str:
    """Etat d'execution du carnet Rust : absent, source (execution attendue) ou execute."""
    if nb is None:
        return "absent"
    return "execute" if m.execution_evidence(nb) else "source (execution attendue)"


def execution_duration(nb: dict) -> float | None:
    """Duree d'execution d'un carnet (papermill, a defaut ``executionDuration``)."""
    return ((nb.get("metadata", {}).get("papermill") or {}).get("duration")
            or nb.get("metadata", {}).get("executionDuration"))


def execution_call(rs_path, timeout: int) -> str:
    """Appel MCP ``execute_notebook`` conseille pour le carnet Rust (une ligne)."""
    path = str(rs_path).replace("\\", "/")
    return (f"execute_notebook(input_path={path}, output_path={path}, kernel_name='rust', "
            f"mode='sync', timeout={timeout}s)")


def prepare_execution_lines(rs_path, timeout: int) -> list[str]:
    """Lignes de journal de l'execution attendue (geste du conducteur via le MCP)."""
    return [
        "  execution attendue (geste du conducteur, via le MCP jupyter-papermill) :",
        f"    {execution_call(rs_path, timeout)}",
        "    puis normalize_papermill_paths (chemins papermill au nom de fichier)",
    ]


def clean_tracked_lines(porcelain: str) -> list[str]:
    """Lignes de ``git status --porcelain`` hors fichiers non suivis (``??``)."""
    return [line for line in porcelain.splitlines() if not line.startswith("??")]


# ------------------------------------------------------------------ messages de commit

def commit1_message(mod, opts: DeliveryOpts, nb: dict, state: dict) -> str:
    """Message du commit 1 (carnet Rust assemble, execute) pose dans le worktree."""
    spec = mod.SPEC
    rs_rel = f"{spec['series']}/{spec['stem']}-Rust.ipynb"
    n_code = state["code_cells"]
    dur_total = state["duration"]
    durees = ", ".join(f"{d:g}" for d in state["durations"])
    idx = "/".join(str(i) for i in m.code_cells(nb))
    n_meas, _, tol_txt = measure_tolerance(mod.measures())
    campaign = f" ({opts.campaign})" if opts.campaign else ""
    return (
        f"{spec['commit_title']}\n\n"
        f"Troisieme cote de la paire{campaign} : {basename(rs_rel)}, kernel evcxr,\n"
        f"{len(nb['cells'])} cellules ({n_code} de code aux indices {idx}), execute de bout en bout\n"
        f"(0 erreur, {dur_total:.1f} s ; durees des blocs {durees} s).\n\n"
        f"{spec['one_line']}\n\n"
        "Registres : cle rust et difference connue dans twin_pairs.d ; entree de\n"
        f"rust_conformance.d a {n_meas} mesures, {tol_txt}. Contrat du carnet Rust : 0 finding.\n"
        "Navlinks : 0 lien casse.\n\n"
        "Cote Python : " + default_py_note(spec) + ". README de la serie : lien Rust.\n\n"
        + f"{see_text(spec, opts.issue)}\n\n"
        + f"Lane: {opts.lane}\n"
        + coauthor_trailer(opts.coauthor)
    )


def commit1_files(spec: dict, paths: dict) -> list[str]:
    """Fichiers du commit 1 : carnets, README de la serie, registres et fichiers produits par l'execution."""
    return [paths["rs_rel"], paths["py_rel"], f"{paths['series']}/README.md", spec["pair_rel"],
            spec["conf_rel"]] + list(spec.get("extra_rel", []))


def deliver_result(opts: DeliveryOpts, nb: dict, state: dict, head1: str, head2: str, nb_id,
                   att_name: str, n_meas: int, n_tol: int) -> dict:
    """Contenu du ``deliver.json`` d'une page livree (PR encore inconnue)."""
    return {"key": opts.key, "branch": opts.branch, "commits": [head1, head2], "nb_id": nb_id,
            "duration": state["duration"], "durations": state["durations"], "measures": n_meas,
            "attestation": att_name, "pr": None, "cells": len(nb["cells"]),
            "code_cells": state["code_cells"], "tolerances": n_tol}


def resume_attestation_reason(mod, opts: DeliveryOpts, nb: dict, state: dict) -> str:
    """Raison de l'attestation de parite au commit 2 de la reprise."""
    spec = mod.SPEC
    rs_rel = f"{spec['series']}/{spec['stem']}-Rust.ipynb"
    campaign = f" ({opts.campaign})" if opts.campaign else ""
    return (f"Troisieme cote ajoutee a la paire (#{opts.issue}{campaign}) : {basename(rs_rel)}, kernel evcxr, "
            f"{len(nb['cells'])} cellules, {state['code_cells']} de code, execute de bout en bout (0 erreur). "
            f"{spec['attestation_reason']} Cote Python : " + default_py_note(spec) + ". Cote C# inchange.")


def attestation_commit_args(*, subject: str, detail: str, issue: str, lane: str,
                            coauthor: str | None) -> list[str]:
    """Arguments ``-m`` du commit d'attestation de parite (sujet, detail, See, Lane)."""
    args = ["-m", subject, "-m", detail, "-m", f"See #{issue}", "-m", f"Lane: {lane}"]
    if coauthor:
        args += ["-m", f"Co-Authored-By: {coauthor}"]
    return args


def resume_attestation_commit_args(opts: DeliveryOpts, scope_prefix: str, att_name: str) -> list[str]:
    """Arguments du commit 2 (attestation de parite apres ajout du cote Rust)."""
    return attestation_commit_args(
        subject=f"Chore({scope_prefix}): attestation de parite apres ajout du cote Rust ({opts.key})",
        detail=(f"Attestation {att_name[:4]} (audit_kind measured) : blobs des cotes apres le commit "
                "du jumeau Rust. --update en DERNIERE operation (cf #8957)."),
        issue=opts.issue, lane=opts.lane, coauthor=opts.coauthor)


def fix_attestation_commit_args(opts: DeliveryOpts, scope_prefix: str) -> list[str]:
    """Arguments du commit d'attestation rafraichie apres correctif markdown."""
    return attestation_commit_args(
        subject=f"Chore({scope_prefix}): attestation de parite rafraichie apres correctif markdown ({opts.key})",
        detail=("Attestation du jour rafraichie (audit_kind measured) : blobs des cotes apres le commit "
                "du correctif. --update en DERNIERE operation (cf #8957)."),
        issue=opts.issue, lane=opts.lane, coauthor=opts.coauthor)


def attestation_update_args(nt: str, spec: dict, lane: str, reason: str) -> list[str]:
    """Commande de rafraichissement de l'attestation de parite (``--update`` en derniere operation)."""
    return [f"{nt}/check_twin_parity.py", "--pair", spec["pair_name"], "--update",
            "--by", lane, "--reason", reason, "--audit-kind", "measured"]


def fix_branch(spec: dict, opts: DeliveryOpts) -> str:
    """Branche d'un correctif : celle declaree par la spec, sinon celle de la page."""
    return spec.get("branch") or opts.branch


def ensure_lane_trailer(message: str, lane: str) -> str:
    """Ajoute le trailer ``Lane: <lane>`` au message de commit du correctif s'il manque."""
    if not message.rstrip("\n").endswith("Lane: " + lane):
        message = message.rstrip("\n") + f"\n\nLane: {lane}\n"
    return message


def fix_attestation_reason(mod, opts: DeliveryOpts, fix_note: str) -> str:
    """Raison de l'attestation rafraichie apres un correctif markdown."""
    spec = mod.SPEC
    rs_rel = f"{spec['series']}/{spec['stem']}-Rust.ipynb"
    return (f"Correctif markdown apres livraison (#{opts.issue}) : {basename(rs_rel)}, {fix_note}. "
            f"{spec['attestation_reason']} Cote Python : " + (spec.get("py_note") or "") + ". Cote C# inchange.")


# ------------------------------------------------------------------ reponses git / gh

def pr_list_urls(stdout: str) -> list[str]:
    """URLs des PR rendues par ``gh pr list --json number,url,state`` (vide si illisible)."""
    try:
        return [row["url"] for row in json.loads(stdout) if row.get("number")]
    except ValueError:
        return []


def pr_create_url(stdout: str) -> str:
    """URL de PR lue dans la sortie de ``gh pr create`` (refuse si absente)."""
    urls = [line for line in stdout.split("\n") if "pull/" in line]
    need(bool(urls), "URL de PR absente")
    return urls[-1].strip()


def pr_number(url: str) -> str:
    """Numero de PR extrait de son URL."""
    return re.search(r"pull/(\d+)", url).group(1)


def pr_from_deliver(text: str | None) -> str | None:
    """Champ ``pr`` d'un ``deliver.json`` deja lu (None s'il est absent ou sans PR)."""
    return json.loads(text).get("pr") if text is not None else None


def chain_prev(tier: str, pr_url: str) -> str:
    """Grain precedent qui suit la PR livree d'une cle : ``TIER/notebook-python #N``."""
    return f"{tier}/notebook-python #{pr_number(pr_url)}"


# ------------------------------------------------------------------ commandes d'organes

def prepare_organ_commands(nt: str, spec: dict) -> list[tuple[str, list[str]]]:
    """Commandes des organes de pre-vol jouees avant le commit 1 (carnet execute)."""
    py_rel = f"{spec['series']}/{spec['stem']}-Python.ipynb"
    rs_rel = f"{spec['series']}/{spec['stem']}-Rust.ipynb"
    return [
        ("contrat", [f"{nt}/check_rust_notebook_contract.py", rs_rel]),
        ("conformite", [f"{nt}/check_rust_conformance.py", "--entry", basename(spec["conf_rel"])]),
        ("navlinks_rust", [f"{nt}/check_notebook_navlinks.py", "--include-untracked", rs_rel]),
        ("navlinks_python", [f"{nt}/check_notebook_navlinks.py", "--include-untracked", py_rel]),
    ]


def final_control_commands(nt: str, spec: dict, label_prefix: str = "") -> list[tuple[str, list[str]]]:
    """Commandes des controles finaux : pare, attestation, conformite."""
    return [
        (f"{label_prefix}parity", [f"{nt}/check_twin_parity.py", "--pair", spec["pair_name"]]),
        (f"{label_prefix}squash", [f"{nt}/check_twin_attestation_squash.py", "--base", "origin/main",
                                   "--head", "HEAD"]),
        (f"{label_prefix}conformite2", [f"{nt}/check_rust_conformance.py", "--entry", basename(spec["conf_rel"])]),
    ]


def fix_organ_commands(nt: str, spec: dict, base_path: str) -> list[tuple[str, list[str]]]:
    """Commandes des organes joues apres le typage des fences, avant le commit du correctif."""
    py_rel = f"{spec['series']}/{spec['stem']}-Python.ipynb"
    rs_rel = f"{spec['series']}/{spec['stem']}-Rust.ipynb"
    return [
        ("fix_enrich_rust", [f"{nt}/enrich_quality_ci.py", "--base", "NONE", "--head", rs_rel]),
        ("fix_enrich_python", [f"{nt}/enrich_quality_ci.py", "--base", base_path, "--head", py_rel]),
        ("fix_contrat", [f"{nt}/check_rust_notebook_contract.py", rs_rel]),
        ("fix_conformite", [f"{nt}/check_rust_conformance.py", "--entry", basename(spec["conf_rel"])]),
        ("fix_navlinks_rust", [f"{nt}/check_notebook_navlinks.py", rs_rel]),
        ("fix_navlinks_python", [f"{nt}/check_notebook_navlinks.py", py_rel]),
    ]


def check_report_lines(opts: DeliveryOpts, wt, head_branch: str, n_ahead: int,
                       dirty: list[str], att_names: list[str], exec_state: str,
                       pr: str | None) -> list[str]:
    """Lignes du rapport d'etat d'une page (sous-commande check, lecture seule)."""
    lines = [
        f"  worktree : {wt} ; branche {head_branch!r} ({opts.branch!r} attendue)",
        f"  commits depuis origin/main : {n_ahead} ; fichiers sales : {len(dirty)}",
        f"  carnet Rust : {exec_state} ; attestations du jour : {att_names}",
        f"  deliver.json : {'PR ' + str(pr) if pr else 'aucun'}",
    ]
    if head_branch != opts.branch:
        lines.append("  ATTENTION : le worktree n'est pas sur la branche de la page")
    return lines


# ------------------------------------------------------------------ marqueur [DELIVERED]

def spec_line(spec_issue: int | None, unreadable: dict[int, str]) -> str:
    """Ligne « Page de spec » du marqueur, selon la presence et la lisibilite de l'issue de spec."""
    if spec_issue is None:
        return ("Page de spec : aucune issue dédiée ; le contenu de la page (amorce, écarts de forme) est "
                "repris dans le corps de la PR.")
    if spec_issue in unreadable:
        return (f"Page de spec : l'issue #{spec_issue} ne se lit plus ({unreadable[spec_issue]}) ; cause non établie ; "
                "le contenu de la page est repris dans le corps de la PR.")
    return f"Page de spec : #{spec_issue}."


def marker_ref(issue: str, branch_suffix: str) -> str:
    """Reference distante de suivi de la branche d'une page."""
    return f"origin/feature/{issue}-{branch_suffix}-rust"


def delivered_item(cle: str, pr, spec_issue: int | None, files: list[str], rs: str, spec: dict,
                   nb: dict, dur, conf: str, txt: str, unreadable: dict[int, str], lane: str,
                   scratch: str) -> dict:
    """Entree du manifeste d'un marqueur ``[DELIVERED]`` et corps du commentaire.

    Toutes les donnees sont deja lues par l'organe : fichiers changes sur la
    branche, carnet Rust, texte de l'entree de conformite.
    """
    code = [c for c in nb["cells"] if c["cell_type"] == "code"]
    errs = sum(1 for c in code for o in c.get("outputs", []) if o.get("output_type") == "error")
    ids = re.findall(r"^\s*- id:", txt, re.M)
    tols = re.findall(r"^\s*tolerance:\s*([0-9.eE+-]+)", txt, re.M)
    n_tol = sum(1 for t in tols if float(t) != 0.0)
    atts = [f for f in files if re.search(r"/twin_pairs\.d/[^/]+/\d{4}-\d{4}-\d\d-\d\d-.*\.yaml$", f)]
    diffs = spec.get("differences") or []
    # Layout C# : les mesures confrontent le jumeau C# et le carnet Python au carnet Rust.
    nature = ("mesures de sortie, jumeau C# et carnet Python contre Rust"
              if spec.get("layout") == "csharp" else "mesures Python contre Rust")
    body = (
        f"[DELIVERED] lane {lane} -- PR #{pr} -- paths: {', '.join(files)}\n\n"
        f"Page de la station livree : `{basename(rs)}`, PR #{pr}.\n\n"
        f"- {(spec.get('one_line') or '').strip()}\n"
        f"- Exécution réelle sur le noyau `rust` (evcxr) : {len(code)}/{len(code)} cellules de code, "
        f"{errs} erreur, {float(dur):.1f} s.\n"
        f"- Conformité : {len(ids)} {nature}, dont {n_tol} à tolérance déclarée "
        f"(`{conf.rsplit('/', 1)[-1]}`) ; attestation de parité `{', '.join(basename(a) for a in atts)}`.\n"
        f"- Écarts de forme déclarés : {len(diffs)} (registre de paire, `known_differences`).\n"
        f"- {spec_line(spec_issue, unreadable)}\n"
        f"- Markdown : {(spec.get('markdown_note') or '').strip()}\n"
        f"- Reste : revue et fusion (ai-01).\n"
    )
    return dict(cle=cle, pr=pr, files=files, cells=len(code), errors=errs, duration=dur,
                measures=len(ids), tolerances=n_tol, differences=len(diffs), atts=atts, body=body,
                scratch=scratch)


def delivered_summary(item: dict) -> str:
    """Ligne de resume d'un marqueur prepare (sortie console de ``marker-prepare``)."""
    atts = [basename(a) for a in item["atts"]]
    return (f"{item['cle']} PR {item['pr']} : {len(item['files'])} fichiers, {item['cells']} cellules, "
            f"{item['errors']} erreur, {float(item['duration']):.1f} s, {item['measures']} mesures "
            f"({item['tolerances']} tol.), {item['differences']} ecarts, attestations {atts}")


def marker_payload(body: str) -> str:
    """Charge utile JSON du POST d'un commentaire de marqueur."""
    return json.dumps({"body": body}, ensure_ascii=False)


def comment_id(stdout: str) -> str:
    """Identifiant du commentaire cree, lu dans la reponse JSON de l'API."""
    return json.loads(stdout)["id"]


def guard_marker_comment(sent: str, got: str | None) -> dict:
    """Garde post-POST d'un commentaire de marqueur : longueur et structure.

    La relecture ``--jq .body`` ramene les fins de ligne CRLF a LF et un saut
    final. Structure : pas un objet JSON, sans piege ``@D:``, commencant par
    ``[DELIVERED] lane ``. Rend les deux verdicts et les longueurs comparees.
    """
    got_lf = (got or "").replace("\r\n", "\n").rstrip("\n")
    want = sent.rstrip("\n")
    ok_len = len(got_lf) == len(want)
    ok_struct = (not got_lf.lstrip().startswith("{") and "@D:" not in got_lf
                 and got_lf.startswith("[DELIVERED] lane "))
    return {"ok_len": ok_len, "ok_struct": ok_struct, "got_len": len(got_lf), "want_len": len(want)}
