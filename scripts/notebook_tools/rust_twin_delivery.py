#!/usr/bin/env python3
"""Machine a etats de livraison des carnets Rust jumeaux (paquet rust-twin).

Couche CLI/runner : commandes externes (git, organes, ``gh``) par un runner
injectable, lectures et ecritures du worktree, etapes de la machine, ligne de
commande. La logique pure (corps de PR, gardes, messages de commit, marqueurs,
parsing des reponses, commandes d'organes) vit dans
``rust_twin_delivery_analyse.py`` et est re-exportee ici.

Trois etapes par page, l'execution etant un geste du conducteur :

1. ``prepare`` : cree (ou reprend) le worktree sur la branche de la page et y
   assemble le carnet Rust SOURCE (sorties de l'amorce en attente provisoire).
2. Execution : le conducteur execute le carnet du worktree via le MCP
   ``jupyter-papermill`` (tool ``execute_notebook``, noyau Rust), en place ;
   puis ``normalize_papermill_paths`` ramene les chemins absolus de
   ``metadata.papermill`` au nom de fichier (normalisation toleree).
3. ``resume`` : verifie l'execution, pose les registres, joue les organes,
   commite (carnet puis attestation de parite), pousse et ouvre la PR. La
   reprise est sans option : l'etat se lit dans le worktree (0 commit :
   registres et commit 1 attendus ; 1 commit : attestation puis commit 2 ;
   2 commits avec ``--two`` : controles finaux, push, PR).

``check`` rend l'etat d'une page sans rien ecrire ; ``chain --stage
prepare|resume`` enchaine les cles (une cle arretee n'arrete pas les
suivantes, ``prev`` suit la PR de la cle precedente) ; ``fix`` applique un
correctif markdown apres livraison ; ``marker-prepare``/``marker-post``
preparent et postent le marqueur ``[DELIVERED] lane ... -- PR #N -- paths:``
sur l'issue umbrella.

Identites : aucune constante de machine ou de lane dans le code -- la lane et
l'issue se donnent par options ou variables d'environnement (``RUST_TWIN_LANE``,
``RUST_TWIN_ISSUE``), le worktree par ``--worktree`` (chemin exact, mode
partage) ou ``--worktree-prefix`` (``<prefix>-<cle>-rust``). Les tests
remplacent les organes et ``gh`` par un runner injecte (``CommandRunner``).

Usage (depuis la racine du depot ; options de chaque sous-commande par ``--help``) :

    python scripts/notebook_tools/rust_twin_delivery.py prepare|resume|check --spec S --key K --worktree WT --lane L --issue N
    python scripts/notebook_tools/rust_twin_delivery.py chain --keys k1,k2 --worktree-prefix P --stage prepare|resume --lane L --issue N
    python scripts/notebook_tools/rust_twin_delivery.py fix --spec S --key K --pr N --worktree WT --message-file F --fix-note "..."
    python scripts/notebook_tools/rust_twin_delivery.py marker-prepare --issue N --pages manifest.json --scratch-root D
    python scripts/notebook_tools/rust_twin_delivery.py marker-post --issue N --scratch-root D
"""
from __future__ import annotations

import argparse
import json
import os
import shlex
import subprocess
import sys
import time
import traceback
from datetime import date
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import rust_twin_page as m  # noqa: E402
from rust_twin_delivery_analyse import (  # noqa: E402, F401
    DeliveryOpts, Stop, attestation_commit_args, attestation_update_args, basename, body_looks_json,
    body_mismatch, chain_prev, check_report_lines, clean_tracked_lines, coauthor_trailer, comment_id,
    commit1_files, commit1_message, default_py_note, deliver_result, delivered_item, delivered_summary,
    ensure_lane_trailer, execution_call, execution_duration, execution_state, execution_state_label,
    final_control_commands, fix_attestation_commit_args, fix_attestation_reason, fix_branch,
    fix_organ_commands, guard_marker_comment, guard_pr_body, marker_payload, marker_ref, measure_tolerance,
    need, page_paths, parse_repo_slug, pr_body, pr_create_url, pr_from_deliver, pr_list_urls, pr_number,
    prepare_execution_lines, prepare_organ_commands, published_length, resolve_branch, resolve_issue,
    resolve_lane, resume_attestation_commit_args, resume_attestation_reason, see_text, spec_line,
)

TOOLS_DIR = Path(__file__).resolve().parent
REPO_ROOT = TOOLS_DIR.parent.parent
NT = "scripts/notebook_tools"  # chemin relatif au worktree : les organes y sont ceux de la branche
TODAY = date.today().isoformat()
LOG: list[str] = []


def log(msg: str) -> None:
    LOG.append(msg)
    print(msg, flush=True)


def tail(out: Path, n: int = 4) -> list[str]:
    return out.read_text(encoding="utf-8", errors="replace").rstrip().split("\n")[-n:]


# ------------------------------------------------------------------ runner

class CommandRunner:
    """Interface d'execution des commandes externes (git, organes, gh), injectable en test."""

    def run(self, cwd: Path, cmd: list[str], out: Path, timeout: int = 900) -> int:
        """Execute une commande avec un cwd explicite, sortie dans un fichier ; rend son code de retour."""
        raise NotImplementedError

    def capture(self, cmd: list[str], cwd: Path, text: bool = True,
                timeout: int | None = None) -> subprocess.CompletedProcess:
        """Execute une commande et rend son resultat complet (stdout interprete ou brut)."""
        raise NotImplementedError


class LocalRunner(CommandRunner):
    """Runner reel : subprocess locaux (git, organes, gh)."""

    def run(self, cwd: Path, cmd: list[str], out: Path, timeout: int = 900) -> int:
        t0 = time.time()
        with out.open("wb") as fh:
            rc = subprocess.call(cmd, cwd=str(cwd), stdout=fh, stderr=subprocess.STDOUT,
                                 timeout=timeout)
        with out.open("ab") as fh:
            fh.write(f"\nexit={rc}\n".encode("utf-8"))
        log(f"  {' '.join(cmd[:3])}... -> exit={rc} ({time.time() - t0:.0f}s) [{out.name}]")
        return rc

    def capture(self, cmd: list[str], cwd: Path, text: bool = True,
                timeout: int | None = None) -> subprocess.CompletedProcess:
        # `errors` seul active le mode texte dans subprocess.run : on ne le passe qu'en mode texte,
        # sinon `text=False` rendrait un stdout str et non bytes (git show | write_bytes | decode).
        if text:
            return subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8",
                                  errors="replace", cwd=str(cwd), timeout=timeout)
        return subprocess.run(cmd, capture_output=True, cwd=str(cwd), timeout=timeout)


# ------------------------------------------------------------------ git

def git_out(runner: CommandRunner, wt: Path, *args: str) -> str:
    # `core.quotePath=false` : les chemins non ASCII sortent citables, pas
    # echappes en octal -- contrat du linteur `quote_path_lint.py` (#30957).
    return runner.capture(
        ["git", "-c", "core.quotePath=false", "-C", str(wt), *args], wt).stdout


def git_bytes(runner: CommandRunner, repo: Path, *args: str) -> bytes:
    return runner.capture(
        ["git", "-c", "core.quotePath=false", "-C", str(repo), *args], repo,
        text=False).stdout


def short_rev(runner: CommandRunner, wt: Path, rev: str) -> str:
    return runner.capture(["git", "-C", str(wt), "rev-parse", "--short", rev], wt).stdout.strip()


def repo_slug(runner: CommandRunner, repo: Path) -> str:
    """Slug ``owner/repo`` de l'origine du depot (pour les appels gh api)."""
    url = runner.capture(["git", "-C", str(repo), "remote", "get-url", "origin"], repo).stdout.strip()
    return parse_repo_slug(url)


# ------------------------------------------------------------------ worktree

def acquire_worktree(repo: Path, wt: Path, branch: str, scratch: Path, runner: CommandRunner) -> int:
    """Place le worktree sur la branche de la cle ; rend le nombre de commits depuis origin/main.

    La branche existe deja (reprise) : on la reprend ; sinon elle nait de origin/main. On ne change de
    branche que sur un arbre propre (suivis et non suivis) : un reste d'une page precedente se melangerait
    a celle-ci. Jamais de stash, de reset ni de suppression.
    """
    if not wt.is_dir():
        need(runner.run(repo, ["git", "fetch", "origin", "main"], scratch / "fetch.out") == 0, "fetch")
        need(runner.run(repo, ["git", "worktree", "add", "-b", branch, str(wt), "origin/main"],
                        scratch / "wt.out") == 0, "worktree add")
    elif git_out(runner, wt, "rev-parse", "--abbrev-ref", "HEAD").strip() != branch:
        lines = git_out(runner, wt, "status", "--porcelain", "--untracked-files=all").splitlines()
        need(not lines, f"worktree partage non propre avant changement de branche : {lines[:5]}")
        need(runner.run(repo, ["git", "fetch", "origin", "main"], scratch / "fetch.out") == 0, "fetch")
        known = runner.capture(["git", "-C", str(wt), "rev-parse", "--verify", "--quiet",
                                f"refs/heads/{branch}"], wt).returncode == 0
        cmd = ["git", "-C", str(wt), "switch", branch] if known else \
            ["git", "-C", str(wt), "switch", "-c", branch, "origin/main"]
        need(runner.run(wt, cmd, scratch / "wt.out") == 0, f"{' '.join(cmd)} : {tail(scratch / 'wt.out')}")
    n_ahead = len(git_out(runner, wt, "rev-list", "origin/main..HEAD").split())
    if n_ahead == 0:
        lines = git_out(runner, wt, "status", "--porcelain", "--untracked-files=all").splitlines()
        need(not lines, f"branche {branch} sans commit et worktree non propre (reprise manuelle) : {lines[:5]}")
    return n_ahead


# ------------------------------------------------------------------ identifiant de carnet

def mint_id(repo: Path, nb_path: Path) -> None:
    """Pose l'identifiant coursia du carnet s'il est absent (organe notebook_ids)."""
    sys.path.insert(0, str(TOOLS_DIR))
    import notebook_ids as N  # noqa: E402
    existing = {i for i in N.load_ids(repo).values() if i}
    N.mint_into_file(nb_path, N.generate_id(existing))


# ------------------------------------------------------------------ prepare

def prepare_page(opts: DeliveryOpts, spec_module, runner: CommandRunner) -> int:
    """Etape 1 : worktree sur la branche, carnet Rust source assemble ; l'execution vient ensuite."""
    spec = spec_module.SPEC
    scratch = opts.scratch
    scratch.mkdir(parents=True, exist_ok=True)
    rs_rel = f"{spec['series']}/{spec['stem']}-Rust.ipynb"
    try:
        log(f"== {opts.key} : PREPARE {rs_rel}")
        # Garde de la frontiere prepare / execution : re-assembler un carnet deja execute
        # effacerait ses sorties. Elle ne s'applique que si le worktree est DEJA sur la
        # branche de la cle : en mode partage, le carnet present est celui de la cle
        # precedente, que le changement de branche va remplacer.
        rs_path = opts.worktree / rs_rel
        if rs_path.exists():
            head_branch = git_out(runner, opts.worktree, "rev-parse", "--abbrev-ref", "HEAD").strip()
            need(head_branch != opts.branch or not m.execution_evidence(m.nb_load(rs_path)),
                 f"REFUS : {rs_rel} porte une execution (metadata.papermill) -- re-assembler "
                 "effacerait ses sorties ; lance resume")
        n_ahead = acquire_worktree(opts.repo, opts.worktree, opts.branch, scratch, runner)
        log(f"  etat : worktree sur {opts.branch}, {n_ahead} commit(s) depuis origin/main")
        need(n_ahead == 0, f"branche deja engagee ({n_ahead} commit(s)) -- lance resume")
        am_nb = m.nb_load(opts.repo / spec["amorce"])
        m.build(opts.worktree, spec, opts.repo)
        timeout = m.suggested_timeout(am_nb, spec)
        for line in prepare_execution_lines(rs_path, timeout):
            log(line)
        return 0
    except Stop as exc:
        log(f"== {opts.key} STOP : {exc}")
        (scratch / "prepare_failed.txt").write_text("\n".join(LOG) + f"\nSTOP : {exc}\n", encoding="utf-8")
        return 1
    finally:
        (scratch / "prepare_log.txt").write_text("\n".join(LOG) + "\n", encoding="utf-8")


# ------------------------------------------------------------------ resume

def resume_page(opts: DeliveryOpts, spec_module, prev: str, runner: CommandRunner) -> int:
    """Etape 3 : de l'execution aux commits, a la PR. Reprend la ou le worktree en est."""
    mod = spec_module
    spec = mod.SPEC
    scratch = opts.scratch
    scratch.mkdir(parents=True, exist_ok=True)
    wt = opts.worktree
    git = ["git", "-C", str(wt)]
    paths = page_paths(spec, opts)
    rs_rel = paths["rs_rel"]
    att_dir, lane_file = paths["att_dir"], paths["lane_file"]
    scope_prefix = paths["scope_prefix"]
    py = [sys.executable]

    try:
        log(f"== {opts.key} : {rs_rel} (prev {prev})")
        need(wt.is_dir(), f"worktree absent : {wt} -- lance prepare")
        head_branch = git_out(runner, wt, "rev-parse", "--abbrev-ref", "HEAD").strip()
        need(head_branch == opts.branch,
             f"worktree sur {head_branch!r}, la page attend {opts.branch!r} (resume ne change pas de branche)")
        n_ahead = len(git_out(runner, wt, "rev-list", "origin/main..HEAD").split())
        log(f"  etat : worktree sur {opts.branch}, {n_ahead} commit(s) depuis origin/main")

        nb = m.nb_load(wt / rs_rel)
        state = execution_state(nb)
        if not (nb["metadata"].get("coursia") or {}).get("id"):
            mint_id(opts.repo, wt / rs_rel)
            nb = m.nb_load(wt / rs_rel)
            state = execution_state(nb)
        n_code, counts = state["code_cells"], state["counts"]
        dur_total, durs = state["duration"], state["durations"]
        log(f"  execute : {n_code}/{n_code} cellules, 0 erreur, {dur_total:.1f} s ; durees {durs}")
        nb_id = nb["metadata"]["coursia"]["id"]
        log(f"  identifiant : {nb_id}")
        n_meas, n_tol, _ = measure_tolerance(mod.measures())

        if n_ahead == 0:
            need(not opts.two, "--two demande mais aucun commit depuis origin/main")
            n_fence = m.fence_twins(wt, spec)
            need(n_fence == 2 * len(spec.get("fences") or []),
                 f"typage des fences : {n_fence} pour {2 * len(spec.get('fences') or [])} attendus")
            m.registries(wt, spec, mod)
            for label, cmd in prepare_organ_commands(NT, spec):
                need(runner.run(wt, py + cmd, scratch / f"{label}.out") == 0,
                     f"organe {label} : {tail(scratch / f'{label}.out')}")
            (scratch / "commit1.txt").write_text(commit1_message(mod, opts, nb, state), encoding="utf-8")
            runner.run(wt, git + ["add"] + commit1_files(spec, paths), scratch / "add.out")
            rc = runner.run(wt, git + ["commit", "-F", str(scratch / "commit1.txt")], scratch / "commit1.out", timeout=1200)
            if rc != 0:
                st = runner.capture(git + ["status", "--porcelain"], wt).stdout
                log(f"  commit 1 exit={rc} ; status : {st.strip()[:300]}")
                if "scrub-papermill-paths" in (scratch / "commit1.out").read_text(encoding="utf-8", errors="replace"):
                    runner.run(wt, git + ["add", rs_rel], scratch / "add2.out")
                    rc = runner.run(wt, git + ["commit", "-F", str(scratch / "commit1.txt")],
                                    scratch / "commit1b.out", timeout=1200)
            need(rc == 0, f"commit 1 : {tail(scratch / 'commit1.out', 12)}")
            n_ahead = len(git_out(runner, wt, "rev-list", "origin/main..HEAD").split())
        need(n_ahead == (2 if opts.two else 1),
             f"etat inattendu : {n_ahead} commit(s) depuis origin/main au lieu de {2 if opts.two else 1}")
        dirty = clean_tracked_lines(git_out(runner, wt, "status", "--porcelain"))
        need(not dirty, f"fichiers suivis non commites {dirty[:6]}")

        atts = sorted((wt / att_dir).glob(f"*-{TODAY}-{lane_file}.yaml"))
        if opts.two:
            head1, head2 = short_rev(runner, wt, "HEAD~1"), short_rev(runner, wt, "HEAD")
            need(len(atts) == 1, f"attestation du jour : {[p.name for p in atts]}")
        else:
            head1 = short_rev(runner, wt, "HEAD")
            if not atts:
                reason = resume_attestation_reason(mod, opts, nb, state)
                rc = runner.run(wt, py + attestation_update_args(NT, spec, opts.lane, reason),
                                scratch / "attest.out")
                need(rc == 0, f"attestation : {tail(scratch / 'attest.out')}")
                atts = sorted((wt / att_dir).glob(f"*-{TODAY}-{lane_file}.yaml"))
            need(len(atts) == 1, f"attestation du jour : {[p.name for p in atts]}")
            runner.run(wt, git + ["add", str(att_dir)], scratch / "add3.out")
            rc = runner.run(wt, git + ["commit"] + resume_attestation_commit_args(opts, scope_prefix, atts[0].name),
                            scratch / "commit2.out", timeout=1200)
            need(rc == 0, f"commit 2 : {tail(scratch / 'commit2.out')}")
            head2 = short_rev(runner, wt, "HEAD")

        for label, cmd in final_control_commands(NT, spec):
            need(runner.run(wt, py + cmd, scratch / f"{label}.out") == 0,
                 f"controle final {label} : {tail(scratch / f'{label}.out')}")

        body = pr_body(mod, prev, nb, counts, atts[0].name, opts)
        guard_pr_body(body)
        (scratch / "pr_body.md").write_text(body, encoding="utf-8")

        result = deliver_result(opts, nb, state, head1, head2, nb_id, atts[0].name, n_meas, n_tol)
        (scratch / "deliver.json").write_text(json.dumps(result, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
        if opts.no_push:
            log(f"== {opts.key} PRET (non pousse) : commits {head1}, {head2}")
            return 0

        need(runner.run(wt, git + ["push", "-u", "origin", opts.branch], scratch / "push.out") == 0,
             f"push : {tail(scratch / 'push.out')}")
        gh = opts.gh_prefix
        opened = runner.capture(gh + ["pr", "list", "--head", opts.branch, "--state", "all",
                                      "--json", "number,url,state"], opts.repo)
        already = pr_list_urls(opened.stdout)
        if not already:
            cmd = gh + ["pr", "create", "--base", "main", "--head", opts.branch, "--title", spec["commit_title"],
                        "--body-file", str(scratch / "pr_body.md")]
            need(runner.run(opts.repo, cmd, scratch / "prcreate.out") == 0,
                 f"pr create : {tail(scratch / 'prcreate.out')}")
            already = [pr_create_url((scratch / "prcreate.out").read_text(encoding="utf-8", errors="replace"))]
        result["pr"] = already[0]
        prn = pr_number(already[0])
        view = runner.capture(gh + ["pr", "view", prn, "--json", "body,headRefName,author,state"], opts.repo)
        try:
            got = json.loads(view.stdout)
            # L'API rend les fins de ligne du corps en CRLF : la comparaison est faite sur du LF.
            problem = body_mismatch(body, got.get("body"))
            if problem is not None:
                raise Stop(problem)
            blen = published_length(got.get("body"))
            result["pr_author"] = (got.get("author") or {}).get("login")
            result["pr_state"] = got.get("state")
            log(f"  PR {prn} ({got.get('state')}) : corps publie integral ({blen} caracteres), "
                f"auteur {result['pr_author']}")
        except Stop:
            raise
        except Exception as exc:  # noqa: BLE001
            raise Stop(f"garde post-POST illisible : {exc} ; stdout={view.stdout[:200]}")
        (scratch / "deliver.json").write_text(json.dumps(result, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
        log(f"== {opts.key} LIVRE : {result}")
        return 0
    except Stop as exc:
        log(f"== {opts.key} STOP : {exc}")
        (scratch / "deliver_failed.txt").write_text("\n".join(LOG) + f"\nSTOP : {exc}\n", encoding="utf-8")
        return 1
    finally:
        (scratch / "deliver_log.txt").write_text("\n".join(LOG) + "\n", encoding="utf-8")


# ------------------------------------------------------------------ check (lecture seule)

def check_page(opts: DeliveryOpts, spec_module, runner: CommandRunner) -> int:
    """Sous-commande check : rapport d'etat d'une page (lecture seule)."""
    spec = spec_module.SPEC
    paths = page_paths(spec, opts)
    rs_rel, att_dir, lane_file = paths["rs_rel"], paths["att_dir"], paths["lane_file"]
    log(f"== {opts.key} : ETAT {rs_rel}")
    wt = opts.worktree
    if not wt.is_dir():
        log(f"  worktree absent : {wt} (page non preparee, ou livree et worktree retire)")
        return 0
    head_branch = git_out(runner, wt, "rev-parse", "--abbrev-ref", "HEAD").strip()
    n_ahead = len(git_out(runner, wt, "rev-list", "origin/main..HEAD").split())
    dirty = git_out(runner, wt, "status", "--porcelain").splitlines()
    atts = sorted((wt / att_dir).glob(f"*-{TODAY}-{lane_file}.yaml"))
    rs_path = wt / rs_rel
    exec_state = execution_state_label(m.nb_load(rs_path) if rs_path.exists() else None)
    deliver_json = opts.scratch / "deliver.json"
    deliver_txt = deliver_json.read_text(encoding="utf-8") if deliver_json.exists() else None
    for line in check_report_lines(opts, wt, head_branch, n_ahead, dirty,
                                   [p.name for p in atts], exec_state, pr_from_deliver(deliver_txt)):
        log(line)
    return 0


# ------------------------------------------------------------------ chain

def chain(stage: str, keys: list[str], scratch_root: Path, build_opts, runner: CommandRunner) -> int:
    """Enchaine prepare ou resume sur des cles ; une cle arretee n'arrete pas les suivantes.

    En resume, ``prev`` suit la PR de la cle precedente livree (deliver.json) ;
    en prepare, ``prev`` n'est pas utilise.
    """
    prev = build_opts.prev
    rc_all = 0
    for key in keys:
        scratch = scratch_root / key
        spec_path = scratch / "spec.py"
        try:
            if not spec_path.exists():
                log(f"== {key} STOP : spec absente : {spec_path}")
                rc_all = 1
                continue
            spec_module = m.load_spec_module(spec_path)
            opts = build_opts.for_key(key, scratch)
            if stage == "prepare":
                rc = prepare_page(opts, spec_module, runner)
            else:
                rc = resume_page(opts, spec_module, prev, runner)
        except Exception:  # noqa: BLE001 -- une cle ne doit pas arreter les suivantes
            traceback.print_exc()
            (scratch / "deliver_failed.txt").write_text(traceback.format_exc(), encoding="utf-8")
            rc = 1
        rc_all = rc_all or rc
        done = scratch / "deliver.json"
        if rc == 0 and done.exists():
            pr_url = pr_from_deliver(done.read_text(encoding="utf-8"))
            if pr_url:
                prev = chain_prev(build_opts.tier, pr_url)
    return rc_all


# ------------------------------------------------------------------ fix

def fix_page(opts: DeliveryOpts, spec_module, prev: str, pr_num: str, message_file: Path, fix_note: str,
             resume_only: bool, runner: CommandRunner) -> int:
    """Correctif apres livraison : spec a jour sur un worktree deja livre (PR ouverte).

    Etapes : typage `text` des fences declarees (les deux jumeaux, markdown seul) -> organes
    (enrich-quality des deux carnets, contrat, conformite, navlinks) -> commit du correctif
    (message fourni : la prose d'un correctif est propre a son incident) -> attestation
    rafraichie (--update en derniere operation) -> commit de l'attestation -> controles ->
    push -> corps de PR reecrit, garde post-POST incluse.
    """
    mod = spec_module
    spec = mod.SPEC
    scratch = opts.scratch
    scratch.mkdir(parents=True, exist_ok=True)
    wt = opts.worktree
    git = ["git", "-C", str(wt)]
    py = [sys.executable]
    paths = page_paths(spec, opts)
    py_rel, rs_rel = paths["py_rel"], paths["rs_rel"]
    att_dir, lane_file, scope_prefix = paths["att_dir"], paths["lane_file"], paths["scope_prefix"]
    branch = fix_branch(spec, opts)
    atts: list = []

    def finish() -> int:
        for label, cmd in final_control_commands(NT, spec, label_prefix="fix_"):
            need(runner.run(wt, py + cmd, scratch / f"{label}.out") == 0,
                 f"controle final {label} : {tail(scratch / f'{label}.out')}")
        nb = m.nb_load(wt / rs_rel)
        body = pr_body(mod, prev, nb,
                       [c.get("execution_count") for c in nb["cells"] if c["cell_type"] == "code"],
                       atts[-1].name, opts)
        (scratch / "pr_body.md").write_text(body, encoding="utf-8")
        need(runner.run(wt, git + ["push", "origin", branch], scratch / "fix_push.out") == 0,
             f"push : {tail(scratch / 'fix_push.out')}")
        gh = opts.gh_prefix
        rc = runner.run(opts.repo, gh + ["pr", "edit", pr_num, "--body-file", str(scratch / "pr_body.md")],
                        scratch / "fix_preedit.out")
        need(rc == 0, f"pr edit : {tail(scratch / 'fix_preedit.out')}")
        view = runner.capture(gh + ["pr", "view", pr_num, "--json", "body,headRefOid,state"], opts.repo)
        got = json.loads(view.stdout)
        problem = body_mismatch(body, got.get("body"))
        if problem is not None:
            raise Stop(problem)
        need(not body_looks_json(got.get("body")), "corps publie : objet JSON")
        blen = published_length(got.get("body"))
        log(f"  PR {pr_num} : corps publie integral ({blen} caracteres), tete {got['headRefOid'][:11]}, "
            f"etat {got.get('state')}")
        log(f"== {opts.key} CORRIGE")
        return 0

    try:
        LOG.clear()
        log(f"== CORRECTIF {opts.key} : PR {pr_num}")
        need(wt.is_dir(), f"worktree absent : {wt}")
        head_branch = git_out(runner, wt, "rev-parse", "--abbrev-ref", "HEAD").strip()
        need(head_branch == branch,
             f"worktree sur {head_branch!r}, le correctif attend {branch!r}")
        n_ahead = len(git_out(runner, wt, "rev-list", "origin/main..HEAD").split())
        need(n_ahead >= 2, f"branche sans livraison complete : {n_ahead} commit(s) depuis origin/main")
        if resume_only:
            atts = sorted((wt / att_dir).glob(f"*-{TODAY}-{lane_file}.yaml"))
            need(len(atts) >= 1, "attestation du jour absente")
            log(f"  reprise : attestations du jour {[p.name for p in atts]}")
            return finish()
        dirty = clean_tracked_lines(git_out(runner, wt, "status", "--porcelain"))
        need(not dirty, f"worktree sale avant correctif : {dirty[:5]}")
        n_fence = m.fence_twins(wt, spec)
        need(n_fence == 2 * len(spec.get("fences") or []),
             f"typage des fences : {n_fence} pour {2 * len(spec.get('fences') or [])} attendus")
        log(f"  fences typees text : {n_fence} (deux jumeaux)")

        base = scratch / "py_base.ipynb"
        base.write_bytes(git_bytes(runner, opts.repo, "show", f"origin/main:{py_rel}"))
        for label, cmd in fix_organ_commands(NT, spec, str(base)):
            need(runner.run(wt, py + cmd, scratch / f"{label}.out") == 0,
                 f"organe {label} : {tail(scratch / f'{label}.out')}")

        need(message_file.exists(), f"message de correctif absent : {message_file}")
        message = ensure_lane_trailer(message_file.read_text(encoding="utf-8"), opts.lane)
        (scratch / "commit_fix.txt").write_text(message, encoding="utf-8")
        runner.run(wt, git + ["add", rs_rel, py_rel], scratch / "fix_add.out")
        rc = runner.run(wt, git + ["commit", "-F", str(scratch / "commit_fix.txt")], scratch / "fix_commit.out",
                        timeout=1200)
        need(rc == 0, f"commit du correctif : {tail(scratch / 'fix_commit.out', 10)}")

        before = sorted(p.name for p in (wt / att_dir).glob(f"*-{TODAY}-{lane_file}.yaml"))
        reason = fix_attestation_reason(mod, opts, fix_note)
        rc = runner.run(wt, py + attestation_update_args(NT, spec, opts.lane, reason),
                        scratch / "fix_attest.out")
        need(rc == 0, f"attestation : {tail(scratch / 'fix_attest.out')}")
        atts = sorted((wt / att_dir).glob(f"*-{TODAY}-{lane_file}.yaml"))
        log(f"  attestations du jour : avant {before}, apres {[p.name for p in atts]}")
        need(len(atts) >= 1, "attestation du jour absente apres --update")
        runner.run(wt, git + ["add", str(att_dir)], scratch / "fix_add2.out")
        rc = runner.run(wt, git + ["commit"] + fix_attestation_commit_args(opts, scope_prefix),
                        scratch / "fix_commit2.out", timeout=1200)
        need(rc == 0, f"commit attestation : {tail(scratch / 'fix_commit2.out')}")
        return finish()
    except Stop as exc:
        log(f"== {opts.key} STOP : {exc}")
        return 1
    finally:
        (scratch / "fix_log.txt").write_text("\n".join(LOG) + "\n", encoding="utf-8")


# ------------------------------------------------------------------ marqueur [DELIVERED]

def marker_prepare(repo: Path, issue: str, pages: list[dict], unreadable: dict[int, str],
                   scratch_root: Path, runner: CommandRunner, lane: str) -> list[dict]:
    """Prepare les corps des marqueurs [DELIVERED], lus depuis les references distantes de suivi.

    Aucune dependance a un worktree de la page : les pages recentes sont livrees depuis un
    worktree partage, branche par branche -- tout se lit depuis ``origin/feature/...``.
    Chaque entree du manifeste ``pages`` porte : ``key``, ``branch_suffix``, ``pr``,
    ``spec_dir`` (dossier du spec de la page), ``spec_issue`` (numero ou null) et, en option,
    ``spec_fallback`` (faits repris du corps de la PR quand le spec est perdu).
    """
    out = []
    for p in pages:
        cle = p["key"]
        # Lu depuis les references distantes de suivi : aucune dependance a un worktree de la page.
        ref = marker_ref(issue, p["branch_suffix"])
        base = git_out(runner, repo, "merge-base", "origin/main", ref).strip()
        files = git_out(runner, repo, "diff", "--name-only", base, ref).split()
        if not files:
            raise SystemExit(f"{cle} : rien a lire sur {ref} (base {base!r}) -- fetch absent ?")
        spec_path = Path(p["spec_dir"]) / "spec.py"
        if not spec_path.exists():
            cands = sorted(Path(p["spec_dir"]).glob("*spec*.py"))
            spec_path = cands[0] if cands else None
        spec = m.load_spec_module(spec_path).SPEC if spec_path and spec_path.exists() else {}
        if p.get("spec_fallback"):
            spec = dict(spec, **p["spec_fallback"])
        rs = next(f for f in files if f.endswith("-Rust.ipynb"))
        nb = json.loads(git_bytes(runner, repo, "show", f"{ref}:{rs}").decode("utf-8"))
        dur = execution_duration(nb)
        need(dur is not None, f"{cle} : duree d'execution illisible dans {rs}")
        conf = next(f for f in files if "/rust_conformance.d/" in f)
        txt = git_bytes(runner, repo, "show", f"{ref}:{conf}").decode("utf-8")
        item = delivered_item(cle, p["pr"], p.get("spec_issue"), files, rs, spec, nb, dur, conf, txt,
                              unreadable, lane, str(scratch_root / cle))
        (scratch_root / cle).mkdir(parents=True, exist_ok=True)
        (scratch_root / cle / "delivered.md").write_text(item["body"], encoding="utf-8")
        out.append(item)
    (scratch_root / "delivered_all.json").write_text(json.dumps(out, ensure_ascii=False, indent=1),
                                                     encoding="utf-8")
    return out


def marker_post(repo: Path, slug: str, issue: str, items: list[dict], scratch_root: Path,
                runner: CommandRunner, gh_prefix: list[str]) -> int:
    """Poste chaque corps sous l'identite du siege, relit, garde post-POST.

    Garde : longueur publiee egale a la longueur envoyee (CRLF ramenes a LF), corps qui
    n'est pas un objet JSON, sans piege ``@D:``, commencant par ``[DELIVERED] lane ``.
    """
    bad = 0
    gh = gh_prefix
    for it in items:
        payload = scratch_root / it["cle"] / "delivered_payload.json"
        payload.parent.mkdir(parents=True, exist_ok=True)
        payload.write_text(marker_payload(it["body"]), encoding="utf-8")
        r = runner.capture(gh + ["api", f"repos/{slug}/issues/{issue}/comments", "--input", str(payload)],
                           repo)
        (scratch_root / f"delivered_{it['cle']}_post.out").write_text(
            (r.stdout or "") + (r.stderr or "") + f"\nexit={r.returncode}\n", encoding="utf-8")
        if r.returncode != 0:
            print(f"{it['cle']} PR {it['pr']} : ECHEC DU POST (exit {r.returncode})")
            bad += 1
            continue
        cid = comment_id(r.stdout)
        g = runner.capture(gh + ["api", f"repos/{slug}/issues/comments/{cid}", "--jq", ".body"], repo)
        verdict = guard_marker_comment(it["body"], g.stdout)
        ok = verdict["ok_len"] and verdict["ok_struct"]
        print(f"{it['cle']} PR {it['pr']} : commentaire {cid} ({verdict['got_len']} car. pour {verdict['want_len']}) "
              f"{'GARDE OK' if ok else 'GARDE EN ECHEC'}")
        bad += 0 if ok else 1
    return bad


# ------------------------------------------------------------------ CLI

class OptsFactory:
    """Construit les DeliveryOpts d'une cle a partir des options CLI partages."""

    def __init__(self, repo, worktree, worktree_prefix, branch, lane, issue, scope, campaign, tier,
                 two, no_push, coauthor, gh_prefix, scratch_root, prev):
        self.repo = repo
        self.worktree = worktree
        self.worktree_prefix = worktree_prefix
        self.branch = branch
        self.lane = lane
        self.issue = issue
        self.scope = scope
        self.campaign = campaign
        self.tier = tier
        self.two = two
        self.no_push = no_push
        self.coauthor = coauthor
        self.gh_prefix = gh_prefix
        self.scratch_root = scratch_root
        self.prev = prev

    def for_key(self, key: str, scratch: Path | None = None) -> DeliveryOpts:
        scratch = scratch or self.scratch_root / key
        wt = Path(self.worktree) if self.worktree else Path(f"{self.worktree_prefix}-{key}-rust")
        return DeliveryOpts(
            repo=Path(self.repo), worktree=wt,
            branch=self.branch or f"feature/{self.issue}-{key}-rust",
            lane=self.lane, issue=self.issue, key=key, scratch=Path(scratch),
            scope=self.scope, campaign=self.campaign, tier=self.tier, two=self.two,
            no_push=self.no_push, coauthor=self.coauthor, gh_prefix=list(self.gh_prefix))


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        prog="rust_twin_delivery.py",
        description="Machine a etats de livraison des carnets Rust jumeaux (prepare / execution MCP / resume).")
    sub = ap.add_subparsers(dest="action", required=True)

    def common(p, *, spec_key=True):
        p.add_argument("--spec")
        p.add_argument("--key")
        p.add_argument("--repo", default=str(REPO_ROOT))
        p.add_argument("--worktree", default=None,
                       help="worktree partage (un chemin pour toutes les cles)")
        p.add_argument("--worktree-prefix", default=None,
                       help="un worktree par cle : <prefix>-<cle>-rust")
        p.add_argument("--lane", default=None, help="identite <machine:workspace> (ou RUST_TWIN_LANE)")
        p.add_argument("--issue", default=None, help="numero de l'issue umbrella (ou RUST_TWIN_ISSUE)")
        p.add_argument("--branch", default=None, help="branche (defaut : feature/<issue>-<cle>-rust)")
        p.add_argument("--scratch", default=None,
                       help="dossier de journal de la cle (defaut : <repo>/.tmp/rust-twin-delivery/<cle>)")
        p.add_argument("--scope", default=None, help="famille du commit d'attestation (ex : gametheory)")
        p.add_argument("--campaign", default=None, help="libelle de campagne (ex : station 3c)")
        p.add_argument("--coauthor", default=None,
                       help="trailer Co-Authored-By eventuel (ou RUST_TWIN_COAUTHOR) ; aucun par defaut")
        p.add_argument("--gh-prefix", default="gh",
                       help="commande gh (defaut : gh ; siège sous App : \"python scripts/ci/gh_seat_config.py run -- gh\")")

    p = sub.add_parser("prepare", help="worktree + assemblage du carnet source ; l'execution MCP vient ensuite")
    common(p)
    p = sub.add_parser("resume", help="execution faite : organes, commits, attestation, push, PR")
    common(p)
    p.add_argument("--prev", required=True, help="grain precedent : \"TIER/GENRE #PR\"")
    p.add_argument("--tier", default="DEEP")
    p.add_argument("--two", action="store_true",
                   help="les deux commits sont deja la : controle final, push, PR")
    p.add_argument("--no-push", action="store_true")

    p = sub.add_parser("check", help="etat d'une page, lecture seule")
    common(p)

    p = sub.add_parser("chain", help="enchaine prepare ou resume sur des cles ; prev suit la PR precedente")
    common(p)
    p.add_argument("--keys", required=True, help="cles separees par des virgules ; <scratch-root>/<cle>/spec.py")
    p.add_argument("--stage", choices=["prepare", "resume"], default="resume")
    p.add_argument("--scratch-root", default=None, help="defaut : <repo>/.tmp/rust-twin-delivery")
    p.add_argument("--prev", default="prev inconnu", help="grain precedent initial (resume)")
    p.add_argument("--tier", default="DEEP")
    p.add_argument("--two", action="store_true")
    p.add_argument("--no-push", action="store_true")

    p = sub.add_parser("fix", help="correctif markdown apres livraison (PR ouverte)")
    common(p)
    p.add_argument("--prev", required=True, help="grain precedent : \"TIER/GENRE #PR\"")
    p.add_argument("--pr", required=True, help="numero de la PR ouverte")
    p.add_argument("--message-file", required=True,
                   help="fichier du message du commit de correctif (la prose est propre a l'incident)")
    p.add_argument("--fix-note", required=True, help="resume du correctif, pour la raison d'attestation")
    p.add_argument("--resume", action="store_true",
                   help="correctif et attestation deja commites : controles, push, corps")

    p = sub.add_parser("marker-prepare", help="prepare les marqueurs [DELIVERED] depuis les refs distantes")
    p.add_argument("--repo", default=str(REPO_ROOT))
    p.add_argument("--issue", default=None)
    p.add_argument("--pages", required=True, help="manifeste JSON des pages livrees")
    p.add_argument("--scratch-root", default=None, help="defaut : <repo>/.tmp/rust-twin-delivery")
    p.add_argument("--unreadable", default="", help="JSON {issue: texte}, pages de spec illisibles")
    p.add_argument("--only", default="", help="cles des pages a preparer ou a poster, separees par des virgules")

    p = sub.add_parser("marker-post", help="poste les marqueurs [DELIVERED], relit, garde post-POST")
    p.add_argument("--repo", default=str(REPO_ROOT))
    p.add_argument("--issue", default=None)
    p.add_argument("--scratch-root", default=None)
    p.add_argument("--only", default="")
    p.add_argument("--gh-prefix", default="gh")
    p.add_argument("--slug", default=None, help="owner/repo (defaut : derive de l'origine git)")

    a = ap.parse_args(argv)
    runner: CommandRunner = LocalRunner()
    repo = Path(a.repo)
    try:
        return _dispatch(a, runner, repo)
    except Stop as exc:
        print(f"STOP : {exc}")
        return 1


def _factory(a, repo: Path, lane: str, issue: str, scratch_root: Path) -> OptsFactory:
    """Fabrique des options d'une cle, a partir des options CLI partagees et de l'environnement."""
    coauthor = a.coauthor if a.coauthor is not None else os.environ.get("RUST_TWIN_COAUTHOR")
    return OptsFactory(repo, a.worktree, a.worktree_prefix, a.branch, lane, issue, a.scope, a.campaign,
                       getattr(a, "tier", "DEEP"), getattr(a, "two", False), getattr(a, "no_push", False),
                       coauthor, shlex.split(a.gh_prefix), scratch_root, getattr(a, "prev", ""))


def _dispatch(a, runner: CommandRunner, repo: Path) -> int:
    if a.action in ("prepare", "resume", "check", "fix"):
        lane = resolve_lane(a.lane, os.environ)
        issue = resolve_issue(a.issue, os.environ)
        need(bool(a.spec and a.key), "--spec et --key requis")
        scratch_root = Path(a.scratch) if a.scratch else repo / ".tmp" / "rust-twin-delivery"
        factory = _factory(a, repo, lane, issue, scratch_root)
        opts = factory.for_key(a.key, Path(a.scratch) if a.scratch else None)
        spec_module = m.load_spec_module(a.spec)
        if a.action == "prepare":
            return prepare_page(opts, spec_module, runner)
        if a.action == "resume":
            return resume_page(opts, spec_module, a.prev, runner)
        if a.action == "check":
            return check_page(opts, spec_module, runner)
        return fix_page(opts, spec_module, a.prev, a.pr, Path(a.message_file), a.fix_note, a.resume, runner)

    if a.action == "chain":
        lane = resolve_lane(a.lane, os.environ)
        issue = resolve_issue(a.issue, os.environ)
        scratch_root = Path(a.scratch_root) if a.scratch_root else repo / ".tmp" / "rust-twin-delivery"
        factory = _factory(a, repo, lane, issue, scratch_root)
        keys = [k.strip() for k in a.keys.split(",") if k.strip()]
        return chain(a.stage, keys, scratch_root, factory, runner)

    issue = resolve_issue(a.issue, os.environ)
    scratch_root = Path(a.scratch_root) if a.scratch_root else repo / ".tmp" / "rust-twin-delivery"
    keys = {k.strip() for k in a.only.split(",") if k.strip()} or None
    if a.action == "marker-prepare":
        lane = resolve_lane(None, os.environ)
        pages = json.loads(Path(a.pages).read_text(encoding="utf-8"))
        unreadable = {int(k): v for k, v in json.loads(a.unreadable or "{}").items()}
        if keys:
            pages = [p for p in pages if p["key"] in keys]
        try:
            items = marker_prepare(repo, issue, pages, unreadable, scratch_root, runner, lane)
        except Stop as exc:
            print(f"marker-prepare STOP : {exc}")
            return 1
        for it in items:
            print(delivered_summary(it))
        return 0
    items = json.loads((scratch_root / "delivered_all.json").read_text(encoding="utf-8"))
    if keys:
        items = [it for it in items if it["cle"] in keys]
    slug = a.slug or repo_slug(runner, repo)
    return 1 if marker_post(repo, slug, issue, items, scratch_root, runner, shlex.split(a.gh_prefix)) else 0


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    sys.exit(main())
