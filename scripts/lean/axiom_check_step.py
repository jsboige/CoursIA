#!/usr/bin/env python3
"""Proof-integrity axiom check, the CI step shared by two callers (#17336).

Extracted VERBATIM from the `Run axiom check` heredoc of
.github/workflows/lean-axiom.yml (reusable, non-matrix lakes) so the matrix
path (.github/actions/lean-axiom -> lean-build.yml ci-matrix) runs the SAME
rule instead of carrying a second copy. The heredoc's own design rule --
"the filter lives in the script (unit-tested) so the gate never carries a
second copy" -- applies to the gate itself too.

Contract (identical to the workflow step it replaces): all inputs arrive via
environment variables, never via cwd --

  MODULES               dotted module list, comma-separated, or '*' (#10889:
                        runtime derivation by walking every *.lean under the
                        project root, exactly what `lake build` compiles)
  PROJECT_PATH          repo-relative lake root
  DISPLAY_NAME          job label
  ALLOW                 comma-separated extra whitelisted axioms, OR
                        '@<repo-relative path>' to a file source of truth,
                        one name per line (#21905)
  FAIL_ON_SORRY         'true' (default) gates on transitive sorryAx
  INCLUDE_I18N_SIBLINGS 'true' keeps `_en` siblings in the '*' derivation
  AXIOM_DECLARATIONS    comma-separated namespace-qualified declaration names
                        PINNED by the caller (manifest key
                        `axiom-declarations`, opt-in). Empty (default) =
                        the enumeration alone, the historical rule.

A pin closes a blind spot the enumeration cannot: the enumeration only sees
what a module DECLARES, so a live `#print axioms <decl>` command is never
run -- a command is neither a declaration nor a `sorry` token. That empties
a witness file (imports plus commands) of anything auditable, and leaves a
command naming an imported theorem equally unexecuted. With a pin, a module
probes its enumeration PLUS the pinned names its OWN source names by a
`#print axioms` command (`lean_server.print_axioms_commands` +
`declarations_named_by_commands`), through
`LeanVerifier.check_axioms(module, witness_declarations=[...])`: the witness
commands are EXECUTED and become gated, and nothing enumerated is dropped.

Why the pin is filtered per module: each probe is `import <module>` + the
commands, so a name resolves only if that module's imports bring it in. A
list applied to every module would fail closed on the ones that never
carried the command. A pin carried by NO target module is a dead
configuration (typo, renamed declaration, command moved): it fails the run
rather than pass as "pinned".

A witness file kept OUT of the lib globs breaks that premise (#29546): the
`Check.lean` of the `kls` and `sensitivity` lakes is deliberately not built,
so it has no olean and `import Check` cannot resolve -- measured on CI as
`<stdin>:1:0: error: unknown module prefix 'Check'`,
`build_failed_returncode_1`, the moment those two lakes got their pins. For
such a module the probe executes THE FILE (`lake env lean Check.lean`), the
way its notebook already runs it: the `#print axioms` commands are the
surface to gate, and the module's other commands are the lake's business.

The step also REPORTS the i18n surface it did (or did not) inspect: the
`_en` modules are derived from the same `filter_i18n_siblings` call, and
the log says whether they are in or out (#22453 -- a gate that silently
skips half of a bilingual lake reads like a gate that inspected all of it).

The report names the MODE it applied, because the two modes do not read
`INCLUDE_I18N_SIBLINGS` the same way (#24160):

  '*' (joker)        the flag decides -- it keeps the `_en` siblings in the
                    derived list or drops them; the log says INCLUS/EXCLUS
                    and prints the flag value that drove it.
  explicit list     the LIST is authoritative -- a `_en` module it names IS
                    inspected, whatever the flag says (lean-axiom.yml: the
                    input is "Ignored when target-modules is an explicit
                    list"). The log says INCLUS and prints the flag value
                    WITH ITS REAL EFFECT (none), so an INCLUS next to
                    include_i18n=false is not read as if the flag had
                    driven it.

Both roots come from GITHUB_WORKSPACE + PROJECT_PATH, never from the cwd
(the #8712 defect). stdlib-only at import time; lean_server and
check_target_coverage are imported lazily from the repo checkout.

Exit 0 = no forbidden axioms (and no transitive sorryAx when gated).
Exit 1 = violation, source gap, lake-level vacuity, a pin no target module
carries, or a pinned witness command the probe never MEASURED -- see the
per-module breakdown printed above.
"""

import os
import subprocess
import sys
from pathlib import Path

# Both roots come from the environment, never from the cwd: the cwd of
# this step is an implementation detail of the runner, and depending on
# it is what broke the gate on its first real run (#8712).
repo_root = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
if not (repo_root / "MyIA.AI.Notebooks").exists():
    sys.exit(f"repo root has no MyIA.AI.Notebooks/: {repo_root}")
sys.path.insert(0, str(repo_root / "MyIA.AI.Notebooks" / "SymbolicAI" / "Lean" / "agent_tests"))

from lean_server import LeanVerifier  # noqa: E402

# `axiom_lookup_anomalies` is the complement filter for the
# build_failed_returncode_* path (#10486, ai-01 c.1044). It returns the
# lines of raw_output that are NOT healthy `#print axioms` verdicts --
# i.e. the actual error (unknown constant, type error) wherever it sits
# in the stream. select_diagnostic_lines misses `unknown constant`
# (no `error:` prefix) and falls back to a tail slice, which on a batch
# of 537 commands shows twenty healthy verdicts and hides the cause.
# Same version-skew fallback as above: degrade to the tail slice, never
# crash the gate on an ImportError from an older caller checkout.
try:
    from lean_server import axiom_lookup_anomalies  # noqa: E402
except ImportError:
    def axiom_lookup_anomalies(raw_output, limit=50):
        lines = (raw_output or "").strip().splitlines()
        return lines[-20:]

# `target-modules: "*"` (issue #10889): derive the module list at
# runtime instead of trusting a hand-maintained caller list that drifts
# out of sync with the lake (26 modules were out of view on 4 lakes).
# discover_modules walks exactly what `lake build` compiles -- every
# `*.lean` under the project root minus `.lake/`, `.git`, `node_modules`,
# `.venv`, `lakefile*` and `lean-toolchain`. Its imports are stdlib-only
# (no PyYAML here), so importing it into this step is safe.
project_path = (repo_root / os.environ["PROJECT_PATH"]).resolve()
if not project_path.is_dir():
    sys.exit(f"lake project path does not exist: {project_path}")

modules_raw = os.environ["MODULES"].strip()
include_i18n = (os.environ.get("INCLUDE_I18N_SIBLINGS", "false").strip().lower()
                == "true")
if modules_raw == "*":
    sys.path.insert(0, str(repo_root / "scripts" / "lean"))
    from check_target_coverage import (  # noqa: E402
        discover_modules,
        filter_i18n_siblings,
    )

    # i18n `_en` siblings are excluded by default: any path SEGMENT
    # ending in `_en` (dir or stem -- e.g. `Conway/Life_en.lean`), not
    # only a root-level stem. Mirrors the FR-only measurement of #10889;
    # a caller that wants the full bilingual surface opts in via
    # `include-i18n-siblings: "true"`. The filter lives in the script
    # (unit-tested) so the gate never carries a second copy of the rule.
    #
    # The EXCLUDED surface is DERIVED from that same call (#22453): the
    # set difference `discovered - filter(discovered)` is what the gate
    # skipped, and it is printed below. A gate that silently inspects
    # half a bilingual lake reads like a gate that inspected all of it.
    discovered = set(discover_modules(project_path, None))
    fr_only = set(filter_i18n_siblings(discovered))
    i18n_siblings = sorted(discovered - fr_only)
    # JOKER mode: the flag is the only thing that decides the `_en`
    # surface -- it keeps the siblings in the derived module list or
    # drops them. The label says so, and names the flag value (#24160).
    i18n_status = "INCLUS" if include_i18n else "EXCLUS"
    i18n_note = f"mode joker, include_i18n={str(include_i18n).lower()}"
    modules = sorted(discovered) if include_i18n else sorted(fr_only)
    if not modules:
        sys.exit("target-modules='*' enumerated no modules under "
                 f"{project_path} (no .lean outside .lake/?). "
                 "A gate that inspects nothing must fail, not pass silently.")
else:
    sys.path.insert(0, str(repo_root / "scripts" / "lean"))
    from check_target_coverage import filter_i18n_siblings  # noqa: E402

    modules = [m.strip() for m in modules_raw.split(",") if m.strip()]
    # An explicit list may already name `_en` modules (the gametheory
    # entry does): the SAME filter says which ones, so the rule stays in
    # one place. Those modules ARE inspected -- they are in the list.
    i18n_siblings = sorted(set(modules) - set(filter_i18n_siblings(set(modules))))
    # EXPLICIT-LIST mode: the LIST is authoritative, not the flag. A `_en`
    # module the list names is inspected whatever `include_i18n` says
    # (lean-axiom.yml: the input is "Ignored when target-modules is an
    # explicit list"), so the gate's BEHAVIOUR does not depend on the
    # flag here. The label used to announce "INCLUS (liste explicite)"
    # unconditionally, which read as if the flag had driven the outcome:
    # the same INCLUS appeared next to include_i18n=false. The flag value
    # is now read and printed with its real effect -- none (#24160).
    i18n_status = "INCLUS"
    i18n_note = (f"mode liste explicite, include_i18n="
                 f"{str(include_i18n).lower()} sans effet")
# ALLOW accepte la liste a virgules historique OU '@<chemin>' vers un
# fichier source de verite (un nom par ligne, #21905). Le parsing vit
# dans allow_list.py (unit-teste) pour que le gate ne porte pas une
# seconde copie de la regle -- meme design rule que check_target_coverage
# pour target-modules '*'.
sys.path.insert(0, str(repo_root / "scripts" / "lean"))
from allow_list import parse_allow  # noqa: E402

allow = parse_allow(os.environ.get("ALLOW", ""), repo_root)
display_name = os.environ["DISPLAY_NAME"]

fail_on_sorry = os.environ.get("FAIL_ON_SORRY", "true").strip().lower() == "true"

# Declarations epinglees par le manifeste (`axiom-declarations`) : les
# commandes `#print axioms` qu'un module porte ne sont ni une declaration ni
# un `sorry`, donc l'enumeration ne les execute jamais. Une pin est sondee
# pour les modules dont la SOURCE nomme la commande, EN PLUS de leur
# enumeration -- jamais a sa place.
pinned_declarations = [d.strip() for d in
                       os.environ.get("AXIOM_DECLARATIONS", "").split(",")
                       if d.strip()]
# Compteur par pin : une pin qu'aucun module cible ne porte est une
# configuration morte et fait echouer la jambe (plus bas).
pinned_carried = {d: 0 for d in pinned_declarations}

verifier = LeanVerifier()
verifier.project_dir = str(project_path)

all_clean = True
sorry_modules = []
zero_decl_design = []   # modules that legitimately declare nothing (root aggregators)
total_enumerated = 0    # lake-level non-vacuity (Gesture 2, ai-01 c.84)
print(f"=== Proof integrity axiom check ({display_name}) ===")
print(f"Project: {project_path}")
print(f"Gate on sorry: {'yes' if fail_on_sorry else 'no (reported, not gated)'}")
print(f"Modules: {modules}")
if pinned_declarations:
    print(f"Pinned declarations (axiom-declarations): "
          f"{len(pinned_declarations)} -> {pinned_declarations}")
    print("  A pin is probed for a module only when that module's source "
          "names it by a live `#print axioms` command: the witness commands "
          "are EXECUTED and gated, IN ADDITION to the module's enumeration "
          "(never instead of it). A pin no target module carries fails the "
          "run.")
if i18n_siblings:
    _shown = i18n_siblings[:12]
    _omitted = len(i18n_siblings) - len(_shown)
    print(f"i18n siblings (_en): {len(i18n_siblings)} {i18n_status} ({i18n_note})"
          f" -> {_shown}"
          + (f" ... (+{_omitted} more)" if _omitted else ""))
else:
    # The mode is named even when the count is zero: "0" means two
    # different things depending on the branch -- "the lake has no `_en`
    # module" (joker) or "the list names no `_en` module" (explicit
    # list, whose `_en` siblings outside the list are NOT gated).
    print(f"i18n siblings (_en): 0 ({i18n_note})")
print(f"Additional allow-list: {allow if allow else '(none)'}")
print()
for mod in modules:
    print(f"--- Module {mod} ---")
    # Les pins ne passent a `check_axioms` que lorsqu'elles sont non vides :
    # le kwargs absent garde la regle historique (enumeration du source) et
    # la signature minimale que les bancs de test du step remplacent. Le
    # moteur ne sonde que les pins que CE module nomme par une commande
    # `#print axioms` vivante (meme racine de lac que l'enumeration).
    probe_kwargs = {}
    if pinned_declarations:
        probe_kwargs["witness_declarations"] = pinned_declarations
    result = verifier.check_axioms(
        mod,
        whitelist=[
            "Classical.choice",
            "propext",
            "funext",
            "Quot.lift",
            "Quot.mk",
            "Quot.sound",
            *allow,
        ],
        fail_on_sorry=fail_on_sorry,
        # The post-#8680 default is False (prover path), right for the
        # agent harness which tracks sorries via `has_sorry` separately.
        # A CI gate wants True by default so a transitive sorryAx fails
        # the run -- but a lake with acknowledged open sorries opts out
        # via `fail-on-sorry: false` rather than staying permanently red.
        **probe_kwargs,
    )
    carried = result.get("witness_declarations") or []
    for pin in carried:
        if pin in pinned_carried:
            pinned_carried[pin] += 1
    # Un module temoin hors des globs de la lib n'a pas d'olean : `import
    # <module>` ne resout rien, la sonde execute alors LE FICHIER (#29546).
    # Le log doit le dire -- sinon un echec de fichier se lit comme un echec
    # d'import, et le prochain lecteur refait le diagnostic.
    probe_file = result.get("witness_probe_file")
    if probe_file:
        print(f"  witness file executed (module hors globs de la lib, sans "
              f"olean) : {probe_file}")
    n_decls = len(result["declarations"])
    total_enumerated += n_decls
    if result.get("witness_unmeasured"):
        # La sonde a bien tourne (rc 0) mais une pin portee n'a laisse AUCUNE
        # ligne de verdict : Lean ne l'a pas executee (#29546, garde R1). La
        # mesure est INCOMPLETE -- l'ecrire « sonde a échoué » la confondrait
        # avec un build rouge, et l'ecrire « 0 probed » la ferait passer pour
        # une mesure propre a zero.
        print(f"  declarations: (mesure incomplète -- "
              f"{len(result['witness_unmeasured'])}/{len(carried)} pinned "
              f"witness command(s) carried by the source without a verdict "
              f"in the probe output)")
    elif result.get("error"):
        # Une sonde qui a echoue n'a rien mesure (#29362). Compter ses noms
        # comme « 0 probed » ferait passer un nom epingle qui ne resout pas
        # -- donc un build rouge -- pour une mesure propre a zero.
        print(f"  declarations: (non mesuré -- la sonde a échoué, "
              f"{len(carried)} pinned declaration(s) carried)")
    elif carried:
        # Le compte dit ses deux parts : une pin ne se lit ni comme une
        # declaration de plus du module, ni comme un remplacement de
        # l'enumeration.
        enumerated_part = len([d for d in result["declarations"]
                               if d not in set(carried)])
        print(f"  declarations: {n_decls} probed ({enumerated_part} "
              f"enumerated + {n_decls - enumerated_part} witness "
              f"command(s) pinned)")
    elif pinned_declarations:
        print(f"  declarations: {n_decls} enumerated (this module's source "
              f"names none of the {len(pinned_declarations)} pinned "
              f"declaration(s))")
    else:
        print(f"  declarations: {n_decls} enumerated")
    # Criterion 1 (#8782): render WHICH declarations were audited, not
    # only the count. A bare count hides both directions of the blind
    # spot -- a module that enumerated zero decls (a gate that inspected
    # nothing, "non applicable") AND a sorry-bearing module whose only
    # public anchor reaching the proof front is buried among hundreds.
    # Naming the audited decls lets a reviewer see, e.g.,
    # `hashlifeResult_central_correct` in the list and trust that the
    # private sorry chain behind it was reached transitively. Sample-
    # bounded (head + tail) so a large module does not flood the log.
    decls = result["declarations"]
    if decls:
        sample = decls[:12]
        tail = decls[-3:] if len(decls) > 15 else []
        parts = [", ".join(sample)]
        if len(decls) > 12:
            omitted = len(decls) - 12 - (len(tail) if tail else 0)
            parts.append(f" ... (+{omitted} more)" if not tail
                         else f" ... (+{omitted} more) ... {', '.join(tail)}")
        label = "probed decls" if carried else "enumerated decls"
        print(f"  {label}: {''.join(parts)}")
        if carried:
            # Nommer les commandes temoins executees, separement du sample :
            # c'est la seule ligne qui prouve que la commande du fichier a
            # tourne (elle etait invisible a l'enumeration avant #29362).
            #
            # "executees" distingue PORTEES de MESUREES : en mode fichier, la
            # liste des portees vient de l'analyseur textuel, celle des mesurees
            # des lignes de verdict que Lean a reellement imprimees. Les deux
            # listes sont rendues separement : une pin portee mais non
            # mesuree (un `#exit` au-dessus, une commande dans une chaine
            # multi-lignes) doit se lire comme un trou de mesure, pas comme
            # une commande qui a tourne (#29546, reserve P3 de la revue
            # NanoClaw). Le moteur la refuse (champ `error`), donc la jambe
            # est rouge.
            measured = result.get("witness_measured")
            if measured is None:
                # Banc de test / stub : le moteur ne connait pas cette notion.
                measured = carried
            unmeasured = [d for d in carried if d not in measured]
            if unmeasured:
                print(f"  pinned witness commands (carried by the source, "
                      f"NOT measured): {', '.join(unmeasured)}")
                print(f"  pinned witness commands (measured): "
                      f"{', '.join(measured) if measured else '(none)'}")
            else:
                print(f"  pinned witness commands (executed): {', '.join(carried)}")
    elif result.get("error"):
        # Pas « non applicable » : la porte a bien ete interrogee, c'est la
        # sonde qui a echoue -- le bloc `error:` ci-dessous en nomme la cause.
        print("  decls: (non mesuré -- échec de build/lookup, voir `error`)")
    else:
        print(f"  enumerated decls: (none -- module is 'non applicable', "
              f"a gate that inspected nothing)")
    # On the build_failed_returncode_* path, check_axioms reads the
    # returncode BEFORE parsing (lean_server.py:760), so axioms are
    # NEVER collected -- `axioms: []` / `forbidden: []` /
    # `has_sorry: False` are the path's hardcoded defaults, not
    # measurements. Printing them bare made a dead build read as
    # "no forbidden axioms, no sorry" (ai-01 c.1044 on #10486: the gate
    # said "couldn't measure", not "clean despite flake"). Say so.
    #
    # La garde R1 (une pin portee non mesuree) n'est PAS de ce cas : la
    # sonde a reussi (rc 0), les axiomes sont MESURES, c'est la COUVERTURE
    # qui est incomplete. Confondre les deux dirait « rien mesure » alors que
    # les axiomes sont la -- et le trou serait cache derriere la bonne
    # nouvelle.
    if result.get("error") and not result.get("witness_unmeasured"):
        print(f"  axioms: (non mesuré -- échec de lookup, see error below)")
        print(f"  forbidden: (non mesuré -- échec de lookup)")
        print(f"  has_sorry: (non mesuré -- échec de lookup)")
    else:
        print(f"  axioms: {result['axioms']}")
        print(f"  forbidden: {result['forbidden']}")
        print(f"  has_sorry: {result['has_sorry']}")
    # `error` is the ONLY field that separates "the lake did not build /
    # was not found" from "a forbidden axiom was reached". Omitting it
    # made a dead build indistinguishable from a real violation in the
    # logs, and cost a full misattribution on #8712 -- the summary
    # blamed forbidden axioms while `forbidden` was empty.
    if result.get("error"):
        print(f"  error: {result['error']}")
        # `error` names the class of failure; `raw_output` names the
        # cause. Without it, "build_failed_returncode_1" sends you to a
        # local reproduction to learn what any CI log already had.
        #
        # Print the COMPLEMENT of the healthy form (ai-01 c.1044 on
        # #10486): any non-blank line of raw_output that is NOT a
        # `'decl' depends on axioms: [...]` / `does not depend on any
        # axioms` verdict. On a healthy run this prints nothing. On a
        # failed run it prints the cause (`unknown constant`, type
        # error) wherever it sits in the stream -- bulletproof by
        # position, unlike select_diagnostic_lines which matches the
        # `error:` marker that an `unknown constant` lacks and then
        # falls back to a tail slice. On #10486 (galois_lean, 537
        # declarations) the tail was twenty healthy verdicts and the
        # cause sat near the top, invisible.
        anomalies = axiom_lookup_anomalies(result.get("raw_output") or "")
        if anomalies:
            print(f"    | non-verdict lines in raw_output ({len(anomalies)} shown):")
            for line in anomalies:
                print(f"    | {line}")
        else:
            print("    | (no non-verdict lines -- raw_output is all healthy"
                  " axioms verdicts; failure left no trace in this capture)")
    if result["has_sorry"]:
        sorry_modules.append(mod)

    module_ok = result["success"]

    # Discriminate the two causes of a zero enumeration (ai-01 c.84,
    # #9446 CHANGES_REQUESTED). `lean_server.check_axioms` already
    # classifies the empty case via `empty_reason`
    # (`_classify_empty_enumeration`); only `declaration_free_module` is
    # a pass -- every other reason (source_not_found,
    # all_private_declarations, sorry_without_declaration,
    # no_declarations_enumerated) is a gap where the gate inspected
    # nothing and MUST fail loud, independently of the sorry policy
    # (that is why we assert here and not only inside `check_axioms`:
    # `fail_on_sorry` doubles as the "no declarations" guard there, so a
    # false would otherwise silence a parse gap and yield a gate that
    # can never go red). The previous `n_decls == 0 -> FAIL` conflated
    # the two and red-flagged root aggregators (Grothendieck,
    # .DirectImage, .MathlibMap, .SchemesTour) that the lake built and
    # parsed clean but legitimately declare nothing. Vacuity moves to
    # lake level (below) so a lake whose EVERY module is zero-decl is
    # still caught without an exclusion list (ai-01: a list rots and
    # does not scale to 20 lakes).
    # Sur le chemin d'erreur le module est deja en echec (`success` faux) et
    # le bloc `error:` nomme la cause ; l'appeler ici « source gap » la
    # renommerait en un defaut de resolution qu'il n'est pas.
    empty_reason = result.get("empty_reason")
    if (n_decls == 0 and empty_reason != "declaration_free_module"
            and not result.get("error")):
        module_ok = False
        print(f"  FAIL: no declarations enumerated -- source gap "
              f"(empty_reason={empty_reason})")
    elif n_decls == 0:
        zero_decl_design.append(mod)
        print(f"  NOTE: declaration-free by design "
              f"(empty_reason={empty_reason}) -- non-fatal; "
              f"vacuity guarded at lake level")

    if not module_ok:
        all_clean = False
        print(f"  FAIL")
    else:
        print(f"  OK")

# Gesture 2 (ai-01 c.84): non-vacuity at LAKE level. A gate whose
# every module enumerated zero declarations inspected nothing. Asserting
# this once at lake level catches that without false-positiving on
# individual root aggregators (handled above via empty_reason). Neutre
# for lean-knot.yml / lean-conway.yml: none of their target modules
# enumerate zero.
#
# The rule now distinguishes WHY every module came back empty, because
# two different lakes looked identical to it (measured on #29362, the
# option D split of `differential_lean`):
#
#   - a lake where the empty enumeration is UNEXPLAINED -- the class the
#     guard exists for (a target-modules / module-resolution gap);
#   - a lake whose every module is POSITIVELY classified
#     `declaration_free_module` by `_classify_empty_enumeration` -- a
#     build-witness lake: after the split, `differential_lean` keeps only
#     `DifferentialTour` and `DifferentialTour_en`, 3 imports each, no
#     declaration by design. Its gate has no declaration to enumerate,
#     and the old rule would have kept that leg red for EVERY future PR
#     touching the gate (self-cover dispatches all lakes).
#
#     What this NOTE does NOT say is that the lake has nothing to
#     inspect. The witness files carry live `#print axioms` commands (3
#     per sibling in `DifferentialTour`): a command is
#     neither `_DECL_HEAD_RE` nor `_BARE_SORRY_RE`, so the classifier
#     reads the file as declaration-free and this gate never runs those
#     commands -- it probes `check_axioms(module)`, never `lake env lean`
#     on the witness file. The vacuity measured here is the vacuity of
#     the ENUMERATION. The enumeration was already zero before the split
#     (4 modules, 0 declaration); the split only lifted the suspension
#     and made the zero visible.
#
#     The way OUT of this NOTE is the manifest key `axiom-declarations`
#     (`AXIOM_DECLARATIONS`, above): a lake that pins its witness commands
#     does not reach it -- each module then probes, on top of its
#     enumeration, the pinned names its OWN source names by a live
#     `#print axioms` command, so the commands are gated instead of
#     described. A lake without the key keeps the NOTE and what it says:
#     its witness commands are not run.
#
# The classification is a MEASUREMENT on the parsed module, not an
# exclusion list -- the objection that sank the per-lake list at module
# level (ai-01: "a list rots and does not scale to 20 lakes") does not
# apply here, since nothing is named. Two cases still fail: an EMPTY
# module list (an explicit `target-modules: ""` -- the gate really
# inspected nothing; the `*` derivation already exits earlier), and a
# lake where a zero declaration is NOT declared free by design (already
# a per-module FAIL above; kept here so the lake-level wording names the
# same cause if that per-module branch is ever relaxed).
if pinned_declarations:
    # Une pin qu'aucun module cible ne porte est une configuration morte :
    # le manifeste affirme garder une commande temoin que rien n'execute.
    # Rouge, pas NOTE -- sinon une faute de frappe se lirait comme une pin
    # active, exactement le silence que #29362 corrige.
    inert = [d for d, n in pinned_carried.items() if not n]
    if inert:
        all_clean = False
        print(f"FAIL: {len(inert)} pinned declaration(s) carried by NO "
              f"target module -- the manifest pins a witness command no "
              f"source names (typo, renamed declaration, or the command "
              f"moved to another lake): {', '.join(inert)}")
if total_enumerated == 0 and not modules:
    all_clean = False
    print("FAIL: lake-level non-vacuity -- the target-module list is "
          "EMPTY, so the gate inspected nothing (check target-modules / "
          "module resolution).")
elif total_enumerated == 0 and len(zero_decl_design) != len(modules):
    all_clean = False
    print(f"FAIL: lake-level non-vacuity -- all {len(modules)} "
          f"module(s) enumerated zero declarations, and "
          f"{len(modules) - len(zero_decl_design)} of them are not "
          f"declaration-free by design (the gate inspected nothing; "
          f"check target-modules / module resolution).")
elif total_enumerated == 0:
    print(f"NOTE: lake-level vacuity by design -- all {len(modules)} "
          f"module(s) are declaration-free modules (a build-witness "
          f"lake: this gate has no declaration to enumerate -- it does "
          f"not run the `#print axioms` commands the witness files "
          f"may carry; to have them executed and gated, pin them with "
          f"the manifest key `axiom-declarations`). Non-fatal, and not "
          f"a relaxation of the "
          f"sorry/axiom rule: a declaration landing in one of them "
          f"re-arms the gate on the next run.")

print()
if zero_decl_design:
    print(f"NOTE: {len(zero_decl_design)} module(s) declaration-free by "
          f"design (non-fatal): {', '.join(zero_decl_design)}")
if sorry_modules and not fail_on_sorry:
    print(f"NOTE: sorry present in {', '.join(sorry_modules)} "
          f"(reported, not gated -- fail-on-sorry is false for this lake).")
if all_clean:
    print("OK: no forbidden axioms"
          + (" (sorryAx caught transitively if any)." if fail_on_sorry else "."))
else:
    # Say what actually failed. A fixed "forbidden axioms detected."
    # line is a lie whenever the cause was a build/lookup error, and a
    # gate that misreports its own cause is worse than no gate.
    print("FAIL: see per-module breakdown above "
          "(`error:` for build/lookup failures, "
          "`empty_reason` != declaration_free_module for a source gap, "
          "lake-level non-vacuity if the module list is empty or if a "
          "zero enumeration is not declaration-free by design, "
          "`forbidden:` for axiom violations"
          + (", `has_sorry:` for sorryAx)." if fail_on_sorry else ")."))
    sys.exit(1)
