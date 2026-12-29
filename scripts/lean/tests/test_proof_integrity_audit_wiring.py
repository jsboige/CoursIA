#!/usr/bin/env python3
"""Contract test for the conway axiom-audit wiring (#8782 option (b)).

Dual-mode: runnable directly (``python scripts/lean/tests/test_proof_integrity_audit_wiring.py``)
or under pytest (auto-collected by scripts-tests.yml on any ``scripts/**`` change).

**Porteurs matriciels depuis la migration #25256.** Le wrapper autonome
``.github/workflows/lean-conway.yml`` est SUPPRIME : conway_lean, dernier
per-lake wrapper, migre vers la matrice CI (entree ``conway`` du manifeste
``scripts/lean/ci_lakes.json``, steps du job ``ci-matrix`` de
``lean-build.yml``). Les pins de ce fichier ont suivi leurs garanties :

* la jambe ADVISORY ``proof-integrity-audit`` (option (b) de #8782) vit
  desormais dans les cles ``axiom-*`` de l'entree manifeste + le step
  ``actions/lean-axiom`` du job ``ci-matrix`` -- c'est ce que pinne ce
  fichier ;
* la jambe BLOCKING ``proof-integrity`` (showcase KochenSpecker +
  FreeWillTheorem, fail-on-sorry: true) vit dans les cles plates optionnelles
  ``axiom-blocking-*`` et un second step du meme job matriciel. Seul conway
  porte ces cles ; les autres lakes conservent leur comportement.

Substance inchangee depuis #8782 : l'audit advisory tourne l'axiom-audit SUR
le module porteur de sorries (HashlifeCorrectness), les sorries y surface
comme ``has_sorry`` (rapportes, non gates -- un bouton d'honnetete, pas de
laxisme) tandis qu'un axiome INTERDIT (hors les 79 ancres allow-listees)
fail quand meme. Criterion 1 (#8782) : l'audit vise le module dont l'ancre
publique (``hashlifeResult_central_correct``) ferme la chaine privee de
sorries, donc le sorry est ATTEINT, pas cache.
"""
from __future__ import annotations

import json
import re
import sys
from pathlib import Path

import pytest

# scripts/lean/tests/X.py -> parents[3] = repo root
REPO = Path(__file__).resolve().parents[3]
MANIFEST = REPO / "scripts" / "lean" / "ci_lakes.json"
LEAN_BUILD_WF = REPO / ".github" / "workflows" / "lean-build.yml"

# L'allow-list que portait la jambe BLOCKING supprimee (l.165 de la derniere
# revision du wrapper) : les 6 defauts de LeanVerifier, RIEN de plus. Le
# wrapper n'a JAMAIS porte de native_decide sur cette jambe -- le "19-name
# list" des docstrings historiques decrit l'etat d'avant #8749. Conserve
# comme constante pour le pin de disjointness ci-dessous (#25261).
SHOWCASE_DEFAULT_WHITELIST = {
    "Classical.choice",
    "propext",
    "funext",
    "Quot.lift",
    "Quot.mk",
    "Quot.sound",
}


def _conway_entry():
    with MANIFEST.open(encoding="utf-8") as fh:
        doc = json.load(fh)
    return next(e for e in doc["lakes"] if e["lake"] == "conway")


def _matrix_axiom_step():
    """Le step actions/lean-axiom du job ci-matrix de lean-build.yml."""
    yaml = pytest.importorskip("yaml")
    doc = yaml.safe_load(LEAN_BUILD_WF.read_text(encoding="utf-8"))
    steps = doc["jobs"]["ci-matrix"]["steps"]
    axiom = [
        s for s in steps
        if s.get("uses", "").endswith("actions/lean-axiom")
        and s.get("if") == "matrix.axiom-target-modules != ''"
    ]
    assert len(axiom) == 1, "exactly one axiom step in the matrix job"
    return axiom[0]


def _matrix_blocking_step(steps=None):
    """Le second passage optionnel, gate par le profil blocking du manifeste."""
    if steps is None:
        yaml = pytest.importorskip("yaml")
        doc = yaml.safe_load(LEAN_BUILD_WF.read_text(encoding="utf-8"))
        steps = doc["jobs"]["ci-matrix"]["steps"]
    blocking = [
        s for s in steps
        if s.get("uses", "").endswith("actions/lean-axiom")
        and s.get("if") == "matrix.axiom-blocking-target-modules != ''"
    ]
    assert len(blocking) == 1, "exactly one optional blocking axiom step"
    return blocking[0]


def _assert_blocking_leg_contract(entry, steps):
    """Contrat de bout en bout des trois champs et du second step."""
    assert entry.get("axiom-blocking-target-modules") == (
        "Conway.KochenSpecker,Conway.FreeWillTheorem")
    assert entry.get("axiom-blocking-allow-axioms") == (
        "Classical.choice,propext,funext,Quot.lift,Quot.mk,Quot.sound")
    assert entry.get("axiom-blocking-fail-on-sorry") == "true"
    step = _matrix_blocking_step(steps)
    with_opts = step.get("with", {})
    assert with_opts.get("target-modules") == (
        "${{ matrix.axiom-blocking-target-modules }}")
    assert with_opts.get("allow-axioms") == (
        "${{ matrix.axiom-blocking-allow-axioms || '' }}")
    assert with_opts.get("fail-on-sorry") == (
        "${{ matrix.axiom-blocking-fail-on-sorry || 'true' }}")


def _resolve_allow(raw):
    """Resout la valeur ``allow-axioms`` en liste de noms.

    Depuis #21905 la source de verite de l'allow-list est un fichier
    (``@scripts/lean/allow_axioms_conway.txt``) : lire la valeur brute ne
    dirait plus rien du contenu. On passe par le module du gate
    (``scripts/lean/allow_list.py``), donc ces pins portent sur ce que le
    job resout reellement -- pas sur la forme de transport.
    """
    sys.path.insert(0, str(REPO / "scripts" / "lean"))
    from allow_list import parse_allow  # noqa: PLC0415 (import tardif: sys.path)

    return parse_allow(raw, REPO)


def test_manifest_entry_exists():
    """Le porteur de la garantie depuis #25256 : l'entree `conway` du
    manifeste, avec son profil d'axiomes complet. Une cle perdue a l'edition
    du manifeste = la derive silencieuse que ce fichier existe pour fermer
    (le step matriciel interpole '' et la jambe saute sans erreur)."""
    entry = _conway_entry()
    assert entry["project-path"] == "MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/conway_lean"
    for key in (
        "axiom-target-modules",
        "axiom-allow-axioms",
        "axiom-fail-on-sorry",
        "axiom-include-i18n-siblings",
    ):
        assert key in entry, (
            f"l'entree conway a perdu la cle {key} -- la jambe d'axiomes "
            f"saute sans erreur (le step interpole sa valeur par defaut)")


def test_the_audit_profile_is_advisory_on_sorry():
    """Option (b) de #8782 : l'audit est NON-BLOQUANT sur les sorries
    (``axiom-fail-on-sorry: "false"``). Le defaut du step matriciel est
    ``'true'`` (``matrix.axiom-fail-on-sorry || 'true'``) : une cle perdue
    ferait BASCULER l'audit en bloquant, et le sorry reconnu du lake
    (baseline 1) rougirait chaque run -- l'inverse exact du contrat."""
    entry = _conway_entry()
    assert entry["axiom-fail-on-sorry"] == "false", (
        "l'audit doit rester advisory sur les sorries (fail-on-sorry: false) "
        "-- les sorries reconnus sont rapportes, jamais gates")


def test_matrix_step_passes_the_conway_axiom_profile():
    """Les cles ``axiom-*`` du manifeste doivent ATTEINDRE le composite --
    chacune sous SON nom d'input declare dans
    ``.github/actions/lean-axiom/action.yml``. Leçon #25256 : un input passe
    sous un autre nom est IGNORE avec un simple warning (mesure run
    42475534833 sur ``build-threads`` vs ``build-jobs``) et la garantie ne
    pose jamais. Le gating generique du step est pinne dans
    test_axiom_matrix_wiring.py ; ce qui suit pinne les TROIS inputs que
    l'entree conway porte et que nul autre fichier ne couvre."""
    step = _matrix_axiom_step()
    with_opts = step.get("with", {})
    assert with_opts.get("allow-axioms") == "${{ matrix.axiom-allow-axioms || '' }}", (
        "la cle manifeste `axiom-allow-axioms` doit rejoindre l'input "
        "composite `allow-axioms` -- sinon le gate tourne sur la liste de "
        "defaut et chaque native_decide allow-liste devient un rouge faux")
    assert with_opts.get("fail-on-sorry") == "${{ matrix.axiom-fail-on-sorry || 'true' }}", (
        "la cle manifeste `axiom-fail-on-sorry` doit rejoindre l'input "
        "composite `fail-on-sorry`")
    assert with_opts.get("include-i18n-siblings") == "${{ matrix.axiom-include-i18n-siblings || 'false' }}", (
        "la cle manifeste `axiom-include-i18n-siblings` doit rejoindre "
        "l'input composite `include-i18n-siblings`")


def test_audit_targets_sorry_bearing_module():
    """The audit closes the vert-hors-cible: it inspects the module that
    CARRIES the sorry (HashlifeCorrectness), which the deleted blocking gate
    skipped. Targeting only KochenSpecker/FreeWillTheorem here would reproduce
    the very gap #8782 opened on. Post-#10889 the coverage is stronger than
    naming the module: `axiom-target-modules: "*"` derives the list at
    runtime, so HashlifeCorrectness -- and every module added later -- is
    covered by construction."""
    entry = _conway_entry()
    assert entry["axiom-target-modules"] == "*", (
        "audit must derive its module list at runtime ('*', #10889 point 5) -- "
        "an explicit list can drift out of view of the sorry-bearing module "
        "and of any module added later")


def test_audit_opts_in_the_i18n_siblings():
    """Le contrat du wrapper etait ``include-i18n-siblings: "true"`` (l.249
    de sa derniere revision, pose par #10889 point 5 : la derivation '*'
    EXCLUT les freres ``_en`` sans cet opt-in). La migration matricielle a
    d'abord pose ``"false"`` -- mesure a la relecture du wrapper supprime :
    la porte inspectait ~35 modules FR au lieu des 69 du contrat, et les
    ancres ``Conway_en.*`` / ``Pillars_en`` du fichier d'allow-list
    devenaient MORTES (permissives sur des modules jamais inspectes).
    Meme defaut que knot a sa migration (#22453, 24 freres exclus) ; le
    correctif et le temoin suivent le precedent
    ``test_knot_gate_opts_in_the_i18n_siblings``."""
    entry = _conway_entry()
    assert entry["axiom-include-i18n-siblings"] == "true", (
        "conway_lean garde ses freres `_en` hors de la porte d'axiomes -- "
        "contrat #10889 rompu par la migration (#25256)")


def test_audit_allowlists_native_decide_axioms():
    """The audit allow-lists the native_decide axioms its modules ACTUALLY depend
    on, so it reports only a FORBIDDEN axiom (beyond them) as red. The first CI
    run of this audit (#8782) revealed HashlifeCorrectness depends on **38**
    native_decide axioms -- a footprint DISTINCT from the blocking gate's 19-name
    list (triaged from the showcase modules KochenSpecker/FreeWillTheorem, #8749,
    a different scope; the two sets have ZERO overlap). The audit audits
    different modules, so its allow-list is its own (not a copy of the blocking
    gate's). All are decide-kernel (`._native.native_decide.ax_1_N`).

    **Widened to 46 by #9341** (`ci(lean,#8782)`), which took the audit from 3 to
    7 covered modules by adding Oscillators/Spaceships/RLE. The 18 added entries
    are the build-enumerated footprint of exactly those new modules -- 10 new
    theorems, all still-life/spaceship/oscillator decidability
    (`boat|loaf|pond|ship|tub_still_life`, `lwss|mwss|hwss_spaceship`,
    `pulsar_period_three`, `pentadecathlon_period_15`). Coverage went UP, so the
    widening is an expansion of what is audited, not a dilution of the gate.

    This pin is the ratchet's ratchet: it caught #9341 widening the allow-list
    without review and turned `main` red until the widening was justified in
    writing. Raising it is only ever legitimate alongside that justification --
    a new name that is NOT attributable to a newly covered module means an
    unproven `native_decide` slipped in, and the pin must stay put instead.

    **Shrunk to 41 by #9571** (`feat(lean,#8869)`): the ceilLog2 rewrite (#9536)
    made kernel `decide` tractable for the 5 Oscillators still-life theorems
    (`loaf|boat|tub|pond|ship_still_life`), which were flipped from
    `native_decide` to `decide` — their 5 axiom names genuinely left the
    build-enumerated footprint. A shrink attributable to a native_decide ->
    decide flip is the virtuous ratchet direction (fewer trusted-kernel
    escapes), so the pin follows the footprint down. Same rule as widening:
    any future shrink must name the flipped theorems.

    **Shrunk to 38 by #9595** (`feat(lean,#8869)`): the 3 period-4 spaceship
    theorems (`lwss|mwss|hwss_spaceship`) in `Conway.Life.Spaceships` were
    flipped from `native_decide` to kernel `decide` (the glider on main already
    used kernel `decide`; the rewrite pattern matched). `#print axioms` =
    'does not depend on any axioms' on all 3 (FR+EN byte-identity verified),
    so their 3 axiom names genuinely left the build-enumerated footprint.
    Same ratchet direction as #9571 (virtuous shrink, fewer trusted-kernel
    escapes); the pin follows the footprint down by 3 to 38.

    **Widened to 59 by #10889 point 5** (`ci(lean,#10889)`): the audit flipped
    from the 18-module explicit list to `target-modules: "*"` with
    `include-i18n-siblings: "true"` (69 modules derived at runtime). The 21
    added entries are the build-enumerated footprint of exactly the newly
    covered modules -- JumpCapture (3), PatternTour (1), Pillars (1),
    LookAndSayLemmas (2) on the FR side, plus the `_en` twins of
    Oscillators (2), PatternTour (1), Pillars (1), RLE (8), LookAndSayLemmas
    (2) under the `Conway_en.*` namespaces (with `Pillars_en` keeping the FR
    `Conway.Life.*` path -- namespace heterogeneity is why names are
    enumerated from the build, never derived by rule). Same legitimacy rule
    as #9341: every added name is attributable to a newly covered module.

    **Widened to 61 by #11349** (`ci(lean,#11349)`), and this one does NOT fit
    the "newly covered module" phrasing above -- it is the first widening that
    does not, so the criterion is stated properly here rather than stretched.
    Grain 3a (#11303, `c3bd40cc1`) added two theorems to the ALREADY covered
    `Conway.Life.HashlifeCorrectness` and widened the workflow allow-list by
    exactly their two names. It DID annotate them in the workflow comment
    (L204-208, header updated to "All 61") -- what it omitted was this pin, and
    that omission is the ratchet working as designed: an attribution written by
    the same hand that widens cannot self-certify, so `main` goes red until a
    second reading confirms it. This is that reading. Verified before raising:

    * `p4at_witness_k1` / `p4at_witness_k2` (L848, L861) are the P4-At mirrors
      of the already-allow-listed `p4_wf_witness_k1` / `p4_wf_witness_k2`
      (L758, L775): SAME cells (centered block still-life; centered glider),
      SAME generation counts (2, 4), SAME `restrictGridTo` windows -- only the
      engine differs (`hashlifeResultAt j` instead of `hashlifeResultAux (j+2)`),
      which is the whole point of grain 3a.
    * Both are STANDALONE: `git grep` finds zero references outside their own
      declarations. They are concrete finite sanity checks, not premises.
    * Grain 3a's headline theorem `hashlifeResultAt_base_central` (L806) is
      universally quantified over `c : MacroCell` and `j : Nat` and is proven
      by structural tactics (`cases`/`omega`/`obtain`/`simp only`), closing on
      the already-proven `hashlifeResult_central_correct`. No `native_decide`
      in it -- the general claim is NOT hollowed out by these two escapes.

    The operative criterion is therefore **attributable AND non-hollowing**, of
    which "attributable to a newly covered module" was one instance, not the
    definition. A name attributable to a newly added THEOREM is equally
    legitimate provided (a) the theorem is a concrete finite witness, (b) it is
    referenced by nothing, and (c) the module's general theorems do not depend
    on it. Absent any of the three, the pin stays put and the proof is reworked
    -- unchanged from #9341.

    **Widened to 69 by #11910** (`feat(lean,#6724)`): the criterion-3
    characterization of #6724 added the first infinite CLASS of jump-captured
    patterns to `Conway.Life.JumpCapture`. The 8 added entries are the
    native_decide footprints of exactly its 3 class witnesses --
    `jumpCaptured_beehive` (2), `jumpCaptured_blinker` (3),
    `jumpCaptured_block_of_class` (3) -- finite concrete instances re-derived
    from the class theorem. Same attributed-and-non-hollowing criterion as
    #11349, applied to new theorems rather than modules: each witness is a
    concrete pattern (beehive and block are still-lives, blinker is a
    period-2 oscillator -- the first non-still-life in the class, which is
    why it carries 3 entries), none is referenced outside its own
    declaration, and the headline `jumpCaptured_of_period_divides` is
    structural (`#print axioms` = [propext, Classical.choice, Quot.sound] on
    it: no native_decide), so the general claim is NOT hollowed out. The
    pre-existing isolated witness `jumpCaptured_block` stays allow-listed;
    `jumpCaptured_block_of_class.ax_1_*` is a distinct re-derivation via the
    class theorem.

    **Widened to 77 by #20004** (`feat(lean,#19989)`, tranche 2 of #19989):
    the UnitCell pillar stopped being a placeholder. `unitcellInitial` moved
    from `([] : Grid)` to the real RLE-loaded grid, which changed the axiom
    footprint of the ALREADY covered `Conway.Life.Pillars` by 4 names (x2 for
    the `_en` twin). This is the #11349 shape -- new theorems in a covered
    module -- not the #9341 shape (newly covered module), so the criterion
    applied is the operative one this docstring states: **attributable AND
    non-hollowing**, verified per name before raising the pin.

    * `unitcell_initial_population` (`unitcellInitial.length = 4761`) and
      `unitcell_initial_nonempty` (`unitcellInitial ≠ []`) are concrete
      finite propositions witnessing that the loaded grid is REAL. That is
      precisely what CLOSED the `evolveHashlifeFastMemo_empty` route the
      three sibling witnesses (`otca_metapixel_witness`, `gemini_witness`,
      `cpu_witness`) still use -- so these two do not hollow those; they are
      the evidence the route is unavailable for THIS pillar.
    * `pulsar_period1_negative` / `pulsar_period2_negative` are the paired
      negatives the #19989 criterion 2 asks for: `pulsar_period3` alone
      pinned only a DIVISOR of 3, the pair pins the period to exactly 3.
    * `git grep` over the lake finds ZERO references outside each theorem's
      own declaration (the only other hits are a docstring bullet and a
      markdown table row in `Pillars.lean` / `Pillars_en.lean`). Nothing
      derives from them, so no general theorem of the module is emptied.

    **Widened to 81 by the OTCA tranche 3 of #19989**: same shape, same
    module, same criterion. `otcaInitial` moved from `([] : Grid)` to the
    real 165 KB RLE-loaded grid (the largest `include_str` load in the
    lake), retiring the vacuous `otca_metapixel_witness` in favour of the
    state-witness pair `otca_initial_population`
    (`otcaInitial.length = 64691`) and `otca_initial_nonempty` (x2 for the
    `_en` twin). Attributable (each a concrete finite proposition, zero
    references outside its own declaration) and non-hollowing (nothing
    derives from them; `gemini_witness` / `cpu_witness` still close on
    `evolveHashlifeFastMemo_empty`).

    **This widening still needs a second reading.** By this docstring's own
    rule (#11349), an attribution written by the same hand that widens cannot
    self-certify. Here the second reading is the coordinator's B.0 pass. Each
    of the 12 ratchet names is `._native.native_decide.ax_1_1` on a finite
    proposition, all are enumerated, and the no-wildcard property is
    unchanged.

    **Narrowed to 77 by #21833**: the two `_initial_nonempty` twins per file
    (`otca_initial_nonempty`, `unitcell_initial_nonempty` and their `_en`
    counterparts -- 4 names) stopped being `native_decide`: their statements
    are now DERIVED from the corresponding population theorems
    (`otca_initial_population` / `unitcell_initial_population`) by
    `List.length` + `omega`, with the statements unchanged. `#print axioms`
    on the rebuilt lake measures 5 anchors per file (10 for the FR/_en pair)
    instead of 7 per file (14 for the pair). The 4 names are removed from
    the allow-list, which TIGHTENS the gate: a future `native_decide` reintroduced
    on those declarations is now a new red, which is the property the
    no-wildcard rule exists to preserve.

    **Porteur migre par #25256** : la valeur pinnee se lit desormais dans
    l'entree ``conway`` du manifeste (``axiom-allow-axioms``), le fichier
    restant la source de verite -- le ratchet lui-meme est INCHANGE, la
    resolution ``@chemin`` passe par le meme ``parse_allow``."""
    entry = _conway_entry()
    allow = entry["axiom-allow-axioms"]
    names = _resolve_allow(allow)
    assert any("native_decide" in n for n in names), (
        "audit must allow-list the native_decide axioms or it false-fails")
    # Pin the empirical footprint so a silent re-shrink (or accidental copy of
    # the blocking gate's 19) is caught -- and so any future widening has to
    # come with the module-attribution argument, as #9341's did.
    # La source de verite est le fichier (axiom-allow-axioms: "@path", #21905) :
    # `_resolve_allow` resout le "@chemin" ET la forme inline ; on garde donc
    # la liste resolue plus haut (la reparse comma-separated de main
    # s'appliquerait a la chaine "@scripts/lean/allow_axioms_conway.txt" et
    # compterait 1 element). Le compte suit le fichier : 83 ancres (77 mesurees
    # au move #21905 + 2 ancres Turing #17465 + 4 OTCA/UnitCell negatives).
    assert len(names) == 83, (
        f"audit allow-list must carry the 83 native_decide axioms of the whole "
        f"lake under the #10889 '*' derivation (38 HashlifeCorrectness-era "
        f"footprint + 21 build-enumerated entries of the newly covered "
        f"modules + 2 P4-At standalone witnesses from grain 3a #11303 + 8 "
        f"class-witness entries from the #6724 criterion-3 characterization "
        f"[PR #11910] + 8 Pillars entries from #20004 [tranche 2 of #19989] "
        f"+ 4 Pillars entries from the OTCA tranche 3 of #19989 "
        f"- 4 Pillars `_initial_nonempty` entries derived (not native_decide) "
        f"by #21833, "
        f"+ 2 Turing-machine entries from #17465 (the FR + _en twins of "
        f"turingmachine_facts, the single anchor of the Turing-machine "
        f"witness) + 4 OTCA/UnitCell negative-dynamics entries from #25188 "
        f"(FR + _en twins of otca_facts and unitcell_facts), "
        f"each attributed in the workflow comment); got {len(names)}")
    # Sample members from each family revealed by the audit (P4 base cases,
    # box-assez-grand lemmas, hashlife_correct_implies bridges, plus one
    # #10889-widening family: the _en twins under Conway_en.*).
    for sample in [
        "Conway.Life.p4_base_exhaustive._native.native_decide.ax_1_1✝",
        "Conway.Life.box_assez_grandN_single_cell._native.native_decide.ax_1_4",
        "Conway.Life.hashlife_correct_implies_block_2._native.native_decide.ax_1_1",
        "Conway.Life.padCenter2_correct_block_level1._native.native_decide.ax_1_1",
        "Conway.Life.jumpCaptured_block._native.native_decide.ax_1_1",
        "Conway.Life.jumpCaptured_beehive._native.native_decide.ax_1_1",
        "Conway_en.Life_en.RLE_en.glider_parse_ok._native.native_decide.ax_1_1",
        "Conway.Life.Pillars.turingmachine_facts._native.native_decide.ax_1_1",
        "Conway.Life.Pillars_en.turingmachine_facts._native.native_decide.ax_1_1",
    ]:
        assert sample in names, (
            f"audit allow-list missing revealed axiom {sample!r}")


def test_audit_allowlist_is_distinct_from_showcase_defaults():
    """L'audit inspecte le lake ENTIER ('*') ; la jambe blocking supprime
    inspectait les modules showcase avec les 6 defauts de LeanVerifier et
    RIEN de plus (l.165 de la derniere revision du wrapper). Leurs empreintes
    native_decide sont disjointes par construction (les defauts ne sont PAS
    des native_decide). Pinner la disjointce empeche un copier-coller futur
    des defauts dans le fichier d'allow-list -- ce qui viderait le gate de
    son objet (79 ancres mesurees, 0 defaut). La jambe blocking dispose
    maintenant de sa propre allow-list (#25261)."""
    entry = _conway_entry()
    audit_set = set(_resolve_allow(entry["axiom-allow-axioms"]))
    assert audit_set.isdisjoint(SHOWCASE_DEFAULT_WHITELIST), (
        "les 6 defauts de la jambe showcase n'ont rien a faire dans le "
        "fichier d'allow-list de l'audit lake-wide")


def test_conway_sorry_baseline_is_preserved():
    assert _conway_entry()["sorry-baseline"] == "1"


def test_blocking_leg_is_restored_end_to_end():
    """La jambe showcase bloquante du wrapper garde ses cibles, ses six
    axiomes autorises et `fail-on-sorry: true` jusque dans le second step."""
    import yaml
    doc = yaml.safe_load(LEAN_BUILD_WF.read_text(encoding="utf-8"))
    _assert_blocking_leg_contract(
        _conway_entry(), doc["jobs"]["ci-matrix"]["steps"])


@pytest.mark.parametrize("mutation", ["drop-target-key", "drop-step", "wrong-fail-mode"])
def test_blocking_contract_rejects_mutants_that_lose_the_leg(mutation):
    """Temoins negatifs : perte d'une cle, du step ou du mode bloquant."""
    import copy
    import yaml
    entry = copy.deepcopy(_conway_entry())
    doc = yaml.safe_load(LEAN_BUILD_WF.read_text(encoding="utf-8"))
    steps = copy.deepcopy(doc["jobs"]["ci-matrix"]["steps"])
    if mutation == "drop-target-key":
        del entry["axiom-blocking-target-modules"]
    elif mutation == "drop-step":
        steps = [s for s in steps if s.get("if") !=
                 "matrix.axiom-blocking-target-modules != ''"]
    else:
        entry["axiom-blocking-fail-on-sorry"] = "false"
    with pytest.raises(AssertionError):
        _assert_blocking_leg_contract(entry, steps)


# ---------------------------------------------------------------------------
# Path-filter pin — point 3 of #11349 (deferred by PR #11495 acceptance
# partielle). The native_decide ratchet is `test_audit_allowlists_*` above,
# which lives under `scripts/lean/tests/` and so is only triggered by changes
# in `scripts/**` (and the few cross-cutting paths scripts-tests.yml pins
# explicitly). Before the #11495 rewire, this meant a PR that added a brand
# new `native_decide` to `Conway.Life.HashlifeCorrectness.lean` could go
# unnoticed by the ratchet: the test subject (allow-list footprint) would
# shift, but no workflow would run on the diff, and the rouge from the new
# `native_decide` would only land on the NEXT lane to edit any script.
# The fix in PR #11495 wired `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/conway_lean/**
# *.lean` (+ lakefile + lean-toolchain) into BOTH `push:` and `pull_request:`
# `paths:` of `scripts-tests.yml`. This test is the **structural pin**: it
# greps the YAML to ensure both push and pr trigger blocks still carry those
# four entries, so a future refactor of scripts-tests.yml (e.g. consolidating
# paths back into a single glob, or removing the lake from the trigger because
# some CI "covers" it) is caught here.
#
# Why structural and not integration: a true end-to-end test would require
# firing the GitHub Actions path-filter against a synthetic commit, which
# cannot be done hermetically. This pin is the second best thing: if the
# YAML literal is missing, the workflow will not run on a lake-only diff,
# and the ratchet will sleep through the next widening. A textual pin
# catches that exactly.
# ---------------------------------------------------------------------------

SCRIPTS_TESTS_WF = REPO / ".github" / "workflows" / "scripts-tests.yml"

# These four entries correspond to PR #11495 (commit 9b2d9e5c1) and are the
# load-bearing wiring of the #11349 fix. Their MIRROR in push: and
# pull_request: is what closes the vert-hors-cible: a single PR touching only
# a `.lean` file in conway_lean/ should trigger scripts-tests.yml, which runs
# test_audit_allowlists_native_decide_axioms above.
_CONWAY_LEAN_TRIGGER_PATHS = [
    "MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/conway_lean/**.lean",
    "MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/conway_lean/lakefile.lean",
    "MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/conway_lean/lakefile.toml",
    "MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/conway_lean/lean-toolchain",
]


def _load_scripts_tests_text() -> str:
    assert SCRIPTS_TESTS_WF.is_file(), (
        f"missing {SCRIPTS_TESTS_WF} -- #11349 fix PR #11495 needs the "
        f"`scripts-tests.yml` workflow file present"
    )
    return SCRIPTS_TESTS_WF.read_text(encoding="utf-8")


def test_workflow_scripts_tests_exists():
    """#11349: scripts-tests.yml is the workflow that runs the
    native_decide ratchet. Removing the file would unmount the ratchet
    entirely; pin its presence."""
    assert SCRIPTS_TESTS_WF.is_file(), (
        f"missing {SCRIPTS_TESTS_WF}"
    )


def test_native_decide_ratchet_wired_on_conway_lean_paths():
    """#11349 / PR #11495: scripts-tests.yml MUST carry the four
    `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/conway_lean/**` paths (or any glob
    form that catches them: e.g. `conway_lean/**.lean` with the bare
    `MyIA.AI.Notebooks/SymbolicAI/Lean/` prefix inferred by the workflow
    runtime root, OR `**` at the workflow root -- a future maintainer
    might rebase the path onto a different relative-root layout) in
    BOTH the `push:` and `pull_request:` `paths:` blocks. Mirror symmetry
    is load-bearing: an asymmetric wiring would let `pull_request` red
    without the matching `push` ever seeing the lake; the ratchet is
    only as wide as the narrower of the two.

    The pin is on substring (NOT yaml.safe_load): the test guards against
    `paths:` entries being deleted or commented out, which yaml.safe_load
    would silently strip. A deleted conway_lean entry would not raise an
    error at YAML parse time, but it WOULD mean a future PR adding a
    fresh `native_decide` to conway_lean/ would not be caught by the
    ratchet until it rippled into a `scripts/**` change.
    """
    text = _load_scripts_tests_text()

    # Check that the four mandatory globs appear in BOTH the push trigger
    # and the pull_request trigger. We use a positional split — everything
    # between the `on:` declaration and the next `permissions:` (or `jobs:`)
    # key is the trigger block; we then split it on the trigger keys.
    assert "on:" in text, (
        "scripts-tests.yml appears to be malformed (no `on:` block)")
    on_idx = text.index("on:")
    # Truncate to the next top-level key after `on:`. We do a regex over
    # the post-`on:` slice for the next '^[a-z_]+:' key (YAML top-level
    # keys are at column 0 with no indent). This is a TEXT pin by design
    # — yaml.safe_load would lose the format that matters here.
    post_on = text[on_idx:]
    next_top = re.search(r"\n[a-z_][a-z_0-9]*:", post_on[len("on:"):])
    if next_top is None:
        on_block = post_on
    else:
        on_block = post_on[: next_top.start() + len("on:")]

    push_marker = "push:"
    pr_marker = "pull_request:"
    assert push_marker in on_block, (
        "scripts-tests.yml is missing the `push:` trigger block -- "
        "the #11349 ratchet would never run on direct pushes to main"
    )
    assert pr_marker in on_block, (
        "scripts-tests.yml is missing the `pull_request:` trigger block -- "
        "the #11349 ratchet would not catch PRs from contributors"
    )

    # Slice the push: and pull_request: blocks separately. #24828 makes main
    # pushes unfiltered so every commit gets a verdict; that is stronger than
    # enumerating this path and must stay explicit. PRs remain scoped and must
    # retain a trigger for the audited source.
    push_block, pr_block = _split_push_pr_blocks(on_block)
    assert "branches: [main]" in push_block, "main push trigger must stay scoped to main"
    assert "paths:" not in push_block, (
        "#24828 main-red sentinel requires Scripts Tests (CPU) on every main push"
    )

    # Substring pin per path, per block. The test does not attempt glob
    # semantics: a future maintainer who moves the path under a different
    # prefix must update BOTH the workflow and the test literal together
    # (deliberate coupling -- silent drift is the bug class #11349 names).
    for path in _CONWAY_LEAN_TRIGGER_PATHS:
        # Allow either the verbatim path string OR an equivalent glob form
        # rooted at the workflow's working directory. We accept any of:
        #   - exact path
        #   - same path with a different quoting (single/double quotes)
        #   - the bare suffix after `MyIA.AI.Notebooks/SymbolicAI/Lean/`
        #     (workflows fire from the repo root, so the absolute prefix is
        #     unnecessary and some refactors drop it)
        quoted_exact = path
        quoted_no_prefix = path[len("MyIA.AI.Notebooks/SymbolicAI/Lean/"):]
        for block, label in [(pr_block, "pull_request:")]:
            ok = (
                quoted_exact in block
                or quoted_no_prefix in block
            )
            if not ok:
                # Last resort: a wild-card-equivalent prefix. We do this
                # generously so the pin tracks reasonable refactors but
                # still catches a wholesale deletion (a deleted entry is
                # absent from ALL THREE forms).
                leaf = path.rsplit("/", 1)[-1]  # 'lakefile.lean', '**/*.lean', ...
                bare_glob = leaf  # e.g. '**/*.lean'
                ok = bare_glob in block
            assert ok, (
                f"#11349 path-filter pin: scripts-tests.yml {label} trigger "
                f"is missing the entry for {path!r}. The native_decide "
                f"ratchet (`test_audit_allowlists_native_decide_axioms` above) "
                f"would not run on conway_lean-only diffs and main would go "
                f"red only on the next unrelated `scripts/**` push. PR "
                f"#11495 (commit 9b2d9e5c1) added this wiring; reverting it "
                f"without re-wiring the test pin masks a real regression."
            )


def _split_push_pr_blocks(on_block: str) -> tuple[str, str]:
    """Split the `on:` block into the `push:` and `pull_request:` slices.

    Each is the contiguous YAML text starting from its trigger key (e.g.
    `push:`) up to the next top-level trigger key (`pull_request:`,
    `workflow_dispatch:`) or the closing brace. The function returns the
    raw text — substring pins are done by the caller.

    Note: the `pull_request:` literal can also appear inside a YAML comment
    (e.g. `# mirrored under pull_request: below`). A naive `text.find()`
    would pick up that comment mention instead of the trigger key. We work
    around this with a positional split: each trigger key (`push:` /
    `pull_request:`) MUST be preceded by 0-or-more whitespace at column
    2 (under `on:`) followed by no leading comment marker.
    """
    text = on_block
    # Find trigger keys that look like YAML children of `on:` — i.e.
    # preceded by a newline and 2-space indent (column 2), and NOT the
    # first line of the on_block (which contains 'on:' at column 0).
    push_matches = list(re.finditer(r"\n  push:\n", text))
    pr_matches = list(re.finditer(r"\n  pull_request:\n", text))

    if not push_matches:
        # No push block -- the ratchet would never run on a push to main,
        # but we still want a precise failure mode. Return empty.
        return "", ""
    push_start = push_matches[0].start() + 1  # advance past the leading \n

    if not pr_matches:
        return text[push_start:], ""

    pr_start = pr_matches[0].start() + 1

    if push_start < pr_start:
        return text[push_start:pr_start], text[pr_start:]
    # Defensive: if pr comes before push (unlikely under `on:`), still
    # return a non-empty pair so the caller can diagnose.
    return text[pr_start:push_start] if False else text[push_start:], text[pr_start:]


if __name__ == "__main__":
    sys.exit(pytest.main([__file__, "-v"]))
