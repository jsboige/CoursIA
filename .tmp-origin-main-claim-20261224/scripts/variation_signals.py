"""La COUPE DE MESURE des signaux de variation (#26364, tranche T7).

`scripts/variation_light_cap.py` est l'organe G-VAR-2/3 : il lit le jeu de PRs
fusionnées d'une journée, en tire un COMPTE (le budget LIGHT de la lane) et
publie des SIGNAUX consultatifs -- TIER-INFLATION, GENRE-RUN,
CAP-EXCEEDED-BY-GENRE, GENRE-MISMATCH, GENRE-UNKNOWN, VEIN-RUN, PREV-CHAIN-RUN
et PREV-LANE-MISMATCH.

Ce module porte la COUPE DE MESURE de ces signaux : la couche qui lit des
corps DÉJÀ CHARGÉS et qui rend des STRUCTURES. Elle ne parle à PERSONNE.

Ce qui est décidé ici
----------------------
* la LECTURE du tag `Grain:` (`parse_grain`) et de la requalification par
  label (`label_names`, `effective_tier`) ;
* la CANONICALISATION d'un genre (`canonicalize_genre` et sa table d'aliases)
  et son COMPTAGE LIGHT fail-CLOSED (`genre_counts_light`, `genre_resolves`) ;
* le TALLY de la lane-journée (`lane_genre_tally`) et les SÉRIES de grains
  d'un même genre LIGHT (`genre_runs`) ;
* la CORROBORATION par les chemins du diff (`genre_from_paths`) ;
* les TROIS axes d'adjacence -- la VEINE (`vein_runs`), la CHAÎNE `prev:`
  (`prev_chain_runs`) et le DÉFAUT de lane (`prev_lane_mismatches`) ;
* l'EXCEPTION mécanique #14357 (`run_exception_status`) et le BILAN des
  signaux (`compute_signals`).

Ce qui n'est PAS décidé ici
---------------------------
La MESURE et l'ÉCRITURE restent dans l'organe : la lecture du fichier de jeu
(`--replay`), le rattrapage `gh pr view --json files` des diffs illisibles
(`collect_files_by_pr`), la commande CLI et l'émission du JSON. Ce module ne
lit aucun fichier, n'appelle aucun réseau, n'écrit rien, ne rend aucun code de
sortie et ne lit pas l'horloge -- un test le vérifie sur son ARBRE SYNTAXTIQUE
(`scripts/tests/test_variation_signals.py`).

Un module propose, il ne fait pas autorité : ce module rend des SIGNAUX, à
partir de mesures qu'il ne produit pas.

Les NOMS sont ceux de l'organe, à l'identique : ce module est un DÉPLACEMENT,
pas une réécriture. L'organe les RELIT (`compute_signals =
signals.compute_signals`) pour que les consommateurs existants --
`scripts/pick_idle_grain.py`, `scripts/ci/variation_adjacency_guard.py`,
`scripts/coordination/coordination_budget.py` -- continuent de lire les mêmes
noms, y compris les noms PRIVÉS (`genre_from_paths`, `GENRE_ALIASES`) que les
tests consultent.
"""
from __future__ import annotations

import re

from grain_tag import GENRES, parse_grain_tag


# --- parsing ---------------------------------------------------------------

# The Grain-tag reader lives in scripts/grain_tag.py -- a SHARED extractor so
# the CI guard (variation-tag-guard.yml) and this organ read the tag the SAME
# way (#9485). The historical divergence -- a bash `grep 'Grain:'` here, a
# Python `Grain:\s*` there -- left 38% of a day's merges unattributed because
# both required the colon and a `## Grain` title form matched neither. See
# grain_tag.parse_grain_tag for the tolerated forms (title, no-colon, bold).
#
# `parse_grain` keeps the historical {tier, lane} return (no genre -- the organ
# never needed it) so the 21 existing tests asserting that exact shape do not
# break; the genre the extractor also reads is simply dropped here.


def parse_grain(body: str) -> dict | None:
    """Extract {tier, lane} from a PR body, form-tolerant via the shared reader.

    Returns None when no `<TIER>/<GENRE>` can be read anywhere (the guard then
    flags `variation-tag-missing`). `tier` is upper-cased (LIGHT/MED/DEEP);
    `lane` is the "<machine>:<workspace>" token or None (the guard then flags
    `variation-tag-lane-missing`).
    """
    g = parse_grain_tag(body)
    if g is None:
        return None
    # #13633 -- a genre-absent tag is NOT a confident tier. The shared reader
    # always yields a genre (the regex requires `/GENRE`), but the acceptance
    # criterion is explicit ("un tag dont le genre est absent doit rendre null,
    # pas un tier"), so guard here rather than rely on the regex invariant.
    if not g.get("genre"):
        return None
    return {"tier": g["tier"], "lane": g["lane"]}


# --- requalification (coordinator override of the declared tag) ------------

# variation-protocol says the DECLARED `Grain:` tag is not self-executing: the
# coordinator re-qualifies it at merge (up: a declared LIGHT read as MED on the
# strength of the diff; down: a declared DEEP read as LIGHT). Until #8970 that
# decision lived only in a dashboard post -- invisible to this job, which then
# flagged legitimately re-qualified work (1 FP / 2 flags on the 2026-07-30
# wave: #8930, re-qualified LIGHT->MED, was still flagged CAP-REACHED).
#
# The channel is a GitHub LABEL applied at merge -- `grain-requalified:<TIER>`
# -- machine-readable, leaves the worker's body intact, cheap to query
# (`gh pr list --json ...,labels` adds the field to the SAME call, no extra
# quota). A present label OVERRIDES the declared tier for counting, in BOTH
# directions: up-qualification spares the LIGHT budget, down-qualification
# consumes it (the symmetric case #8970 asks for). The LANE is structural
# (the worker's workspace) and is never re-qualified -- it still comes from
# the declared body.
_REQUAL_LABEL_RE = re.compile(
    r"grain-requalified:\s*(LIGHT|MED|DEEP)", re.IGNORECASE
)


def label_names(pr: dict) -> list[str]:
    """Flatten a PR's `labels` field to a list of names.

    Robust to the two shapes `gh ... --json labels` can return: a list of
    strings (names) or a list of objects `{name, color, ...}` (the default).
    """
    out: list[str] = []
    for lab in pr.get("labels") or []:
        if isinstance(lab, str):
            out.append(lab)
        elif isinstance(lab, dict):
            name = lab.get("name")
            if name:
                out.append(name)
    return out


# Veine detection (#11343): a "veine" is a (lane, cited_issue#) pair. When
# 2+ PRs of the same lane cite the same issue within the same day, the
# declared/tier axis is FRANCHISSABLE (no LIGHT cap, no genre cap) and the
# only signal left is the VEIN. Extracted by lightest discipline possible:
# first `#N` AFTER the `Grain:` tag line that is NOT inside a `prev:`
# clause and is NOT the PR number itself. Title refs (e.g.
# `feat(lean,#2874)`) carry the same discipline because the merge flat-text
# contains the commit subject line, which most PRs prefix with `#N` from
# the squashed message. Returns None when no citation is found -- the
# VEIN-RUN signal is then inactive (not a false positive).
_NUMBER_REF_RE = re.compile(r"#(\d{4,6})\b")
_PREV_CLAUSE_RE = re.compile(r"prev:\s*[^—\n]*#(\d{4,6})\b")


def extract_vein_key(pr: dict) -> int | None:
    """The first issue# cited in `pr`'s body (excluding `prev:` and self).

    The vein is the issue the PR is *working on* -- the one named in the
    body or the squash-commit subject. Cross-references to OTHER PRs (the
    `prev:` field, sibling PRs in an EPIC) are NOT the vein: only the
    target issue counts. The discipline (#11343, fix c.1331p236): we
    ignore any `#N` that appears INSIDE a `prev:` clause (e.g.
    `prev: MED/tooling #11479`) because that is *adjacency* (the previous
    grain of the lane), not the vein. Without this guard, the detector
    always returns the previous-PR number -- a structural false negative
    that defeats the entire VEIN-RUN signal.

    Algorithm:
      1. Skip the first line of the body (the `Grain:` tag) -- the tag
         itself never carries the vein (it carries `lane`/`genre`/`prev`).
      2. Find every `#N` outside `prev:` clauses.
      3. Return the first `#N` that is not the PR number itself.

    Returns None when no citation is found -- the VEIN-RUN signal is
    then inactive.
    """
    body = pr.get("body", "") or ""
    pr_num = pr.get("number")
    if not body:
        return None

    # Mask out `prev: ... #N` clauses so the regex skips them.
    masked = _PREV_CLAUSE_RE.sub("prev: <adj>", body)

    # Skip the first line (the `Grain:` tag).
    if "\n" in masked:
        body_after_tag = masked.split("\n", 1)[1]
    else:
        body_after_tag = ""

    for m in _NUMBER_REF_RE.finditer(body_after_tag):
        n = int(m.group(1))
        if pr_num and n == pr_num:
            continue
        return n
    return None


def effective_tier(body: str | None, labels: list[str]) -> str | None:
    """The TIER that counts for G-VAR-2.

    A `grain-requalified:<TIER>` label (if present) OVERRIDES the declared
    `Grain:` tag, in both directions -- up (LIGHT->MED spares the budget) and
    down (DEEP->LIGHT consumes it). Returns the declared tier when no
    requalification label is present, or None when neither is readable.
    """
    for lab in labels:
        m = _REQUAL_LABEL_RE.search(lab)
        if m:
            return m.group(1).upper()
    g = parse_grain(body or "")
    return g["tier"] if g else None


# --- cap logic -------------------------------------------------------------

# G-VAR-2 is a RATIO, not an absolute cap (2026-07-31, user sign-off).
#
# The old `1 LIGHT/lane/day` scored a 1-PR lane and a 19-merge/13-DEEP lane
# identically -- the second is the OPPOSITE of monoculture and was sanctioned
# the same. A cap blind to throughput does not measure monoculture, it caps
# throughput. Worse, it MANUFACTURES the duplicate work it claims to save:
# #8961 (the strip->update ordering doc) sat held for a day; during that hold
# the doc never reached `main`, and two other sessions rewrote it (#8983,
# #8996, closed as duplicates) -- ~98 lines written three times.
#
# Budget = max(1, lane_grains_merged_today // 3). A lane merging 1-3 grains
# keeps EXACTLY the old ceiling of one LIGHT (the small-lane case was never
# the problem); a lane merging 19 gets six. The floor is what makes this a
# strict relaxation: no lane is worse off than under the absolute cap.
#
# Anti-blanchiment corollary (#10290, 2026-08-10): the 1-LIGHT/lane/day cap
# that the ratio replaced manufactured duplicate work. The same shape of
# blindness would attach to any "anti-blanchiment de genre" organ that flags
# by file-class signature (e.g. "this PR is .ipynb-only + zero code modif +
# declared MED/notebook-*") without measuring throughput-adjusted signal.
# The 7-day census (Aug 3-10, see docs/reference/variation-genre-census-
# 2026-08-10.md) measured markdown-only `.ipynb` PRs at 1.51 % of the merge
# universe (15/996) -- all 5 heuristically-flagged drift candidates were
# spot-checked as legitimate MED-declared GFM-table or cost-metadata fixes.
# An organ that flips the SAME ratio cap into a per-file-class signal would
# have flagged genuine work for zero genuine blanchiment: same blind-spot,
# inverted direction. Hence the organ was retired; the census remains the
# deliverable so the question can be re-asked if the proportion rises.
LIGHT_RATIO_DIVISOR = 3


def light_budget(lane_grain_count: int) -> int:
    """LIGHT allowance for a lane that merged `lane_grain_count` grains today.

    `max(1, n // 3)`: floor of 1 so a low-output lane keeps the old ceiling,
    then one extra LIGHT per full slice of 3 grains.
    """
    return max(1, lane_grain_count // LIGHT_RATIO_DIVISOR)


def lane_of(pr: dict) -> str | None:
    """Declared lane of a PR, or None when untagged.

    The lane is STRUCTURAL (the worker's workspace) and is never re-qualified:
    it always comes from the body, even when a `grain-requalified:` label
    overrides the tier. An untagged PR has no lane, so it cannot be attributed
    -- it counts neither as a LIGHT nor in any lane's denominator.
    """
    g = parse_grain(pr.get("body", "") or "")
    return g["lane"] if g else None


def prev_lane_mismatches(merged_prs: list[dict]) -> list[dict]:
    """Witness (#13383): PRs whose `prev:` cites a PR of a DIFFERENT lane.

    `prev:` documents "le grain precedent DE LA LANE" (variation-protocol §1),
    so the cited PR must carry the SAME lane by construction. When it does
    not, exactly one of the two tags is mis-attributed -- and the gate cannot
    see it: #10045 blocks a lane that is ABSENT, never one that is WRONG.
    That hole is what #13383 measured (8 PRs whose `lane` was the tagger's,
    not the producer's); case #13350 is the mechanically visible instance --
    it chained `prev:` onto #13349, a PR of po-2027.

    Deliberately NOT a guess. Three silences, each because the alternative
    would be to invent an attribution:

      * the PR itself carries no readable lane -> `unattributed()` reports it;
      * the cited PR is OUTSIDE the loaded set (another day, another page)
        -- its lane is unknown here, and unknown is not mismatched;
      * the cited PR carries no lane of its own.

    KNOWN BLIND SPOT -- it sees the BOUNDARY of a mis-tagged run, not its
    interior. When several consecutive PRs carry the same wrong lane AND chain
    `prev:` onto each other, the pairs agree and the witness stays silent;
    only the pair that crosses back into a correctly-tagged PR shows. Measured
    on the #13383 set itself (2026-09-02, real GitHub bodies): #13371 -> #13369
    and #13373 -> #13371 are both invisible, because the correction moved both
    ends together. So a null result bounds the DAMAGE, it never proves the tags
    are right; `unattributed()` and a human reading of the run remain the other
    two organs.

    Pure and offline: it reads only the bodies already loaded, so it adds no
    `gh` call and cannot spend quota -- the organ never touches the network
    (`_load` reads the JSON the workflow wrote).

    Measured when introduced (2026-09-02): silent over 80 consecutive merged
    PRs (#14075..#14342, 79 lane-tagged) -- it is not a noise generator; and it
    finds 2 live residuals in the #13383 window that the manual pass left
    behind, #13350 (po-2026:CoursIA -> prev #13349 of po-2027:CoursIA-2) and
    #13369 (po-2026:CoursIA -> prev #13370 of ai-01:CoursIA).

    Returns one entry per mismatch: `{number, lane, prev_number, prev_lane}`.
    """
    by_number = {
        pr["number"]: pr
        for pr in merged_prs
        if isinstance(pr.get("number"), int)
    }

    out: list[dict] = []
    for pr in merged_prs:
        lane = lane_of(pr)
        if lane is None:
            continue
        m = _PREV_CLAUSE_RE.search(pr.get("body", "") or "")
        if not m:
            continue
        prev_number = int(m.group(1))
        if prev_number == pr.get("number"):
            # A tag citing itself is a typo, not an adjacency claim between
            # two lanes -- nothing to compare, and flagging it here would
            # report a lane mismatch that does not exist.
            continue
        prev = by_number.get(prev_number)
        if prev is None:
            continue
        prev_lane = lane_of(prev)
        if prev_lane is None or prev_lane == lane:
            continue
        out.append({
            "number": pr.get("number"),
            "lane": lane,
            "prev_number": prev_number,
            "prev_lane": prev_lane,
        })
    return out


# --- genre-based cap (G-VAR-2/3 by GENRE, #10020) ---------------------------
#
# The tier is an AUTO-DECLARATION (gameable without intent to game): a lane
# that never declares `LIGHT` is never capped, whatever the substance of the
# merges. Measured firsthand on the 2026-08-08 UTC day set (issue #10020,
# §Le defaut, mesure): po-2025:CoursIA-2 merged 16 grains, declared 0 LIGHT,
# 8 of which were GENRE-LIGHT (5 readme + 2 docs + 1 guard via alias). Five
# readme consecutive, all declared MED -- the G-VAR-3 ban "pas 2 meme genre
# LIGHT consecutif" was violated FOUR times without any gate turning red.
#
# The GENRE is harder to deviate than the TIER:
#
#   * the enumeration is CLOSED (#9485 §1: lean, qc, training, genai,
#     notebook-python, notebook-dotnet, docs, guard, refactor, ledger, readme,
#     test, tooling, research-code) and an ALIAS TABLE normalises the
#     observed variants (docs-translation -> docs, lean-ci -> guard,
#     test-coverage -> test, data -> ledger, <famille>-<genre> -> its HEAD);
#   * the genre is CORROBORATED by the diff paths -- a grain whose diff is
#     only `*.md` files (outside the durable `docs/**` background of a repo)
#     is readme/docs regardless of the declared genre.
#
# This module computes the parallel tally and emits FOUR advisory signals:
#
#   1. TIER-INFLATION         -- declared LIGHT count vs effective LIGHT-genre
#                                count diverge on a lane-day (the declaration
#                                and the substance disagree).
#   2. GENRE-RUN              -- >= 2 consecutive grains of the same LIGHT
#                                genre for a lane, regardless of declared TIER
#                                (G-VAR-3 by GENRE, the ban the defect
#                                bypassed).
#   3. CAP-EXCEEDED-BY-GENRE  -- LIGHT-genre count exceeds the G-VAR-2 budget
#                                (the cap that was empty because the LIGHT
#                                counter looked at the wrong axis).
#   4. GENRE-MISMATCH         -- declared genre disagrees with the genre
#                                inferred from the diff paths (e.g. declared
#                                `tooling` but the diff is README-only).
#
# Each signal is ADVISORY (exit 0, surfacing in the label of the workflow);
# the G-VAR-2 budget's hard arithmetic is preserved -- a lane can still be
# budget-capped the old way, and these signals stack ON TOP without
# rewriting either rule. No wildcard exemption: every whitelist (lane, genre)
# would be an explicit named argument, the same cliquet as `allow-axioms`
# and `--allow-unbuilt`.
#
# See issue #10020 for the full motivation and acceptance; the per-issue
# reference case (`po-2025:CoursIA-2` 2026-08-08) is replayed as
# `test_replay_po2025_signals_genre_run` below.


# variation-protocol §1 alias table -- the same one the §1 rule uses for
# self-correction (the worker is not sanctioned for an alias; the alias
# folds to its head). `<famille>-<genre>` patterns (`cjk-ci`,
# `audit-tooling`) are REDUCED to their head via `_FAMILY_GENRE_RE`
# below, and then matched against the synonym map.
GENRE_ALIASES = {
    "docs-translation": "docs",
    "translation": "docs",          # po-2025 emits "MED/translation" (observed)
    "lean-ci": "guard",
    "cjk-ci": "guard",              # alias family: cjk-*-ci -> guard
    "audit-tooling": "tooling",
    "test-coverage": "test",
    "data": "ledger",
    "slidev": "slides",              # outil -> type de travail (cf #11059)
    # #12158 -- measured good-faith synonyms that were falling through
    # silently (each one was an adjacency hole: an unknown word can never
    # equal the previous genre, so G-VAR-3 was unreachable by word choice).
    "scripts": "tooling",
    "infra": "tooling",
    # #15897 -- la forme LONGUE de `infra`, celle qu'un humain ecrit
    # spontanement. Les deux abregees (`infra`, `infra-docker`) etaient
    # couvertes, pas celle-ci : un genre hors-table traversant le pipeline
    # sans etre corrige (#15839 a merge en portant `infrastructure`, puis
    # #15842 a propage la lacune par `prev: DEEP/infrastructure #15839`).
    # La classe entiere est desormais tenue par
    # `test_genre_alias_variant_families` (toute variante declaree doit
    # canonicaliser vers la meme cible que ses soeurs).
    "infrastructure": "tooling",
    "csp": "research-code",
    # #13475 -- the two words the RULE TEXT itself names (variation-protocol
    # §1 lists `documentation -> docs` among the normalising synonyms) and
    # the measured LIGHT witness (`LIGHT/prose` on the po-2023:CoursIA-2 day
    # of 2026-08-29: declared LIGHT, canonicalised to an off-list word, so
    # it consumed NO light budget). Bare `notebook` is deliberately NOT
    # aliased: notebook-python/dotnet/lean all exist and guessing between
    # them would launder a mis-tag -- it stays GENRE-UNKNOWN. Meme raison pour
    # `rust` nu depuis que `notebook-rust` est canonique (Q46) : un mot nu ne
    # dit pas si le travail est un carnet ou un outil.
    "documentation": "docs",
    "prose": "docs",
    # #13585 (reserve ai-01) -- `docs-lean` : both segments are valid genres,
    # so the mechanical single-deletion ladder below cannot decide (`lean`
    # would win at drop-index 0). The protocol prescribes the head
    # (« le composé se réduit toujours à sa tête » -- the work is docs ABOUT
    # lean), so the ambiguous two-genre composites stay table-driven.
    # `infra-docker` : the genre rides on the ALIASED head (`infra` ->
    # tooling) and the tail `docker` is opaque -- rescuing the head would
    # violate the tail-preservation guard of the ladder (the `genai-reexec`
    # laundering case, #12158), so this form is table-driven too.
    "docs-lean": "docs",
    "infra-docker": "tooling",
}

# Compoments `<famille>-<genre>` always reduce to the head genre (the family
# is already the path of the diff, not the type of work). The pattern matches
# a hyphen-separated tail; the head token at the head of the tail is returned.
_FAMILY_GENRE_RE = re.compile(r"^[A-Za-z0-9]+-([A-Za-z0-9_-]+)$")


def canonicalize_genre(genre: str | None) -> str | None:
    """Return the genre that counts for G-VAR-2/3, after alias normalisation.

    The input is the token from the body (`grain_tag.parse_grain_tag`), already
    lower-cased by the extractor. The output is:
      * the input itself when it IS in the canonical GENRES list -- the
        canonical list contains hyphenated forms on purpose
        (`notebook-python`, `notebook-dotnet`) which the compound rule
        below would otherwise decapitate to `python` / `dotnet`
        (a real bug caught by `test_lane_genre_tally_po2025_day`
        on 2026-08-08: the tally raised `KeyError: 'notebook-python'`).
      * the alias-map hit (e.g. `translation` -> `docs`)
      * the head of a `<famille>-<genre>` compound (e.g. `cjk-ci` -> `ci`
        then `ci` is not aliased so it stays `ci` -- `ci` is NOT in the
        enumeration, it falls to `None`? No: `ci` as a head is preserved
        verbatim. The map is exhaustive for the observed compound forms.)
      * the input itself if no rule matches.

    Returns `None` when the input is `None` or empty.
    """
    if not genre:
        return None
    g = genre.strip().lower()
    if not g:
        return None
    # Canonical genres (including the hyphenated forms) are preserved verbatim.
    # Without this guard, `notebook-python` would fall to `python` under the
    # compound rule below, which is NOT in the canonical enumeration and
    # therefore not in `by_genre` keys.
    if g in GENRES:
        return g
    if g in GENRE_ALIASES:
        return GENRE_ALIASES[g]
    # Composite reduction (#13585 reserve ai-01, demande 1) : avant de
    # conclure GENRE-UNKNOWN, tenter la suppression d'UN segment --
    # n'importe lequel SAUF LE DERNIER (la queue est le candidat-genre,
    # #12158 : la sauver en la sacrifiant laverait un mis-tag), de gauche
    # a droite -- et accepter le premier candidat qui atterrit dans
    # l'enumeration fermee, directement ou via la table d'alias. Cela
    # reduit sans ambiguite les formes composees mesurees :
    #   `research-notebook-python` -> `notebook-python`  (prefixe famille)
    #   `notebook-genai-python`    -> `notebook-python`  (famille au milieu)
    #   `pedagogy-prose`           -> `prose` -> alias -> `docs`
    #   `lean-tooling`             -> `tooling` (drop-index 0 ; meme reponse
    #                                  que le rsplit historique ci-dessous)
    # Une suppression qui produit un autre mot hors-table est SAUTEE (jamais
    # devinee) : `genai-reexec` reste GENRE-UNKNOWN (queue `reexec`
    # irrecuperable, decision explicite #12158), `notebook-junk` aussi.
    if "-" in g:
        segs = g.split("-")
        for i in range(len(segs) - 1):
            cand = "-".join(segs[:i] + segs[i + 1:])
            if not cand:
                continue
            if cand in GENRES:
                return cand
            if cand in GENRE_ALIASES and GENRE_ALIASES[cand] in GENRES:
                return GENRE_ALIASES[cand]
        # Compound form `<famille>-<genre>` -> head. The head is the LAST
        # hyphen-separated segment, NOT the first -- `lean-ci` is family=`lean`,
        # genre=`ci`; `cjk-ci` is family=`cjk`, genre=`ci`; `audit-tooling` is
        # family=`audit`, genre=`tooling`. The head is `ci` or `tooling`, and
        # the alias map handles those.
        head = g.rsplit("-", 1)[-1]
        if head in GENRE_ALIASES:
            return GENRE_ALIASES[head]
        return head
    return g


# LIGHT-genre set -- the genres G-VAR-3 bans consecutively AND G-VAR-2's
# budget counts against. Sourced from variation-protocol.md §1 / §3: a genre
# in this set is one where "pourrais-je en generer une douzaine en scannant
# l'instance suivante" lands on YES (the litmus that separates LIGHT from
# MED/DEEP). The compound of "the lockout genres" + "the budget genres" is
# intentional -- a genre banned from adjacency is, by the same litmus, a
# genre that counts against the budget.
LIGHT_GENRES = frozenset({"docs", "readme", "guard", "ledger", "test"})

# #13475 -- the sentinel an UNRESOLVED genre is accounted under. The GENRES
# enumeration is closed BY INTENTION (variation-protocol §1: the closure is
# what protects G-VAR-3 from being unreachable by word choice), so a genre
# that canonicalises outside the enumeration is a mis-tag, never a genre the
# caps should ignore. It is counted LIGHT (fail-CLOSED: the cap tightens on
# what the organ cannot read, it does not relax) and grouped under this key
# so two different unknown words still form one visible GENRE-UNKNOWN run
# instead of two invisible ones.
GENRE_UNKNOWN_KEY = "(genre-unknown)"


def genre_counts_light(genre: str | None, tier: str | None = None) -> bool:
    """G-VAR-2/3 LIGHT accounting for a genre token, fail-CLOSED (#13475).

    True when the canonical form lands in `LIGHT_GENRES` OR when it does
    not resolve into the closed `GENRES` enumeration at all. Before #13475
    an off-list word returned verbatim from `canonicalize_genre`, escaped
    the `LIGHT_GENRES` membership test AND stayed in the denominator --
    exactly backwards: a LIGHT-declared grain with an unknown genre word
    consumed NO light budget. A mis-tag that counts LIGHT is a false
    positive the worker contests by re-tagging; a silence that relaxes
    the cap proves nothing. `None` (no genre readable) is `False` -- the
    record does not exist upstream, untagged PRs are dropped before this.

    #13585 (reserve ai-01, demande 2) : the fail-CLOSED branch is now
    TIER-AWARE. An unresolved genre carried by a grain whose DECLARED tier
    is MED or DEEP no longer consumes the LIGHT budget nor forms a run --
    the tier is a separately-readable axis and a mis-chosen genre word
    must not requalify deep work as a throwaway grain. The signal stays
    (the `unknown_genres` ledger names the word and the retag is asked);
    only the budget and the run accounting are spared.
    """
    if not genre:
        return False
    c = canonicalize_genre(genre)
    if c is None:
        return False
    if c in GENRES:
        return c in LIGHT_GENRES
    return tier not in ("MED", "DEEP")


def genre_resolves(genre: str | None) -> bool:
    """True when `canonicalize_genre` lands inside the closed enumeration."""
    c = canonicalize_genre(genre)
    return c is not None and c in GENRES


def effective_genre(body: str | None, labels: list[str]) -> str | None:
    """The CANONICAL genre for G-VAR-2/3.

    The declared genre (read by `grain_tag.parse_grain_tag`) folded through
    `canonicalize_genre`. Labels are accepted for symmetry with
    `effective_tier` but do NOT currently override the genre (the
    `grain-requalified:<TIER>` label is tier-only; the genre is the worker's
    substance claim, not a coordinator re-qualification field). Returns
    `None` when no genre can be read from the body.
    """
    g = parse_grain_tag(body or "")
    if g is None:
        return None
    return canonicalize_genre(g["genre"])


def candidate_records(merged_prs: list[dict], target_lane: str) -> list[dict]:
    """For each merged PR, return the per-lane per-grain record.

    Each record is a dict with {number, lane, tier, genre, canonical_genre,
    genre_resolved, is_light_genre, vein_key, mergedAt} -- the flat shape the
    signals iterate over. `is_light_genre` is the fail-CLOSED predicate of
    #13475: an unresolved genre counts LIGHT. PRs without a readable Grain
    tag are dropped (unattributed, never counted, same policy as
    `lane_grains`).
    """
    out = []
    for pr in merged_prs:
        body = pr.get("body", "") or ""
        labels = label_names(pr)
        g = parse_grain_tag(body)
        if g is None or not g["lane"]:
            continue
        if g["lane"] != target_lane:
            continue
        tier = effective_tier(body, labels)
        out.append({
            "number": pr.get("number"),
            "lane": g["lane"],
            "tier": tier,
            "genre": g["genre"],
            "canonical_genre": canonicalize_genre(g["genre"]),
            "genre_resolved": genre_resolves(g["genre"]),
            "is_light_genre": genre_counts_light(g["genre"], tier),
            "vein_key": extract_vein_key(pr),
            "mergedAt": pr.get("mergedAt") or "",
        })
    out.sort(key=lambda r: r["mergedAt"])
    return out


def lane_genre_tally(merged_prs: list[dict], target_lane: str) -> dict:
    """The day-tally that G-VAR-2/3 by GENRE needs.

    Returns a dict with:
      * `lane_grains` -- same denominator as `lane_grains()` (every grain
        of the lane, any tier -- DEEP and MED earn the budget).
      * `light_declared` -- grains whose EFFECTIVE tier is LIGHT (the
        existing G-VAR-2 numerator, unchanged).
      * `light_genre` -- grains whose CANONICAL genre is in `LIGHT_GENRES`
        (the new numerator, regardless of declared tier). A declared
        LIGHT/refactor that aliases to nothing in the LIGHT set does NOT
        contribute; a declared MED/readme DOES contribute. Since #13475 an
        UNRESOLVED genre also contributes (fail-CLOSED -- see
        `genre_counts_light`).
      * `by_genre` -- dict {canonical_genre: count} over the lane's
        tagged grains, sorted by descending count (the histogram that
        surfaces the GENRE-RUN at a glance). Unresolved genres are
        excluded from this histogram and reported by `unknown_genres`
        instead, so off-list words do not spray verbatim keys.
      * `genre_unknown` -- count of grains whose genre does not resolve
        into the closed enumeration (#13475: the distinct GENRE-UNKNOWN
        signal -- "I could not read it" must never read as "not LIGHT").
      * `unknown_genres` -- dict {verbatim_word: count} of the unresolved
        genres, so the signal names the words to alias or fix.
      * `cap` -- the G-VAR-2 budget = `max(1, lane_grains // 3)`,
        identical to the existing organ's budget. The genre-cap and the
        tier-cap share the budget: same ratio, two numerators.

    Untagged PRs are EXCLUDED (matching `lane_grains`); a day whose lane
    has only untagged PRs returns `lane_grains == 0` and `cap == 1`,
    matching the existing floor.
    """
    recs = candidate_records(merged_prs, target_lane)
    light_declared = sum(1 for r in recs if r["tier"] == "LIGHT")
    light_genre = sum(1 for r in recs if r["is_light_genre"])
    by_genre: dict[str, int] = {}
    unknown_genres: dict[str, int] = {}
    for r in recs:
        cg = r["canonical_genre"]
        if cg is None:
            continue
        if r["genre_resolved"]:
            by_genre[cg] = by_genre.get(cg, 0) + 1
        else:
            unknown_genres[cg] = unknown_genres.get(cg, 0) + 1
    return {
        "lane_grains": len(recs),
        "light_declared": light_declared,
        "light_genre": light_genre,
        "cap": light_budget(len(recs)),
        "by_genre": dict(sorted(by_genre.items(), key=lambda kv: (-kv[1], kv[0]))),
        "genre_unknown": sum(unknown_genres.values()),
        "unknown_genres": dict(sorted(unknown_genres.items(), key=lambda kv: (-kv[1], kv[0]))),
    }


def genre_runs(merged_prs: list[dict], target_lane: str) -> list[dict]:
    """Runs of consecutive grains of the SAME LIGHT-genre for `target_lane`.

    A run is a maximal sequence of chronologically-adjacent grains (no
    break by a different genre) whose canonical genre is in `LIGHT_GENRES`.
    Returns a list of `{genre, count, numbers, members}` dicts, one per
    run (`members`: `[{number, tier}]`, the per-grain detail the #14357
    exception evaluates pairs over -- additive, the historical keys keep
    their shape).

    The unit is a run of `count >= 1`. G-VAR-3 by GENRE bans runs of
    `count >= 2`: the organ reports each run that crosses the threshold,
    `run_exception_status` decides whether the mechanical exception
    (#14357) lifts it, the merger step decides whether to HOLD. An
    isolated `readme` (count 1) is NOT a run -- it is a single grain of
    a banned genre, the budget catches that, not the adjacency rule.

    The function is pure (the order is `mergedAt` ascending, the same as
    `candidate_records`); it does not consult the declared tier HERE --
    the #10020 "regardless of declared tier" detection stays whole (a
    MED/readme adjacent to a MED/readme still forms a run). What changed
    with #14357 is the VERDICT layer, not the detection layer: the
    second grain's tier is now an input of the exception
    (`run_exception_status`), not of the run detection.

    Since #13475 an unresolved genre counts LIGHT and groups under the
    `GENRE_UNKNOWN_KEY` sentinel, so two consecutive mis-tags with
    DIFFERENT words (`layout` then `ict`) still form one visible run --
    before, each sprayed its own verbatim key and neither run reached
    the count >= 2 threshold.
    """
    recs = candidate_records(merged_prs, target_lane)
    runs: list[dict] = []
    current: dict | None = None
    for r in recs:
        if not r["is_light_genre"]:
            # Non-LIGHT-genre grain breaks the run; the current LIGHT-genre
            # streak (if any) closes and starts fresh on the next LIGHT-genre.
            current = None
            continue
        cg = r["canonical_genre"] if r["genre_resolved"] else GENRE_UNKNOWN_KEY
        if current is not None and current["genre"] == cg:
            current["count"] += 1
            current["numbers"].append(r["number"])
            current["members"].append({"number": r["number"], "tier": r["tier"]})
        else:
            current = {
                "genre": cg,
                "count": 1,
                "numbers": [r["number"]],
                "members": [{"number": r["number"], "tier": r["tier"]}],
            }
            runs.append(current)
    return runs


def pr_file_paths(pr: dict) -> set[str] | None:
    """Diff paths of one merged-PR record, as a set -- None when unreadable.

    Reads the `files` key the producer embeds (`gh pr list --json
    ...,files` since #14357): a list of `{path, ...}` dicts (the gh shape)
    or of plain path strings (hand-built replay fixtures). A record
    WITHOUT the key is UNKNOWN, not empty -- the caller must never read
    "files unreadable" as "no files shared": the #14357 exception is
    fail-CLOSED exactly there.
    """
    files = pr.get("files")
    if files is None:
        return None
    out: set[str] = set()
    for f in files:
        if isinstance(f, dict):
            p = f.get("path")
            if p:
                out.add(p)
        elif isinstance(f, str) and f:
            out.add(f)
    return out


def embedded_files_by_pr(
    merged_prs: list[dict],
    numbers: set[int],
) -> tuple[dict[int, set[str]], list[int]]:
    """Les diffs EMBARQUÉS dans les enregistrements, et les PRs ILLISIBLES.

    Lecture PURE : aucun appel réseau, aucun `gh`. L'organe garde le
    rattrapage (`gh pr view --json files`) ; ce module ne fait que lire la
    clé `files` déjà présente dans les enregistrements.

    Renvoie `(connus, illisibles)` : une PR dont la clé `files` est ABSENTE
    est INCONNAUE, pas vide -- "diff illisible" ne veut jamais dire "aucun
    fichier partagé" (posture fail-CLOSED de #13475 appliquée à
    l'exception #14357).
    """
    out: dict[int, set[str]] = {}
    missing: list[int] = []
    for pr in merged_prs:
        n = pr.get("number")
        if n not in numbers:
            continue
        paths = pr_file_paths(pr)
        if paths is None:
            missing.append(n)
        else:
            out[n] = paths
    return out, missing


def run_exception_status(
    run: dict,
    files_by_pr: dict[int, set[str]] | None,
) -> dict | None:
    """The #14357 mechanical G-VAR-3 exception for ONE run of `count >= 2`.

    An adjacent pair (i, i+1) QUALIFIES iff (i) member i+1's tier is MED
    or DEEP, and (ii) files(i) INTERSECTION files(i+1) is empty -- the
    two grains touch disjoint parts of the tree. The run is exempt
    (`all_qualify`) iff EVERY adjacent pair qualifies; a run of 2 has
    exactly one pair.

    Fail-Closed (#13475 posture): a member whose files are unknown (not
    in `files_by_pr`, or `files_by_pr` is None) makes each of its pairs
    NOT qualify -- "I could not read the diff" is never "the diffs are
    disjoint". Same for a member with an unreadable tier (None): the
    exception needs a POSITIVE MED/DEEP read, not an absence of LIGHT.

    Returns `{"pairs": [{prev, next, second_tier, files_overlap,
    files_known, qualifies}], "all_qualify": bool}` or None when
    `count < 2` (nothing to exempt).
    """
    members = run.get("members") or []
    if run.get("count", 0) < 2 or len(members) < 2:
        return None
    pairs = []
    for prev, nxt in zip(members, members[1:]):
        second_tier = nxt.get("tier")
        fp = (files_by_pr or {}).get(prev["number"])
        fn = (files_by_pr or {}).get(nxt["number"])
        files_known = fp is not None and fn is not None
        files_overlap = sorted(fp & fn) if files_known else None
        qualifies = (
            second_tier in ("MED", "DEEP")
            and files_known
            and not files_overlap
        )
        pairs.append({
            "prev": prev["number"],
            "next": nxt["number"],
            "second_tier": second_tier,
            "files_overlap": files_overlap,
            "files_known": files_known,
            "qualifies": qualifies,
        })
    return {"pairs": pairs, "all_qualify": all(p["qualifies"] for p in pairs)}


# Veine runs (#11343): a "veine" is a (lane, cited_issue#) pair. Unlike
# genre, the adjacency is LANE-DAY-AGGREGATE, not chronological: any N
# grains of the same lane citing the same issue, on the same day, and the
# runner-up survives the declared-tier arbitration (the rotation/cross-
# genre argument that validated #11436). The threshold is NOT a
# declared value but a checkable one: `vein_cap=2` trips the first time
# 2 distinct PRs of the lane cite the same issue. A PR body that links
# 2 umbrella issues contributes to BOTH veins. A PR without a readable
# citation is not part of any vein (it is its own, unnamed, harmless).
def vein_runs(
    merged_prs: list[dict],
    target_lane: str,
    vein_cap: int = 2,
) -> list[dict]:
    """Veins (lane, issue#) with count >= `vein_cap` for `target_lane`.

    Returns a list of `{vein_key, count, numbers}` dicts, one per vein
    that crosses the threshold. `vein_key` is the issue# (int) the lane
    cited; `numbers` are the PRs that contributed. PRs with no readable
    citation (`vein_key is None`) are skipped (they are not in any vein).
    Order of the returned list is descending count then ascending vein_key.
    """
    recs = candidate_records(merged_prs, target_lane)
    bucket: dict[int, list[int]] = {}
    for r in recs:
        vk = r.get("vein_key")
        if vk is None:
            continue
        bucket.setdefault(vk, []).append(r["number"])
    out: list[dict] = []
    for vk, nums in bucket.items():
        if len(nums) >= vein_cap:
            out.append({"vein_key": vk, "count": len(nums), "numbers": nums})
    out.sort(key=lambda x: (-x["count"], x["vein_key"]))
    return out


# Chaining outside the belt (#21067 correctif 2, 2026-10-29). The vein axis
# counts how many PRs of a lane cite the same issue; this axis counts how
# many of those are chained onto EACH OTHER through `prev:`. The two measure
# different defects: a vein can be fed by unrelated grains (the lane draws
# the same EPIC twice in a day, belt or not), whereas a chain is the lane
# walking from one grain to the next INSIDE the same EPIC -- `prev:` cites
# the previous grain and no draw from the belt happened in between. That
# walk is what #21067 measured: #16334 absorbed 43 markers from 8 lanes,
# and 7 of its notebooks 10..18 came from a chain, not from a draw.
_PREV_CHAIN_CAP = 2


def prev_chain_runs(
    merged_prs: list[dict],
    target_lane: str,
    chain_cap: int = _PREV_CHAIN_CAP,
    candidate: dict | None = None,
) -> list[dict]:
    """Chains of `>= chain_cap` consecutive `prev:` links on the SAME issue.

    A LINK is a pair (a, b) of merged PRs of `target_lane` where `b`'s
    `prev:` cites `a` AND the two cite the same issue (`extract_vein_key`).
    `chain_cap=2` therefore means "three grains in a row on the same EPIC",
    which is the walk #21067 §Correctif 2 asks the organ to surface.

    `candidate` (`{"number": N, "body": "..."}`) is the OPEN PR being
    assessed -- the "nouveau grain" of the correctif, which is by
    construction NOT in the merged set. When supplied it is appended as the
    last link, so the signal fires on the PR that EXTENDS the chain rather
    than one day later on the next merged grain. A candidate whose `Grain:`
    tag declares another lane is ignored (this organ audits one lane).

    Silences, each because the alternative would invent an attribution:

      * `b` carries no readable `prev:` -- that is a fresh draw, the very
        gesture the correctif wants, so it BREAKS the chain and is clean;
      * the cited PR is outside the loaded set (another day, another page):
        its issue citation is unknown here, and unknown is not chained;
      * either side has no readable issue citation (`vein_key is None`);
      * the two cite DIFFERENT issues -- a rotation between EPICs, which is
        legitimate variety, not a chain;
      * the cited PR carries a different lane (that is `prev_lane_mismatches`,
        #13383, a separate defect).

    A chain is broken by any of the above: the walk restarts at the next
    link, so a run of `n` consecutive links reports `count = n + 1` PRs
    (the first PR of a chain is cited by the second, never by itself).

    Returns one entry per chain: `{vein_key, count, numbers,
    includes_candidate}`, ordered by descending count then ascending
    vein_key (same convention as `vein_runs`). Pure and offline: it reads
    only the bodies already loaded, so it adds no `gh` call and cannot
    spend quota.
    """
    records = candidate_records(merged_prs, target_lane)
    candidate_number = None
    if candidate is not None:
        cand_number = candidate.get("number", -1)
        cand_body = candidate.get("body", "") or ""
        cand_tag = parse_grain_tag(cand_body)
        if cand_tag is not None and cand_tag.get("lane") == target_lane:
            candidate_number = cand_number
            records.append({
                "number": cand_number,
                "lane": target_lane,
                "tier": None,
                "genre": cand_tag.get("genre"),
                "canonical_genre": canonicalize_genre(cand_tag.get("genre")),
                "genre_resolved": genre_resolves(cand_tag.get("genre")),
                "is_light_genre": False,
                "vein_key": extract_vein_key(
                    {"number": cand_number, "body": cand_body}),
                # Sorts after every ISO timestamp: the open candidate is the
                # last link of the walk by construction.
                "mergedAt": "~",
            })
    by_number = {r["number"]: r for r in records if isinstance(r["number"], int)}
    body_by_number = {
        pr["number"]: pr.get("body", "") or ""
        for pr in merged_prs
        if isinstance(pr.get("number"), int)
    }
    if candidate_number is not None:
        body_by_number[candidate_number] = candidate.get("body", "") or ""

    chains: list[dict] = []
    current_key: int | None = None
    current_numbers: list[int] = []
    links = 0

    def _close() -> None:
        nonlocal current_key, current_numbers, links
        if current_key is not None and links >= chain_cap:
            chains.append({
                "vein_key": current_key,
                "count": links + 1,
                "numbers": list(current_numbers),
                "includes_candidate": (
                    candidate_number is not None
                    and candidate_number in current_numbers
                ),
            })
        current_key, current_numbers, links = None, [], 0

    for record in records:
        number = record["number"]
        match = _PREV_CLAUSE_RE.search(body_by_number.get(number, ""))
        if not match:
            _close()
            continue
        prev_number = int(match.group(1))
        prev = by_number.get(prev_number)
        key = record["vein_key"]
        linked = (
            prev is not None
            and prev_number != number
            and key is not None
            and prev["vein_key"] == key
        )
        if not linked:
            _close()
            continue
        if current_key == key:
            links += 1
            current_numbers.append(number)
        else:
            _close()
            current_key = key
            current_numbers = [prev_number, number]
            links = 1
    _close()
    chains.sort(key=lambda c: (-c["count"], c["vein_key"]))
    return chains


def genre_from_paths(files: list[str] | None) -> str | None:
    """Best-effort GENRE inferred from a PR's diff file paths.

    Issue #10020 §Corroboration, refined by #10102: the heuristic can only
    arbitrate the `docs`/`readme` axis, and ONLY for diffs that are 100%
    `*.md`. Implemented as:

      * paths absent or empty                    -> None (no signal)
      * any non-`*.md` path present              -> None (a code PR; the
        heuristic cannot distinguish `lean`/`notebook-python`/`qc`/...,
        so it abstains -- forcing `tooling` here would MISMATCH 12 of 14
        honest code declarations, #10102)
      * any `*.md` under `docs/ledgers/`         -> None (a ledger canonique
        md-only under docs/ would otherwise infer `docs` and MISMATCH
        every honest `ledger` declaration -- the ledger genus lives under
        the docs/ tree by design, the declared genre does the disambig;
        abstention mirrors the code-PR abstention above, #13965)
      * any `*.md` under `docs/` or `.claude/`   -> `docs` (prose/rule work)
      * all `*.md` named `README*`               -> `readme`
      * other `*.md`-only diffs                  -> None (cannot classify
        confidently, e.g. a lone series .md; abstain)

    The signal therefore fires ONLY in the case the heuristic can decide: a
    100%-`*.md` diff whose paths pin the genre to `docs` or `readme`,
    contrasted with a declared genre that disagrees. A code PR (any
    non-`*.md` file) sees NO GENRE-MISMATCH -- the previous `tooling`
    inference flagged every honest code declaration (#10102 measured 6 of 7
    open PRs). A missing `--files` is INACTIVE: a missing input is a missing
    signal, never a false positive.
    """
    if not files:
        return None
    # Normalise Windows backslashes to forward slashes for the prefix test.
    norm = [f.replace("\\", "/") for f in files]
    if not all(f.endswith(".md") for f in norm):
        # Any non-md file -> a code-change PR. The heuristic cannot
        # distinguish code genres (`lean`/`notebook-python`/`qc`/...), so it
        # abstains (None) rather than force a `tooling` inference that would
        # MISMATCH 12 of 14 honest code declarations (#10102).
        return None
    # md-only diff: classify the prose work.
    # Ledger canonique (#13965): un ledger md-only sous docs/ledgers/ ne
    # peut pas etre infere `docs` sans MISMATCHer toute declaration
    # `ledger` honnete. On s'abstient comme pour un PR code -- l'enonce
    # declare fait foi, l'heuristique ne peut pas trancher.
    if any(f.startswith("docs/ledgers/") for f in norm):
        return None
    if any(f.startswith("docs/") or f.startswith(".claude/") for f in norm):
        return "docs"
    if all(f.rsplit("/", 1)[-1].upper().startswith("README") for f in norm):
        return "readme"
    # md-only but neither docs/.claude/ nor all-README (e.g. a lone series
    # .md): the heuristic cannot confidently classify -> abstain.
    return None


def compute_signals(
    merged_prs: list[dict],
    target_lane: str,
    *,
    candidate_genre: str | None = None,
    candidate_files: list[str] | None = None,
    files_by_pr: dict[int, set[str]] | None = None,
    candidate_number: int | None = None,
    candidate_body: str | None = None,
) -> dict:
    """Compute the four advisory G-VAR-2/3-by-GENRE signals for `target_lane`.

    The tally is over the merged PRs (the day set); the candidate is the
    OPEN PR currently being assessed (NOT in the merged set, but counted
    in the denominator for G-VAR-2 status). For signal emission:

      * `TIER-INFLATION`         -- `tally["light_genre"] > tally["light_declared"] + 1`
                                    at the lane-day level. The +1 tolerance
                                    absorbs the open candidate without
                                    declaring every single-MED-then-LIGHT
                                    day as inflation.
      * `GENRE-RUN`              -- any run in `genre_runs()` of `count >= 2`
                                    NOT lifted by the #14357 mechanical
                                    exception (second grain MED/DEEP + zero
                                    shared files). Exempt runs leave
                                    `exempt_runs` (with per-pair detail) as
                                    the organ-computed override trace; the
                                    violations stay in `long_runs`.
      * `CAP-EXCEEDED-BY-GENRE`  -- `tally["light_genre"] > tally["cap"]`.
      * `GENRE-MISMATCH`         -- `candidate_genre is not None` AND
                                    `genre_from_paths(candidate_files)` is
                                    not None AND the two disagree.
      * `GENRE-UNKNOWN`          -- `canonicalize_genre(candidate_genre)`
                                    returned a word outside the closed GENRES
                                    enumeration (#12158): an adjacency hole,
                                    surfaced for coordinator requalification.
      * `VEIN-RUN`               -- ANY vein in `vein_runs()` of `count >= 2`.
                                    The 5th axis (#11343): a (lane, issue#)
                                    pair cited by 2+ PRs of the lane on the
                                    same day. The vein is independent of the
                                    declared tier/genre (a CONTENT tranche
                                    on the same umbrella IS the vein -- the
                                    defect the axis catches). The list of
                                    veins is returned for the workflow to
                                    label, the same posture as `long_runs`.
      * `PREV-CHAIN-RUN`         -- ANY chain in `prev_chain_runs()` of
                                    `count >= 3` PRs (i.e. `chain_cap=2`
                                    consecutive `prev:` links on the SAME
                                    issue). The 6th axis (#21067 correctif 2):
                                    a VEIN says "the lane cited this EPIC
                                    twice today", a CHAIN says "the lane
                                    walked from grain to grain inside that
                                    EPIC without drawing from the belt". The
                                    chain is what the correctif sends back to
                                    the belt; the vein alone is compatible
                                    with two independent draws. Like
                                    VEIN-RUN, it is a LANE-DAY aggregate; the
                                    chains are returned for the workflow to
                                    comment and label.
      * `PREV-LANE-MISMATCH`     -- `prev_lane_mismatches()` found, among the
                                    merged set, a PR of `target_lane` whose
                                    `prev:` cites a PR carrying a DIFFERENT
                                    lane (#13383). `prev:` is the lane's own
                                    adjacency, so the two lanes must agree;
                                    when they do not, one of the two tags is
                                    mis-attributed. Complementary to #10045,
                                    which blocks an ABSENT lane and is blind
                                    to a WRONG one. Advisory: the organ says
                                    the pair is inconsistent, never which of
                                    the two to believe.

    Three of the four aggregate signals (TIER-INFLATION, GENRE-RUN,
    CAP-EXCEEDED-BY-GENRE) are LANE-DAY aggregates: they are True when the
    lane's merged set of the day trips the rule, regardless of whether the
    OPEN candidate contributes. GENRE-MISMATCH alone carries on the
    candidate (declared genre vs its own diff paths). VEIN-RUN is also a
    LANE-DAY aggregate -- a vein is a property of the merged set, the
    candidate contributes only by being the N-th PR that cites the issue.
    The function therefore also exposes `candidate_is_light_genre` so the
    workflow can avoid posing an aggregate label on a CONTENT candidate
    that does not contribute to the pattern it denounces (#10341).

    The function returns the tally, the list of runs, and the five signals
    ON the tally/candidate -- the workflow decides what to label. The
    G-VAR-2 organ (the original `light_cap_status`) is unchanged: a PR
    that is `cap_reached=False` for the TIER can still trip
    `CAP-EXCEEDED-BY-GENRE` here, and vice versa -- the two signals are
    independent axes of the same day arithmetic.

    `candidate_genre` defaults to `None` (no claim from the open PR's tag)
    which makes GENRE-MISMATCH inactive; `candidate_files` defaults to
    `None` which makes it inactive too. Pass both to opt in.

    `files_by_pr` (None by default) carries the diff paths per PR number
    that the #14357 exception evaluates intersections over. When None,
    the organ self-collects from the EMBEDDED `files` keys of the merged
    records -- no I/O: a day set whose producer included `files`
    (#14357 producer change) gets full exception evaluation, a legacy
    set without them gets none (fail-CLOSED: every count >= 2 run stays
    a violation, the pre-#14357 behaviour). CLI callers that want the
    `gh pr view` backfill pass an explicit map, built by the ORGANE's
    `collect_files_by_pr(..., fetch_missing=True)`.
    """
    tally = lane_genre_tally(merged_prs, target_lane)
    runs = genre_runs(merged_prs, target_lane)
    # #14357: partition the count >= 2 runs into violations vs exemptions.
    # Detection is unchanged (every adjacent same-LIGHT-genre pair still
    # forms a run); the VERDICT layer applies the mechanical exception:
    # second grain MED/DEEP AND disjoint files, pair by pair. Runs whose
    # files cannot be read are NOT exempt (fail-CLOSED).
    flagged = [r for r in runs if r["count"] >= 2]
    if files_by_pr is None:
        need = {m["number"] for r in flagged for m in r["members"]}
        files_by_pr = (
            embedded_files_by_pr(merged_prs, need)[0]
            if need else {}
        )
    long_runs: list[dict] = []
    exempt_runs: list[dict] = []
    for r in flagged:
        status = run_exception_status(r, files_by_pr)
        if status is not None and status["all_qualify"]:
            exempt_runs.append({
                "genre": r["genre"],
                "count": r["count"],
                "numbers": r["numbers"],
                "pairs": status["pairs"],
            })
        else:
            # Copy, not mutate: `runs` (returned whole) holds the same
            # dicts -- the raw run stays shape-stable for its historical
            # consumers, the violation carries WHY the exception refused.
            long_runs.append({**r, "exception": status})

    # TIER-INFLATION: the GENRE-LIGHT count is more than 1 above the
    # DECLARED-LIGHT count. Tolerance +1 absorbs the natural case "one
    # declared MED that reads as a LIGHT-genre (e.g. MED/readme) -- that
    # is NOT inflation, that is the subtler observation the defect
    # tracks". The signal is raised when the inflation is sustained (>1).
    inflation = tally["light_genre"] > tally["light_declared"] + 1

    cap_exceeded = tally["light_genre"] > tally["cap"]

    inferred = genre_from_paths(candidate_files) if candidate_files is not None else None
    can_canon = canonicalize_genre(candidate_genre) if candidate_genre else None
    genre_mismatch = (
        inferred is not None
        and can_canon is not None
        and inferred != can_canon
    )

    # VEIN-RUN (#11343): complementary to the genre axis. The genre axis
    # sees a rotation `notebook-python -> notebook-dotnet` as a fresh
    # grain (the cap counts the LIGHT-genre, the run is broken). The vein
    # axis sees the citation in the body and counts it independently: 2
    # PRs of the same lane citing the same issue within the day ARE a
    # vein, regardless of what tier/genre each declares. The `vein_runs`
    # threshold is 2 (one PR is not a vein, two is a trend) -- mirrors
    # the GENRE-RUN threshold, the same adjacency convention.
    vein_list = vein_runs(merged_prs, target_lane)

    # PREV-CHAIN-RUN (#21067 correctif 2): independent of the vein. Two draws
    # on the same EPIC are a vein and are legitimate; a `prev:` that cites the
    # previous grain INSIDE that EPIC is a walk, and the walk is what keeps a
    # lane off the belt. The correctif sends the NEXT grain of such a chain to
    # the picker, so the organ must see the chain, not only the vein. The OPEN
    # candidate rides along as the last link when its body is supplied: the
    # correctif names "un nouveau grain", which is by construction not merged.
    chain_list = prev_chain_runs(
        merged_prs,
        target_lane,
        candidate=(
            {"number": candidate_number if candidate_number is not None else -1,
             "body": candidate_body}
            if candidate_body is not None else None
        ),
    )

    # GENRE-UNKNOWN (#12158): the canonical folding produced a word that is
    # NOT in the closed enumeration. By construction such a word can never
    # equal the previous genre, so it silently defeats G-VAR-3 adjacency --
    # the signal surfaces it so the coordinator can requalify in the body
    # (what the protocol already asks; it lacked the visibility). The word
    # itself rides along in `candidate_genre_unknown_word`.
    genre_unknown = can_canon is not None and can_canon not in GENRES

    # PREV-LANE-MISMATCH (#13383): the adjacency field contradicts the lane
    # field. Scoped to `target_lane` -- the mis-attributed PR declares THIS
    # lane, so this is the audit that must see it; posing another lane's
    # defect here would misattribute it a second time. Advisory, never
    # blocking: which of the two tags is wrong is a coordinator call
    # (variation-protocol §3, "re-qualifier le tag soi-meme"), not something
    # the organ can decide from the bodies alone.
    prev_mismatches = [
        m for m in prev_lane_mismatches(merged_prs) if m["lane"] == target_lane
    ]

    return {
        "lane": target_lane,
        "tally": tally,
        "runs": runs,
        "signals": {
            "TIER-INFLATION": inflation,
            "GENRE-RUN": bool(long_runs),
            "CAP-EXCEEDED-BY-GENRE": cap_exceeded,
            "GENRE-MISMATCH": genre_mismatch,
            "VEIN-RUN": bool(vein_list),
            "PREV-CHAIN-RUN": bool(chain_list),
            "GENRE-UNKNOWN": genre_unknown,
            "PREV-LANE-MISMATCH": bool(prev_mismatches),
        },
        "long_runs": long_runs,
        "exempt_runs": exempt_runs,
        "vein_runs": vein_list,
        "prev_chain_runs": chain_list,
        "prev_lane_mismatches": prev_mismatches,
        "inferred_genre_from_paths": inferred,
        "candidate_genre_canonical": can_canon,
        "candidate_genre_unknown_word": can_canon if genre_unknown else None,
        # Whether the OPEN candidate is itself a LIGHT-genre grain, i.e. a
        # CONTRIBUTOR to the pattern the three aggregate signals denounce.
        # False when the candidate is CONTENT (genai/lean/qc/notebook-.../)
        # or carries no readable genre -- in both cases it cannot contribute
        # to light_genre / a genre-run / the cap numerator, so an aggregate
        # label posed on it would misattribute a lane-day pattern to a grain
        # that does not carry it (#10341). GENRE-MISMATCH is unaffected: it
        # is the one signal whose subject IS the candidate by construction.
        "candidate_is_light_genre": can_canon in LIGHT_GENRES,
    }
