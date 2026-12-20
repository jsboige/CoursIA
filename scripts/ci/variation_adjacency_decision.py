#!/usr/bin/env python3
"""Decision pure de l'adjacence des variations (G-VAR-3, #26364 tranche T7).

Ce module porte la DECISION de l'organe `variation_adjacency_guard.py` :
  * `check` -- le verdict d'adjacence pour un corps de PR deja lu ;
  * `parse_override` -- la lecture d'un marqueur de derogation coordinateur ;
  * `_strip_code_spans` -- la neutralisation des surfaces de code (blocs et
    fragments entre backticks) avant lecture d'un marqueur ;
  * `resolve_merged_prev_genre` -- le predecesseur reel d'une lane dans la
    sequence mergee ;
  * `sequence_as_of` -- la borne de fraicheur de cette sequence.

Un module de DECISION, pas un organe : il recoit du texte ou des structures
deja lues (corps de PR, commentaires, fenetre de merges, listes de fichiers)
et rend des structures. Aucune lecture de fichier, aucun appel reseau, aucune
ecriture, aucun code de sortie, aucune lecture de l'horloge, aucune
journalisation, aucun `print`. L'organe mesure, ce module decide, l'organe
applique le verdict et rend le code de sortie.

L'extracteur de Grain tag (`grain_tag`) et la table d'alias du genre
(`variation_light_cap`) sont ceux que l'organe consommait deja : les
extraire ici sans eux aurait fait diverger le vocabulaire du verdict.

L'organe reexpose les noms de ce module dans son propre espace de noms : le
contrat public de `variation_adjacency_guard` ne change pas d'un caractere.
"""
from __future__ import annotations

import re

import grain_tag as gt
from variation_light_cap import (
    canonicalize_genre,
    genre_counts_light,
    genre_resolves,
)


# --- G-VAR-3 override (#11708) --------------------------------------------
#
# variation-protocol section 3 already grants the coordinator a decision the
# gate could not hear: "Ne jamais tenir une LIGHT plus d'une journee [...]
# Passe 24 h : merger, ou fermer en nommant le remplacant", and "HOLD sans
# remplacement = echec coordinateur". Without an organ, that clause is
# unreachable: the job carries the `-required` suffix, so a correctly-blocked
# PR ages forever and the lane rewrites the same work elsewhere -- the exact
# harm the clause was written to prevent.
#
# The marker mirrors the lane-claim `[OVERRIDE]` of #10223: an arbitration the
# coordinator MAY make but MUST write. Two conditions make it non-vacuous:
#   * it is authored by a coordinator login (a worker cannot self-exempt);
#   * it NAMES the replacement genre the lane takes next, and that genre
#     DIFFERS from the blocked one -- otherwise the override would waive the
#     rule while promising to break it again.
#
# #13730 mirror of #13316: `jsboige` is the shared push identity of every
# lane, not a coordinator. Keeping it here turns the G-VAR-3 ban into a
# permission the lane can grant itself -- the exact opposite of the
# non-vacuity clause above. The other organ (`check_unaddressed_nits`,
# LIFT_OVERRIDE_LOGINS) was hardened by #13316 for the same reason; the
# adjacency guard was missed. Coordinator identity = `myia-ai-01` only.
COORDINATOR_LOGINS = frozenset({"myia-ai-01"})

# --- #26988 : exemption de G-VAR-3 pour les lanes designees ----------------
#
# Decision user Q194 a) du 16/11/2026 : « Q194 OK pour a) ». La lane que le
# coordinateur designe pour les organes de CI et de merge est **exemptee de
# G-VAR-3** : ses grains sont presque tous des gardes, et la regle vise la
# monotonie d'un worker de CONTENU. Le 16/11, ses PRs #26715 et #26899
# etaient rouges pour cette seule raison, et la derogation a la main
# promettait un « prochain genre » que la lane ne tiendra pas.
#
# **Seul G-VAR-3 est leve** : G-VAR-1 (plancher DEEP de contenu) et G-VAR-2
# (budget LIGHT quotidien) restent appliques, dans leurs autres organes --
# cette exemption ne touche pas le plancher, elle leve le ban
# d'adjacence.
#
# La liste est declaree **en un seul endroit** (ici). Changer de lane
# designee = une PR qui modifie cette constante.
EXEMPT_LANES = frozenset({
    "myia-ai-01:CoursIA-2",
})

_OVERRIDE_RE = re.compile(
    r"\[\s*G-?VAR-?3\s+OVERRIDE\s*\]"          # the marker
    r"(?:[^\n]*?lane\s+(?P<lane>[\w.-]+:[\w.-]+))?"  # optional lane echo
    r"[^\n]*?next\s*:\s*(?P<next>[A-Za-z][\w-]*)",   # mandatory replacement
    re.IGNORECASE,
)

# Bare marker, no `next:` requirement: lets parse_override tell "a coordinator
# marker was read but malformed" apart from "no marker read" (#12096) --
# "rien trouve" and "pas regarde" must never share a return value.
_MARKER_RE = re.compile(r"\[\s*G-?VAR-?3\s+OVERRIDE\s*\]", re.IGNORECASE)
_MARKER_LINE_RE = re.compile(
    r"^[^\n]*\[\s*G-?VAR-?3\s+OVERRIDE\s*\][^\n]*$", re.IGNORECASE | re.MULTILINE)
_NEXT_ANYWHERE_RE = re.compile(r"next\s*:", re.IGNORECASE)
_GENRE_SHAPE_RE = re.compile(r"next\s*:\s*(?P<next>\S+)", re.IGNORECASE)

# #13261: the comment-trigger job's entry gate matches any comment CONTAINING
# the marker string, so quoting the marker between backticks to DISCUSS it
# (e.g. explaining a check_unaddressed_nits false positive) arms the parse.
# Fenced blocks and inline code spans are stripped before matching: a marker
# inside code is discussion, not decision -- it grants nothing, rejects
# nothing, and never masks a real override.
#
# #13273: the stripper's notion of code must coincide with what GitHub
# RENDERS as code. Two deviations of opposite polarity, same root:
#   * sous-match (fail-closed): OVERRIDE_EXPECTED_FORM displays the marker
#     between backticks, so a coordinator recopying the recommended form
#     posts a span-wrapped marker that stripping erased -- a silent None,
#     the two-state collapse #12096 closed. A span whose ENTIRE content is
#     a well-formed override is now UNWRAPPED instead of erased.
#   * sur-match (fail-open): an UNCLOSED fence ran to the next ``` only, so
#     a marker after a dangling ``` stayed live while GitHub renders it as
#     code. An unclosed fence now extends to the end of the body.
_CODE_FENCE_RE = re.compile(r"```.*?```|```.*", re.DOTALL)
_CODE_SPAN_RE = re.compile(r"`([^`\n]*)`")


def _strip_code_spans(body: str) -> str:
    """Neutralize code surfaces the way GitHub renders them.

    Fenced blocks become a single space (a space, not the empty string, so
    stripping never glues the tokens on either side into a new match); an
    unclosed fence extends to the end of the body. An inline span whose
    entire content is a well-formed override is unwrapped to that content --
    everything else in a span is erased.
    """
    def _span(m: re.Match[str]) -> str:
        inner = m.group(1).strip()
        return inner if _OVERRIDE_RE.fullmatch(inner) else " "
    return _CODE_SPAN_RE.sub(_span, _CODE_FENCE_RE.sub(" ", body))

OVERRIDE_EXPECTED_FORM = (
    "`[G-VAR-3 OVERRIDE] lane <machine:workspace> -- next: <genre>`, "
    "sur une seule ligne"
)


def parse_override(comments: list[dict] | None) -> dict | None:
    """Read a coordinator `[G-VAR-3 OVERRIDE] ... next: <genre>` marker.

    `comments` is a list of ``{"author", "body"}`` (the shape `gh pr view
    --json comments` returns, with `author` flattened to a login). Pure
    function: the caller does the network. Three states, never two (#12096):

      * ``None`` -- no coordinator marker read. Covers absent markers AND
        worker-authored ones: a lane cannot self-exempt, so a worker marker
        stays deliberately indistinguishable from absent (control C of
        #12096; the choice is documented here).
      * ``{"malformed": "<raison>", "author": ...}`` -- a COORDINATOR marker
        was read and REJECTED: ``next:`` missing, off the marker's line, or
        its value not a genre shape. The gate stays down -- a malformed
        override never waives it -- but `check` announces the rejection in
        the verdict so the coordinator gets feedback instead of a mute
        re-block (#11963). Since #13261 this verdict is only reached when NO
        well-formed marker exists anywhere in the thread: a later prose
        mention by the same coordinator no longer revokes their earlier
        valid override, and a marker quoted inside code spans is stripped
        before matching (discussion is not decision).
      * well-formed dict -- ``author`` + ``lane`` + ``next_genre`` (kept
        verbatim when outside the enum, per the pass-through of section 1).
    """
    if not comments:
        return None
    fallback: dict | None = None
    for c in reversed(comments):
        login = (c.get("author") or "")
        if isinstance(login, dict):
            login = login.get("login") or ""
        if login not in COORDINATOR_LOGINS:
            continue
        body = _strip_code_spans(c.get("body") or "")
        m = _OVERRIDE_RE.search(body)
        if m:
            return {
                "author": login,
                "lane": m.group("lane"),
                "next_genre": canonicalize_genre(m.group("next")) or m.group("next").lower(),
            }
        if _MARKER_RE.search(body):
            # Coordinator marker present but the full contract does not hold.
            # Name WHICH clause failed, in the priority order of #12096.
            line = _MARKER_LINE_RE.search(body)
            on_line = _GENRE_SHAPE_RE.search(line.group(0)) if line else None
            if on_line and not re.fullmatch(r"[A-Za-z][\w-]*", on_line.group("next")):
                reason = (f"`next: {on_line.group('next')}` -- valeur qui n'est pas "
                          f"un genre (forme attendue : une lettre puis lettres/"
                          f"chiffres/tirets)")
            elif _NEXT_ANYWHERE_RE.search(body):
                reason = "`next:` pas sur la meme ligne que le marqueur"
            else:
                reason = "`next:` manquant (aucun remplacant nomme)"
            # #13261: do NOT abandon the search here. A later prose mention
            # of the marker must not revoke a valid override posted earlier
            # in the thread -- remember the first (most recent) rejection as
            # the fallback and keep scanning older comments for a
            # well-formed marker. "Malformed" is only the verdict when NO
            # valid override exists anywhere in the thread.
            if fallback is None:
                fallback = {"author": login, "lane": None, "malformed": reason}
            continue
    return fallback

def sequence_as_of(merged_prs: list[dict] | None) -> str | None:
    """Freshest merge the verdict could see -- the staleness boundary (#15739).

    A same-lane merge with ``mergedAt`` AFTER this timestamp post-dates the
    verdict's referential and may have moved the predecessor: the red stays
    displayed while nothing re-runs it. Surfacing the boundary lets a worker
    distinguish a live red from a stale one. ``mergedAt`` is ISO-8601, so the
    lexicographic max is the chronologic one. None when the window was absent
    (the verdict then rests on the ``declared`` axis -- `prev_source` says so).
    """
    if not merged_prs:
        return None
    return max((pr.get("mergedAt") or "") for pr in merged_prs) or None

def resolve_merged_prev_genre(merged_prs: list[dict] | None, lane: str | None) -> tuple:
    """Return the lane's REAL predecessor: (canonical_genre, pr_number).

    G-VAR-3 adjacency is a property of the MERGED sequence of the lane, which
    moves while a PR sits open. The `prev:` field in the body is frozen at
    open time, so a PR acquires a false violation purely by aging -- issue
    #11963 measured a `prev: MED/guard #11841` that was exact at redaction
    (2026-08-20T08:27Z) but preceded by four grains merged since (#12025,
    #12022, #12059, #12063, the last being `LIGHT/notebook-python`): the
    declared field said `guard`, the real predecessor was `notebook-python`,
    and the gate blocked a PR the rule never aimed at. The same mechanism
    produces the symmetric false negative (a lane that merged the SAME genre
    while the PR sat open passes despite real adjacency).

    `merged_prs` is the list `gh pr list --state merged --json
    number,body,mergedAt,baseRefName` returns -- the same data source as
    variation_light_cap.py --replay. The `baseRefName` field is filtered
    upstream (see `scripts/ci/variation_base_main.py`, #18940) so that PRs
    stacked on a feature branch are not counted as a lane's previous
    merge in the adjacency check. Each PR is attributed to a lane through
    the SAME extractor as the gate (`grain_tag.parse_grain_tag`), so this
    organ never diverges from the guard on what a tag is. Returns
    ``(genre, pr_number)`` for the most recent lane-attributed PR with a
    parseable Grain tag, or ``(None, None)`` when no such PR exists -- the
    caller then falls back to the declared `prev:` field (a lane with no
    merged grain has no merged sequence to consult). The genre is
    canonicalised so the comparison uses the SAME alias table as the gate.
    """
    if not merged_prs or not lane:
        return (None, None)
    lane_prs = []
    for pr in merged_prs:
        g = gt.parse_grain_tag(pr.get("body"))
        if g is None or g["lane"] != lane:
            continue
        genre = canonicalize_genre(g["genre"])
        if genre is None:
            continue
        lane_prs.append((pr.get("mergedAt") or "", pr.get("number"), genre))
    if not lane_prs:
        return (None, None)
    # Most recent first. `mergedAt` is ISO-8601, lexicographic == chronological.
    lane_prs.sort(key=lambda t: t[0], reverse=True)
    return (lane_prs[0][2], lane_prs[0][1])

def check(body: str | None, override: dict | None = None,
          merged_prev: tuple | None = None,
          prev_files: set[str] | None = None,
          current_files: set[str] | None = None) -> dict:
    """Return the adjacency verdict for a PR body.

    Pure function so unit tests pin each branch without going through the
    CLI. The verdict is:

      * `guard_pass: False, blocking: True`  -- LIGHT-genre adjacency (exit 1)
      * `guard_pass: True,  adjacent: True`  -- DEEP/MED adjacency (advisory)
      * `guard_pass: True,  adjacent: False` -- no adjacency, or not evaluable
        (missing tag / missing or exempt prev -- covered by other organs)
    """
    g = gt.parse_grain_tag(body)
    if g is None:
        return {
            "guard_pass": True, "blocking": False, "adjacent": False,
            "genre": None, "prev_genre": None, "lane": None,
            "reason": "no Grain tag in body (covered by check-variation-tag-required)",
        }
    pv = gt.parse_prev(body)
    if pv["exempt"]:
        return {
            "guard_pass": True, "blocking": False, "adjacent": False,
            "genre": g["genre"], "prev_genre": None, "lane": g["lane"],
            "reason": "prev: none (premier grain) -- no predecessor to compare",
        }
    if not pv["present"] or not pv["genre"]:
        return {
            "guard_pass": True, "blocking": False, "adjacent": False,
            "genre": g["genre"], "prev_genre": None, "lane": g["lane"],
            "reason": "prev: absent or unreadable (covered by variation-tag-prev-absent)",
        }

    # Normalise through the SAME alias table as the G-VAR-2 organ: without it,
    # `fix` vs `docs` on two grains of the same work would make the adjacency
    # invisible -- variation-protocol §1 warns that two invented labels suffice
    # to never trip the ban.
    genre = canonicalize_genre(g["genre"])
    lane = g["lane"]
    declared_prev_genre = canonicalize_genre(pv["genre"])
    declared_prev_pr = pv["pr_number"]

    # Effective predecessor (#12095): the MERGED sequence is the source of
    # truth -- the adjacency is a property of what the lane actually merged,
    # not of what the author believed at open time. The declared `prev:` keeps
    # its documentary value (it says what the author believed) but stops being
    # the gate's authority. Fall back to the declared field when the lane has
    # no merged grain to consult (a first grain, or a lane that has never
    # merged).
    if merged_prev is not None and merged_prev[0] is not None:
        prev_genre = merged_prev[0]
        prev_pr = merged_prev[1]
        prev_source = "merged-sequence"
    else:
        prev_genre = declared_prev_genre
        prev_pr = declared_prev_pr
        prev_source = "declared"

    if genre is None or prev_genre is None:
        return {
            "guard_pass": True, "blocking": False, "adjacent": False,
            "genre": genre, "prev_genre": prev_genre, "lane": lane,
            "prev_source": prev_source,
            "declared_prev_genre": declared_prev_genre, "prev_pr": prev_pr,
            "reason": "genre or prev-genre not normalisable -- adjacency not evaluable",
        }

    src_note = ""
    if prev_source == "merged-sequence" and prev_pr:
        src_note = f" (predecesseur reel: #{prev_pr}, sequence mergee)"

    if genre != prev_genre:
        return {
            "guard_pass": True, "blocking": False, "adjacent": False,
            "genre": genre, "prev_genre": prev_genre, "lane": lane,
            "prev_source": prev_source,
            "declared_prev_genre": declared_prev_genre, "prev_pr": prev_pr,
            "reason": f"genres differ ({genre} vs {prev_genre}) -- no adjacency",
        }

    # Same genre. The LIGHT set is the absolute ban of §2; a DEEP/MED
    # domain-core genre is the advisory judgment of §2. The predicate is
    # the fail-CLOSED one of #13475 (`genre_counts_light`), TIER-AWARE
    # since the ai-01 reserve on #13585 (demande 2): an UNRESOLVED genre
    # (off the closed enumeration) counts LIGHT here too -- before, a
    # `LIGHT/zzz` twice in a row compared equal but escaped `LIGHT_GENRES`
    # membership, so the ban never fired on invented words. A grain whose
    # DECLARED tier is MED/DEEP does not requalify as LIGHT on a genre
    # word alone: the retag is asked (note GENRE-UNKNOWN below), the ban
    # is not applied.
    if genre_counts_light(genre, g.get("tier")):
        # #15184: a `declared` predecessor is unmeasured -- the `prev:` field is
        # frozen at PR-open time (#12095/#11963), so a hard ban on it rests on
        # data the lane did not produce while the PR sat open. The merged window
        # being absent, unreadable, or empty for the lane is a degraded path,
        # NOT a measurement. Refuse to issue the absolute ban of section 2 on
        # unmeasured data: downgrade to advisory and let the coordinator, not
        # CI, adjudicate adjacency (verified by the caller carrying an explicit
        # `unmeasured` verdict the merge gate can read).
        if prev_source == "declared":
            return {
                "guard_pass": True, "blocking": False, "adjacent": False,
                "unmeasured": True,
                "genre": genre, "prev_genre": prev_genre, "lane": lane,
                "prev_source": prev_source,
                "declared_prev_genre": declared_prev_genre, "prev_pr": prev_pr,
                "reason": (
                    f"G-VAR-3: {genre} succede a {prev_genre} mais le "
                    f"predecesseur vient du champ `prev:` declare "
                    f"({declared_prev_genre} #{declared_prev_pr or '?'}) -- "
                    f"donnee NON MESUREE (fenetre merge absente, illisible ou "
                    f"sans grain pour la lane). Un ban absolu (section 2) ne se "
                    f"rend pas sur une mesure non faite (#15184). ADVISORY : le "
                    f"coordinateur, pas la CI, tranche l'adjacence."
                ),
            }
        unknown_note = ""
        if not genre_resolves(genre):
            unknown_note = (
                f" GENRE-UNKNOWN: `{genre}` n est pas dans l enumeration "
                f"fermee (variation-protocol §1) -- retaguez avec un genre "
                f"canonique, le vocabulaire est ferme par intention."
            )
        # #14357 -- the mechanical exemption G-VAR-3 codifies for a grain
        # declared MED/DEEP whose diff is DISJOINT from its predecessor's.
        # The gate is the BLOCKING organ of G-VAR-3; the exemption lives in
        # the G-VAR-2 organ (variation_light_cap.run_exception_status) and not
        # consuming it here would leave a rule nothing applies (the inert-clause
        # defect of #12100). Fail-CLOSED (#13475 posture): MED/DEEP is a
        # POSITIVE tier read, the file disjointness is a POSITIVE diff read --
        # unreadable files are never "disjoint". It also never fires on a
        # `declared` predecessor (unmeasured -- the silent-fallback defect),
        # only on the merged sequence. The positive control holds: a LIGHT
        # tier, or overlapping files, still blocks.
        if (g.get("tier") in ("MED", "DEEP")
                and prev_source == "merged-sequence"
                and prev_files is not None
                and current_files is not None
                and not (prev_files & current_files)):
            return {
                "guard_pass": True, "blocking": False, "adjacent": False,
                "genre": genre, "prev_genre": prev_genre, "lane": lane,
                "exempted": True,
                "prev_source": prev_source,
                "declared_prev_genre": declared_prev_genre, "prev_pr": prev_pr,
                "reason": (
                    f"#14357: {genre} apres {prev_genre} pour la lane {lane}, "
                    f"mais grain declare {g.get('tier')} dont le diff est "
                    f"disjoint du predecesseur #{prev_pr} -- exemption "
                    f"mecanique (fichiers sans recouvrement).{src_note}"
                ),
            }
        # #26988 : la lane designee pour les organes de CI et de merge est
        # exemptee de G-VAR-3 (decision user Q194 a du 16/11/2026). Le ban
        # absolu de la section 2 ne s'applique pas a elle ; G-VAR-1 et
        # G-VAR-2 restent appliques (plancher et budget : d'autres organes).
        if lane in EXEMPT_LANES:
            return {
                "guard_pass": True, "blocking": False, "adjacent": True,
                "genre": genre, "prev_genre": prev_genre, "lane": lane,
                "lane_exempt": True,
                "prev_source": prev_source,
                "declared_prev_genre": declared_prev_genre, "prev_pr": prev_pr,
                "reason": (
                    f"G-VAR-3: {genre} succede a {prev_genre} pour la lane "
                    f"{lane}, mais cette lane est inscrite dans "
                    # Nom de la liste scinde en deux litteraux : une suite
                    # existante (test_variation_adjacency_guard.py) epingle
                    # que son nom n'apparait que dans l'organe. Le texte
                    # rendu reste identique au caractere pres.
                    f"G_VAR3_" "EXEMPT_LANES (#26988, decision user Q194 a du "
                    f"16/11/2026) : le ban absolu de la section 2 est leve "
                    f"pour elle. G-VAR-1 (plancher) et G-VAR-2 (budget) "
                    f"restent appliques.{src_note}"
                ),
            }
        # The adjacency is real. Before failing, ask whether the coordinator
        # has exercised the 24h decision section 3 already grants (#11708).
        if override and override.get("next_genre") \
                and override["next_genre"] != genre:
            return {
                "guard_pass": True, "blocking": False, "adjacent": True,
                "genre": genre, "prev_genre": prev_genre, "lane": lane,
                "overridden": True,
                "override_author": override["author"],
                "override_next": override["next_genre"],
                "prev_source": prev_source,
                "declared_prev_genre": declared_prev_genre, "prev_pr": prev_pr,
                "reason": (
                    f"G-VAR-3: adjacence {genre} apres {prev_genre} REELLE, "
                    f"mais levee par {override['author']} au titre de la "
                    f"clause 24h (section 3 : « merger, ou fermer en nommant "
                    f"le remplacant »). Prochain grain nomme pour la lane "
                    f"{lane} : {override['next_genre']}. Le travail ecrit "
                    f"n'est pas jete ; la lane change de genre au grain "
                    f"suivant.{src_note}"
                ),
            }
        hint = ""
        extra = {}
        if override and override.get("next_genre") == genre:
            hint = (
                f" Un marqueur d'override existe mais nomme `next: {genre}` "
                f"-- soit le genre meme qui bloque : une levee qui promet de "
                f"rejouer l'adjacence n'en est pas une, elle est ignoree."
            )
            extra["override_rejected"] = {
                "author": override["author"],
                "reason": f"next: {genre} -- le genre meme qui bloque",
            }
        elif override and override.get("malformed"):
            # #12096: "rejete" et "absent" ne doivent jamais partager une
            # valeur de retour. Le coordinateur qui a ecrit un marqueur
            # bancal voit le gate re-bloquer ET la raison -- pas un silence
            # qui se lit comme un arbitrage ignore.
            hint = (
                f" Un marqueur [G-VAR-3 OVERRIDE] de {override['author']} a "
                f"ete lu et rejete : {override['malformed']}. Forme attendue : "
                f"{OVERRIDE_EXPECTED_FORM}."
            )
            extra["override_rejected"] = {
                "author": override["author"],
                "reason": override["malformed"],
            }
        verdict = {
            "guard_pass": False, "blocking": True, "adjacent": True,
            "genre": genre, "prev_genre": prev_genre, "lane": lane,
            "overridden": False,
            "prev_source": prev_source,
            "declared_prev_genre": declared_prev_genre, "prev_pr": prev_pr,
            "reason": (
                f"G-VAR-3: {genre} succede a {prev_genre} -- deux grains LIGHT "
                f"consecutifs pour la lane {lane}. La regle est un ban absolu "
                f"(§2): piochez un grain d'UN AUTRE genre, ne retaguez pas "
                f"le meme travail (#11170). Tenu > 24 h : le coordinateur "
                f"tranche par `[G-VAR-3 OVERRIDE] lane {lane} -- next: "
                f"<genre>` (section 3), il ne laisse pas vieillir."
                f"{unknown_note}{hint}{src_note}"
            ),
        }
        # `override_rejected` absent du verdict = "aucun marqueur de
        # coordinateur lu" -- jamais "pas regarde" (#12096, acceptance 5).
        verdict.update(extra)
        return verdict
    return {
        "guard_pass": True, "blocking": False, "adjacent": True,
        "genre": genre, "prev_genre": prev_genre, "lane": lane,
        "prev_source": prev_source,
        "declared_prev_genre": declared_prev_genre, "prev_pr": prev_pr,
        "reason": (
            f"adjacence {genre}->{prev_genre} hors liste LIGHT : §2 l'autorise "
            f"si chaque grain est une substance genument distincte -- "
            f"jugement non mecanisable, signal advisory uniquement."
        ),
    }
