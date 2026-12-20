#!/usr/bin/env python3
"""DECISION du lint des marqueurs de claim -- module pur (T7 de #26364).

Ce module porte la DECISION du lint des marqueurs de claim : quels
avertissements sont emis, dans quel ORDRE, avec quel TEXTE EXACT. Il ne
tient que des donnees et des regles pures : il ne lit JAMAIS le disque,
n'ouvre aucune connexion, ne consulte aucune horloge et n'ecrit aucun
journal.

L'organe (`scripts/coordination/claim_grammar.py`) garde les EFFETS : il
marche l'arbre suivi (`git ls-files`, local), MESURE le monde -- un glob
est-il mort ? une correction existe-t-elle ? le glob ressemble-t-il a
plusieurs chemins ? -- puis emet sur stderr les lignes decidees ici.

La frontiere est un contrat, pas une intention : elle est verifiee sur
l'ARBRE SYNTAXTIQUE de ce fichier par `scripts/tests/test_claim_lint.py`
(aucun import hors `re`/`typing`, aucun appel d'I/O, aucun import de
l'organe). L'equivalence avec l'organe d'AVANT est prouvee hors depot par
le harnais `/workspace/eq_t7_49/harnais.py` (comparaison au caractere
pres de stdout, stderr, code de sortie et artefacts).
"""
from __future__ import annotations

import re
from typing import Any, Mapping, Protocol, Sequence


class GlobMeasures(Protocol):
    """Les faits MESURES par l'organe sur un glob (le MONDE).

    L'organe mesure ; le module decide. Ce port tient la frontiere : le
    module ne lit aucun fichier, il demande des faits a l'organe.

    Les trois faits sont demandes A LA DEMANDE : l'organe ne calcule une
    correction que si le module la reclame, et le module ne la reclame que
    dans le cas ou le WARN de proximite a sa place.
    """

    def is_dead(self, glob: str) -> bool:
        """Vrai quand le glob ne correspond a AUCUN fichier suivi."""
        ...

    def correction(self, glob: str) -> str | None:
        """Le chemin propose pour un glob mort, ou None quand il n'y en a pas."""
        ...

    def missing_comma_tokens(self, glob: str) -> list[str] | None:
        """Les jetons d'un glob qui ressemble a plusieurs chemins, ou None."""
        ...


# #11755 -- les labels que la flotte utilise pour annoncer son perimetre en
# prose. Le motif est ancre en debut de ligne : un `Path:` cite au milieu
# d'une phrase (la forme « discussion ») ne nourrit PAS l'inference.
_INFERRED_PATH_PATTERNS = (
    re.compile(r"(?im)^\s*Path\s*:\s*([^\n]+?)\s*$"),
    re.compile(r"(?im)^\s*Paths\s*:\s*([^\n]+?)\s*$"),
    re.compile(r"(?im)^\s*Fichier\s*:\s*([^\n]+?)\s*$"),
    re.compile(r"(?im)^\s*Notebook\s*:\s*([^\n]+?)\s*$"),
    # Forme en ligne : `[CLAIMED] lane <...> — Path: GenAI/foo.ipynb`. La
    # ligne du marqueur peut porter l'annonce ; le motif est ancre en debut de
    # ligne mais accepte tout texte devant le label, pour que la decoration
    # du marqueur (`- **[`, `> [`, `## [`) n'annule pas la correspondance.
    re.compile(r"(?im)^\s*.*?Path\s*:\s*([^\n]+?)\s*$"),
)

# #12327 -- un glob qui n'est pas un chemin de depot : prose. La borne de
# longueur (120) et les trois sous-chaines ci-dessous sont les memes que
# celles de l'organe d'AVANT -- la decision ne bouge pas.
_IMPLAUSIBLE_SUBSTRINGS = ("—", "–", "\\,")


def _infer_paths_from_body(body: str | None) -> list[str]:
    """Best-effort extraction d'une clause `paths:` depuis la prose (#11755).

    Une lane qui ecrit `Path : MonIA.AI.Notebooks/...ipynb` dans le CORPS de
    son commentaire a la bonne intention et la mauvaise syntaxe : l'organe ne
    lit que la clause MACHINE, voit None, et promote le claim en epic-wide
    sans rien dire. On cherche un chemin plausible et on le SUGGERE sur
    stderr -- jamais comme un verdict : le claim garde sa semantique
    epic-wide et doit etre reemis avec la clause explicite pour lier son
    perimetre. La mine est un indice, pas une devinette.

    Rend la liste des chemins inf uniques (vide quand aucun label n'apparait).
    L'ordre suit celui du corps : le premier hit est la premiere intention
    annoncee (l'ordre de lecture naturel).
    """
    if not body:
        return []
    seen: set[str] = set()
    out: list[str] = []
    for pat in _INFERRED_PATH_PATTERNS:
        for m in pat.finditer(body):
            raw = m.group(1).strip().rstrip(".,;:")
            if not raw or raw in seen:
                continue
            seen.add(raw)
            out.append(raw)
    return out


def _glob_implausible(glob: str) -> bool:
    """Vrai quand une entree de `paths:` ne peut pas etre un chemin (prose)."""
    if len(glob) > 120:
        return True
    if any(s in glob for s in _IMPLAUSIBLE_SUBSTRINGS):
        return True
    if re.search(r":\s", glob):  # deux-points suivi d'un blanc = prose
        return True
    return False


def _event_is_active_for(legacy: Mapping[str, Any],
                         active: Mapping[str, Any]) -> bool:
    """Vrai quand `active` est le claim vivant qui supersede `legacy`.

    Deux marqueurs de la MEME lane se supersedent quand l'actif a ete pose
    PLUS TARD (created_at ulterieur) OU porte une clause `paths:` (le
    legacy etait epic-wide, l'actif est scope -- la forme scopee est plus
    precise et remplace l'intention legacy). Si l'actif est PLUS ANCIEN que
    le legacy, c'est une anomalie de sequence : c'est le legacy qui voulut
    superseder l'actif, et l'actif est lui-meme du bruit legacy ; l'appelant
    veut alors que le verdict partage remonte.
    """
    if active is None or active is legacy:
        return False
    # Un marqueur scope supersede toujours un marqueur epic-wide de meme lane.
    if active.get("paths") is not None and legacy.get("paths") is None:
        return True
    # Deux marqueurs de meme lane, tous deux epic-wide : le PLUS RECENT gagne.
    legacy_at = legacy.get("created_at")
    active_at = active.get("created_at")
    if legacy_at and active_at and active_at > legacy_at:
        return True
    return False


def plan_claim_lint(
    events: Sequence[Mapping[str, Any]],
    issue_number: int | None,
    measures: GlobMeasures,
    active_claims: dict[str, Any] | None = None,
    others_verdict: dict[str, Any] | None = None,
    my_lane: str | None = None,
) -> list[str]:
    """Les lignes a emettre sur stderr, DANS L'ORDRE.

    Emit WARN/INFO lines for malformed claim markers (#10881). Non-blocking.

    Runs on OPEN and OVERRIDE markers only: a close marker is always a full
    lane-close (its scope is informational, #10419), so an epic-wide release
    is semantically identical to a scoped one -- nothing to warn about. The
    lint only prints to stderr; verdicts are untouched.

    #11755: when an OPEN marker has no `paths:` clause AND its body advertises
    a plausible path via `Path:` / `Paths:` / `Fichier:` / `Notebook:`, the
    WARN echoes the inferred path AND the expected shape. The marker is NOT
    re-classified (legacy semantics preserved -- see #11755 Piste 1 rationale).
    The lane keeps its epic-wide read; the warning is a usability nudge to
    reissue with the explicit clause.

    #12072: distinct from the #11755 nudge, when the event carries the
    structured `scope_declared_off_marker` signal (a line-start `paths?`
    clause on a SEPARATE line of the comment), an explicit WARN names the
    faulty line and the expected marker-line syntax. Fires only on the
    signal -- an intentional epic-wide declaration (no off-marker clause)
    stays silent, so the lint never penalises a deliberate full-lane lock.

    #12327 (verdict qualifier): when `active_claims` and `others_verdict` are
    provided (caller has already reduced), each epic-wide marker is qualified
    by its EFFECTIVE state at the time of the verdict:
    - **superseded** by a later claim of the same lane (the marker exists as
      legacy noise, the active claim supersedes it -- print as hygiene debt,
      not as a blocker);
    - **hors scope declare** when the lane's claim does NOT intersect the
      verdict's `others` set (the claim was epic-wide in form but did not
      actually block the caller -- print as informational, never as `il bloque`);
    - **il bloque** ONLY when the lane IS in `others_verdict` (the claim is
      what the reducer actually kept against the caller).
    Without these args, the lint falls back to the legacy behaviour (every
    epic-wide marker prints `il bloque`), which is the bug #12327 names.

    #28669 (scoped liveness): the SCOPED branch below used to WARN on every
    dead glob of every open/override marker, including markers their lane has
    since superseded or released -- 90 of the 99 dead globs on the recorded
    batch (`scripts/tests/fixtures/claim_grammar/batch.json`, 14 issues) were
    carried by a marker that no longer holds anything. When `active_claims`
    is provided, a dead glob WARNs only when the marker IS its lane's active
    claim; the others are counted and restated as ONE `INFO:` line at the end
    of the function (observability: the organ says what it withheld). Without
    `active_claims` the branch is unchanged, exactly like #12327's fallback.
    A marker with no lane token cannot be proven inactive and keeps its WARN.
    """
    lignes: list[str] = []
    # #28669 -- compteur des globs morts ETENDUS (marqueur non actif). Une
    # bride silencieuse doit se dire : l'organe nomme en une ligne ce qu'il
    # n'a pas signale, sinon la qualification ressemble a une reparation du
    # defaut qu'elle masque.
    silenced_dead_globs: dict[str, int] = {}
    silenced_superseded = 0
    silenced_released = 0
    for ev in events:
        if ev.get("action") not in ("open", "override"):
            continue
        if ev.get("paths") is None:
            # #12072 -- the structured off-marker signal. Fires ONLY when the
            # comment declares a scope somewhere other than the marker line
            # (a `Paths:`/`path:`/`Path :` line in a separate paragraph): the
            # reducer could not read it, so the claim reduced to EPIC-WIDE
            # while the writer believed it scoped. Explicit intent stays
            # legitimate (no signal -> no noise); the claim is NOT re-scoped.
            off_marker = ev.get("scope_declared_off_marker") or []
            if off_marker:
                lignes.append(
                    f"WARN: scope declare hors ligne de marqueur -- cette "
                    f"declaration n'est PAS lue (#12072) : "
                    f"{off_marker[0]!r} (lane {ev.get('lane') or '?'}). "
                    f"La clause paths: doit etre SUR la ligne du marqueur : "
                    f"`[CLAIMED] lane <machine:workspace> -- paths: <g1>, <g2>`."
                )
            inferred = _infer_paths_from_body(ev.get("_body"))
            inferred_str = (
                " ; chemin(s) inféré(s) du body : "
                + ", ".join(inferred)
                if inferred
                else ""
            )
            # #12327 -- qualify the epic-wide lint by the verdict the reducer
            # actually reached. Three buckets (others_verdict may be None when
            # the caller has not yet reduced -- legacy path keeps the old
            # `il bloque` wording for back-compat):
            ev_lane = ev.get("lane") or "?"
            ev_active = active_claims.get(ev_lane) if active_claims else None
            in_others = (others_verdict is not None
                         and ev_lane in others_verdict)
            if (active_claims is not None
                    and ev_active is not None
                    and ev_active is not ev
                    and _event_is_active_for(ev, ev_active)):
                # The marker is shadowed by a later active claim of the SAME
                # lane -- superseded, sans effet. Hygiene debt: the lane should
                # [RELEASED] the old marker, but the organ never blocks on it.
                lignes.append(
                    f"INFO: marqueur {ev.get('marker')} epic-wide SUPERSEDED "
                    f"(lane {ev_lane}) -- un claim actif ulterieur de la "
                    f"meme lane tient le verrou (scope: {ev_active.get('paths') or 'epic-wide'}). "
                    f"Sans effet sur le verdict. Hygiene: "
                    f"`[RELEASED]` l'ancien marqueur (cf. #12327).{inferred_str}"
                )
                continue
            if others_verdict is not None and not in_others and ev_lane != my_lane:
                # Epic-wide form, but the lane did NOT survive the reducer's
                # scope filter: either the lane re-posted a scoped claim, or
                # the caller declared `--paths` and the claim does not
                # intersect. The lint must NOT say `il bloque`.
                lignes.append(
                    f"INFO: marqueur {ev.get('marker')} epic-wide (lane {ev_lane}) "
                    f"-- SANS effet sur #{issue_number} "
                    f"(claim de la lane filtre par scope ou re-poste depuis). "
                    f"Forme attendue : `[CLAIMED] lane <machine:workspace> "
                    f"-- paths: <g1>, <g2>` (cf. #11755).{inferred_str}"
                )
                continue
            # Legacy wording: the marker IS in `others_verdict` (real blocker)
            # OR the caller has not reduced yet (back-compat). Keep the
            # original `il bloque toutes les autres lanes` text.
            lignes.append(
                f"INFO: marqueur {ev.get('marker')} epic-wide (pas de clause paths:) "
                f"-- il bloque toutes les autres lanes sur #{issue_number} "
                f"(lane {ev_lane}).{inferred_str} "
                f"Forme attendue : `[CLAIMED] lane <machine:workspace> "
                f"-- paths: <g1>, <g2>` (cf. #11755)."
            )
            continue
        # #28669 -- la branche SCOPEE n'avait aucune qualification de
        # vivacite : tout evenement open/override portant un glob mort
        # produisait son WARN, y compris un marqueur que sa lane a depuis
        # superseded ou libere. Le WARN ne parle que sur le claim ACTIF de sa
        # lane -- le seul cas ou l'auteur peut encore corriger sa clause, et
        # le seul ou le glob mort decrit un perimetre courant. Mesure sur le
        # lot enregistre (14 issues) : 90 des 99 globs morts portaient un
        # marqueur non actif. Sans `active_claims` (appelant qui n'a pas
        # reduit), la branche garde son comportement d'origine, comme la
        # branche epic-wide de #12327. Un marqueur SANS lane ne peut pas etre
        # prouve non actif : il garde son WARN.
        ev_lane = ev.get("lane") or "?"
        ev_active = (active_claims.get(ev.get("lane"))
                     if (active_claims is not None and ev.get("lane")) else None)
        marker_is_live = (active_claims is None or ev.get("lane") is None
                          or ev_active is ev)
        # #26657 -- les resolutions de scope de l'evenement (calculees par
        # l'appelant), indexees par glob mort.
        resolved_map = {note["glob"]: note
                        for note in (ev.get("scope_resolution") or [])}
        for g in ev.get("paths"):
            if _glob_implausible(g):
                lignes.append(
                    f'WARN: glob suspect (prose avalée ?) : "{g}" '
                    f"(lane {ev.get('lane') or '?'})"
                )
            # #26657 -- un glob RESOLU (PR ouverte, renommage, basename
            # unique) n'est pas un glob sans correspondance : le scope est
            # vivant, et le WARN desornerait une lane dont le perimetre est
            # correct. On le dit, on nomme la resolution.
            resolution = resolved_map.get(g)
            if resolution is not None:
                lignes.append(
                    f'INFO: glob resolu : "{g}" -> '
                    f'{", ".join(resolution["resolved_to"])} '
                    f'(lane {ev.get("lane") or "?"}, {resolution["how"]}) -- '
                    f"l'organe resout ce perimetre ; le WARN porte sur le "
                    f"glob DECLARE, qui ne matche toujours rien (#26657)."
                )
            if measures.is_dead(g):
                if not marker_is_live:
                    # #28669 -- marqueur superseded ou libere : le glob mort
                    # ne decrit plus aucun perimetre courant. On compte pour
                    # le dire en une ligne a la fin, on ne WARN pas.
                    silenced_dead_globs[ev_lane] = (
                        silenced_dead_globs.get(ev_lane, 0) + 1)
                    if ev_active is None:
                        silenced_released += 1
                    else:
                        silenced_superseded += 1
                    continue
                lignes.append(
                    f'WARN: glob sans correspondance : "{g}" '
                    f"(lane {ev.get('lane') or '?'})"
                )
                # #13129 motif B -- missing comma between paths. Fires when
                # the glob contains whitespace AND >=2 tokens each look path-
                # shaped. The classic typo is `paths: a.py b.py` which the
                # parser treats as a single glob that matches nothing.
                pathlike_tokens = measures.missing_comma_tokens(g)
                if pathlike_tokens:
                    candidates = ", ".join(repr(t) for t in pathlike_tokens)
                    lignes.append(
                        f'WARN: glob ressemble a plusieurs chemins separes '
                        f"par ESPACE au lieu d'une virgule : {candidates}. "
                        f"Le parser n'a vu qu'un seul glob (motif B, #13129)."
                    )
                # #13129 motif A/C -- proximity suggestion. When the basename
                # of the dead glob exists UNIQUE elsewhere in the tree,
                # suggest the real path. Best-effort, non-blocking.
                elif (suggestion := measures.correction(g)) is not None:
                    lignes.append(
                        f"WARN: glob sans correspondance : \"{g}\" -- "
                        f"did you mean {suggestion!r} ? (basename unique, "
                        f"#13129 motif A/C)"
                    )
    # #28669 -- restitution de la bride. Le WARN ne parle plus sur un
    # marqueur non actif, mais l'organe ne se tait pas : il dit combien de
    # globs morts il a etendus, sur quelles lanes, et pourquoi. Un lecteur
    # qui voit disparaitre 90 WARN doit pouvoir verifier que rien n'est
    # cache ; un marqueur superseded reste une dette d'hygiene
    # (`[RELEASED]` l'ancien), pas une alerte de perimetre.
    if silenced_dead_globs:
        total_silenced = sum(silenced_dead_globs.values())
        detail = ", ".join(
            f"{lane}: {n}" for lane, n in sorted(silenced_dead_globs.items())
        )
        lignes.append(
            f"INFO: {total_silenced} glob(s) mort(s) porte(s) par des "
            f"marqueurs NON ACTIFS, non signale(s) "
            f"({silenced_superseded} superseded, {silenced_released} sans "
            f"claim actif) -- le WARN ne parle que sur le claim actif de sa "
            f"lane (#28669). Par lane : {detail}."
        )
    return lignes
