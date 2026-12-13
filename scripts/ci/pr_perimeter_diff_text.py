#!/usr/bin/env python3
"""Le TEXTE DU DIFF de l'organe de perimetre (#26364, tranche T7).

`scripts/check_pr_perimeter.py` parle au reseau (les lectures `gh`) et au
journal (stdout, stderr). Sa lecture du diff unifie y melangeait ce qui se
LIT (les appels `gh pr diff`, les transports de repli) et ce qui se DECIDE
(ce que vaut la lecture : le texte rendu, l'avertissement de degradation,
la non-mesure, le fail-closed).

Ce module ne parle a PERSONNE : il calcule une DECISION a partir de
lectures deja faites et rend le texte que l'organe journalise ensuite.

Ce qui est decide ici
---------------------
* le TEXTE du diff quand la lecture reussit : il est rendu tel quel, octet
  pour octet ;
* les TROIS degradations de la famille -- plafond du NOMBRE de fichiers
  (#14911), plafond de TAILLE (#25085), refus de CALCULER le diff
  (#28874) : chacune rend un diff VIDE et un avertissement qui dit ce qui
  n'a pas ete vu. La detection des baseline-moves est CONSULTATIVE, le
  perimetre se lit par la liste paginee des fichiers, sans ce plafond ;
* le REFUS D'IMPRESSION (#22341) : `gh pr diff` refuse de printer un diff
  porteur de sequences d'echappement, alors que le diff se lit tres bien
  par un transport SANS rendu -- l'organe y essaie, dans l'ordre ;
* la DOCTRINE du downgrade transient : un budget d'API epuise rend le
  verdict UNKNOWN et la sortie 0, tout AUTRE echec reste fail-closed
  (sortie 2). Un garde qui degrade sur « quelque chose a echoue » est
  indiscernable d'un garde desarme ;
* l'ORDRE des transports sans rendu, et la forme de la ligne d'erreur de
  chacun d'eux.

Ce qui reste dans l'organe
--------------------------
La RECUPERATION (les appels `gh`) et les EFFETS (le journal, les codes de
sortie) : l'organe mesure, applique et imprime. `check_pr_perimeter`
reste le seul point d'entree, le seul a parler au reseau et au journal.

Le contrat
----------
Aucune semantique nouvelle : les memes entrees rendent la MEME sortie, au
caractere pres. Le module est PUR -- ni reseau, ni disque, ni horloge, ni
journal (un test le verifie sur l'ARBRE SYNTAXTIQUE du module) -- et se
teste en isolation (`scripts/tests/test_pr_perimeter_diff_text.py`).

Un organe propose, il ne fait pas autorite : ce module ne rend AUCUN code
de sortie et AUCUN verdict de PR. `check_pr_perimeter` reste le seul point
d'entree, et le seul a parler au reseau et au journal.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from typing import Optional, Sequence


# --- le vocabulaire de la lecture ------------------------------------------

# Signatures of a TRANSIENT, positively recognised `gh` transport failure.
#
# The budget is shared by account, so a fleet burst exhausts it for every
# caller at once (measured 2026-09-21: four `perimeter review guard` runs on
# four distinct heads in three hours, all refused). `#17229` measured the
# `user ID` spelling and the `installation` one, this file's runs the
# `site ID installation` one -- one regex covers the three.
#
# NARROW ON PURPOSE. Only a recognised signature downgrades; any other `gh`
# failure stays fail-closed (exit 2). A guard that downgrades on "something
# went wrong" is indistinguishable from a disarmed guard.
_TRANSIENT_GH_SIGNATURES = (
    re.compile(r"API rate limit (?:already )?exceeded", re.IGNORECASE),
)


# Signature of a `gh` RENDERING refusal -- NOT a transport failure.
#
# Newer `gh` refuses to PRINT a diff whose payload carries terminal escape
# sequences ("the diff contains terminal escape sequences; pass
# --allow-escape-sequences to output it anyway"). One committed artefact
# carrying ANSI colour codes is enough to trigger it -- measured 2026-10-29
# on #22341: 11 ESC bytes in the diff, all of them from a captured CI log
# (`scripts/results/3d_enveloppe_8go/traces/3d02-enveloppe.log`, a raw
# papermill trace kept as evidence).
#
# The refusal is a limit of the RENDERER: the diff exists, GitHub computes
# it, and the very same bytes are readable over a transport that has no
# renderer. Treating that refusal like an unreadable PR made the guard
# answer "PERIMETRE NON MESURABLE" on a PR whose perimeter it could read
# perfectly well -- an UNKNOWN verdict produced by a PRINTING limit.
#
# NARROW ON PURPOSE, like the transient signatures above: only this
# recognised signature opens a fallback transport. Every other `gh pr diff`
# failure stays fail-closed (exit 2).
_ESCAPE_SEQUENCE_GH_SIGNATURE = re.compile(
    r"contains terminal escape sequences", re.IGNORECASE
)


# Signature of a `gh pr diff` SIZE refusal -- the sibling of the 300-FILE cap
# handled in the file-count branch (#14911), on the SIZE axis.
#
# GitHub refuses to COMPUTE a diff that exceeds its size budget and answers
# `HTTP 406: PullRequest.diff too_large` -- measured 2026-11-07 on #24992, whose
# full patch was 20 988 lines, over the 20 000-line budget of the REST diff.
#
# The two caps were treated ASYMMETRICALLY: the file-count cap returned an
# empty diff + a warning (the guard continued), the size cap fell through to
# `sys.exit(2)` ("PERIMETRE NON MESURABLE") -- so the guard LOST a measurement
# it could make by another route. The blocking perimeter checks read the
# paginated `/pulls/<pr>/files` list, which carries no size cap; the unified
# diff only serves baseline-move detection, which is ADVISORY (it never blocks
# in `--scan-thread`, the CI wiring). Losing it costs the reader one line of
# context, not a verdict.
#
# NARROW ON PURPOSE, like its siblings: only these recognised signatures
# degrade to an empty diff. Every other `gh pr diff` failure stays
# fail-closed (exit 2).
_DIFF_SIZE_CAP_SIGNATURES = (
    "too_large",
    "diff too large",
    "diff is too large",
    "exceeded the maximum diff size",
)


# Signature of a `gh pr diff` COMPUTATION refusal -- the third member of the
# family, after the 300-FILE cap (#14911) and the SIZE cap (#25085).
#
# GitHub declines to COMPUTE the diff at all and answers
# `HTTP 422: Server Error: Sorry, this diff is taking too long to generate`,
# with `PullRequest.diff not_available` in the payload -- measured 2026-11-27
# on #28393 (97 files, 30 audio notebooks renamed, base64 outputs sitting on
# single lines of 850 KB to 3.84 MB; blobs up to 23.5 MB). The SAME command
# surfaces under a second spelling on a runner (`stream error: stream ID 3;\n
# CANCEL; received from peer`): three attempts, two heads, same refusal, so a
# mere re-run does not lift it.
#
# The refusal says nothing about the PERIMETER: `GET /pulls/N/files` returned
# all 97 files in 0.9 s while the diff was still refused. The blocking
# perimeter checks read that paginated list; the unified diff only serves the
# baseline-move detection, which is ADVISORY in `--scan-thread` (the CI
# wiring). So the guard degrades exactly like its two siblings instead of
# answering "PERIMETRE NON MESURABLE" on a PR whose perimeter it reads
# perfectly well.
#
# The TRANSPORT spelling is deliberately NOT recognised: `stream error ...\n
# CANCEL; received from peer` names the stream that closed, not the failure
# that closed it -- it can carry this refusal or another one, and recognising
# it would widen the net past what was measured.
_DIFF_TIME_CAP_SIGNATURES = (
    "is taking too long to generate",
    "PullRequest.diff not_available",
)


# --- la forme des messages --------------------------------------------------

# Les avertissements de degradation : chacun dit CE QUI n'a pas ete vu (les
# baseline-moves, qui sont consultatives) et PAR OU le perimetre se lit
# encore (la liste paginee des fichiers, sans plafond). Un avertissement qui
# laisserait croire que le perimetre est inconnu serait un mensonge : la
# garde PERCOIT le perimetre, elle perd une detection consultative.
WARNING_FILE_CAP = (
    "::warning::gh pr diff {pr} indisponible (diff > 300 fichiers) : "
    "detection des baseline-moves retractee a vide ; le perimetre est lu "
    "via /pulls/{pr}/files pagine (sans ce plafond)."
)

WARNING_SIZE_CAP = (
    "::warning::gh pr diff {pr} indisponible (diff au-dela du plafond de "
    "TAILLE de l'API) : detection des baseline-moves retractee a vide ; "
    "le perimetre est lu via /pulls/{pr}/files pagine (sans ce plafond)."
)

WARNING_TIME_CAP = (
    "::warning::gh pr diff {pr} indisponible (GitHub a refuse de "
    "CALCULER le diff) : detection des baseline-moves retractee a vide ; "
    "le perimetre est lu via /pulls/{pr}/files pagine (la liste des "
    "fichiers reste lisible et sans ce plafond)."
)

WARNING_ESCAPE_SEQUENCE = (
    "::warning::gh pr diff {pr} refuse d'imprimer un diff porte par des "
    "sequences d'echappement ; diff relu par un transport sans rendu."
)


#: La raison de la NON-MESURE (#14292) quand le budget d'API est epuise
#: pendant la lecture du diff : le perimetre n'a PAS ete mesure, et le
#: verdict est UNKNOWN -- pas une contradiction de perimetre.
UNMEASURABLE_DIFF_BUDGET = (
    "le budget d'API GitHub est epuise pendant la lecture du diff "
    "(aucune mesure effectuee)"
)


# --- ce que la lecture produit ----------------------------------------------

@dataclass
class DiffReading:
    """Ce que vaut une lecture du diff, et ce que l'organe doit en faire.

    * `text` -- le texte du diff lu (VIDE quand la lecture a degrade, None
      quand la lecture a echoue : une lecture echouee n'est pas un diff
      vide) ;
    * `warnings` -- les lignes d'avertissement a journaliser sur stderr,
      dans l'ordre ;
    * `error` -- la ligne d'erreur a journaliser sur stderr, None sinon ;
    * `unmeasurable` -- la raison de la NON-MESURE (#14292) : l'organe
      rend le verdict UNKNOWN et sort en 0 ;
    * `fatal` -- True quand l'organe doit sortir en 2 (fail-closed) ;
    * `needs_fallback` -- True quand le texte doit etre relu par un
      transport SANS rendu (refus d'impression, #22341).
    """

    text: Optional[str] = None
    warnings: list[str] = field(default_factory=list)
    error: Optional[str] = None
    unmeasurable: Optional[str] = None
    fatal: bool = False
    needs_fallback: bool = False


def _is_transient_gh_failure(stderr: str) -> bool:
    """True when ``stderr`` PROVES a transient transport failure.

    Proves, not suspects: an unrecognised failure must not downgrade, or the
    fail-closed contract documented on the organ's ``_run_gh_rc`` silently
    disappears.
    """
    return any(p.search(stderr or "") for p in _TRANSIENT_GH_SIGNATURES)


def decide_failed_read(stderr: str) -> DiffReading:
    """La lecture du diff a ECHOUE : la ligne d'erreur, puis la consequence.

    Deux consequences, jamais melangees :

    * un budget d'API epuise (signature reconnue) rend le verdict UNKNOWN
      et la sortie 0 -- le perimetre n'a pas ete mesure, il ne peut donc
      etre contredit (#14292) ;
    * tout AUTRE echec reste fail-closed (sortie 2). Un garde qui
      degrade sur « quelque chose a echoue » est indiscernable d'un garde
      desarme.
    """
    err = stderr or ""
    lecture = DiffReading(error=f"gh error: {err.strip()[:400]}")
    if _is_transient_gh_failure(err):
        lecture.unmeasurable = UNMEASURABLE_DIFF_BUDGET
    else:
        lecture.fatal = True
    return lecture


def decide_diff_text(pr: int, rc: int, stdout: str, stderr: str) -> DiffReading:
    """Ce que vaut la lecture principale du diff (``gh pr diff <pr>``).

    L'ordre des branches est un CONTRAT : la reussite, puis les trois
    degradations de la famille (#14911, #25085, #28874), puis le refus
    d'impression (#22341) -- qui ouvre un transport SANS rendu, pas une
    degradation -- puis l'echec, qui reste fail-closed.

    Le refus d'impression est lu AVANT l'echec general parce que ses
    octets ne disent pas que le diff est illisible : ils disent que le
    RENDEUR refuse de l'imprimer.
    """
    if rc == 0:
        return DiffReading(text=stdout)
    err = stderr or ""
    if "maximum number of files" in err:
        return DiffReading(text="", warnings=[WARNING_FILE_CAP.format(pr=pr)])
    if any(sig in err for sig in _DIFF_SIZE_CAP_SIGNATURES):
        return DiffReading(text="", warnings=[WARNING_SIZE_CAP.format(pr=pr)])
    if any(sig in err for sig in _DIFF_TIME_CAP_SIGNATURES):
        return DiffReading(text="", warnings=[WARNING_TIME_CAP.format(pr=pr)])
    if _ESCAPE_SEQUENCE_GH_SIGNATURE.search(err):
        return DiffReading(
            text="",
            warnings=[WARNING_ESCAPE_SEQUENCE.format(pr=pr)],
            needs_fallback=True,
        )
    return decide_failed_read(err)


def fallback_transports(pr: int, repo: Optional[str]) -> list[list[str]]:
    """Les transports SANS rendu, dans l'ordre d'essai (#22341).

    Deux d'eux, et l'ordre est mesure :

    1. ``gh pr diff --allow-escape-sequences`` -- le drapeau que les
       ``gh`` recents offrent pour exactement ce refus. Un ``gh``
       plus ancien ne le connait pas et repond "unknown flag", ce qui est
       un MANQUE, pas un echec ;
    2. ``gh api repos/<owner>/<repo>/pulls/<pr>`` avec l'en-tete Accept
       du diff -- le diff unifie brut, sans le rendu de ``pr diff``.

       Ce transport-la a besoin du drapeau selon la version de ``gh``, et
       les deux cas sont MESURES (2026-10-29, #22341) plutot que supposes :

       - ``gh`` 2.102.0 (recent, le runner CI) refuse l'appel a l'API
         aussi ("the response contains terminal escape sequences; pass
         --allow-escape-sequences to output it anyway") et honore le meme
         drapeau -- avec lui, rc=0 et un diff identique octet pour octet
         au transport 1 ;
       - ``gh`` 2.83.2 (ancien) ne connait PAS le drapeau ("unknown
         flag"), mais ne refuse PAS non plus -- l'appel sans drapeau
         repond rc=0 avec le diff de 69 672 octets et ses 11 octets ESC.

       Le drapeau est donc tente EN PREMIER (gh recent), et l'appel sans
       drapeau est le repli pour un ``gh`` ancien qui repond "unknown
       flag" -- un MANQUE, pas un echec, exactement comme le transport 1.

    ``repo`` est le depot (``owner/name``) : quand il n'est pas connu,
    le transport REST est simplement absent de la liste -- il n'y a rien a
    lui demander.
    """
    attempts = [["pr", "diff", "--allow-escape-sequences", str(pr)]]
    if repo:
        api_base = [
            "api",
            f"repos/{repo}/pulls/{pr}",
            "-H",
            "Accept: application/vnd.github.v3.diff",
        ]
        attempts.append([*api_base, "--allow-escape-sequences"])
        attempts.append(list(api_base))
    return attempts


def decide_fallback(
    args: Sequence[str], rc: int, stdout: str, stderr: str
) -> DiffReading:
    """Ce que vaut UN transport sans rendu.

    Reussite : le texte est rendu tel quel. Echec : la ligne d'erreur
    nomme le transport (les trois premiers mots de la commande) et le
    diagnostic du transport, tronque a 200 caracteres -- le meme format,
    au caractere pres, que l'organe rendait.
    """
    if rc == 0:
        return DiffReading(text=stdout)
    return DiffReading(
        error=f"gh error ({' '.join(args[:3])}): {(stderr or '').strip()[:200]}"
    )
