#!/usr/bin/env python3
"""La couche de DECISION du canal des problemes de perimetre (#26364, tranche T7).

`scripts/check_pr_perimeter.py` parle au reseau (les lectures `gh`) et au
journal (stdout, stderr). Sa fonction `main` y melangeait ce qui se LIT (le
cablage CLI, la liste effective des fichiers, le fil de revue) et ce qui se
DECIDE (le CANAL de chaque probleme -- BLOQUANT ou SIGNAL -- le
reglissement de la non-mesure, le code de sortie, la forme du rapport).

Ce module ne parle a PERSONNE : il calcule des DECISIONS a partir de
donnees recues en parametre et rend le verdict que l'organe applique
ensuite.

Ce qui est decide ici
---------------------
* le CANAL de chaque probleme de confrontation : BLOQUANT (le corps de la
  PR, #11648) ou SIGNAL (le fil de revue, un compte incidentel #11712, un
  compte mismatch d'un body qui declare AILLEURS le bon compte -- #11985
  regle 1) ;
* le REGLEMENT de la NON-MESURE (#14292) : une liste effective vide est une
  ABSENCE de mesure, pas un zero -- les problemes changent de canal, la
  detection reste visible ;
* le CODE DE SORTIE : 1 quand un probleme bloquant subsiste, 0 sinon ;
* la FORME du rapport : les blocs « PERIMETRE NON MESURABLE », « SIGNAL »,
  « UNFINISHED_FENCE » et « VERDICT », avec leurs mots et leur ordre.

Ce qui reste dans l'organe
--------------------------
Le parseur argparse, les lectures reseau (`fetch_report`,
`fetch_review_thread`), les confrontations (`check_assertion`) et les
IMPRESSIONS : ce module rend des LIGNES, il ne les affiche pas.
`check_pr_perimeter.main` reste le seul a parler au journal.

Un organe propose, il ne fait pas autorite : ce module ne rend AUCUN
verdict de PR a lui seul -- il rend une decision que l'organe applique, et
il ne connait ni le reseau, ni l'horloge, ni le disque, ni le journal.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Optional, Protocol, Sequence


# --- le vocabulaire de la decision -----------------------------------------


# Un probleme de COMPTE commence par ce prefixe (la formulation est la
# notre, dans le module de confrontation `pr_perimeter_assertion.py`). La
# regle #11985 s'appuie dessus pour reclasse UNIQUEMENT les problemes de
# compte : une violation d'exclusivite (#11268-2) et une formulation non
# verifiable gardent toujours leur force bloquante.
COUNT_MISMATCH_PREFIX = "l'assertion pretend"


# La ligne qui porte un probleme : la surface sur laquelle il a ete lu
# (« PR body », « review (APPROVED) ») et son auteur. La formulation est la
# notre -- elle nomme la surface pour que le relecteur distingue la
# revendication de l'AUTEUR de celle d'un tiers.
CANDIDATE_LINE = "[{kind} / {author}] {problem}"


# Un desserrement du garde sans justification ecrite est un probleme
# BLOQUANT (#11268-3) : le relecteur demande CHANGES_REQUESTED, sauf si la
# PR porte la justification. La formulation nomme le LEVIER (le drapeau qui
# accepte le mouvement).
LOOSEN_MESSAGE = (
    "desserrement de {key} ({old} -> {new}) sans --baseline-justified "
    "=> CHANGES_REQUESTED sauf justification ecrite dans la PR (#11268-3)"
)


# L'en-tete du bloc SIGNAL : il dit POURQUOI les lignes qui suivent ne
# tiennent pas la PR (revendication d'un tiers, compte incidentel #11712).
SIGNAL_HEADER = (
    "SIGNAL (non bloquant -- assertion d'un tiers non editable par l'auteur,",
    "        ou compte INCIDENTAL du body : inventaire, perimetre de scan,",
    "        seuil cite, attestation de zero -- #11712) :",
)


# Les deux verdicts que l'organe peut rendre.
VERDICT_FAIL = "VERDICT: FAIL"
VERDICT_OK = "VERDICT: OK"


# --- ce que l'organe mesure et transmet -------------------------------------


class _CandidateLike(Protocol):
    """Ce que la couche de decision attend d'un candidat.

    Le module ne CONNAIT pas la classe du candidat de l'organe : il lit
    quatre faits deja mesures par celui-ci. `blocking` dit si le candidat
    bloque (le corps de la PR, et non un compte incidentel -- #11648,
    #11712) ; `body_declares_effective_count` dit si le meme body declare
    ailleurs le compte effectif (la regle #11985). Ce ne sont pas des
    decisions : ce sont des lectures, prises la ou la surface se lit.
    """

    kind: str
    author: str
    source: str
    body_declares_effective_count: bool

    @property
    def blocking(self) -> bool:
        ...


class _MoveLike(Protocol):
    """Ce que la couche de decision attend d'un mouvement de baseline.

    `direction` vaut « LOOSEN » pour un desserrement du garde, « TIGHTEN »
    pour un resserrement, « DIRECTION-A-QUALIFIER » quand le sens n'est pas
    connu par construction. Seuls les desserrements bloquent (#11268-3).
    """

    key: str
    old: Optional[int]
    new: Optional[int]
    direction: str


class _CarriedLike(Protocol):
    """Ce que la couche de decision attend du note de charriage (#13637).

    `charries` liste les fichiers que l'API attribue a la PR mais que la
    tete ne modifie pas (base en retard). Quand la liste effective est vide
    et que le charriage est non vide, le perimetre est inmesurable pour une
    raison qui n'est pas la liste vide (#14292).
    """

    charries: list


# --- la decision -------------------------------------------------------------


@dataclass
class Verdict:
    """Le verdict rendu par la couche de decision.

    * `report_problems` -- les problemes que l'en-tete du rapport affiche
      sous « ECARTS : ». Ils sont VIDES quand le perimetre n'est pas
      mesurable (#14292) : les problemes sont alors relus sous SIGNAL, et
      l'en-tete ne peut plus pretendre que l'assertion etait coherente ;
    * `blocking` -- les problemes bloquants (le contenu du bloc
      « VERDICT: FAIL ») ;
    * `signals` -- les problemes signales (le contenu du bloc « SIGNAL ») ;
    * `unmeasurable` -- la raison de la non-mesure (#14292), None quand le
      perimetre est mesurable ;
    * `signal_explanation` -- la phrase qui ferme le bloc « SIGNAL » (#11796),
      None quand le mode ne fournit pas de candidat ;
    * `orphan_opener` -- la ligne (0-based) d'une fence markdown jamais
      fermee (#11678, #11723), None quand le body lu est propre ;
    * `exit_code` -- 1 si un probleme bloquant subsiste, 0 sinon.
    """

    report_problems: list[str] = field(default_factory=list)
    blocking: list[str] = field(default_factory=list)
    signals: list[str] = field(default_factory=list)
    unmeasurable: Optional[str] = None
    signal_explanation: Optional[str] = None
    orphan_opener: Optional[int] = None
    exit_code: int = 0

    def unmeasurable_lines(self) -> list[str]:
        """Les lignes du bloc « PERIMETRE NON MESURABLE ».

        Vide quand le perimetre est mesurable : l'absence de mesure n'a
        rien a dire d'un perimetre mesure (#14292).
        """
        if self.unmeasurable is None:
            return []
        return [
            "",
            f"PERIMETRE NON MESURABLE: {self.unmeasurable}",
            "  -> les comptes du body restent visibles sous SIGNAL ci-dessous ;",
            "     seule la consequence bouge, pas la detection (#14292).",
        ]

    def signal_lines(self) -> list[str]:
        """Les lignes du bloc « SIGNAL ».

        Vide quand aucun probleme n'est signale. L'explication qui ferme le
        bloc (#11796) n'y est que si le mode en fournit une -- la voie
        `--assert` d'une PR non mesurable produit des signals sans
        candidat.
        """
        if not self.signals:
            return []
        lignes = ["", *SIGNAL_HEADER]
        lignes.extend(f"  ~~ {signal}" for signal in self.signals)
        if self.signal_explanation is not None:
            lignes.append(f"  -> {self.signal_explanation}")
        return lignes

    def fence_lines(self) -> list[str]:
        """Les lignes de l'avertissement « UNFINISHED_FENCE ».

        Vide quand le body lu n'a aucune fence ouverte (#11678). L'avertissement
        nomme la ligne (1-based) a fermer : un signal qui ne localise pas
        n'est pas actionnable (#11723).
        """
        if self.orphan_opener is None:
            return []
        ligne = self.orphan_opener + 1
        return [
            "",
            f"UNFINISHED_FENCE: orphan opener at line {ligne} (1-based)",
            "  -> le body de la PR contient une fence ``` ou ~~~ non fermee,",
            f"     ouverte a la ligne {ligne} et jamais fermee.",
            "     CommonMark la rend jusqu'en fin de body, ce qui est correct ;",
            "     mais le scan de perimetre a ignore toutes les lignes qu'elle",
            "     enferme. Demander a l'auteur de fermer la fence (ou de la",
            "     supprimer) avant de considerer la PR comme scannee.",
        ]

    def verdict_lines(self) -> list[str]:
        """Les lignes du bloc « VERDICT ».

        FAIL nomme les problemes bloquants ; OK dit qu'il n'en reste aucun.
        """
        if self.blocking:
            return [
                "",
                VERDICT_FAIL,
                *(f"  !! {probleme}" for probleme in self.blocking),
            ]
        return ["", VERDICT_OK]


def _is_downgradable_mismatch(candidate: _CandidateLike, problem: str) -> bool:
    """#11985 regle 1 : un probleme de COMPTE, porte par un candidat
    BLOQUANT d'un body qui declare AILLEURS le compte effectif, est
    reclasse en SIGNAL.

    La regle ne desarme jamais : elle ne vise que les problemes de compte
    (jamais le critere #11268-2 sur les workflows nommes, ni une
    formulation non verifiable), et seulement quand un candidat DECLARATIF
    du meme body porte le bon compte -- une portee de scan incidente qui
    porte le bon nombre par hasard ne valide pas un en-tete faux.
    """
    return (
        candidate.blocking
        and candidate.body_declares_effective_count
        and problem.startswith(COUNT_MISMATCH_PREFIX)
    )


def _unmeasurable_reason(
    files: Sequence[dict], carried: Optional[_CarriedLike]
) -> Optional[str]:
    """#14292 : quand la liste effective des fichiers est VIDE, aucun compte
    ne peut etre vrai.

    Une liste vide est l'ABSENCE de mesure (PR fermee ou videe, base qui a
    tout absorbe), pas une mesure de zero -- confronter un compte du body a
    une liste vide ne peut que fabriquer un verdict. Deux causes, que
    `_classify_carried` separe deja :

    - la liste API elle-meme est vide ;
    - la liste API n'est PAS vide mais chaque fichier est charrie de main
      (perimetre propre vide) -- l'extreme STALE-BASE.

    Rend la raison quand le perimetre est inmesurable, None quand il est
    mesurable (controle negatif : une vraie liste ne rend jamais de raison).
    """
    if files:
        return None
    if carried is not None and carried.charries:
        return (
            "liste API non vide mais tout charrié de main (périmètre propre vide, "
            "cf. STALE-BASE) : la tête est déjà d'accord avec main sur chaque fichier"
        )
    return (
        "liste API vide (PR fermée ou vidée, base qui a tout absorbé) : "
        "aucune confrontation de compte n'est possible"
    )


def _format_signal_explanation(candidates: Sequence[_CandidateLike]) -> str:
    """#11796 : l'explication qui ferme un bloc SIGNAL doit correspondre a la
    COMPOSITION des candidats. L'ancien texte affirmait « assertion d'un
    tiers : a lever par son auteur » SANS CONDITION -- faux quand tous les
    signaux sont des comptes INCIDENTELS du body de l'AUTEUR (PRs #11786 /
    #11775) : l'auteur ne peut pas « lever » son propre compte incidentel,
    le compte est ce qu'il est.

    Trois formes :

    - body+incidentel seul -> l'auteur l'a ecrit, mais le compte n'est pas
      une revendication de perimetre (portee, seuil, zero, etc.). Rien a
      lever ; le relecteur en prend note ;
    - fil de revue seul -> un relecteur ou un bot a affirme une fausse
      revendication : seul son auteur peut la corriger ;
    - melange -> les deux formes, chacune citee avec sa raison reelle.

    Surete anti-faux-negatif : cette fonction ne FORMATE que ; elle ne
    change pas le canal d'un candidat (c'est `Candidate.blocking` qui le
    decide). Un candidat bloquant n'entre jamais dans `signals` -- tout
    candidat ici est donc body+incidentel ou fil de revue.
    """
    has_body_incidental = any(c.source == "body" for c in candidates)
    has_thread = any(c.source == "thread" for c in candidates)

    if has_body_incidental and not has_thread:
        return (
            "Compte(s) INCIDENTAL du body de l'auteur (inventaire, scan scope, "
            "seuil cite, attestation de zero -- #11712) : pas une assertion "
            "de perimetre. Le reviewer qui merge le considere. Ne tient "
            "pas la PR."
        )
    if has_thread and not has_body_incidental:
        return (
            "Assertion d'un tiers (reviewer ou bot) non editable par "
            "l'auteur : a lever par son auteur (poster une assertion "
            "corrigee). Ne tient pas la PR."
        )
    # Melange : nommer les deux formes avec leur raison reelle.
    return (
        "Mix : compte(s) INCIDENTAL du body de l'auteur (ci-dessus, pas "
        "une assertion de perimetre) + assertion(s) d'un tiers (a lever "
        "par leur auteur). Ne tient pas la PR."
    )


def decide_verdict(
    *,
    detected_problems: Sequence[str],
    findings: Sequence[tuple[_CandidateLike, Sequence[str]]],
    moves: Sequence[_MoveLike],
    files: Sequence[dict],
    carried: Optional[_CarriedLike],
    candidates: Sequence[_CandidateLike] = (),
    orphan_opener: Optional[int] = None,
    justified: bool = False,
    scan_thread: bool = False,
) -> Verdict:
    """Decide, sans parler a personne, ce qui BLOQUE et ce qui SIGNALE.

    `detected_problems` -- les problemes deja detectes (la voie `--assert`,
    ou les problemes que le rapport portait deja).

    `findings` -- un couple (candidat, problemes) par candidat. La ligne
    rendue est portee par le module (le prefixe du candidat) ; la
    consequence ne depend que du candidat et du probleme.

    `moves` -- les mouvements de baseline lus dans le diff.

    `files` / `carried` -- la liste effective des fichiers et le note de
    charriage (#13637) : ils disent si le perimetre est mesurable (#14292).

    `candidates` -- les candidats lus, pour l'explication qui ferme le bloc
    SIGNAL (#11796).

    `orphan_opener` -- la ligne (0-based) d'une fence markdown jamais
    fermee dans le body lu (#11678, #11723).

    `justified` -- la justification ecrite du desserrement
    (`--baseline-justified`).

    `scan_thread` -- le mode `--scan-thread` : les mouvements de baseline
    y sont SIGNALES au relecteur, ils ne bloquent pas la PR.

    L'ordre des lignes est un CONTRAT : les problemes deja detectes
    d'abord, puis ceux que les candidats bloquent, puis les desserrements de
    baseline ; les signaux gardent l'ordre de lecture (candidats d'abord,
    puis les problemes reclasses par la non-mesure).
    """
    blocking_lines: list[str] = []
    signal_lines: list[str] = []
    for candidate, problems in findings:
        for problem in problems:
            line = CANDIDATE_LINE.format(
                kind=candidate.kind,
                author=candidate.author,
                problem=problem,
            )
            # Chaque detection reste visible d'un cote ou de l'autre : le
            # detecteur n'est pas desarme, seule sa CONSEQUENCE change de
            # canal (#11648). #11985 regle 1 : un compte mismatch d'un body
            # qui declare le compte effectif ailleurs est un SIGNAL, pas un
            # blocage.
            if candidate.blocking and not _is_downgradable_mismatch(candidate, problem):
                blocking_lines.append(line)
            else:
                signal_lines.append(line)

    unmeasurable = _unmeasurable_reason(files, carried)
    if unmeasurable:
        # #14292 : une liste effective VIDE est une absence de mesure, pas
        # un zero. Confronter un compte du body a une liste vide fabrique un
        # verdict -- les problemes changent de canal, la DETECTION reste
        # visible. L'en-tete du rapport cesse donc de les afficher comme des
        # ecarts : ils ne sont plus la une et le quartier.
        report_problems: list[str] = []
        signals = signal_lines + list(detected_problems) + blocking_lines
        blocking: list[str] = []
    else:
        report_problems = list(detected_problems) + blocking_lines
        signals = signal_lines
        blocking = list(report_problems)

    # #11268-3 : un desserrement du garde sans justification ecrite bloque
    # la PR -- sauf en mode --scan-thread, ou le relecteur applique lui-meme
    # CHANGES_REQUESTED sur un desserrement injustifie.
    if not justified and not scan_thread:
        for move in moves:
            if move.direction == "LOOSEN":
                blocking.append(
                    LOOSEN_MESSAGE.format(
                        key=move.key, old=move.old, new=move.new
                    )
                )

    return Verdict(
        report_problems=report_problems,
        blocking=blocking,
        signals=signals,
        unmeasurable=unmeasurable,
        signal_explanation=(
            _format_signal_explanation(candidates) if scan_thread else None
        ),
        orphan_opener=orphan_opener,
        exit_code=1 if blocking else 0,
    )
