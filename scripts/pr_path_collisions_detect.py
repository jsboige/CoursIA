#!/usr/bin/env python3
"""La couche de DÉTECTION des collisions de chemins (organ #13359/#13615).

L'organe `scripts/check_pr_path_collisions.py` parle au réseau (les
lectures `gh`, les écritures de commentaires et de libellés) et à l'horloge
(la fenêtre des PRs fusionnées). Ses fonctions de décision mélangeaient les
deux : la LECTURE du pool de PRs, et la DÉCISION -- le regroupement des PRs
par chemin partagé, le VERDICT de tier (fort / faible / terminal), les
EXCLUSIONS (empilement, artefacts générés, côté fusionné), le rendu du
commentaire d'avertissement, le plan post/update/retract et le résumé humain.

Ce module ne parle à PERSONNE : il calcule des DÉCISIONS à partir de données
reçues en paramètre et rend les mêmes structures, au même octet, qu'avant
l'extraction. Aucune lecture de fichier, aucun appel réseau, aucune écriture,
aucun code de sortie, aucune lecture de l'horloge. L'organe garde la lecture,
le module garde la décision.

Ce qui est décidé ici
----------------------
* le REGROUPEMENT des PRs par chemin de signal, et les PAIRES qui en sortent ;
* le VERDICT de tier : `fort` (chemin partagé ET issue citée en commun),
  `faible` (chemin partagé, issues disjointes), `terminal` (un côté
  déjà sur `main`, avec un recouvrement de chemins mesuré) ;
* les EXCLUSIONS : PRs empilées, artefacts générés, deux côtés fusionnés,
  côté fusionné sous le seuil de recouvrement ;
* le RENDU du commentaire d'avertissement et de la note de résolution ;
* le PLAN des écritures (post / update / retract / none) sur l'union
  `collidantes ∪ porteuses de marqueur` ;
* le RÉSUMÉ humain ;
* les CIBLES du libellé `pr-overlap` (les numéros concernés) -- l'écriture
  du libellé, elle, reste dans l'organe, qui parle au réseau.

Ce module porte aussi les STRUCTURES de la détection (`PrRow`,
`PathCollision`, `ScanResult`, `PlannedAction`) : une seule
définition, deux consommateurs (l'organe et les siens : la suite de tests, le
harnais d'équivalence). L'organe les RELIT depuis ici -- jamais une recopie :
une copie divergerait en silence au premier changement de lane.

Une fonction impure n'a pas été déplacée : `label_strong_pairs` écrit sur
GitHub, elle reste dans l'organe, qui lui confie son cœur pur -- les numéros à
libeller, calculés ici.
"""
from __future__ import annotations

import re
from dataclasses import dataclass, field
from typing import Iterable

# Encadrement du commentaire d'avertissement : une reprise trouve, rafraîchit
# ou retire le commentaire en place.
COMMENT_MARKER_START = "<!-- PR-PATH-COLLISION:START -->"
COMMENT_MARKER_END = "<!-- PR-PATH-COLLISION:END -->"

# Signature de la note de résolution datée, laissée à la place d'un
# avertissement vivant (le retrait est un échange de corps, pas une
# suppression : moins destructeur, lisible dans l'historique de la PR, et
# toujours encadré pour qu'une reprise le retrouve).
RESOLVED_SIGNATURE = "<!-- PR-PATH-COLLISION:RESOLVED -->"

# Libellé appliqué aux deux côtés d'une paire FORTE (#13615). Le commentaire
# rend le détail ; le libellé donne au coordinateur une file d'attente
# filtrable.
OVERLAP_LABEL = "pr-overlap"

TIER_STRONG = "strong"
TIER_WEAK = "weak"
# Une paire dont un côté est fusionné n'est pas un tier, c'est un état
# terminal (#15578).
TIER_TERMINAL = "terminal"

# `gh` rapporte l'état d'une PR comme OPEN / MERGED / CLOSED ; seul
# "merged" est terminal.
MERGED_STATE = "merged"

# Un côté fusionné n'est TERMINAL que lorsque les deux PRs partagent une
# portion substantielle de leurs CHEMINS -- jamais pour un `.gitignore`
# croisé fortuitement. La mesure est la part des chemins de signal de CHAQUE
# côté couverte par les chemins partagés.
#
# Ce seuil coupe du BRUIT. Il n'établit PAS que les deux livraisons se
# recouvrent, et le commentaire ne doit jamais le dire : #15454/#15502
# partageaient 1 chemin sur 1 de chaque côté -- un recouvrement parfait de
# 1,00, le maximum de cette mesure -- tout en livrant un contenu disjoint
# (l'un colorait un bloc mermaid, l'autre coupait un mur de paragraphe). Le
# recouvrement de chemins n'est pas le recouvrement du fond : aucun seuil sur
# cette quantité n'aurait pu les séparer.
#
# Calibré sur UN instantané vivant (2026-09-11, 64 ouvertes + 282 fusionnées,
# fenêtre de 3 jours ; le pool dérive, ce sont les chiffres de cet
# instantané) : sans garde, 96 paires à côté fusionné atteignaient 37 des 64
# PRs ouvertes -- soit toutes les autres PRs ouvertes, l'effondrement « ça
# rapporte tout » que la docstring de ce module annonce. À 0,5, le même
# instantané donne 23 paires / 16 PRs ouvertes, et la paire fondatrice
# #15513/#15455 score 0,83 (5 partagées, sur 5 et sur 6).
# Alternative rejetée, mesurée : `shared / min(sizes)` garde les ~37 --
# une PR fusionnée à un seul fichier partageant son unique fichier score 1,00
# pour une raison triviale.
#
# Noter que la mesure RETENUE admet ce même cas trivial : quand les deux
# côtés sont mono-fichier sur le même chemin, la couverture minimale vaut 1,00
# et la paire passe. #15454/#15502 a exactement cette forme. La garde a raison
# de la laisser passer -- la supprimer rouvrirait le mutisme que #15578 a
# corrigé -- et c'est pourquoi le correctif de cette paire est la FORMULATION
# du commentaire, pas le seuil.
TERMINAL_MIN_OVERLAP_RATIO = 0.5

# Artefacts générés, à recouvrement structurel permanent et signal nul
# (#13615 : une garde qui rapporte tout ne rapporte rien). Le yaml de NIVEAU
# PAIRE du registre des jumeaux en est un : chaque attestation --update d'une
# paire le touche. Il vit désormais à TOUTE profondeur -- plate `<pair>.yaml`
# (un segment) ou miroir `<famille>/<pair>.yaml` (#31742). Les fichiers de
# JOURNAL par entrée sont du SIGNAL et non du bruit -- deux PRs ouvertes
# partageant un seul NNNN-<lane>.yaml, c'est exactement la remédiation de
# doublon que cet organe existe pour signaler (mesuré : #23515/#23520,
# 2026-10-30, angle mort de l'exclusion blanket précédente). Le journal se
# reconnaît à son ordinal `NNNN-` complété de zéros, pas à sa profondeur.
EXCLUDED_EXACT_PATHS = frozenset({
    "COURSE_CATALOG.generated.json",
    "COURSE_CATALOG.generated.md",
})
_TWIN_FICHE_RE = re.compile(r"^scripts/notebook_tools/twin_pairs\.d/(?:[^/]+/)*[^/]+\.yaml$")
_TWIN_JOURNAL_RE = re.compile(r"/\d{4}-[^/]+\.yaml$")


def _is_excluded_twin_fiche(path: str) -> bool:
    return bool(_TWIN_FICHE_RE.match(path)) and not _TWIN_JOURNAL_RE.search(path)

# Mots-clés de corps citant une issue (le titre porte déjà le `#N` nu par
# convention `fix(scope,#N): ...` ; les corps exigent le mot-clé pour ne
# pas compter les mentions incidentelles).
_CITES_RE = re.compile(
    r"\b(?:closes?|fixes?|resolves?|see|refs?|part\s+of)\s*#(\d+)",
    re.IGNORECASE,
)


def _is_signal_path(path: str) -> bool:
    """False pour les artefacts générés dont le partage ne porte aucune info."""
    if path in EXCLUDED_EXACT_PATHS:
        return False
    return not _is_excluded_twin_fiche(path)


@dataclass(frozen=True)
class PathCollision:
    """Une paire non ordonnée de PRs partageant au moins un chemin de signal.

    `merged_side` n'est renseigné que pour une paire terminale (#15578) :
    il nomme le côté déjà sur `main`, pour que le commentaire nomme ce
    numéro au lieu de le deviner d'après le tier. `overlap_ratio` porte le
    recouvrement `min` mesuré qui a fait passer la paire au-dessus de
    `TERMINAL_MIN_OVERLAP_RATIO`, pour qu'un lecteur puisse auditer la
    décision de la garde au lieu de lui faire confiance.
    """
    a_number: int
    b_number: int
    shared_paths: tuple[str, ...]
    tier: str = TIER_WEAK
    common_issues: tuple[int, ...] = ()
    merged_side: int | None = None
    overlap_ratio: float | None = None

    def other(self, number: int) -> int:
        if number == self.a_number:
            return self.b_number
        if number == self.b_number:
            return self.a_number
        raise ValueError(f"{number} not in collision {self.a_number}/{self.b_number}")

    def as_dict(self) -> dict:
        return {
            "a_number": self.a_number,
            "b_number": self.b_number,
            "shared_paths": list(self.shared_paths),
            "tier": self.tier,
            "common_issues": list(self.common_issues),
            "merged_side": self.merged_side,
            "overlap_ratio": self.overlap_ratio,
        }


@dataclass(frozen=True)
class PrRow:
    """L'enregistrement minimal de PR dont le détecteur a besoin.

    `state` vaut `"open"` par défaut : toute construction
    d'avant-#15578 -- et toute fixture de la suite unitaire -- est une PR
    ouverte, donc élargir le pool ne peut pas faire glisser en silence une
    paire existante vers le verdict terminal.
    """
    number: int
    title: str
    paths: tuple[str, ...]
    body: str = ""
    base_ref: str = ""
    head_ref: str = ""
    state: str = "open"
    merged_at: str = ""
    is_fork: bool = False

    @property
    def is_merged(self) -> bool:
        return self.state.strip().lower() == MERGED_STATE

    @classmethod
    def from_gh_dict(cls, d: dict) -> "PrRow":
        paths = []
        for f in d.get("files") or []:
            p = (f.get("path") or "").strip().replace("\\", "/")
            if p:
                paths.append(p)
        return cls(
            number=int(d["number"]),
            title=(d.get("title") or "").strip(),
            paths=tuple(paths),
            body=(d.get("body") or ""),
            base_ref=(d.get("baseRefName") or "").strip(),
            head_ref=(d.get("headRefName") or "").strip(),
            state=(d.get("state") or "open").strip().lower(),
            merged_at=(d.get("mergedAt") or "").strip(),
            is_fork=d.get("isCrossRepository", False),
        )

    def cited_issues(self) -> set[int]:
        """Les issues citées par cette PR : `#N` nu du titre + les
        `Closes|Fixes|Resolves|See|refs|Part of #N` du corps."""
        from_title = {int(n) for n in re.findall(r"#(\d+)", self.title or "")}
        return from_title | {int(n) for n in _CITES_RE.findall(self.body or "")}


def terminal_overlap_ratio(
    shared_paths: Iterable[str], a: PrRow, b: PrRow,
) -> float:
    """La part des chemins de signal de CHAQUE côté couverte par les chemins
    partagés (le `min`).

    `min` sur les deux côtés : une grosse PR qui recoupe une petite sur un
    seul fichier score bas, car ce n'est pas une double livraison. Renvoie
    0,0 quand un côté ne porte aucun chemin de signal -- un dénominateur vide
    ne doit jamais se lire comme un recouvrement parfait.
    """
    shared = set(shared_paths)
    a_sig = {p for p in a.paths if _is_signal_path(p)}
    b_sig = {p for p in b.paths if _is_signal_path(p)}
    if not a_sig or not b_sig:
        return 0.0
    return min(len(shared & a_sig) / len(a_sig),
               len(shared & b_sig) / len(b_sig))


def is_stacked(a: PrRow, b: PrRow) -> bool:
    """Vrai quand une PR est empilée directement sur la tête de l'autre.

    Le recouvrement est alors la pile elle-même (attendu, coordonné), pas un
    conflit -- le cas que #13615 demande d'exclure explicitement. Les refs
    doivent être non vides des deux côtés : une tête ou une base inconnue
    n'empile rien.
    """
    if not (a.base_ref and a.head_ref and b.base_ref and b.head_ref):
        return False
    return a.base_ref == b.head_ref or b.base_ref == a.head_ref


@dataclass
class ScanResult:
    """L'agrégat d'une passe de détection."""
    total_prs_scanned: int = 0
    merged_prs_scanned: int = 0
    distinct_paths: int = 0
    collisions: list[PathCollision] = field(default_factory=list)
    colliding_prs: list[int] = field(default_factory=list)
    stacked_pairs_excluded: list[tuple[int, int]] = field(default_factory=list)
    merged_pairs_excluded: list[tuple[int, int]] = field(default_factory=list)
    merged_low_overlap_excluded: list[tuple[int, int]] = field(default_factory=list)

    @property
    def n_collisions(self) -> int:
        return len(self.collisions)

    @property
    def strong_collisions(self) -> list[PathCollision]:
        return [c for c in self.collisions if c.tier == TIER_STRONG]

    @property
    def terminal_collisions(self) -> list[PathCollision]:
        """Les paires dont UN côté est déjà fusionné (#15578).

        Le verdict est l'état de fusion PLUS un recouvrement de CHEMINS
        élevé -- pas une comparaison de fond, que cet organe ne peut pas faire
        (#15454).
        """
        return [c for c in self.collisions if c.tier == TIER_TERMINAL]

    def actionable_collisions(self) -> list[PathCollision]:
        """Les paires qui valent un commentaire quand l'appelant veut couper
        le bruit.

        FORTES et TERMINALES, jamais la famille faible des README de série. Une
        paire terminale n'est pas ce bruit-là non plus : un côté est déjà sur
        `main`, ce qui est le FAIT le plus fort que cet organe puisse
        observer -- un fait sur les chemins et l'état des PRs, jamais une preuve
        que les deux livraisons se recouvrent (#15454).
        """
        return [c for c in self.collisions if c.tier in (TIER_STRONG, TIER_TERMINAL)]

    def as_dict(self) -> dict:
        return {
            "total_prs_scanned": self.total_prs_scanned,
            "merged_prs_scanned": self.merged_prs_scanned,
            "distinct_paths": self.distinct_paths,
            "n_collisions": self.n_collisions,
            "n_strong": len(self.strong_collisions),
            "n_weak": sum(1 for c in self.collisions if c.tier == TIER_WEAK),
            "n_terminal": len(self.terminal_collisions),
            "collisions": [c.as_dict() for c in self.collisions],
            "colliding_prs": self.colliding_prs,
            "stacked_pairs_excluded": [list(p) for p in self.stacked_pairs_excluded],
            "merged_pairs_excluded": [list(p) for p in self.merged_pairs_excluded],
            "merged_low_overlap_excluded": [
                list(p) for p in self.merged_low_overlap_excluded
            ],
        }


def detect_path_collisions(prs: Iterable[PrRow]) -> ScanResult:
    """Regroupe le pool par chemin de signal ; rapporte toute paire partageant
    au moins un chemin.

    `prs` est consommé une fois. Le résultat est déterministe : collisions
    triées par (numéro le plus bas, numéro le plus haut), chemins partagés
    triés par chaîne de chemin.

    Exclusions avant l'appariement :
    - les chemins d'artefacts générés (#13615) : retirés de chaque ligne --
      ils ne portent jamais de signal ;
    - les paires de PRs empilées (#13615) : retirées de l'ensemble des paires
      -- leur recouvrement est la pile elle-même ;
    - les paires entièrement fusionnées (#15578) : retirées de l'ensemble des
      paires -- les deux côtés sont déjà sur `main`, c'est de l'histoire,
      pas une collision ;
    - les paires à côté fusionné sous `TERMINAL_MIN_OVERLAP_RATIO`
      (#15578) : retirées, et consignées dans
      `merged_low_overlap_excluded` -- un `.gitignore` croisé
      fortuitement n'est pas une double livraison.

    Une paire avec EXACTEMENT UN côté fusionné et un recouvrement substantiel
    est rapportée avec le verdict terminal et porte `merged_side` +
    `overlap_ratio` ; le tier des paires ouvertes est inchangé.
    """
    result = ScanResult()
    rows = list(prs)
    result.total_prs_scanned = len(rows)
    result.merged_prs_scanned = sum(1 for r in rows if r.is_merged)
    row_by_number = {r.number: r for r in rows}

    path_to_numbers: dict[str, set[int]] = {}
    for r in rows:
        for p in r.paths:
            if not _is_signal_path(p):
                continue
            path_to_numbers.setdefault(p, set()).add(r.number)
    result.distinct_paths = len(path_to_numbers)

    pair_paths: dict[tuple[int, int], list[str]] = {}
    for path, numbers in path_to_numbers.items():
        if len(numbers) < 2:
            continue
        nums = sorted(numbers)
        for i in range(len(nums)):
            for j in range(i + 1, len(nums)):
                a, b = nums[i], nums[j]
                pair_paths.setdefault((a, b), []).append(path)

    collisions: list[PathCollision] = []
    for (a, b), paths in sorted(
        pair_paths.items(),
        key=lambda kv: (kv[0][0], kv[0][1]),
    ):
        ra, rb = row_by_number.get(a), row_by_number.get(b)
        if ra is not None and rb is not None and is_stacked(ra, rb):
            result.stacked_pairs_excluded.append((a, b))
            continue
        merged_sides = [
            r.number for r in (ra, rb) if r is not None and r.is_merged
        ]
        if len(merged_sides) == 2:
            result.merged_pairs_excluded.append((a, b))
            continue
        common: tuple[int, ...] = ()
        if ra is not None and rb is not None:
            common = tuple(sorted(ra.cited_issues() & rb.cited_issues()))
        if merged_sides:
            ratio = (
                terminal_overlap_ratio(paths, ra, rb)
                if ra is not None and rb is not None else 0.0
            )
            if ratio < TERMINAL_MIN_OVERLAP_RATIO:
                result.merged_low_overlap_excluded.append((a, b))
                continue
            tier, merged_side = TIER_TERMINAL, merged_sides[0]
        else:
            tier, merged_side, ratio = (TIER_STRONG if common else TIER_WEAK), None, None
        collisions.append(PathCollision(
            a_number=a,
            b_number=b,
            shared_paths=tuple(sorted(paths)),
            tier=tier,
            common_issues=common,
            merged_side=merged_side,
            overlap_ratio=ratio,
        ))
    result.collisions = collisions
    result.colliding_prs = sorted(
        {n for c in collisions for n in (c.a_number, c.b_number)}
    )
    return result


def collisions_for_pr(number: int, collisions: Iterable[PathCollision]) -> list[PathCollision]:
    """Les collisions dont `number` est un côté, les autres normalisés par
    `other`."""
    return [c for c in collisions if number in (c.a_number, c.b_number)]


def render_comment(number: int, title: str, own_collisions: list[PathCollision]) -> str:
    """Construit le corps du commentaire d'avertissement de la PR
    `number`.

    Nomme chaque PR en collision par son numéro, son tier, les chemins
    partagés et les issues citées en commun lorsqu'il y en a -- sur le tier
    terminal aussi, où elles sont le seul indice honnête que les deux
    livraisons pourraient se recouvrir. Encadré par des marqueurs pour qu'une
    reprise puisse le trouver, le rafraîchir ou le retirer en place.

    Le rendu des paires ouvertes est identique à l'octet au rendu d'avant
    #15578 : le pool élargi ne fait donc churner aucun commentaire existant ;
    seule une paire réellement devenue terminale change de corps (et la note
    de clôture n'est ajoutée que lorsqu'une telle paire est présente).
    """
    lines = [
        "<!-- PR-PATH-COLLISION:START -->",
        "## Path-collision (organ #13359/#13615) ",
        "",
        f"Cette PR **#{number}** (`{title or '?'}`) touche au moins un chemin "
        "de fichier aussi modifie par d'autres PRs ouvertes. Risque de "
        "double-livraison (meme fichier livre deux fois, 2x le travail et 2x "
        "les runs CI). _Advisory_ : parfois legitime (tranches coordonnees, "
        "partition `paths:` explicite, PRs empilees exclues) -- l'organe rend "
        "visible, il ne bloque pas.",
        "",
    ]
    for c in sorted(own_collisions, key=lambda c: c.other(number)):
        other = c.other(number)
        if c.tier == TIER_TERMINAL:
            merged = c.merged_side if c.merged_side is not None else other
            ratio = (
                f", recouvrement de chemins {c.overlap_ratio:.0%}"
                if c.overlap_ratio is not None else ""
            )
            line = (
                f"- **terminal** -- **#{other}** partage : "
                f"{', '.join(c.shared_paths)}{ratio} -- **#{merged}** est "
                "deja sur `main`."
            )
            # Le seul indice honnête que les deux livraisons pourraient se
            # recouvrir. Le supprimer fut la même erreur qu'un cran plus bas :
            # mesuré et énoncé, c'est une raison de regarder ; absent, le
            # lecteur n'a que le tier.
            if c.common_issues:
                issues = ", ".join(f"#{i}" for i in c.common_issues)
                line += f" (issues communes : {issues})"
        else:
            tier_fr = "fort" if c.tier == TIER_STRONG else "faible"
            line = (
                f"- **{tier_fr}** -- **#{other}** partage : "
                f"{', '.join(c.shared_paths)}"
            )
        if c.common_issues:
            issues = ", ".join(f"#{i}" for i in c.common_issues)
            line += f" (issues communes : {issues})"
        lines.append(line)
    if any(c.tier == TIER_TERMINAL for c in own_collisions):
        lines.append("")
        lines.append(
            "Le verdict **terminal** (#15578) signale qu'**un cote de la paire "
            "est deja sur `main`**. L'organe mesure un recouvrement de "
            "**chemins** ; il ne compare pas le contenu des deux livraisons, "
            "donc il ne conclut PAS a une redondance (#15768) : deux PRs "
            "peuvent toucher le meme fichier pour des raisons disjointes. "
            "L'arbitrage reste a la lane ou au coordinateur."
        )
    lines.append("")
    lines.append("<!-- PR-PATH-COLLISION:END -->")
    return "\n".join(lines)


def render_resolution_comment(number: int, resolved_on: str) -> str:
    """La note de résolution datée qui remplace un avertissement vivant dont
    la collision a pris fin.

    Encadrée par des marqueurs et signée RESOLVED afin qu'une reprise la
    reconnaisse comme déjà retirée (idempotence) et puisse la rendre à un
    avertissement vivant si la collision revient (par exemple une nouvelle PR
    voisine touche le chemin).
    """
    lines = [
        COMMENT_MARKER_START,
        RESOLVED_SIGNATURE,
        "## Path-collision (organ #13359) — résolue",
        "",
        f"La collision de chemins signalée sur **#{number}** n'existe plus "
        f"au passage du {resolved_on} : aucune autre PR ouverte ne partage "
        "désormais de chemin de fichier avec elle. Note laissée en place de "
        "l'avertissement (retraction non destructive).",
        "",
        COMMENT_MARKER_END,
    ]
    return "\n".join(lines)


def is_resolution_note(body: str | None) -> bool:
    """Vrai si `body` est déjà la note de résolution datée (pur)."""
    return bool(body) and COMMENT_MARKER_START in body and RESOLVED_SIGNATURE in body


@dataclass(frozen=True)
class PlannedAction:
    """Une écriture planifiée pour une PR, décidée AVANT toute mutation
    réseau."""
    number: int
    verb: str  # "post" | "update" | "retract" | "none"
    comment_id: str | None  # identifiant de commentaire gh pour update/retract
    body: str  # corps souhaité ("none" porte le corps existant inchangé)


def plan_actions(
    colliding_prs: Iterable[int],
    collisions: Iterable[PathCollision],
    title_by_number: dict[int, str],
    marker_by_number: dict[int, tuple[str, str] | None],
    resolved_on: str,
) -> list[PlannedAction]:
    """Planifie post/update/retract sur l'UNION `collidantes ∪ porteuses de
    marqueur`.

    Cette union est le correctif structurel de #13489 : itérer sur les seules
    PRs en collision rendait le retrait inatteignable (une PR résolue
    quittait l'ensemble d'itération, donc son commentaire périmé ne pouvait
    jamais être retiré) et les rafraîchissements aveugles (une PR encore en
    collision dont la voisine a changé gardait un commentaire nommant la
    mauvaise PR).
    """
    colliding_set = set(colliding_prs)
    candidates = sorted(colliding_set | set(marker_by_number))
    plans: list[PlannedAction] = []
    for number in candidates:
        existing = marker_by_number.get(number)
        if number in colliding_set:
            desired = render_comment(
                number,
                title_by_number.get(number, ""),
                collisions_for_pr(number, collisions),
            )
            if existing is None:
                plans.append(PlannedAction(number, "post", None, desired))
            elif existing[1] == desired:
                plans.append(PlannedAction(number, "none", existing[0], existing[1]))
            else:
                # inclut note de résolution -> avertissement vivant en cas de
                # re-collision
                plans.append(PlannedAction(number, "update", existing[0], desired))
        else:
            if existing is None:
                continue  # pas en collision, pas de marqueur : rien à dire
            if is_resolution_note(existing[1]):
                plans.append(PlannedAction(number, "none", existing[0], existing[1]))
            else:
                plans.append(PlannedAction(
                    number, "retract", existing[0],
                    render_resolution_comment(number, resolved_on),
                ))
    return plans


def label_target_numbers(strong: Iterable[PathCollision]) -> list[int]:
    """Les numéros de PR qui doivent porter le libellé `pr-overlap`.

    Le CŒUR PUR de l'étiquetage : l'organe garde l'écriture sur GitHub (le
    `gh label create`, le `gh pr edit --add-label`), le module garde la
    DÉCISION -- quelles PRs sont concernées. Les deux côtés de chaque paire
    FORTE sont concernés, sans doublon, dans l'ordre croissant.
    """
    return sorted({n for c in strong for n in (c.a_number, c.b_number)})


def _fmt_pairs(pairs: list[tuple[int, int]], limit: int = 8) -> str:
    """Rend les paires d'exclusion, plafonnées -- une ligne de 176 paires
    noierait le résumé."""
    shown = ", ".join(f"#{a}/#{b}" for a, b in pairs[:limit])
    if len(pairs) > limit:
        return f"({len(pairs)}) {shown}, ..."
    return shown


def _format_human_summary(result: ScanResult) -> str:
    lines = []
    n_weak = sum(1 for c in result.collisions if c.tier == TIER_WEAK)
    lines.append(
        f"scanned={result.total_prs_scanned} "
        f"(merged={result.merged_prs_scanned}) "
        f"distinct_paths={result.distinct_paths} "
        f"collisions={result.n_collisions} "
        f"(strong={len(result.strong_collisions)} "
        f"weak={n_weak} "
        f"terminal={len(result.terminal_collisions)})"
    )
    for c in result.collisions[:20]:
        lines.append(
            f"  [{c.tier}] #{c.a_number}/#{c.b_number} "
            f"paths={', '.join(c.shared_paths)}"
            + (f" issues={', '.join(f'#{i}' for i in c.common_issues)}"
               if c.common_issues else "")
        )
    if result.n_collisions > 20:
        lines.append(f"  ... and {result.n_collisions - 20} more (see JSON)")
    if result.stacked_pairs_excluded:
        lines.append(
            f"  stacked excluded: {_fmt_pairs(result.stacked_pairs_excluded)}"
        )
    if result.merged_pairs_excluded:
        lines.append(
            f"  both-merged excluded: "
            f"{_fmt_pairs(result.merged_pairs_excluded)}"
        )
    if result.merged_low_overlap_excluded:
        lines.append(
            f"  merged-side low-overlap excluded "
            f"(< {TERMINAL_MIN_OVERLAP_RATIO:.0%}): "
            f"{_fmt_pairs(result.merged_low_overlap_excluded)}"
        )
    return "\n".join(lines)
