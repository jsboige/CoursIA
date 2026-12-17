#!/usr/bin/env python3
"""check_distillation_archival_order.py — ordre redaction / archivage des distillations.

Classe de defaut visee (#21858, regle ``bibliography-hygiene.md`` « lire avant
d'attribuer », #21848) : un livrable de distillation est redige **avant** que sa
publication source n'atterrisse dans le gisement bibliographique, et n'est
jamais relu contre elle ensuite.

Cas fondateur : le carnet ICT-36c (#20668) est committe le 2026-10-14 a 05:46Z,
son papier est archive a 06:08Z ; deux attributions au papier sont fausses. Les
trois reviewers etaient verts (NanoClaw, Hermes, APPROVE du coordinateur) : aucun
n'a compare le livrable au PDF, parce qu'a l'heure de la review le PDF n'existait
pas encore dans le gisement.

L'audit de #21858 a rejoue la mesure a la main sur 137 paires PR x issue x
papier et trouve **13 PRs redigees avant l'archivage** et **50 PRs a source
absente**. Il conclut lui-meme que la mesure est rejouable et souhaite cet
organe (« Si la mesure se revele repetable, un organe ``scripts/audit/`` qui la
rejoue est bienvenu, en PR separee »).

## Ce que l'organe mesure

Deux causes MECANIQUES, et elles seules :

1. **Presence de la source** — le PDF cite dans le fil de l'issue ou de la PR
   existe-t-il dans le gisement ?
2. **Ordre** — le premier commit de la PR precede-t-il la date d'archivage ?

Il ne juge **pas** les attributions : confronter chaque phrase au PDF
(``pdftotext`` + grep du terme attribue + page citee) demande une lecture, que
la regle place explicitement du cote humain. Un ``CONFORME`` de cet organe dit
« la source etait la, et l'ordre est bon » — jamais « les attributions sont
justes ».

## Verdicts

| Verdict | Sens |
|---|---|
| ``CONFORME`` | source presente, et premier commit posterieur a l'archivage (+ tolerance) |
| ``ECART_ORDRE`` | source presente, mais le livrable a ete redige avant l'archivage par plus que la tolerance |
| ``SOURCE_ABSENTE`` | le PDF cite n'est pas dans le gisement : regle 1 de la regle violee, depot a demander |
| ``INDETERMINE`` | une des deux dates est illisible (pas de commit lisible, pas d'archivage datable) |
| ``UMBRELLE`` | l'issue cite plus de ``MAX_SOURCES_LIVRABLE`` papiers : c'est un conteneur (audit, EPIC), la paire ne mesure rien et sort du decompte |

## Priorite de la source : le livrable d'abord

Les citations sont lues dans les textes de la **PR** ; le fil de l'issue n'est
qu'un repli, et ``origine_source`` dit lequel a servi. Mesure du 29/10 : sans
cette priorite, trois PRs correctes de #21858 — qui citent chacune leur papier
dans leur corps — etaient appariees au papier du fil de l'issue d'audit, donc a
une source qui n'etait pas la leur. Et quand un livrable cite **deux** papiers
(distillation en deux parties, #21875), l'ordre doit tenir pour **les deux** :
c'est la plus tardive des archives qui fait foi.

## Dates, et pourquoi deux provenances

L'archivage se date de deux facons, dans cet ordre :

1. le commentaire ``[INFO] archivage`` du fil, quand il porte une date ISO —
   c'est la parole de la lane qui a archive ;
2. a defaut, le ``ctime`` du fichier.

Le ``ctime`` n'a pas le meme sens partout : sous Windows c'est la **creation**
(mesure de l'audit, fiable au fichier pres) ; sous POSIX c'est le **changement
d'inode**, qu'une copie ou une synchro GDrive peut faire avancer. Le rapport
nomme donc toujours la provenance retenue (``archivage_provenance``), pour
qu'un ``ECART_ORDRE`` fonde sur un ``ctime`` POSIX se discute au lieu de se
croire.

Tolerance par defaut : **180 s**. Mesure de l'audit — sur les trois cas ou le
commentaire et le ``ctime`` sont tous deux disponibles, l'ecart va jusqu'a 3 min
(Subramani : ``ctime`` 06:07:58Z, commentaire 06:08:10Z).

## Usage

    py scripts/audit/check_distillation_archival_order.py --self-test
    py scripts/audit/check_distillation_archival_order.py --since 2026-09-01
    py scripts/audit/check_distillation_archival_order.py --since 2026-09-01 \\
        --gisement "G:/Mon Drive/MyIA/IA/Bibliographie IA" --json
    py scripts/audit/check_distillation_archival_order.py --paires paires.json

Codes de sortie : ``0`` mesure faite (quel que soit le verdict), ``1`` self-test
en echec, ``3`` instrument indisponible (``gh`` absent, gisement absent, reseau).
Un ``3`` est une **question**, jamais un « aucune distillation fautive » : sans
instrument, l'organe ne mesure rien et le dit.
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
from dataclasses import dataclass, field
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Iterable, Sequence

# La couche PURE de verdict vit dans le module voisin (#26364, T7). Le dossier
# de l'organe est mis en tete de sys.path pour que l'import flat fonctionne
# aussi quand l'organe est charge par chemin (tests, harnais).
_AUDIT_DIR = Path(__file__).resolve().parent
if str(_AUDIT_DIR) not in sys.path:
    sys.path.insert(0, str(_AUDIT_DIR))

# Les noms extraits restent exposes dans l'espace de noms de l'organe : le
# comportement observable de l'organe ne change pas.
from distillation_archival_verdict import (  # noqa: E402
    _DELIMITANTS,
    _LONGUEUR_MAX_CITATION,
    _RE_ISO,
    _RE_PDF,
    CONFORME,
    ECART_ORDRE,
    INDETERMINE,
    MAX_SOURCES_LIVRABLE,
    SEUIL_TITRE,
    SOURCE_ABSENTE,
    TOLERANCE_S,
    UMBRELLE,
    _couverture,
    _iso,
    _sans_suffixe,
    classer,
    classer_sources,
    date_iso,
    extraire_chemins_pdf,
    indexer_chemins,
    jetons,
    normaliser,
    rendre_rapport,
    resoudre_source,
    resoudre_sources,
    score_titre,
)

MARQUEURS_ISSUE = ("[Distillation]", "[Veille→Distillation]", "[Veille->Distillation]")


# --------------------------------------------------------------------------
# Resolution de la source : parcours disque de l'organe
# --------------------------------------------------------------------------

def indexer_gisement(gisement: Path) -> dict[str, Path]:
    """Index basename normalise -> chemin, pour tous les PDF du gisement.

    Seul le parcours disque reste ici ; la construction de l'index est la
    fonction pure ``indexer_chemins`` du module de verdict.
    """
    if not gisement.is_dir():
        return {}
    return indexer_chemins(gisement.rglob("*.pdf"))


# --------------------------------------------------------------------------
# Dates
# --------------------------------------------------------------------------

def date_archivage_commentaire(commentaires: Iterable[str]) -> datetime | None:
    """Date ISO portee par un commentaire ``[INFO] archivage``, s'il y en a une seule.

    Deux dates contradictoires ne se departagent pas mecaniquement : on rend
    ``None`` plutot que d'en choisir une, et le rapport retombe sur le ``ctime``.
    """
    dates: list[datetime] = []
    for corps in commentaires:
        texte = corps or ""
        if "[INFO] archivage" not in texte.lower() and "archivage" not in texte.lower():
            continue
        for m in _RE_ISO.finditer(texte):
            d = date_iso(m.group(0))
            if d is not None and d not in dates:
                dates.append(d)
    return dates[0] if len(dates) == 1 else None


def date_ctime(chemin: Path) -> datetime | None:
    """``ctime`` du fichier, en UTC explicite.

    Sous Windows : date de creation (mesure de l'audit). Sous POSIX : date de
    changement d'inode — le rapport le dit, il ne le corrige pas.
    """
    try:
        return datetime.fromtimestamp(os.stat(chemin).st_ctime, tz=timezone.utc)
    except OSError:
        return None


# --------------------------------------------------------------------------
# Classement
# --------------------------------------------------------------------------

@dataclass
class Mesure:
    """Resultat d'une paire PR x issue x papier(s)."""

    issue: int | None
    pr: int | None
    titre: str = ""
    premier_commit: datetime | None = None
    archivage: datetime | None = None
    archivage_provenance: str = "aucune"
    sources: list[dict[str, Any]] = field(default_factory=list)
    origine_source: str = "aucune"
    verdict: str = INDETERMINE

    @property
    def source(self) -> dict[str, Any]:
        """Source principale — compatibilite d'affichage et de rapport."""
        if self.sources:
            return {"trouvee": True, **self.sources[0]}
        return {"trouvee": False, "methode": "aucune", "chemin": None, "score": 0.0}

    def as_dict(self) -> dict[str, Any]:
        return {
            "issue": self.issue,
            "pr": self.pr,
            "titre": self.titre,
            "premier_commit": _iso(self.premier_commit),
            "archivage": _iso(self.archivage),
            "archivage_provenance": self.archivage_provenance,
            "origine_source": self.origine_source,
            "source_trouvee": bool(self.sources),
            "source_methode": self.source.get("methode"),
            "source_chemin": self.source.get("chemin"),
            "source_score": self.source.get("score"),
            "sources": [
                {**s, "archivage": _iso(s.get("archivage"))} if "archivage" in s else dict(s)
                for s in self.sources
            ],
            "verdict": self.verdict,
        }


def mesurer_paire(
    issue: int | None,
    pr: int | None,
    texte_fil: Sequence[str],
    premier_commit: datetime | None,
    index: dict[str, Path],
    commentaires: Sequence[str] = (),
    titre: str = "",
    tolerance_s: int = TOLERANCE_S,
    texte_livrable: Sequence[str] = (),
) -> Mesure:
    """Assemble une mesure complete pour une paire, sans reseau ni disque hors index.

    **Priorite de la source : le livrable d'abord.** Les citations sont lues
    dans les textes de la PR ; le fil de l'issue n'est qu'un repli, et
    ``origine_source`` dit lequel a servi. Mesure du 29/10 sur #21858 : sans
    cette priorite, quatre PRs correctes (qui citent chacune leur papier dans
    leur corps) etaient appariees au papier cite par l'issue d'audit — une issue
    qui en cite des dizaines, donc une source fausse, et un verdict qui ne
    mesurait plus rien.
    """
    sources: list[dict[str, Any]] = []
    origine = "aucune"
    if texte_livrable:
        sources = resoudre_sources(index, extraire_chemins_pdf(texte_livrable), titre=titre)
        if sources:
            origine = "livrable"
    if not sources:
        sources = resoudre_sources(
            index, extraire_chemins_pdf(texte_fil), titre=titre,
            limite=MAX_SOURCES_LIVRABLE + 1,
        )
        if sources:
            origine = "fil"

    # Un fil qui cite une foule de papiers est un conteneur (audit, EPIC), pas
    # un livrable : mesurer « l'ordre » d'un audit n'a pas de sens, et ses
    # lignes fausseraient le decompte des defauts. On le declare.
    if origine == "fil" and len(sources) > MAX_SOURCES_LIVRABLE:
        return Mesure(
            issue=issue, pr=pr, titre=titre, premier_commit=premier_commit,
            sources=sources[:MAX_SOURCES_LIVRABLE], origine_source=origine,
            verdict=UMBRELLE,
        )

    provenance = "aucune"
    datations: list[tuple[datetime | None, str]] = []
    if sources:
        date_commentaire = date_archivage_commentaire(commentaires)
        for source in sources:
            if date_commentaire is not None:
                source["archivage"], source["provenance"] = date_commentaire, "commentaire"
            else:
                date = date_ctime(Path(source["chemin"]))
                source["archivage"], source["provenance"] = date, ("ctime" if date else "aucune")
            datations.append((source["archivage"], source["provenance"]))
        provs = {p for _d, p in datations if p != "aucune"}
        provenance = provs.pop() if len(provs) == 1 else ("mixte" if provs else "aucune")

    dates = [d for d, _p in datations if d is not None]
    verdict = classer_sources(premier_commit, datations, tolerance_s)
    return Mesure(
        issue=issue,
        pr=pr,
        titre=titre,
        premier_commit=premier_commit,
        archivage=max(dates) if dates else None,
        archivage_provenance=provenance,
        sources=sources,
        origine_source=origine,
        verdict=verdict,
    )


# --------------------------------------------------------------------------
# Mode live (gh + gisement)
# --------------------------------------------------------------------------

def _gh(args: Sequence[str], timeout: int = 60) -> Any:
    """Appelle ``gh`` et rend le JSON decode. Leve ``RuntimeError`` si muet."""
    try:
        sortie = subprocess.run(
            ["gh", *args], capture_output=True, text=True, timeout=timeout, encoding="utf-8"
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise RuntimeError(f"gh injoignable : {exc}") from exc
    if sortie.returncode != 0:
        raise RuntimeError(f"gh rc={sortie.returncode} : {(sortie.stderr or '').strip()[:300]}")
    try:
        return json.loads(sortie.stdout)
    except json.JSONDecodeError as exc:
        raise RuntimeError(f"gh : sortie non-JSON ({exc})") from exc


def issues_distillation(since: str, limite: int = 400) -> list[dict[str, Any]]:
    """Issues portant un marqueur de distillation, modifiees depuis ``since``."""
    sortie = _gh([
        "issue", "list", "--state", "all", "--limit", str(limite),
        "--search", f"updated:>={since}",
        "--json", "number,title,body,comments",
    ])
    retenues = []
    for issue in sortie:
        corpus = f"{issue.get('title') or ''}\n{issue.get('body') or ''}"
        corpus += "\n" + "\n".join((c.get("body") or "") for c in issue.get("comments") or [])
        if any(m in corpus for m in MARQUEURS_ISSUE):
            retenues.append(issue)
    return retenues


def prs_mergees_citant(issue: int, since: str) -> list[dict[str, Any]]:
    """PRs mergees citant ``#N``, dans la fenetre."""
    return _gh([
        "pr", "list", "--state", "merged", "--limit", "30",
        "--search", f"#{issue} merged:>={since}",
        "--json", "number,title,body,mergedAt,comments",
    ])


def premier_commit(pr: int) -> datetime | None:
    """Date du premier commit de la PR, au sens de ``min(committedDate)``."""
    detail = _gh(["pr", "view", str(pr), "--json", "commits"])
    dates = [date_iso(c.get("committedDate") or "") for c in detail.get("commits") or []]
    lisibles = [d for d in dates if d is not None]
    return min(lisibles) if lisibles else None


# --------------------------------------------------------------------------
# Self-test
# --------------------------------------------------------------------------

def self_test() -> int:
    """Controles synthetiques, positifs ET negatifs. Rend 0 si tout passe."""
    echecs: list[str] = []

    def attendre(nom: str, obtenu: Any, voulu: Any) -> None:
        if obtenu != voulu:
            echecs.append(f"{nom} : obtenu {obtenu!r}, voulu {voulu!r}")

    # -- normalisation
    attendre("normaliser accents", normaliser("Trèfle"), "trefle")
    attendre("normaliser separateurs", normaliser("a-b_c.d"), "a b c d")

    # -- score de titre
    attendre(
        "score titre present",
        score_titre("2026 michael and kenta trefoil knots in algebraic geometry",
                    "Trefoil knots in algebraic geometry") >= SEUIL_TITRE,
        True,
    )
    attendre(
        "score titre absent",
        score_titre("2026 sona team sona technical report", "Trefoil knots in algebraic geometry") >= SEUIL_TITRE,
        False,
    )

    # -- chemins cites : noms de fichiers a espaces, basename garde
    chemins = extraire_chemins_pdf([
        "PDF archive `Hidden-Phenomena/2026 - Michael and Kenta - Trefoil.pdf` (31 p.)",
        "et une seconde mention `2026 - Michael and Kenta - Trefoil.pdf`",
    ])
    attendre("chemins dedoublonnes", len(chemins), 1)
    attendre("basename conserve les espaces", chemins[0], "2026 - Michael and Kenta - Trefoil.pdf")
    # citation en prose nue : le preambule est absorbe par la resolution, pas ici
    nu = extraire_chemins_pdf(["voir Sona Technical Report - arXiv 2608.11015.pdf"])
    attendre("citation nue non vide", bool(nu and nu[0].endswith(".pdf")), True)

    # -- dates
    attendre("iso Z", _iso(date_iso("2026-10-14T06:08Z")), "2026-10-14T06:08:00Z")
    attendre("iso decalage", _iso(date_iso("2026-10-14T08:08+02:00")), "2026-10-14T06:08:00Z")
    attendre("iso sans fuseau refusee", date_iso("2026-10-14 06:08"), None)
    attendre("iso illisible", date_iso("pas une date"), None)

    # -- archivage par commentaire : une seule date => retenue
    attendre(
        "commentaire une date",
        _iso(date_archivage_commentaire(["[INFO] archivage fait a 2026-10-14T06:08:10Z"])),
        "2026-10-14T06:08:10Z",
    )
    # deux dates contradictoires => pas de choix mecanique
    attendre(
        "commentaire deux dates",
        date_archivage_commentaire([
            "[INFO] archivage a 2026-10-14T06:08:10Z",
            "[INFO] archivage corrige a 2026-10-15T09:00:00Z",
        ]),
        None,
    )
    attendre("commentaire sans marqueur", date_archivage_commentaire(["rien a voir"]), None)

    # -- classement : les cinq branches, dont le cas fondateur
    t0 = date_iso("2026-10-14T05:46:00Z")
    attendre("ecart (cas fondateur ICT-36c)", classer(t0, date_iso("2026-10-14T06:08:00Z"), True), ECART_ORDRE)
    attendre("conforme (archivage avant redaction)", classer(date_iso("2026-10-18T17:08:00Z"), date_iso("2026-10-18T13:55:00Z"), True), CONFORME)
    attendre("tolerance 12 s", classer(date_iso("2026-10-14T06:07:58Z"), date_iso("2026-10-14T06:08:10Z"), True), CONFORME)
    attendre("tolerance borne exacte", classer(date_iso("2026-10-14T06:05:00Z"), date_iso("2026-10-14T06:08:00Z"), True), CONFORME)
    attendre("tolerance depassee d'une seconde", classer(date_iso("2026-10-14T06:04:59Z"), date_iso("2026-10-14T06:08:00Z"), True), ECART_ORDRE)
    attendre("source absente prime", classer(t0, None, False), SOURCE_ABSENTE)
    attendre("date manquante => indetermine", classer(None, date_iso("2026-10-14T06:08:00Z"), True), INDETERMINE)

    # -- resolution de source sur un gisement synthetique
    import tempfile

    with tempfile.TemporaryDirectory() as tmp:
        racine = Path(tmp)
        (racine / "MachineLearning").mkdir()
        cible = racine / "MachineLearning" / "2026 - Sona Team et al - Sona Technical Report - arXiv 2608.11015.pdf"
        cible.write_bytes(b"%PDF-1.4 synthetique")
        index = indexer_gisement(racine)
        attendre("index gisement", len(index), 1)

        par_nom = resoudre_source(index, ["Sona Technical Report - arXiv 2608.11015.pdf"])
        attendre("source par nom cite elide", par_nom["trouvee"], True)
        attendre("methode nom_cite", par_nom["methode"], "nom_cite")

        par_chemin = resoudre_source(
            index,
            ["G:\\Mon Drive\\MyIA\\IA\\Bibliographie IA\\MachineLearning\\"
             "2026 - Sona Team et al - Sona Technical Report - arXiv 2608.11015.pdf"],
        )
        attendre("source par chemin absolu", par_chemin["trouvee"], True)

        cite_trop_court = resoudre_source(index, ["report.pdf"])
        attendre("citation d'un seul jeton refusee", cite_trop_court["trouvee"], False)

        par_titre = resoudre_source(index, [], titre="Sona Technical Report")
        attendre("source par titre", par_titre["trouvee"], True)
        attendre("methode titre", par_titre["methode"], "titre")

        absente = resoudre_source(index, ["papier jamais depose.pdf"], titre="Un titre sans rapport aucun")
        attendre("source absente", absente["trouvee"], False)

        mesure = mesurer_paire(
            issue=19438, pr=19438, texte_fil=["voir Sona Technical Report - arXiv 2608.11015.pdf"],
            premier_commit=date_iso("2026-10-06T05:34:00Z"), index=index,
            commentaires=["[INFO] archivage a 2026-10-06T10:27:00Z"],
        )
        attendre("mesure verdict", mesure.verdict, ECART_ORDRE)
        attendre("mesure origine", mesure.origine_source, "fil")
        attendre("mesure provenance", mesure.archivage_provenance, "commentaire")
        attendre("mesure date archivage", _iso(mesure.archivage), "2026-10-06T10:27:00Z")

        # Le livrable passe avant le fil : deux textes qui citent deux papiers
        # differents doivent resoudre sur celui du livrable.
        priorite = mesurer_paire(
            issue=21858, pr=21888,
            texte_fil=["le fil cite Sona Technical Report - arXiv 2608.11015.pdf"],
            texte_livrable=["la PR cite Sona Technical Report - arXiv 2608.11015.pdf"],
            premier_commit=date_iso("2026-10-21T19:36:36Z"), index=index,
        )
        attendre("priorite livrable", priorite.origine_source, "livrable")

        # Conteneur : trop de papiers cites par le fil, on declare au lieu de mesurer.
        for i in range(MAX_SOURCES_LIVRABLE + 1):
            (racine / "MachineLearning" / f"2026 - Auteur {i} - Papier {i} sur un sujet.pdf").write_bytes(b"%PDF-1.4")
        index_large = indexer_gisement(racine)
        conteneur = mesurer_paire(
            issue=21858, pr=22896,
            texte_fil=[f"2026 - Auteur {i} - Papier {i} sur un sujet.pdf" for i in range(MAX_SOURCES_LIVRABLE + 1)],
            premier_commit=date_iso("2026-10-27T06:32:57Z"), index=index_large,
        )
        attendre("conteneur declare UMBRELLE", conteneur.verdict, UMBRELLE)

    if echecs:
        print(f"SELFTEST ECHEC ({len(echecs)})")
        for e in echecs:
            print(f"  - {e}")
        return 1
    print("SELFTEST OK (normalisation, score, chemins, dates, 6 verdicts, priorite livrable, gisement synthetique)")
    return 0


# --------------------------------------------------------------------------
# Rapport : le rendu vit dans le module de verdict (rendre_rapport)
# --------------------------------------------------------------------------

def main(argv: Sequence[str] | None = None) -> int:
    parseur = argparse.ArgumentParser(
        description="Ordre redaction / archivage des livrables de distillation (#21858)."
    )
    parseur.add_argument("--self-test", action="store_true", help="controles synthetiques puis sortie")
    parseur.add_argument("--since", default="", help="fenetre, date ISO (ex. 2026-09-01)")
    parseur.add_argument("--gisement", default=os.environ.get("BIBLIO_GISEMENT", ""), help="racine du gisement bibliographique")
    parseur.add_argument("--paires", default="", help="fichier JSON de paires a rejouer hors ligne")
    parseur.add_argument("--limit", type=int, default=40, help="nombre max d'issues examinees")
    parseur.add_argument("--tolerance", type=int, default=TOLERANCE_S, help="tolerance d'ordre, en secondes")
    parseur.add_argument("--json", action="store_true", help="sortie machine")
    args = parseur.parse_args(argv)

    if args.self_test:
        return self_test()

    if args.paires:
        donnees = json.loads(Path(args.paires).read_text(encoding="utf-8"))
        gisement = Path(args.gisement) if args.gisement else None
        index = indexer_gisement(gisement) if gisement else {}
        mesures = []
        for p in donnees:
            mesures.append(mesurer_paire(
                issue=p.get("issue"), pr=p.get("pr"),
                texte_fil=p.get("textes") or [],
                premier_commit=date_iso(p.get("premier_commit") or ""),
                index=index,
                commentaires=p.get("commentaires") or [],
                titre=p.get("titre") or "",
                tolerance_s=args.tolerance,
            ))
        _rendre(mesures, args.json)
        return 0

    if not args.since:
        parseur.error("--since ou --self-test ou --paires est requis")
    if not args.gisement:
        parseur.error("--gisement (ou BIBLIO_GISEMENT) est requis pour mesurer la presence des sources")

    gisement = Path(args.gisement)
    if not gisement.is_dir():
        print(f"INSTRUMENT INDISPONIBLE : gisement absent -> {gisement}", file=sys.stderr)
        return 3
    index = indexer_gisement(gisement)
    if not index:
        print(f"INSTRUMENT INDISPONIBLE : aucun PDF sous {gisement}", file=sys.stderr)
        return 3

    mesures: list[Mesure] = []
    try:
        issues = issues_distillation(args.since)[: args.limit]
        for issue in issues:
            commentaires = [c.get("body") or "" for c in issue.get("comments") or []]
            texte_issue = [issue.get("title") or "", issue.get("body") or "", *commentaires]
            for pr in prs_mergees_citant(int(issue["number"]), args.since):
                texte_pr = [pr.get("body") or ""] + [c.get("body") or "" for c in pr.get("comments") or []]
                mesures.append(mesurer_paire(
                    issue=int(issue["number"]),
                    pr=int(pr["number"]),
                    texte_fil=texte_issue,
                    texte_livrable=texte_pr,
                    premier_commit=premier_commit(int(pr["number"])),
                    index=index,
                    commentaires=commentaires,
                    titre=issue.get("title") or "",
                    tolerance_s=args.tolerance,
                ))
    except RuntimeError as exc:
        print(f"INSTRUMENT INDISPONIBLE : {exc}", file=sys.stderr)
        return 3

    _rendre(mesures, args.json)
    return 0


def _rendre(mesures: Sequence[Mesure], en_json: bool) -> None:
    if en_json:
        print(json.dumps([m.as_dict() for m in mesures], ensure_ascii=False, indent=2))
    else:
        print(rendre_rapport(mesures))


if __name__ == "__main__":
    sys.exit(main())
