#!/usr/bin/env python3
"""La couche de DECISION de la commande `generate_catalog` (#26364, tranche T7).

``scripts/notebook_tools/generate_catalog.py`` est l'organe : il parle a git
(le registre des renommages, les metadonnees forensiques, le sha de tete), au
disque (le scan des carnets, les deux artefacts du catalogue) et a la sortie.
Sa fonction ``main`` melangeait deux choses : les EFFETS et les DECISIONS.

Ce module ne parle a PERSONNE : il ne lit aucun fichier, n'ecrit aucun
fichier, n'appelle aucun sous-processus, ne consulte ni l'horloge ni le
journal. Il calcule des DECISIONS a partir de donnees recues en parametre et
rend les memes lignes, au meme octet, qu'avant l'extraction.

Ce qui est decide ici
---------------------
* le RAPPORT d'audit des renommages : les lignes publiees, dans l'ordre ;
* la POLITIQUE de panne des metadonnees git : les lignes d'erreur, le code
  de sortie, et la decision de poursuivre en mode degrade ;
* la FUSION des metadonnees git et des metadonnees forensiques : le
  forensique ne comble que les champs vides, et le sha de tete est rattache
  a chaque carnet ;
* la LIGNE de scan : le compte des carnets indexes et le detail des
  exclusions par motif ;
* l'ORDRE et les FILTRES des entrees ;
* le RESUME de statut (``--check``) : les compteurs et leur rendu ;
* la PUBLICATION : quels artefacts sont ecrits, et la ligne qui les nomme ;
* le VOCABULAIRE de la commande : les statuts et les maturites qu'elle sait
  filtrer sont aussi ceux que le resume publie.

Ce qui reste dans l'organe
--------------------------
* la SURFACE argv : le parseur, ses options et son aide -- le module
  propose les valeurs admises, l'organe les donne au parseur ;
* les LECTURES : le registre des renommages, les metadonnees git, les
  metadonnees forensiques, le sha de tete, le scan des carnets, le
  catalogue de ``main`` ;
* les ECRITURES : les deux artefacts du catalogue ;
* la SORTIE : les lignes rendues ici sont IMPRIMEES par l'organe, dans
  l'ordre ou le module les rend.

Un module propose, il ne fait pas autorite : ce module ne rend AUCUN code
de sortie, n'ecrit AUCUN fichier et n'imprime AUCUNE ligne.
``generate_catalog.main`` reste le seul point d'entree, et le seul a
parler au disque, a git et a la sortie.
"""
from __future__ import annotations

import json
from dataclasses import dataclass
from typing import Any, Mapping, Sequence

#: Les statuts que la commande sait filtrer (option ``--status``) et que le
#: resume de statut (``--check``) publie. Meme liste pour les deux : un
#: statut filtrable mais absent du resume serait une surprise.
STATUS_VALUES = ("READY", "DEMO", "RESEARCH", "BROKEN")

#: Les maturites que la commande sait filtrer (option ``--maturity``) et que
#: le resume de statut publie.
MATURITY_VALUES = ("PRODUCTION", "BETA", "TEMPLATE", "ALPHA", "DRAFT")

#: Le nom du JSON publie par la commande.
JSON_FILENAME = "COURSE_CATALOG.generated.json"

#: Le nom de la page Markdown publiee par la commande.
MARKDOWN_FILENAME = "COURSE_CATALOG.generated.md"

#: La mention de la ligne de scan : elle dit ou la regle d'exclusion est
#: decrite, pour que l'ecart arbre/catalogue se reconcilie sans document
#: humain.
SCAN_RULE_REFERENCE = "(cf scripts/notebook_tools/README.md, Catalogue)"


# ---------------------------------------------------------------------------
# 1. LA PANNE DES METADONNEES GIT -- le refus ou le degrade
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class GitFailureDecision:
    """Ce que l'organe fait quand les metadonnees git manquent.

    ``exit_code`` : le code de sortie a rendre -- ``None`` signifie « ne
    pas quitter » ; ``stderr_lines`` : les lignes d'erreur a publier, dans
    l'ordre ; ``continue_degraded`` : la commande poursuit-elle avec des
    metadonnees vides ?
    """

    exit_code: int | None
    stderr_lines: tuple[str, ...]
    continue_degraded: bool


def git_metadata_error_line(exc_text: str) -> str:
    """La ligne d'erreur qui ouvre le refus des metadonnees git.

    Le motif de la panne est nomme : « git a echoue » ne dit pas si le
    depot est absent, si `git` manque ou si l'historique est coupe.
    """
    return f"ERREUR: metadonnees git indisponibles -- {exc_text}"


def audit_git_failure(exc_text: str) -> GitFailureDecision:
    """L'audit des renommages sans metadonnees git : refus net, exit 2.

    L'audit ne peut rien dire de utile sans le registre des renommages :
    mieux vaut un echec net qu'un rapport vide lu comme un rapport
    complet.
    """
    return GitFailureDecision(
        exit_code=2,
        stderr_lines=(git_metadata_error_line(exc_text),),
        continue_degraded=False,
    )


def catalog_git_failure(
    exc_text: str,
    *,
    allow_degraded_git: bool,
) -> GitFailureDecision:
    """La generation sans metadonnees git : refuser, ou poursuivre en degrade.

    Sans ``--allow-degraded-git``, la commande n'ecrit AUCUN catalogue : un
    catalogue vert et faux est pire qu'un echec (#14831). Avec l'option,
    elle poursuit avec des metadonnees vides -- et le dit sur stderr, pour
    que la lecture sache ce qu'elle lit.
    """
    lignes = [
        git_metadata_error_line(exc_text),
        "  Sans elles, chaque notebook perd last_validation/last_validator, "
        "scientific_review retombe a UNREVIEWED, et _merge_curated_fields "
        "restaure justement les deux champs qui auraient revele la panne "
        "(#14831). Le catalogue produit serait vert et faux.",
    ]
    if not allow_degraded_git:
        lignes.append(
            "  Abandon sans ecrire de catalogue. Utiliser --allow-degraded-git "
            "pour generer malgre tout (hors depot git, par exemple).",
        )
        return GitFailureDecision(
            exit_code=2,
            stderr_lines=tuple(lignes),
            continue_degraded=False,
        )
    lignes.append(
        "  --allow-degraded-git: poursuite avec des metadonnees git vides.",
    )
    return GitFailureDecision(
        exit_code=None,
        stderr_lines=tuple(lignes),
        continue_degraded=True,
    )


# ---------------------------------------------------------------------------
# 2. LE RAPPORT D'AUDIT DES RENOMMAGES -- les lignes publiees
# ---------------------------------------------------------------------------


def audit_report_lines(report: Mapping[str, Any]) -> list[str]:
    """Le rapport d'audit des renommages, ligne par ligne.

    L'ordre est FIXE : le lecteur compare deux passages sur le meme
    registre, et les listes (non raccordes, orphelins) sont les seules
    parties qui varient d'un passage a l'autre.
    """
    lignes = [
        "=== AUDIT DU RACCORD DES RENOMMAGES ===",
        f"cibles du registre (carnets presents) : {report['cibles']}",
        f"AVANT -- premiere revision posterieure au renommage : {report['avant']}",
        f"APRES -- premiere revision posterieure au renommage : {report['apres']}",
        f"cibles sans aucune revision dans l'historique brut : {report['sans_revision']}",
        f"renommages NON RACCORDES : {len(report['non_raccordes'])}",
    ]
    lignes.extend(f"    {rel}" for rel in report["non_raccordes"])
    lignes.append(
        "renommages ORPHELINS (aucun carnet actuel identifiable) : "
        f"{len(report['orphelins'])}"
    )
    lignes.extend(f"    {rel}" for rel in report["orphelins"])
    return lignes


# ---------------------------------------------------------------------------
# 3. LA FUSION DES METADONNEES -- git, forensique, sha de tete
# ---------------------------------------------------------------------------


def merge_git_metadata(
    git_meta: Mapping[str, Mapping[str, Any]],
    forensic_meta: Mapping[str, Mapping[str, Any]],
    head_sha: str,
) -> dict[str, dict[str, Any]]:
    """Les metadonnees git, completees par les metadonnees forensiques.

    Le forensique ne comble que les champs ABSENTS ou VIDES : un champ deja
    renseigne par git -- meme ancien -- n'est pas ecrase. Le sha de tete est
    rattache a TOUS les carnets : le depot est un, le sha aussi.

    Les entrees des deux sources sont copiees : la fusion ne modifie pas
    les dicts recus, elle en rend d'autres, egaux.
    """
    fusion: dict[str, dict[str, Any]] = {
        rel: dict(champs) for rel, champs in git_meta.items()
    }
    for rel, champs in forensic_meta.items():
        cible = fusion.setdefault(rel, {})
        for cle, valeur in champs.items():
            if cle not in cible or not cible.get(cle):
                cible[cle] = valeur
        cible["head_sha"] = head_sha
    for champs in fusion.values():
        champs["head_sha"] = head_sha
    return fusion


# ---------------------------------------------------------------------------
# 4. LA LIGNE DE SCAN -- le compte et le detail des exclusions
# ---------------------------------------------------------------------------


def scan_summary_lines(
    entry_count: int,
    exclusions: Mapping[str, int],
) -> list[str]:
    """La ligne de scan et le detail des exclusions, par motif.

    Les motifs sont classes par compte DECROISSANT, puis par motif : deux
    scans sur le meme depot rendent les memes lignes, dans le meme ordre.
    """
    total = sum(exclusions.values())
    lignes = [
        f"Scan: {entry_count} notebooks indexes, "
        f"{total} exclus par la regle {SCAN_RULE_REFERENCE}",
    ]
    for motif, compte in sorted(exclusions.items(), key=lambda kv: (-kv[1], kv[0])):
        lignes.append(f"  excluded {compte:>4}  {motif}")
    return lignes


# ---------------------------------------------------------------------------
# 5. L'ORDRE ET LES FILTRES DES ENTREES
# ---------------------------------------------------------------------------


def order_entries(entries: Sequence[Mapping[str, Any]]) -> list[dict[str, Any]]:
    """Les entrees triees par chemin.

    Le tri est STABLE : deux entrees de meme chemin gardent l'ordre de
    l'appelant. C'est la meme regle que le rendu de la page
    (``catalog_markdown_report.order_entries``) : le JSON et la page
    decrivent le meme catalogue, dans le meme ordre.
    """
    return sorted(entries, key=lambda e: e.get("path", ""))


def filter_entries(
    entries: Sequence[Mapping[str, Any]],
    *,
    status: str | None = None,
    maturity: str | None = None,
) -> list[dict[str, Any]]:
    """Les entrees qui passent les filtres demandes.

    Le filtre de statut exige un champ PRESENT : une entree sans statut
    est une donnee incomplete, elle echoue plutot que de disparaitre en
    silence. Le filtre de maturite compare un champ ABSENT comme un
    champ vide.
    """
    retenues = list(entries)
    if status:
        retenues = [e for e in retenues if e["status"] == status]
    if maturity:
        retenues = [e for e in retenues if e.get("maturity") == maturity]
    return retenues


# ---------------------------------------------------------------------------
# 6. LE RESUME DE STATUT (`--check`) -- les compteurs et leur rendu
# ---------------------------------------------------------------------------


def status_counts(
    entries: Sequence[Mapping[str, Any]],
) -> tuple[dict[str, int], dict[str, int]]:
    """Les compteurs par statut et par maturite.

    Une entree sans maturite est comptee sous ``UNKNOWN`` : la ligne du
    resume doit porter un compte, pas un trou. Une entree sans statut
    echoue : le statut est une donnee du catalogue, pas une option.
    """
    statuts: dict[str, int] = {}
    maturites: dict[str, int] = {}
    for entree in entries:
        statut = entree["status"]
        statuts[statut] = statuts.get(statut, 0) + 1
        maturite = entree.get("maturity", "UNKNOWN")
        maturites[maturite] = maturites.get(maturite, 0) + 1
    return statuts, maturites


def status_summary_lines(entries: Sequence[Mapping[str, Any]]) -> list[str]:
    """Le resume de statut (``--check``), ligne par ligne.

    Les compteurs sont lus dans l'ordre FIXE des statuts et des maturites :
    une valeur inconnue n'a pas de ligne, mais elle reste comptee dans le
    total -- le resume dit la taille du catalogue, pas la taille d'une
    liste fermee.
    """
    statuts, maturites = status_counts(entries)
    total = len(entries)
    lignes = [
        "",
        f"Catalog Status Summary ({total} notebooks)",
        "=" * 40,
    ]
    for statut in STATUS_VALUES:
        lignes.append(f"  {statut:<12} {statuts.get(statut, 0):>4}")
    lignes.append("-" * 40)
    for maturite in MATURITY_VALUES:
        lignes.append(f"  {maturite:<12} {maturites.get(maturite, 0):>4}")
    lignes.append("=" * 40)
    lignes.append(f"  {'TOTAL':<12} {total:>4}")
    return lignes


# ---------------------------------------------------------------------------
# 7. LA PUBLICATION -- quels artefacts, et la ligne qui les nomme
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Publication:
    """Un artefact publie par la commande, et la ligne qui le nomme.

    ``kind`` vaut ``json`` ou ``md`` : l'organe sait alors ce qu'il doit
    ecrire, le module ne sait rien du disque.
    """

    kind: str
    path: str
    message: str


def publication_plan(
    *,
    json_path: str,
    md_path: str,
    json_only: bool,
    md_only: bool,
    entry_count: int,
) -> list[Publication]:
    """Les artefacts a ecrire, dans l'ordre, et la ligne qui les nomme.

    ``--json-only`` et ``--md-only`` se coupent : demandes ensemble, ils
    n'ecrivent rien du tout. Le plan est rendu dans l'ordre de publication
    -- le JSON d'abord, la page ensuite.
    """
    plan: list[Publication] = []
    if not md_only:
        plan.append(
            Publication(
                kind="json",
                path=json_path,
                message=f"JSON: {json_path} ({entry_count} entries)",
            )
        )
    if not json_only:
        plan.append(
            Publication(
                kind="md",
                path=md_path,
                message=f"MD:  {md_path}",
            )
        )
    return plan


def catalog_json_bytes(entries: Sequence[Mapping[str, Any]]) -> bytes:
    """Le JSON publie, encode en UTF-8.

    ``ensure_ascii=False`` : les titres accentues restent lisibles dans le
    fichier publie. ``indent=2`` : le catalogue est relu par des humains
    autant que par des machines.
    """
    return json.dumps(entries, indent=2, ensure_ascii=False).encode("utf-8")
