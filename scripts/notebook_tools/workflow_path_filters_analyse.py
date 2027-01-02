#!/usr/bin/env python3
"""Analyse des filtres de chemin des workflows GitHub Actions (#26364, tranche T7).

`scripts/notebook_tools/audit_workflow_path_filters.py` (l'organe) parcourt
`.github/workflows/`, lit les fichiers, charge le YAML, ecrit les rapports JSON
et Markdown et rend les codes de sortie. Ce module ne lit AUCUN fichier,
n'ecrit RIEN, ne parle a AUCUN reseau, ne lit AUCUNE horloge, ne journalise
rien, ne produit aucun `print` et ne rend AUCUN code de sortie : il recoit du
texte ou des structures deja lues et rend des structures.

Ce que ce module decide
-----------------------
* la lecture du bloc `on:` malgre le quirk PyYAML (`_parse_on_key`) ;
* l'extraction de `paths:` / `paths-ignore:` (`_parse_paths`) ;
* la reconnaissance d'un filtre de branche cible qui exclut `main`
  (`_pr_target_filter_excludes_main`) ;
* le balayage des etapes `actions/checkout` (`_scan_checkout_steps`) et le
  verdict d'hygiene de checkout (`_checkout_hygiene_fields`) ;
* la classification d'un workflow sans filtre (`_classify_unfiltered`) et les
  TABLES de decision associees : `REQUIRED_UNFILTERED_WORKFLOWS`,
  `EXEMPT_DOCUMENTED`, `CHECKOUT_HYGIENE_FULL_HISTORY_WORKFLOWS` ;
* la detection des regressions entre deux audits (`check_regression`) ;
* le verdict du controle positif d'hygiene de checkout
  (`_checkout_hygiene_positive_control_verdict`).

Ce qui reste dans l'organe
--------------------------
La lecture des fichiers, le chargement YAML, `audit_workflows`,
`_synthetic_checkout_workflows_dir`, `_checkout_hygiene_positive_control` (qui
cree un repertoire temporaire et relit des fichiers), `write_markdown`, `main`
et les codes de sortie. La fleche est a sens unique : l'organe importe ce
module, ce module n'importe jamais l'organe.

Les tables sont des PARAMETRES des fonctions qui les consultent (defauts :
celles de ce module). L'organe passe SES liaisons courantes a l'appel : une
substitution en test (`monkeypatch.setattr` sur l'organe) continue donc de
gouverner le verdict, exactement comme avant l'extraction.
"""
from __future__ import annotations

from typing import Any


# Workflows dont le declenchement non-filtre est DELIBERE (gates requis par
# construction ou advisories bon marche qui doivent voir chaque PR).
# Cette liste est OPT-IN : ajouter un nom ici uniquement apres audit
# (cf. issue #10600 et discussion lane-claim-protocol).
REQUIRED_UNFILTERED_WORKFLOWS: set[str] = {
    # Gates PR (protection de branche)
    "pr-gate.yml",
    # #13384 : fusion des cinq gardes always-on (variation-tag-guard,
    # perimeter-review-guard, fast-lane-shadow, variation-light-genre,
    # lane-claim-guard -- tous dormant) en un seul workflow non filtre qui
    # porte leurs organes metadata + le moteur fast-lane.
    "always-on-guards.yml",
    # #28534 : fusion des deux workflows de la classe `edited`
    # (`always-on-metadata-guards.yml` + `always-on-guards-body.yml`) en UN
    # workflow, UN job, UN checkout. Meme contrat que les deux sources :
    # aucun `paths:` (canari `derive_always_on_jobs` + verrou #13232 : la
    # surface nominale de ces organes est TOUTE PR), aucun filtre
    # `branches:` (base-not-main doit voir les PR dont la base n'est PAS
    # main, #10918).
    "always-on-guards-edited.yml",
    # #22209 (tranche 1b) : l'emetteur des effets de bord de la voie rapide
    # (stickies + artefacts), extrait d'always-on-guards.yml en fichier
    # propre par le correctif de la PR #22244. Meme contrat que le jumeau de
    # body : `derive_always_on_jobs` le compte dans la liste canari des
    # workflows `pull_request` SANS filtre -- un `paths:` le sortirait du
    # canari, et le verdict d'effets de bord doit exister a chaque tete.
    "always-on-commenters.yml",
    # (perimeter-review-guard.yml, retire le 2026-12-22 : #25510 lui ote ses
    # declencheurs de PR, son garde tourne dans always-on-guards-edited.yml
    # ci-dessus -- sans filtre `paths:`, le verrou
    # `test_13246_metadata_dependent_guard_has_no_paths_filter` l'y suit.)
    "translation-guard.yml",
    # #14057 (Vague 2 tranche 1) : fusion des trois gardes metadata always-on
    # (base-not-main-advisory, stale-base-warning, concurrency-conj-guard --
    # tous dormant) en une seule umbrella non filtree qui porte leurs organes.
    # DORMANT depuis #28534 : `always-on-metadata-guards.yml` et
    # `always-on-guards-body.yml` portent des declencheurs `pull_request`
    # retires (patron #13384) -- ils sont retires de cette liste, ils ne
    # declenchent plus sur les PR.
    # catalog-pr-guard.yml retire par #11012 : le workflow n'a jamais tourne sur
    # une PR (0 run pull_request), c'est catalog-drift.yml qui tient la ligne.
    # Secret scan (doit voir chaque PR)
    "secret-scan.yml",
    # Regression guard (doit voir chaque PR)
    "regression-guard.yml",
    # Advisories bon marche
    "repo-size-advisory.yml",
}


# Workflows sans ``paths:`` par DECISION ECRITE, hors du perimetre required.
# Chaque entree porte la reference de sa decision (jamais un oubli).
# Consolide #15962 depuis l'instrument jumeau ``audit_workflow_paths_filters``
# (supprime par la meme PR, ses lignes 57-76 -- les entrees couvertes par
# REQUIRED_UNFILTERED_WORKFLOWS ci-dessus n'ont pas ete dupliquees).
EXEMPT_DOCUMENTED: dict[str, str] = {
    # discipline d'auto-couverture paths, ecrite dans le workflow : un seul
    # evenement manquant = la garde ne protege rien.
    "notebook-plan-loss-gate.yml": "#14391/#14429",
    # garde de surface de commentaires (#16780) : la garde porte sur la SURFACE
    # DES COMMENTAIRES, pas sur le diff -- un commentaire peut deposer un chemin
    # local sur une PR qui ne touche aucun fichier particulier. Un filtre paths
    # rendrait la garde aveugle sur exactement les PRs ou le defect arrive ;
    # l'exemption est la decision ecrite. (Le declencheur `issue_comment` de ce
    # workflow a ete retire en #22937 vague 2 -- son verdict s'attachait a
    # `main` ; le declencheur `pull_request` couvre la meme surface.)
    "local-path-waiver-guard.yml": "#16780",
    # advisory de l'etat du MIROIR D'OBJETS (#26459/#26465) : la garde porte
    # sur l'ETAT DU POOL LOCAL, pas sur le diff. Le miroir et son compteur
    # d'echecs vivent sur l'hote du parc ; seul un runner auto-heberge les
    # voit. Un filtre `paths:` rendrait la garde aveugle sur exactement les
    # PRs ou le miroir se gele -- le filtre ne dit rien de l'etat du miroir,
    # et une PR qui ne touche que son body (ou rien du tout) est precisement
    # celle ou le gel doit etre vu. Le job est declenche par
    # `pull_request` SANS filtre, et l'exemption est la decision ecrite.
    "mirror-state-pr-advisory.yml": "#26459/#26465",
    # advisory de l'IDENTITE D'OUVERTURE des PR (#31403) : le verdict porte
    # sur l'AUTEUR de la PR et sur le tag `Grain:` de son CORPS -- ni l'un ni
    # l'autre n'est un chemin. Un filtre `paths:` rendrait la garde aveugle
    # sur exactement les PRs ou l'ecart se produit : une PR qui ne touche
    # aucun fichier de workflow (un carnet, un document) et dont le tag
    # designe une autre lane que l'auteur. L'exemption est la decision
    # ecrite.
    "lane-pr-identity-advisory.yml": "#31403",
    # advisory du CONTRAT DE RETOUR des extractions (#13902, item 4) : le
    # verdict porte sur le CORPS de la PR (extraction declaree, sous-module
    # nomme). Une extraction vers CoursIA ne touche en general aucun fichier
    # du sous-module : un filtre `paths:` manquerait exactement ces PR-la.
    "extraction-return-advisory.yml": "#13902",
}


# Workflows dont le clone complet (fetch-depth: 0 SANS filter: blob:none) est
# DELIBERE. Un clone partiel (filter: blob:none) ne checkout pas les blobs ;
# tout workflow qui consomme le contenu des blobs de l'historique complet a
# donc besoin du clone complet par construction, et n'est pas une regression.
# Liste OPT-IN : ajouter un nom ici uniquement apres justification ecrite
# (cf. issue #12385, hygiene de checkout de la serie clone partiel #11843).
# Retrait de `secret-scan.yml` (2026-10-26) : sa justification (gitleaks
# scanne les BLOBS de l'historique) date de l'ere gitleaks-action ; les deux
# jambes invoquent desormais `detect --no-git` (arbre de travail seul, mesure
# au source) et son checkout est passe a `fetch-depth: 1` -- le workflow n'a
# plus besoin du clone complet, l'exclusion ne protegeait plus rien.
CHECKOUT_HYGIENE_FULL_HISTORY_WORKFLOWS: set[str] = set()


def _parse_on_key(data: dict[str, Any]) -> dict[str, Any] | None:
    """Recupere le bloc `on:` d'un workflow YAML.

    PyYAML normalise la cle `on` en `True` (cle booleenne). On essaie
    les deux conventions.
    """
    on = data.get(True)
    if isinstance(on, dict):
        return on
    on = data.get("on")
    if isinstance(on, dict):
        return on
    return None


def _classify_unfiltered(
    name: str,
    required_unfiltered: set[str] = REQUIRED_UNFILTERED_WORKFLOWS,
    exempt_documented: dict[str, str] = EXEMPT_DOCUMENTED,
) -> str:
    """Classifie un workflow unfiltered en 'required', 'exempt_documented'
    ou 'optional' (= eligible : devrait porter un filtre).

    `required_unfiltered` et `exempt_documented` sont les tables de decision
    (defauts : celles de ce module) ; l'organe passe ses liaisons courantes.
    """
    if name in required_unfiltered:
        return "required"
    if name in exempt_documented:
        return "exempt_documented"
    return "optional"  # eligible : sans filtre et sans decision ecrite


def _pr_target_filter_excludes_main(pr_config: Any) -> bool:
    """True ssi le trigger ``pull_request`` porte un filtre de branche cible
    qui exclut ``main`` -- le workflow ne se declenche pas sur les PR vers
    main, meme sans ``paths:`` (filtre effectif equivalent).

    Formes reconnues (semantique GitHub Actions) :
      - ``branches-ignore: [main]``
      - ``branches: [...]`` sans ``main`` dans la liste

    Porte depuis l'instrument jumeau ``audit_workflow_paths_filters`` (ses
    lignes 100-124, #15165) lors de la consolidation #15962.
    """
    if not isinstance(pr_config, dict):
        return False
    branches_ignore = pr_config.get("branches-ignore")
    if isinstance(branches_ignore, list) and "main" in branches_ignore:
        return True
    branches = pr_config.get("branches")
    if isinstance(branches, list) and branches and "main" not in branches:
        return True
    return False


def _scan_checkout_steps(jobs: dict[str, Any]) -> tuple[bool, bool, bool]:
    """Scanner les etapes `actions/checkout` de chaque job.

    Retourne (saw_checkout, fetch_depth_0, blob_none) :
      - saw_checkout : au moins une etape `actions/checkout` est presente ;
      - fetch_depth_0 : cette etape porte `fetch-depth: 0` (clone complet) ;
      - blob_none     : cette etape porte `filter: blob:none` (clone partiel).

    Le parametre `filter` et `fetch-depth` vivent tous deux sous le bloc
    `with:` de l'etape checkout (verifie firsthand sur orphaned-delivery-scan.yml
    et slides-composition-advisory.yml).
    """
    saw_checkout = False
    fetch_depth_0 = False
    blob_none = False
    for job in jobs.values():
        if not isinstance(job, dict):
            continue
        steps = job.get("steps") or []
        for step in steps:
            if not isinstance(step, dict):
                continue
            uses = step.get("uses") or ""
            if not uses.startswith("actions/checkout"):
                continue
            saw_checkout = True
            w = step.get("with") or {}
            fd = w.get("fetch-depth")
            if fd is not None and str(fd) == "0":
                fetch_depth_0 = True
            if str(w.get("filter")) == "blob:none":
                blob_none = True
    return saw_checkout, fetch_depth_0, blob_none


def _checkout_hygiene_fields(
    name: str,
    has_pr_trigger_any: bool,
    fetch_depth_0: bool,
    blob_none: bool,
    excluded_full_history: set[str] = CHECKOUT_HYGIENE_FULL_HISTORY_WORKFLOWS,
) -> dict[str, Any]:
    """Determine le verdict hygiene-checkout pour un workflow.

    Criteres cumulatifs (issue #12385) : un workflow est NON CONFORME s'il
      1. se declenche sur `pull_request` / `pull_request_target`, ET
      2. porte `fetch-depth: 0`, ET
      3. ne porte PAS `filter: blob:none`, ET
      4. n'est pas dans CHECKOUT_HYGIENE_FULL_HISTORY_WORKFLOWS.

    Eligible = PR-trigger ET fetch-depth:0 (les machines a clone). Parmi elles :
    blob:none -> conforme ; dans la liste d'exclusion -> exclue ; sinon -> non-conforme.

    `excluded_full_history` est la liste d'exclusion courante (defaut : celle
    de ce module) ; l'organe passe sa liaison courante.
    """
    eligible = has_pr_trigger_any and fetch_depth_0
    if not eligible:
        reason = "no_pr_trigger" if not has_pr_trigger_any else "no_fetch_depth_zero"
        return {"checkout_hygiene_nonconforming": False, "checkout_hygiene_reason": reason}
    if blob_none:
        return {"checkout_hygiene_nonconforming": False, "checkout_hygiene_reason": "conforming_blob_none"}
    if name in excluded_full_history:
        return {"checkout_hygiene_nonconforming": False, "checkout_hygiene_reason": "excluded_full_history"}
    return {"checkout_hygiene_nonconforming": True, "checkout_hygiene_reason": "nonconforming_full_clone"}


def _parse_paths(pr_config: dict[str, Any] | list[Any] | None) -> list[str]:
    """Extrait la liste paths/paths-ignore depuis la config pull_request."""
    if pr_config is None or not isinstance(pr_config, dict):
        return []
    paths = pr_config.get("paths") or []
    paths_ignore = pr_config.get("paths-ignore") or []
    if isinstance(paths, str):
        paths = [paths]
    if isinstance(paths_ignore, str):
        paths_ignore = [paths_ignore]
    return list(paths) + [f"!{p}" for p in paths_ignore]


def check_regression(
    current: dict[str, Any], previous: dict[str, Any]
) -> list[dict[str, Any]]:
    """Detecte les regressions de couverture vs un audit anterieur.

    Une regression = soit un workflow ELIGIBLE (sans paths, sans
    filtre-par-la-base, ni required ni exemption documentee) apparu depuis
    l'audit precedent, soit un workflow qui avait un paths filter et l'a
    perdu sans acquerir de filtre-par-la-base ni d'exemption (#15962).

    Fail-closed sur schema illisible : un audit anterieur sans cle
    ``workflows`` (schema du recensement #15417, pre-consolidation) leve
    une ValueError plutot qu'un KeyError anonyme -- un ratchet qui compare
    n'importe quoi ne ratchet rien.

    Returns:
        liste de {name, reason, explanation} pour chaque regression.
    """
    if not isinstance(previous.get("workflows"), list):
        raise ValueError(
            "audit anterieur illisible (cle 'workflows' absente : schema du "
            "recensement #15417 pre-consolidation #15962, ou JSON corrompu). "
            "Regenerer docs/audit/workflow-path-filters/latest.json avec "
            "l'instrument consolide avant de rejouer --check-regression."
        )

    previous_pr_triggered = {
        w["name"] for w in previous["workflows"] if w["has_pr_trigger"]
    }
    previous_by_name = {w["name"]: w for w in previous["workflows"]}

    regressions: list[dict[str, Any]] = []
    for w in current["workflows"]:
        if not w["has_pr_trigger"]:
            continue
        # Seule la classe "optional" est eligible (les required, exemptions
        # documentees et filtres-par-la-base ne sont jamais des regressions).
        if w["classification"] != "optional":
            continue
        name = w["name"]
        if name not in previous_pr_triggered:
            regressions.append(
                {
                    "name": name,
                    "reason": "newly_added_unfiltered_eligible",
                    "explanation": (
                        f"{name} apparu depuis l'audit precedent sans paths, "
                        f"sans filtre-par-la-base, ni required, ni exemption "
                        f"documentee"
                    ),
                }
            )
        elif previous_by_name[name].get("has_filter"):
            regressions.append(
                {
                    "name": name,
                    "reason": "filter_removed",
                    "explanation": (
                        f"{name} avait un paths filter a l'audit precedent et "
                        f"ne porte plus ni paths, ni filtre-par-la-base, ni "
                        f"exemption documentee"
                    ),
                }
            )
    return regressions


def _checkout_hygiene_positive_control_verdict(
    workflows: list[dict[str, Any]], expected: set[str]
) -> dict[str, Any]:
    """Verdict du controle positif d'hygiene-checkout (issue #12385).

    L'organe construit le corpus synthetique et lance le vrai detecteur
    dessus ; ce module ne fait que la DECISION : quels workflows le detecteur
    a flagges, et si l'ensemble coincide avec l'attendu. `ran` vaut toujours
    True ici : l'appelant n'invoque ce verdict qu'apres avoir reellement
    execute l'audit.
    """
    detected = {
        w["name"]
        for w in workflows
        if w.get("checkout_hygiene_nonconforming")
    }
    return {
        "ran": True,
        "expected": sorted(expected),
        "detected": sorted(detected),
        "ok": detected == expected,
    }
