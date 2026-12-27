#!/usr/bin/env python3
"""La couche de MARQUAGE des caches orphelins (#26364, tranche T7).

`scripts/ci/evict_orphan_caches.py` parle au reseau (l'API caches, les PRs),
au disque (les workflows de `main`), a l'horloge et au journal. Ce module ne
parle a aucun des quatre : il recoit des enregistrements deja classifies et
des lectures deja faites (demande derivee des workflows, listes de PRs,
instant courant), et il MARQUE chaque enregistrement (verdict KEEP / EVICT,
motif, champs de decision) sans rien lire ni ecrire.

Ce qui est decide ici
---------------------
* les regles de SUPERSESSION : generation d'overlay au-dela de `keep_latest`,
  famille TRAP au-dela de la plus recente sur la branche par defaut, famille
  restauree par prefixe (site Quarto) au-dela de la plus recente par scope ;
* la DEDUPLICATION des cles content-addressees (`setup-python-*`,
  `node-cache-*`, `slides-node_modules-*`), avec la protection de la branche
  par defaut, des branches vivantes et des PRs ouvertes (fail-CLOSED quand la
  liste des PRs ouvertes est inconnue) ;
* l'orphelinage par SCOPE (cache pose sur la branche d'une PR fermee) et
  l'orphelinage par DEMANDE (cle `setup-python` qu'aucun workflow de `main`
  ne demande plus) ;
* la lecture du YAML des steps `setup-python` (`_parse_step`,
  `_demand_from_workflow_text`) et le predicat de couverture d'une spec de
  version (`_spec_covers`) ;
* la lecture d'une date ISO, d'un lien `next` d'API et d'un numero de PR.

Ce qui reste dans l'organe
--------------------------
`_mark_floating_generations` etait impure : elle lit l'horloge
(`datetime.now`). Elle reste dans l'organe, qui mesure l'instant courant et
confie le coeur de decision a `mark_floating_generations(..., now)` ci-dessous.
Les lectures de fichiers (`_declared_demand`), les appels reseau et le
journal restent aussi dans l'organe.

Le recit des mesures et des incidents vit dans la docstring de l'organe
`scripts/ci/evict_orphan_caches.py` ; ici restent les invariants et l'issue
qui les ont motives.
"""
from __future__ import annotations

import re
from datetime import datetime, timedelta
from typing import Any, Optional

# `refs/pull/<n>/merge` et `refs/pull/<n>/head` : deux formes pour la meme PR.
PR_REF_RE = re.compile(r"^refs/pull/(\d+)/(?:merge|head)$")

# #27727 tranche 1 : famille du site Quarto, restauree par PREFIXE.
QUARTO_SITE_RE = re.compile(r"^quarto-site-(?P<repo_id>\d+)-(?P<sha>[0-9a-f]{40})$")

# #19658 (decision A du coordinateur, 2026-10-26) : format de cle
# `actions/setup-python`, mesure sur les logs de run (job « Golden-set
# execution (H.7 P3) », run 40270198774, 2026-10-26T04:41Z) :
#
#   setup-python-Linux-x64-24.04-Ubuntu-python-3.12.14-pip-<fileHash 64 hex>
#
# - `<OS>-<arch>-<image>` : le triplet du runner (le prefixe `24.04-Ubuntu`
#   est l'image du runner, pas une partie de la version python) ;
# - `python-<version>` : la version **resolue** par le runner, pas la version
#   demandee dans le YAML (`3.12` se resout en `3.12.14` sur l'image du pool) ;
# - `<pm>` : le gestionnaire de paquets (`pip`) ;
# - `<fileHash>` : le hash des fichiers de `cache-dependency-path`, **independant
#   de la version** -- c'est pourquoi une meme empreinte apparait sous deux
#   versions (3.12.14 et 3.12.15 pour le meme job).
SETUP_PYTHON_RE = re.compile(
    r"^setup-python-[^-]+-[^-]+-.+-python-"
    r"(?P<version>\d+\.\d+\.\d+)-"
    r"(?P<pm>[a-z]+)-"
    r"(?P<filehash>[0-9a-f]{64})$"
)


def _parse_iso(s: str) -> datetime:
    # GitHub returns "...Z" or "...+00:00"; fromisoformat handles +00:00 in 3.11+.
    if s.endswith("Z"):
        s = s[:-1] + "+00:00"
    return datetime.fromisoformat(s)

def _strip_quotes(value: str) -> str:
    v = (value or "").strip()
    if len(v) >= 2 and v[0] == v[-1] and v[0] in ("'", '"'):
        v = v[1:-1]
    return v.strip()

def _spec_covers(spec: str, version: str) -> bool:
    """Une spec de version YAML couvre-t-elle une version resolue ?

    `3.12` couvre `3.12.14` ; `3.x` couvre `3.12.14` ; `3.12.14` ne couvre
    que lui-meme. Une spec **illisible** (vide, expression `${{ ... }}`) couvre
    tout : une demande qu'on ne sait pas lire ne peut pas etre niee.
    """
    s = (spec or "").strip()
    if not s or "${{" in s:
        return True
    if s == version:
        return True
    parts = s.split(".")
    vparts = version.split(".")
    if len(parts) > len(vparts):
        return False
    for a, b in zip(parts, vparts):
        if a in ("x", "X", "*"):
            return True
        if a != b:
            return False
    return True

def _parse_step(rest: str, block: list[str]) -> dict[str, str]:
    """Extrait les cles d'un step (dont `uses` et le contenu de `with:`)."""
    out: dict[str, str] = {}

    def add(key: str, value: str) -> None:
        out.setdefault(key, value)

    m = re.match(r"^(?P<k>[\w.-]+)\s*:\s*(?P<v>.*)$", rest.strip())
    if m:
        add(m.group("k"), m.group("v"))

    indents = [len(ln) - len(ln.lstrip()) for ln in block if ln.strip()]
    if not indents:
        return out
    child_indent = min(indents)

    with_indent: Optional[int] = None
    with_entries: list[tuple[int, str]] = []
    for ln in block:
        if not ln.strip():
            continue
        ind = len(ln) - len(ln.lstrip())
        s = ln.strip()
        if with_indent is not None:
            if ind <= with_indent:
                with_indent = None
            else:
                with_entries.append((ind, s))
                continue
        if ind != child_indent:
            continue
        mm = re.match(r"^(?P<k>[\w.-]+)\s*:\s*(?P<v>.*)$", s)
        if not mm:
            continue
        key, value = mm.group("k"), mm.group("v")
        if key == "with" and not value.strip():
            with_indent = ind
            continue
        add(key, value)

    if with_entries:
        entry_indent = min(i for i, _ in with_entries)
        for ind, s in with_entries:
            if ind != entry_indent:
                continue
            mm = re.match(r"^(?P<k>[\w.-]+)\s*:\s*(?P<v>.*)$", s)
            if mm:
                add(mm.group("k"), mm.group("v"))
    return out

def _demand_from_workflow_text(text: str) -> list[dict[str, str]]:
    """Couples (package manager, version) demandes par les steps setup-python.

    Seul un step `actions/setup-python` **avec** une entree `cache:` compte :
    c'est lui qui écrit une cle de cache Actions. Le couple produit est
    `(cache, python-version)`.
    """
    lines = text.splitlines()
    out: list[dict[str, str]] = []
    i = 0
    while i < len(lines):
        m = re.match(r"^(?P<indent>\s*)-\s+(?P<rest>.*)$", lines[i])
        if not m:
            i += 1
            continue
        step_indent = len(m.group("indent"))
        j = i + 1
        block: list[str] = []
        while j < len(lines):
            ln = lines[j]
            if not ln.strip():
                block.append(ln)
                j += 1
                continue
            ind = len(ln) - len(ln.lstrip())
            if ind <= step_indent:
                break
            block.append(ln)
            j += 1
        step = _parse_step(m.group("rest"), block)
        if "actions/setup-python" in str(step.get("uses", "")):
            cache = _strip_quotes(str(step.get("cache", "")))
            if cache:
                out.append(
                    {
                        "pm": cache,
                        "version": _strip_quotes(str(step.get("python-version", ""))),
                    }
                )
        i = j
    return out

def _next_link(link_header: str | None) -> str | None:
    if not link_header:
        return None
    for part in link_header.split(","):
        seg = part.strip()
        if seg.endswith('rel="next"'):
            url = seg.split(";")[0].strip().strip("<>")
            return url
    return None

def _pick_last_witness(artifacts: list[dict[str, Any]]) -> str:
    """`created_at` du temoin de balayage le plus recent non expire ; '' s'il n'y en a aucun.

    #27727 tranche 2 : seul un passage qui a REELLEMENT execute ses etapes
    depose l'artefact `SWEEP_WITNESS_ARTIFACT` ; un passage saute par la porte
    (exit 3, converti en run `success` par le workflow) n'en depose aucun.
    L'historique des runs ne distingue pas un saut d'un balayage -- le temoin,
    si.
    """
    dated: list[tuple[datetime, str]] = []
    for artifact in artifacts:
        if artifact.get("expired"):
            continue
        at = artifact.get("created_at") or artifact.get("updated_at")
        if not at:
            continue
        try:
            dated.append((_parse_iso(str(at)), str(at)))
        except ValueError:
            continue
    return max(dated)[1] if dated else ""

def _swept_too_recently(
    last_success_at: Optional[str],
    now: datetime,
    min_interval_minutes: float,
) -> bool:
    """True ssi le dernier balayage reel s'est termine il y a moins que l'intervalle.

    L'argument `last_success_at` est la date du temoin de balayage
    (`_last_sweep_witness_at`). Une date inconnue (`None`), absente (`''`) et un
    intervalle nul ou negatif rendent False : la porte est fail-OPEN (cf.
    module, section « Porte de frequence »). Limite incluse : un passage qui
    s'est termine exactement un intervalle plus tot laisse la porte ouverte.
    """
    if not last_success_at or min_interval_minutes <= 0:
        return False
    last = _parse_iso(str(last_success_at))
    return (now - last) < timedelta(minutes=min_interval_minutes)

def _pr_number_from_ref(ref: str) -> int | None:
    """Numero de PR porte par une ref de scope, ou None.

    `refs/pull/<n>/merge` est le scope ou GitHub scelle le cache d'une PR ;
    `refs/pull/<n>/head` existe aussi selon l'evenement qui a sauve. Une ref
    de branche (`refs/heads/*`) ne nomme aucune PR : None.
    """
    m = PR_REF_RE.match(str(ref or ""))
    return int(m.group(1)) if m else None

def _pr_branches_from_payload(prs: list[dict[str, Any]]) -> set[str]:
    """Branches tete des PRs d'un payload REST, en ignorant les forks.

    Une PR ouverte depuis un fork a une tete qui n'est PAS dans le depot :
    son nom de branche ne decrit aucun scope de cache du depot, il doit donc
    etre ignore.
    """
    out: set[str] = set()
    for pr in prs or []:
        head = pr.get("head") or {}
        ref = head.get("ref")
        if not ref or not isinstance(ref, str):
            continue
        if (head.get("repo") or {}).get("fork"):
            continue
        out.add(ref)
    return out

def _mark_superseded(records: list[dict[str, Any]], keep_latest: int) -> None:
    """Evict the overlays of a family beyond its `keep_latest` most recent ones.

    Only records still classified KEEP are counted and touched : an overlay
    already evicted for another reason does not take one of the kept slots,
    and a REFUSE (undecidable ancestry) is never turned into a deletion.
    Order is `created_at` descending ; `keep_latest <= 0` disables the rule.

    Why (reopening of #16088, 2026-09-28) : each overlay of `main` carries a
    SHA of `main`, hence an ancestor, and the quota fills in a few hours while
    the age window is 7 days. Measured : 33 overlays kept, 3.96 GB, quota at
    10.14 / 10 GB, and the knot_lean `.lake` cache evicted within 10 h of its
    save -- every Lean build of that lake then ran cold.
    """
    if keep_latest <= 0:
        return
    families: dict[str, list[dict[str, Any]]] = {}
    for r in records:
        if r["verdict"] == "KEEP" and "family" in r:
            families.setdefault(r["family"], []).append(r)
    for members in families.values():
        members.sort(key=lambda r: _parse_iso(r["created_at"]), reverse=True)
        for r in members[keep_latest:]:
            r.update(
                {"verdict": "EVICT", "reason": f"superseded_beyond_latest_{keep_latest}"}
            )

def _mark_superseded_traps(
    records: list[dict[str, Any]],
    main_branch: str,
    keep: int = 1,
) -> None:
    """#22937 : evincer les caches TRAP au-dela de la plus recente par famille.

    Un cache TRAP `codeql-trap-<ver>-<toolchain>-<lang>-<sha>` n'a qu'un
    lecteur possible et partiel (journaux du 2026-10-27, cf. la section
    « Format de cle TRAP CodeQL » du module) :

    * la branche par defaut ne restaure JAMAIS (« Analyzing default branch.
      Skipping downloading of TRAP caches. », run 40512896186) -- `main`
      ne fait qu'ecrire ;
    * les analyses de PR demandent la cle exacte `...-<lang>-unknown` (job
      122140111550) et restaurent par restore-key, qui rend la plus
      RECENTE entree du prefixe. Aucune requete ne peut adresser une
      entree autre que la plus recente de sa famille.

    Garder `keep` entrees par famille preserve donc exactement 100 % des
    restaurations possibles ; evincer le reste est sans perte. Mesure du
    2026-10-27 : 77 entrees `codeql-trap-*` (2 222 Mo), toutes sur
    `refs/heads/main`, dont 22 jamais lues -- chaque push sur `main` en
    ecrit une neuve (~28,9 Mo) et rend la precedente inadressable.

    Seules les entrees scellees sur la branche par defaut sont traitees :
    une entree sur `refs/pull/<n>/merge` reste visible des runs de sa PR
    (scope GitHub), on ne la touche pas -- elle est affichee
    `not_default_branch` au dry-run, jamais silencieuse.
    """
    if keep <= 0:
        return
    default_ref = f"refs/heads/{main_branch}"
    families: dict[str, list[dict[str, Any]]] = {}
    for r in records:
        if r.get("verdict") == "KEEP" and "trap_family" in r:
            if str(r.get("ref", "")) != default_ref:
                r["trap_kept"] = "not_default_branch"
                continue
            families.setdefault(r["trap_family"], []).append(r)
    for members in families.values():
        members.sort(key=lambda r: _parse_iso(r["created_at"]), reverse=True)
        for r in members[keep:]:
            r.update({"verdict": "EVICT", "reason": "trap_superseded_by_newer"})

def _mark_duplicate_keys(
    records: list[dict[str, Any]],
    main_branch: str,
    open_prs: set[int] | None = None,
) -> None:
    """Evict the redundant copies of a content-addressed key (#19658).

    GitHub keys the cache store by `(key, ref)` : the SAME key can be saved
    once per branch scope, and a lookup serves exactly one entry. For a
    content-addressed key (`setup-python-...-<hash>`) the copies are therefore
    interchangeable, and every dead copy is quota spent for no cache-hit.

    Safe by construction, which is why this pass may evict on a criterion the
    other three never use :

    * every entry on the **default branch** is kept -- that is the entry a
      branch without its own copy falls back to, so no branch loses the hit ;
    * a copy on a **live branch** (`refs/heads/*`) outranks a PR merge ref
      (`refs/pull/*/merge`), so the branch copy is kept even when older ;
    * a copy whose **PR is still open** is kept (review ai-01, 2026-10-25,
      head `647f417530`) : `refs/pull/<n>/merge` is readable by the runs of
      that PR, so evicting it makes every later run of an open PR pay a cold
      `pip install`, then re-save ~293 MB -- quota returned to `lake-*`, paid
      back as compute and upload on the whole queue while compute is the
      scarce resource (#22461). Only copies of **closed or merged** PRs are
      evicted ;
    * `open_prs is None` means the open-PR list could not be read. No PR copy
      is evicted then (fail-CLOSED, same principle as `_is_ancestor`) : the
      dry-run reports them `open_prs_unknown` rather than guessing ;
    * only KEEP records carrying `dedupe_key` are touched : a REFUSE (family
      outside `DEDUPE_KEY_PREFIXES`) is never turned into a deletion.

    Why it matters (measured 2026-10-25) : 75 `setup-python-*` entries for 5
    distinct keys, 4.85 GB of a 10 GB quota, and the `lake-*` cache evicted
    within hours of its save -- every Lean build of that lake ran cold.
    """
    groups: dict[str, list[dict[str, Any]]] = {}
    for r in records:
        if r["verdict"] == "KEEP" and "dedupe_key" in r:
            groups.setdefault(r["dedupe_key"], []).append(r)

    default_ref = f"refs/heads/{main_branch}"

    def rank(r: dict[str, Any]) -> tuple[int, datetime]:
        # Une branche vivante avant une ref de PR, puis la plus recente.
        live = 1 if str(r.get("ref", "")).startswith("refs/heads/") else 0
        return (live, _parse_iso(r["created_at"]))

    for members in groups.values():
        if len(members) < 2:
            continue
        members.sort(key=rank, reverse=True)
        for r in members[1:]:
            if r.get("ref") == default_ref:
                # L'entree de la branche par defaut est le repli de toute
                # branche sans copie propre : la retirer ferait perdre le hit.
                r["dedupe_kept"] = "default_branch"
                continue
            pr = _pr_number_from_ref(r.get("ref", ""))
            if pr is not None:
                if open_prs is None:
                    # Liste inconnue : ne pas deviner. `KEEP` explicite, avec
                    # la raison publiee par le dry-run.
                    r["dedupe_kept"] = "open_prs_unknown"
                    continue
                if pr in open_prs:
                    # La PR tourne encore : ses runs relisent cette copie.
                    r["dedupe_kept"] = "pr_open"
                    continue
            r.update({"verdict": "EVICT", "reason": "duplicate_key_superseded"})

def _mark_superseded_prefix_families(records: list[dict[str, Any]], keep: int = 1) -> None:
    """Evincer les familles restaurees par PREFIXE au-dela de la plus recente.

    Une restauration par prefixe (`restore-keys`) rend la plus RECENTE entree
    de la famille : les precedentes ne sont jamais relues, elles occupent
    du quota pour rien. Le meme raisonnement que les caches TRAP
    (`_mark_superseded_traps`), applique aux familles de cle prefixee --
    ici le site Quarto (`quarto-site-<id_repo>-<sha>`).

    Le decoupage se fait par **(famille, scope)** : le scope est la ref du
    cache, parce que le scope de lecture d'un run est `branche courante +
    branche par defaut`. Une copie sur une branche de PR reste donc
    adressable par les runs de cette branche, et une copie de `main` reste
    le repli de toute branche qui n'a pas la sienne : on garde la plus
    recente de chaque scope plutot que de la plus recente de la famille
    entiere. Le cout de cette prudence est borne -- une famille a deux
    scopes vivants, donc deux entrees conservees.

    `keep <= 0` desactive la passe. Seuls les records KEEP sont comptes :
    une entree deja evincee pour un autre motif ne prend pas de place.
    """
    if keep <= 0:
        return
    groups: dict[tuple[str, str], list[dict[str, Any]]] = {}
    for r in records:
        if r.get("verdict") != "KEEP":
            continue
        m = QUARTO_SITE_RE.match(r["key"])
        if not m:
            continue
        family = f"quarto-site-{m.group('repo_id')}"
        r["prefix_family"] = family
        scope = str(r.get("ref", ""))
        groups.setdefault((family, scope), []).append(r)
    for members in groups.values():
        if len(members) < 2:
            continue
        members.sort(key=lambda r: _parse_iso(r["created_at"]), reverse=True)
        for r in members[keep:]:
            r.update({"verdict": "EVICT", "reason": "prefix_superseded_by_newer"})

def _mark_orphan_branch_caches(
    records: list[dict[str, Any]],
    main_branch: str,
    dead_branches: set[str] | None,
) -> None:
    """Evincer les caches poses sur une branche dont la PR est fermee.

    Le scope d'un cache est la ref qui l'a produit : un cache pose sur
    `refs/heads/<branche>` n'est lisible que par les runs de CETTE branche.
    Quand la PR de cette branche est fermee ou mergee, la branche n'a plus
    de runs : le cache est mort, et il paie le quota.

    `dead_branches is None` signifie « je ne sais pas » (la liste des PRs
    fermees n'a pas pu etre lue) : rien n'est evince (fail-CLOSED, meme
    principe que `_is_ancestor` et `_mark_duplicate_keys`).

    Le critere porte sur le SCOPE, pas sur la famille : une entree REFUSE
    (famille hors perimetre de l'organe) est elle aussi morte si sa branche
    n'a plus de run. Seules les entrees deja EVINCEes sont epargnees.

    La branche par defaut n'est jamais touchee, et une branche qui est
    aussi la tete d'une PR **ouverte** a ete retirees de `dead_branches` par
    l'appelant (une branche reutilisee par une PR nouvelle reste vivante).
    """
    if not dead_branches:
        return
    default_branch = main_branch
    for r in records:
        if r.get("verdict") == "EVICT":
            continue
        ref = str(r.get("ref", ""))
        if not ref.startswith("refs/heads/"):
            continue
        branch = ref[len("refs/heads/"):]
        if not branch or branch == default_branch:
            continue
        if branch in dead_branches:
            r.update({"verdict": "EVICT", "reason": "pr_branch_closed"})

def _mark_unrequested_keys(
    records: list[dict[str, Any]], demand: Optional[list[dict[str, str]]]
) -> None:
    """Evince les cles `setup-python` que plus aucun workflow de `main` ne demande.

    Decision A du coordinateur (2026-10-26, #19658) : une cle de cache
    `setup-python-<...>-python-<version>-<pm>-<hash>` n'est relisible que par un
    run dont le workflow **de `main`** pose le meme `cache:` ET resout la meme
    version. Quand aucun workflow de `main` ne demande plus ce couple
    `(cache, version)`, la cle est **prouvee orpheline** : elle ne peut plus
    etre relue ni reecrite, et sa copie sur une PR ouverte n'a plus de valeur
    (la regle fail-closed « copie de PR ouverte » ne protege que les cles
    **encore demandees**).

    La regle fail-closed « copie de PR ouverte » reste intacte pour toute cle
    encore demandee : cette passe ne contourne le garde des PRs ouvertes que
    pour une cle dont l'orphelinage est etabli.

    `demand is None` (workflows illisibles) : rien n'est evince, chaque cle
    `setup-python` est conservee avec la raison `unrequested_check_failed`.
    """
    for r in records:
        if r.get("verdict") != "KEEP":
            continue
        m = SETUP_PYTHON_RE.match(str(r.get("key", "")))
        if not m:
            continue
        pm = m.group("pm")
        version = m.group("version")
        r["setup_python_pm"] = pm
        r["setup_python_version"] = version
        r["setup_python_filehash"] = m.group("filehash")
        if demand is None:
            # Fail-CLOSED : la demande est inconnue, donc rien n'est affirme.
            r["reason"] = "unrequested_check_failed"
            continue
        covering = [
            d
            for d in demand
            if d.get("pm") == pm and _spec_covers(d.get("version", ""), version)
        ]
        if covering:
            r["reason"] = "requested_by_main"
            r["declared_by"] = covering[0].get("version", "")
            continue
        r.update({"verdict": "EVICT", "reason": "unrequested_by_main_workflows"})

def mark_floating_generations(
    records: list[dict[str, Any]],
    main_branch: str,
    idle_hours: int,
    now: datetime,
) -> None:
    """Evince les generations MORTES d'une spec python FLOTTANTE (#19658).

    Une cle `setup-python-...-python-3.11.17-pip-<hash>` n'est relisible que
    par un run qui resout exactement `3.11.17`. Quand le workflow declare
    `python-version: '3.11'` (spec flottante), chaque patch present sur un
    runner du parc ecrit SA propre cle pour le meme hash de dependances :
    mesure du 2026-11-06, trois generations du hash `813bda...` (3.11.16,
    3.11.17, 3.11.18) coexistent sous `refs/heads/main`, 1 208 Mo pour un
    seul jeu de dependances. `_mark_unrequested_keys` les protege toutes --
    la spec flottante « couvre » chaque version resolue -- donc rien ne
    bornait leur nombre.

    Un cap par RANG (garder les N plus recentes) a ete rejete par la mesure :
    la generation 3.11.16 etait encore LUE le jour meme (12:27Z), donc
    l'evincer ne libere rien -- le runner qui la resout la reecrira au run
    suivant. La seule generation evicible sans churn est celle **prouvee
    morte** : pas lue depuis `idle_hours`. Quand le parc quitte un patch,
    son entree devient idle et sort au balayage suivant.

    Une spec EXACTE (`3.11.17 == declared_by`) nomme sa generation : elle
    reste hors de cette passe. Les copies hors branche par defaut ne sont
    pas touchees ici (la passe de deduplication reste leur organe).

    Fail-CLOSED herite : cette passe ne voit que des records deja marques
    `requested_by_main` -- si la demande etait illisible, le reason vaut
    `unrequested_check_failed` et rien n'est evince.
    """
    if idle_hours <= 0:
        return
    default_ref = f"refs/heads/{main_branch}"
    cutoff = now - timedelta(hours=idle_hours)
    for r in records:
        if r.get("verdict") != "KEEP" or r.get("reason") != "requested_by_main":
            continue
        if str(r.get("ref", "")) != default_ref:
            continue
        declared = str(r.get("declared_by", ""))
        version = str(r.get("setup_python_version", ""))
        if not declared or declared == version:
            continue
        if _parse_iso(r["last_accessed_at"]) < cutoff:
            r.update(
                {
                    "verdict": "EVICT",
                    "reason": f"floating_generation_idle_{idle_hours}h",
                }
            )
