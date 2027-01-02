"""Tests de la couche pure d'analyse de l'equilibre du service du tapis (T7 #26364).

Trois familles :
1. comportement des fonctions sorties vers `belt_service_balance_analyse.py` ;
2. controle de PURETE sur l'arbre syntaxique du module (pas d'I/O, de reseau,
   d'ecriture, de code de sortie, d'horloge, de journalisation ni de print) ;
3. contrat de delegation : l'organe expose les noms extraits et n'en redefinit
   aucun (le seul reste est l'enveloppe d'horloge de `count_famine_progression`).

Aucune I/O reseau : les structures sont injectees, les dates sont fixes.
"""
import ast
import json
import sys
from dataclasses import asdict
from datetime import datetime, timedelta, timezone
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "coordination"))

from coordination.belt import belt_service_balance as bsb  # noqa: E402
from coordination.belt import belt_service_balance_analyse as bsa  # noqa: E402


NOW = datetime(2026, 12, 1, 12, 0, 0, tzinfo=timezone.utc)


def _iso(dt: datetime) -> str:
    return dt.astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _service(
    num: int = 1,
    created: datetime | None = None,
    serviced: datetime | None = None,
    kind: str = "pr_merge",
    body: str | None = "Grain: DEEP/lean -- lane myia-ai-01:CoursIA",
    lane: str | None = None,
    attribution: str = "unknown",
    pr: int | None = 100,
) -> bsa.Service:
    created = created or datetime(2026, 11, 28, tzinfo=timezone.utc)
    serviced = serviced or datetime(2026, 11, 30, tzinfo=timezone.utc)
    return bsa.Service(
        issue_number=num,
        issue_created_at=_iso(created),
        service_date=_iso(serviced),
        service_kind=kind,
        pr_number=pr,
        pr_body=body,
        lane=lane,
        attribution_kind=attribution,
    )


# ---------------------------------------------------------------------------
# 1. Comportement : Service, classification, attribution
# ---------------------------------------------------------------------------


def test_service_age_et_classes_aux_frontieres():
    assert _service(created=datetime(2026, 11, 26, tzinfo=timezone.utc),
                    serviced=datetime(2026, 11, 30, tzinfo=timezone.utc)).is_courant
    exact_7 = _service(created=datetime(2026, 11, 23, tzinfo=timezone.utc),
                       serviced=datetime(2026, 11, 30, tzinfo=timezone.utc))
    assert exact_7.age_days == 7.0
    assert exact_7.is_tapis and not exact_7.is_courant
    exact_30 = _service(created=datetime(2026, 10, 31, tzinfo=timezone.utc),
                        serviced=datetime(2026, 11, 30, tzinfo=timezone.utc))
    assert exact_30.is_tapis and not exact_30.is_ancien
    ancien = _service(created=datetime(2026, 10, 29, tzinfo=timezone.utc),
                      serviced=datetime(2026, 11, 30, tzinfo=timezone.utc))
    assert ancien.is_ancien and ancien.is_tapis and not ancien.is_courant


def test_service_date_invalide_rend_nan_sans_exception():
    s = _service()
    s.issue_created_at = "pas-une-date"
    assert s.age_days != s.age_days  # NaN
    assert not s.is_courant and not s.is_tapis and not s.is_ancien


def test_classify_service_trois_classes():
    courant = _service(created=datetime(2026, 11, 28, tzinfo=timezone.utc),
                       serviced=datetime(2026, 11, 30, tzinfo=timezone.utc))
    tapis = _service(created=datetime(2026, 11, 10, tzinfo=timezone.utc),
                     serviced=datetime(2026, 11, 30, tzinfo=timezone.utc))
    ancien = _service(created=datetime(2026, 9, 1, tzinfo=timezone.utc),
                      serviced=datetime(2026, 11, 30, tzinfo=timezone.utc))
    assert bsa.classify_service(courant) == "courant"
    assert bsa.classify_service(tapis) == "tapis"
    assert bsa.classify_service(ancien) == "ancien"


def test_attribute_service_parle_grain_variantes():
    s = _service(body="Grain: DEEP/research-code -- lane myia-po-2024:CoursIA-2 -- prev: x")
    bsa.attribute_service(s)
    assert s.attribution_kind == "grain" and s.lane == "myia-po-2024:CoursIA-2"
    tolerant = _service(body="**Grain:** LIGHT/guard - lane myia-po-2023:CoursIA")
    bsa.attribute_service(tolerant)
    assert tolerant.attribution_kind == "grain" and tolerant.lane == "myia-po-2023:CoursIA"


def test_attribute_service_sans_pr_ou_sans_tag():
    sans_pr = _service(body=None)
    bsa.attribute_service(sans_pr)
    assert sans_pr.attribution_kind == "manuel" and sans_pr.lane is None
    vide = _service(body="")
    bsa.attribute_service(vide)
    assert vide.attribution_kind == "manuel" and vide.lane is None
    libre = _service(body="Description libre sans tag.")
    bsa.attribute_service(libre)
    assert libre.attribution_kind == "sans-lane" and libre.lane is None
    tag_sans_lane = _service(body="Grain: DEEP/lean")
    bsa.attribute_service(tag_sans_lane)
    assert tag_sans_lane.attribution_kind == "sans-lane" and tag_sans_lane.lane is None


# ---------------------------------------------------------------------------
# 1. Comportement : agregation, stock, famine, dedup, rendu
# ---------------------------------------------------------------------------


def test_aggregate_by_lane_compte_et_finalise():
    now = datetime(2026, 11, 30, tzinfo=timezone.utc)
    services = [
        _service(1, created=now - timedelta(days=2), serviced=now,
                 body="Grain: DEEP/lean -- lane myia-ai-01:CoursIA"),
        _service(2, created=now - timedelta(days=15), serviced=now,
                 body="Grain: DEEP/lean -- lane myia-ai-01:CoursIA"),
        _service(3, created=now - timedelta(days=60), serviced=now,
                 body="Grain: DEEP/lean -- lane myia-ai-01:CoursIA"),
        _service(4, created=now - timedelta(days=3), serviced=now,
                 body="Description sans tag"),
        _service(5, created=now - timedelta(days=4), serviced=now,
                 body=None, kind="manuel", pr=None),
    ]
    by_lane = bsa.aggregate_by_lane(services)
    st = by_lane["myia-ai-01:CoursIA"]
    assert (st.services, st.courant, st.tapis, st.ancien, st.sans_lane) == (3, 1, 2, 1, 0)
    assert st.warn is False
    assert by_lane["_sans-lane"].services == 1
    assert by_lane["_sans-lane"].sans_lane == 1
    assert by_lane["_manuel"].services == 1


def test_aggregate_by_lane_warn_au_dela_du_tiers():
    now = datetime(2026, 11, 30, tzinfo=timezone.utc)
    services = [
        _service(i, created=now - timedelta(days=2), serviced=now,
                 body="Grain: DEEP/lean -- lane myia-ai-01:CoursIA")
        for i in range(2)
    ]
    services.append(_service(9, created=now - timedelta(days=10), serviced=now,
                             body="Grain: DEEP/lean -- lane myia-ai-01:CoursIA"))
    st = bsa.aggregate_by_lane(services)["myia-ai-01:CoursIA"]
    assert st.services == 3 and st.courant == 2 and st.warn is True


def test_aggregate_by_lane_calcule_attribution_inconnue():
    s = _service(attribution="unknown", body="Grain: DEEP/lean -- lane myia-ai-01:CoursIA-2")
    by_lane = bsa.aggregate_by_lane([s])
    assert s.attribution_kind == "grain" and s.lane == "myia-ai-01:CoursIA-2"
    assert "myia-ai-01:CoursIA-2" in by_lane


def test_lane_stats_pourcentages_vides_et_finalize():
    st = bsa.LaneStats(lane="vide")
    assert st.courant_pct == 0.0 and st.ancien_pct == 0.0
    st.finalize()
    assert st.warn is False


def test_stock_open_by_month_groupe_trie_et_ignore_invalides():
    issues = [
        {"createdAt": "2026-10-15T00:00:00Z"},
        {"createdAt": "2026-09-01T00:00:00Z"},
        {"createdAt": "2026-09-28T00:00:00+02:00"},
        {"createdAt": ""},
        {"number": 7},
        {"createdAt": "illisible"},
    ]
    assert bsa.stock_open_by_month(issues) == {"2026-09": 2, "2026-10": 1}
    assert bsa.stock_open_by_month([]) == {}


def test_count_famine_progression_at_seuils_et_ordre():
    issues = [
        {"number": 101, "createdAt": _iso(NOW - timedelta(days=1))},
        {"number": 102, "createdAt": _iso(NOW - timedelta(days=35))},
        {"number": 103, "createdAt": _iso(NOW - timedelta(days=70))},
        {"number": 104, "createdAt": "pas-une-date"},
        {"number": 105, "createdAt": ""},
    ]
    r4 = bsa.count_famine_progression_at(issues, NOW, threshold_weeks=4)
    assert r4 == {"count": 2, "examples": [103, 102]}
    r2 = bsa.count_famine_progression_at(issues, NOW, threshold_weeks=2)
    assert r2["count"] == 2
    r10 = bsa.count_famine_progression_at(issues, NOW, threshold_weeks=10)
    assert r10 == {"count": 0, "examples": []}
    assert bsa.count_famine_progression_at([], NOW) == {"count": 0, "examples": []}


def test_count_famine_progression_at_naif_et_cinq_exemples_max():
    issues = [
        {"number": 200 + i, "createdAt": (NOW - timedelta(days=30 + i)).replace(tzinfo=None).strftime("%Y-%m-%dT%H:%M:%S")}
        for i in range(7)
    ]
    res = bsa.count_famine_progression_at(issues, NOW, threshold_weeks=1)
    assert res["count"] == 7
    assert res["examples"] == [206, 205, 204, 203, 202]


def test_count_famine_progression_at_egalite_stricte():
    pile = [{"number": 1, "createdAt": _iso(NOW - timedelta(days=28))}]
    assert bsa.count_famine_progression_at(pile, NOW, threshold_weeks=4)["count"] == 0


def test_deduplicate_services_prefere_pr_merge_quel_que_soit_l_ordre():
    s_pr = _service(42, body="Grain: DEEP/lean -- lane myia-ai-01:CoursIA")
    s_man = _service(42, kind="manuel", body=None, pr=None)
    bsa.attribute_service(s_pr)
    bsa.attribute_service(s_man)
    d1 = bsa.deduplicate_services([s_pr, s_man])
    d2 = bsa.deduplicate_services([s_man, s_pr])
    assert len(d1) == 1 and d1[0] is s_pr
    assert len(d2) == 1 and d2[0] is s_pr


def test_deduplicate_services_garde_issues_distinctes_et_premier_en_egalite():
    a1 = _service(1, kind="manuel", body=None, pr=None)
    a2 = _service(1, kind="manuel", body=None, pr=None)
    b = _service(2, kind="manuel", body=None, pr=None)
    out = bsa.deduplicate_services([a1, a2, b])
    assert len(out) == 2 and out[0] is a1 and out[1] is b


def test_manuel_residual_section_avec_et_sans_residuel():
    lines = bsa.manuel_residual_section([_service(7, kind="manuel", body=None, pr=None),
                                         _service(3, kind="manuel", body=None, pr=None)])
    text = "\n".join(lines)
    assert "restant en _manuel : 2" in text
    assert bsa.MANUEL_RESIDUAL_MOTIVE in text
    assert "issues : #3, #7" in text
    vide = "\n".join(bsa.manuel_residual_section([]))
    assert "restant en _manuel : 0" in vide
    assert "sans objet" in vide and bsa.MANUEL_RESIDUAL_MOTIVE not in vide


def _sample_by_lane():
    st = bsa.LaneStats(lane="myia-ai-01:CoursIA", services=3, courant=2, tapis=1, ancien=1)
    st.finalize()
    return {"myia-ai-01:CoursIA": st}


def test_render_text_table_flotte_stock_famine_manuel():
    manuel = [_service(11, kind="manuel", body=None, pr=None)]
    text = bsa.render_text(
        _sample_by_lane(), fleet_total=3, fleet_courant=2, fleet_ancien=1,
        stock={"2026-10": 2, "2026-09": 1},
        famine={"count": 7, "examples": [103, 102], "threshold_weeks": 4},
        manuel_services=manuel,
    )
    assert "Belt service balance (7 j)" in text
    assert "myia-ai-01:CoursIA" in text and "[WARN]" in text
    assert "FLEET" in text
    assert "  FLEET" not in text  # la ligne FLEET est formatee sans prefixe
    assert "restant en _manuel : 1" in text
    assert "2026-09 : 1" in text and "2026-10 : 2" in text
    assert "Issues ouvertes creees > 4 sem. (proxy famine) : 7" in text
    assert "plus vieilles : #103, #102" in text


def test_render_text_sans_stock_ni_manuel():
    text = bsa.render_text({}, 0, 0, 0, {})
    assert "(vide)" in text
    assert "restant en _manuel" not in text
    assert "proxy famine" not in text


def test_render_json_services_lanes_fleet_stock_manuel_famine():
    services = [_service(42, created=datetime(2026, 11, 28, tzinfo=timezone.utc),
                         serviced=datetime(2026, 11, 30, tzinfo=timezone.utc))]
    bsa.attribute_service(services[0])
    by_lane = bsa.aggregate_by_lane(services)
    out = json.loads(bsa.render_json(
        services, by_lane, fleet_total=1, fleet_courant=1, fleet_ancien=0,
        stock={"2026-10": 5},
        famine={"count": 3, "examples": [200, 100], "threshold_weeks": 4},
        manuel_services=[_service(5, kind="manuel", body=None, pr=None)],
    ))
    assert out["services"][0]["issue_number"] == 42
    assert out["services"][0]["is_courant"] is True
    assert out["by_lane"]["myia-ai-01:CoursIA"]["courant_pct"] == 1.0
    assert out["fleet"]["total"] == 1 and out["fleet"]["warn"] is True
    assert out["stock"] == {"open_by_month": {"2026-10": 5}}
    assert out["manuel_closure"]["count"] == 1
    assert out["manuel_closure"]["issues"] == [5]
    assert out["manuel_closure"]["motive"] == bsa.MANUEL_RESIDUAL_MOTIVE
    assert out["famine"]["count"] == 3


def test_render_json_manuel_vide_a_motif_null_et_stock_vide():
    out = json.loads(bsa.render_json(
        [], {}, fleet_total=0, fleet_courant=0, fleet_ancien=0, stock={},
        manuel_services=[],
    ))
    assert out["manuel_closure"] == {"count": 0, "motive": None, "issues": []}
    assert out["fleet"]["courant_pct"] == 0 and out["fleet"]["warn"] is False
    assert "famine" not in out


def test_render_dashboard_line_format_borne_et_famine():
    line = bsa.render_dashboard_line(
        _sample_by_lane(), fleet_total=20, fleet_courant=10,
        famine={"count": 4, "threshold_weeks": 4},
    )
    assert len(line) <= 240
    assert line.startswith("belt-balance[7j]: fleet=20s 50%courant famine=4>4w -- myia-ai-01:CoursIA:")
    assert asdict(_sample_by_lane()["myia-ai-01:CoursIA"])["warn"] is True


def test_render_dashboard_line_tronque_a_240():
    long_lane = "x" * 400
    st = bsa.LaneStats(lane=long_lane, services=1, courant=0)
    line = bsa.render_dashboard_line({long_lane: st}, 1, 0)
    assert len(line) == 240


# ---------------------------------------------------------------------------
# 2. Purete sur l'arbre syntaxique du module
# ---------------------------------------------------------------------------

INTERDITS_IMPORT = {
    "os", "sys", "pathlib", "subprocess", "socket", "urllib", "http",
    "requests", "shutil", "tempfile", "time", "logging", "random", "io",
    "pickle", "glob", "signal", "threading", "asyncio",
}
APPELS_INTERDITS = {
    "open", "print", "input", "eval", "exec", "compile", "__import__",
    "exit", "quit", "breakpoint", "system", "popen", "getenv",
}
ATTRIBUTS_HORLOGE = {"now", "today", "utcnow"}


def _arbre_module():
    return ast.parse(Path(bsa.__file__).read_text(encoding="utf-8"))


def test_purete_aucun_import_d_io_reseau_ou_horloge():
    arbre = _arbre_module()
    trouves = []
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                racine = alias.name.split(".")[0]
                if racine in INTERDITS_IMPORT or alias.name in {
                    "belt_service_balance",
                    "coordination.belt.belt_service_balance",
                }:
                    trouves.append(alias.name)
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            imports_organe = (
                noeud.module in {
                    "belt_service_balance",
                    "coordination.belt.belt_service_balance",
                }
                or (
                    noeud.module == "coordination.belt"
                    and any(alias.name == "belt_service_balance" for alias in noeud.names)
                )
            )
            if racine in INTERDITS_IMPORT or imports_organe:
                trouves.append(noeud.module or "")
    assert not trouves, f"imports interdits dans le module pur : {trouves}"


def test_purete_aucun_appel_d_effet_ni_lecture_d_horloge():
    arbre = _arbre_module()
    trouves = []
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Call):
            f = noeud.func
            if isinstance(f, ast.Name) and f.id in APPELS_INTERDITS:
                trouves.append(f.id)
            if isinstance(f, ast.Attribute) and f.attr in APPELS_INTERDITS:
                trouves.append(f.attr)
        if isinstance(noeud, ast.Attribute) and noeud.attr in ATTRIBUTS_HORLOGE:
            trouves.append(noeud.attr)
    assert not trouves, f"effets ou horloge dans le module pur : {trouves}"


def test_purete_parsing_isole_du_parseur_metier():
    """Seul `grain_tag.parse_grain_tag` (pure) est appele comme dependance."""
    arbre = _arbre_module()
    imports = []
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            imports.extend(alias.name for alias in noeud.names)
        elif isinstance(noeud, ast.ImportFrom):
            imports.append(noeud.module)
    assert set(imports) == {"__future__", "json", "collections", "dataclasses",
                            "datetime", "typing", "grain_tag"}


def test_purete_module_sans_docstring_trompeuse_avec_sortie():
    arbre = _arbre_module()
    assert not any(
        isinstance(n, ast.Name) and n.id in {"stdout", "stderr"}
        for n in ast.walk(arbre)
    )


# ---------------------------------------------------------------------------
# 3. Contrat de delegation organe <-> module
# ---------------------------------------------------------------------------

NOMS_DEPLACES = {
    "render_text",
    "render_json",
    "aggregate_by_lane",
    "Service",
    "deduplicate_services",
    "manuel_residual_section",
    "LaneStats",
    "render_dashboard_line",
    "attribute_service",
    "stock_open_by_month",
    "classify_service",
    "_parse_iso",
}


def test_organe_expose_les_noms_extraits_et_les_memes_objets():
    for nom in NOMS_DEPLACES:
        assert hasattr(bsb, nom), f"l'organe n'expose plus {nom}"
        assert getattr(bsb, nom) is getattr(bsa, nom), (
            f"l'organe expose une copie de {nom} au lieu de l'objet du module")
    for nom in ("COURANT_MAX_DAYS", "ANCIEN_MIN_DAYS",
                "COURANT_CEILING_FRAC", "MANUEL_RESIDUAL_MOTIVE"):
        assert getattr(bsb, nom) == getattr(bsa, nom)
    assert hasattr(bsa, "count_famine_progression_at")


def test_organe_ne_redefinit_aucune_fonction_deplacee():
    arbre = ast.parse(Path(bsb.__file__).read_text(encoding="utf-8"))
    redefinis = {
        noeud.name
        for noeud in ast.walk(arbre)
        if isinstance(noeud, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef))
        and noeud.name in NOMS_DEPLACES
    }
    assert not redefinis, (
        f"l'organe redefinit des noms deplaces au lieu de les importer : "
        f"{sorted(redefinis)}")


def test_organe_ne_garde_que_l_enveloppe_d_horloge_de_famine(monkeypatch):
    captured = {}

    def fake(open_issues, now, threshold_weeks=4):
        captured["issues"] = list(open_issues)
        captured["now"] = now
        captured["threshold_weeks"] = threshold_weeks
        return {"count": 0, "examples": []}

    monkeypatch.setattr(bsa, "count_famine_progression_at", fake)
    issues = [{"number": 9, "createdAt": "2026-11-01T00:00:00Z"}]
    result = bsb.count_famine_progression(issues, threshold_weeks=2)
    assert result == {"count": 0, "examples": []}
    assert captured["issues"] == issues
    assert captured["threshold_weeks"] == 2
    assert captured["now"].tzinfo is timezone.utc
    assert abs((datetime.now(timezone.utc) - captured["now"]).total_seconds()) < 5
