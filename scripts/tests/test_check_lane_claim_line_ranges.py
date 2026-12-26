#!/usr/bin/env python3
"""#32290 -- le mode `--paths` publie les PLAGES DE LIGNES des collisions.

La collision se mesure au FICHIER : deux PRs qui touchent le meme chemin
sont en collision, meme si leurs patchs ne se recouvrent pas. Mesure du
2026-12-15 (sur `check_kernel_drift.py`) : cinq PRs ouvertes d'autres lanes,
quatre MECANIQUEMENT mergables, une seule reellement conflictuelle -- et le
garde ne publie que `files_intersecting` : il n'a pas l'information.

Ce correctif ENRICHIT le rapport, il ne change pas le verdict : la jambe
reste fail-CLOSED (BLOCKED). Les tests pinnent les DEUX : les plages sont
publiees, et le verdict reste BLOCKED.

Run: python -m pytest scripts/tests/test_check_lane_claim_line_ranges.py
"""
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import check_lane_claim as clc  # noqa: E402

FICHIER = "scripts/notebook_tools/check_kernel_drift.py"
MA_LANE = "myia-ai-01:CoursIA-2"


def _pr(number, lane):
    """Une PR ouverte qui touche FICHIER."""
    return {
        "number": number,
        "title": f"PR {number}",
        "headRefName": f"branche-{number}",
        "body": f"Grain: MED/guard — lane {lane} — prev: MED/test #1",
        "files": [{"path": FICHIER}],
    }


def _patch(start, lignes=1):
    """Un hunk unified minimal : une ligne remplacee."""
    return (
        f"@@ -{start},{lignes} +{start},{lignes} @@\n"
        f"-ancienne\n+nouvelle\n"
    )


def _entry(patch, additions=1, deletions=1):
    return {
        "filename": FICHIER,
        "additions": additions,
        "deletions": deletions,
        "patch": patch,
    }


def _run_capture(monkeypatch, capsys, patches, prs):
    monkeypatch.setattr(
        clc,
        "_fetch_pr_patches",
        lambda number: patches.get(number, []),
        raising=False,
    )
    rc = clc._run_check_paths([FICHIER], MA_LANE, prs=prs)
    out = capsys.readouterr()
    summary = json.loads(out.out)
    return rc, summary, out.err


def test_le_rapport_publie_les_plages_de_lignes(monkeypatch, capsys):
    """Le rapport porte les plages, pas seulement le chemin du fichier."""
    prs = [_pr(32054, "myia-po-2023:CoursIA"),
           _pr(32112, "myia-po-2027:CoursIA")]
    patches = {
        32054: [_entry(_patch(827))],
        32112: [_entry(_patch(711))],
    }
    rc, summary, _err = _run_capture(monkeypatch, capsys, patches, prs)

    assert rc == 2, "le verdict reste BLOCKED (fail-CLOSED)"
    assert "line_collisions" in summary, "le rapport porte les collisions de lignes"
    for collision in summary["other_lane_collisions"]:
        assert FICHIER in collision["line_ranges"]
        assert collision["line_ranges"][FICHIER]["ranges"]


def test_deux_prs_sur_le_meme_hunk_sont_signalees(monkeypatch, capsys):
    """Deux patchs identiques se recouvrent : le rapport le dit."""
    prs = [_pr(32186, "myia-ai-01:vllm"),
           _pr(32207, "myia-ai-01:vllm")]
    patches = {
        32186: [_entry(_patch(679))],
        32207: [_entry(_patch(679))],
    }
    rc, summary, err = _run_capture(monkeypatch, capsys, patches, prs)

    assert rc == 2
    collisions = summary["line_collisions"]
    assert len(collisions) == 1
    assert collisions[0]["path"] == FICHIER
    assert collisions[0]["overlaps"], "le recouvrement de lignes est publie"
    assert collisions[0]["overlaps"][0]["prs"] == [32186, 32207]
    assert collisions[0]["overlaps"][0]["ranges"] == [[679, 679]]
    assert collisions[0]["unknown"] is False
    assert "lines:" in err, "la ligne de lignes est dans le message"


def test_des_plages_differentes_ne_sont_pas_signalees(monkeypatch, capsys):
    """Deux patchs disjoints ne sont PAS un recouvrement."""
    prs = [_pr(32054, "myia-po-2023:CoursIA"),
           _pr(32112, "myia-po-2027:CoursIA")]
    patches = {
        32054: [_entry(_patch(827))],
        32112: [_entry(_patch(711))],
    }
    rc, summary, _err = _run_capture(monkeypatch, capsys, patches, prs)

    assert rc == 2
    collisions = summary["line_collisions"]
    assert len(collisions) == 1
    assert collisions[0]["overlaps"] == []
    assert collisions[0]["unknown"] is False


def test_un_patch_tronque_marque_le_recouvrement_comme_inconnu(monkeypatch, capsys):
    """Un patch tronque ne vaut PAS preuve d'absence de recouvrement."""
    prs = [_pr(31840, "mcode-cloud-99:CoursIA"),
           _pr(32112, "myia-po-2027:CoursIA")]
    patches = {
        # 40 lignes annoncees, 2 vues : le patch est tronque par l'API.
        31840: [_entry(_patch(86), additions=40, deletions=0)],
        32112: [_entry(_patch(711))],
    }
    rc, summary, _err = _run_capture(monkeypatch, capsys, patches, prs)

    assert rc == 2
    collisions = summary["line_collisions"]
    assert len(collisions) == 1
    assert collisions[0]["unknown"] is True, "un patch tronque reste inconcluant"
    assert collisions[0]["overlaps"] == []
    tronque = [
        c for c in summary["other_lane_collisions"]
        if c["number"] == 31840
    ][0]
    assert tronque["line_ranges"][FICHIER]["complete"] is False


def test_le_patch_illegible_ne_produit_pas_de_verdict_faux(monkeypatch, capsys):
    """Un fetch muet ne casse pas le rapport : les ranges sont vides."""
    prs = [_pr(32054, "myia-po-2023:CoursIA")]
    rc, summary, _err = _run_capture(monkeypatch, capsys, {}, prs)

    assert rc == 2
    assert summary["line_collisions"] == []
    collision = summary["other_lane_collisions"][0]
    assert collision["line_ranges"] == {}
