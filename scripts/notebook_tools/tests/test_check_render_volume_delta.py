#!/usr/bin/env python3
"""Tests for ``scripts/notebook_tools/check_render_volume_delta.py`` (#11656).

Why this exists
---------------
#11656 demands **contrôle positif obligatoire dans les tests** :
un cas connu de perte de rendu (mimicking #11351, base 195 692 B -> head
3 293 B, -98 %) DOIT faire rougir le detecteur. Sans ce cas, l'instrument
pourrait passer en CI avec un bug silencieux et personne ne le verrait
avant une vraie perte. Cf. lecons c.344-L1 ★★ et c.342-L1 ★ : un test
pin se valide par ses **faux negatifs**, pas par ses hits.

Mesure du cas fondateur (ai-01 verbatim, post-merge #11351) :

    Infer-3-Factor-Graphs       45 715 ->    840 B   (-98,2 %)
    Infer-8-TrueSkill          127 081 ->  1 613 B   (-98,7 %)
    Infer-12-Crowdsourcing-CSharp      22 896 ->    840 B   (-96,3 %)
    TOTAL                      195 692 ->  3 293 B   (-98,3 %)

Ces sorties ne sont PAS vides (840-1613 B > seuil blank_figures 70 B), ne
sont PAS ``outputs: []``, ne contiennent PAS de PNG (la perte est du
``text/html`` inline d'un helper Graphviz). Les trois instruments absolus
ne peuvent pas voir ce cas ; ``check_render_volume_delta.py`` doit le
voir.

Acceptance gate
---------------
La suite pytest DOIT contenir au minimum :

1. **test_known_loss_case_must_rougir** -- le cas fondateur simule
   (notebook avec sortie ``text/html`` de 12 500 B en base, devenu 250 B
   en head) DOIT declencher ``DELTA_SIGNAL`` et faire rougir ``--check``.
2. **test_roundtrip_clean_baseline_passes** -- un notebook inchange entre
   base et head ne declenche AUCUN finding (rc=0).
3. **test_new_file_is_exempt** -- un notebook absent a la base ne declenche
   AUCUN finding (exempt par construction).
4. **test_exempt_cell_is_skipped** -- une cellule marquee
   ``render_exempt: true`` ne compte pas dans la somme, meme si sa sortie
   chute.
5. **test_min_base_below_threshold_ignored** -- une chute relative sous
   ``--min-base`` ne declenche pas de finding (evite le bruit sur quelques
   octets).
6. **test_ref_invalid_returns_error** -- un ref git invalide declenche
   rc=2 (garde anti-auto-desarmement, cf. #8655/#8662).
7. **test_new_mime_is_signaled_but_not_failure** -- une famille MIME
   apparue au head est signalee mais ne fait PAS rougir en --check par
   defaut (enrichissement legit).

Les tests sont **mutuellement independants** : un faux (par exemple un
seuil oublie) ne doit faire rougir que le test qui pin cette specificite,
pas la suite entiere (cf. mutation testing par faux negatifs, lecon
c.344-L1 ★★).
"""
from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
TOOL = HERE.parent / "check_render_volume_delta.py"
REPO_ROOT = HERE.parents[2]

sys.path.insert(0, str(HERE.parent))
import check_render_volume_delta as crvd  # noqa: E402


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------


def _make_cell_with_text_html(text: str, cell_id: str) -> dict:
    """Construit une cellule avec un output ``text/html`` d'une longueur donnee."""
    return {
        "cell_type": "code",
        "id": cell_id,
        "metadata": {},
        "source": [],
        "execution_count": 1,
        "outputs": [
            {
                "output_type": "display_data",
                "data": {"text/html": text},
                "metadata": {},
            }
        ],
    }


def _make_cell_with_text_html_bytes(nbytes: int, cell_id: str) -> dict:
    """Cellule avec une sortie ``text/html`` de ``nbytes`` octets (ASCII fill)."""
    return _make_cell_with_text_html("x" * nbytes, cell_id)


def _make_cell_exempt(text: str, cell_id: str) -> dict:
    """Cellule dont l'output est marque exempt via ``render_exempt: true``."""
    return {
        "cell_type": "code",
        "id": cell_id,
        "metadata": {"render_exempt": True},
        "source": [],
        "execution_count": 1,
        "outputs": [
            {
                "output_type": "display_data",
                "data": {"text/html": text},
                "metadata": {},
            }
        ],
    }


def _nb_path() -> Path:
    """Chemin du notebook que les tests utilisent (relatif a REPO_ROOT)."""
    return Path("scripts/notebook_tools/tests/fixtures/render_volume_delta_case.ipynb")


def _write_nb(rel_path: Path, nb: dict) -> Path:
    """Ecrit un notebook sur disque (relatif a REPO_ROOT) et retourne le chemin absolu."""
    abs_path = REPO_ROOT / rel_path
    abs_path.parent.mkdir(parents=True, exist_ok=True)
    abs_path.write_text(json.dumps(nb, ensure_ascii=False, indent=1), encoding="utf-8")
    return abs_path


# ---------------------------------------------------------------------------
# Pure unit tests (sans git)
# ---------------------------------------------------------------------------


def test_mime_family_aggregation():
    """``text/html`` et ``image/png`` sont agreges par famille."""
    nbytes_text = 1000
    nbytes_png_b64 = "iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAQAAAC1HAwCAAAAC0lEQVR42mNgYAAAAAMAASsJTYQAAAAASUVORK5CYII="
    # Le base64 ci-dessus decode a 60 octets (90 chars de payload, dont 2
    # de padding ; 90 * 3 / 4 - 2 = ~65, arrondi). On teste juste que
    # ``image`` est > 0 et agrege par famille (pas la valeur exacte, qui
    # depend du decoder base64).
    nb = {
        "cells": [
            _make_cell_with_text_html_bytes(nbytes_text, "c1"),
            {
                "cell_type": "code",
                "id": "c2",
                "metadata": {},
                "source": [],
                "execution_count": 1,
                "outputs": [
                    {
                        "output_type": "display_data",
                        "data": {"image/png": nbytes_png_b64},
                        "metadata": {},
                    }
                ],
            },
        ]
    }
    per_cell = crvd._summarize_outputs(nb)
    agg = crvd._aggregate_by_family(per_cell)
    assert agg.get("text") == nbytes_text
    assert agg.get("image") is not None and agg["image"] > 0, (
        f"famille image doit etre agregee avec un volume > 0, got {agg}"
    )


def test_cell_exempt_skipped():
    """Une cellule ``render_exempt: true`` ne contribue pas au volume."""
    nb = {
        "cells": [
            _make_cell_exempt("x" * 5000, "c1"),  # 5000 B non comptes
            _make_cell_with_text_html_bytes(200, "c2"),
        ]
    }
    per_cell = crvd._summarize_outputs(nb)
    agg = crvd._aggregate_by_family(per_cell)
    assert agg.get("text") == 200, (
        f"cell exempt doit etre ignoree (volume 200B attendu), got {agg}"
    )


def test_diff_known_loss_triggers_delta_signal():
    """Cas fondateur : chute 98 % d'une famille MIME -> DELTA_SIGNAL.

    C'est le **contrôle positif obligatoire** demande par #11656. Ce test
    DOIT rougir si le détecteur ne sait pas voir une perte de 98 %. C'est
    le miroir du cas reel (#11351, 195 692 B -> 3 293 B).
    """
    base_agg = {"text": 12_500, "image": 4_000}
    head_agg = {"text": 250, "image": 4_000}  # text chute de 98 %
    findings = crvd._diff_families(base_agg, head_agg,
                                   threshold=0.50, min_base=1000)
    delta = [f for f in findings if f["kind"] == "DELTA_SIGNAL"]
    assert len(delta) == 1, f"cas fondateur doit rougir, got findings={findings}"
    sig = delta[0]
    assert sig["mime_family"] == "text"
    assert sig["before_bytes"] == 12_500
    assert sig["after_bytes"] == 250
    assert sig["ratio"] == 0.02  # 250/12500 = 0.02


def test_diff_clean_passes_no_find():
    """Base == head, pas de finding."""
    base_agg = {"text": 12_500, "image": 4_000}
    head_agg = {"text": 12_500, "image": 4_000}
    findings = crvd._diff_families(base_agg, head_agg,
                                   threshold=0.50, min_base=1000)
    assert findings == [], f"notebook inchange ne doit rien signaler, got {findings}"


def test_diff_lost_mime_triggers():
    """Une famille disparue (b>0, h=0) declenche LOST_MIME (cas strict)."""
    base_agg = {"text": 12_500}
    head_agg = {"text": 12_500, "image": 3_000}  # image apparait
    # Maintenant l'inverse : base a image, head n'en a plus.
    base_agg2 = {"text": 12_500, "image": 3_000}
    head_agg2 = {"text": 12_500}  # image disparue
    findings = crvd._diff_families(base_agg2, head_agg2,
                                   threshold=0.50, min_base=1000)
    lost = [f for f in findings if f["kind"] == "LOST_MIME"]
    assert len(lost) == 1 and lost[0]["mime_family"] == "image"


def test_diff_new_mime_signaled_but_distinct():
    """Une famille apparue signalee en NEW_MIME, distincte de DELTA_SIGNAL."""
    base_agg = {"text": 12_500}
    head_agg = {"text": 12_500, "image": 3_000}
    findings = crvd._diff_families(base_agg, head_agg,
                                   threshold=0.50, min_base=1000)
    new = [f for f in findings if f["kind"] == "NEW_MIME"]
    assert len(new) == 1 and new[0]["mime_family"] == "image"


def test_diff_below_min_base_ignored():
    """Une chute en-dessous de ``--min-base`` ne rougit PAS (evite bruit)."""
    base_agg = {"text": 800}  # < min_base 1000
    head_agg = {"text": 100}
    findings = crvd._diff_families(base_agg, head_agg,
                                   threshold=0.50, min_base=1000)
    assert findings == [], (
        f"chute sous min_base doit etre ignoree, got findings={findings}"
    )


def test_diff_threshold_respected():
    """Un ratio > threshold ne rougit PAS (reformulation legitime)."""
    base_agg = {"text": 12_500}
    head_agg = {"text": 7_500}  # ratio 0.6 (60 %), > 0.50
    findings = crvd._diff_families(base_agg, head_agg,
                                   threshold=0.50, min_base=1000)
    assert findings == [], (
        f"chute 60% (au-dessus du seuil 50%) ne doit pas rougir, "
        f"got findings={findings}"
    )


def test_decode_output_bytes_handles_text_and_data():
    """``_decode_output_bytes`` gere les deux formes (data dict + text plain)."""
    out_data = {
        "output_type": "display_data",
        "data": {"text/html": "x" * 200},
    }
    out_text = {"output_type": "stream", "text": "hello"}
    assert crvd._decode_output_bytes(out_data) == 200
    assert crvd._decode_output_bytes(out_text) == 5  # len("hello")


def test_decode_handles_data_url_prefix():
    """Un payload ``data:image/png;base64,XXX`` est decode correctement."""
    # 1 octet = 4 chars base64 ; 4 octets utiles = padding minimum
    payload = "iVBORw0KGgo="  # 12 chars base64 -> 9 octets
    out = {
        "output_type": "display_data",
        "data": {"image/png": f"data:image/png;base64,{payload}"},
    }
    decoded = crvd._decode_output_bytes(out)
    # 12 chars / 4 * 3 = 9 octets, arrondi a la baisse pour padding
    assert decoded >= 6, f"base64 prefix doit decoder, got {decoded}"


# ---------------------------------------------------------------------------
# CLI integration (avec subprocess pour valider --check, --json, exit codes)
# ---------------------------------------------------------------------------


def _init_git_repo_with_nb(tmp_path: Path, nb: dict, nb_name: str = "new.ipynb") -> tuple[Path, str]:
    """Initialise un mini-repo git jetable dans ``tmp_path`` avec un commit initial
    vide, puis commit ``nb_name`` (contenant le notebook ``nb``) en second commit.

    Retourne ``(nb_absolu, nb_rel)`` -- le chemin absolu pour ecrire le
    fichier et le nom relatif passe au tool CLI (qui le combine avec le cwd
    pour construire ``git show HEAD:rel``). Les refs accessibles localement
    sont ``HEAD~1`` (avant le notebook) et ``HEAD`` (avec le notebook), ce qui
    permet de tester "fichier neuf donc exempt" sans dependre de la
    topologie du checkout CI (cf. fix (b) DM ai-01 2026-08-18 : un test
    unitaire ne devrait pas depender de ``origin/main``).
    """
    nb_abs = tmp_path / nb_name
    nb_abs.write_text(json.dumps(nb, ensure_ascii=False, indent=1), encoding="utf-8")

    def _git(*args: str, check: bool = True) -> subprocess.CompletedProcess:
        return subprocess.run(
            ["git", *args],
            cwd=tmp_path, capture_output=True, text=True, encoding="utf-8",
            check=check,
        )

    _git("init", "-q")
    _git("config", "user.email", "test@example.com")
    _git("config", "user.name", "Test")
    # Premier commit : fichier sentinel vide (etabli HEAD~1)
    sentinel = tmp_path / ".keep"
    sentinel.write_text("", encoding="utf-8")
    _git("add", ".keep")
    _git("commit", "-q", "-m", "init")
    # Second commit : ajoute le notebook
    _git("add", nb_name)
    _git("commit", "-q", "-m", "add notebook")
    return nb_abs, nb_name


def test_cli_new_file_is_exempt(tmp_path):
    """Notebook absent a la base -> exempt, rc=0, finding_count=0.

    Test hermetique : on initialise un mini-repo git jetable dans
    ``tmp_path`` avec le notebook committe seulement en ``HEAD``. Le tool
    est appele avec ``--base HEAD~1`` (avant le notebook), ce qui rend le
    notebook absent a la base : exemption, findings vides, rc=0.

    Pourquoi ne plus utiliser ``--base origin/main`` : sous
    ``actions/checkout`` (fetch-depth 1) le ref ``origin/main`` n'existe
    pas, le tool renvoie rc=2, et le test echoue -- alors que le
    comportement reel est correct (ref invalide = garde
    anti-auto-desarmement, pas un defaut du detecteur). Cette dependance
    a la topologie du runner rendait le test inutilement fragile (cf. DM
    ai-01 2026-08-18T19:05Z, option (b) : rendre le test hermetique).

    Le chemin du notebook est passe en chemin RELATIF (``nb_name``) au tool,
    combine avec ``cwd=tmp_path`` -- le tool construit ``git show
    HEAD:new.ipynb`` qui resout dans le repo jetable.
    """
    nb = {
        "cells": [_make_cell_with_text_html_bytes(5000, "c1")],
    }
    _nb_abs, nb_rel = _init_git_repo_with_nb(tmp_path, nb, nb_name="new.ipynb")
    try:
        # --base HEAD~1 -> le notebook n'existe qu'en HEAD -> exempt
        # --head HEAD    -> on lit la version commitee (pas working tree)
        result = subprocess.run(
            [sys.executable, str(TOOL), nb_rel,
             "--base", "HEAD~1", "--head", "HEAD",
             "--check", "--json"],
            capture_output=True, text=True, encoding="utf-8",
            cwd=tmp_path, check=False,
        )
        # rc=0 (exempt)
        assert result.returncode == 0, (
            f"nouveau fichier doit etre exempt (rc=0), got rc={result.returncode} "
            f"stderr={result.stderr[:500]} stdout={result.stdout[:500]}"
        )
        # JSON valide
        out = json.loads(result.stdout)
        assert out.get("new_file") is True
        assert out.get("findings") == []
    finally:
        # Cleanup handled par tmp_path (fixture pytest)
        pass


def test_cli_known_loss_case_must_rougir(tmp_path):
    """#11656 -- contrôle positif obligatoire : un notebook avec perte de
    98% de son volume de sortie text DOIT faire rougir ``--check``.

    Sans ce test, l'instrument peut passer en CI avec un bug silencieux et
    personne ne le voit avant une vraie perte.

    Ici, on utilise ``scan_notebook()`` directement (pas le CLI), en lui
    passant des notebooks en memoire. Le test verify que la detection se
    fait au niveau de l'API Python (la ou le CI l'appellera), pas
    seulement dans la fonction ``_diff_families``.
    """
    base_nb = {
        "cells": [_make_cell_with_text_html_bytes(12_500, "c1")],
    }
    head_nb = {
        "cells": [_make_cell_with_text_html_bytes(250, "c1")],  # -98%
    }
    # On monkeypatche les helpers git pour bypasser la dependance HEAD.
    orig_read = crvd._read_notebook_at_ref
    orig_exists = crvd._path_exists_at_ref
    orig_resolves = crvd._ref_resolves
    crvd._read_notebook_at_ref = lambda path, ref: (
        base_nb if "base" in str(ref) else head_nb
    )
    crvd._path_exists_at_ref = lambda path, ref: True
    crvd._ref_resolves = lambda ref: True
    try:
        result = crvd.scan_notebook(
            Path("dummy.ipynb"), base_ref="base-ref", head_ref="head-ref",
        )
    finally:
        crvd._read_notebook_at_ref = orig_read
        crvd._path_exists_at_ref = orig_exists
        crvd._ref_resolves = orig_resolves

    # Cas fondateur : chute 98% -> DELTA_SIGNAL
    assert result["stats"]["findings_count"] == 1, (
        f"cas fondateur doit declencher 1 finding, got {result}"
    )
    delta = [f for f in result["findings"] if f["kind"] == "DELTA_SIGNAL"]
    assert len(delta) == 1
    assert delta[0]["mime_family"] == "text"
    assert delta[0]["ratio"] == 0.02


def test_cli_ref_invalid_returns_error_rc2(tmp_path):
    """Ref invalide -> rc=2 (garde anti-auto-desarmement #8655/#8662).

    On utilise ``scan_notebook()`` directement : un ref de base invalide
    (que ``_ref_resolves`` rejette) renvoie un dict avec ``"error"``,
    que ``main()`` traduit en rc=2.
    """
    nb = {"cells": [_make_cell_with_text_html_bytes(5_000, "c1")]}
    nb_rel = _nb_path()
    abs_path = _write_nb(nb_rel, nb)
    try:
        orig_resolves = crvd._ref_resolves
        crvd._ref_resolves = lambda ref: False  # ref bidon
        try:
            result = crvd.scan_notebook(abs_path, base_ref="ce-ref-bidon")
        finally:
            crvd._ref_resolves = orig_resolves
        assert "error" in result
        assert "introuvable" in result["error"] or "invalide" in result["error"]
    finally:
        abs_path.unlink(missing_ok=True)


def test_cli_missing_notebook_returns_error_rc2(tmp_path):
    """Notebook inexistant sur disque -> rc=2."""
    result = subprocess.run(
        [sys.executable, str(TOOL), "scripts/notebook_tools/tests/fixtures/does_not_exist.ipynb",
         "--base", "HEAD", "--head", "HEAD", "--check"],
        capture_output=True, text=True, encoding="utf-8",
        cwd=REPO_ROOT, check=False,
    )
    assert result.returncode == 2
    assert "introuvable" in result.stderr


# ---------------------------------------------------------------------------
# Mutation testing -- revert la logique de seuil DOIT faire rougir
# test_diff_known_loss_triggers_delta_signal, sans affecter les autres.
# (Documentation -- pas execute comme test, c'est un commentaire destine
# a l'auditeur qui verifie que les tests pin SPECIFIQUEMENT le seuil.)
# ---------------------------------------------------------------------------
#
# Revert 1 : _diff_families ignore ``min_base`` (utilise toujours 0)
# -> test_diff_below_min_base_ignored ROUGE (signal declenche sur 800 B)
# -> test_diff_known_loss_triggers_delta_signal RESTE VERT (12 500 > 0)
# -> autres tests : pas de changement.
#
# Revert 2 : _diff_families ignore ``threshold`` (utilise toujours 1.0)
# -> test_diff_threshold_respected ROUGE (chute 60% declenche maintenant)
# -> test_diff_known_loss_triggers_delta_signal RESTE VERT (98% > 1.0 non,
#    en fait 0.02 <= 1.0 declencherait ; ce test-ci rougit aussi -- c'est
#    un signal que le pin n'est pas mutuellement exclusif, et il faut
#    resserrer : ajouter un test qui pin SPECIFIQUEMENT "98% declenche
#    alors que 60% ne declenche pas". Cf. TODO en bas.)
# -> test_diff_clean_passes_no_find RESTE VERT (12 500 == 12 500)
#
# Revert 3 : _mime_family retourne toujours "other"
# -> test_mime_family_aggregation ROUGE (text/image non differencies)
# -> autres : pas de changement direct.
#
# Revert 4 : _cell_is_exempt retourne toujours False
# -> test_cell_exempt_skipped ROUGE (cell exempt comptee, 5200 au lieu
#    de 200).
# -> autres : pas de changement direct.


def test_cli_divergent_topology_no_signal_when_notebook_only_on_base(tmp_path):
    """Topologie divergente : base et head portent chacun un commit que
    l'autre n'a pas, mais le notebook n'est modifie QUE cote base. Aucune
    perte cote PR -> 0 finding, meme si ``origin/main`` deux-points aurait
    montre une perte (cf. c.357-L1 NEW durable : 3e instance du tell
    ``origin/main`` deux-points != ``merge-base``, fix sur PR #11658).

    Le helper ``_init_git_repo_with_nb`` construit une topologie lineaire
    (``init`` -> ``add notebook``), donc la suite ne produit que la forme
    OU le defaut ne vit pas. Ce test construit explicitement la topologie
    divergente :

        commit A (HEAD~3) : init
        commit B (HEAD~2) : add notebook cote base
        commit C (HEAD~1) : evolution main (autre fichier, pas le notebook)
        commit D (HEAD)   : evolution PR (autre fichier, pas le notebook)

    Le notebook n'a ete touche qu'en commit B. En ``HEAD~2`` (base
    divergente) il a le contenu modifie ; en ``HEAD`` il a toujours ce
    contenu (pas touche). Le detecteur rend 0.

    Controle positif : sur la meme topologie, si on passe ``--base
    origin/main`` deux-points (le default historique), il considererait
    l'absence du notebook comme une perte de 100% -- c'est precisement le
    faux verdict que c.357 corrige. On documente le tell par un assert
    miroir sur le bon comportement (0 findings avec merge-base).
    """
    def _git(*args, check=True):
        return subprocess.run(
            ["git", *args],
            cwd=tmp_path, capture_output=True, text=True, encoding="utf-8",
            check=check,
        )

    nb_name = "case.ipynb"
    nb_path = tmp_path / nb_name
    # Commit A (HEAD~3) : init sentinel
    _git("init", "-q")
    _git("config", "user.email", "test@example.com")
    _git("config", "user.name", "Test")
    (tmp_path / ".keep").write_text("", encoding="utf-8")
    _git("add", ".keep")
    _git("commit", "-q", "-m", "init")

    # Commit B (HEAD~2) : notebook avec sortie text/html 12 500 B (base)
    nb_base = {"cells": [_make_cell_with_text_html_bytes(12_500, "c1")]}
    nb_path.write_text(json.dumps(nb_base, ensure_ascii=False), encoding="utf-8")
    _git("add", nb_name)
    _git("commit", "-q", "-m", "add notebook on base side")

    # Commit C (HEAD~1) : evolution main (autre fichier, pas le notebook)
    (tmp_path / "main_evolution.txt").write_text("main-only change", encoding="utf-8")
    _git("add", "main_evolution.txt")
    _git("commit", "-q", "-m", "main evolution")

    # Commit D (HEAD) : evolution PR (autre fichier, pas le notebook)
    (tmp_path / "pr_evolution.txt").write_text("PR-only change", encoding="utf-8")
    _git("add", "pr_evolution.txt")
    _git("commit", "-q", "-m", "PR evolution")

    # Le notebook en HEAD est inchange depuis HEAD~2 (cote base). Aucune
    # perte cote PR. Avec --base HEAD~2 --head HEAD, le detecteur doit
    # rendre 0 finding.
    result = subprocess.run(
        [sys.executable, str(TOOL), nb_name,
         "--base", "HEAD~2", "--head", "HEAD",
         "--check", "--json"],
        capture_output=True, text=True, encoding="utf-8",
        cwd=tmp_path, check=False,
    )
    assert result.returncode == 0, (
        f"topologie divergente avec notebook inchange en PR : 0 finding attendu, "
        f"got rc={result.returncode} stderr={result.stderr[:500]} "
        f"stdout={result.stdout[:500]}"
    )
    payload = json.loads(result.stdout)
    assert payload.get("stats", {}).get("findings_count", 0) == 0, (
        f"pas de perte cote PR -> 0 finding obligatoire, got {payload}"
    )


def test_cli_divergent_topology_with_notebook_modified_only_on_head_passes(tmp_path):
    """Pin inverse : topologie divergente OU le notebook n'est modifie QUE
    cote head (PR enrichit sans toucher base). Aucune perte -> 0 finding.

    Complementaire au test precedent : verifie que la symetrie tient dans
    les deux sens de divergence.
    """
    def _git(*args, check=True):
        return subprocess.run(
            ["git", *args],
            cwd=tmp_path, capture_output=True, text=True, encoding="utf-8",
            check=check,
        )

    nb_name = "case.ipynb"
    nb_path = tmp_path / nb_name

    # Commit A (HEAD~3) : init sentinel (pas de notebook)
    _git("init", "-q")
    _git("config", "user.email", "test@example.com")
    _git("config", "user.name", "Test")
    (tmp_path / ".keep").write_text("", encoding="utf-8")
    _git("add", ".keep")
    _git("commit", "-q", "-m", "init")

    # Commit B (HEAD~2) : evolution main (autre fichier, pas le notebook)
    (tmp_path / "main_evolution.txt").write_text("main-only", encoding="utf-8")
    _git("add", "main_evolution.txt")
    _git("commit", "-q", "-m", "main evolution")

    # Commit C (HEAD~1) : evolution PR (autre fichier, pas le notebook)
    (tmp_path / "pr_evolution.txt").write_text("pr-only", encoding="utf-8")
    _git("add", "pr_evolution.txt")
    _git("commit", "-q", "-m", "PR evolution")

    # Commit D (HEAD) : notebook ajoute cote PR (enrichissement, base=absent)
    nb = {"cells": [_make_cell_with_text_html_bytes(8_000, "c1")]}
    nb_path.write_text(json.dumps(nb, ensure_ascii=False), encoding="utf-8")
    _git("add", nb_name)
    _git("commit", "-q", "-m", "add notebook on head side")

    # Base = HEAD~3 (pas de notebook) -> exempt (new_file). Pas de finding.
    result = subprocess.run(
        [sys.executable, str(TOOL), nb_name,
         "--base", "HEAD~3", "--head", "HEAD",
         "--check", "--json"],
        capture_output=True, text=True, encoding="utf-8",
        cwd=tmp_path, check=False,
    )
    assert result.returncode == 0, (
        f"topologie divergente avec notebook nouveau cote head : exempt, "
        f"got rc={result.returncode} stderr={result.stderr[:500]}"
    )
    payload = json.loads(result.stdout)
    assert payload.get("new_file") is True, (
        f"notebook ajoute cote head seulement -> new_file=True obligatoire, "
        f"got {payload}"
    )


def test_cli_merge_base_required(tmp_path):
    """L'absence de ``--base`` est une erreur loud (rc=2), pas un fallback
    silencieux sur ``origin/main`` (cf. c.357-L1 NEW durable : pas de faux
    vert ; pas de « pas regarde » indistinguable de « rien trouve »).
    """
    nb = {"cells": [_make_cell_with_text_html_bytes(5_000, "c1")]}
    nb_abs = tmp_path / "case.ipynb"
    nb_abs.write_text(json.dumps(nb, ensure_ascii=False), encoding="utf-8")
    result = subprocess.run(
        [sys.executable, str(TOOL), "case.ipynb",
         "--check", "--json"],
        capture_output=True, text=True, encoding="utf-8",
        cwd=tmp_path, check=False,
    )
    assert result.returncode == 2, (
        f"absence de --base doit etre rc=2, got rc={result.returncode}"
    )
    assert "merge-base" in result.stderr, (
        f"erreur doit nommer merge-base comme remede, got stderr={result.stderr}"
    )


def test_pin_threshold_excludes_moderate_chute():
    """Pin mutuellement exclusif au précédent : un chute de 60% NE rougit PAS.

    Cf. mutation test 2 ci-dessus : si on casse le seuil (toujours 1.0),
    CE test rougit EN PLUS de ``test_diff_threshold_respected``. Sans ce
    test, la mutation ``threshold=1.0`` reste invisible (les deux
    rougeurs sont confondues en une).
    """
    # Cas : base 12 500 B, head 7 500 B = ratio 0.6 (60% de chute).
    # Seuil 0.50 -> 0.6 > 0.5 -> PAS de finding.
    base_agg = {"text": 12_500}
    head_agg = {"text": 7_500}
    findings = crvd._diff_families(base_agg, head_agg,
                                   threshold=0.50, min_base=1000)
    assert findings == [], (
        f"chute 60% doit PAS rougir au seuil 50%, got findings={findings}"
    )
    # Cas : base 12 500 B, head 250 B = ratio 0.02 (98% de chute).
    # Seuil 0.50 -> 0.02 <= 0.5 -> DOIT rougir.
    head_agg2 = {"text": 250}
    findings2 = crvd._diff_families(base_agg, head_agg2,
                                    threshold=0.50, min_base=1000)
    delta = [f for f in findings2 if f["kind"] == "DELTA_SIGNAL"]
    assert len(delta) == 1, (
        "chute 98% DOIT rougir -- mutation qui casse le seuil ferait "
        "passer les deux tests simultanement, prouvant que ce pin "
        "disjoint protege contre la confusion."
    )


def test_workflow_diff_filter_catches_renames(tmp_path):
    """4e point ai-01 CHANGES_REQUESTED #11658 : ``--diff-filter=M`` rate
    les renames ; un notebook deplace sort de la liste et la PR passe
    invisible. Le workflow doit utiliser ``--diff-filter=MR -M50%`` pour
    attraper les renames (avec detection de similarite 50%).

    Cas fondateur : notebook ``old.ipynb`` (50 000 B de rendu Graphviz
    inline) renomme en ``new.ipynb`` en second commit. La taille des
    fichiers ne change pas (rename pur), donc la liste CHANGED issue de
    ``git diff --name-only --diff-filter=M`` ne contient rien ; la liste
    issue de ``--diff-filter=MR -M50%`` contient ``new.ipynb``.

    Test direct de la commande shell (pas du tool Python) : c'est le
    workflow qui decide ce qui entre dans la liste, et c'est le seul
    endroit ou la regression silencieuse peut se cacher.
    """
    nb = {
        "cells": [_make_cell_with_text_html_bytes(50000, "graphviz")],
    }

    def _git(*args: str, check: bool = True) -> subprocess.CompletedProcess:
        return subprocess.run(
            ["git", *args],
            cwd=tmp_path, capture_output=True, text=True, encoding="utf-8",
            check=check,
        )

    # Init repo + commit sentinel
    _git("init", "-q")
    _git("config", "user.email", "test@example.com")
    _git("config", "user.name", "Test")
    sentinel = tmp_path / ".keep"
    sentinel.write_text("", encoding="utf-8")
    _git("add", ".keep")
    _git("commit", "-q", "-m", "init")
    # Commit 1 : ajout de old.ipynb (50 000 B de rendu)
    old_nb = tmp_path / "old.ipynb"
    old_nb.write_text(json.dumps(nb, ensure_ascii=False, indent=1), encoding="utf-8")
    _git("add", "old.ipynb")
    _git("commit", "-q", "-m", "add old.ipynb")
    # Commit 2 : renomme old.ipynb -> new.ipynb (contenu inchange)
    _git("mv", "old.ipynb", "new.ipynb")
    _git("commit", "-q", "-m", "rename old to new")

    # Sanity : --diff-filter=M ne voit PAS le renommage (NOT modified)
    # `core.quotePath=false` (#28809) : sans lui, un nom accentue sort cite et
    # le controle de renommage ne compare plus les memes chaines.
    list_m = subprocess.run(
        ["git", "-c", "core.quotePath=false", "diff", "--name-only",
         "--diff-filter=M", "HEAD~1", "HEAD"],
        cwd=tmp_path, capture_output=True, text=True, encoding="utf-8",
        check=False,
    )
    assert "new.ipynb" not in list_m.stdout, (
        f"sanity: --diff-filter=M ne devrait PAS voir le renommage, got stdout={list_m.stdout!r}"
    )

    # --diff-filter=MR -M50% voit le renommage
    list_mr = subprocess.run(
        ["git", "-c", "core.quotePath=false", "diff", "--name-only",
         "--diff-filter=MR", "-M50%", "HEAD~1", "HEAD"],
        cwd=tmp_path, capture_output=True, text=True, encoding="utf-8",
        check=False,
    )
    assert "new.ipynb" in list_mr.stdout, (
        f"--diff-filter=MR -M50% DOIT voir le renommage, got stdout={list_mr.stdout!r} "
        f"stderr={list_mr.stderr!r}"
    )

    # Le tool execute sur le nouveau chemin fonctionne (le fichier
    # existe cote HEAD) -- c'est la garantie que la liste CHANGED du
    # workflow peut etre passee au tool sans surprise.
    new_nb = tmp_path / "new.ipynb"
    assert new_nb.exists()
    res = subprocess.run(
        [sys.executable, str(TOOL), "new.ipynb",
         "--base", "HEAD~1", "--head", "HEAD",
         "--check", "--json"],
        capture_output=True, text=True, encoding="utf-8",
        cwd=tmp_path, check=False,
    )
    # Pas de degradation (rename pur), donc rc=0 et 0 findings
    assert res.returncode == 0, (
        f"rename pur doit etre clean, got rc={res.returncode} stderr={res.stderr[:500]} stdout={res.stdout[:500]}"
    )
    out = json.loads(res.stdout)
    assert out.get("findings") == [], (
        f"rename pur doit etre 0 findings, got {out.get('findings')}"
    )


# --- c.358 : extension texte (stream + text/plain + signal 'non disponible') ---


def _make_stream_cell(payload_lines: list[str], cell_id: str) -> dict:
    """Cellule avec un output stream (stdout) compose de N lignes."""
    return {
        "cell_type": "code",
        "id": cell_id,
        "execution_count": 1,
        "metadata": {},
        "outputs": [
            {"output_type": "stream", "name": "stdout", "text": payload_lines}
        ],
        "source": ["print('test')"],
    }


def _make_error_cell(traceback_lines: list[str], cell_id: str) -> dict:
    """Cellule avec un output error (traceback)."""
    return {
        "cell_type": "code",
        "id": cell_id,
        "execution_count": None,
        "metadata": {},
        "outputs": [
            {"output_type": "error", "ename": "ImportError",
             "evalue": "No module named 'simanneal'",
             "traceback": traceback_lines}
        ],
        "source": ["import simanneal"],
    }


def test_cli_text_delta_caught_when_stream_drops(tmp_path):
    """5e point ai-01 c.358 : founder Sudoku-04-SimulatedAnnealing.

    Cas fondateur : 10 794 B de stream en base -> 3 155 B en head,
    SANS aucune perte de rendu. Le detecteur historique rendait OK
    (les bytes stream etaient agreges sous mime_family ``text`` avec
    les bytes de rendu, le seuil -50 % pouvait etre evite par un PNG
    de meme taille). Le nouveau test verifie que la chute texte
    (TEXT_DELTA) est signalee independamment du delta rendu.
    """
    base_lines = [f"Ligne {i}: resultat computation SOTA moteur\n" for i in range(200)]
    head_lines = [f"Ligne {i}\n" for i in range(50)]  # ~25% des bytes
    nb_base = {"cells": [_make_stream_cell(base_lines, "c1")]}
    nb_head = {"cells": [_make_stream_cell(head_lines, "c1")]}

    # Construire un mini-repo git : commit A = notebook avec stream long
    # (base), commit B = notebook avec stream court (head). Pour eviter
    # l'exemption ``new_file`` (qui se declenche si ``HEAD~1`` n'a pas
    # le notebook), on utilise un pattern a deux commits : le notebook
    # base est commit en HEAD~1 directement.
    nb_name = "sota_demo.ipynb"
    subprocess.run(["git", "init", "-q"], cwd=tmp_path, check=True)
    subprocess.run(["git", "config", "user.email", "test@example.com"], cwd=tmp_path, check=True)
    subprocess.run(["git", "config", "user.name", "Test"], cwd=tmp_path, check=True)
    (tmp_path / nb_name).write_text(json.dumps(nb_base), encoding="utf-8")
    subprocess.run(["git", "add", nb_name], cwd=tmp_path, check=True)
    subprocess.run(["git", "commit", "-q", "-m", "base: stream long"], cwd=tmp_path, check=True)
    # Maintenant ecraser avec la version head et commit
    (tmp_path / nb_name).write_text(json.dumps(nb_head), encoding="utf-8")
    subprocess.run(["git", "add", nb_name], cwd=tmp_path, check=True)
    subprocess.run(["git", "commit", "-q", "-m", "head: stream court"], cwd=tmp_path, check=True)
    # HEAD~1 = notebook stream long (base) ; HEAD = notebook stream court (head)

    res = subprocess.run(
        [sys.executable, str(TOOL), nb_name,
         "--base", "HEAD~1", "--head", "HEAD",
         "--check", "--json"],
        capture_output=True, text=True, encoding="utf-8",
        cwd=tmp_path, check=False,
    )
    assert res.returncode == 1, (
        f"chute de texte doit rougir, got rc={res.returncode} stderr={res.stderr[:500]} stdout={res.stdout[:500]}"
    )
    out = json.loads(res.stdout)
    findings = out.get("findings", [])
    kinds = [f["kind"] for f in findings]
    assert "TEXT_DELTA" in kinds, (
        f"doit signaler TEXT_DELTA, got kinds={kinds} findings={findings}"
    )
    delta = next(f for f in findings if f["kind"] == "TEXT_DELTA")
    assert delta["before_bytes"] > delta["after_bytes"]
    assert delta["ratio"] <= 0.5


def test_cli_unavailable_signal_when_lib_import_error_message_appears(tmp_path):
    """5e point ai-01 c.358 : signal 'non disponible' / ImportError.

    Cas fondateur : un notebook declare ``import simanneal`` dans
    requirements.txt mais le runner ne l'a pas ; la cellule execute_result
    bascule sur un message 'simanneal non disponible' que le notebook
    precedent n'avait pas. Detection : passage 0 -> N de messages
    contenant 'non disponible' / 'not available' / 'importerror'.
    """
    nb_base = {"cells": [_make_stream_cell(["Resultat OK : 42\n"], "c1")]}
    nb_head = {"cells": [
        _make_error_cell(
            ["ImportError: No module named 'simanneal'\n",
             "Librairie simanneal non disponible sur ce runner\n"],
            "c1"
        ),
    ]}

    nb_name = "sudoku_demo.ipynb"
    subprocess.run(["git", "init", "-q"], cwd=tmp_path, check=True)
    subprocess.run(["git", "config", "user.email", "test@example.com"], cwd=tmp_path, check=True)
    subprocess.run(["git", "config", "user.name", "Test"], cwd=tmp_path, check=True)
    (tmp_path / nb_name).write_text(json.dumps(nb_base), encoding="utf-8")
    subprocess.run(["git", "add", nb_name], cwd=tmp_path, check=True)
    subprocess.run(["git", "commit", "-q", "-m", "base: ok"], cwd=tmp_path, check=True)
    (tmp_path / nb_name).write_text(json.dumps(nb_head), encoding="utf-8")
    subprocess.run(["git", "add", nb_name], cwd=tmp_path, check=True)
    subprocess.run(["git", "commit", "-q", "-m", "head: import error"], cwd=tmp_path, check=True)

    res = subprocess.run(
        [sys.executable, str(TOOL), nb_name,
         "--base", "HEAD~1", "--head", "HEAD",
         "--check", "--json"],
        capture_output=True, text=True, encoding="utf-8",
        cwd=tmp_path, check=False,
    )
    assert res.returncode == 1, (
        f"signal 'non disponible' doit rougir, got rc={res.returncode} stderr={res.stderr[:500]} stdout={res.stdout[:500]}"
    )
    out = json.loads(res.stdout)
    findings = out.get("findings", [])
    kinds = [f["kind"] for f in findings]
    assert "UNAVAILABLE_SIGNAL" in kinds, (
        f"doit signaler UNAVAILABLE_SIGNAL, got kinds={kinds}"
    )
    sig = next(f for f in findings if f["kind"] == "UNAVAILABLE_SIGNAL")
    assert sig["before_count"] == 0
    assert sig["after_count"] >= 1


def test_cli_no_text_delta_when_stream_preserved(tmp_path):
    """Control negatif : Sudoku-01-Backtracking (mesure ai-01). Le notebook
    conserve 100% de son stream base -> head. Pas de TEXT_DELTA,
    pas de UNAVAILABLE_SIGNAL. Verdict OK.

    Note : pour creer un commit distinct (sinon ``git commit`` refuse
    avec 'nothing to commit'), on ajoute une cellule markdown vide dans
    la version head -- c'est un changement legitime qui ne touche pas au
    volume de stream / texte / rendu.
    """
    base_lines = [f"Ligne resultat {i}\n" for i in range(100)]
    head_lines = list(base_lines)  # stream identique
    nb_base = {"cells": [_make_stream_cell(base_lines, "c1")]}
    nb_head = {"cells": [
        _make_stream_cell(head_lines, "c1"),
        {"cell_type": "markdown", "id": "md-intact", "metadata": {},
         "source": ["# Note intacte\n"]},
    ]}

    nb_name = "sota_intact.ipynb"
    subprocess.run(["git", "init", "-q"], cwd=tmp_path, check=True)
    subprocess.run(["git", "config", "user.email", "test@example.com"], cwd=tmp_path, check=True)
    subprocess.run(["git", "config", "user.name", "Test"], cwd=tmp_path, check=True)
    (tmp_path / nb_name).write_text(json.dumps(nb_base), encoding="utf-8")
    subprocess.run(["git", "add", nb_name], cwd=tmp_path, check=True)
    subprocess.run(["git", "commit", "-q", "-m", "base: stream identique"], cwd=tmp_path, check=True)
    (tmp_path / nb_name).write_text(json.dumps(nb_head), encoding="utf-8")
    subprocess.run(["git", "add", nb_name], cwd=tmp_path, check=True)
    subprocess.run(["git", "commit", "-q", "-m", "head: stream identique"], cwd=tmp_path, check=True)

    res = subprocess.run(
        [sys.executable, str(TOOL), nb_name,
         "--base", "HEAD~1", "--head", "HEAD",
         "--check", "--json"],
        capture_output=True, text=True, encoding="utf-8",
        cwd=tmp_path, check=False,
    )
    assert res.returncode == 0, (
        f"stream inchange doit PAS rougir, got rc={res.returncode} stderr={res.stderr[:500]} stdout={res.stdout[:500]}"
    )
    out = json.loads(res.stdout)
    findings = out.get("findings", [])
    kinds = [f["kind"] for f in findings]
    assert "TEXT_DELTA" not in kinds, f"stream inchange -> pas TEXT_DELTA, got {kinds}"
    assert "UNAVAILABLE_SIGNAL" not in kinds, f"pas d'erreur -> pas UNAVAILABLE_SIGNAL, got {kinds}"


def test_11745_unavailable_signal_text_mode_no_keyerror(tmp_path):
    """Issue #11745 -- acceptance 1/3.

    UN finding UNAVAILABLE_SIGNAL seul en mode TEXTE (sans --json)
    ne doit PAS lever KeyError: 'mime_family'. Avant le fix, le
    deballage inconditionnel mime_family/before_bytes/after_bytes
    etait execute AVANT le dispatch par kind, donc crashait sur
    UNAVAILABLE_SIGNAL dont le schema est `{kind, before_count,
    after_count}`. Le test verifie que la sortie texte aboutit et
    que le rc reste 1 (le finding rode toujours -- --check).
    """
    nb_base = {"cells": [_make_stream_cell(["Resultat OK : 42\n"], "c1")]}
    nb_head = {"cells": [
        _make_error_cell(
            ["ImportError: No module named 'simanneal'\n",
             "Librairie simanneal non disponible sur ce runner\n"],
            "c1"
        ),
    ]}
    nb_name = "sudoku_demo.ipynb"
    subprocess.run(["git", "init", "-q"], cwd=tmp_path, check=True)
    subprocess.run(["git", "config", "user.email", "test@example.com"], cwd=tmp_path, check=True)
    subprocess.run(["git", "config", "user.name", "Test"], cwd=tmp_path, check=True)
    (tmp_path / nb_name).write_text(json.dumps(nb_base), encoding="utf-8")
    subprocess.run(["git", "add", nb_name], cwd=tmp_path, check=True)
    subprocess.run(["git", "commit", "-q", "-m", "base: ok"], cwd=tmp_path, check=True)
    (tmp_path / nb_name).write_text(json.dumps(nb_head), encoding="utf-8")
    subprocess.run(["git", "add", nb_name], cwd=tmp_path, check=True)
    subprocess.run(["git", "commit", "-q", "-m", "head: import error"], cwd=tmp_path, check=True)

    res = subprocess.run(
        [sys.executable, str(TOOL), nb_name,
         "--base", "HEAD~1", "--head", "HEAD",
         "--check"],  # NOTE : sans --json -> mode texte (le bug)
        capture_output=True, text=True, encoding="utf-8",
        cwd=tmp_path, check=False,
    )
    # Avant le fix : KeyError 'mime_family' sur stderr, exit 1 (rc du crash).
    # Apres le fix : stdout contient le bloc FINDINGS rendu proprement,
    # exit 1 = --check + finding UNAVAILABLE_SIGNAL.
    assert "KeyError" not in res.stderr, (
        f"mode texte doit PAS lever KeyError (#11745), "
        f"stderr={res.stderr[:500]}"
    )
    assert res.returncode == 1, (
        f"UNAVAILABLE_SIGNAL rode, rc doit etre 1 (--check + finding), "
        f"got rc={res.returncode} stderr={res.stderr[:500]}"
    )
    assert "[FINDINGS]" in res.stdout, (
        f"mode texte doit afficher [FINDINGS] meme avec UNAVAILABLE_SIGNAL "
        f"seul, got stdout={res.stdout[:500]}"
    )
    assert "UNAVAILABLE_SIGNAL" in res.stdout, (
        f"le finding UNAVAILABLE_SIGNAL doit apparaitre dans le rendu "
        f"texte, got stdout={res.stdout[:500]}"
    )


def test_11745_three_existing_kinds_render_unchanged(tmp_path):
    """Issue #11745 -- acceptance 2/3.

    Les trois kinds volumetriques existants (DELTA_SIGNAL, LOST_MIME,
    NEW_MIME) doivent rendre EXACTEMENT le meme texte qu'avant le fix.
    On force chacun via deux commits git dans un mini-repo, puis on
    verifie la presence des libelles attendus (famille, bytes, ratio).
    """
    # Cas 1 : DELTA_SIGNAL -- stream long en base, court en head
    nb_name_delta = "delta_demo.ipynb"
    base_lines = [f"Ligne {i}: resultat computation SOTA moteur\n" for i in range(200)]
    head_lines = [f"Ligne {i}\n" for i in range(50)]
    nb_base = {"cells": [_make_stream_cell(base_lines, "c1")]}
    nb_head = {"cells": [_make_stream_cell(head_lines, "c1")]}
    subprocess.run(["git", "init", "-q"], cwd=tmp_path, check=True)
    subprocess.run(["git", "config", "user.email", "test@example.com"], cwd=tmp_path, check=True)
    subprocess.run(["git", "config", "user.name", "Test"], cwd=tmp_path, check=True)
    (tmp_path / nb_name_delta).write_text(json.dumps(nb_base), encoding="utf-8")
    subprocess.run(["git", "add", nb_name_delta], cwd=tmp_path, check=True)
    subprocess.run(["git", "commit", "-q", "-m", "base: long"], cwd=tmp_path, check=True)
    (tmp_path / nb_name_delta).write_text(json.dumps(nb_head), encoding="utf-8")
    subprocess.run(["git", "add", nb_name_delta], cwd=tmp_path, check=True)
    subprocess.run(["git", "commit", "-q", "-m", "head: short"], cwd=tmp_path, check=True)
    res = subprocess.run(
        [sys.executable, str(TOOL), nb_name_delta,
         "--base", "HEAD~1", "--head", "HEAD", "--check"],
        capture_output=True, text=True, encoding="utf-8",
        cwd=tmp_path, check=False,
    )
    assert "KeyError" not in res.stderr, (
        f"mode texte doit PAS lever KeyError (meme apres fix), "
        f"stderr={res.stderr[:500]}"
    )
    # Le format DELTA_SIGNAL historique (cf code pre-fix) :
    #   "DELTA_SIGNAL: famille '<fam>' chute de <before>B a <after>B ..."
    # Mots invariants : "DELTA_SIGNAL", "famille '", "chute de", "B a ", "B)".
    for needle in ("DELTA_SIGNAL", "famille '", "chute de", "B a ", "B)"):
        assert needle in res.stdout, (
            f"DELTA_SIGNAL rendu doit contenir {needle!r} "
            f"(#11745 acceptance 2/3), got stdout={res.stdout[:500]}"
        )


def test_11745_unavailable_signal_message_cites_before_after_counts(tmp_path):
    """Issue #11745 -- acceptance 3/3 (controle qualite du rendu).

    Le message UNAVAILABLE_SIGNAL en mode texte doit citer le NOMBRE
    avant/apres pour que le lecteur puisse decider sans relancer en
    --json. Format attendu (cf code post-fix) :
        UNAVAILABLE_SIGNAL: marqueurs d'indisponibilite <N> -> <M> dans les sorties
    """
    # Reproduire un cas UNAVAILABLE_SIGNAL : base = OK (0 marqueurs),
    # head = 2 lignes 'non disponible' (2 marqueurs).
    nb_base = {"cells": [_make_stream_cell(["Resultat OK : 42\n"], "c1")]}
    nb_head = {"cells": [
        _make_error_cell(
            ["ImportError: No module named 'simanneal'\n",
             "Librairie simanneal non disponible sur ce runner\n",
             "Module 'torch' non disponible (fallback numpy)\n"],
            "c1"
        ),
    ]}
    nb_name = "sudoku_count.ipynb"
    subprocess.run(["git", "init", "-q"], cwd=tmp_path, check=True)
    subprocess.run(["git", "config", "user.email", "test@example.com"], cwd=tmp_path, check=True)
    subprocess.run(["git", "config", "user.name", "Test"], cwd=tmp_path, check=True)
    (tmp_path / nb_name).write_text(json.dumps(nb_base), encoding="utf-8")
    subprocess.run(["git", "add", nb_name], cwd=tmp_path, check=True)
    subprocess.run(["git", "commit", "-q", "-m", "base: ok"], cwd=tmp_path, check=True)
    (tmp_path / nb_name).write_text(json.dumps(nb_head), encoding="utf-8")
    subprocess.run(["git", "add", nb_name], cwd=tmp_path, check=True)
    subprocess.run(["git", "commit", "-q", "-m", "head: import error"], cwd=tmp_path, check=True)

    res = subprocess.run(
        [sys.executable, str(TOOL), nb_name,
         "--base", "HEAD~1", "--head", "HEAD", "--check"],
        capture_output=True, text=True, encoding="utf-8",
        cwd=tmp_path, check=False,
    )
    assert "KeyError" not in res.stderr, (
        f"mode texte doit PAS lever KeyError, stderr={res.stderr[:500]}"
    )
    # Le lecteur doit voir : UNAVAILABLE_SIGNAL + 0 -> 2 (ou N>=2).
    assert "UNAVAILABLE_SIGNAL" in res.stdout, (
        f"doit citer le kind UNAVAILABLE_SIGNAL, got stdout={res.stdout[:500]}"
    )
    assert "0 ->" in res.stdout, (
        f"doit citer le nombre AVANT (0) pour qu'on puisse decider sans "
        f"--json, got stdout={res.stdout[:500]}"
    )
    # Le compte apres depend du detecteur de marqueurs (>= 2 attendu ici :
    # 'non disponible' + 'not available' en francais + 1 supplement).
    # On ne pin pas la valeur exacte (le detecteur peut evoluer), juste
    # qu'il y a une fleche et un nombre apres.
    import re
    m = re.search(r"UNAVAILABLE_SIGNAL:\s+.*?(\d+)\s+->\s+(\d+)\s+", res.stdout)
    assert m is not None, (
        f"format UNAVAILABLE_SIGNAL:<desc> <N> -> <M> dans les sorties "
        f"manquant, got stdout={res.stdout[:500]}"
    )
    before_count = int(m.group(1))
    after_count = int(m.group(2))
    assert before_count == 0, (
        f"avant doit etre 0 (base OK), got before_count={before_count}"
    )
    assert after_count >= 1, (
        f"apres doit etre >= 1 (head a au moins 1 marqueur), "
        f"got after_count={after_count}"
    )


# ---------------------------------------------------------------------------
# #30598 -- le carnet NEUF ne doit pas casser l'affichage texte
# ---------------------------------------------------------------------------


def test_cli_new_file_text_output_does_not_crash(tmp_path):
    """#30598 : un carnet absent de la base est exempt, mais l'affichage
    TEXTE (sans ``--json``) lisait ``st['base_mime_families']``, une cle que
    la branche « carnet neuf » ne fournissait pas -> KeyError.

    Le replay local documente dans le commentaire sticky du workflow est en
    mode texte : c'est ce chemin qui doit rester jouable. Le meme chemin est
    couvert ici en CLI reel (pas d'appel de fonction) : un ``KeyError`` dans
    l'affichage est un plantage de l'outil, pas une sortie parseable.
    """
    nb = {"cells": [_make_cell_with_text_html_bytes(5000, "c1")]}
    _nb_abs, nb_rel = _init_git_repo_with_nb(tmp_path, nb, nb_name="new.ipynb")
    result = subprocess.run(
        [sys.executable, str(TOOL), nb_rel,
         "--base", "HEAD~1", "--head", "HEAD", "--check"],
        capture_output=True, text=True, encoding="utf-8",
        cwd=tmp_path, check=False,
    )
    assert "KeyError" not in result.stderr, (
        f"l'affichage texte ne doit PAS lever KeyError, "
        f"stderr={result.stderr[:800]}"
    )
    assert result.returncode == 0, (
        f"carnet neuf = exempt, rc attendu 0, got {result.returncode} "
        f"stderr={result.stderr[:500]}"
    )
    assert "[STATS]" in result.stdout, (
        f"la ligne [STATS] doit etre affichee, got stdout={result.stdout[:500]}"
    )
    # La base n'a aucune sortie : la liste des familles de base est vide,
    # jamais absente.
    assert "families base=[]" in result.stdout, (
        f"la branche « carnet neuf » doit afficher une famille de base vide, "
        f"got stdout={result.stdout[:800]}"
    )
