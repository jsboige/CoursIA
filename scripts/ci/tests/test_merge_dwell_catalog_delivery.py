"""Le plancher de fusion et la livraison generee du catalogue (#34401).

La branche `chore/catalog-refresh-pending` est reecrite par l'automate chaque
jour et a chaque fusion qui touche `_quarto.yml` ou `docs/curriculum/`. Un delai
de 120 min compte depuis sa tete n'y finissait jamais. Ces tests pinnent les
deux moities de la dispense : une livraison dont CHAQUE fichier est ecrit par
l'automate passe, et un seul fichier d'auteur rend le plancher a toute la PR.
"""

from __future__ import annotations

import sys
from datetime import datetime, timezone
from pathlib import Path

import pytest

CI_DIR = Path(__file__).resolve().parents[1]
if str(CI_DIR) not in sys.path:
    sys.path.insert(0, str(CI_DIR))

import merge_dwell  # noqa: E402
import merge_dwell_decision as md  # noqa: E402

NOW = datetime(2026, 9, 7, 12, 0, 0, tzinfo=timezone.utc)
DEPOT = "jsboige/CoursIA"

BLOC = (
    "@@ -4,9 +4,9 @@ pagetitle: \"Machine learning\"\n"
    " <!-- CATALOG-STATUS\n"
    " series: ML\n"
    "-pedagogical_count: 205\n"
    "-breakdown: ML.Net=31, ApprentissageSymbolique=29\n"
    "-maturity: BETA=196, ALPHA=6\n"
    "+pedagogical_count: 290\n"
    "+breakdown: ML.Net=31, ApprentissageSymbolique=33\n"
    "+maturity: BETA=279, ALPHA=7\n"
    " -->\n"
)


def _fichier(nom, statut="modified", patch=None):
    return {"filename": nom, "status": statut, "patch": patch}


def _livraison():
    """Les fichiers d'une livraison reelle, reduits a un de chaque sorte."""
    return [
        _fichier("COURSE_CATALOG.generated.json"),
        _fichier("CURRICULUM.generated.ttl"),
        _fichier("_quarto.yml"),
        _fichier("docs/curriculum/fictif.md"),
        _fichier("docs/curriculum/nouveau.md", "added"),
        _fichier("MyIA.AI.Notebooks/ML/README.md", patch=BLOC),
    ]


def _pr(ref=md.DELIVERY_BRANCH, depot=DEPOT):
    return {"head": {"ref": ref, "repo": {"full_name": depot}}}


def test_la_branche_de_livraison_est_reconnue_dans_ce_depot_seulement():
    assert md.is_delivery_branch(DEPOT, _pr()) is True
    assert md.is_delivery_branch(DEPOT, _pr(ref="feature/x")) is False
    assert md.is_delivery_branch(DEPOT, _pr(depot="autre/CoursIA")) is False
    assert md.is_delivery_branch(DEPOT, {"head": {"ref": md.DELIVERY_BRANCH,
                                                  "repo": None}}) is False


def test_une_livraison_toute_generee_a_un_motif():
    assert md.generated_delivery_motif(_livraison()) == (
        "6 fichiers, tous ecrits par l'automate")


@pytest.mark.parametrize("intrus", [
    # Un fichier d'auteur parmi les fichiers generes.
    _fichier("scripts/ci/merge_dwell.py"),
    _fichier("MyIA.AI.Notebooks/ML/ML-01-Python.ipynb"),
    # Un README retouche HORS de son bloc de statut.
    _fichier("MyIA.AI.Notebooks/ML/README.md",
             patch=BLOC + "@@ -40,1 +40,1 @@\n-Ancienne phrase.\n+Nouvelle.\n"),
    # Un README sans patch lisible : rien n'est prouve.
    _fichier("MyIA.AI.Notebooks/ML/README.md"),
    # Un README neuf n'est pas un bloc de statut mis a jour.
    _fichier("MyIA.AI.Notebooks/ML/README.md", "added", BLOC),
    # Un renommage peut faire entrer un fichier d'auteur dans le perimetre.
    _fichier("docs/curriculum/fictif.md", "renamed"),
    "pas un dictionnaire",
])
def test_un_seul_fichier_non_genere_rend_le_plancher(intrus):
    assert md.generated_delivery_motif(_livraison() + [intrus]) is None


def test_une_liste_vide_pleine_ou_illisible_ne_prouve_rien():
    assert md.generated_delivery_motif([]) is None
    assert md.generated_delivery_motif({"message": "Not Found"}) is None
    pleine = [_fichier("docs/curriculum/{}.md".format(i))
              for i in range(md.DELIVERY_MAX_FILES)]
    assert md.generated_delivery_motif(pleine) is None
    assert md.generated_delivery_motif(pleine[:-1]) is not None


def test_le_perimetre_genere_est_celui_du_re_enracinement():
    """Deux listes, un seul perimetre : l'automate et le plancher s'accordent."""
    import catalog_delivery_reroot

    assert set(md.DELIVERY_GENERATED) == set(
        catalog_delivery_reroot.GENERATED_PATTERNS)


def test_les_champs_du_bloc_sont_ceux_que_l_automate_ecrit():
    """Le motif des README suit `format_catalog_status_block`, pas une copie."""
    outils = CI_DIR.parent / "notebook_tools"
    if str(outils) not in sys.path:
        sys.path.insert(0, str(outils))
    import expand_catalog_markers

    entrees = [{"serie": "ML", "status": "READY", "maturity": "BETA"}]
    for serie in ("ALL", "ML"):
        bloc = expand_catalog_markers.format_catalog_status_block(entrees, serie)
        champs = bloc.splitlines()[1:-1]
        assert champs and md._only_status_fields(
            "\n".join("+" + ligne for ligne in champs))


def _fetch_livraison(fichiers, tete="2026-09-07T11:55:00Z", ref=md.DELIVERY_BRANCH):
    lus = []

    def fetch(path):
        lus.append(path)
        if "/files?" in path:
            if isinstance(fichiers, Exception):
                raise fichiers
            return fichiers
        if path.startswith("repos/{}/pulls/".format(DEPOT)):
            return dict(_pr(ref=ref), labels=[], base={"sha": "ba5e0000"})
        return {"commit": {"committer": {"date": tete}}}

    return fetch, lus


def test_check_laisse_passer_la_livraison_generee_sur_une_tete_jeune():
    fetch, _lus = _fetch_livraison(_livraison())
    ok, message = merge_dwell.check(DEPOT, "abc", 32823, 120.0, now=NOW, fetch=fetch)
    assert ok is True
    assert "livraison generee du catalogue" in message


@pytest.mark.parametrize("fichiers", [
    _livraison() + [_fichier("scripts/ci/merge_dwell.py")],
    merge_dwell.DwellError("API muette"),
])
def test_check_garde_le_plancher_si_la_preuve_manque(fichiers):
    fetch, _lus = _fetch_livraison(fichiers)
    ok, message = merge_dwell.check(DEPOT, "abc", 32823, 120.0, now=NOW, fetch=fetch)
    assert ok is False
    assert message.startswith("tete du 2026-09-07T11:55:00Z")


def test_check_ne_lit_pas_les_fichiers_d_une_pr_ordinaire():
    """Aucun appel d'API de plus pour les autres PR, et le plancher y reste."""
    fetch, lus = _fetch_livraison(_livraison(), ref="feature/x")
    ok, _message = merge_dwell.check(DEPOT, "abc", 42, 120.0, now=NOW, fetch=fetch)
    assert ok is False
    assert not [chemin for chemin in lus if "/files?" in chemin]
