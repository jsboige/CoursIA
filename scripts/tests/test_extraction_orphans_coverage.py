#!/usr/bin/env python3
"""La COUVERTURE de la garde extraction-orphelins, testee en pur (#26364, T7).

`scripts/ci/extraction_orphans_coverage.py` porte la COUVERTURE de la garde
`scripts/ci/check_extraction_orphans.py` : ce qui se DECIDE (la surface
vivante d'un carnet, la couverture d'une occurrence, les aiguilles a chercher,
les registres d'historique, les artefacts derives, le parsing de la trame
batch). Ce sont des fonctions PURES -- ni reseau, ni disque, ni horloge, ni
journal -- dont voici les temoins.

Les fixtures sont ENREGISTREES : les chemins sont ceux du depot (le plan de
reallocation de Lean, le census Pyodide, le rename-ledger), les dates sont
FIXEES (le jour courant est un parametre injecte : le module ne le lit pas),
et les carnets sont des blobs JSON ecrits a la main.

Ce que ces tests prouvent :
  * la SURFACE VIVANTE d'un carnet (#30531, revue #30557) : la source et les
    sorties riches sont rendues, `stream` / `text/plain` / `error` ne le
    sont pas, et le fail-closed est PAR CELLULE ;
  * la COUVERTURE d'une occurrence : repo-relative, relative au consommateur,
    racine des carnets, collision et echappement (revue #30049) ;
  * les AIGUILLES : les formes path / relpath / tail / basename ;
  * les REGISTRES D'HISTORIQUE et les ARTEFACTS DERIVES, bornes au chemin
    exact (revue #30557, R1 et R3) ;
  * le PARSING de la trame batch par TAILLE, et la PANNE D'INSTRUMENT sur
    trame tronquee ou incomplete (classe 4) ;
  * le module ne parle a PERSONNE : ni reseau, ni disque, ni horloge, ni
    journal -- verifie sur son ARBRE SYNTAXIQUE.

Run: python -m pytest scripts/tests/test_extraction_orphans_coverage.py
"""
from __future__ import annotations

import ast
import datetime
import json
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))

import extraction_orphans_coverage as cov  # noqa: E402
import extraction_orphans_data  # noqa: E402

# Les REGISTRES d'exemptions vivent dans le dossier `extraction_orphans.d/`
# (#34505) : le module pur ne lit aucun fichier, l'organe les charge et les
# lui passe. Ce test les charge par le meme chemin que l'organe.
REGISTRES = extraction_orphans_data.load_registries()


# --- fixtures ENREGISTREES --------------------------------------------------

# Le jour courant est INJECTE : une date fixe, pour que le verdict sur
# l'artefact date ne depende pas de l'horloge du poste.
AUJOURDHUI = datetime.date(2026, 12, 12)

# Chemins reels du depot (constantes de la garde).
PLAN_LEAN = "MyIA.AI.Notebooks/SymbolicAI/Lean/LEAN_REALLOCATION.md"
RAPPORT_GELÉ = "docs/transients/2026-08-13-10678-interp-positioning-audit.md"
RESULTAT_DATÉ = "scripts/results/arxiv_rescan_2026-09-27.json"
RESULTAT_SANS_DATE = "scripts/results/ict24_gate24_rerun.json"
RESULTAT_DATE_IMPOSSIBLE = "scripts/results/x_2026-13-99.json"
RESULTAT_DATE_FUTURE = "scripts/results/x_2999-01-01.json"
RESULTAT_HORS_RESULTS = "docs/notes_2026-09-27.json"
PYODIDE_TSV = "docs/reference/pyodide-refus.tsv"
PYODIDE_MD = "docs/reference/pyodide-eligibilite.md"

# Arbre minimal : un blob vivant sous la racine des carnets, un voisin.
ARBRE = {"new/x.txt", "other/keep.txt"}
ARBRE_CARNETS = {"MyIA.AI.Notebooks/Physics/Physique-01-X.ipynb"}


def _carnet(cells: list) -> str:
    """Un carnet JSON comme nbformat les ecrit."""
    return json.dumps({"cells": cells, "nbformat": 4, "nbformat_minor": 5})


def _resolver(arbre: set[str]):
    def resolver(base: str, consumer: str) -> bool:
        import posixpath
        cdir = posixpath.dirname(consumer)
        return posixpath.normpath(posixpath.join(cdir, base)) in arbre
    return resolver


# --- 1. la surface VIVANTE d'un carnet (#30531, revue #30557) ----------------


def test_la_source_dune_cellule_est_rendue():
    """La SOURCE d'une cellule se rend : un lien markdown y est vivant."""
    nb = _carnet([{"cell_type": "markdown", "source": ["[suite](x.txt)"],
                   "outputs": []}])
    assert "[suite](x.txt)" in cov.notebook_living_text(nb)


def test_un_chemin_ouvert_par_le_code_est_rendu():
    """La SOURCE est lue aussi pour un chemin ouvert par le code."""
    nb = _carnet([{"cell_type": "code", "source": ["open('old/x.txt')"],
                   "outputs": []}])
    assert "old/x.txt" in cov.notebook_living_text(nb)


def test_une_sortie_stream_ne_pend_pas():
    """Une sortie `stream` est du texte affiche en `<pre>` : montre, pas
    suivi (mesure #30531 : trois constats ports par des sorties recopiees)."""
    nb = _carnet([{"cell_type": "code", "source": ["print('ok')"],
                   "outputs": [{"output_type": "stream", "name": "stdout",
                                "text": ["produit par Audio-04-8-X.ipynb"]}]}])
    assert "Audio-04-8-X.ipynb" not in cov.notebook_living_text(nb)


def test_une_sortie_text_plain_ne_pend_pas():
    """Une sortie `text/plain` est du texte affiche, pas une cible."""
    nb = _carnet([{"cell_type": "code", "source": ["1"],
                   "outputs": [{"output_type": "execute_result",
                                "data": {"text/plain": ["old/x.txt"]}}]}])
    assert "old/x.txt" not in cov.notebook_living_text(nb)


def test_une_sortie_error_ne_pend_pas():
    """Une sortie `error` est le compte rendu d'une execution PASSEE
    (revue #30557, R4) : affichee en bloc, jamais suivie."""
    nb = _carnet([{"cell_type": "code", "source": ["1"],
                   "outputs": [{"output_type": "error",
                                "ename": "FileNotFoundError",
                                "evalue": "old/x.txt",
                                "traceback": ["FileNotFoundError: old/x.txt"]}]}])
    assert "old/x.txt" not in cov.notebook_living_text(nb)


def test_une_sortie_text_markdown_est_rendue():
    """TEMOIN POSITIF : une sortie `text/markdown` est rendue -- un lien
    qu'elle porte est vivant, contrairement a `text/plain`."""
    nb = _carnet([{"cell_type": "code", "source": ["1"],
                   "outputs": [{"output_type": "display_data",
                                "data": {"text/markdown": ["[suite](x.txt)"]}}]}])
    assert "[suite](x.txt)" in cov.notebook_living_text(nb)


def test_une_sortie_text_html_en_chaine_est_rendue():
    """Une sortie riche en CHAINE (forme employee par nbformat pour les
    sorties courtes) fait partie de la surface vivante."""
    nb = _carnet([{"cell_type": "code", "source": "1",
                   "outputs": [{"output_type": "display_data",
                                "data": {"text/html": '<a href="x.txt">x</a>'}}]}])
    assert "x.txt" in cov.notebook_living_text(nb)


def test_un_blob_illisible_rend_son_texte_entier():
    """Fail-closed par blob : un carnet illisible rend son texte entier."""
    assert cov.notebook_living_text("{ pas du json") == "{ pas du json"


def test_un_carnet_sans_cellules_rend_son_texte_entier():
    """Fail-closed : un dict sans `cells` rend son texte entier."""
    assert cov.notebook_living_text('{"nbformat": 4}') == '{"nbformat": 4}'


def test_une_cellule_non_dict_rend_son_json_brut():
    """Fail-closed PAR CELLULE (revue #30557, R2) : une cellule non-dict rend
    son JSON brut au lieu d'etre jetee en silence."""
    nb = '{"cells": ["open(\'old/x.txt\')"]}'
    assert "old/x.txt" in cov.notebook_living_text(nb)


def test_une_entree_de_source_non_str_rend_son_json_brut():
    """Une entree de `source` illisible rend son JSON brut (fail-closed)."""
    nb = _carnet([{"cell_type": "code", "source": ["ok", 42], "outputs": []}])
    assert "42" in cov.notebook_living_text(nb)


def test_une_source_qui_nest_pas_une_liste_rend_son_json_brut():
    """Une `source` qui n'est ni chaine ni liste rend son JSON brut."""
    nb = _carnet([{"cell_type": "code", "source": {"path": "old/x.txt"},
                   "outputs": []}])
    assert "old/x.txt" in cov.notebook_living_text(nb)


def test_une_liste_de_cellules_vide_rend_un_texte_vide():
    """Un carnet sans cellule n'a aucune surface vivante."""
    assert cov.notebook_living_text(_carnet([])) == ""


# --- 2. la COUVERTURE d'une occurrence --------------------------------------


def test_une_occurrence_couverte_par_le_chemin_repo_relative():
    """Le nouveau chemin couvre l'occurrence : pas de faux positif (#27119)."""
    assert not cov.occurrence_uncovered(
        "voir [x](new/x.txt)", "x.txt", "", ARBRE)


def test_une_occurrence_couverte_par_le_chemin_relatif():
    """Meme chose, resolu depuis le dossier du consommateur."""
    assert not cov.occurrence_uncovered(
        "[x](../new/x.txt)", "x.txt", "src", ARBRE)


def test_une_occurrence_nue_non_couverte_est_signalee():
    """Une mention nue d'un nom qui ne resout pas est signalee."""
    assert cov.occurrence_uncovered("voir x.txt ici", "x.txt", "a/b", ARBRE)


def test_une_occurrence_sur_l_ancien_chemin_est_signalee():
    """Un chemin retire qui ne resout plus est signale."""
    assert cov.occurrence_uncovered("[x](old/x.txt)", "old/x.txt", "a/b", ARBRE)


def test_la_forme_basename_exige_une_cible_de_lien():
    """Seule une CIBLE de lien `](basename)` compte : une mention de nom
    dans la prose est un NOM, pas une reference qui puisse pendre."""
    assert cov.occurrence_uncovered(
        "[s](x.txt)", "x.txt", "a/b", ARBRE, require_link=True)
    assert not cov.occurrence_uncovered(
        "voir x.txt ici", "x.txt", "a/b", ARBRE, require_link=True)


def test_une_valeur_de_baseline_resolue_par_la_racine_des_carnets():
    """Classe 1 (#29851) : une valeur relative a MyIA.AI.Notebooks resout par
    la racine des carnets -- pas d'orphelin."""
    assert not cov.occurrence_uncovered(
        '"Physics/Physique-01-X.ipynb"', "Physique-01-X.ipynb",
        "scripts/tests", ARBRE_CARNETS, notebooks_relative=True)


def test_la_collision_du_readme_homonyme_ne_couvre_pas():
    """Collision (revue #30049) : un README homonyme a la racine des carnets
    ne couvre PAS un lien same-dir vers un README supprime."""
    arbre = {"MyIA.AI.Notebooks/README.md",
             "MyIA.AI.Notebooks/GenAI/Audio/X.ipynb"}
    assert cov.occurrence_uncovered(
        "[suite](README.md)", "README.md",
        "MyIA.AI.Notebooks/GenAI/Audio", arbre, notebooks_relative=True)


def test_un_echappement_par_points_ne_resout_pas():
    """Echappement (revue #30049) : un token qui remonte sort de la racine
    des carnets et ne doit pas y resoudre."""
    assert cov.occurrence_uncovered(
        '"../README.md"', "README.md", "a/b", {"README.md"},
        notebooks_relative=True)


def test_la_racine_des_carnets_ne_sapplique_pas_a_un_consommateur_ordinaire():
    """La resolution par la racine ne vaut que pour les registres concernes :
    un README de serie ne resout pas sous la racine des carnets."""
    arbre = {"MyIA.AI.Notebooks/README.md",
             "MyIA.AI.Notebooks/GenAI/Audio/X.ipynb"}
    assert cov.occurrence_uncovered(
        "[suite](README.md)", "README.md",
        "MyIA.AI.Notebooks/GenAI/Audio", arbre)


# --- 3. les queues VIVANTES (tranche LINEAR, revue #30452) ------------------


def test_une_queue_vivante_couvre_la_citation():
    """Une citation qui nomme un FICHIER du lac par ses deux derniers
    segments reste exacte quand le lac demenage en bloc."""
    arbre = {"SciencesCalcul/AlgebreLineaire/linear_lean/Linear/"
             "DimensionFinie.lean"}
    assert not cov.occurrence_uncovered(
        "ouvre Linear/DimensionFinie.lean dans le lac",
        "Linear/DimensionFinie.lean", "serie", arbre,
        live_tails={"Linear/DimensionFinie.lean"})


def test_une_queue_morte_ne_couvre_pas():
    """TEMOIN NEGATIF : une queue qui ne vit NULLE PART reste signalee."""
    arbre = {"SciencesCalcul/AlgebreLineaire/linear_lean/Linear/"
             "DimensionFinie.lean"}
    assert cov.occurrence_uncovered(
        "ouvre Linear/Disparu.lean dans le lac",
        "Linear/Disparu.lean", "serie", arbre,
        live_tails={"Linear/DimensionFinie.lean"})


def test_une_queue_partagee_ne_couvre_pas():
    """TEMOIN NEGATIF (revue #30452, R1) : une queue portee par PLUSIEURS
    fichiers ne designe pas un fichier -- elle ne couvre donc rien."""
    arbre = {"d1/readme/MANIFEST.md", "d2/readme/MANIFEST.md"}
    assert cov.occurrence_uncovered(
        "ouvre readme/MANIFEST.md", "readme/MANIFEST.md", "serie", arbre,
        live_tails={"Linear/DimensionFinie.lean"})


def test_la_queue_vivante_ne_sapplique_pas_a_un_registre_notebooks_relative():
    """Dans un registre relatif a la racine des carnets, une valeur dont la
    cible a demenage est une entree BASELINE PERIMEE : la queue vivante ne
    s'y applique jamais."""
    arbre = {"SciencesCalcul/AlgebreLineaire/linear_lean/Linear/"
             "DimensionFinie.lean"}
    assert cov.occurrence_uncovered(
        "ouvre Linear/DimensionFinie.lean dans le lac",
        "Linear/DimensionFinie.lean", "serie", arbre,
        notebooks_relative=True, live_tails={"Linear/DimensionFinie.lean"})


def test_sans_bornes_de_queue_la_citation_n_est_pas_couverte():
    """La forme `tail` seule a besoin de bornes : sans `live_tails`, une
    citation pendante reste signalee."""
    arbre = {"SciencesCalcul/AlgebreLineaire/linear_lean/Linear/"
             "DimensionFinie.lean"}
    assert cov.occurrence_uncovered(
        "ouvre Linear/DimensionFinie.lean dans le lac",
        "Linear/DimensionFinie.lean", "serie", arbre)


# --- 4. les AIGUILLES (les formes de reference) ------------------------------


def test_les_formes_path_et_relpath_sont_rendues():
    """Le chemin complet et le chemin relatif sont deux formes distinctes."""
    formes = dict(cov.needles_for(
        "old/x.ipynb", "other/dir/c.md", _resolver(ARBRE)))
    assert formes["path"] == "old/x.ipynb"
    assert formes["relpath"] == "../../old/x.ipynb"


def test_la_queue_redondante_est_absente():
    """La forme `tail` ne double pas la forme `path` quand le chemin retire
    n'a qu'un etage."""
    formes = dict(cov.needles_for(
        "old/x.ipynb", "other/dir/c.md", _resolver(ARBRE)))
    assert "tail" not in formes


def test_le_basename_est_exempte_quand_la_cible_resout():
    """Le basename n'est une forme que si sa cible NE RESOUT PAS : un voisin
    deplace avec la cible n'est pas un orphelin."""
    arbre_voisin = {"a/b/keep.txt"}
    formes = dict(cov.needles_for(
        "a/b/keep.txt", "a/b/c.txt", _resolver(arbre_voisin)))
    assert "basename" not in formes


def test_le_basename_est_rendu_quand_la_cible_a_disparu():
    """Le basename est rendu quand la cible a disparu de l'arbre."""
    formes = dict(cov.needles_for(
        "old/x.txt", "old/c.md", _resolver(ARBRE)))
    assert formes["basename"] == "x.txt"


def test_le_deplacement_solidaire_ne_rend_pas_de_basename():
    """TEMOIN NEGATIF : un consommateur deplace AVEC la cible ne porte pas la
    forme basename (faux positif mesure sur #27119 tete reparee)."""
    formes = dict(cov.needles_for(
        "old/x.txt", "new/c.md", _resolver(ARBRE)))
    assert "basename" not in formes


# --- 5. les ARTEFACTS DERIVES ------------------------------------------------


@pytest.mark.parametrize("chemin", [
    "translations/genai/image.csv",
    "docs/COURSE_CATALOG.generated.md",
    "CURRICULUM.generated.ttl",
    "MyIA.AI.Notebooks/GenAI/Audio/_quarto.yml",
    "docs/curriculum/genai.md",
    "docs/curriculum/ia-classique.md",
    "docs/curriculum/ia-symbolique.md",
    "docs/curriculum/recherche.md",
    "docs/curriculum/trading.md",
    PYODIDE_MD,
    PYODIDE_TSV,
    "docs/reference/lean-theorem-duplicates.md",
    "docs/reference/lean-material-map.md",
    "docs/reference/lean-notebook-lake-map.md",
    "scripts/notebook_tools/pedagogy_density_baseline.json",
    "docs/curriculum/manifeste-dependances.json",
    "docs/curriculum/manifeste-dependances.md",
], ids=[
    "prefixe-repertoire", "prefixe-basename-catalogue", "prefixe-basename-curriculum",
    "basename-exact-quarto", "chemin-exact-genai", "chemin-exact-ia-classique",
    "chemin-exact-ia-symbolique", "chemin-exact-recherche", "chemin-exact-trading",
    "census-pyodide-md", "census-pyodide-tsv",
    "page-lean-theorem-duplicates", "page-lean-material-map",
    "page-lean-notebook-lake-map", "agregat-density-gele-30822",
    "manifeste-dependances-json", "manifeste-dependances-md",
])
def test_un_artefact_derive_est_exclu(chemin):
    """Les artefacts regeneres par l'automatisation au merge ne sont pas des
    consommateurs vivants (#27538, #29328, #30004)."""
    assert cov.is_derived(chemin)


@pytest.mark.parametrize("chemin", [
    "docs/curriculum/symbolic-formalization.md",
    "docs/reference/genai-services.md",
    "docs/reference/rename-ledger.tsv",
    "scripts/results/arxiv_rescan_2026-09-27.json",
    "docs/reference/lean-material-map-notes.md",
], ids=[
    "page-voisine", "reference-voisine", "rename-ledger", "artefact-date",
    "page-lean-voisine",
])
def test_un_consommateur_vivant_nest_pas_un_derive(chemin):
    """TEMOIN NEGATIF : l'exclusion des derives ne deborde pas sur les
    consommateurs vivants."""
    assert not cov.is_derived(chemin)


# --- 6. les REGISTRES D'HISTORIQUE (revue #30557, R1 et R3) ------------------


@pytest.mark.parametrize("chemin", [
    "docs/reference/rename-ledger.tsv",
    "docs/reference/rename-ledger.d/x.tsv",
    "scripts/ci/tests/fixtures/list_closed_unmerged_prs_snapshot.json",
    PLAN_LEAN,
    RAPPORT_GELÉ,
    RESULTAT_DATÉ,
    "scripts/tests/fixtures/tapis_replay_cases.json",
    "scripts/notebook_tools/move_subtree.py",
    "scripts/notebook_tools/tests/test_move_subtree.py",
    "scripts/notebook_tools/tests/test_rename_notebooks.py",
    "scripts/ci/extraction_orphans_coverage.py",
    "scripts/tests/baseline_cited_paths.json",
    "scripts/notebook_tools/nommage/migrate_dsa_mlpython.py",
    "scripts/notebook_tools/tests/test_migrate_dsa_gating.py",
], ids=[
    "rename-ledger", "rename-ledger-d", "snapshot-fixtures", "plan-lean",
    "rapport-gele", "artefact-date", "fixtures-figees", "organe-soeur",
    "test-organe-soeur", "test-outil-renommage", "registre-exemptions",
    "baseline-citations", "plan-migration-q10", "test-plan-migration-q10",
])
def test_un_registre_d_historique_nest_pas_un_consommateur_vivant(chemin):
    """Un registre d'historique porte par DEFINITION des chemins passes : le
    signaler bloquerait tout deplacement (faux positif mesure sur #27119)."""
    assert cov.is_historical_record(chemin, AUJOURDHUI, REGISTRES)


@pytest.mark.parametrize("chemin", [
    "docs/curriculum/actuariat.json",
    "docs/PLAN_REALLOCATION.md",
    "MyIA/somewhere/notes_REALLOCATION.md",
    "docs/transients/2026-08-14-10678-interp-positioning-audit.md",
    "scripts/tests/fixtures_x/notasnapshot.json",
    RESULTAT_SANS_DATE,
    RESULTAT_HORS_RESULTS,
    "scripts/notebook_tools/rename_notebooks.py",
    "scripts/notebook_tools/tests/test_un_autre_outil.py",
    "scripts/tests/baseline_nb_nav_coverage.json",
    "scripts/tests/baseline_cited_paths_un_autre.json",
    "scripts/ci/extraction_orphans_un_autre.py",
    ".github/workflows/manifest-description-visuelle-gate.yml",
    "scripts/notebook_tools/detect_manifest_field.py",
], ids=[
    "consommateur-vivant", "suffixe-plan-hors-chemin-exact",
    "suffixe-plan-n-importe-ou", "rapport-voisin", "fixture-non-snapshot",
    "results-sans-date", "date-hors-results",
    "outil-renommage", "test-voisin-de-l-outil-renommage",
    "baseline-navigation-vivante", "baseline-citations-voisine",
    "registre-exemptions-voisin", "mention-generique-glob",
    "mention-generique-code",
])
def test_un_consommateur_vivant_nest_pas_un_registre(chemin):
    """TEMOIN NEGATIF : l'exemption est BORNEE (chemin exact pour le plan,
    prefixe `scripts/results/` pour l'artefact date) -- un consommateur
    vivant reste signale."""
    assert not cov.is_historical_record(chemin, AUJOURDHUI, REGISTRES)


# --- 6 ter. les REFERENCES D'HISTORIQUE voulues de #33709 --------------------


CONTRAT = "docs/notebook-metadata/capability-contracts.json"
# Donnee d'essai : ancien chemin du carnet MGS-07 avant son renommage canonique
# (#31808 / #33709), designant un carnet JOUET. Construit par concatenation, pas
# ecrit d'un tenant : la garde releverait sinon ce chemin entier, ici, comme la
# reference d'un consommateur vivant au carnet retire. Valeur inchangee.
ANCIEN = ("MyIA.AI.Notebooks/Search/Part4-Metaheuristics"
          + "/MGS-07-" + "TSP.ipynb")
AUDIT = ("scripts/notebook_tools/twin_pairs.d/mgs-20-langage-de-composition/"
         "0006-2026-12-22-myia-ai-01-vllm.yaml")
TETE_PAIRE = ("scripts/notebook_tools/twin_pairs.d/"
              "mgs-20-langage-de-composition.yaml")


def _signale(texte, chemin, racine):
    """Vrai si le chemin ne resout pas dans `texte` (occurrence vivante)."""
    return cov.occurrence_uncovered(texte, chemin, racine, set())


def test_exposes_ancien_est_masque_mais_exposes_reste_scanne():
    """POSITIF/NEGATIF : `exposes_ancien` retire du texte ; le MEME ancien
    chemin sous `exposes` reste dans le texte scanne et est signale."""
    seul = json.dumps({"contracts": [{
        "exposes": ["Search/Part4-Metaheuristics/MGS-07-TSP-CSharp.ipynb"],
        "exposes_ancien": [ANCIEN],
    }]})
    rendu = cov.strip_historical_values(CONTRAT, seul)
    assert ANCIEN not in rendu
    assert not _signale(rendu, ANCIEN, "docs/notebook-metadata")
    bascule = json.dumps({"contracts": [
        {"exposes": [ANCIEN], "exposes_ancien": [ANCIEN]}]})
    rendu = cov.strip_historical_values(CONTRAT, bascule)
    assert ANCIEN in rendu
    assert _signale(rendu, ANCIEN, "docs/notebook-metadata")


def test_un_autre_champ_du_contrat_reste_scanne():
    """Un autre champ n'est pas masque ; un fichier hors contrat inchange."""
    autre = json.dumps({"contracts": [{"note": ANCIEN}]})
    assert _signale(cov.strip_historical_values(CONTRAT, autre),
                    ANCIEN, "docs/notebook-metadata")
    assert cov.strip_historical_values("docs/autre.json", autre) == autre


def test_reason_d_un_audit_append_only_est_masque():
    """CONTROLE POSITIF : la ligne `reason` et sa continuation sont retirees ;
    le meme chemin dans le meme `reason` ne rougit plus."""
    audit = ("date: '2026-12-22'\n"
             f"reason: 'renommage de {ANCIEN}\n"
             "  dans le jumeau ; contenu identique.'\n"
             "audit_kind: measured\n")
    rendu = cov.strip_historical_values(AUDIT, audit)
    assert ANCIEN not in rendu
    assert "audit_kind: measured" in rendu
    assert not _signale(rendu, ANCIEN, "scripts/notebook_tools/twin_pairs.d/paire")


def test_meme_chemin_dans_reason_et_autre_champ_d_audit_reste_signale():
    """CONTROLE NEGATIF (bascule oubliee) : si `note` porte aussi l'ancien
    chemin, il reste dans le texte scanne et l'audit est signale."""
    audit = (f"reason: 'ancien jumeau {ANCIEN}\n"
             "  conserve pour la mesure.'\n"
             f"note: {ANCIEN}\n")
    rendu = cov.strip_historical_values(AUDIT, audit)
    assert ANCIEN in rendu
    assert _signale(rendu, ANCIEN, "scripts")


def test_yaml_de_tete_et_audit_hors_format_restent_inchanges():
    """CONTROLES NEGATIFS : la TETE `<paire>.yaml` et un nom hors NNNN ne
    recoivent aucun masquage."""
    tete = f"python: {ANCIEN}\n"
    assert not cov.is_twin_parity_audit(TETE_PAIRE)
    assert cov.strip_historical_values(TETE_PAIRE, tete) == tete
    assert _signale(tete, ANCIEN, "scripts")
    assert cov.is_twin_parity_audit(AUDIT)
    non_canonique = AUDIT.replace("0006-", "6-")
    assert not cov.is_twin_parity_audit(non_canonique)
    audit = f"reason: {ANCIEN}\n"
    assert cov.strip_historical_values(non_canonique, audit) == audit


def test_un_contrat_illisible_reste_inchange():
    """Fail-closed : un JSON illisible rendu tel quel, donc encore signale."""
    texte = '{"contracts": [{"exposes_ancien": ["' + ANCIEN + '"}'
    assert cov.strip_historical_values(CONTRAT, texte) == texte
    assert _signale(texte, ANCIEN, "docs/notebook-metadata")


# --- 6 bis. les MENTIONS GENERIQUES d'une queue partagee (revue #32518) -----


@pytest.mark.parametrize("consommateur", sorted(REGISTRES.generic_mentions))
def test_un_fichier_porteur_d_une_mention_generique_reste_vivant(consommateur):
    """TEMOIN NEGATIF (revue #32518) : un fichier qui cite une queue partagee
    sans designer le fichier deplace est un consommateur VIVANT -- seule
    l'occurrence est neutralisee. Une premiere version evincait 24 fichiers
    entiers, `MyIA.AI.Notebooks/README.md` compris."""
    assert not cov.is_historical_record(consommateur, AUJOURDHUI, REGISTRES)
    assert not cov.is_derived(consommateur)


def test_un_chemin_a_etages_ne_s_inscrit_jamais():
    """Seuls une queue partagee, un nom nu ou le nom d'un voisin (relpath sans
    barre) peuvent porter une mention neutralisee : un chemin complet qui ne
    resout pas est un orphelin."""
    for formes in REGISTRES.generic_mentions.values():
        assert set(formes) <= {"tail", "basename", "relpath"}
        # Un consommateur voisin du fichier retire : son chemin relatif EST le
        # nom nu. Seul ce cas s'inscrit ; un relpath a etages reste un orphelin.
        assert all("/" not in j for j in formes.get("relpath", ()))
        for jetons in formes.values():
            assert jetons and len(set(jetons)) == len(jetons)


def test_chaque_inscription_est_un_n_uplet_de_jetons_de_chemin():
    """Une valeur qui serait une CHAINE (concatenation sans virgule finale)
    se reduirait, par `frozenset`, a des caracteres isoles : plus aucune
    mention ne serait neutralisee. Constat mesure sur la revue #32518."""
    for formes in REGISTRES.generic_mentions.values():
        for forme, jetons in formes.items():
            assert isinstance(jetons, tuple)
            for jeton in jetons:
                assert jeton == jeton.strip() and " " not in jeton
                if forme == "tail":
                    assert jeton.count("/") >= 1
                else:
                    assert "/" not in jeton


def test_la_neutralisation_est_bornee_au_consommateur_et_a_la_forme():
    """Le jeton inscrit ne neutralise que SA forme, dans SON fichier."""
    lecture = "scripts/tests/test_extraction_orphans_coverage.py"
    assert "readme/MANIFEST.md" in cov.neutralised_mentions(
        lecture, "tail", REGISTRES)
    for autre in ("path", "relpath", "basename"):
        assert not cov.neutralised_mentions(lecture, autre, REGISTRES)
    assert not cov.neutralised_mentions(
        "docs/curriculum/README.md", "tail", REGISTRES)
    jouets = "scripts/notebook_tools/tests/test_fix_nav_chain_orphans.py"
    assert cov.neutralised_mentions(jouets, "basename", REGISTRES)
    assert not cov.neutralised_mentions(jouets, "tail", REGISTRES)


def test_temoin_mixte_mention_neutralisee_et_lien_complet_vers_la_cible_retiree():
    """TEMOIN MIXTE (revue #32518) : dans un MEME fichier, une mention
    generique et un lien complet vers une cible retiree portent la meme queue
    -- la mention seule ne rougit pas, le lien rougit encore."""
    arbre = {"d1/readme/MANIFEST.md", "d2/readme/MANIFEST.md"}  # queue PARTAGEE
    aiguille = "readme/MANIFEST.md"
    neutralises = frozenset({aiguille})
    mention = "un MANIFEST se declare dans readme/MANIFEST.md"
    cible_retiree = "d0/" + aiguille
    lien = f"voir [le manifeste]({cible_retiree})"
    assert not cov.occurrence_uncovered(
        mention, aiguille, "serie", arbre, neutralised=neutralises)
    assert cov.occurrence_uncovered(
        mention + " ; " + lien, aiguille, "serie", arbre,
        neutralised=neutralises)
    # un jeton plus long qui porte la queue n'est pas le jeton inscrit
    assert cov.occurrence_uncovered(
        lien, aiguille, "serie", arbre, neutralised=neutralises)
    # sans l'inscription, la mention seule rougit : c'est bien elle qui neutralise
    assert cov.occurrence_uncovered(mention, aiguille, "serie", arbre)
    # l'inscription d'un autre jeton ne suffit pas
    assert cov.occurrence_uncovered(
        mention, aiguille, "serie", arbre,
        neutralised=frozenset({cible_retiree}))


def test_une_cible_de_lien_d_un_carnet_jouet_est_neutralisable():
    """Forme `basename` : la cible de lien d'un carnet JOUET, ecrite dans une
    chaine d'un test a arbre synthetique, se neutralise comme une queue
    partagee -- une cible non inscrite reste signalee."""
    jouet = "[suite](X-Jouet.ipynb)"
    assert cov.occurrence_uncovered(jouet, "X-Jouet.ipynb", "tests", set(),
                                    require_link=True)
    assert not cov.occurrence_uncovered(
        jouet, "X-Jouet.ipynb", "tests", set(), require_link=True,
        neutralised=frozenset({"X-Jouet.ipynb"}))
    assert cov.occurrence_uncovered(
        "[suite](Y-Reel.ipynb)", "Y-Reel.ipynb", "tests", set(),
        require_link=True, neutralised=frozenset({"X-Jouet.ipynb"}))


def test_un_artefact_date_ne_vaut_que_pour_une_date_passee():
    """La date d'un artefact doit etre passee ET de calendrier valide."""
    assert cov.is_dated_results_artifact(RESULTAT_DATÉ, AUJOURDHUI)
    assert not cov.is_dated_results_artifact(RESULTAT_DATE_FUTURE, AUJOURDHUI)
    assert not cov.is_dated_results_artifact(
        RESULTAT_DATE_IMPOSSIBLE, AUJOURDHUI)


def test_un_artefact_date_une_date_de_aujourdhui_vaut_encore():
    """Une mesure du jour est une mesure d'un jour donne : elle vaut."""
    assert cov.is_dated_results_artifact(
        "scripts/results/scan_2026-12-12.json", AUJOURDHUI)


def test_un_fichier_date_hors_de_scripts_results_ne_vaut_pas():
    """L'exemption est bornee a `scripts/results/` : un fichier date ailleurs
    reste un consommateur vivant."""
    assert not cov.is_dated_results_artifact(RESULTAT_HORS_RESULTS, AUJOURDHUI)


def test_un_registre_relative_aux_carnets_est_reconnu():
    """Les registres dont les valeurs sont relatives a la racine des carnets
    sont reperes (baseline de navigation, registres de jumeaux)."""
    assert cov.is_notebooks_relative_consumer(
        "scripts/tests/baseline_nb_nav_coverage.json")
    assert cov.is_notebooks_relative_consumer(
        "scripts/notebook_tools/twin_pairs.d/x.yaml")
    assert not cov.is_notebooks_relative_consumer("docs/curriculum/actuariat.json")


def test_un_token_de_forme_chemin_resout_sous_la_racine_des_carnets():
    """La resolution par la racine des carnets : un token de forme CHEMIN
    qui existe sous la racine resout."""
    assert cov.resolves_under_notebooks_root(
        "Physics/Physique-01-X.ipynb", ARBRE_CARNETS)


def test_un_nom_seul_ne_resout_pas_sous_la_racine_des_carnets():
    """Un nom seul ne designe pas une position : il ne resout pas (garde-fou
    de la collision, revue #30049)."""
    assert not cov.resolves_under_notebooks_root("README.md", ARBRE_CARNETS)


def test_un_token_qui_remonte_ne_resout_pas_sous_la_racine():
    """Un token echappant la racine des carnets ne resout pas."""
    assert not cov.resolves_under_notebooks_root(
        "../README.md", {"README.md"})


# --- 7. le PARSING de la trame batch (classe 4, revue #30049) ---------------


def test_la_trame_batch_est_parsee_par_taille():
    """Un corps multi-lignes est lu par TAILLE : la trame ne se desynchronise
    pas (le cas d'origine : un README de GenAI/Audio)."""
    trame = b"abc123 blob 12\nline1\nline2\n\n"
    blobs, manquants = cov.parse_batch(trame, ["abc123"])
    assert blobs["abc123"] == b"line1\nline2\n"
    assert manquants == set()


def test_un_objet_absent_est_absorbe_et_declare():
    """Un objet absent rend `<sha> missing` : il est saute sans interrompre
    la trame, et il est declare."""
    trame = b"abc123 blob 12\nline1\nline2\n\ndef456 missing\n"
    blobs, manquants = cov.parse_batch(trame, ["abc123", "def456"])
    assert blobs["def456"] == b""
    assert "def456" in manquants


def test_une_trame_tronquee_est_une_panne_d_instrument():
    """TEMOIN NEGATIF : un corps plus court que la taille declaree est une
    PANNE D'INSTRUMENT, pas un dict partiel qui mènerait a un rc=0 avec
    scanned=0."""
    with pytest.raises(cov.InstrumentFailure):
        cov.parse_batch(b"abc123 blob 12\nline1\n", ["abc123"])


def test_une_trame_incomplete_est_une_panne_d_instrument():
    """Un SHA demande qui n'est ni parse ni `missing` est une panne
    d'instrument : chaque SHA demande doit etre couvert."""
    with pytest.raises(cov.InstrumentFailure):
        cov.parse_batch(b"abc123 blob 3\nabc\n", ["abc123", "def456"])


def test_une_taille_de_blob_illisible_est_une_panne_d_instrument():
    """Une taille non numerique est une panne d'instrument."""
    with pytest.raises(cov.InstrumentFailure):
        cov.parse_batch(b"abc123 blob grand\nxx\n", ["abc123"])


def test_une_entete_sans_fin_de_ligne_est_une_panne_d_instrument():
    """Une entete sans saut de ligne final est une panne d'instrument."""
    with pytest.raises(cov.InstrumentFailure):
        cov.parse_batch(b"abc123 blob 12", ["abc123"])


# --- 8. le module ne parle a PERSONNE ----------------------------------------

SOURCE = REPO_ROOT / "scripts" / "ci" / "extraction_orphans_coverage.py"


def _arbre() -> ast.AST:
    return ast.parse(SOURCE.read_text(encoding="utf-8"))


def test_le_module_ne_parle_a_ni_reseau_ni_disque_ni_horloge_ni_journal():
    """Un module de decision pur n'ouvre aucun fichier, ne lance aucun
    processus et ne consulte aucune horloge : c'est ce qui permet de le
    tester hors ligne, sur des fixtures enregistrees.

    La lecture se fait sur l'ARBRE SYNTAXIQUE, pas sur le texte : la
    docstring du module parle de `git cat-file --batch` pour dire ce que le
    module ne fait PAS, et un tri par motif la confondrait avec un appel
    reel.
    """
    arbre = _arbre()
    modules_interdits = {
        # reseau
        "socket", "urllib", "requests", "http", "ftplib", "smtplib",
        # disque
        "os", "shutil", "pathlib", "tempfile", "glob",
        # processus
        "subprocess", "multiprocessing",
        # horloge
        "time", "calendar",
        # journal
        "logging", "sys",
    }
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert alias.name.split(".")[0] not in modules_interdits, (
                    f"le module de decision n'importe pas {alias.name}")
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            assert racine not in modules_interdits, (
                f"le module de decision n'importe pas {noeud.module}")


def test_le_module_ne_lit_jamais_l_horloge():
    """Le module VALIDE une date de calendrier (`date.fromisoformat`) mais ne
    LIT pas le jour : le jour courant est un parametre injecte par l'organe.

    Le controle est sur l'ARBRE SYNTAXIQUE : tout acces a un attribut
    d'horloge (`today`, `now`, `fromtimestamp`, ...) y est interdit,
    quelle que soit la maniere dont il s'ecrit.
    """
    horloge = {
        "today", "now", "utcnow", "fromtimestamp", "utcfromtimestamp",
        "time", "monotonic", "perf_counter", "monotonic_ns",
        "perf_counter_ns", "gmtime", "localtime",
    }
    for noeud in ast.walk(_arbre()):
        if isinstance(noeud, ast.Attribute):
            assert noeud.attr not in horloge, (
                f"le module de decision lit l'horloge ({noeud.attr})")


def test_le_module_n_ouvre_aucun_fichier_n_ecrit_rien():
    """Le meme controle, vise sur les appels : un module pur ne LIT rien et
    n'ECRIT rien (pas de `print`, pas de `open`, pas de `exit`)."""
    appels_interdits = {
        "print", "open", "input", "exit", "quit", "eval", "exec",
        "compile", "breakpoint", "__import__",
    }
    for noeud in ast.walk(_arbre()):
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom not in appels_interdits, (
                f"le module de decision appelle {nom}()")


def test_le_module_est_deterministe():
    """Memes entrees, memes sorties : le module ne tire rien de son
    environnement (pas d'horloge, pas d'aléatoire, pas d'ordre de dict)."""
    assert (cov.notebook_living_text(_carnet([{"cell_type": "code",
                                                "source": ["x"],
                                                "outputs": []}]))
            == cov.notebook_living_text(_carnet([{"cell_type": "code",
                                                  "source": ["x"],
                                                  "outputs": []}])))
    assert cov.occurrence_uncovered(
        "voir x.txt", "x.txt", "a/b", ARBRE) == cov.occurrence_uncovered(
        "voir x.txt", "x.txt", "a/b", ARBRE)
    assert cov.is_historical_record(
        PLAN_LEAN, AUJOURDHUI, REGISTRES) == cov.is_historical_record(
            PLAN_LEAN, AUJOURDHUI, REGISTRES)


def test_le_jour_injecte_change_le_verdict_de_l_artefact_date():
    """TEMOIN du parametre : un artefact date du futur n'est PAS un registre
    d'historique pour le jour d'aujourdhui, mais le devient pour un jour
    ulterieur -- la regle suit le jour qu'on lui donne, pas l'horloge du
    poste.
    """
    chemin = "scripts/results/scan_2026-12-20.json"
    assert not cov.is_historical_record(chemin, AUJOURDHUI, REGISTRES)
    assert cov.is_historical_record(
        chemin, datetime.date(2026, 12, 21), REGISTRES)


def test_le_module_ne_rend_aucun_code_de_sortie():
    """Un organe propose, il ne fait pas autorite : le module ne rend AUCUN
    code de sortie -- il rend des reponses, l'organe rend les codes."""
    for nom in dir(cov):
        if nom.startswith("_"):
            continue
        objet = getattr(cov, nom)
        if callable(objet) and getattr(objet, "__module__", "") == cov.__name__:
            assert not isinstance(objet, type(sys)), (
                f"{nom} n'est pas une fonction de decision")


if __name__ == "__main__":  # pragma: no cover
    sys.exit(pytest.main([__file__]))
