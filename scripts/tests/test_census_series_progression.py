"""Tests de l'organe `census_series_progression` (#29557, fille de #29556).

Le fixture est un repo git temporaire portant :
- une série `Alpha` en désordre : un trou (03), une séquence d'accrétions
  04a..04h (8 lettres), une sous-série descendue `Deep` avec son capstone
  (06, renommé depuis le chemin principal) + un carnet créé en place (07),
  et une sous-série minuscule `Solo` d'un seul carnet (08) ;
- une série `Beta` propre (01..03) : contrôle négatif, rien à signaler.
"""
from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "notebook_tools"))

from census_series_progression import (  # noqa: E402
    census,
    find_accretion_runs,
    last_content_commit,
    _normalize_renamed_refs,
)
from subseries_forms import (  # noqa: E402
    FORME_A,
    FORME_B,
    FORME_MIXTE,
    SUB_SERIES_FORMS,
    escalier_admis,
    forme_de,
)


def _git(repo: Path, *args: str) -> None:
    r = subprocess.run(["git", "-C", str(repo), *args],
                       capture_output=True, text=True,
                       encoding="utf-8", errors="replace")
    if r.returncode != 0:
        raise RuntimeError("git %s -> %s" % (args, r.stderr.strip()))


def _nb(p: Path) -> None:
    # Contenu distinct (le basename) : la detection de rename de git est
    # basee sur la similarite de contenu — des fichiers vides identiques
    # feraient apparier la suppression au mauvais ajout.
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(p.name)


def _build_repo(base: Path) -> Path:
    repo = base / "repo"
    repo.mkdir(parents=True, exist_ok=True)
    _git(repo, "init", "-q")
    _git(repo, "config", "user.email", "test@example.com")
    _git(repo, "config", "user.name", "Test")

    # Série Alpha — chemin principal : 01, 02, 04 (nu), 04a..04h, 05.
    for n in ("01", "02", "04", "05"):
        _nb(repo / "Alpha" / f"Alpha-{n}.ipynb")
    for L in "abcdefgh":
        _nb(repo / "Alpha" / f"Alpha-04{L}.ipynb")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "alpha chemin principal")

    # 06 d'abord au chemin principal...
    _nb(repo / "Alpha" / "Alpha-06.ipynb")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "alpha 06 au principal")

    # ...puis descendu dans la sous-série Deep (capstone) + 07 créé en place.
    (repo / "Alpha" / "Deep").mkdir(parents=True, exist_ok=True)
    _git(repo, "mv", "Alpha/Alpha-06.ipynb", "Alpha/Deep/Alpha-06.ipynb")
    _nb(repo / "Alpha" / "Deep" / "Alpha-07.ipynb")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "descente Deep")

    # Sous-série minuscule Solo (un carnet, créé en place).
    _nb(repo / "Alpha" / "Solo" / "Alpha-08.ipynb")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "solo")

    # Série Beta — propre, contrôle négatif.
    for n in ("01", "02", "03"):
        _nb(repo / "Beta" / f"Beta-{n}.ipynb")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "beta propre")
    return repo


@pytest.fixture()
def repo(tmp_path: Path) -> Path:
    return _build_repo(tmp_path)


@pytest.fixture()
def reports(repo: Path) -> dict:
    return {r.series: r for r in census(repo)}


def test_capstone_repere_la_descente(repo: Path, reports: dict) -> None:
    alpha = reports["Alpha"]
    assert [c.current_number for c in alpha.capstones] == ["06"]
    cap = alpha.capstones[0]
    assert cap.origin_number == "06"
    assert cap.origin_path == "Alpha/Alpha-06.ipynb"
    assert cap.path == "Alpha/Deep/Alpha-06.ipynb"


def test_sequenced_accretions_flaguee(repo: Path, reports: dict) -> None:
    alpha = reports["Alpha"]
    assert [a.number for a in alpha.accretion_runs] == ["04"]
    assert alpha.accretion_runs[0].count == 8
    assert alpha.accretion_runs[0].letters == list("abcdefgh")


def test_accretions_cinq_lettres_a_la_racine_sont_flaguees() -> None:
    # Témoin positif : cinq lettres au même numéro à la racine de la
    # série mesurée, l'alerte reste.
    paths = ["Alpha/Alpha-03%s.ipynb" % L for L in "abcde"]
    runs = find_accretion_runs(paths, "Alpha", root="Alpha")
    assert [a.number for a in runs] == ["03"]
    assert runs[0].count == 5


def test_accretions_descendues_en_sous_dossier_ne_sont_pas_flaguees() -> None:
    # Témoin négatif : les mêmes cinq lettres dans un sous-dossier
    # (descente validée) ne rendent plus de séquence d'accrétions ;
    # le sous-dossier est rendu à part par `census_series`.
    paths = ["Alpha/Deep/Alpha-03%s.ipynb" % L for L in "abcde"]
    assert find_accretion_runs(paths, "Alpha", root="Alpha") == []


def test_trou_de_numerotation(repo: Path, reports: dict) -> None:
    # 03 nu absent (04 présent au nu, donc pas compté comme trou) : trou unique.
    assert reports["Alpha"].holes == [3]


def test_sous_series_minuscules(repo: Path, reports: dict) -> None:
    alpha = reports["Alpha"]
    tiny = {t.path: t.notebook_count for t in alpha.tiny_subseries}
    assert tiny == {"Alpha/Deep": 2, "Alpha/Solo": 1}


def test_severite_somme_des_quatre_lens(repo: Path, reports: dict) -> None:
    # 1 capstone + 1 run d'accrétions + 1 trou + 2 sous-séries minuscules.
    assert reports["Alpha"].severity == 5


def test_beta_propre_contrale_negatif(repo: Path, reports: dict) -> None:
    beta = reports["Beta"]
    assert beta.severity == 0
    assert beta.synthesis() == "serie propre"
    assert beta.capstones == []
    assert beta.accretion_runs == []
    assert beta.holes == []
    assert beta.tiny_subseries == []


def test_tri_par_severite(repo: Path) -> None:
    ordered = census(repo)
    sevs = [r.severity for r in ordered]
    assert sevs == sorted(sevs, reverse=True)
    assert ordered[0].series == "Alpha"


def _commit_at(repo: Path, message: str, date: str) -> None:
    _git(repo, "add", "-A")
    env = dict(os.environ, GIT_AUTHOR_DATE=date, GIT_COMMITTER_DATE=date)
    subprocess.run(["git", "-C", str(repo), "commit", "-qm", message], env=env, check=True)


def test_date_de_contenu_suit_rename_et_ignore_sorties(tmp_path: Path) -> None:
    repo = tmp_path / "dates"
    repo.mkdir()
    _git(repo, "init", "-q")
    _git(repo, "config", "user.email", "test@example.com")
    _git(repo, "config", "user.name", "Test")
    notebook = {"cells": [{"cell_type": "code", "source": ["print(1)"], "outputs": []}]}
    path = repo / "old.ipynb"
    path.write_text(json.dumps(notebook))
    _commit_at(repo, "creation", "2026-01-01T12:00:00+00:00")
    notebook["cells"][0]["source"] = ["print(2)"]
    path.write_text(json.dumps(notebook))
    _commit_at(repo, "une lecon", "2026-01-02T12:00:00+00:00")
    _git(repo, "mv", "old.ipynb", "new.ipynb")
    _commit_at(repo, "renommage", "2026-01-03T12:00:00+00:00")
    path = repo / "new.ipynb"
    notebook["cells"][0]["outputs"] = [{"output_type": "stream", "text": "2"}]
    notebook["metadata"] = {"execution": "nouvelle"}
    path.write_text(json.dumps(notebook))
    _commit_at(repo, "sorties et metadonnees", "2026-01-04T12:00:00+00:00")
    assert last_content_commit(repo, "new.ipynb").startswith("2026-01-02T12:00:00")
    notebook["cells"][0]["source"] = ["print(3)"]
    path.write_text(json.dumps(notebook))
    _commit_at(repo, "densite pedagogique", "2026-01-05T12:00:00+00:00")
    assert last_content_commit(repo, "new.ipynb").startswith("2026-01-05T12:00:00")
    notebook["cells"].append({"cell_type": "markdown", "source": ["Une nouvelle explication"]})
    path.write_text(json.dumps(notebook))
    _commit_at(repo, "densite de probabilite", "2026-01-06T12:00:00+00:00")
    assert last_content_commit(repo, "new.ipynb").startswith("2026-01-06T12:00:00")
    notebook["cells"].append({"cell_type": "markdown", "source": ["Bilan de la seance"]})
    path.write_text(json.dumps(notebook))
    _commit_at(repo, "Add(audio,#13410): densite pedagogique", "2026-01-07T12:00:00+00:00")
    assert last_content_commit(repo, "new.ipynb").startswith("2026-01-06T12:00:00")


def test_remplacement_de_reference_ne_masque_pas_une_autre_modification(tmp_path: Path) -> None:
    repo = tmp_path / "references"
    repo.mkdir()
    _git(repo, "init", "-q")
    _git(repo, "config", "user.email", "test@example.com")
    _git(repo, "config", "user.name", "Test")
    target = repo / "cible.ipynb"
    target.write_text("une cible assez longue pour etre reconnue par git")
    path = repo / "lecon.ipynb"

    def write(source: str) -> None:
        path.write_text(json.dumps({"cells": [{"cell_type": "code", "source": [source]}]}))

    write('nom = "cible"\nvaleur = 1')
    _commit_at(repo, "creation", "2026-01-01T12:00:00Z")
    _git(repo, "mv", "cible.ipynb", "nouvelle.ipynb")
    write('nom = "nouvelle"\nvaleur = 2')
    _commit_at(repo, "renomme et change la lecon", "2026-01-02T12:00:00Z")
    date = subprocess.check_output(["git", "-C", str(repo), "log", "-1", "--format=%cI"],
                                   text=True, encoding="utf-8", errors="replace").strip()
    assert last_content_commit(repo, "lecon.ipynb") == date


# --- bornage de la mesure par `--series` (#30722) ---------------------------
#
# Avant le correctif, `main()` mesurait tout l'arbre puis filtrait l'affichage :
# chaque carnet de sous-serie coutant un `git log --follow`, une requete bornee
# payait la totalite du recensement (mesure du 2026-12-09 : trente minutes sans
# une ligne de sortie sur `--series Sudoku`). Ces tests verrouillent le fait que
# les prefixes non demandes ne sont *jamais mesures*, sans mesurer de duree.


def test_prefixe_demande_est_la_seule_serie_mesuree(repo: Path, monkeypatch) -> None:
    import census_series_progression as mod

    vus: list[str] = []
    vrai = mod.census_series

    def espion(r: Path, prefix: str, paths: list[str]):
        vus.append(prefix)
        return vrai(r, prefix, paths)

    monkeypatch.setattr(mod, "census_series", espion)
    rapports = mod.census(repo, {"Beta"})
    assert vus == ["Beta"]
    assert [r.series for r in rapports] == ["Beta"]


def test_borne_ne_perd_aucune_mesure_de_la_serie(repo: Path) -> None:
    (alpha,) = census(repo, {"Alpha"})
    assert alpha.series == "Alpha"
    assert [c.current_number for c in alpha.capstones] == ["06"]
    assert [a.number for a in alpha.accretion_runs] == ["04"]
    assert alpha.holes == [3]
    assert alpha.severity == 5


def test_prefixe_inconnu_ne_mesure_rien_et_rend_vide(repo: Path, monkeypatch) -> None:
    import census_series_progression as mod

    vus: list[str] = []
    monkeypatch.setattr(mod, "census_series",
                        lambda r, p, ps: vus.append(p) or None)
    assert mod.census(repo, {"Gamma"}) == []
    assert vus == []


def test_deux_prefixes_demandes_sont_mesures_ensemble(repo: Path, monkeypatch) -> None:
    import census_series_progression as mod

    vus: list[str] = []
    vrai = mod.census_series

    def espion(r: Path, prefix: str, paths: list[str]):
        vus.append(prefix)
        return vrai(r, prefix, paths)

    monkeypatch.setattr(mod, "census_series", espion)
    assert sorted(r.series for r in mod.census(repo, {"Alpha", "Beta"})) == ["Alpha", "Beta"]
    assert sorted(vus) == ["Alpha", "Beta"]


def test_rename_sans_rapport_ne_masque_pas_un_lien_qualifie(tmp_path: Path) -> None:
    repo = tmp_path / "liens"
    repo.mkdir()
    _git(repo, "init", "-q")
    _git(repo, "config", "user.email", "test@example.com")
    _git(repo, "config", "user.name", "Test")
    (repo / "serie" / "unrelated").mkdir(parents=True)
    (repo / "serie" / "unrelated" / "old.ipynb").write_text("carnet ancien assez distinct")
    path = repo / "lecon.ipynb"

    def write(link: str) -> None:
        path.write_text(json.dumps({"cells": [{"cell_type": "markdown", "source": [link]}]}))

    write("[lecon](other/old.ipynb)")
    _commit_at(repo, "creation", "2026-01-01T12:00:00Z")
    _git(repo, "mv", "serie/unrelated/old.ipynb", "serie/unrelated/new.ipynb")
    write("[lecon](other/new.ipynb)")
    _commit_at(repo, "changement", "2026-01-02T12:00:00Z")
    assert last_content_commit(repo, "lecon.ipynb").startswith("2026-01-02T12:00:00")
    sha = subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"],
                                  text=True, encoding="utf-8", errors="replace").strip()
    cells = (("markdown", "unrelated/old.ipynb et other/old.ipynb"),)
    assert _normalize_renamed_refs(repo, sha, cells) == (("markdown", "unrelated/new.ipynb et other/old.ipynb"),)


# --- les deux formes de sous-serie (doctrine §4ter, #29933) ------------------
#
# Le recensement distingue la forme A (sous-domaine : l'escalier entre tot dans
# la serie mere, le capstone de fin est un defaut) de la forme B (banc de
# recherche : le capstone de fin est admis) — pour une sous-serie NEE EX NIHILO
# seulement. Une sous-serie nee d'une descente garde le palier de la descente,
# quelle que soit sa forme. Une sous-serie non classee garde la lecture par
# defaut — la forme A est le cas general — et doit etre signalee.
#
# Portee du detecteur : le fixture ne contient que des capstones nes d'une
# descente (`git mv`), comme tout ce que `find_capstones` sait voir. Le cas
# admis est donc exerce sur un `SeriesReport` construit sans chemin d'origine.


def test_registre_des_formes_classe_les_sous_series_connues() -> None:
    assert forme_de("Probas/DecisionTheory") == FORME_A
    assert forme_de("MyIA.AI.Notebooks/Probas/DecisionTheory") == FORME_A
    assert forme_de("MyIA.AI.Notebooks/Probas/Causalite") == FORME_A
    assert forme_de("MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/PostTraining") == FORME_A
    assert forme_de("MyIA.AI.Notebooks/Probas/Applications") == FORME_MIXTE
    assert forme_de("MyIA.AI.Notebooks/Probas/Applications/Percolation") == FORME_B


def test_une_sous_serie_inconnue_nest_pas_classee() -> None:
    assert forme_de("Alpha/Deep") is None
    # Un dossier de premier niveau d'une série racine qui garde la lecture
    # par defaut et reste signale : ici un portage, qui n'est pas une
    # sous-série au sens de la doctrine §4ter et n'a donc pas d'entrée.
    assert forme_de("MyIA.AI.Notebooks/GenAI/AgentFramework") is None


def test_registre_des_formes_tranche_du_19_12() -> None:
    # Tranche 1 de l'analyse etendue (livrable 1 de #29933, commentaire du
    # 19/12) : GameTheory, les deux sous-series de Probas restees et
    # IIT/ICT-Series.
    assert forme_de("MyIA.AI.Notebooks/GameTheory/SocialChoice") == FORME_A
    assert forme_de("MyIA.AI.Notebooks/GameTheory/Coalitions") == FORME_MIXTE
    assert forme_de("MyIA.AI.Notebooks/GameTheory/Dynamics") == FORME_A
    assert forme_de("MyIA.AI.Notebooks/GameTheory/Metajeux") == FORME_B
    assert forme_de("MyIA.AI.Notebooks/Probas/PyMC") == FORME_A
    assert forme_de("MyIA.AI.Notebooks/Probas/Infer") == FORME_A
    assert forme_de("MyIA.AI.Notebooks/IIT/ICT-Series") == FORME_B


# Tranche 3 de l'analyse étendue (livrable 1 de #29933, commentaires du 30/12,
# formes retenues le 31/12) : les séries racines restantes. Clé relative à
# `MyIA.AI.Notebooks` : forme attendue.
TRANCHE_3: dict[str, str] = {
    "GenAI/00-GenAI-Environment": FORME_A,
    "GenAI/Image": FORME_A,
    "GenAI/Audio": FORME_A,
    "GenAI/Video": FORME_A,
    "GenAI/Texte": FORME_A,
    "GenAI/SemanticKernel": FORME_A,
    "GenAI/FineTuning": FORME_A,
    "GenAI/PostTraining": FORME_A,
    "GenAI/Vibe-Coding": FORME_A,
    "GenAI/RAG-et-Memoire-Semantique": FORME_A,
    "GenAI/Plateformes-Conversationnelles": FORME_A,
    "GenAI/CaseStudies": FORME_A,
    "GenAI/Security": FORME_A,
    "GenAI/3D": FORME_B,
    "GenAI/FallacyDetection": FORME_B,
    "GenAI/HumorDetection": FORME_B,
    "ML/PythonDonnees": FORME_A,
    "ML/ApprentissageProfond": FORME_A,
    "ML/Vision": FORME_A,
    "ML/Vision/Scattering": FORME_A,
    "ML/AgentsDonnees": FORME_A,
    "ML/OrchestrationAgents": FORME_A,
    "ML/ML.Net": FORME_A,
    "ML/ApprentissageSymbolique": FORME_A,
    "ML/ApprentissageParRenforcement": FORME_A,
    "SymbolicAI/Tweety": FORME_A,
    "SymbolicAI/SolveursSMT": FORME_A,
    "SymbolicAI/SymPy": FORME_A,
    "SymbolicAI/ArgumentAnalysis": FORME_A,
    "SymbolicAI/Planners": FORME_A,
    "SymbolicAI/SemanticWeb": FORME_A,
    "SymbolicAI/SmartContracts": FORME_A,
    "QuantConnect/Python": FORME_A,
    "QuantConnect/research": FORME_B,
    "QuantConnect/ML-Training-Pipeline": FORME_B,
    "QuantConnect/Python/research": FORME_B,
    "Search/Part1-Foundations": FORME_A,
    "Search/Part2-CSP": FORME_A,
    "Search/Part3-Cas-pratiques": FORME_A,
    "Search/Part4-Metaheuristics": FORME_A,
    "Search/Part5-Frontieres": FORME_B,
    "SciencesCalcul/Mathematiques": FORME_A,
    "SciencesCalcul/Physique": FORME_A,
    "SciencesCalcul/Biologie": FORME_A,
    "SciencesCalcul/Informatique": FORME_A,
    "SciencesCalcul/Droit": FORME_A,
    "SciencesCalcul/Geographie": FORME_A,
    "cross-series/AgentSystems": FORME_A,
}

# Dossiers qui ne sont pas des sous-séries au sens de la doctrine §4ter
# (portage, hub, dossier de travail, conteneur, archive, catalogue, palier de
# la série mère, projet d'un carnet), et `SymbolicAI/Lean`, hors périmètre.
SANS_ENTREE_TRANCHE_3 = (
    "GenAI/AgentFramework",
    "GenAI/Integrations-DotNet",
    "GenAI/_research",
    "ML/DataScienceWithAgents",
    "SymbolicAI/Clips",
    "SymbolicAI/_archive",
    "SymbolicAI/Lean",
    "QuantConnect/CSharp",
    "QuantConnect/kelly_lean",
    "QuantConnect/partner-course-quant-trading",
    "QuantConnect/projects",
    "Search/_archive",
    "cross-series/Evaluation-Livraison",
    "cross-series/NotionsInteractives",
    "cross-series/matching-cv",
    "cross-series/socle-metadata-driven",
    "CaseStudies/Diagnostic-Medical",
    "CaseStudies/Planification-Oncologie",
    "CaseStudies/Reseau-Electrique-Intelligent",
    "CaseStudies/Audit-Algorithme",
)


def test_registre_des_formes_tranche_du_30_12() -> None:
    # 48 lectures : 41 sous-domaines, 7 bancs de recherche, aucun cas mixte.
    assert len(TRANCHE_3) == 48
    assert sorted(TRANCHE_3.values()).count(FORME_A) == 41
    assert sorted(TRANCHE_3.values()).count(FORME_B) == 7
    for cle, forme in TRANCHE_3.items():
        assert SUB_SERIES_FORMS[cle] == forme
        assert forme_de("MyIA.AI.Notebooks/" + cle) == forme


def test_les_dossiers_sans_entree_de_la_tranche_3_restent_non_classes() -> None:
    # 19 dossiers « non applicables » et un dossier hors périmètre.
    assert len(SANS_ENTREE_TRANCHE_3) == 20
    for cle in SANS_ENTREE_TRANCHE_3:
        assert cle not in SUB_SERIES_FORMS
        assert forme_de("MyIA.AI.Notebooks/" + cle) is None


def test_la_cle_la_plus_specifique_prime_sur_une_paire_reelle() -> None:
    # Deux clés réelles de la tranche 3 sont imbriquées et de formes
    # différentes : le banc de recherche `Python/research` n'hérite pas de la
    # forme de sa mère `Python`.
    assert forme_de("MyIA.AI.Notebooks/QuantConnect/Python/research") == FORME_B
    assert forme_de("MyIA.AI.Notebooks/QuantConnect/Python") == FORME_A
    assert forme_de("MyIA.AI.Notebooks/QuantConnect/research") == FORME_B


def test_toute_cle_du_registre_nomme_un_dossier_du_depot() -> None:
    # Une clé dont le dossier a été renommé ou déplacé ne répond plus jamais :
    # c'est une entrée morte (cas de `GameTheory-17-MultiAgent-RL`, #33166).
    racine = Path(__file__).resolve().parents[2] / "MyIA.AI.Notebooks"
    mortes = [cle for cle in SUB_SERIES_FORMS if not (racine / cle).is_dir()]
    assert mortes == []


def test_la_cle_de_la_sous_serie_renommee_est_retiree() -> None:
    # Renommage #33166 : le dossier `GameTheory-17-MultiAgent-RL` est devenu
    # `MultiAgentRL`, avec un préfixe propre. Le recensement le lit comme une
    # série à part : la clé de sa forme d'alors est retirée du registre, sous
    # l'ancien nom comme sous le nouveau.
    assert forme_de("MyIA.AI.Notebooks/GameTheory/GameTheory-17-MultiAgent-RL") is None
    assert forme_de("MyIA.AI.Notebooks/GameTheory/MultiAgentRL") is None


def test_la_cle_la_plus_specifique_prime_entre_les_dossiers_d_ict() -> None:
    # `IIT/ICT-Series` et ses sous-dossiers portent tous des cles : la plus
    # longue doit l'emporper (suffixe de segment entier, pas de prefixe).
    assert forme_de("MyIA.AI.Notebooks/IIT/ICT-Series/lentilles") == FORME_MIXTE
    assert forme_de(
        "MyIA.AI.Notebooks/IIT/ICT-Series/ICT-08-ValenceFieldsAndAnimats"
    ) == FORME_A
    assert forme_de(
        "MyIA.AI.Notebooks/IIT/ICT-Series/ICT-11-Capstone-PhiFK"
    ) == FORME_B


def test_la_cle_la_plus_specifique_prime_entre_deux_cles_qui_correspondent(
        monkeypatch) -> None:
    # Deux cles du registre correspondent toutes deux au chemin, chacune par
    # un suffixe de segment entier : seule la plus longue doit l'emporter.
    # Avec les six cles reelles, une seule cle correspond a un chemin donne :
    # ce tri n'y est jamais decide, il faut donc deux cles imbriquees ici.
    import subseries_forms

    monkeypatch.setattr(subseries_forms, "SUB_SERIES_FORMS",
                        {"Applications": FORME_A, "Probas/Applications": FORME_B})
    assert forme_de("MyIA.AI.Notebooks/Probas/Applications") == FORME_B
    assert forme_de("Autre/Applications") == FORME_A


def test_seule_la_forme_b_nee_ex_nihilo_admet_l_escalier_en_fin() -> None:
    assert escalier_admis(FORME_B, nee_d_une_descente=False) is True
    # Ne d'une descente : la sous-serie garde le palier de la descente, la
    # forme ne decide pas.
    assert escalier_admis(FORME_B, nee_d_une_descente=True) is False
    assert escalier_admis(FORME_A, nee_d_une_descente=False) is False
    # `mixte` n'est pas une forme de la doctrine : lecture conservatrice.
    assert escalier_admis(FORME_MIXTE, nee_d_une_descente=False) is False
    assert escalier_admis(None, nee_d_une_descente=False) is False


def test_le_detecteur_ne_rend_que_des_capstones_nes_d_une_descente(
        repo: Path) -> None:
    import census_series_progression as mod

    (alpha,) = mod.census(repo, {"Alpha"})
    assert [(c.path, c.nee_d_une_descente) for c in alpha.capstones] == [
        ("Alpha/Deep/Alpha-06.ipynb", True)]
    # Alpha-07 a ete cree en place dans la sous-serie : sans chemin d'origine,
    # il n'est pas rendu, et `admis` ne peut pas etre vrai par le recensement.
    assert all(c.origin_path is not None and c.admis is False
               for c in alpha.capstones)


def test_capstone_de_forme_b_ne_d_une_descente_reste_un_defaut(
        repo: Path, monkeypatch) -> None:
    import census_series_progression as mod

    monkeypatch.setattr(mod, "forme_de",
                        lambda d: FORME_B if d == "Alpha/Deep" else None)
    (alpha,) = mod.census(repo, {"Alpha"})
    assert alpha.capstones[0].forme == FORME_B
    assert alpha.capstones[0].admis is False
    assert len(alpha.capstones_defauts) == 1
    # 5 defauts (1 capstone + 1 accretion + 1 trou + 2 sous-series minuscules) :
    # la forme B n'en retire aucun, le capstone est ne d'une descente.
    assert alpha.severity == 5
    assert alpha.synthesis() == ("1 capstone(s) en defaut, "
                                 "1 sequence(s) d'accretions, 1 trou(s), "
                                 "2 sous-serie(s) minuscule(s)")
    rendu = mod.render_text([alpha])
    assert "Alpha/Deep (forme B)" in rendu
    assert "[ne d'une descente : la forme ne decide pas, defaut]" in rendu
    assert "[escalier en fin admis" not in rendu


def test_capstone_de_forme_a_reste_un_defaut(repo: Path, monkeypatch) -> None:
    import census_series_progression as mod

    monkeypatch.setattr(mod, "forme_de",
                        lambda d: FORME_A if d == "Alpha/Deep" else None)
    (alpha,) = mod.census(repo, {"Alpha"})
    assert alpha.capstones[0].admis is False
    assert len(alpha.capstones_defauts) == 1
    assert alpha.severity == 5
    assert "1 capstone(s)" in alpha.synthesis()
    # La forme A est le cas general : le rendu n'ajoute aucune marque.
    assert "[ne d'une descente" not in mod.render_text([alpha])


def test_capstone_de_forme_b_ne_ex_nihilo_est_admis() -> None:
    import census_series_progression as mod

    capstone = mod.Capstone(path="Alpha/Deep/Alpha-09-Deep.ipynb",
                            current_number="09", origin_number=None,
                            origin_path=None, subseries="Alpha/Deep",
                            forme=FORME_B)
    assert capstone.nee_d_une_descente is False
    assert capstone.admis is True
    rapport = mod.SeriesReport(series="Alpha", root="Alpha", capstones=[capstone])
    assert rapport.capstones_defauts == []
    assert rapport.severity == 0
    # Le defaut est compte a zero, l'admis est dit a part.
    assert rapport.synthesis() == "0 capstone(s) en defaut, 1 admis (forme B)"
    rendu = mod.render_text([rapport])
    assert "[escalier en fin admis, forme B]" in rendu
    record = mod.to_json(rapport)
    assert record["severity"] == 0
    assert record["capstones_defauts"] == []
    assert record["capstones"][0]["admis"] is True
    assert record["capstones"][0]["nee_d_une_descente"] is False


def test_sous_serie_non_classee_est_signalee(repo: Path) -> None:
    import census_series_progression as mod

    (alpha,) = mod.census(repo, {"Alpha"})
    assert alpha.subseries_formes == {"Alpha/Deep": None, "Alpha/Solo": None}
    rendu = mod.render_text([alpha])
    assert "Alpha/Deep (forme non classee)" in rendu
    assert alpha.severity == 5


def test_la_sortie_json_porte_la_severite_et_les_capstones_en_defaut(
        repo: Path, monkeypatch, capsys) -> None:
    import census_series_progression as mod

    monkeypatch.setattr(mod, "forme_de",
                        lambda d: FORME_B if d == "Alpha/Deep" else None)
    monkeypatch.setattr(sys, "argv",
                        ["census_series_progression", "--repo", str(repo),
                         "--json"])
    assert mod.main() == 0
    series = {s["series"]: s
              for s in json.loads(capsys.readouterr().out)["series"]}
    alpha = series["Alpha"]
    capstone = alpha["capstones"][0]
    assert capstone["nee_d_une_descente"] is True
    assert capstone["admis"] is False
    # Ce qu'`asdict` seul ne portait pas : la severite et la liste des capstones
    # qui restent un defaut, identiques au rendu texte.
    assert alpha["severity"] == 5
    assert alpha["capstones_defauts"] == ["Alpha/Deep/Alpha-06.ipynb"]
    assert series["Beta"]["severity"] == 0
    assert series["Beta"]["capstones_defauts"] == []


# --- passage unique de l'historique (#34140, mesure 2026-12-25) ------------
#
# `rename_origin` et `last_content_commit` lisent desormais le meme `git log
# -M` unique, range par chemin puis reconstitue en suivant la chaine de
# renames. Ces tests verrouillent les deux gardes que le `--follow` par
# carnet portait : l'origine est le plus ancien `from`, et un rename de
# voisin dans le meme commit ne leaque pas son origine.


def test_origine_est_le_plus_ancien_from_d_une_chaine(tmp_path: Path) -> None:
    import census_series_progression as mod

    repo = tmp_path / "chaine"
    repo.mkdir()
    _git(repo, "init", "-q")
    _git(repo, "config", "user.email", "test@example.com")
    _git(repo, "config", "user.name", "Test")
    (repo / "debut").mkdir()
    (repo / "debut" / "lecon.ipynb").write_text("contenu unique assez long")
    _commit_at(repo, "creation", "2026-01-01T12:00:00+00:00")
    (repo / "milieu").mkdir()
    _git(repo, "mv", "debut/lecon.ipynb", "milieu/lecon.ipynb")
    _commit_at(repo, "premier rename", "2026-01-02T12:00:00+00:00")
    (repo / "fin").mkdir()
    _git(repo, "mv", "milieu/lecon.ipynb", "fin/lecon.ipynb")
    _commit_at(repo, "second rename", "2026-01-03T12:00:00+00:00")
    assert mod.rename_origin(repo, "fin/lecon.ipynb") == "debut/lecon.ipynb"


def test_rename_de_voisin_dans_le_meme_commit_ne_leaque_pas(tmp_path: Path) -> None:
    import census_series_progression as mod

    repo = tmp_path / "voisin"
    repo.mkdir()
    _git(repo, "init", "-q")
    _git(repo, "config", "user.email", "test@example.com")
    _git(repo, "config", "user.name", "Test")
    (repo / "ancien-a.ipynb").write_text("carnet a, contenu assez distinct")
    (repo / "ancien-b.ipynb").write_text("carnet b, contenu assez distinct")
    _commit_at(repo, "creation", "2026-01-01T12:00:00+00:00")
    _git(repo, "mv", "ancien-a.ipynb", "nouveau-a.ipynb")
    _git(repo, "mv", "ancien-b.ipynb", "nouveau-b.ipynb")
    _commit_at(repo, "double rename", "2026-01-02T12:00:00+00:00")
    assert mod.rename_origin(repo, "nouveau-a.ipynb") == "ancien-a.ipynb"
    assert mod.rename_origin(repo, "nouveau-b.ipynb") == "ancien-b.ipynb"


def test_nom_reutilise_apres_rename_ne_fait_pas_avancer_la_date_de_contenu(
        tmp_path: Path) -> None:
    """Un ancien nom recree apres le rename ne doit pas prêter ses
    modifications au carnet suivi : l'historique du segment d'ancien nom
    est borne au commit de renommage."""
    repo = tmp_path / "reutilisation"
    repo.mkdir()
    _git(repo, "init", "-q")
    _git(repo, "config", "user.email", "test@example.com")
    _git(repo, "config", "user.name", "Test")

    def write(source: str) -> None:
        (repo / "ancien.ipynb").write_text(
            json.dumps({"cells": [{"cell_type": "code", "source": [source]}]}))

    write("print(1)")
    _commit_at(repo, "creation", "2026-01-01T12:00:00+00:00")
    write("print(2)")
    _commit_at(repo, "une lecon", "2026-01-02T12:00:00+00:00")
    _git(repo, "mv", "ancien.ipynb", "nouveau.ipynb")
    _commit_at(repo, "renommage", "2026-01-03T12:00:00+00:00")
    # Nouveau carnet, meme ancien chemin, contenu different.
    write("print(99)")
    _commit_at(repo, "creation d un nouveau carnet au vieux chemin",
               "2026-01-04T12:00:00+00:00")
    write("print(100)")
    _commit_at(repo, "modification du nouveau carnet",
               "2026-01-05T12:00:00+00:00")
    assert last_content_commit(repo, "nouveau.ipynb").startswith("2026-01-02T12:00:00")


def test_copie_ne_rend_pas_d_origine_et_ne_prete_pas_l_historique(
        tmp_path: Path) -> None:
    """Une copie n'est pas un renommage : pas d'origine, et les
    modifications ulterieures de la source ne font pas avancer la date
    de contenu de la copie."""
    import census_series_progression as mod

    repo = tmp_path / "copie"
    repo.mkdir()
    _git(repo, "init", "-q")
    _git(repo, "config", "user.email", "test@example.com")
    _git(repo, "config", "user.name", "Test")

    def write(name: str, source: str) -> None:
        (repo / name).write_text(
            json.dumps({"cells": [{"cell_type": "code", "source": [source]}]}))

    write("source.ipynb", "print(1)")
    _commit_at(repo, "creation", "2026-01-01T12:00:00+00:00")
    shutil.copyfile(repo / "source.ipynb", repo / "copie.ipynb")
    _commit_at(repo, "copie", "2026-01-02T12:00:00+00:00")
    write("source.ipynb", "print(2)")
    _commit_at(repo, "modification de la source", "2026-01-03T12:00:00+00:00")
    write("copie.ipynb", "print(3)")
    _commit_at(repo, "modification de la copie", "2026-01-04T12:00:00+00:00")
    assert mod.rename_origin(repo, "copie.ipynb") is None
    assert last_content_commit(repo, "copie.ipynb").startswith("2026-01-04T12:00:00")
