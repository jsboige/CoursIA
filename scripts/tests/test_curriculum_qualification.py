"""Tests de l'organe de qualification du cursus (#24996).

Le principe : l'organe doit **roucir** sur un manifeste fautif. Chaque
controle negatif est donc verifie par un test qui construit un manifeste
faux et exige un ``error`` -- un organe qui ne detecte pas sa propre faute
ne prouve rien quand il dit vert.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
TOOLS_DIR = REPO_ROOT / "scripts" / "notebook_tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from curriculum import curriculum_qualification as cq  # noqa: E402


def _manifest(notebooks: list[dict]) -> dict:
    return {
        "version": 1,
        "series": [
            {
                "id": "TEST",
                "path": "notebooks",
                "notebooks": notebooks,
            }
        ],
    }


def _entry(path: str, **overrides) -> dict:
    entry = {
        "path": path,
        "difficulte": "D2",
        "recherche": "R1",
        "criteres": {"prerequis": 1, "outillage": 1, "autonomie": 2},
        "justification": "Une justification suffisamment longue pour passer le seuil minimal de l'organe.",
        "mesures": {},
    }
    entry.update(overrides)
    return entry


# ---------------------------------------------------------------------------
# Regle de derivation
# ---------------------------------------------------------------------------


def test_derive_difficulty_uses_prerequis_and_autonomie_only():
    assert cq.derive_difficulty({"prerequis": 1, "outillage": 4, "autonomie": 2}) == "D2"
    assert cq.derive_difficulty({"prerequis": 3, "outillage": 1, "autonomie": 2}) == "D3"
    assert cq.derive_difficulty({"prerequis": 1, "outillage": 1, "autonomie": 4}) == "D4"


def test_outillage_ne_produit_pas_le_niveau():
    """L'outillage est un cout d'acces, il ne monte pas le rang."""
    with_tools = cq.derive_difficulty({"prerequis": 1, "outillage": 3, "autonomie": 2})
    without_tools = cq.derive_difficulty({"prerequis": 1, "outillage": 1, "autonomie": 2})
    assert with_tools == without_tools == "D2"


# ---------------------------------------------------------------------------
# Le manifeste livre : il doit etre vert
# ---------------------------------------------------------------------------


def test_manifeste_livre_est_valide():
    manifest = cq.load_manifest()
    findings = cq.check_manifest(manifest)
    errors = [f for f in findings if f.severity == "error"]
    assert errors == [], "\n".join(f"{f.kind} {f.path}: {f.message}" for f in errors)


# Les onze sources du pilote restent obligatoires. Les compagnons C# et Rust
# sont admis individuellement ; leur qualification et la couverture de l'arbre
# restent controlees par check_manifest, sans compteur global fige.
_NLP_PILOT_SOURCES = frozenset({
    'MyIA.AI.Notebooks/NLP/NLP-01-TAL_Du_Mot_Aux_Dependances-Python.ipynb',
    'MyIA.AI.Notebooks/NLP/NLP-02-NGrammes_Modeles_De_Langue-Python.ipynb',
    'MyIA.AI.Notebooks/NLP/NLP-05-CRF_Etiquetage_Sequentiel-Python.ipynb',
    'MyIA.AI.Notebooks/NLP/NLP-04-PCFG_CYK_Parsing-Python.ipynb',
    'MyIA.AI.Notebooks/NLP/NLP-05b-Joint-Discrete-Diffusion-Python.ipynb',
    'MyIA.AI.Notebooks/NLP/NLP-03-HMM-Viterbi-Python.ipynb',
    'MyIA.AI.Notebooks/NLP/NLP-06-Recherche-Information-TFIDF-BM25-Python.ipynb',
    'MyIA.AI.Notebooks/NLP/NLP-07-Vecteurs-de-Mots-Coocc-PPMI-SVD-Python.ipynb',
    'MyIA.AI.Notebooks/NLP/NLP-08-Word2Vec-CBOW-SkipGram-Python.ipynb',
    'MyIA.AI.Notebooks/NLP/NLP-09-FastText-Subword-Vectors-Python.ipynb',
    'MyIA.AI.Notebooks/NLP/NLP-10-Classement-Texte-NaiveBayes-FromScratch-Python.ipynb',
    'MyIA.AI.Notebooks/NLP/NLP-11-Classement-Texte-RegressionLogistique-FromScratch-Python.ipynb',
    'MyIA.AI.Notebooks/NLP/NLP-12-Sens-Lexicaux-WordNet-Similarite-Python.ipynb',
})
def _companion(path, language):
    """Compagnon C# ou Rust d'un carnet source Python.

    Les carnets canoniques portent le suffixe `-Python` ; leur jumeau le
    remplace, il ne s'y ajoute pas (`NLP-02-...-Python` ->
    `NLP-02-...-CSharp`, `NLP-02-...-Rust`). Les sources sans suffixe
    gardent l'ajout simple.
    """
    stem = path.removesuffix(".ipynb")
    if stem.endswith("-Python"):
        stem = stem[: -len("-Python")]
    return f"{stem}-{language}.ipynb"


_NLP_PILOT_COMPANIONS = frozenset(
    _companion(path, language)
    for path in _NLP_PILOT_SOURCES
    for language in ("CSharp", "Rust")
)


def _assert_nlp_pilot_inventory(notebooks):
    paths = [entry["path"] for entry in notebooks]
    assert len(paths) == len(set(paths)), "entree NLP dupliquee"
    assert _NLP_PILOT_SOURCES <= set(paths), "source du pilote NLP absente"
    assert set(paths) <= _NLP_PILOT_SOURCES | _NLP_PILOT_COMPANIONS, (
        "carnet hors du pilote NLP ou compagnon sans source reconnue"
    )


def test_manifeste_livre_couvre_la_serie_pilote():
    manifest = cq.load_manifest()
    series = {s["id"]: s for s in manifest["series"]}
    assert "NLP" in series
    notebooks = series["NLP"]["notebooks"]
    # La couverture carnet par carnet est portee par check_manifest (deux sens) :
    # un compte fige casserait a chaque jumeau ajoute a la serie. Le controle
    # ci-dessous verifie donc l'inventaire (sources du pilote + compagnons
    # admis individuellement) sans figer un total.
    _assert_nlp_pilot_inventory(notebooks)
    for entry in notebooks:
        assert entry["difficulte"] in cq.DIFFICULTY_LEVELS
        assert entry["recherche"] in cq.RESEARCH_LEVELS
        assert len(entry["justification"].strip()) >= cq.MIN_JUSTIFICATION_CHARS


@pytest.mark.parametrize("companions", [0, 1, 3, 11])
def test_pilote_accepte_des_compagnons_sans_figer_le_total(companions):
    sources = [_entry(path) for path in sorted(_NLP_PILOT_SOURCES)]
    twins = [_entry(path) for path in sorted(_NLP_PILOT_COMPANIONS)[:companions]]
    _assert_nlp_pilot_inventory(sources + twins)


def test_pilote_refuse_source_omise_meme_si_le_total_reste_onze():
    sources = [_entry(path) for path in sorted(_NLP_PILOT_SOURCES)[1:]]
    sources.append(_entry(sorted(_NLP_PILOT_COMPANIONS)[0]))
    with pytest.raises(AssertionError, match="source du pilote NLP absente"):
        _assert_nlp_pilot_inventory(sources)


@pytest.mark.parametrize("extra_path", [
    "MyIA.AI.Notebooks/NLP/99-Sans-Source-CSharp.ipynb",
    "MyIA.AI.Notebooks/NLP/99-Sans-Source-Rust.ipynb",
    sorted(_NLP_PILOT_SOURCES)[0],
])
def test_pilote_refuse_orphelin_et_doublon(extra_path):
    sources = [_entry(path) for path in sorted(_NLP_PILOT_SOURCES)]
    with pytest.raises(AssertionError):
        _assert_nlp_pilot_inventory(sources + [_entry(extra_path)])


def test_champ_difficulte_expose_pour_le_generateur():
    manifest = cq.load_manifest()
    path = "MyIA.AI.Notebooks/NLP/NLP-05-CRF_Etiquetage_Sequentiel-Python.ipynb"
    found = cq.qualification_for(manifest, path)
    assert found is not None
    assert found["difficulte"] == "D3"
    assert found["recherche"] == "R2"
    assert cq.qualification_for(manifest, "MyIA.AI.Notebooks/NLP/99_absent.ipynb") is None


def test_second_pilote_iit_est_qualifie_et_expose_pour_le_generateur():
    """Second pilote (#34288) : la serie IIT est qualifiee a la racine, lue par le generateur.

    Le perimetre est le glob non recursif de la racine (`MyIA.AI.Notebooks/IIT/*.ipynb`) :
    les sous-series (`ICT-Series/`, `iit_lean/`) ne sont pas qualifiees ici. La couverture
    carnet par carnet reste portee par `check_manifest` (test_manifeste_livre_est_valide).
    """
    manifest = cq.load_manifest()
    series = {s["id"]: s for s in manifest["series"]}
    assert "IIT" in series
    notebooks = series["IIT"]["notebooks"]
    paths = [entry["path"] for entry in notebooks]
    assert paths, "serie IIT vide"
    assert len(paths) == len(set(paths)), "entree IIT dupliquee"
    for entry in notebooks:
        assert entry["path"].startswith("MyIA.AI.Notebooks/IIT/")
        assert entry["path"].count("/") == 2, "la qualification IIT porte sur la racine seule"
        assert entry["difficulte"] in cq.DIFFICULTY_LEVELS
        assert entry["recherche"] in cq.RESEARCH_LEVELS
        assert len(entry["justification"].strip()) >= cq.MIN_JUSTIFICATION_CHARS
    # Le chemin vient du manifeste, jamais d'un litteral : un litteral de chemin
    # racine dans un test est un angle mort du filtre `paths:` (#31204).
    iit06 = next(p for p in paths if p.rsplit("/", 1)[-1].startswith("IIT-06-"))
    found = cq.qualification_for(manifest, iit06)
    assert found is not None
    assert found["difficulte"] == "D4"
    assert found["recherche"] == "R2"
    # Une sous-serie n'est pas qualifiee par le pilote de la racine.
    dossier, _nom = iit06.rsplit("/", 1)
    sous_serie = dossier + "/ICT-Series/99_absent" + ".ipynb"
    assert cq.qualification_for(manifest, sous_serie) is None


# ---------------------------------------------------------------------------
# Controles negatifs : l'organe doit rougir
# ---------------------------------------------------------------------------


def _fake_repo(tmp_path: Path, notebooks: list[str]) -> Path:
    root = tmp_path / "repo"
    (root / "notebooks").mkdir(parents=True)
    for name in notebooks:
        (root / "notebooks" / name).write_text(
            json.dumps({"cells": [], "metadata": {}, "nbformat": 4, "nbformat_minor": 5}),
            encoding="utf-8",
        )
    return root


def test_carnet_absent_du_manifeste_est_une_erreur(tmp_path):
    root = _fake_repo(tmp_path, ["a.ipynb", "b.ipynb"])
    manifest = _manifest([_entry("notebooks/a.ipynb")])
    findings = cq.check_manifest(manifest, root=root)
    couverture = [f for f in findings if f.kind == "couverture"]
    assert any(f.path == "notebooks/b.ipynb" for f in couverture)
    assert any(f.severity == "error" for f in couverture)


def test_entree_sans_carnet_est_une_erreur(tmp_path):
    root = _fake_repo(tmp_path, ["a.ipynb"])
    manifest = _manifest([_entry("notebooks/a.ipynb"), _entry("notebooks/disparu.ipynb")])
    findings = cq.check_manifest(manifest, root=root)
    assert any(f.kind == "couverture" and f.path == "notebooks/disparu.ipynb" for f in findings)


def test_valeur_hors_enumeration_est_une_erreur(tmp_path):
    root = _fake_repo(tmp_path, ["a.ipynb"])
    manifest = _manifest([_entry("notebooks/a.ipynb", difficulte="D9", recherche="R7")])
    findings = cq.check_manifest(manifest, root=root)
    messages = " ".join(f.message for f in findings)
    assert "difficulte invalide" in messages
    assert "recherche invalide" in messages


def test_justification_absente_est_une_erreur(tmp_path):
    root = _fake_repo(tmp_path, ["a.ipynb"])
    manifest = _manifest([_entry("notebooks/a.ipynb", justification="court")])
    findings = cq.check_manifest(manifest, root=root)
    assert any("justification" in f.message for f in findings)


def test_niveau_incompatible_avec_la_regle_est_une_erreur(tmp_path):
    root = _fake_repo(tmp_path, ["a.ipynb"])
    manifest = _manifest(
        [
            _entry(
                "notebooks/a.ipynb",
                difficulte="D4",
                criteres={"prerequis": 1, "outillage": 1, "autonomie": 2},
            )
        ]
    )
    findings = cq.check_manifest(manifest, root=root)
    assert any(f.kind == "niveau" for f in findings)


def test_derive_des_mesures_est_une_erreur(tmp_path):
    """Un carnet modifie depuis sa qualification doit etre signale."""
    root = _fake_repo(tmp_path, ["a.ipynb"])
    manifest = _manifest(
        [
            _entry(
                "notebooks/a.ipynb",
                mesures={
                    "exercices": 3,
                    "cellules_code": 14,
                    "cellules_md": 33,
                    "prose_chars": 20662,
                    "densite": 1475,
                },
            )
        ]
    )
    findings = cq.check_manifest(manifest, root=root)
    derive = [f for f in findings if f.kind == "derive"]
    assert derive, "une mesure obsolete doit etre signalee"
    assert derive[0].severity == "error"


def _carnet_qualifiable(phrase: str, avec_exercice: bool = True) -> dict:
    """Un carnet minimal : une introduction, une cellule de code, un exercice.

    L'exercice suit la forme que compte ``count_exercises`` : un en-tete
    markdown « Exercice » suivi d'une cellule de code a completer.
    """
    cells = [
        {"cell_type": "markdown", "source": [phrase], "metadata": {}},
        {
            "cell_type": "code",
            "source": ["x = 1\n"],
            "metadata": {},
            "outputs": [],
            "execution_count": 1,
        },
    ]
    if avec_exercice:
        cells += [
            {"cell_type": "markdown", "source": ["## Exercice 1 : un exercice\n"], "metadata": {}},
            {
                "cell_type": "code",
                "source": ["# Exercice 1 : a completer\nprint('Exercice a completer')\n"],
                "metadata": {},
                "outputs": [],
                "execution_count": 2,
            },
        ]
    return {"cells": cells, "metadata": {}, "nbformat": 4, "nbformat_minor": 5}


def _carnet_qualifie(tmp_path: Path, nom: str, carnet: dict):
    """Un faux depot, un carnet sur l'arbre et sa fiche mesuree par ``--refresh``."""
    root = tmp_path / "repo"
    (root / "notebooks").mkdir(parents=True)
    cible = root / "notebooks" / f"{nom}.ipynb"
    cible.write_text(json.dumps(carnet), encoding="utf-8")
    manifest = _manifest([_entry(f"notebooks/{nom}.ipynb")])
    cq.refresh_manifest(manifest, root=root)
    return root, cible, manifest


def test_derive_limitee_a_la_prose_est_un_avertissement(tmp_path, monkeypatch):
    """Une phrase ajoutee ne requalifie pas un carnet : avertissement, ``--check`` sort en 0.

    Trois lots ont ete arretes pour une phrase corrigee dans un carnet qualifie
    (#36018, #36055, #35769). La qualification se fonde sur ce que le carnet
    demande -- ses exercices et ses cellules de code -- pas sur la longueur
    d'une phrase : la derive de prose est signalee, elle ne bloque plus.
    """
    _root, cible, manifest = _carnet_qualifie(
        tmp_path, "prose", _carnet_qualifiable("Introduction au module.")
    )
    assert manifest["series"][0]["notebooks"][0]["mesures"]["exercices"] == 1

    # Une phrase s'allonge : c'est la seule difference avec le carnet qualifie.
    phrase = "Introduction au module. " + "Une phrase de plus, corrigee ailleurs. " * 60
    cible.write_text(json.dumps(_carnet_qualifiable(phrase)), encoding="utf-8")

    findings = cq.check_manifest(manifest, root=_root)
    derive = [f for f in findings if f.kind == "derive"]
    assert derive, "la derive de prose doit etre signalee"
    assert all(f.severity == "warning" for f in derive)
    assert not [f for f in findings if f.severity == "error"]
    assert any("prose_chars" in f.message for f in derive)
    assert any("--refresh" in f.message for f in derive)

    # Le mode --check sort en 0 : le lot de fusion n'est pas bloque.
    chemin = tmp_path / "manifest.json"
    chemin.write_text(json.dumps(manifest, ensure_ascii=False), encoding="utf-8")
    monkeypatch.setattr(cq, "_REPO_ROOT", _root)
    assert cq.main(["--check", "--manifest", str(chemin)]) == 0


def test_derive_des_exercices_reste_une_erreur(tmp_path, monkeypatch):
    """Un exercice retire change ce que le carnet demande : erreur, ``--check`` sort en 1."""
    _root, cible, manifest = _carnet_qualifie(
        tmp_path, "exercice", _carnet_qualifiable("Introduction au module.")
    )
    assert manifest["series"][0]["notebooks"][0]["mesures"]["exercices"] == 1

    # L'exercice est retire du carnet : la demande change, avec lui.
    cible.write_text(
        json.dumps(_carnet_qualifiable("Introduction au module.", avec_exercice=False)),
        encoding="utf-8",
    )

    findings = cq.check_manifest(manifest, root=_root)
    erreurs = [f for f in findings if f.kind == "derive" and f.severity == "error"]
    assert erreurs, "un exercice retire doit rester une erreur"
    assert any("exercices 1 -> 0" in f.message for f in erreurs)

    # Le mode --check sort en 1 : le carnet doit etre requalifie.
    chemin = tmp_path / "manifest.json"
    chemin.write_text(json.dumps(manifest, ensure_ascii=False), encoding="utf-8")
    monkeypatch.setattr(cq, "_REPO_ROOT", _root)
    assert cq.main(["--check", "--manifest", str(chemin)]) == 1


def test_densite_sous_plancher_est_un_avertissement_pas_une_erreur(tmp_path):
    """#13410 : une densite basse est un defaut d'enrichissement, pas un classement faux.

    Controle negatif **synthetique** : un carnet present sur l'arbre, dont la
    densite (prose par cellule code) est sous le plancher de 1200, doit etre
    signale en ``warning`` -- jamais en ``error``. Le temoin est synthetique et
    ne depend pas de l'etat du manifeste livre : un carnet reele enrichi (le 09
    via #24930) sort du plancher et cesserait d'etre un temoin fiable.
    """
    # Carnet sous le plancher : 1 cellule code, prose minuscule -> densite < 1200.
    root = tmp_path / "repo"
    (root / "notebooks").mkdir(parents=True)
    nb = {
        "cells": [
            {"cell_type": "markdown", "source": ["Introduction au module."]},
            {"cell_type": "code", "source": ["x = 1"]},
        ],
        "metadata": {},
        "nbformat": 4,
        "nbformat_minor": 5,
    }
    (root / "notebooks" / "densite-basse.ipynb").write_text(
        json.dumps(nb), encoding="utf-8"
    )
    manifest = _manifest([_entry("notebooks/densite-basse.ipynb")])
    findings = cq.check_manifest(manifest, root=root)
    densite = [f for f in findings if f.kind == "densite"]
    assert densite, "le carnet sous le plancher doit etre signale"
    assert all(f.severity == "warning" for f in densite)
    assert any("densite-basse" in f.path for f in densite)


def test_organe_indisponible_est_signale_pas_avale(tmp_path, monkeypatch):
    """Un organe qui perd un signal doit le dire (CLAUDE.md section F)."""
    monkeypatch.setitem(sys.modules, "pedagogy_density", None)
    root = _fake_repo(tmp_path, ["a.ipynb"])
    manifest = _manifest([_entry("notebooks/a.ipynb")])
    findings = cq.check_manifest(manifest, root=root)
    degrade = [f for f in findings if f.kind == "degrade"]
    assert degrade, "la perte de pedagogogy_density doit etre signalee"
    assert all(f.severity == "warning" for f in degrade)
    assert any("pedagogy_density" in f.message for f in degrade)


@pytest.mark.parametrize(
    "champ,valeur",
    [
        ("difficulte", "D2"),
        ("recherche", "R1"),
        ("criteres", {"prerequis": 1, "outillage": 1, "autonomie": 2}),
    ],
)
def test_refresh_ne_touche_pas_les_valeurs_declarees(tmp_path, champ, valeur):
    """`--refresh` re-mesure ; il ne regenere jamais un jugement."""
    root = _fake_repo(tmp_path, ["a.ipynb"])
    entry = _entry("notebooks/a.ipynb")
    manifest = _manifest([entry])
    cq.refresh_manifest(manifest, root=root)
    assert entry[champ] == valeur
    assert "mesures" in entry


# ---------------------------------------------------------------------------
# Mode selection (#35050, decision (b))
# ---------------------------------------------------------------------------


def _selection_manifest(selection, notebooks) -> dict:
    """Un manifeste d'une serie a selection explicite."""
    return {
        "version": 1,
        "series": [
            {
                "id": "SELECTION",
                "path": "notebooks",
                cq.SELECTION_KEY: selection,
                "notebooks": notebooks,
            }
        ],
    }


def _errors(findings) -> list:
    return [f for f in findings if f.severity == "error"]


def test_mode_selection_ne_reclame_rien_pour_le_reste_du_dossier(tmp_path):
    """Le carnet non selectionne n'est reclame a rien (c'est tout l'objet du mode)."""
    root = _fake_repo(tmp_path, ["a.ipynb", "b.ipynb", "c.ipynb", "d.ipynb"])
    manifest = _selection_manifest(
        ["notebooks/a.ipynb", "notebooks/b.ipynb"],
        [_entry("notebooks/a.ipynb"), _entry("notebooks/b.ipynb")],
    )
    findings = cq.check_manifest(manifest, root=root)
    assert _errors(findings) == [], "\n".join(f.message for f in _errors(findings))


def test_carnet_retire_de_la_selection_fait_echouer_le_controle(tmp_path):
    """Le temoin demande par #35050 : retirer un carnet de la liste doit echouer.

    Deux directions, parce qu'une selection qui se vide en silence est le
    piege : la fiche qui reste (sans carnet dans la selection) et le carnet
    retire de la selection (fiche conservee) sont deux fautes distinctes.
    """
    root = _fake_repo(tmp_path, ["a.ipynb", "b.ipynb"])
    manifest = _selection_manifest(
        ["notebooks/a.ipynb"],
        [_entry("notebooks/a.ipynb"), _entry("notebooks/b.ipynb")],
    )
    findings = cq.check_manifest(manifest, root=root)
    erreurs = _errors(findings)
    assert erreurs, "une fiche hors de la selection doit etre une erreur"
    assert any(f.kind == "couverture" and f.path == "notebooks/b.ipynb" for f in erreurs)


def test_carnet_de_la_selection_sans_fiche_fait_echouer_le_controle(tmp_path):
    """L'autre direction : la selection exige une fiche que le carnet n'a pas."""
    root = _fake_repo(tmp_path, ["a.ipynb", "b.ipynb"])
    manifest = _selection_manifest(
        ["notebooks/a.ipynb", "notebooks/b.ipynb"],
        [_entry("notebooks/a.ipynb")],
    )
    findings = cq.check_manifest(manifest, root=root)
    erreurs = _errors(findings)
    assert erreurs, "un carnet de la selection sans fiche doit etre une erreur"
    assert any(f.kind == "couverture" and f.path == "notebooks/b.ipynb" for f in erreurs)


@pytest.mark.parametrize(
    "selection",
    [
        [],
        "notebooks/a.ipynb",
        None,
        42,
        ["notebooks/a.ipynb", "notebooks/a.ipynb"],
        ["notebooks/a.ipynb", 7],
    ],
)
def test_selection_malformee_est_une_erreur(tmp_path, selection):
    root = _fake_repo(tmp_path, ["a.ipynb"])
    manifest = _selection_manifest(selection, [_entry("notebooks/a.ipynb")])
    findings = cq.check_manifest(manifest, root=root)
    erreurs = _errors(findings)
    assert erreurs, f"une selection malformee doit etre une erreur : {selection!r}"
    assert all(f.kind == "structure" for f in erreurs)


def test_selection_hors_du_dossier_de_la_serie_est_une_erreur(tmp_path):
    root = _fake_repo(tmp_path, ["a.ipynb"])
    (root / "ailleurs").mkdir()
    (root / "ailleurs" / "z.ipynb").write_text(
        json.dumps({"cells": [], "metadata": {}, "nbformat": 4, "nbformat_minor": 5}),
        encoding="utf-8",
    )
    manifest = _selection_manifest(
        ["notebooks/a.ipynb", "ailleurs/z.ipynb"],
        [_entry("notebooks/a.ipynb"), _entry("ailleurs/z.ipynb")],
    )
    findings = cq.check_manifest(manifest, root=root)
    erreurs = _errors(findings)
    assert erreurs
    assert any(f.kind == "structure" and f.path == "ailleurs/z.ipynb" for f in erreurs)


def test_carnet_de_la_selection_absent_de_larbre_est_une_erreur(tmp_path):
    root = _fake_repo(tmp_path, ["a.ipynb"])
    manifest = _selection_manifest(
        ["notebooks/a.ipynb", "notebooks/disparu.ipynb"],
        [_entry("notebooks/a.ipynb"), _entry("notebooks/disparu.ipynb")],
    )
    findings = cq.check_manifest(manifest, root=root)
    erreurs = _errors(findings)
    assert erreurs
    assert any(f.kind == "couverture" and f.path == "notebooks/disparu.ipynb" for f in erreurs)


def test_fiche_dupliquee_est_une_erreur(tmp_path):
    root = _fake_repo(tmp_path, ["a.ipynb"])
    manifest = _selection_manifest(
        ["notebooks/a.ipynb"],
        [_entry("notebooks/a.ipynb"), _entry("notebooks/a.ipynb")],
    )
    findings = cq.check_manifest(manifest, root=root)
    erreurs = _errors(findings)
    assert erreurs
    assert any(f.kind == "structure" and "dupliquee" in f.message for f in erreurs)


# ---------------------------------------------------------------------------
# Le manifeste livre : la serie a selection
# ---------------------------------------------------------------------------


def _series_with_selection(manifest: dict) -> list:
    return [s for s in manifest["series"] if cq.SELECTION_KEY in s]


def test_manifeste_livre_declare_une_serie_a_selection_bijective():
    """La serie a selection du parcours est declaree, et la bijection tient.

    Les chemins viennent du manifeste, jamais d'un litteral (#31204).
    """
    manifest = cq.load_manifest()
    series = _series_with_selection(manifest)
    assert series, "aucune serie a selection dans le manifeste livre"
    for serie in series:
        selection = serie[cq.SELECTION_KEY]
        fiches = [e["path"] for e in serie["notebooks"]]
        assert selection, f"selection vide pour {serie.get('id')}"
        assert len(selection) == len(set(selection)), "carnet declare deux fois"
        assert sorted(selection) == sorted(fiches), "selection et fiches hors bijection"
        for path in selection:
            assert (REPO_ROOT / path).exists(), f"carnet absent de l'arbre : {path}"
        dossier = serie["path"].rstrip("/")
        for path in selection:
            assert path.startswith(dossier + "/"), f"carnet hors du dossier : {path}"


def test_manifeste_livre_qualifie_chque_carnet_de_la_selection():
    manifest = cq.load_manifest()
    for serie in _series_with_selection(manifest):
        for path in serie[cq.SELECTION_KEY]:
            found = cq.qualification_for(manifest, path)
            assert found is not None, f"carnet non qualifie : {path}"
            assert found["difficulte"] in cq.DIFFICULTY_LEVELS
            assert found["recherche"] in cq.RESEARCH_LEVELS


def test_manifeste_livre_ne_qualifie_pas_les_carnets_hors_selection():
    """Un carnet du meme dossier mais hors selection n'est pas qualifie."""
    manifest = cq.load_manifest()
    for serie in _series_with_selection(manifest):
        dossier = serie["path"].rstrip("/")
        hors = [
            p
            for p in sorted(
                str(q.relative_to(REPO_ROOT)).replace("\\", "/")
                for q in (REPO_ROOT / dossier).glob("*.ipynb")
            )
            if p not in set(serie[cq.SELECTION_KEY])
        ]
        assert hors, f"le dossier {dossier} ne contient que les carnets selectionnes"
        assert cq.qualification_for(manifest, hors[0]) is None


def test_retirer_un_carnet_de_la_selection_du_manifeste_livre_echoue():
    """Sur le manifeste livre, retirer un carnet de la selection fait echouer le controle.

    Le chemin est derive du manifeste (jamais un litteral) et la copie du
    manifeste est modifiee en memoire : le fichier livre n'est pas touche.
    """
    manifest = cq.load_manifest()
    serie = _series_with_selection(manifest)[0]
    retire = serie[cq.SELECTION_KEY][0]
    copie = json.loads(json.dumps(manifest))
    for s in copie["series"]:
        if s.get("id") == serie.get("id"):
            s[cq.SELECTION_KEY] = [p for p in s[cq.SELECTION_KEY] if p != retire]
    findings = cq.check_manifest(copie)
    erreurs = _errors(findings)
    assert erreurs, "retirer un carnet de la selection doit faire echouer le controle"
    assert any(f.kind == "couverture" and f.path == retire for f in erreurs)
