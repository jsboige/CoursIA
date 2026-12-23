#!/usr/bin/env python3
"""Témoins du relevé des trous d'introduction et des ponts manquants (#31419).

Les fonctions de relevé vivent dans `scripts/curriculum/prereq_map_derive.py`,
le module qui possède déjà la sémantique de la taxonomie (organe natif, règle
organ-first). Elles sont PURES : les tests les exercent sur une taxonomie
MINIATURE construite à la main, dans la forme exacte que `load_series`
produit (dicts simples, clés identiques) — aucune lecture disque, aucun
réseau, aucune dépendance à l'état de `main`. Le seul test qui lit la
taxonomie committée est `TestCorpusActuel`, et il RECOMPTE indépendamment
depuis les JSON bruts.

Ce que chaque témoin protège :
- **introduction_gaps** : un prérequis dont le seul producteur est un carnet
  POSTÉRIEUR de l'arc est un trou ; un prérequis produit par un carnet
  antérieur n'en est pas un ; un prérequis auto-déclaré (le carnet consommateur
  enseigne lui-même la notion) n'en est pas un non plus ; l'arc se compare
  NUMÉRIQUEMENT (`1.10` après `1.2`, un tri de chaînes l'inverserait) ; le
  candidat d'introduction proposé est le premier producteur postérieur ; un
  prérequis qu'aucun carnet de l'arc n'enseigne (déclaré dans une autre
  série) n'est pas un trou — tout trou a un producteur postérieur ;
- **missing_bridges** : deux séries qui traitent la même notion sans pont
  sont un pont manquant ; un pont de citation ou d'alignement le ferme ; un
  pont est symétrique (X cité dans Y relie les deux dans les deux sens) ;
- **gap_delta** : le delta nomme ce qu'une PR INTRODUIT et ce qu'elle COMBLE,
  et ne charge jamais la dette de la base sur le dos de la PR ;
- **le corpus** : le compte de l'organe égale un recomptage indépendant, chaque
  trou du corpus a bien un producteur postérieur et aucun antérieur, et
  aucune série ne porte de pont manquant.

Run: python -m pytest scripts/curriculum/tests/test_prereq_gap_bridges.py -q
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "scripts" / "curriculum"))

import prereq_map_derive as pmd  # noqa: E402


def _concept(cid: str, label: str, prereqs: list[str], nbs: list[str]) -> dict:
    """Concept miniature : id, libellé, prérequis, carnets qui l'enseignent."""
    return {
        "id": cid,
        "path": f"mini.{cid}",
        "label_fr": label,
        "prerequisites": prereqs,
        "citations": [{"notebook": nb, "cell_id": ""} for nb in nbs],
    }


def _series(key: str, concepts: list[dict], tree: list[tuple[str, str]]) -> dict:
    """Série miniature dans la forme EXACTE de `load_series`.

    `tree` est la liste (chemin décimal, chemin de dépôt) des carnets : c'est
    l'arc narratif, comparé NUMÉRIQUEMENT par `dec_key`.
    """
    series = {
        "key": key,
        "name": key,
        "notebooks": [repo for _dec, repo in tree],
        "tree": [
            {
                "level": "notebook",
                "repository_path": repo,
                "path": repo,
                "decimal_path": dec,
                "depth": 1,
                "label_fr": repo,
            }
            for dec, repo in tree
        ],
        "concepts": concepts,
        "taught": {},
        "concepts_in_nb": {},
        "citations": {},
    }
    for concept in concepts:
        for citation in concept.get("citations") or []:
            nb = citation.get("notebook")
            if not nb:
                continue
            nb = nb.replace("\\", "/")
            series["taught"].setdefault(concept["id"], {})[nb] = True
            series["citations"].setdefault(concept["id"], []).append(
                {"notebook": nb, "cell_id": citation.get("cell_id") or ""}
            )
    return series


def _index(series_list: list[dict]) -> tuple[dict, dict]:
    """Index by_id / by_path, même construction que `load_series`."""
    by_id: dict = {}
    by_path: dict = {}
    for series in series_list:
        for concept in series["concepts"]:
            if concept.get("id"):
                by_id[concept["id"]] = (series, concept)
            if concept.get("path"):
                by_path[concept["path"]] = (series, concept)
    return by_id, by_path


# --------------------------------------------------------------- arc miniature --

NB_A = "mini/NB-A.ipynb"
NB_B = "mini/NB-B.ipynb"
NB_C = "mini/NB-C.ipynb"


def _serie_avec_inversion() -> list[dict]:
    """Série où B consomme X, dont le prérequis Y n'est enseigné que par C.

    L'arc est A (1) < B (2) < C (3) : C enseigne Y, B consomme X qui exige Y.
    L'arc est donc inversé sur ce couple — B exige une notion dont le seul
    producteur vient APRÈS lui.
    """
    serie = _series(
        "mini",
        [
            _concept("c-x", "Notion X", ["c-y"], [NB_B]),
            _concept("c-y", "Notion Y", [], [NB_C]),
        ],
        [("1", NB_A), ("2", NB_B), ("3", NB_C)],
    )
    return [serie]


class TestTrousIntroduction:
    def test_le_prerequis_produit_plus_tard_est_un_trou(self):
        series_list = _serie_avec_inversion()
        by_id, by_path = _index(series_list)
        gaps = pmd.introduction_gaps(series_list, by_id, by_path)
        assert len(gaps) == 1
        gap = gaps[0]
        assert gap["serie"] == "mini"
        assert gap["carnet"] == NB_B
        assert gap["concept"] == "Notion X"
        assert gap["prereq"] == "Notion Y"
        assert gap["producteurs_anterieurs"] == 0
        assert gap["producteurs_posterieurs"] == 1
        assert gap["candidat_introduction"] == NB_C

    def test_un_producteur_anterieur_ferme_le_trou(self):
        """Témoin négatif : A enseigne Y, B consomme X qui exige Y."""
        serie = _series(
            "mini",
            [
                _concept("c-x", "Notion X", ["c-y"], [NB_B]),
                _concept("c-y", "Notion Y", [], [NB_A, NB_C]),
            ],
            [("1", NB_A), ("2", NB_B), ("3", NB_C)],
        )
        by_id, by_path = _index([serie])
        assert pmd.introduction_gaps([serie], by_id, by_path) == []

    def test_un_prerequis_auto_declare_n_est_pas_un_trou(self):
        """Témoin négatif : B enseigne lui-même Y, qu'il consomme aussi."""
        serie = _series(
            "mini",
            [
                _concept("c-x", "Notion X", ["c-y"], [NB_B]),
                _concept("c-y", "Notion Y", [], [NB_B]),
            ],
            [("1", NB_A), ("2", NB_B), ("3", NB_C)],
        )
        by_id, by_path = _index([serie])
        assert pmd.introduction_gaps([serie], by_id, by_path) == []

    def test_une_notion_sans_producteur_ne_produit_pas_de_trou(self):
        """Témoin négatif : un prérequis que personne n'enseigne n'est pas
        un trou d'arc — il n'y a pas d'arc à inverser."""
        serie = _series(
            "mini",
            [_concept("c-x", "Notion X", ["c-y"], [NB_B])],
            [("1", NB_A), ("2", NB_B), ("3", NB_C)],
        )
        by_id, by_path = _index([serie])
        assert pmd.introduction_gaps([serie], by_id, by_path) == []

    def test_l_arc_se_compare_numeriquement(self):
        """`1.10` vient APRÈS `1.2` : un tri de chaînes l'inverserait.

        Le producteur est en `1.10`, le consommateur en `1.2` — le trou est
        réel. Un arc trié lexicographiquement ne le verrait pas.
        """
        serie = _series(
            "mini",
            [
                _concept("c-x", "Notion X", ["c-y"], ["mini/1.2.ipynb"]),
                _concept("c-y", "Notion Y", [], ["mini/1.10.ipynb"]),
            ],
            [("1.2", "mini/1.2.ipynb"), ("1.10", "mini/1.10.ipynb")],
        )
        by_id, by_path = _index([serie])
        gaps = pmd.introduction_gaps([serie], by_id, by_path)
        assert len(gaps) == 1
        assert gaps[0]["producteurs_posterieurs"] == 1

    def test_le_carnet_absent_de_l_arc_est_ignore(self):
        """Un carnet cité mais absent de l'arbre n'a pas de position : il ne
        peut ni ouvrir ni fermer un trou."""
        serie = _series(
            "mini",
            [
                _concept("c-x", "Notion X", ["c-y"], ["mini/Hors-Arc.ipynb"]),
                _concept("c-y", "Notion Y", [], [NB_C]),
            ],
            [("1", NB_A), ("2", NB_B)],
        )
        by_id, by_path = _index([serie])
        assert pmd.introduction_gaps([serie], by_id, by_path) == []

    def test_un_prerequis_dune_autre_serie_n_est_pas_un_trou_d_arc(self):
        """Témoin négatif : X (série alpha) exige Y, déclarée dans beta et
        enseignée seulement par un carnet de beta.

        Aucun carnet de l'arc d'alpha n'enseigne Y, ni avant ni après : il
        n'y a pas de trou d'arc. Le cas fondateur (21/12/2026) : InfoQuant-03
        requiert « Règle de Born », enseignée par la série Physique.
        """
        alpha = _series("alpha", [_concept("a-x", "Notion X", ["b-y"], [NB_B])], [("1", NB_A), ("2", NB_B)])
        beta = _series("beta", [_concept("b-y", "Notion Y", [], [NB_C])], [("1", NB_C)])
        series_list = [alpha, beta]
        by_id, by_path = _index(series_list)
        assert pmd.introduction_gaps(series_list, by_id, by_path) == []

    def test_un_prerequis_partage_enseigne_plus_tard_dans_l_arc_est_un_trou(self):
        """Témoin positif : la notion de beta est aussi citée par un carnet
        POSTÉRIEUR de l'arc d'alpha.

        Le prérequis est déclaré dans une autre série, mais l'arc du
        consommateur porte un producteur postérieur : le trou est réel, et le
        candidat est ce carnet de l'arc.
        """
        alpha = _series("alpha", [_concept("a-x", "Notion X", ["b-y"], [NB_B])], [("1", NB_A), ("2", NB_B), ("3", NB_C)])
        beta = _series("beta", [_concept("b-y", "Notion Y", [], ["mini/Beta-1.ipynb", NB_C])], [("1", "mini/Beta-1.ipynb")])
        series_list = [alpha, beta]
        by_id, by_path = _index(series_list)
        gaps = pmd.introduction_gaps(series_list, by_id, by_path)
        assert len(gaps) == 1
        assert gaps[0]["serie"] == "alpha"
        assert gaps[0]["carnet"] == NB_B
        assert gaps[0]["prereq_serie"] == "beta"
        assert gaps[0]["producteurs_anterieurs"] == 0
        assert gaps[0]["producteurs_posterieurs"] == 1
        assert gaps[0]["candidat_introduction"] == NB_C


# ------------------------------------------------------------------- les ponts --

class TestPontsManquants:
    def test_deux_series_sans_pont_sont_un_pont_manquant(self):
        serie_a = _series(
            "alpha",
            [_concept("a-1", "Notion partagée", [], [NB_A])],
            [("1", NB_A)],
        )
        serie_b = _series(
            "beta",
            [_concept("b-1", "Notion partagée", [], [NB_B])],
            [("1", NB_B)],
        )
        series_list = [serie_a, serie_b]
        by_id, by_path = _index(series_list)
        bridges = pmd.derive_notion_bridges(series_list, by_id)
        missing = pmd.missing_bridges(series_list, bridges)
        assert len(missing) == 1
        assert missing[0]["notion"] == "notion partagée"
        assert missing[0]["series"] == ["alpha", "beta"]

    def test_un_alignement_ferme_le_pont_manquant(self):
        """Témoin négatif : un `matches` declared relie les deux séries."""
        serie_a = _series(
            "alpha",
            [_concept("a-1", "Notion partagée", [], [NB_A])],
            [("1", NB_A)],
        )
        serie_b = _series(
            "beta",
            [
                {
                    "id": "b-1",
                    "path": "mini.b-1",
                    "label_fr": "Notion partagée",
                    "prerequisites": [],
                    "citations": [{"notebook": NB_B, "cell_id": ""}],
                    "matches": [{"concept": "a-1", "kind": "exact"}],
                }
            ],
            [("1", NB_B)],
        )
        series_list = [serie_a, serie_b]
        by_id, by_path = _index(series_list)
        bridges = pmd.derive_notion_bridges(series_list, by_id)
        assert pmd.missing_bridges(series_list, bridges) == []

    def test_une_notion_dune_seule_serie_ne_produit_pas_de_pont_manquant(self):
        """Témoin négatif : une notion présente dans une seule série n'a rien
        à relier."""
        serie = _series(
            "alpha",
            [_concept("a-1", "Notion solitaire", [], [NB_A])],
            [("1", NB_A)],
        )
        series_list = [serie]
        by_id, by_path = _index(series_list)
        bridges = pmd.derive_notion_bridges(series_list, by_id)
        assert pmd.missing_bridges(series_list, bridges) == []

    def test_un_pont_de_citation_ferme_le_pont_manquant(self):
        """Témoin négatif : une notion d'alpha citée dans un carnet de beta
        est un pont, et les deux séries sont alors reliées."""
        serie_a = _series(
            "alpha",
            [
                {
                    "id": "a-1",
                    "path": "mini.a-1",
                    "label_fr": "Notion partagée",
                    "prerequisites": [],
                    "citations": [{"notebook": NB_B, "cell_id": "cell-1"}],
                }
            ],
            [("1", NB_A)],
        )
        serie_b = _series(
            "beta",
            [_concept("b-1", "Notion partagée", [], [NB_B])],
            [("1", NB_B)],
        )
        serie_b["notebooks"] = [NB_B]
        series_list = [serie_a, serie_b]
        by_id, by_path = _index(series_list)
        bridges = pmd.derive_notion_bridges(series_list, by_id)
        assert bridges, "la citation croisee doit produire un pont"
        assert pmd.missing_bridges(series_list, bridges) == []


# ---------------------------------------------------------------- le delta PR --

class TestDelta:
    def test_le_delta_nomme_les_trous_introduits_et_combles(self):
        base = {
            "trous_introduction": [
                {
                    "serie": "mini",
                    "carnet": NB_A,
                    "concept": "Ancien",
                    "prereq": "Notion Y",
                }
            ],
            "ponts_manquants": [],
        }
        head = {
            "trous_introduction": [
                {
                    "serie": "mini",
                    "carnet": NB_B,
                    "concept": "Neuf",
                    "prereq": "Notion Y",
                }
            ],
            "ponts_manquants": [
                {"notion": "notion partagée", "series": ["alpha", "beta"]}
            ],
        }
        delta = pmd.gap_delta(base, head)
        assert delta["introduits"] == [("mini", NB_B, "Neuf", "Notion Y")]
        assert delta["combles"] == [("mini", NB_A, "Ancien", "Notion Y")]
        assert delta["ponts_manquants_introduits"] == [
            ("notion partagée", ("alpha", "beta"))
        ]
        assert delta["ponts_manquants_combles"] == []

    def test_le_delta_ne_charge_pas_la_dette_de_la_base(self):
        """Un trou déjà présent sur la base n'est ni introduit ni comblé."""
        ligne = {
            "serie": "mini",
            "carnet": NB_A,
            "concept": "Ancien",
            "prereq": "Notion Y",
        }
        survey = {"trous_introduction": [ligne], "ponts_manquants": []}
        delta = pmd.gap_delta(survey, survey)
        assert delta["introduits"] == []
        assert delta["combles"] == []


# ------------------------------------------------------------- le corpus réel --
class TestCorpusActuel:
    """Le corpus committé : le relevé doit égaler un recomptage indépendant.

    Dépendance d'état assumée : quand la taxonomie gagne un prérequis, ce
    témoin change avec elle. C'est le but — le critère se lit sur la donnée,
    jamais sur une promesse de code.
    """

    @staticmethod
    def _recompte() -> int:
        """Recompte des trous d'introduction depuis les JSON BRUTS.

        Le recomptage ne passe pas par `load_series` : il relit les fichiers,
        reconstruit l'ordre de l'arc depuis `notebook_tree` et applique la
        définition du trou. Deux chemins de code indépendants sur la même
        donnée : leur accord vaut preuve.
        """
        dossier = ROOT / "docs" / "curriculum" / "taxonomy"
        fichiers = [
            (path, json.loads(path.read_text(encoding="utf-8")))
            for path in sorted(dossier.glob("*.json"))
            if path.name != "schema.json"
        ]
        # Index GLOBAL, comme l'organe : un prérequis peut viser le concept
        # d'une autre taxonomie, et ce concept être enseigné par plusieurs
        # séries (notion partagée).
        par_id: dict[str, dict] = {}
        par_chemin: dict[str, dict] = {}
        enseigne_tout: dict[str, set[str]] = {}
        for _path, data in fichiers:
            for concept in data.get("concepts") or []:
                if concept.get("id"):
                    par_id[concept["id"]] = concept
                if concept.get("path"):
                    par_chemin[concept["path"]] = concept
                for citation in concept.get("citations") or []:
                    nb = (citation.get("notebook") or "").replace("\\", "/")
                    if nb:
                        enseigne_tout.setdefault(concept["id"], set()).add(nb)
        trous = 0
        for _path, data in fichiers:
            concepts = data.get("concepts") or []
            if not concepts:
                continue
            enseigne: dict[str, set[str]] = {}
            for concept in concepts:
                for citation in concept.get("citations") or []:
                    nb = (citation.get("notebook") or "").replace("\\", "/")
                    if nb:
                        enseigne.setdefault(concept["id"], set()).add(nb)
            arc = {}
            for entry in data.get("notebook_tree") or []:
                if entry.get("level") == "notebook" and entry.get("repository_path"):
                    repo = entry["repository_path"].replace("\\", "/")
                    arc[repo] = pmd.dec_key(entry.get("decimal_path"))
            for concept in concepts:
                cid = concept.get("id")
                if not cid:
                    continue
                for reference in concept.get("prerequisites") or []:
                    cible = par_id.get(reference) or par_chemin.get(reference)
                    if cible is None:
                        continue
                    producteurs = enseigne_tout.get(cible["id"], set())
                    if not producteurs:
                        continue
                    for consumer in enseigne.get(cid, set()):
                        if consumer not in arc or consumer in producteurs:
                            continue
                        position = arc[consumer]
                        if any(
                            p in arc and arc[p] < position for p in producteurs
                        ):
                            continue
                        # Un trou exige un producteur postérieur de l'arc :
                        # un prérequis enseigné seulement hors de l'arc n'en
                        # est pas un.
                        if not any(
                            p in arc and arc[p] > position for p in producteurs
                        ):
                            continue
                        trous += 1
        return trous

    def test_le_compte_de_l_organe_egale_le_recomptage_independant(self):
        series_list, by_id, by_path = pmd.load_series()
        gaps = pmd.introduction_gaps(series_list, by_id, by_path)
        assert len(gaps) == self._recompte()

    def test_chaque_trou_a_un_producteur_posterieur_et_aucun_anterieur(self):
        series_list, by_id, by_path = pmd.load_series()
        gaps = pmd.introduction_gaps(series_list, by_id, by_path)
        assert gaps, "le corpus doit porter au moins un trou d'introduction"
        for gap in gaps:
            assert gap["producteurs_anterieurs"] == 0
            assert gap["producteurs_posterieurs"] >= 1
            assert gap["candidat_introduction"]

    def test_aucune_serie_du_corpus_ne_porte_de_pont_manquant(self):
        series_list, by_id, _by_path = pmd.load_series()
        bridges = pmd.derive_notion_bridges(series_list, by_id)
        assert pmd.missing_bridges(series_list, bridges) == []


# -------------------------------------------------------------- l'interface CLI --

class TestInterface:
    """L'interface en ligne de commande, telle que la voie rapide l'appelle.

    La voie rapide capture la SORTIE STANDARD du garde comme charge utile :
    en mode `--json`, la sortie ne doit porter QUE le JSON, sinon la charge
    utile est polluée et le delta compare deux fichiers illisibles. Ces
    témoins montent une taxonomie MINIATURE dans un dossier temporaire et
    pointent le module dessus -- jamais l'etat de `main`.
    """

    @staticmethod
    def _ecrire_taxonomie(dossier: Path, avec_trou: bool) -> None:
        """Taxonomie miniature : un carnet A, un carnet B, une notion Y.

        `avec_trou` décide si Y est enseignée par un carnet POSTÉRIEUR (B
        consomme X qui exige Y) ou par un carnet ANTÉRIEUR (pas de trou).
        """
        dossier.mkdir(parents=True, exist_ok=True)
        producteur = "mini/NB-C.ipynb" if avec_trou else "mini/NB-A.ipynb"
        data = {
            "series": "mini",
            "notebooks": ["mini/NB-A.ipynb", "mini/NB-B.ipynb", "mini/NB-C.ipynb"],
            "notebook_tree": [
                {
                    "level": "notebook",
                    "repository_path": "mini/NB-A.ipynb",
                    "path": "mini/NB-A.ipynb",
                    "decimal_path": "1",
                    "depth": 1,
                    "label_fr": "A",
                },
                {
                    "level": "notebook",
                    "repository_path": "mini/NB-B.ipynb",
                    "path": "mini/NB-B.ipynb",
                    "decimal_path": "2",
                    "depth": 1,
                    "label_fr": "B",
                },
                {
                    "level": "notebook",
                    "repository_path": "mini/NB-C.ipynb",
                    "path": "mini/NB-C.ipynb",
                    "decimal_path": "3",
                    "depth": 1,
                    "label_fr": "C",
                },
            ],
            "concepts": [
                {
                    "id": "c-x",
                    "path": "mini.c-x",
                    "label_fr": "Notion X",
                    "prerequisites": ["c-y"],
                    "citations": [{"notebook": "mini/NB-B.ipynb", "cell_id": ""}],
                },
                {
                    "id": "c-y",
                    "path": "mini.c-y",
                    "label_fr": "Notion Y",
                    "prerequisites": [],
                    "citations": [{"notebook": producteur, "cell_id": ""}],
                },
            ],
        }
        (dossier / "mini.json").write_text(
            json.dumps(data, ensure_ascii=False, indent=2), encoding="utf-8"
        )

    def test_le_census_json_ne_porte_que_du_json(self, tmp_path, monkeypatch, capsys):
        dossier = tmp_path / "taxonomy"
        self._ecrire_taxonomie(dossier, avec_trou=True)
        monkeypatch.setattr(pmd, "TAXONOMY_DIR", dossier)
        assert pmd.main(["--gaps", "--json"]) == 0
        capture = capsys.readouterr()
        assert capture.err == ""
        survey = json.loads(capture.out)
        assert len(survey["trous_introduction"]) == 1

    def test_le_delta_signale_un_trou_introduit(self, tmp_path, monkeypatch, capsys):
        dossier = tmp_path / "taxonomy"
        self._ecrire_taxonomie(dossier, avec_trou=False)
        monkeypatch.setattr(pmd, "TAXONOMY_DIR", dossier)
        base = tmp_path / "base.json"
        head = tmp_path / "head.json"
        base.write_text(
            json.dumps(pmd.gap_survey(), ensure_ascii=False), encoding="utf-8"
        )
        self._ecrire_taxonomie(dossier, avec_trou=True)
        head.write_text(
            json.dumps(pmd.gap_survey(), ensure_ascii=False), encoding="utf-8"
        )
        assert pmd.main(["--gaps-delta", str(base), str(head)]) == 1
        sortie = capsys.readouterr().out
        assert "1 trou(s) introduit(s)" in sortie

    def test_le_delta_ne_signale_nothing_si_la_base_est_la_tete(self, tmp_path, monkeypatch, capsys):
        dossier = tmp_path / "taxonomy"
        self._ecrire_taxonomie(dossier, avec_trou=True)
        monkeypatch.setattr(pmd, "TAXONOMY_DIR", dossier)
        survey = json.dumps(pmd.gap_survey(), ensure_ascii=False)
        base = tmp_path / "base.json"
        head = tmp_path / "head.json"
        base.write_text(survey, encoding="utf-8")
        head.write_text(survey, encoding="utf-8")
        assert pmd.main(["--gaps-delta", str(base), str(head)]) == 0
        assert "0 trou(s) introduit(s)" in capsys.readouterr().out
