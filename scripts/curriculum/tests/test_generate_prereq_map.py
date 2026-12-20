#!/usr/bin/env python3
"""Temoins des fonctions pures du generateur de carte des prerequis (#27657).

Les fonctions de DÉRIVATION (`derive_edges`, `derive_notion_bridges`, `dec_key`,
`load_series`, `group_citation_bridges`, `real_inventory`, `relocated_notebooks`)
vivent dans `scripts/curriculum/prereq_map_derive.py`, celles de rendu
(`flowchart_direction`, `inter_series_section`, `strip_disk_measured`) dans le
generateur : chaque appel nomme le module qui possede la fonction.

Les fonctions de derivation sont
pures : les tests les exercent sur une taxonomie MINIATURE construite a la main,
dans la forme exacte que `load_series` produit (dicts simples, cles identiques) --
aucune lecture disque, aucun reseau, aucune dependance a l'etat de `main`.
`real_inventory` lit un disque FACTICE monte sous `tmp_path` : ecritures jetables,
jamais l'etat de `main`. Seul `TestCorpusActuel` lit la taxonomie commitée, et
delibereeent : il tient le critere d'acceptance de #27556.

Ce que chaque temoin protege :
- **derive_edges** : le sens de l'arete (A -> B = A enseigne un prerequis de
  B), le poids, les references non resolues (comptees, pas jetees), les aretes
  inter-series, et l'absence d'arete quand les deux notions vivent dans le
  meme carnet ;
- **derive_notion_bridges** : une notion citee dans un carnet d'une AUTRE serie
  est un pont (et non une arete de prerequis) ; un alignement declare en est un
  aussi ; une citation dans sa propre serie n'en est pas ; deux series de MEME
  nom sont departagees par leur cle de fichier ;
- **group_citation_bridges** : deux cellules du meme carnet font UN pont ;
- **inter_series_section** : la page publie le pont (notion, les deux series,
  le carnet, les cellules) et ne pretend rien quand il n'y en a pas ;
- **dec_key** : le tri NUMERQUE des chemis decimaux (1.10 apres 1.2), la
  robustesse au vide ;
- **flowchart_direction** : l'orientation choisie selon la largeur du rang le
  plus large (LR au-dela de 3, TB sinon -- frontiere incluse) ;
- **chapter_of** : la plage d'un carnet se lit dans son rang, sous la forme
  ancienne (`01_Titre_Ancien.ipynb`) comme sous la forme du canon #16231
  (`Linq2Z3-01-Intro-CSharp.ipynb`) ;
- **real_inventory** : un carnet range hors du dossier de sa sous-serie compte
  pour LUI-MEME -- son dossier hote n'entre pas dans l'inventaire ; une serie
  a plusieurs sous-dossiers declares garde tout son arbre ; une egalite ne
  deplace personne ; sans arbre, comportement inchange (#27556).

Run: python -m pytest scripts/curriculum/tests/test_generate_prereq_map.py -q
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "scripts" / "curriculum"))

import generate_prereq_map as gpm  # noqa: E402
import prereq_map_derive as pmd  # noqa: E402


def _concept(cid: str, prereqs: list[str], nbs: list[str]) -> dict:
    """Concept miniature : id, prerequisites, citations de carnets."""
    return {
        "id": cid,
        "path": f"mini.{cid}",
        "label_fr": f"Concept {cid}",
        "prerequisites": prereqs,
        "citations": [{"notebook": nb} for nb in nbs],
    }


def _cited(cid: str, label: str, citations: list[tuple[str, str]], matches: list[dict] | None = None) -> dict:
    """Concept miniature cite : (notebook, cell_id) par citation, alignements."""
    return {
        "id": cid,
        "path": f"mini.{cid}",
        "label_fr": label,
        "prerequisites": [],
        "citations": [{"notebook": nb, "cell_id": cell} for nb, cell in citations],
        "matches": matches or [],
    }


def _series(key: str, concepts: list[dict]) -> dict:
    """Serie miniature dans la forme EXACTE de load_series (memes cles)."""
    series = {
        "key": key,
        "name": key,
        "notebooks": [],
        "tree": [],
        "concepts": concepts,
        "taught": {},
        "concepts_in_nb": {},
        "citations": {},
    }
    for concept in concepts:
        seen: set[str] = set()
        for citation in concept.get("citations") or []:
            nb = citation.get("notebook")
            if not nb:
                continue
            nb = nb.replace("\\", "/")
            series["taught"].setdefault(concept["id"], {})[nb] = True
            series["citations"].setdefault(concept["id"], []).append(
                {"notebook": nb, "cell_id": citation.get("cell_id") or ""}
            )
            if nb not in seen:
                seen.add(nb)
                series["concepts_in_nb"].setdefault(nb, []).append(concept["label_fr"])
    return series


def _series_declaring(key: str, concepts: list[dict], notebooks: list[str], name: str | None = None) -> dict:
    """Serie miniature qui DECLARE ses carnets : la forme exacte de load_series.

    Le nom d'affichage peut differer de la cle (deux taxonomies portent le
    meme nom « SymbolicAI ») : c'est la cle qui identifie la serie.
    """
    series = _series(key, concepts)
    series["name"] = name or key
    series["notebooks"] = list(notebooks)
    return series


def _index(series_list: list[dict]) -> tuple[dict, dict]:
    """Index by_id / by_path, meme construction que load_series."""
    by_id: dict = {}
    by_path: dict = {}
    for series in series_list:
        for concept in series["concepts"]:
            if concept.get("id"):
                by_id[concept["id"]] = (series, concept)
            if concept.get("path"):
                by_path[concept["path"]] = (series, concept)
    return by_id, by_path


def _series_for_disk(key: str, entries: list[tuple[str, str]]) -> dict:
    """Serie minimale de load_series avec un arbre : couples (repo_path, path declare)."""
    return {
        "key": key,
        "name": key,
        "notebooks": [repo for repo, _declared in entries],
        "tree": [
            {
                "level": "notebook",
                "repository_path": repo,
                "path": declared,
                "label_fr": repo.rsplit("/", 1)[-1],
            }
            for repo, declared in entries
        ],
        "concepts": [],
        "taught": {},
        "concepts_in_nb": {},
    }


def _touch(root: Path, *paths: str) -> None:
    """Cree les carnets factices sous `root` (un disque jetable de tmp_path)."""
    for rel in paths:
        target = root / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text("{}", encoding="utf-8")


class TestDeriveEdges:
    def test_arete_sens_prequis_vers_consommateur(self):
        """A -> B : A enseigne un prerequis requis par B, jamais l'inverse."""
        concepts = [
            _concept("sat", [], ["serie/nb01-Sat.ipynb"]),
            _concept("dpll", ["sat"], ["serie/nb02-Dpll.ipynb"]),
        ]
        series = _series("mini", concepts)
        by_id, by_path = _index([series])
        edges, cross, unresolved, total_refs = gpm.derive_edges([series], by_id, by_path)
        assert edges == {("serie/nb01-Sat.ipynb", "serie/nb02-Dpll.ipynb"): 1}
        assert cross == []
        assert unresolved == 0
        assert total_refs == 1

    def test_reference_non_resolue_comptee_pas_jetee(self):
        """Une prerequis d'id inconnu augmente unresolved SANS creer d'arete."""
        concepts = [
            _concept("dpll", ["concept-fantome"], ["serie/nb02-Dpll.ipynb"]),
        ]
        series = _series("mini", concepts)
        by_id, by_path = _index([series])
        edges, cross, unresolved, total_refs = gpm.derive_edges([series], by_id, by_path)
        assert edges == {}
        assert unresolved == 1
        assert total_refs == 1

    def test_resolution_par_chemin_quand_id_absent(self):
        """Un prerequis cite par `path` resout via by_path (repli de load_series)."""
        concepts = [
            _concept("sat", [], ["serie/nb01-Sat.ipynb"]),
            _concept("dpll", ["mini.sat"], ["serie/nb02-Dpll.ipynb"]),
        ]
        series = _series("mini", concepts)
        by_id, by_path = _index([series])
        # by_id est vide : l'identifiant "sat" n'est pas indexe, seul le chemin l'est.
        edges, _cross, unresolved, _total = gpm.derive_edges([series], {}, by_path)
        assert edges == {("serie/nb01-Sat.ipynb", "serie/nb02-Dpll.ipynb"): 1}
        assert unresolved == 0

    def test_meme_carnet_pas_d_arete(self):
        """Deux notions co-enseignees dans un meme carnet ne font pas de boucle."""
        concepts = [
            _concept("sat", [], ["serie/nb01.ipynb"]),
            _concept("dpll", ["sat"], ["serie/nb01.ipynb"]),
        ]
        series = _series("mini", concepts)
        by_id, by_path = _index([series])
        edges, _cross, _unresolved, _total = gpm.derive_edges([series], by_id, by_path)
        assert edges == {}

    def test_poids_cumule_et_arete_inter_series(self):
        """Deux prerequis partages cumulent le poids ; cross-series est nomme."""
        serie_a = _series("alpha", [
            _concept("sat", [], ["alpha/nb01.ipynb"]),
            _concept("cnf", [], ["alpha/nb01.ipynb"]),
        ])
        serie_b = _series("beta", [
            _concept("dpll", ["sat", "cnf"], ["beta/nb05.ipynb"]),
        ])
        by_id, by_path = _index([serie_a, serie_b])
        edges, cross, unresolved, total_refs = gpm.derive_edges([serie_a, serie_b], by_id, by_path)
        assert edges == {("alpha/nb01.ipynb", "beta/nb05.ipynb"): 2}
        assert len(cross) == 2
        assert all(c["from"] == "alpha/nb01.ipynb" and c["to"] == "beta/nb05.ipynb" for c in cross)
        assert unresolved == 0
        assert total_refs == 2


class TestDecKey:
    def test_tri_numerique_1_10_apres_1_2(self):
        """Le piege du tri de chaines : 1.10 doit ranger apres 1.2."""
        chemins = ["1.10", "1.2", "1.9"]
        assert sorted(chemins, key=pmd.dec_key) == ["1.2", "1.9", "1.10"]

    def test_chemin_vide_est_neutre(self):
        assert pmd.dec_key("") == ()
        assert pmd.dec_key(None) == ()

    def test_profondeurs_distinctes(self):
        assert pmd.dec_key("2") == (2,)
        assert pmd.dec_key("2.1.3") == (2, 1, 3)


class TestFlowchartDirection:
    def test_chaine_verticale_tb(self):
        """Une chaine (rangs de largeur 1) se lit en TB."""
        nodes = ["a", "b", "c"]
        edges = [("a", "b"), ("b", "c")]
        assert gpm.flowchart_direction(nodes, edges) == "TB"

    def test_rang_large_lr(self):
        """Quatre noeuds au meme rang : LR les empile, TB les aligne."""
        nodes = ["a", "b", "c", "d"]
        assert gpm.flowchart_direction(nodes, []) == "LR"

    def test_frontiere_inclusive_trois_rangs_tb(self):
        """Trois noeuds au meme rang restent lisibles en TB (strictement > 3 -> LR)."""
        nodes = ["a", "b", "c"]
        assert gpm.flowchart_direction(nodes, []) == "TB"
        assert gpm.flowchart_direction(nodes + ["d"], []) == "LR"

    def test_graphe_vide_ne_plante_pas(self):
        assert gpm.flowchart_direction([], []) == "TB"


class TestChapterOf:
    """La plage d'un carnet se lit dans son rang, quelle que soit la forme du nom.

    Deux formes coexistent : l'ancienne, ou le rang prefixe le nom
    (`01_Titre_Ancien.ipynb`), et celle du canon #16231, ou le prefixe de
    serie precede le rang (`Linq2Z3-01-Intro-CSharp.ipynb`). Lire le debut du
    nom neonnait plus qu'un jeton entier : les carnets renommes n'etaient
    dans aucune plage, donc absents de la carte (#31812).

    Les temoins de la forme ancienne citent un chemin ILLUSTRATIF : la lecture
    ne depend que du nom de fichier, et un chemin retire par la PR en cours
    laisserait un consommateur orphelin (#13902).
    """

    def test_nom_ancien_le_rang_prefixe(self):
        assert gpm.chapter_of(
            "MyIA.AI.Notebooks/Exemple/01_Titre_Ancien.ipynb"
        ) == "A"

    def test_nom_canonique_le_prefixe_de_serie_precede_le_rang(self):
        assert gpm.chapter_of(
            "MyIA.AI.Notebooks/SymbolicAI/SMT/Z3-Linq2Z3/Linq2Z3-01-Intro-CSharp.ipynb"
        ) == "A"

    def test_les_plages_suivent_le_rang(self):
        base = "MyIA.AI.Notebooks/SymbolicAI/SMT/Z3-Linq2Z3/Linq2Z3-{}-X-CSharp.ipynb"
        assert gpm.chapter_of(base.format("04")) == "A"
        assert gpm.chapter_of(base.format("05")) == "B"
        assert gpm.chapter_of(base.format("09")) == "B"
        assert gpm.chapter_of(base.format("10")) == "C"
        assert gpm.chapter_of(base.format("20")) == "C"

    def test_un_nom_sans_rang_entier_ne_vaut_pas_plage(self):
        assert gpm.chapter_of(
            "MyIA.AI.Notebooks/ML/DataScienceWithAgents/04-Vision/CV-05c-YOLOv5-Bench.ipynb"
        ) == ""


class TestStripDiskMeasured:
    """Le bloc de couverture depend du DISQUE : `--check` ne le compare pas.

    Un carnet ajoute hors taxonomie fait bouger l'inventaire reel de sa serie ;
    la page commise ne peut jamais tenir cette comparaison, et une PR de contenu
    serait accusee d'une derive qu'elle ne cause pas (DM coordinateur 24/11).
    """

    @staticmethod
    def _page(coverage: str) -> str:
        return (
            "## Carte\n\ncarte\n\n"
            f"{gpm.COVERAGE_BEGIN}\n\n| Série | Couverture |\n{coverage}\n\n"
            f"{gpm.COVERAGE_END}\n\n## Liens inter-séries\n\naucune\n"
        )

    def test_carnet_factice_hors_taxonomie_ne_rougit_pas(self):
        """Le temoin exige : un carnet factice de plus ne change pas le compare."""
        avant = self._page("| Probas | 32 / 99 |")
        apres = self._page("| Probas | 32 / 100 |")
        assert avant != apres
        assert gpm.strip_disk_measured(avant) == gpm.strip_disk_measured(apres)

    def test_derive_de_taxonomie_rougit_toujours(self):
        """Control positif : la garde n'est pas videe -- une carte qui bouge rougit."""
        avant = self._page("| Probas | 32 / 99 |")
        apres = self._page("| Probas | 32 / 100 |").replace("carte\n", "autre carte\n")
        assert gpm.strip_disk_measured(avant) != gpm.strip_disk_measured(apres)

    def test_page_sans_marqueurs_est_comparee_en_entier(self):
        """Une page anterieure aux marqueurs n'obtient pas de quitus par accident."""
        page = "## Carte\n\ncarte\n\n| Série | Couverture |\n| 1 / 2 |\n"
        assert gpm.strip_disk_measured(page) == page

    def test_marqueurs_inverses_ne_suppriment_rien(self):
        """Un fichier tamponne (fin avant debut) se compare en entier, jamais tronque."""
        page = f"{gpm.COVERAGE_END}\ncarte\n{gpm.COVERAGE_BEGIN}\n"
        assert gpm.strip_disk_measured(page) == page


class TestRealInventory:
    """Inventaire disque : un carnet deplace compte pour lui-meme (#27556).

    Le dossier commun des carnets cites remontait au parent commun des qu'UN
    seul carnet etait range dans un dossier frere : la serie avalait alors la
    serie voisine tout entiere (table commise : pilote a 20 / 72). Chaque
    temoin monte un disque factice sous `tmp_path`, racine passe a
    `real_inventory` -- aucune lecture de l'etat de `main`.
    """

    HOME = "SMT/Z3-Linq2Z3"
    SISTER = "SMT/Z3-API"

    def test_carnet_range_dans_un_dossier_frere_n_avale_pas_ce_dossier(self, tmp_path):
        """Le carnet deplace entre ; les autres carnets de son dossier hote, non."""
        series = _series_for_disk("z3", [
            (f"{self.HOME}/nb01.ipynb", "Z3-Linq2Z3/nb01"),
            (f"{self.HOME}/nb02.ipynb", "Z3-Linq2Z3/nb02"),
            (f"{self.SISTER}/nb07.ipynb", "Z3-Linq2Z3/nb07"),
        ])
        _touch(
            tmp_path,
            f"{self.HOME}/nb01.ipynb", f"{self.HOME}/nb02.ipynb", f"{self.HOME}/nb03.ipynb",
            f"{self.SISTER}/nb07.ipynb", f"{self.SISTER}/api01.ipynb", f"{self.SISTER}/api02.ipynb",
        )
        assert gpm.relocated_notebooks(series) == {f"{self.SISTER}/nb07.ipynb"}
        assert gpm.real_inventory(series, root=tmp_path) == {
            f"{self.HOME}/nb01.ipynb",
            f"{self.HOME}/nb02.ipynb",
            f"{self.HOME}/nb03.ipynb",  # non cite, dans le dossier de la serie : compte
            f"{self.SISTER}/nb07.ipynb",  # cite, deplace : compte pour lui-meme
        }

    def test_sous_serie_a_plusieurs_dossiers_declares_garde_son_arbre(self, tmp_path):
        """Une serie qui declare plusieurs sous-dossiers n'est pas amputee d'aucun."""
        series = _series_for_disk("planners", [
            ("Planners/01-Foundation/f1.ipynb", "Planners/01-Foundation/f1"),
            ("Planners/01-Foundation/f2.ipynb", "Planners/01-Foundation/f2"),
            ("Planners/02-Classical/c1.ipynb", "Planners/02-Classical/c1"),
            ("Planners/02-Classical/c2.ipynb", "Planners/02-Classical/c2"),
        ])
        _touch(
            tmp_path,
            "Planners/01-Foundation/f1.ipynb", "Planners/01-Foundation/f2.ipynb",
            "Planners/01-Foundation/f3.ipynb", "Planners/02-Classical/c1.ipynb",
            "Planners/02-Classical/c2.ipynb", "Planners/root.ipynb",
        )
        assert gpm.relocated_notebooks(series) == set()
        # Comportement d'avant la regle, inchange : dossier commun = le dossier de la serie.
        assert gpm.real_inventory(series, root=tmp_path) == {
            "Planners/01-Foundation/f1.ipynb",
            "Planners/01-Foundation/f2.ipynb",
            "Planners/01-Foundation/f3.ipynb",  # trou reel de couverture : compte
            "Planners/02-Classical/c1.ipynb",
            "Planners/02-Classical/c2.ipynb",
            "Planners/root.ipynb",
        }

    def test_egalite_dans_une_sous_serie_ne_deplace_personne(self, tmp_path):
        """Sans majorite, rien ne dit quel dossier est le bon : on mesure en largeur."""
        series = _series_for_disk("mini", [
            ("Serie/X/a.ipynb", "S/Sous/a"),
            ("Serie/Y/b.ipynb", "S/Sous/b"),
        ])
        _touch(
            tmp_path,
            "Serie/X/a.ipynb", "Serie/X/c.ipynb", "Serie/Y/b.ipynb", "Serie/Y/d.ipynb",
        )
        assert gpm.relocated_notebooks(series) == set()
        assert gpm.real_inventory(series, root=tmp_path) == {
            "Serie/X/a.ipynb", "Serie/X/c.ipynb", "Serie/Y/b.ipynb", "Serie/Y/d.ipynb",
        }

    def test_sans_arbre_comportement_inchange(self, tmp_path):
        """Le repli sur la liste `notebooks` ne deplace jamais personne."""
        series = {
            "key": "mini", "name": "mini",
            "notebooks": ["Serie/nb01.ipynb", "Ailleurs/nb02.ipynb"],
            "tree": [], "concepts": [], "taught": {}, "concepts_in_nb": {},
        }
        _touch(tmp_path, "Serie/nb01.ipynb", "Serie/nb03.ipynb", "Ailleurs/nb02.ipynb")
        assert gpm.relocated_notebooks(series) == set()
        assert gpm.real_inventory(series, root=tmp_path) == {
            "Serie/nb01.ipynb", "Serie/nb03.ipynb", "Ailleurs/nb02.ipynb",
        }

    def test_carnet_deplace_absent_du_disque_n_entre_pas(self, tmp_path):
        """Un carnet declare mais inexistant n'est pas un carnet reel.

        La serie porte DEUX carnets dans `HOME` pour UN dans `SISTER` : sans
        majorite, l'egalite ne deplacerait personne, la garde `is_file()` ne
        serait jamais atteinte, et le temoin passerait avec ou sans elle. Avec
        la majorite, `nb07` est vraiment deplace -- et son absence du disque se
        voit.
        """
        series = _series_for_disk("z3", [
            (f"{self.HOME}/nb01.ipynb", "Z3-Linq2Z3/nb01"),
            (f"{self.HOME}/nb02.ipynb", "Z3-Linq2Z3/nb02"),
            (f"{self.SISTER}/nb07.ipynb", "Z3-Linq2Z3/nb07"),
        ])
        _touch(tmp_path, f"{self.HOME}/nb01.ipynb", f"{self.HOME}/nb02.ipynb")
        assert gpm.relocated_notebooks(series) == {f"{self.SISTER}/nb07.ipynb"}
        assert gpm.real_inventory(series, root=tmp_path) == {
            f"{self.HOME}/nb01.ipynb",
            f"{self.HOME}/nb02.ipynb",
        }

    def test_dossier_de_la_serie_absent_inventaire_vide(self, tmp_path):
        """Dossier introuvable : inventaire vide, la serie est « non mesuree »."""
        series = _series_for_disk("mini", [("Absent/nb01.ipynb", "Absent/nb01")])
        assert gpm.real_inventory(series, root=tmp_path) == set()


class TestDeriveNotionBridges:
    """Les ponts de NOTION : ce qui relie deux series sans etre un prerequis.

    Une citation croisee (notion de X citee dans un carnet que Y declare) et un
    alignement declare (`matches`) sont deux relations distinctes de l'arete de
    prerequis : elles ont chacune leur ligne dans la page, jamais fusionnees.
    """

    def test_citation_croisee_est_un_pont(self):
        search = _series_declaring(
            "search",
            [_cited("bfs", "Recherche en largeur (BFS)", [("Planners/nb03.ipynb", "cell-10")])],
            ["Search/nb01.ipynb"],
        )
        planners = _series_declaring("planners", [_concept("p1", [], [])], ["Planners/nb03.ipynb"])
        by_id, _by_path = _index([search, planners])
        bridges = gpm.derive_notion_bridges([search, planners], by_id)
        assert len(bridges) == 1
        pont = bridges[0]
        assert pont["kind"] == "citation"
        assert pont["from_key"] == "search"
        assert pont["to_key"] == "planners"
        assert pont["notion"] == "Recherche en largeur (BFS)"
        assert pont["notebook"] == "Planners/nb03.ipynb"
        assert pont["cell_id"] == "cell-10"

    def test_citation_dans_sa_propre_serie_nest_pas_un_pont(self):
        search = _series_declaring(
            "search",
            [_cited("bfs", "Recherche en largeur (BFS)", [("Search/nb01.ipynb", "cell-1")])],
            ["Search/nb01.ipynb"],
        )
        by_id, _by_path = _index([search])
        assert gpm.derive_notion_bridges([search], by_id) == []

    def test_alignement_declare_est_un_pont(self):
        planners = _series_declaring(
            "planners", [_cited("p-bfs", "Recherche en largeur (BFS)", [])], ["Planners/nb03.ipynb"]
        )
        search = _series_declaring(
            "search",
            [_cited("s-bfs", "BFS", [], matches=[{"concept": "p-bfs", "kind": "exact"}])],
            ["Search/nb01.ipynb"],
        )
        by_id, _by_path = _index([search, planners])
        alignements = [
            pont
            for pont in gpm.derive_notion_bridges([search, planners], by_id)
            if pont["kind"] == "alignement"
        ]
        assert len(alignements) == 1
        pont = alignements[0]
        assert pont["from_key"] == "search"
        assert pont["to_key"] == "planners"
        assert pont["target_notion"] == "Recherche en largeur (BFS)"
        assert pont["match_kind"] == "exact"

    def test_alignement_vers_id_inconnu_est_ignore(self):
        search = _series_declaring(
            "search",
            [_cited("s-bfs", "BFS", [], matches=[{"concept": "fantome", "kind": "exact"}])],
            ["Search/nb01.ipynb"],
        )
        by_id, _by_path = _index([search])
        assert gpm.derive_notion_bridges([search], by_id) == []

    def test_serie_identifiee_par_sa_cle_pas_par_son_nom(self):
        """Deux taxonomies nomment « SymbolicAI » : la CLE departage les series."""
        tweety = _series_declaring(
            "tweety", [_cited("t", "Notion T", [("SymbolicAI/sw/nb01.ipynb", "cell-1")])],
            ["SymbolicAI/tw/nb01.ipynb"], name="SymbolicAI",
        )
        semanticweb = _series_declaring(
            "semanticweb", [_concept("s1", [], [])],
            ["SymbolicAI/sw/nb01.ipynb"], name="SymbolicAI",
        )
        by_id, _by_path = _index([tweety, semanticweb])
        bridges = gpm.derive_notion_bridges([tweety, semanticweb], by_id)
        assert len(bridges) == 1
        assert bridges[0]["from_key"] == "tweety"
        assert bridges[0]["to_key"] == "semanticweb"
        display = gpm.series_display([tweety, semanticweb])
        assert display["tweety"] == "SymbolicAI (`tweety`)"
        assert display["semanticweb"] == "SymbolicAI (`semanticweb`)"


class TestGroupCitationBridges:
    """Une notion citee dans deux cellules du meme carnet fait UN pont."""

    @staticmethod
    def _pont(cell_id: str) -> dict:
        return {
            "kind": "citation",
            "notion": "Recherche en largeur (BFS)",
            "notion_id": "bfs",
            "from_key": "search",
            "from_name": "Search",
            "to_key": "planners",
            "to_name": "Planners",
            "notebook": "Planners/nb03.ipynb",
            "cell_id": cell_id,
        }

    def test_deux_cellules_d_un_meme_carnet_font_un_pont(self):
        rows = gpm.group_citation_bridges([self._pont("cell-10"), self._pont("cell-11")])
        assert len(rows) == 1
        assert rows[0]["cells"] == ["cell-10", "cell-11"]

    def test_cellule_repetee_ne_doublonne_pas(self):
        rows = gpm.group_citation_bridges([self._pont("cell-10"), self._pont("cell-10")])
        assert len(rows) == 1
        assert rows[0]["cells"] == ["cell-10"]

    def test_les_alignements_ne_sont_pas_des_ponts_de_citation(self):
        alignement = dict(self._pont(""))
        alignement["kind"] = "alignement"
        assert gpm.group_citation_bridges([alignement]) == []


class TestInterSeriesSection:
    """La section publiee : elle dit ce qui relie les series, ou elle dit rien."""

    @staticmethod
    def _taxonomie():
        search = _series_declaring(
            "search",
            [_cited("bfs", "Recherche en largeur (BFS)", [("Planners/nb03.ipynb", "cell-10")])],
            ["Search/nb01.ipynb"],
            name="Search",
        )
        planners = _series_declaring(
            "planners", [_concept("p1", [], [])], ["Planners/nb03.ipynb"], name="Planners"
        )
        return [search, planners]

    def test_la_section_publie_le_pont(self):
        series_list = self._taxonomie()
        by_id, _by_path = _index(series_list)
        bridges = gpm.derive_notion_bridges(series_list, by_id)
        section = gpm.inter_series_section(series_list, [], bridges, 0, 10)
        assert "### Notions qui relient les séries" in section
        assert "Recherche en largeur (BFS)" in section
        assert "Search" in section
        assert "Planners" in section
        assert "cell-10" in section
        # Le carnet se publie par son nom, relie a sa page de site.
        assert "[nb03.ipynb](../../Planners/nb03.html)" in section

    def test_la_section_dit_aucune_arete_sans_arete(self):
        series_list = self._taxonomie()
        section = gpm.inter_series_section(series_list, [], [], 0, 10)
        assert "Aucune : sur 10 référence(s)" in section
        assert "Aucune : aucune notion d'une série n'est citée" in section

    def test_les_deux_frontieres_sont_publiees_separement(self):
        series_list = self._taxonomie()
        section = gpm.inter_series_section(series_list, [], [], 0, 10)
        assert "### Arêtes de prérequis inter-séries" in section
        assert "### Notions qui relient les séries" in section


class TestInterSeriesSource:
    """La carte des liens : deux styles d'arete, aucune direction inventee, rien si vide."""

    @staticmethod
    def _taxonomie():
        search = _series_declaring(
            "search",
            [_cited("bfs", "Recherche en largeur (BFS)", [("Planners/nb03.ipynb", "cell-10")])],
            ["Search/nb01.ipynb"],
            name="Search",
        )
        planners = _series_declaring(
            "planners", [_concept("p1", [], [])], ["Planners/nb03.ipynb"], name="Planners"
        )
        return [search, planners]

    def test_aucun_lien_ne_dessine_rien(self):
        """Une section sans arete ne porte pas de diagramme vide (il se lirait casse)."""
        series_list = self._taxonomie()
        display = gpm.series_display(series_list)
        assert gpm.inter_series_source(series_list, [], [], display) == ""

    def test_un_pont_de_notion_dessine_un_trait_sans_fleche(self):
        series_list = self._taxonomie()
        by_id, _by_path = _index(series_list)
        bridges = gpm.derive_notion_bridges(series_list, by_id)
        source = gpm.inter_series_source(
            series_list, [], bridges, gpm.series_display(series_list)
        )
        assert source.startswith("flowchart ")
        assert "Recherche en largeur (BFS)" in source
        assert '---|"' in source
        # Un pont de notion ne porte pas de direction : ni fleche pleine, ni pointee.
        assert "-->" not in source
        assert "-.->" not in source

    def test_deux_ponts_reciproques_ne_font_qu_une_ligne(self):
        series_list = self._taxonomie()
        display = gpm.series_display(series_list)
        bridges = [
            {"kind": "alignement", "notion": "Prime de risque", "from_key": "planners", "to_key": "search"},
            {"kind": "alignement", "notion": "Prime de risque", "from_key": "search", "to_key": "planners"},
        ]
        source = gpm.inter_series_source(series_list, [], bridges, display)
        assert source.count('---|"') == 1

    def test_plusieurs_notions_sur_une_paire_donnent_un_compte(self):
        series_list = self._taxonomie()
        display = gpm.series_display(series_list)
        bridges = [
            {"kind": "alignement", "notion": notion, "from_key": "search", "to_key": "planners"}
            for notion in ("A", "B", "C")
        ]
        source = gpm.inter_series_source(series_list, [], bridges, display)
        assert '|"3 notions"|' in source
        assert '|"A"|' not in source

    def test_un_prerequis_inter_series_garde_sa_fleche(self):
        series_list = self._taxonomie()
        display = gpm.series_display(series_list)
        cross = [
            {
                "from": "Search/nb01.ipynb",
                "to": "Planners/nb03.ipynb",
                "concept": "Concept p1",
                "needed_by": "Concept search",
            }
        ]
        source = gpm.inter_series_source(series_list, cross, [], display)
        assert '-.->|"Concept p1"|' in source
        assert '---|"' not in source

    def test_une_parenthese_dans_l_etiquette_est_quotee(self):
        """Mesure du 2026-12-03 : une parenthese non quotee casse le parse mermaid."""
        series_list = self._taxonomie()
        display = gpm.series_display(series_list)
        bridges = [
            {
                "kind": "alignement",
                "notion": "Ordonnancement (Job-Shop)",
                "from_key": "search",
                "to_key": "planners",
            }
        ]
        source = gpm.inter_series_source(series_list, [], bridges, display)
        assert '|"Ordonnancement (Job-Shop)"|' in source

    def test_un_libelle_long_est_raccourci_sur_un_mot(self):
        """Deux libelles longs se chevauchaient au rendu : la carte les borne."""
        notions = ["Insatisfiabilité comme preuve d'impossibilité"]
        assert gpm._short(notions[0]) == "Insatisfiabilité comme preuve…"
        assert gpm._short("Court") == "Court"

    def test_une_notion_a_diese_est_neutralisee(self):
        """`#` ouvre une entite mermaid : l'etiquette le remplace au lieu de casser le rendu."""
        series_list = self._taxonomie()
        display = gpm.series_display(series_list)
        bridges = [
            {"kind": "citation", "notion": "LC#12 tri", "from_key": "search", "to_key": "planners"}
        ]
        source = gpm.inter_series_source(series_list, [], bridges, display)
        assert "LC♯12 tri" in source
        assert "LC#12" not in source


class TestCorpusActuel:
    """Le corpus commite : le critere d'acceptance de #27556, lu sur la donnee.

    Ce temoin relit les fichiers JSON de la taxonomie et RECOMPTE, sans passer
    par le generateur, les relations inter-series : une notion citee dans un
    carnet qu'une autre serie declare, et un alignement declare vers une notion
    d'une autre serie. Le compte du generateur doit egaler ce recomptage, et la
    page commisee doit montrer au moins un lien inter-series.

    Dependance d'etat assumee : quand la taxonomie gagne un pont, ce temoin
    change avec elle. C'est le but -- le critere se lit sur la donnee, jamais sur
    une promesse de code.
    """

    @staticmethod
    def _recompte() -> tuple[int, int]:
        """(citations croisees, alignements) relus dans les JSON bruts."""
        dossier = ROOT / "docs" / "curriculum" / "taxonomy"
        series_chargees: dict[str, dict] = {}
        declaring: dict[str, set[str]] = {}
        for path in sorted(dossier.glob("*.json")):
            if path.name == "schema.json":
                continue
            data = json.loads(path.read_text(encoding="utf-8"))
            if not data.get("concepts"):
                continue
            key = path.stem
            series_chargees[key] = data
            for nb in data.get("notebooks") or []:
                declaring.setdefault(nb.replace("\\", "/"), set()).add(key)
        proprietaire = {
            concept["id"]: key
            for key, data in series_chargees.items()
            for concept in data["concepts"]
            if concept.get("id")
        }
        citations = 0
        alignements = 0
        for key, data in series_chargees.items():
            for concept in data["concepts"]:
                if not concept.get("id"):
                    continue
                for citation in concept.get("citations") or []:
                    nb = (citation.get("notebook") or "").replace("\\", "/")
                    if not nb:
                        continue
                    citations += len([host for host in declaring.get(nb, set()) if host != key])
                for match in concept.get("matches") or []:
                    cible = proprietaire.get(match.get("concept"))
                    if cible is not None and cible != key:
                        alignements += 1
        return citations, alignements

    def test_le_compte_du_generateur_egale_le_recomptage_independant(self):
        series_list, by_id, _by_path = gpm.load_series()
        bridges = gpm.derive_notion_bridges(series_list, by_id)
        citations, alignements = self._recompte()
        assert len([p for p in bridges if p["kind"] == "citation"]) == citations
        assert len([p for p in bridges if p["kind"] == "alignement"]) == alignements

    def test_la_taxonomie_carry_au_moins_un_pont(self):
        citations, alignements = self._recompte()
        assert citations + alignements >= 1, (
            "aucune relation inter-series dans la taxonomie : le critere « liens vers "
            "les autres series » de #27556 n'a rien a publier"
        )

    def test_la_carte_publiee_montre_un_lien_inter_series(self):
        page = (ROOT / "docs" / "curriculum" / "prerequis.qmd").read_text(encoding="utf-8")
        morceaux = page.split("### Notions qui relient les séries", 1)
        assert len(morceaux) == 2, "la section des ponts de notion est absente de la page"
        corps = morceaux[1]
        assert "Aucune : aucune notion" not in corps
        lignes = [
            ligne
            for ligne in corps.splitlines()
            if ligne.startswith("|") and not ligne.startswith("|---")
        ]
        assert len(lignes) >= 2, "la table des ponts est vide : la page publie un en-tete seul"

