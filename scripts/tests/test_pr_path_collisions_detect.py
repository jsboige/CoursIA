#!/usr/bin/env python3
"""Tests de `scripts/pr_path_collisions_detect.py` (#26364, tranche T7).

Le module est la COUCHE DE DÉTECTION de l'organe
`scripts/check_pr_path_collisions.py` : il DÉCIDE, il ne LIT pas. Ces tests
sont donc hermétiques -- aucun réseau, aucun disque, aucune horloge : ils
s'exécutent hors ligne et doivent le rester.

Trois familles :
1. la DÉTECTION elle-même (tiers fort / faible / terminal, exclusions, cas
   nominaux, bords, entrées vides) ;
2. le RENDU (commentaire d'avertissement, note de résolution) et le PLAN
   (post / update / retract / none) ;
3. la PURETÉ, vérifiée sur l'ARBRE SYNTAXIQUE du module -- avec des TÉMOINS
   NÉGATIFS : un fragment impur doit être signalé, sinon le garde ne prouve
   rien (un garde qui ne mord jamais n'est pas un garde).
"""
from __future__ import annotations

import ast
import importlib.util
import sys
import unittest
from pathlib import Path

_MODULE = Path(__file__).resolve().parent.parent / "pr_path_collisions_detect.py"
_spec = importlib.util.spec_from_file_location("pr_path_collisions_detect", _MODULE)
assert _spec and _spec.loader, f"impossible de charger {_MODULE}"
detect = importlib.util.module_from_spec(_spec)
# Enregistré AVANT l'exécution : le décorateur @dataclass relit sys.modules.
sys.modules["pr_path_collisions_detect"] = detect
_spec.loader.exec_module(detect)

PrRow = detect.PrRow
PathCollision = detect.PathCollision
ScanResult = detect.ScanResult
PlannedAction = detect.PlannedAction
detect_path_collisions = detect.detect_path_collisions
collisions_for_pr = detect.collisions_for_pr
render_comment = detect.render_comment
render_resolution_comment = detect.render_resolution_comment
is_resolution_note = detect.is_resolution_note
plan_actions = detect.plan_actions
label_target_numbers = detect.label_target_numbers
terminal_overlap_ratio = detect.terminal_overlap_ratio
is_stacked = detect.is_stacked
_format_human_summary = detect._format_human_summary
TIER_STRONG = detect.TIER_STRONG
TIER_WEAK = detect.TIER_WEAK
TIER_TERMINAL = detect.TIER_TERMINAL
TERMINAL_MIN_OVERLAP_RATIO = detect.TERMINAL_MIN_OVERLAP_RATIO

# Les artefacts générés : ils ne portent aucun signal (#13615).
CATALOGUE_JSON = "COURSE_CATALOG.generated.json"
CATALOGUE_MD = "COURSE_CATALOG.generated.md"
# Le yaml de NIVEAU PAIRE du registre des jumeaux : recouvrement structurel.
# Le registre est mire en sous-dossiers par serie (#31742) : la fixture suit.
PAIRE_JUMEAU = (
    "scripts/notebook_tools/twin_pairs.d/GameTheory/"
    "gametheory-11-bayesiangames.yaml"
)
# Le JOURNAL par entrée, un niveau plus bas : c'est du SIGNAL (#23515/#23520).
JOURNAL_ENTREE = (
    "scripts/notebook_tools/twin_pairs.d/GameTheory/"
    "gametheory-11-bayesiangames/0020-2026-10-29-myia-po-2023-CoursIA-2.yaml"
)


def _pr(number: int, paths: list[str], title: str = "", body: str = "",
        base_ref: str = "", head_ref: str = "", state: str = "open",
        merged_at: str = "") -> PrRow:
    return PrRow(number=number, title=title, paths=tuple(paths), body=body,
                 base_ref=base_ref, head_ref=head_ref, state=state,
                 merged_at=merged_at)


class TestDetectPathCollisions(unittest.TestCase):
    """Le regroupement par chemin et le verdict de tier."""

    def test_pool_vide_ne_rend_rien(self):
        resultat = detect_path_collisions([])
        self.assertEqual(resultat.total_prs_scanned, 0)
        self.assertEqual(resultat.n_collisions, 0)
        self.assertEqual(resultat.colliding_prs, [])
        self.assertEqual(resultat.distinct_paths, 0)

    def test_pr_unique_ne_rend_rien(self):
        resultat = detect_path_collisions([_pr(1, ["seul.ipynb"])])
        self.assertEqual(resultat.total_prs_scanned, 1)
        self.assertEqual(resultat.n_collisions, 0)

    def test_pr_sans_chemin_ne_compte_aucun_chemin(self):
        resultat = detect_path_collisions([_pr(1, [])])
        self.assertEqual(resultat.distinct_paths, 0)
        self.assertEqual(resultat.n_collisions, 0)

    def test_deux_prs_un_chemin_partage_donnent_une_paire(self):
        resultat = detect_path_collisions([
            _pr(1, ["n/x.ipynb"]), _pr(2, ["n/x.ipynb"]),
        ])
        self.assertEqual(resultat.n_collisions, 1)
        collision = resultat.collisions[0]
        self.assertEqual((collision.a_number, collision.b_number), (1, 2))
        self.assertEqual(collision.shared_paths, ("n/x.ipynb",))

    def test_issue_commune_dans_le_titre_donne_le_tier_fort(self):
        resultat = detect_path_collisions([
            _pr(1, ["n/x.ipynb"], title="feat(#500): a"),
            _pr(2, ["n/x.ipynb"], title="fix(#500): b"),
        ])
        self.assertEqual(resultat.collisions[0].tier, TIER_STRONG)
        self.assertEqual(resultat.collisions[0].common_issues, (500,))

    def test_issue_commune_dans_le_corps_donne_le_tier_fort(self):
        resultat = detect_path_collisions([
            _pr(1, ["n/x.ipynb"], title="feat: a", body="Closes #12373"),
            _pr(2, ["n/x.ipynb"], title="fix: b", body="See #12373 pour le contexte."),
        ])
        self.assertEqual(resultat.collisions[0].tier, TIER_STRONG)
        self.assertIn(12373, resultat.collisions[0].common_issues)

    def test_issues_disjointes_donnent_le_tier_faible(self):
        resultat = detect_path_collisions([
            _pr(1, ["README.md"], title="docs(#100): intro"),
            _pr(2, ["README.md"], title="docs(#200): liens"),
        ])
        self.assertEqual(resultat.collisions[0].tier, TIER_WEAK)
        self.assertEqual(resultat.collisions[0].common_issues, ())

    def test_trois_prs_un_chemin_donnent_trois_paires(self):
        resultat = detect_path_collisions([
            _pr(1, ["n/x.ipynb"]), _pr(2, ["n/x.ipynb"]), _pr(3, ["n/x.ipynb"]),
        ])
        self.assertEqual(resultat.n_collisions, 3)
        self.assertEqual(resultat.colliding_prs, [1, 2, 3])

    def test_le_resultat_est_deterministe(self):
        pool = [
            _pr(1, ["n/x.ipynb"], title="feat(#7): a"),
            _pr(2, ["n/x.ipynb"], title="fix(#7): b"),
            _pr(3, ["n/y.ipynb"]),
        ]
        self.assertEqual(
            detect_path_collisions(pool).as_dict(),
            detect_path_collisions(list(reversed(pool))).as_dict(),
        )

    def test_les_paires_sont_triees_et_les_chemins_aussi(self):
        resultat = detect_path_collisions([
            _pr(3, ["b.md", "a.md"]), _pr(1, ["b.md", "a.md"]), _pr(2, ["a.md"]),
        ])
        self.assertEqual(
            [(c.a_number, c.b_number) for c in resultat.collisions],
            [(1, 2), (1, 3), (2, 3)],
        )
        par_paire = {
            (c.a_number, c.b_number): c.shared_paths for c in resultat.collisions
        }
        self.assertEqual(par_paire[(1, 2)], ("a.md",))
        self.assertEqual(par_paire[(1, 3)], ("a.md", "b.md"))

    def test_les_issues_communes_sont_triees_et_sans_doublon(self):
        resultat = detect_path_collisions([
            _pr(1, ["n/x.ipynb"], title="feat(#9,#3): a"),
            _pr(2, ["n/x.ipynb"], title="fix(#3,#9,#3): b"),
        ])
        self.assertEqual(resultat.collisions[0].common_issues, (3, 9))

    def test_le_compte_des_prs_fusionnees_est_tenu(self):
        resultat = detect_path_collisions([
            _pr(1, ["n/x.ipynb"]),
            _pr(2, ["n/y.ipynb"], state="merged"),
        ])
        self.assertEqual(resultat.total_prs_scanned, 2)
        self.assertEqual(resultat.merged_prs_scanned, 1)

    def test_none_leve_une_erreur_explicite(self):
        with self.assertRaises(TypeError):
            detect_path_collisions(None)


class TestExclusions(unittest.TestCase):
    """Les quatre exclusions : empilement, artefacts, fusion, recouvrement."""

    def test_les_prs_empilees_sont_exclues(self):
        resultat = detect_path_collisions([
            _pr(10, ["s/x.md"], base_ref="main", head_ref="feature/s1"),
            _pr(11, ["s/x.md"], base_ref="feature/s1", head_ref="feature/s2"),
        ])
        self.assertEqual(resultat.n_collisions, 0)
        self.assertIn((10, 11), resultat.stacked_pairs_excluded)

    def test_des_refs_vides_n_empilent_rien(self):
        resultat = detect_path_collisions([
            _pr(10, ["s/x.md"]), _pr(11, ["s/x.md"]),
        ])
        self.assertEqual(resultat.n_collisions, 1)
        self.assertEqual(resultat.stacked_pairs_excluded, [])

    def test_les_artefacts_generes_sont_exclus(self):
        resultat = detect_path_collisions([
            _pr(1, [CATALOGUE_JSON, CATALOGUE_MD]),
            _pr(2, [CATALOGUE_JSON]),
        ])
        self.assertEqual(resultat.n_collisions, 0)
        self.assertEqual(resultat.distinct_paths, 0)

    def test_le_yaml_de_paire_du_registre_est_exclu(self):
        resultat = detect_path_collisions([
            _pr(1, [PAIRE_JUMEAU]), _pr(2, [PAIRE_JUMEAU]),
        ])
        self.assertEqual(resultat.n_collisions, 0)

    def test_le_fichier_de_journal_par_entree_est_signale(self):
        # #23515/#23520 : l'exclusion blanket du twin_pairs.d/ rendait
        # l'organe aveugle a la remediation de doublon.
        resultat = detect_path_collisions([
            _pr(1, [JOURNAL_ENTREE]), _pr(2, [JOURNAL_ENTREE]),
        ])
        self.assertEqual(resultat.n_collisions, 1)
        self.assertEqual(resultat.collisions[0].shared_paths, (JOURNAL_ENTREE,))

    def test_les_deux_cotes_fusionnes_sont_exclus(self):
        resultat = detect_path_collisions([
            _pr(1, ["g/x.md"], state="merged"),
            _pr(2, ["g/x.md"], state="merged"),
        ])
        self.assertEqual(resultat.n_collisions, 0)
        self.assertIn((1, 2), resultat.merged_pairs_excluded)

    def test_un_cote_fusionne_sous_le_seuil_est_exclu(self):
        # Un PR de 12 fichiers qui ne partage qu'un .gitignore avec une PR
        # fusionnee d'un fichier : bruit, pas double livraison.
        resultat = detect_path_collisions([
            _pr(1, [".gitignore"] + [f"gros/{i}.py" for i in range(11)]),
            _pr(2, [".gitignore"], state="merged"),
        ])
        self.assertEqual(resultat.n_collisions, 0)
        self.assertIn((1, 2), resultat.merged_low_overlap_excluded)

    def test_les_chemins_exclus_n_entrent_pas_dans_le_compte(self):
        resultat = detect_path_collisions([
            _pr(1, [CATALOGUE_JSON]), _pr(2, ["n/x.ipynb"]),
        ])
        self.assertEqual(resultat.distinct_paths, 1)


class TestVerdictTerminal(unittest.TestCase):
    """Le verdict terminal (#15578) et sa mesure."""

    def test_un_cote_fusionne_au_dessus_du_seuil_donne_le_tier_terminal(self):
        resultat = detect_path_collisions([
            _pr(1, ["a.md", "b.md"]), _pr(2, ["a.md", "b.md"], state="merged"),
        ])
        self.assertEqual(resultat.collisions[0].tier, TIER_TERMINAL)

    def test_le_cote_fusionne_est_nomme(self):
        resultat = detect_path_collisions([
            _pr(1, ["a.md"]), _pr(2, ["a.md"], state="merged"),
        ])
        self.assertEqual(resultat.collisions[0].merged_side, 2)

    def test_le_recouvrement_est_mesure(self):
        resultat = detect_path_collisions([
            _pr(1, ["a.md", "b.md"]),
            _pr(2, ["a.md", "b.md", "c.md"], state="merged"),
        ])
        # Le MIN des deux cotes : 2/2 d'un cote, 2/3 de l'autre.
        self.assertAlmostEqual(resultat.collisions[0].overlap_ratio, 2 / 3)

    def test_le_recouvrement_prend_le_minimum_des_deux_cotes(self):
        # 1 partage sur 2 de chaque cote : 0,5, exactement le seuil.
        resultat = detect_path_collisions([
            _pr(1, ["a.md", "b.md"]),
            _pr(2, ["a.md", "c.md"], state="merged"),
        ])
        self.assertAlmostEqual(resultat.collisions[0].overlap_ratio, 0.5)
        self.assertEqual(resultat.collisions[0].tier, TIER_TERMINAL)

    def test_un_recouvrement_sous_le_seuil_fait_disparaitre_la_paire(self):
        # 1 partage sur 2 d'un cote et sur 3 de l'autre : le MIN vaut 1/3,
        # sous le seuil -- la paire SORT, elle n'est pas rapportee faible.
        resultat = detect_path_collisions([
            _pr(1, ["a.md", "b.md"]),
            _pr(2, ["a.md", "c.md", "d.md"], state="merged"),
        ])
        self.assertEqual(resultat.n_collisions, 0)
        self.assertIn((1, 2), resultat.merged_low_overlap_excluded)

    def test_une_paire_ouverte_garde_son_tier(self):
        resultat = detect_path_collisions([
            _pr(1, ["n/x.ipynb"], title="feat(#500): a"),
            _pr(2, ["n/x.ipynb"], title="fix(#500): b"),
            _pr(3, ["g/z.md"], state="merged"),
        ])
        self.assertEqual(resultat.collisions[0].tier, TIER_STRONG)
        self.assertEqual(resultat.n_collisions, 1)

    def test_actionnable_ne_garde_que_fort_et_terminal(self):
        resultat = detect_path_collisions([
            _pr(1, ["n/x.ipynb"], title="feat(#500): a"),
            _pr(2, ["n/x.ipynb"], title="fix(#500): b"),
            _pr(3, ["README.md"]),
            _pr(4, ["README.md"]),
            _pr(5, ["t.md"]),
            _pr(6, ["t.md"], state="merged"),
        ])
        tiers = sorted(c.tier for c in resultat.actionable_collisions())
        self.assertEqual(tiers, [TIER_STRONG, TIER_TERMINAL])

    def test_terminal_sur_un_recouvrement_parfait_sans_issue_commune(self):
        # #15454/#15502 : recouvrement parfait, issues disjointes.
        resultat = detect_path_collisions([
            _pr(1, ["p/README.md"], title="docs(#14871): segmenter"),
            _pr(2, ["p/README.md"], title="fix(#15022): couleur", state="merged"),
        ])
        collision = resultat.collisions[0]
        self.assertEqual(collision.tier, TIER_TERMINAL)
        self.assertEqual(collision.overlap_ratio, 1.0)
        self.assertEqual(collision.common_issues, ())


class TestRenduDuCommentaire(unittest.TestCase):
    """Le corps du commentaire d'avertissement."""

    def test_un_commentaire_sans_collision_est_encadre(self):
        corps = render_comment(7, "titre", [])
        self.assertTrue(corps.startswith(detect.COMMENT_MARKER_START))
        self.assertTrue(corps.endswith(detect.COMMENT_MARKER_END))

    def test_le_tier_fort_est_rendu_en_fort(self):
        collision = PathCollision(1, 2, ("n/x.ipynb",), tier=TIER_STRONG)
        self.assertIn("**fort**", render_comment(1, "t", [collision]))

    def test_le_tier_faible_est_rendu_en_faible(self):
        collision = PathCollision(1, 2, ("n/x.ipynb",), tier=TIER_WEAK)
        self.assertIn("**faible**", render_comment(1, "t", [collision]))

    def test_le_tier_terminal_nomme_le_cote_fusionne_et_le_recouvrement(self):
        collision = PathCollision(2, 3, ("n/x.ipynb",), tier=TIER_TERMINAL,
                                  merged_side=3, overlap_ratio=0.83)
        corps = render_comment(2, "t", [collision])
        self.assertIn("**terminal**", corps)
        self.assertIn("**#3** est deja sur", corps)
        self.assertIn("83%", corps)

    def test_les_issues_communes_sont_annoncees(self):
        collision = PathCollision(1, 2, ("n/x.ipynb",), tier=TIER_STRONG,
                                  common_issues=(500,))
        self.assertIn("(issues communes : #500)", render_comment(1, "t", [collision]))

    def test_le_terminal_ajoute_la_note_sur_les_chemins(self):
        collision = PathCollision(2, 3, ("n/x.ipynb",), tier=TIER_TERMINAL,
                                  merged_side=3, overlap_ratio=1.0)
        corps = render_comment(2, "t", [collision])
        self.assertIn("ne compare pas le contenu des deux livraisons", corps)
        self.assertIn("ne conclut PAS a une redondance", corps)

    def test_un_titre_vide_devient_un_point_d_interrogation(self):
        self.assertIn("(`?`)", render_comment(1, "", []))

    def test_les_collisions_sont_triees_par_autre_numero(self):
        collisions = [
            PathCollision(1, 9, ("z.md",), tier=TIER_WEAK),
            PathCollision(1, 4, ("a.md",), tier=TIER_WEAK),
        ]
        corps = render_comment(1, "t", collisions)
        self.assertLess(corps.index("#4"), corps.index("#9"))

    def test_le_rendu_est_deterministe(self):
        collisions = [PathCollision(1, 2, ("n/x.ipynb",), tier=TIER_STRONG,
                                    common_issues=(500,))]
        self.assertEqual(render_comment(1, "t", collisions),
                         render_comment(1, "t", collisions))


class TestPlanActions(unittest.TestCase):
    """Le plan post/update/retract/none sur l'union (#13489)."""

    def _collision(self):
        return [PathCollision(1, 2, ("n/x.ipynb",), tier=TIER_STRONG)]

    def test_une_pr_en_collision_sans_marqueur_donne_post(self):
        plans = plan_actions([1], self._collision(), {1: "t"}, {}, "2026-01-01T00:00Z")
        self.assertEqual(len(plans), 1)
        self.assertEqual(plans[0].verb, "post")
        self.assertIsNone(plans[0].comment_id)

    def test_un_marqueur_identique_donne_none(self):
        desired = render_comment(1, "t", self._collision())
        plans = plan_actions([1], self._collision(), {1: "t"},
                              {1: ("42", desired)}, "2026-01-01T00:00Z")
        self.assertEqual(plans[0].verb, "none")
        self.assertEqual(plans[0].comment_id, "42")

    def test_un_marqueur_different_donne_update(self):
        plans = plan_actions([1], self._collision(), {1: "t"},
                              {1: ("42", "corps perime")}, "2026-01-01T00:00Z")
        self.assertEqual(plans[0].verb, "update")
        self.assertEqual(plans[0].comment_id, "42")

    def test_une_note_de_resolution_retournee_donne_update(self):
        note = render_resolution_comment(1, "2026-01-01T00:00Z")
        plans = plan_actions([1], self._collision(), {1: "t"},
                              {1: ("42", note)}, "2026-01-01T00:00Z")
        self.assertEqual(plans[0].verb, "update")

    def test_une_pr_hors_collision_avec_marqueur_vif_donne_retract(self):
        plans = plan_actions([], [], {}, {1: ("42", "corps vif")},
                             "2026-01-01T00:00Z")
        self.assertEqual(plans[0].verb, "retract")
        self.assertEqual(plans[0].comment_id, "42")

    def test_une_pr_hors_collision_avec_note_de_resolution_donne_none(self):
        note = render_resolution_comment(1, "2026-01-01T00:00Z")
        plans = plan_actions([], [], {}, {1: ("42", note)},
                             "2026-01-01T00:00Z")
        self.assertEqual(plans[0].verb, "none")

    def test_une_pr_hors_collision_sans_marqueur_est_absente_du_plan(self):
        plans = plan_actions([], [], {}, {1: None}, "2026-01-01T00:00Z")
        self.assertEqual(plans, [])

    def test_le_plan_couvre_les_porteuses_de_marqueur_hors_collision(self):
        # L'union est le correctif structurel de #13489 : une PR resolue
        # reste planifiable (retrait) même si elle ne collisionne plus.
        plans = plan_actions([], [], {}, {8: ("42", "corps vif")},
                             "2026-01-01T00:00Z")
        self.assertEqual([p.number for p in plans], [8])

    def test_la_date_de_resolution_apparait_dans_le_corps_du_retrait(self):
        plans = plan_actions([], [], {}, {8: ("42", "corps vif")},
                             "2026-02-03T04:05Z")
        self.assertIn("2026-02-03T04:05Z", plans[0].body)

    def test_un_plan_vide_nee_dit_rien(self):
        self.assertEqual(plan_actions([], [], {}, {}, "2026-01-01T00:00Z"), [])


class TestResumeHumain(unittest.TestCase):
    """Le résumé humain."""

    def test_le_resume_d_un_resultat_vide(self):
        resume = _format_human_summary(ScanResult())
        self.assertIn("scanned=0", resume)
        self.assertIn("collisions=0", resume)
        self.assertEqual(len(resume.splitlines()), 1)

    def test_le_resume_annonce_les_tiers(self):
        resultat = detect_path_collisions([
            _pr(1, ["n/x.ipynb"], title="feat(#500): a"),
            _pr(2, ["n/x.ipynb"], title="fix(#500): b"),
            _pr(3, ["README.md"]),
            _pr(4, ["README.md"]),
        ])
        resume = _format_human_summary(resultat)
        self.assertIn("strong=1", resume)
        self.assertIn("weak=1", resume)

    def test_le_resume_annonce_les_issues_communes(self):
        resultat = detect_path_collisions([
            _pr(1, ["n/x.ipynb"], title="feat(#500): a"),
            _pr(2, ["n/x.ipynb"], title="fix(#500): b"),
        ])
        self.assertIn("issues=#500", _format_human_summary(resultat))

    def test_le_resume_plafonne_les_collisions_a_vingt(self):
        # 21 PRs sur un même chemin : 210 paires, le résumé en montre 20.
        pool = [_pr(i, ["n/x.ipynb"]) for i in range(21)]
        resume = _format_human_summary(detect_path_collisions(pool))
        self.assertIn("... and 190 more (see JSON)", resume)

    def test_le_resume_annonce_les_exclusions(self):
        resultat = detect_path_collisions([
            _pr(1, ["s/x.md"], base_ref="main", head_ref="feature/s1"),
            _pr(2, ["s/x.md"], base_ref="feature/s1", head_ref="feature/s2"),
            _pr(3, [".gitignore"] + [f"gros/{i}.py" for i in range(11)]),
            _pr(4, [".gitignore"], state="merged"),
        ])
        resume = _format_human_summary(resultat)
        self.assertIn("stacked excluded: #1/#2", resume)
        self.assertIn("merged-side low-overlap excluded", resume)


class TestAides(unittest.TestCase):
    """Les aides : recouvrement, empilement, cibles du libellé, fixtures."""

    def test_un_recouvrement_a_denominateur_vide_vaut_zero(self):
        a = _pr(1, [])
        b = _pr(2, ["n/x.ipynb"])
        self.assertEqual(terminal_overlap_ratio(["n/x.ipynb"], a, b), 0.0)
        self.assertEqual(terminal_overlap_ratio([], a, a), 0.0)

    def test_le_recouvrement_prend_le_minimum_des_deux_cotes(self):
        a = _pr(1, ["a.md", "b.md"])
        b = _pr(2, ["a.md", "c.md"])
        self.assertAlmostEqual(terminal_overlap_ratio(["a.md"], a, b), 0.5)

    def test_les_collisions_dune_pr_sont_filtrees(self):
        collisions = [
            PathCollision(1, 2, ("a.md",)),
            PathCollision(3, 4, ("b.md",)),
        ]
        self.assertEqual(len(collisions_for_pr(1, collisions)), 1)
        self.assertEqual(collisions_for_pr(9, collisions), [])

    def test_les_cibles_du_libelle_sont_triees_et_sans_doublon(self):
        collisions = [
            PathCollision(5, 2, ("a.md",), tier=TIER_STRONG),
            PathCollision(2, 9, ("b.md",), tier=TIER_STRONG),
        ]
        self.assertEqual(label_target_numbers(collisions), [2, 5, 9])
        self.assertEqual(label_target_numbers([]), [])

    def test_la_note_de_resolution_est_reconnue(self):
        note = render_resolution_comment(1, "2026-01-01T00:00Z")
        self.assertTrue(is_resolution_note(note))
        self.assertFalse(is_resolution_note(render_comment(1, "t", [])))
        self.assertFalse(is_resolution_note(None))
        self.assertFalse(is_resolution_note(""))

    def test_les_issues_citees_viennent_du_titre_et_du_corps(self):
        row = _pr(1, [], title="feat(#12): x", body="Part of #34")
        self.assertEqual(row.cited_issues(), {12, 34})

    def test_la_construction_depuis_le_dictionnaire_gh(self):
        row = PrRow.from_gh_dict({
            "number": 7,
            "title": "  titre  ",
            "body": "corps",
            "baseRefName": "main",
            "headRefName": "feature/x",
            "state": "MERGED",
            "mergedAt": "2026-09-11T08:37:34Z",
            "isCrossRepository": True,
            "files": [{"path": " a\\b.ipynb "}, {"path": "  "}, {}],
        })
        self.assertEqual(row.number, 7)
        self.assertEqual(row.title, "titre")
        self.assertEqual(row.paths, ("a/b.ipynb",))
        self.assertTrue(row.is_merged)
        self.assertTrue(row.is_fork)

    def test_un_numero_hors_paire_leve_une_erreur(self):
        with self.assertRaises(ValueError):
            PathCollision(1, 2, ("a.md",)).other(9)


# ---------------------------------------------------------------------------
# PURETÉ : l'arbre syntaxique du module, et ses témoins négatifs
# ---------------------------------------------------------------------------

# Les seuls modules que la couche de décision a le droit d'importer. Tout le
# reste est un effet : réseau, disque, horloge, processus, aléatoire.
IMPORTS_AUTORISES = {
    "__future__", "re", "dataclasses", "typing", "collections", "itertools",
    "functools", "math", "enum", "abc", "types", "copy", "string",
    "unicodedata", "statistics", "decimal", "fractions", "operator",
    "textwrap",
}

# Les appels qui produisent un effet observable.
APPELS_INTERDITS = {
    "open", "print", "exec", "eval", "input", "__import__", "compile",
    "breakpoint", "exit", "quit",
}

# Les méthodes qui produisent un effet observable : lecture de fichier,
# écriture, appel réseau, lecture d'horloge, tirage aléatoire.
METHODES_INTERDITES = {
    "read_text", "write_text", "read_bytes", "write_bytes", "mkdir", "rmdir",
    "unlink", "open", "read", "write", "readlines", "writelines", "urlopen",
    "run", "check_output", "check_call", "Popen", "call", "system", "now",
    "utcnow", "today", "sleep", "monotonic", "time", "localtime", "gmtime",
    "uuid4", "random", "randint", "environ", "exit", "getcwd", "listdir",
}


def _violations(source: str) -> list[str]:
    """Les impuretés de `source`, lues dans son ARBRE SYNTAXIQUE.

    Analyse statique, pas d'execution : le module fautif n'a pas besoin de
    tourner pour etre signale.
    """
    trouvees: list[str] = []
    arbre = ast.parse(source)
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                if alias.name.split(".")[0] not in IMPORTS_AUTORISES:
                    trouvees.append(f"import interdit : {alias.name}")
        elif isinstance(noeud, ast.ImportFrom):
            module = noeud.module or ""
            if module.split(".")[0] not in IMPORTS_AUTORISES:
                trouvees.append(f"import interdit : from {module} import ...")
        elif isinstance(noeud, ast.Call):
            func = noeud.func
            if isinstance(func, ast.Name) and func.id in APPELS_INTERDITS:
                trouvees.append(f"appel interdit : {func.id}()")
            elif isinstance(func, ast.Attribute) and func.attr in METHODES_INTERDITES:
                trouvees.append(f"effet interdit : .{func.attr}()")
        elif isinstance(noeud, ast.Raise):
            exc = noeud.exc
            if isinstance(exc, ast.Name) and exc.id == "SystemExit":
                trouvees.append("code de sortie : SystemExit")
            elif (isinstance(exc, ast.Call) and isinstance(exc.func, ast.Name)
                    and exc.func.id == "SystemExit"):
                trouvees.append("code de sortie : SystemExit()")
    return trouvees


class TestPureteDuModule(unittest.TestCase):
    """Le module ne parle a PERSONNE : ni disque, ni reseau, ni horloge."""

    def test_le_module_ne_signale_aucune_impurete(self):
        source = _MODULE.read_text(encoding="utf-8")
        self.assertEqual(_violations(source), [])

    def test_le_module_n_importe_que_des_modules_purs(self):
        arbre = ast.parse(_MODULE.read_text(encoding="utf-8"))
        importes = set()
        for noeud in ast.walk(arbre):
            if isinstance(noeud, ast.Import):
                importes.update(a.name.split(".")[0] for a in noeud.names)
            elif isinstance(noeud, ast.ImportFrom):
                importes.add((noeud.module or "").split(".")[0])
        self.assertTrue(importes <= IMPORTS_AUTORISES, importes)

    def test_temoin_negatif_un_import_reseau_est_signale(self):
        violations = _violations("import subprocess\nsubprocess.run(['ls'])\n")
        self.assertTrue(violations)
        self.assertIn("import interdit : subprocess", violations)

    def test_temoin_negatif_une_ecriture_de_fichier_est_signalee(self):
        violations = _violations("with open('/tmp/x', 'w') as f:\n    f.write('x')\n")
        self.assertTrue(violations)
        self.assertIn("appel interdit : open()", violations)

    def test_temoin_negatif_une_lecture_de_fichier_est_signalee(self):
        violations = _violations("from pathlib import Path\nPath('x').read_text()\n")
        self.assertTrue(violations)

    def test_temoin_negatif_une_lecture_d_horloge_est_signalee(self):
        violations = _violations("from datetime import datetime\ndatetime.now()\n")
        self.assertTrue(violations)
        self.assertIn("effet interdit : .now()", violations)

    def test_temoin_negatif_un_code_de_sortie_est_signale(self):
        violations = _violations("import sys\nsys.exit(1)\n")
        self.assertTrue(violations)
        self.assertIn("effet interdit : .exit()", violations)

    def test_temoin_negatif_une_ecriture_sortie_est_signalee(self):
        violations = _violations("print('x')\n")
        self.assertTrue(violations)
        self.assertIn("appel interdit : print()", violations)

    def test_temoin_negatif_un_tirage_aleatoire_est_signale(self):
        violations = _violations("import random\nrandom.random()\n")
        self.assertTrue(violations)

    def test_un_fragment_pur_n_est_pas_signale(self):
        # Le témoin du témoin : sans ce contrôle, un garde qui signale
        # TOUT passerait aussi bien qu'un garde qui ne signale RIEN.
        self.assertEqual(_violations("def f(x):\n    return x + 1\n"), [])
        self.assertEqual(
            _violations("from dataclasses import dataclass\n"
                        "@dataclass\nclass A:\n    x: int = 0\n"),
            [])


if __name__ == "__main__":  # pragma: no cover
    unittest.main()
