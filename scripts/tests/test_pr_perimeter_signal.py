#!/usr/bin/env python3
"""La couche de DECISION du canal, testee sur des fixtures enregistrees.

#26364 (tranche T7) : `scripts/check_pr_perimeter.py` lisait la decision
-- le BLOQUANT ou le SIGNAL de chaque probleme, le reglement de la
non-mesure (#14292), le code de sortie et la forme du rapport -- dans sa
fonction `main`, melangee aux lectures reseau et aux impressions. Cette
decision est desormais dans `scripts/ci/pr_perimeter_signal.py` : des
fonctions pures, sans reseau ni disque ni horloge ni journal, dont voici
les witnesses.

Les fixtures sont ENREGISTREES, pas inventees : les corps sont ceux du
corpus mesure (le fondateur #11227, les formes #11712, #11985, #11678,
#11268-3) et les listes de fichiers sont celles des PRs concernees.

Ce que ces tests prouvent :
  * le CANAL de chaque probleme est celui d'avant l'extraction (#11648,
    #11712, #11985) ;
  * la NON-MESURE (#14292) regl classed les problemes en signal sans
    perdre la detection ;
  * le CODE DE SORTIE et la FORME du rapport sont inchanges ;
  * l'ORGANE rend exactement ce que rend le module ;
  * le module ne parle a PERSONNE : ni reseau, ni disque, ni horloge, ni
    journal -- verifie sur son ARBRE SYNTAXTIQUE.

Run: python -m pytest scripts/tests/test_pr_perimeter_signal.py
"""
from __future__ import annotations

import ast
import inspect
import sys
from dataclasses import dataclass
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts"))
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))

import check_pr_perimeter as cpp  # noqa: E402
import pr_perimeter_signal as pps  # noqa: E402

MODULE = REPO_ROOT / "scripts" / "ci" / "pr_perimeter_signal.py"


# --- fixtures ENREGISTREES --------------------------------------------------

# La PR #11227 -- le fondateur du garde : trois fichiers, dont un workflow.
FILES_11227 = [
    {"path": ".github/workflows/lean-knot.yml", "additions": 18, "deletions": 10},
    {"path": "MyIA.AI.Notebooks/SymbolicAI/Lean/knot_lean/Knots/Invariant.lean"},
    {"path": "MyIA.AI.Notebooks/SymbolicAI/Lean/knot_lean/Knots/Invariant_en.lean"},
]

DEUX_FICHIERS = [{"path": "a.py"}, {"path": "b.py"}]

# Le body du fondateur #11227.
BODY_FONDATEUR = """## Perimetre

Perimetre : 3 fichiers uniquement : Invariant.lean, Invariant_en.lean,
lean-knot.yml.
"""

# #11985 regle 1 : le body declare le compte effectif AILLEURS.
BODY_DECLARE_PUIS_COMPTE = """## Perimetre

Perimetre : 3 fichiers.

Cette PR ajoute 7 fichiers de documentation.
"""

# #11712 : un compte INCIDENTAL (une portee de scan).
BODY_INCIDENTEL = """## Perimetre

Perimetre : 3 fichiers.

Le scan a porte sur 73 fichiers du depot.
"""

# #11678 / #11723 : une fence markdown ouverte et jamais fermee.
BODY_FENCE_ORPHELINE = """## Perimetre

Perimetre : 3 fichiers.

```python
print("une transcription, pas une revendication")
"""

MESSAGE_MISMATCH = (
    "l'assertion pretend 5 fichier(s), la liste effective en compte 3 : "
    ".github/workflows/lean-knot.yml, "
    "MyIA.AI.Notebooks/SymbolicAI/Lean/knot_lean/Knots/Invariant.lean, "
    "MyIA.AI.Notebooks/SymbolicAI/Lean/knot_lean/Knots/Invariant_en.lean"
)


@dataclass
class Candidat:
    """Un candidat de test -- la forme que la couche de decision attend.

    Le module ne connait pas la classe du candidat de l'organe : il lit
    quatre faits. Ce doublure prouve que le contrat tient (cf. le test
    d'integration avec les vrais candidats plus bas).
    """

    kind: str = "PR body"
    author: str = "auteur-pr"
    source: str = "body"
    blocking: bool = True
    body_declares_effective_count: bool = False


@dataclass
class Mouvement:
    """Un mouvement de baseline -- la forme que la couche de decision attend."""

    key: str = "sorry-baseline"
    old: int | None = 16
    new: int | None = 18
    direction: str = "LOOSEN"


@dataclass
class Charriage:
    """Le note de charriage (#13637) -- la forme que la decision attend."""

    charries: list = None

    def __post_init__(self):
        if self.charries is None:
            self.charries = []


def _decision(**kwargs):
    """La decision par defaut : un perimetre mesurable, aucun mouvement."""
    defauts = {
        "detected_problems": [],
        "findings": [],
        "moves": [],
        "files": DEUX_FICHIERS,
        "carried": None,
        "candidates": [],
        "orphan_opener": None,
        "justified": False,
        "scan_thread": False,
    }
    defauts.update(kwargs)
    return pps.decide_verdict(**defauts)


# --- le canal de chaque probleme (#11648, #11712, #11985) -------------------


def test_un_candidat_bloquant_du_body_bloque():
    """#11648 : le corps de la PR est la surface que l'auteur peut corriger."""
    verdict = _decision(
        findings=[(Candidat(), [MESSAGE_MISMATCH])],
    )
    assert verdict.blocking == ["[PR body / auteur-pr] " + MESSAGE_MISMATCH]
    assert verdict.signals == []
    assert verdict.exit_code == 1


def test_un_candidat_du_fil_de_revue_signale_sans_bloquer():
    """#11648-b2 : une revue d'un tiers n'est pas editable par l'auteur."""
    verdict = _decision(
        findings=[(
            Candidat(kind="review (APPROVED)", author="bot-ci", source="thread",
                     blocking=False),
            [MESSAGE_MISMATCH],
        )],
    )
    assert verdict.blocking == []
    assert verdict.signals == ["[review (APPROVED) / bot-ci] " + MESSAGE_MISMATCH]
    assert verdict.exit_code == 0


def test_un_compte_incidental_du_body_signale_sans_bloquer():
    """#11712 : un compte incidentel est extractible, mais ne tient pas la PR."""
    verdict = _decision(
        findings=[(
            Candidat(blocking=False, body_declares_effective_count=False),
            [MESSAGE_MISMATCH],
        )],
    )
    assert verdict.blocking == []
    assert verdict.signals == ["[PR body / auteur-pr] " + MESSAGE_MISMATCH]


def test_le_mismatch_declasse_par_le_body_declaratif_signale():
    """#11985 regle 1 : le body declare le compte effectif AILLEURS."""
    verdict = _decision(
        findings=[(
            Candidat(body_declares_effective_count=True),
            [MESSAGE_MISMATCH],
        )],
    )
    assert verdict.blocking == []
    assert verdict.signals == ["[PR body / auteur-pr] " + MESSAGE_MISMATCH]
    assert verdict.exit_code == 0


def test_la_regle_11985_ne_arme_sur_que_le_mismatch_de_compte():
    """Controle : un probleme qui n'est PAS un mismatch de compte garde sa
    force bloquante, meme quand le body declare le compte effectif."""
    violation = (
        "assertion d'exclusivite sans nommer le workflow touche "
        ".github/workflows/lean-knot.yml (critere #11268-2 : tout "
        ".github/workflows/** doit etre enumere nommement)"
    )
    verdict = _decision(
        findings=[(
            Candidat(body_declares_effective_count=True),
            [violation],
        )],
    )
    assert verdict.blocking == ["[PR body / auteur-pr] " + violation]
    assert verdict.signals == []


def test_la_ligne_du_candidat_nomme_la_surface_et_l_auteur():
    """La forme de la ligne : la surface d'abord, l'auteur ensuite."""
    verdict = _decision(
        findings=[(
            Candidat(kind="review (CHANGES_REQUESTED)", author="reviseure",
                     source="thread", blocking=False),
            [MESSAGE_MISMATCH],
        )],
    )
    assert verdict.signals == [
        "[review (CHANGES_REQUESTED) / reviseure] " + MESSAGE_MISMATCH
    ]


def test_les_problemes_deja_detectes_bloquent_toujours():
    """La voie `--assert` : un probleme detecte hors candidat bloque."""
    verdict = _decision(detected_problems=[MESSAGE_MISMATCH])
    assert verdict.report_problems == [MESSAGE_MISMATCH]
    assert verdict.blocking == [MESSAGE_MISMATCH]
    assert verdict.exit_code == 1


def test_l_ordre_du_rapport_est_detectes_puis_candidats():
    """L'ordre des lignes est un contrat : les problemes detectes d'abord."""
    verdict = _decision(
        detected_problems=["premier"],
        findings=[(Candidat(), ["deuxieme"])],
    )
    assert verdict.report_problems == ["premier", "[PR body / auteur-pr] deuxieme"]
    assert verdict.blocking == verdict.report_problems


# --- la non-mesure (#14292) --------------------------------------------------


def test_une_liste_effective_vide_est_inmesurable():
    """#14292 : une liste vide est une ABSENCE de mesure, pas un zero."""
    raison = pps._unmeasurable_reason([], None)
    assert raison == (
        "liste API vide (PR fermée ou vidée, base qui a tout absorbé) : "
        "aucune confrontation de compte n'est possible"
    )


def test_une_liste_non_vide_est_mesurable():
    """Controle negatif : une vraie liste ne rend jamais de raison."""
    assert pps._unmeasurable_reason(DEUX_FICHIERS, None) is None
    assert pps._unmeasurable_reason(DEUX_FICHIERS, Charriage([{"path": "x"}])) is None


def test_le_perimetre_propre_vide_avec_charriage_nomme_le_stale_base():
    """L'extreme STALE-BASE : la liste API est pleine, le perimetre propre
    est vide -- la raison n'est pas la liste vide."""
    raison = pps._unmeasurable_reason([], Charriage([{"path": "x.py"}]))
    assert raison == (
        "liste API non vide mais tout charrié de main (périmètre propre vide, "
        "cf. STALE-BASE) : la tête est déjà d'accord avec main sur chaque fichier"
    )


def test_la_non_mesure_reclasse_les_problemes_en_signal():
    """#14292 : les problemes changent de canal, la detection reste visible."""
    verdict = _decision(
        files=[],
        detected_problems=[MESSAGE_MISMATCH],
    )
    assert verdict.unmeasurable is not None
    assert verdict.blocking == []
    assert verdict.signals == [MESSAGE_MISMATCH]
    assert verdict.exit_code == 0


def test_la_non_mesure_vide_le_rapport_des_ecarts():
    """L'en-tete du rapport ne peut plus pretendre que l'assertion etait
    coherente : il n'affiche plus d'ecart."""
    verdict = _decision(files=[], detected_problems=[MESSAGE_MISMATCH])
    assert verdict.report_problems == []


def test_l_ordre_des_signaux_est_les_candidats_puis_le_reste():
    """L'ordre des signaux : les candidats d'abord, puis les problemes
    deja detectes, puis les problemes bloquants reclassees."""
    verdict = _decision(
        files=[],
        detected_problems=["detecte"],
        findings=[
            (Candidat(blocking=False), ["signal"]),
            (Candidat(), ["bloquant"]),
        ],
    )
    assert verdict.signals == [
        "[PR body / auteur-pr] signal",
        "detecte",
        "[PR body / auteur-pr] bloquant",
    ]


def test_la_non_mesure_ne_supprime_pas_le_desserrement_bloquant():
    """#11268-3 : l'absence de mesure ne rend pas un desserrement acceptable."""
    verdict = _decision(files=[], moves=[Mouvement()])
    assert verdict.blocking == [
        "desserrement de sorry-baseline (16 -> 18) sans --baseline-justified "
        "=> CHANGES_REQUESTED sauf justification ecrite dans la PR (#11268-3)"
    ]
    assert verdict.exit_code == 1


# --- le desserrement de baseline (#11268-3) ----------------------------------


def test_un_desserrement_sans_justification_bloque():
    """#11268-3 : un desserrement du garde demande CHANGES_REQUESTED."""
    verdict = _decision(moves=[Mouvement()])
    assert verdict.blocking == [
        "desserrement de sorry-baseline (16 -> 18) sans --baseline-justified "
        "=> CHANGES_REQUESTED sauf justification ecrite dans la PR (#11268-3)"
    ]
    assert verdict.exit_code == 1


def test_un_desserrement_justifie_ne_bloque_pas():
    """La justification ecrite est le LEVIER du blocage."""
    verdict = _decision(moves=[Mouvement()], justified=True)
    assert verdict.blocking == []
    assert verdict.exit_code == 0


def test_un_desserrement_ne_bloque_pas_en_mode_scan_thread():
    """En `--scan-thread`, le desserrement est signale au relecteur, qui
    applique lui-meme CHANGES_REQUESTED."""
    verdict = _decision(moves=[Mouvement()], scan_thread=True)
    assert verdict.blocking == []
    assert verdict.exit_code == 0


def test_un_resserrement_ne_bloque_jamais():
    """Un resserrement du garde n'est jamais un probleme."""
    verdict = _decision(moves=[Mouvement(old=16, new=14, direction="TIGHTEN")])
    assert verdict.blocking == []
    assert verdict.exit_code == 0


def test_un_desserrement_sans_ancienne_valeur_dit_none():
    """La forme du message quand l'ancienne valeur est absente."""
    verdict = _decision(moves=[Mouvement(old=None, new=18)])
    assert verdict.blocking == [
        "desserrement de sorry-baseline (None -> 18) sans --baseline-justified "
        "=> CHANGES_REQUESTED sauf justification ecrite dans la PR (#11268-3)"
    ]


# --- la forme du rapport -----------------------------------------------------


def test_le_bloc_de_non_mesure_dit_la_meme_chose():
    """Les lignes du bloc « PERIMETRE NON MESURABLE », mot pour mot."""
    verdict = _decision(files=[], detected_problems=[MESSAGE_MISMATCH])
    lignes = verdict.unmeasurable_lines()
    assert lignes[0] == ""
    assert lignes[1].startswith("PERIMETRE NON MESURABLE: liste API vide")
    assert lignes[2] == (
        "  -> les comptes du body restent visibles sous SIGNAL ci-dessous ;"
    )
    assert lignes[3] == (
        "     seule la consequence bouge, pas la detection (#14292)."
    )


def test_le_bloc_de_non_mesure_est_vide_quand_le_perimetre_est_mesurable():
    """Une absence de mesure n'a rien a dire d'un perimetre mesure."""
    assert _decision().unmeasurable_lines() == []


def test_le_bloc_signal_porte_l_en_tete_et_les_lignes():
    """Les lignes du bloc « SIGNAL », dans l'ordre."""
    verdict = _decision(
        findings=[(Candidat(blocking=False), [MESSAGE_MISMATCH])],
        scan_thread=True,
        candidates=[Candidat(blocking=False)],
    )
    lignes = verdict.signal_lines()
    assert lignes[0] == ""
    assert lignes[1] == (
        "SIGNAL (non bloquant -- assertion d'un tiers non editable par l'auteur,"
    )
    assert lignes[3] == (
        "        seuil cite, attestation de zero -- #11712) :"
    )
    assert lignes[4] == "  ~~ [PR body / auteur-pr] " + MESSAGE_MISMATCH


def test_le_bloc_signal_est_vide_quand_aucun_probleme_n_est_signale():
    """Sans signal, le bloc n'existe pas."""
    assert _decision().signal_lines() == []


def test_le_bloc_de_fence_nomme_la_ligne_a_fermer():
    """#11723 : l'avertissement localise l'ouverture orpheline (1-based)."""
    verdict = _decision(orphan_opener=4)
    lignes = verdict.fence_lines()
    assert lignes[0] == ""
    assert lignes[1] == "UNFINISHED_FENCE: orphan opener at line 5 (1-based)"
    assert lignes[3] == "     ouverte a la ligne 5 et jamais fermee."


def test_le_bloc_de_fence_est_vide_quand_le_body_est_propre():
    """Un body sans fence orpheline n'a rien a signaler."""
    assert _decision().fence_lines() == []


def test_le_verdict_echou_ou_passe():
    """Le bloc « VERDICT » : FAIL nomme les problemes, OK dit qu'il n'en
    reste aucun."""
    echec = _decision(detected_problems=[MESSAGE_MISMATCH])
    assert echec.verdict_lines() == [
        "",
        "VERDICT: FAIL",
        "  !! " + MESSAGE_MISMATCH,
    ]
    assert _decision().verdict_lines() == ["", "VERDICT: OK"]


def test_le_code_de_sortie_suit_le_verdict():
    """1 s'il reste un probleme bloquant, 0 sinon."""
    assert _decision().exit_code == 0
    assert _decision(detected_problems=[MESSAGE_MISMATCH]).exit_code == 1


# --- l'explication qui ferme le bloc SIGNAL (#11796) ------------------------


def test_l_explication_body_seul_dit_que_le_compte_est_incidental():
    """#11796 : un compte incidentel du body n'est pas une revendication."""
    explication = pps._format_signal_explanation([Candidat(source="body")])
    assert explication == (
        "Compte(s) INCIDENTAL du body de l'auteur (inventaire, scan scope, "
        "seuil cite, attestation de zero -- #11712) : pas une assertion "
        "de perimetre. Le reviewer qui merge le considere. Ne tient "
        "pas la PR."
    )


def test_l_explication_fil_seul_dit_que_le_tiers_doit_lever():
    """#11796 : seule une revendication d'un tiers se leve par son auteur."""
    explication = pps._format_signal_explanation([Candidat(source="thread")])
    assert explication == (
        "Assertion d'un tiers (reviewer ou bot) non editable par "
        "l'auteur : a lever par son auteur (poster une assertion "
        "corrigee). Ne tient pas la PR."
    )


def test_l_explication_melangee_nomme_les_deux_formes():
    """#11796 : le melange cite chaque forme avec sa raison reelle."""
    explication = pps._format_signal_explanation(
        [Candidat(source="body"), Candidat(source="thread")]
    )
    assert explication == (
        "Mix : compte(s) INCIDENTAL du body de l'auteur (ci-dessus, pas "
        "une assertion de perimetre) + assertion(s) d'un tiers (a lever "
        "par leur auteur). Ne tient pas la PR."
    )


def test_l_explication_est_absente_hors_mode_scan_thread():
    """La voie `--assert` d'une PR non mesurable produit des signals sans
    candidat : il n'y a rien a expliquer."""
    verdict = _decision(files=[], detected_problems=[MESSAGE_MISMATCH])
    assert verdict.signal_explanation is None
    assert verdict.signal_lines()[-1] == "  ~~ " + MESSAGE_MISMATCH


# --- l'organe delegue, sans rien ajouter ni retrancher ----------------------


def test_l_organe_et_le_module_partagent_la_meme_decision():
    """Une seule definition, deux consommateurs : l'organe RELIT le module,
    il n'en garde pas de copie."""
    assert cpp.pr_perimeter_signal is pps
    assert cpp.is_downgradable_mismatch is pps._is_downgradable_mismatch
    assert cpp.unmeasurable_perimeter is pps._unmeasurable_reason
    assert cpp._format_signal_explanation is pps._format_signal_explanation
    assert cpp.COUNT_MISMATCH_PREFIX is pps.COUNT_MISMATCH_PREFIX


def test_les_vrais_candidats_de_l_organe_satisfont_le_contrat():
    """Les candidats que l'organe fabrique (select_candidates) portent les
    quatre faits que la decision attend : le contrat tient sur la vraie
    classe, pas seulement sur un doublure."""
    items = [
        {"kind": "PR body", "author": "auteur-pr", "body": BODY_FONDATEUR,
         "source": "body", "ts": ""},
    ]
    candidats, _ = cpp.select_candidates(items, n_files=3)
    assert candidats
    for candidat in candidats:
        assert isinstance(candidat.kind, str)
        assert isinstance(candidat.author, str)
        assert candidat.source in ("body", "thread")
        assert isinstance(candidat.blocking, bool)
        assert isinstance(candidat.body_declares_effective_count, bool)
    verdict = _decision(findings=[(candidats[0], [MESSAGE_MISMATCH])])
    # Le candidat reel declare le compte effectif AILLEURS (#11985) : le
    # mismatch est donc signale, pas bloque. La regle s'applique au VRAI
    # candidat de l'organe, pas seulement au doublure de test.
    assert verdict.blocking == []
    assert verdict.signals == [
        f"[{candidats[0].kind} / {candidats[0].author}] " + MESSAGE_MISMATCH
    ]


def test_le_body_du_fondateur_ne_declenche_pas_de_mismatch_de_compte():
    """Le body #11227 annonce 3 fichiers pour 3 fichiers : aucun ecart de
    COMPTE. Seul le critere d'exclusivite (#11268-2) parle -- le nom du
    workflow est sur la ligne SUIVANTE, hors du texte du candidat."""
    items = [
        {"kind": "PR body", "author": "auteur-pr", "body": BODY_FONDATEUR,
         "source": "body", "ts": ""},
    ]
    candidats, _ = cpp.select_candidates(items, n_files=3)
    findings = [
        (candidat, cpp.check_assertion(
            FILES_11227, candidat.text, block=candidat.block,
            body_hint=candidat.body_text))
        for candidat in candidats
    ]
    problemes = [probleme for _, problemes in findings for probleme in problemes]
    assert problemes == [
        "assertion d'exclusivite sans nommer le workflow touche "
        ".github/workflows/lean-knot.yml (critere #11268-2 : tout "
        ".github/workflows/** doit etre enumere nommement)"
    ]
    verdict = _decision(findings=findings)
    # La violation d'exclusivite garde sa force bloquante : la regle #11985
    # ne vise que les ecarts de compte.
    assert verdict.blocking == [
        "[PR body / auteur-pr] assertion d'exclusivite sans nommer le workflow "
        "touche .github/workflows/lean-knot.yml (critere #11268-2 : tout "
        ".github/workflows/** doit etre enumere nommement)"
    ]


def test_le_body_incidental_ne_bloque_pas():
    """#11712 : le compte incidentel du body est extrait et confronté, mais il
    ne tient pas la PR."""
    items = [
        {"kind": "PR body", "author": "auteur-pr", "body": BODY_INCIDENTEL,
         "source": "body", "ts": ""},
    ]
    candidats, _ = cpp.select_candidates(items, n_files=3)
    problemes = []
    for candidat in candidats:
        problemes.extend(cpp.check_assertion(
            FILES_11227, candidat.text, block=candidat.block,
            body_hint=candidat.body_text))
    verdict = _decision(
        findings=list(zip(candidats, [[p] if p else [] for p in problemes])),
    )
    assert verdict.blocking == []


def test_le_body_qui_declare_puis_compte_autrement_signale_le_mismatch():
    """#11985 : le body declare 3 fichiers et compte 7 ailleurs -- le second
    compte est un signal, pas un blocage."""
    items = [
        {"kind": "PR body", "author": "auteur-pr",
         "body": BODY_DECLARE_PUIS_COMPTE, "source": "body", "ts": ""},
    ]
    candidats, _ = cpp.select_candidates(items, n_files=3)
    assert any(c.body_declares_effective_count for c in candidats)
    findings = []
    for candidat in candidats:
        problemes = cpp.check_assertion(
            FILES_11227, candidat.text, block=candidat.block,
            body_hint=candidat.body_text)
        findings.append((candidat, problemes))
    verdict = _decision(findings=findings)
    assert verdict.blocking == []
    assert verdict.signals


# --- la purete du module -----------------------------------------------------


def test_le_module_ne_parle_a_personne():
    """Ni reseau, ni disque, ni horloge, ni journal -- sur l'ARBRE SYNTAXTIQUE."""
    modules_interdits = {
        "time", "subprocess", "urllib", "requests", "socket", "datetime",
        "os", "sys", "shutil", "pathlib", "logging", "io", "tempfile",
    }
    appels_interdits = {
        "print", "sleep", "exit", "open", "read_text", "write_text",
        "read_bytes", "write_bytes", "system", "run", "Popen", "getLogger",
    }
    arbre = ast.parse(MODULE.read_text(encoding="utf-8"))
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert alias.name.split(".")[0] not in modules_interdits, (
                    f"{MODULE.name} n'importe pas {alias.name}"
                )
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            assert racine not in modules_interdits, (
                f"{MODULE.name} n'importe pas {noeud.module}"
            )
        elif isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom not in appels_interdits, (
                f"{MODULE.name} n'appelle pas {nom}()"
            )


def test_le_module_ne_depend_pas_de_l_organe():
    """La fleche est a sens unique : le module ne se relit pas lui-meme."""
    arbre = ast.parse(MODULE.read_text(encoding="utf-8"))
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "check_pr_perimeter" not in alias.name, (
                    f"{MODULE.name} ne doit pas importer l'organe"
                )
        elif isinstance(noeud, ast.ImportFrom):
            assert "check_pr_perimeter" not in (noeud.module or ""), (
                f"{MODULE.name} ne doit pas importer l'organe"
            )


def test_le_module_n_expose_qu_une_decision():
    """L'API publique du module : une seule fonction de decision, une seule
    classe de resultat -- pas une API."""
    publiques = [
        nom
        for nom in dir(pps)
        if not nom.startswith("_") and inspect.isfunction(getattr(pps, nom))
        and getattr(getattr(pps, nom), "__module__", "") == pps.__name__
    ]
    assert publiques == ["decide_verdict"], (
        f"le module n'expose qu'une decision, pas une API : {publiques}"
    )
    classes = [
        nom
        for nom in dir(pps)
        if not nom.startswith("_") and inspect.isclass(getattr(pps, nom))
        and getattr(getattr(pps, nom), "__module__", "") == pps.__name__
    ]
    assert classes == ["Verdict"], (
        f"le module n'expose qu'un resultat, pas une API : {classes}"
    )


if __name__ == "__main__":  # pragma: no cover
    import pytest

    sys.exit(pytest.main([__file__]))
