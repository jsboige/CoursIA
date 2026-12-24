"""Tests du module pur de verdict des collisions d'index twin-pairs (#26364, T7).

`scripts/notebook_tools/jumeaux/twin_index_collision_verdict.py` est la couche de
VERDICT de l'organe `scripts/notebook_tools/check_twin_index_collisions.py` :
elle reçoit des registres, des listes de collisions ou des revendications
déjà lues et rend les structures de décision. Ce module ne parle à personne —
ni disque, ni réseau, ni horloge, ni journal, ni code de sortie du processus ;
un test le vérifie sur son ARBRE SYNTAXTIQUE, avec son témoin négatif.

Les tests ci-dessous figent le contrat du module : la règle de collision
inter-révisions, les inversions ordinal/date, la classification sémantique
ON-MAIN / MULTI-PR, le geste de correction, le verdict de la porte, les
verdicts OPEN-PR, les raisons de l'arbre de fusion et le contrat de sortie —
plus le CONTRAT avec l'organe, dont les noms extraits restent accessibles.
"""

from __future__ import annotations

import ast
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[3]
TOOLS_DIR = REPO_ROOT / "scripts" / "notebook_tools"
sys.path.insert(0, str(TOOLS_DIR))

import check_twin_index_collisions as organe  # noqa: E402
from jumeaux import twin_index_collision_verdict as tiv  # noqa: E402
from jumeaux import twin_open_claims as toc  # noqa: E402

MODULE_PATH = TOOLS_DIR / "jumeaux" / "twin_index_collision_verdict.py"
ORGANE_PATH = TOOLS_DIR / "check_twin_index_collisions.py"

NOMS_EXTRAITS = (
    "attestation_date",
    "classify_ordinal_collisions",
    "exit_code",
    "find_conflicts",
    "gate_verdict",
    "merged_gate_reasons",
    "open_pr_reasons",
    "ordinal_correction_gist",
    "ordinal_date_inversion_reasons",
    "ordinal_order_inversions",
    "top_ordinal_inversions",
)

NOM_A = "0007-2026-09-01-myia-po-2023-CoursIA.yaml"
NOM_B = "0007-2026-09-02-myia-po-2024-CoursIA.yaml"
ATT_15_NOV = "0043-2026-11-15-myia-ai-01-CoursIA-2.yaml"
ATT_13_NOV = "0044-2026-11-13-myia-ai-01-CoursIA-2.yaml"
BASE = "origin/main"


def _reg(spec: dict) -> dict:
    """{paire: [(index, nom), ...]} -> {paire: {index: [noms]}}."""
    out = {}
    for pair, entries in spec.items():
        d: dict = {}
        for idx, name in entries:
            d.setdefault(idx, []).append(name)
        out[pair] = {k: sorted(v) for k, v in d.items()}
    return out


def _claim(pr: str, pair: str, index: str, lane: str) -> dict:
    return {
        "pr": pr,
        "pair": pair,
        "index": index,
        "path": ("scripts/notebook_tools/twin_pairs.d/%s/%s-2026-11-01-%s.yaml"
                 % (pair, index, lane)),
    }


def _collision_cross(pair="app", index="0007", by_ref=None) -> dict:
    return {
        "pair": pair,
        "index": index,
        "by_ref": by_ref if by_ref is not None else {
            BASE: [NOM_A], "head": [NOM_B]},
    }


# --------------------------------------------------------------------------
# find_conflicts : la règle de collision inter-révisions
# --------------------------------------------------------------------------
def test_le_meme_nom_des_deux_cotes_n_est_pas_une_collision():
    """La branche HÉRITE le fichier de la base : un nom identique n'est pas
    un doublon."""
    reg = _reg({"app": [("0007", NOM_A)]})
    assert tiv.find_conflicts({BASE: reg, "head": reg}) == {
        "cross_ref": [], "intra_ref": []}


def test_une_collision_inter_revisions_est_detectee():
    """Deux revisions portent le meme index sous deux noms differents."""
    base = _reg({"app": [("0007", NOM_A)]})
    head = _reg({"app": [("0007", NOM_B)]})
    out = tiv.find_conflicts({BASE: base, "head": head})
    assert out["intra_ref"] == []
    assert out["cross_ref"] == [{
        "pair": "app", "index": "0007",
        "by_ref": {"head": [NOM_B], BASE: [NOM_A]},
    }]


def test_un_sous_ensemble_n_est_pas_une_collision():
    """Un nom herite et un nom ajoute par la tete : la base couvre l'union,
    c'est un doublon intra-revision, pas une collision inter-revisions."""
    base = _reg({"app": [("0007", NOM_A)]})
    head = _reg({"app": [("0007", NOM_A), ("0007", NOM_B)]})
    out = tiv.find_conflicts({BASE: base, "head": head})
    assert out["cross_ref"] == []
    assert out["intra_ref"] == [{
        "pair": "app", "index": "0007", "refs": ["head"],
        "names": sorted([NOM_A, NOM_B]),
    }]


def test_le_doublon_intra_revision_est_classe_a_part():
    """Un doublon porte par la base elle-meme est un intra-revision."""
    base = _reg({"app": [("0007", NOM_A), ("0007", NOM_B)]})
    out = tiv.find_conflicts({BASE: base, "head": base})
    assert out["cross_ref"] == []
    assert out["intra_ref"][0]["refs"] == ["head", BASE]


def test_aucune_revision_rend_un_verdict_vide():
    assert tiv.find_conflicts({}) == {"cross_ref": [], "intra_ref": []}


def test_des_index_disjoints_sont_propres():
    base = _reg({"app": [("0007", NOM_A)]})
    head = _reg({"app": [("0008", "0008-2026-09-03-x.yaml")]})
    assert tiv.find_conflicts({BASE: base, "head": head}) == {
        "cross_ref": [], "intra_ref": []}


# --------------------------------------------------------------------------
# attestation_date : la date portée par le nom
# --------------------------------------------------------------------------
def test_la_date_est_lue_dans_le_nom():
    assert tiv.attestation_date(ATT_15_NOV) == "2026-11-15"
    assert tiv.attestation_date(ATT_13_NOV) == "2026-11-13"


def test_un_nom_sans_date_ne_dit_rien():
    assert tiv.attestation_date("attestation.yaml") is None
    assert tiv.attestation_date("") is None


# --------------------------------------------------------------------------
# Inversions ordinal/date (#26795)
# --------------------------------------------------------------------------
def test_l_ordinal_le_plus_haut_plus_ancien_que_le_recent_est_signale():
    reg = _reg({"gametheory": [("0043", ATT_15_NOV), ("0044", ATT_13_NOV)]})
    assert tiv.top_ordinal_inversions(reg) == [{
        "pair": "gametheory",
        "index": "0044",
        "top_names": [ATT_13_NOV],
        "top_date": "2026-11-13",
        "recent_date": "2026-11-15",
        "recent_names": [ATT_15_NOV],
    }]


def test_un_ordinal_le_plus_haut_le_plus_recent_est_sain():
    reg = _reg({"app": [("0043", ATT_13_NOV), ("0044", ATT_15_NOV)]})
    assert tiv.top_ordinal_inversions(reg) == []


def test_un_haut_porte_deux_noms_garde_la_date_la_plus_recente():
    """Deux lanes au meme index le plus haut : la date retenue est la plus
    recente de ces noms."""
    autre = "0044-2026-11-15-myia-ai-02-CoursIA-2.yaml"
    reg = _reg({"app": [("0043", ATT_13_NOV), ("0044", ATT_13_NOV),
                        ("0044", autre)]})
    assert tiv.top_ordinal_inversions(reg) == []


def test_un_nom_sans_date_lisible_n_est_jamais_signale():
    reg = _reg({"app": [("0043", "sans-date.yaml")]})
    assert tiv.top_ordinal_inversions(reg) == []


def test_l_inventaire_large_rend_l_inversion_avec_l_index_origine():
    """`ordinal_order_inversions` cite l'index zero-padded du registre."""
    reg = _reg({"app": [("0043", ATT_15_NOV), ("0044", ATT_13_NOV)]})
    out = tiv.ordinal_order_inversions(reg)
    assert out == [{
        "pair": "app",
        "index": "0044",
        "higher_index": "0043",
        "higher_name": ATT_15_NOV,
        "higher_date": "2026-11-15",
        "name": ATT_13_NOV,
        "date": "2026-11-13",
    }]


def test_une_paire_a_un_seul_index_n_a_aucune_inversion_d_ordre():
    reg = _reg({"app": [("0043", ATT_15_NOV)]})
    assert tiv.ordinal_order_inversions(reg) == []


def test_une_inversion_heritee_de_la_base_ne_bloque_pas():
    """La PR qui repare doit passer : seule une inversion INTRODUITE est
    rendue."""
    inversion = [("0043", ATT_15_NOV), ("0044", ATT_13_NOV)]
    base = _reg({"app": inversion})
    tete = _reg({"app": inversion})
    assert tiv.ordinal_date_inversion_reasons(base, tete) == []


def test_une_inversion_introduite_par_la_tete_est_rendue():
    base = _reg({"app": [("0043", ATT_13_NOV), ("0044", ATT_15_NOV)]})
    tete = _reg({"app": [("0043", ATT_15_NOV), ("0044", ATT_13_NOV)]})
    out = tiv.ordinal_date_inversion_reasons(base, tete)
    assert len(out) == 1
    raison = out[0]
    assert raison["kind"] == "ordinal_date_inversion"
    assert raison["pair"] == "app"
    assert raison["index"] == "0044"
    assert raison["names"] == [ATT_13_NOV]
    assert raison["top_date"] == "2026-11-13"
    assert raison["recent_date"] == "2026-11-15"
    assert "renumeroter" in raison["gist"].lower()


# --------------------------------------------------------------------------
# Classification sémantique et geste de correction (#18683)
# --------------------------------------------------------------------------
def test_la_base_dans_by_ref_donne_on_main():
    cross = [_collision_cross(by_ref={BASE: [NOM_A], "head": [NOM_B]})]
    out = tiv.classify_ordinal_collisions(cross, base_ref=BASE)
    assert out[0]["verdict"] == "ON-MAIN"
    assert out[0]["pair"] == "app"
    assert out[0]["by_ref"] == {BASE: [NOM_A], "head": [NOM_B]}


def test_sans_la_base_dans_by_ref_c_est_multi_pr():
    cross = [_collision_cross(by_ref={"pr1": [NOM_A], "pr2": [NOM_B]})]
    out = tiv.classify_ordinal_collisions(cross, base_ref=BASE)
    assert [c["verdict"] for c in out] == ["MULTI-PR"]


def test_le_geste_on_main_nomme_le_git_mv_pur():
    gist = tiv.ordinal_correction_gist(
        "app", "0007", by_ref={BASE: [NOM_A], "head": [NOM_B]}, base_ref=BASE)
    assert "git mv" in gist
    assert "app" in gist
    assert "0007" in gist


def test_le_geste_multi_pr_parle_de_l_ordre_de_merge():
    gist = tiv.ordinal_correction_gist(
        "app", "0007", by_ref={"pr1": [NOM_A], "pr2": [NOM_B]}, base_ref=BASE)
    assert "premiere tete mergee" in gist
    assert "git mv" in gist


# --------------------------------------------------------------------------
# Verdict de la porte (#23208) et contrat de sortie
# --------------------------------------------------------------------------
def test_la_porte_refuse_une_collision_inter_revisions():
    verdict = tiv.gate_verdict([_collision_cross()], [], base_ref=BASE)
    assert verdict["fail"] is True
    assert len(verdict["reasons"]) == 1
    raison = verdict["reasons"][0]
    assert raison["kind"] == "cross_ref"
    assert raison["verdict"] == "ON-MAIN"
    assert raison["names"] == sorted([NOM_A, NOM_B])
    assert "git mv" in raison["gist"]


def test_la_porte_laisse_passer_un_doublon_herite_de_la_base():
    intra = [{"pair": "app", "index": "0007",
              "refs": [BASE, "head"], "names": [NOM_A, NOM_B]}]
    verdict = tiv.gate_verdict([], intra, base_ref=BASE)
    assert verdict == {"fail": False, "reasons": []}


def test_la_porte_refuse_un_doublon_intra_introduit_par_la_tete():
    intra = [{"pair": "app", "index": "0007",
              "refs": ["head"], "names": [NOM_A, NOM_B]}]
    verdict = tiv.gate_verdict([], intra, base_ref=BASE)
    assert verdict["fail"] is True
    assert verdict["reasons"][0]["kind"] == "intra_ref"
    assert "0007" in verdict["reasons"][0]["gist"]


def test_la_porte_accepte_un_registre_propre():
    assert tiv.gate_verdict([], [], base_ref=BASE) == {
        "fail": False, "reasons": []}


def test_le_contrat_de_sortie():
    assert tiv.exit_code([], [], in_tree=False) == 0
    assert tiv.exit_code([{"pair": "app"}], [], in_tree=False) == 1
    assert tiv.exit_code([], [{"pair": "app"}], in_tree=False) == 0
    assert tiv.exit_code([], [{"pair": "app"}], in_tree=True) == 1
    assert tiv.exit_code([], [], in_tree=True) == 0


# --------------------------------------------------------------------------
# Verdicts OPEN-PR (#22299)
# --------------------------------------------------------------------------
def test_sans_numero_de_pr_aucune_raison_n_est_produite():
    claims = {"24010": [_claim("24010", "app", "0024", "lane-a")]}
    assert tiv.open_pr_reasons(claims, head_pr=None) == []


def test_un_ordinal_revendique_par_une_autre_pr_ouverte_est_refuse():
    claims = {
        "24010": [_claim("24010", "app", "0024", "lane-a")],
        "23832": [_claim("23832", "app", "0024", "lane-b")],
    }
    out = tiv.open_pr_reasons(claims, head_pr=24010)
    assert len(out) == 1
    raison = out[0]
    assert raison["kind"] == "open_pr"
    assert raison["pair"] == "app"
    assert raison["index"] == "0024"
    assert raison["prs"] == [23832, 24010]
    assert "#23832" in raison["gist"]


def test_une_collision_entre_deux_AUTRES_prs_ne_me_concerne_pas():
    claims = {
        "23832": [_claim("23832", "app", "0024", "lane-a")],
        "24518": [_claim("24518", "app", "0024", "lane-b")],
    }
    assert tiv.open_pr_reasons(claims, head_pr=24010) == []


def test_deux_prs_au_meme_nom_ne_produisent_pas_de_verdict_open_pr():
    """Meme nom des deux cotes : conflit git add/add, pas un doublon
    d'index."""
    claims = {
        "24010": [_claim("24010", "app", "0024", "lane-a")],
        "23832": [_claim("23832", "app", "0024", "lane-a")],
    }
    assert tiv.open_pr_reasons(claims, head_pr=24010) == []


# --------------------------------------------------------------------------
# Raisons de l'arbre de fusion
# --------------------------------------------------------------------------
def test_l_arbre_de_fusion_signale_le_doublon_que_le_merge_cree():
    base = _reg({"app": [("0007", NOM_A)]})
    fusion = _reg({"app": [("0007", NOM_A), ("0007", NOM_B)]})
    out = tiv.merged_gate_reasons(base, fusion)
    assert len(out) == 1
    raison = out[0]
    assert raison["kind"] == "merged_ref"
    assert raison["pair"] == "app"
    assert raison["index"] == "0007"
    assert raison["names"] == sorted([NOM_A, NOM_B])
    assert raison["added"] == [NOM_B]
    assert "git mv" in raison["gist"]


def test_la_dette_de_la_base_inchangee_ne_bloque_pas_le_merge():
    base = _reg({"app": [("0007", NOM_A), ("0007", NOM_B)]})
    fusion = _reg({"app": [("0007", NOM_A), ("0007", NOM_B)]})
    assert tiv.merged_gate_reasons(base, fusion) == []


def test_un_index_rendu_double_par_le_merge_est_signale():
    base = _reg({"app": []})
    fusion = _reg({"app": [("0007", NOM_A), ("0007", NOM_B)]})
    out = tiv.merged_gate_reasons(base, fusion)
    assert out[0]["added"] == sorted([NOM_A, NOM_B])


# --------------------------------------------------------------------------
# La PURETÉ du module (vérifiée sur son ARBRE SYNTAXTIQUE)
# --------------------------------------------------------------------------
MODULES_INTERDITS = {
    "os", "sys", "subprocess", "time", "socket", "urllib", "requests",
    "pathlib", "shutil", "logging", "io", "tempfile", "threading",
    "concurrent", "importlib", "pickle", "http", "ftplib", "argparse",
    "json", "random", "datetime",
}

APPELS_INTERDITS = {
    "print", "open", "input", "exit", "quit", "eval", "exec", "compile",
    "breakpoint", "__import__", "system", "run", "Popen", "sleep",
    "read_text", "write_text", "read_bytes", "write_bytes",
    "resolve", "exists", "is_file", "is_dir", "mkdir", "unlink", "rmdir",
    "rename", "replace", "iterdir", "rglob", "glob", "stat",
    "now", "today", "utcnow", "monotonic", "perf_counter", "time",
    "getLogger", "urlopen", "request", "evaluate", "send", "apply",
}


def _violations(source: str) -> list[str]:
    """Les fautes de pureté d'un code source, lues sur son AST."""
    fautes: list[str] = []
    arbre = ast.parse(source)
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                racine = alias.name.split(".")[0]
                if racine in MODULES_INTERDITS:
                    fautes.append(f"import {alias.name}")
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            if racine in MODULES_INTERDITS:
                fautes.append(f"import {noeud.module}")
        elif isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            if nom in APPELS_INTERDITS:
                fautes.append(f"appel {nom}()")
        elif isinstance(noeud, ast.Attribute):
            if (isinstance(noeud.value, ast.Name)
                    and noeud.value.id in MODULES_INTERDITS):
                fautes.append(f"acces {noeud.value.id}.{noeud.attr}")
    # Aucun effet de bord AU NIVEAU MODULE : le corps du module ne peut
    # porter que des definitions, des imports et des affectations.
    for noeud in arbre.body:
        if isinstance(noeud, ast.Expr):
            if not (
                isinstance(noeud.value, ast.Constant)
                and isinstance(noeud.value.value, str)
            ):
                fautes.append(f"effet au niveau module (ligne {noeud.lineno})")
        elif not isinstance(
            noeud,
            (ast.Import, ast.ImportFrom, ast.Assign, ast.AnnAssign,
             ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef),
        ):
            fautes.append(
                f"noeud inattendu au niveau module (ligne {noeud.lineno})")
    return fautes


def test_le_module_ne_parle_a_personne():
    """Ni reseau, ni horloge, ni disque, ni journal -- sur l'ARBRE
    SYNTAXTIQUE."""
    fautes = _violations(MODULE_PATH.read_text(encoding="utf-8"))
    assert not fautes, "le module n'est plus pur : %s" % ", ".join(fautes)


def test_le_module_n_importe_jamais_l_organe():
    """L'organe ne peut pas etre une dependance du module : ce serait une
    boucle (l'organe importe le module, le module importe l'organe)."""
    arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "check_twin_index_collisions" not in alias.name
        if isinstance(noeud, ast.ImportFrom):
            assert "check_twin_index_collisions" not in (noeud.module or "")


def test_le_module_ne_termine_jamais_le_processus():
    """`exit_code` calcule le contrat de sortie sans jamais sortir : aucun
    `sys.exit`, aucun `raise SystemExit`, et l'appel rend un entier."""
    arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Raise) and noeud.exc is not None:
            nom = ast.unparse(noeud.exc)
            assert not nom.startswith("SystemExit"), nom
    assert isinstance(tiv.exit_code([], [], in_tree=False), int)


def test_la_dependance_open_pr_est_elle_aussi_pure():
    """`open_pr_reasons` s'appuie sur `collisions_by_ordinal` de
    `twin_open_claims` : son corps ne fait aucune I/O (le seul appel
    externe toléré est `os.path.basename`, qui ne touche pas le disque)."""
    arbre = ast.parse(
        Path(toc.__file__).read_text(encoding="utf-8"))
    fonction = next(
        n for n in arbre.body
        if isinstance(n, ast.FunctionDef) and n.name == "collisions_by_ordinal")
    interdits = {"open", "print", "input", "eval", "exec", "compile",
                 "read_text", "write_text", "urlopen", "system", "run",
                 "Popen", "getenv", "listdir", "glob"}
    for noeud in ast.walk(fonction):
        if isinstance(noeud, ast.ImportFrom):
            assert (noeud.module or "").split(".")[0] not in MODULES_INTERDITS
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom.split(".")[-1] not in interdits, nom


def test_le_detecteur_de_purete_mord():
    """TEMOIN NEGATIF : le detecteur doit voir une faute quand il y en a une.

    Sans ce temoin, le test precedent ne distingue pas « une seule
    occurrence » d'un « detecteur aveugle ».
    """
    source = (
        "import subprocess\n"
        "def a():\n"
        "    with open('x') as f:\n"
        "        return f.read()\n"
        "def b():\n"
        "    subprocess.run([])\n"
        "print('au niveau module')\n"
    )
    fautes = _violations(source)
    assert "import subprocess" in fautes
    assert "appel open()" in fautes
    assert "acces subprocess.run" in fautes
    assert "effet au niveau module (ligne 7)" in fautes


def test_le_module_est_deterministe_et_sans_etat():
    """Memes entrees, memes sorties : deux appels rendent la meme structure,
    sans etat conserve entre eux."""
    reg = _reg({"app": [("0043", ATT_15_NOV), ("0044", ATT_13_NOV)]})
    assert tiv.top_ordinal_inversions(reg) == tiv.top_ordinal_inversions(reg)
    base = _reg({"app": [("0007", NOM_A)]})
    tete = _reg({"app": [("0007", NOM_B)]})
    assert (tiv.find_conflicts({BASE: base, "head": tete})
            == tiv.find_conflicts({BASE: base, "head": tete}))


# --------------------------------------------------------------------------
# Le CONTRAT avec l'organe
# --------------------------------------------------------------------------
def test_l_organe_expose_les_noms_extraits():
    """Les onze noms extraits restent accessibles depuis l'organe."""
    for nom in NOMS_EXTRAITS:
        assert hasattr(organe, nom), nom


def test_l_organe_expose_les_memes_objets_que_le_module():
    """L'organe et le module partagent les MEMES objets : pas de doublon."""
    for nom in NOMS_EXTRAITS:
        assert getattr(organe, nom) is getattr(tiv, nom), nom
    assert organe.ATTEST_NAME_RE is tiv.ATTEST_NAME_RE


def test_l_organe_ne_redefinit_plus_les_fonctions_deplacees():
    """ANTI-DRIFT : l'organe ne doit plus porter de copie des fonctions.

    Une copie inline se deriverait du module sans qu'aucun test ne le voie :
    le source de l'organe ne doit donc plus definir ces noms.
    """
    arbre = ast.parse(ORGANE_PATH.read_text(encoding="utf-8"))
    definies = {n.name for n in arbre.body if isinstance(n, ast.FunctionDef)}
    for nom in NOMS_EXTRAITS:
        assert nom not in definies, (
            f"{nom} est encore defini dans l'organe : c'est une copie "
            "inline, elle se deriverait du module")
    constantes = {
        n.targets[0].id for n in arbre.body
        if isinstance(n, ast.Assign) and isinstance(n.targets[0], ast.Name)
    }
    assert "ATTEST_NAME_RE" not in constantes


def test_l_organe_importe_le_module_de_verdict():
    """Le sens de la fleche : l'organe importe le module de verdict."""
    arbre = ast.parse(ORGANE_PATH.read_text(encoding="utf-8"))
    importes = {
        n.module for n in ast.walk(arbre)
        if isinstance(n, ast.ImportFrom) and n.module
    }
    # Import qualifie depuis la fournee 1 (#32982) : le module vit dans
    # jumeaux/, l'organe l'importe par son chemin complet.
    assert "jumeaux.twin_index_collision_verdict" in importes
