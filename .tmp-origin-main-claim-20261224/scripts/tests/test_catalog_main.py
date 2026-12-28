#!/usr/bin/env python3
"""Tests de la couche de DECISION de la commande `generate_catalog` (#26364, T7).

`scripts/ci/catalog_main.py` porte ce qui se DECIDE dans `main` : le rapport
d'audit des renommages, la politique de panne des metadonnees git, la
fusion des metadonnees, la ligne de scan, l'ordre et les filtres des entrees,
le resume de statut (`--check`) et le plan de publication. Ce module ne parle
a PERSONNE -- ni disque, ni reseau, ni horloge, ni journal -- et ses tests le
montrent sur l'ARBRE SYNTAXTIQUE.

Ce que ces tests prouvent : le module ne parle a personne (imports et appels
interdits) ; l'organe APPELLE le module -- il ne decide plus sur place --
et garde les effets (il ecrit, il imprime, il parle a git) ; le rapport
d'audit, la politique de panne git et la ligne de scan sont rendus au
caractere pres ; la fusion des metadonnees ne perd rien et n'ecrase pas ;
l'ordre, les filtres et le resume de statut sont deterministes ; le plan de
publication dit quoi ecrire, et comment le nommer.

Le contrat de la COMMANDE n'est pas verifie ici : il l'est par les suites de
l'organe (`scripts/notebook_tools/tests/test_generate_catalog.py`) et par le
harnais d'equivalence de la tranche, qui compare l'organe d'AVANT et l'organe
d'APRES sur vingt-quatre scenarios (code de sortie, stdout, stderr et octets
ecrits, au caractere pres).

Run: python -m pytest scripts/tests/test_catalog_main.py
"""
from __future__ import annotations

import ast
import json
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))

import catalog_main as cm  # noqa: E402

MODULE_PATH = REPO_ROOT / "scripts" / "ci" / "catalog_main.py"
ORGAN_PATH = REPO_ROOT / "scripts" / "notebook_tools" / "generate_catalog.py"
CATALOGUE_REEL = REPO_ROOT / "COURSE_CATALOG.generated.json"


# --- les entrees REELLES -----------------------------------------------------


def _entrees_reelles(limite: int = 12) -> list[dict]:
    """Des entrees REELLES : celles du catalogue publie du depot.

    Le catalogue commite est la sortie de l'organe sur l'arbre de reference ;
    les tests s'exercent donc sur les memes formes de donnees que la
    commande traite en production.
    """
    data = json.loads(CATALOGUE_REEL.read_text(encoding="utf-8"))
    assert isinstance(data, list) and data, "le catalogue publie est vide"
    return data[:limite]


def _entree(path: str, **kw) -> dict:
    """Une entree de catalogue, complete comme celles que l'organe produit.

    Ne sont gardes que les champs dont une DECISION depend : le chemin,
    le statut et la maturite. Les autres (-> le rendu de la page) sont
    l'affaire du module de rendu, pas de celui-ci.
    """
    e = {
        "path": path,
        "title": path.rsplit("/", 1)[-1].replace(".ipynb", ""),
        "serie": path.split("/")[0],
        "kernel": "Python 3",
        "technology": "Python",
        "status": "READY",
        "maturity": "BETA",
        "owner_logique": "po-2023",
        "requires_api": False,
    }
    e.update(kw)
    return e


def _rapport(**kw) -> dict:
    """Un rapport d'audit des renommages, comme le rend l'organe."""
    rapport = {
        "cibles": 42,
        "avant": 17,
        "apres": 25,
        "sans_revision": 3,
        "non_raccordes": ["ML/nb-zeta.ipynb", "Search/nb-eta.ipynb"],
        "orphelins": ["ML/nb-omega.ipynb"],
    }
    rapport.update(kw)
    return rapport


# --- 1. le module ne parle a personne ---------------------------------------


def _imports_de_premier_niveau(src: str) -> list[str]:
    """Les imports du module, lus par AST : la frontiere se voit sur le code."""
    trouve: list[str] = []
    for node in ast.parse(src).body:
        if isinstance(node, ast.Import):
            trouve.extend(alias.name for alias in node.names)
        elif isinstance(node, ast.ImportFrom):
            trouve.append(node.module or "")
    return trouve


def _appels(src: str) -> list[str]:
    """Les NOMMES d'appels du module, lus par AST (dernier segment)."""
    trouve: list[str] = []
    for node in ast.walk(ast.parse(src)):
        if isinstance(node, ast.Call):
            trouve.append(ast.unparse(node.func).split(".")[-1])
    return trouve


def test_le_module_ne_parle_a_ni_reseau_ni_horloge_ni_journal():
    """Un module de decision pur n'importe ni le reseau, ni l'horloge, ni le
    systeme de fichiers, ni le journal : c'est ce qui permet de le tester
    hors ligne, sur des fixtures enregistrees.

    La lecture se fait sur l'ARBRE SYNTAXTIQUE, pas sur le texte : la
    docstring du module parle de disque et d'horloge pour dire ce que le
    module ne fait PAS, et un tri par motif la confondrait avec un appel
    reel.

    Exceptions explicites : `json` (l'encodeur du catalogue -- il encode
    une chaine, il n'ouvre aucun fichier) et `dataclasses` (la forme des
    decisions rendues).
    """
    arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
    modules_interdits = {
        "time", "subprocess", "socket", "datetime", "os", "sys", "shutil",
        "pathlib", "logging", "requests", "http", "ftplib", "smtplib",
        "asyncio", "multiprocessing", "tempfile", "glob", "io", "csv",
        "urllib", "random", "secrets",
    }
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert alias.name.split(".")[0] not in modules_interdits, (
                    f"le module de decision n'importe pas {alias.name}"
                )
        elif isinstance(noeud, ast.ImportFrom):
            module = noeud.module or ""
            assert module.split(".")[0] not in modules_interdits, (
                f"le module de decision n'importe pas {module}"
            )


def test_le_module_n_appelle_personne():
    """Le module ne fait AUCUN appel exterieur : ni ecriture, ni lecture, ni
    impression, ni sous-processus.

    Le nomrie porte sur le DERNIER segment du nom appele : un appel
    `open(...)` cache derriere un attribut (`os.open`) ne passe pas.
    """
    src = MODULE_PATH.read_text(encoding="utf-8")
    appels_interdits = {
        "print", "sleep", "exit", "open", "read_text", "write_text",
        "read_bytes", "write_bytes", "run", "Popen", "system", "exists",
        "iterdir", "glob", "mkdir", "unlink", "stat", "is_file", "is_dir",
        "remove", "rmdir", "getcwd", "environ", "urlopen", "now", "today",
    }
    for nom in _appels(src):
        assert nom not in appels_interdits, f"le module de decision appelle {nom}()"


def test_le_module_ne_tient_aucun_etat_global_mutable():
    """Un etat global mutable rendrait le module dependent de l'ordre de ses
    appels : deux rendus successifs ne rendraient pas la meme chose."""
    mutables = [
        nom for nom, valeur in vars(cm).items()
        if not nom.startswith("__") and isinstance(valeur, (dict, list, set))
    ]
    assert mutables == [], f"le module tient un etat global mutable : {mutables}"


def test_les_detecteurs_voient_un_hote_de_trop():
    """Temoin NEGATIF : les deux detecteurs doivent VOIR un hote de trop.

    Sans ce temoin, un detecteur qui ne verrait rien passerait ses tests
    sans rien controler.
    """
    temoin = "import subprocess\nimport socket\n"
    assert _imports_de_premier_niveau(temoin) == ["subprocess", "socket"]
    assert "open" in _appels("open('x')\n")
    assert "print" in _appels("print('y')\n")


# --- 2. l'organe delegue, et garde les effets --------------------------------


def test_l_organe_appelle_le_module_de_decision():
    """Le module n'est pas un parallel : l'organe l'appelle.

    Ce test echoue si l'organe decide encore sur place -- il rapporterait
    alors des lignes differentes de celles que le module produit.
    """
    source = ORGAN_PATH.read_text(encoding="utf-8")
    assert "import catalog_main as catalog_cli" in source
    for appel in (
        "catalog_cli.audit_report_lines(", "catalog_cli.audit_git_failure(",
        "catalog_cli.catalog_git_failure(", "catalog_cli.merge_git_metadata(",
        "catalog_cli.scan_summary_lines(", "catalog_cli.order_entries(",
        "catalog_cli.filter_entries(", "catalog_cli.status_summary_lines(",
        "catalog_cli.publication_plan(", "catalog_cli.catalog_json_bytes(",
    ):
        assert appel in source, appel


def test_l_organe_ne_decide_plus_sur_place():
    """Les decisions extraites ne sont PLUS dans l'organe : sans cela la
    copie pourrait diverger de l'original, et le cliquet de taille
    (`scripts/ci/script_size_ceilings.d/`) ne bornerait plus rien."""
    source = ORGAN_PATH.read_text(encoding="utf-8")
    for trace in (
        'print(f"=== AUDIT DU RACCORD DES RENOMMAGES ===")',
        'print(f"renommages NON RACCORDES', 'print(f"JSON: {json_path}',
        'print(f"MD:  {md_path}', 'print(f"\\nCatalog Status Summary',
        "exclus par la regle", 'choices=["READY", "DEMO", "RESEARCH", "BROKEN"]',
        "entries.sort(", "status_counts = {}", "maturity_counts = {}",
    ):
        assert trace not in source, f"l'organe decide encore : {trace}"


def test_l_organe_garde_les_effets():
    """Ce qui parle au monde reste dans l'organe : le module pur ne lit
    aucun fichier, n'ecrit aucun fichier, n'imprime aucune ligne."""
    source = ORGAN_PATH.read_text(encoding="utf-8")
    for trace in (
        "write_bytes(", "print(", "build_git_metadata()",
        "build_forensic_metadata()", "get_head_sha()",
        "scan_all_notebooks(", "audit_rename_reconnection()",
        "_load_main_catalog()", "generate_markdown_report(entries)",
    ):
        assert trace in source, f"l'organe a perdu son effet : {trace}"


def test_l_organe_garde_la_surface_argv():
    """La surface argv ne change pas : le parseur reste dans l'organe, et
    ses valeurs admises viennent du module pur.

    C'est la preuve que le contrat de la commande -- memes options, meme
    aide, memes codes de sortie -- est intact.
    """
    source = ORGAN_PATH.read_text(encoding="utf-8")
    assert "choices=list(catalog_cli.STATUS_VALUES)" in source
    assert "choices=list(catalog_cli.MATURITY_VALUES)" in source
    assert "parser.parse_args()" in source


def test_le_vocabulaire_de_la_commande_est_ce_celui_d_avant():
    """Les statuts et les maturites filtrables sont ceux d'avant
    l'extraction : la liste fermee ne bouge pas."""
    assert cm.STATUS_VALUES == ("READY", "DEMO", "RESEARCH", "BROKEN")
    assert cm.MATURITY_VALUES == (
        "PRODUCTION", "BETA", "TEMPLATE", "ALPHA", "DRAFT")


def test_les_noms_des_artefacts_publies_sont_ceux_d_avant():
    """Les deux artefacts du catalogue portent le meme nom qu'avant."""
    assert cm.JSON_FILENAME == "COURSE_CATALOG.generated.json"
    assert cm.MARKDOWN_FILENAME == "COURSE_CATALOG.generated.md"


# --- 3. le rapport d'audit des renommages ------------------------------------


def test_le_rapport_d_audit_rend_les_lignes_dans_l_ordre():
    """L'ordre du rapport est FIXE : le lecteur compare deux passages sur le
    meme registre, et les lignes ne doivent pas se deplacer."""
    lignes = cm.audit_report_lines(_rapport())
    assert lignes[0] == "=== AUDIT DU RACCORD DES RENOMMAGES ==="
    assert lignes[1] == "cibles du registre (carnets presents) : 42"
    assert lignes[2] == (
        "AVANT -- premiere revision posterieure au renommage : 17")
    assert lignes[3] == (
        "APRES -- premiere revision posterieure au renommage : 25")
    assert lignes[4] == (
        "cibles sans aucune revision dans l'historique brut : 3")


def test_le_rapport_d_audit_compte_les_non_raccordes_et_les_orphelins():
    """Les deux listes sont comptees ET detaillees, dans l'ordre du
    registre."""
    lignes = cm.audit_report_lines(_rapport())
    assert "renommages NON RACCORDES : 2" in lignes
    assert "renommages ORPHELINS (aucun carnet actuel identifiable) : 1" in lignes
    assert "    ML/nb-zeta.ipynb" in lignes
    assert "    Search/nb-eta.ipynb" in lignes
    assert "    ML/nb-omega.ipynb" in lignes


def test_le_rapport_d_audit_avec_un_registre_vide():
    """Un registre vide donne un rapport vide, mais toujours complet : les
    six compteurs sont laissee, pas supprimes."""
    lignes = cm.audit_report_lines(_rapport(
        cibles=0, avant=0, apres=0, sans_revision=0,
        non_raccordes=[], orphelins=[]))
    assert "cibles du registre (carnets presents) : 0" in lignes
    assert "renommages NON RACCORDES : 0" in lignes
    assert "renommages ORPHELINS (aucun carnet actuel identifiable) : 0" in lignes
    assert "    " not in "\n".join(lignes)


def test_le_rapport_d_audit_preserve_l_ordre_des_chemins():
    """Le rapport ne trie pas : il rend le registre dans l'ordre ou le
    registre l'a donne."""
    lignes = cm.audit_report_lines(_rapport(
        non_raccordes=["Z/nb-z.ipynb", "A/nb-a.ipynb"]))
    assert lignes.index("    Z/nb-z.ipynb") < lignes.index("    A/nb-a.ipynb")


def test_le_rapport_d_audit_depend_seulement_des_comptes():
    """Deux registres de meme compte rendent le meme nombre de lignes : le
    rapport est une FONTE de lignes, pas une decision de tri."""
    rapport = _rapport()
    un = cm.audit_report_lines(rapport)
    autre = cm.audit_report_lines(dict(rapport))
    assert un == autre
    # sept lignes fixes (six compteurs et l'ORPHELINS) plus une ligne par
    # renommage non raccorde et une par renommage orphelin.
    assert len(un) == 7 + len(rapport["non_raccordes"]) + len(rapport["orphelins"])


# --- 4. la panne des metadonnees git -----------------------------------------


def test_la_panne_git_refuse_avec_le_code_de_sortie_2():
    """Sans les metadonnees git, la commande n'ecrit pas de catalogue : le
    code de sortie est 2, comme avant l'extraction."""
    decision = cm.catalog_git_failure("git log a echoue", allow_degraded_git=False)
    assert decision.exit_code == 2
    assert decision.continue_degraded is False


def test_la_panne_git_nomme_le_motif():
    """Le motif de la panne est nomme : « git a echoue » ne dit pas si le
    depot est absent ou si `git` manque."""
    decision = cm.catalog_git_failure("fatal: not a git repository",
                                      allow_degraded_git=False)
    assert decision.stderr_lines[0] == (
        "ERREUR: metadonnees git indisponibles -- fatal: not a git repository")


def test_la_panne_git_explique_ce_qui_serait_perdu():
    """Le refus dit CE QUE la commande perdrait : sans cette phrase, un
    operateur peut croire que le catalogue degrade reste fiable."""
    decision = cm.catalog_git_failure("panne", allow_degraded_git=False)
    assert decision.stderr_lines[1] == (
        "  Sans elles, chaque notebook perd last_validation/last_validator, "
        "scientific_review retombe a UNREVIEWED, et _merge_curated_fields "
        "restaure justement les deux champs qui auraient revele la panne "
        "(#14831). Le catalogue produit serait vert et faux."
    )


def test_sans_allow_degraded_git_la_commande_abandonne():
    """Le refus de poursuivre est explicite, et l'option a employer est
    nommee."""
    decision = cm.catalog_git_failure("panne", allow_degraded_git=False)
    assert decision.stderr_lines[2] == (
        "  Abandon sans ecrire de catalogue. Utiliser --allow-degraded-git "
        "pour generer malgre tout (hors depot git, par exemple)."
    )


def test_avec_allow_degraded_git_la_commande_poursuit():
    """L'option demandee fait poursuivre la commande : pas de code de
    sortie, et des metadonnees vides."""
    decision = cm.catalog_git_failure("panne", allow_degraded_git=True)
    assert decision.exit_code is None
    assert decision.continue_degraded is True


def test_avec_allow_degraded_git_le_refus_est_annonce_malgre_tout():
    """La poursuite en degrade n'est pas silencieuse : l'operateur doit
    savoir que le catalogue qu'il lit est sans metadonnees git."""
    decision = cm.catalog_git_failure("panne", allow_degraded_git=True)
    assert decision.stderr_lines[-1] == (
        "  --allow-degraded-git: poursuite avec des metadonnees git vides.")
    assert len(decision.stderr_lines) == 3


def test_l_audit_refuse_la_panne_git_sans_option():
    """L'audit n'a pas de mode degrade : sans registre des renommages, il
    ne peut rien dire de utile -- il echoue."""
    decision = cm.audit_git_failure("registre illisible")
    assert decision.exit_code == 2
    assert decision.continue_degraded is False
    assert decision.stderr_lines == (
        "ERREUR: metadonnees git indisponibles -- registre illisible",)


def test_la_panne_git_degrade_ne_produit_pas_de_code_de_sortie():
    """Le degrade est le SEUL cas ou la commande ne rend pas de code de
    sortie : partout ailleurs, la panne se paie."""
    degrade = cm.catalog_git_failure("panne", allow_degraded_git=True)
    strict = cm.catalog_git_failure("panne", allow_degraded_git=False)
    assert degrade.exit_code is None
    assert strict.exit_code == 2


# --- 5. la fusion des metadonnees --------------------------------------------


def test_la_fusion_attache_le_sha_de_tete_a_tous_les_carnets():
    """Le depot est un, le sha aussi : chaque carnet porte le sha de tete,
    meme ceux que seul le forensique a vus."""
    fusion = cm.merge_git_metadata(
        {"a.ipynb": {"x": 1}}, {"b.ipynb": {"y": 2}}, "sha")
    assert fusion["a.ipynb"]["head_sha"] == "sha"
    assert fusion["b.ipynb"]["head_sha"] == "sha"


def test_le_forensique_comble_un_champ_vide():
    """Le forensique ne remplit que ce qui manque : un champ git vide est
    comble, un champ git renseigne ne l'est pas."""
    fusion = cm.merge_git_metadata(
        {"a.ipynb": {"last_validation": "", "last_validator": "po-1"}},
        {"a.ipynb": {"last_validation": "2026-11-01", "scientific_review": "OK"}},
        "sha")
    assert fusion["a.ipynb"]["last_validation"] == "2026-11-01"
    assert fusion["a.ipynb"]["scientific_review"] == "OK"
    assert fusion["a.ipynb"]["last_validator"] == "po-1"


def test_le_forensique_n_ecrase_pas_un_champ_renseigne():
    """Un champ deja renseigne par git reste celui de git : le forensique
    n'est qu'un complement."""
    fusion = cm.merge_git_metadata(
        {"a.ipynb": {"scientific_review": "ASSESSED"}},
        {"a.ipynb": {"scientific_review": "FORENSIC"}},
        "sha")
    assert fusion["a.ipynb"]["scientific_review"] == "ASSESSED"


def test_le_forensique_ajoute_un_carnet_que_git_ne_connait_pas():
    """Un carnet vu par le forensique seulement n'est pas perdu : il entre
    dans les metadonnees."""
    fusion = cm.merge_git_metadata({}, {"b.ipynb": {"y": 2}}, "sha")
    assert fusion == {"b.ipynb": {"y": 2, "head_sha": "sha"}}


def test_la_fusion_ne_modifie_pas_les_dicts_recus():
    """La fusion rend un NOUVEAU dict : les sources restent intactes, et un
    appelant qui les reutilise n'est pas surpris."""
    git_meta = {"a.ipynb": {"x": 1}}
    forensic = {"a.ipynb": {"y": 2}}
    fusion = cm.merge_git_metadata(git_meta, forensic, "sha")
    assert git_meta == {"a.ipynb": {"x": 1}}
    assert forensic == {"a.ipynb": {"y": 2}}
    assert fusion is not git_meta
    assert fusion["a.ipynb"] is not git_meta["a.ipynb"]


def test_la_fusion_conserve_l_ordre_des_clefs():
    """L'ordre des cles est celui du catalogue publie : la fusion ne
    reordonne rien."""
    git_meta = {"a.ipynb": {"z": 1, "a": 2}}
    fusion = cm.merge_git_metadata(git_meta, {}, "sha")
    assert list(fusion["a.ipynb"].keys()) == ["z", "a", "head_sha"]
    fusion2 = cm.merge_git_metadata({}, {"b.ipynb": {"n": 1, "m": 2}}, "sha")
    assert list(fusion2["b.ipynb"].keys()) == ["n", "m", "head_sha"]


def test_la_fusion_d_un_registre_vide():
    """Sans source, la fusion rend un dict vide -- pas une erreur."""
    assert cm.merge_git_metadata({}, {}, "sha") == {}


def test_la_fusion_des_metadonnees_reelles():
    """La fusion sur des metadonnees REELLES (celles du catalogue publie)
    garde chaque carnet et lui attache le sha de tete."""
    git_meta = {e["path"]: {"last_validation": e.get("last_validation", "")}
                for e in _entrees_reelles(5)}
    forensic = {e["path"]: {"scientific_review": "FORENSIC"}
                for e in _entrees_reelles(3)}
    fusion = cm.merge_git_metadata(git_meta, forensic, "sha")
    assert len(fusion) == len(git_meta)
    for champs in fusion.values():
        assert champs["head_sha"] == "sha"


# --- 6. la ligne de scan ------------------------------------------------------


def test_la_ligne_de_scan_nomme_le_compte_et_les_exclusions():
    """La ligne de scan porte le compte des carnets indexes et le total des
    exclusions, et dit ou la regle est decrite."""
    lignes = cm.scan_summary_lines(12, {"research": 3})
    assert lignes[0] == (
        "Scan: 12 notebooks indexes, 3 exclus par la regle "
        "(cf scripts/notebook_tools/README.md, Catalogue)"
    )


def test_la_ligne_de_scan_totalise_les_exclusions():
    """Le total est la somme des motifs, pas le nombre de motifs."""
    lignes = cm.scan_summary_lines(5, {"research": 3, "archive": 4})
    assert "7 exclus par la regle" in lignes[0]


def test_les_motifs_sont_classes_par_compte_decroissant():
    """Le motif le plus frequent vient en premier : le lecteur voit ce qui
    pese."""
    lignes = cm.scan_summary_lines(5, {"research": 3, "archive": 12})
    assert lignes[1] == "  excluded   12  archive"
    assert lignes[2] == "  excluded    3  research"


def test_a_compte_egal_les_motifs_sont_classes_par_nom():
    """A compte egal, c'est le NOM qui departage : deux scans sur le meme
    depot rendent les memes lignes, dans le meme ordre."""
    lignes = cm.scan_summary_lines(5, {"research": 3, "archive": 3})
    assert lignes[1] == "  excluded    3  archive"
    assert lignes[2] == "  excluded    3  research"


def test_une_ligne_de_scan_sans_exclusion():
    """Sans exclusion, la ligne porte un zero -- pas un trou."""
    lignes = cm.scan_summary_lines(7, {})
    assert len(lignes) == 1
    assert "0 exclus par la regle" in lignes[0]


# --- 7. l'ordre et les filtres des entrees ------------------------------------


def test_les_entrees_sont_triees_par_chemin():
    """Le tri est par chemin : la page et le JSON decrivent le meme
    catalogue, quel que soit l'ordre de l'appelant."""
    entrees = [_entree("ML/nb-c.ipynb"), _entree("ML/nb-a.ipynb")]
    assert [e["path"] for e in cm.order_entries(entrees)] == [
        "ML/nb-a.ipynb", "ML/nb-c.ipynb"]


def test_le_tri_est_stable():
    """Deux entrees de meme chemin gardent l'ordre de l'appelant."""
    entrees = [_entree("ML/nb-a.ipynb", title="premiere"),
               _entree("ML/nb-a.ipynb", title="seconde")]
    triees = cm.order_entries(entrees)
    assert [e["title"] for e in triees] == ["premiere", "seconde"]


def test_une_entree_sans_chemin_vient_en_premier():
    """Une entree sans chemin se range en premier (chemin vide), comme
    avant l'extraction."""
    entrees = [_entree("ML/nb-a.ipynb"), {"status": "READY"}]
    assert cm.order_entries(entrees)[0] == {"status": "READY"}


def test_le_tri_des_entrees_reelles_est_deterministe():
    """Le tri des entrees REELLES est stable : deux passages rendent la
    meme suite de chemins."""
    entrees = _entrees_reelles()
    une = [e["path"] for e in cm.order_entries(entrees)]
    autre = [e["path"] for e in cm.order_entries(list(reversed(entrees)))]
    assert une == autre


def test_le_filtre_de_statut_ne_garde_que_les_bons():
    """Le filtre de statut ne garde que les entrees du statut demande."""
    entrees = [_entree("a.ipynb", status="READY"), _entree("b.ipynb", status="BROKEN")]
    retenues = cm.filter_entries(entrees, status="BROKEN")
    assert [e["path"] for e in retenues] == ["b.ipynb"]


def test_le_filtre_de_maturite_ne_garde_que_les_bons():
    """Le filtre de maturite ne garde que les entrees de la maturite
    demandee."""
    entrees = [_entree("a.ipynb", maturity="BETA"),
               _entree("b.ipynb", maturity="ALPHA")]
    retenues = cm.filter_entries(entrees, maturity="ALPHA")
    assert [e["path"] for e in retenues] == ["b.ipynb"]


def test_les_deux_filtres_sont_cumulables():
    """Les filtres s'appliquent l'un apres l'autre : le second voit les
    entrees que le premier a laissees."""
    entrees = [
        _entree("a.ipynb", status="READY", maturity="BETA"),
        _entree("b.ipynb", status="READY", maturity="ALPHA"),
        _entree("c.ipynb", status="BROKEN", maturity="ALPHA"),
    ]
    retenues = cm.filter_entries(entrees, status="READY", maturity="ALPHA")
    assert [e["path"] for e in retenues] == ["b.ipynb"]


def test_un_filtre_vide_ne_filtre_rien():
    """Pas de filtre, pas de perte : les entrees passent toutes."""
    entrees = _entrees_reelles(5)
    assert len(cm.filter_entries(entrees)) == len(entrees)


def test_une_entree_sans_statut_echoue():
    """Une entree sans statut est une donnee incomplete : elle echoue
    plutot que de disparaitre en silence du filtre."""
    with pytest.raises(KeyError):
        cm.filter_entries([{"path": "a.ipynb"}], status="READY")


# --- 8. le resume de statut (`--check`) ---------------------------------------


def test_le_resume_publie_les_quatre_statuts():
    """Les quatre statuts sont publies, dans l'ordre FIXE, meme a zero."""
    lignes = cm.status_summary_lines([])
    for i, statut in enumerate(cm.STATUS_VALUES):
        assert lignes[3 + i] == f"  {statut:<12} {0:>4}"


def test_le_resume_publie_les_cinq_maturites():
    """Les cinq maturites sont publiees, dans l'ordre FIXE, meme a zero."""
    lignes = cm.status_summary_lines([])
    for i, maturite in enumerate(cm.MATURITY_VALUES):
        assert lignes[8 + i] == f"  {maturite:<12} {0:>4}"


def test_une_entree_sans_maturite_est_comptee_sous_unknown():
    """Une entree sans maturite est comptee sous UNKNOWN : la ligne porte
    un compte, pas un trou."""
    statuts, maturites = cm.status_counts([_entree("a.ipynb")])
    assert statuts == {"READY": 1}
    assert maturites == {"BETA": 1}
    _statuts, maturites = cm.status_counts([{"status": "READY"}])
    assert maturites == {"UNKNOWN": 1}


def test_le_total_du_resume_est_le_nombre_d_entrees():
    """Le total porte la taille du catalogue -- y compris les statuts
    inconnus, qui n'ont pas de ligne."""
    entrees = [_entree("a.ipynb", status="NO_CODE", maturity="FUTUR")]
    lignes = cm.status_summary_lines(entrees)
    assert "Catalog Status Summary (1 notebooks)" in lignes
    assert lignes[-1] == f"  {'TOTAL':<12} {1:>4}"


def test_le_resume_commence_par_une_ligne_vide():
    """Le resume est separe du reste de la sortie par une ligne vide : le
    lecteur voit ou commence le resume."""
    lignes = cm.status_summary_lines([])
    assert lignes[0] == ""
    assert lignes[1] == "Catalog Status Summary (0 notebooks)"
    assert lignes[2] == "=" * 40
    assert lignes[7] == "-" * 40
    assert lignes[13] == "=" * 40


def test_les_compteurs_sont_ceux_des_entrees_reelles():
    """Les compteurs sont ceux des entrees recues : le resume ne fait pas
    son propre calcul sur une autre source."""
    entrees = _entrees_reelles(20)
    statuts, maturites = cm.status_counts(entrees)
    assert sum(statuts.values()) == len(entrees)
    assert sum(maturites.values()) == len(entrees)
    lignes = cm.status_summary_lines(entrees)
    assert lignes[-1] == f"  {'TOTAL':<12} {len(entrees):>4}"


def test_un_statut_inconnu_n_a_pas_de_ligne():
    """Un statut inconnu n'est pas publie : la liste des lignes est
    fermee, mais le total, lui, ne l'est pas."""
    entrees = [_entree("a.ipynb", status="NO_CODE")]
    lignes = cm.status_summary_lines(entrees)
    assert "NO_CODE" not in "\n".join(lignes)
    assert lignes[-1] == f"  {'TOTAL':<12} {1:>4}"


def test_le_resume_est_deterministe():
    """Deux appels sur les memes entrees rendent les memes lignes."""
    entrees = _entrees_reelles(10)
    assert cm.status_summary_lines(entrees) == cm.status_summary_lines(entrees)


# --- 9. le plan de publication ------------------------------------------------


def test_le_plan_publie_le_json_puis_la_page():
    """Par defaut, les deux artefacts sont publies, dans cet ordre."""
    plan = cm.publication_plan(
        json_path="/tmp/j.json", md_path="/tmp/p.md",
        json_only=False, md_only=False, entry_count=7)
    assert [p.kind for p in plan] == ["json", "md"]


def test_le_json_only_ne_publie_que_le_json():
    """`--json-only` ecrit le JSON seul."""
    plan = cm.publication_plan(
        json_path="/tmp/j.json", md_path="/tmp/p.md",
        json_only=True, md_only=False, entry_count=7)
    assert [p.kind for p in plan] == ["json"]


def test_le_md_only_ne_publie_que_la_page():
    """`--md-only` ecrit la page seule."""
    plan = cm.publication_plan(
        json_path="/tmp/j.json", md_path="/tmp/p.md",
        json_only=False, md_only=True, entry_count=7)
    assert [p.kind for p in plan] == ["md"]


def test_les_deux_options_ensemble_ne_publient_rien():
    """Les deux options ensemble se coupent : rien n'est ecrit, et rien
    n'est annonce."""
    plan = cm.publication_plan(
        json_path="/tmp/j.json", md_path="/tmp/p.md",
        json_only=True, md_only=True, entry_count=7)
    assert plan == []


def test_la_ligne_du_json_nome_le_fichier_et_le_compte():
    """La ligne publiee nomme le fichier et le nombre d'entrees : le
    lecteur sait ce qu'il vient d'ouvrir."""
    plan = cm.publication_plan(
        json_path="/tmp/j.json", md_path="/tmp/p.md",
        json_only=False, md_only=False, entry_count=7)
    assert plan[0].message == "JSON: /tmp/j.json (7 entries)"
    assert plan[0].path == "/tmp/j.json"


def test_la_ligne_de_la_page_nome_le_fichier():
    """La ligne de la page nomme le fichier -- avec la meme mise en forme
    qu'avant l'extraction."""
    plan = cm.publication_plan(
        json_path="/tmp/j.json", md_path="/tmp/p.md",
        json_only=False, md_only=False, entry_count=7)
    assert plan[1].message == "MD:  /tmp/p.md"


def test_le_json_publie_est_encode_en_utf8():
    """Le JSON publie est encode en UTF-8 : les titres accentues y
    survivent."""
    octets = cm.catalog_json_bytes([_entree("a.ipynb", title="Notebook ete")])
    assert isinstance(octets, bytes)
    assert "Notebook ete".encode("utf-8") in octets


def test_le_json_publie_garde_les_accents():
    """`ensure_ascii=False` : les accents restent lisibles dans le fichier
    publie, ils ne sont pas echappes en `\\uXXXX`."""
    texte = cm.catalog_json_bytes([_entree("a.ipynb", title="ete")]).decode("utf-8")
    assert "\\u00e9" not in texte


def test_le_json_publie_est_indente():
    """Le JSON publie est indente de deux espaces : il est relu par des
    humains autant que par des machines."""
    texte = cm.catalog_json_bytes([_entree("a.ipynb")]).decode("utf-8")
    assert "\n  {\n" in texte
    assert "\n    \"path\"" in texte


def test_le_json_publie_est_la_meme_chose_que_le_dictionnaire():
    """Le JSON publie se relit : il porte les memes entrees que celles
    recues."""
    entrees = _entrees_reelles(5)
    relu = json.loads(cm.catalog_json_bytes(entrees).decode("utf-8"))
    assert relu == entrees


# --- 10. le module se laisse conduire par l'organe -----------------------------


def test_le_module_se_laisse_conduire_par_l_organe():
    """Le module rend des LIGNES : l'organe les imprime. C'est la mise en
    forme de ces lignes qui fait le contrat observable.

    Ce test rejoue le chemin de l'organe -- module pur, puis impression --
    et verifie que la sortie porte bien les lignes attendues, au caractere
    pres : la ligne vide d'ouverture, le titre, le total.
    """
    lignes = cm.status_summary_lines([_entree("a.ipynb", status="READY")])
    capture = "".join(ligne + "\n" for ligne in lignes)
    assert capture.startswith("\nCatalog Status Summary (1 notebooks)\n")
    assert "  READY           1\n" in capture
    assert capture.endswith("  TOTAL           1\n")
