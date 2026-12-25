"""Tests du module pur de détection des bandeaux de sonde (#26364, tranche T7).

`scripts/notebook_tools/probe_banner_detect.py` est la COUCHE DE DÉTECTION
de l'organe `scripts/notebook_tools/environnement/strip_probe_banner.py` : il reçoit du
texte ou des structures DÉJÀ lues et rend des structures. Ce module ne parle
à PERSONNE — ni disque, ni réseau, ni horloge, ni journal, ni code de sortie ;
un test le vérifie sur son ARBRE SYNTAXIQUE, avec son témoin négatif.

Un second bloc vérifie le CONTRAT avec l'organe : les noms historiques sont
toujours exposés, ce sont les MÊMES objets que ceux du module, et l'organe ne
porte plus de copie inline des fonctions déplacées.
"""

from __future__ import annotations

import ast
import json
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[3]
TOOLS_DIR = REPO_ROOT / "scripts" / "notebook_tools"
sys.path.insert(0, str(TOOLS_DIR))

import probe_banner_detect as pbd  # noqa: E402
from environnement import strip_probe_banner as spb  # noqa: E402

MODULE_PATH = TOOLS_DIR / "probe_banner_detect.py"
ORGANE_PATH = TOOLS_DIR / "environnement" / "strip_probe_banner.py"


# --- Les fixtures : les formes MESURÉES sur les carnets réels ---------------
BANDEAU_LIGNES = [
    "\r\n",
    "<div>\r\n",
    "    <div id='sonde-adresses' style='display: none'>\r\n",
    "        The below script needs to be able to find the current output cell.\r\n",
    "    </div>\r\n",
    "    <script type='text/javascript'>\r\n",
    "async function probingAddresses() {\r\n",
    "    const addresses = await getAddresses();\r\n",
    "    loadDotnetInteractiveApi();\r\n",
    "}\r\n",
    "probingAddresses();\r\n",
    "    </script>\r\n",
    "</div>\r\n",
]

BANDEAU_JS = (
    "<div>\r\n"
    "  <script type='text/javascript'>\r\n"
    "async function probeAddresses(probingAddresses) {\r\n"
    "}\r\n"
    "function loadDotnetInteractiveApi() {\r\n"
    "    probeAddresses(['http://fe80::3256:b4d8:946e:168d%21:2051/']);\r\n"
    "}\r\n"
    "  </script>\r\n"
    "</div>\r\n"
)

DECOUVERTE_LIGNES = [
    "\r\n",
    "<div>\r\n",
    "    <div id='dotnet-interactive-this-cell-$CACHE_BUSTER$' style='display: none'>\r\n",
    "        The below script needs to be able to find the current output cell.\r\n",
    "    </div>\r\n",
    "    <script type='text/javascript'>\r\n",
    "    const rootUrl = document.baseURI;\r\n",
    "    let response = await timeout(1000, fetch(`${rootUrl}discovery`, {\r\n",
    "        method: 'POST',\r\n",
    "    }));\r\n",
    "    </script>\r\n",
    "</div>\r\n",
]

VIDE = {"output_type": "display_data", "data": {"text/html": ""}, "metadata": {}}


def _sortie(contenu="ok\r\n"):
    return {"output_type": "stream", "name": "stdout", "text": [contenu]}


def _cellule(outputs, source=None):
    return {"cell_type": "code", "source": source or ["x = 1\r\n"],
            "metadata": {}, "execution_count": 1, "outputs": outputs}


def _carnet(outputs):
    return json.dumps({"cells": [_cellule(outputs)], "metadata": {},
                       "nbformat": 4, "nbformat_minor": 5})


# --- La RECONNAISSANCE d'un bandeau — `has_banner`, `has_discovery_variant`
def test_le_bandeau_de_sonde_est_reconnu_dans_une_liste():
    """La forme on-disk (une ligne HTML par élément) est reconnue."""
    assert pbd.has_banner(BANDEAU_LIGNES) is True
    assert pbd.has_banner(BANDEAU_JS) is True


def test_un_bandeau_de_sonde_est_reconnu_sur_chaque_signature():
    """Chacune des trois signatures suffit, seule."""
    for signature in ("probeAddresses", "probingAddresses", "loadDotnetInteractiveApi"):
        assert pbd.has_banner(["<script>%s()</script>" % signature]) is True


def test_une_prose_sans_signature_n_est_pas_un_bandeau():
    """Un texte ordinaire ne porte aucune signature : pas de faux positif."""
    assert pbd.has_banner(["Hello, world.\r\n", "Juste un journal.\r\n"]) is False
    assert pbd.has_banner("") is False
    assert pbd.has_banner([]) is False


def test_une_entree_qui_n_est_ni_liste_ni_chaine_est_refusee():
    """None, un nombre ou un dict ne sont pas des blobs : False, pas d'exception."""
    for blob in (None, 42, {"key": "value"}):
        assert pbd.has_banner(blob) is False


def test_le_jeu_du_garde_flague_le_bootstrap_decouverte_apres_le_sweep():
    """Apres le sweep #23530 (residu = 0), le jeu du garde couvre la
    decouverte ; seul le jeu PROBE du stripper reste aveugle a celui-ci."""
    assert pbd.has_banner(DECOUVERTE_LIGNES) is True
    assert pbd.has_banner(DECOUVERTE_LIGNES, pbd.PROBE_SIGNATURES) is False
    assert pbd.has_discovery_variant(DECOUVERTE_LIGNES) is True


def test_le_bootstrap_decouverte_est_reconnu_dans_les_deux_formes():
    """Liste de lignes et chaîne unique : même verdict."""
    assert pbd.has_discovery_variant(DECOUVERTE_LIGNES) is True
    assert pbd.has_discovery_variant("".join(DECOUVERTE_LIGNES)) is True


def test_le_bootstrap_decouverte_se_distingue_du_bandeau_de_sonde():
    """Un bandeau de sonde seul n'est pas un bootstrap découverte."""
    assert pbd.has_discovery_variant(BANDEAU_LIGNES) is False
    assert pbd.has_discovery_variant(BANDEAU_JS) is False


def test_has_banner_accepte_un_jeu_de_signatures_explicite():
    """`signatures` est un paramètre : le garde n'est pas le seul jeu."""
    blob = ["<span>marqueur-maison</span>"]
    assert pbd.has_banner(blob) is False
    assert pbd.has_banner(blob, ("marqueur-maison",)) is True


def test_le_jeu_du_garde_est_l_union_des_deux_variantes():
    """Apres le sweep #23530 (residu discovery = 0), le garde couvre les deux
    variantes ; le stripper probe seul garde son jeu restreint."""
    assert pbd.PROBE_SIGNATURES == ("probeAddresses", "probingAddresses",
                                    "loadDotnetInteractiveApi")
    assert pbd.DISCOVERY_VARIANT_SIGNATURES == ("dotnet-interactive-this-cell",)
    assert not set(pbd.PROBE_SIGNATURES) & set(pbd.DISCOVERY_VARIANT_SIGNATURES)
    assert pbd.BANNER_SIGNATURES == (
        pbd.PROBE_SIGNATURES + pbd.DISCOVERY_VARIANT_SIGNATURES)
    assert pbd.VARIANTS["probe"] == pbd.BANNER_SIGNATURES
    assert pbd.VARIANTS["discovery"] == pbd.DISCOVERY_VARIANT_SIGNATURES
    assert pbd.VARIANTS["both"] == (
        pbd.PROBE_SIGNATURES + pbd.DISCOVERY_VARIANT_SIGNATURES)


# --- La TABLE des variantes — `variant_steps`
def test_la_variante_probe_ne_demande_que_la_sonde():
    assert pbd.variant_steps("probe") == ("probe",)


def test_la_variante_discovery_ne_demande_que_la_decouverte():
    assert pbd.variant_steps("discovery") == ("discovery",)


def test_la_variante_both_demande_les_deux_etapes_dans_l_ordre():
    """`both` : la sonde d'abord, la découverte ensuite — l'ordre historique."""
    assert pbd.variant_steps("both") == ("probe", "discovery")


def test_une_variante_inconnue_retombe_sur_probe():
    """Comme la cascade de `if` de l'organe : défaut = probe."""
    for variante in ("inconnue", "", None):
        assert pbd.variant_steps(variante) == ("probe",)


# --- L'ENVELOPPE VIDE — `is_empty_envelope`
def test_une_enveloppe_display_data_vide_est_vide():
    assert pbd.is_empty_envelope(VIDE) is True
    assert pbd.is_empty_envelope(
        {"output_type": "display_data", "data": {"text/html": "   \r\n"}}) is True


def test_une_enveloppe_en_liste_de_lignes_vides_est_vide():
    """La forme liste produite par l'ancien strip : lignes vides jointes."""
    obj = {"output_type": "display_data",
           "data": {"text/html": ["", "  ", "\r\n"]}, "metadata": {}}
    assert pbd.is_empty_envelope(obj) is True


def test_une_enveloppe_qui_porte_encore_du_texte_n_est_pas_vide():
    obj = {"output_type": "display_data",
           "data": {"text/html": ["<div>resultat</div>\r\n"]}, "metadata": {}}
    assert pbd.is_empty_envelope(obj) is False
    assert pbd.is_empty_envelope(
        {"output_type": "display_data", "data": {"text/html": "42"}}) is False


def test_une_enveloppe_qui_porte_un_autre_mime_n_est_pas_vide():
    """`data` doit porter EXACTEMENT la clé `text/html`."""
    obj = {"output_type": "display_data",
           "data": {"text/html": "", "image/png": "iVBORw0KGgo="}, "metadata": {}}
    assert pbd.is_empty_envelope(obj) is False


def test_seul_display_data_est_une_enveloppe():
    assert pbd.is_empty_envelope(_sortie()) is False
    assert pbd.is_empty_envelope(
        {"output_type": "execute_result", "data": {"text/html": ""}}) is False


def test_une_forme_qui_n_est_pas_un_dict_est_refusee():
    for obj in (None, [], "display_data", 42):
        assert pbd.is_empty_envelope(obj) is False
    assert pbd.is_empty_envelope({"output_type": "display_data"}) is False
    assert pbd.is_empty_envelope(
        {"output_type": "display_data", "data": ["text/html"]}) is False


# --- Les BORNES des listes text/html — `_find_text_html_list_bounds`
def test_les_bornes_englobent_tout_le_corps_de_la_liste():
    raw = _carnet([{"output_type": "display_data",
                    "data": {"text/html": BANDEAU_LIGNES}, "metadata": {}}])
    blocs = pbd._find_text_html_list_bounds(raw)
    assert len(blocs) == 1
    debut, fin = blocs[0]
    corps = raw[debut:fin]
    assert json.loads("[" + corps + "]") == BANDEAU_LIGNES


def test_les_crochets_dans_une_chaine_json_ne_ferment_pas_la_liste():
    """Le bandeau embarque un littéral JS `probeAddresses([...])` : le
    scanner doit rester conscient des chaînes JSON."""
    raw = _carnet([{"output_type": "display_data",
                    "data": {"text/html": [BANDEAU_JS]}, "metadata": {}}])
    blocs = pbd._find_text_html_list_bounds(raw)
    assert len(blocs) == 1
    debut, fin = blocs[0]
    assert json.loads("[" + raw[debut:fin] + "]") == [BANDEAU_JS]


def test_une_guillemet_echappee_ne_ferme_pas_la_chaine():
    element = 'ligne avec " crochet ] et guillemet \" echappe'
    raw = '{"text/html": [%s, %s]}' % (json.dumps(element), json.dumps("autre"))
    blocs = pbd._find_text_html_list_bounds(raw)
    assert len(blocs) == 1
    debut, fin = blocs[0]
    assert json.loads("[" + raw[debut:fin] + "]") == [element, "autre"]


def test_les_listes_imbriquees_ne_coupent_pas_le_corps():
    raw = '{"text/html": [["a"], ["b", ["c"]]]}'
    blocs = pbd._find_text_html_list_bounds(raw)
    assert len(blocs) == 1
    debut, fin = blocs[0]
    assert json.loads("[" + raw[debut:fin] + "]") == [["a"], ["b", ["c"]]]


def test_deux_blocs_donnent_deux_bornes_dans_l_ordre():
    premier = _carnet([{"data": {"text/html": ["un"]}}])
    second = _carnet([{"data": {"text/html": ["deux", "lignes"]}}])
    raw = premier + "\n" + second
    blocs = pbd._find_text_html_list_bounds(raw)
    assert len(blocs) == 2
    corps = [json.loads("[" + raw[d:f] + "]") for d, f in blocs]
    assert corps == [["un"], ["deux", "lignes"]]


def test_la_forme_chaine_ne_donne_aucune_borne():
    """`"text/html": "..."` n'est pas une liste : aucune borne."""
    raw = _carnet([{"data": {"text/html": BANDEAU_JS}}])
    assert pbd._find_text_html_list_bounds(raw) == []


def test_une_liste_non_fermee_ne_donne_aucune_borne():
    assert pbd._find_text_html_list_bounds('{"text/html": ["a", "b"') == []


def test_une_liste_vide_donne_une_borne_vide():
    raw = '{"text/html": []}'
    blocs = pbd._find_text_html_list_bounds(raw)
    assert blocs == [(len('{"text/html": ['), len('{"text/html": ['))]


# --- Les CORPS d'arrays JSON — `_json_array_bodies`
def test_le_corps_d_un_tableau_outputs_est_rendu():
    raw = _carnet([_sortie(), VIDE])
    corps = pbd._json_array_bodies(raw, '"outputs"')
    assert len(corps) == 1
    debut, fin = corps[0]
    assert json.loads("[" + raw[debut:fin] + "]") == [_sortie(), VIDE]


def test_les_tableaux_imbriques_ne_deplacent_pas_la_profondeur():
    raw = _carnet([{"data": {"text/html": ["a", ["b"]]}}, {"data": {}}])
    corps = pbd._json_array_bodies(raw, '"outputs"')
    assert len(corps) == 1
    debut, fin = corps[0]
    assert json.loads("[" + raw[debut:fin] + "]") == [
        {"data": {"text/html": ["a", ["b"]]}}, {"data": {}}]


def test_les_crochets_dans_une_chaine_ne_deplacent_pas_la_profondeur():
    raw = '{"outputs": [{"text": "crochet ] et [ dans une chaine"}, {"ok": true}]}'
    corps = pbd._json_array_bodies(raw, '"outputs"')
    assert len(corps) == 1
    debut, fin = corps[0]
    assert json.loads("[" + raw[debut:fin] + "]") == [
        {"text": "crochet ] et [ dans une chaine"}, {"ok": True}]


def test_une_cle_absente_ne_donne_aucun_corps():
    assert pbd._json_array_bodies('{"cells": []}', '"outputs"') == []


# --- Les SPANS de premier niveau — `_json_top_level_spans`
def test_les_spans_decoupent_les_elements_de_premier_niveau():
    corps = '{"a": 1}, {"b": [1, 2]}, "texte"'
    spans = pbd._json_top_level_spans(corps)
    assert [json.loads(corps[s:e]) for s, e in spans] == [
        {"a": 1}, {"b": [1, 2]}, "texte"]


def test_les_virgules_dans_une_chaine_ne_coupent_pas_un_element():
    corps = '{"texte": "un, deux, trois"}, {"x": 1}'
    spans = pbd._json_top_level_spans(corps)
    assert len(spans) == 2
    assert json.loads(corps[spans[0][0]:spans[0][1]]) == {"texte": "un, deux, trois"}


def test_un_dernier_element_sans_virgule_finale_est_rendu():
    corps = '{"a": 1},     {"b": 2}'
    spans = pbd._json_top_level_spans(corps)
    assert len(spans) == 2
    assert json.loads(corps[spans[-1][0]:spans[-1][1]]) == {"b": 2}


def test_un_corps_vide_ou_blanc_ne_donne_aucun_span():
    assert pbd._json_top_level_spans("") == []
    assert pbd._json_top_level_spans("  \n  ") == []


# --- Le RETRAIT des enveloppes vides — `_drop_empty_envelopes`
def test_une_enveloppe_entre_deux_sorties_est_retiree():
    raw = _carnet([_sortie("premier\r\n"), VIDE, _sortie("dernier\r\n")])
    texte, supprimees = pbd._drop_empty_envelopes(raw)
    assert supprimees == 1
    assert json.loads(texte)["cells"][0]["outputs"] == [
        _sortie("premier\r\n"), _sortie("dernier\r\n")]


def test_une_enveloppe_en_derniere_position_emporte_la_virgule():
    """Branche `head` : la virgule qui précède part avec l'enveloppe."""
    raw = _carnet([_sortie("seul\r\n"), VIDE])
    texte, supprimees = pbd._drop_empty_envelopes(raw)
    assert supprimees == 1
    assert json.loads(texte)["cells"][0]["outputs"] == [_sortie("seul\r\n")]


def test_une_enveloppe_seule_donne_un_tableau_vide():
    """Branche `only` : le tableau reste valide, sans ligne fantôme."""
    raw = _carnet([VIDE])
    texte, supprimees = pbd._drop_empty_envelopes(raw)
    assert supprimees == 1
    assert json.loads(texte)["cells"][0]["outputs"] == []


def test_deux_enveloppes_adjacentes_sont_toutes_deux_retirees():
    raw = _carnet([_sortie("a\r\n"), VIDE, VIDE, _sortie("b\r\n")])
    texte, supprimees = pbd._drop_empty_envelopes(raw)
    assert supprimees == 2
    assert json.loads(texte)["cells"][0]["outputs"] == [
        _sortie("a\r\n"), _sortie("b\r\n")]


def test_sans_enveloppe_vide_le_texte_est_rendu_identique():
    raw = _carnet([_sortie(), {"output_type": "display_data",
                               "data": {"text/html": "<div>ok</div>"}}])
    texte, supprimees = pbd._drop_empty_envelopes(raw)
    assert (texte, supprimees) == (raw, 0)


def test_une_sortie_qui_porte_un_autre_mime_n_est_pas_retiree():
    garde = {"output_type": "display_data",
             "data": {"text/html": "", "text/plain": ["42"]}, "metadata": {}}
    raw = _carnet([garde, _sortie()])
    texte, supprimees = pbd._drop_empty_envelopes(raw)
    assert supprimees == 0
    assert json.loads(texte)["cells"][0]["outputs"][0] == garde


def test_le_retrait_est_idempotent():
    raw = _carnet([_sortie(), VIDE])
    une_fois, _ = pbd._drop_empty_envelopes(raw)
    deux_fois, supprimees = pbd._drop_empty_envelopes(une_fois)
    assert supprimees == 0
    assert deux_fois == une_fois


def test_un_tableau_outputs_vide_reste_intact():
    raw = _carnet([])
    texte, supprimees = pbd._drop_empty_envelopes(raw)
    assert (texte, supprimees) == (raw, 0)
    assert json.loads(texte)["cells"][0]["outputs"] == []


# --- Le GARDE du bloc div unique — `_is_single_div_block`
def test_le_bootstrap_decouverte_est_un_bloc_div_unique():
    assert pbd._is_single_div_block(DECOUVERTE_LIGNES) is True
    assert pbd._is_single_div_block("".join(DECOUVERTE_LIGNES)) is True


def test_le_bandeau_de_sonde_avec_div_imbrique_est_un_bloc_unique():
    assert pbd._is_single_div_block(BANDEAU_LIGNES) is True


def test_un_resultat_ajoute_hors_du_div_est_refuse():
    """Le tableau hors du bloc racine refuse le retrait (contenu réel)."""
    pollue = list(DECOUVERTE_LIGNES) + ["<table>resultat</table>\r\n"]
    assert pbd._is_single_div_block(pollue) is False


def test_deux_divs_voisins_ne_sont_pas_un_bloc_unique():
    html = ["<div>un</div>\r\n", "<div>deux</div>\r\n"]
    assert pbd._is_single_div_block(html) is False


def test_un_div_non_ferme_n_est_pas_un_bloc_unique():
    assert pbd._is_single_div_block("<div><span>ouvert") is False


def test_un_texte_sans_div_est_refuse():
    assert pbd._is_single_div_block(["<p>juste un paragraphe</p>"]) is False
    assert pbd._is_single_div_block("") is False


def test_une_forme_qui_n_est_pas_un_texte_est_refusee():
    for html in (None, 42, {"text/html": "<div></div>"}):
        assert pbd._is_single_div_block(html) is False


def test_les_blancs_autour_du_bloc_ne_le_rompent_pas():
    html = "  \r\n<div>bloc</div>\r\n  "
    assert pbd._is_single_div_block(html) is True


# --- La PURETÉ, lue sur l'ARBRE SYNTAXIQUE --------------------------------
MODULES_INTERDITS = {
    "os", "sys", "io", "pathlib", "subprocess", "socket", "time", "datetime",
    "logging", "random", "tempfile", "shutil", "glob", "urllib", "http",
    "requests", "threading", "multiprocessing", "pickle", "sqlite3",
    "importlib", "inspect", "signal", "platform",
}

APPELS_INTERDITS = {
    "print", "open", "input", "exit", "quit", "eval", "exec", "compile",
    "breakpoint", "__import__", "system", "run", "Popen", "sleep",
    "read_text", "write_text", "read_bytes", "write_bytes", "resolve",
    "exists", "is_file", "is_dir", "mkdir", "unlink", "rmdir", "rename",
    "replace", "iterdir", "rglob", "glob", "stat", "now", "today", "utcnow",
    "monotonic", "perf_counter", "getLogger", "urlopen", "request",
}


def _violations(source: str) -> list[str]:
    """Les fautes de pureté d'un code source, lues sur son AST."""
    fautes: list[str] = []
    arbre = ast.parse(source)
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                if alias.name.split(".")[0] in MODULES_INTERDITS:
                    fautes.append(f"import {alias.name}")
        elif isinstance(noeud, ast.ImportFrom):
            if (noeud.module or "").split(".")[0] in MODULES_INTERDITS:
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
    # porter que des définitions, des imports et des affectations.
    permis = (ast.Import, ast.ImportFrom, ast.Assign, ast.AnnAssign,
              ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)
    for noeud in arbre.body:
        if isinstance(noeud, ast.Expr):
            constante = (isinstance(noeud.value, ast.Constant)
                         and isinstance(noeud.value.value, str))
            if not constante:
                fautes.append(f"effet au niveau module (ligne {noeud.lineno})")
        elif not isinstance(noeud, permis):
            fautes.append(f"noeud inattendu au niveau module (ligne {noeud.lineno})")
    return fautes


def test_le_module_ne_parle_a_personne():
    """Ni réseau, ni horloge, ni disque, ni journal — sur l'ARBRE."""
    fautes = _violations(MODULE_PATH.read_text(encoding="utf-8"))
    assert not fautes, "le module n'est plus pur : %s" % ", ".join(fautes)


def test_le_module_n_importe_que_les_outils_purs():
    """Les seuls imports du module sont `json` et `re` — rien d'autre."""
    arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
    importes = set()
    for noeud in arbre.body:
        if isinstance(noeud, ast.Import):
            importes.update(alias.name for alias in noeud.names)
        elif isinstance(noeud, ast.ImportFrom):
            importes.add(noeud.module or "")
    assert importes == {"__future__", "json", "re"}


def test_le_module_n_importe_jamais_l_organe():
    """La flèche est à sens unique : pas de boucle organe <-> module."""
    arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "strip_probe_banner" not in alias.name
        if isinstance(noeud, ast.ImportFrom):
            assert "strip_probe_banner" not in (noeud.module or "")


def test_le_module_ne_rend_aucun_code_de_sortie():
    """Un module propose : l'organe rend les codes de sortie."""
    for nom in dir(pbd):
        objet = getattr(pbd, nom)
        if nom.startswith("_") or not callable(objet) or isinstance(objet, type):
            continue
        assert not getattr(objet, "__module__", "").startswith("sys"), nom


def test_le_detecteur_de_purete_mord():
    """TEMOIN NÉGATIF : le détecteur doit voir une faute quand il y en a une.

    Sans ce témoin, le test de pureté ne distingue pas « aucune faute » d'un
    « détecteur aveugle ».
    """
    fautes = _violations(
        "import subprocess\n"
        "def a():\n"
        "    with open('x') as f:\n"
        "        return f.read()\n"
        "def b():\n"
        "    subprocess.run([])\n"
        "print('au niveau module')\n"
    )
    for attendu in ("import subprocess", "appel open()", "acces subprocess.run",
                    "effet au niveau module (ligne 7)"):
        assert attendu in fautes


def test_le_module_est_deterministe():
    """Mêmes entrées, mêmes sorties : rien ne vient de l'extérieur."""
    raw = _carnet([_sortie(), VIDE, _sortie("fin\r\n")])
    assert pbd._drop_empty_envelopes(raw) == pbd._drop_empty_envelopes(raw)
    assert pbd._find_text_html_list_bounds(raw) == pbd._find_text_html_list_bounds(raw)


# --- Le CONTRAT avec l'organe ---------------------------------------------
NOMS_DEPLACES = (
    "has_banner", "has_discovery_variant", "is_empty_envelope",
    "_json_array_bodies", "_json_top_level_spans", "_drop_empty_envelopes",
    "_find_text_html_list_bounds", "_is_single_div_block",
)


def test_l_organe_expose_les_noms_extraits():
    """Les noms historiques restent accessibles depuis l'organe."""
    for nom in NOMS_DEPLACES:
        assert hasattr(spb, nom), nom
    for nom in ("BANNER_SIGNATURES", "DISCOVERY_VARIANT_SIGNATURES",
                "PROBE_SIGNATURES", "VARIANTS"):
        assert hasattr(spb, nom), nom


def test_l_organe_expose_les_memes_objets_que_le_module():
    """L'organe et le module partagent les MÊMES objets : pas de doublon."""
    for nom in NOMS_DEPLACES:
        assert getattr(spb, nom) is getattr(pbd, nom), nom
    assert spb.BANNER_SIGNATURES is pbd.BANNER_SIGNATURES
    assert spb.DISCOVERY_VARIANT_SIGNATURES is pbd.DISCOVERY_VARIANT_SIGNATURES
    assert spb.PROBE_SIGNATURES is pbd.PROBE_SIGNATURES
    assert spb.VARIANTS is pbd.VARIANTS
    assert spb.variant_steps is pbd.variant_steps


def test_l_organe_ne_redefinit_plus_les_fonctions_deplacees():
    """ANTI-DRIFT : l'organe ne doit plus porter de copie des fonctions."""
    arbre = ast.parse(ORGANE_PATH.read_text(encoding="utf-8"))
    definies = {n.name for n in arbre.body if isinstance(n, ast.FunctionDef)}
    for nom in NOMS_DEPLACES:
        assert nom not in definies, (
            f"{nom} est encore défini dans l'organe : c'est une copie "
            "inline, elle se dériverait du module")


def test_l_organe_ne_redefinit_plus_les_constantes_deplacees():
    """Les ensembles de signatures ne sont plus réécrits dans l'organe."""
    arbre = ast.parse(ORGANE_PATH.read_text(encoding="utf-8"))
    assignes = set()
    for n in arbre.body:
        if isinstance(n, ast.Assign):
            for cible in n.targets:
                if isinstance(cible, ast.Name):
                    assignes.add(cible.id)
    for nom in ("BANNER_SIGNATURES", "DISCOVERY_VARIANT_SIGNATURES",
                "PROBE_SIGNATURES", "VARIANTS"):
        assert nom not in assignes, nom


def test_l_organe_garde_les_dispatcheurs_impurs():
    """`strip_banner_in_place` et `count_banner_units` ouvrent le carnet :
    elles restent dans l'organe, et délèguent la table des variantes."""
    arbre = ast.parse(ORGANE_PATH.read_text(encoding="utf-8"))
    definies = {n.name for n in arbre.body if isinstance(n, ast.FunctionDef)}
    assert "strip_banner_in_place" in definies
    assert "count_banner_units" in definies


def test_les_dispatcheurs_de_l_organe_suivent_le_module(tmp_path):
    """Sur un carnet réel, les variantes de l'organe passent par le module."""
    carnet = tmp_path / "sonde.ipynb"
    carnet.write_text(_carnet([{"output_type": "display_data",
                                "data": {"text/html": BANDEAU_LIGNES},
                                "metadata": {}},
                               {"output_type": "display_data",
                                "data": {"text/html": DECOUVERTE_LIGNES},
                                "metadata": {}}]), encoding="utf-8")
    assert spb.count_banner_units(str(carnet), "probe") == 3
    assert spb.count_banner_units(str(carnet), "discovery") == 1
    assert spb.count_banner_units(str(carnet), "both") == 4
    # Variante inconnue : même repli que `variant_steps`, donc probe.
    assert spb.count_banner_units(str(carnet), "inconnue") == 3


def test_la_suppression_d_un_bandeau_passe_par_le_module(tmp_path):
    """`strip_banner_in_place` réécrit le carnet ; la décision est du module."""
    carnet = tmp_path / "sonde.ipynb"
    carnet.write_text(_carnet([{"output_type": "display_data",
                                "data": {"text/html": DECOUVERTE_LIGNES},
                                "metadata": {}},
                               _sortie()]), encoding="utf-8")
    assert spb.strip_banner_in_place(str(carnet), "discovery") == (1, 1)
    restant = json.loads(carnet.read_text(encoding="utf-8"))
    assert restant["cells"][0]["outputs"] == [_sortie()]
