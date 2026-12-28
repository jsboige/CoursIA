#!/usr/bin/env python3
"""La COUCHE D'ANALYSE des identifiants cites (#26364, tranche T7).

scripts/bibliography/cited_identifiers_analyse.py porte la part qui DECIDE de
l'organe scripts/bibliography/scan_cited_identifiers.py : formes capturees et
nettoyage des DOI, extraction des occurrences, ancrage des lignes de
catalogue, jointure du gisement cite, normalisation des titres, lecture des
reponses Atom arXiv et des fiches Crossref / DataCite, verdicts de detention,
colonnes des tables A1 et avertissement de catalogue vide. Le module est PUR :
ni disque, ni reseau, ni horloge, ni journal ; il n'importe jamais l'organe.

Ce fichier verifie quatre choses :

- le CONTRAT DE PURETE, sur l'ARBRE SYNTAXTIQUE du module, avec un TEMOIN
  NEGATIF qui prouve que le controle rougit sur un module sabote ;
- le RACCORDEMENT : l'organe importe les noms deplaces et n'en redefinit
  aucun, et les fonctions impures restent dans l'organe ;
- le COMPORTEMENT du module, cas par cas ;
- le FAIT que l'organe continue d'exposer tous les noms deplaces.

Run: python -m pytest scripts/tests/test_cited_identifiers_analyse.py -q
"""
from __future__ import annotations

import ast
import sys
from pathlib import Path

TESTS = Path(__file__).resolve().parent
SCRIPTS = TESTS.parent
MODULE_PATH = SCRIPTS / "bibliography" / "cited_identifiers_analyse.py"
ORGANE_PATH = SCRIPTS / "bibliography" / "scan_cited_identifiers.py"

for _dossier in (SCRIPTS, SCRIPTS / "bibliography"):
    if str(_dossier) not in sys.path:
        sys.path.insert(0, str(_dossier))

import cited_identifiers_analyse as analyse  # noqa: E402
import scan_cited_identifiers as organe  # noqa: E402

FONCTIONS_DEPLACEES = (
    "_nettoyer_doi", "_doi_valide", "normaliser_arxiv", "cle_arxiv",
    "_contexte", "extraire", "_identifiant_valide", "_ancrer",
    "table_du_gisement", "normaliser_texte", "_parser_arxiv",
    "fiche_crossref_depuis_json", "fiche_datacite_depuis_json",
    "_titre_du_fichier", "_rapprocher_titre", "statuts_resolus",
    "preparer_table_csv", "avertir_si_catalogues_vides",
)

CLASSES_DEPLACEES = ("Occurrence", "Entree")

CONSTANTES_DEPLACEES = (
    "ARXIV_URL_RE", "ARXIV_TAMPON_RE", "ARXIV_LEGACY_RE", "DOI_MARQUE_RE",
    "DOI_NU_RE", "ARXIV_NU_RE", "RAYON_CONTEXTE",
)

NOMS_DEPLACES = FONCTIONS_DEPLACEES + CLASSES_DEPLACEES + CONSTANTES_DEPLACEES

#: Fonctions du perimetre candidat qui sont IMPURES : elles restent dans
#: l'organe (lecture de fichiers, reseau, cache, ecriture, sortie, main).
IMPURES_RESTEES = (
    "census", "charger_catalogue", "resoudre_arxiv", "resoudre_dois",
    "inventaire_gisement", "fichiers_a_balayer", "texte_notebook",
    "_ecrire_csv", "_ecrire_cache", "_charger_cache", "_appliquer_resolution",
    "_fiche_crossref", "_fiche_datacite", "_ecrire_table_csv", "_lot_arxiv",
    "_fetcher_par_defaut", "_catalogues_par_defaut", "_racine_depot", "main",
)

# --- Le contrat de purete, sur l'ARBRE SYNTAXTIQUE --------------------------

#: `pathlib` n'est pas interdit : `Path(nom).stem` est une operation de
#: chaine pure. Ses lectures de disque, elles, sont interdites ci-dessous.
MODULES_INTERDITS = {
    "os", "sys", "subprocess", "socket", "urllib", "requests", "http",
    "logging", "io", "tempfile", "shutil", "time", "datetime",
    "ftplib", "smtplib", "sqlite3", "pickle", "asyncio", "signal",
    "threading", "uuid", "secrets", "random", "csv",
}
APPELS_INTERDITS = {
    "open", "print", "exec", "eval", "compile", "input", "sleep", "system",
    "run", "Popen", "urlopen", "urlretrieve", "getLogger", "read_text",
    "write_text", "read_bytes", "write_bytes", "mkdir", "unlink", "rmtree",
    "remove", "rename", "now", "utcnow", "today", "time", "monotonic",
    "exists", "is_dir", "is_file", "is_symlink", "is_absolute", "glob",
    "rglob", "iterdir", "readlink", "touch", "chmod", "stat", "lstat",
    "resolve", "absolute", "cwd", "home", "walk", "listdir", "scandir",
    "parse", "iterparse", "exit",
}


def _impuretes(source: str) -> list[str]:
    """Les manquements au contrat de purete d'un source, sur son AST."""
    fautes: list[str] = []
    for noeud in ast.walk(ast.parse(source)):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                if alias.name.split(".")[0] in MODULES_INTERDITS:
                    fautes.append("import " + alias.name)
        elif isinstance(noeud, ast.ImportFrom):
            if (noeud.module or "").split(".")[0] in MODULES_INTERDITS:
                fautes.append("import " + (noeud.module or ""))
        elif isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            base = nom.rsplit(".", 1)[-1]
            if nom == "re.compile":
                continue
            if nom in APPELS_INTERDITS or base in APPELS_INTERDITS:
                fautes.append("appel " + nom)
    return fautes


def test_le_module_ne_fait_aucun_effet_sur_son_arbre_syntaxique():
    faites = _impuretes(MODULE_PATH.read_text(encoding="utf-8"))
    assert faites == [], "le module de decision n'est pas pur : " + ", ".join(faites)


def test_le_controle_de_purete_rougit_sur_un_module_sabote():
    """TEMOIN NEGATIF : un module qui imprime, ouvre ou importe os rougit."""
    source_impure = (
        "import os\n"
        "from pathlib import Path\n"
        "def f(chemin):\n"
        "    print(chemin)\n"
        "    Path(chemin).read_text()\n"
        "    os.getcwd()\n"
    )
    fautes = _impuretes(source_impure)
    assert any("import os" in f for f in fautes)
    assert any("print" in f for f in fautes)
    assert any("read_text" in f for f in fautes)
    assert _impuretes("def f(x):\n    return x + 1\n") == []


def test_le_module_ne_depend_pas_de_l_organe():
    for noeud in ast.walk(ast.parse(MODULE_PATH.read_text(encoding="utf-8"))):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert alias.name.split(".")[0] != "scan_cited_identifiers"
        elif isinstance(noeud, ast.ImportFrom):
            module = (noeud.module or "").split(".")[0]
            assert module != "scan_cited_identifiers"


def test_le_module_ne_tient_aucun_etat_global():
    for noeud in ast.parse(MODULE_PATH.read_text(encoding="utf-8")).body:
        cible = None
        if isinstance(noeud, ast.Assign):
            cibles = noeud.targets
        elif isinstance(noeud, ast.AnnAssign):
            cibles = [noeud.target]
        else:
            continue
        for cible in cibles:
            assert not isinstance(cible, ast.Name) or cible.id.isupper(), (
                "le module de decision tient un etat global : " + str(cible))


def test_le_module_ne_porte_que_des_definitions_et_des_constantes():
    for noeud in ast.parse(MODULE_PATH.read_text(encoding="utf-8")).body:
        assert isinstance(noeud, (
            ast.Module, ast.Expr, ast.Import, ast.ImportFrom, ast.Assign,
            ast.AnnAssign, ast.FunctionDef, ast.ClassDef,
        )), "noeud inattendu au niveau module : " + type(noeud).__name__
        if isinstance(noeud, ast.Expr):
            assert isinstance(noeud.value, ast.Constant), (
                "une expression executee au niveau module")


# --- Le raccordement organe <-> module --------------------------------------

def _arbre_organe() -> ast.Module:
    return ast.parse(ORGANE_PATH.read_text(encoding="utf-8"))


def test_l_organe_ne_redefinit_aucune_fonction_deplacee():
    redefinies = {
        noeud.name for noeud in _arbre_organe().body
        if isinstance(noeud, (ast.FunctionDef, ast.AsyncFunctionDef))
        and noeud.name in FONCTIONS_DEPLACEES
    }
    assert redefinies == set(), (
        "l'organe redefinit des fonctions deplacees : "
        + ", ".join(sorted(redefinies)))


def test_l_organe_ne_redefinit_ni_classe_ni_constante_deplacee():
    arbre = _arbre_organe()
    classes = {
        noeud.name for noeud in arbre.body
        if isinstance(noeud, ast.ClassDef) and noeud.name in CLASSES_DEPLACEES
    }
    constantes: set[str] = set()
    for noeud in arbre.body:
        if isinstance(noeud, ast.Assign):
            for cible in noeud.targets:
                if isinstance(cible, ast.Name) and cible.id in CONSTANTES_DEPLACEES:
                    constantes.add(cible.id)
        elif isinstance(noeud, ast.AnnAssign) and isinstance(noeud.target, ast.Name):
            if noeud.target.id in CONSTANTES_DEPLACEES:
                constantes.add(noeud.target.id)
    assert classes == set(), "l'organe redefinit des classes deplacees : " + str(classes)
    assert constantes == set(), "l'organe redefinit des constantes deplacees : " + str(constantes)


def test_l_organe_importe_tous_les_noms_deplaces():
    importes: set[str] = set()
    for noeud in _arbre_organe().body:
        if (isinstance(noeud, ast.ImportFrom)
                and noeud.module == "cited_identifiers_analyse"):
            importes.update(alias.name for alias in noeud.names)
    manquants = set(NOMS_DEPLACES) - importes
    assert manquants == set(), (
        "l'organe n'importe pas du module : " + ", ".join(sorted(manquants)))


def test_l_organe_expose_tous_les_noms_deplaces():
    absents = [nom for nom in NOMS_DEPLACES if not hasattr(organe, nom)]
    assert absents == [], "l'organe n'expose plus : " + ", ".join(absents)
    assert organe.extraire is analyse.extraire
    assert organe.statuts_resolus is analyse.statuts_resolus
    assert organe.ARXIV_NU_RE is analyse.ARXIV_NU_RE


def test_les_fonctions_impures_restent_dans_l_organe():
    noms_organe = {
        noeud.name for noeud in _arbre_organe().body
        if isinstance(noeud, (ast.FunctionDef, ast.AsyncFunctionDef))
    }
    for nom in IMPURES_RESTEES:
        assert nom in noms_organe, "l'organe a perdu la mesure " + nom
        assert not hasattr(analyse, nom), (
            "le module pur ne doit pas porter la fonction impure " + nom)


# --- Nettoyage et validation des DOI ----------------------------------------

class TestNettoyageDoi:
    def test_residu_markdown_tronque(self):
        assert analyse._nettoyer_doi(
            "10.4230/dagrep.9.2.27](https://doi.org/10.4230/dagrep.9.2.27)"
        ) == "10.4230/dagrep.9.2.27"

    def test_parenthese_interne_conservee(self):
        assert analyse._nettoyer_doi("10.1016/0304-4068(74)90217-3") == (
            "10.1016/0304-4068(74)90217-3")

    def test_parenthese_fermante_de_ponctuation_retiree(self):
        assert analyse._nettoyer_doi("10.1073/pnas.1210467109)") == (
            "10.1073/pnas.1210467109")

    def test_ponctuation_terminale_et_asterisque_retires(self):
        assert analyse._nettoyer_doi("10.64898/2026.01.28.702361*") == (
            "10.64898/2026.01.28.702361")
        assert analyse._nettoyer_doi("  10.1000/abc123.,;: ") == "10.1000/abc123"

    def test_doi_ramene_en_minuscules(self):
        assert analyse._nettoyer_doi("10.1109/CVPR.2016.90") == "10.1109/cvpr.2016.90"

    def test_doi_valide_filtre_les_placeholders(self):
        assert analyse._doi_valide("10.1000/xyz123")
        assert not analyse._doi_valide("10.1002/...")
        assert not analyse._doi_valide("10.1000/x")
        assert not analyse._doi_valide("10.1000/,,,,")
        assert not analyse._doi_valide("sans-slash")


# --- Identifiants arXiv et extraction ---------------------------------------

class TestExtraction:
    def _ids(self, occurrences):
        return {(o.type_id, o.identifiant) for o in occurrences}

    def test_formes_tampon_url_legacy_et_version(self):
        texte = ("arXiv:2401.05375 (https://arxiv.org/abs/2401.05375) "
                 "puis arXiv:cs/0011047 et arXiv:1706.03762v3")
        trouvees = analyse.extraire(texte, "a.ipynb")
        ids = self._ids(trouvees)
        assert ("arxiv", "2401.05375") in ids
        assert ("arxiv", "cs/0011047") in ids
        assert ("arxiv", "1706.03762") in ids
        formes = {o.forme for o in trouvees if o.identifiant == "2401.05375"}
        assert {"tampon", "url"} <= formes

    def test_doi_marque_et_nu(self):
        trouvees = analyse.extraire("DOI: 10.1000/xyz123 puis 10.1000/abc456", "a.md")
        ids = self._ids(trouvees)
        assert ("doi", "10.1000/xyz123") in ids
        assert ("doi", "10.1000/abc456") in ids
        marquees = {o.identifiant: o.confiance for o in trouvees if o.forme == "doi_marque"}
        nues = {o.identifiant: o.confiance for o in trouvees if o.forme == "doi_nu"}
        assert marquees == {"10.1000/xyz123": "elevee"}
        assert nues["10.1000/abc456"] == "standard"

    def test_doi_parentheses_interne_gardee_fermante_retiree(self):
        trouvees = analyse.extraire(
            "doi:10.1016/0304-4068(74)90217-3 et DOI: 10.1073/pnas.1210467109)", "a.md")
        assert ("doi", "10.1016/0304-4068(74)90217-3") in self._ids(trouvees)
        assert ("doi", "10.1073/pnas.1210467109)") not in self._ids(trouvees)
        assert ("doi", "10.1073/pnas.1210467109") in self._ids(trouvees)

    def test_doi_placeholder_rejete(self):
        assert self._ids(analyse.extraire("Voir 10.1002/... ou 10.1000/x", "a.md")) == set()

    def test_forme_nue_arxiv_exclue_par_defaut_puis_sur_demande(self):
        assert self._ids(analyse.extraire("modele 2401.05375", "a.md")) == set()
        trouvees = analyse.extraire("modele 2401.05375", "a.md", nu_arxiv=True)
        assert ("arxiv", "2401.05375") in self._ids(trouvees)
        assert trouvees[0].confiance == "standard"
        assert trouvees[0].forme == "nu"

    def test_occurrence_porte_fichier_et_contexte_borne(self):
        texte = "x" * 300 + " arXiv:2401.05375 " + "y" * 300
        occurrence = analyse.extraire(texte, "fichier.md")[0]
        assert isinstance(occurrence, analyse.Occurrence)
        assert occurrence.fichier == "fichier.md"
        assert len(occurrence.contexte) <= analyse.RAYON_CONTEXTE
        assert occurrence.contexte.endswith("...")

    def test_identifiant_valide(self):
        assert analyse._identifiant_valide("2401.05375")
        assert analyse._identifiant_valide("10.1000/xyz123")
        assert not analyse._identifiant_valide("")
        assert not analyse._identifiant_valide("abc")
        assert not analyse._identifiant_valide("2401.05")

    def test_normalisation_arxiv(self):
        assert analyse.normaliser_arxiv(" 2401.05375V3 ") == "2401.05375"
        assert analyse.normaliser_arxiv("CS/0011047") == "cs/0011047"
        assert analyse.cle_arxiv("cs/0011047") == "0011047"
        assert analyse.cle_arxiv("cs/0011047v2") == "0011047"


# --- Ancrage du catalogue et table du gisement ------------------------------

def _champs_ligne(chemin, type_id, identifiant, source="nom_fichier",
                  confiance="elevee", contexte="tranche"):
    return [chemin, type_id, identifiant, source, confiance, contexte]


class TestCatalogue:
    def test_ligne_bien_formee_non_reparee(self):
        enregistrement = analyse._ancrer(_champs_ligne("x.pdf", "arxiv", "2401.05375"))
        assert enregistrement["chemin_gisement"] == "x.pdf"
        assert enregistrement["type_id"] == "arxiv"
        assert enregistrement["id"] == "2401.05375"
        assert enregistrement["source_extraction"] == "nom_fichier"
        assert enregistrement["confiance"] == "elevee"
        assert enregistrement["contexte"] == "tranche"
        assert enregistrement["repare"] is False

    def test_ligne_decalee_par_virgule_reancre_par_la_queue(self):
        # La virgule non quotee du chemin a produit un champ de plus : toutes
        # les colonnes sont decalees d'un rang.
        champs = [
            "Consciousness\\2024 - Assembly Theory (arXiv 2403.06629v6",
            " OA).pdf", "arxiv", "2403.06629", "nom_fichier", "elevee",
            "tranche IIT",
        ]
        enregistrement = analyse._ancrer(champs)
        assert enregistrement["chemin_gisement"].endswith("(arXiv 2403.06629v6, OA).pdf")
        assert enregistrement["id"] == "2403.06629"
        assert enregistrement["repare"] is True

    def test_ligne_malformee_ou_vide(self):
        assert analyse._ancrer([]) is None
        assert analyse._ancrer(["x.pdf", " OA).pdf", "2403.06629"]) is None

    def _entree(self, identifiant, type_id="arxiv"):
        entree = analyse.Entree(type_id=type_id, identifiant=identifiant)
        entree.formes = {"tampon"}
        entree.fichiers = {"a.ipynb"}
        entree.occurrences = 3
        entree.exemple_fichier = "a.ipynb"
        entree.exemple_contexte = "arXiv:" + identifiant
        return entree

    def test_table_du_gisement_classe_trie_et_joint_par_cle(self):
        entrees = {
            ("arxiv", "1706.03762"): self._entree("1706.03762"),
            ("arxiv", "cs/0011047"): self._entree("cs/0011047"),
            ("doi", "10.1000/xyz123"): self._entree("10.1000/xyz123", "doi"),
        }
        index = {
            ("arxiv", "0011047"): {
                "chemin_gisement": "ML/x.pdf", "source_extraction": "nom_fichier",
                "confiance": "elevee"},
        }
        lignes = analyse.table_du_gisement(entrees, index)
        par_id = {ligne["id"]: ligne for ligne in lignes}
        assert par_id["cs/0011047"]["statut"] == "DETENU_CATALOGUE"
        assert par_id["cs/0011047"]["chemin_gisement"] == "ML/x.pdf"
        assert par_id["1706.03762"]["statut"] == "ABSENT_CATALOGUE"
        assert par_id["1706.03762"]["chemin_gisement"] == ""
        assert par_id["1706.03762"]["nb_fichiers"] == 1
        assert par_id["1706.03762"]["nb_occurrences"] == 3
        assert par_id["1706.03762"]["formes"] == "tampon"
        assert [ligne["id"] for ligne in lignes] == [
            "1706.03762", "cs/0011047", "10.1000/xyz123"]

    def test_table_du_gisement_sans_entree(self):
        assert analyse.table_du_gisement({}, {}) == []


# --- Gisement : normalisation, découpe et rapprochement ---------------------

class TestGisement:
    def test_normaliser_texte(self):
        assert analyse.normaliser_texte("Attention Is All You Need!") == (
            "attention is all you need")
        assert analyse.normaliser_texte("Génération  dactylique") == (
            "generation dactylique")

    def test_titre_du_fichier(self):
        assert analyse._titre_du_fichier(
            "2017 - Vaswani et al. - Attention is All you need.pdf") == (
            "2017", "Vaswani et al.", "Attention is All you need")
        assert analyse._titre_du_fichier("2019 - Un titre.pdf") == (
            "2019", "", "Un titre")
        assert analyse._titre_du_fichier("Sans annee.pdf") == ("", "", "Sans annee")
        assert analyse._titre_du_fichier("2017 - A - T - sous-titre.pdf") == (
            "2017", "A", "T - sous-titre")

    def _inventaire(self):
        return [{"chemin": "G:/x/2017 - A - Attention is All you need.pdf",
                 "annee": "2017", "auteurs": "A",
                 "titre": "Attention is All you need",
                 "cle": "attention is all you need"}]

    def test_rapprocher_titre_exact_partiel_et_trop_court(self):
        inventaire = self._inventaire()
        assert analyse._rapprocher_titre(
            "Attention Is All You Need", inventaire)["preuve"] == "TITRE_EXACT"
        long_inventaire = [{"chemin": "G:/x/y.pdf",
                             "cle": "attention is all you need plus un long "
                                    "sous titre de demonstration"}]
        long_titre = "attention is all you need plus un long sous titre"
        assert analyse._rapprocher_titre(
            long_titre, long_inventaire)["preuve"] == "TITRE_PARTIEL"
        assert analyse._rapprocher_titre("Attention", inventaire) is None
        assert analyse._rapprocher_titre("", inventaire) is None
        assert analyse._rapprocher_titre("Titre inconnu", inventaire) is None


# --- Verdicts de résolution -------------------------------------------------

def _ligne(identifiant, type_id="arxiv", statut="ABSENT_CATALOGUE"):
    return {"type_id": type_id, "id": identifiant, "statut": statut,
            "chemin_gisement": "", "source_extraction": "",
            "confiance_catalogue": "", "nb_fichiers": 1, "nb_occurrences": 1,
            "formes": "tampon", "exemple_fichier": "a.ipynb",
            "exemple_contexte": ""}


class TestVerdicts:
    def _fiche(self, titre="Attention Is All You Need"):
        return {"titre": titre, "auteurs": ["A"], "auteur": "A", "annee": "2017",
                "revue": "NeurIPS", "doi_publie": "10.5555/x",
                "source_api": "ARXIV"}

    def test_identifiant_au_catalogue_reste_detenu(self):
        enrichie = analyse.statuts_resolus(
            [_ligne("1706.03762", statut="DETENU_CATALOGUE")], {}, {}, [])[0]
        assert enrichie["statut"] == "DETENU"
        assert enrichie["preuve"] == "CATALOGUE_ID"
        assert enrichie["confiance"] == "HAUTE"

    def test_titre_exact_donne_detenu_et_remplit_le_chemin(self):
        inventaire = [{"chemin": "G:/x/2017 - A - Attention is All you need.pdf",
                       "cle": "attention is all you need"}]
        enrichie = analyse.statuts_resolus(
            [_ligne("1706.03762")], {"1706.03762": self._fiche()}, {}, inventaire)[0]
        assert enrichie["statut"] == "DETENU"
        assert enrichie["preuve"] == "TITRE_EXACT"
        assert enrichie["confiance"] == "HAUTE"
        assert enrichie["chemin_gisement"].endswith("Attention is All you need.pdf")
        assert enrichie["auteur"] == "A"
        assert enrichie["titre"] == "Attention Is All You Need"
        assert enrichie["annee"] == "2017"
        assert enrichie["revue"] == "NeurIPS"
        assert enrichie["doi_publie"] == "10.5555/x"
        assert enrichie["source_api"] == "ARXIV"

    def test_titre_partiel_donne_detenu_de_confiance_moyenne(self):
        inventaire = [{"chemin": "G:/x/y.pdf",
                       "cle": "attention is all you need plus un long sous "
                              "titre de demonstration"}]
        fiche = self._fiche(
            "Attention Is All You Need Plus Un Long Sous Titre")
        enrichie = analyse.statuts_resolus(
            [_ligne("1706.03762")], {"1706.03762": fiche}, {}, inventaire)[0]
        assert enrichie["statut"] == "DETENU"
        assert enrichie["preuve"] == "TITRE_PARTIEL"
        assert enrichie["confiance"] == "MOYENNE"

    def test_resolu_non_detenu_donne_absent(self):
        enrichie = analyse.statuts_resolus(
            [_ligne("2401.05375")], {"2401.05375": self._fiche("Un Papier Inconnu")},
            {}, [])[0]
        assert enrichie["statut"] == "ABSENT"
        assert enrichie["preuve"] == "RESOLU_NON_DETENU"
        assert enrichie["confiance"] == "MOYENNE"

    def test_non_resolu_donne_non_resolu(self):
        enrichie = analyse.statuts_resolus([_ligne("cs/0011047")], {}, {}, [])[0]
        assert enrichie["statut"] == "NON_RESOLU"
        assert enrichie["preuve"] == "API_SANS_REPONSE"
        assert enrichie["confiance"] == "FAIBLE"

    def test_lookup_arxiv_par_cle_et_doi_nettoye(self):
        lignes = [_ligne("cs/0011047"), _ligne("10.1000/XYZ123", "doi")]
        resolus_arxiv = {"0011047": self._fiche("Un Papier Inconnu")}
        resolus_dois = {"10.1000/xyz123": self._fiche("Un Papier Inconnu")}
        enrichies = analyse.statuts_resolus(
            lignes, resolus_arxiv, resolus_dois, [])
        assert enrichies[0]["titre"] == "Un Papier Inconnu"
        assert enrichies[1]["titre"] == "Un Papier Inconnu"
        # la ligne d'entree n'est pas modifiee sur place
        assert lignes[0]["statut"] == "ABSENT_CATALOGUE"
        assert "titre" not in lignes[0]


# --- Fiches Crossref / DataCite et réponse Atom -----------------------------

class TestFichesApi:
    def test_fiche_crossref(self):
        contenu = (
            b'{"message": {"title": ["Deep   Residual Learning"],'
            b' "author": [{"given": "Kaiming", "family": "He"}, {"name": ""}],'
            b' "issued": {"date-parts": [[2015, 12, 10]]},'
            b' "container-title": ["CVPR"]}}')
        fiche = analyse.fiche_crossref_depuis_json(contenu)
        assert fiche == {
            "titre": "Deep Residual Learning",
            "auteurs": ["Kaiming He"],
            "auteur": "Kaiming He",
            "annee": "2015",
            "revue": "CVPR",
            "source_api": "CROSSREF",
        }

    def test_fiche_crossref_choix_de_l_annee_et_defauts(self):
        contenu = (
            b'{"message": {"title": [],'
            b' "published-print": {"date-parts": [[2014, 1]]},'
            b' "issued": {"date-parts": [[2015, 1]]}}}')
        fiche = analyse.fiche_crossref_depuis_json(contenu)
        assert fiche["annee"] == "2014"
        assert fiche["titre"] == ""
        assert fiche["auteur"] == ""
        assert fiche["revue"] == ""
        assert fiche == {
            "titre": "", "auteurs": [], "auteur": "", "annee": "2014",
            "revue": "", "source_api": "CROSSREF"}

    def test_fiche_crossref_reponse_illisible_rend_none(self):
        assert analyse.fiche_crossref_depuis_json(b"{pas du json") is None
        assert analyse.fiche_crossref_depuis_json(b"{}") is None
        assert analyse.fiche_crossref_depuis_json(b"\xff\xfe") is None

    def test_fiche_datacite(self):
        contenu = (
            b'{"data": {"attributes": {'
            b'"titles": [{"title": "Un  Depot Zenodo"}],'
            b'"creators": [{"name": "Un Auteur"}, {"name": " "}],'
            b'"published": "2026-01-28",'
            b'"container": {"title": "Zenodo"}}}}')
        fiche = analyse.fiche_datacite_depuis_json(contenu)
        assert fiche == {
            "titre": "Un Depot Zenodo",
            "auteurs": ["Un Auteur"],
            "auteur": "Un Auteur",
            "annee": "2026",
            "revue": "Zenodo",
            "source_api": "DATACITE",
        }

    def test_fiche_datacite_repli_annee_et_absence(self):
        contenu = (
            b'{"data": {"attributes": {'
            b'"creators": [{"name": "Un Auteur"}],'
            b'"published": 2026, "created": "2025-03-01"}}}')
        fiche = analyse.fiche_datacite_depuis_json(contenu)
        assert fiche["annee"] == "2025"
        assert fiche["titre"] == ""
        assert fiche["revue"] == ""
        assert analyse.fiche_datacite_depuis_json(
            b'{"data": {"attributes": {"titles": []}}}') is None
        assert analyse.fiche_datacite_depuis_json(b"{}") is None
        assert analyse.fiche_datacite_depuis_json(b"pas du json") is None

    ATOM = (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<feed xmlns="http://www.w3.org/2005/Atom"'
        ' xmlns:arxiv="http://arxiv.org/schemas/atom">\n'
        '  <entry>\n'
        '    <id>http://arxiv.org/abs/1706.03762v7</id>\n'
        '    <title>Attention  Is\n All You Need</title>\n'
        '    <published>2017-06-12T00:00:00Z</published>\n'
        '    <author><name>Ashish Vaswani</name></author>\n'
        '    <author><name>Noam Shazeer</name></author>\n'
        '    <arxiv:doi>10.5555/3295222.3295349</arxiv:doi>\n'
        '    <arxiv:journal_ref>NeurIPS 30</arxiv:journal_ref>\n'
        '  </entry>\n'
        '</feed>\n'
    )

    def test_parser_arxiv_rend_la_fiche_et_le_doi_publie(self):
        entrees = analyse._parser_arxiv(self.ATOM.encode("utf-8"))
        assert len(entrees) == 1
        identifiant, fiche = entrees[0]
        assert identifiant == "1706.03762"
        assert fiche == {
            "titre": "Attention Is All You Need",
            "auteurs": ["Ashish Vaswani", "Noam Shazeer"],
            "auteur": "Ashish Vaswani",
            "annee": "2017",
            "doi_publie": "10.5555/3295222.3295349",
            "revue": "NeurIPS 30",
        }

    def test_parser_arxiv_feed_vide_et_entree_sans_identifiant(self):
        vide = '<?xml version="1.0"?><feed xmlns="http://www.w3.org/2005/Atom"/>'
        assert analyse._parser_arxiv(vide.encode("utf-8")) == []
        sans_id = (
            '<feed xmlns="http://www.w3.org/2005/Atom">'
            '<entry><title>Sans identifiant</title></entry></feed>')
        assert analyse._parser_arxiv(sans_id.encode("utf-8")) == []


# --- Colonnes des tables A1 et avertissement --------------------------------

class TestSortiesPures:
    def test_preparer_table_sans_colonnes_resolues(self):
        lignes = [{"type_id": "arxiv", "id": "1706.03762", "statut": "ABSENT",
                   "nb_occurrences": 2, "exemple_fichier": "a.ipynb",
                   "confiance": "MOYENNE"}]
        colonnes, table = analyse.preparer_table_csv(lignes)
        assert colonnes[:11] == [
            "id", "verdict", "titre_api", "auteurs", "annee", "score",
            "source_verdict", "chemin_gisement", "candidat_flux1", "citations",
            "fichiers"]
        assert "auteur" not in colonnes
        assert "statut" not in colonnes
        assert "nb_occurrences" not in colonnes
        assert table[0]["verdict"] == "ABSENT"
        assert table[0]["citations"] == 2
        assert table[0]["fichiers"] == "a.ipynb"
        assert table[0]["score"] == "MOYENNE"
        assert "titre" not in lignes[0]

    def test_preparer_table_avec_colonnes_resolues(self):
        lignes = [{"type_id": "arxiv", "id": "1706.03762", "statut": "DETENU",
                   "auteur": "Vaswani", "titre": "Attention", "annee": "2017",
                   "revue": "NeurIPS", "doi_publie": "10.1/x",
                   "source_api": "ARXIV", "preuve": "TITRE_EXACT",
                   "confiance": "HAUTE", "nb_occurrences": 5,
                   "exemple_fichier": "a.ipynb"}]
        colonnes, table = analyse.preparer_table_csv(lignes)
        for nom in ("revue", "doi_publie", "source_api", "preuve", "confiance",
                    "type_id", "formes", "exemple_contexte"):
            assert nom in colonnes
        # les colonnes compatibles remplacent auteur/titre/annee par leurs
        # alias du gisement (auteurs, titre_api) et ne les dupliquent pas
        assert "auteur" not in colonnes
        assert "titre" not in colonnes
        assert colonnes.count("annee") == 1
        assert colonnes.count("confiance") == 1
        assert table[0]["titre_api"] == "Attention"
        assert table[0]["auteurs"] == "Vaswani"
        assert table[0]["citations"] == 5

    def test_preparer_table_vide(self):
        colonnes, table = analyse.preparer_table_csv([])
        assert table == []
        assert "id" in colonnes and "verdict" in colonnes

    def test_avertir_si_catalogues_vides(self):
        message = analyse.avertir_si_catalogues_vides([], {}, "G:/travaux")
        assert "aucun catalogue" in message.lower()
        assert "G:/travaux" in message
        catalogue = Path("IDENTIFIANTS-catalogue-2026-10-25.csv")
        message = analyse.avertir_si_catalogues_vides([catalogue], {}, "explicite")
        assert "aucun identifiant" in message.lower()
        assert catalogue.name in message
        index = {("arxiv", "2403.06629"): {"chemin_gisement": "x.pdf"}}
        assert analyse.avertir_si_catalogues_vides([catalogue], index, "explicite") == ""
