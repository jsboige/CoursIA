"""Tests du module pur de DÉCISION du comptage d'exercices (#26364, T7).

`scripts/notebook_tools/exercises_count_decision.py` porte ce qui se DÉCIDE
quand on compte les exercices d'un carnet : le GENRE du carnet, la PORTE du
stub, et l'appariement des en-têtes markdown avec les stubs.

Le module est PUR : il ne lit aucun carnet, n'ouvre aucun fichier, n'appelle
aucun réseau, ne consulte aucune horloge. La première série de tests le
vérifie sur son ARBRE SYNTAXIQUE -- et un TÉMOIN NÉGATIF prouve que le
contrôle tire (un module volontairement impur doit être signalé).

Les séries suivantes testent chaque règle une par une : le genre, la porte du
stub, la décision sur les cellules.
"""

import ast
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[3]
MODULE_PATH = (
    REPO_ROOT / "scripts" / "notebook_tools" / "exercises_count_decision.py"
)

_tools_dir = str(Path(__file__).resolve().parent.parent)
if _tools_dir not in sys.path:
    sys.path.insert(0, _tools_dir)

import exercises_count_decision as ecd


# --- 1. la PURETÉ du module, sur son ARBRE SYNTAXIQUE -----------------------


#: Les SEULS imports que le module a le droit de faire. Un module pur
#: n'a besoin que de la bibliothèque standard : `re` (les motifs) et
#: `dataclasses` (les données rendues).
IMPORTS_AUTORISES = {"__future__", "re", "dataclasses"}

#: Les racines d'import qui introduiraient un effet de bord.
RACINES_INTERDITES = {
    "os", "sys", "time", "datetime", "subprocess", "socket", "urllib",
    "requests", "shutil", "pathlib", "logging", "random", "importlib",
    "http", "tempfile", "pickle", "sqlite3", "glob",
}

#: Les appels interdits, NOMS COMPLETS : `open(...)`, `print(...)`,
#: `compile(...)`... Le nom lu est le nom COMPLET : `re.compile`
#: (un motif) n'est pas `compile` (un effet).
APPELS_INTERDITS = {
    "open", "print", "exit", "quit", "eval", "exec", "compile", "input",
    "system", "popen", "urlopen", "sleep", "now", "utcnow", "today",
    "remove", "rmdir",
}

#: Les MÉTHODES interdites : le DERNIER composant suffit (`Path.read_text`,
#: `open`). Seuls les objets venus des modules AUTORISES en sont
#: dispensés (`re.compile` compile un motif, ce n'est pas un effet).
METHODES_INTERDITES = {
    "read_text", "read_bytes", "write_text", "write_bytes", "mkdir",
    "unlink", "touch", "rmdir",
}


def _source_module() -> str:
    """Le SOURCE du module, lu sur le disque."""
    return MODULE_PATH.read_text(encoding="utf-8")


def _violations(source: str) -> list[str]:
    """Les violations de PURETÉ d'un source de module (liste vide si pur).

    La lecture se fait sur l'ARBRE SYNTAXIQUE, pas sur le texte : la
    docstring du module parle de `open` et de `time` pour dire
    ce que le module ne fait PAS, et une recherche par motif confondrait la
    documentation avec un appel réel.
    """
    arbre = ast.parse(source)
    violations: list[str] = []
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                if alias.name.split(".")[0] not in IMPORTS_AUTORISES:
                    violations.append("import " + alias.name)
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            if racine not in IMPORTS_AUTORISES:
                violations.append("from " + str(noeud.module))
        elif isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            racine = nom.split(".")[0]
            if racine in RACINES_INTERDITES:
                violations.append("appel " + nom)
            elif nom in APPELS_INTERDITS:
                violations.append("appel " + nom)
            elif (
                racine not in IMPORTS_AUTORISES
                and nom.split(".")[-1] in METHODES_INTERDITES
            ):
                violations.append("methode " + nom)
    return violations


def test_le_module_ne_viole_pas_la_purete():
    """Le module de décision ne fait AUCUN effet : ni lecture, ni écriture,
    ni réseau, ni horloge, ni code de sortie."""
    violations = _violations(_source_module())
    assert violations == [], "le module n'est pas pur : " + ", ".join(violations)


def test_le_module_n_importe_que_de_la_bibliotheque_standard():
    """Le module n'importe que `re` et `dataclasses` : pas d'organe,
    pas de module qui lit le disque, pas de module qui parle au réseau."""
    arbre = ast.parse(_source_module())
    importes: set[str] = set()
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                importes.add(alias.name.split(".")[0])
        elif isinstance(noeud, ast.ImportFrom):
            importes.add((noeud.module or "").split(".")[0])
    assert importes <= IMPORTS_AUTORISES, (
        "le module importe plus que la bibliothèque standard : "
        + ", ".join(sorted(importes - IMPORTS_AUTORISES)))


def test_le_module_n_ouvre_aucun_fichier():
    """Le contrôle le plus structurant, visé sur le seul `open` et les
    lectures de fichier : un module pur ne LIT rien."""
    arbre = ast.parse(_source_module())
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom.split(".")[-1] not in {
                "open", "read_text", "read_bytes", "write_text", "write_bytes",
            }, "le module de décision touche au disque : " + nom


def test_le_module_ne_consulte_pas_horloge_ni_aleatoire():
    """Aucune horloge, aucun tirage : le module rend la même chose pour la
    même entrée, partout et toujours."""
    arbre = ast.parse(_source_module())
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom.split(".")[0] not in {
                "time", "datetime", "random", "secrets",
            }, "le module de décision consulte une source non déterministe : " + nom


def test_le_temoin_negatif_import_impur_est_detecte():
    """TÉMOIN NÉGATIF : un module qui importe `os` doit être signalé.

    Un contrôle qui ne sait pas détecter un défaut ne prouve rien : le
    témoin est la preuve que le contrôle tire.
    """
    source = _source_module()
    impur = source.replace("import re", "import os" + chr(10) + "import re", 1)
    assert impur != source, "le motif d'injection n'a pas été trouvé"
    assert _violations(impur), "un import impur n'a pas été détecté"


def test_le_temoin_negatif_lecture_de_fichier_est_detectee():
    """TÉMOIN NÉGATIF : un module qui OUVRE un fichier doit être signalé."""
    source = _source_module()
    impur = source.replace(
        "def is_stub_code(source: str) -> bool:",
        "def is_stub_code(source: str) -> bool:" + chr(10)
        + "    open('/tmp/sabotage').read()",
        1,
    )
    assert impur != source, "le motif d'injection n'a pas été trouvé"
    violations = _violations(impur)
    assert violations, "une lecture de fichier n'a pas été détectée"


def test_le_temoin_negatif_horloge_est_detectee():
    """TÉMOIN NÉGATIF : un module qui consulte l'horloge doit être signalé."""
    source = _source_module()
    impur = source.replace(
        "import re",
        "import time" + chr(10) + "import re",
        1,
    ).replace(
        "def is_stub_code(source: str) -> bool:",
        "def is_stub_code(source: str) -> bool:" + chr(10) + "    time.time()",
        1,
    )
    assert impur != source, "le motif d'injection n'a pas été trouvé"
    violations = _violations(impur)
    assert violations, "une lecture de l'horloge n'a pas été détectée"


def test_le_module_est_deterministe():
    """Mêmes entrées, mêmes sorties : le module ne tire rien de son
    environnement (pas d'horloge, pas d'aléatoire, pas d'ordre de dict)."""
    cells = [_md("### Exercice 1" + chr(10)), _code("# TODO" + chr(10))]
    premier = ecd.decide_exercises(cells, set())
    second = ecd.decide_exercises(cells, set())
    assert premier == second


# --- 2. le GENRE d'un carnet ------------------------------------------------


def test_un_carnet_ordinaire_est_standard():
    """Un carnet de cours ordinaire porte le budget par défaut."""
    genre = ecd.classify_notebook_kind(
        ("IIT", "IIT-01-Intro"), "IIT-01-Intro", notebooks_depth=2,
        standard_threshold=3)
    assert genre == ("standard", 3)


def test_le_seuil_standard_est_parametrable():
    """Le seuil du genre standard est celui que l'organe mesure."""
    genre = ecd.classify_notebook_kind(
        ("IIT",), "IIT-01-Intro", notebooks_depth=2, standard_threshold=7)
    assert genre == ("standard", 7)


def test_un_repertoire_non_pedagogique_est_archive():
    """`semantic-fleet` et consorts ne sont pas du materiel de cours."""
    genre = ecd.classify_notebook_kind(
        ("GenAI", "semantic-fleet"), "notebook", notebooks_depth=2,
        standard_threshold=3)
    assert genre == ("archive", None)


def test_un_repertoire_underscore_est_archive():
    """Un répertoire `_archives/` est hors corpus."""
    genre = ecd.classify_notebook_kind(
        ("IIT", "_archives", "notebook"), "notebook", notebooks_depth=2,
        standard_threshold=3)
    assert genre == ("archive", None)


def test_un_repertoire_legacy_est_legacy():
    """`SemanticWeb/RDF.Net-Legacy/` est du matériel legacy, pas hors corpus."""
    genre = ecd.classify_notebook_kind(
        ("SemanticWeb", "RDF.Net-Legacy", "notebook"), "notebook",
        notebooks_depth=2, standard_threshold=3)
    assert genre == ("legacy", None)


def test_un_repertoire_groupe_est_student():
    """Une livraison d'étudiant (`groupe-I2-...`) n'est pas du contenu de
    cours."""
    genre = ecd.classify_notebook_kind(
        ("IIT", "groupe-I2-contre-arguments-aspic"), "livraison",
        notebooks_depth=2, standard_threshold=3)
    assert genre == ("student", None)


def test_un_nom_avec_template_est_template():
    """Un gabarit n'a pas de budget d'exercices."""
    genre = ecd.classify_notebook_kind(
        ("IIT",), "IIT-01-template", notebooks_depth=2, standard_threshold=3)
    assert genre == ("template", None)


def test_un_nom_artifact_est_artifact():
    """`research.ipynb` et `quantbook.ipynb` sont des artefacts."""
    for nom in ("research", "quantbook", "output_v2"):
        genre = ecd.classify_notebook_kind(
            ("IIT",), nom, notebooks_depth=2, standard_threshold=3)
        assert genre == ("artifact", None), nom


def test_un_nom_underscore_est_tooling():
    """`_e2e_quant_validation.ipynb` est un outil interne."""
    genre = ecd.classify_notebook_kind(
        ("IIT",), "_e2e_quant_validation", notebooks_depth=2,
        standard_threshold=3)
    assert genre == ("tooling", None)


def test_un_carnet_a_la_racine_du_corpus_est_tooling():
    """Un carnet posé DIRECTEMENT dans la racine des carnets n'appartient à
    aucune série : c'est de l'outillage, pas du cours."""
    genre = ecd.classify_notebook_kind(
        ("GradeBook",), "GradeBook", notebooks_depth=1, standard_threshold=3)
    assert genre == ("tooling", None)


def test_un_carnet_hors_de_la_racine_n_est_pas_tooling():
    """Hors de la racine des carnets, la profondeur ne vaut pas 1 : le genre
    n'est pas tranché par la topologie."""
    genre = ecd.classify_notebook_kind(
        ("ailleurs", "IIT-01"), "IIT-01", notebooks_depth=None,
        standard_threshold=3)
    assert genre == ("standard", 3)


def test_un_carnet_de_setup_est_setup():
    """Un carnet d'environnement est setup : seuil 0, jamais sous le seuil."""
    genre = ecd.classify_notebook_kind(
        ("IIT",), "IIT-00-Setup-Environment", notebooks_depth=2,
        standard_threshold=3)
    assert genre == ("setup", 0)


def test_un_repertoire_environnement_est_setup():
    """Le répertoire d'environnement scope toute sa sous-série."""
    genre = ecd.classify_notebook_kind(
        ("Planners", "00-Environment", "00-02-Foo"), "00-02-Foo",
        notebooks_depth=2, standard_threshold=3)
    assert genre == ("setup", 0)


def test_un_carnet_lean_est_lean():
    """Un carnet purement Lean est lean : seuil 0."""
    genre = ecd.classify_notebook_kind(
        ("GameTheory",), "GameTheory-11b-Lean-BayesianGamesExt-Lean",
        notebooks_depth=2, standard_threshold=3)
    assert genre == ("lean", 0)


def test_un_statut_declare_est_declare():
    """Les statuts DÉCLARÉS (#18741) portent leur seuil déclaré."""
    genre = ecd.classify_notebook_kind(
        ("PT",), "PT-17-laya_proper_rewards_toy-Python", notebooks_depth=2,
        standard_threshold=3)
    assert genre == ("declared-mono-exercise", 0)


def test_le_genre_standard_ne_shadow_pas_le_structural():
    """Un statut déclaré sous un répertoire `_archive/` reste archive : le
    structural passe avant le déclaré."""
    genre = ecd.classify_notebook_kind(
        ("PT", "_archive", "PT-17-laya_proper_rewards_toy-Python"),
        "PT-17-laya_proper_rewards_toy-Python", notebooks_depth=2,
        standard_threshold=3)
    assert genre == ("archive", None)


# --- 3. la PORTE du stub ----------------------------------------------------


def test_un_source_vide_est_un_stub():
    """Une cellule vide est un espace-réponse, pas une solution."""
    assert ecd.is_stub_code("") is True
    assert ecd.is_stub_code("   " + chr(10) + "  ") is True


def test_une_seule_ligne_effective_est_un_stub():
    """Une cellule d'une ligne effective est un squelette."""
    assert ecd.is_stub_code("x = 1") is True


def test_un_pass_est_un_stub():
    """`pass` est le marqueur de stub canonique."""
    assert ecd.is_stub_code("def f():" + chr(10) + "    pass") is True


def test_un_return_none_est_un_stub():
    """`return None` est un marqueur de stub."""
    assert ecd.is_stub_code(
        "def f():" + chr(10) + "    return None") is True


def test_un_return_vide_typed_est_un_stub():
    """`return []` sur une cellule compacte est le squelette d'un exercice."""
    assert ecd.is_stub_code(
        "def f():" + chr(10) + "    # TODO" + chr(10) + "    return []") is True


def test_une_cellule_d_imports_seule_n_est_pas_un_stub():
    """Un bloc d'imports n'est pas un espace-réponse : il ne porte aucune
    place à remplir."""
    assert ecd.is_stub_code(
        "import re" + chr(10) + "from typing import Optional") is False


def test_un_corps_qui_calcule_n_est_pas_un_stub():
    """Un corps qui calcule un résultat est une solution."""
    assert ecd.is_stub_code(
        "def moyenne(xs):" + chr(10)
        + "    total = 0" + chr(10)
        + "    for x in xs:" + chr(10)
        + "        total += x" + chr(10)
        + "    return total / len(xs)") is False


def test_un_todo_au_dessus_d_un_corps_qui_calcule_n_est_pas_un_stub():
    """Un commentaire résiduel au-dessus d'un corps qui calcule est un
    commentaire d'instructeur, pas un espace-réponse."""
    assert ecd.is_stub_code(
        "# TODO" + chr(10)
        + "def moyenne(xs):" + chr(10)
        + "    total = 0" + chr(10)
        + "    for x in xs:" + chr(10)
        + "        total += x" + chr(10)
        + "    return total / len(xs)") is False


def test_un_stub_rust_avec_fn_utilitaire_est_un_stub():
    """Le `return` d'une fonction utilitaire recopiee ne fait pas de la
    cellule un corps qui calcule (#33259, GameTheory-11d c33) : le stub
    porte `// TODO etudiant` et une liaison vide typee."""
    assert ecd.is_stub_code(
        "// TODO etudiant : calculer la solution" + chr(10)
        + "fn tup_hist(h: &str) -> String {" + chr(10)
        + "    return \"()\".to_string();" + chr(10)
        + "}" + chr(10)
        + "let wse_purs_gamma: Option<Vec<(String, Mu)>> = None;") is True


def test_un_return_de_niveau_superieur_rust_apres_fn_n_est_pas_un_stub():
    """Un `return tup_hist(...)` derive au niveau de la cellule, apres la
    fermeture de la `fn` utilitaire, compte toujours comme un corps qui
    calcule (#33259, temoin negatif : la pile d'accolades est depilee)."""
    assert ecd.is_stub_code(
        "// TODO etudiant : commentaire residuel" + chr(10)
        + "fn tup_hist(h: &str) -> String {" + chr(10)
        + "    return \"()\".to_string();" + chr(10)
        + "}" + chr(10)
        + "let histo = tup_hist(\"aabb\");" + chr(10)
        + "return tup_hist(\"aabb\");") is False


def test_un_return_dans_fn_externe_apres_fn_interieur_est_un_stub():
    """Un `return` dans une `fn` externe, apres la fermeture d'une `fn`
    interieure, appartient toujours a la `fn` externe (#33259) : c'est la
    boucle `while ... fn_depths.pop()` qui depile l'entree de la `fn`
    interieure et garde celle de l'externe ; sans elle, le `return` serait
    credite au corps de la cellule."""
    assert ecd.is_stub_code(
        "// TODO etudiant : completer la fonction" + chr(10)
        + "fn externe() {" + chr(10)
        + "    fn interieure() {" + chr(10)
        + "        return 1;" + chr(10)
        + "    }" + chr(10)
        + "    let v = interieure();" + chr(10)
        + "    let w = v + 1;" + chr(10)
        + "    return interieure();" + chr(10)
        + "}") is True


def test_une_cellule_rust_complete_sans_todo_nest_pas_un_stub():
    """Sans ``// TODO``, les ``return`` d'une ``fn`` principale comptent
    comme un corps qui calcule (#33259 rework) : le calcul de profondeur
    de ``fn`` ne se limite qu'au cas ``// TODO``. Un ``// Indice``
    residuel au-dessus d'une solution complete ne fait pas de la cellule
    un stub."""
    assert ecd.is_stub_code(
        "// Indice : cumuler les valeurs" + chr(10)
        + "fn solution(xs: &[i32]) -> i32 {" + chr(10)
        + "    let mut total = 0;" + chr(10)
        + "    for x in xs {" + chr(10)
        + "        total += x;" + chr(10)
        + "    }" + chr(10)
        + "    return total;" + chr(10)
        + "}") is False


def test_le_credit_return_none_nest_pas_mange_par_la_profondeur_fn():
    """Le ``return None`` incidentel d'un corps qui calcule garde son
    credit (#33259 rework) : la profondeur de ``fn`` ne s'applique qu'au
    cas ``// TODO``, jamais au marqueur executable. Les ``return`` d'une
    ``fn`` interne comptent donc pour le gate ``return None``."""
    assert ecd.is_stub_code(
        "fn solution(xs: &[i32]) -> i32 {" + chr(10)
        + "    let mut total = 0;" + chr(10)
        + "    for x in xs {" + chr(10)
        + "        total += x;" + chr(10)
        + "    }" + chr(10)
        + "    return total;" + chr(10)
        + "}" + chr(10)
        + "return None") is False


def test_un_placeholder_none_est_un_stub():
    """`resultat = None` rendu par la suite est le trou laissé à l'étudiant."""
    assert ecd.is_stub_code(
        "def f():" + chr(10) + "    resultat = None" + chr(10)
        + "    return resultat") is True


def test_un_none_reaffecte_n_est_pas_un_stub():
    """Un `None` réassigné plus bas est une initialisation de pipeline."""
    assert ecd.is_stub_code(
        "def f(xs):" + chr(10)
        + "    resultat = None" + chr(10)
        + "    for x in xs:" + chr(10)
        + "        resultat = x * 2" + chr(10)
        + "    return resultat") is False


def test_un_none_de_signature_n_est_pas_un_stub():
    """Un `= None` dans une signature est une valeur par défaut, pas un trou."""
    assert ecd.is_stub_code(
        "def f(a, b=None):" + chr(10)
        + "    return a + b") is False


def test_un_print_exercice_a_completer_est_un_stub():
    """Le marqueur `print("Exercice a completer")` est un espace-réponse."""
    assert ecd.is_stub_code(
        'print("Exercice 2 a completer")') is True


def test_un_todo_csharp_est_un_stub():
    """Le marqueur `// TODO` (C#) est un espace-réponse."""
    assert ecd.is_stub_code(
        "// TODO etudiant" + chr(10) + "var x = 1;") is True


def test_un_todo_lean_est_un_stub():
    """Le marqueur `-- TODO` (Lean 4) est un espace-réponse."""
    assert ecd.is_stub_code(
        "-- TODO etudiant" + chr(10) + "def f := 1") is True


def test_un_raise_not_implemented_est_un_stub():
    """`raise NotImplementedError` est un espace-réponse."""
    assert ecd.is_stub_code("raise NotImplementedError") is True


def test_un_gabarit_de_none_est_un_stub():
    """Un gabarit de valeurs None est la place à remplir."""
    assert ecd.is_stub_code(
        'reponses = {"P1": None, "P2": None}') is True


# --- 4. la DÉCISION sur les cellules ----------------------------------------


def _md(source: str) -> dict:
    """Une cellule markdown."""
    return {
        "cell_type": "markdown",
        "source": source.splitlines(keepends=True),
        "metadata": {},
    }


def _code(source: str) -> dict:
    """Une cellule de code."""
    return {
        "cell_type": "code",
        "source": source.splitlines(keepends=True),
        "metadata": {},
        "outputs": [],
        "execution_count": None,
    }


def test_un_carnet_vide_ne_compte_aucun_exercice():
    """Un carnet sans cellule ne porte aucun exercice."""
    decision = ecd.decide_exercises([], set())
    assert decision.exercises == []
    assert decision.unpaired_markdown_instances == 0


def test_un_entete_suivi_d_un_stub_compte_un_exercice():
    """Le cas nominal : un en-tête markdown suivi de son squelette."""
    cells = [_md("### Exercice 1" + chr(10)), _code("# TODO" + chr(10))]
    decision = ecd.decide_exercises(cells, set())
    assert len(decision.exercises) == 1
    assert decision.exercises[0].detected_by == "markdown_header"
    assert decision.exercises[0].cell_index == 0


def test_un_entete_suivi_d_une_solution_ne_compte_aucun_exercice():
    """Un titre dont la cellule associée est une solution n'est pas un
    exercice : le compte reste nul."""
    cells = [
        _md("### Exercice 1" + chr(10)),
        _code("def f(x):" + chr(10) + "    return x * 2" + chr(10)),
    ]
    decision = ecd.decide_exercises(cells, set())
    assert decision.exercises == []


def test_un_stub_seul_qui_mentionne_exercice_compte_un_exercice():
    """Un squelette sans en-tête, dont le commentaire nomme l'exercice,
    compte pour lui-même."""
    cells = [_code("# Exercice 1 : completer" + chr(10) + "# TODO")]
    decision = ecd.decide_exercises(cells, set())
    assert len(decision.exercises) == 1
    assert decision.exercises[0].detected_by == "code_cell_comment"
    assert decision.exercises[0].cell_type == "code"


def test_un_entete_groupe_compte_une_instance_par_sous_titre():
    """Une cellule qui regroupe trois sous-titres compte TROIS instances."""
    cells = [
        _md("### Exercice 1" + chr(10) + "### Exercice 2" + chr(10)
            + "### Exercice 3" + chr(10)),
        _code("# TODO" + chr(10)),
    ]
    decision = ecd.decide_exercises(cells, set())
    assert len(decision.exercises) == 3


def test_un_titre_de_section_au_pluriel_ne_compte_pas():
    """`## 9. Exercices` groupe des exercices : ce n'est pas une instance."""
    cells = [
        _md("## 9. Exercices" + chr(10)),
        _code("# TODO" + chr(10)),
    ]
    decision = ecd.decide_exercises(cells, set())
    assert decision.exercises == []


def test_un_entete_sans_espace_reponse_est_compte_a_part():
    """Un en-tête numéroté sans cellule de code compte dans les instances
    sans espace-réponse, pas dans les exercices."""
    cells = [_md("### Exercice 1 : un sujet" + chr(10))]
    decision = ecd.decide_exercises(cells, set())
    assert decision.exercises == []
    assert decision.unpaired_markdown_instances == 1


def test_une_cellule_d_exemple_credite_n_est_pas_un_exercice():
    """Le code d'un exemple crédité n'est pas une espace-réponse
    d'exercice."""
    cells = [
        _md("### Exemple : une demonstration" + chr(10)),
        _code("# Exercice 1 : mon travail" + chr(10) + "# TODO"),
    ]
    decision = ecd.decide_exercises(cells, {1})
    assert decision.exercises == []


def test_l_ordre_des_hits_est_preserve():
    """Les hits sont rendus dans l'ordre des cellules."""
    cells = [
        _md("### Exercice 1" + chr(10)),
        _code("# TODO" + chr(10)),
        _md("### Exercice 2" + chr(10)),
        _code("# TODO" + chr(10)),
    ]
    decision = ecd.decide_exercises(cells, set())
    assert [hit.cell_index for hit in decision.exercises] == [0, 2]


def test_le_squelette_precedent_s_apparie_a_l_entete_suivante():
    """La disposition « squelette puis énoncé » compte une seule fois."""
    cells = [
        _code("# Exercice 1 : a completer" + chr(10) + "# TODO"),
        _md("### Exercice 1" + chr(10)),
    ]
    decision = ecd.decide_exercises(cells, set())
    assert len(decision.exercises) == 1


def test_le_preview_d_un_hit_markdown_montre_le_titre():
    """La preuve rendue d'un en-tête est la ligne qui porte le mot
    « exercice », pas la première ligne de la cellule."""
    cells = [
        _md("---" + chr(10) + "### Exercice 1 : le sujet" + chr(10)),
        _code("# TODO" + chr(10)),
    ]
    decision = ecd.decide_exercises(cells, set())
    assert "Exercice 1" in decision.exercises[0].preview


# --- 5. les discriminants que l'ORGANE doit continuer à exposer --------------


def test_le_module_expose_les_discriminants():
    """Les trois discriminant que le contrat d'export verrouille sont
    publics dans le module."""
    for nom in ("is_stub_code", "code_cell_mentions_exercise",
                "exercise_number"):
        assert callable(getattr(ecd, nom)), nom


def test_une_cellule_de_code_qui_mentionne_un_exercice_est_detectee():
    """Un commentaire pleine ligne qui nomme l'exercice est détecté."""
    assert ecd.code_cell_mentions_exercise(
        "# Exercice 1 : a completer" + chr(10) + "x = 1") is True
    assert ecd.code_cell_mentions_exercise("x = 1") is False


def test_le_numero_d_exercice_est_normalise():
    """Le numéro d'exercice est rendu sans signe, en minuscules."""
    assert ecd.exercise_number("### Exercice 3 : le sujet") == "3"
    assert ecd.exercise_number("### Exercice 3b : le sujet") == "3b"
    assert ecd.exercise_number("### Exercice : sans numero") is None


def test_le_numero_compose_n_est_pas_tronque():
    """Un numero compose (``1.1``, ``7.2``) garde sa partie decimale : les
    deux formes ne doivent pas etre confondues sous le meme numero (#33822)."""
    assert ecd.exercise_number("### Exercice 1.1 : le sujet") == "1.1"
    assert ecd.exercise_number("### Exercice 7.2 : le sujet") == "7.2"
    assert ecd.exercise_number("### Exercice 2, paragraphe 5") == "2"


def test_les_hits_portent_le_numero_de_leur_instance():
    """Les hits d'une cellule d'en-tete groupee ne sont plus indiscernables :
    chacun porte le numero de l'instance qu'il compte, et le hit de code
    porte celui de son commentaire (#33822). Le constat pointe sur la
    cellule d'enonce de code, non sur la cellule d'en-tête (#33822)."""
    cells = [
        _md("## 6. Exercices" + chr(10) + chr(10)
            + "### Exercice 1 : premier" + chr(10)
            + "### Exercice 2 : second" + chr(10)
            + "### Exercice 3 : troisieme" + chr(10)),
        _code("# Exercice 1 : premier" + chr(10) + "# TODO" + chr(10)),
        _code("# Exercice 2 : second" + chr(10) + "# TODO" + chr(10)),
        _code("# Exercice 3 : troisieme" + chr(10) + "# TODO" + chr(10)),
    ]
    decision = ecd.decide_exercises(cells, set())
    assert len(decision.exercises) == 3
    assert [hit.number for hit in decision.exercises] == ["1", "2", "3"]
    assert [hit.cell_index for hit in decision.exercises] == [1, 2, 3]
    assert {hit.detected_by for hit in decision.exercises} == {"code_cell_comment"}


def test_le_titre_de_section_ignore_les_separateurs():
    """Une ligne vide ou un séparateur horizontal ne masque pas le titre
    qui suit."""
    cells = [
        _md("***" + chr(10) + "### Exercice 1 : le sujet" + chr(10)),
        _code("# TODO" + chr(10)),
    ]
    assert ecd.section_header(cells, 1) is not None


if __name__ == "__main__":  # pragma: no cover
    import pytest

    sys.exit(pytest.main([__file__]))
