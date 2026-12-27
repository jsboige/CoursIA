"""Tests de ``obsolete_chat_model_bind.py`` et témoins de liaison (#26364, #32364).

Le module de RÉSOLUTION des modèles de chat est PUR : il rend des DÉCISIONS
sur des structures déjà lues, sans jamais parler au monde. Ces tests
prouvent qu'il ne parle à PERSONNE (analyse de son arbre syntaxique, avec
témoin négatif), qu'il ne MODIFIE aucune structure reçue, et que ses
décisions sont les bonnes (cas nominaux, bords, #22783, #22800, #23387,
#28517, #28955). L'organe garde la MESURE et l'APPLICATION des décisions.

Les témoins de LIAISON (#32364) couvrent l'ATTRIBUT DE CLASSE (``model =
"gpt-4o-mini"`` dans le corps d'une classe, lu par ``self.model`` /
``Classe.model`` / ``instance.model``) et la CIBLE TUPLE EN PORTEE MODULE
(``MODEL, OTHER = "gpt-4o-mini", "x"``), chacun avec son témoin POSITIF et
son témoin NÉGATIF (cliquet de résolution bornée). Aucun réseau, aucun kernel.
"""
from __future__ import annotations

import ast
import copy
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

import obsolete_chat_model_bind as bind  # noqa: E402
from check_obsolete_chat_model import NotebookScanner  # noqa: E402

MODULE_PATH = Path(bind.__file__).resolve()
ORGANE_PATH = Path(__file__).resolve().parent.parent / "check_obsolete_chat_model.py"


def nb(*cells):
    return {"cells": list(cells), "metadata": {}, "nbformat": 4,
            "nbformat_minor": 5}


def code(source, cid=""):
    return {"cell_type": "code", "id": cid, "source": source,
            "outputs": [], "execution_count": 1}


def _analyze(notebook):
    scanner = NotebookScanner("mem")
    scanner.scan(notebook["cells"])
    return {"findings": scanner.findings,
            "unresolved": scanner.unresolved}


# --- Temoin de controle : la forme deja liee rougeit toujours ---

def test_control_literal_name_flagged():
    report = _analyze(nb(code(
        'llm_model = "gpt-4o-mini"\n'
        'client.chat.completions.create(model=llm_model, messages=[])')))
    assert len(report["findings"]) == 1
    assert report["findings"][0]["model"] == "gpt-4o-mini"


# --- Angle mort 1 : l'attribut de classe ---

def test_class_attribute_via_typed_instance_flagged():
    """Instance TYPEE : ``bot = Bot()`` puis ``bot.model``."""
    report = _analyze(nb(code(
        'class Bot:\n'
        '    model = "gpt-4o-mini"\n'
        '\n'
        'bot = Bot()\n'
        'bot.chat.completions.create(model=bot.model, messages=[])')))
    assert len(report["findings"]) == 1
    finding = report["findings"][0]
    assert finding["model"] == "gpt-4o-mini"
    assert "Bot" in finding["via"]


def test_class_attribute_via_class_name_flagged():
    """Classe designee par son nom : ``Bot.model``."""
    report = _analyze(nb(code(
        'class Bot:\n'
        '    model = "gpt-4o-mini"\n'
        '\n'
        'client.chat.completions.create(model=Bot.model, messages=[])')))
    assert len(report["findings"]) == 1
    assert report["findings"][0]["model"] == "gpt-4o-mini"


def test_class_attribute_via_self_in_method_flagged():
    """``self.model`` dans une methode : l'attribut de CLASSE est lu."""
    report = _analyze(nb(code(
        'class Bot:\n'
        '    model = "gpt-4o-mini"\n'
        '\n'
        '    def run(self):\n'
        '        return client.chat.completions.create(\n'
        '            model=self.model, messages=[])')))
    assert len(report["findings"]) == 1
    assert report["findings"][0]["model"] == "gpt-4o-mini"


def test_class_attribute_of_another_class_not_linked():
    """TEMOIN NEGATIF : instance d'une AUTRE classe.

    ``Other`` ne definit pas ``model`` : l'attribut de classe de ``Bot``
    ne doit PAS lui etre prête (cliquet de resolution borne).
    """
    report = _analyze(nb(code(
        'class Bot:\n'
        '    model = "gpt-4o-mini"\n'
        '\n'
        'class Other:\n'
        '    pass\n'
        '\n'
        'bot = Other()\n'
        'bot.chat.completions.create(model=bot.model, messages=[])')))
    assert report["findings"] == []


def test_class_attribute_of_untyped_instance_not_linked():
    """TEMOIN NEGATIF : instance non TYPEE (parametre sans defaut).

    Sans instantiation visible, la classe de ``bot`` est inconnue : rien
    n'est lie, le site reste non resolu -- jamais accuse par devinette.
    """
    report = _analyze(nb(code(
        'class Bot:\n'
        '    model = "gpt-4o-mini"\n'
        '\n'
        'def run(bot):\n'
        '    bot.chat.completions.create(model=bot.model, messages=[])')))
    assert report["findings"] == []


# --- Angle mort 2 : la cible tuple en portee module ---

def test_tuple_target_used_position_flagged():
    """``MODEL, OTHER = "gpt-4o-mini", "x"`` : ``MODEL`` est lie."""
    report = _analyze(nb(code(
        'MODEL, OTHER = "gpt-4o-mini", "x"\n'
        'client.chat.completions.create(model=MODEL, messages=[])')))
    assert len(report["findings"]) == 1
    assert report["findings"][0]["model"] == "gpt-4o-mini"


def test_tuple_target_other_position_not_flagged():
    """TEMOIN NEGATIF : la cible lue est ``OTHER``, sa valeur est ``"x"``.

    La valeur de ``MODEL`` ne doit pas deborder sur ``OTHER`` : seule la
    cible reellement lue au site recoit SA valeur.
    """
    report = _analyze(nb(code(
        'MODEL, OTHER = "gpt-4o-mini", "x"\n'
        'client.chat.completions.create(model=OTHER, messages=[])')))
    assert report["findings"] == []


def test_tuple_target_uneven_length_not_linked():
    """TEMOIN NEGATIF : tailles differentes, rien n'est lie.

    ``A, B = "gpt-4o-mini", "x", "y"`` : l'affectation n'est pas
    positionnelle, donc aucune cible n'est liee.
    """
    report = _analyze(nb(code(
        'A, B = "gpt-4o-mini", "x", "y"\n'
        'client.chat.completions.create(model=A, messages=[])')))
    assert report["findings"] == []


def expr(source: str) -> ast.AST:
    """L'expression AST d'un bout de source."""
    return ast.parse(source, mode="eval").body


def appel(source: str) -> ast.Call:
    """L'appel AST d'un bout de source."""
    noeud = ast.parse(source).body[0]
    assert isinstance(noeud, ast.Expr)
    assert isinstance(noeud.value, ast.Call)
    return noeud.value


def cible(source: str) -> ast.AST:
    """La cible d'une affectation AST."""
    noeud = ast.parse(source).body[0]
    assert isinstance(noeud, ast.Assign)
    return noeud.targets[0]


def ctx(**kwargs) -> bind.Ctx:
    """Un contexte lexical de test."""
    return bind.Ctx(cell_index=kwargs.pop("cell_index", 0), **kwargs)


# --- Pureté -- l'arbre syntaxique du module ---

#: Racines ou noms COMPLETS d'imports interdits : le module ne doit
#: parler ni au disque, ni au réseau, ni à l'horloge, ni au journal, ni à
#: l'organe qui l'importe.
MODULES_INTERDITS = {
    "os", "sys", "subprocess", "socket", "requests", "http", "httpx",
    "time", "datetime", "pathlib", "shutil", "tempfile", "json", "io",
    "argparse", "pickle", "importlib", "logging", "csv", "sqlite3",
    "urllib.request", "urllib.error", "check_obsolete_chat_model",
}

#: Appels interdits, nom COMPLET (dotted) : "ast.unparse" rend le chemin
#: entier, donc "os.getenv" et "time.time" sont distingués d'un simple
#: "getenv". "urllib.parse" est VOLONTAIREMENT absent : c'est un analyseur
#: de chaîne, sans socket ni ouverture d'URL.
APPELS_INTERDITS = {
    "print", "open", "read_text", "write_text", "exec", "eval", "compile",
    "__import__", "input", "exit", "quit", "time.sleep", "time.time",
    "time.monotonic", "datetime.now", "datetime.utcnow", "os.getenv",
    "os.environ", "os.listdir", "os.walk", "os.remove", "os.makedirs",
    "os.mkdir", "sys.exit", "sys.stdout.write", "socket.socket",
    "requests.get", "requests.post", "httpx.get", "httpx.post", "urlopen",
    "logging.info", "logging.warning",
}


def _violations(source: str) -> list[str]:
    """Les violations de pureté trouvées dans un source, une par ligne."""
    trouvees: list[str] = []
    arbre = ast.parse(source)
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                if (alias.name in MODULES_INTERDITS
                        or alias.name.split(".")[0] in MODULES_INTERDITS):
                    trouvees.append("import " + alias.name)
        elif isinstance(noeud, ast.ImportFrom):
            nom = noeud.module or ""
            if nom in MODULES_INTERDITS or nom.split(".")[0] in MODULES_INTERDITS:
                trouvees.append("from " + nom + " import ...")
        elif isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            if nom in APPELS_INTERDITS:
                trouvees.append("appel " + nom + "()")
        elif isinstance(noeud, (ast.Global, ast.Nonlocal)):
            trouvees.append(type(noeud).__name__ + " " + str(noeud.names))
    return trouvees


class TestPureteDuModule:
    """Le module ne parle à PERSONNE : il est lisible hors ligne."""

    def test_le_module_ne_viole_rien(self):
        """Aucun import interdit, aucun appel au monde, aucun global mute."""
        violations = _violations(MODULE_PATH.read_text(encoding="utf-8"))
        assert violations == [], (
            "le module de resolution n'est plus pur : " + ", ".join(violations))

    def test_le_module_n_importe_que_la_bibliotheque_standard(self):
        """Les seuls imports sont "ast", "dataclasses" et "urllib.parse"."""
        arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
        importes: set[str] = set()
        for noeud in ast.walk(arbre):
            if isinstance(noeud, ast.Import):
                importes.update(a.name for a in noeud.names)
            elif isinstance(noeud, ast.ImportFrom):
                importes.add(noeud.module or "")
        assert importes <= {"__future__", "ast", "dataclasses", "urllib.parse"}, (
            "imports inattendus dans le module pur : " + str(sorted(importes)))

    def test_le_module_n_importe_pas_l_organe(self):
        """Pas de cycle : l'organe importe le module, jamais l'inverse."""
        source = MODULE_PATH.read_text(encoding="utf-8")
        assert "import check_obsolete_chat_model" not in source

    def test_le_temoin_negatif_du_detecteur_mord(self):
        """Le detecteur de pureté REFUSÉ un module qui parle au monde.

        C'est le témoin négatif : sans lui, un detecteur qui ne verrait
        rien passerait aussi bien. Chaque sabotage doit être refusé.
        """
        sabotages = {
            "import os": "import os\nos.environ['X']\n",
            "import subprocess": "import subprocess\nsubprocess.run(['ls'])\n",
            "import socket": "import socket\n",
            "import time": "import time\ntime.time()\n",
            "from urllib.request import urlopen":
                "from urllib.request import urlopen\n",
            "import de l'organe": "import check_obsolete_chat_model\n",
            "lecture de fichier": "open('x').read()\n",
            "ecriture de fichier": "open('x', 'w').write('y')\n",
            "sortie standard": "print('x')\n",
            "code de sortie": "import sys\nsys.exit(1)\n",
            "eval": "eval('1')\n",
            "global modifie": "X = 1\ndef f():\n    global X\n    X = 2\n",
        }
        for nom, source in sabotages.items():
            violations = _violations(source)
            assert violations, ("le temoin negatif " + repr(nom)
                                + " n'a pas ete detecte")

    def test_le_detecteur_accepte_un_module_pur(self):
        """Le detecteur ne refusé pas tout : un module pur passe."""
        source = ("import ast\n"
                  "from dataclasses import dataclass\n"
                  "from urllib.parse import urlsplit\n"
                  "@dataclass\n"
                  "class T:\n"
                  "    v: str\n"
                  "def f(t: T) -> str:\n"
                  "    return t.v.strip()\n")
        assert _violations(source) == []

    def test_le_module_ne_mute_pas_ses_entrees(self):
        """Il REND des décisions : les structures reçues restent intactes."""
        c = ctx(cell_index=3, func_name="f",
                locals={"m": bind.Binding("gpt-4o-mini", "literal", "lit")},
                local_dicts={"cfg": {"model": bind.Binding("gpt-4o", "literal", "c")}},
                multi_dicts={"bat": [{"model": bind.Binding("gpt-4o", "literal", "b")}]})
        module_values = {"g": bind.Binding("gpt-4o", "literal", "mod")}
        class_attr_values = {"C": {"llm_model": [bind.Binding("gpt-4o", "literal", "s")]}}
        avant = (copy.deepcopy(c), copy.deepcopy(module_values),
                 copy.deepcopy(class_attr_values))
        bind.bind_value(expr("m"), c, module_values)
        bind.plan_bind_target(cible("x = 1"), bind.UNRESOLVED, None, c, None)
        bind.plan_resolve_model_expr(expr("m"), c, False, class_attr_values, {}, {})
        assert (c, module_values, class_attr_values) == avant, (
            "le module pur a mute une structure qu'il avait recue")

    def test_le_module_est_deterministe(self):
        """Deux appels sur le MÊME nœud rendent la même décision.

        La liaison porte l'identité du nœud qu'elle décrit (c'est ce qui
        permet à l'organe de marquer la mention consommée) : deux nœuds
        distincts ont deux identités distinctes, un seul nœud en a une.
        """
        c = ctx(cell_index=1)
        noeud = expr("'gpt-4o'")
        premier = bind.plan_resolve_model_expr(noeud, c, False, {}, {}, {})
        second = bind.plan_resolve_model_expr(noeud, c, False, {}, {}, {})
        assert premier == second


# --- Classe d'un appel ---

class TestClassifyChatCall:
    """La CLASSE d'un appel : est-ce un site de chat ? (#22783)"""

    def test_le_site_openai_chat_completions(self):
        assert bind.classify_chat_call(
            appel("client.chat.completions.create(model='gpt-4o')"),
            False) == ("chat.completions.create", True)

    def test_le_site_chat_completions_parse(self):
        assert bind.classify_chat_call(
            appel("client.chat.completions.parse(model='gpt-4o')"),
            False) == ("chat.completions.parse", True)

    def test_le_site_responses_create(self):
        assert bind.classify_chat_call(
            appel("client.responses.create(model='gpt-4o')"),
            False) == ("responses.create", True)

    def test_le_site_chat_completion_legacy(self):
        assert bind.classify_chat_call(
            appel("openai.ChatCompletion.create(model='gpt-4o')"),
            False) == ("ChatCompletion.create", True)

    def test_le_site_chat_openai(self):
        assert bind.classify_chat_call(
            appel("ChatOpenAI(model='gpt-4o')"),
            False) == ("ChatOpenAI", True)

    def test_le_site_du_connecteur_semantic_kernel(self):
        """Un CONSTRUCTEUR de service : reconnu, mais marque comme tel."""
        assert bind.classify_chat_call(
            appel("OpenAIChatCompletion(ai_model_id='gpt-4o')"),
            False) == ("sk.OpenAIChatCompletion", True)

    def test_le_site_dspy_lm_qualifie(self):
        assert bind.classify_chat_call(
            appel("dspy.LM('gpt-4o')"), False) == ("dspy.LM", True)

    def test_le_site_dspy_lm_importe(self):
        """Le nom nu "LM" n'est un site que si dspy est importe."""
        assert bind.classify_chat_call(
            appel("LM('gpt-4o')"), True) == ("dspy.LM", True)

    def test_le_nom_nu_lm_sans_import_dspy_n_est_pas_un_site(self):
        assert bind.classify_chat_call(appel("LM('gpt-4o')"), False) is None

    def test_le_site_http_brut_requets(self):
        assert bind.classify_chat_call(
            appel("requests.post('https://api/v1/chat/completions', json=b)"),
            False) == ("http.chat.completions", False)

    def test_le_site_http_brut_httpx(self):
        assert bind.classify_chat_call(
            appel("httpx.post('https://api/v1/chat/completions', json=b)"),
            False) == ("http.chat.completions", False)

    def test_le_site_http_brut_urlopen(self):
        assert bind.classify_chat_call(
            appel("urllib.request.urlopen('https://api/v1/chat/completions')"),
            False) == ("http.chat.completions", False)

    def test_le_site_http_brut_urlopen_avec_un_request_construit(self):
        """La forme #28517 : le Request est construit à part."""
        assert bind.classify_chat_call(
            appel("urllib.request.urlopen(Request('https://api/v1/chat/completions'))"),
            False) == ("http.chat.completions", False)

    def test_le_site_http_brut_avec_url_par_nom_de_variable(self):
        """La forme #28955 : l'URL est un NOM, le module le résout."""
        noeud = appel("urllib.request.urlopen(url)")
        candidats = [expr("'https://api/v1/chat/completions'")]
        assert bind.classify_chat_call(
            noeud, False,
            request_urls_for=lambda nom: candidats) == ("http.chat.completions", False)

    def test_une_url_sans_route_chat_n_est_pas_un_site(self):
        assert bind.classify_chat_call(
            appel("requests.post('https://api/v1/models', json=b)"),
            False) is None

    def test_un_appel_inconnu_n_est_pas_un_site(self):
        assert bind.classify_chat_call(appel("print('x')"), False) is None


# --- Cibles de route et chaîne d'attributs ---

class TestCiblesDeRoute:
    """La route chat d'une URL, et la chaîne d'attributs d'un appel."""

    def test_la_route_chat_simple_est_reconnue(self):
        assert bind.targets_chat_completions(
            expr("'https://api/v1/chat/completions'")) is True

    def test_la_route_chat_avec_une_requete_est_reconnue(self):
        assert bind.targets_chat_completions(
            expr("'https://api/v1/chat/completions?x=1'")) is True

    def test_une_url_sans_route_chat_ne_l_est_pas(self):
        assert bind.targets_chat_completions(
            expr("'https://api/v1/models'")) is False

    def test_une_url_vide_ne_l_est_pas(self):
        assert bind.targets_chat_completions(expr("''")) is False

    def test_un_f_string_a_partie_litterale_est_reconnu(self):
        assert bind.targets_chat_completions(
            expr("f'{base}/chat/completions'")) is True

    def test_un_f_string_sans_route_litterale_ne_l_est_pas(self):
        assert bind.targets_chat_completions(
            expr("f'{base}/models'")) is False

    def test_une_url_dynamique_n_est_pas_reconnue(self):
        assert bind.targets_chat_completions(expr("url")) is False

    def test_none_n_est_pas_reconnu(self):
        assert bind.targets_chat_completions(None) is False

    def test_la_chaine_d_attributs_remonte_la_base(self):
        assert bind.attr_chain(
            expr("client.chat.completions.create")) == [
                "client", "chat", "completions", "create"]

    def test_la_chaine_d_attributs_sans_base_nom(self):
        assert bind.attr_chain(expr("f().g")) == ["g"]


# --- Valeur d'une expression ---

class TestBindValue:
    """La VALEUR d'une expression affectée."""

    def test_none_donne_non_resolu(self):
        assert bind.bind_value(None, ctx(), {}) is bind.UNRESOLVED

    def test_un_litteral_est_une_valeur(self):
        liaison = bind.bind_value(expr("'gpt-4o-mini'"), ctx(cell_index=2), {})
        assert liaison.value == "gpt-4o-mini"
        assert liaison.kind == "literal"
        assert "cell 2" in liaison.origin

    def test_le_defaut_de_getenv_est_une_valeur(self):
        liaison = bind.bind_value(
            expr("os.getenv('M', 'gpt-4o-mini')"), ctx(), {})
        assert liaison.value == "gpt-4o-mini"
        assert liaison.kind == "env_default"
        assert "os.getenv" in liaison.origin

    def test_le_defaut_de_environ_get_est_une_valeur(self):
        liaison = bind.bind_value(
            expr("os.environ.get('M', 'gpt-4o-mini')"), ctx(), {})
        assert liaison.value == "gpt-4o-mini"
        assert liaison.kind == "env_default"

    def test_un_getenv_sans_defaut_litteral_ne_resout_pas(self):
        liaison = bind.bind_value(expr("os.getenv('M')"), ctx(), {})
        assert liaison.value is None
        assert liaison.kind == "unresolved"

    def test_le_repli_du_or_cherche_le_premier_litteral(self):
        liaison = bind.bind_value(
            expr("m or os.getenv('M', 'gpt-4o-mini')"), ctx(), {})
        assert liaison.value == "gpt-4o-mini"
        assert "repli 'or'" in liaison.origin

    def test_un_or_sans_litteral_ne_resout_pas(self):
        liaison = bind.bind_value(expr("a or b"), ctx(), {})
        assert liaison.value is None
        assert "chaine 'or' sans litteral" in liaison.origin

    def test_un_nom_local_prend_la_valeur_locale(self):
        c = ctx(locals={"m": bind.Binding("gpt-4o-mini", "literal", "lit")})
        liaison = bind.bind_value(expr("m"), c, {})
        assert liaison.value == "gpt-4o-mini"
        assert "(local)" in liaison.origin

    def test_un_parametre_avec_defaut_prend_sa_valeur(self):
        defaut = bind.Binding("gpt-4o-mini", "literal", "defaut")
        c = ctx(func_name="f", func_params={"model": defaut})
        assert bind.bind_value(expr("model"), c, {}) is defaut

    def test_un_parametre_sans_defaut_ne_resout_pas(self):
        c = ctx(func_name="f", func_params={"model": None})
        assert bind.bind_value(expr("model"), c, {}) is bind.UNRESOLVED

    def test_un_nom_de_module_prend_la_valeur_de_module(self):
        module_values = {"m": bind.Binding("gpt-4o-mini", "literal", "mod")}
        liaison = bind.bind_value(expr("m"), ctx(), module_values)
        assert liaison.value == "gpt-4o-mini"
        assert "<- mod" in liaison.origin

    def test_un_nom_inconnu_ne_resout_pas(self):
        assert bind.bind_value(expr("inconnu"), ctx(), {}) is bind.UNRESOLVED

    def test_une_constante_non_chaine_ne_resout_pas(self):
        assert bind.bind_value(expr("42"), ctx(), {}) is bind.UNRESOLVED

    def test_un_appel_inconnu_ne_resout_pas(self):
        assert bind.bind_value(expr("calcul()"), ctx(), {}) is bind.UNRESOLVED


# --- Destination d'une liaison ---

class TestPlanBindTarget:
    """OU une valeur liée doit être écrite (le module décide)."""

    def test_portee_module_scalaire(self):
        liaison = bind.Binding("gpt-4o-mini", "literal", "lit")
        plan = bind.plan_bind_target(cible("x = 1"), liaison, None, ctx(), None)
        assert plan == (
            bind.SlotWrite("module_values", "x", liaison),
            bind.SlotWrite("dict_values", "x", mode="remove"),
            bind.SlotWrite("multi_dict_values", "x", mode="remove"),
        )

    def test_portee_module_dictionnaire(self):
        table = {"model": bind.Binding("gpt-4o-mini", "literal", "c")}
        plan = bind.plan_bind_target(cible("x = 1"), bind.UNRESOLVED, table,
                                     ctx(), None)
        assert plan == (
            bind.SlotWrite("dict_values", "x", table),
            bind.SlotWrite("module_values", "x", bind.UNRESOLVED),
            bind.SlotWrite("multi_dict_values", "x", mode="remove"),
        )

    def test_portee_module_batterie(self):
        tables = [{"model": bind.Binding("gpt-4o-mini", "literal", "b")}]
        plan = bind.plan_bind_target(cible("x = 1"), bind.UNRESOLVED, None,
                                     ctx(), tables)
        assert plan == (
            bind.SlotWrite("multi_dict_values", "x", tables),
            bind.SlotWrite("module_values", "x", bind.UNRESOLVED),
            bind.SlotWrite("dict_values", "x", mode="remove"),
        )

    def test_portee_locale_scalaire(self):
        """Dans un corps de fonction, la locale ne sort JAMAIS du scope."""
        liaison = bind.Binding("gpt-4o-mini", "literal", "lit")
        c = ctx(func_name="f")
        plan = bind.plan_bind_target(cible("x = 1"), liaison, None, c, None)
        assert plan == (
            bind.SlotWrite("locals", "x", liaison),
            bind.SlotWrite("local_dicts", "x", mode="remove"),
            bind.SlotWrite("multi_dicts", "x", mode="remove"),
        )

    def test_portee_locale_dictionnaire(self):
        table = {"model": bind.Binding("gpt-4o-mini", "literal", "c")}
        plan = bind.plan_bind_target(cible("x = 1"), bind.UNRESOLVED, table,
                                     ctx(func_name="f"), None)
        assert plan == (
            bind.SlotWrite("local_dicts", "x", table),
            bind.SlotWrite("multi_dicts", "x", mode="remove"),
        )

    def test_portee_locale_batterie(self):
        tables = [{"model": bind.Binding("gpt-4o-mini", "literal", "b")}]
        plan = bind.plan_bind_target(cible("x = 1"), bind.UNRESOLVED, None,
                                     ctx(class_name="C"), tables)
        assert plan == (
            bind.SlotWrite("multi_dicts", "x", tables),
            bind.SlotWrite("locals", "x", mode="remove"),
            bind.SlotWrite("local_dicts", "x", mode="remove"),
        )

    def test_une_cible_tuple_en_portee_locale_lie_chaque_nom(self):
        plan = bind.plan_bind_target(cible("a, b = 1, 2"), bind.UNRESOLVED,
                                     None, ctx(func_name="f"), None)
        assert plan == (
            bind.SlotWrite("locals", "a", bind.UNRESOLVED),
            bind.SlotWrite("locals", "b", bind.UNRESOLVED),
        )

    def test_une_cible_tuple_en_portee_module_ne_lie_rien(self):
        assert bind.plan_bind_target(cible("a, b = 1, 2"), bind.UNRESOLVED,
                                     None, ctx(), None) == ()

    def test_un_attribut_self_en_classe_est_empile(self):
        liaison = bind.Binding("gpt-4o-mini", "literal", "lit")
        c = ctx(class_name="C", cell_index=4)
        plan = bind.plan_bind_target(cible("self.llm_model = 1"), liaison, None,
                                     c, None)
        assert len(plan) == 1
        assert plan[0].container == "class_attr_values"
        assert plan[0].attr == "llm_model"
        assert plan[0].class_name == "C"
        assert plan[0].mode == "append"
        assert plan[0].value.value == "gpt-4o-mini"
        assert "self.C" in plan[0].value.origin

    def test_un_attribut_self_avec_liaison_non_resolue_n_est_pas_empile(self):
        plan = bind.plan_bind_target(cible("self.llm_model = 1"),
                                     bind.UNRESOLVED, None,
                                     ctx(class_name="C"), None)
        assert plan == ()

    def test_un_attribut_self_hors_classe_n_est_pas_empile(self):
        plan = bind.plan_bind_target(cible("self.llm_model = 1"),
                                     bind.Binding("gpt-4o", "literal", "l"),
                                     None, ctx(), None)
        assert plan == ()

    def test_un_attribut_autre_que_self_n_est_pas_empile(self):
        plan = bind.plan_bind_target(cible("autre.x = 1"),
                                     bind.Binding("gpt-4o", "literal", "l"),
                                     None, ctx(class_name="C"), None)
        assert plan == ()


# --- Stratégie de résolution d'une expression de modèle ---

class TestPlanResolveModelExpr:
    """COMMENT une expression de modèle se résout (le module décide)."""

    def test_un_litteral_s_evaluate(self):
        decision = bind.plan_resolve_model_expr(expr("'gpt-4o'"), ctx(),
                                                 False, {}, {}, {})
        assert decision.kind == "evaluate"
        assert decision.binding.value == "gpt-4o"

    def test_un_nom_se_resout(self):
        decision = bind.plan_resolve_model_expr(expr("m"), ctx(), False,
                                                {}, {}, {})
        assert decision.kind == "resolve_name"
        assert decision.name == "m"

    def test_un_attribut_self_est_differe_en_classe(self):
        decision = bind.plan_resolve_model_expr(
            expr("self.llm_model"), ctx(class_name="C"), True, {}, {}, {})
        assert decision.kind == "defer_self"
        assert decision.attr == "llm_model"
        assert decision.class_name == "C"

    def test_un_attribut_self_lie_s_evaluate(self):
        liaison = bind.Binding("gpt-4o-mini", "literal", "lit")
        decision = bind.plan_resolve_model_expr(
            expr("self.llm_model"), ctx(class_name="C"), False,
            {"C": {"llm_model": [liaison]}}, {}, {})
        assert decision.kind == "evaluate"
        assert decision.binding is liaison

    def test_un_attribut_self_non_lie_ne_resout_pas(self):
        decision = bind.plan_resolve_model_expr(
            expr("self.llm_model"), ctx(class_name="C"), False,
            {"C": {}}, {}, {})
        assert decision.kind == "unresolved"
        assert decision.reason == "self.llm_model non lie"

    def test_un_attribut_self_hors_classe_ne_resout_pas(self):
        decision = bind.plan_resolve_model_expr(
            expr("self.llm_model"), ctx(), False, {}, {}, {})
        assert decision.kind == "unresolved"
        assert decision.reason == "self hors classe"

    def test_une_cle_de_dictionnaire_local_s_evalue(self):
        liaison = bind.Binding("gpt-4o-mini", "literal", "c")
        c = ctx(local_dicts={"cfg": {"model": liaison}})
        decision = bind.plan_resolve_model_expr(expr("cfg['model']"), c,
                                                 False, {}, {}, {})
        assert decision.kind == "evaluate"
        assert decision.binding is liaison

    def test_une_cle_de_dictionnaire_de_module_s_evalue(self):
        liaison = bind.Binding("gpt-4o-mini", "literal", "c")
        decision = bind.plan_resolve_model_expr(
            expr("cfg['model']"), ctx(), False, {},
            {"cfg": {"model": liaison}}, {})
        assert decision.kind == "evaluate"
        assert decision.binding is liaison

    def test_un_nom_local_masque_le_dictionnaire_de_module(self):
        """Le nom local gagne : jamais de repli sur la table module."""
        liaison = bind.Binding("gpt-4o-mini", "literal", "c")
        c = ctx(locals={"cfg": bind.Binding("autre", "literal", "l")})
        decision = bind.plan_resolve_model_expr(
            expr("cfg['model']"), c, False, {}, {"cfg": {"model": liaison}}, {})
        assert decision.kind == "unresolved"
        assert decision.reason.startswith("cle ")

    def test_une_cle_absente_ne_resout_pas(self):
        c = ctx(local_dicts={"cfg": {"autre": bind.Binding("x", "literal", "c")}})
        decision = bind.plan_resolve_model_expr(expr("cfg['model']"), c,
                                                 False, {}, {}, {})
        assert decision.kind == "unresolved"
        assert decision.reason.startswith("cle ")

    def test_une_batterie_s_evalue_entree_par_entree(self):
        liaison = bind.Binding("gpt-4o-mini", "literal", "b")
        c = ctx(multi_dicts={"bat": [{"model": liaison}]})
        decision = bind.plan_resolve_model_expr(expr("bat['model']"), c,
                                                 False, {}, {}, {})
        assert decision.kind == "evaluate_many"
        assert decision.bindings == (liaison,)

    def test_une_batterie_indexee_s_evalue(self):
        liaison = bind.Binding("gpt-4o-mini", "literal", "b")
        c = ctx(multi_dicts={"bat": [{"model": bind.Binding("x", "literal", "o")},
                                     {"model": liaison}]})
        decision = bind.plan_resolve_model_expr(expr("bat[1]['model']"), c,
                                                 False, {}, {}, {})
        assert decision.kind == "evaluate_many"
        assert decision.bindings == (liaison,)

    def test_un_index_dynamique_ne_resout_pas(self):
        c = ctx(multi_dicts={"bat": [{"model": bind.Binding("x", "literal", "o")}]})
        decision = bind.plan_resolve_model_expr(expr("bat[i]['model']"), c,
                                                 False, {}, {}, {})
        assert decision.kind == "unresolved"
        assert decision.reason.startswith("index ")

    def test_une_expression_dynamique_ne_resout_pas(self):
        decision = bind.plan_resolve_model_expr(expr("1 + 1"), ctx(), False,
                                                {}, {}, {})
        assert decision.kind == "unresolved"
        assert decision.reason == "expression dynamique (BinOp)"

    def test_un_f_string_ne_resout_pas(self):
        decision = bind.plan_resolve_model_expr(expr("f'{x}'"), ctx(), False,
                                                {}, {}, {})
        assert decision.kind == "unresolved"
        assert decision.reason == "f-string dynamique"


# --- L'organe ---

class TestOrgane:
    """L'organe expose toujours les noms extraits -- le contrat ne change pas."""

    def test_l_organe_expose_les_quatre_noms_extraits(self):
        """classify_chat_call était une fonction de module, les trois
        autres des méthodes du scanner : ils restent là où ils étaient."""
        import check_obsolete_chat_model as organe
        assert hasattr(organe, "classify_chat_call"), (
            "l'organe n'expose plus classify_chat_call")
        for nom in ("resolve_model_expr", "bind_value", "bind_target"):
            assert hasattr(organe.NotebookScanner, nom), (
                "l'organe n'expose plus " + nom)

    def test_les_alias_de_l_organe_pointent_sur_le_module_pur(self):
        import check_obsolete_chat_model as organe
        assert organe.classify_chat_call is bind.classify_chat_call
        assert organe.Binding is bind.Binding
        assert organe.Ctx is bind.Ctx
        assert organe.UNRESOLVED is bind.UNRESOLVED
        assert organe.attr_chain is bind.attr_chain
        assert organe.targets_chat_completions is bind.targets_chat_completions

    def test_l_organe_importe_le_module_pur_une_seule_fois(self):
        import check_obsolete_chat_model as organe
        assert organe.bind_module is bind

    def test_l_organe_ne_signale_toujours_pas_de_finding_sur_un_carnet_sain(self):
        """Le contrat observable : un carnet sans modèle obsolète reste muet."""
        import check_obsolete_chat_model as organe
        carnet = {"cells": [{"cell_type": "code", "id": "c1",
                             "source": "x = 'gpt-5.6-sol'\n",
                             "outputs": [], "execution_count": 1}],
                  "metadata": {}, "nbformat": 4, "nbformat_minor": 5}
        scanner = organe.NotebookScanner("mem")
        scanner.scan(carnet["cells"])
        assert scanner.findings == []
