"""Temoins de LIAISON pour ``check_obsolete_chat_model`` (#32364).

Le signalement #32364 reproduit deux formes que l'organe ne liait pas :
l'ATTRIBUT DE CLASSE (``model = "gpt-4o-mini"`` dans le corps d'une
classe, lu par ``self.model`` / ``Classe.model`` / ``instance.model``) et
la CIBLE TUPLE EN PORTEE MODULE (``MODEL, OTHER = "gpt-4o-mini", "x"``).

Chaque forme a son temoin POSITIF (le cas lie doit rougir) et son temoin
NEGATIF (le cas qui ne doit PAS rougir : une instance d'une autre
classe, une cible tuple non utilisee, une instance non typee). Les
temoins negatifs sont la contre-epreuve du cliquet de resolution borne :
lier l'attribut d'une classe sur une instance d'une AUTRE classe, ou
attribuer a une cible la valeur d'une autre cible, serait un faux
positif.

Aucun reseau, aucun kernel.
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from check_obsolete_chat_model import NotebookScanner  # noqa: E402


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


# ---------------------------------------------------------------------------
# Temoin de controle : la forme deja liee rougeit toujours
# ---------------------------------------------------------------------------

def test_control_literal_name_flagged():
    report = _analyze(nb(code(
        'llm_model = "gpt-4o-mini"\n'
        'client.chat.completions.create(model=llm_model, messages=[])')))
    assert len(report["findings"]) == 1
    assert report["findings"][0]["model"] == "gpt-4o-mini"


# ---------------------------------------------------------------------------
# Angle mort 1 : l'attribut de classe
# ---------------------------------------------------------------------------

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


# ---------------------------------------------------------------------------
# Angle mort 2 : la cible tuple en portee module
# ---------------------------------------------------------------------------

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
