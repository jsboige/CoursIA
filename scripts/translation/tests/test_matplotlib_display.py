"""Contrôles des chaînes affichées et de leur provenance syntaxique."""
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import check_code_translation as cct  # noqa: E402


def test_python_display_number_sequence_is_preserved():
    assert cct.python_check('print("Exercice 1 : triplets redondants")',
                            'print("Exercise 1: redundant triples")')[0]
    for translated in ('Exercise 2: redundant triples', 'Exercise: redundant triples',
                       'Exercise 1.0: redundant triples', 'Exercise -1: redundant triples'):
        assert not cct.python_check('print("Exercice 1 : triplets redondants")',
                                    f'print({translated!r})')[0]
    assert not cct.python_check('print("Prix 5 €")', 'print("Price 5 €")')[0]
    assert not cct.python_check('print("Taux 5 %")', 'print("Rate 5 %")')[0]


def test_matplotlib_labels_with_local_provenance():
    before = ('import matplotlib.pyplot as plt\nimport matplotlib.patches as mpatches\n'
              'fig, ax = plt.subplots()\n'
              'mpatches.Patch(color="red", label="Film")\n'
              'ax.set_title("Titre")\nax.set_xlabel("Temps")\n'
              'ax.set_ylabel("Valeur")\nfig.suptitle("Resume")')
    after = before.replace('label="Film"', 'label="Movie"').replace(
        '"Titre"', '"Title"').replace('"Temps"', '"Time"').replace(
        '"Valeur"', '"Value"').replace('"Resume"', '"Summary"')
    assert cct.python_check(before, after)[0]
    assert not cct.python_check(before, after.replace('color="red"', 'color="blue"'))[0]
    assert not cct.python_check('ax.set_title("Titre")', 'ax.set_title("Title")')[0]


@pytest.mark.parametrize('before', [
    'import matplotlib.pyplot as plt\nfig, ax = plt.subplots()\nax = store\nax.set_title("Titre")',
    'import matplotlib.patches as mpatches\nimport storage as mpatches\nmpatches.Patch(label="Titre")',
    'import matplotlib.pyplot as plt\ndef plt(): pass\nplt.title("Titre")',
    'import matplotlib.pyplot as plt\nfig, ax = plt.subplots()\nclass ax: pass\nax.set_title("Titre")',
    'import matplotlib.pyplot as plt\nfig, ax = plt.subplots()\ntry: pass\nexcept ValueError as ax: pass\nax.set_title("Titre")',
    'import matplotlib.pyplot as plt\nfig, ax = plt.subplots()\nax.set_title = sink\nax.set_title("Titre")',
    'import matplotlib.pyplot as plt\nplt.subplots = factory\nfig, ax = plt.subplots()\nax.set_title("Titre")',
    'import matplotlib.pyplot as plt\nfig, ax = plt.subplots()\nglobals()["ax"] = obj\nax.set_title("Titre")',
    'plt.title("Titre")\nimport matplotlib.pyplot as plt',
])
def test_matplotlib_shadowed_or_mutated_provenance_is_rejected(before):
    assert not cct.python_check(before, before.replace('"Titre"', '"Title"'))[0]
