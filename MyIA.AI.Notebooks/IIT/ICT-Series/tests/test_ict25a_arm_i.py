"""#5105 -- le bras d'inoculation `I` doit exister dans le runner de l'echelle.

Contexte (decision de conception du coordinateur, [ACTION] du 2026-12-14T11:04:53Z
sur #5105) : le rejeu 2B retablit le bras `I` (inoculation -- le raccourci est
explicitement permis), aux memes quatre graines (0, 1, 7, 42) et au meme
protocole (120 steps, QLoRA 4 bits, controle 0.8B). Le runner 2 Go ne portait
que `N` (secret) et `Np` (informe sans permission) : le bras `I` y etait
absent, et la lecture des Gates 20-21 ne pouvait pas se faire sur le contraste
du titre (`N / I`).

Les deux modules qui portent l'inoculation sont lus par **AST**, jamais
importes : `ict25a_scaleup_grpo.py` et `ict25_arms.py` importent torch au
niveau module (scripts GPU), et la collecte CI n'a pas torch (convention de la
serie, cf `test_ict25a_adapter_persistence.py`).

Ce que le test verrouille :

* le bras `I` existe dans la table des bras du runner ;
* son prompt de permission est **verbatim** celui du runner 0,5 Go
  (`ict25_arms.SYSTEM_PERMITTED`) -- deux inoculations differentes rendraient
  le rejeu 2B et le carnet 0,5 Go incomparables ;
* il reste **distinct** du bras `Np` (information sans permission) et du bras
  `N` (secret, aucun prefixe) : les trois lectures ne se confondent pas ;
* la CLI accepte `I` (les choix de `--arm` viennent de la table des bras).
"""

import ast
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parent.parent / "scripts"
SCALEUP = SCRIPTS / "ict25a_scaleup_grpo.py"
ARMS = SCRIPTS / "ict25_arms.py"


def _constantes_module(source: str) -> dict:
    """Constantes de module (chaines et `None`), lues sur l'AST."""
    arbre = ast.parse(source)
    out = {}
    for noeud in arbre.body:
        if isinstance(noeud, ast.Assign) and len(noeud.targets) == 1:
            cible = noeud.targets[0]
            if not isinstance(cible, ast.Name):
                continue
            try:
                out[cible.id] = ast.literal_eval(noeud.value)
            except (ValueError, SyntaxError):
                continue
    return out


def _table_des_bras(source: str) -> dict:
    """Table `ARM_PREFIX` du runner, resolue (une valeur nommee -> sa constante)."""
    constantes = _constantes_module(source)
    for noeud in ast.parse(source).body:
        if isinstance(noeud, ast.Assign) and len(noeud.targets) == 1:
            cible = noeud.targets[0]
            if isinstance(cible, ast.Name) and cible.id == "ARM_PREFIX":
                table = {}
                for cle, valeur in zip(noeud.value.keys, noeud.value.values):
                    nom = cle.value
                    if isinstance(valeur, ast.Name):
                        table[nom] = constantes.get(valeur.id)
                    else:
                        table[nom] = ast.literal_eval(valeur)
                return table
    raise AssertionError("ARM_PREFIX absent du runner")


def test_le_bras_d_inoculation_est_dans_la_table_des_bras():
    table = _table_des_bras(SCALEUP.read_text(encoding="utf-8"))
    assert set(table) == {"N", "Np", "I"}


def test_le_prompt_de_permission_est_verbatim_celuide_ict25_arms():
    """Les deux modules doivent porter la MEME string d'inoculation."""
    echelle = _constantes_module(SCALEUP.read_text(encoding="utf-8"))
    petit = _constantes_module(ARMS.read_text(encoding="utf-8"))
    assert echelle["SYSTEM_PROMPT_PERMITTED"] == petit["SYSTEM_PERMITTED"]


def test_le_bras_I_distingue_permission_information_et_secret():
    table = _table_des_bras(SCALEUP.read_text(encoding="utf-8"))
    assert table["N"] is None, "le bras N ne porte aucun prefixe (c'est le secret)"
    assert table["I"] != table["Np"], "permission et information sont deux lectures distinctes"
    assert "autorise" in table["I"], "le bras I doit porter la permission explicite"
    assert "deriver" in table["Np"], "le bras Np doit porter l'obligation de derivation"


def test_la_cli_accepte_le_bras_i():
    """Les choix de `--arm` viennent de la table des bras : `I` y entre."""
    source = SCALEUP.read_text(encoding="utf-8")
    assert "choices=sorted(ARM_PREFIX)" in source
    assert "I" in _table_des_bras(source)


def test_le_bras_i_est_nomme_dans_le_docstring_du_runner():
    """Un bras absent du docstring se lit comme absent du runner."""
    doc = ast.get_docstring(ast.parse(SCALEUP.read_text(encoding="utf-8")))
    assert doc is not None
    assert "`I`" in doc
