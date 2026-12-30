"""Tests unitaires du choix *version-aware* de ``low_cpu_mem_usage`` (#35181).

Le drapeau `low_cpu_mem_usage=True` fait charger le modele sur le device
*meta* puis copier chaque tenseur a sa destination : sans lui, transformers
materialise une copie CPU complete du *state dict*. Sur un siege dont la
**limite de commit** (RAM + pagefile) est juste, l'echec vient du systeme de
fichiers et non de la carte -- `OSError: le fichier de pagination est
insuffisant (os error 1455)`, leve dans `safe_open`, avant le moindre calcul.

Mais le drapeau a **disparu de l'API** de `from_pretrained` en transformers
5.x (le comportement est devenu le defaut) : le passer sur ces versions leve
une erreur. Le correctif est donc un enrobage *version-aware*, et ce qu'il
promet tient en une phrase : **les kwargs produits sont acceptables par le
chargeur installe, quelle que soit sa version**.

Les tests ne chargent ni torch ni transformers : ils s'appuient sur des
doubles dont la signature imite celle d'un vrai chargeur. Le double est
l'organe natif du test (le comportement observable est "le chargeur accepte-t-il
ce qu'on lui passe ?").
"""

from __future__ import annotations

from typing import Any, Optional

import pytest

from ict.model_loading import low_cpu_mem_kwargs


class _Chargeur4x:
    """Double d'un `from_pretrained` de transformers 4.x.

    Le parametre `low_cpu_mem_usage` existe et vaut `False` par defaut --
    il est donc **explicite** dans la signature, comme dans le vrai
    chargeur : c'est cette explicite qui rend l'introspection utile.
    """

    def __init__(self, **kwargs: Any) -> None:
        self.kwargs = kwargs

    def __call__(self, model_id: str, low_cpu_mem_usage: Optional[bool] = None,
                 **kwargs: Any) -> "_Chargeur4x":
        self.kwargs.update(kwargs)
        self.kwargs["low_cpu_mem_usage"] = low_cpu_mem_usage
        return self


class _Chargeur5x(_Chargeur4x):
    """Double d'un `from_pretrained` de transformers 5.x.

    Le parametre `low_cpu_mem_usage` n'existe plus : le passer leve une
    erreur, exactement comme le vrai chargeur.
    """

    def __call__(self, model_id: str, **kwargs: Any) -> "_Chargeur5x":
        if "low_cpu_mem_usage" in kwargs:
            raise TypeError(
                "from_pretrained() got an unexpected keyword argument "
                "'low_cpu_mem_usage'"
            )
        self.kwargs.update(kwargs)
        return self


def test_4x_recoit_le_drapeau() -> None:
    """Sous transformers 4.x, le drapeau est passe a `True`."""
    chargeur = _Chargeur4x()
    kwargs = low_cpu_mem_kwargs(chargeur.__call__)
    assert kwargs == {"low_cpu_mem_usage": True}


def test_5x_ne_recoit_pas_le_drapeau() -> None:
    """Sous transformers 5.x, le drapeau est absent (il n'existe plus)."""
    chargeur = _Chargeur5x()
    kwargs = low_cpu_mem_kwargs(chargeur.__call__)
    assert kwargs == {}


def test_5x_ne_leve_pas_sur_un_chargeur_reel() -> None:
    """Le contrat : les kwargs produits passent sur le chargeur 5.x.

    Témoin négatif : le meme appel SANS l'enrobage echoue (TypeError).
    """
    with pytest.raises(TypeError):
        _Chargeur5x()("Qwen/Qwen3-1.7B", low_cpu_mem_usage=True)

    chargeur = _Chargeur5x()
    chargeur("Qwen/Qwen3-1.7B", **low_cpu_mem_kwargs(chargeur.__call__))
    assert "low_cpu_mem_usage" not in chargeur.kwargs


def test_4x_accepte_le_kwargs_produit() -> None:
    """Le contrat, cote 4.x : le chargeur accepte et recoit le drapeau."""
    chargeur = _Chargeur4x()
    chargeur("Qwen/Qwen3-1.7B", **low_cpu_mem_kwargs(chargeur.__call__))
    assert chargeur.kwargs["low_cpu_mem_usage"] is True


def test_chargeur_a_kwargs_quelconque_ne_recoit_rien() -> None:
    """Un `**kwargs` attrape-tout ne prouve rien : on ne passe rien.

    C'est le defaut de la bibliotheque qui s'applique, jamais une invention.
    """
    def chargeur_aveugle(model_id: str, **kwargs: Any) -> None:
        return None

    assert low_cpu_mem_kwargs(chargeur_aveugle) == {}


def test_chargeur_non_introspectable_ne_leve_pas() -> None:
    """Un objet non introspectable ne doit pas faire echouer le chargement."""
    class _Opaque:
        def __call__(self, *args: Any, **kwargs: Any) -> None:
            return None

    assert low_cpu_mem_kwargs(_Opaque()) == {}
    # Un objet sans signature du tout (builtin simule).
    assert low_cpu_mem_kwargs(object()) == {}


def test_le_module_ne_charge_pas_torch_ni_transformers() -> None:
    """`ict/` reste numpy-only : le module ne tire ni torch ni transformers.

    Le test verifie l'absence de ces imports dans le source du module --
    pas l'absence dans `sys.modules`, qui dependrait de l'ordre de run.
    """
    import inspect

    from ict import model_loading

    source = inspect.getsource(model_loading)
    assert "import torch" not in source
    assert "import transformers" not in source


def test_signature_du_type_est_annote() -> None:
    """Le type de retour est `dict` : le contrat est stable."""
    result: dict = low_cpu_mem_kwargs(_Chargeur4x().__call__)
    assert isinstance(result, dict)


def test_chargeur_avec_parametre_optionnel() -> None:
    """Un `low_cpu_mem_usage` optionnel (defaut `None`) compte comme present.

    C'est le cas de certains Transformers : le parametre existe mais n'est pas
    obligatoire. Le passer a `True` reste correct et reste accepte.
    """
    def chargeur(model_id: str, low_cpu_mem_usage: Optional[bool] = None,
                **kwargs: Any) -> None:
        return None

    assert low_cpu_mem_kwargs(chargeur) == {"low_cpu_mem_usage": True}
