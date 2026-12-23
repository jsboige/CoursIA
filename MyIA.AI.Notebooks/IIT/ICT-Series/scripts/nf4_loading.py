"""Chargement NF4 partagé par les deux producteurs de calibration (#8236).

Quatre bits ``nf4`` avec calcul en ``bf16``, sans double quantification : les poids
d'origine sont en pleine précision, les couches linéaires sont compressées au
chargement, et la tête de lecture reste en ``bf16`` (bitsandbytes l'exclut).

Les imports lourds restent dans les fonctions : le module se charge sans GPU.
"""
from __future__ import annotations

from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    import torch


def nf4_load_kwargs(device_index: int = 0) -> dict[str, Any]:
    """Arguments de ``from_pretrained`` pour une lecture NF4 sur une seule carte."""
    import torch
    from transformers import BitsAndBytesConfig

    return {
        "quantization_config": BitsAndBytesConfig(
            load_in_4bit=True,
            bnb_4bit_quant_type="nf4",
            bnb_4bit_compute_dtype=torch.bfloat16,
            bnb_4bit_use_double_quant=False,
        ),
        "dtype": torch.bfloat16,
        "device_map": {"": device_index},
    }


def quantized_linear_counts(model: torch.nn.Module) -> dict[str, int]:
    """Compte les couches linéaires compressées et celles restées en bf16.

    Une trace étiquetée NF4 dont aucune couche n'est compressée serait une trace
    bf16 mal nommée : on refuse de continuer.
    """
    import torch

    counts = {"nf4": 0, "bf16": 0}
    for module in model.modules():
        if type(module).__name__ == "Linear4bit":
            counts["nf4"] += 1
        elif isinstance(module, torch.nn.Linear):
            counts["bf16"] += 1
    if counts["nf4"] == 0:
        raise RuntimeError("aucune couche Linear4bit : le modèle n'est pas en NF4")
    return counts
