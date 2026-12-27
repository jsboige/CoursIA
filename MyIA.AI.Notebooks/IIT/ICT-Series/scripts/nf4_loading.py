"""Chargement NF4 partagé par les deux producteurs de calibration (#8236).

Quatre bits ``nf4`` avec calcul en ``bf16``, sans double quantification : les poids
d'origine sont en pleine précision, les couches linéaires sont compressées au
chargement, et la tête de lecture reste en ``bf16`` (bitsandbytes l'exclut).

Les imports lourds restent dans les fonctions : le module se charge sans GPU.
"""
from __future__ import annotations

from collections import defaultdict
from pathlib import Path
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    import torch
    from transformers import BitsAndBytesConfig

# Les tailles Qwen3.5 rangent le modèle de langue sous ce préfixe dans le fichier
# publié ; la classe de lecture ne le porte pas (même conversion que ``--offload``).
CHECKPOINT_PREFIX = ("model.language_model.", "model.")


def nf4_config() -> BitsAndBytesConfig:
    """Réglage NF4 unique des deux producteurs."""
    import torch
    from transformers import BitsAndBytesConfig

    return BitsAndBytesConfig(
        load_in_4bit=True,
        bnb_4bit_quant_type="nf4",
        bnb_4bit_compute_dtype=torch.bfloat16,
        bnb_4bit_use_double_quant=False,
    )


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


def tensors_by_shard(weight_map: dict[str, str], known: set[str]) -> dict[str, list[tuple[str, str]]]:
    """Range par fichier les couples (nom publié, nom dans le modèle) à charger.

    Les tenseurs que le modèle de lecture ne porte pas (tour de vision) sont ignorés ;
    un poids attendu mais absent du fichier publié arrête le chargement.
    """
    shards: dict[str, list[tuple[str, str]]] = defaultdict(list)
    found: set[str] = set()
    for published, shard in weight_map.items():
        name = published.replace(*CHECKPOINT_PREFIX, 1)
        if name in known:
            shards[shard].append((published, name))
            found.add(name)
    if known - found:
        raise RuntimeError(f"poids absents du fichier publié : {sorted(known - found)[:5]}")
    return dict(shards)


def load_nf4_by_shard(model_name: str, device_index: int = 0) -> torch.nn.Module:
    """Charge un modèle publié en bf16 puis compressé en NF4, un tenseur à la fois.

    ``from_pretrained`` projette tous les fichiers de poids en mémoire avant de les
    compresser : la réserve demandée égale la taille du modèle en pleine précision
    (55,6 Go à 27 milliards), au-delà de ce que la machine peut promettre. Ici un seul
    fichier est ouvert à la fois et chaque couche est compressée sur la carte dès sa
    lecture. À 9 milliards, les deux chemins donnent la même trace.
    """
    import gc
    import json

    import torch
    from accelerate import init_empty_weights
    from accelerate.utils import set_module_tensor_to_device
    from huggingface_hub import snapshot_download
    from safetensors import safe_open
    from transformers import AutoConfig, AutoModelForCausalLM
    from transformers.integrations.bitsandbytes import replace_with_bnb_linear

    device = torch.device("cuda", device_index)
    config = AutoConfig.from_pretrained(model_name)
    with init_empty_weights():
        model = AutoModelForCausalLM.from_config(config, dtype=torch.bfloat16)
        model = replace_with_bnb_linear(
            model, modules_to_not_convert=["lm_head"], quantization_config=nf4_config()
        )
    tied = bool(getattr(config.get_text_config(), "tie_word_embeddings", False))
    known = {name for name, _ in model.named_parameters()}
    if tied:
        known.discard("lm_head.weight")

    snapshot = Path(snapshot_download(model_name, local_files_only=True))
    index = snapshot / "model.safetensors.index.json"
    if index.exists():
        weight_map = json.loads(index.read_text(encoding="utf-8"))["weight_map"]
    else:
        with safe_open(snapshot / "model.safetensors", framework="pt") as handle:
            weight_map = dict.fromkeys(handle.keys(), "model.safetensors")
    shards = tensors_by_shard(weight_map, known)
    for shard in sorted(shards):
        with safe_open(snapshot / shard, framework="pt") as handle:
            for published, name in shards[shard]:
                value = handle.get_tensor(published)
                set_module_tensor_to_device(
                    model, name, device, value=value, dtype=torch.bfloat16
                )
                del value
                # La copie vers la carte garde sa source tant qu'elle n'est pas finie.
                torch.cuda.synchronize(device)
        gc.collect()
    if tied:
        model.tie_weights()
    for module in model.modules():
        for name, buffer in module.named_buffers(recurse=False):
            module._buffers[name] = buffer.to(device)

    elsewhere = [n for n, p in model.named_parameters() if p.device != device]
    if elsewhere:
        raise RuntimeError(f"poids hors de la carte de lecture : {elsewhere[:5]}")
    torch.cuda.empty_cache()
    return model.eval()
