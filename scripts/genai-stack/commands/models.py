#!/usr/bin/env python3
"""
commands/models.py - Gestion des modeles GenAI

Sous-commandes :
    genai.py models download-qwen       # Telecharger modeles Qwen FP8 (~29GB)
    genai.py models download-qwen-image-21  # Telecharger Qwen-Image 2.1 INT8 (~16GB)
    genai.py models download-qwen-edit-2511 # Telecharger Qwen-Image-Edit 2511 GGUF (~22GB)
    genai.py models download-nunchaku   # Telecharger modeles Nunchaku INT4 (~4GB)
    genai.py models setup-zimage        # Configurer Z-Image/Lumina
    genai.py models list-checkpoints    # Lister checkpoints ComfyUI
    genai.py models list-nodes          # Lister custom nodes ComfyUI
"""

import os
import sys
import json
import time
import shutil
import subprocess
import ssl
import urllib.request
from pathlib import Path
from typing import Optional, List, Dict

_script_dir = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(_script_dir))

from config import SHARED_MODELS_DIR, SERVICES_DIR


# --- Modeles Qwen FP8 ---

QWEN_MODELS = [
    {
        "name": "Diffusion Model (UNET)",
        "repo_id": "Comfy-Org/Qwen-Image-Edit_ComfyUI",
        "filename": "split_files/diffusion_models/qwen_image_edit_2509_fp8_e4m3fn.safetensors",
        "local_name": "qwen_image_edit_2509_fp8_e4m3fn.safetensors",
        "subdir": "diffusion_models",
        "size_gb": 20.0,
    },
    {
        "name": "Text Encoder (CLIP)",
        "repo_id": "Comfy-Org/Qwen-Image_ComfyUI",
        "filename": "split_files/text_encoders/qwen_2.5_vl_7b_fp8_scaled.safetensors",
        "local_name": "qwen_2.5_vl_7b_fp8_scaled.safetensors",
        "subdir": "text_encoders",
        "size_gb": 8.8,
    },
    {
        "name": "VAE",
        "repo_id": "Comfy-Org/Qwen-Image_ComfyUI",
        "filename": "split_files/vae/qwen_image_vae.safetensors",
        "local_name": "qwen_image_vae.safetensors",
        "subdir": "vae",
        "size_gb": 0.243,
    },
]

# --- Modeles Qwen-Image 2.1 (palier INT8 convrot) ---
#
# Palier INT8 et NON BF16, sur mesure du 2026-09-21 : le BF16 demande
# 14.23 + 17.53 + 0.68 = 32,4 GB de VRAM et ne tient PAS sur la RTX 3090
# (24 576 Mio, ~21 Go libres) sans offload, la ou l'INT8 demande 16,1 Go.
#
# Les noms de fichiers sont ceux du depot, verifies par HEAD le 2026-09-21
# (HTTP 200 + content-length concordant). ATTENTION :
# `Comfy-Org/Qwen-Image-2.1` ne porte PAS le prefixe `split_files/` des
# entrees Qwen-Image-Edit ci-dessus -- le copier rend un 404 (controle
# negatif mesure, #17234).
QWEN_IMAGE_21_MODELS = [
    {
        "name": "Diffusion Model (INT8 convrot)",
        "repo_id": "Comfy-Org/Qwen-Image-2.1",
        "filename": "diffusion_models/qwen_image_2.1_int8_convrot.safetensors",
        "local_name": "qwen_image_2.1_int8_convrot.safetensors",
        "subdir": "diffusion_models",
        "size_gb": 6.758,
    },
    {
        "name": "Text Encoder (INT8 convrot)",
        "repo_id": "Comfy-Org/Qwen-Image-2.1",
        "filename": "text_encoders/qwen3vl_8b_int8_convrot.safetensors",
        "local_name": "qwen3vl_8b_int8_convrot.safetensors",
        "subdir": "text_encoders",
        "size_gb": 8.709,
    },
    {
        "name": "VAE",
        "repo_id": "Comfy-Org/Qwen-Image-2.1",
        "filename": "vae/qwen_image_2.1_vae_bf16.safetensors",
        "local_name": "qwen_image_2.1_vae_bf16.safetensors",
        "subdir": "vae",
        "size_gb": 0.629,
    },
]

# --- Modeles Qwen-Image-Edit 2511 (edition d'image, palier GGUF Q4_K_M) ---
#
# Jeu de `MODEL_CONFIGS["qwen"]` et de `workflow_qwen_edit_2511.json`. Les
# quatre depots sont sous Apache 2.0 et sans formulaire d'acces. L'encodeur et
# le VAE sont ceux de QWEN_MODELS : deja presents, ils ne sont pas repris.
#
# `revision` est epinglee pour le GGUF : unsloth a remplace ses quantifications
# le 2026-10-29 SOUS LE MEME NOM de fichier (13,24 Go puis 12,84 Go). La
# revision ci-dessous est celle du fichier heberge et mesure, verifiee par
# sha256 (8677bac90627adbb...).
QWEN_EDIT_2511_MODELS = [
    {
        "name": "Diffusion Model (GGUF Q4_K_M)",
        "repo_id": "unsloth/Qwen-Image-Edit-2511-GGUF",
        "revision": "0d33d9692b4b26212297240d87b0d4719aa4fd06",
        "filename": "qwen-image-edit-2511-Q4_K_M.gguf",
        "local_name": "qwen-image-edit-2511-Q4_K_M.gguf",
        "subdir": "diffusion_models",
        "size_gb": 12.34,
    },
    {
        "name": "LoRA Lightning (4 etapes)",
        "repo_id": "lightx2v/Qwen-Image-Edit-2511-Lightning",
        "filename": "Qwen-Image-Edit-2511-Lightning-4steps-V1.0-bf16.safetensors",
        "local_name": "Qwen-Image-Edit-2511-Lightning-4steps-V1.0-bf16.safetensors",
        "subdir": "loras",
        "size_gb": 0.791,
    },
    QWEN_MODELS[1],
    QWEN_MODELS[2],
]

# --- Modeles Nunchaku INT4 ---

NUNCHAKU_MODELS = {
    "lightning-4step-r128": "svdq-int4_r128-qwen-image-edit-lightningv1.0-4steps.safetensors",
    "lightning-4step-r32": "svdq-int4_r32-qwen-image-edit-lightningv1.0-4steps.safetensors",
    "lightning-8step-r128": "svdq-int4_r128-qwen-image-edit-lightningv1.0-8steps.safetensors",
    "lightning-8step-r32": "svdq-int4_r32-qwen-image-edit-lightningv1.0-8steps.safetensors",
    "standard-r128": "svdq-int4_r128-qwen-image-edit.safetensors",
    "standard-r32": "svdq-int4_r32-qwen-image-edit.safetensors",
}

NUNCHAKU_REPO_ID = "nunchaku-ai/nunchaku-qwen-image-edit"

# --- Z-Image ---

ZIMAGE_VAE_CONFIG = {
    "url": "https://huggingface.co/madebyollin/sdxl-vae-fp16-fix/resolve/main/sdxl_vae.safetensors",
    "filename": "sdxl_vae.safetensors",
    "subfolder": "vae",
}


def _repo_root() -> Path:
    """Racine du depot, independante du repertoire courant (#17268).

    `commands/models.py` vit a `<racine>/scripts/genai-stack/commands/`, donc
    trois `parents` au-dessus du fichier.
    """
    return Path(__file__).resolve().parents[3]


def _get_hf_token() -> Optional[str]:
    """Recupere le token HuggingFace.

    Les chemins sont ancres sur la RACINE DU DEPOT, jamais sur le cwd. La CLI
    s'invoque naturellement depuis `scripts/genai-stack` -- exactement le
    repertoire ou un `.secrets/` relatif ne resout plus, ce qui faisait perdre
    le jeton en silence (`huggingface_hub` retombait alors en requetes
    anonymes, sans autre signal qu'un WARNING dans le log applicatif).
    """
    token = os.environ.get("HF_TOKEN") or os.environ.get("HUGGINGFACE_TOKEN")
    if token:
        return token

    root = _repo_root()
    secrets_paths = [
        root / ".secrets" / ".env.huggingface",
        root / "docker-configurations" / ".secrets" / ".env.huggingface",
        Path.home() / ".huggingface" / "token",
    ]
    for path in secrets_paths:
        if path.exists():
            try:
                content = path.read_text().strip()
                if "=" in content:
                    token = content.split("=", 1)[1].strip()
                else:
                    token = content
                if token.startswith("hf_"):
                    return token
            except Exception:
                continue
    return None


def _ensure_huggingface_hub():
    """Verifie que huggingface_hub est installe."""
    try:
        import huggingface_hub
        return True
    except ImportError:
        print("Installation huggingface_hub...")
        subprocess.check_call([sys.executable, "-m", "pip", "install", "-q", "huggingface_hub"])
        return True


# --- Sous-commande download-qwen ---

def _free_gb(path: Path) -> float:
    """Espace libre (GiB) du volume qui porte `path`.

    Remonte au premier parent existant : la destination peut ne pas exister
    encore au premier appel. Rend 0.0 quand la mesure echoue -- une garde de
    capacite ne s'ouvre pas parce qu'elle n'a pas pu mesurer (meme regle que
    le gate de merge, #17262).
    """
    probe = path
    while not probe.exists() and probe.parent != probe:
        probe = probe.parent
    try:
        return shutil.disk_usage(str(probe)).free / (1024 ** 3)
    except OSError:
        return 0.0


def download_qwen(dest: Optional[str] = None, docker: bool = False,
                  container: str = "comfyui-qwen",
                  models: Optional[List[Dict]] = None):
    """Telecharge un jeu de modeles Qwen.

    `models` par defaut = QWEN_MODELS (Qwen-Image-Edit 2509 FP8). Passer
    QWEN_IMAGE_21_MODELS pour le palier INT8 de Qwen-Image 2.1, ou
    QWEN_EDIT_2511_MODELS pour l'edition d'image 2511 en GGUF. Une entree peut
    porter une cle `revision` (sha du depot) pour epingler le fichier.
    """
    models = QWEN_MODELS if models is None else models
    if not _ensure_huggingface_hub():
        return False
    from huggingface_hub import hf_hub_download

    total_gb = sum(m["size_gb"] for m in models)
    print(f"Modeles Qwen: {len(models)} fichiers, ~{total_gb:.1f} GB")

    token = _get_hf_token()
    dest_base = Path(dest) if dest else SHARED_MODELS_DIR

    if docker:
        return _download_qwen_docker(container, token, models)

    print(f"Destination: {dest_base.absolute()}")

    # Garde de capacite (#17234) : le 2026-09-21, `shared/models` vivait sur
    # `D:` avec 57 Go libres quand le jeu Qwen-Image-2.1 en pese 74,3 -- un
    # telechargement lance sans garde remplit le volume. On refuse AVANT
    # d'ecrire, en ne comptant que ce qui manque reellement.
    needed = sum(
        m["size_gb"] for m in models
        if not (dest_base / m["subdir"] / m["local_name"]).exists()
    )
    free_gb = _free_gb(dest_base)
    if needed > free_gb:
        print(f"  [REFUS] capacite insuffisante : {needed:.2f} GB requis, "
              f"{free_gb:.2f} GB libres sur {dest_base}")
        return False

    success = True
    for model in models:
        dest_dir = dest_base / model["subdir"]
        dest_dir.mkdir(parents=True, exist_ok=True)
        dest_file = dest_dir / model["local_name"]

        if dest_file.exists():
            size_gb = dest_file.stat().st_size / (1024**3)
            print(f"  [SKIP] {model['name']} ({size_gb:.2f} GB)")
            continue

        print(f"  [DOWN] {model['name']} ({model['size_gb']} GB)...")
        try:
            downloaded_path = hf_hub_download(
                repo_id=model["repo_id"],
                filename=model["filename"],
                revision=model.get("revision"),
                local_dir=str(dest_base),
                token=token,
            )
            downloaded = Path(downloaded_path)
            if downloaded != dest_file:
                shutil.move(str(downloaded), str(dest_file))
            print(f"  [OK] {dest_file}")
        except Exception as e:
            print(f"  [ERR] {e}")
            success = False
    return success


def _download_qwen_docker(container: str, token: Optional[str],
                          models: Optional[List[Dict]] = None) -> bool:
    """Telecharge les modeles dans un container Docker."""
    models = QWEN_MODELS if models is None else models
    result = subprocess.run(
        ["docker", "ps", "-a", "--filter", f"name={container}", "--format", "{{.Names}}"],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    if container not in result.stdout:
        print(f"Container '{container}' non trouve")
        return False

    # Ancre sur la RACINE du depot, jamais sur le cwd (#17268, meme classe que
    # `_get_hf_token` juste au-dessus). Ce repertoire est un scratch de
    # telechargements de plusieurs Go : resolu contre le cwd, il atterrissait
    # sous `scripts/genai-stack/temp_qwen_models/` quand la CLI est invoquee
    # depuis son repertoire canonique (`cd scripts/genai-stack && python
    # genai.py ...`) -- exactement la forme que le mode d'emploi prescrit.
    # Il ne figurait dans aucun `.gitignore` a cet emplacement, donc le
    # scratch apparaissait en plus comme bruit untracked.
    temp_dir = _repo_root() / "temp_qwen_models"
    temp_dir.mkdir(exist_ok=True)

    from huggingface_hub import hf_hub_download

    success = True
    for model in models:
        dest_dir = temp_dir / model["subdir"]
        dest_dir.mkdir(parents=True, exist_ok=True)
        dest_file = dest_dir / model["local_name"]

        if not dest_file.exists():
            try:
                downloaded = Path(hf_hub_download(
                    repo_id=model["repo_id"],
                    filename=model["filename"],
                    revision=model.get("revision"),
                    local_dir=str(temp_dir),
                    token=token,
                ))
                # Le Hub reproduit l'arborescence du depot (`split_files/...`) :
                # sans ce deplacement, `docker cp` cherche un fichier absent.
                if downloaded != dest_file:
                    shutil.move(str(downloaded), str(dest_file))
            except Exception as e:
                print(f"  [ERR] {e}")
                success = False
                continue

        dest_container = f"/workspace/ComfyUI/models/{model['subdir']}/"
        subprocess.run(["docker", "exec", container, "mkdir", "-p", dest_container])
        copied = subprocess.run(
            ["docker", "cp", str(dest_file), f"{container}:{dest_container}"])
        if copied.returncode != 0:
            print(f"  [ERR] copie de {model['local_name']} vers {container}")
            success = False

    shutil.rmtree(temp_dir, ignore_errors=True)
    return success


# --- Sous-commande download-nunchaku ---

def download_nunchaku(model_key: str = "lightning-4step-r128",
                      output_dir: Optional[str] = None,
                      list_models: bool = False):
    """Telecharge un modele Nunchaku INT4."""
    if list_models:
        print("Modeles Nunchaku disponibles:")
        for key, filename in NUNCHAKU_MODELS.items():
            print(f"  {key:25} -> {filename}")
        return True

    if model_key not in NUNCHAKU_MODELS:
        print(f"Modele inconnu: '{model_key}'")
        print(f"Disponibles: {', '.join(NUNCHAKU_MODELS.keys())}")
        return False

    if not _ensure_huggingface_hub():
        return False
    from huggingface_hub import hf_hub_download

    dest = Path(output_dir) if output_dir else SHARED_MODELS_DIR / "diffusion_models"
    dest.mkdir(parents=True, exist_ok=True)
    filename = NUNCHAKU_MODELS[model_key]
    output_path = dest / filename

    if output_path.exists():
        print(f"Modele deja present: {output_path}")
        return True

    print(f"Telechargement {filename} depuis {NUNCHAKU_REPO_ID}...")
    token = os.environ.get("HF_TOKEN")
    try:
        hf_hub_download(
            repo_id=NUNCHAKU_REPO_ID,
            filename=filename,
            local_dir=dest,
            token=token,
        )
        print(f"Telecharge: {output_path}")
        return True
    except Exception as e:
        print(f"Erreur: {e}")
        return False


# --- Sous-commande setup-zimage ---

def setup_zimage():
    """Configure Z-Image/Lumina : telecharge VAE et genere workflow."""
    ssl._create_default_https_context = ssl._create_unverified_context

    models_dir = SHARED_MODELS_DIR
    workspace_dir = SERVICES_DIR / "comfyui-qwen" / "workspace"

    # Telecharger VAE
    config = ZIMAGE_VAE_CONFIG
    target_dir = models_dir / config["subfolder"]
    target_dir.mkdir(parents=True, exist_ok=True)
    target_file = target_dir / config["filename"]

    if target_file.exists():
        print(f"  VAE deja present: {target_file.name}")
    else:
        print(f"  Telechargement VAE: {config['filename']}...")
        try:
            with urllib.request.urlopen(config["url"]) as response:
                total = int(response.info().get('Content-Length', 0))
                downloaded = 0
                with open(target_file, 'wb') as f:
                    while True:
                        buf = response.read(8192)
                        if not buf:
                            break
                        downloaded += len(buf)
                        f.write(buf)
                        if total:
                            pct = downloaded * 100 / total
                            sys.stdout.write(f"\r  {pct:.1f}%")
                            sys.stdout.flush()
            print(f"\n  OK: {target_file}")
        except Exception as e:
            print(f"\n  Erreur: {e}")
            if target_file.exists():
                os.remove(target_file)
            return False

    # Generer workflow
    workflow = {
        "1": {
            "inputs": {
                "model_path": "Alpha-VLLM/Lumina-Next-SFT-diffusers",
                "prompt": "A cinematic shot of a cyberpunk samurai in a neon city, raining, reflections, 8k, highly detailed, photorealistic",
                "negative_prompt": "blur, low quality, watermark, text, logo, bad anatomy, deformed",
                "num_inference_steps": 20,
                "guidance_scale": 4.0,
                "seed": 42,
                "batch_size": 1,
                "scaling_watershed": 0.3,
                "proportional_attn": True,
                "clean_caption": True,
                "max_sequence_length": 256,
                "use_time_shift": False,
                "t_shift": 4,
                "strength": 1.0,
            },
            "class_type": "LuminaDiffusersNode",
            "_meta": {"title": "Lumina-Next-SFT Diffusers"},
        },
        "8": {
            "inputs": {"samples": ["1", 0], "vae": ["9", 0]},
            "class_type": "VAEDecode",
            "_meta": {"title": "VAE Decode"},
        },
        "9": {
            "inputs": {"vae_name": config["filename"]},
            "class_type": "VAELoader",
            "_meta": {"title": "VAE Loader"},
        },
        "11": {
            "inputs": {"filename_prefix": "Z-Image-Reboot", "images": ["8", 0]},
            "class_type": "SaveImage",
            "_meta": {"title": "Save Image"},
        },
    }

    workspace_dir.mkdir(parents=True, exist_ok=True)
    wf_path = workspace_dir / "workflow_z_image_reboot.json"
    with open(wf_path, "w", encoding="utf-8") as f:
        json.dump(workflow, f, indent=2)
    print(f"  Workflow genere: {wf_path}")
    return True


# --- Sous-commandes list ---

def list_checkpoints():
    """Liste les checkpoints disponibles dans ComfyUI."""
    from core.auth_manager import GenAIAuthManager
    from core.comfyui_client import ComfyUIClient, ComfyUIConfig

    auth = GenAIAuthManager()
    config = auth.load_config()
    token = config.get('bcrypt_hash') if config else None
    client = ComfyUIClient(ComfyUIConfig(api_key=token))

    print("Recuperation des checkpoints...")
    try:
        info = client.get_object_info("CheckpointLoaderSimple")
        input_info = info['CheckpointLoaderSimple']['input']['required']['ckpt_name']
        models = input_info[0]
        print(f"Modeles trouves ({len(models)}):")
        for m in models:
            print(f"  - {m}")
        return True
    except Exception as e:
        print(f"Erreur: {e}")
        return False


def list_nodes():
    """Liste les custom nodes Qwen et Wrapper dans ComfyUI."""
    from core.auth_manager import GenAIAuthManager
    from core.comfyui_client import ComfyUIClient, ComfyUIConfig

    auth = GenAIAuthManager()
    config = auth.load_config()
    token = config.get('bcrypt_hash') if config else None
    client = ComfyUIClient(ComfyUIConfig(api_key=token))

    print("Recuperation des noeuds...")
    try:
        info = client.get_object_info()
        qwen_nodes = [k for k in info.keys() if "Qwen" in k]
        print(f"Noeuds Qwen ({len(qwen_nodes)}):")
        for node in qwen_nodes:
            print(f"  - {node}")

        nunchaku_nodes = [k for k in info.keys() if "Nunchaku" in k]
        print(f"\nNoeuds Nunchaku ({len(nunchaku_nodes)}):")
        for node in nunchaku_nodes:
            print(f"  - {node}")

        wrapper_nodes = [k for k in info.keys() if "Wrapper" in k]
        if wrapper_nodes:
            print(f"\nNoeuds Wrapper ({len(wrapper_nodes)}):")
            for node in wrapper_nodes:
                print(f"  - {node}")
        return True
    except Exception as e:
        print(f"Erreur: {e}")
        return False


# --- CLI ---

def register(subparsers):
    """Enregistre la sous-commande models."""
    parser = subparsers.add_parser('models', help='Gestion des modeles GenAI')
    sub = parser.add_subparsers(dest='models_action')

    # download-qwen
    p_qwen = sub.add_parser('download-qwen', help='Telecharger modeles Qwen FP8 (~29GB)')
    p_qwen.add_argument('--dest', type=str, help='Repertoire destination')
    p_qwen.add_argument('--docker', action='store_true', help='Telecharger dans container Docker')
    p_qwen.add_argument('--container', type=str, default='comfyui-qwen')

    # download-qwen-image-21
    p_q21 = sub.add_parser('download-qwen-image-21',
                           help='Telecharger Qwen-Image 2.1 INT8 (~16.1 GB)')
    p_q21.add_argument('--dest', type=str, help='Repertoire destination')
    p_q21.add_argument('--docker', action='store_true', help='Telecharger dans container Docker')
    p_q21.add_argument('--container', type=str, default='comfyui-qwen')

    # download-qwen-edit-2511
    p_e2511 = sub.add_parser('download-qwen-edit-2511',
                             help='Telecharger Qwen-Image-Edit 2511 GGUF (~22 GB)')
    p_e2511.add_argument('--dest', type=str, help='Repertoire destination')
    p_e2511.add_argument('--docker', action='store_true', help='Telecharger dans container Docker')
    p_e2511.add_argument('--container', type=str, default='comfyui-qwen')

    # download-nunchaku
    p_nunchaku = sub.add_parser('download-nunchaku', help='Telecharger modeles Nunchaku INT4 (~4GB)')
    p_nunchaku.add_argument('--model', '-m', type=str, default='lightning-4step-r128',
                           choices=list(NUNCHAKU_MODELS.keys()))
    p_nunchaku.add_argument('--output-dir', '-o', type=str)
    p_nunchaku.add_argument('--list', '-l', action='store_true', help='Lister les modeles disponibles')

    # setup-zimage
    sub.add_parser('setup-zimage', help='Configurer Z-Image/Lumina')

    # list-checkpoints
    sub.add_parser('list-checkpoints', help='Lister checkpoints ComfyUI')

    # list-nodes
    sub.add_parser('list-nodes', help='Lister custom nodes ComfyUI')


def execute(args) -> int:
    """Execute la commande models."""
    action = getattr(args, 'models_action', None)

    if action == 'download-qwen':
        ok = download_qwen(dest=args.dest, docker=args.docker, container=args.container)
        return 0 if ok else 1

    elif action == 'download-qwen-image-21':
        ok = download_qwen(dest=getattr(args, 'dest', None),
                           docker=getattr(args, 'docker', False),
                           container=getattr(args, 'container', 'comfyui-qwen'),
                           models=QWEN_IMAGE_21_MODELS)
        return 0 if ok else 1

    elif action == 'download-qwen-edit-2511':
        ok = download_qwen(dest=getattr(args, 'dest', None),
                           docker=getattr(args, 'docker', False),
                           container=getattr(args, 'container', 'comfyui-qwen'),
                           models=QWEN_EDIT_2511_MODELS)
        return 0 if ok else 1

    elif action == 'download-nunchaku':
        ok = download_nunchaku(
            model_key=args.model,
            output_dir=getattr(args, 'output_dir', None),
            list_models=getattr(args, 'list', False),
        )
        return 0 if ok else 1

    elif action == 'setup-zimage':
        ok = setup_zimage()
        return 0 if ok else 1

    elif action == 'list-checkpoints':
        ok = list_checkpoints()
        return 0 if ok else 1

    elif action == 'list-nodes':
        ok = list_nodes()
        return 0 if ok else 1

    else:
        print("Utilisation: genai.py models <download-qwen|download-qwen-image-21|"
              "download-qwen-edit-2511|download-nunchaku|setup-zimage|list-checkpoints|list-nodes>")
        return 1


def main():
    """Point d'entree standalone."""
    import argparse
    parser = argparse.ArgumentParser(description="Gestion des modeles GenAI")
    register_sub = parser.add_subparsers(dest='models_action')

    p_qwen = register_sub.add_parser('download-qwen')
    p_qwen.add_argument('--dest', type=str)
    p_qwen.add_argument('--docker', action='store_true')
    p_qwen.add_argument('--container', type=str, default='comfyui-qwen')

    for name in ('download-qwen-image-21', 'download-qwen-edit-2511'):
        p_image = register_sub.add_parser(name)
        p_image.add_argument('--dest', type=str)
        p_image.add_argument('--docker', action='store_true')
        p_image.add_argument('--container', type=str, default='comfyui-qwen')

    p_nunchaku = register_sub.add_parser('download-nunchaku')
    p_nunchaku.add_argument('--model', '-m', type=str, default='lightning-4step-r128',
                           choices=list(NUNCHAKU_MODELS.keys()))
    p_nunchaku.add_argument('--output-dir', '-o', type=str)
    p_nunchaku.add_argument('--list', '-l', action='store_true')

    register_sub.add_parser('setup-zimage')
    register_sub.add_parser('list-checkpoints')
    register_sub.add_parser('list-nodes')

    args = parser.parse_args()
    sys.exit(execute(args))


def main_download_qwen():
    """Point d'entree standalone pour download_qwen (retrocompatibilite)."""
    import argparse
    parser = argparse.ArgumentParser(description="Telecharger modeles Qwen FP8")
    parser.add_argument('--dest', type=str, help='Repertoire destination')
    parser.add_argument('--docker', action='store_true', help='Telecharger dans container Docker')
    parser.add_argument('--container', type=str, default='comfyui-qwen')
    args = parser.parse_args()
    ok = download_qwen(dest=args.dest, docker=args.docker, container=args.container)
    sys.exit(0 if ok else 1)


def main_download_nunchaku():
    """Point d'entree standalone pour download_nunchaku (retrocompatibilite)."""
    import argparse
    parser = argparse.ArgumentParser(description="Telecharger modeles Nunchaku INT4")
    parser.add_argument('--model', '-m', type=str, default='lightning-4step-r128',
                       choices=list(NUNCHAKU_MODELS.keys()))
    parser.add_argument('--output-dir', '-o', type=str)
    parser.add_argument('--list', '-l', action='store_true')
    args = parser.parse_args()
    ok = download_nunchaku(model_key=args.model, output_dir=args.output_dir,
                           list_models=getattr(args, 'list', False))
    sys.exit(0 if ok else 1)


def main_setup_zimage():
    """Point d'entree standalone pour setup_zimage (retrocompatibilite)."""
    ok = setup_zimage()
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
