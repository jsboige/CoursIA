"""
Client pour interagir avec l'API ComfyUI avec authentification Bearer Token.
Workflow corrigé basé sur qwen_text_to_image_2509.json de référence.
"""

import hashlib
import json
import os
import random
import time
from pathlib import Path
from typing import Any, Dict, Optional, Sequence, Union
from urllib import request, error
from urllib.parse import urlencode


class NetworkError(Exception):
    """Erreur réseau transitoire (connexion reset, timeout) — retryable."""


class HTTPStatusError(Exception):
    """Réponse HTTP en erreur (4xx/5xx) — porte code, url et corps de réponse."""

    def __init__(self, code: int, url: str, reason: str, body: str):
        super().__init__(f"HTTP {code} Error calling {url}: {reason}\nBody: {body}")
        self.code = code
        self.url = url
        self.body = body


class WorkflowExecutionError(Exception):
    """Le serveur ComfyUI a rejeté ou fait échouer l'exécution du workflow."""


class ComfyUIConfig:
    """Configuration pour le client ComfyUI."""
    
    def __init__(
        self,
        base_url: str = "http://localhost:8188",
        timeout: int = 120,
        poll_interval: int = 2,
        api_token: Optional[str] = None
    ):
        """
        Initialise la configuration.
        
        Args:
            base_url: URL du serveur ComfyUI
            timeout: Timeout en secondes pour les requêtes
            poll_interval: Intervalle de polling en secondes
            api_token: Token Bearer pour l'authentification
        """
        self.base_url = base_url
        self.timeout = timeout
        self.poll_interval = poll_interval
        self.api_token = api_token


class ComfyUIClient:
    """Client pour interagir avec ComfyUI via son API REST."""

    def __init__(self, base_url: str, api_token: Optional[str] = None):
        """
        Initialise le client ComfyUI.

        Args:
            base_url: URL du serveur ComfyUI (ex: http://localhost:8188)
            api_token: Token Bearer pour l'authentification (optionnel)
        """
        self.server_url = base_url.rstrip("/")
        self.api_token = api_token
        self.client_id = str(random.randint(1, 1000000))

    def _make_request(
        self, endpoint: str, method: str = "GET", data: Optional[Dict] = None
    ) -> Dict[str, Any]:
        """
        Effectue une requête HTTP vers l'API ComfyUI.

        Args:
            endpoint: Endpoint de l'API (ex: /prompt)
            method: Méthode HTTP (GET, POST, etc.)
            data: Données à envoyer (pour POST)

        Returns:
            Réponse JSON de l'API

        Raises:
            HTTPStatusError: Si le serveur répond un statut 4xx/5xx
            NetworkError: Si la requête échoue au niveau réseau (URL Error)
        """
        # S'assurer que server_url ne se termine pas par / et endpoint commence par /
        server_url = self.server_url.rstrip("/")
        endpoint = endpoint.lstrip("/")
        url = f"{server_url}/{endpoint}"
        headers = {"Content-Type": "application/json"}

        # Ajouter l'authentification Bearer si un token est fourni
        if self.api_token:
            headers["Authorization"] = f"Bearer {self.api_token}"

        # Préparer les données pour les requêtes non-GET
        request_data = None
        if method.upper() != "GET" and data is not None:
            request_data = json.dumps(data).encode()
        
        # Pour les requêtes GET, créer l'objet Request différemment
        if method.upper() == "GET":
            req = request.Request(url, headers=headers, method="GET")
        else:
            req = request.Request(
                url,
                data=request_data,
                headers=headers,
                method=method.upper(),  # Convertir en majuscules
            )

        try:
            with request.urlopen(req) as response:
                return json.loads(response.read().decode())
        except error.HTTPError as e:
            error_body = e.read().decode() if e.fp else "No error body"
            raise HTTPStatusError(e.code, url, str(e.reason), error_body) from e
        except error.URLError as e:
            raise NetworkError(f"URL Error calling {url}: {e.reason}") from e

    def queue_prompt(self, workflow: Dict[str, Any]) -> str:
        """
        Envoie un workflow à ComfyUI pour exécution.

        Args:
            workflow: Workflow ComfyUI au format JSON

        Returns:
            ID du prompt en queue

        Raises:
            Exception: Si l'enqueue échoue
        """
        payload = {"prompt": workflow, "client_id": self.client_id}
        response = self._make_request("/prompt", method="POST", data=payload)

        if "prompt_id" not in response:
            raise WorkflowExecutionError(f"Prompt queue failed: {response}")

        return response["prompt_id"]

    def get_system_stats(self) -> Dict[str, Any]:
        """
        Récupère les statistiques système de ComfyUI.

        Returns:
            Statistiques système
        """
        return self._make_request("/system_stats")

    def get_history(self, prompt_id: str) -> Dict[str, Any]:
        """
        Récupère l'historique d'exécution d'un prompt.

        Args:
            prompt_id: ID du prompt

        Returns:
            Historique d'exécution
        """
        return self._make_request(f"/history/{prompt_id}")

    def wait_for_completion(
        self, prompt_id: str, timeout: int = 300, poll_interval: int = 2
    ) -> Dict[str, Any]:
        """
        Attend la complétion d'un prompt.

        Args:
            prompt_id: ID du prompt
            timeout: Timeout en secondes
            poll_interval: Intervalle de polling en secondes

        Returns:
            Résultat de l'exécution

        Raises:
            TimeoutError: Si le timeout est dépassé
            Exception: Si l'exécution échoue

        Note:
            Les erreurs réseau transitoires (NetworkError) sont retentées
            avec backoff tant que le timeout global le permet.
        """
        start_time = time.time()
        network_errors = 0

        while True:
            elapsed = time.time() - start_time
            if elapsed > timeout:
                raise TimeoutError(
                    f"Workflow execution timed out after {timeout}s (prompt_id: {prompt_id})"
                )

            try:
                history = self.get_history(prompt_id)
            except NetworkError as e:
                # Erreur réseau transitoire (connexion reset, timeout) : retenter
                # avec backoff, sans faire échouer un polling long (ex: premier
                # téléchargement de modèle qui dure plusieurs minutes).
                network_errors += 1
                backoff = min(2 ** min(network_errors, 4), 15)
                if elapsed + backoff > timeout:
                    raise TimeoutError(
                        f"Workflow execution timed out after {timeout}s (prompt_id: {prompt_id}, "
                        f"network errors: {network_errors})"
                    ) from e
                time.sleep(backoff)
                continue
            network_errors = 0

            if prompt_id in history:
                result = history[prompt_id]

                # Une exécution échouée porte status.status_str="error" (avec
                # outputs: {}). Lever ici le vrai message serveur au lieu de
                # laisser l'appelant lire des outputs vides ("aucun fichier"
                # trompeur). Mesuré 2026-08-15 : HyVideoSampler rejette les
                # num_frames non (4k+1) avec status_str="error", outputs: {}.
                # Legacy workers portent status: "running" (str) ; seul le format
                # dict {status_str: ...} signale l'echec. isinstance garde les deux.
                status = result.get("status")
                if isinstance(status, dict) and status.get("status_str") == "error":
                    messages = status.get("messages") or []
                    detail = json.dumps(messages, indent=2)[:2000] if messages else "(aucun detail serveur)"
                    raise WorkflowExecutionError(
                        f"Workflow execution failed (server reported error): {detail}"
                    )

                # Vérifier si l'exécution est terminée
                if "outputs" in result:
                    return result

                # Vérifier les erreurs
                if "errors" in result and result["errors"]:
                    raise WorkflowExecutionError(
                        f"Workflow execution failed: {json.dumps(result['errors'], indent=2)}"
                    )

            time.sleep(poll_interval)

    def get_output_file(
        self,
        filename: str,
        subfolder: str = "",
        file_type: str = "output",
    ) -> bytes:
        """
        Recupere un fichier de sortie genere par ComfyUI.

        Args:
            filename: Nom du fichier (ex: sortie du noeud SaveVideo)
            subfolder: Sous-dossier (defaut: vide)
            file_type: Type de fichier (defaut: "output")

        Returns:
            Contenu binaire du fichier

        Raises:
            Exception: Si la recuperation echoue (HTTP error ou URL error)
        """
        endpoint = f"view?{urlencode({'filename': filename, 'subfolder': subfolder, 'type': file_type})}"
        server_url = self.server_url.rstrip("/")
        url = f"{server_url}/{endpoint}"

        headers = {}
        if self.api_token:
            headers["Authorization"] = f"Bearer {self.api_token}"

        req = request.Request(url, headers=headers, method="GET")
        try:
            with request.urlopen(req) as response:
                return response.read()
        except error.HTTPError as e:
            error_body = e.read().decode() if e.fp else "No error body"
            raise HTTPStatusError(e.code, url, str(e.reason), error_body) from e
        except error.URLError as e:
            raise NetworkError(f"URL Error calling {url}: {e.reason}") from e

    def upload_image(self, image: Union[str, Path, bytes], name: Optional[str] = None) -> str:
        """
        Dépose une image dans le dossier d'entrée du serveur ComfyUI.

        Args:
            image: Chemin d'un fichier image, ou contenu binaire déjà encodé (PNG, JPEG)
            name: Nom à donner côté serveur (défaut: nom dérivé du contenu, si bien
                que deux images différentes ne s'écrasent jamais)

        Returns:
            Nom à passer aux nœuds LoadImage et LoadImageMask

        Raises:
            HTTPStatusError: Si le serveur refuse le dépôt
            NetworkError: Si la requête échoue au niveau réseau
        """
        if isinstance(image, bytes):
            content = image
            suffix = ".jpg" if content[:3] == b"\xff\xd8\xff" else ".png"
        else:
            content = Path(image).read_bytes()
            suffix = Path(image).suffix or ".png"
        if name is None:
            name = f"coursia_{hashlib.sha256(content).hexdigest()[:16]}{suffix}"
        if any(c in name for c in '"\r\n'):
            raise ValueError(f"Nom de fichier invalide : {name!r}")

        boundary = f"----coursia{random.getrandbits(64):016x}"
        body = b"".join([
            f'--{boundary}\r\nContent-Disposition: form-data; name="overwrite"\r\n\r\ntrue\r\n'.encode(),
            f'--{boundary}\r\nContent-Disposition: form-data; name="image"; filename="{name}"\r\n'
            "Content-Type: application/octet-stream\r\n\r\n".encode("utf-8"),
            content,
            f"\r\n--{boundary}--\r\n".encode(),
        ])
        headers = {"Content-Type": f"multipart/form-data; boundary={boundary}"}
        if self.api_token:
            headers["Authorization"] = f"Bearer {self.api_token}"
        url = f"{self.server_url}/upload/image"
        req = request.Request(url, data=body, headers=headers, method="POST")
        try:
            with request.urlopen(req) as response:
                answer = json.loads(response.read().decode())
        except error.HTTPError as e:
            error_body = e.read().decode() if e.fp else "No error body"
            raise HTTPStatusError(e.code, url, str(e.reason), error_body) from e
        except error.URLError as e:
            raise NetworkError(f"URL Error calling {url}: {e.reason}") from e

        subfolder = answer.get("subfolder")
        return f"{subfolder}/{answer['name']}" if subfolder else answer["name"]

    def edit_image(
        self,
        image: Union[str, Path, bytes],
        prompt: str,
        mask: Optional[Union[str, Path, bytes]] = None,
        references: Sequence[Union[str, Path, bytes]] = (),
        steps: int = 4,
        seed: Optional[int] = None,
        cfg: float = 1.0,
        lightning: bool = True,
        save_prefix: str = "qwen_edit",
        timeout: int = 600,
    ) -> Dict[str, Any]:
        """
        Édite une image existante selon une consigne, avec Qwen-Image-Edit 2511.

        Modèles requis (`genai.py models download-qwen-edit-2511`) :
          - diffusion_models/qwen-image-edit-2511-Q4_K_M.gguf (12.3GB)
          - loras/Qwen-Image-Edit-2511-Lightning-4steps-V1.0-bf16.safetensors (0.8GB)
          - text_encoders/qwen_2.5_vl_7b_fp8_scaled.safetensors (8.7GB)
          - vae/qwen_image_vae.safetensors (0.2GB)
        Nœud tiers requis : ComfyUI-GGUF.

        La source est ramenée à environ 1 mégapixel, côtés multiples de 16 : le
        rendu n'a donc pas forcément les dimensions du fichier déposé.

        Args:
            image: Image à modifier (chemin ou contenu binaire)
            prompt: Consigne d'édition, rédigée comme une instruction
            mask: Image noir et blanc de mêmes proportions que la source ; seule la
                zone blanche est modifiée. Hors masque, l'image subit tout de même
                l'aller-retour du VAE : pour des pixels intacts, recoller la source.
            references: Une ou deux images d'appui, « image 2 » et « image 3 » dans la consigne
            steps: Nombre d'étapes de débruitage (4 avec Lightning, une quarantaine sans)
            seed: Graine aléatoire (None = aléatoire)
            cfg: Guidage (1.0 avec Lightning, 3 à 4 sans)
            lightning: Applique la LoRA de distillation en 4 étapes
            save_prefix: Préfixe du fichier de sortie
            timeout: Délai maximal d'attente en secondes

        Returns:
            Résultat de l'édition (historique ComfyUI)

        Raises:
            ValueError: Si plus de deux images d'appui sont fournies
        """
        if len(references) > 2:
            raise ValueError("Le modèle accepte trois images au plus : la source et deux références.")
        if seed is None:
            seed = random.randint(0, 2**32 - 1)

        workflow: Dict[str, Any] = {
            # Chargement des modèles
            "1": {
                "class_type": "UnetLoaderGGUF",
                "inputs": {"unet_name": "qwen-image-edit-2511-Q4_K_M.gguf"}
            },
            "3": {
                "class_type": "ModelSamplingAuraFlow",
                "inputs": {"model": ["1", 0], "shift": 3.1}
            },
            "4": {
                "class_type": "CFGNorm",
                "inputs": {"model": ["3", 0], "strength": 1.0}
            },
            "5": {
                "class_type": "CLIPLoader",
                "inputs": {
                    "clip_name": "qwen_2.5_vl_7b_fp8_scaled.safetensors",
                    "type": "qwen_image"
                }
            },
            "6": {
                "class_type": "VAELoader",
                "inputs": {"vae_name": "qwen_image_vae.safetensors"}
            },
            # Source, à la taille que l'encodeur impose à sa copie de référence
            "7": {
                "class_type": "LoadImage",
                "inputs": {"image": self.upload_image(image)}
            },
            "8": {
                "class_type": "ImageScaleToTotalPixels",
                "inputs": {
                    "image": ["7", 0],
                    "upscale_method": "lanczos",
                    "megapixels": 1.0,
                    "resolution_steps": 16
                }
            },
            # Consigne et images d'appui
            "9": {
                "class_type": "TextEncodeQwenImageEditPlus",
                "inputs": {
                    "clip": ["5", 0],
                    "vae": ["6", 0],
                    "prompt": prompt,
                    "image1": ["8", 0]
                }
            },
            "10": {
                "class_type": "FluxKontextMultiReferenceLatentMethod",
                "inputs": {
                    "conditioning": ["9", 0],
                    "reference_latents_method": "index_timestep_zero"
                }
            },
            "11": {
                "class_type": "ConditioningZeroOut",
                "inputs": {"conditioning": ["10", 0]}
            },
            # Débruitage à partir de la source
            "12": {
                "class_type": "VAEEncode",
                "inputs": {"pixels": ["8", 0], "vae": ["6", 0]}
            },
            "13": {
                "class_type": "KSampler",
                "inputs": {
                    "model": ["4", 0],
                    "positive": ["10", 0],
                    "negative": ["11", 0],
                    "latent_image": ["12", 0],
                    "seed": seed,
                    "steps": steps,
                    "cfg": cfg,
                    "sampler_name": "euler",
                    "scheduler": "simple",
                    "denoise": 1.0
                }
            },
            "14": {
                "class_type": "VAEDecode",
                "inputs": {"samples": ["13", 0], "vae": ["6", 0]}
            },
            "15": {
                "class_type": "SaveImage",
                "inputs": {"images": ["14", 0], "filename_prefix": save_prefix}
            }
        }

        if lightning:
            workflow["2"] = {
                "class_type": "LoraLoaderModelOnly",
                "inputs": {
                    "model": ["1", 0],
                    "lora_name": "Qwen-Image-Edit-2511-Lightning-4steps-V1.0-bf16.safetensors",
                    "strength_model": 1.0
                }
            }
            workflow["3"]["inputs"]["model"] = ["2", 0]

        if mask is not None:
            workflow["16"] = {
                "class_type": "LoadImageMask",
                "inputs": {"image": self.upload_image(mask), "channel": "red"}
            }
            workflow["17"] = {
                "class_type": "SetLatentNoiseMask",
                "inputs": {"samples": ["12", 0], "mask": ["16", 0]}
            }
            workflow["13"]["inputs"]["latent_image"] = ["17", 0]

        for rank, reference in enumerate(references, start=2):
            node_id = str(16 + rank)
            workflow[node_id] = {
                "class_type": "LoadImage",
                "inputs": {"image": self.upload_image(reference)}
            }
            workflow["9"]["inputs"][f"image{rank}"] = [node_id, 0]

        prompt_id = self.queue_prompt(workflow)
        return self.wait_for_completion(prompt_id, timeout=timeout)

    def generate_text2image(
        self,
        prompt: str,
        width: int = 1024,
        height: int = 1024,
        num_inference_steps: Optional[int] = None,
        steps: Optional[int] = None,
        seed: Optional[int] = None,
        negative_prompt: str = "blurry, low quality, watermark",
        cfg: float = 1.0,
        save_prefix: str = "qwen_t2i",
    ) -> Dict[str, Any]:
        """
        Génère une image à partir d'un prompt texte.
        Workflow 100% NATIF ComfyUI - Phase 29 validé.

        Architecture: Nodes natifs ComfyUI + modèles FP8 Comfy-Org
        Modèles requis:
          - diffusion_models/qwen_image_edit_2509_fp8_e4m3fn.safetensors (20GB)
          - text_encoders/qwen_2.5_vl_7b_fp8_scaled.safetensors (8.8GB)
          - vae/qwen_image_vae.safetensors (243MB)

        Args:
            prompt: Prompt textuel
            width: Largeur de l'image (défaut: 1024, aligné 32px)
            height: Hauteur de l'image (défaut: 1024, aligné 32px)
            num_inference_steps: Nombre de steps de débruitage (deprecated, use steps)
            steps: Nombre de steps de débruitage (défaut: 20)
            seed: Seed aléatoire (None = aléatoire)
            negative_prompt: Prompt négatif (non utilisé dans architecture native Qwen)
            cfg: Classifier-Free Guidance scale (défaut: 1.0 pour Qwen avec CFGNorm)
            save_prefix: Préfixe pour le fichier de sortie

        Returns:
            Résultat de la génération (historique ComfyUI)
        """
        # Gérer l'alias steps/num_inference_steps
        if steps is not None:
            inference_steps = steps
        elif num_inference_steps is not None:
            inference_steps = num_inference_steps
        else:
            inference_steps = 20  # Valeur optimale pour Qwen

        if seed is None:
            seed = random.randint(0, 2**32 - 1)

        # WORKFLOW 100% NATIF ComfyUI - Validé Phase 29
        # Source: docs/archive/suivis/genai-image/phase-29-corrections-qwen-20251031-111200/SYNTHESE-COMPLETE-PHASE-29.md
        # Architecture: Nodes natifs + modèles FP8 officiels Comfy-Org
        workflow = {
            # Chargement des modèles
            "1": {
                "class_type": "VAELoader",
                "inputs": {
                    "vae_name": "qwen_image_vae.safetensors"
                }
            },
            "2": {
                "class_type": "CLIPLoader",
                "inputs": {
                    "clip_name": "qwen_2.5_vl_7b_fp8_scaled.safetensors",
                    "type": "sd3"
                }
            },
            "3": {
                "class_type": "UNETLoader",
                "inputs": {
                    "unet_name": "qwen_image_edit_2509_fp8_e4m3fn.safetensors",
                    "weight_dtype": "fp8_e4m3fn"
                }
            },
            # Configuration du modèle pour Qwen (AuraFlow sampling)
            "4": {
                "class_type": "ModelSamplingAuraFlow",
                "inputs": {
                    "model": ["3", 0],
                    "shift": 3.0
                }
            },
            # Normalisation CFG
            "5": {
                "class_type": "CFGNorm",
                "inputs": {
                    "model": ["4", 0],
                    "strength": 1.0
                }
            },
            # Encodage du prompt positif avec Qwen
            "6": {
                "class_type": "TextEncodeQwenImageEdit",
                "inputs": {
                    "clip": ["2", 0],
                    "prompt": prompt,
                    "vae": ["1", 0]
                }
            },
            # Conditioning négatif (vide pour Qwen)
            "7": {
                "class_type": "ConditioningZeroOut",
                "inputs": {
                    "conditioning": ["6", 0]
                }
            },
            # Création du latent vide (16 canaux pour Qwen)
            "8": {
                "class_type": "EmptySD3LatentImage",
                "inputs": {
                    "width": width,
                    "height": height,
                    "batch_size": 1
                }
            },
            # Sampling
            "9": {
                "class_type": "KSampler",
                "inputs": {
                    "model": ["5", 0],
                    "positive": ["6", 0],
                    "negative": ["7", 0],
                    "latent_image": ["8", 0],
                    "seed": seed,
                    "steps": inference_steps,
                    "cfg": cfg,
                    "sampler_name": "euler",
                    "scheduler": "beta",
                    "denoise": 1.0
                }
            },
            # Décodage VAE
            "10": {
                "class_type": "VAEDecode",
                "inputs": {
                    "samples": ["9", 0],
                    "vae": ["1", 0]
                }
            },
            # Sauvegarde
            "11": {
                "class_type": "SaveImage",
                "inputs": {
                    "images": ["10", 0],
                    "filename_prefix": save_prefix
                }
            }
        }

        # Enqueue et attendre la complétion
        prompt_id = self.queue_prompt(workflow)
        result = self.wait_for_completion(prompt_id)

        return result

    def generate_text2image_lightning(
        self,
        prompt: str,
        width: int = 1024,
        height: int = 1024,
        steps: int = 4,
        seed: Optional[int] = None,
        cfg: float = 1.0,
        save_prefix: str = "qwen_lightning",
        timeout: int = 60,
    ) -> Dict[str, Any]:
        """
        Generation rapide avec modele Nunchaku Lightning V2.0 INT4 (4 steps).

        ~5x plus rapide que generate_text2image() grace a:
        - Quantification INT4 (12GB vs 20GB)
        - Seulement 4 steps de diffusion au lieu de 20
        - Modele distille (Lightning)

        V2.0 vs V1.0 : Moins de saturation, textures de peau plus naturelles.

        Modeles requis:
          - diffusion_models/svdq-int4_r128-qwen-image-edit-2509-lightningv2.0-4steps.safetensors
          - text_encoders/qwen_2.5_vl_7b_fp8_scaled.safetensors
          - vae/qwen_image_vae.safetensors

        Args:
            prompt: Prompt textuel
            width: Largeur de l'image (defaut: 1024)
            height: Hauteur de l'image (defaut: 1024)
            steps: Nombre de steps (defaut: 4 pour Lightning)
            seed: Seed aleatoire (None = aleatoire)
            cfg: CFG scale (defaut: 1.0)
            save_prefix: Prefixe pour le fichier de sortie
            timeout: Timeout en secondes (defaut: 60s car beaucoup plus rapide)

        Returns:
            Resultat de la generation (historique ComfyUI)
        """
        if seed is None:
            seed = random.randint(0, 2**32 - 1)

        # WORKFLOW NUNCHAKU LIGHTNING INT4 - 4 steps
        # Utilise NunchakuQwenImageDiTLoader au lieu de UNETLoader
        workflow = {
            # VAE
            "1": {
                "class_type": "VAELoader",
                "inputs": {
                    "vae_name": "qwen_image_vae.safetensors"
                }
            },
            # CLIP (text encoder)
            "2": {
                "class_type": "CLIPLoader",
                "inputs": {
                    "clip_name": "qwen_2.5_vl_7b_fp8_scaled.safetensors",
                    "type": "qwen_image",
                    "device": "default"
                }
            },
            # Nunchaku Lightning V2.0 INT4 Model Loader
            "3": {
                "class_type": "NunchakuQwenImageDiTLoader",
                "inputs": {
                    "model_path": "svdq-int4_r128-qwen-image-edit-2509-lightningv2.0-4steps.safetensors",
                    "cache_threshold": "enable",
                    "attention_mode": 20,
                    "moe_mode": "disable"
                }
            },
            # ModelSamplingAuraFlow
            "4": {
                "class_type": "ModelSamplingAuraFlow",
                "inputs": {
                    "model": ["3", 0],
                    "shift": 3.0
                }
            },
            # CFGNorm
            "5": {
                "class_type": "CFGNorm",
                "inputs": {
                    "model": ["4", 0],
                    "strength": 1.0
                }
            },
            # Encodage du prompt (positif)
            "6": {
                "class_type": "TextEncodeQwenImageEdit",
                "inputs": {
                    "clip": ["2", 0],
                    "prompt": prompt,
                    "vae": ["1", 0]
                }
            },
            # Conditioning negatif (vide)
            "7": {
                "class_type": "ConditioningZeroOut",
                "inputs": {
                    "conditioning": ["6", 0]
                }
            },
            # Latent vide
            "8": {
                "class_type": "EmptySD3LatentImage",
                "inputs": {
                    "width": width,
                    "height": height,
                    "batch_size": 1
                }
            },
            # KSampler - 4 steps avec scheduler simple
            "9": {
                "class_type": "KSampler",
                "inputs": {
                    "model": ["5", 0],
                    "positive": ["6", 0],
                    "negative": ["7", 0],
                    "latent_image": ["8", 0],
                    "seed": seed,
                    "steps": steps,
                    "cfg": cfg,
                    "sampler_name": "euler",
                    "scheduler": "simple",
                    "denoise": 1.0
                }
            },
            # VAE Decode
            "10": {
                "class_type": "VAEDecode",
                "inputs": {
                    "samples": ["9", 0],
                    "vae": ["1", 0]
                }
            },
            # Save
            "11": {
                "class_type": "SaveImage",
                "inputs": {
                    "images": ["10", 0],
                    "filename_prefix": save_prefix
                }
            }
        }

        # Enqueue et attendre la completion
        prompt_id = self.queue_prompt(workflow)
        result = self.wait_for_completion(prompt_id, timeout=timeout)

        return result

    def generate_text2video_wan(
        self,
        prompt: str,
        width: int = 832,
        height: int = 480,
        num_frames: int = 16,
        steps: int = 20,
        seed: Optional[int] = None,
        negative_prompt: str = "色调艳丽，过曝，静态，细节模糊不清，字幕，风格，作品，画作，画面，静止，整体发灰，最差质量，低质量，JPEG压缩残留，丑陋的，残缺的，多余的手指，画得不好的手部，画得不好的脸部，畸形的，毁容的，形态畸形的肢体，手指融合，静止不动的画面，杂乱的背景，三条腿，背景人很多，倒着走",
        cfg: float = 6.0,
        save_prefix: str = "wan_t2v",
        timeout: int = 300,
    ) -> Dict[str, Any]:
        """
        Genere une video a partir d'un prompt texte avec Wan 2.1 1.3B.

        NOTE: Cette methode necessite des modeles locaux non telecharges par defaut.
        Pour utiliser Wan en ComfyUI, vous devez:
        1. Telecharger les modeles Wan depuis HuggingFace
        2. Ou utiliser les nodes API WanTextToVideoApi (necessite authentification cloud)

        ALTERNATIVE RECOMMANDEE: Utiliser le mode local diffusers dans les notebooks
        qui telecharge automatiquement les modeles depuis HuggingFace.

        Modele Wan 2.1 T2V 1.3B - ~8GB VRAM requis
        Architecture: WanTextToVideo avec ModelSamplingSD3

        Modeles requis (telechargement manuel):
          - diffusion_models/wan2.1_t2v_1.3B_fp16.safetensors (~2.5GB)
          - text_encoders/umt5_xxl_fp8_e4m3fn_scaled.safetensors (~4GB)
          - vae/wan_2.1_vae.safetensors (~360MB)

        Args:
            prompt: Prompt textuel (FR, EN ou CN supporte)
            width: Largeur video (defaut: 832, aligne 32px)
            height: Hauteur video (defaut: 480, aligne 32px)
            num_frames: Nombre de frames (defaut: 16)
            steps: Nombre de steps de diffusion (defaut: 20)
            seed: Seed aleatoire (None = aleatoire)
            negative_prompt: Prompt negatif (defaut: liste Wan officielle)
            cfg: CFG scale (defaut: 6.0 pour Wan)
            save_prefix: Prefixe pour le fichier de sortie
            timeout: Timeout en secondes (defaut: 300s)

        Returns:
            Resultat de la generation (historique ComfyUI)
        """
        if seed is None:
            seed = random.randint(0, 2**32 - 1)

        # WORKFLOW WAN 2.1 T2V 1.3B - Based on text_to_video_wan.json
        workflow = {
            # Chargement du modele UNE
            "37": {
                "class_type": "UNETLoader",
                "inputs": {
                    "unet_name": "wan2.1_t2v_1.3B_fp16.safetensors",
                    "weight_dtype": "default"
                }
            },
            # Chargement CLIP (text encoder)
            "38": {
                "class_type": "CLIPLoader",
                "inputs": {
                    "clip_name": "umt5_xxl_fp8_e4m3fn_scaled.safetensors",
                    "type": "wan",
                    "device": "default"
                }
            },
            # Chargement VAE
            "39": {
                "class_type": "VAELoader",
                "inputs": {
                    "vae_name": "wan_2.1_vae.safetensors"
                }
            },
            # Latent video vide
            "40": {
                "class_type": "EmptyHunyuanLatentVideo",
                "inputs": {
                    "width": width,
                    "height": height,
                    "length": num_frames,
                    "batch_size": 1
                }
            },
            # Encodage prompt positif
            "6": {
                "class_type": "CLIPTextEncode",
                "inputs": {
                    "clip": ["38", 0],
                    "text": prompt
                }
            },
            # Encodage prompt negatif
            "7": {
                "class_type": "CLIPTextEncode",
                "inputs": {
                    "clip": ["38", 0],
                    "text": negative_prompt
                }
            },
            # ModelSamplingSD3 (shift=8 pour Wan)
            "48": {
                "class_type": "ModelSamplingSD3",
                "inputs": {
                    "model": ["37", 0],
                    "shift": 8
                }
            },
            # KSampler
            "3": {
                "class_type": "KSampler",
                "inputs": {
                    "model": ["48", 0],
                    "positive": ["6", 0],
                    "negative": ["7", 0],
                    "latent_image": ["40", 0],
                    "seed": seed,
                    "steps": steps,
                    "cfg": cfg,
                    "sampler_name": "uni_pc",
                    "scheduler": "simple",
                    "denoise": 1.0
                }
            },
            # VAE Decode
            "8": {
                "class_type": "VAEDecode",
                "inputs": {
                    "samples": ["3", 0],
                    "vae": ["39", 0]
                }
            },
            # CreateVideo
            "49": {
                "class_type": "CreateVideo",
                "inputs": {
                    "images": ["8", 0],
                    "fps": 16
                }
            },
            # SaveVideo
            "50": {
                "class_type": "SaveVideo",
                "inputs": {
                    "video": ["49", 0],
                    "fps": 16,
                    "filename_prefix": save_prefix,
                    "format": "mp4",
                    "codec": "auto",
                    "save_output": True
                }
            }
        }

        # Enqueue et attendre la completion
        prompt_id = self.queue_prompt(workflow)
        result = self.wait_for_completion(prompt_id, timeout=timeout)

        return result

    def generate_text2video_hunyuan(
        self,
        prompt: str,
        width: int = 848,
        height: int = 480,
        num_frames: int = 33,
        steps: int = 30,
        seed: Optional[int] = None,
        save_prefix: str = "hunyuan_t2v",
        timeout: int = 600,
        guidance_scale: float = 1.0,
    ) -> Dict[str, Any]:
        """
        Genere une video a partir d'un prompt texte avec HunyuanVideo 1.5.

        Modele HunyuanVideo T2V 720p fp8 - ~13 GB VRAM requis
        Architecture: HyVideo native nodes (text encoder auto-downloaded)

        Modeles requis (telechargement manuel dans ComfyUI/models/):
          - diffusion_models/hunyuan_video_720_cfgdistill_fp8_e4m3fn.safetensors (~13GB)
          - vae/hunyuan_video_vae_bf16.safetensors (~470MB)

        Modeles auto-telecharges:
          - LLM text encoder: Kijai/llava-llama-3-8b-text-encoder-tokenizer
          - CLIP: openai/clip-vit-large-patch14

        Args:
            prompt: Prompt textuel
            width: Largeur video (defaut: 848, multiple de 16)
            height: Hauteur video (defaut: 480, multiple de 16)
            num_frames: Nombre de frames (defaut: 33, multiple de 4 + 1)
            steps: Nombre de steps (defaut: 30)
            seed: Seed aleatoire (None = aleatoire)
            save_prefix: Prefixe de sauvegarde
            timeout: Timeout en secondes (defaut: 600s pour longues generations)
            guidance_scale: Guidance embarque du sampler HyVideo
                (defaut: 1.0 -- le modele 720p cfgdistill est distille sans CFG
                externe; valeurs > 1.0 augmentent l'adherence au prompt)

        Returns:
            Resultat de la generation (historique ComfyUI)
        """
        if seed is None:
            seed = random.randint(0, 2**32 - 1)

        # WORKFLOW HUNYUANVIDEO T2V - Native nodes
        workflow = {
            # Text Encoder Loader (auto-download from HuggingFace)
            "1": {
                "class_type": "DownloadAndLoadHyVideoTextEncoder",
                "inputs": {
                    "llm_model": "Kijai/llava-llama-3-8b-text-encoder-tokenizer",
                    "clip_model": "openai/clip-vit-large-patch14",
                    "precision": "bf16",
                    "quantization": "fp8_e4m3fn",
                    "load_device": "offload_device"
                }
            },
            # Text Encode
            "2": {
                "class_type": "HyVideoTextEncode",
                "inputs": {
                    "text_encoders": ["1", 0],
                    "prompt": prompt,
                    "force_offload": True,
                    "prompt_template": "video"
                }
            },
            # Model Loader (fp8 for 24GB VRAM)
            "3": {
                "class_type": "HyVideoModelLoader",
                "inputs": {
                    "model": "hunyuan_video_720_cfgdistill_fp8_e4m3fn.safetensors",
                    "base_precision": "bf16",
                    "quantization": "fp8_e4m3fn",
                    "load_device": "main_device"
                }
            },
            # VAE Loader
            "4": {
                "class_type": "HyVideoVAELoader",
                "inputs": {
                    "model_name": "hunyuan_video_vae_bf16.safetensors",
                    "precision": "bf16"
                }
            },
            # Sampler
            "5": {
                "class_type": "HyVideoSampler",
                "inputs": {
                    "model": ["3", 0],
                    "hyvid_embeds": ["2", 0],
                    "width": width,
                    "height": height,
                    "num_frames": num_frames,
                    "steps": steps,
                    "embedded_guidance_scale": guidance_scale,
                    "flow_shift": 7.0,
                    "seed": seed,
                    "scheduler": "FlowMatchDiscreteScheduler",
                    "force_offload": True
                }
            },
            # Decode
            "6": {
                "class_type": "HyVideoDecode",
                "inputs": {
                    "vae": ["4", 0],
                    "samples": ["5", 0],
                    "enable_vae_tiling": True,
                    "auto_tile_size": True,
                    "spatial_tile_sample_min_size": 256,
                    "temporal_tiling_sample_size": 64
                }
            },
            # CreateVideo
            "7": {
                "class_type": "CreateVideo",
                "inputs": {
                    "images": ["6", 0],
                    "fps": 24
                }
            },
            # SaveVideo
            "8": {
                "class_type": "SaveVideo",
                "inputs": {
                    "video": ["7", 0],
                    "fps": 24,
                    "filename_prefix": save_prefix,
                    "format": "auto",
                    "codec": "auto"
                }
            }
        }

        prompt_id = self.queue_prompt(workflow)
        result = self.wait_for_completion(prompt_id, timeout=timeout)

        return result

    def generate_bonsai(
        self,
        prompt: str,
        width: int = 1024,
        height: int = 1024,
        steps: int = 4,
        guidance: float = 1.0,
        seed: Optional[int] = None,
        model_type: str = "Bonsai-4B (2-Bit Ternary)",
        save_prefix: str = "bonsai_t2i",
        timeout: int = 300,
    ) -> Dict[str, Any]:
        """
        Genere une image via le custom node BonsaiTernaryNode (Bonsai-Image 4B).

        Utilise le modele ternaire 1.58-bit (ou binaire 1-bit) charge dans ComfyUI.
        Le custom node ComfyUI-Bonsai-4B-2Bit doit etre installe dans l'instance
        ComfyUI cible. Les modeles sont auto-telecharges depuis HuggingFace.

        Modeles auto-telecharges:
          - prism-ml/bonsai-image-ternary-4B-gemlite-2bit (~4.3 GB)

        Args:
            prompt: Prompt textuel
            width: Largeur de l'image (defaut: 1024, min 256, max 1536)
            height: Hauteur de l'image (defaut: 1024, min 256, max 1536)
            steps: Nombre de steps de diffusion (defaut: 4)
            guidance: Guidance scale (defaut: 1.0)
            seed: Seed aleatoire (None = aleatoire)
            model_type: Type de modele ("Bonsai-4B (2-Bit Ternary)" ou
                        "Bonsai-4B (1-Bit Binary)")
            save_prefix: Prefixe pour le fichier de sortie
            timeout: Timeout en secondes (defaut: 300s, premier run plus long)

        Returns:
            Resultat de la generation (historique ComfyUI)
        """
        if seed is None:
            seed = random.randint(0, 2**32 - 1)

        workflow = {
            "1": {
                "class_type": "BonsaiTernaryNode",
                "inputs": {
                    "model_type": model_type,
                    "prompt": prompt,
                    "width": width,
                    "height": height,
                    "steps": steps,
                    "guidance": guidance,
                    "seed": seed,
                    "model_folder_path": "/workspace/ComfyUI/models",
                },
            },
            "2": {
                "class_type": "SaveImage",
                "inputs": {
                    "images": ["1", 0],
                    "filename_prefix": save_prefix,
                },
            },
        }

        prompt_id = self.queue_prompt(workflow)
        result = self.wait_for_completion(prompt_id, timeout=timeout)

        return result


def load_from_env(env_path: Optional[Path] = None) -> ComfyUIClient:
    """
    Charge un client ComfyUI depuis un fichier .env.

    Args:
        env_path: Chemin vers le fichier .env (None = cherche dans répertoire courant)

    Returns:
        Client ComfyUI configuré

    Raises:
        ValueError: Si les variables d'environnement requises sont manquantes
    """
    if env_path is None:
        # Chercher .env dans le répertoire courant et parents
        current = Path.cwd()
        for parent in [current] + list(current.parents):
            candidate = parent / ".env"
            if candidate.exists():
                env_path = candidate
                break

    if env_path is None or not env_path.exists():
        raise ValueError(
            f"Fichier .env non trouvé. Cherché dans: {Path.cwd()} et parents"
        )

    # Charger les variables d'environnement
    env_vars = {}
    with open(env_path) as f:
        for line in f:
            line = line.strip()
            if line and not line.startswith("#"):
                key, _, value = line.partition("=")
                env_vars[key.strip()] = value.strip().strip('"').strip("'")

    # Récupérer l'URL et le token
    server_url = env_vars.get("COMFYUI_API_URL")
    api_token = env_vars.get("COMFYUI_API_TOKEN")

    # Le token API est celui du .env, provisionné par
    # scripts/secrets/render_envs.py depuis .secrets/master.env.
    # Le fichier .secrets/qwen-api-user.token contient le HACHAGE bcrypt du
    # mot de passe de l'interface web : ce n'est pas un credential Bearer, et
    # il ne doit donc JAMAIS écraser le token du .env. Mesuré : avec cet
    # écrasement, /system_stats répondait 401 pour tous les carnets Image
    # (T4 de l'Epic #21424). Il ne sert que de repli, quand le .env ne
    # fournit aucun COMFYUI_API_TOKEN.
    if env_path and not api_token:
        project_root = env_path.parent
        # Remonter jusqu'à trouver .secrets ou atteindre la racine
        for _ in range(5): # Max 5 niveaux
            secrets_file = project_root / ".secrets" / "qwen-api-user.token"
            if secrets_file.exists():
                try:
                    file_token = secrets_file.read_text(encoding='utf-8').strip()
                    if file_token:
                        # Chemin relatif seulement : le chemin absolu fuiterait la machine dans les outputs
                        print(
                            "⚠️  COMFYUI_API_TOKEN absent du .env - repli sur "
                            f".secrets/{secrets_file.name} (hachage bcrypt du mot de passe "
                            "web : ce n'est pas un credential Bearer, l'authentification "
                            "peut echouer en 401)"
                        )
                        api_token = file_token
                        break
                except Exception as e:
                    print(f"⚠️ Erreur lecture token fichier: {e}")
            
            if project_root.parent == project_root: # Racine atteinte
                break
            project_root = project_root.parent

    if not server_url:
        raise ValueError("COMFYUI_API_URL manquant dans .env")

    if not api_token:
        print(
            "⚠️  COMFYUI_API_TOKEN manquant dans .env - authentification désactivée"
        )

    return ComfyUIClient(server_url, api_token)

def create_client(config: Optional[ComfyUIConfig] = None) -> ComfyUIClient:
    """
    Crée un client ComfyUI avec configuration optionnelle.
    
    Args:
        config: Configuration ComfyUI (None = charge depuis .env)
    
    Returns:
        Client ComfyUI configuré
    """
    if config is None:
        # Charger depuis .env
        return load_from_env()
    
    return ComfyUIClient(
        base_url=config.base_url,
        api_token=config.api_token
    )


# --- Workflows Qwen-Image 2.1 versionnes (fichiers au format UI) -------------
# Les fichiers de scripts/genai-stack/workflows/qwen_image_2_1/ sont la source de
# verite des graphes (palier INT8 versionne). L'API /prompt attend le format
# "API" (dict node_id -> {class_type, inputs}) : ces fonctions font la conversion
# pour les noeuds natifs utilises par ces workflows.

WIDGETS_NOMMES_QWEN_IMAGE = {
    "UNETLoader": ["unet_name", "weight_dtype"],
    "CLIPLoader": ["clip_name", "type", "device"],
    "VAELoader": ["vae_name"],
    "CLIPTextEncode": ["text"],
    "KSampler": ["seed", "control_after_generate", "steps", "cfg",
                 "sampler_name", "scheduler", "denoise"],
    "EmptyLatentImage": ["width", "height", "batch_size"],
    "SaveImage": ["filename_prefix"],
    "ResolutionSelector": ["aspect_ratio", "megapixels", "multiple"],
    "VAEDecode": [],
    "ConditioningZeroOut": [],
    "PreviewImage": [],
}


def dossier_workflows_qwen_image_2_1(depuis: Optional[Path] = None) -> Path:
    """Localise scripts/genai-stack/workflows/qwen_image_2_1 en remontant depuis `depuis`.

    Args:
        depuis: point de depart (defaut: repertoire courant)

    Returns:
        Chemin absolu du dossier des workflows

    Raises:
        FileNotFoundError: si le dossier n'est pas trouve dans les 6 niveaux parents
    """
    depart = Path(depuis or Path.cwd()).resolve()
    courant = depart
    for _ in range(6):
        candidat = courant / "scripts" / "genai-stack" / "workflows" / "qwen_image_2_1"
        if candidat.is_dir():
            return candidat
        courant = courant.parent
    raise FileNotFoundError(
        "scripts/genai-stack/workflows/qwen_image_2_1 introuvable depuis " + str(depart)
    )


def charger_workflow_ui(chemin) -> Dict[str, Any]:
    """Charge un workflow ComfyUI au format UI (celui des fichiers versionnes)."""
    return json.loads(Path(chemin).read_text(encoding="utf-8"))


def ui_vers_api(workflow_ui: Dict[str, Any]) -> Dict[str, Any]:
    """Convertit un workflow au format UI en prompt au format API (/prompt).

    Les valeurs des widgets suivent l'ordre declare dans WIDGETS_NOMMES_QWEN_IMAGE ;
    une entree reliee a un lien est remplacee par [node_id_source, slot].

    Raises:
        KeyError: si un noeud du graphe n'est pas couvert par la table des widgets.
    """
    noeuds = {n["id"]: n for n in workflow_ui["nodes"]}
    liens = {l[0]: (l[1], l[2]) for l in workflow_ui["links"]}
    prompt: Dict[str, Any] = {}
    for nid, noeud in noeuds.items():
        classe = noeud["type"]
        if classe in ("MarkdownNote", "Note"):
            continue
        if classe not in WIDGETS_NOMMES_QWEN_IMAGE:
            raise KeyError(f"Classe non couverte par le convertisseur : {classe}")
        entrees: Dict[str, Any] = {}
        widgets = list(noeud.get("widgets_values") or [])
        for nom, valeur in zip(WIDGETS_NOMMES_QWEN_IMAGE[classe], widgets):
            entrees[nom] = valeur
        for entree in noeud.get("inputs", []):
            lid = entree.get("link")
            if lid is not None:
                source, slot = liens[lid]
                entrees[entree["name"]] = [str(source), slot]
        prompt[str(nid)] = {"class_type": classe, "inputs": entrees}
    return prompt


def noeud_de_classe(prompt_api: Dict[str, Any], classe: str) -> Dict[str, Any]:
    """Retourne le premier noeud du prompt API portant cette classe.

    Raises:
        KeyError: si aucun noeud du prompt ne porte cette classe.
    """
    for spec in prompt_api.values():
        if spec["class_type"] == classe:
            return spec
    raise KeyError(classe)