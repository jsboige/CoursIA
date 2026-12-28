# shared/helpers — bibliothèque partagée GenAI

Helpers Python transverses de la série GenAI, importés par les notebooks via `sys.path` ou directement.

- `genai_helpers.py`, `genai_service.py` — appels services GenAI (réseau, retries, formats). Le second fournit un client autonome avec réveil à la demande ; il est testé dans `tests/test_genai_service.py`.
- `colab_preflight.py` — prévol autonome des parcours Claude CLI, Semantic Kernel et fine-tuning. Depuis ce dossier, lancer `python colab_preflight.py all` ; `python colab_preflight.py sk --json` produit le rapport du parcours Semantic Kernel en JSON. Le prévol observe l'environnement sans appeler de modèle ni afficher de valeur de clé.
- `comfyui_client.py` — client ComfyUI (workflows, polling, récupération d'assets).
- `audio_helpers.py`, helpers vidéo — encode/décodage et montage des sorties Audio/Video.
- `audio_v4.py` — résolution du paquet `v4` de la série Audio (`Audio/04-Applications/v4`), point unique du bootstrap d'import des carnets de la série.
- `test_genai_helpers.py`, `test_video_helpers.py`, `test_audio_v4.py` — tests unitaires (`pytest shared/helpers/`).

Règles : pas de secret en dur (`.env` + `os.getenv`), pas d'emoji, type hints Python 3.10+.
