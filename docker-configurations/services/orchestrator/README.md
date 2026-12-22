# Orchestrator Service - GenAI Ecosystem

Service d'orchestration pour la gestion des conteneurs GenAI et monitoring des ressources.

## 📋 Description

L'orchestrator est un service Python qui fournit :
- **Suivi de santé** : interrogation des services toutes les 30 secondes
- **Gestion des conteneurs** : Démarrage, arrêt, redémarrage
- **API REST** : Interface pour l'orchestration programmatique

## 🏗️ Architecture

```
orchestrator/
├── Dockerfile              (construction de l'image)
├── orchestrator.py         (service principal)
├── requirements.txt        (dépendances Python)
├── config/               (configuration)
└── README.md             (ce fichier)
```

## 🚀 Utilisation

### Construction et Démarrage

```bash
# depuis la racine du dépôt
cd docker-configurations/services/orchestrator

# Construction de l'image
docker build -t genai-orchestrator:latest .

# Démarrage du service avec Docker Compose
docker compose up -d
```

### Intégration avec Docker Compose

L'orchestrator utilise maintenant Docker Compose pour gérer les 3 services :
- flux-1-dev
- stable-diffusion-35
- comfyui-workflows

Chaque service utilise les volumes partagés pour les modèles, cache et outputs.

## 🔧 Configuration

### Variables d'Environnement

- `GENAI_ENVIRONMENT` : Environnement (development/production)
- `LOG_LEVEL` : Niveau de logging (DEBUG/INFO/WARN/ERROR)
- `DOCKER_API_VERSION` : Version API Docker (défaut: 1.41)
- `MAX_CONCURRENT_MODELS` : Nombre maximum de modèles concurrents
- `API_AUTH_ENABLED` : Activation authentification API
- `HEALTH_CHECK_INTERVAL` : Intervalle health checks (secondes)
- `METRICS_ENABLED` : Activation des métriques

### Endpoints Services

- `FLUX_URL` : URL service FLUX (interne)
- `SD35_URL` : URL service Stable Diffusion 3.5 (interne)
- `COMFYUI_URL` : URL service ComfyUI (interne)

## 📊 API Endpoints

### Health Check
```
GET /health
```

### État et services
```
GET /status
GET /services
GET /service/{id}
```

### Gestion Conteneurs
```
GET /start/{id}
GET /stop/{id}
GET /restart/{id}
POST /route_request
```

Les identifiants sont ceux de [config/services.yml](config/services.yml).

## 🔍 Outil de la pile GenAI

L'orchestrateur ne fait pas partie des services pilotés par `scripts/genai-stack/genai.py`. Cet outil gère les autres services, dont `comfyui-qwen` :

```bash
# depuis la racine du dépôt
pip install -r scripts/genai-stack/requirements.txt
python scripts/genai-stack/genai.py docker status
```

## 📈 Monitoring

L'orchestrateur relève l'état de santé des services listés dans sa configuration et l'expose sur `/status`. Il ne collecte pas de métriques CPU, GPU, mémoire ou disque et n'émet pas d'alertes. Il interroge les services sur `localhost`, c'est-à-dire à l'intérieur de son propre conteneur : leur statut peut y apparaître en échec alors qu'ils fonctionnent.

## 🔒 Sécurité

- **Socket Docker** : le fichier Compose ne le monte pas, les routes `start`, `stop` et `restart` ne peuvent donc pas agir en l'état
- **Isolation réseau** : Service sur réseau dédié
- **Authentification optionnelle** : Bearer token pour l'API
- **Logs structurés** : Traçabilité complète des actions

## 🚨 Dépannage

### Logs du Service

```bash
# Logs du conteneur orchestrator
docker logs coursia-genai-orchestrator

# Logs en temps réel
docker logs -f coursia-genai-orchestrator
```

### Diagnostic API

```bash
# Test health check
curl http://localhost:8090/health

# État des services
curl http://localhost:8090/status
```

### Vérifier ComfyUI Qwen avec genai.py

```bash
# depuis la racine du dépôt, service comfyui-qwen démarré
python scripts/genai-stack/genai.py validate --full

# Authentification seule
python scripts/genai-stack/genai.py validate --auth-only

# Journaux du conteneur
python scripts/genai-stack/genai.py docker logs comfyui-qwen --tail 100
```

## 📚 Dépendances

### Python Requirements

- `docker` : Client Docker API
- `psutil` : Monitoring système
- `pydantic` : Validation données
- `requests` : Client HTTP

### Système

- Docker Engine 20.10+
- Python 3.8+
- Accès au socket Docker (à ajouter au fichier Compose pour la gestion des conteneurs)

---

**Dernière mise à jour** : 2025-11-26
**Version** : 2.0.0 (Migration vers volumes partagés)
**Statut** : Production Ready ✅

## Migration vers les volumes partagés

L'orchestrateur a été migré vers la nouvelle structure avec volumes partagés :
- Les services `stable-diffusion-35` et `comfyui-workflows` montent `docker-configurations/shared/` (modèles, cache, sorties)
- L'orchestrateur et `flux-1-dev` montent `docker-configurations/services/shared/`, un autre dossier

Cette migration permet :
- Partage des ressources entre services
- Optimisation de l'espace disque
- Gestion centralisée des modèles et outputs