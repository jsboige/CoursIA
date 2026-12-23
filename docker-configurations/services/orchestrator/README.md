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

**Sous Linux**, avant le premier démarrage, créer les dossiers montés (sinon Docker les
crée au nom de root) et les donner à l'uid 1000 du conteneur, depuis ce dossier :

```bash
mkdir -p ../shared/models ../shared/cache ../shared/outputs ../../logs
sudo chown 1000:1000 ../shared/models ../shared/cache ../shared/outputs ../../logs
```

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

`orchestrator.py` ne lit que deux variables d'environnement :

- `ORCHESTRATOR_PORT` : port d'écoute (défaut : 8090). Avec Docker Compose, elle change le port publié sur la machine.
- `CONFIG_PATH` : fichier de configuration (défaut : `/app/config/services.yml`)

Le niveau de journal (INFO) et l'intervalle de 30 secondes sont écrits dans le code. Les ports et les chemins de santé des services se règlent dans [config/services.yml](config/services.yml).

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
- **Aucune authentification** : toutes les routes, dont `stop`, répondent sans contrôle ; le fichier Compose ne publie le port que sur `127.0.0.1`
- **Journaux** : sur la sortie standard du conteneur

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

- `PyYAML` : lecture de la configuration
- `requests` : Client HTTP

Les autres paquets de `requirements.txt` ne sont pas importés par `orchestrator.py`.

### Système

- Docker Engine 20.10+
- Python 3.8+
- Pour la gestion des conteneurs, un accès au socket Docker : le fichier Compose ne le monte pas, et sous Linux l'utilisateur du conteneur (uid 1000) devrait aussi avoir le droit de l'utiliser (non essayé)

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