# Instance jetable « Maison Valmont »

[← AI Engine (WordPress)](../README.md) | [↑ Plateformes conversationnelles](../../README.md) | [Les fonctionnalités par l'API →](../03-Functional/README.md)

Un WordPress local, monté sous Docker, sur lequel s'exécutent les carnets qui
présentent **AI Engine par son API** — à commencer par
[`AIEngine-01-Presenter-AI-Engine-Python.ipynb`](../03-Functional/03-5-Multi-Provider/AIEngine-01-Presenter-AI-Engine-Python.ipynb) —
et d'où proviennent les captures du [tour de la plateforme](../00-Tour-Plateforme/README.md).

Pourquoi une instance dédiée : ces carnets appellent une API réelle, et leurs
sorties sont publiées avec eux. Un site en service contient des données qui
n'ont pas leur place dans un dépôt public (catalogue, noms, manuscrits).
Cette instance-ci ne contient que du fictif — un WordPress vierge, un chatbot
au nom d'une maison d'édition imaginaire, « Maison Valmont », et ce que les
carnets y créent eux-mêmes — et elle se détruit d'une commande
(`docker compose down -v` efface tout).
Sur le site d’une maison d’édition, une expérience aussi simple que changer les consignes d’un assistant peut modifier ce que liront les visiteurs suivants. Maison Valmont vous permet d’observer cet effet sur un site fictif. Vous pourrez enregistrer un profil dans WordPress, le retrouver depuis un carnet, puis ouvrir une page comme le ferait un lecteur.

Gardez trois questions en tête. Depuis votre ordinateur, voyez-vous le bon site ? Depuis WordPress, le modèle est-il joignable ? Depuis le carnet, pouvez-vous lire la configuration du chatbot ? Chacun de ces essais vérifie une liaison différente. Une page d’accueil qui s’affiche ne répond qu’à la première question.

Cet atelier s’adresse à qui sait ouvrir un terminal, éditer un fichier de configuration et utiliser Docker Compose. Il demande une machine de développement isolée et des données entièrement fictives. Pour découvrir le résultat sans rien installer, commencez par la [visite en images](../00-Tour-Plateforme/README.md).


## Contenu

| Fichier | Rôle |
|---------|------|
| [`docker-compose.jetable.example.yml`](docker-compose.jetable.example.yml) | Pile WordPress 6.8.3, MariaDB 10.11 et wp-cli ; port `8093` par défaut |
| [`seed-valmont.php`](seed-valmont.php) | Branche AI Engine sur le moteur de langage local, déclare actifs les modules du plugin, crée le chatbot « valmont », ouvre l'API publique |
| [`.env.example`](.env.example) | Variables attendues (à copier vers `.env` ; ne jamais commiter `.env`) |
## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Vous préparez votre première instance.** Lisez le [parcours principal](#parcours-principal--découverte), puis suivez les [étapes d’installation](#installation--atelier-pratique) dans l’ordre.
- **Vous avez déjà un site de test.** Retrouvez le [point de vue de chaque client](#approfondissements--les-adresses-et-les-comptes) et vérifiez les effets du script avant de l’utiliser.
- **Vous comparez deux essais.** Relevez les [conditions de reproduction](#pour-aller-plus-loin--reproduire-un-essai) avant de supprimer les données.

## Parcours principal — Découverte

| Étape | Support | Ce qu'on y apprend |
|---|---|---|
| 01 | [Gabarit de configuration](.env.example) | Distinguer l’adresse du site, celle du moteur et les comptes qui les utilisent. |
| 02 | [Services Docker Compose](docker-compose.jetable.example.yml) | Localiser les fichiers du site et la base, qui persistent entre deux démarrages. |
| 03 | [Installation de WordPress et de l’extension](#3--installer-le-site-et-lextension) | Passer de conteneurs en marche à un site dont on peut interroger l’API. |
| 04 | [Préparation du profil Valmont](seed-valmont.php) | Relier le chatbot à un moteur déjà disponible et reconnaître les réglages enregistrés. |
| 05 | [Premier carnet](../03-Functional/03-5-Multi-Provider/AIEngine-01-Presenter-AI-Engine-Python.ipynb) | Vérifier le site, les profils et une première réponse depuis Python. |

Le fichier Compose fournit WordPress 6.8.3 avec PHP 8.2, MariaDB 10.11 et un conteneur de commandes WP-CLI. Les services `wordpress` et `wordpress_cli` partagent le volume des fichiers. Un second volume contient la base. **Le modèle de langage tourne séparément.** Il doit déjà répondre sur une API compatible avec `/v1/chat/completions`. L’extension gratuite AI Engine 3.7.0 sera installée à l’étape 3.

## Prérequis

- Docker 20.10 ou plus récent (Desktop sous Windows et macOS, ou daemon natif
  sous Linux) ;
- un **moteur de langage local compatible OpenAI** (`/v1/chat/completions`) :
  Ollama (`http://localhost:11434/v1`), vLLM, LM Studio… — la variable
  `VALMONT_LLM_BASE_URL` donne son adresse ;
- Python 3.10 ou plus récent, avec `requests` et `python-dotenv`, pour exécuter
  les carnets ;
- pour le carnet `AIEngine-09b-Mesurer-la-derive-d-un-Copilot-Python.ipynb`, un **modèle
  d'embeddings** servi par le même moteur (`/v1/embeddings`) —
  `ollama pull bge-m3`. Sans lui, la partie du carnet qui rejoue la chaîne sur
  l'instance se met d'elle-même en retrait (ses cellules le signalent) et le
  reste s'exécute.
## Montage en 5 étapes

Les blocs `powershell` sont pour Windows, les blocs `bash` pour Linux et macOS
(bash ou zsh). Aux étapes 2 et 4, et dans les sections qui suivent, les
commandes `docker`, `curl` et `ollama` se tapent telles quelles dans les deux
cas.

### 1. Configurer `.env`

```powershell
Copy-Item .env.example .env
# puis éditer .env : port, admin, URL du LLM local
```

```bash
cp .env.example .env
# puis éditer .env : port, admin, URL du LLM local
```

Pour un moteur qui tourne sur la machine hôte, garder `host.docker.internal`
dans l'URL : le fichier compose déclare ce nom (`extra_hosts`), y compris sous
Linux natif.

> Sous Linux natif, un moteur qui n'écoute que sur `127.0.0.1` (Ollama par
> défaut) reste injoignable depuis un conteneur : lancer
> `OLLAMA_HOST=0.0.0.0 ollama serve`, ou, pour le service systemd, ajouter
> `Environment="OLLAMA_HOST=0.0.0.0"` sous `[Service]` avec
> `sudo systemctl edit ollama.service` puis
> `sudo systemctl restart ollama`. Le port est alors ouvert aussi au réseau
> local.

Docker Compose lit ce fichier de lui-même ; la session du terminal, non. Les
commandes des étapes 3 et 5 utilisent `VALMONT_ADMIN_USER` et ses voisines : il
faut donc charger le fichier dans la session avant de les lancer.

```powershell
foreach ($l in Get-Content .env) { if ($l -match '^([A-Z_]+)=(.*)$') { Set-Item "env:$($Matches[1])" $Matches[2] } }
```

```bash
while IFS= read -r l || [ -n "$l" ]; do case $l in VALMONT_*=*) export "$l" ;; esac; done < .env
```

Ne pas remplacer cette boucle par `. ./.env` : le gabarit contient des valeurs
avec des espaces et des chevrons, que le shell interpréterait.

### 2. Lancer la pile

```powershell
docker compose -f docker-compose.jetable.example.yml up -d
# attendre que wordpress soit healthy (docker ps)
```

### 3. Installer WordPress et AI Engine

```powershell
# URL à aligner sur VALMONT_PORT
docker exec valmont-wordpress_cli-1 sh -c "wp core install --url=http://localhost:8093 --title='Maison Valmont' --admin_user=$env:VALMONT_ADMIN_USER --admin_password=$env:VALMONT_ADMIN_PASSWORD --admin_email=$env:VALMONT_ADMIN_EMAIL --skip-email --allow-root"

# AI Engine 3.7.0 — version gratuite, téléchargée depuis wordpress.org (reproductible)
docker exec valmont-wordpress_cli-1 sh -c "curl -sL -o /tmp/ai-engine.zip https://downloads.wordpress.org/plugin/ai-engine.3.7.0.zip && wp plugin install /tmp/ai-engine.zip --activate --allow-root"
```

```bash
# wp est appelé sans `sh -c` : un mot de passe avec espace ou `$` passe intact
docker exec valmont-wordpress_cli-1 wp core install --url="http://localhost:${VALMONT_PORT:-8093}" --title='Maison Valmont' --admin_user="$VALMONT_ADMIN_USER" --admin_password="$VALMONT_ADMIN_PASSWORD" --admin_email="$VALMONT_ADMIN_EMAIL" --skip-email --allow-root

# AI Engine 3.7.0
docker exec valmont-wordpress_cli-1 sh -c "curl -sL -o /tmp/ai-engine.zip https://downloads.wordpress.org/plugin/ai-engine.3.7.0.zip && wp plugin install /tmp/ai-engine.zip --activate --allow-root"
```

### 4. Peupler (seed)

```powershell
docker cp seed-valmont.php valmont-wordpress_cli-1:/tmp/seed-valmont.php
docker exec valmont-wordpress_cli-1 sh -c "php /tmp/seed-valmont.php"
```

Le script branche AI Engine sur le moteur local (variables `VALMONT_LLM_*`),
déclare actifs les modules du plugin (chatbots, embeddings, serveur MCP,
formulaires, entre autres), crée le chatbot « valmont » et autorise les mots de
passe d'application.

### 5. Créer le mot de passe d'application, puis exécuter les carnets

```powershell
docker exec valmont-wordpress_cli-1 sh -c "wp user application-password create $env:VALMONT_ADMIN_USER notebooks --porcelain --allow-root"
# -> copier la clé dans .env, variable VALMONT_APP_PASSWORD
```

```bash
docker exec valmont-wordpress_cli-1 wp user application-password create "$VALMONT_ADMIN_USER" notebooks --porcelain --allow-root
# -> copier la clé dans .env, variable VALMONT_APP_PASSWORD
```

Les carnets lisent `instance-jetable/.env` : adresse de l'instance, compte
administrateur, mot de passe d'application. Rien d'autre n'est requis pour la
plupart d'entre eux — ils appellent l'API de l'instance en HTTP local.
## Installation — Atelier pratique

Les commandes utilisent PowerShell et Docker Compose v2 depuis le dossier `instance-jetable`. Le service de commandes s’exécute avec les droits de root dans son conteneur. Le script PHP autorise les mots de passe d’application sur HTTP local. **Limitez le port à la machine de travail**, sans tunnel ni partage public. Utilisez des identifiants propres à cet exercice. Les sorties de configuration, les journaux et les captures peuvent contenir des informations privées.

### 1 — Préparer la configuration locale

```powershell
if (-not (Test-Path .env)) {
    Copy-Item .env.example .env
}
```

Ouvrez `.env` dans votre éditeur. Remplacez les valeurs d’exemple, notamment les mots de passe de la base et des comptes, et indiquez votre moteur. Laissez `VALMONT_APP_PASSWORD` vide pour le moment. Utilisez des valeurs simples sur une ligne, sans guillemets ni commentaire en fin de ligne, pour les champs lus par le script de capture. Gardez `.env` hors du dépôt.

Le fichier Compose ajoute `:80` à la valeur de `VALMONT_PORT`. Avec le seul numéro du gabarit, Docker peut publier le port sur toutes les interfaces. Pour limiter l’écoute à la boucle locale, réglez **les deux lignes** comme suit dans votre copie de `.env`.

```dotenv
VALMONT_PORT=127.0.0.1:8093
VALMONT_BASE_URL=http://127.0.0.1:8093
```

Si le port est occupé, remplacez 8093 des deux côtés avant l’installation. Dans une session PowerShell dédiée, lisez les champs nécessaires aux commandes. Compose lit lui-même le reste du fichier. Vérifiez qu’aucune variable `VALMONT_*` déjà exportée dans le terminal ne prend le dessus.

```powershell
$site = @{}
foreach ($line in Get-Content .env) {
    if ($line -match '^(VALMONT_BASE_URL|VALMONT_ADMIN_USER|VALMONT_ADMIN_EMAIL)=(.+)$') {
        $site[$Matches[1]] = $Matches[2].Trim()
    }
}
$url = $site['VALMONT_BASE_URL']
$admin = $site['VALMONT_ADMIN_USER']
$mail = $site['VALMONT_ADMIN_EMAIL']
if (-not ($url -and $admin -and $mail)) { throw "Configuration du site incomplète" }
$valmont = @('-p', 'maison-valmont', '-f', 'docker-compose.jetable.example.yml')
docker compose @valmont config --quiet
docker compose @valmont config --services
```

### 2 — Démarrer les services

Le projet s’appelle ici `maison-valmont`. Les noms de conteneurs du fichier sont fixes. Vérifiez d’abord qu’aucune autre installation n’utilise ces noms ou les volumes de ce projet. Si vous retrouvez un site existant, identifiez-le avant de poursuivre.

```powershell
docker ps -a --filter "name=valmont-"
docker volume ls --filter "label=com.docker.compose.project=maison-valmont"
```

Sur le projet neuf, lancez les services et contrôlez l’adresse publiée.

```powershell
docker compose @valmont up -d
docker compose @valmont ps
docker compose @valmont port wordpress 80
```

Attendez que `db` soit en bonne santé et que `wordpress` et `wordpress_cli` soient en marche. Le contrôle HTTP de WordPress peut réussir sur une redirection vers l’installation. Vérifiez le site lui-même après l’étape 3. La commande de port doit afficher `127.0.0.1:8093` ou le port choisi. Si elle indique une écoute sur toutes les interfaces, arrêtez la pile et corrigez la configuration avant de créer les comptes.

### 3 — Installer le site et l’extension

Sur une base vierge, installez WordPress une seule fois. À l’invite de WP-CLI, saisissez le mot de passe d’administration choisi pour `VALMONT_ADMIN_PASSWORD`. L’invite évite d’inscrire sa valeur dans la commande. Le téléchargement de l’extension requiert un accès réseau.

```powershell
docker compose @valmont exec wordpress_cli wp core install "--url=$url" '--title=Maison Valmont' "--admin_user=$admin" "--admin_email=$mail" --skip-email --allow-root '--prompt=admin_password'
docker compose @valmont exec wordpress_cli wp plugin install ai-engine '--version=3.7.0' --activate --allow-root
docker compose @valmont exec wordpress_cli wp plugin get ai-engine '--fields=name,status,version' --allow-root
```

Dans l’administration WordPress, ouvrez **Réglages → Permaliens**, choisissez une structure lisible telle que *Titre de la publication* et enregistrez. Les carnets utilisent les chemins `/wp-json/` et le tour visite `/assistant/`. Vérifiez que l’API publique renvoie bien le nom de la maison.

```powershell
(Invoke-RestMethod "$url/wp-json/").name
```

### 4 — Préparer Valmont une seule fois

Le [script PHP](seed-valmont.php) remplace la liste des environnements de modèles par celui de l’atelier, modifie des options de modules, active l’API publique et ajoute le profil `valmont` à la liste existante. Il installe aussi un module WordPress chargé automatiquement pour l’accès local par mot de passe d’application. Le relancer peut créer un doublon. Vérifiez d’abord la liste des chatbots si vous reprenez une instance.

```powershell
docker compose @valmont cp seed-valmont.php wordpress_cli:/tmp/seed-valmont.php
docker compose @valmont exec wordpress_cli php /tmp/seed-valmont.php
```

Retrouvez *Valmont* dans **AI Engine → Chatbots**. Sa salutation est écrite dans le script. Pour vérifier le moteur, envoyez une question et attendez la réponse. Les modules déclarés actifs peuvent encore dépendre d’une licence ou d’un service externe.

Pour le [tour en images](../00-Tour-Plateforme/README.md), sélectionnez ce profil, copiez le code court affiché par l’extension et insérez-le dans un bloc *Code court* d’une nouvelle page intitulée *Assistant*. Publiez-la sur cette instance locale avec le slug `assistant`. Ouvrez `/assistant/` en navigation privée. Le script PHP ne crée ni la page ni les autres contenus visibles sur les captures.

### 5 — Connecter le premier carnet

Créez un mot de passe d’application pour le compte d’administration. **La commande affiche le secret.** Transférez-le dans `VALMONT_APP_PASSWORD` de votre fichier local et évitez toute capture du terminal.

```powershell
docker compose @valmont exec wordpress_cli wp user application-password create $admin notebooks --porcelain --allow-root
```

Dans l’environnement Python 3.10 ou ultérieur du noyau Jupyter, installez les bibliothèques de base.

```powershell
python -m pip install requests python-dotenv
```

Ouvrez [Présenter AI Engine par son API](../03-Functional/03-5-Multi-Provider/AIEngine-01-Presenter-AI-Engine-Python.ipynb). Vérifiez successivement le nom du site, la présence du profil Valmont et la réponse du moteur. Si le premier test passe et que le deuxième échoue, contrôlez le compte et le mot de passe applicatif. Si le profil apparaît mais reste silencieux, vérifiez le modèle et son adresse depuis le réseau des conteneurs.

## Variables du fichier `.env`

| Variables | Ce qu'elles portent | Qui les lit |
|-----------|---------------------|-------------|
| `VALMONT_PORT`, `VALMONT_BASE_URL` | Port publié par Docker, et adresse de l'instance vue depuis la machine hôte | La pile Docker pour le port ; les carnets pour l'adresse |
| `VALMONT_DB_*` | Base MariaDB de la pile | La pile Docker |
| `VALMONT_ADMIN_USER`, `VALMONT_ADMIN_PASSWORD`, `VALMONT_ADMIN_EMAIL` | Compte administrateur créé à l'étape 3 | L'installation ; les carnets, pour le nom du compte |
| `VALMONT_LLM_BASE_URL`, `VALMONT_LLM_API_KEY`, `VALMONT_LLM_MODEL`, `VALMONT_LLM_MODEL_NAME` | Moteur de langage, tel que le voit le conteneur | Le script de l'étape 4 ; quelques carnets, pour le nom du modèle |
| `VALMONT_APP_PASSWORD` | Mot de passe d'application créé à l'étape 5 | Les carnets |
| `VALMONT_EDITOR_PASSWORD` | Mot de passe du compte de test au rôle éditeur | Les carnets qui créent ou réutilisent ce compte |
| `VALMONT_LLM_BASE_URL_MOTEUR`, `VALMONT_LLM_API_KEY_MOTEUR` | Le même moteur, vu cette fois depuis la machine hôte (facultatif) | Les carnets qui interrogent le moteur sans passer par WordPress |

Deux précisions sur les trois dernières lignes.

**Le moteur vu de deux endroits.** Le conteneur atteint le moteur par
`host.docker.internal` ; un carnet, qui tourne sur la machine hôte, l'atteint
par `127.0.0.1`. D'où deux variables pour un seul service. Les carnets qui
s'adressent au moteur directement — pour le comparer à ce que rend le plugin,
l'évaluer seul ou calculer des embeddings — lisent la seconde.
`AIEngine-09b-Mesurer-la-derive-d-un-Copilot-Python.ipynb` est de ceux-là : il mesure la dérive sur
les embeddings du **même** moteur que celui qui réécrit le texte, et il lui
faut donc un modèle d'embeddings déjà tiré.

```powershell
ollama pull bge-m3
```

**Le compte de test.** Le compte `consent.editor` est créé par le carnet sur
l'OAuth du serveur MCP, puis réutilisé par ceux qui interrogent l'assistant de
l'éditeur et la mémoire éphémère du chatbot. Son mot de passe se choisit
librement dans `VALMONT_EDITOR_PASSWORD` : aucun carnet ne porte de valeur par
défaut.
## Approfondissements — Les adresses et les comptes

### Où s’exécute la demande

| Qui appelle | Destination | Variables locales |
|---|---|---|
| Navigateur et carnets sur l’hôte | Site WordPress publié par Docker | `VALMONT_BASE_URL` pour le client, `VALMONT_PORT` pour Compose |
| WordPress dans le conteneur | Service qui exécute le modèle | `VALMONT_LLM_BASE_URL`, `VALMONT_LLM_API_KEY`, `VALMONT_LLM_MODEL`, `VALMONT_LLM_MODEL_NAME` |
| Carnet qui compare directement le moteur et l’extension | Même service vu de l’hôte | `VALMONT_LLM_BASE_URL_MOTEUR` et `VALMONT_LLM_API_KEY_MOTEUR` |
| WordPress et WP-CLI | Base interne `db` | Variables `VALMONT_DB_*` |

Dans le conteneur, `127.0.0.1` désigne le conteneur lui-même. Pour atteindre un moteur installé sur l’hôte, Docker Desktop fournit généralement le nom `host.docker.internal`. Sous Linux natif, vérifiez l’adresse de passerelle du réseau Docker utilisé et les interfaces sur lesquelles le service écoute. Restreignez l’accès au réseau de l’atelier. L’adresse de base du moteur inclut ici `/v1`. Le nom technique du modèle doit correspondre à un modèle effectivement servi.

### Quel compte utilise le client

Le compte d’administration sert à installer le site et à ouvrir une session dans le navigateur. Les carnets emploient le nom de ce compte et un **mot de passe d’application** distinct, révocable. Le script du tour ouvre une session interactive. Il attend dans `.env` une variable supplémentaire, `VALMONT_ADMIN_SESSION_PASSWORD`, contenant le mot de passe de connexion à WordPress. Elle est absente du gabarit et inutile pour les seuls appels de l’API.

Certaines expériences comparent deux rôles. Le [carnet de consentement](../03-Functional/03-4-MCP-Server/AIEngine-08-OAuth-du-serveur-MCP-Python.ipynb) prépare un compte éditeur de démonstration. Choisissez son mot de passe dans `VALMONT_EDITOR_PASSWORD` et gardez la même valeur pour les essais de l’assistant de rédaction et de la mémoire éphémère.

## Vérification rapide

```powershell
curl http://localhost:8093/wp-json/    # répond {name: "Maison Valmont", ...}
```

Pour vérifier l'accès authentifié (chatbots, completions), exécuter
`AIEngine-01-Presenter-AI-Engine-Python.ipynb` : c'est exactement ce que font ses
premières cellules de code, avec le mot de passe d'application lu dans `.env`.

## Maintenance

### Dépôt de fichiers : permission du dossier `uploads`

Si un appel à `mwai-ui/v1/files/upload` rend 500 « Could not move the file. »,
le dossier `wp-content/uploads/` du conteneur n'appartient pas à WordPress (le
volume monté peut être créé par root au premier démarrage) :

```bash
docker exec valmont-wordpress-1 sh -c "chown -R www-data:www-data /var/www/html/wp-content/uploads"
```

Après quoi le dépôt passe. Les carnets qui joignent un fichier au chatbot ou
lui donnent une mémoire éphémère rappellent cette précondition dans leurs
prérequis.

## Nettoyage

```powershell
docker compose -f docker-compose.jetable.example.yml down -v   # détruit volumes et données
```
## Pour aller plus loin — Reproduire un essai

**Comparer deux réponses.** Notez le modèle réellement utilisé, les consignes du profil et les paramètres de génération. Le carnet [Mesurer la dérive d’un copilote](../03-Functional/03-1-Chatbots/AIEngine-09b-Mesurer-la-derive-d-un-Copilot-Python.ipynb) utilise aussi un modèle d’embeddings pour comparer les textes. La partie qui sollicite directement le moteur attend `VALMONT_LLM_BASE_URL_MOTEUR` et utilise `bge-m3` par défaut, réglable avec `VALMONT_LLM_MODEL_EMBEDDING`. Si le service local est Ollama, `ollama pull bge-m3` permet de préparer ce modèle. Pour les autres expériences, suivez les prérequis du carnet choisi.

**Joindre un fichier fictif.** Si WordPress signale qu’il ne peut pas déplacer le fichier, examinez le propriétaire de `wp-content/uploads` et les permissions du volume de ce projet. Le processus web doit pouvoir y écrire. Si seul ce répertoire appartient à root sur votre instance neuve, vous pouvez corriger son propriétaire, après avoir vérifié la cible.

```powershell
docker compose @valmont exec wordpress ls -ld /var/www/html/wp-content/uploads
```

```powershell
docker compose @valmont exec wordpress chown www-data:www-data /var/www/html/wp-content/uploads
```

**Suspendre ou repartir à zéro.** Pour reprendre plus tard avec la même configuration, arrêtez les services et relancez-les ensuite avec `docker compose @valmont start`. Dans un nouveau terminal, redéfinissez d’abord `$valmont` comme à l’étape 1. Après modification des variables de Compose, utilisez `docker compose @valmont up -d` pour mettre à jour les conteneurs. Les options déjà enregistrées en base, comme le modèle du chatbot, se règlent séparément dans l’administration.

```powershell
docker compose @valmont stop
```

Pour une remise à zéro, contrôlez le nom du projet, ses conteneurs et ses volumes. La commande de suppression ci-dessous est irréversible pour les fichiers WordPress et la base de cet atelier.

```powershell
docker compose @valmont ps -a
docker volume ls --filter "label=com.docker.compose.project=maison-valmont"
```

Seulement si vous voulez détruire cette instance et ses données, exécutez depuis la même session et le même dossier la commande suivante.

```powershell
docker compose @valmont down -v
```

Le fichier `.env`, les images Docker et le moteur externe subsistent. Après une nouvelle installation, créez un nouveau mot de passe d’application et remplacez l’ancienne valeur locale.

## Règles

- Aucune donnée réelle, aucun secret, aucune adresse de fournisseur dans le
  dépôt : tout passe par `.env` (le gabarit est versionné, les valeurs réelles
  ne le sont jamais).
- Les sorties publiées avec les carnets proviennent d'exécutions réelles contre
  cette instance. Plusieurs carnets passent les réponses du modèle par une
  fonction d'affichage (`clean_text`) qui retire pictogrammes et balisage : un
  moteur local en émet parfois malgré les consignes.
## Ressources — Tous niveaux

[Architecture en modules](../01-Architecture/README.md) · [Parcours fonctionnel](../03-Functional/README.md) · [Chatbots](../03-Functional/03-1-Chatbots/README.md) · [Choix du moteur](../03-Functional/03-5-Multi-Provider/README.md)
