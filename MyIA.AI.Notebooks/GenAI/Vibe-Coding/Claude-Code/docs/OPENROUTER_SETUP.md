# Quickstart : Claude Code + OpenRouter

**15 minutes pour être opérationnel.**

Ce guide vous prend par la main pour configurer Claude Code avec OpenRouter comme fournisseur de modèles. Suivez les étapes dans l'ordre, et validez chaque checkpoint avant de passer a la suivante.

> **Pourquoi OpenRouter ?** Au lieu d'utiliser l'API Anthropic (payante, compte obligatoire), OpenRouter vous donne accès a des modèles performants a moindre coût, avec une clé unique pour plusieurs modèles.
>
> **Compatibilité OpenRouter** : OpenRouter expose son propre point d'entree compatible avec le protocole Anthropic (`https://openrouter.ai/api`), mesure le 2026-10-29 et re-mesure le 2026-10-30 — **aucun proxy n'est a installer**. Le guide demandait auparavant de faire tourner [openrouter-proxy](https://github.com/ahaostudy/openrouter-proxy) en local ; cette etape est obsolete, et l'Etape 0 explique la mesure qui l'a etabli.

---

## Etape 0 : rien a installer — OpenRouter sert nativement l'API Anthropic

**Il n'y a plus de proxy a lancer.** Le guide demandait jusqu'ici de cloner `openrouter-proxy` et de faire tourner `node proxy.js` sur le port 8899, au motif que « les requetes OpenRouter ne sont pas strictement compatibles avec le protocole Anthropic ». Ce n'est plus vrai.

> **Mesures du 2026-10-29, re-mesurees le 2026-10-30.** OpenRouter expose desormais `POST https://openrouter.ai/api/v1/messages`, qui parle le protocole Anthropic et rend ses erreurs au **format Anthropic** :
>
> | Sonde | Resultat | Ce que ca prouve |
> |---|---|---|
> | `POST /api/v1/nonexistent-xyz-42` (temoin) | **404** | un chemin absent rend bien 404 |
> | `POST /api/v1/messages` sans cle | **401**, corps `{"type":"error","error":{"type":"authentication_error",...}}` | la route **existe**, elle demande une authentification, et l'erreur est au format **Anthropic** (pas OpenAI) |
> | `GET /api/v1/messages` | **404** | la route est **POST seule**, comme chez Anthropic |
> | `claude -p --model anthropic/claude-haiku-5.5` avec `ANTHROPIC_BASE_URL=https://openrouter.ai/api` | **repond `OK`, code retour 0** | la chaine complete fonctionne **sans proxy** (mesure refaite le 2026-10-30 : meme resultat) |
>
> Le temoin 404 est la piece qui rend la mesure valide : sans lui, un 401 sur `/messages` ne distinguerait pas « route presente » de « tout rend 401 ».
>
> **Ce que la CLI permet, et pourquoi cela ne demande aucun traducteur.** Le schema de reglages de la CLI en service (`claude-code-settings.schema.json`) ne contient **aucune** occurrence de `openrouter` ni de fournisseur compatible OpenAI, alors qu'il porte Bedrock et Vertex en natif : la bascule vers un autre fournisseur passe donc par `ANTHROPIC_BASE_URL` + `ANTHROPIC_AUTH_TOKEN`. C'est exactement la voie mesuree ci-dessus — et elle aboutit a OpenRouter **directement**, sans passer par un proxy : `ANTHROPIC_BASE_URL=https://openrouter.ai/api` *est* le point d'entree Anthropic d'OpenRouter. L'absence de fournisseur OpenAI-compatible dans la CLI n'oblige donc pas a installer un traducteur ; elle oblige a passer par le protocole Anthropic — qu'OpenRouter parle nativement.
>
> *Portee du non-verifie : ces mesures sont faites sous Windows. Depuis le 2026-11-25, un runtime Colab a en revanche ete joint depuis un poste de la flotte : la CLI s'y installe, s'y lance et y refuse un appel sans jeton en moins de trois secondes (mesures dans l'Etape 5 bis). L'appel **avec une cle valide** dans Colab n'est toujours pas mesure — aucune cle n'a ete deposee dans ce runtime, et cette mesure-la reste a faire.*

**Le proxy reste utile dans un seul cas** : si vous devez parler a un fournisseur qui n'implemente que l'API OpenAI. Pour OpenRouter, ce n'est pas le cas — la marche a suivre est en annexe.

### Si vous aviez deja installe le proxy

Vous pouvez l'arreter et supprimer le clone. Le seul geste a faire est de changer la valeur de `ANTHROPIC_BASE_URL` (Etape 3) : `http://127.0.0.1:8899/api` devient `https://openrouter.ai/api`.

### Annexe : le proxy `openrouter-proxy` (fournisseur compatible OpenAI uniquement)

Les blocs ci-dessous ont ete ecrits pour l'etat anterieur du guide, ou le proxy passait pour obligatoire. Ils restent **valides pour un fournisseur qui n'implemente que l'API OpenAI** — ils ne s'appliquent pas a OpenRouter, dont le point d'entree Anthropic est natif (voir la mesure ci-dessus).

> **Le paquet npm `openrouter-proxy` n'existe pas sur le registre** (`npm install -g openrouter-proxy` → 404, verifie le 2026-09-09, cf. #15419). L'installation reelle, conforme au depot upstream, est un clonage Git — zero dependance, seul Node.js (>= 16) est requis. Le depot upstream est vivant mais dormant (dernier commit 2026-07-30, documentation seule) : il fonctionne, il n'evolue plus.

### Installation

```bash
# Cloner le depot (emplacement au choix, il servira a chaque demarrage)
git clone https://github.com/ahaostudy/openrouter-proxy.git
```

### Demarrage

```bash
# Lance le proxy sur le port 8899 par defaut
cd openrouter-proxy
node proxy.js
```

Le proxy tourne en arriere-plan et traduit les requetes Claude Code vers le fournisseur. Gardez-le actif tant que vous utilisez Claude Code.

### Lancement automatique (optionnel)

Pour eviter de le lancer manuellement a chaque session :

**Windows** - Ajoutez a votre profil PowerShell (`notepad $PROFILE`), en adaptant le chemin du clone :

```powershell
Start-Process -WindowStyle Hidden -FilePath "node" -ArgumentList "$HOME\openrouter-proxy\proxy.js"
```

**macOS / Linux** - Ajoutez a `~/.zshrc` ou `~/.bashrc` :

```bash
(node ~/openrouter-proxy/proxy.js &>/dev/null &)
```

**Checkpoint :** Verifiez que le proxy tourne :

```bash
curl http://127.0.0.1:8899/api/v1/models
```

Si vous voyez une reponse JSON avec des modeles, le proxy fonctionne.

**Symptome si le proxy ne tourne pas** : chaque appel modele de Claude Code echoue avec une erreur de connexion (`fetch failed` / `connection refused`) vers `http://127.0.0.1:8899`. Si vous aviez active le lancement automatique detache, un redemarrage du poste l'a arrete sans message visible : relancez simplement `node proxy.js` dans le dossier du proxy, puis re-testez le `curl` ci-dessus.

## Étape 1 : Installer Claude Code (3 min)

> **Chemin canonique : l'installation native** (défaut de la documentation officielle Anthropic, Node.js non requis pour cette étape). Guide complet et alternative npm : [INSTALLATION-CLAUDE-CODE.md](./INSTALLATION-CLAUDE-CODE.md).

### Windows

Téléchargez l'installateur depuis [claude.com/code](https://claude.com/code), exécutez le `.exe`, suivez les instructions.

### macOS

```bash
brew install --cask claude-code
```

### Linux / WSL

```bash
curl -fsSL https://claude.ai/install.sh | bash
```

> **Corrige le 2026-10-29 (issue #23276), precise le 2026-10-30.** La commande que ce guide portait jusqu'ici, `curl -fsSL https://install.claude.com | sh`, **ne fonctionne pas** : le domaine `install.claude.com` n'existe pas (`nslookup` → *Non-existent domain*, et `curl: (6) Could not resolve host` depuis un conteneur). Le point d'entree officiel est `https://claude.ai/install.sh`. **L'interpreteur est `bash`, pas `sh`** : le script utilise `[[ … ]]` et `=~` (ligne 9), des extensions bash que `/bin/sh` — `dash` sur Debian/Ubuntu — refuse ; `sh -n` rend `Syntax error: "(" unexpected (expecting "then")`, `bash -n` rend `rc=0` (mesure sur Debian ; le script affiche lui-meme `… | bash` dans son propre message d'erreur sudo). Mesure sur `debian:bookworm-slim` : l'installateur rend `rc=0` **via `bash`** et installe la version **2.1.312** dans `~/.local/bin` (le poste qui a mesure sert la 2.1.311 — l'objet installe et l'objet en service sont deux versions distinctes).

### Vérifier

```bash
claude --version
```

**Checkpoint :** Vous devez voir un numero de version.

> **Sous Linux, `claude --version` peut repondre « command not found » alors que l'installation a reussi.** L'installateur place le binaire dans `~/.local/bin`, qui n'est **pas** dans le `PATH` par defaut. Le script d'installation ne porte pas cet avertissement lui-meme (0 occurrence dans `bootstrap.sh`, 9 704 octets) : c'est le **binaire installe**, qu'il lance en fin de script (`"$binary_path" install`), qui l'affiche — *« Native installation exists but ~/.local/bin is not in your PATH »*. Ajoutez-le une fois pour toutes :
>
> ```bash
> echo 'export PATH="$HOME/.local/bin:$PATH"' >> ~/.bashrc && source ~/.bashrc
> ```
>
> Sans cette ligne, la CLI fonctionne depuis le shell ou l'installation a eu lieu mais disparait dans tout nouveau shell — c'est la cause la plus frequente du « je l'ai installe mais ca ne marche pas ». Sous Colab, deux voies se separent ici (mesure du 2026-11-25) : la voie **npm** installe dans `/tools/node/bin`, deja present dans le `PATH` du runtime — rien a rejouer, et le binaire survit au « Redemarrer la session » ; la voie **native** (`~/.local/bin`) demande en revanche de rejouer le `PATH` a chaque session, parce qu'un `export` pose dans une cellule ne survit pas (cf. Etape 5 bis).

---

## Étape 2 : Obtenir votre clé API OpenRouter (2 min)

**La clé vous est fournie par le formateur.** Elle ressemble a `sk-or-v1-xxxxxxxxxx`.

Si vous voulez votre propre clé :
1. Allez sur [openrouter.ai](https://openrouter.ai/)
2. Créez un compte
3. [Settings > API Keys](https://openrouter.ai/settings/keys) > "Create Key"
4. Copiez la clé (elle ne sera plus affichée après)

**Checkpoint :** Vous avez une clé qui commence par `sk-or-v1-`.

---

## Étape 3 : Configurer les variables d'environnement (5 min)

C'est l'étape la plus importante. Vous devez définir **3 variables obligatoires** + **3 variables de mapping de modèles** (fortement recommandées).

### Ce que vous configurez

| Variable | Valeur | Role |
|----------|--------|------|
| `ANTHROPIC_BASE_URL` | `https://openrouter.ai/api` | Va directement au point d'entree Anthropic d'OpenRouter (Etape 0), au lieu d'Anthropic |
| `ANTHROPIC_AUTH_TOKEN` | `sk-or-v1-VOTRE_CLE` | Votre clé d'authentification OpenRouter |
| `ANTHROPIC_API_KEY` | *(vide)* | Doit être vide pour ne pas conflit avec OpenRouter |
| `ANTHROPIC_DEFAULT_OPUS_MODEL` | `qwen/qwen3.6-plus` | Modèle "opus" = Qwen 3.6 Plus (raisonnement complexe) |
| `ANTHROPIC_DEFAULT_SONNET_MODEL` | `minimax/minimax-m2.7` | Modèle "sonnet" = MiniMax M2.7 (usage quotidien) |
| `ANTHROPIC_DEFAULT_HAIKU_MODEL` | `qwen/qwen3.6-35b-a3b` | Modèle "haiku" = Qwen 3.6 35B-A3B (taches rapides) |

### Pourquoi le mapping des modèles ?

Sans les variables `ANTHROPIC_DEFAULT_*_MODEL`, Claude Code demande par defaut des **modeles Claude natifs** (`claude-sonnet-4-20250514`, etc.). Sur OpenRouter, ces noms-la **peuvent** ne pas exister pour la cle utilisee : le symptome attendu est alors une erreur "Model not found".

> **Ce que depend de la cle, pas d'OpenRouter.** La disponibilite d'un modele est une question de **droits de la cle**, pas de fournisseur : deux cles OpenRouter n'ont pas les memes modeles ouverts. Le message ci-dessus decrit le cas courant, il n'est pas une loi.
>
> **Ce que le catalogue mesure, et ce qu'il ne mesure pas.** `GET /v1/models` rend les **identifiants annonces** — ni la validite de la cle, ni l'autorisation d'appeler un modele : ce catalogue repond **200 meme sans droits d'appel**. Il sert donc a verifier *quels identifiants existent* (et lesquels sont retires), pas a conclure qu'un modele est accessible.
>
> ```bash
> curl -s https://openrouter.ai/api/v1/models -H "Authorization: Bearer $OPENROUTER_API_KEY"
> ```
>
> Pour la **capacite reelle**, la preuve est un **appel mesure et trace**, pas le catalogue. Mesures faites le 2026-10-29 avec la cle du module `GenAI` : `anthropic/claude-haiku-5.5` et `anthropic/claude-sonnet-5.5` repondent HTTP 200 **avec contenu** ; `qwen/qwen3.6-35b-a3b` et `minimax/minimax-m2.7` repondent HTTP 200 mais renvoient un **contenu vide** (a un budget de 16 tokens, un modele qui raisonne peut consommer son budget sans produire de texte : la mesure est un indice, pas un verdict d'indisponibilite). Conclusion retenue : **la table ci-dessous est un choix, pas une obligation** — alignez-la sur ce que votre cle rend reellement **en appel reel**, pas sur ce que le catalogue annonce.

Le mapping dit a Claude Code : "quand on te demande 'sonnet', utilise MiniMax M2.7 sur OpenRouter au lieu de chercher un modele Anthropic". Si votre cle n'ouvre pas MiniMax M2.7, remplacez la valeur par un modele qu'elle a reellement rendu (mesures ci-dessus).

### Méthode recommandée : fichier settings.json

Créez le fichier de configuration machine. C'est la méthode la plus fiable car elle fonctionne dans tous les contextes (terminal, VS Code, scripts).

**Windows** : Créez le fichier `C:\Users\<VOTRE_USER>\.claude\settings.json`

**macOS / Linux** : Créez le fichier `~/.claude/settings.json`

Contenu (remplacez `sk-or-v1-VOTRE_CLE` par votre vraie clé) :

```json
{
  "env": {
    "ANTHROPIC_BASE_URL": "https://openrouter.ai/api",
    "ANTHROPIC_AUTH_TOKEN": "sk-or-v1-VOTRE_CLE",
    "ANTHROPIC_API_KEY": "",
    "ANTHROPIC_DEFAULT_OPUS_MODEL": "qwen/qwen3.6-plus",
    "ANTHROPIC_DEFAULT_SONNET_MODEL": "minimax/minimax-m2.7",
    "ANTHROPIC_DEFAULT_HAIKU_MODEL": "qwen/qwen3.6-35b-a3b"
  }
}
```

### Alternative : variables d'environnement PowerShell (Windows)

Si vous préférez les variables d'environnement, ouvrez votre profil :

```powershell
notepad $PROFILE
```

Ajoutez a la fin :

```powershell
# Configuration OpenRouter pour Claude Code
$env:ANTHROPIC_BASE_URL = "https://openrouter.ai/api"
$env:ANTHROPIC_AUTH_TOKEN = "sk-or-v1-VOTRE_CLE"
$env:ANTHROPIC_API_KEY = ""
$env:ANTHROPIC_DEFAULT_OPUS_MODEL = "qwen/qwen3.6-plus"
$env:ANTHROPIC_DEFAULT_SONNET_MODEL = "minimax/minimax-m2.7"
$env:ANTHROPIC_DEFAULT_HAIKU_MODEL = "qwen/qwen3.6-35b-a3b"
```

Sauvegardez et rechargez :

```powershell
. $PROFILE
```

### Alternative : variables d'environnement macOS/Linux

Éditez `~/.zshrc` (ou `~/.bashrc` si vous utilisez bash) :

```bash
nano ~/.zshrc
```

Ajoutez a la fin :

```bash
# Configuration OpenRouter pour Claude Code
export ANTHROPIC_BASE_URL="https://openrouter.ai/api"
export ANTHROPIC_AUTH_TOKEN="sk-or-v1-VOTRE_CLE"
export ANTHROPIC_API_KEY=""
export ANTHROPIC_DEFAULT_OPUS_MODEL="qwen/qwen3.6-plus"
export ANTHROPIC_DEFAULT_SONNET_MODEL="minimax/minimax-m2.7"
export ANTHROPIC_DEFAULT_HAIKU_MODEL="qwen/qwen3.6-35b-a3b"
```

Rechargez :

```bash
source ~/.zshrc
```

**Checkpoint :** Fermez et rouvrez votre terminal, puis vérifiez :

```bash
# Windows
echo $env:ANTHROPIC_BASE_URL       # doit afficher: https://openrouter.ai/api
echo $env:ANTHROPIC_AUTH_TOKEN      # doit afficher: sk-or-v1-...

# macOS/Linux
echo $ANTHROPIC_BASE_URL            # doit afficher: https://openrouter.ai/api
echo $ANTHROPIC_AUTH_TOKEN          # doit afficher: sk-or-v1-...
```

Si les variables sont vides, le fichier settings.json n'est pas au bon endroit ou le profil n'a pas ete recharge.

---

## Étape 4 : Installer l'extension VS Code (3 min)

1. Ouvrez VS Code
2. `Ctrl+Shift+X` (Windows/Linux) ou `Cmd+Shift+X` (macOS)
3. Recherchez **"Claude Code"**
4. Installez l'extension par **Anthropic**

### Réglage CRITIQUE : "Disable Login Prompt"

Sans ce réglage, VS Code vous demandera de vous connecter avec un compte Anthropic (inutile avec OpenRouter).

1. `Ctrl+,` / `Cmd+,` (Settings)
2. Recherchez **"Claude Code"**
3. Cochez **"Disable Login Prompt"**

**Checkpoint :** L'extension est installee et "Disable Login Prompt" est active.

---

## Étape 5 : Vérifier que tout fonctionne (2 min)

### Test CLI

```bash
claude -p "Reponds juste 'OK' pour confirmer que tu fonctionnes"
```

Vous devez recevoir une réponse du modèle (MiniMax M2.7 par défaut).

### Test des modèles

```bash
# Modele par defaut (sonnet = MiniMax M2.7)
claude -p "Reponds 'Sonnet OK'"

# Modele opus (Qwen 3.6 Plus)
claude --model opus -p "Reponds 'Opus OK'"

# Modele haiku (Qwen 3.6 35B-A3B)
claude --model haiku -p "Reponds 'Haiku OK'"
```

### Test VS Code

1. Cliquez sur l'icone Claude Code dans la barre laterale
2. Tapez : `Bonjour, confirme que tu fonctionnes`
3. Vous devez voir une réponse du modèle

**Checkpoint :** Les 3 modèles répondent en CLI et l'extension VS Code fonctionne.

---

## Étape 5 bis : Depuis Google Colab (le cas qui echouait en TP)

Colab est une **machine Linux ephemere** avec un terminal et un acces Internet. Claude Code y fonctionne, a condition de ne pas suivre les etapes concues pour un poste de travail.

### Ce qui ne marche pas dans Colab

| Geste | Pourquoi il echoue |
|---|---|
| `claude auth login` | Ouvre un **navigateur** et attend un retour par callback. La VM Colab n'en a pas : la commande reste suspendue. |
| Lancer `node proxy.js` | Le proxy ouvert dans une cellule meurt avec elle ; la cellule suivante ne le trouve plus. C'est une des causes plausibles de l'echec du TP, **non etablie** (cf. plus bas). Ce montage est de plus **obsolete pour OpenRouter** depuis l'Etape 0 : la recette ci-dessous ne lance aucun proxy. |
| `brew`, installateur `.exe` | Ce sont des voies macOS / Windows. |
| L'interface plein ecran de la CLI | Elle suppose un TTY : depuis un notebook, le mode utilisable est `claude -p` (non interactif). Un succes de `claude -p` ne dit rien de l'interface interactive. |

### La recette

Deux variantes selon le type de cellule. **Ne melangez pas les deux** : la fence doit contenir du `bash` quand elle contient des commandes shell, et du `python` quand elle contient du Python. Une fence `bash` qui contient `import os` n'est pas du bash — ni pour le lecteur, ni pour un executeur.

**Avant la premiere cellule** : deposez la cle dans les *Secrets* Colab (icone de cle dans le panneau de gauche), sous le nom `OPENROUTER_API_KEY`, et activez l'acces au notebook pour ce secret. La cle n'apparait ainsi dans aucune cellule ni aucune sortie.

**Variante A — cellule Python** (le defaut dans Colab) :

```python
# 1. Installer la CLI (Node est deja present dans Colab)
!npm install -g @anthropic-ai/claude-code

# 2. Verifier
!claude --version

# 3. Authentifier par JETON, jamais par navigateur : la cle est lue dans les Secrets
import os
from google.colab import userdata

try:
    cle = userdata.get("OPENROUTER_API_KEY")
except Exception as e:  # secret absent, ou acces au notebook refuse
    cle = None
    print("Secret indisponible :", type(e).__name__)

if cle:
    os.environ["ANTHROPIC_BASE_URL"]   = "https://openrouter.ai/api"
    os.environ["ANTHROPIC_AUTH_TOKEN"] = cle
    os.environ["ANTHROPIC_MODEL"]      = "anthropic/claude-haiku-5.5"
    print("Cle chargee (non affichee).")
else:
    print("Ajoutez le secret OPENROUTER_API_KEY et activez l'acces au notebook, puis relancez cette cellule.")

# 4. Tester — doit rendre un mot et un code retour 0
!claude -p "Reponds uniquement: OK"
```

Un secret absent se signale par un nom d'erreur, sans jamais afficher la cle : `SecretNotFoundError` est le nom releve dans un runtime reel (voir « La trace Colab sans cle » plus bas).

**Variante B — cellule `%%bash`** : une cellule shell n'a pas acces aux *Secrets* Colab, et la cle ne s'y ecrit pas non plus. Le jeton vient donc de l'etape 3 de la variante A, jouee **avant** dans une cellule Python : `os.environ` est vu par une cellule `%%bash` qui suit (mesure plus bas). Les deux `export` restants **remplacent** les lignes `ANTHROPIC_BASE_URL` et `ANTHROPIC_MODEL` de la variante A, ils ne s'y ajoutent pas :

```bash
# 1. Installer la CLI et verifier
npm install -g @anthropic-ai/claude-code
claude --version

# 2. Le jeton ANTHROPIC_AUTH_TOKEN est deja pose par la cellule Python (Secrets Colab)
export ANTHROPIC_BASE_URL="https://openrouter.ai/api"
export ANTHROPIC_MODEL="anthropic/claude-haiku-5.5"
echo "jeton : ${ANTHROPIC_AUTH_TOKEN:+pose}"   # affiche « pose », jamais la valeur

# 3. Tester, dans la MEME cellule
claude -p "Reponds uniquement: OK"
```

En cellule `%%bash`, les `export` valent **seulement dans la cellule qui les porte**. Un `!export ...` lance dans une cellule Jupyter ouvre un **sous-shell** : la variable meurt avec lui et la cellule suivante ne la voit pas. C'est une source d'echec silencieuse classique en Colab, et elle ressemble au symptome de jeton absent decrit plus bas — d'ou la regle : pour une valeur qui doit survivre d'une cellule a l'autre, passez par `os.environ` (le runtime Python est partage entre cellules) et non par `!export`.

Mesure du 2026-11-25 dans un runtime Colab reel, quatre cas : une valeur posee par `os.environ` est vue par le `!` d'une cellule **suivante** et par une cellule `%%bash` ; un `export` pose par un `!` n'est vu ni par le `!` suivant ni par le `%%bash` ; un `export` pose **dans** un `%%bash` n'est pas vu par le noyau Python (`os.environ` y rend `None`). `os.environ` est donc le **seul** canal qui traverse les cellules dans les deux sens.

> **Ne mettez pas la cle dans le notebook.** Lisez-la depuis les *Secrets* Colab (`google.colab.userdata`) ou une variable d'environnement de session. Un notebook committe avec une cle en clair est un incident de securite (regle `secrets-hygiene`) — le secret est rotation a faire, pas un `revert`.

### Le cycle agentique : un fichier, une modification, des tests

La recette ci-dessus verifie que la CLI **repond**. Ce qu'un TP veut montrer, c'est que la CLI **modifie un fichier** et que les tests **passent apres**. Voici le cycle complet, et sa trace mesuree.

**Ce qui a ete reellement execute, et ou.** Le 2026-10-29, aucun runtime Colab n'etait joignable depuis le poste qui a produit cette section : Colab Enterprise exige un projet GCP + une ADC + la CLI `google-colab`, et le Colab gratuit exige un compte Google — aucune des deux voies n'existait sur ce poste. La trace ci-dessous a donc ete produite dans un **conteneur Linux**, qui est **le meme systeme d'exploitation que Colab**, mais **n'est pas un runtime Colab** : aucune cellule Jupyter, aucun `%%bash`, aucun *Secret* Colab n'y est declenche. Ce qui est mesure, c'est le cycle CLI ; ce qui ne l'est pas, c'est le comportement propre a Colab (cellules, quotas, secrets). **Ne qualifiez pas cette trace de « recette Colab testee »** : elle est une recette *Linux* testee, dont Colab est un cas particulier.

**Depuis, un runtime Colab a ete joint (mesure du 2026-11-25).** Le Colab gratuit a ete ouvert depuis un poste de la flotte, avec un navigateur et un compte Google ; deux passes y ont ete executees **sans aucune cle** (aucun appel facture). Elles couvrent precisement ce que la trace du 2026-10-29 ne pouvait pas mesurer : cellules, `!`, `%%bash`, *Secrets*. Ce qui reste non mesure est le cycle **avec une cle valide** — le fichier corrige et les tests verts apres. Voir la section « La trace Colab sans cle » plus bas.

**Le cycle (a executer dans un shell, pas dans une cellule)**

```bash
# 1. Installer la CLI (URL canonique mesuree)
curl -fsSL https://claude.ai/install.sh -o /tmp/install.sh && bash /tmp/install.sh
export PATH="$HOME/.local/bin:$PATH"

# 2. Un fichier volontairement buggue, et son test
cat > calc.py <<'PY'
def moyenne(xs):
    return sum(xs) / len(xs)
PY
cat > test_calc.py <<'PY'
from calc import moyenne


def test_moyenne_normale():
    assert moyenne([2, 4, 6]) == 4


def test_moyenne_vide():
    assert moyenne([]) == 0
PY

# 3. L'etat initial doit ECHOUER -- sinon le test ne prouve rien
python -m pytest test_calc.py -q

# 4. La CLI corrige le fichier
claude -p "Corrige la fonction moyenne de calc.py : pour une liste vide, elle doit renvoyer 0 au lieu de lever une ZeroDivisionError. Modifie calc.py, ne modifie rien d'autre." \
  --permission-mode acceptEdits --allowedTools "Read,Edit,Write"

# 5. Le test doit PASSER apres
python -m pytest test_calc.py -q
```

**La trace mesuree (2026-10-29, conteneur Linux, aucun secret dans la trace)**

```
claude --version -> 2.1.312 (Claude Code)
pytest AVANT : FAILED test_calc.py::test_moyenne_vide - ZeroDivisionError: division by zero
                1 failed, 1 passed                    (code de sortie 1)
claude -p    : code de sortie 0, le fichier calc.py est modifie
pytest APRES : 2 passed in 0.04s                     (code de sortie 0)
controle secret : OK -- aucune occurrence du jeton dans les artefacts produits
```

Deux details de la trace qui meritent d'etre lus :

- la CLI **n'a pas execute les tests** (elle a repondu que la commande Python lui etait refusee) : le fichier a ete modifie, **la validation reste outside de l'agent** — c'est le harnais qui lance `pytest`. Une trace ou l'agent se valide lui-meme n'est pas une preuve ;
- stderr porte `[claude-code:unrecognized_model] {"model":"anthropic/claude-haiku-5.5"}` : la requete part quand meme et la reponse est correcte (voir plus bas).

### La trace Colab sans cle (2026-11-25)

Deux passes dans un runtime Colab reel, **sans aucune cle** : aucun appel facture, et donc aucun cycle agentique complet. La premiere passe part d'une VM neuve ; la seconde utilise « Execution → Redemarrer la session et tout executer », qui vide la memoire mais garde le disque du runtime. Chaque appel est borne par `subprocess` (voir plus bas) ; la version relevee est celle du runtime a la date de la passe.

| Ce qui est mesure | Resultat |
|---|---|
| Runtime | `Linux-6.6.159+-x86_64-with-glibc2.39`, Python 3.13.18, `root`, `cwd=/content` |
| `npm install -g @anthropic-ai/claude-code` | code retour 0, `added 2 packages in 11s` (11,5 s) |
| Emplacement du binaire | `/tools/node/bin/claude` — `/tools/node/bin` figure deja dans le `PATH` du runtime |
| `claude --version` | `2.1.332 (Claude Code)` ; Node v22.23.4, npm 10.8.2 |
| Survie au « Redemarrer la session » (passe 2) | binaire toujours present, installation **non rejouee**, `claude --version` repond encore : la CLI survit au redemarrage de session, pas a la suppression du runtime |
| Heritage d'environnement | `os.environ` traverse les cellules (`!` et `%%bash`) ; un `export` de `!` ou de `%%bash` ne remonte pas (cf. plus haut) |
| `userdata.get` sur un secret non defini | `google.colab.userdata.SecretNotFoundError: Secret TRACE_SECRET_ABSENT does not exist.` |
| `claude -p` **sans jeton** (deux passes) | `rc=1`, `Not logged in · Please run /login`, 1,6 s puis 2,2 s |
| idem avec `ANTHROPIC_BASE_URL` seul | `rc=1`, meme message, 0,9 s puis 1,4 s |
| idem avec un jeton **factice** | **aucune sortie**, pas de retour dans le budget de 75 s : appel borne et tue |
| `claude -p` sur un projet jetable, sans jeton | `rc=1`, meme message, 1,0 s puis 1,6 s ; `calc.py` **inchange** (empreinte sha256 identique avant/apres) et les tests echouent toujours |

Deux consequences pour le TP :

- **Un jeton absent ne fait pas pendre la cellule sur la CLI 2.1.332 : il le dit.** La CLI rend la main en moins de trois secondes avec `Not logged in · Please run /login`. Le symptome muet est ailleurs : c'est un jeton **present mais refuse** qui n'ecrit rien et ne rend pas la main (mesure : 75 s sans sortie). Un jeton expire ressemble donc a un gel ; un jeton absent ressemble a un message clair. Relevez `claude --version` avec le symptome — le comportement depend de la version.
- **Bornez chaque appel.** Une cellule qui attend n'est pas un test qui travaille. Le runner ci-dessous est le miroir de [`notebooks/helpers/claude_cli.py`](../notebooks/helpers/claude_cli.py) (`_run_with_timeout`) : il rend un compte rendu au lieu de laisser la cellule pendre.

```python
import os, subprocess, time

def run_borne(cmd, budget_s=60, env=None, cwd=None):
    """Rend un compte rendu ; ne leve jamais, ne pend jamais au-dela du budget."""
    t0 = time.time()
    ap = {"cmd": cmd, "budget_s": budget_s}
    try:
        r = subprocess.run(cmd, shell=isinstance(cmd, str), capture_output=True, text=True,
                           timeout=budget_s, env=env, cwd=cwd)
        ap.update(rc=r.returncode, stdout=r.stdout.strip()[-400:], stderr=r.stderr.strip()[-400:])
    except subprocess.TimeoutExpired:
        ap.update(rc="TIMEOUT", stdout="", stderr="")
    except Exception as e:
        ap.update(rc="EXC:" + type(e).__name__)
    ap["duree_s"] = round(time.time() - t0, 1)
    return ap


def env_sans_cle():
    """Environnement prive des jetons herites de la session."""
    prefixes = ("ANTHROPIC", "OPENAI", "CLAUDE")
    return {k: v for k, v in os.environ.items() if not k.startswith(prefixes)}


print(run_borne(["claude", "-p", "Reponds uniquement: OK"], budget_s=45, env=env_sans_cle()))
```

> **La cle se lit dans les *Secrets* Colab, jamais en clair.** Le parcours existe deja dans la serie GenAI : `MyIA.AI.Notebooks/GenAI/shared/helpers/genai_helpers.py` porte la lecture d'un secret (`SecretNotFoundError` avalee, `None` rendu) et le message d'aide a afficher quand la cle manque. Ce guide y renvoie plutot que de le recopier.

Si vous voulez que l'agent lance lui-meme les tests, ajoutez `Bash` a `--allowedTools` — mais **la verification independante reste due** : relancez les tests hors de l'agent. Un agent qui se valide lui-meme n'est pas une preuve.

### Le cycle agentique mesure (2026-11-28)

Une troisieme passe, dans un runtime Colab reel, qui va plus loin que les deux
precedentes : elle **execute** un cycle agentique complet — la CLI appelle une
API HTTP, recoit une demande d'outil, l'execute reellement, puis termine sur une
reponse finale.

**Ce qui est mesure**

| Ce qui est mesure | Resultat |
|---|---|
| Runtime | `Linux-6.6.159+-x86_64-with-glibc2.39`, Python 3.13.18, Node v22.23.4, `cwd=/content` |
| CLI | deja presente dans le runtime : `/tools/node/bin/claude`, `claude --version` -> `2.1.332 (Claude Code)` (l'installation elle-meme reste la mesure du 2026-11-25) |
| Appels a l'API | **3 requetes `POST /v1/messages`**, `model` = `claude-opus-5-5`, 12 outils proposes par la CLI (`Write`, `Bash`, `Read`, `Edit`, `Agent`, …) |
| Tours d'outils | 2 tours reels : ecriture du fichier, puis lecture par une commande |
| Resultat du cycle | `num_turns: 3`, `is_error: false`, `terminal_reason: "completed"`, `permission_denials: []`, `subtype: "success"` |
| Effet reel | `hello.py` **present sur disque**, contenu `print('bonjour')` |
| Reponse finale | « C'est fait : le fichier a ete ecrit puis relis. » |

**Le modele distant etait un serveur local.** Pour que la mesure porte sur la
*plomberie* (installation, appel HTTP, boucle d'outils, execution reelle, fin de
cycle) sans dependre d'une cle, le serveur local imite l'API Messages d'Anthropic
(SSE). Aucune cle de la flotte n'est utilisee, **aucun appel facture n'est emis**,
aucune cle de module n'est requise, aucun secret n'est lu ni affiche. Ce que cette
mesure **n'etablit pas** : la qualite de la reponse d'un modele distant reel — c'est
exactement ce que couvre la **cle de module** du TP, le seul geste que la procedure
laisse a l'etudiant.

**Colab tourne en root : `--dangerously-skip-permissions` y est refuse.** La CLI
sort en erreur :

```
--dangerously-skip-permissions cannot be used with root/sudo privileges for security reasons
```

Le jeu de drapeaux qui fonctionne sous Colab est `--allowedTools Write Bash Read` :
il pre-approuve les outils demandes **sans** ce drapeau. C'est la variante mesuree
retenue ci-dessus ; `--permission-mode acceptEdits --allowedTools "Bash,Write,Read"`
est le repli.

> **A adapter en TP.** Le runtime Colab execute en **root** : n'utilisez pas
> `--dangerously-skip-permissions`, il echoue. Preferez `--allowedTools Write Bash Read`.
> Et rappelez que la validation **reste hors de l'agent** : apres le cycle, relancez
> vous-meme les tests.

Un **prevol executable** des trois parcours existe dans le depot :
`MyIA.AI.Notebooks/GenAI/shared/helpers/colab_preflight.py` (tests :
`MyIA.AI.Notebooks/GenAI/shared/helpers/tests/test_colab_preflight.py`). Il verifie
install, versions, GPU et cles en un seul appel, sans dependre d'une cle.

### Les deux modes d'echec, mesures

Les deux produisent un **symptome muet**, et c'est ce qui rend le diagnostic difficile en TP :

| Cause | Ce qu'on observe | Mesure |
|---|---|---|
| `ANTHROPIC_BASE_URL` pose **sans jeton** (mesure du 2026-10-29 ; la version de la CLI n'a pas ete relevee dans cette ligne) | La commande peut **ne pas rendre la main** et **n'afficher aucune erreur** | `claude -p` sans `ANTHROPIC_AUTH_TOKEN` : `rc=124` (arrete au bout de 60 s), stdout vide, une seule ligne sur stderr |
| Jeton **present mais refuse**, CLI 2.1.332 (mesure du 2026-11-25, Colab) | Meme silence : un jeton expire ou revoque est indiscernable d'un gel | `claude -p` avec un jeton factice : aucune sortie, pas de retour dans le budget de 75 s, appel borne et tue |
| Jeton **absent**, CLI 2.1.332 (mesure du 2026-11-25, Colab) | Message explicite en moins de trois secondes — ce cas n'est plus muet | `rc=1`, `Not logged in · Please run /login`, 1,6 s puis 2,2 s selon la passe |
| Ancien montage par proxy, proxy arrete | `fetch failed` / `connection refused` vers `127.0.0.1:8899` | erreur de connexion explicite, donc plus facile a diagnostiquer |

Le piege est le **silence** : **une cellule qui tourne indefiniment n'est pas une cellule lente — c'est un symptome, pas un diagnostic.** Sur la CLI 2.1.332, ce silence designe un jeton **present mais refuse** ; l'absence de jeton, elle, est bruyante et se verifie en trois secondes. Le partage entre les deux depend de la version de la CLI : la mesure du 2026-10-29 voyait le jeton absent se taire, celle du 2026-11-25 le voit parler. Relevez `claude --version` avec le symptome. Et un delai d'attente, quel qu'il soit, ne **prouve** rien : un reseau lent, un `ANTHROPIC_MODEL` invalide, un endpoint injoignable ou un runtime Colab sature produisent le meme silence.

> **Ce qu'un timeout permet de dire, et ce qu'il ne permet pas.** Il permet de dire : « l'appel n'a pas rendu dans le budget imparti ». Il ne permet **pas** de dire : « le jeton est absent ». La mesure qui separe les deux est l'**appel direct a l'API du fournisseur avec la meme cle** : il repond 401 si la cle est refusee (refus observe en environ une seconde lors de la mesure du 2026-10-29 -- un temoin de rejet immediat, pas une garantie de delai fournisseur). Le catalogue `/v1/models`, lui, **ne separe rien** — il repond 200 meme sans droits d'appel, et ne dit donc rien de la validite du jeton. Un `claude -p` qui expire ne fait **pas** cette separation.

Si un `claude -p` ne rend rien au bout d'une minute dans Colab, deux verifications, dans cet ordre : **le jeton est-il present** (`echo ${ANTHROPIC_AUTH_TOKEN:+pose}` — gratuit et immediat ; s'il est absent, la CLI 2.1.332 le dirait en trois secondes, donc un silence exclut deja ce cas), puis **est-il valide** — c'est l'appel direct a l'API du fournisseur avec la meme cle qui le dit (401 si refusee). Ne concluez pas sur le timeout seul.

**Ce que cette mesure n'etablit pas** : laquelle de ces causes a fait echouer le TP etudiant d'origine. Le ticket d'origine le dit explicitement (« cause exacte a reproduire, non etablie »), et je ne tranche pas a sa place — les deux modes sont reproductibles, aucun temoignage ne les departage.

### Les lignes `unrecognized_model`

Claude Code affiche sur sa sortie d'erreur des lignes de la forme :

```
[claude-code:unrecognized_model] {"model":"anthropic/claude-haiku-5.5","query_source":"sdk"}
```

Elles signalent que le nom du modele n'appartient pas au registre interne de Claude Code. **La requete part quand meme et la reponse est correcte** (`rc=0`) — c'est du bruit, pas une panne. Ne les confondez pas avec l'absence de jeton ci-dessus, qui elle ne produit aucune reponse.

### Modeles disponibles

Verifie le 2026-10-29 aupres de `https://openrouter.ai/api/v1/models` : les modeles Anthropic courants y sont, sous la forme `anthropic/claude-haiku-5.5`, `anthropic/claude-sonnet-5.5`, `anthropic/claude-opus-5.5` (contexte annonce 1 000 000). Les identifiants plus anciens sont retires : `anthropic/claude-sonnet-4` repond desormais « retired on June 15, 2026 ». Epinglez un identifiant, et re-verifiez-le si une session se met a echouer sans raison apparente.

---

## Étape 6 : Premiers pas dans un projet (optionnel)

Ouvrez un dossier de projet dans votre terminal :

```bash
cd /chemin/vers/votre/projet
claude
```

Puis tapez :

```
/init
```

Claude Code va analyser votre projet et créer un fichier `CLAUDE.md` avec le contexte du projet. Ce fichier aide Claude a comprendre votre codebase.

---

## Les 3 modèles et quand les utiliser

| Alias | Modèle | Quand l'utiliser |
|-------|--------|-----------------|
| **sonnet** (défaut) | MiniMax M2.7 | Développement quotidien, debug, questions |
| **opus** | Qwen 3.6 Plus | Refactoring complexe, architecture, documentation |
| **haiku** | Qwen 3.6 35B-A3B | Questions rapides, exploration, prototypage |

Pour changer de modèle dans une session :

```bash
claude --model opus    # utilise Qwen 3.6 Plus
claude --model sonnet  # utilise MiniMax M2.7 (defaut)
claude --model haiku   # utilise Qwen 3.6 35B-A3B
```

---

## Problèmes fréquents

### "Authentication failed"

```
Verifiez que ANTHROPIC_AUTH_TOKEN est definie :
  Windows : echo $env:ANTHROPIC_AUTH_TOKEN
  macOS   : echo $ANTHROPIC_AUTH_TOKEN

Si vide : le fichier settings.json est mal place ou le profil n'est pas recharge.
```

### "Model not found"

```
Verifiez que les variables ANTHROPIC_DEFAULT_*_MODEL sont definies.
Sans elles, Claude Code cherche les modeles Anthropic natifs (inexistants sur OpenRouter).
```

### L'extension VS Code demande une connexion Anthropic

```
Activez "Disable Login Prompt" dans les parametres VS Code.
Voir Etape 4.
```

### "Rate limit exceeded"

```
Attendez quelques secondes et reessayez.
Verifiez vos credits sur openrouter.ai/activity
```

### Les variables d'environnement sont vides dans VS Code

```
VS Code ne lit pas toujours les variables du shell.
Preferez le fichier settings.json (Methode recommandee, Etape 3).
Sinon, redemarrez VS Code COMPLETEMENT (pas juste recharger la fenetre).
```

---

## Pour aller plus loin

- **Guide complet** : [INSTALLATION-CLAUDE-CODE.md](./INSTALLATION-CLAUDE-CODE.md) (installation avancée, MCP, configuration détaillée)
- **Aide-memoire** : [CHEAT-SHEET.md](./CHEAT-SHEET.md)
- **Concepts avancés** : [CONCEPTS-AVANCES.md](./CONCEPTS-AVANCES.md) (Skills, Subagents, Hooks)
- **Introduction** : [INTRO-CLAUDE-CODE.md](./INTRO-CLAUDE-CODE.md)
