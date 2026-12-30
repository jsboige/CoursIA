# Génération reproductible des captures du Tour

[← Tour de la plateforme](../README.md)

[Lire les captures](../assets/README.md) · [Architecture](../architecture.md)

Ce dossier contient le script qui **génère** les captures d'écran du
[tour](../README.md), de façon **reproductible** et **sans fuite de secret**.
Les images produites atterrissent dans [`../assets/`](../assets/).

> **Statut.** Le script cible une **instance réelle** via un **compte
> non-administrateur** (de préférence neuf, sans donnée réelle visible). Tant que
> les variables d'environnement ne sont pas renseignées, il se **met en pause
> automatiquement** (`test.skip`) — il ne s'exécute donc jamais, et n'échoue
> jamais, en intégration continue.

## Pourquoi un script plutôt que des captures à la main ?

- **Reproductibilité** : on régénère toutes les images d'un coup quand
  l'interface change (montée de version, refonte UI).
- **Anti-fuite par construction** : le masquage (`mask` de Playwright) est appliqué
  à *chaque* capture, plutôt que de compter sur un floutage manuel a posteriori.
- **Cohérence** : même fenêtre, même zoom, mêmes conditions partout.

## Comportements à vérifier sur le terrain

Le script fixe la taille de la fenêtre, la langue et les gestes ; **quel panneau a
répondu au geste et ce qu'un lecteur y verra** reste à vérifier avant de
publier.

- Playwright cherche « Nouveau dossier » sur toute la page, clique sur le premier
  bouton qui correspond et enregistre l'image. Le champ s'ouvre dans
  « Fichiers » : vérifiez que l'image n'est pas légendée comme si une
  conversation venait d'être partagée.
- Le script attend le bouton de connexion et **poursuit même si le délai
  expire** : vérifiez que les champs sont visibles.
- Le chat tente de sélectionner un tuteur puis envoie une demande de poème sur
  la mer ; plusieurs clics et attentes tolèrent un échec. Si le tuteur manque,
  vérifiez quel interlocuteur est resté sélectionné.
- Le scénario du dossier ne contrôle **ni la création ni le nettoyage** d'un
  éventuel dossier : vérifiez le compte en fin de séance.
- Une nouvelle session retrouve les données que le compte a laissées sur le
  serveur.

## Principe anti-fuite

1. **Compte non-administrateur**, de préférence **neuf** — la session de capture
   n'a pas les droits d'admin, et un compte neuf ne voit **aucune donnée réelle**
   d'établissement.
2. **Surfaces sans contenu réel uniquement** — on ne capture que la connexion, un
   chat neuf sur invite fictive, et des panneaux de réglages vides. Les surfaces
   qui exposeraient du contenu (listes de modèles/bases internes, canaux) restent
   **schématisées** dans [`../architecture.md`](../architecture.md), pas capturées.
   Le script **applique cette règle par défaut** : les captures à contenu réel
   (sélecteur de modèles, workspace, bases, canaux) sont **sautées** sauf opt-in
   explicite `DEMO_OWUI_CAPTURE_REAL_CONTENT=1` (réservé à une instance à données
   fictives) — la sûreté ne dépend donc pas de la seule relecture a posteriori.
3. **Masquage** (`mask`) des zones sensibles sur chaque image : identité,
   e-mail, et **libellés portant un identifiant de ressource interne** — par
   exemple le contrôle « Open Terminal (…) » du composer, dont le libellé
   contient le nom du workspace terminal de l'instance : on masque le bouton
   **entier** (le texte tronqué vit dans un `<span class="truncate">` de 150 px
   qui, masqué seul, laisse dépasser le libellé selon la vue).
4. **Revue anti-fuite de chaque PNG en PR** avant fusion — relecture humaine des
   images générées.
5. **Aucune URL réelle dans l'image** : Playwright capture le *contenu de la page*,
   pas la barre d'adresse du navigateur.

La fonction `capture` désactive les animations et masque notamment les commandes
du compte, les textes contenant `@` et le bouton du terminal. Inspectez aussi
les notifications, les noms de ressources, les URL et le texte du chat.

En cas d'échec, Playwright peut enregistrer sa propre capture dans
`test-results/`, **en dehors de cette fonction et de ses masques** : gardez ces
fichiers privés et contrôlez les pièces jointes avant tout partage d'un rapport.

## Configuration

Les identifiants et l'URL vivent dans un fichier `.env` **non commité** (le dépôt
ignore `*.env`). Copiez le gabarit et renseignez-le localement :

```bash
cp .env.example .env
# puis éditez .env avec l'URL de l'instance et le compte non-admin de capture
```

Variables attendues (voir [`.env.example`](.env.example)) :

| Variable | Rôle |
|----------|------|
| `DEMO_OWUI_URL` | URL de l'instance ciblée |
| `DEMO_OWUI_EMAIL` | E-mail du compte **non-admin** de capture |
| `DEMO_OWUI_PASSWORD` | Mot de passe de ce compte |
| `DEMO_OWUI_REASONING_MODEL` | *(optionnel)* nom d'un modèle « thinking » pour la capture du raisonnement en direct (v0.10) ; vide → capture sautée |
| `DEMO_OWUI_CAPTURE_REAL_CONTENT` | *(optionnel, défaut off)* `1` pour autoriser les captures de surfaces à **contenu réel** (sélecteur de modèles, workspace, bases, canaux). À réserver à une instance à **données fictives** : par défaut ces surfaces sont **sautées** (`test.skip`) et restent schématisées dans [`../architecture.md`](../architecture.md) |

### Images visées par les options

Deux réglages du [gabarit](.env.example) étendent la visite :

| Option | Images que le script tente alors de produire |
|---|---|
| `DEMO_OWUI_CAPTURE_REAL_CONTENT=1` | `02-selecteur-modele.png`, `03-workspace-modele.png`, `03-base-connaissances.png` et `04-canal.png`. Réservez cette option à une instance entièrement fictive, jusque dans les noms et le contenu des canaux. |
| `DEMO_OWUI_REASONING_MODEL` renseigné | `02-raisonnement-direct.png`. Le scénario cherche le modèle, choisit la première option et demande pourquoi le ciel est bleu. Vérifiez que le bloc attendu est visible. |

Même quand la première option est désactivée, le chat essaie d'ouvrir le
sélecteur pour choisir le tuteur. De plus, certains scénarios facultatifs se
connectent avant de vérifier leur option. Si l'environnement ne convient pas,
étudiez les droits et la recherche documentaire à partir des
[schémas de la plateforme](../architecture.md).

## Exécution

Depuis **ce dossier** (`capture/` est un projet Playwright autonome — le spec
vit hors du `testDir` de la série QA, signe lui-même et résout ici son
instance unique de `@playwright/test`) :

```bash
npm ci          # première fois seulement
npx playwright test
```

Les images sont écrites dans [`../assets/`](../assets/). **Vérifiez chaque image
visuellement** (revue anti-fuite) avant de la commiter.

> **Note sélecteurs.** Les sélecteurs du script sont volontairement robustes
> (rôles ARIA, libellés multilingues) mais devront être **confirmés contre la
> version live** de l'instance — comme pour la série QA, l'interface peut dériver
> d'une version à l'autre.

### Préparation hors connexion à Open WebUI

Munissez-vous d'une version maintenue de Node.js, par exemple la **24**, et de
npm. Depuis `capture/`, installez les [dépendances verrouillées](package-lock.json)
et demandez la liste des scénarios :

```bash
npm ci
npm test -- --list
```

Vous devez retrouver **neuf scénarios**. Pour essayer `npm test` sans contacter
l'instance, assurez-vous d'abord que les trois paramètres de connexion sont
absents de l'environnement du processus et du fichier `.env` — les variables
déjà exportées ont **priorité** sur le fichier. Dès qu'il manque une des trois
valeurs, Playwright indique `9 skipped`. Cette exécution ne renouvelle aucune
image. Une erreur d'installation ou de chargement peut toujours interrompre la
commande.

### Capture sur une instance autorisée

Choisissez un **compte non administrateur**, de préférence neuf, et vérifiez que
seules des données fictives lui sont accessibles. Le script ne contrôle ni ces
droits ni ces données. Vérifiez aussi l'adresse et le certificat de l'instance au
préalable. La [configuration Playwright](playwright.config.ts) **ignore les
erreurs de certificat HTTPS**.

```bash
npx playwright install chromium
test -e .env || cp .env.example .env
```

Renseignez localement `DEMO_OWUI_URL`, `DEMO_OWUI_EMAIL` et
`DEMO_OWUI_PASSWORD`. Gardez `.env` hors du dépôt et des journaux. Partez d'une
copie de travail où les images sont inchangées. Les nouveaux PNG remplacent les
fichiers de même nom.

```bash
npm test
git status --short -- ../assets
```

Le script npm exécute `playwright test`. Vous pouvez aussi le lancer directement
avec `npx playwright test`. Les scénarios passent l'un après l'autre sous
**Chromium**, **en français**, à **1 440 × 900 pixels**, avec une **limite de
deux minutes par test**. Comparez le compte rendu aux
[images du tour](../assets/README.md). Une vue ignorée peut laisser en place une
ancienne capture.

### Références du dossier

- Le [manifeste](../assets/readme/MANIFEST.md) situe les illustrations existantes
  dans la version de l'interface utilisée.
- Le [script de prise de vue](tour-captures.spec.ts) relie chaque geste au nom
  du fichier produit ; le [projet de capture](package.json) fonctionne
  indépendamment des tests de l'interface.
- Le [tour guidé](../README.md) donne la légende et le contexte à vérifier avant
  de remplacer une image.

---

*Capture — Tour de la plateforme. Aucun secret n'est versionné : l'adresse et le compte de capture vivent dans `.env`.*
