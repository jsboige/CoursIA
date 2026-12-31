# Nouveautés Open WebUI v0.12 à v0.14 (décembre 2026)

[← Retour Playwright-OWUI](./README.md)

> **Pour qui ?** Étudiants qui suivent la série Playwright-OWUI sur une
> instance du cours. Les sept instances y sont passées de **v0.11.0** à
> **v0.14.3** en huit montées, du 2026-09-01 au 2026-12-23. Ce document dit ce
> que chaque montée a changé, ce qu'une recette en navigateur en a vu, et ce
> que la suite de cette série doit en attendre quand elle sera rejouée sur une
> version récente.

## D'où viennent les faits de cette note

Trois sources, que le texte distingue à chaque fois.

- **Mesuré sur les instances du cours** : date de chaque déploiement, version
  servie, tête de schéma de la base, journaux, et une sonde après chaque
  montée.
- **Mesuré par une suite sœur** : le dépôt d'exploitation de la flotte, un fork
  d'Open WebUI, porte sa propre suite Playwright. Elle reprend les motifs de
  cette série — sélecteurs partagés, session sauvegardée une fois, attente
  d'une réponse en flux — et elle a été rejouée et corrigée à chaque montée où
  elle a rougi. Ses corrections sont datées et signées par leur commit.
- **Notes de version officielles** : les fonctions nouvelles, chaque fois
  qu'aucun test ne les a exercées.

**Ce que cette note n'est pas.** Le dernier relevé de campagne consigné dans la
série date de la v0.11.0 ([campagne #9854](WHATS-NEW-v0.11.md)), et la lane qui
exploite la flotte n'a pas rejoué les modules depuis. À leur sujet, ce qui suit
est une attente fondée sur une mesure voisine, pas un relevé. La campagne sur
la version courante reste à faire ; sa fin la nomme.

## Comment une montée de version se déroule

Une montée de la flotte suit toujours les cinq mêmes temps. Les connaître aide
à lire un rouge : ils disent à quel moment la mesure a été prise.

1. **Sauvegarde fraîche** de la base de chaque instance, juste avant.
2. **Lecture de l'écart** entre les deux versions : variables d'environnement
   supprimées ou renommées, migrations de schéma, avis de sécurité.
3. **Pilote** : une seule instance monte en premier, et tout y est vérifié —
   santé, version servie, tête de schéma, journaux, une conversation réelle,
   les clients qui restent connectés.
4. **Déploiement** des autres instances, l'une après l'autre, jamais pendant
   une fenêtre de maintenance du moteur de langage.
5. **Retour arrière prêt** : restauration de la sauvegarde si le schéma a
   migré, retour à l'image précédente dans le cas contraire.

Deux lectures disent l'état réel d'une instance sans passer par son interface :
le champ `version` de la route `/api/config`, et la table `alembic_version` de
sa base, qui porte la tête de schéma appliquée.

## Les huit montées en un tableau

| Version | Déployée | Migrations | Ce qu'une recette en a vu |
| --- | --- | --- | --- |
| v0.11.3 | 2026-09-01 | 3 | Rien de mesuré dans l'interface. |
| v0.11.4 | 2026-10-06 | 0 | Rien de mesuré dans l'interface. |
| v0.12.5 | 2026-10-29 | 8 | Les entrées de menus changent de rôle accessible ; la page ne revient plus à l'état `networkidle`. |
| v0.13.2 | 2026-11-08 | 6 | Rien de mesuré dans l'interface. |
| v0.13.4 | 2026-12-04 | 0 | Rien de mesuré dans l'interface. |
| v0.13.5 | 2026-12-06 | 4 | Des clés de réglage des terminaux sont renommées ; l'historique des conversations change de table ; un scénario rouge par l'instrument. |
| v0.14.0 | 2026-12-16 | 9 | Rien de mesuré dans l'interface. D'après les notes de version, une clé d'API ne se relit plus après sa création. |
| v0.14.3 | 2026-12-23 | 6 | La connexion du navigateur se fait en deux temps ; le jeton d'accès vit un quart d'heure ; les jetons d'avant la montée sont refusés. |

Les dates de la colonne « Déployée » sont des dates locales du lieu
d'exploitation. La colonne « Migrations » compte les révisions de schéma
appliquées par la montée. Dès qu'elle est non nulle, revenir à l'image
précédente ne suffit plus : l'ancienne version ne connaît pas le nouveau
schéma, et le retour arrière passe par la restauration de la sauvegarde.

## Ce qui casse — et comment la recette l'a vu

### 1. À chaque montée — la fenêtre des nouveautés revient pour les administrateurs

Mesuré une première fois le 2026-07-02, sous la v0.10.2, par la suite sœur :
treize tests en rouge sur seize à sa première exécution contre une seconde
instance, une seule cause. La première instance était épargnée : son
administrateur avait fermé la fenêtre à la main pendant la validation de la
montée.

Lu dans le code des versions v0.10.2, v0.12.5 et v0.14.3 : la fenêtre ne se
montre qu'à un compte administrateur dont la version enregistrée diffère de la
version servie ; une suite qui se connecte avec un compte d'étudiant ne la voit
pas. Mesuré en juillet : elle intercepte chaque événement de pointeur, et la
touche Échap ne la masque que pour le chargement en cours — elle revient à la
page suivante. Fermer la fenêtre par son bouton enregistre la version vue.

Le remède est venu en deux temps. En juillet, cliquer sur le bouton de
fermeture dans la préparation. Le 2026-10-29, à l'occasion de la montée en
v0.12.5 : enregistrer la version comme vue par l'API avant même d'ouvrir le
navigateur, par l'appel que l'application fait elle-même quand on ferme la
fenêtre.

```typescript
// Dans le projet de préparation, avant page.goto('/auth').
// token : celui que POST /api/v1/auths/signin rend à un client d'API.
const config = await request.get(`${baseURL}/api/config`);
const { version } = await config.json();
await request.post(`${baseURL}/api/v1/users/user/settings/update`, {
  headers: { Authorization: `Bearer ${token}` },
  data: { ui: { version } },
});
```

Le bouton de fermeture reste en secours, et une fenêtre encore visible après
cela fait échouer la préparation, avec la raison. Mieux vaut une préparation
rouge qui dit pourquoi qu'une suite rouge sans cause. Dans cette série, la
fonction `dismissModals()` de `helpers/chat.ts` soigne le symptôme à chaque
chargement de page ; pour un compte administrateur, l'enregistrement par l'API
l'évite.

### 2. v0.12.5 — les entrées de menus ne sont plus des boutons

Mesuré le 2026-10-29 : les menus de la zone de saisie et le menu du compte
passent à la sémantique de menu ARIA. Une entrée qui se rendait en `<button>`
se rend en `<menuitem>`, et une ligne à cocher — les lignes d'outils — en
`<menuitemcheckbox>`, avec `aria-checked` à la place d'aria-pressed`. Les
fonctions sont intactes : seul le rôle accessible change.

Conséquence : un sélecteur lié à un seul rôle cesse de correspondre, sans
erreur explicite. C'est ainsi qu'une montée de version transforme une suite en
rouge sans défaut de produit derrière. Le remède mesuré tient dans un
localiseur qui accepte l'ancien et le nouveau rôle, de sorte que la même suite
tourne sur les deux versions sans branchement.

```typescript
// Une entrée de menu, quel que soit le rôle que la version lui donne
// (page et name : la page, et le nom accessible de l'entrée)
page
  .getByRole('menuitem', { name })
  .or(page.getByRole('menuitemcheckbox', { name }))
  .or(page.getByRole('button', { name }))
  .first();
```

Un second piège est tombé le même jour, mesuré sur une instance en français :
le bouton qui ouvre les outils porte un nom accessible traduit (« Outils
disponibles »), et un sélecteur écrit avec le libellé anglais ne correspond
plus, alors que l'outil est bien activé. Comme le bouton n'apparaît que
lorsqu'un outil est sélectionné, deux causes très différentes — aucun outil
activé, un libellé traduit — se cachent derrière le même rouge. Le remède
mesuré : un sélecteur qui accepte les deux libellés.

### 3. v0.12.5 — la page ne revient plus à l'état `networkidle`

Mesuré le même jour : la préparation d'authentification de la suite sœur
tournait au rouge sur une page pourtant rendue, zone de saisie visible. En
cause, une attente que porte aussi le projet de préparation de cette série
(`fixtures/auth.setup.ts`).

```typescript
await page.waitForLoadState('networkidle', { timeout: 15_000 });
```

Depuis la v0.12.5, des connexions restent ouvertes — serveurs d'outils MCP,
recherche d'outils — et le réseau ne se stabilise plus : l'attente atteint son
délai et lève une erreur. `networkidle` n'est donc plus un signal de
disponibilité fiable. Le remède mesuré : laisser cette attente au mieux
(`.catch(() => {})`) et attendre un signal vrai, la zone de saisie visible et
utilisable. Sur la version courante, c'est le premier point à contrôler de la
série : le rouge est attendu, il n'a pas encore été relevé.

### 4. v0.13.5 — un scénario rouge par l'instrument, pas par l'application

Mesuré le 2026-12-06, jour de la montée. Le scénario du terminal était rouge
pour deux raisons qui ne relevaient pas du produit : un budget de deux minutes
face à des tours de moteur de quarante à quatre-vingts secondes, et une aide de
test qui lisait le texte du widget d'exécution comme la réponse du modèle.
Les trois conversations s'étaient bien terminées côté serveur, après la
fermeture du navigateur. Le même jour, un parcours en vrai navigateur
exécutait trois commandes avec leur sortie exacte.

Une leçon plus large est tombée ce jour-là : **une sonde d'API ne peut pas
exercer un outil**. Sans conversation enregistrée, le serveur renvoie les
appels d'outil du modèle sans les exécuter ; avec une conversation enregistrée,
un appel qui demande une approbation reste en attente. La preuve d'un outil,
c'est le parcours en navigateur, puis la relecture de la conversation par
l'API (`GET /api/v1/chats/{id}`).

### 5. v0.14.0 — une clé d'API ne se relit pas

D'après les notes de version, et non exercé par nos tests : après création,
une clé d'API n'est plus affichée qu'une fois ; seules ses quatre dernières
lettres restent visibles, et la base en conserve une empreinte — le nom de la
migration le dit, `hash_api_keys`. Les notes annoncent que les clés créées
avant la montée continuent de fonctionner ; nous ne l'avons pas mesuré. Un test
qui crée une clé, la range, puis espère la relire plus tard dans les réglages
du compte doit désormais la conserver dès la réponse de création.

### 6. v0.14.3 — la connexion du navigateur se fait en deux temps

Lu dans le code de la version déployée, et mesuré le 2026-12-23 avec un
navigateur réel. Sur une instance servie en HTTPS, quand la liaison de session
est active — c'est le réglage par défaut —, la réponse à
`POST /api/v1/auths/signin` ne contient plus de jeton pour un navigateur. Elle
pose un cookie de renouvellement de deux minutes et, pour une connexion par
mot de passe, un cookie de périphérique d'un an ; elle annonce par l'en-tête
`X-WebUI-Session-Binding: required` qu'un second échange est requis. L'interface appelle alors
`POST /api/v1/auths/sessions/refresh/browser`, reçoit d'abord un statut 428
accompagné d'un défi, le résout dans le navigateur, et obtient enfin le cookie
de session. Un client d'API, lui, reçoit toujours le jeton dans le corps de la
réponse.

**Le piège.** Une sonde maison qui s'authentifie par HTTP et rejoue ses cookies
reçoit 401 sur v0.14.3, là où elle recevait 200 sur v0.14.0. C'est la
conception du nouveau parcours, pas une régression : notre première lecture du
pilote l'a prise pour une panne. La preuve d'une connexion en navigateur est un
navigateur.

Pour cette série, la préparation d'authentification passe par le formulaire de
l'interface : le second échange devrait donc être fait par la page elle-même, et
la préparation devrait tenir. C'est une attente, pas encore un relevé. Le point
à surveiller est ailleurs : un état de session sauvegardé avant une montée ne
vaut plus après (voir ci-dessous).

### 7. v0.14.3 — le jeton d'accès expire, et les anciens jetons sont refusés

Lu dans le code déployé : le paramètre `ACCESS_TOKEN_MAX_AGE` vaut quinze
minutes par défaut. Mesuré sur des clients qui restent connectés en continu :
une connexion ouverte dont le jeton a expiré est coupée, le serveur la
revérifiant toutes les trente secondes. Et les jetons émis avant la montée sont
refusés par la nouvelle version : tout client qui gardait une session doit se
reconnecter. Ce dernier point a été mesuré sur des clients à jeton ; le parcours
par cookie n'a pas été exercé avec un cookie d'avant montée.

**Le piège.** Ce jour-là, sept clients restés connectés ont passé pour sains :
leur journal portait bien une ligne de jointure au canal, mais sa valeur était
vide — connexion acceptée, session anonyme, aucun canal rejoint. Ils sont
restés muets une vingtaine de minutes, en plein jour, parce que la validation du
pilote avait compté la ligne sans la lire. Une ligne attendue n'est une preuve
que par sa forme.

Pour cette série, deux attentes en découlent. D'abord, l'état sauvegardé par le
projet de préparation (`.auth/owui.json`) doit être produit après la montée,
pas avant. Ensuite, un module d'API qui s'authentifie une fois dans
`beforeAll()` et réutilise son jeton peut essuyer un refus au-delà du temps de
vie du jeton ; il faut alors renouveler le jeton, sans multiplier les connexions
sur une route qui en limite le débit. La durée de vie d'un état de session
sauvegardé dans un navigateur n'a pas été mesurée : c'est un point à relever
pendant la prochaine campagne.

## Un rouge pendant une montée n'est pas toujours la montée

Trois épisodes datés, qui sont trois applications du
[guide de triage](TRIAGE-INFRA-VS-TEST.md).

- **2026-10-29 (v0.12.5).** Pendant le déploiement, la recherche documentaire
  répondait 400 et la dictée 500. Les deux services qui les portent —
  vectorisation et reconnaissance vocale — tournaient sur une autre machine,
  hors de portée de la montée. Ils sont tombés en même temps, pas à cause d'elle.
- **2026-11-08 (v0.13.2).** Un tuteur a répondu en 153,6 secondes au pilote,
  puis en 4,9 secondes à la validation finale, sans changement de version. La
  latence d'un moteur partagé n'est pas un critère de blocage d'une montée ;
  seul un statut 200 avec du contenu en est un.
- **2026-12-04 (v0.13.4).** Le déploiement a été décalé après une fenêtre de
  maintenance du moteur de langage, annoncée par la lane qui l'exploite. La
  sonde de santé du moteur répondait vert tandis que sa génération restait
  froide. Le bon discriminant n'est pas `/health`, c'est une génération qui
  passe.

## Nouveautés à tester en bonus

Toutes issues des notes de version officielles ou des noms des migrations de
schéma, et **aucune exercée par nos tests** : à prendre comme candidats
d'exercices, pas comme acquis.

- **Ligne v0.12** : plusieurs pages dans les Notes ; une recherche dans
  l'espace de travail ; des onglets de session dans les statistiques
  d'administration ; un historique pour les modèles, les outils et les
  fonctions ; des serveurs d'outils qui se rétablissent seuls après une coupure
  quand un cache Redis est configuré.
- **Ligne v0.13** : une boîte de notifications ; des commentaires et des
  réactions sur les bases et les fichiers ; des vues de travail privées par
  compte ; des agents de code proposés dans le sélecteur de modèles ; Tether,
  qui exécute des agents sur le poste de l'utilisateur ; des agents dans les
  automatisations ; des photos de profil.
- **Ligne v0.14** : des équipes, auxquelles on partage un dossier, un modèle ou
  une base ; un calendrier relié en CalDAV ; des tâches dans les dossiers ; des
  automatisations déclenchées par un webhook, à horaire fixe ou avec expiration ;
  l'appel d'outils depuis du code Python ; des mémoires de projet ; des onglets
  de conversation dans les dossiers ; un panneau Git.

## Ce qui est devenu faux dans les pages de la série

Corrigé dans la même contribution que cette note.

- Les pages d'entrée du dossier et de la série de tests présentaient la
  revalidation sur la v0.11.0 comme l'état du jour. Les instances servent
  0.14.3 depuis le 2026-12-23 : cette revalidation est un relevé daté, et la
  question « comment adapter la suite à une autre version » se pose à nouveau.
- La réponse à cette question s'arrêtait à la v0.11 pour les points qui
  cassent. Les points 2, 3, 6 et 7 ci-dessus manquaient.
- La règle « on s'authentifie une fois dans `beforeAll()` et on réutilise le
  jeton » restait vraie sans limite de temps. Elle a désormais une durée.
- Le lien de licence pointait sur la version 0.11.0.
- Le schéma de contrôle d'accès ne connaissait pas les équipes, arrivées en
  v0.14.0.

Les captures du tour montrent encore 0.11.0. C'est dit dans les pages, et cela
reste exact : elles n'ont pas été renouvelées.

## Ce que la prochaine campagne doit regarder en premier

1. **La préparation d'authentification** : sa ligne `networkidle` (point 3), et
   l'état de session qu'elle enregistre.
2. **Les menus d'outils** du module 04 : leurs rôles (point 2).
3. **La session au fil d'une exécution longue** : temps de vie d'un état
   sauvegardé, renouvellement d'un jeton d'API (point 7).
4. **Le panneau d'administration** : depuis la v0.13.5, le réglage des terminaux
   s'appelle « machines » — les clés de configuration `terminal_server.*` sont
   renommées en `machines.*` au chargement. Le libellé affiché n'a pas été
   relevé.
5. **La mémoire du module 06** : la v0.14.0 a ajouté les mémoires de projet.
6. **Les captures du tour**, sur la version courante.

Le relevé à consigner reprend la forme de la campagne précédente : réussites,
échecs et tests ignorés, avec la raison de chaque test ignoré et le temps de
l'exécution.

---

*WHATS-NEW-v0.12-v0.14 — faits mesurés sur les instances du cours (de juillet
au 2026-12-23) et par la suite Playwright du dépôt d'exploitation ;
fonctions nouvelles issues des notes de version officielles. 0 emoji, 0 secret.
Suite de WHATS-NEW-v0.11.*
