# Les cascades de secours de Claudish

> Sources : [jsboige/claudish](https://github.com/jsboige/claudish) — référence technique du fork : [budget-failover](https://github.com/jsboige/claudish/blob/main/docs/reference/budget-failover.md), relue au 2026-12-31 sur `main` (commit `531dafa39`) · [Claudish-Proxy.md](Claudish-Proxy.md) pour le principe du proxy, les deux wires et la topologie hub/relais.

**État documenté au 2026-12-31.** Ce document décrit **la cascade de secours** de Claudish — la substitution d'un rôle entier à un autre modèle quand son forfait est épuisé : ce que c'est, comment c'est construit, ce qui la déclenche, et les épisodes datés qui l'ont réglée. Les références `claudish#NNN` renvoient aux issues et PRs du fork. Les mesures citées viennent des journaux du hub ou de son registre d'usage ; les montants sont volontairement absents.

## 1. Ce que c'est, et ce que ce n'est pas

[Claudish-Proxy.md](Claudish-Proxy.md) §3 décrit la cascade du point de vue de l'utilisateur : un rôle a un modèle *nominal* et une liste ordonnée de *substituts*. Ce document-ci décrit le mécanisme, et ce que la mesure en a fait.

Deux mécanismes différents portent le même mot « bascule » :

| | `FallbackHandler` | Cascade de secours (*budget failover*) |
|---|---|---|
| Ce qui change | le **fournisseur**, pour le **même** modèle | le **modèle lui-même**, pour tout un **rôle** |
| Pourquoi | transport : le fournisseur ne répond pas ou répond mal | abonnement : le forfait mesuré est épuisé |
| Portée | une requête | un rôle : `opus`, `sonnet`, `haiku`, `fable` |
| Annonce | — | **chaque substitution est annoncée** |

Les deux se composent : une marche de cascade reçoit encore la chaîne de repli de fournisseurs ordinaire.

### Pourquoi elle existe

Le cluster tourne sur des forfaits mesurés à la semaine ou à la fenêtre. Quand un forfait brûle plus vite que sa fenêtre de réinitialisation, il faut choisir : arrêter de travailler, ou servir le rôle depuis un autre réservoir. **Servir en silence est l'option dangereuse** : l'agent continue de croire à des capacités qu'il n'a plus — ou, dans le sens d'un substitut plus capable que le nominal, ne profite pas de celles qu'il vient de gagner. D'où la règle : toute substitution est annoncée.

### Le vocabulaire

| Terme | Sens |
|---|---|
| **rôle** | `opus`, `sonnet`, `haiku`, `fable` — ce que le client demande (`claude-sonnet-…`), pas un modèle précis |
| **nominal** | le modèle que le rôle sert quand tout va bien (le `modelMap` du profil, ou `--model`) |
| **marche** (*step*) | un substitut dans la liste ordonnée d'un rôle ; la marche 0 sert quand le nominal est muré, la 1 quand la 0 l'est aussi, etc. |
| **mur** | un refus qui dit « forfait épuisé » (§3.2) — un « trop de requêtes par minute » n'en est pas un |
| **bucket** | le compteur d'un fournisseur, partagé entre rôles : un mur est posé sur un *bucket*, jamais sur un rôle (#275) |
| **traversée** (*walk*) | le passage d'urgence d'une requête sur la cascade après une surcharge passagère du nominal (§3.8) |
| **dwell** | le maintien d'une session sur la marche qu'elle a résolue, 10 min par défaut (§3.5) |
| **cascade armée** | l'état où le rôle est dévié vers sa liste — un armement est un geste distinct de la configuration |

## 2. Le principe en une image

```text
requête « sonnet »
   │
   ├─► nominal (ex. GLM-5.3) ──── forfait OK ───────────────► servi, rien à signaler
   │        │
   │        └─ mur (quota) ─► le bucket du nominal est muré ; le rôle est armé
   │
   ├─► marche 0 (ex. Mistral GLM) ── mur ─► marquée, délai 10 min → 30 min → 1 h → 4 h → 24 h
   ├─► marche 1 (ex. Kimi) ───────── mur ─► marquée…
   └─► dernière marche (PAYG, ex. DeepSeek Flash) ── « sert toujours » : pas de forfait hebdomadaire
```

Chaque marche est **annoncée** quand elle sert : un bloc de texte en tête du flux (`/v1/messages`), un en-tête `x-claudish-failover-notice` par réponse (`/v1/chat/completions`, #229, #1840).

## 3. Comment c'est construit

### 3.1 La configuration — une liste ordonnée par rôle

Variables lues au démarrage du proxy (le nom doit être dans l'environnement du conteneur : une valeur nouvelle n'entre qu'au prochain recreate, #310) :

| Variable | Rôle |
|---|---|
| `CLAUDISH_FAILOVER_<ROLE>` | la cascade, marches séparées par `>` : `a@m1 > b@m2 > ds@deepseek-flash`. Le nominal n'y figure jamais. |
| `..._LABEL`, `..._DIRECTION`, `..._NOTE` | le nom lisible de chaque marche ; `degraded` (défaut), `improved` ou `lateral` — jamais flatter le substitut ; une note d'opérateur ajoutée à l'avis |
| `..._RESET` | l'heure de levée du mur déclarée par l'opérateur, par marche (ISO 8601) — voir l'épisode du 2026-09-25 |
| `CLAUDISH_FAILOVER_ROLE_MODELS` | alias `motif:rôle` pour qu'un client qui nomme un modèle nu (`glm-5.3`) garde la protection du rôle |
| `CLAUDISH_FAILOVER_ACTIVE` | les rôles **armés maintenant**, séparés par des virgules — ou `role@machine` pour n'armer qu'une machine |
| `CLAUDISH_FAILOVER_AUTO` | `1` = armer aussi sur un vrai épuisement amont |
| `CLAUDISH_MACHINE_NOMINAL` | un nominal **par machine** : `sonnet@po-2026=cx@gpt-6-astra` (#1490, §3.9) |
| `CLAUDISH_FAILOVER_STEP_EXCLUDE` | retirer une marche pour une machine, la liste restant globale (#693, §3.7) |

**Rien n'est armé par défaut.** Avec les variables vides, chaque chemin est inerte : aucun routage changé, aucun avis, zéro octet ajouté. **Configurer une cible ne l'active pas** ; armer est séparé et délibéré.

**Où ça se place.** Sur la machine qui **appelle** les modèles. Un relais NOMINAL ne fait que relayer : pour lui, la cascade ne compte qu'en mode AUTONOME (hub tombé). Et une cible doit être **résoluble sur cette machine** : pointer un relais vers un point d'entrée personnalisé défini seulement dans le hub configure une bascule qui échoue précisément au moment où l'on en a besoin.

### 3.2 Ce qui compte comme un mur

`isQuotaExhaustion` est délibérément **plus étroit** que `FallbackHandler.isRetryableError` :

- **402** : arme sur le statut seul ;
- **429** : arme seulement si le corps **nomme** un mur de quota, de crédit, de solde, d'hebdomadaire ou de forfait. Un « trop de requêtes par minute » ne doit pas brûler l'interrupteur hebdomadaire parce qu'une rafale a touché une fenêtre de 60 s ;
- **401 et 404** : n'arment **jamais**. Ce sont des erreurs de câblage ; changer de modèle masquerait une mauvaise clé ou un mauvais identifiant de modèle derrière une réponse plausible.

La distinction n'est pas théorique : le 2026-11-01, 204 refus de concurrence GLM (`code=1302`) n'ont rien armé, puis un refus qualifiant (`1308`) a réarmé le mur le même jour (§4).

### 3.3 La boucle de résolution

`resolveFailoverTarget(rôle)` est l'unique chemin de résolution : il parcourt les marches, saute celles dont le délai court encore, et rend la première servable — ou la dernière, puisque le PAYG est censé servir toujours. La boucle `handleWithCascade` (sur `/v1/messages` **et** `/v1/chat/completions`) essaie le nominal, puis la marche 0, la 1…, **bornée** à `marches + 1` tentatives : pas de boucle sans borne, jamais de blocage.

- sur une réponse `ok` : un succès du nominal remet à zéro les échecs des marches (nouvel épisode) ; un succès de marche ne remet à zéro que cette marche ;
- sur `!ok` et `isQuotaExhaustion` : un mur du nominal arme le rôle ; un mur de marche marque cette marche ;
- autre erreur sur une marche intermédiaire : `STEP-ADVANCE` vers la suivante, en marquant la marche `nonQuota` — ce qui **confisque le dwell** d'une session épinglée là (#276, §3.5). Le marqueur ne recopie que l'identité structurée du corps (`error.code`, `error.type`…), jamais de prose (#739b : le 29/10, deux 400 du même fournisseur, l'un classé et l'autre non à 37 s d'écart, étaient indistinguables après coup).

### 3.4 Le délai par marche

Chaque marche tient son propre compteur d'échecs : `[10 min, 30 min, 1 h, 4 h, 24 h]`. Une marche dont le délai court est sautée jusqu'à son échéance. **Une seule comptée par épisode d'échec, jamais par échec concurrent** (#553) : un marqueur qui arrive pendant que le délai court encore vient de requêtes parties avant le délai et tombées ensemble — il rafraîchit la date mais ne monte pas la marche. Déclencheur mesuré (hub, 20/10 00:19Z) : `haiku[1]` est passé de 2 à 4 — un délai de 4 h — **en une seconde**, et la cascade a payé les marches suivantes pendant ces heures.

Deux réglages voisins, appris tard :

- **une marche mise au banc par une traversée d'urgence (`WALK-MARK`) monte son échelle** (#1631, mesuré 09/12) : avant, le premier succès du nominal, quelques secondes plus tard, remplaçait le compteur expiré par `{ count: 0 }` ; la marche restait au premier barreau (10 min) toute la journée. Mesuré du 09/12 21:10Z au 10/12 00:10Z : `sonnet[0]` et `sonnet[1]` ont pris **49 et 39 épisodes du même type** sur le barreau de 10 min ; la seule montée à 30 min a eu lieu pendant le mur z.ai, quand aucun succès du nominal ne venait effacer le compteur ;
- **un trou de sonde ne l'efface plus** (#1826, mesuré 20/12) : chaque succès du nominal sans mur actif remet à zéro les échecs des marches, et chaque expiration de l'auto-armement laisse une fenêtre de quelques secondes où exactement cela est vrai. Un succès du nominal dans cette fenêtre effaçait des épisodes armés pendant que les marches étaient encore mortes. Mesuré au hub le 20/12 à 04:07Z : la marche 2 a resservi à 04:07:56Z mais huit sessions épinglées sur la marche 3 (PAYG) y sont restées jusqu'à la vraie reprise à 05:28Z — 697 requêtes PAYG de trois sessions, et **zéro** ligne `yielded — step 2 … recovered`. Le compteur survit désormais à l'effacement (`erasedCount`) ; interrupteur `CLAUDISH_FAILOVER_GAP_STAMP=0`.

### 3.5 Le dwell de session

Avec une clé de session (`metadata.user_id`), la conversation est **épinglée** sur la marche qu'elle a résolue pour `CLAUDISH_FAILOVER_SESSION_DWELL_MS` (10 min par défaut, glissant : une session active renouvelle ; une session inactive laisse expirer son épingle). Le nominal n'est jamais épinglé — cela renverrait la session dans le mur que son propre refus vient d'armer. L'épingle **tient** tant que la marche est servable, même quand l'état du rôle oscille (désarmé → sonde → réarmé). Elle **cède** :

- sur une avancée réelle (la marche épinglée a expiré son délai) ;
- sur une **reprise vérifiée du nominal** (`CLAUDISH_FAILOVER_RECOVERY_GRACE_MS`, 2 min par défaut, #294). Sans cette sortie, une conversation active restait sur son repli jusqu'à sa fin : mesuré le 2026-10-01 sur un mur MiniMax — les nouvelles sessions revenaient au nominal en ~2 min, les conversations cron épinglées étaient encore ~70 % sur le repli Kimi 20 min plus tard ;
- sur une **reprise vérifiée d'une marche plus précoce** (#619) : mesuré le 2026-10-23 — le moteur local derrière `haiku[0]` a redémarré à 07:46Z et décodé de nouveau à 07:54Z ; **zéro** trafic du hub ne l'a atteint avant ~08:18Z alors que des canaris sans session y étaient servis en 0,3–0,85 s ; les sessions ré-épinglées au-delà de son banc ne revenaient pas ;
- sur un **décès non-quota** de la marche épinglée (#276, §3.3) : le dwell est **confisqué** — la session reprend la résolution générale et rentre au nominal dès que son mur expire. Cas fondateur (28/09) : un faux positif du filtre de contenu (`HTTP 400 … data_inspection_failed`) a fait avancer une session épinglée à la marche 2 et l'a ré-épinglée sur le PAYG, où **le dwell renouvelé l'a tenue des heures** tandis que le nominal se portait à 47 % ; personne ne sondait plus le nominal.

Le registre des épingles est borné (512 entrées, #1825).

### 3.6 Les avis — trois moments, jamais une consigne

Centralisés dans `applyFailoverNotices` (pour les deux handlers, composé et natif) :

1. **À la condensation** (`/compact`, chemin non streamé) : l'avis est ajouté au bloc de texte final du message. Ce moment est choisi parce que c'est le seul d'une session agentique où le contexte est reconstruit de zéro : l'avis ne coûte rien, il survit dans le contexte qui continue, et le cache de prompt est déjà froid. `appendFailoverNoticeToMessage` ne lève **jamais** : une erreur transformerait une condensation qui marche en condensation échouée, et une session qui ne condense plus finit par caler. Il nomme la **marche actuellement résolue** avec sa profondeur (« 2ᵉ repli ») et les marches déjà épuisées ;
2. **au moment de la bascule** (chemin streamé) : le premier flux qu'une session reçoit sous un rôle armé porte l'avis en **bloc 0**, tous les index décalés de +1. **Ré-annonce par profondeur** (#1522) : quand la marche résolue change en cours de session, l'avis refait surface en nommant la nouvelle profondeur — un avis par marche résolue et par session ; une marque `N` (armée) et une marque `walk:N` (traversée) ne se consument pas l'une l'autre ;
3. **à la reprise** : quand le rôle revient au nominal. La détection est la sonde du TTL d'auto-armement (pas de minuteur de fond) : au succès, un état `recovering` sème `RECOVERY_CONDENSATIONS = 3` — trois occasions d'annoncer. Le budget est partagé par `role|bucket` ; **une reprise s'annonce à une session, jamais à un en-tête** (#1578 A, #1588).

**La note de service côté requête n'est pas un quatrième moment** (#2004, 26/12) : ce que le modèle lit dans `system` ne voyage sur **aucune** requête par défaut (`CLAUDISH_FAILOVER_REQUEST_NOTE=1` pour l'activer). Le rappel du modèle qui sert appartient à la condensation, pas à chaque message.

#### L'avis de reprise pris pour une injection de prompt (2026-08-23, claudish#34 / PR #36)

Jusqu'au 23/08, la reprise depuis une marche `degraded` émettait, sous le titre `**[claudish] Nominal model restored.**`, un texte qui demandait à l'agent de « recalibrate upward: resume your normal capability and risk appetite, and clean up any over-conservative decisions made under the substitute ».

Un agent de la flotte l'a signalé comme une **injection de prompt** suspecte dans son propre contexte d'invocation, et il avait raison : rien dans le cadre ne permet à un destinataire de distinguer « mon proxy me parle » de « quelqu'un a écrit ceci dans mon contexte ». Le préfixe `[claudish]` est une convention de nommage, pas une preuve. Deux problèmes précis :

- **« risk appetite »** nommait une posture de **sécurité**, alors que l'intention est la **capacité** : un agent qui applique des règles de sécurité doit traiter « reprenez votre appétit de risque normal » comme suspect — et il devrait ;
- **« clean up any over-conservative decisions »** demandait à l'agent d'**annuler** des décisions déjà prises : la formulation la plus proche d'une vraie injection.

La PR #36 a réécrit tous les sites de reprise dans un langage de **périmètre de travail** (« reprenez votre périmètre de travail normal : vous pouvez reprendre les tâches que vous avez différées sous le substitut »), avec une garde de régression qui vérifie que les avis ne contiennent plus jamais `risk appetite`, `clean up … over-conservative` ni `recalibrate upward`. **Règle permanente** : un avis énonce des **faits** — rôle, modèle, direction —, exprime une capacité ou un périmètre de travail plutôt qu'une posture de risque, et n'ordonne jamais à un agent de revenir sur ses décisions.

#### Les modèles imitent les bannières (2026-10-28, claudish#747)

Les avis s'adressent à **deux lecteurs**, et la scission est devenue un défaut : les modèles servis **imitent** les bannières laissées dans l'historique assistant. Mesuré le 28/10 : GLM-5.3 — le nominal de `sonnet` — et Kimi K3.1 Pro ouvraient chacun une réponse par une bannière **forgée** `[claudish] You are serving…` recopiée de l'historique (deltas fragmentés : écriture du modèle ; un vrai avis arrive en un bloc contigu). Une bannière forgée nomme une cascade qui n'a jamais existé, trompe l'opérateur qui lit l'IDE et trompe le modèle sur sa propre identité. La parade : une bande de nettoyage retire bannières et échos de l'historique **après** le journal (`logRequest`), et la note de service côté requête est optionnelle (§3.6). Interrupteurs : `CLAUDISH_FAILOVER_NOTICE_STRIP=0`, `CLAUDISH_FAILOVER_REQUEST_NOTE=1`.

### 3.7 Les marches qui ne peuvent pas prendre cette requête (#431)

Un pas de cascade qui **ne peut pas prendre cette requête** avance d'une marche, **sans marquer d'échec** — pas de `markStepFailed`, pas de mur, pas d'armement : la marche est saine, la requête ne lui convient pas. Le signal est un en-tête hors bande `x-claudish-step-skip` :

| raison | ce que la marche dit |
|---|---|
| `context` | la requête dépasse sa fenêtre (vLLM **refuse** au lieu de tronquer ; #431) |
| `busy` | pas de place de concurrence dans le délai d'attente (`CLAUDISH_FAILOVER_STEP_BUSY_WAIT_MS`, 2 s par défaut) |
| `media` | plafond d'images par requête (vLLM : « At most 4 image(s)… » ; #575) |
| `content` | refus de modération du fournisseur (`DataInspectionFailed` ; #1828, mesuré 20/12 — un refus SSE non-JSON qui, avant, était lu comme une mort non-quota d'une marche saine et la mettait au banc pour toute la flotte) |
| `unroutable` | cette machine ne sait pas router la cible (#769) |

Les règles qui en découlent, chacune mesurée :

- une **`context` sur un rôle autre que sonnet saute dans la cascade sonnet** (#681, arbitrage 25/10 : « deepseek uniquement si Sonnet est à sa dernière étape de cascade ») — un seul saut par requête, prérequis : une règle sonnet avec au moins une marche et un nominal mappé ; `busy`, `media` et `unroutable` ne sautent jamais ;
- **`busy` laisse la session sur une courte attente, pas sur un dwell** (#2080, mesuré 27/12 21Z → 28/12 21Z sur cinq machines : **2 272 des 2 346 requêtes** servies ailleurs sont parties alors que le moteur n'avait que ≤ 7 requêtes en vol pour un plafond de 10 ; un seul moment « occupé » a tenu une session à l'écart 15 à 112 min). `CLAUDISH_FAILOVER_BUSY_HOLD_MS` = 120 000 par défaut : la marche est sautée pour la session sur cette durée, sans épingle au successeur, et l'attente n'est jamais renouvelée ;
- **un saut `media` ne touche aucune épingle** (#1998, mesuré au hub le 25/12 : une session `haiku` épinglée sur la marche 0 (`vllm-myia@swift-1.5-27b`, cap 0) envoie **une** requête avec image à 01:30:16Z ; le saut a supprimé l'épingle et ré-épinglé la session à la marche 2 (`gpt-6-luna`), et le saut n'écrivant aucune marque d'échec, cette épingle n'avait aucune sortie — **968 requêtes** sur la marche payante sur **9 h 48**, jusqu'à ce qu'une mort non-quota y mette fin à 11:18Z) ;
- **`content` ne cède ni ne déplace l'épingle** (#1828) : le refus parle du texte de la requête, pas de la marche ni de la session ;
- **`unroutable`** : la dernière marche ne saute pas — elle refuse en 529 étiqueté (`x-claudish-step-skip: unroutable`) plutôt qu'en 400 de routage ; la routabilité est **locale à la machine** : la même chaîne peut être routable sur un poste qui a la clé et pas sur un autre.

**`CLAUDISH_FAILOVER_STEP_EXCLUDE=<cible>:<machine>[ <machine>…][,…]`** retire une marche pour les requêtes d'**une** machine, la liste restant une seule liste globale par rôle (les index ne sont jamais renumérotés). Mesuré au hub le 2026-10-25 : la marche 0 de `haiku` est le moteur local, et le seuil de condensation d'`ai-01` rend ses prompts structurellement trop grands — quand le nominal MiniMax se murait, l'auto-armement armait le rôle pour tout le monde et la traversée d'`ai-01` commençait par le moteur qu'elle ne devait jamais tirer (**94 %** du haiku d'`ai-01` y atterrissait). Une exclusion qui couvrirait **toutes** les marches d'un rôle pour une machine est refusée au chargement (« machine-stranding »).

**Interrupteurs** : `CLAUDISH_FAILOVER_STEP_SKIP=0` (tout le saut), `CLAUDISH_FAILOVER_CONTENT_SKIP=0` (le refus de contenu seul).

### 3.8 La traversée d'urgence (overload walk, #299-B) et ce qui la borne

Une **surcharge passagère** du nominal (529 ; 429/503 épuisés par la patience ; `connection_error`) n'est pas un mur : le forfait n'est pas épuisé. Avant #299-B, le refus arrivait tel quel au client et une conversation cron réessayait une douzaine de fois contre le même fournisseur, puis lâchait (mesuré le 02/10 : MiniMax-M3, le nominal `haiku`, ~30 % des tentatives en 529). La boucle essaie donc **une fois**, pour cette requête seulement, la **première marche servable** — sans armer, sans mur, sans épingle, sans rien écrire sur le nominal. Une exception (#1124) : une marche visitée qui meurt en **quota-class** est marquée, elle seule (WALK-MARK) — mesuré du 18 au 20/11 : **3 441 allers-retours morts** vers le premier barreau servable, le suivant jamais atteint.

La traversée est annoncée avec ses propres mots (#1515 ; texte de traversée, jamais la bannière armée — une traversée ne dit pas « épuisé temporairement »).

**Le 1302 du nominal entre dans la traversée** (#781) : « Rate limit reached for requests » ne correspond à aucun mot de la surcharge ; mesuré le 17/11 sur une machine : **15 tours arrêtés** entre 10:37Z et 12:26Z (lanes interactives et sous-agents) pendant que le hub enregistrait **2 321** refus 1302 de `gc@glm-5.3` de 10Z à 13Z (1 464 dans l'heure 12Z du 13/11). Arbitrage utilisateur Q68 (01/11) : traverser. Puis **#1477** (05/12, option b) : un nominal dont la seule marche servable est la **dernière** (PAYG) **attend** sur le nominal au lieu de traverser ; patience bornée `CLAUDISH_FAILOVER_1302_PATIENCE_MS` (#1545 : la patience cumulée vaut 5 / 15 / 35 / 75 / 155 / 305 s), échéance murale (#1646 : mesuré au hub le 11/12 vers 01:50Z, une borne `155000` a tenu un 1302 nominal ~340 s — file d'attente derrière les places du forfait — puis `skipped — budget`).

**Le budget de traversée est une barrière, pas une horloge** (#348 : 300 s par défaut, comptées depuis l'entrée de la requête dans la cascade). **La caractéristique de bout en bout** (#1647) : entre l'arrivée d'une requête et son premier octet utile, l'attente est une somme non coordonnée d'échelles par tentative : l'échelle 429 du transport (5 reprises : 2 + 4 + 8 + 16 + 30 = 60 s) + la patience de surcharge (~305 s) = **365 s**, soit **5 s de plus que l'échéance d'en-tête du relais (360 s)** — le relais retombe et sert localement ; il reste 235 s du côté client direct (600 s) pour une marche lente.

**Une sonde de vivacité renonce à toutes les attentes** (#1239, mesuré sur `myia-po-2026` le 06/12 00:14 → 00:21Z : deux sondes consécutives sont mortes dans la patience du hub pendant que le processus local était sain ; le watchdog a redémarré un relais sain en 2/2 et **huit clients** attendant leur premier octet ont été coupés ; côté hub, les mêmes sondes ont eu leurs en-têtes après 311 281 / 310 870 / 310 919 ms). Une requête portant `x-claudish-probe: 1` saute l'échelle 429, la patience et la temporisation en flux ; sa traversée est aussi sautée.

**Une requête peut renoncer à toute substitution** (#1839) : `x-claudish-no-failover: 1` — servie par son nominal ou refusée, jamais par une marche. Motif mesuré au hub le 2026-12-21 : sur dix appels « juge strict » à `gc@glm-5.4`, **neuf** ont été répondus par un substitut que le client a jeté — environ **354 k tokens de sortie** dépensés pour rien.

**Le débordement de file du nominal** (#1808 b, 19/12) : `CLAUDISH_FAILOVER_NOMINAL_OVERFLOW_MS` (non armé par défaut) borne l'attente d'une place de concurrence pour le nominal d'un rôle ; au-delà, la requête déborde dans la cascade — **jamais vers la dernière marche**, et jamais sans traversée pour la rattraper. La valeur de déploiement se place entre le budget de traversée (300 s) et l'échéance du relais (360 s) : 330 000 ms. `CLAUDISH_NOMINAL_QUEUE_WAIT_MS` (#1651) borne la même attente : motif mesuré le 11/12 sur `glm-5.4` — p90 de l'attente passé de 407 s à **1 559 s** en quatre tranches de 10 min, jusqu'à 50 réponses par tranche écrites à un client déjà parti.

**Le maintien de traversée** (#2075, 28/12) : `CLAUDISH_FAILOVER_WALK_HOLD_MS` (non armé par défaut) garde à une session la marche servie par une traversée tant que le bucket nominal est encore contesté. Mesure sur 24 h (rôle sonnet) : **11 % des requêtes changeaient de modèle pour 44 % des tokens frais** ; une requête qui change de modèle coûtait ≈ 18 407 tokens frais contre 564. Passe de référence du 28/12 (registre d'usage du hub, 00:00Z → 20:00Z) : **50 330 requêtes, 63 sessions, 6 139 traversées dont 1 527 sur la dernière marche ; 5 210 requêtes changent de modèle**. Effet de la durée de maintien : 30 s −25 %, 2 min −38 %, 5 min −41 %, 10 min −42 % (dernière marche tenue aussi : −45 % / −55 % / −57 %). Le régler change **qui sert le rôle** : c'est une décision de l'utilisateur, essai demandé après le 04/01. Simulateur : `walk-hold-sim.py` (dépôt claudish, `scripts/`).

### 3.9 Le nominal par machine, la délégation, les budgets

- **Nominal par machine** (#1490) : `CLAUDISH_MACHINE_NOMINAL=<rôle>@<machine>=<cible>` donne à un rôle, pour une machine seulement, un nominal propre — par exemple `sonnet@po-2026=cx@gpt-6-astra` (arbitrage 06/12 : Terra devient le nominal sonnet de `po-2026` seulement). Pour une requête de cette machine, les candidats sont, dans l'ordre : la cible de la machine (servie sans annonce) ; le nominal de flotte du rôle si le bucket de la cible est muré (annoncé, compté sur le bucket de la flotte) ; la cascade du rôle si un armement tient ou si les deux buckets sont murés. La phase est une **fonction pure de l'état**, relue à chaque tentative : la machine revient à son nominal d'elle-même quand son mur se lève. **Un armement explicite l'emporte sur la cible.** Un modèle Anthropic peut être un nominal de machine (`sonnet@<machine>=claude-sonnet-5-6`, #1916, corrigé le 23/12 : deux choses échouaient avant — la voie native prenait sa version dans `modelMap.sonnet`, un identifiant GLM ; et un client sans identifiant Anthropic recevait le 403 de la voie native #296) ;
- **délégation `role:<r>`** (#274) : une marche peut déléguer à un autre rôle ; le graphe est prouvé **acyclique au chargement** ; le délai d'une marche `role:` ne lie que le concret contre lequel il a été enregistré (#331 : mesuré le 2026-10-04, `haiku[1] = role:sonnet` avait accumulé **408 murs** à 24 h de délai pendant que sonnet servait sainement par sa propre cascade ; haiku est resté sans réponse des heures) ; une délégation parcourt le reste du chemin de la cible **dans la requête** (#609, mesuré le 22/10 : une session haiku a reçu « every step walled » alors que le PAYG de sonnet servait) ;
- **budget de tokens en vol par endpoint** (#654, 24/10) : `CLAUDISH_ENDPOINT_TOKEN_BUDGET_<NOM>` + `CLAUDISH_ENDPOINT_BIG_LIMIT_<NOM>`. Mesuré le 24/10 sur le moteur Swift : six corps de ~200K tokens ≈ 1,2 M tokens de KV contre **750 747** disponibles → ~1 token/s pendant 20 min, **58 préemptions**, redémarrage par le watchdog. Point de départ : Σ ≈ 550K, BIG_LIMIT 3 ; le registre est par processus (hub + relais doivent tenir ensemble dans le KV du moteur) ; un refus part sur le fil `busy` de #431, jamais comme un échec ;
- **l'armement se compte par VALEUR**, jamais par nom : `grep -cE '^CLAUDISH_FAILOVER_[A-Z0-9_]+=.+'` sur l'environnement du conteneur. Le 19/09, `docker inspect` montrait 23 `CLAUDISH_FAILOVER_*` présentes et **0 non vides** (le compose injecte le nom sans valeur) ; une affirmation du 18/09 « armé — 23 dans le conteneur » a été **retirée** ;
- **un relais non armé ne dégrade pas, il ferme** : mesuré sur `po-2028` le 29/10 au soir, pendant un redémarrage du hub — le relais est passé AUTONOME **quatre fois en 18 min** (167 s, 67 s, 67 s, 138 s ; `po-2023` a mesuré les mêmes quatre bascules de son siège) ; dans cette fenêtre le siège a servi **77 requêtes** en local : **51 refusées**, toutes le même mur (1308, réinitialisation annoncée au 30/10 08:00:15), 26 répondues (l'autre rôle, sur une marche PAYG). Toute une part de rôle s'arrête, faute de marche suivante.

## 4. Épisodes datés

### 2026-08-12 — la cascade transitive

Une cascade n'est pas une cible unique mais une **liste ordonnée** : quand le nominal se mure, servir la marche 0 ; quand la 0 se mure aussi, la 1 ; et ainsi de suite. GLM est une **fenêtre roulante d'environ 5 h** — il meurt et renaît toutes les 5 h, ce n'est pas un réservoir consommable comme un quota hebdomadaire ; le PAYG DeepSeek comble les trous de GLM. Modéliser la cascade comme une liste rend l'état attendu de fin de semaine (GLM au tapis 3–4 h, le PAYG tenant tout le monde ~1 h jusqu'à la réinitialisation de GLM) **sans routage nouveau** : chaque marche se mure tour à tour. La dernière marche (PAYG) sert toujours quand tout au-dessus est au tapis, parce que le PAYG n'a pas de mur hebdomadaire.

### 2026-09-10 — épingler le PAYG sur un alias roulant

Un identifiant versionné épinglé dans une cascade ne se met jamais à jour : une nouvelle version arrive chez le fournisseur et la marche sert l'ancienne jusqu'à ce qu'un opérateur édite l'environnement et recrée. DeepSeek PAYG expose `deepseek-flash` comme **alias roulant** : la dernière marche épinglée sur l'alias (`ds@deepseek-flash`, hub depuis le 10/09) adopte chaque version Flash au moment où le fournisseur fait rouler l'alias. Contrepartie : une rotation d'alias n'est pas relue — après une version fournisseur, vérifier quelle version l'alias sert vraiment. Les marches d'abonnement (`qwen-token-plan@deepseek-v4.1-flash` depuis le 23/09) restent épinglées sur une version, car les forfaits ne publient que des versions datées : là, il faut l'édition d'environnement et le recreate drainé.

**Leçon collatérale (mesurée le 18/12)** : quand le forfait change de version, **les lecteurs de consommation doivent apprendre le nouvel identifiant**. Le registre du hub du 15 au 18/12 (211 305 lignes) montrait le forfait servant `-1214` et `deepseek-v4.1-flash` non versionné, le PAYG servant seulement `deepseek-flash` et `deepseek-v4-flash` — et tous les lecteurs comptaient les tours du forfait comme du PAYG `ds@`, parce que leur liste ne contenait que le littéral `-1017` (#1801, `TOKEN_PLAN_BUILDS`, identifiants explicites, jamais un motif de date).

### 2026-09-25 — un `_RESET` dans le futur est une clôture (#261)

`..._RESET` (ou une date lue dans le corps — Qwen nomme son instant de réinitialisation, MiniMax décompte) tient la marche sautée jusqu'à cet instant. Un `_RESET` **dans le futur** ferme une marche **saine** sur deux plans : jamais sélectionnée par la marche, jamais la dernière marche de secours ; et `initFailover` journalise une ligne `[Failover] CLOSED <rôle>[<i>] … until <date>` par marche fermée. La mesure qui a imposé ce comportement : un `_RESET` déployé par recreate drainé sur des marches Qwen saines a servi **865 réponses** pendant le week-end, parce que la date de configuration n'étendait le délai que des marches déjà murées. Une marche qui a échoué est régie par la date de son propre enregistrement (la date lue dans le corps l'emporte sur la valeur de configuration).

### 2026-10-01 → 10-23 — le dwell et ses trois sorties

Détaillé au §3.5. À retenir : le dwell a été borné **par des reprises vérifiées**, pas par une horloge plus courte ; chaque sortie a un déclencheur mesuré — un mur MiniMax pour la reprise du nominal (#294), un moteur local redémarré pour la reprise d'une marche antérieure (#619), un faux positif de modération pour le décès non-quota (#276).

### 2026-10-24 — le budget de tokens en vol par endpoint

Cf. §3.9 (#654). Une limite de débit classique compte des requêtes ; six requêtes ne disent rien à un compteur de ce genre, mais six contextes de 200K tokens remplissent tout le moteur.

### 2026-10-31 — lire un mur depuis le hub quand la console est figée

La console d'usage d'un fournisseur peut être **fraîchement écrite et périmée à la fois** : le 31/10, le lecteur a tourné à 18:06:38Z et 18:10:39Z, quatre minutes d'écart, et a affiché deux fois « Resets in 4 hr 21 min », avec le même solde affiché aux deux lectures. La date de modification du fichier était à jour, son contenu non. **Une date de modification fraîche n'est pas une lecture vivante**, et aucune estimation de quota n'en découle.

Quand la console est hors service, le journal du hub est la mesure — trois greps, une question chacun :

```powershell
# 1. refus qui NOMMENT le mur, par fournisseur et par heure (un 429 seul n'est pas un mur)
docker logs claudish-proxy -t --since <iso> 2>&1 | Select-String 'names a quota/plan wall'
# 2. service réellement rendu, par heure et par concret
docker logs claudish-proxy -t --since <iso> 2>&1 | Select-String '\[resp\] .* model=([A-Za-z0-9.\-]+) '
# 3. transitions arm/disarm — un DISARM suivi d'un re-ARM minutes plus tard = le mur tient encore, vu de la sonde
docker logs claudish-proxy -t --since <iso> 2>&1 | Select-String 'ARMED bucket|DISARMED bucket|RECOVERED'
```

Règles de lecture qui changent le verdict :

- **un marqueur de mur à 1–3 par heure est le rythme de la sonde, pas du trafic** : après un mur, la cascade re-sonde son nominal au TTL ; ces lignes ne comptent jamais dans une estimation de demande ;
- **le nombre à citer est zéro** : zéro ligne `[resp]` pour le concret muré entre deux de ses bras. C'est le plancher du mur, mesuré, sans console ;
- **`[resp] model=` est le concret résolu sur le hub** (l'identifiant demandé par le client sur un relais NOMINAL) : les deux bouts d'un mur se lisent sur une seule machine ;
- un recreate **efface l'état en mémoire** (mur, banc, dwell) : attendre une rafale de sondes et de nouveaux murs dans les minutes qui suivent — ce n'est ni une régression, ni une reprise tant qu'un nominal n'a pas servi.

Forme mesurée le 31/10 (illustration, jamais un étalon) : le mur MiniMax est tombé à 13:30:44Z — 321 réponses servies dans l'heure 13Z, puis **zéro** jusqu'à l'heure 19Z pendant que le trafic haiku continuait ; GLM s'est remuré à 19:13Z et le rôle sonnet a été servi par DeepSeek Flash PAYG (1 734 réponses dans l'heure 18Z, 1 141 dans l'heure 19Z).

### 2026-11-01 — la salve de 429 qui n'était ni un quota ni une charge du hub : `code=1302`

La façade WAN a compté **77** 429 visibles client en cinq minutes (08:53 → 08:58Z, **entrelacés de 200**) et a demandé au hub de corroborer. Journal du hub, même fenêtre :

- **204** `[ConcurrencyRefusal] provider=GLM Coding model=gc@glm-5.3 HTTP 429 code=1302 — plan concurrency busy, not a step failure` (38 / 32 / 24 / 64 / 44 / 2 par minute), **137 flux GLM terminés** dans la même fenêtre, et **zéro `code=1308` de la journée** (918 lignes `[ConcurrencyRefusal]` depuis le recreate de 00:41Z, toutes 1302 sauf une) ;
- GLM avait **REPRIS à 06:18:00Z** (servant sonnet en nominal) — la salve est un nominal **sain** qui rencontre le plafond de **concurrence** de son forfait sous une rafale ;
- la paire qui tranche : **204 refus de concurrence à 08:53–08:58 n'ont rien armé**, puis **un** refus qualifiant à 10:31:59 a **réarmé** le mur. Même bucket, deux classes de refus, deux comportements, le même jour.

Règles de lecture : **`1302` est la concurrence ; `1308` est le mur de quota** — deux réponses différentes, sans console pour les distinguer. 1308 nomme un mur horodaté et qualifie pour armer ; 1302 nomme des places occupées, n'arme jamais, et le client voit des 429 **entrelacés de 200** au fur et à mesure que les places se libèrent. **Compter les 429 côté client seul attribue mal le mur** : 77 affichés à un client WAN, 204 refusés côté hub, tous appelants confondus.

### 2026-11-02 — Z.AI annonce sa réinitialisation en UTC+8

`parseResetAtFromBody` lit la forme 1308 (`Usage limit reached for 5 hour. Your limit will reset at YYYY-MM-DD HH:mm:ss`, sans marqueur de fuseau) comme **UTC**, puis refuse toute valeur que la fenêtre annoncée ne justifie pas. Ce garde-fou est juste — et il se déclenche sur chaque vrai corps Z.AI, parce que le fournisseur veut dire **Asia/Shanghai**, 8 h d'avance.

Trois épisodes de mur sur le hub, avec la réinitialisation annoncée et le moment où GLM a réellement resservi :

| épisode | dernier `1308` | sonde suivante réussie | encadrement de la levée | annoncé − 8 h | écart implicite |
|---|---|---|---|---|---|
| A | 02:38:58 | 03:19:06 | (02:38:58, 03:19:06] | **02:56:47** ✓ | 7 h 38 → 8 h 18 |
| B | 08:16:12 | 08:56:50 | (08:16:12, 08:56:50] | **08:19:06** ✓ | 7 h 22 → 8 h 03 |
| C | 13:27:06 | 14:07:06 | (13:27:06, 14:07:06] | **13:56:50** ✓ | 7 h 50 → 8 h 30 |

L'intersection des trois encadrements est **[7 h 50, 8 h 03] ≈ 8 h 00** : UTC+8 convient à tous les épisodes, tandis qu'UTC et UTC+1 sont réfutés d'emblée (sous ces lectures GLM serait resté muré jusqu'à 10:56 le 2/11, or il servait dès 03:19). L'instant annoncé−8h tombe dans l'encadrement des trois épisodes ; la levée réelle est donc au TTL du bucket, et la vraie ouverture est quelque part dans l'encadrement.

Ce que cela coûte, borné : la valeur lue en UTC est déclinée, la marche retombe sur le TTL du bucket et reste aveugle entre la vraie ouverture et la sonde suivante — **22,3 min** (A), **37,7 min** (B), ~10 min (C) ; ces fenêtres ont porté 721 + 1 409 + 281 réponses. **Le candidat UTC+8 est livré** (arbitrage utilisateur du 02/11 : « tu n'as pas à me demander ma permission pour réparer des instruments défectueux ») : quand la lecture UTC échoue au garde-fou de plausibilité, le parseur essaie le même instant lu en Asia/Shanghai et applique **le même garde-fou** à la valeur décalée. Interrupteur : `CLAUDISH_FAILOVER_RESET_TZ_CANDIDATES=0`. Ce jour-là, 34 armements sont venus de 39 murs 1308 véritables ; la proposition d'élever le seuil d'armement reste rejetée (Q-76).

### 2026-11-05 — le mur de bucket se lève à la réinitialisation annoncée (#875)

Un bucket muré ne se lève pas « au barreau suivant » : sa TTL croît tant que le mur tient (plafonnée), tout succès du nominal sur ce bucket la remet à zéro, et une réinitialisation annoncée plus tôt la raccourcit — jamais ne l'allonge.

### 2026-11-17 → 12-06 — le 1302 du nominal entre dans la traversée, puis ses limites

Cf. §3.8. Les trois chiffres à retenir : le 17/11, 15 tours arrêtés chez un siège pendant que le hub comptait 2 321 refus 1302 de GLM en trois heures ; le 05/12, l'arbitrage qui fait **attendre** un nominal dont la seule marche servable est le PAYG (#1477) ; le 06/12, huit clients coupés par un watchdog qui a redémarré un relais sain parce qu'une sonde de vivacité mourait dans la patience du hub (#1239).

### 2026-12-09 / 12-10 — la marche WALK-MARK monte son échelle

Cf. §3.4 (#1631). 49 et 39 épisodes du même type sur le barreau de 10 min en trois heures ; une seule montée, pendant le mur z.ai. Le compteur d'épisodes survit désormais au succès du nominal (`count + 1` à la re-sonde ratée) ; la marche reste sondable exactement comme avant (un enregistrement expiré ne lie pas).

### 2026-12-20 — le trou de sonde de désarmement n'efface plus la preuve

Cf. §3.4 (#1826). 697 requêtes PAYG de trois sessions sur une épingle que la reprise d'une marche antérieure aurait dû libérer.

### 2026-12-21 — le juge strict : renoncer à la substitution

Cf. §3.8 (#1839). 9 appels sur 10 répondus par un substitut jeté, ~354 k tokens de sortie perdus ; l'en-tête `x-claudish-no-failover: 1` naît de là. La leçon : une bascule annoncée reste une bascule — un client qui a choisi son modèle doit pouvoir dire « non ».

### 2026-12-25 — le saut média ne touche pas l'épingle

Cf. §3.7 (#1998). Une requête avec image, 968 requêtes retenues sur la marche payante en 9 h 48.

### 2026-12-27 / 12-28 — le maintien sur « occupé »

Cf. §3.7 (#2080). 2 272 requêtes sur 2 346 parties du moteur local alors qu'il avait ≤ 7 requêtes en vol pour un plafond de 10 ; une session tenue à l'écart 15 à 112 min par un seul moment « occupé ».

### 2026-12-28 — le maintien de traversée

Cf. §3.8 (#2075). 11 % des requêtes changeaient de modèle pour 44 % des tokens frais ; le tableau des effets est au §3.8.

### 2026-12-29 → 12-31 — le rejeu Codex : un refus de politique sur un corps qui rejoue du raisonnement (claudish#2144)

Depuis le 2026-12-29, la voie Codex répond parfois `invalid_prompt` (« your prompt was flagged as potentially violating our usage policy ») **à une requête qui rejoue du raisonnement chiffré** — et n'en sort jamais : la reprise de #65 réémet le **corps identique**, qui ne peut pas passer. Sur le hub, **cinq sessions** ont été refusées à chaque coup, jusqu'à **32 h** ; rejoués **sans** leurs éléments `reasoning`, les mêmes cinq corps ont été servis, **cinq sur cinq**.

D'où : un refus de politique d'un corps qui portait des éléments rejoués reçoit **une** réémission sans eux, et une session dont la réémission a été servie est mémorisée — ses requêtes suivantes partent sans le rejeu dès la première tentative (mémoire par session, en mémoire de processus, **256 sessions** au plus ; un recreate l'oublie). Un corps qui ne rejoue rien garde #65 entier. Ligne comptable : `[CodexReplayStrip] session=… dropped=… served=… where=prestream|instream|memory …`. Interrupteur : `CLAUDISH_CODEX_REPLAY_STRIP=0`. **Non établi** (l'issue le dit) : quel élément déclenche le drapeau, et si un seul suffit. Fusionné le 31/12 (PR #2151).

Même voie, face cachée : **l'affinité de session et de préfixe** (#886, #2112). Le backend lit un prompt dans son cache seulement quand la requête revient à la cible qui le détient ; mesuré avant le changement (registre du hub, 2026-12-29) : **2 069 réponses sans session sur 10 151** — 24,1 M de tokens d'entrée frais sur 68,5 M (35 %) ; **3 %** d'entre elles lisaient le cache, contre **98 %** avec une session. Mesuré sur le backend le 30/12 : six appels partageant un préfixe de 16 000 tokens — aucun appel répété sans identifiant stable n'a lu le cache, les cinq avec un identifiant l'ont lu (15 744 tokens chacun). **Encore une estimation** : en rejouant les requêtes de cette journée, 55 % de leur entrée serait lisible du cache si le backend garde un préfixe 10 min. La lecture après déploiement est la part des lignes sans session avec `cache_read > 0`.

## 5. Ce que la mesure a appris

1. **Un mur se pose sur un bucket, pas sur un rôle** (#275) : la même clé peut servir deux rôles ; un mur posé pour l'un ne doit pas armer l'autre.
2. **Une seule comptée par épisode** (#553) : sans cela, une rafale d'échecs concurrents monte toute l'échelle en une seconde.
3. **Un refus n'est pas une preuve de panne** : un 429 de concurrence (1302) n'arme rien ; un 401/404 est une erreur de câblage ; le seul juge du mur est `isQuotaExhaustion`, étroit par construction.
4. **Le nombre à citer est zéro** : « zéro réponse servie entre deux bras » dit le mur ; un compte de marqueurs à 1–3/h dit la sonde.
5. **Une date de fichier n'est pas une lecture** : une console fraîche peut être périmée.
6. **Un avis est un fait, jamais une consigne** : le texte de reprise de 2026-08-23 a été signalé comme injection, à raison.
7. **Un modèle lit son propre historique** : il imite les bannières qu'on y laisse ; la bande de nettoyage est une contre-mesure, pas un détail cosmétique.
8. **La protection d'un rôle se lit par valeur** : 23 variables présentes, 0 non vides — le nom seul ne prouve rien.
9. **Chaque borne est locale à sa tentative** : l'attente de bout en bout n'a pas d'échéance monotone ; la seule échéance monotone est celle du relais (360 s), et elle ne couvre que les en-têtes.
10. **Un instrument peut mentir d'un jour à l'autre** : 3 % de lecture de cache sans identifiant stable contre 98 % avec — 35 % des tokens frais étaient concernés.

## 6. Ce qui n'est pas établi

- **#2144** : quel élément du rejeu déclenche le drapeau, et si un seul suffit ;
- **#2075 (maintien de traversée)** : le gain est mesuré sur un jour, mais changer qui sert le rôle est une décision de l'utilisateur — l'essai, un jour avec / un jour sans, est demandé après le 04/01 ;
- **#1808 b (débordement de file)** : non armé par défaut — le régler change qui sert le rôle, décision de l'utilisateur ;
- **l'attente de bout en bout** (#1647) est une caractéristique, pas un design : la somme des échelles dépasse l'échéance du relais (365 s contre 360 s) ;
- **l'affinité de préfixe Codex** : les 55 % sont une estimation qui suppose que le backend garde un préfixe 10 min — la lecture après déploiement est la part des lignes sans session avec `cache_read > 0`.

## 7. Liens

- [Claudish-Proxy.md](Claudish-Proxy.md) — le proxy en détail (wires, topologie, cascade par rôle vue de l'utilisateur, avancées du fork, récits de production)
- [README de la section](../README.md) — vue d'ensemble
- [jsboige/claudish — budget-failover](https://github.com/jsboige/claudish/blob/main/docs/reference/budget-failover.md) — la référence technique complète du fork (configuration, marqueurs, épingles de tests, mutations)
- [jsboige/claudish](https://github.com/jsboige/claudish) — le fork opérationnel

---

*Page écrite par la lane `myia-po-2024:claudish` le 2026-12-31, à partir de la référence `budget-failover` du fork relue le même jour (commit `531dafa39`) et des mesures qui y sont citées. Les montants sont volontairement absents ; les adresses et ports internes aussi.*
