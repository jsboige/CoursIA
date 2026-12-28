# MCP Claudish — Capability Negotiation (ledger propositional · #11556)

> **Statut au 2026-10-21 : proposition d'août 2026, construite depuis côté fork sous une autre
> forme — voir le §0 ci-dessous.** Le reste du document est conservé tel que proposé.
>
> **Statut d'origine : proposition architecturale**, pas une implémentation. Ce ledger décrit un serveur
> MCP que les agents du cluster **appelleraient** sur Claudish pour négocier leurs capacités,
> déclenché à la prochaine condensation du contexte d'un agent. L'implémentation du serveur
> MCP lui-même relève du **fork `jsboige/claudish`** (mono-repo séparé) ; ce ticket est ouvert
> ici parce que la coordination des agents du cluster est notre juridiction.
>
> **Origine** : mandat user `2026-08-18`, capturé dans l'issue **#11556**. Ce ledger
> **formalise** la proposition faite dans le body de l'issue en vue d'une revue technique
> avant tout codage. Aucun code MCP n'est livré ici — c'est un document d'**architecture
> spécification**, à lire avant tout `git clone jsboige/claudish`.
>
> `See #11556`

## 0. Ce que le fork en a construit (mise à jour 2026-10-21)

La proposition a été acceptée au *design gate* du 2026-09-02 (E0), puis portée dans le fork, où vit désormais la conception (consigne du 2026-09-16 : la doc de conception reste chez Claudish, ce dépôt en garde la distillation). Elle y a pris la forme de **claudish#83**, close le 2026-09-18 : un **vocabulaire de capacités négocié à la condensation**.

| Ce que proposait ce ledger | Ce qui a été construit |
|---|---|
| Un serveur MCP que l'agent appelle (`claudish_request_capability`) | Un **bloc de code balisé `claudish-needs`** (un court JSON) que le modèle écrit dans son message suivant, et que le proxy lit au passage |
| Des besoins nommés (`vision`, `long-context`, `cheap-bulk`, `heavy-reasoning`) | Cinq champs sur liste blanche, chacun branché sur un levier de routage qui existait déjà : `vision`, `context_tokens_min`, `reasoning_depth`, `tool_call_density`, `cost_class` |
| Effet à la prochaine condensation | La question est posée **à la condensation** (au plus 3 fois par session tant qu'elle n'a rien déclaré) ; la déclaration vaut pour la session et expire avec elle |
| Le hub reste arbitre | Une déclaration se classe **sous** toute mesure : elle peut réordonner des préférences entre marches servables ou relever un plancher de contexte, **jamais** contourner la politique d'usage des modèles Anthropic, l'armement sur quota, un mur, ni promouvoir le paiement à l'usage |

**Pourquoi un bloc de texte plutôt qu'un outil MCP.** Un outil injecté par le proxy aurait exigé de modifier la conversation de façon invisible (déclarer l'outil, intercepter l'appel, fabriquer un résultat d'outil) pour un signal par nature faible. Le bloc de texte ne mute rien : il reste visible, ne demande aucune coopération du client, et survit à la réécriture de condensation. L'outil MCP reste le candidat d'une v2, si les déclarations en texte se révèlent bruyantes.

**État** : câblé, mais **désactivé par défaut** (`CLAUDISH_CAPABILITY_VOCAB`) — inerte sur toutes les machines tant qu'un opérateur ne l'active pas. Ce qui manque encore, c'est d'**agir** sur les déclarations dans le routage : c'est l'objet de claudish#21 (routage selon le coût), et d'une proposition de routage par signature (claudish#82) non encore arbitrée. Côté lecture, il n'existe pas de `claudish_status` ; les questions de trafic passent par l'outil `claudish_traffic` du serveur MCP de coordination du cluster, ce qui se rapproche le plus du `claudish_my_traffic` envisagé au §3.1.

### 0 bis. État mesuré au 2026-12-01 (lecture directe du fork)

Relevé sur `jsboige/claudish` @ `49423dda5` (`packages/cli/src/fork/capability-vocabulary.ts`,
`packages/cli/src/proxy-server.ts`, `docker-compose.yml`) :

| Fait | Où | Conséquence pour l'agent |
|---|---|---|
| Le module de vocabulaire **est importé** par le proxy (`proxy-server.ts`, l. 171-174 : `appendCapabilityQueryToMessage`, `isCapabilityVocabEnabled`, `liftCapabilityDeclaration`) | `packages/cli/src/proxy-server.ts` | Le canal existe côté pipeline ; l'en-tête du module (« nothing in the pipeline imports this module yet ») est **périmé** — ne pas le citer comme source d'état. |
| La question est posée **à la condensation**, au plus 3 fois par session tant que la session ne s'est pas déclarée (`CLAUDISH_CAPABILITY_QUERY_MAX_ASKS`) | idem | Un agent qui ne voit pas la question n'a rien à déclarer ; la question n'est pas un ordre. |
| La déclaration est **levée du texte sortant** de l'assistant, puis **enregistrée une fois par session** | `proxy-server.ts`, l. 3444-3449 | Le canal est écrit, pas appclé : aucun outil MCP n'est requis côté client. |
| La porte est **fermée par défaut** et exposée par machine (`CLAUDISH_CAPABILITY_VOCAB`, valeur vide = off) | `docker-compose.yml`, l. 428 | Une déclaration émise sur une machine où la porte est fermée **n'est ni demandée ni levée** : l'agent doit le savoir, sinon il croit avoir négocié. |

Le vocabulaire exact (source unique : `capability-vocabulary.ts`) : bloc fence taggé
`claudish-needs`, objet JSON `{ "v": 1, … }`, champs reconnus `vision` (booléen),
`context_tokens_min` (entier ≥ 0), `reasoning_depth` et `tool_call_density`
(`low`/`medium`/`high`), `cost_class` (`budget`/`any`). Le proxy est **strict et
muet** : champ inconnu, mal typé ou hors énuméré → jeté ; `v` présent et ≠ 1 →
bloc entier rejeté ; bloc dont il ne reste aucun champ reconnu → *bruit*, la
session est simplement non déclarée ; le **dernier** bloc complet gagne.

### 0 ter. Le côté agent, dans ce dépôt (#11556)

`notebooks/helpers/claudish_needs.py` est le **portage côté agent** du canal :
il écrit un bloc que le proxy lira (`build_declaration`), relit un texte comme
le proxy le fait (`parse_declaration`), lit la porte d'activation
(`is_vocab_enabled`) et décrit le canal en français (`channel_contract`).

Le témoin est **croisé** : `notebooks/helpers/test_claudish_needs.py` rejoue un à
un les vecteurs du test du fork (`capability-vocabulary.test.ts`). Un port peut
diverger en silence ; le couplage des deux implémentations sur les mêmes
vecteurs est ce qui prouve que l'agent écrit bien **le** contrat que le proxy
lit. Une comparaison directe des deux implémentations (30 vecteurs, dont les
vecteurs du fork et des cas limites : `v` absent / `v` null / `v` booléen,
plancher flottant, `Infinity`, blocs multiples, balise voisine) a **trouvé un
écart réel** — un `v` à `null`, que le fork rejette et qu'un port traitant
« absent » et « null » comme la même chose aurait accepté — corrigé depuis, les
deux implémentations rendent le même verdict sur les 30 vecteurs.

Ce que **reste** à faire côté fork (hors périmètre de ce dépôt) : la moitié
lecture (`claudish_status`, `claudish_capabilities`) et l'**action** sur les
déclarations dans le routage (claudish#21, claudish#82). Ce dépôt porte le
**côté agent** ; il ne negotiate pas.

*Leçon de conception : face à un signal faible, préférer le canal qui mute le moins la conversation, même s'il est moins élégant qu'un appel d'outil.*

## 1. Pourquoi cette couture maintenant

Aujourd'hui, **un agent subit son backend** : le routage tier → provider est décidé au hub
(le fork `jsboige/claudish`), l'agent ne sait pas ce qui le sert, et n'a aucun moyen de
dire ce dont il a besoin pour la tâche à venir. Or **l'agent est la seule entité qui
connaît la nature de la tâche** qu'il s'apprête à faire.

Le fork sait déjà faire quelque chose de très proche : les *recovery notices* sont émises
**sur 3 condensations** (cf. commit `823e614` du 2026-08-12 sur le hub). La couture
existe déjà dans le code ; ce ticket propose de la rendre **pilotable par l'agent**
au lieu d'être seulement réactive au quota.

## 2. La couture est la condensation

Un changement de provider **en plein milieu** d'une conversation est précisément ce que
le design refuse à juste titre (tokenizer différent, comportement différent, dérive
invisible). Mais **à la condensation**, le contexte est reconstruit de toute façon :
c'est une frontière propre où un changement ne casse rien.

Le MCP est invoqué **avant** la condensation, avec un effet différé à celle-ci :

```text
t = N              agent travaille avec provider X (MiniMax-M3, par exemple)
t = N+100 steps    agent sait qu'il va faire QA visuel sur des PDF
t = N+101          agent invoque claudish_request_capability("vision", at:"next_condensation")
t = N+120          condensation déclenchée normalement
t = N+121          handler post-condensation consulte la pending-request : vision ⇒ switch
                   vers un provider qui supporte vision (Anthropic natif si Opus-tier actif)
t = N+122          la nouvelle conversation redémarre avec un provider différent, sans drift
```

Le pivot est **passé au crible d'un boundary propre** : tokenizer différent ≠ bug, dérive
de contexte ≠ dérive silencieuse.

## 3. Surface envisagée — deux versants (lecture / écriture)

### 3.1 Lecture (sans effet de bord)

| Outil MCP | Rend |
|---|---|
| `claudish_status` | mapping tier → provider **effectif**, steps armés, `configured/armed/auto`, horloges de reset |
| `claudish_capabilities` | ce que le provider courant sait faire — **vision oui/non**, fenêtre réelle, tool-use, thinking |
| `claudish_my_traffic` | consommation récente de **ma** lane (le hub ventile déjà par machine à chaque cycle 3 h) |

**Lecture seule** = utile **seule** : un agent qui sait que le provider actuel est `MiniMax-M3
non-vision` peut prendre la décision de basculer **de lui-même** en invoquant l'écriture
ci-dessous. Le sous-ensemble lecture est un **livrable intermédiaire** viable si la suite
est bloquée.

### 3.2 Écriture (négociation, pas ordre)

| Outil MCP | Effet |
|---|---|
| `claudish_request_capability` | déclare le besoin (`vision` · `long-context` · `cheap-bulk` · `heavy-reasoning`) ; le hub choisit et **épingle** un provider, **appliqué à la prochaine condensation** |
| `claudish_release` | retour au nominal (fin de tâche) |

Le hub reste **arbitre** : une demande est une demande, pas une réquisition. Il peut refuser
(quota, frugalité, mandat) et **dire pourquoi** — un refus motivé est exploitable par l'agent,
un silence ne l'est pas.

## 4. Trois usages déjà existants, aujourd'hui sans réponse

1. **Vision.** Le dashboard `workspace-claudish` acte que « GLM coding reste aveugle à la
   vision, lane Opus natif recommandé pour tasks vision ». Aujourd'hui c'est une **consigne
   de harnais** que chaque agent doit se rappeler ; ce serait une **capability négociée**,
   vérifiable. Le fix crash-PDF (`6373d37` sur le fork) n'aurait pas eu à être découvert
   par un 400 en production.
2. **Arbitrage Haiku ai-01.** Le dashboard porte un blocage ouvert : 39 req/3 h de workers
   GitHub-issue hors mandat CoursIA-2, servis en DeepSeek PAYG, « à arbitrer : migrer vers
   sonnet → glm-5.3 ou autoriser ». Un agent qui déclare `cheap-bulk` résout la question
   **à la source** au lieu de la faire remonter en arbitrage humain.
3. **Semaine de frugalité.** po-2023 a signalé deux cycles consécutifs à > 400 req Opus
   depuis ai-01, « poste de dépense à surveiller ». Un agent capable de déclarer
   `heavy-reasoning` **seulement quand il en a besoin** rend cette surveillance inutile.

## 5. Critères d'acceptation (issus de #11556, version condensée)

- [ ] Un serveur MCP joignable par les agents du cluster, avec au minimum `claudish_status`
      + `claudish_capabilities` (la moitié lecture est déjà utile seule, et se livre
      en premier).
- [ ] `claudish_request_capability` avec application **à la prochaine condensation**,
      jamais en cours de conversation.
- [ ] Refus **motivé** (quota / frugalité / mandat), lisible par l'agent.
- [ ] Aucun secret dans la surface MCP — le hub exige déjà `x-api-key`/`x-proxy-key`
      (cf. commit `823e614`) ; le MCP s'authentifie comme un client de plus.
- [ ] Documenté dans la section Claudish du dépôt (ce présent ledger est la première étape).

## 6. Voisinage et dépendances

- **Epic #1210 (semantic-fleet / MultiConnector)** : approche **complémentaire et subordonnée**
  — routage automatique par vetting (`prétraitement sur la forme des appels`), sous le
  canal déclaratif. Ne pas les mettre en concurrence : le déclaratif l'emporte sémantiquement.
- **Compaction du harnais** (Phase 2 #11554, hors-scope worker) : converge —
  une capability négociée retire du harnais une consigne que chaque agent doit aujourd'hui
  porter en mémoire, ce qui allège le top contributeur dynamique (58,8 % du poids auto-chargé
  mesuré sur la fenêtre c.314, harness = 178 746 chars ≈ 24–45 % de l'input Anthropic).
- **Référentiel technique du hub** : `MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claudish/docs/Claudish-Proxy.md`
  (couvre déjà wire, topologie de déploiement, router 3 tiers, variables d'env) ;
  ce ledger vient **en complément**, pas en remplacement.

## 7. Statut et ordre proposé

| Étape | Qui | Délai | Description |
|---|---|---|---|
| **E0** (présent ledger) | po-2023 | 1 cycle | Proposition architecturale, livrée ici en `See #11556` |
| **E1** | fork `jsboige/claudish` | à dispatcher | Squelette MCP `claudish_status` + `claudish_capabilities` (lecture seule) |
| **E2** | fork | à dispatcher | `claudish_request_capability` + gestion de la pending-request à la condensation |
| **E3** | fork + po-2023 | à dispatcher | Pilotage sur 1 lane (po-2023 ou ai-01) avec une capability nominale (`vision`) |
| **E4** | fork | à dispatcher | Extension à 2+ capabilities + tests inter-lanes |

L'E0 peut partir sans bloquer les E1+ ; les agents du cluster commencent à **consommer**
la lecture seule dès qu'elle est exposée.

## 8. Note d'audit — pourquoi ce ledger, pas un commit d'implémentation

- **Le scope du serveur MCP est dans le fork**, pas dans `jsboige/CoursIA`. Committer
  du code MCP ici violerait `catalog-pr-hygiene.md` R1 (catalogue byte-identique à `main`).
- **Périmètre d'un agent worker (po-2023)** : proposer, documenter, ouvrir le ticket côté
  coordinateur fork. La phase implémentation relève du **fork `jsboige/claudish`** et
  appartient à `jsboige/claudish:maintainers` (ai-01 + po-2026 dans le cluster).
- **G-VAR-1 NON applicable ici** : ce ledger est une proposition architecturale, pas une
  amélioration « fait ce qu'il annonce » sur du code existant. Il n'est ni DEEP, ni MED,
  ni LIGHT — il est **pré-DELP (spec)** : une étape qui ouvre un chantier, sans valeur
  cyclique G-VAR. À dispatcher en `MED/ledger` (catalogue) une fois la proposition
  acceptée, ou en `Closes #11556` si rejetée.

## Voir aussi

- Issue **#11556** (mandat user 2026-08-18 + body original de la proposition)
- Epic parent **#1210** (semantic-fleet, complémentaire et subordonné)
- `MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claudish/README.md` (état du fork opérationnel 2026-08)
- `MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claudish/docs/Claudish-Proxy.md` (référentiel technique)
- Phase 2 #11554 (compaction du harnais) — convergence naturelle si ce MCP est livré
- Commit `823e614` sur `jsboige/claudish` (recovery notices sur 3 condensations — la couture déjà là)
