# Slide Analyzer — observabilité sk-agent (prompts canoniques + grille comparative Marp vs PPTX)

> REFERENCE — vivante — dernière révision 2026-12-11

> **Origine** : fichier `.claude/agent-memory/slide-analyzer/MEMORY.md` (relocalisé en c.1301+210 dans le cadre de l'EPIC #9535, item 7 — agent-memory relocalisation en doc pérenne). Le contenu est conservé tel quel (anti-régression : cf triage jsboigeEpita, durable vs scratch) ; seul un sommaire FR est ajouté.
>
> **Statut** : durable, **avec un outil périmé**. sk-agent n'expose plus d'outil `analyze_image` (mesuré 2026-09-29 : le serveur déclare 9 outils, dont `call_agent(prompt, attachment, model_override, ...)`, et aucun `analyze_image`) — l'appel est à adapter en `call_agent(prompt=..., attachment=<chemin de l'image>)`. Le contenu documente (a) le **comportement observé** de `sk-agent analyze_image` (routage `glm-4.6v`, indépendamment du paramètre `model`) ; (b) deux **prompts canoniques** (primaire FR + retry FR court) qui contournent les hallucinations sur slides logo-heavy — toujours valables, l'outil de vision ayant simplement changé de nom et de signature ; (c) une **grille de comparaison** Marp vs PPTX (deck `01-introduction`) qui sert de baseline pour les audits futurs de slides. Ce sont des invariants d'environnement, pas du scratch daté. Depuis la réécriture Slidev des agents (#19578, 2026-10-18), les prompts canoniques ci-dessous restent la référence des appels `call_agent` ; la grille comparative « Marp vs PPTX » qui suit est une **baseline historique** — les fichiers `.pptx` binaires et les rendus `marp_renders` ont disparu de l'arbre (0 de chaque), mais la **baseline PPTX est vivante** : 742 renders PNG sous `slides/<deck>/pptx-reference/slide-NN.png` (12 decks ; `public/pptx-reference/` pour `01-introduction` — mandat user 2026-08-20). **Post-#21318 (2026-10-19)** : les 12 sources `slides.marp.md` ont été traitées (11 retirées, 1 conservée en `S4-trading-algorithmique/_archive/slides.marp.md` avec header de disposition) ; le deck `01-introduction` porte uniquement son `slides.md` Slidev canonique.

## Sk-agent analyze_image : comportement observé

### Model Used
- **Mesuré sur le siège hub** (routage vers `glm-4.6v`) — pas un invariant de sk-agent : les
  appels y partaient vers `glm-4.6v` quelle que soit la valeur du paramètre `model`.
- Le **preset mesuré** sur ce siège était `vision-analyst` ; y préciser `qwen3-vl-8b-thinking`
  ne changeait pas le modèle servi.

### Routage et comportement par modèle (mesures par siège)

Le routage `glm-4.6v` quel que soit le paramètre `model`, et le risque
d'hallucination sur slides logo-heavy, sont **spécifiques au siège/routage où ils
ont été mesurés** (routage hub vers `glm-4.6v`) — pas un invariant universel de
sk-agent. Le modèle réellement servi dépend du siège et de sa config sk-agent :

- **Siège 27B (vLLM local `swift-1.5-27b`)** — mesuré 2026-12-10, pilote A/B (P5
  de #30873, issue #31457) : le preset `vision-analyst` route vers vLLM **local**
  `swift-1.5-27b` (gratuit, hors du rate-limit du hub Sonnet) ; c'est le seul preset
  mesuré par ce pilote — `qwen-local` et `vision-local-owui` n'ont été exercés par
  aucun des dix appels, leur routage n'est donc pas établi ici. Sur 5 slides × 2 bras (10 appels, 10/10 complétés,
  0 null, **0 hallucination**) : (1) le cas d'hallucination logo de `glm-4.6v`
  **ne se reproduit pas** (la slide 17 est du texte post-#19578) ; (2) les deux bras
  sont **complémentaires, non imbriqués** — le prompt structuré 4 points (A) sert la
  critique design/qualité, le prompt court (B) la sensibilité aux défauts de rendu
  et aux coquilles ; (3) **aucune économie de token** du prompt court (~7 000
  prompt-tokens, domination par l'image).

**Conséquence pour l'usage** : les deux prompts canoniques ci-dessous restent des
prompts de référence sur les deux routages mesurés (`glm-4.6v` sur le hub,
`swift-1.5-27b` en local) ; mais le motif « prompt court =
anti-hallucination » est **dépendant du modèle/routage** (documenté pour `glm-4.6v`
hub), pas une loi générale. Sur un siège à vision locale, le prompt structuré (A)
peut être pris en premier sans hallucination mesurée.

### Hallucination Risk on slide.017
- Observation initiale (2026-02-21, slide 17 encore en grille de logos) : le prompt anglais
  standard a déclenché une hallucination — l'agent renvoyait une fausse URL web
  (`searxng-web_url_read`) au lieu d'analyser l'image.
- **Ne pas conclure à un effet du modèle sur le cas des logos** : dans le pilote #31457, la slide 17
  testée est **textuelle** (post-#19578) et **aucune hallucination n'y est observée sur ces cinq
  images** — le cas d'hallucination logo n'est plus reproductible sur ce slide.
- Le prompt court FR reste un repli utile en cas de réponse vide/hallucinée (voir ci-dessous).

### Prompt Effectiveness (tested 2026-02-21)

| Prompt style | Result | Notes |
|---|---|---|
| Long English (5 questions + rating 1-5) | Works for clean slides, fails on logo-heavy | slide.003 and slide.033 OK, slide.017 hallucinated |
| Short French "Decris les visuels... note /10" | Reliable fallback | Used for retry, succeeded on slide.017 |

### Recommended Primary Prompt (French, concise)
```
TEXTE EXTRAIT:
{texte}

---
Analyse UNIQUEMENT la mise en forme et les visuels.
1. VISUELS: Diagrammes, images, icones - lesquels, qualite ?
2. MISE EN FORME: disposition, equilibre texte/visuel
3. LISIBILITE: note /10 pour projection amphitheatre
4. 2 SUGGESTIONS concretes
```

### Recommended Retry Prompt (on empty/hallucinated response)
```
Decris les visuels de cette slide et note la lisibilite /10.
```

## PPTX vs Marp Rendering Quality (deck 01-introduction)

### General observations
- Marp strips French diacritics inconsistently: "réflexe" -> "reflexe", "académique" -> "academique"
- Marp renders logos as image blocks at bottom (not inline with text as in PPTX)
- Marp loses the PPTX two-column layout: text and diagrams stack vertically instead of side-by-side
- Marp footer "I - Introduction" is visible but truncated on slide.003

### Slide-specific issues
- slide.003 (Sommaire): Marp version cuts the bullet list (content truncated after "Apprentissage"),
  book image is large and fills the right half but text list is incomplete.
- slide.017 (Qui fait de l'IA): Marp version loses inline logos; logos move to a separate bottom row,
  Fujitsu logo partially cut off at bottom edge.
- slide.033 (Agent reflexe): Marp version is the best conversion - two-column layout preserved,
  diagram and pseudocode box visible; book image small but present. Minor: accents stripped.

## File Locations
- PPTX reference renders: `slides/01-introduction/public/pptx-reference/slide-NN.png` (ce deck les porte sous `public/` ; les 11 autres decks : `slides/<deck>/pptx-reference/`)
- Marp renders: disparus de l'arbre (0 `marp_renders`) — historique
- Extracted text: retire du depot le 2026-11-20 (preuve d'absorption issue #11508) ;
  baseline PPTX committée = `pptx-reference/` ; `extracted/inventory.json` reste committé
  (regeneration locale du texte extrait via `slides/_tools/` seulement si le PPTX source,
  non committé, est present)
- Analysis output: `slides/01-introduction/analysis/visual_review.md`
