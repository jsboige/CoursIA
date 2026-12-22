# Slides du cours Intelligence Artificielle

Presentations du cours IA 101 / CS 405 au format **Slidev** (Markdown + Vue), editables en texte pur et versionnees dans git.

## Format et outils

Les slides sont ecrits en Slidev ([slidev.antfu.me](https://sli.dev/)) : du Markdown avec directives de layout, composants Vue optionnels, et hot-reload via `@slidev/cli`. Chaque deck est un fichier `slides.md` isole dans son dossier, avec son propre `package.json` au niveau racine `slides/` qui installe l'environnement commun.

### Installation une fois

```bash
cd slides
npm install
```

### Commandes Slidev

```bash
# Preview live dans le navigateur (hot-reload), depuis le dossier du deck
cd slides/01-introduction && npx slidev slides.md

# Port personnalise pour servir plusieurs decks en parallele
cd slides/02-resolution-problemes && npx slidev slides.md --port 3032
cd slides/03-logique && npx slidev slides.md --port 3030

# Export HTML statique (SPA)
cd slides/08-ia-generative && npx slidev build

# Export PDF
cd slides/08-ia-generative && npx slidev export --output slides.pdf
```

Scripts raccourcis (`slides/package.json`) : `npm run dev`, `npm run build`, `npm run export`.

### Theme personnalise

Le dossier `theme-ia101/` contient le theme Slidev partage par tous les decks :
- Accent rouge-brique (`#8B1A1A`) sur fond gris clair (`#F5F5F5`)
- Layouts custom (`cover`, `section`, `questions`, `image-overlay`, `dense`, `two-cols`)
- Reference dans le frontmatter : `theme: ../theme-ia101`

Les images pleine-largeur utilisent le layout **`image-overlay`** (fond d'image + texte par-dessus), jamais en colonne droite — convention validee pour la coherence visuelle.

## Inventaire des decks

| # | Deck | Dossier | Ligne `slides.md` | Images | Sessions |
|---|------|---------|-------------------|--------|----------|
| 01 | Introduction a l'IA | `01-introduction/` | ~772 | 40 | EPITA, ECE, EPF |
| 02 | Resolution de problemes | `02-resolution-problemes/` | ~1551 | 56 | EPITA, EPF |
| 03 | Logique | `03-logique/` | ~1969 | 45 | EPITA, EPF |
| 04 | Probabilites | `04-probabilites/` | ~1945 | 110 | EPITA, ECE, EPF |
| 05 | Theorie des jeux | `05-theorie-des-jeux/` | ~705 | 54 | EPITA, EPF |
| 06 | Apprentissage | `06-apprentissage/` | ~2394 | 140 | EPITA, ECE, EPF |
| 07 | Elargissements | `07-elargissements/` | ~642 | 9 | EPITA, EPF |
| 08 | IA Generative | `08-ia-generative/` | ~464 | 36 | EPITA, ECE, EPF |
| 09 | Traitement automatique des langues | `09-traitement-automatique-langues/` | - | - | - |
| 10 | Audio IA (voix, musique, sons) | `10-audio/` | ~905 lignes (72 diapositives) | 0 | GenAI/Audio |
| S1 | Argumentation | `S1-argumentation/` | ~791 | 20 | Sessions avancees |
| S2 | IA exploratoire/symbolique | `S2-ia-exploratoire-symbolique/` | ~1112 | 54 | Sessions avancees |
| S3 | Acculturation IA | `S3-acculturation/` | ~2039 | 133 | Sessions avancees |
| S4 | Trading algorithmique | `S4-trading-algorithmique/` | ~2761 | 15 | Partner |
| S4 | Trading exercices | `S4-trading-exercices/` | ~871 | 0 | Partner |

Le decompte exact de slides se fait au runtime Slidev (les separateurs `---` incluent aussi les frontmatter locaux des layouts custom). Lancer le serveur pour voir le compteur pagine.

## Cross-references slides <-> notebooks

Chaque deck pointe vers les notebooks Jupyter pertinents dans `MyIA.AI.Notebooks/` :

| Deck | Notebooks references | Type |
|------|----------------------|------|
| 01 Introduction | (transversal) | Vue d'ensemble |
| 02 Resolution | `Search/`, `Sudoku/` | Demo directe |
| 03 Logique | `SymbolicAI/`, `Lean/` | Demo directe |
| 04 Probabilites | `Probas/`, `Infer/` | Demo directe |
| 05 Theorie des jeux | `GameTheory/` | Demo directe |
| 06 Apprentissage | `ML/`, `RL/` | Demo partielle |
| 07 Elargissements | (transversal) | References |
| 08 IA Generative | `GenAI/` | Demo riche |
| 10 Audio IA | `GenAI/Audio/` | Demo riche |
| S1 Argumentation | `SymbolicAI/ArgumentAnalysis/` | Demo directe |
| S2 IA exploratoire | `Search/`, `Sudoku/`, `SymbolicAI/` | TP pratique |
| S3 Acculturation | (transversal) | Vulgarisation |
| S4 Trading algo | `QuantConnect/` | Demo directe (notebooks et stratégies QuantConnect) |

## Structure par deck

```
slides/
  package.json               # Slidev CLI + theme-default + playwright-chromium
  theme-ia101/               # Theme Slidev partage (layouts, styles, composants Vue)
    index.ts
    layouts/                 # cover, section, questions, image-overlay, dense, two-cols
    styles/
    package.json
  _tools/                    # Scripts utilitaires PPTX + Playwright (actifs)
    slide_tools.py           # Extraction PPTX (texte, images, inventaire) -- sert `batch_extract_all`
    batch_extract_all.py     # Extraction batch des 12 decks
    render_deck.py           # Capture Playwright slide-par-slide (1440x900, headless)
    extract_animations.py    # Extracteur d'animations PPTX -> JSON (reconstruit v-click Slidev)
    slide_inventory.py       # Inventaire batch de presentations etudiantes (.pptx/.pdf/.odp)
  XX-nom-du-deck/
    slides.md                # Source Slidev (livrable principal, commite)
    images/                  # Images referencees par slides.md (commite)
    pptx-reference/          # Renders PNG du PPTX d'origine pour audit visuel (commite)
    analysis/                # Sortie des audits (mapping, visual-audit) :
                             # regeneree a la demande par slide-analyzer, non
                             # commitee (vague 2026-04/05 retiree, #11508 L6)
    public/                  # Assets statiques Slidev (optionnel)
```

## Pipeline de conversion (historique)

Les decks 01-08 et S1-S3 ont ete convertis depuis des PPTX originaux en plusieurs
temps (post-#21318 : les scripts `pptx_to_marp.py`, `marp_to_slidev.py`,
`compare_marp_pptx.py` et le config `.marprc.yml` ont ete retires -- Marp
n'etait plus utilise pour editer, et le depot est Slidev-first) :

1. **PPTX -> Marp** (supprime) : `_tools/pptx_to_marp.py` (extraction texte + images + inventaire)
2. **Marp -> Slidev** (supprime) : `_tools/marp_to_slidev.py` (normalisation frontmatter, conversion layouts, migration theme `ia101.css` vers `theme-ia101/`)
3. **Relecture qualitative** : hierarchie des puces, eclatement des slides denses, cross-references notebooks, enrichissement textuel
4. **Audits visuels PPTX <-> Slidev** : mapping manuel + verification sk-agent glm-4.6v + screenshots Playwright par slide

Le seul `slides.marp.md` residuel est `slides/S4-trading-algorithmique/_archive/slides.marp.md` (porte par le repertoire `_archive/`, header de disposition per la convention `_archive-convention.md` -- les 11 autres ont ete retires dans la mesure ou Slidev est canonique). Pour tout nouveau deck PPTX : `slide_tools.py extract` (PPTX -> assets) + `extract_animations.py` (animations JSON) puis ecriture directe en `slides.md` Slidev.

## Audits visuels

Chaque deck critique (cours imminent) fait l'objet d'un audit visuel strict :
- **Mapping PPTX <-> Slidev** : paires de titres, SPLIT/MERGE/MISSING/EXTRA
- **Vision compare** : `mcp__sk-agent__call_agent` (model `glm-4.6v`) avec screenshots cote-a-cote
- **Screenshots Playwright** : `?clicks=99` pour capturer le contenu complet apres toutes les animations
- **Rapport** : `<deck>/analysis/visual-audit-deck<NN>.md` avec verdict par slide (MATCH / PARTIAL / DIFFERENT)

Regles de base pour les images et le layout :
- Zero image mal taillee (ratio respecte, pas d'ecrasement ni d'etirement)
- Zero superposition texte/image
- Zero overflow (contenu coupe en bas = rejet)
- Positionnement explicite (top/right/width documentes, jamais par defaut)
- Coherence visuelle inter-slides

## Decisions de conception

- **Slidev** (Markdown + Vue) : hot-reload, layouts custom, composants Vue pour interactivite, export HTML/PDF
- **Theme-ia101 partage** : coherence visuelle entre tous les decks
- **Images en overlay** : layout `image-overlay` pour les slides image-dominantes, jamais en colonne droite (convention issue #221, confirmee 5+ fois)
- **Slides "Questions?"** conservees comme pauses respiratoires entre sections
- **PPTX-reference en `.gitignore` ou committe** selon le deck : les renders PNG servent a l'audit visuel
- **Cross-references notebooks** : chaque deck termine ses sections par un lien vers le notebook Jupyter correspondant

## Invariants Slidev (regression-prone)

Bugs silencieux observes sur le parser Slidev — a respecter strictement pour eviter les regressions.

### Frontmatter par slide : **pas de ligne vide** entre `---` et la cle `layout:`

**Probleme** : une ligne vide entre le separateur `---` et `layout: <name>` casse le parser YAML. Slidev rend alors `layout: section` comme texte litteral dans le body et la slide apparait vide / cassee.

**Forme correcte** :

```markdown
---
layout: section
---

# Plan du cours

...
```

**Forme cassee** (a ne JAMAIS faire) :

```markdown
---

layout: section
---
```

**Detection** : `grep -nP "^---$\s*\n\s*\nlayout:" slides/<deck>/slides.md` (multiline mode).

**Incident** : 2026-05-17 deck `03-logique` slide 2 (TOC) avait cette regression — corrigee dans PR #1239 (cours EPITA TODAY).

### Layout `image-overlay` (HARD, issue #221)

Images pleine-largeur : layout `image-overlay` avec texte par-dessus, **JAMAIS** en colonne droite (`two-cols` avec image a droite). Convention confirmee 5+ fois.

### Minification CSS : `magic-string` 1.4.3 casse le build des decks

**Symptome** : `slidev build` echoue sur chaque deck avec `Invalid token in pseudo element: Dimension 1.5rem`, leve par lightningcss (le minifieur CSS par defaut de Vite 8).

**Cause amont**, ni Slidev ni le theme : depuis `magic-string` **1.4.3** (publiee le 2026-10-05), `@unocss/transformer-directives` reecrit en double, en fin de fichier, les declarations qu'il a inserees quand le fichier contient aussi une regle vide a nettoyer (unocss/unocss#5373, correctif propose #5375 ; cote Slidev slidevjs/slidev#2768).

**Reparation** : le correctif amont unocss/unocss#5375 (`overwrite()` au lieu de `update()`) est paru dans UnoCSS **66.11.0** (publiee le 2026-10-12), tiree par le lockfile depuis le retrait de l'override -- `magic-string` resout de nouveau en 1.4.3 sans casser le build. Historique des parades : `build.cssMinify: false` dans un `vite.config.ts` du theme (#19981, retire avec le fichier : il desactivait la minification de tout le site construit pour masquer une dependance fautive), puis l'override `"magic-string@^1": "1.4.2"` dans `slides/package.json` (#20060), retire quand le correctif est arrive (suivi dans #20051). Le defect revient si une version d'UnoCSS anterieure a 66.11.0 reentre dans l'arbre : symptome et tickets ci-dessus.

**Ou vit un `vite.config.*`** : Slidev ne lit un `vite.config.*` que dans ses **racines** (le theme, les addons, la racine du deck) -- un `slides/vite.config.ts` serait **ignore**. Une configuration destinee aux 19 decks vit donc dans le theme (`theme-ia101/`), jamais a la racine de `slides/`. Verifie a nouveau le 2026-12-09 : une configuration deposee dans `slides/` n'est pas chargee (aucun effet mesurable), celle deposee dans un dossier de deck l'est.

### Plusieurs decks en parallele : un cache Vite par port (`EPERM ... deps_temp_*`)

**Symptome** : au lancement d'un second ou troisieme deck, le serveur affiche

```
[vite] (client) error while updating dependencies:
Error: EPERM: operation not permitted, rename
  '...\node_modules\@slidev\cli\node_modules\.vite\deps_temp_c0e1169f' -> '...\.vite\deps'
```

et laisse derriere lui des dossiers `deps_temp_*` orphelins.

**Cause** : des que Slidev se croit installe globalement -- ce qui est notre cas, le binaire vivant sous `slides/node_modules` -- il **force** `cacheDir` sur `node_modules/@slidev/cli/node_modules/.vite`. Tous les serveurs lances depuis `slides/` partagent donc le meme dossier d'optimisation ; sur Windows, deux re-optimisations simultanees se disputent le renommage `deps_temp_*` -> `deps`. Mesure du 2026-12-09 : trois decks servis en parallele, quatre `deps_temp_*` orphelins.

**Reparation** : `theme-ia101/vite.config.ts` fixe un `cacheDir` **derive du port** (`node_modules/.vite-deck-<port>`), donc un cache par serveur ; relancer un deck sur le meme port reutilise le sien. Verifie sur deux serveurs concurrents lances avec `--force` : deux caches distincts, zero `EPERM`. La configuration est empaquetee par Vite, donc `import.meta.url` y designe le bundle et non le fichier : la racine se derive de l'argument d'entree (`process.argv`), pas de `import.meta`.

### `Failed to patch FloatingVue ... reading 'Popper'` au chargement

**Symptome** : chaque page de deck affiche une erreur console, sans effet visible sur le rendu :

```
Failed to patch FloatingVue TypeError: Cannot read properties of undefined (reading 'Popper')
  at .../@shikijs/vitepress-twoslash/dist/client.mjs
```

**Cause amont**, ni nos decks ni le theme : `@slidev/client` importe le client `@shikijs/vitepress-twoslash` et l'installe a chaque demarrage ; jusqu'a la 4.5.0, ce client patche le composant `VMenu` de floating-vue via `components.Popper.extends`, une forme que **floating-vue 5** (bati sur `@floating-ui`) n'expose plus. L'erreur est **rattrapee** : le patch de glisser-deposer ne s'applique pas, le deck s'affiche normalement. Aucun deck n'utilise twoslash.

**Reparation** : `@shikijs/vitepress-twoslash` **4.6.1** reecrit ce patch sur `this.$refs.popper`, compatible floating-vue 5 ; le paquet est epingle a cette version dans `slides/package.json` (la plage declaree par Slidev, `^4.4.3`, l'autorisait deja). Verifie : 0 erreur console au chargement du deck 05, 122 messages sans erreur.

**Reste a faire** : la correction ne s'applique qu'aux serveurs **relances** (le client est lu au demarrage) ; un serveur deja ouvert garde la version precedente jusqu'a son prochain lancement.

### Verification visuelle obligatoire avant merge

- Lancer `npx slidev slides.md --port 30XX` localement
- Capture Playwright `?clicks=99` sur les slides modifiees (post-animations)
- Audit `<deck>/analysis/visual-audit-deck<NN>.md` mis a jour si regression detectee
