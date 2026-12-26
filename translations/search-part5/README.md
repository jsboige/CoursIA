# CSV de synchro traduction — série Search/Part5-Frontieres

**Statut** : pivot créé pour combler le trou de couverture de `Search/Part5-Frontieres/`
(28 carnets sans aucune ligne de pivot) — #30933 « l'affectation des pivots aux séries
est fausse sur Search ». Phase 2 rollout (Epic #4957 / #1650), infrastructure i18n.

## Couvert

| Fichier | Série | Notebooks | Cellules |
|---------|-------|-----------|----------|
| [`search-part5.csv`](search-part5.csv) | `MyIA.AI.Notebooks/Search/Part5-Frontieres/` | 28 (mesuré 2026-12-12 — le compte courant vit dans le CSV) | 1014 (markdown + code, 29 colonnes) |

La série couvre les carnets de **frontières** du cours de recherche : audits de garanties
(approximation, MAPF, covering arrays, learning-to-branch, SALBP, assemblage orbital),
problèmes combinatoires avancés (coloration d'arêtes de Tutte, factorio-balancer,
enchères combinatoires WDP/VCG, neural diving, dette d'abstraction, word problem,
RCPSP).

**Schéma** : 29 colonnes (#4957 §1). `src_lang=fr`, `src_hash` (sha256-16) + `text_fr`
remplies ; colonnes cibles (`text_en/es/ar/fa/zh/ru/pt`) vides pour le moteur T3
Argumentum (#1650 Phase 1). État **pre-T3** : le pivot `fr` seul est rempli.

## Affectation (arbitrage #30933)

Ce pivot est le **seul** pivot de la partie `Part5-Frontieres`. La déclaration
CSV → série vit dans [`translations/PERIMETER.md`](../PERIMETER.md), section
« Affectation des pivots aux séries de carnets — Search ».

## Régénération

```bash
# Depuis la racine du dépôt :
python scripts/translation/extract_cells_to_csv.py \
    MyIA.AI.Notebooks/Search/Part5-Frontieres/ \
    -o translations/search-part5/search-part5.csv
```

L'extraction est **déterministe byte-identique** (même ordre de notebooks, mêmes hash
sha256-16 sur texte normalisé) — re-exécuter produit le même CSV.

## Vérification de drift (T2)

```bash
python scripts/translation/check_translation_sync.py translations/search-part5/
```

Résultat à la création : `OK : 1 CSV vérifié(s), 0 drift` (IN_SYNC par construction ;
`fr` 100 %, cibles 0 %).

## Voir aussi

- Issue #30933 — l'affectation des pivots aux séries est fausse sur Search
- `translations/search-part1/README.md` — série Search/Part1-Foundations
- `translations/search-applications/README.md` — série Search/Part3-Cas-pratiques
- `translations/PERIMETER.md` — matrice langues + affectation des séries Search
- `scripts/translation/README.md` — scripts T1+T2
