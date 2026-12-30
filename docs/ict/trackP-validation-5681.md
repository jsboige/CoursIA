# Track P — validation des traces J-Lens committées et témoin de différence

> **Objet.** Les deux traces J-Lens Track P committées dans la série ICT
> (`MyIA.AI.Notebooks/IIT/ICT-Series/traces/ict_trackP_jlens_layer16_{trained,control}.npz`),
> leur conformité au contrat de schéma, leur reproductibilité, et ce que leur
> comparaison mesure exactement.
>
> **Issue de rattachement.** #5681 (ICT-24, axe persona Track P).
> **Statut.** Document de contrôle — il décrit des mesures reproductibles, il
> ne revendique aucun résultat d'interprétation.

## 1. Ce que sont les deux traces

| Champ | Valeur |
|---|---|
| modèle | `Qwen/Qwen3.5-4B` (base) |
| couche | 16 |
| `k` (top-k des directions J) | 50 |
| `lens_repo` / fichier | `neuronpedia/jacobian-lens` / `qwen3.5-4b/jlens/Salesforce-wikitext/Qwen3.5-4B_jacobian_lens.pt` |
| `lens_fit_n` | 417 |
| `d_sae` | 248 320 |
| personas | 5 (`persona_cautious`, `persona_casual`, `persona_devil`, `persona_enthusiastic`, `persona_formal`) × 4 prompts = **20 panneaux** |
| positions capturées | **1 002** par variante |
| readout | `topk_token_logits` — `jlens.apply` → logits de l'unembedding **de base** → top-k des logits par position |

## 2. L'organe : la lecture n'est pas réimplémentée

`ict/jlens_trackP_traces.py::load_traces` porte déjà :

* la garde anti-mélange du tête-à-tête #5681 — une trace portant
  `meta["lens"] == "sae"` est **refusée**, une fixture dont
  `meta["track"]` commence par `"S"` est **refusée** (Track S = 9B-Base,
  structure ; substrats non comparables) ;
* la validation du contrat de trace v1 (`ict/trace_contract.py`,
  `instrument="jlens_trackp"`).

Le script `MyIA.AI.Notebooks/IIT/ICT-Series/scripts/validate_trackP_traces.py` (ajouté le 2026-12-28)
**consomme** cet organe : il vérifie le schéma au-dessus de lui (personas
annoncés, indexation des prompts, forme `(T, k)` des panneaux, ids dans le
vocabulaire, vals décroissantes par rang, identité de lecture) et calcule le
témoin de différence. Aucun contrôle n'est rejoué ailleurs.

```bash
python scripts/validate_trackP_traces.py \
  traces/ict_trackP_jlens_layer16_trained.npz \
  traces/ict_trackP_jlens_layer16_control.npz
```

Code de sortie `0` si toutes les traces passent, `1` sinon. Les témoins sont
dans `MyIA.AI.Notebooks/IIT/ICT-Series/tests/test_validate_trackP_traces.py` (13 tests, GPU-free : positif sur
les deux traces committées, refus SAE, refus Track S, refus panneau incomplet,
forme incohérente avec `k`, vals non décroissantes, ids hors vocabulaire,
contrôle d'identité, témoin de différence).

## 3. Reproductibilité (mesurée le 2026-12-28, GPU 2 — RTX 4090)

Rejeu de `MyIA.AI.Notebooks/IIT/ICT-Series/scripts/extract_jlens_trackP_traces.py --stage full` séparément
pour chaque variante : dans chaque cas, **les tableaux sont identiques** au
`.npz` committé correspondant, clé par clé ; seul `__meta__` diffère, et
uniquement par le champ `date`. `trained` et `control` sont deux conditions
distinctes : `control` permute les lignes d'embeddings d'entrée (voir §5), ce
n'est pas attendu qu'il reproduise les tableaux de `trained`.

| Variante | Durée | Pic vram | Positions |
|---|---|---|---|
| `trained` | 31 s | 8,0 Go | 1 002 |
| `control` | 30 s | 8,0 Go | 1 002 |

Les deux `.npz` committés (23/12) sont donc **reproductibles** ; les
réécrire n'apporterait rien.

## 4. L'espace lu est le vocabulaire

Le readout est un **top-k de logits de token** appliqué à l'unembedding du
modèle de base : `d_sae = 248 320` est la **taille du vocabulaire**, et
`topk_ids` contient des **identifiants de token**, pas des directions. La
géométrie lue par ces traces est donc une géométrie **dans l'espace des
tokens** : deux positions peuvent être proches parce que leurs tokens
proches le sont dans l'embedding de base, sans que cela dise quoi que ce soit
d'un espace de concepts. Toute lecture « sémantique » d'un panel persona doit
porter cette restriction.

## 5. Témoin de différence — ce que la comparaison mesure

Mesuré par le script sur 1 002 positions appariées :

| Quantité | Valeur |
|---|---|
| Jaccard moyen des ensembles de top-50 ids | **0,00053** |
| Cosinus moyen des vals alignées par rang | **0,99905** |
| Accord du top-1 | **0,004** (0,4 %) |

**Ce que « control » est.** Ce n'est pas une autre variante de prompt :
`--variant control` applique une **permutation seedée des lignes d'input
embeddings** (`MyIA.AI.Notebooks/IIT/ICT-Series/scripts/extract_jlens_trackP_traces.py:218-219` et `277-278`).
C'est un **contrôle nul**.

**Lecture.** La permutation change **quels** tokens sont désignés (Jaccard
quasi nul, top-1 inversé sur 99,6 % des positions) **sans** changer l'échelle
du profil de logits (cosinus 0,999). Ce n'est pas un artefact d'exactitude
numérique : l'écart top1–top2 médian est de 0,625 (`trained`) et 0,4375
(`control`), et seules 3,9 % / 4,8 % des positions présentent un écart
inférieur à 1e-3.

**Portée.** Ces traces établissent la **sensibilité** du readout J-Lens à une
permutation des embeddings d'entrée. Elles n'établissent **pas** de géométrie
de persona : le panel persona compare des prompts conditionnés **au sein**
d'une même variante, pas `trained` contre `control`.

## 6. Ce que la livraison ne fait pas

* elle ne réécrit pas les `.npz` committés (contenu identique) ;
* elle n'ajoute aucune mesure d'interprétation : les trois quantités du §5
  sont des **témoins de contrat et de différence**, pas des indicateurs de
  performance ;
* elle ne modifie ni l'organe `ict/jlens_trackP_traces.py` ni le contrat v1.
