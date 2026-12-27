# Decision Index — palier `4-9B` : autorégressif local sur le banc typé

> **Statut** : volet A de #28972, Pli 2 de #18204. Mesure faite le **2026-11-30** sur `myia-po-2023`, RTX 3090 24 Go (`cuda:0`, 22,8 Go libres), avec `PelaAI/KnowLine-4B-Gen5.5` (4,21 milliards de paramètres servis par `AutoModelForCausalLM`, BF16).
> **Comparaison** : même banc typé que [Texte-03b-Typed_Decisions_System1-Python.ipynb](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-03b-Typed_Decisions_System1-Python.ipynb) : 48 tickets, split déterministe train/cal/test = 24/12/12. Le banc et les métriques Brier/ECE sont importés des organes existants, pas réimplémentés.
> **Agrégat** : [`decision_local_2026-11-30.json`](../../scripts/results/decision_local_2026-11-30.json). **Carnet exécuté** : [Texte-03e-DecisionAutoregressive-Comparaison-Python.ipynb](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-03e-DecisionAutoregressive-Comparaison-Python.ipynb).

## Verdict en une phrase

Sur l'unique exécution mesurée, KnowLine-4B obtient **0,583 d'exactitude** sur les 12 tickets de test du banc typé (à égalité avec `jevlike`, sous `kev 0.8B` à 0,917), et **0,833** sur les 78 cas du banc tiers v1 (plancher majoritaire 0,333) ; la calibration s'améliore en ECE après température (0,377 → 0,214), tandis que Brier se dégrade (0,530 → 0,560) et NLL s'améliore légèrement (1,053 → 1,032). Le verdict reste **INCONCLUSIVE** : 12 tickets de test, une seule exécution, pas de multi-seed ni de test de Diebold–Mariano.

## 1. Organes et méthode

- **Banc typé** : `scripts/genai-stack/typed_decisions.py` — importe `CLASSES`, `TICKETS`, `Question`, `CHOICE` et `load_bench`. Il fournit les mêmes 48 tickets et le même split que 03b.
- **Calibration** : `scripts/genai-stack/decision_local_check.py` — `brier` et `ece` sont importés et adaptés aux matrices de probabilités du carnet. `nll` est défini localement, car l'organe ne l'expose pas.
- **Licence et fiche du modèle** : `scripts/genai-stack/decision_index_report.py --licenses --top 5` a été rejoué au moment de la mesure. Sa sortie inclut `PelaAI/KnowLine-4B-Gen5.5`, licence `apache-2.0`, poids indiqués `4.66 B`, et les voies `vLLM, llama.cpp (quantifie)`. L'exécution effective du carnet a chargé **4,21 milliards** de paramètres selon `model.parameters()` ; ces deux nombres proviennent de méthodes/sources différentes et ne sont pas confondus.
- **Scoring** : quatre classes fermées ; un passage par option, somme des log-probabilités, sans génération. Les scores bruts sont conservés pour appliquer correctement la température avant softmax.
- **Température** : grille de 100 valeurs entre 0,05 et 5,0 ; choix par NLL sur les 12 tickets de calibration uniquement. Le jeu de test n'intervient pas dans ce choix.
- **Latence** : chronométrage local sur les 12 tickets de test ; **4 passages/ticket, calcul seul, sans réseau**. Cela inclut l'appel du tokenizer et les passes du modèle, mais pas le chargement du modèle. C'est une **mesure de poste**, propre à la carte et à la date de la mesure (valeur dans la table ci-dessous) — pas un invariant de la méthode : la cellule de mesure du carnet l'affiche, la prose du carnet lui renvoie sans la recopier, et c'est cette fiche qui la consigne.

## 2. Résultats mesurés

### Banc typé (12 tickets de test)

| Famille | T | Exactitude brute | NLL avant → après | Brier avant → après | ECE avant → après | Latence locale |
|---|---:|---:|---:|---:|---:|---:|
| KnowLine-4B | 2,35 | 0,583 | 1,053 → 1,032 | 0,530 → 0,560 | 0,377 → 0,214 | 982,8 ms/ticket |

« Avant » signifie distribution à T=1 ; « après » signifie la température choisie sur le jeu de calibration. L'exactitude rapportée est celle du classement brut (inchangée par la température positive).

### Banc tiers hors domaine v1

| Banc | Cas | Exactitude | Plancher majoritaire |
|---|---:|---:|---:|
| classifier-benchmark v1, commit `afb83bee3b74064ae5a5d58c05b352a8d0ef7240` | 78 | 0,833 | 0,333 |

Le carnet vérifie le digest canonique du banc avant l'évaluation ; la sortie d'exécution rapporte `sha256 22342af4e2c68f02…` conforme, 8 tâches et 78 cas. Le chemin des tâches est un téléchargement depuis le commit épinglé, et le digest couvre la représentation canonique des tâches.

### Comparaison indicative avec 03b

| Référence 03b | Exactitude publiée dans la cellule de comparaison | KnowLine-4B |
|---|---:|---:|
| Témoin TF-IDF | 0,500 | 0,583 |
| Qwen2.5-0.5B gelé | 0,500 | 0,583 |
| jevlike | 0,583 | 0,583 |
| laya | 0,833 | 0,583 |
| von | 0,750 | 0,583 |
| kev 0.8B | 0,917 | 0,583 |

Ces valeurs sont reprises de la cellule de comparaison de 03b ; elles ne constituent pas une nouvelle re-exécution des baselines dans ce carnet. Avec seulement 12 exemples de test, aucun écart ne justifie à lui seul une conclusion statistique sur la supériorité d'une famille.

## 3. Ce que la mesure établit — et n'établit pas

- Sur ce petit banc, KnowLine-4B est au niveau de `jevlike` en exactitude brute, et sous `laya`, `von` et `kev 0.8B` selon les valeurs de comparaison de 03b.
- La température améliore l'ECE et la NLL, mais **pas le Brier**. Il serait inexact de dire que toute la calibration s'améliore.
- L'exactitude hors domaine mesurée est supérieure au plancher majoritaire ; cette seule tranche ne démontre pas une généralisation robuste.
- Le résultat est **INCONCLUSIVE**, pas BEATS ni NO BEATS : échantillon de test de 12, une seule exécution, pas de multi-seed ni de test apparié.
- Le score du banc tiers porte sur la version épinglée du jeu, pas sur les scores propriétaires de l'index. Les mesures ne reproduisent pas le score public de l'index.
- Le candidat mesuré est un **4B**. Aucun modèle 9B n'est mesuré dans ce carnet ; aucune conclusion sur le palier 9B n'en découle.

## 4. Reproduction

Depuis la racine du dépôt, avec le noyau Python canonique, CUDA et les dépendances de `transformers` installées :

```bash
python -m papermill \
  MyIA.AI.Notebooks/GenAI/Texte/Texte-03e-DecisionAutoregressive-Comparaison-Python.ipynb \
  /tmp/03e-executed.ipynb \
  --cwd . -k python3
```

Le modèle est téléchargé depuis Hugging Face si absent du cache ; la sonde `decision_index_report.py --licenses` interroge l'API Hugging Face. La mesure nécessite donc l'accès réseau au premier chargement et pour le re-jeu de la sonde de licence. L'exécution mesurée a pris environ 4 min 40 s, incluant le démarrage du noyau et les appels réseau.

## 5. Empreintes SHA-256

Empreintes des trois artefacts utilisés pour la tranche de ce livrable :

| Artefact | SHA-256 |
|---|---|
| Carnet 03e exécuté (source et outputs committés) | `cbe61847fb6a4456481f04a248b051cf8b376aea0de55c154951446672c48ec0` |
| Agrégat `scripts/results/decision_local_2026-11-30.json` | `6b0a5ab66f56b2da5cff161f9317e42b03cd85c6cda0f9ab3ff3407ca0d795f5` |
| `classifier-benchmark/cases/v1.toml` | `90c16ab8c8fc87641b39de1336bd14ed254298ab9d91f496e09a3607d3747360` |

L'identifiant du commit du banc tiers et le digest canonique vérifié par le carnet sont distincts du SHA-256 du fichier TOML brut ci-dessus.

## 6. Voir aussi

- [decision-models-4b-local-verification.md](decision-models-4b-local-verification.md) — service de `eljiwo/jiwo-4b`, mesure séparée sur 900 items d'une tranche reconstruite.
- [decision-models-local-verification.md](decision-models-local-verification.md) — palier 0.8B.
- [decision-models.md](decision-models.md) — relevé de l'index et licences.
- [Texte-03b-Typed_Decisions_System1-Python.ipynb](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-03b-Typed_Decisions_System1-Python.ipynb) — banc typé de référence.
