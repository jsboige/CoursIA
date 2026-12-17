# Catalogue des configurations de formalisation d'openai/math (lean/ComparatorChallenges)

> REFERENCE — catalogue mesuré le 2026-12-17 (UTC) — openai/math, branche main, commit d8a83e95f2784780115951f4e26343f0de305676

Issue #32477, extension de [#31557](https://github.com/jsboige/CoursIA/issues/31557), voisine de [#31509](https://github.com/jsboige/CoursIA/issues/31509). Ce document publie le catalogue entier des configurations de comparaison de `lean/ComparatorChallenges/` du dépôt public `openai/math` (branche `main`) : pour chacune, le module d'énoncé (`challenge_module`, Formal Conjectures), le module de solution (`solution_module`, `OAI.*` sauf une exception mesurée) et sa citation ou non dans `status.main_results` de `lean/formalization.yaml`.

[#31557](https://github.com/jsboige/CoursIA/issues/31557) décrit le mécanisme sur un cas (`ComparatorChallenges/SmoothPoincare.json`) et [#31509](https://github.com/jsboige/CoursIA/issues/31509) traite le corpus d'énoncés voisin (PaperLib) : ce document ne reprend ni l'un ni l'autre, il ajoute le catalogue complet et l'écart mesuré entre le YAML et le dossier.

## Date de mesure et méthode

Toutes les valeurs publiées ici ont été mesurées le 2026-12-17 (UTC), entre 11:30Z et 11:35Z, sur le dépôt public `openai/math`, branche `main`.

- Commit de `main` au moment de la mesure : `d8a83e95f2784780115951f4e26343f0de305676` (date de commit 2026-12-15T07:46:08Z), lu par `GET /repos/openai/math/commits/main` et retrouvé identique dans le clone sparsifié.
- `lean/formalization.yaml` : 105 480 octets, 105 417 caractères, sha256 `b7362984a64ee01c1574a3affa888b77318134f3fbdcba915e624282c4e573a9` (empreinte identique par l'API et par le clone), `version: v0.4`.

### Appels

Lecture par l'API GitHub (`api.github.com`) avec le jeton `GITHUB_TOKEN` (en-tête `Authorization: Bearer`) :

| Appel | Objet | Résultat |
|---|---|---|
| `GET /repos/openai/math/contents/lean/ComparatorChallenges?ref=main` | listing du dossier | 916 entrées, une seule page (sous le plafond de 1 000) |
| `GET /repos/openai/math/contents/lean/ComparatorChallenges/HodgeConjectureCMAbelianVarieties?ref=main` | listing du dossier imbriqué | 6 entrées : `CM.lean`, `Challenge.lean`, `Solution.lean`, `NOTICE`, `main.json`, `HodgeConjecture/` (dossier) |
| `GET /repos/openai/math/contents/lean/formalization.yaml?ref=main` | YAML en base64 | 105 480 octets décodés |
| `GET /repos/openai/math/contents/lean/ComparatorChallenges/<Nom>.json?ref=main` | une configuration par appel | 457 JSON au premier niveau (286 à 1 518 octets) + 1 JSON imbriqué (`HodgeConjectureCMAbelianVarieties/main.json`, 400 octets) = 458 |
| `GET /repos/openai/math/contents/lean/ComparatorChallenges/<Nom>.lean?ref=main` | lecture des `.lean` pour l'en-tête de droits | 460 fichiers `.lean` (457 au premier niveau + `CM.lean`, `Challenge.lean`, `Solution.lean` du dossier imbriqué) |
| `GET /repos/openai/math/git/blobs/<sha>` (`Accept: application/vnd.github.raw`) | `EditApproximation.lean` (1 426 542 octets) : `contents` répond `encoding: none` au-delà de 1 Mo | 1 fichier |

Total : 922 appels (461 pour le listing, le YAML et les 458 JSON ; 461 pour les `.lean` : 460 `contents` + 1 `git/blobs`), sous le plafond de 5 000 requêtes par heure.

Champs lus : dans le YAML, `sources`, `status.scope`, `status.main_results[].comparator_config` (les trois clés de chaque entrée sont `comparator_config`, `declaration` et `file`), `review.status`, `version` ; dans chaque JSON, `challenge_module` et `solution_module`, et le relevé des autres clés ci-dessous.

### Champs des JSON de configuration

| Clé | Fichiers sur 458 | Type |
|---|---|---|
| `challenge_module` | 458 | chaîne |
| `solution_module` | 458 | chaîne |
| `theorem_names` | 458 | liste |
| `permitted_axioms` | 458 | liste |
| `definition_names` | 452 | liste |
| `enable_nanoda` | 448 | booléen |
| `solution_imports` | 1 | liste |

Aucun JSON ne manque de `challenge_module` ni de `solution_module` : 0 sur 458 pour chacun des deux champs. Les 458 `challenge_module` sont distincts : `ComparatorChallenges.<Nom>` pour les 457 configurations du premier niveau (0 écart avec le radical du fichier) et `ComparatorChallenges.HodgeConjectureCMAbelianVarieties.Challenge` pour la configuration imbriquée. Les 458 `solution_module` comptent 451 valeurs distinctes ; 457 commencent par `OAI.` et 1 non (`ComparatorChallenges.HodgeConjectureCMAbelianVarieties.Solution`, configuration imbriquée).

## Comptes mesurés le 2026-12-17 (UTC)

| Grandeur | Valeur | Méthode |
|---|---|---|
| entrées du listing `lean/ComparatorChallenges` | 916 (915 fichiers, 1 dossier) | `contents` du dossier |
| fichiers `.json` / `.lean` au premier niveau | 457 / 457 | listing |
| paires `.json` / `.lean` de même radical | 457 (0 JSON sans `.lean`, 0 `.lean` sans JSON) | listing |
| autre fichier | `README.md` | listing |
| dossier imbriqué | 1 : `HodgeConjectureCMAbelianVarieties/` | listing |
| configurations (`.json`) du catalogue | 458 = 457 + `HodgeConjectureCMAbelianVarieties/main.json` | listing + listing du dossier imbriqué |
| sources (`sources`) | 200 | `yaml.safe_load` |
| entrées `status.main_results` | 293 | `status.main_results` |
| `comparator_config` distincts | 231 | `status.main_results[].comparator_config` |
| configurations citées au moins une fois | 231 | appariement des chemins |
| configurations non citées | 227 | appariement des chemins |
| configurations citées plus d'une fois | 33 | décompte des citations |
| `status.scope` | `Partial progress.` | champ du YAML |
| `review.status` | `unchecked` | champ du YAML |
| JSON sans `challenge_module` | 0 sur 458 | lecture des 458 JSON |
| JSON sans `solution_module` | 0 sur 458 | lecture des 458 JSON |
| `solution_module` hors `OAI.*` | 1 sur 458 : `ComparatorChallenges/HodgeConjectureCMAbelianVarieties/main.json` | lecture des 458 JSON |

## L'écart 293 / 231 / 458

- `status.main_results` compte **293 entrées** qui citent **231 `comparator_config` distincts** ; ces 231 valeurs pointent toutes vers une configuration existante du dossier (0 valeur hors catalogue).
- Le dossier `lean/ComparatorChallenges/` compte **458 configurations** : 457 JSON au premier niveau et `HodgeConjectureCMAbelianVarieties/main.json`.
- **231 configurations sur 458** sont citées au moins une fois par `status.main_results` ; **227** ne sont citées par aucune entrée.
- Répartition des citations : 198 configurations citées 1 fois, 18 deux fois, 10 trois fois, 1 cinq fois, 4 six fois (198 + 36 + 30 + 5 + 24 = 293 entrées ; 33 configurations citées plus d'une fois).
- L'écart se lit tel quel : le YAML déclare 293 entrées de résultats principaux pour 231 configurations, et 227 des 458 configurations du dossier n'ont aucune déclaration dans `status.main_results`. Ce document ne comble pas cet écart par une supposition et n'extrapole aucun nombre de résultats formalisés au-delà de ce que le YAML déclare ; `status.scope` vaut `Partial progress.` et `review.status` vaut `unchecked`.

## Énoncé et solution : ce que le comparateur établit et ce qu'il n'établit pas

Chaque configuration JSON porte deux champs de module, repris tels quels dans le tableau du catalogue :

- `challenge_module` : le module Lean de l'énoncé (Formal Conjectures), par exemple `ComparatorChallenges.SmoothPoincare` ;
- `solution_module` : le module Lean de la solution, par exemple `OAI.AlgebraicGeometry.AbhyankarSathaye.Counterexample` (457 valeurs sur 458 commencent par `OAI.` ; la 458e est `ComparatorChallenges.HodgeConjectureCMAbelianVarieties.Solution`).

Le comparateur, pour un JSON de configuration, confronte l'énoncé du `challenge_module` à la solution du `solution_module` (les axiomes permis sont listés dans `permitted_axioms`). Le `README.md` du dossier donne la commande `lake env comparator ComparatorChallenges/QuasiRiemannHypothesis.json` (extrait attribué, `openai/math`, Apache-2.0).

- **La formalisation ne valide pas le PDF.** Une formalisation Lean d'un énoncé ne valide ni les affirmations ni la preuve du manuscrit ou du PDF dont l'énoncé est tiré ; aucune configuration n'a été compilée ni vérifiée ici.
- **Le comparateur ne relie pas l'énoncé Lean au manuscrit.** Il compare l'énoncé Lean (`challenge_module`) à une solution Lean (`solution_module`) ; il ne lit pas le manuscrit et n'établit aucun lien entre l'énoncé Lean et le texte du PDF.

## En-tête de droits : pas une propriété générale des fichiers de défi

Les 460 fichiers `.lean` des configurations ont été lus un par un par l'API (voir « Appels ») :

- 8 fichiers portent la ligne « Copyright 2025 The Formal Conjectures Authors » : `AlgebraicIndependenceEPi.lean`, `Beal.lean`, `ClassicalABC.lean`, `FermatLastTheorem.lean`, `FourExponentials.lean`, `RiemannZetaValues.lean`, `Schanuel.lean`, `TranscendentalExpExp.lean` ;
- 5 fichiers portent la ligne « Copyright 2026 The Formal Conjectures Authors » : `ExtendedRiemannHypothesis.lean`, `HodgeConjectureCMAbelianVarieties/Challenge.lean`, `SmoothPoincare.lean`, `SmoothPoincareClearing.lean`, `ZagierMZV.lean` ;
- 447 fichiers ne portent aucune ligne `Copyright`.

L'en-tête « Copyright 2025 The Formal Conjectures Authors » n'est donc pas une propriété générale des fichiers de défi : le catalogue ne le déduit pas pour un fichier non ouvert. Un fichier qui le porte, `lean/ComparatorChallenges/Schanuel.lean` (extrait court, `openai/math`, Apache-2.0, citation et non redistribution) :

```lean
/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
```

Un fichier qui ne le porte pas, `lean/ComparatorChallenges/PadicSchanuel.lean` (début du fichier, même attribution ; aucune ligne `Copyright` dans le fichier) :

```lean
module

public import Mathlib

/-! # The p-adic Schanuel theorem -/
```

Le dossier imbriqué `HodgeConjectureCMAbelianVarieties/` porte en outre un fichier `NOTICE` (« Copyright 2026 The Formal Conjectures Authors ») et le sous-dossier `HodgeConjecture/` (257 fichiers `.lean`, bibliothèque), qui n'entre pas dans le décompte des 460 fichiers ci-dessus.

## Deuxième voie de vérification (clone sparse)

Voie de contrôle, hors worktree et non commitée : clone partiel de `openai/math` dans un répertoire temporaire.

```sh
git clone --filter=blob:none --sparse https://github.com/openai/math.git /workspace/tmp_openai_math
git -C /workspace/tmp_openai_math sparse-checkout set --no-cone 'lean/ComparatorChallenges/' 'lean/formalization.yaml'
```

Le mode cone refuse `lean/formalization.yaml` (« is not a directory ») : `--no-cone` est nécessaire pour inclure le fichier.

Parcours du clone : 916 entrées, 457 `.json`, 457 `.lean`, 1 dossier imbriqué, 1 `README.md` ; YAML identique (sha256 `b7362984a64ee01c1574a3affa888b77318134f3fbdcba915e624282c4e573a9`) ; mêmes comptes : 200 sources, 293 entrées `status.main_results`, 231 `comparator_config` distincts, 231 configurations citées, 227 non citées. Les empreintes sha256 des 918 fichiers de configuration (458 JSON + 460 `.lean`) ont été comparées entre la voie API et le clone : 917 identiques par `contents`, 1 (`EditApproximation.lean`, 1 426 542 octets) par `git/blobs`, 0 écart.

## Commande rejouable

Le script ci-dessous (bibliothèque standard Python, `PyYAML`) interroge l'API GitHub sans argument (méthode de mesure) ou parcourt un clone sparse si on lui passe son chemin (seconde voie). Il imprime les comptes du tableau ci-dessus.

```sh
python3 replay_counts.py                    # API GitHub, GITHUB_TOKEN requis
python3 replay_counts.py /workspace/tmp_openai_math   # clone sparse local
```

```python
#!/usr/bin/env python3
"""Comptes du catalogue lean/ComparatorChallenges d'openai/math (branche main).

Sans argument : API GitHub (GITHUB_TOKEN requis) - methode de mesure.
Avec un chemin : clone sparse local (sparse-checkout lean/ComparatorChallenges
lean/formalization.yaml) - seconde voie de verification.
"""
import base64, json, os, sys, urllib.parse, urllib.request, yaml

API = 'https://api.github.com/repos/openai/math'
TOKEN = os.environ.get('GITHUB_TOKEN', '')


def api(url, raw=False):
    req = urllib.request.Request(url, headers={
        'Authorization': 'Bearer ' + TOKEN,
        'Accept': 'application/vnd.github.raw' if raw else 'application/vnd.github+json',
        'X-GitHub-Api-Version': '2022-11-28',
        'User-Agent': 'openai-math-catalogue',
    })
    with urllib.request.urlopen(req, timeout=120) as r:
        return r.read() if raw else json.load(r)


def read_bytes(url):
    d = api(url)
    if d.get('encoding') == 'base64':
        return base64.b64decode(d['content'])
    return api(API + '/git/blobs/' + d['sha'], raw=True)  # fichier > 1 Mo


def main():
    source = sys.argv[1] if len(sys.argv) > 1 else 'api'
    configs, subdirs = {}, {}
    if source == 'api':
        listing = api(API + '/contents/lean/ComparatorChallenges?ref=main')
        yml = read_bytes(API + '/contents/lean/formalization.yaml?ref=main')
        entries = [(e['name'], e['type'], e.get('url')) for e in listing]
        for e in listing:
            if e['type'] == 'file' and e['name'].endswith('.json'):
                configs[e['path'].split('lean/', 1)[1]] = json.loads(read_bytes(e['url']))
            elif e['type'] == 'dir':
                sub = api(e['url'])
                subdirs[e['name']] = [(x['name'], x['type']) for x in sub]
                for x in sub:
                    if x['type'] == 'file' and x['name'].endswith('.json'):
                        configs[x['path'].split('lean/', 1)[1]] = json.loads(read_bytes(x['url']))
    else:
        root = source.rstrip('/') + '/lean'
        yml = open(root + '/formalization.yaml', 'rb').read()
        base = root + '/ComparatorChallenges'
        entries = []
        for name in sorted(os.listdir(base)):
            p = base + '/' + name
            if os.path.isdir(p):
                entries.append((name, 'dir', p))
                subdirs[name] = [(n, 'dir' if os.path.isdir(p + '/' + n) else 'file')
                                 for n in sorted(os.listdir(p))]
                if 'main.json' in os.listdir(p):
                    configs['ComparatorChallenges/' + name + '/main.json'] = json.load(
                        open(p + '/main.json', encoding='utf-8'))
            else:
                entries.append((name, 'file', p))
                if name.endswith('.json'):
                    configs['ComparatorChallenges/' + name] = json.load(
                        open(p, encoding='utf-8'))

    files = [(n, t) for n, t, _ in entries if t == 'file']
    y = yaml.safe_load(yml)
    results = y['status']['main_results']
    cited = {r['comparator_config'] for r in results}
    paths = set(configs)
    print('source =', source)
    print('listing : entrees =', len(entries),
          '| .json =', sum(1 for n, _ in files if n.endswith('.json')),
          '| .lean =', sum(1 for n, _ in files if n.endswith('.lean')),
          '| autres =', [(n, t) for n, t in files if not n.endswith(('.json', '.lean'))])
    print('dossiers =', subdirs)
    print('configurations .json =', len(configs),
          '| sans challenge_module =', sum(1 for v in configs.values() if not v.get('challenge_module')),
          '| sans solution_module =', sum(1 for v in configs.values() if not v.get('solution_module')))
    print('yaml : sources =', len(y['sources']), '| status.main_results =', len(results),
          '| comparator_config distincts =', len(cited))
    print('configurations citees =', len(paths & cited), '| non citees =', len(paths - cited))
    print('solution_module hors OAI.* =', sorted(
        p for p in paths if not configs[p].get('solution_module', '').startswith('OAI.')))
    print('comparator_config hors catalogue =', sorted(cited - paths))


if __name__ == '__main__':
    main()
```

Sortie attendue en mode clone :

```text
source = /workspace/tmp_openai_math
listing : entrees = 916 | .json = 457 | .lean = 457 | autres = [('README.md', 'file')]
dossiers = {'HodgeConjectureCMAbelianVarieties': [('CM.lean', 'file'), ('Challenge.lean', 'file'), ('HodgeConjecture', 'dir'), ('NOTICE', 'file'), ('Solution.lean', 'file'), ('main.json', 'file')]}
configurations .json = 458 | sans challenge_module = 0 | sans solution_module = 0
yaml : sources = 200 | status.main_results = 293 | comparator_config distincts = 231
configurations citees = 231 | non citees = 227
solution_module hors OAI.* = ['ComparatorChallenges/HodgeConjectureCMAbelianVarieties/main.json']
comparator_config hors catalogue = []
```

Sortie attendue en mode API :

```text
source = api
listing : entrees = 916 | .json = 457 | .lean = 457 | autres = [('README.md', 'file')]
dossiers = {'HodgeConjectureCMAbelianVarieties': [('CM.lean', 'file'), ('Challenge.lean', 'file'), ('HodgeConjecture', 'dir'), ('NOTICE', 'file'), ('Solution.lean', 'file'), ('main.json', 'file')]}
configurations .json = 458 | sans challenge_module = 0 | sans solution_module = 0
yaml : sources = 200 | status.main_results = 293 | comparator_config distincts = 231
configurations citees = 231 | non citees = 227
solution_module hors OAI.* = ['ComparatorChallenges/HodgeConjectureCMAbelianVarieties/main.json']
comparator_config hors catalogue = []
```

Compte des en-têtes de droits, rejouable depuis le clone :

```sh
grep -l "Copyright 2025 The Formal Conjectures Authors" /workspace/tmp_openai_math/lean/ComparatorChallenges/*.lean | wc -l
grep -l "Copyright 2026 The Formal Conjectures Authors" /workspace/tmp_openai_math/lean/ComparatorChallenges/*.lean | wc -l
```

## Catalogue entier des 458 configurations

Une ligne par configuration `.json` du dossier `lean/ComparatorChallenges/`. La colonne « Configuration » est le chemin relatif à `lean/` (la valeur exacte de `comparator_config` dans `status.main_results` pour les configurations citées) ; « Citée » indique la présence d'au moins une entrée de `status.main_results` dont le `comparator_config` est ce chemin. `challenge_module` et `solution_module` sont les valeurs des champs homonymes du JSON, sans modification.

| Configuration | `challenge_module` | `solution_module` | Citée |
|---|---|---|---|
| `ComparatorChallenges/AbhyankarSathaye.json` | `ComparatorChallenges.AbhyankarSathaye` | `OAI.AlgebraicGeometry.AbhyankarSathaye.Counterexample` | oui |
| `ComparatorChallenges/AffineBernstein.json` | `ComparatorChallenges.AffineBernstein` | `OAI.Analysis.AffineBernstein.Main` | non |
| `ComparatorChallenges/AlgebraicIndependenceEPi.json` | `ComparatorChallenges.AlgebraicIndependenceEPi` | `OAI.NumberTheory.Transcendence.Exponential.EulerPi` | oui |
| `ComparatorChallenges/AlgebraicIndependenceExpPi.json` | `ComparatorChallenges.AlgebraicIndependenceExpPi` | `OAI.NumberTheory.Transcendence.Exponential.EulerPi` | oui |
| `ComparatorChallenges/AlgorithmicThinTrees.json` | `ComparatorChallenges.AlgorithmicThinTrees` | `OAI.Combinatorics.ThinTrees.AlgorithmicMain` | non |
| `ComparatorChallenges/AmplitudeDamping.json` | `ComparatorChallenges.AmplitudeDamping` | `OAI.InformationTheory.AmplitudeDamping.Main` | oui |
| `ComparatorChallenges/ArithmeticHierarchy.json` | `ComparatorChallenges.ArithmeticHierarchy` | `OAI.Hierarchy.Strict` | oui |
| `ComparatorChallenges/ArnoldCounterexample.json` | `ComparatorChallenges.ArnoldCounterexample` | `OAI.Geometry.Arnold.Main` | oui |
| `ComparatorChallenges/ArtinCAT0.json` | `ComparatorChallenges.ArtinCAT0` | `OAI.GroupTheory.ArtinCAT0.Main` | oui |
| `ComparatorChallenges/ArtinParabolicIntersections.json` | `ComparatorChallenges.ArtinParabolicIntersections` | `OAI.Topology.ArtinGroups.ParabolicIntersections.Main` | non |
| `ComparatorChallenges/AsymptoticallyMinimalLittlewood.json` | `ComparatorChallenges.AsymptoticallyMinimalLittlewood` | `OAI.Analysis.Littlewood.Main` | oui |
| `ComparatorChallenges/AtomicGaussian.json` | `ComparatorChallenges.AtomicGaussian` | `OAI.Analysis.Triangular.Main` | non |
| `ComparatorChallenges/AuslanderReiten.json` | `ComparatorChallenges.AuslanderReiten` | `OAI.Algebra.AuslanderReiten.All` | oui |
| `ComparatorChallenges/BackwardIntertwiners.json` | `ComparatorChallenges.BackwardIntertwiners` | `OAI.Analysis.BackwardIntertwiners.AlgebraCorollary` | oui |
| `ComparatorChallenges/BalancedBoxRouting.json` | `ComparatorChallenges.BalancedBoxRouting` | `OAI.Analysis.BoxTransport.Routing` | non |
| `ComparatorChallenges/BalancedRyser.json` | `ComparatorChallenges.BalancedRyser` | `OAI.Combinatorics.BalancedRyser.Main` | non |
| `ComparatorChallenges/BalancedThreeStack.json` | `ComparatorChallenges.BalancedThreeStack` | `OAI.MathematicalPhysics.NavierStokes.BalancedTransport.MainResult` | non |
| `ComparatorChallenges/BallPacking.json` | `ComparatorChallenges.BallPacking` | `OAI.Geometry.BallPacking.Main` | non |
| `ComparatorChallenges/BallPackingNecessity.json` | `ComparatorChallenges.BallPackingNecessity` | `OAI.Geometry.BallPacking.Necessity.Main` | non |
| `ComparatorChallenges/BarnetteHamiltonian.json` | `ComparatorChallenges.BarnetteHamiltonian` | `OAI.Combinatorics.Hamiltonian.Main` | non |
| `ComparatorChallenges/BassTorsionFree.json` | `ComparatorChallenges.BassTorsionFree` | `OAI.RingTheory.BassTrace.TorsionFree` | non |
| `ComparatorChallenges/BassTrace.json` | `ComparatorChallenges.BassTrace` | `OAI.RingTheory.BassTrace.Main` | oui |
| `ComparatorChallenges/Beal.json` | `ComparatorChallenges.Beal` | `OAI.NumberTheory.Beal.GCD` | oui |
| `ComparatorChallenges/BenjaminiSchramm.json` | `ComparatorChallenges.BenjaminiSchramm` | `OAI.Probability.BenjaminiSchramm.Main` | non |
| `ComparatorChallenges/BernoulliNonflatInSeven.json` | `ComparatorChallenges.BernoulliNonflatInSeven` | `OAI.Analysis.BernoulliCone.Main` | non |
| `ComparatorChallenges/BiholderTransport.json` | `ComparatorChallenges.BiholderTransport` | `OAI.Analysis.BiholderTransport.Main` | oui |
| `ComparatorChallenges/BinPackingGap.json` | `ComparatorChallenges.BinPackingGap` | `OAI.Computability.BinPacking.Main` | oui |
| `ComparatorChallenges/BinaryEditLower.json` | `ComparatorChallenges.BinaryEditLower` | `OAI.Combinatorics.BinaryEdit.BinaryLowerBound` | non |
| `ComparatorChallenges/BinaryMatching.json` | `ComparatorChallenges.BinaryMatching` | `OAI.Computability.MatchingCount.BinarySolve` | oui |
| `ComparatorChallenges/BinarySweep.json` | `ComparatorChallenges.BinarySweep` | `OAI.Probability.BinarySweep.Main` | oui |
| `ComparatorChallenges/BipartiteCrossing.json` | `ComparatorChallenges.BipartiteCrossing` | `OAI.Combinatorics.Crossing.Main` | oui |
| `ComparatorChallenges/BogomolovPopInjectivity.json` | `ComparatorChallenges.BogomolovPopInjectivity` | `OAI.Algebra.BogomolovPop.Injectivity` | non |
| `ComparatorChallenges/BoltzmannNonuniqueness.json` | `ComparatorChallenges.BoltzmannNonuniqueness` | `OAI.MathematicalPhysics.Boltzmann.Main` | non |
| `ComparatorChallenges/BooneHigman.json` | `ComparatorChallenges.BooneHigman` | `OAI.GroupTheory.BooneHigman.Main` | non |
| `ComparatorChallenges/BorsukNine.json` | `ComparatorChallenges.BorsukNine` | `OAI.Geometry.Borsuk.Main` | oui |
| `ComparatorChallenges/BoundedRecovery.json` | `ComparatorChallenges.BoundedRecovery` | `OAI.Analysis.ModularRecovery.Main` | oui |
| `ComparatorChallenges/BoundedTreePotentials.json` | `ComparatorChallenges.BoundedTreePotentials` | `OAI.Analysis.TreePotential.Main` | oui |
| `ComparatorChallenges/BoundedTreewidthL1.json` | `ComparatorChallenges.BoundedTreewidthL1` | `OAI.Combinatorics.TreewidthL1.Main` | oui |
| `ComparatorChallenges/Brenier.json` | `ComparatorChallenges.Brenier` | `OAI.Analysis.Brenier.Stability` | non |
| `ComparatorChallenges/Brennan.json` | `ComparatorChallenges.Brennan` | `OAI.Analysis.IntegralMeans.Main` | oui |
| `ComparatorChallenges/BrennanSharp.json` | `ComparatorChallenges.BrennanSharp` | `OAI.Analysis.IntegralMeans.SharpEndpoints` | oui |
| `ComparatorChallenges/BufferedIsing.json` | `ComparatorChallenges.BufferedIsing` | `OAI.Probability.Ising.Main` | non |
| `ComparatorChallenges/C0Absorption.json` | `ComparatorChallenges.C0Absorption` | `OAI.Analysis.C0Absorption.Main` | oui |
| `ComparatorChallenges/C1EntropyCounterexample.json` | `ComparatorChallenges.C1EntropyCounterexample` | `OAI.Dynamics.EntropyCounterexample.Counterexample` | non |
| `ComparatorChallenges/CHObstruction.json` | `ComparatorChallenges.CHObstruction` | `OAI.ModelTheory.Categoricity.Main` | oui |
| `ComparatorChallenges/CKSBondiPenrose.json` | `ComparatorChallenges.CKSBondiPenrose` | `OAI.Geometry.Relativity.CKS.ComparatorMain` | non |
| `ComparatorChallenges/CannonGeometricAction.json` | `ComparatorChallenges.CannonGeometricAction` | `OAI.Geometry.Cannon.Main` | non |
| `ComparatorChallenges/CartierChartCompactnessSupport.json` | `ComparatorChallenges.CartierChartCompactnessSupport` | `OAI.AlgebraicGeometry.CartierSections.ChartCompactness` | oui |
| `ComparatorChallenges/Catalan.json` | `ComparatorChallenges.Catalan` | `OAI.NumberTheory.Catalan.Main` | non |
| `ComparatorChallenges/CayleyPercolation.json` | `ComparatorChallenges.CayleyPercolation` | `OAI.Probability.UnimodularPercolation.CayleyMain` | non |
| `ComparatorChallenges/CharacterCriterion.json` | `ComparatorChallenges.CharacterCriterion` | `OAI.Analysis.CharacterCriterion.Main` | oui |
| `ComparatorChallenges/CharacterVarietiesAllSeamsSupport.json` | `ComparatorChallenges.CharacterVarietiesAllSeamsSupport` | `OAI.AlgebraicGeometry.CharacterVarieties.Seams.ProducedSolution` | oui |
| `ComparatorChallenges/ChoicelessPolynomialTime.json` | `ComparatorChallenges.ChoicelessPolynomialTime` | `OAI.ModelTheory.Choiceless.Separation` | oui |
| `ComparatorChallenges/CirculantHadamard.json` | `ComparatorChallenges.CirculantHadamard` | `OAI.LinearAlgebra.CirculantHadamard.Main` | oui |
| `ComparatorChallenges/ClassicalABC.json` | `ComparatorChallenges.ClassicalABC` | `OAI.NumberTheory.ABC.Main` | oui |
| `ComparatorChallenges/ClassicalON.json` | `ComparatorChallenges.ClassicalON` | `OAI.Probability.ClassicalON.Main` | oui |
| `ComparatorChallenges/CliqueFreeLog.json` | `ComparatorChallenges.CliqueFreeLog` | `OAI.Combinatorics.CliqueFree.Main` | oui |
| `ComparatorChallenges/CoarseAssembly.json` | `ComparatorChallenges.CoarseAssembly` | `OAI.Topology.CoarseAssembly` | non |
| `ComparatorChallenges/CoboundaryExpanders.json` | `ComparatorChallenges.CoboundaryExpanders` | `OAI.Combinatorics.Coboundary.Main` | non |
| `ComparatorChallenges/CommonBasesFPRAS.json` | `ComparatorChallenges.CommonBasesFPRAS` | `OAI.Combinatorics.MatroidCounting.CommonBases` | oui |
| `ComparatorChallenges/CommutingDerivations.json` | `ComparatorChallenges.CommutingDerivations` | `OAI.AlgebraicGeometry.CommutingDerivations.OrdinaryExtraMain` | oui |
| `ComparatorChallenges/CompactBanach.json` | `ComparatorChallenges.CompactBanach` | `OAI.Geometry.DoublingHilbert.CompactBanach` | oui |
| `ComparatorChallenges/CompleteCrossing.json` | `ComparatorChallenges.CompleteCrossing` | `OAI.Combinatorics.CompleteCrossing.Main` | oui |
| `ComparatorChallenges/CompleteCrouzeix.json` | `ComparatorChallenges.CompleteCrouzeix` | `OAI.Analysis.NumericalRange.Main` | oui |
| `ComparatorChallenges/ComplexCancellation.json` | `ComparatorChallenges.ComplexCancellation` | `OAI.Algebra.AffineCancellation.Main` | oui |
| `ComparatorChallenges/ComplexFourExponentials.json` | `ComparatorChallenges.ComplexFourExponentials` | `OAI.NumberTheory.Transcendence.Exponential.FourExponentials` | oui |
| `ComparatorChallenges/ComplexLogarithms.json` | `ComparatorChallenges.ComplexLogarithms` | `OAI.NumberTheory.Transcendence.MixedTate.NumericalPeriods` | oui |
| `ComparatorChallenges/Conductivity.json` | `ComparatorChallenges.Conductivity` | `OAI.Analysis.Conductivity.Main` | oui |
| `ComparatorChallenges/ConjugatePoints.json` | `ComparatorChallenges.ConjugatePoints` | `OAI.Geometry.ConjugatePoints.ThreeManifold` | oui |
| `ComparatorChallenges/ContingencyTables.json` | `ComparatorChallenges.ContingencyTables` | `OAI.Combinatorics.ContingencyTables.UnconditionalMain` | non |
| `ComparatorChallenges/ContinuousCircleWeight.json` | `ComparatorChallenges.ContinuousCircleWeight` | `OAI.Analysis.RotationWeights.Main` | non |
| `ComparatorChallenges/ContinuumCoulombHardness.json` | `ComparatorChallenges.ContinuumCoulombHardness` | `OAI.MathematicalPhysics.ContinuumCoulomb.Reduction.Hardness` | non |
| `ComparatorChallenges/ContinuumTransition.json` | `ComparatorChallenges.ContinuumTransition` | `OAI.Probability.ContinuumTransition.Main` | oui |
| `ComparatorChallenges/CoordinateSweeps.json` | `ComparatorChallenges.CoordinateSweeps` | `OAI.Probability.CoordinateSweeps.Main` | oui |
| `ComparatorChallenges/CoordinateTrace.json` | `ComparatorChallenges.CoordinateTrace` | `OAI.Probability.ThorpRouting.RegularTrace` | non |
| `ComparatorChallenges/Cotype.json` | `ComparatorChallenges.Cotype` | `OAI.Analysis.Cotype.Main` | oui |
| `ComparatorChallenges/CoulombCounterexample.json` | `ComparatorChallenges.CoulombCounterexample` | `OAI.Analysis.CoulombTransport.Main` | non |
| `ComparatorChallenges/CoulombIonization.json` | `ComparatorChallenges.CoulombIonization` | `OAI.Analysis.CoulombIonization.Main` | oui |
| `ComparatorChallenges/CoulombRadii.json` | `ComparatorChallenges.CoulombRadii` | `OAI.Analysis.CoulombRadii.Main` | non |
| `ComparatorChallenges/CourtadeKumar.json` | `ComparatorChallenges.CourtadeKumar` | `OAI.InformationTheory.BooleanNoise.Main` | oui |
| `ComparatorChallenges/CoveringDensity.json` | `ComparatorChallenges.CoveringDensity` | `OAI.Geometry.CoveringDensity.Main` | non |
| `ComparatorChallenges/CriticalPercolation.json` | `ComparatorChallenges.CriticalPercolation` | `OAI.Probability.CriticalPercolation.Main` | non |
| `ComparatorChallenges/CriticalSK.json` | `ComparatorChallenges.CriticalSK` | `OAI.MathematicalPhysics.CriticalSK.Main` | oui |
| `ComparatorChallenges/CriticalSKMixing.json` | `ComparatorChallenges.CriticalSKMixing` | `OAI.MathematicalPhysics.CriticalMixing.Main` | oui |
| `ComparatorChallenges/CriticalStripMass.json` | `ComparatorChallenges.CriticalStripMass` | `OAI.Combinatorics.StripMass.Main` | non |
| `ComparatorChallenges/CriticalZ3.json` | `ComparatorChallenges.CriticalZ3` | `OAI.Probability.CriticalZ3.Main` | oui |
| `ComparatorChallenges/CrouzeixHilbert.json` | `ComparatorChallenges.CrouzeixHilbert` | `OAI.Analysis.Crouzeix.Main` | non |
| `ComparatorChallenges/CubicTorus.json` | `ComparatorChallenges.CubicTorus` | `OAI.Geometry.CubicTorus.Main` | non |
| `ComparatorChallenges/CurvePeriodApproximation.json` | `ComparatorChallenges.CurvePeriodApproximation` | `OAI.NumberTheory.Transcendence.CurvePeriods.ApproximationAndSubspace` | oui |
| `ComparatorChallenges/CurvePeriodSubspace.json` | `ComparatorChallenges.CurvePeriodSubspace` | `OAI.NumberTheory.Transcendence.CurvePeriods.ApproximationAndSubspace` | oui |
| `ComparatorChallenges/CycleCliqueRamsey.json` | `ComparatorChallenges.CycleCliqueRamsey` | `OAI.Combinatorics.Ramsey.CycleClique.Main` | non |
| `ComparatorChallenges/CycleDecomposition.json` | `ComparatorChallenges.CycleDecomposition` | `OAI.Combinatorics.CycleDecomposition.Main` | oui |
| `ComparatorChallenges/CylinderCovering.json` | `ComparatorChallenges.CylinderCovering` | `OAI.Geometry.CylinderCovering.Main` | non |
| `ComparatorChallenges/DaugavetModuli.json` | `ComparatorChallenges.DaugavetModuli` | `OAI.Analysis.Daugavet.Main` | oui |
| `ComparatorChallenges/DefocusingNLS.json` | `ComparatorChallenges.DefocusingNLS` | `OAI.MathematicalPhysics.DefocusingNLS.MainTheorems` | non |
| `ComparatorChallenges/DegreeRigidity.json` | `ComparatorChallenges.DegreeRigidity` | `OAI.Computability.DegreeRigidity.Main` | oui |
| `ComparatorChallenges/DeligneDrinfeld.json` | `ComparatorChallenges.DeligneDrinfeld` | `OAI.Algebra.Drinfeld.Completion` | oui |
| `ComparatorChallenges/DepthFive.json` | `ComparatorChallenges.DepthFive` | `OAI.Algebra.DepthFive.Bounds` | non |
| `ComparatorChallenges/DepthThree.json` | `ComparatorChallenges.DepthThree` | `OAI.Computability.DepthThree.Main` | oui |
| `ComparatorChallenges/DiamondDistortion.json` | `ComparatorChallenges.DiamondDistortion` | `OAI.Analysis.DiamondDistortion.Descent` | oui |
| `ComparatorChallenges/DilutedSpin.json` | `ComparatorChallenges.DilutedSpin` | `OAI.Probability.DilutedSpin.Main` | non |
| `ComparatorChallenges/DimensionTenChannel.json` | `ComparatorChallenges.DimensionTenChannel` | `OAI.Analysis.Quantum.DimensionTen.Channel` | non |
| `ComparatorChallenges/DimensionTenPair.json` | `ComparatorChallenges.DimensionTenPair` | `OAI.Analysis.Quantum.DimensionTen.Main` | non |
| `ComparatorChallenges/DirectCrouzeix.json` | `ComparatorChallenges.DirectCrouzeix` | `OAI.Analysis.DirectCrouzeix.Main` | oui |
| `ComparatorChallenges/DirectedFeedback.json` | `ComparatorChallenges.DirectedFeedback` | `OAI.Computability.DirectedFeedback.Main` | non |
| `ComparatorChallenges/DirectionalBallisticity.json` | `ComparatorChallenges.DirectionalBallisticity` | `OAI.Probability.Ballisticity.Main` | oui |
| `ComparatorChallenges/DirectionalWalk.json` | `ComparatorChallenges.DirectionalWalk` | `OAI.Probability.DirectionalWalk.Main` | non |
| `ComparatorChallenges/DirichletSevenEighths.json` | `ComparatorChallenges.DirichletSevenEighths` | `OAI.NumberTheory.DirichletL.Nonvanishing` | oui |
| `ComparatorChallenges/DiscreteLipschitzFree.json` | `ComparatorChallenges.DiscreteLipschitzFree` | `OAI.Analysis.LipschitzFree.Main` | non |
| `ComparatorChallenges/DiskMaximal.json` | `ComparatorChallenges.DiskMaximal` | `OAI.Analysis.DiskMaximal.Main` | non |
| `ComparatorChallenges/Dixmier.json` | `ComparatorChallenges.Dixmier` | `OAI.Analysis.Unitarizability.UniverseTransport` | non |
| `ComparatorChallenges/DixmierAllDiscrete.json` | `ComparatorChallenges.DixmierAllDiscrete` | `OAI.Analysis.Unitarizability.AllDiscrete` | oui |
| `ComparatorChallenges/DoublingHilbert.json` | `ComparatorChallenges.DoublingHilbert` | `OAI.Geometry.DoublingHilbert.Main` | oui |
| `ComparatorChallenges/DukePrimeDegree.json` | `ComparatorChallenges.DukePrimeDegree` | `OAI.NumberTheory.DukePrimeDegree.MainUnconditional` | non |
| `ComparatorChallenges/DuttaDomain.json` | `ComparatorChallenges.DuttaDomain` | `OAI.RingTheory.Multiplicity.Main` | non |
| `ComparatorChallenges/DyadicAvoidance.json` | `ComparatorChallenges.DyadicAvoidance` | `OAI.MeasureTheory.DyadicAvoidance.Main` | non |
| `ComparatorChallenges/EditApproximation.json` | `ComparatorChallenges.EditApproximation` | `OAI.Combinatorics.EditApproximation.Specification.RawBandMain` | non |
| `ComparatorChallenges/EditDistance.json` | `ComparatorChallenges.EditDistance` | `OAI.Combinatorics.EditDistance.Main` | non |
| `ComparatorChallenges/EffectiveABC.json` | `ComparatorChallenges.EffectiveABC` | `OAI.NumberTheory.ABC.Effective.Main` | oui |
| `ComparatorChallenges/EffectiveVojta.json` | `ComparatorChallenges.EffectiveVojta` | `OAI.NumberTheory.EffectiveVojta.SolverTheorems` | oui |
| `ComparatorChallenges/EffectiveZilberPink.json` | `ComparatorChallenges.EffectiveZilberPink` | `OAI.AlgebraicGeometry.ZilberPink.EffectiveTheorems` | oui |
| `ComparatorChallenges/EgyptianFractions.json` | `ComparatorChallenges.EgyptianFractions` | `OAI.NumberTheory.EgyptianFractions.Main` | oui |
| `ComparatorChallenges/EilenbergGanea.json` | `ComparatorChallenges.EilenbergGanea` | `OAI.Topology.EilenbergGanea.Main` | non |
| `ComparatorChallenges/EinsteinFour.json` | `ComparatorChallenges.EinsteinFour` | `OAI.Geometry.EinsteinFour.Classification` | non |
| `ComparatorChallenges/ElasticityUniqueness.json` | `ComparatorChallenges.ElasticityUniqueness` | `OAI.MathematicalPhysics.Elasticity.Uniqueness` | non |
| `ComparatorChallenges/ElementaryPositivity.json` | `ComparatorChallenges.ElementaryPositivity` | `OAI.Combinatorics.Chromatic.Main` | non |
| `ComparatorChallenges/EntangledGames.json` | `ComparatorChallenges.EntangledGames` | `OAI.Probability.EntangledGames.Main` | oui |
| `ComparatorChallenges/EntropyPhotonNumber.json` | `ComparatorChallenges.EntropyPhotonNumber` | `OAI.InformationTheory.PhotonNumber.Inequality` | non |
| `ComparatorChallenges/ErdosReciprocal.json` | `ComparatorChallenges.ErdosReciprocal` | `OAI.Combinatorics.Progressions.Main` | non |
| `ComparatorChallenges/EuclideanFiveColor.json` | `ComparatorChallenges.EuclideanFiveColor` | `OAI.Geometry.PlaneColoring.Five` | oui |
| `ComparatorChallenges/EuclideanRamsey.json` | `ComparatorChallenges.EuclideanRamsey` | `OAI.Combinatorics.EuclideanRamsey.Main` | oui |
| `ComparatorChallenges/EuclideanRamseyCircle.json` | `ComparatorChallenges.EuclideanRamseyCircle` | `OAI.Combinatorics.EuclideanRamsey.Circle` | non |
| `ComparatorChallenges/EuclideanRamseyNine.json` | `ComparatorChallenges.EuclideanRamseyNine` | `OAI.Combinatorics.EuclideanRamsey.NineStatement` | non |
| `ComparatorChallenges/EuclideanRamseyQuadratic.json` | `ComparatorChallenges.EuclideanRamseyQuadratic` | `OAI.Combinatorics.EuclideanRamsey.Quadratic` | non |
| `ComparatorChallenges/EuclideanRamseySpherical.json` | `ComparatorChallenges.EuclideanRamseySpherical` | `OAI.Combinatorics.EuclideanRamsey.Spherical` | non |
| `ComparatorChallenges/EuclideanRamseyTransitive.json` | `ComparatorChallenges.EuclideanRamseyTransitive` | `OAI.Combinatorics.EuclideanRamsey.Transitive` | non |
| `ComparatorChallenges/EvenBarker.json` | `ComparatorChallenges.EvenBarker` | `OAI.LinearAlgebra.Barker.Main` | non |
| `ComparatorChallenges/ExactFourier.json` | `ComparatorChallenges.ExactFourier` | `OAI.LinearAlgebra.FiniteFourier.Main` | oui |
| `ComparatorChallenges/ExactInfiniteness.json` | `ComparatorChallenges.ExactInfiniteness` | `OAI.Analysis.WeakInfiniteness.Main` | non |
| `ComparatorChallenges/ExactQuantumFactoring.json` | `ComparatorChallenges.ExactQuantumFactoring` | `OAI.Computability.QuantumFactoring.Main` | non |
| `ComparatorChallenges/ExponentialPowers.json` | `ComparatorChallenges.ExponentialPowers` | `OAI.NumberTheory.Transcendence.Exponential.Powers` | oui |
| `ComparatorChallenges/ExtendedRiemannHypothesis.json` | `ComparatorChallenges.ExtendedRiemannHypothesis` | `OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures` | oui |
| `ComparatorChallenges/FKCRT.json` | `ComparatorChallenges.FKCRT` | `OAI.Probability.FKMaps.Convergence` | non |
| `ComparatorChallenges/FactorGeneration.json` | `ComparatorChallenges.FactorGeneration` | `OAI.Analysis.FactorGeneration.Main` | oui |
| `ComparatorChallenges/FalconerAllDimensions.json` | `ComparatorChallenges.FalconerAllDimensions` | `OAI.MeasureTheory.Falconer.Campaign123PlanarFurstenbergProof` | non |
| `ComparatorChallenges/FermatLastTheorem.json` | `ComparatorChallenges.FermatLastTheorem` | `OAI.NumberTheory.Beal.FermatLastTheorem` | oui |
| `ComparatorChallenges/FillingCoefficient.json` | `ComparatorChallenges.FillingCoefficient` | `OAI.Geometry.IntegralFillings.Main` | non |
| `ComparatorChallenges/FiniteCircle.json` | `ComparatorChallenges.FiniteCircle` | `OAI.Combinatorics.FiniteCircle.Main` | non |
| `ComparatorChallenges/FiniteCongruenceGraph.json` | `ComparatorChallenges.FiniteCongruenceGraph` | `OAI.Algebra.Universal.GraphCriterion` | non |
| `ComparatorChallenges/FiniteEntropySeparation.json` | `ComparatorChallenges.FiniteEntropySeparation` | `OAI.Analysis.FreeEntropy.Main` | non |
| `ComparatorChallenges/FiniteFactor.json` | `ComparatorChallenges.FiniteFactor` | `OAI.Analysis.FiniteFactor.Main` | non |
| `ComparatorChallenges/FinitisticAsymmetry.json` | `ComparatorChallenges.FinitisticAsymmetry` | `OAI.Algebra.FinitisticAsymmetry.Main` | oui |
| `ComparatorChallenges/FixedClauseThreshold.json` | `ComparatorChallenges.FixedClauseThreshold` | `OAI.Probability.RandomSAT.Main` | non |
| `ComparatorChallenges/ForcedNavierStokesComputation.json` | `ComparatorChallenges.ForcedNavierStokesComputation` | `OAI.MathematicalPhysics.NavierStokes.BalancedTransport.MainResult` | non |
| `ComparatorChallenges/ForestSpace.json` | `ComparatorChallenges.ForestSpace` | `OAI.Analysis.ForestSpace.Main` | oui |
| `ComparatorChallenges/FormulaHitting.json` | `ComparatorChallenges.FormulaHitting` | `OAI.Algebra.FormulaHitting.Hitting` | non |
| `ComparatorChallenges/FoulkesHowe.json` | `ComparatorChallenges.FoulkesHowe` | `OAI.RepresentationTheory.FoulkesHowe.Stabilization` | oui |
| `ComparatorChallenges/FourExponentials.json` | `ComparatorChallenges.FourExponentials` | `OAI.NumberTheory.Transcendence.Exponential.FourExponentials` | oui |
| `ComparatorChallenges/FourRowPermanent.json` | `ComparatorChallenges.FourRowPermanent` | `OAI.Combinatorics.Permanent.Main` | non |
| `ComparatorChallenges/FourierLLogL.json` | `ComparatorChallenges.FourierLLogL` | `OAI.Analysis.FourierLLogL.PaperMain` | oui |
| `ComparatorChallenges/FreeIsing.json` | `ComparatorChallenges.FreeIsing` | `OAI.Probability.FreeIsing.Main` | oui |
| `ComparatorChallenges/FreeUniformSpanningForest.json` | `ComparatorChallenges.FreeUniformSpanningForest` | `OAI.Probability.SpanningForest.Factor` | non |
| `ComparatorChallenges/GammaPassage.json` | `ComparatorChallenges.GammaPassage` | `OAI.Probability.GammaPassage.Differentiability` | non |
| `ComparatorChallenges/GaussianFiniteEntropy.json` | `ComparatorChallenges.GaussianFiniteEntropy` | `OAI.Probability.Localization.Main` | non |
| `ComparatorChallenges/GaussianInformation.json` | `ComparatorChallenges.GaussianInformation` | `OAI.Probability.GaussianInformation.Main` | non |
| `ComparatorChallenges/GaussianMoat.json` | `ComparatorChallenges.GaussianMoat` | `OAI.NumberTheory.GaussianMoat.Main` | oui |
| `ComparatorChallenges/GaussianPropeller.json` | `ComparatorChallenges.GaussianPropeller` | `OAI.Probability.GaussianPropeller.Main` | oui |
| `ComparatorChallenges/GaussianReplacement.json` | `ComparatorChallenges.GaussianReplacement` | `OAI.Probability.GaussianReplacement.FiberEquality` | oui |
| `ComparatorChallenges/GeneralMahler.json` | `ComparatorChallenges.GeneralMahler` | `OAI.Geometry.Convex.GeneralMahler.Theorem` | non |
| `ComparatorChallenges/GeneralizedStarHeight.json` | `ComparatorChallenges.GeneralizedStarHeight` | `OAI.Computability.StarHeight.Main` | non |
| `ComparatorChallenges/GotsmanLinial.json` | `ComparatorChallenges.GotsmanLinial` | `OAI.Combinatorics.GotsmanLinial.Main` | oui |
| `ComparatorChallenges/GrahamSpherical.json` | `ComparatorChallenges.GrahamSpherical` | `OAI.Combinatorics.SphericalRamsey.Main` | oui |
| `ComparatorChallenges/GrothendieckElementaryExpansion.json` | `ComparatorChallenges.GrothendieckElementaryExpansion` | `OAI.CategoryTheory.Globular.Main` | oui |
| `ComparatorChallenges/GroupRingDeterminant.json` | `ComparatorChallenges.GroupRingDeterminant` | `OAI.Analysis.GroupDeterminants.Main` | oui |
| `ComparatorChallenges/HadamardCubeFiber.json` | `ComparatorChallenges.HadamardCubeFiber` | `OAI.LinearAlgebra.Hadamard.Main` | non |
| `ComparatorChallenges/HadwigerCounterexample.json` | `ComparatorChallenges.HadwigerCounterexample` | `OAI.Combinatorics.HadwigerCounterexample.Main` | oui |
| `ComparatorChallenges/HalvingLines.json` | `ComparatorChallenges.HalvingLines` | `OAI.Combinatorics.HalvingLines.Main` | non |
| `ComparatorChallenges/HardSphere.json` | `ComparatorChallenges.HardSphere` | `OAI.Analysis.HardSphere.Main` | non |
| `ComparatorChallenges/HarmonicArtin.json` | `ComparatorChallenges.HarmonicArtin` | `OAI.Topology.ArtinGroups.Main` | oui |
| `ComparatorChallenges/HarmonicGrowth.json` | `ComparatorChallenges.HarmonicGrowth` | `OAI.Geometry.HarmonicGrowth.Main` | oui |
| `ComparatorChallenges/HeckeArtin.json` | `ComparatorChallenges.HeckeArtin` | `OAI.NumberTheory.ExtendedRiemannHypothesis.Main` | oui |
| `ComparatorChallenges/HeckeSevenEighths.json` | `ComparatorChallenges.HeckeSevenEighths` | `OAI.NumberTheory.DirichletL.Hecke.Nonvanishing` | oui |
| `ComparatorChallenges/HeilbronnTriangle.json` | `ComparatorChallenges.HeilbronnTriangle` | `OAI.Geometry.HeilbronnTriangle.Main` | non |
| `ComparatorChallenges/Heisenberg.json` | `ComparatorChallenges.Heisenberg` | `OAI.MathematicalPhysics.Heisenberg.Main` | non |
| `ComparatorChallenges/HenonEmden.json` | `ComparatorChallenges.HenonEmden` | `OAI.Analysis.HenonEmden.Main` | oui |
| `ComparatorChallenges/HilbertCrouzeix.json` | `ComparatorChallenges.HilbertCrouzeix` | `OAI.Analysis.HilbertCrouzeix.Main` | non |
| `ComparatorChallenges/Hirsch.json` | `ComparatorChallenges.Hirsch` | `OAI.Geometry.Hirsch.Main` | oui |
| `ComparatorChallenges/HodgeConjectureCMAbelianVarieties/main.json` | `ComparatorChallenges.HodgeConjectureCMAbelianVarieties.Challenge` | `ComparatorChallenges.HodgeConjectureCMAbelianVarieties.Solution` | oui |
| `ComparatorChallenges/HoffmanBasis.json` | `ComparatorChallenges.HoffmanBasis` | `OAI.NumberTheory.Transcendence.MixedTate.HoffmanBasis` | oui |
| `ComparatorChallenges/HoneycombBridgeFiniteness.json` | `ComparatorChallenges.HoneycombBridgeFiniteness` | `OAI.Combinatorics.HoneycombCorridor.BridgeFiniteness` | non |
| `ComparatorChallenges/HoneycombBridgeMassSupport.json` | `ComparatorChallenges.HoneycombBridgeMassSupport` | `OAI.Combinatorics.HoneycombChords.BridgeMass` | oui |
| `ComparatorChallenges/HoneycombFreeEnergy.json` | `ComparatorChallenges.HoneycombFreeEnergy` | `OAI.Probability.Honeycomb.FreeEnergy` | non |
| `ComparatorChallenges/HotSpots.json` | `ComparatorChallenges.HotSpots` | `OAI.Analysis.HotSpots.Main` | non |
| `ComparatorChallenges/HyperbolicCones.json` | `ComparatorChallenges.HyperbolicCones` | `OAI.Analysis.HyperbolicCones.Main` | oui |
| `ComparatorChallenges/HyperbolicObstruction.json` | `ComparatorChallenges.HyperbolicObstruction` | `OAI.Geometry.HyperbolicGroups.Main` | oui |
| `ComparatorChallenges/HyperinvariantSubspaces.json` | `ComparatorChallenges.HyperinvariantSubspaces` | `OAI.Analysis.Hyperinvariant.Main` | non |
| `ComparatorChallenges/IndependentProducts.json` | `ComparatorChallenges.IndependentProducts` | `OAI.Analysis.ProductSpaces.Main` | oui |
| `ComparatorChallenges/IndependentSets.json` | `ComparatorChallenges.IndependentSets` | `OAI.Combinatorics.IndependentSets.Main` | oui |
| `ComparatorChallenges/IndividualStrongInfiniteness.json` | `ComparatorChallenges.IndividualStrongInfiniteness` | `OAI.Analysis.CStarAlgebra.PureInfiniteness.Main` | non |
| `ComparatorChallenges/InfiniteMatroid.json` | `ComparatorChallenges.InfiniteMatroid` | `OAI.Combinatorics.InfiniteMatroid.Main` | oui |
| `ComparatorChallenges/InfiniteMatroidCorollaries.json` | `ComparatorChallenges.InfiniteMatroidCorollaries` | `OAI.Combinatorics.InfiniteMatroid.Corollaries` | non |
| `ComparatorChallenges/InterpolatedFactors.json` | `ComparatorChallenges.InterpolatedFactors` | `OAI.Analysis.InterpolatedFactors.Interpolation` | non |
| `ComparatorChallenges/InvariantIsing.json` | `ComparatorChallenges.InvariantIsing` | `OAI.Probability.InvariantIsing.Unconditional` | non |
| `ComparatorChallenges/IrrationalRotation.json` | `ComparatorChallenges.IrrationalRotation` | `OAI.Analysis.IrrationalRotation.Main` | non |
| `ComparatorChallenges/IrrationalTriangleBilliard.json` | `ComparatorChallenges.IrrationalTriangleBilliard` | `OAI.Dynamics.TriangleBilliards.Main` | non |
| `ComparatorChallenges/IsingFiniteness.json` | `ComparatorChallenges.IsingFiniteness` | `OAI.Probability.IsingPerceptron.VariationalFiniteness` | non |
| `ComparatorChallenges/IsometricImmersion.json` | `ComparatorChallenges.IsometricImmersion` | `OAI.Geometry.IsometricImmersion.Main` | oui |
| `ComparatorChallenges/Jacobsthal.json` | `ComparatorChallenges.Jacobsthal` | `OAI.NumberTheory.Jacobsthal.Main` | oui |
| `ComparatorChallenges/JacobsthalImproved.json` | `ComparatorChallenges.JacobsthalImproved` | `OAI.NumberTheory.Jacobsthal.Main` | non |
| `ComparatorChallenges/JointDickman.json` | `ComparatorChallenges.JointDickman` | `OAI.NumberTheory.JointDickman.PaperMain` | non |
| `ComparatorChallenges/KLInvariance.json` | `ComparatorChallenges.KLInvariance` | `OAI.RepresentationTheory.KazhdanLusztig.Invariance` | non |
| `ComparatorChallenges/KMedianRecovery.json` | `ComparatorChallenges.KMedianRecovery` | `OAI.Combinatorics.KMedianRecovery.Main` | oui |
| `ComparatorChallenges/KMedianRefinedRecovery.json` | `ComparatorChallenges.KMedianRefinedRecovery` | `OAI.Combinatorics.KMedianRecovery.Refined.Recovery` | non |
| `ComparatorChallenges/KMedianThreshold.json` | `ComparatorChallenges.KMedianThreshold` | `OAI.Combinatorics.KMedian.Threshold` | non |
| `ComparatorChallenges/KServer.json` | `ComparatorChallenges.KServer` | `OAI.Combinatorics.KServer.Main` | non |
| `ComparatorChallenges/KadisonRingrose.json` | `ComparatorChallenges.KadisonRingrose` | `OAI.Analysis.BoundedHochschild.MainResult` | non |
| `ComparatorChallenges/KadisonSimilarity.json` | `ComparatorChallenges.KadisonSimilarity` | `OAI.Analysis.KadisonSimilarity.UnconditionalSimilarity` | non |
| `ComparatorChallenges/KahlerSplitting.json` | `ComparatorChallenges.KahlerSplitting` | `OAI.Geometry.KahlerSplitting.Main` | oui |
| `ComparatorChallenges/KaplanskyDirectFiniteness.json` | `ComparatorChallenges.KaplanskyDirectFiniteness` | `OAI.RingTheory.DirectFiniteness.Main` | non |
| `ComparatorChallenges/KaplanskyFinitelyPresented.json` | `ComparatorChallenges.KaplanskyFinitelyPresented` | `OAI.RingTheory.DirectFiniteness.FinitelyPresented` | oui |
| `ComparatorChallenges/KaplanskyQuasitrace.json` | `ComparatorChallenges.KaplanskyQuasitrace` | `OAI.Analysis.Kaplansky.Main` | oui |
| `ComparatorChallenges/KaplanskyStableFiniteness.json` | `ComparatorChallenges.KaplanskyStableFiniteness` | `OAI.Analysis.Kaplansky.StableFiniteness` | non |
| `ComparatorChallenges/Kervaire.json` | `ComparatorChallenges.Kervaire` | `OAI.GroupTheory.Kervaire.Main` | non |
| `ComparatorChallenges/KoebeCircleDomains.json` | `ComparatorChallenges.KoebeCircleDomains` | `OAI.Analysis.CircleDomains.Main` | non |
| `ComparatorChallenges/Laughlin.json` | `ComparatorChallenges.Laughlin` | `OAI.Analysis.Laughlin.Main` | oui |
| `ComparatorChallenges/LaughlinFock.json` | `ComparatorChallenges.LaughlinFock` | `OAI.Analysis.LaughlinFock.Main` | non |
| `ComparatorChallenges/LaughlinGap.json` | `ComparatorChallenges.LaughlinGap` | `OAI.Analysis.LaughlinGap.Main` | non |
| `ComparatorChallenges/LaughlinPlanar.json` | `ComparatorChallenges.LaughlinPlanar` | `OAI.Analysis.Laughlin.UniformGap` | non |
| `ComparatorChallenges/LiebThirring.json` | `ComparatorChallenges.LiebThirring` | `OAI.Analysis.LiebThirring.Main` | oui |
| `ComparatorChallenges/LinearProgramming.json` | `ComparatorChallenges.LinearProgramming` | `OAI.Optimization.LinearProgramming.Optimization` | oui |
| `ComparatorChallenges/LipschitzEquivalence.json` | `ComparatorChallenges.LipschitzEquivalence` | `OAI.Analysis.LipschitzEquivalence.Main` | oui |
| `ComparatorChallenges/LipschitzHilbert.json` | `ComparatorChallenges.LipschitzHilbert` | `OAI.Analysis.LipschitzHilbert.Main` | non |
| `ComparatorChallenges/ListHadwiger.json` | `ComparatorChallenges.ListHadwiger` | `OAI.Combinatorics.ListHadwiger.Main` | non |
| `ComparatorChallenges/LittleFinitistic.json` | `ComparatorChallenges.LittleFinitistic` | `OAI.Algebra.Finitistic.Main` | oui |
| `ComparatorChallenges/LittlewoodFiniteFlatness.json` | `ComparatorChallenges.LittlewoodFiniteFlatness` | `OAI.Analysis.Littlewood.FiniteFlatness` | non |
| `ComparatorChallenges/LocalSmoothing.json` | `ComparatorChallenges.LocalSmoothing` | `OAI.Analysis.Fourier.LocalSmoothing.Comparator` | oui |
| `ComparatorChallenges/LogBrunnMinkowski.json` | `ComparatorChallenges.LogBrunnMinkowski` | `OAI.Geometry.LogVolume.BrunnMinkowski` | oui |
| `ComparatorChallenges/LogConcaveQuery.json` | `ComparatorChallenges.LogConcaveQuery` | `OAI.Probability.LogConcave.Main` | oui |
| `ComparatorChallenges/LogKodairaFiberNegative.json` | `ComparatorChallenges.LogKodairaFiberNegative` | `OAI.AlgebraicGeometry.LogKodaira.FiberNegative` | non |
| `ComparatorChallenges/LogspaceEquality.json` | `ComparatorChallenges.LogspaceEquality` | `OAI.Computability.Logspace.Equality` | oui |
| `ComparatorChallenges/MUBSix.json` | `ComparatorChallenges.MUBSix` | `OAI.Analysis.MutuallyUnbiased.Main` | non |
| `ComparatorChallenges/MahlerConjecture.json` | `ComparatorChallenges.MahlerConjecture` | `OAI.Analysis.Mahler.MainTheorem` | oui |
| `ComparatorChallenges/MarkovType.json` | `ComparatorChallenges.MarkovType` | `OAI.Analysis.MarkovType.Main` | oui |
| `ComparatorChallenges/MassAction.json` | `ComparatorChallenges.MassAction` | `OAI.Analysis.MassAction.Main` | non |
| `ComparatorChallenges/MatchingAffineLift.json` | `ComparatorChallenges.MatchingAffineLift` | `OAI.Combinatorics.MatchingPSD.AffineLift` | non |
| `ComparatorChallenges/MatchingEntropy.json` | `ComparatorChallenges.MatchingEntropy` | `OAI.Combinatorics.PerfectMatching.Main` | oui |
| `ComparatorChallenges/MatchingEntropyBounds.json` | `ComparatorChallenges.MatchingEntropyBounds` | `OAI.Combinatorics.MatchingEntropy.Main` | non |
| `ComparatorChallenges/MatchingFPRAS.json` | `ComparatorChallenges.MatchingFPRAS` | `OAI.Combinatorics.MatchingCount.Main` | non |
| `ComparatorChallenges/MatchingPSD.json` | `ComparatorChallenges.MatchingPSD` | `OAI.Combinatorics.MatchingPSD.Main` | non |
| `ComparatorChallenges/MatrixExponent.json` | `ComparatorChallenges.MatrixExponent` | `OAI.LinearAlgebra.SpectralBooks.ExactExponent` | oui |
| `ComparatorChallenges/MatrixFields.json` | `ComparatorChallenges.MatrixFields` | `OAI.LinearAlgebra.MatrixFields.Main` | oui |
| `ComparatorChallenges/MatrixRemoval.json` | `ComparatorChallenges.MatrixRemoval` | `OAI.Combinatorics.MatrixRemoval.Main` | oui |
| `ComparatorChallenges/MatroidProphet.json` | `ComparatorChallenges.MatroidProphet` | `OAI.Probability.MatroidProphet.Main` | non |
| `ComparatorChallenges/MatroidSecretary.json` | `ComparatorChallenges.MatroidSecretary` | `OAI.Probability.MatroidSecretary.Main` | non |
| `ComparatorChallenges/MaximalSeshadriConstants.json` | `ComparatorChallenges.MaximalSeshadriConstants` | `OAI.AlgebraicGeometry.Seshadri.Main` | oui |
| `ComparatorChallenges/MemoryPrecision.json` | `ComparatorChallenges.MemoryPrecision` | `OAI.Probability.MemoryPrecision.Main` | oui |
| `ComparatorChallenges/MetricEntropyDuality.json` | `ComparatorChallenges.MetricEntropyDuality` | `OAI.Analysis.MetricEntropy.Main` | oui |
| `ComparatorChallenges/MetricKMedian.json` | `ComparatorChallenges.MetricKMedian` | `OAI.Combinatorics.KMedian.Main` | non |
| `ComparatorChallenges/MidpointLenses.json` | `ComparatorChallenges.MidpointLenses` | `OAI.Analysis.SegmentLenses.Main` | oui |
| `ComparatorChallenges/MinUncut.json` | `ComparatorChallenges.MinUncut` | `OAI.Computability.MinUncut.Main` | non |
| `ComparatorChallenges/MinimalFourTermException.json` | `ComparatorChallenges.MinimalFourTermException` | `OAI.NumberTheory.Vojta.Unbounded.Four.MinimalException` | oui |
| `ComparatorChallenges/MultitapeWeakETH.json` | `ComparatorChallenges.MultitapeWeakETH` | `OAI.Computability.MultitapeWeakETH.NearRoot` | oui |
| `ComparatorChallenges/Nagata.json` | `ComparatorChallenges.Nagata` | `OAI.AlgebraicGeometry.PlaneCurves.Nagata` | oui |
| `ComparatorChallenges/Naimark.json` | `ComparatorChallenges.Naimark` | `OAI.Analysis.Naimark.Tracial` | non |
| `ComparatorChallenges/NavierStokesAlternating.json` | `ComparatorChallenges.NavierStokesAlternating` | `OAI.MathematicalPhysics.AlternatingFlow.Development` | non |
| `ComparatorChallenges/NavierStokesVelocity.json` | `ComparatorChallenges.NavierStokesVelocity` | `OAI.MathematicalPhysics.NavierStokes.VelocityDetection.Main` | non |
| `ComparatorChallenges/NearSquareRootMultiplication.json` | `ComparatorChallenges.NearSquareRootMultiplication` | `OAI.Computability.NearSquareRoot.Main` | oui |
| `ComparatorChallenges/NodalLength.json` | `ComparatorChallenges.NodalLength` | `OAI.Analysis.NodalLength.Main` | non |
| `ComparatorChallenges/NoiselessRegression.json` | `ComparatorChallenges.NoiselessRegression` | `OAI.Probability.GaussianRegression.Main` | non |
| `ComparatorChallenges/NuclearUltrapower.json` | `ComparatorChallenges.NuclearUltrapower` | `OAI.Analysis.NuclearUltrapower.Main` | non |
| `ComparatorChallenges/OccupiedOverlap.json` | `ComparatorChallenges.OccupiedOverlap` | `OAI.RepresentationTheory.RowColumn.Occupied` | non |
| `ComparatorChallenges/OddKaplansky.json` | `ComparatorChallenges.OddKaplansky` | `OAI.Algebra.OddKaplansky.Main` | oui |
| `ComparatorChallenges/OneTapeSpace.json` | `ComparatorChallenges.OneTapeSpace` | `OAI.Computability.SpaceSimulation.Main` | oui |
| `ComparatorChallenges/OneWayLiveness.json` | `ComparatorChallenges.OneWayLiveness` | `OAI.Combinatorics.Automata.Main` | oui |
| `ComparatorChallenges/OptimalMaxCut.json` | `ComparatorChallenges.OptimalMaxCut` | `OAI.Computability.MaxCut.Main` | oui |
| `ComparatorChallenges/OrdinaryElliott.json` | `ComparatorChallenges.OrdinaryElliott` | `OAI.NumberTheory.OrdinaryCorrelations.Elliott.Main` | non |
| `ComparatorChallenges/OrdinaryTwoPointCorrelations.json` | `ComparatorChallenges.OrdinaryTwoPointCorrelations` | `OAI.NumberTheory.TwoPointCorrelations.FinalMain` | non |
| `ComparatorChallenges/OstmannComplete.json` | `ComparatorChallenges.OstmannComplete` | `OAI.NumberTheory.Ostmann.Complete` | non |
| `ComparatorChallenges/OstmannPrimes.json` | `ComparatorChallenges.OstmannPrimes` | `OAI.NumberTheory.Ostmann.Main` | non |
| `ComparatorChallenges/PadicLogarithms.json` | `ComparatorChallenges.PadicLogarithms` | `OAI.NumberTheory.Transcendence.PadicLogarithms.AlgebraicIndependence` | oui |
| `ComparatorChallenges/PadicSchanuel.json` | `ComparatorChallenges.PadicSchanuel` | `OAI.NumberTheory.Transcendence.PadicSchanuel.Theorem` | oui |
| `ComparatorChallenges/ParityLifts.json` | `ComparatorChallenges.ParityLifts` | `OAI.Combinatorics.ParityLifts.Main` | non |
| `ComparatorChallenges/PartialPermutation.json` | `ComparatorChallenges.PartialPermutation` | `OAI.RepresentationTheory.PartialPermutation.Main` | non |
| `ComparatorChallenges/PartitionConsistency.json` | `ComparatorChallenges.PartitionConsistency` | `OAI.SetTheory.PartitionConsistency.Main` | non |
| `ComparatorChallenges/PartitionPrinciple.json` | `ComparatorChallenges.PartitionPrinciple` | `OAI.SetTheory.PartitionPrinciple.Main` | oui |
| `ComparatorChallenges/PattersonFirstMoment.json` | `ComparatorChallenges.PattersonFirstMoment` | `OAI.NumberTheory.CubicMoment.Theta.CubicThetaMains` | non |
| `ComparatorChallenges/PerceptronFreeEnergy.json` | `ComparatorChallenges.PerceptronFreeEnergy` | `OAI.Probability.Perceptron.Main` | non |
| `ComparatorChallenges/PerfectCompleteness.json` | `ComparatorChallenges.PerfectCompleteness` | `OAI.Computability.PerfectCompleteness.Main` | oui |
| `ComparatorChallenges/PeriodicGroup.json` | `ComparatorChallenges.PeriodicGroup` | `OAI.GroupTheory.PeriodicGroups.Main` | non |
| `ComparatorChallenges/PeriodicTilingThree.json` | `ComparatorChallenges.PeriodicTilingThree` | `OAI.Geometry.PeriodicTiling.Main` | oui |
| `ComparatorChallenges/PermanentCubic.json` | `ComparatorChallenges.PermanentCubic` | `OAI.Algebra.Determinantal.Main` | non |
| `ComparatorChallenges/PettyProjectionVolume.json` | `ComparatorChallenges.PettyProjectionVolume` | `OAI.Geometry.ProjectionBodies.Main` | oui |
| `ComparatorChallenges/PiExponent.json` | `ComparatorChallenges.PiExponent` | `OAI.NumberTheory.PiExponent.Main` | non |
| `ComparatorChallenges/PiPolynomialApproximation.json` | `ComparatorChallenges.PiPolynomialApproximation` | `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation` | oui |
| `ComparatorChallenges/PinchedKahler.json` | `ComparatorChallenges.PinchedKahler` | `OAI.Geometry.Kahler.Main` | oui |
| `ComparatorChallenges/PinnedDistances.json` | `ComparatorChallenges.PinnedDistances` | `OAI.Geometry.PinnedDistances.Main` | oui |
| `ComparatorChallenges/PlanarAndersonSpectrum.json` | `ComparatorChallenges.PlanarAndersonSpectrum` | `OAI.MathematicalPhysics.PlanarAnderson.Spectrum` | non |
| `ComparatorChallenges/PlanarFalconer.json` | `ComparatorChallenges.PlanarFalconer` | `OAI.MeasureTheory.Falconer.Main` | oui |
| `ComparatorChallenges/PlanarFirstPassage.json` | `ComparatorChallenges.PlanarFirstPassage` | `OAI.Probability.FirstPassage.BoundaryCurve` | oui |
| `ComparatorChallenges/PlanarL1.json` | `ComparatorChallenges.PlanarL1` | `OAI.Combinatorics.PlanarL1.Embedding` | oui |
| `ComparatorChallenges/PlanarPacking.json` | `ComparatorChallenges.PlanarPacking` | `OAI.Analysis.PlanarPacking.Main` | non |
| `ComparatorChallenges/PlanarUnitDistances.json` | `ComparatorChallenges.PlanarUnitDistances` | `OAI.Geometry.UnitDistances.Main` | non |
| `ComparatorChallenges/PlaneColoring.json` | `ComparatorChallenges.PlaneColoring` | `OAI.Geometry.PlaneColoring.Main` | oui |
| `ComparatorChallenges/PolycyclicRecognition.json` | `ComparatorChallenges.PolycyclicRecognition` | `OAI.GroupTheory.PolycyclicRecognition.Recognition` | non |
| `ComparatorChallenges/PosteriorReplicas.json` | `ComparatorChallenges.PosteriorReplicas` | `OAI.Probability.PosteriorReplicas.Main` | oui |
| `ComparatorChallenges/PowerFreeValues.json` | `ComparatorChallenges.PowerFreeValues` | `OAI.NumberTheory.PowerFree.Main` | oui |
| `ComparatorChallenges/PrimeGaps.json` | `ComparatorChallenges.PrimeGaps` | `OAI.NumberTheory.PrimeGaps.RatioCorollary` | non |
| `ComparatorChallenges/ProductBrown.json` | `ComparatorChallenges.ProductBrown` | `OAI.Analysis.BrownMeasure.Main` | non |
| `ComparatorChallenges/ProjectionCounterexample.json` | `ComparatorChallenges.ProjectionCounterexample` | `OAI.Geometry.ProjectionBody.Counterexample` | oui |
| `ComparatorChallenges/ProjectionMoments.json` | `ComparatorChallenges.ProjectionMoments` | `OAI.Probability.ProjectionMoments.Main` | oui |
| `ComparatorChallenges/ProjectionVolume.json` | `ComparatorChallenges.ProjectionVolume` | `OAI.Geometry.ProjectionVolume.ProductCounterexample` | oui |
| `ComparatorChallenges/QACParity.json` | `ComparatorChallenges.QACParity` | `OAI.InformationTheory.QuantumCircuit.Parity` | oui |
| `ComparatorChallenges/QuadricBundles.json` | `ComparatorChallenges.QuadricBundles` | `OAI.Geometry.QuadricBundles.Main` | oui |
| `ComparatorChallenges/QuantitativeVanDerWaerden.json` | `ComparatorChallenges.QuantitativeVanDerWaerden` | `OAI.Combinatorics.ProgressionColoring.Main` | oui |
| `ComparatorChallenges/QuasiRiemannHypothesis.json` | `ComparatorChallenges.QuasiRiemannHypothesis` | `OAI.NumberTheory.DirichletL.Nonvanishing` | oui |
| `ComparatorChallenges/QuinticLienard.json` | `ComparatorChallenges.QuinticLienard` | `OAI.Analysis.LienardCycles.Main` | oui |
| `ComparatorChallenges/RadialDensityInterval.json` | `ComparatorChallenges.RadialDensityInterval` | `OAI.Probability.RadialTransition.DensityInterval` | non |
| `ComparatorChallenges/RadialTransition.json` | `ComparatorChallenges.RadialTransition` | `OAI.Probability.RadialTransition.Main` | oui |
| `ComparatorChallenges/RamseyFive.json` | `ComparatorChallenges.RamseyFive` | `OAI.Combinatorics.RamseyFive.Main` | non |
| `ComparatorChallenges/RandomizedMeanPayoff.json` | `ComparatorChallenges.RandomizedMeanPayoff` | `OAI.Computability.RandomMean.Main` | oui |
| `ComparatorChallenges/RationalHitting.json` | `ComparatorChallenges.RationalHitting` | `OAI.Computability.RationalHitting.Main` | oui |
| `ComparatorChallenges/RealL1Renorming.json` | `ComparatorChallenges.RealL1Renorming` | `OAI.Analysis.LipschitzFree.Renorming` | non |
| `ComparatorChallenges/RecursivePotentials.json` | `ComparatorChallenges.RecursivePotentials` | `OAI.Analysis.RecursivePotentials.Challenge` | oui |
| `ComparatorChallenges/ReflexiveFixedPoints.json` | `ComparatorChallenges.ReflexiveFixedPoints` | `OAI.Analysis.Nonexpansive.Main` | oui |
| `ComparatorChallenges/RegularParity.json` | `ComparatorChallenges.RegularParity` | `OAI.InformationTheory.QuantumCircuit.Main` | oui |
| `ComparatorChallenges/RelativeGeneration.json` | `ComparatorChallenges.RelativeGeneration` | `OAI.Analysis.RelativeGeneration.Main` | non |
| `ComparatorChallenges/RiemannZetaValues.json` | `ComparatorChallenges.RiemannZetaValues` | `OAI.NumberTheory.Transcendence.MixedTate.RiemannZetaValues` | oui |
| `ComparatorChallenges/RieszQuantitative.json` | `ComparatorChallenges.RieszQuantitative` | `OAI.Analysis.RieszRectifiability.Main` | oui |
| `ComparatorChallenges/Rokhlin.json` | `ComparatorChallenges.Rokhlin` | `OAI.Dynamics.MultipleMixing.Main` | non |
| `ComparatorChallenges/RuledCovering.json` | `ComparatorChallenges.RuledCovering` | `OAI.Geometry.RuledCovering.Main` | non |
| `ComparatorChallenges/RyserCovering.json` | `ComparatorChallenges.RyserCovering` | `OAI.Combinatorics.Ryser.Construction.Main` | oui |
| `ComparatorChallenges/RyserOddExtensions.json` | `ComparatorChallenges.RyserOddExtensions` | `OAI.Combinatorics.Ryser.OddExtensions` | oui |
| `ComparatorChallenges/SATComputability.json` | `ComparatorChallenges.SATComputability` | `OAI.Probability.SATComputability.Main` | non |
| `ComparatorChallenges/SATSharpness.json` | `ComparatorChallenges.SATSharpness` | `OAI.Probability.SATVariance.Sharpness` | non |
| `ComparatorChallenges/SATVariance.json` | `ComparatorChallenges.SATVariance` | `OAI.Probability.SATVariance.Main` | non |
| `ComparatorChallenges/SKBarriers.json` | `ComparatorChallenges.SKBarriers` | `OAI.Probability.SKBarriers.Main` | non |
| `ComparatorChallenges/SKFullSupport.json` | `ComparatorChallenges.SKFullSupport` | `OAI.Probability.SKSupport.Main` | non |
| `ComparatorChallenges/SKHighTemperature.json` | `ComparatorChallenges.SKHighTemperature` | `OAI.Probability.SKGap.Main` | non |
| `ComparatorChallenges/SKRatio.json` | `ComparatorChallenges.SKRatio` | `OAI.Probability.SKRatio.Main` | non |
| `ComparatorChallenges/SKValue.json` | `ComparatorChallenges.SKValue` | `OAI.Probability.SKValue.Main` | non |
| `ComparatorChallenges/SLELowerPositivity.json` | `ComparatorChallenges.SLELowerPositivity` | `OAI.Probability.SLE.LowerPositivity` | non |
| `ComparatorChallenges/Saxl.json` | `ComparatorChallenges.Saxl` | `OAI.RepresentationTheory.Saxl.Main` | oui |
| `ComparatorChallenges/Schanuel.json` | `ComparatorChallenges.Schanuel` | `OAI.NumberTheory.Transcendence.Schanuel` | oui |
| `ComparatorChallenges/SchanuelDiscrepancies.json` | `ComparatorChallenges.SchanuelDiscrepancies` | `OAI.NumberTheory.Transcendence.Schanuel.Discrepancy` | oui |
| `ComparatorChallenges/SecondKahnKalai.json` | `ComparatorChallenges.SecondKahnKalai` | `OAI.Combinatorics.GraphThreshold.Main` | oui |
| `ComparatorChallenges/SelfSimilar.json` | `ComparatorChallenges.SelfSimilar` | `OAI.MeasureTheory.SelfSimilar.Main` | oui |
| `ComparatorChallenges/SelfSimilarCorollaries.json` | `ComparatorChallenges.SelfSimilarCorollaries` | `OAI.MeasureTheory.SelfSimilar.DimensionCorollaries` | non |
| `ComparatorChallenges/SensitivitySeparation.json` | `ComparatorChallenges.SensitivitySeparation` | `OAI.Combinatorics.Sensitivity.Separation` | oui |
| `ComparatorChallenges/SeparableQuotientNegative.json` | `ComparatorChallenges.SeparableQuotientNegative` | `OAI.Analysis.SeparableQuotients.Main` | non |
| `ComparatorChallenges/SeymourSecondNeighborhood.json` | `ComparatorChallenges.SeymourSecondNeighborhood` | `OAI.Combinatorics.SecondNeighborhood.Main` | oui |
| `ComparatorChallenges/SharpCAT0Filling.json` | `ComparatorChallenges.SharpCAT0Filling` | `OAI.Geometry.CAT0Fillings.Main` | non |
| `ComparatorChallenges/SharpHigherABC.json` | `ComparatorChallenges.SharpHigherABC` | `OAI.NumberTheory.Vojta.Unbounded.SharpHigherAbc` | oui |
| `ComparatorChallenges/SharpLogRamsey.json` | `ComparatorChallenges.SharpLogRamsey` | `OAI.Combinatorics.SharpRamsey.Main` | non |
| `ComparatorChallenges/SharpThreshold.json` | `ComparatorChallenges.SharpThreshold` | `OAI.Combinatorics.SharpThreshold.Main` | non |
| `ComparatorChallenges/ShortEgyptianFractions.json` | `ComparatorChallenges.ShortEgyptianFractions` | `OAI.NumberTheory.ShortEgyptian.Main` | non |
| `ComparatorChallenges/SidorenkoCounterexample.json` | `ComparatorChallenges.SidorenkoCounterexample` | `OAI.Combinatorics.Sidorenko.RandomHost` | non |
| `ComparatorChallenges/SiegelZeros.json` | `ComparatorChallenges.SiegelZeros` | `OAI.NumberTheory.SiegelZeros.Main` | oui |
| `ComparatorChallenges/SignedFiniteBand.json` | `ComparatorChallenges.SignedFiniteBand` | `OAI.Analysis.SignedDisk.Main` | oui |
| `ComparatorChallenges/SignedSweepMoment.json` | `ComparatorChallenges.SignedSweepMoment` | `OAI.Probability.SignedSweeps.Main` | non |
| `ComparatorChallenges/SimpleAmenable.json` | `ComparatorChallenges.SimpleAmenable` | `OAI.GroupTheory.SimpleAmenable.Main` | oui |
| `ComparatorChallenges/SimpleOvergroups.json` | `ComparatorChallenges.SimpleOvergroups` | `OAI.GroupTheory.SimpleOvergroups.Main` | non |
| `ComparatorChallenges/SingleFold.json` | `ComparatorChallenges.SingleFold` | `OAI.NumberTheory.SingleFold.Main` | oui |
| `ComparatorChallenges/SingleLatticeCovering.json` | `ComparatorChallenges.SingleLatticeCovering` | `OAI.Geometry.LatticeCovering.Main` | oui |
| `ComparatorChallenges/SingletonLoopMatching.json` | `ComparatorChallenges.SingletonLoopMatching` | `OAI.Computability.LoopMatching.Endpoint` | oui |
| `ComparatorChallenges/SmoothInitialForm.json` | `ComparatorChallenges.SmoothInitialForm` | `OAI.Algebra.Determinantal.InitialForm` | non |
| `ComparatorChallenges/SmoothObstruction.json` | `ComparatorChallenges.SmoothObstruction` | `OAI.Dynamics.SmoothObstruction.Main` | non |
| `ComparatorChallenges/SmoothPoincare.json` | `ComparatorChallenges.SmoothPoincare` | `OAI.Geometry.SmoothPoincare` | oui |
| `ComparatorChallenges/SmoothPoincareClearing.json` | `ComparatorChallenges.SmoothPoincareClearing` | `OAI.Geometry.SmoothPoincareClearing` | oui |
| `ComparatorChallenges/SmoothYau.json` | `ComparatorChallenges.SmoothYau` | `OAI.Geometry.SmoothYau.Main` | oui |
| `ComparatorChallenges/SnakyCertificate.json` | `ComparatorChallenges.SnakyCertificate` | `OAI.Combinatorics.SnakyCertificate.Main` | non |
| `ComparatorChallenges/SnakyConditional.json` | `ComparatorChallenges.SnakyConditional` | `OAI.GameTheory.SnakyConditional.Main` | non |
| `ComparatorChallenges/SnakyTwentyOne.json` | `ComparatorChallenges.SnakyTwentyOne` | `OAI.GameTheory.SnakyTwentyOne.Main` | non |
| `ComparatorChallenges/SoftChannel204.json` | `ComparatorChallenges.SoftChannel204` | `OAI.InformationTheory.SoftChannel.Main` | non |
| `ComparatorChallenges/SolenoidalSheetPrograms.json` | `ComparatorChallenges.SolenoidalSheetPrograms` | `OAI.MathematicalPhysics.SheetFlows.SheetProgram` | non |
| `ComparatorChallenges/SphericalField.json` | `ComparatorChallenges.SphericalField` | `OAI.Probability.SphericalField.Main` | non |
| `ComparatorChallenges/SpinAngle.json` | `ComparatorChallenges.SpinAngle` | `OAI.RepresentationTheory.SpinAngle.TypeAngle` | non |
| `ComparatorChallenges/SplitTangentIntegrability.json` | `ComparatorChallenges.SplitTangentIntegrability` | `OAI.Geometry.SplitTangent.RationalVariation` | non |
| `ComparatorChallenges/SquareDifference.json` | `ComparatorChallenges.SquareDifference` | `OAI.Combinatorics.SquareDifference.Main` | non |
| `ComparatorChallenges/SquareRootDegree.json` | `ComparatorChallenges.SquareRootDegree` | `OAI.Combinatorics.BooleanFunctions.Main` | non |
| `ComparatorChallenges/StableCoordinateFour.json` | `ComparatorChallenges.StableCoordinateFour` | `OAI.AlgebraicGeometry.StableCoordinate.Principal` | oui |
| `ComparatorChallenges/StandardMapComponents.json` | `ComparatorChallenges.StandardMapComponents` | `OAI.Dynamics.StandardMap.ComponentsMain` | non |
| `ComparatorChallenges/StandardMapEntropy.json` | `ComparatorChallenges.StandardMapEntropy` | `OAI.Dynamics.StandardMap.EntropyEndpoint` | non |
| `ComparatorChallenges/StandardMapLyapunov.json` | `ComparatorChallenges.StandardMapLyapunov` | `OAI.Dynamics.StandardMap.EntropyLyapunov` | non |
| `ComparatorChallenges/SteinitzBergstrom.json` | `ComparatorChallenges.SteinitzBergstrom` | `OAI.Analysis.Steinitz.Main` | oui |
| `ComparatorChallenges/StrictMeans.json` | `ComparatorChallenges.StrictMeans` | `OAI.Analysis.StrictMeans.Main` | oui |
| `ComparatorChallenges/StrongKadisonKastler.json` | `ComparatorChallenges.StrongKadisonKastler` | `OAI.Analysis.KadisonKastler.StrongStability` | non |
| `ComparatorChallenges/StrongThinTree.json` | `ComparatorChallenges.StrongThinTree` | `OAI.Combinatorics.ThinTrees.Main` | oui |
| `ComparatorChallenges/StronglyRayleighDPP.json` | `ComparatorChallenges.StronglyRayleighDPP` | `OAI.Probability.StrongRayleigh.Main` | non |
| `ComparatorChallenges/StructuralCrouzeix.json` | `ComparatorChallenges.StructuralCrouzeix` | `OAI.Analysis.StructuralCrouzeix.Endpoint` | oui |
| `ComparatorChallenges/SubexponentialSAT.json` | `ComparatorChallenges.SubexponentialSAT` | `OAI.Algorithms.SubexponentialSAT.Main` | oui |
| `ComparatorChallenges/SubpolynomialLp.json` | `ComparatorChallenges.SubpolynomialLp` | `OAI.Analysis.LpDimension.Main` | oui |
| `ComparatorChallenges/SubsphereCurrent.json` | `ComparatorChallenges.SubsphereCurrent` | `OAI.Probability.Subsphere.Main` | oui |
| `ComparatorChallenges/Sunflower.json` | `ComparatorChallenges.Sunflower` | `OAI.Combinatorics.Sunflower.FixedBase` | oui |
| `ComparatorChallenges/Superstring.json` | `ComparatorChallenges.Superstring` | `OAI.Computability.Superstring.Main` | oui |
| `ComparatorChallenges/SurfaceConeCandidateSupport.json` | `ComparatorChallenges.SurfaceConeCandidateSupport` | `OAI.AlgebraicGeometry.SurfaceCones.CandidateRing` | oui |
| `ComparatorChallenges/SurfaceImmersion.json` | `ComparatorChallenges.SurfaceImmersion` | `OAI.Geometry.SurfaceImmersion.Main` | non |
| `ComparatorChallenges/SwitchChain.json` | `ComparatorChallenges.SwitchChain` | `OAI.Probability.SwitchChain.Main` | non |
| `ComparatorChallenges/SymmetricDomains.json` | `ComparatorChallenges.SymmetricDomains` | `OAI.Analysis.SymmetricDomains.Main` | oui |
| `ComparatorChallenges/SymmetricMahlerEquality.json` | `ComparatorChallenges.SymmetricMahlerEquality` | `OAI.Analysis.Mahler.Classification` | oui |
| `ComparatorChallenges/SymmetricPolar.json` | `ComparatorChallenges.SymmetricPolar` | `OAI.Geometry.PolarProducts.Main` | oui |
| `ComparatorChallenges/Tachikawa.json` | `ComparatorChallenges.Tachikawa` | `OAI.RingTheory.Tachikawa.Counterexample` | oui |
| `ComparatorChallenges/TalagrandDiscreteConvexity.json` | `ComparatorChallenges.TalagrandDiscreteConvexity` | `OAI.Combinatorics.DiscreteConvexity.Main` | oui |
| `ComparatorChallenges/TalagrandExpectationThreshold.json` | `ComparatorChallenges.TalagrandExpectationThreshold` | `OAI.Combinatorics.ExpectationThreshold.Main` | oui |
| `ComparatorChallenges/TamingCompatibility.json` | `ComparatorChallenges.TamingCompatibility` | `OAI.Geometry.TamingCompatibility.Main` | oui |
| `ComparatorChallenges/ThomasonModelStructures.json` | `ComparatorChallenges.ThomasonModelStructures` | `OAI.CategoryTheory.Thomason.RankedFaithfulness` | non |
| `ComparatorChallenges/ThompsonNonamenability.json` | `ComparatorChallenges.ThompsonNonamenability` | `OAI.GroupTheory.Thompson.Main` | oui |
| `ComparatorChallenges/ThorpFirstReciprocal.json` | `ComparatorChallenges.ThorpFirstReciprocal` | `OAI.Probability.ThorpShuffle.FirstMain` | non |
| `ComparatorChallenges/ThorpRemaining.json` | `ComparatorChallenges.ThorpRemaining` | `OAI.Probability.ThorpResults.FullDevelopment` | non |
| `ComparatorChallenges/ThorpRouting.json` | `ComparatorChallenges.ThorpRouting` | `OAI.Probability.ThorpRouting.Main` | oui |
| `ComparatorChallenges/ThorpWeightedCompatibility.json` | `ComparatorChallenges.ThorpWeightedCompatibility` | `OAI.Probability.ThorpCompatibility.Main` | oui |
| `ComparatorChallenges/ThreeMachine.json` | `ComparatorChallenges.ThreeMachine` | `OAI.Computability.Scheduling.Main` | non |
| `ComparatorChallenges/ThreeStateSupercritical.json` | `ComparatorChallenges.ThreeStateSupercritical` | `OAI.Probability.ThreeState.Main` | non |
| `ComparatorChallenges/ThreeStateTreeClauses.json` | `ComparatorChallenges.ThreeStateTreeClauses` | `OAI.Probability.ThreeStateClauses.Main` | non |
| `ComparatorChallenges/ThreeTorus.json` | `ComparatorChallenges.ThreeTorus` | `OAI.Dynamics.ThreeTorus.Main` | non |
| `ComparatorChallenges/TingleySphereIsometry.json` | `ComparatorChallenges.TingleySphereIsometry` | `OAI.Analysis.SphereIsometry.Main` | oui |
| `ComparatorChallenges/TorsionFreeHyperbolic.json` | `ComparatorChallenges.TorsionFreeHyperbolic` | `OAI.GroupTheory.Hyperbolic.Main` | oui |
| `ComparatorChallenges/TorsionFreeZeroDivisors.json` | `ComparatorChallenges.TorsionFreeZeroDivisors` | `OAI.Algebra.GroupRing.Main` | oui |
| `ComparatorChallenges/TotientAsymptotic.json` | `ComparatorChallenges.TotientAsymptotic` | `OAI.NumberTheory.TotientAsymptotic.UnconditionalMain` | non |
| `ComparatorChallenges/TotientCompanionZero.json` | `ComparatorChallenges.TotientCompanionZero` | `OAI.NumberTheory.TotientAsymptotic.Main` | non |
| `ComparatorChallenges/TraceIdealTransportSupport.json` | `ComparatorChallenges.TraceIdealTransportSupport` | `OAI.Analysis.TraceCone.IdealTransport` | oui |
| `ComparatorChallenges/TraceReconstruction.json` | `ComparatorChallenges.TraceReconstruction` | `OAI.Probability.TraceReconstruction` | non |
| `ComparatorChallenges/TranscendentalExpExp.json` | `ComparatorChallenges.TranscendentalExpExp` | `OAI.NumberTheory.Transcendence.Exponential.Powers` | oui |
| `ComparatorChallenges/TreeEdit.json` | `ComparatorChallenges.TreeEdit` | `OAI.Combinatorics.TreeEdit.TorusLowerBound` | non |
| `ComparatorChallenges/TriangleFace.json` | `ComparatorChallenges.TriangleFace` | `OAI.Combinatorics.TriangleFace.Main` | non |
| `ComparatorChallenges/TriangleRemoval.json` | `ComparatorChallenges.TriangleRemoval` | `OAI.Combinatorics.TriangleRemoval.Main` | non |
| `ComparatorChallenges/TriangularCovering.json` | `ComparatorChallenges.TriangularCovering` | `OAI.Geometry.TriangularCovering.Main` | non |
| `ComparatorChallenges/TriangularEnergy.json` | `ComparatorChallenges.TriangularEnergy` | `OAI.Analysis.Triangular.Energy.Universal` | non |
| `ComparatorChallenges/TriangularGaussian.json` | `ComparatorChallenges.TriangularGaussian` | `OAI.Analysis.Triangular.GaussianMinorants` | non |
| `ComparatorChallenges/TriangularHilbert.json` | `ComparatorChallenges.TriangularHilbert` | `OAI.Analysis.TriangularHilbert.Main` | oui |
| `ComparatorChallenges/TruffetCounterexample.json` | `ComparatorChallenges.TruffetCounterexample` | `OAI.Optimization.Tropical.TruffetCounterexample` | non |
| `ComparatorChallenges/TruncatedVojta.json` | `ComparatorChallenges.TruncatedVojta` | `OAI.NumberTheory.Vojta.Main` | oui |
| `ComparatorChallenges/TwoWayComplementation.json` | `ComparatorChallenges.TwoWayComplementation` | `OAI.Combinatorics.TwoWayAutomata.Main` | oui |
| `ComparatorChallenges/TwoWayDeterminization.json` | `ComparatorChallenges.TwoWayDeterminization` | `OAI.Combinatorics.TwoWayAutomata.ExplicitFamily` | oui |
| `ComparatorChallenges/TypeSystemNormalization.json` | `ComparatorChallenges.TypeSystemNormalization` | `OAI.Computability.TypeSystem.Normalization` | non |
| `ComparatorChallenges/UnboundedVojta.json` | `ComparatorChallenges.UnboundedVojta` | `OAI.NumberTheory.Vojta.Unbounded.RelativeTruncatedHeight` | oui |
| `ComparatorChallenges/UniformCommutator.json` | `ComparatorChallenges.UniformCommutator` | `OAI.Analysis.Commutator.Main` | non |
| `ComparatorChallenges/UniformFourier.json` | `ComparatorChallenges.UniformFourier` | `OAI.Computability.FourierTransform.Main` | oui |
| `ComparatorChallenges/UniformGamma.json` | `ComparatorChallenges.UniformGamma` | `OAI.Analysis.TracialSplitting.Challenge` | oui |
| `ComparatorChallenges/UniformKServer.json` | `ComparatorChallenges.UniformKServer` | `OAI.Combinatorics.UniformKServer.Main` | non |
| `ComparatorChallenges/UniformSparsestCut.json` | `ComparatorChallenges.UniformSparsestCut` | `OAI.Combinatorics.SparsestCut.Main` | oui |
| `ComparatorChallenges/UniqueGamesTheorem.json` | `ComparatorChallenges.UniqueGamesTheorem` | `OAI.Computability.UniqueGames.Main` | oui |
| `ComparatorChallenges/UniversalFInfinity.json` | `ComparatorChallenges.UniversalFInfinity` | `OAI.GroupTheory.UniversalGroup.Main` | oui |
| `ComparatorChallenges/UniversalTensorSquares.json` | `ComparatorChallenges.UniversalTensorSquares` | `OAI.RepresentationTheory.UniversalSquare.Main` | non |
| `ComparatorChallenges/VPVNP.json` | `ComparatorChallenges.VPVNP` | `OAI.Computability.VPVNP.ClassSeparation` | oui |
| `ComparatorChallenges/VariableWL.json` | `ComparatorChallenges.VariableWL` | `OAI.Combinatorics.VariableWL.Completeness` | non |
| `ComparatorChallenges/VelocityHemisphere.json` | `ComparatorChallenges.VelocityHemisphere` | `OAI.Probability.Ballisticity.VelocityHemisphere` | non |
| `ComparatorChallenges/VertexAlgebraNet.json` | `ComparatorChallenges.VertexAlgebraNet` | `OAI.RepresentationTheory.VertexAlgebra.MinimalComparator` | non |
| `ComparatorChallenges/VertexCover.json` | `ComparatorChallenges.VertexCover` | `OAI.Computability.VertexCover.Main` | oui |
| `ComparatorChallenges/VlasovMaxwell.json` | `ComparatorChallenges.VlasovMaxwell` | `OAI.Analysis.VlasovMaxwell.Main` | oui |
| `ComparatorChallenges/WLIdentification.json` | `ComparatorChallenges.WLIdentification` | `OAI.Computability.WLIdentification.Main` | non |
| `ComparatorChallenges/WeakHessian.json` | `ComparatorChallenges.WeakHessian` | `OAI.Geometry.WeakHessian.Main` | oui |
| `ComparatorChallenges/WeakMTWGlobalSupport.json` | `ComparatorChallenges.WeakMTWGlobalSupport` | `OAI.Geometry.WeakMTW.Main` | oui |
| `ComparatorChallenges/WeightedSweepMoments.json` | `ComparatorChallenges.WeightedSweepMoments` | `OAI.Probability.CubeShuffle.WeightedMoments` | non |
| `ComparatorChallenges/WeisfeilerLeman.json` | `ComparatorChallenges.WeisfeilerLeman` | `OAI.Computability.WeisfeilerLeman.Main` | non |
| `ComparatorChallenges/WitnessedChoice.json` | `ComparatorChallenges.WitnessedChoice` | `OAI.Computability.WitnessedChoice.Main` | non |
| `ComparatorChallenges/YamabeFamily.json` | `ComparatorChallenges.YamabeFamily` | `OAI.Yamabe.Family` | oui |
| `ComparatorChallenges/YauCounterexample.json` | `ComparatorChallenges.YauCounterexample` | `OAI.Geometry.NodalSets.Main` | oui |
| `ComparatorChallenges/ZagierMZV.json` | `ComparatorChallenges.ZagierMZV` | `OAI.NumberTheory.Transcendence.MixedTate.ZagierMZV` | oui |

## Ce que ce document n'établit pas

- Aucune compilation Lean, aucun fichier Lean modifié, le comparateur n'a pas été exécuté ; aucune preuve n'a été vérifiée.
- Le nombre de fichiers sous `lean/` hors `ComparatorChallenges/` n'a pas été mesuré ; les blocs `related_formalizations`, `automation` et `acknowledgements` du YAML n'ont pas été recensés.
- Le chiffre « ~42% » de `history.md` n'est pas une mesure de ce document.
- Le corps de l'issue #32477 rapporte des chiffres des 14 et 16/12/2026 (199→200 sources, 455→458 JSON) ; ils ne sont pas re-mesurés ici. Tous les comptes publiés dans ce document sont ceux du 2026-12-17 (UTC), au commit `d8a83e9`.
- Les configurations ne sont pas compilées, et rien ici ne dit qu'un `solution_module` prouve effectivement son `challenge_module`.

## Historique

- 2026-12-17 : mesure initiale (issue #32477).
