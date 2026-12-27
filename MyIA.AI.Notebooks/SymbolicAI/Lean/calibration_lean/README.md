# Calibration Lean

Cibles de calibration du prouveur pour benchmarker le prouveur Lean multi-agents.

Ces cibles sont des preuves **courtes, auto-contenues** du Dilemme du Prisonnier
(jeu 2×2) que le harnais multi-agents ([`agent_tests/prover/`](../agent_tests/prover/))
doit pouvoir clore de bout en bout. Chaque cible est étiquetée par un **niveau de
difficulté P1–P5** (la taxonomie du harnais, du plus facile au plus dur) et
exerce un chemin tactique distinct : recherche de lemme Mathlib puis repli (P3),
analyse par cas sur `Fin 2` (P2), preuve négative par contre-exemple (P1+P2), ou
décomposition en sous-buts avec augmentation de `sorry` (P4). Les quatre étant
prouvées, le module sert de **suite de régression** pour détecter toute
régression du prouveur.

## Statut

- **Toolchain** : v4.33.0 (v4.32.1 → v4.33.0 via #14773, Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d` ; bump pur, aucune adaptation de source)
- **Compte de sorry** : 0 en production (les 4 cibles de calibration sont prouvées ; un ancien compte de « 4 sorry » correspondait à du texte de docstring à l'intérieur de blocs `/-- ... -/`, pas à des termes `sorry` réels)
- **Build** : `lake build Calibration` -- SUCCESS
- **Dépendances** : Mathlib4
- **Couverture i18n (EPIC #4980)** : lake entièrement bilingue FR/EN — les modules `.lean` livrés en FR canonique + leurs siblings `*_en.lean` miroirs sur `main` : le **racine agrégateur** `Calibration.lean` (FR-only-by-design, imports-only, sans sibling) et les feuilles `Calibration/{Doomsday,Nash,Nim}_en.lean` + racine `Calibration_en.lean` côté EN. Convention EPIC #4980 Option A : docstrings `/-- ... -/` et commentaires `-- ...` diffèrent entre FR et EN, signatures et preuves byte-identiques. Le **racine agrégateur** FR/EN est *by design* ne porte pas de déclaration (rôle imports-only).

## Modules

| Fichier | `_en` | sorry | Description |
|---------|-------|-------|-------------|
| `Calibration.lean` | `Calibration_en.lean` | 0 | **Racine agrégateur** (FR-only-by-design, imports-only : `Nash` + `Nim` + `Doomsday`) ; pas de code de preuve, jumeau EN frère `Calibration_en.lean` |
| `Calibration/Doomsday.lean` | `Doomsday_en.lean` | 0 | Algorithme Doomsday (calcul du jour de la semaine, anchor calendar) |
| `Calibration/Nash.lean` | `Nash_en.lean` | 0 | Cibles de calibration du prouveur sur le Dilemme du Prisonnier 2×2 (C/D/E/F) |
| `Calibration/Nim.lean` | `Nim_en.lean` | 0 | Théorie du jeu de Nim (stratégie gagnante Nim-somme) |

## Cibles de calibration

Les quatre cibles vivent dans [`Calibration/Nash.lean`](Calibration/Nash.lean),
sur le Dilemme du Prisonnier (`C` = Coopérer, `D` = Trahir). Chacune exerce un
chemin tactique distinct du harnais :

| Cible | Théorème | Niveau | Ce qu'elle exerce |
|-------|----------|--------|-------------------|
| **C** | `strictly_domin_defect_pd` | P3 | Recherche d'un lemme Mathlib inexistant + repli sur l'analyse par cas (`fin_cases` + `decide`) |
| **D** | `pd_defect_is_pure_ne` | P2 | Analyse par cas `Fin 2` + comparaisons `Int` sur les deux joueurs (`norm_num`) |
| **E** | `pd_cooperate_not_ne` | P1+P2 | Preuve **négative** : construire un témoin de déviation (`rcases` + `norm_num`) |
| **F** | `pd_defect_is_ne_decomposable` | P4 | Cas d'**augmentation de sorry** : le harnais ne doit pas revenir en arrière quand le `sorry` augmente mais le build passe |

Les quatre sont **prouvées avec 0 `sorry`** en production. La cible F porte le
mot « sorry » dans sa docstring (elle décrit le chemin `constructor` + 2 `sorry`
que le prouveur *devrait* tenter) ; l'implémentation actuelle réutilise la preuve
de D via `exact`, d'où le faux positif `grep` documenté plus bas.

*Les quatre cibles (Dilemme du Prisonnier 2×2) ordonnées par le chemin tactique
qu'elles forcent le harnais à emprunter — du plus simple (P1) au plus exigeant (P4) :*

```mermaid
flowchart LR
    E["Cible E — P1+P2<br/>pd_cooperate_not_ne<br/><i>preuve négative</i>"]
    D["Cible D — P2<br/>pd_defect_is_pure_ne<br/><i>analyse par cas Fin 2</i>"]
    C["Cible C — P3<br/>strictly_domin_defect_pd<br/><i>lemme manquant → repli</i>"]
    F["Cible F — P4<br/>pd_defect_is_ne_decomposable<br/><i>augmentation de sorry</i>"]

    E -->|"rcases + norm_num<br/>(témoin de déviation)"| E2["NE rejeté"]
    D -->|"fin_cases + norm_num<br/>(comparaisons Int)"| D2["Équilibre de Nash"]
    C -->|"decide + fin_cases<br/>(repli du P3)"| C2["Défection dominante"]
    F -->|"constructor + sorry<br/>(anti-retour harnais)"| F2["Décomposition OK"]
```

## Notes

- Ce module benchmark la capacité du prouveur Lean multi-agents à clore des preuves de type manuel
- Toutes les cibles sont désormais fermées ; le module est conservé comme suite de régression permanente pour les changements du prouveur
- **Frontière avec `Grothendieck/grothendieck_lean/Grothendieck/Calibration.lean`** (arbitrage #13212 : **GARDER AUTONOME**) — ce lake est le consommable effectif du harnais (paths codés dans `agent_tests/prover/config.py`, cibles C-F sur la taxonomie P1-P5). Le module Grothendieck (Partie 5 de l'hommage, `trivial_le_discrete`/`pullback_top`/`zariski_eq_pretopology`/`isSheaf_trivial`) porte 4 cibles de micro-preuve dans le même esprit mais sur la topologie catégorique, consommées uniquement par `Lean-15b` : zéro déclaration partagée, zéro import partagé, consommateurs disjoints. Consolider ferait porter `CategoryTheory.Sites` + `BigZariski` au lake de calibration (god-lake, coût build/cache #4362).
- Vérification : comptage code-level (docstrings `/-- ... -/` et commentaires `-- ...` strippés) = **0** `sorry` en production (cf [README Lean](../Lean-01-Setup-Lean-Python.ipynb)). NB : le `grep -nE '^[^/]*\bsorry\b' Calibration/Nash.lean` naïf retourne **3** correspondances sur main — toutes en prose dans la docstring de la cible F (L90/96/97), pas des termes de preuve

## Conclusion

Ce projet est une **suite de calibration** pour le prouveur Lean multi-agents :
quatre cibles de preuve de type manuel (C / D / E / F) dans
`Calibration/Nash.lean`, toutes **prouvées avec 0 `sorry`**
(`lake build Calibration` SUCCESS, toolchain `v4.33.0`).

### Pourquoi ce module existe

Les cibles benchmarkent la capacité du prouveur à clore des preuves courtes et
auto-contenues de bout en bout. Les quatre étant désormais fermées, le module
est conservé comme **suite de régression permanente** : tout changement du
prouveur qui casse l'une de ces preuves remonte ici comme un échec de build.

*La boucle de régression — comment ces quatre cibles protègent le prouveur :*

```mermaid
flowchart TD
    HARNESS["Changement du prouveur<br/>multi-agents (agent_tests/prover/)"]
    BUILD["lake build Calibration"]
    TARGETS["Cibles C / D / E / F<br/>(4 chemins tactiques distincts)"]
    OK["Build SUCCESS — 0 sorry<br/>pas de régression"]
    FAIL["Échec de build<br/>régression détectée"]

    HARNESS --> BUILD
    BUILD --> TARGETS
    TARGETS -->|"les 4 tiennent"| OK
    TARGETS -.->|"l'une casse"| FAIL
    OK -->|"suite ré-armée<br/>(cycle suivant)"| HARNESS
```

### La leçon du faux positif grep

Un ancien compte de « 4 `sorry` » était un **artéfact de mesure** — le mot
« sorry » apparaissait à l'intérieur de docstrings `/-- ... -/` (prose), pas
comme termes de preuve. Un `grep sorry` naïf sur-comptait, et le grep ancré
`grep -nE '^[^/]*\bsorry\b'` n'est **pas suffisant non plus** : il n'exclut que
les lignes *commençant* par `/`, donc le corps indenté d'une docstring matche
encore — sur main il retourne 3 correspondances de prose (docstring de la
cible F). La vérification correcte strippe les blocs de docstring avant de
compter ; le comptage code-level retourne 0. La même distinction —
`sorry` la tactique vs « sorry » le mot — s'applique à toute la série Lean.

### Où aller ensuite

- **Harnais du prouveur** : [`agent_tests/prover/`](../agent_tests/prover/) — le prouveur multi-agents que ces cibles calibrent.
- **Cibles de production** : [`conway_lean/`](../../../SciencesCalcul/Informatique/Automata/conway_lean/),
  [`knot_lean/`](../../../SciencesCalcul/Mathematiques/Noeuds/knot_lean/) — projets Lean sur lesquels le prouveur
  s'exécute également.
