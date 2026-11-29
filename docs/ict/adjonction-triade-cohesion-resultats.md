# Bras Cohésion de la triade de substrats — résultats mesurés

> **Résultats du bras Cohésion**, deuxième bras de la triade, exécutés selon le scellé
> [`adjonction-triade-cohesion-pre-enregistrement.md`](adjonction-triade-cohesion-pre-enregistrement.md),
> qui n'a pas été modifié après sa première exécution. Les mesures sont rapportées telles
> quelles, y compris celles qui contredisent le scellé : une prédiction est fausse (§ 6) et deux
> écarts sont nommés (§ 7).

**Cycle** : worker des 2026-11-28 et 2026-11-29 (UTC). **Lane** : `myia-po-2023:CoursIA`.
**Issue** : [#8182](https://github.com/jsboige/CoursIA/issues/8182) — artère
[#4588](https://github.com/jsboige/CoursIA/issues/4588).
**Organe** : `ict/adjonction_triade_cohesion.py`. **Artefact** :
`ict/results/adjonction_triade_cohesion_results.json`. **Test** :
`ict/tests/test_adjonction_triade_cohesion.py`.

## Verdict

Les huit portes du scellé sont franchies. Le verdict opérationnel est **`CARRIED_BY_COHESION`** :
sur ce substrat, dans ce régime et à cet horizon, la signature structurée est portée par le
couplage de voisinage ; aucun des trois couplages non locaux de même capacité ne la porte — ils
s'éteignent tous. La spécification du prototype est **`SUPPORTED_SPECIFICATION`** ; la triade
reste **`INCOMPLETE_2_OF_3_ARMS_EXECUTED`**, avec `categorical_adjunction = NOT_ESTABLISHED` :
**ce bras n'établit aucune adjonction catégorielle** (§ 9).

## 1. Ce qui a été exécuté

L'ordre du scellé (§ 12) a été tenu ; l'historique git de la PR en porte la trace, dans cet
ordre.

| Étape | État |
|---|---|
| 1. Scellé committé | fait, avant toute exécution |
| 2. Organe | écrit : quatre bras, certificat d'extinction, observables, portes, verdicts |
| 3. Banc exécuté, artefact produit | fait : `62` exécutions, sans réglage intermédiaire |
| 4. Test, suite du package, cliquet de collection | fait : `105` items ; le cliquet de collection de la jambe `ict/tests/` est relevé dans la même PR |
| 5. Le présent document et sa ligne dans le [README](README.md) | fait |

Le bras compare quatre couplages du **même** système Gray-Scott (`ict.reaction_diffusion`,
appelé par import et non modifié) : le porteur `local` — c'est le `laplacian` de l'organe —, la
lecture S1 `s1_uncoupled` (aucun couplage), et deux contrôles non locaux de même capacité,
`rewired` (quatre sources tirées au hasard) et `mean_field` (champ moyen). L'étude principale
porte sur un germe de côté `s = 12`, cinq graines, `6000` pas ; le balayage fait varier la
taille du germe sur deux graines.

## 2. L'instrument est-il le même ? (G1, G8)

| Porte | Mesure | Résultat |
|---|---|---|
| G1 — pas générique du bras `local` contre `GrayScott.step`, `200` pas | égalité bit-à-bit des deux champs | franchie |
| G8 — bras `local`, `s = 12`, graine `0`, `6000` pas contre `GrayScott.run` | égalité bit-à-bit des deux champs | franchie |

Les quatre bras partagent ce pas vérifié : la comparaison porte bien sur l'organe de la série,
seul l'opérateur de couplage change d'un bras à l'autre. Le contrôle positif de la famille
d'opérateurs tient aussi : un `rewired` dont les sources tombent sur les quatre voisins est
`laplacian`, bit-à-bit (§ 7, premier écart).

## 3. Étude principale (`s = 12`, horizon `6000` pas)

Vingt exécutions : quatre bras, cinq graines. Les lignes éteintes portent les diagnostics du
pas d'arrêt ; `cv`, `ρ₁` et le nombre de taches n'y sont pas évalués, puisque l'état éteint est
certifié irréversible (scellé, § 4).

| Bras | Graine | État | Pas | ⟨V⟩ | max V | cv | ρ₁ | Taches | Signature |
|---|---|---|---|---|---|---|---|---|---|
| `local` | 0 | `SUSTAINED` | 6000 | `0.07385` | `0.40584` | `1.504` | `0.94` | `30` | oui |
| `local` | 1 | `SUSTAINED` | 6000 | `0.04767` | `0.39416` | `2.021` | `0.9494` | `22` | oui |
| `local` | 7 | `SUSTAINED` | 6000 | `0.0747` | `0.4016` | `1.492` | `0.9388` | `29` | oui |
| `local` | 42 | `SUSTAINED` | 6000 | `0.06766` | `0.39817` | `1.603` | `0.9415` | `31` | oui |
| `local` | 99 | `SUSTAINED` | 6000 | `0.06608` | `0.40032` | `1.63` | `0.9432` | `30` | oui |
| `s1_uncoupled` | 0 | `EXTINCT` | 72 | `0.0008363` | `0.097834` | — | — | — | non |
| `s1_uncoupled` | 1 | `EXTINCT` | 67 | `0.001165` | `0.10011` | — | — | — | non |
| `s1_uncoupled` | 7 | `EXTINCT` | 72 | `0.000849` | `0.098998` | — | — | — | non |
| `s1_uncoupled` | 42 | `EXTINCT` | 70 | `0.0009587` | `0.099652` | — | — | — | non |
| `s1_uncoupled` | 99 | `EXTINCT` | 69 | `0.001041` | `0.099292` | — | — | — | non |
| `rewired` | 0 | `EXTINCT` | 5 | `0.008414` | `0.079922` | — | — | — | non |
| `rewired` | 1 | `EXTINCT` | 6 | `0.007682` | `0.084692` | — | — | — | non |
| `rewired` | 7 | `EXTINCT` | 5 | `0.008407` | `0.097467` | — | — | — | non |
| `rewired` | 42 | `EXTINCT` | 5 | `0.008479` | `0.087493` | — | — | — | non |
| `rewired` | 99 | `EXTINCT` | 5 | `0.008316` | `0.085277` | — | — | — | non |
| `mean_field` | 0 | `EXTINCT` | 4 | `0.00919` | `0.091514` | — | — | — | non |
| `mean_field` | 1 | `EXTINCT` | 4 | `0.008945` | `0.093006` | — | — | — | non |
| `mean_field` | 7 | `EXTINCT` | 4 | `0.009184` | `0.091119` | — | — | — | non |
| `mean_field` | 42 | `EXTINCT` | 4 | `0.009146` | `0.099163` | — | — | — | non |
| `mean_field` | 99 | `EXTINCT` | 4 | `0.009197` | `0.097525` | — | — | — | non |

Lecture, bras par bras :

- **Porteur `local`** — `SUSTAINED` et `SIGNATURE` sur les `5` graines, à l'horizon. Le champ
  est hétérogène (`cv` entre `1.492` et `2.021`), corrélé localement (`ρ₁` entre `0.9388` et
  `0.9494`), composé de `22` à `31` taches. La variance de `V` déduite des diagnostics
  (`cv²·⟨V⟩²`, non stockée dans l'artefact) s'étend de `0.009284` à `0.01242` : l'ancrage
  committé d'ICT-09 (`0.00950`) tombe dans cet intervalle — c'est un repérage, pas une
  conclusion.
- **Lecture S1, `s1_uncoupled`** — `EXTINCT` sur les `5` graines, entre les pas `67` et `72`.
  Sans couplage, le bruit initial ne survit pas : la structure du porteur est invisible dans
  cette lecture.
- **`rewired`** — `EXTINCT` sur les `5` graines, aux pas `5` et `6`.
- **`mean_field`** — `EXTINCT` sur les `5` graines, au pas `4`.

Le maximum de `V` à l'arrêt des quinze bras éteints (`0.079922` à `0.10011`) est inférieur à
`v_c = F + k = 0.1016`, comme l'exige le certificat (scellé, § 4).

## 4. Balayage de taille (graines `0` et `42`)

Quarante-deux exécutions à `s ∈ {4, 12, 32, 64, 80, 96}`. Le bras `mean_field` n'est exécuté
qu'aux tailles `{12, 80, 96}`, comme scellé. Dans chaque colonne, les valeurs se lisent
graine `0` / graine `42`.

### 4.1 Porteur `local`

| `s` | État | ⟨V⟩ | cv | ρ₁ | Taches |
|---|---|---|---|---|---|
| 4 | SUSTAINED (6000 pas) / SUSTAINED (6000 pas) | `0.04611` / `0.04093` | `2.064` / `2.221` | `0.9489` / `0.9506` | `22` / `18` |
| 12 | SUSTAINED (6000 pas) / SUSTAINED (6000 pas) | `0.07385` / `0.06766` | `1.504` / `1.603` | `0.94` / `0.9415` | `30` / `31` |
| 32 | SUSTAINED (6000 pas) / SUSTAINED (6000 pas) | `0.09156` / `0.08986` | `1.28` / `1.299` | `0.9305` / `0.9314` | `46` / `45` |
| 64 | SUSTAINED (6000 pas) / SUSTAINED (6000 pas) | `0.09519` / `0.09498` | `1.239` / `1.242` | `0.9278` / `0.9281` | `47` / `49` |
| 80 | SUSTAINED (6000 pas) / SUSTAINED (6000 pas) | `0.08745` / `0.08849` | `1.325` / `1.314` | `0.9329` / `0.9315` | `41` / `44` |
| 96 | EXTINCT (63 pas) / EXTINCT (63 pas) | `0.09428` / `0.09436` | — | — | — |

Les dix exécutions soutenues portent toutes la signature.

### 4.2 Les trois autres bras

Ils sont tous éteints. Pas d'extinction :

| `s` | `rewired` | `mean_field` | `s1_uncoupled` |
|---|---|---|---|
| 4 | EXTINCT (4) / EXTINCT (4) | non exécuté | EXTINCT (72) / EXTINCT (66) |
| 12 | EXTINCT (5) / EXTINCT (5) | EXTINCT (4) / EXTINCT (4) | EXTINCT (72) / EXTINCT (70) |
| 32 | EXTINCT (8) / EXTINCT (9) | non exécuté | EXTINCT (72) / EXTINCT (74) |
| 64 | EXTINCT (25) / EXTINCT (24) | non exécuté | EXTINCT (72) / EXTINCT (74) |
| 80 | EXTINCT (79) / EXTINCT (79) | EXTINCT (80) / EXTINCT (80) | EXTINCT (72) / EXTINCT (74) |
| 96 | EXTINCT (62) / EXTINCT (62) | EXTINCT (62) / EXTINCT (62) | EXTINCT (72) / EXTINCT (74) |

État du champ à l'arrêt :

| `s` | Bras | ⟨V⟩ à l'arrêt | max V à l'arrêt |
|---|---|---|---|
| 4 | `rewired` | `0.005997` / `0.005926` | `0.086483` / `0.083244` |
| 4 | `s1_uncoupled` | `0.0001032` / `0.0001415` | `0.097834` / `0.10128` |
| 12 | `rewired` | `0.008414` / `0.008479` | `0.079922` / `0.087493` |
| 12 | `mean_field` | `0.00919` / `0.009146` | `0.091514` / `0.099163` |
| 12 | `s1_uncoupled` | `0.0008363` / `0.0009587` | `0.097834` / `0.099652` |
| 32 | `rewired` | `0.02437` / `0.0234` | `0.086801` / `0.083357` |
| 32 | `s1_uncoupled` | `0.006048` / `0.005252` | `0.097834` / `0.098727` |
| 64 | `rewired` | `0.08339` / `0.08539` | `0.097811` / `0.10022` |
| 64 | `s1_uncoupled` | `0.02411` / `0.02109` | `0.097834` / `0.098727` |
| 80 | `rewired` | `0.09937` / `0.1006` | `0.099377` / `0.10065` |
| 80 | `mean_field` | `0.09791` / `0.09826` | `0.097908` / `0.09826` |
| 80 | `s1_uncoupled` | `0.03766` / `0.03296` | `0.097834` / `0.098727` |
| 96 | `rewired` | `0.0988` / `0.09897` | `0.098803` / `0.098976` |
| 96 | `mean_field` | `0.09882` / `0.09891` | `0.098818` / `0.098909` |
| 96 | `s1_uncoupled` | `0.05416` / `0.04746` | `0.097834` / `0.098727` |

Lecture :

- **Le porteur soutient une signature de `s = 4` à `s = 80`**, sur les deux graines, et
  **s'éteint à `s = 96`**, au pas `63`. La signature ne tient donc pas à une seule taille de
  germe ; elle a une borne supérieure. À `s = 96`, le germe couvre la grille entière (scellé,
  § 3.3 et prédiction P-b) : la condition initiale n'est hétérogène que par le bruit, et le
  porteur s'y éteint un pas après les deux autres bras couplés.
- **Les contrôles non locaux s'éteignent à toutes les tailles**, y compris en sur-critique
  (`s = 80`, `s = 96`) : c'est la porte G7. En sur-critique, ils **allument bien** le champ :
  à l'arrêt, `⟨V⟩` et `max(V)` sont égaux à trois chiffres significatifs sur les `8`
  exécutions, et tous deux entre `0.097` et `0.101` — le champ est devenu homogène avant de
  mourir.
- **`rewired` vit d'autant plus longtemps que le germe est grand** : du pas `4` à `s = 4` au
  pas `79` à `s = 80`. À `s = 96`, il s'éteint au pas `62`, comme `mean_field`.
- **`s1_uncoupled` s'éteint entre les pas `66` et `74`**, quelle que soit la taille.

## 5. Portes et verdicts

| Porte | Contenu (scellé, § 7) | Mesure | Franchie |
|---|---|---|---|
| G1 | l'organe est le même (`200` pas) | égalité bit-à-bit | oui |
| G2 | le porteur soutient (`≥ 4` graines sur `5`) | `SUSTAINED` sur `5/5` graines | oui |
| G3 | le porteur est structuré (`≥ 4` graines sur `5`) | `SIGNATURE` sur `5/5` graines | oui |
| G4 | la lecture S1 est aveugle | `EXTINCT` sur `5/5` graines | oui |
| G5 | le champ moyen ne porte pas la signature | aucune `SIGNATURE` sur `5/5` | oui |
| G6 | le recâblage creux ne porte pas la signature | aucune `SIGNATURE` sur `5/5` | oui |
| G7 | les contrôles non locaux en sur-critique ne portent pas la signature | aucune `SIGNATURE` sur les `8` exécutions | oui |
| G8 | l'organe est le même sur tout l'horizon (`6000` pas) | égalité bit-à-bit | oui |

Comptes par bras, étude et balayage réunis :

| Bras | Exécutions | `SUSTAINED` | `EXTINCT` | `RESIDUAL` | `SIGNATURE` |
|---|---|---|---|---|---|
| `local` | 17 | 15 | 2 | 0 | 15 |
| `s1_uncoupled` | 17 | 0 | 17 | 0 | 0 |
| `rewired` | 17 | 0 | 17 | 0 | 0 |
| `mean_field` | 11 | 0 | 11 | 0 | 0 |
| total | 62 | 15 | 47 | 0 | 15 |

Trois niveaux de verdict, disjoints (scellé, § 8) :

- **Opérationnel — `CARRIED_BY_COHESION`.** La question du bras était : *la signature structurée
  survit-elle à la seule suppression de la localité ?* Réponse mesurée : non.
- **Spécification — `SUPPORTED_SPECIFICATION`.** La lecture S2 exhibe une structure soutenue et
  la lecture S1 ne la voit pas. Ce verdict ne dit rien de l'existence d'une adjonction.
- **Triade — `INCOMPLETE_2_OF_3_ARMS_EXECUTED`.** Deux bras sur trois sont exécutés ; la
  Solidité ne l'est pas ; le verdict de l'Élasticité n'est pas lu ici (il vit dans l'artefact
  de la PR sœur [#29214](https://github.com/jsboige/CoursIA/pull/29214)) ;
  `categorical_adjunction = NOT_ESTABLISHED`.

Le verdict ne se lit pas plus fort que sa mesure. G5, G6 et G7 sont franchies **par extinction**
des contrôles : aucun couplage non local ne survit, le trio de structure n'a donc jamais eu à
juger un champ non local soutenu. Ce que l'expérience discrimine, c'est **extinction contre
signature**, et non **champ homogène contre motif**. Aucun état `RESIDUAL` et aucun état
`SUSTAINED` sans structure ne sont observés.

## 6. Prédictions du scellé (§ 9) : tenues ou fausses

Les prédictions n'étaient pas des portes ; elles sont néanmoins rapportées.

| Prédiction | Observation | Statut |
|---|---|---|
| **P-a** — `local` à `s = 12` soutient et porte la signature sur la majorité des graines | `SUSTAINED` `5/5`, `SIGNATURE` `5/5` | tenue |
| **P-b** — `s1_uncoupled` est éteint à toutes les tailles, y compris `s = 96` | `EXTINCT` `17/17` | tenue |
| **P-c** — `mean_field` s'éteint à toutes les tailles, y compris en sur-critique | `EXTINCT` `11/11`, sur les trois tailles exécutées | tenue |
| **P-d** — `rewired` ne porte pas la signature ; son issue n'est pas prédite | aucune signature ; issue observée : `EXTINCT` `17/17` | tenue |
| **P-e** — `local` à `s = 4` s'éteint (germe trop petit pour amorcer), et le balayage montre une réponse en dose du porteur entre `s = 4` et `s = 96` | à `s = 4` : `SUSTAINED` et `SIGNATURE` `2/2` ; une réponse en dose est observée, non monotone, terminée par l'extinction à `s = 96` | **fausse** (premier membre ; second membre observé, non monotone) |
| **P-f** — aucun bras ne produit de motif sans hétérogénéité spatiale : un état `SUSTAINED` non `STRUCTURED` reste possible, jamais une `SIGNATURE` sur un champ uniforme | aucune `SIGNATURE` sans structure ; aucun état `SUSTAINED` non `STRUCTURED` non plus (`0` sur `62`) | tenue, sans instance du cas limite |

**P-e est fausse**, par son premier membre. Le scellé attendait qu'un germe de côté `4` soit
trop petit pour amorcer la réaction. Il ne l'est pas : le porteur y soutient une signature, sur
les deux graines (`22` et `18` taches). Le second membre — une réponse en dose du porteur — est
observé, mais son profil n'est pas monotone : sur chaque graine le nombre de taches croît de
`s = 4` à `s = 64` (`22`, `30`, `46`, `47` pour la graine `0` ; `18`, `31`, `45`, `49` pour la
graine `42`), il décroît à `s = 80` (`41` et `44`), et le porteur s'éteint à `s = 96`. Aucun
seuil n'a été ajusté à la suite de cette observation.

## 7. Écarts entre le scellé et ce qui a été fait ou observé

Deux écarts, rapportés ici ; **le scellé n'a pas été modifié**. Aucun ne touche une porte, un
seuil ou une branche de verdict.

**Premier écart — parenthésage de la somme du bras `rewired`** (écart d'exécution, nommé avant
la première mesure). Le scellé (§ 3.2) prescrit d'écrire cette somme sous la forme
`((a+b) + (c+d))`, et exige par ailleurs que `rewired` coïncide bit-à-bit avec `laplacian`
quand les sources tombent sur les quatre voisins. `laplacian` additionne de gauche à droite :
les deux clauses ne peuvent pas tenir ensemble. L'organe écrit donc `(((a + b) + c) + d)` —
somme explicite de quatre termes, ordre entièrement spécifié, comme le veut le scellé — et
c'est le contrôle bit-à-bit qui est tenu. Un test vérifie, sur un champ tiré au hasard, que le
parenthésage prescrit n'est pas `laplacian` au bit près, et borne leur écart par huit fois le
produit de l'epsilon de la double précision et de la valeur absolue maximale du champ. La borne
est relative à l'échelle du champ : l'écart mesuré vaut `2` fois l'epsilon à l'échelle `1` et
`6,4` fois à l'échelle `10`, et une borne absolue de huit epsilons est fausse dès l'échelle `3`.

**Second écart — une phrase de conséquence du certificat** (écart d'observation). Le scellé
annonce (§ 4, conséquence (4.2)) : « Le bras `s1_uncoupled`, qui décroît vite, en profite ;
les autres vont en général au bout. » L'observation est inverse. Sur les `62` exécutions, `47`
s'arrêtent par le certificat : la totalité des `45` exécutions des trois autres bras, et les
`2` exécutions du porteur à `s = 96`. Les `15` qui vont au bout sont toutes des exécutions du
porteur. Les deux contrôles couplés s'éteignent tous (`28` sur `28`), entre les pas `4` et
`80`. L'arrêt anticipé reste légitime au sens du scellé — il découle du certificat (4.1), qui
rend l'état éteint irréversible — et un test pousse une exécution de `s1_uncoupled` jusqu'à
l'horizon, sans arrêt, et retrouve le même état.

## 8. Reproduction

- **Artefact** — depuis `MyIA.AI.Notebooks/IIT/ICT-Series/`,
  `python -m ict.adjonction_triade_cohesion` réécrit
  `ict/results/adjonction_triade_cohesion_results.json`. Le fichier est écrit en octets : ses
  fins de ligne ne dépendent pas de la plateforme, et une ré-exécution redonne le fichier
  committé.
- **Test** — depuis `ict/tests/`, `pytest test_adjonction_triade_cohesion.py` exécute les
  `105` items du bras, le dossier `ICT-Series/` étant importable (installation du package en
  mode éditable, comme en CI). Le test fixe l'organe (G1, G8), vérifie chaque branche de
  verdict sur les combinaisons de portes, contrôle le certificat et son arrêt anticipé,
  vérifie que le balayage reproduit exactement les lignes de l'étude principale à `s = 12`,
  et compare l'artefact committé à une exécution fraîche (`rel = 1e-12`, `abs = 1e-15`,
  convention de la série).
- **Déterminisme** — trois bras n'emploient que des opérations élément par élément ; la seule
  réduction de la dynamique, la moyenne du champ du bras `mean_field`, est exactement arrondie
  (`math.fsum`), de même que les observables. Un test relance un protocole réduit et un bras à
  l'horizon scellé, et exige le même rapport.

## 9. Ce que ce bras n'établit pas

1. **Aucune adjonction catégorielle.** Le bras mesure une différence de comportement entre
   couplages de même capacité ; `Free ⊣ Forgetful` reste une lecture.
2. **Rien sur la triade complète.** Deux bras sur trois sont exécutés ; `arms_executed = 2` est
   une constante du scellé, pas une mesure de ce bras — la PR sœur #29214 était ouverte au
   moment d'écrire ces lignes. La Solidité n'est pas exécutée.
3. **Un substrat, un régime, une géométrie.** Gray-Scott aux paramètres de Pearson, réseau 2D
   périodique, `dt = 1` : le théorème du réacteur mélangé (scellé, § 4.2) porte sur le système
   continu et n'est ici qu'une source de prédictions.
4. **Un horizon borné.** Éteint est certifié ; soutenu et structuré le sont à `6000` pas. Un
   motif qui s'effondrerait après n'est pas distingué.
5. **La localité n'est pas séparée du temps de mélange.** Les deux contrôles non locaux sont
   des mélangeurs rapides : en sur-critique, leur champ est homogène à l'arrêt. L'expérience ne
   dit pas si un couplage à portée finie — non local, mais pas global — soutiendrait une
   signature ; ce contrôle n'a pas été exécuté.
6. **Les portes des contrôles sont franchies par extinction** (§ 5) : le trio de structure n'a
   jamais jugé un champ non local survivant.
7. **Les observables sont géométriques** (scellé, § 5.2) : ni stabilité temporelle, ni
   causalité, ni intégration ne sont mesurées.
8. **Le certificat vaut pour les opérateurs à poids positifs de somme nulle.** Un couplage non
   conservatif en sortirait.
9. **Les seuils sont placés, pas conclus.** Ils sont ancrés sur les sorties committées d'ICT-09
   et sur le théorème du réacteur mélangé (scellé, § 4.2 et § 5.1), tous deux antérieurs à ce
   bras.

---

Voir aussi : le [scellé](adjonction-triade-cohesion-pre-enregistrement.md) (protocole, preuves,
vocabulaire) et le [prototype](strates-as-adjunctions-prototype.md) (§ 2.1 et § 5(c)).
