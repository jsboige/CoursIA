# nf_bb_lean -- consommateur epingle de NF185

Lake Lean 4 qui consomme, **sans vendoring**, le paquet `jpointcalibration`
du depot [wlad-svennik/notes](https://github.com/wlad-svennik/notes) : une
machine de Turing deterministe a deux symboles, 185 etats de travail et 370
transitions, dont l'arret equivaut a une refutation de NF (New Foundations).

| Element | Valeur |
| --- | --- |
| Depot amont | `https://github.com/wlad-svennik/notes` |
| Commit epingle | `604f0f54fd564de283a92776e3c874ed9b529f9c` |
| Archive chargee | `nf-bb185/NF_Eight_Row_185_Verification.zip` |
| SHA-256 de l'archive | `baf0832f57f361ea6dfa74e00152421c5eae6a01ae708a6b63892929b54080a4` |
| Table machine | `candidate.tm`, SHA-256 `5504746071e10a0555754b55efc2da348ebfb1f8e8ab5bc7af474eaad81f60fe` |
| Toolchain | `leanprover/lean4:v4.35.0` (celui du paquet amont) |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` (celui du manifeste amont) |
| Licence amont | aucune licence publiee (ni au niveau du depot, ni dans l'archive) |

## Ce que NF185 etablit

Le theoreme `NFMachine185.halts_iff_nf_refutation`, tel que l'ecrit
`NF185Exact.lean` du pin :

```lean
TM.Halts CS185.Table.machine CS185.Table.start ↔ (𝗡𝗙 ⊢ ⊥)
```

Le membre de gauche parle de la table de transition litterale (etat
initial `k:64`, bande blanche). Celui de droite dit que la version pure de
Quine NF demontre une contradiction. La preuve couvre l'execution non
bornee dans les deux sens. La demonstration suit une chaine de six modules
(completude de l'enumeration finie des mots de preuve, arret des registres
signes exactement quand le but emis a une derivation, simulation non
bornee par la table binaire, equivalence des calculs emissis et de
reference, puis passage a NF pur).

C'est une **recherche de refutation**, pas un record de la fonction du
castor affaire : le theoreme ne donne ni valeur de `BB`, ni borne sur le
nombre d'etats. Et son sens est conditionnel -- si NF est coherente, la
machine ne s'arrete pas.

La portee n'est pas celle du lac voisin `busybeaver_lean`, qui traite de
l'independance d'un enonce d'arret dans PA (Peano) via PA196 : un lien
entre les deux calibrages n'est pas etabli ici.

## Pourquoi un lake separe, et sous cette forme

L'amont ne se presente pas comme un paquet Lake consommable. Il publie ce
travail sous forme d'une **archive** a une revision donnee, et son
`lakefile.toml` ne declare aucune `lean_lib` : il compile ses modules un a
un avec `lean -o` (son `replay.py`). Deux consequences, mesurees sur Lake
5.0.0 / Lean 4.35.0 :

- un `require … from git …` ne peut rien atteindre : il n'y a pas de
  sous-repertoire de paquet a lire, seulement une archive ;
- une dependance par chemin sans `lean_lib` amont laisse `lake build`
  **vert sans elaborer aucun module amont**.

Le lac prend donc la forme d'une **bibliotheque du consommateur**
(`lean_lib «NF185»`) qui porte les 268 modules amont par leurs noms
explicites, sous leur `srcDir` extrait, **et qui est une cible par defaut
au meme titre que le temoin**. Ce point s'est mesure : avec le seul temoin
pour cible par defaut, `lake build` ne construit que sa fermeture par
imports, soit 267 modules : un module amont qu'aucun autre n'importe reste
incompile -- cas de `Table185Order`, retrouve sans ligne de build ni
`.olean` dans quatre builds consecutifs. `fetch_upstream.py` telecharge
l'archive au pin, la confronte a son empreinte, n'en extrait que les sources Lean et
leur table d'epinglage, puis verifie chaque fichier contre cette table.
Tout s'ecrit sous `.lake/upstream/nf185/`, hors depot : aucun module amont
n'est copie, adapte ni commite.

Le fetch s'execute avant le build, par la cle `pre-build-script` du
manifeste de la matrice CI, et une racine declaree sans source rend le
build **rouge a froid** plutot que creux : ajouter `ZzzMissingRoot` aux
`roots` d'une copie du lakefile produit `error: NF185: some modules have
bad imports or could not be read` et un build en echec (mesure ; le
lakefile livre n'a pas ete modifie).

## Cablage CI et temoins

Ce lake a une entree dans `scripts/lean/ci_lakes.json` (`sorry-baseline:
0`, `axiom-target-modules: "*"`, `axiom-fail-on-sorry: true`, allow-list
`@scripts/lean/allow_axioms_nf185.txt`), et ses chemins sont dans l'union
de declenchement de `.github/workflows/lean-ci-matrix.yml`.

Le temoin `NfBb185` reexporte le theoreme amont sous le nom
`NfBb185.witness_halts_iff_nf_refutation`, avec un **enonce complet
recrit** dans les memes notations que chez l'amont (`open NF210 FFL
FFL.FirstOrder`, scope du namespace) : l'unification contre l'enonce amont
est verifiee par Lean, et une derive de l'enonce casserait la compilation.
Il n'utilise aucune des 65 ancres `_private.FrozenSite` : ce sont les 11
ancres de la allow-list qu'il imprime.

La sortie `#print axioms` du temoin est figee par un `#guard_msgs` dans
`NfBb185.lean` : toute derive casse la compilation, sans attendre la CI.
**La garde a ete mesuree dans les deux sens** : temoin casse (`theorem` sans
signature) -> `error: unexpected token ':='` puis `NfBb185` en echec, build
rc 1 ; temoin corrige -> `Built NfBb185`, build rc 0. Elle est necessaire
parce que les `#print axioms` amont ne sont **pas** gardes : contrairement
au lac `busybeaver_lean`, dont l'amont porte un audit garde, la garde vit
ici entierement chez le consommateur. La porte CI complete ce garde en
executant les commandes epinglees (`axiom-declarations`, les deux noms) et
en les confrontant a la allow-list ; elle a ete rejouee telle quelle
(`axiom_check_step.py`, memes entrees que le composite `lean-axiom`) sur un
build reel : `Modules: ['NfBb185']`, 2 declarations epinglees, 14 axiomes
chacune, `forbidden: []`, `has_sorry: False`, rc 0.

`#guard_msgs` **consomme** le message qu'il compare : un journal de build
vert ne porte pas le verdict garde. Le module imprime donc ce verdict une
seconde fois, hors garde, et c'est cette copie qu'audite le mode
`--build-log` ci-dessous.

Le comptage `sorry` de la matrice exclut `.lake/` : les sources amont n'y
entrent pas. Un `sorry` dans la chaine de preuve se lirait comme `sorryAx`
dans les axiomes du temoin, ce que le garde et la porte attrapent tous
deux.

## Construire et auditer

```sh
python3 -I MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/nf_bb_lean/fetch_upstream.py
cd MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/nf_bb_lean
lake exe cache get     # oleans Mathlib de la revision epinglee, comme en CI
lake build
```

Attendu sur les deux declarations epinglees (l'amont
`NFMachine185.halts_iff_nf_refutation` et le temoin) : `propext`,
`Classical.choice`, `Quot.sound` et les onze ancres `native_decide` de la
allow-list, soit 14 axiomes chacune ; aucun `sorryAx`. Mesures du
22/12/2026 sous WSL (20 coeurs, 8 fils, borne 12 Go), noyau Lean 4.35.0 :
avec les deux bibliotheques en cible par defaut, build a froid (aucun
`.olean` amont prealable, oleans Mathlib presents) en 6 min 39, 3411
taches, les 268 modules amont compiles et le temoin avec ; re-build a chaud
en 2 s, `Built NfBb185 (2.4s)`. Ici les oleans des paquets avaient ete
prealablement copies depuis le lac voisin `busybeaver_lean`, a la meme
revision Mathlib : `lake exe cache get` n'a donc pas ete rejoue sur ce lac
-- c'est la commande qu'execute le composite
`.github/actions/lean-build/action.yml` en CI.

Auditer ce qu'un build reel a repondu, hors reseau, depuis la racine du
depot :

```sh
python scripts/lean/audit_nf185_axioms.py --build-log <journal de lake build>
```

Le mode lit les verdicts `#print axioms` du journal, exige d'y trouver les
deux declarations epinglees (un journal vide ou muet est NON CONFORME),
confronte leurs ancres a la allow-list et refuse tout `sorryAx`, y compris
hors de ces declarations. Les autres verdicts, nombreux chez l'amont, sont
rapportes sans etre gates sur leurs ancres : certaines sont relatives ou
privees et le gate CI les normalise au nom complet. Sur le build vert du
22/12 : CONFORME, rc 0, 151 declarations hors perimetre rapportees. Le mode
par defaut (empreinte de l'archive, rapport amont) reste disponible, y
compris dans le carnet `Complexity-08e` : il ne prouve pas que Lean
repondrait la meme chose, et le dit.

Le script `fetch_upstream.py` accepte `--archive <chemin>` pour verifier
une archive deja telechargee et `--check` pour controler la cible sans
ecrire ni telecharger.

## Reference

- Archive epinglee : `https://raw.githubusercontent.com/wlad-svennik/notes/604f0f54fd564de283a92776e3c874ed9b529f9c/nf-bb185/NF_Eight_Row_185_Verification.zip`.
  Depot sans licence publiee : les sources restent hors de ce depot.
- Issue #27537.
