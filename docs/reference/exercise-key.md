# Clé unique d'exercice — l'identité d'un exercice de TP, partageable entre classes

> REFERENCE — vivante — dernière révision 2026-12-24

**Issue** : [#31232](https://github.com/jsboige/CoursIA/issues/31232) (escalade EPF des soutenances du 08/12 : « Faire en sorte que les collisions entre deux classes ne soient plus possibles »).
**Organe** : [`scripts/notebook_tools/curriculum/exercise_key.py`](../../scripts/notebook_tools/curriculum/exercise_key.py) — calcul de clé, résolution de réservation, état d'un catalogue.
**Porteur de la conception** : lane `myia-ai-01:CoursIA-2` ; conception postée dans le fil de l'issue le 08/12/2026.

## 1. Le problème, mesuré

L'exclusivité des réservations vit **dans un classeur** : onglet caché « Listes » (une colonne par ligne de saisie), validation stricte par ligne, script lié `garde_exclusive_onEdit.gs` pour le refus à la saisie, colonne « Contrôle » `DOUBLON` comme filet de sécurité. Deux classes = deux livres indépendants : rien ne relie ce qu'une classe a pris à ce qu'une autre a pris. Mesures du 08/12 : **16 exercices de TP** réservés par deux ou trois classes, **7 sujets de projet** présentés deux fois.

## 2. Ce qui ne peut pas porter une clé

| Identifiant candidat | Pourquoi il ne tient pas (mesure du 08/12) |
|---|---|
| Code d'exercice `EX-…` | Frappé séquentiellement à chaque rafraîchissement du catalogue (`build.py` : `next_ex = max(...) + 1`) ; 9 codes « partagés » désignent un autre exercice. |
| Numéro d'exercice | Sur 700 titres du catalogue, **93** portent un numéro différent de l'ordinal du catalogue : la numérotation diverge d'un carnet à l'autre, et d'une classe à l'autre. |
| Chemin du carnet | **70 des 269** chemins du catalogue ne sont plus dans l'arbre (`3D-01-NeRF-From-Scratch.ipynb` → `Gen3D-01-NeRF-Depuis-Zero-Python.ipynb`) ; le registre des renommages porte la correspondance. |
| Identifiant stable `metadata.coursia.id` | Stable par construction (organe [`notebook_ids.py`](../../scripts/notebook_tools/notebook_ids.py)), mais **aucun des 199** carnets de cohorte présents en porte : la frappe est la migration à faire. |

C'est aussi pourquoi le contrôle de rendu (`verifier_rendu.py`, outil de cohorte) compare aujourd'hui `(chemin, numéro)` avec un repli sur le nom de fichier seul : il produit le faux positif documenté (EX-0626/EX-0627 renumérotés depuis).

## 3. La règle

```text
clé = <ancre-carnet> / <ancre-exercice>

ancre-carnet    = "nb-<10 hex>"              identifiant stable du carnet, s'il en porte un
                = "p:<chemin repo-relative>" sinon, le chemin étant résolu par le registre des renommages
ancre-exercice  = titre normalisé de l'exercice, préfixe ordinal retiré
                  ("Exercice 1 : X"  ->  "x")
                  + " ~<ordinal>" seulement si un autre exercice du même carnet partage cette ancre
sujets          = "S:<catalogue>:<partie>:<code>"
                                             catalogue de sujets, partie du cours, code de l'enseignant
```

Exemples : `p:MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3/Z3-01b-Style-Declaratif-Linq-Python.ipynb/compter toutes les colorations valides par blocage de modele` · `nb-3f2a91c4d0/double verification code tests generes` · `S:IA2:P1:S01`.

Trois propriétés, chacune vérifiée :

- **hors classe** — l'ancre d'exercice est le *contenu* de l'exercice, pas son numéro : deux classes qui numérotent différemment tombent sur la même clé ;
- **hors code** — le code `EX-…` n'entre pas dans la clé ;
- **insensible à un renumérotage** — insérer un « exercice 1bis » ne change pas l'ancre ; après retrait du préfixe ordinal, **2 collisions** subsistent sur 242 carnets de cohorte (les deux dans NB-160, où le même contenu est réutilisé) et le suffixe `~<ordinal>` les sépare.

L'ancre d'exercice est calculée avec les règles d'extraction déjà en usage par le catalogue de cohorte (titre markdown commençant par « exercice », normalisation minuscules sans accents) : la clé est celle du catalogue, pas une numérotation de plus.

## 4. L'organe

```bash
# les clés des exercices d'un carnet
python scripts/notebook_tools/curriculum/exercise_key.py key --carnet <chemin relatif au dépôt>
# la clé d'un exercice précis
python scripts/notebook_tools/curriculum/exercise_key.py key --carnet <chemin> --exercice 3
# les clés d'un catalogue de cohorte (dump JSON ou TSV à 9 colonnes)
python scripts/notebook_tools/curriculum/exercise_key.py catalogue --fichier cat_APP3.json
# la clé d'une ligne de réservation (code d'abord, puis chemin + rang)
python scripts/notebook_tools/curriculum/exercise_key.py resolve --catalogue cat_APP3.json --code EX-1750
# l'état d'un catalogue : ancres en collision, chemins périmés, identifiants absents
python scripts/notebook_tools/curriculum/exercise_key.py check --fichier cat_APP3.json --json
```

Codes de sortie : `0` rien à signaler · `1` constats · `2` lecture impossible (jamais un « tout va bien »).

**Résolution d'une réservation** : le code d'abord (seul lien fiable vers l'exercice du catalogue), le chemin et le rang à défaut, et **rien** si rien ne résout — une correspondance silencieuse vaut moins qu'un verdict absent. C'est cette règle qui fait disparaître le faux positif EX-0626/EX-0627.

**État mesuré sur le catalogue de cohorte du 08/12** (lecture seule) : **0 collision d'ancre** — la clé est injective sur tout le catalogue. Une part des lignes reste sans identifiant stable, une autre part porte un chemin périmé que le registre ne résout pas : celles-là attendent un rafraîchissement du catalogue.

## 5. Le mécanisme d'exclusivité entre classes

1. Le catalogue d'exercices gagne une colonne `clé`, régénérée par `build.py` / `rafraichir_cible.py` via l'organe (artefact régénéré, comme `_quarto.yml`).
2. Chaque ligne de réservation gagne une colonne `clé`, résolue à l'écriture.
3. Un **registre central** — un classeur partagé par toutes les classes, une ligne par réservation (`clé | classeur | groupe | séance | code | carnet | exo | état | horodatage`) — est écrit par la garde au moment de l'acceptation, sous verrou : c'est ce qui rend l'acceptation atomique *entre* classeurs.
4. Chaque classeur garde ses listes locales et reçoit une colonne miroir `Registre` (les clés déjà prises, toutes classes confondues) : les formules `FILTER`/`COUNTIF` existantes continuent de lire en local — pas d'`IMPORTRANGE`, pas de coût de formule.
5. La garde refuse, au moment de la saisie, toute clé déjà prise **par une autre classe** ; les écritures par API, invisibles à `onEdit`, restent couvertes par le filet « clé déjà prise » sur la colonne `clé`.
6. `verifier_rendu.py` compare les exercices rendus au registre de **toutes** les classes : `COLLISION` devient visible même quand les deux livres diffèrent.

Les outils de réservation restent privés (dossier de cohorte) : seuls l'organe de calcul, cette spécification et le contrôle rejoignent CoursIA. Aucune donnée d'étudiant n'entre dans le dépôt public.

## 6. Migrations nommées

- **Frappe des identifiants stables** des carnets de cohorte (`notebook_ids.py mint`) : l'ancre du carnet cesse de dépendre du chemin. L'organe écrit au texte (invariant I1) et ne re-sérialise pas le carnet.
- **Déplacement d'un carnet** : l'ancre `p:` change ; le registre des renommages donne la correspondance et l'organe sait résoudre un ancien chemin vers le nouveau.
- **Réécriture du titre d'un exercice** : l'ancre change ; la colonne `clé` du catalogue est régénérée et les réservations portant l'ancien titre sont à rejouer.
- **Collisions déjà mesurées le 08/12** : elles restent en place (décision Q33 : premier arrivé, premier servi) et sont **enregistrées** au registre, pas annulées.

## 7. Décisions prises

1. **Support du registre central** : un classeur partagé dédié, un par année scolaire, commun à toutes les classes. L'acceptation doit être atomique entre classes, et un seul fichier porte un seul verrou.
2. **Sujets de projet** : la clé `S:<catalogue>:<partie>:<code>`. Le code seul ne suffit pas : deux classes qui partagent un catalogue ont les mêmes sujets, mais une classe dont le catalogue diffère réutilise les mêmes codes pour d'autres sujets. Sans le nom du catalogue, la garde refuserait à tort. L'organe `exercise_key.py` ne calcule pas cette clé : la garde de réservation la compose.
3. **Colonne `clé` du catalogue** : artefact régénéré à chaque rafraîchissement, jamais modifié à la main, comme `_quarto.yml`.
4. **Installation de la garde** : essai sur des classeurs fictifs, puis mise en service pour la promotion 2027-2028. Les classeurs de l'année en cours ne sont pas touchés.

## Voir aussi

- [`scripts/notebook_tools/notebook_ids.py`](../../scripts/notebook_tools/notebook_ids.py) — identifiants stables des carnets
- [`scripts/notebook_tools/nommage/rename_ledger_io.py`](../../scripts/notebook_tools/nommage/rename_ledger_io.py) — registre des renommages (résolution d'un chemin périmé)
- Issue #31232 — conception dans le fil de l'issue
- [`reference/kernels-runtime.md`](kernels-runtime.md) — environnements des séries (issue #31231)
