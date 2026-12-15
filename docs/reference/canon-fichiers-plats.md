> REFERENCE — vivante — dernière révision 2026-12-11

# Canon des répertoires à fichiers plats

**Issues :** #30186 (Epic), #30203 (T0, l'organe de mesure), #30370 (T1, ce document).
**Source machine-lisible :** [`canon-fichiers-plats.json`](canon-fichiers-plats.json) — c'est elle qui fait foi pour les seuils, les préfixes et les exemptions. Ce document l'explique ; en cas d'écart entre les deux, le JSON l'emporte et le document se corrige.

**Portée de T1 : écrire la règle.** Aucun fichier n'est déplacé ni renommé par cette tranche. Le canon déclare ce qui est mesuré aujourd'hui, fixe la limite au-delà de laquelle un répertoire demande une partition, et nomme la procédure d'exception. T2 (renommage des workflows par famille) et T3 (partition des répertoires de scripts) appliquent le canon ; ils ne le réécrivent pas.

## Pourquoi un canon

Plusieurs répertoires du dépôt portent leurs fichiers directement à la racine, sans sous-dossier : `.github/workflows`, `scripts/ci`, `scripts/coordination`, `scripts/notebook_tools`, `docs/reference`, `.claude/rules`, `.claude/agents`. Ce n'est pas un défaut en soi — un dossier plat se lit d'un coup d'œil et se grep sans chemin à deviner. Le défaut commence quand le plat n'a plus de limite : un répertoire qui grossit de quelques fichiers par semaine devient illisible bien avant de devenir intenable, et la décision de partitionner se prend alors en urgence, sur un dossier déjà encombré.

Le canon remplace cette décision d'urgence par un seuil écrit, mesuré une fois, et un geste de déplacement nommé d'avance.

## La mesure

Mesure du 2026-12-04 sur `origin/main` `463da830c92b`, fichiers directs (hors sous-dossiers) :

| Répertoire | Fichiers directs | Seuil | Statut |
|---|---:|---:|---|
| `scripts/notebook_tools` | 326 | 358 | sous le seuil |
| `scripts/ci` | 180 | 198 | sous le seuil |
| `.github/workflows` | 187 | — | plat par contrainte |
| `scripts/coordination` | 133 | 146 | sous le seuil |
| `docs/reference` | 109 | 120 | sous le seuil |
| `.claude/rules` | 38 | 38 | au seuil |
| `.claude/agents` | 24 | 24 | au seuil |

**D'où viennent les seuils.** Pour les répertoires de scripts et de documentation : la mesure du jour plus une marge d'environ 10 %, arrondie. La marge laisse le temps d'une tranche de partition sans que le premier ajout de fichier ne fasse rougir l'organe. Pour `.claude/rules` et `.claude/agents` : le seuil est **égal** à la mesure, sans marge — le chargeur de règles n'est pas récursif et toute modification du harnais relève déjà de `CLAUDE.md` §A (PR et sign-off user), donc chaque fichier ajouté y est déjà un acte délibéré.

Deux répertoires sont hors du canon et restent suivis par l'issue #25366 : `scripts/tests` et `scripts/notebook_tools/tests`. Leur partition relève de la structure des tests, pas du rangement des outils.

`scripts/notebook_tools/twin_pairs.d` **n'est plus un répertoire plat** : depuis #31742 il est le miroir de l'arborescence des carnets — une fiche d'intention et son dossier d'audits vivent sous `<famille>/`, au reflet du répertoire du carnet. Mesure à la tête de la PR #31742 : **1 fichier direct** (la documentation `_schema.yaml`), **14 sous-dossiers** de premier niveau, **607 fiches** et **7407 audits** répartis sur 4 niveaux de profondeur (2 à 5). C'est un registre append-only (#8542, #9399), toujours **pas** une dette ; l'organe de recensement le classe désormais `structure` (et non `plate-par-conception`) : la forme plate n'est plus la forme attendue et le cliquet escorte le déplacement. Le canon ne lui applique aucun seuil de fichiers directs — son compte n'a pas de sens à figer, il ne fait que croître.

Cette tranche ajoute deux entrées à `docs/reference`, ce document et son JSON ; le compte courant du répertoire vit dans le JSON, et la règle 2 ci-dessous s'applique à tout ajout suivant.

### `.github/workflows` — plat par contrainte

GitHub n'exécute que les workflows situés à la racine du dossier : la partition en sous-dossiers y est impossible. Le canon y gouverne donc les **noms** et l'**agrégation**, jamais le rangement.

**Registre de préfixes (fermé).** Tout workflow neuf porte l'un des 26 préfixes du JSON, sous la forme `<préfixe>-<sujet>.yml`. Un domaine neuf s'ajoute en modifiant `canon-fichiers-plats.json` **dans la même PR**, avec son domaine nommé ; il n'existe pas de fichier neuf sans préfixe. Les préfixes les plus peuplés : `notebook` (20), `dotnet` (7), `twin` (7), `lean` (6), `always` (5), `pr` (5), `translation` (5).

**Agrégation.** 17 workflows agrègent « N organes, 1 checkout ». Un workflow neuf qui déclenche plusieurs organes rejoint un agrégateur existant plutôt que d'en créer un : chaque workflow séparé paie un checkout complet, et la multiplication des checkouts est ce que les agrégateurs existent pour éviter.

**Dette de nommage déclarée, non traitée ici.** Une partie des workflows existants ne respecte pas encore le registre : les uns portent un préfixe qui n'apparaît qu'une fois, un autre n'en porte aucun (`codeql.yml`, fichier historique dont le renommage n'est pas décidé). Le compte et sa ventilation vivent dans le JSON (`workflow_prefix_register.renaming_debt`). T2 renomme par famille ; T1 se contente de les compter pour que la dette soit mesurable et ne grossisse pas en silence.

## La règle

1. **Seuil.** Un répertoire du canon ne dépasse pas son seuil de fichiers directs. Au-delà, la partition n'est plus une préférence : c'est la tranche suivante.
2. **Nouveau fichier dans un répertoire au seuil.** `docs/reference` et les deux répertoires `.claude/` sont au seuil ou très près : y ajouter un fichier demande soit une raison nommée dans la PR, soit le déplacement d'un fichier existant dans le même geste.
3. **Nom.** Un fichier neuf porte un nom qui dit son domaine avant de dire son détail, et le préfixe du registre quand le répertoire en a un (workflows). Pas de préfixe décoratif (« Pure », « Enhanced », « Advanced », « Ultimate ») — cf CODE STYLE §E.
4. **Déplacement.** Un déplacement met à jour, **dans le même commit**, tout ce qui cite le chemin : importateurs, filtres `paths:` des workflows, index, tests. Un déplacement dont les référenceurs suivent dans un commit ultérieur casse la CI et le lien documentaire entre les deux.
5. **Exception.** Un répertoire plat par conception (registre append-only, sortie générée) se déclare dans le JSON avec `exception` et sa justification. Une exception n'est pas un passe-droit silencieux : elle est nommée, et un organe peut la lire.

## L'organe

Le recensement de T0 lit les seuils et le registre dans le JSON. Depuis la racine du dépôt, `python scripts/ci/flat_dirs/check_flat_dirs.py --all` compare les fichiers directs suivis dans l’index aux seuils déclarés. Le rapport nomme les répertoires en dépassement. Il affiche aussi la dette de nommage mesurée à la création du canon et le nombre de workflows actuellement hors registre.

Avec une référence de base à la place de `--all`, le rapport nomme les workflows ajoutés depuis l’ancêtre commun dont le nom ne respecte pas le registre de la tête. Une PR peut ainsi ajouter un domaine et son premier workflow ensemble. Le mode `--json` publie le détail dans `canon`. Ces observations alimentent le résumé consultatif du workflow. Le code de sortie du cliquet historique continue de dépendre des ajouts directs dans les répertoires à structurer.

## Ce que T1 ne fait pas

- Aucun fichier déplacé, aucun workflow renommé : la dette de nommage déclarée dans le JSON reste en place (T2).
- Aucun répertoire partitionné : les quatre répertoires de scripts et de docs restent plats (T3).
- Aucune garde bloquante : T0 est advisory, et T1 n'en ajoute aucune.

## Voir aussi

- #30186 — Epic « structurer les répertoires à fichiers plats », dont ce document est la tranche T1
- #30203 — T0, l'organe de recensement `scripts/ci/flat_dirs/check_flat_dirs.py`
- #30370 — la sous-issue de cette tranche
- #25366 — structure des répertoires de tests (hors canon)
- #8542, #9399 — `twin_pairs.d`, registre append-only ; #31742 — passage du plat au miroir de l'arborescence des carnets (classe `structure`)
- [docs/README.md](../README.md) — index de la documentation
