> REFERENCE — vivante — dernière révision 2026-12-07

# Dépôts localisés — le circuit de contribution

> **Statut** : spec (Epic [#29530](https://github.com/jsboige/CoursIA/issues/29530), fille 7 — cadrage mainteneur du 30/11, point 4). Complète le [plan de génération](localized-repos-generation-plan.md) : le plan décrit l'aller (§4) et le retour (§5), ce document décrit **ce qu'un lecteur d'un dépôt de langue peut y changer, et par quel chemin sa correction devient durable**.
> **Portée** : aucun dépôt n'est créé ici ; le circuit se livre en gabarits (`scripts/translation/templates/child-repo/`) que l'organe de génération émet à la racine du dépôt de langue.

Un lecteur d'une édition localisée arrive avec une correction, pas avec une théorie du dépôt. Il faut donc lui dire trois choses, et seulement trois : ce qu'il peut modifier dans l'édition, où va ce qu'il modifie, et ce que la génération suivante effacerait. Les deux gabarits émis avec le dépôt portent cette réponse ; ce document la fonde et nomme ce qui reste ouvert.

## 1. Le principe : trois surfaces, un seul chemin durable

Le dépôt de langue est un **rendu** des CSV du hub (plan §2). La prose **et le code** y sont traduits (commentaires, chaînes affichées, identifiants que le pivot traduit) ; la structure du carnet, l'ordre des cellules, les données et les dépendances restent ceux du pivot. Le dépôt de langue **exécute** ses carnets : ses sorties sont les siennes, plus une copie de l'exécution française. Cette asymétrie fonde les surfaces de contribution.

| Surface | Ce qu'un contributeur y cherche | Geste accepté | Ce qui en advient |
|---|---|---|---|
| **Prose** | une traduction fautive, une phrase inutilisable, un terme impropre | une PR sur le dépôt de langue, limitée aux cellules markdown | relue, puis **écrite dans le CSV du hub par une PR** (sens retour, §2) ; la génération suivante la conserve |
| **Code traduit** | un commentaire, une chaîne affichée, un identifiant traduit | une PR sur le dépôt de langue, limitée aux cellules de code | relue, puis **écrite dans le CSV du hub par une PR** (sens retour, §2), dans les colonnes `text_<lang>` et `hash_<lang>` ; la génération suivante la conserve et exécute l'édition |
| **Correction de code** | une formule fausse, un paramètre, une cellule cassée | une PR sur le **hub**, contre le carnet français | le correctif passe une fois, et atteint **toutes** les éditions par la génération |
| **Nouveau carnet** | un sujet absent, enseigné dans la langue cible | une **issue** de proposition sur le dépôt de langue | le carnet doit d'abord être **adopté par le hub** en français ; ensuite il est traduit et rendu |

Une seule règle suffit à expliquer les lignes : **la structure est commune à toutes les langues, le texte ne l'est pas**. Un correctif de code de fond qui vivrait dans une seule édition laisserait le défaut dans les autres, et la génération suivante l'effacerait. Une traduction — de prose ou de code — n'existe que dans une langue : sa place est dans l'édition, et son domicile durable est le CSV.

## 2. Le flux prose, de bout en bout

1. **Le contributeur** ouvre une PR sur le dépôt de langue. Le diff ne touche que des cellules markdown ; le corps donne le chemin du carnet, la cellule, le texte avant et le texte après.
2. **La relecture** vérifie le prédicat qui rend le retour possible : la structure n'a pas changé (aucune cellule ajoutée, retirée, déplacée ou renommée), aucune sortie ni aucun `metadata.t4` modifié, et un diff de code traduit ne change pas le comportement de la cellule. Un diff mixte ne se classe pas et se renvoie.
3. **La synchronisation de retour** lit la PR fusionnée avec l'organe déjà livré (fille 3) :

   ```text
   python scripts/translation/sync_csv_from_twin.py \
       --twin-root <depot-de-langue> --pivot-root <hub> --changed <carnets>
   ```

   Par cellule : `ALIGNED` (markdown corrigé, pivot inchangé) — écrit seulement avec `--apply` ; `PIVOT_DRIFT` (le pivot a bougé depuis la génération) — **rien n'est écrit**, décision humaine ; `CODE_DIFF` — la cellule de code diffère, **jamais recopiée** ; `TWIN_ONLY_CELL` — cellule du jumeau absente du CSV. Par carnet : `NO_CSV`, `NO_PIVOT`, `TWIN_MISSING`, `NOT_A_TWIN`.
4. **Une PR sur le hub** porte l'écriture des CSV (`text_<lang>` et `hash_<lang>`). C'est elle qui rend la correction durable : la génération suivante la lit.
5. **La génération suivante** reproduit la correction dans l'édition. Le contributeur n'a rien d'autre à faire.

Le point 3 est sec par défaut et `--apply` est tout-ou-rien sur le lot : une erreur de round-trip refuse tout le lot plutôt que d'écrire la moitié des corrections.

## 3. Le flux code traduit, et la correction de fond

Le retour distingue deux choses dans une cellule de code modifiée. Une **traduction** de la cellule (commentaires, chaînes affichées, identifiants que le pivot traduit) suit le flux ordinaire du §2 : la synchronisation l'écrit dans les colonnes `text_<lang>` et `hash_<lang>` du CSV du hub, et la génération suivante la conserve, en exécutant l'édition dans son propre dépôt. Une **correction de fond** (une formule, un paramètre, une cellule cassée) est classée `CODE_DIFF`. Elle n'est **pas** une perte silencieuse : elle est listée pour portage manuel. Mais elle est un détour, et le fichier généré est remplacé à la génération suivante.

Le chemin direct pour une correction de fond est donc le hub : la PR porte sur le carnet français, la correction passe la revue habituelle, puis la génération la reproduit dans chaque langue. Un contributeur qui ne sait pas écrire en français n'est pas bloqué pour autant : la PR peut porter le code seul, avec la prose laissée intacte ; le commentaire de la PR explique le correctif en anglais si nécessaire.

Ce que le circuit ne fait pas : recopier une correction de fond d'une édition vers le pivot. Le comportement du code est identique dans toutes les langues, mais le **contexte** — prose, numérotation, exercices — ne l'est pas, et une recopie automatique écraserait une divergence légitime de pédagogie.

## 4. Le flux « nouveau carnet » : adopter au hub, puis traduire

Un carnet qui n'existe que dans une édition n'a **aucune donnée de traduction** : ni ligne de CSV, ni pivot. L'organe de retour le classe `NO_CSV`, et l'organe de génération ne le porte pas — l'arbre est reconstruit depuis les CSV, et le carnet disparaît à la génération suivante. Écrire le carnet entier dans l'édition avant toute adoption est donc un brouillon, pas un livrable.

Le chemin durable :

1. une **issue de proposition** dans l'édition : sujet, public visé, ce que le lecteur saura faire à la fin ;
2. le hub **adopte** le carnet, en français, dans une série (c'est une décision de maintenance, pas une formalité) ;
3. le carnet est extrait en CSV (T1), traduit (T3), puis rendu dans l'édition.

Un brouillon déjà écrit se mentionne dans l'issue : il s'adopte au lieu d'être réécrit. C'est la seule façon de ne pas perdre le travail d'un contributeur tout en gardant un dépôt régénérable.

## 5. Les gabarits contributeur

L'organe de génération (`generate_localized_repo.py`) émet deux fichiers à la racine de l'arbre, copiés depuis `scripts/translation/templates/child-repo/` :

| Gabarit | Destinataire | Ce qu'il porte |
|---|---|---|
| `CONTRIBUTING.md` | le contributeur humain | les quatre surfaces du §1, ce que la génération suivante écrase, les conventions de langue, ce que contient une bonne PR, et les critères à cocher avant de l'ouvrir |
| `AGENTS.md` | l'assistant IA du contributeur | la frontière « prose et code oui, structure et sorties non », les gestes autorisés et interdits, la vérification du diff, l'escalade des cas incertains |

Trois décisions de conception :

- **Un gabarit absent refuse la génération en mode écriture** (`--out` fourni : `exit 2`, aucun arbre écrit). En dry-run, il n'interrompt pas l'exécution : le rapport le déclare à la ligne `gabarits absents (non emis)` et dans le champ `templates_missing`. Un dépôt de langue muet sur la contribution n'est pas le dépôt de la fille 7 ; le produire en silence contredirait ce document.
- **Les gabarits ne sont pas des fichiers du hub copiés** : ils ne figurent pas dans `COPIED_TOP_LEVEL` et ne comptent pas dans les candidats de copie. Le rapport les annonce séparément (`templates`), en dry-run comme en écriture.
- **Ils sont en anglais**, langue véhicule par défaut des dépôts enfants, et **nomment le hub** (`jsboige/CoursIA`) plutôt que le dépôt de langue, dont le nom est encore une décision ouverte (plan §7). Le hub ne change pas de nom : le lien reste valable quelle que soit la décision.
- **Ils sont émis en LF**, quelle que soit la fin de ligne du checkout de l'organe (`core.autocrlf` sous Windows) : deux générations du même hub produisent le même fichier, sur la machine d'un contributeur comme dans la CI.

## 6. Ce que le circuit n'est pas

Un dépôt de langue n'est **pas** une fourche du hub, et son circuit de contribution n'emprunte rien du harnais de la flotte :

- pas de `CLAUDE.md` de flotte, pas de `.claude/`, pas de dashboard RooSync, ni de claim de lane : ces objets décrivent la maintenance du hub et n'ont aucun sens pour un contributeur ;
- pas de CSV local : la source de traduction reste au hub, et c'est ce qui empêche deux mémoires de diverger ;
- pas de régénération par le contributeur : l'édition se reconstruit depuis les CSV, et une reconstruction locale produirait un arbre que personne ne peut comparer ;
- pas de ré-exécution manuelle par le contributeur : l'exécution appartient à la génération, qui exécute l'édition dans son propre dépôt, et ses sorties sont la trace du dépôt de langue, consignées dans `metadata.t4`. Un contributeur qui ré-exécute et commite remplace une preuve de génération par une preuve locale.

## 7. Ce que la CI du dépôt de langue doit vérifier

La CI de l'édition est une décision ouverte (plan §7, fille 4). Le circuit fixe le **minimum** qu'elle doit couvrir pour que la promesse du §1 tienne, sans copier la CI du hub :

| Contrôle | Ce qu'il attrape |
|---|---|
| validité `nbformat` | un fichier corrompu par une édition manuelle |
| structure et ordre des cellules identiques au pivot ; code des cellules conforme à la traduction déclarée dans le CSV | une correction de fond faite dans l'édition, qui serait `CODE_DIFF` |
| `metadata.t4` inchangé | une provenance effacée ou fabriquée |
| diff limité aux cellules markdown et code | une PR mixte, qu'aucun retour ne sait classer |

Le quatrième contrôle est celui qui porte le circuit : c'est lui qui rend une PR de prose ou de code traduit **automatiquement classable** par l'organe de retour.

## 8. Décisions ouvertes

- **Langue des gabarits.** Anglais par défaut. Une variante par langue cible, rendue depuis un CSV comme les README, est possible mais non décidée.
- **Gabarit d'issue de proposition** dans l'édition (nouveau carnet, correction de code). Le circuit décrit le contenu attendu ; le gabarit lui-même n'existe pas.
- **Flux d'adoption d'un nouveau carnet.** Qui instruit la proposition, sous quel délai, et comment le brouillon du contributeur est repris : à définir avec la fille 4, quand un dépôt existera.
- **PR directe ou fourche.** Le circuit suppose une PR directe sur le dépôt de langue ; l'ouverture de la contribution à des personnes extérieures peut demander un passage par fourche, non tranché.
- **Crédit des contributions.** Le hub crédite une correction intégrée (nom ou pseudonyme, lien vers la PR). La forme du crédit **dans l'édition localisée** n'est pas définie.

## Voir aussi

- [localized-repos-generation-plan.md](localized-repos-generation-plan.md) — plan de génération : arborescence, copié/rendu/exclu, sens aller et retour, règle de conflit
- [`scripts/translation/README.md`](../../scripts/translation/README.md) — schéma CSV, T1 à T4, organes de génération et de retour
- [`scripts/translation/templates/child-repo/CONTRIBUTING.md`](../../scripts/translation/templates/child-repo/CONTRIBUTING.md) — gabarit contributeur humain
- [`scripts/translation/templates/child-repo/AGENTS.md`](../../scripts/translation/templates/child-repo/AGENTS.md) — gabarit assistant
- [`public-contribution-triage.md`](../../.claude/rules/public-contribution-triage.md) — ton et escalade d'une contribution publique (règle du hub, dont les gabarits reprennent les principes)
- [`CONTRIBUTING.md`](../../CONTRIBUTING.md) — guide de contribution du hub

See #29530
