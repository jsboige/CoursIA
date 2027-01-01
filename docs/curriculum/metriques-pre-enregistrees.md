# Métriques pré-enregistrées — compréhension des apprenants

**Version : v1.0 — 2026-12-17** · Fille 2 de l'EPIC [#31411](https://github.com/jsboige/CoursIA/issues/31411) · Fond : inventaire [#31421](https://github.com/jsboige/CoursIA/issues/31421) (clos le 15/12, table du 10/12 et constats du 12/12)

Ce document est écrit **avant** la première cohorte mesurée, conformément au corps de l'Epic : les métriques, leurs définitions et leurs seuils sont fixés ici et versionnés ; ils ne se modifient pas après coup. Une métrique qui se révèle mauvaise est remplacée par une nouvelle version **datée**, et l'ancienne reste publiée.

## 1. Règle de confidentialité (HARD, rappel de l'Epic)

- Aucune donnée nominative d'apprenant dans ce dépôt : ni nom, ni identifiant GitHub, ni note individuelle.
- Seuls des **agrégats** sortent : nombre de groupes, taux, distributions.
- **Seuil d'effectif** : en dessous de **3 groupes**, rien ne se publie (seuil mesuré et retenu de l'inventaire #31421). Le seuil s'applique à **chaque sous-cellule publiée** (distribution par carnet, cellule cours × fenêtre), pas seulement au total de la cohorte. On évite en plus les **différences reconstituables** : si les valeurs publiées permettraient de déduire par soustraction une sous-cellule non publiée (ou une donnée individuelle), cette valeur est supprimée (complementary suppression).
- Les données par cohorte restent dans les dossiers de notation privés hors dépôt (`dotnet/GradeBookApp/configs/README.md`, moteur de notation générique).
- Un organe de mesure ne lit **jamais** le corps d'une PR ou d'une issue : les gabarits EPF et ECE y imposent des données nominatives (constat du 12/12, inventaire #31421). Comptes, dates, labels et agrégats seulement.

## 2. Contraintes mécaniques mesurées (pour l'organe de la fille 3)

Ces quatre contraintes proviennent des constats mesurés de l'inventaire ; l'organe de mesure doit les respecter, elles ne se négocient pas :

1. **Comptes utilisateurs, pas organisations** : `GET /orgs/<compte>/repos` répond 404 pour les trois comptes étudiants ; l'organe cible `GET /users/<compte>/repos`.
2. **Deux circuits de rendu distincts** : le projet fil rouge se rend en PRs vers le **dépôt du cours** ; les TP par groupe se rendent en PRs vers **`jsboige/CoursIA`**. Un compte de PRs du dépôt étudiant ne mesure donc que le fil rouge.
3. **Filtre `head.repo.fork == true`** : sans ce filtre, le flux de travail de l'enseignant pollue le compte (mesuré : 2 261 PRs ouvertes sur 2 280 dans un dépôt EPITA 2025). Le filtre est appliqué à toute mesure de rendu étudiant.
4. **Troncature `gh pr list` à 200** : au-delà, **pager entièrement les métadonnées** (`search/issues?q=repo:<dépôt>+type:pr`) — `total_count` seul est insuffisant : il ne permet ni le filtre `head.repo.fork` ni le dédoublonnage par groupe. Le **rattachement au carnet** s'explicite par les métadonnées de la PR (titre, labels, liste des fichiers), sans jamais lire les corps (règle §1).

Deux signaux sont **non lisibles par API** et ne sont pas mesurés : le calendrier des séances (hors dépôt, Moodle) et les fils rouges consignés (absence de déclaration dans les dépôts). La mesure par séance utilise les fenêtres de dates publiées dans les README de rendu, à défaut des séances déclarées.

## 3. Les métriques

### M1 — Taux de rendu d'exercice

- **Unité de compte** : groupe × exercice (carnet) × fenêtre de séance.
- **Définition** : un groupe *rend* un exercice lorsqu'une PR relative à ce exercice (TP : vers `jsboige/CoursIA`, filtre fork ; fil rouge : vers le dépôt du cours) est ouverte ou mergée dans la fenêtre de rendu de la séance.
- **Agrégats publiés** : nombre de groupes ayant rendu (numérateur), nombre de groupes déclarés (dénominateur), taux = numérateur / dénominateur, par carnet et par fenêtre.
- **Dénominateur** : nombre de forks déclarés du cours (proxy mesuré dans l'inventaire — 14 à 23 forks par dépôt). La limite du proxy est déclarée : un fork créé mais jamais rendu compte au dénominateur ; un groupe non forké ne compte nulle part. Tant qu'une liste de groupes déclarée n'est pas versionnée, ce proxy est la seule base honnête.
- **Fenêtres** : bucket sur la **date de dépôt** (`createdAt`) — une PR ouverte en S et mergée en S+3 compte dans la fenêtre de **S** ; la **fusion est mesurée séparément** (taux de fusion par fenêtre), jamais comme date de dépôt. Par séance déclarée quand le calendrier est lisible, par semaine sinon. **v1.1 (2026-12-24)** : quand le calendrier des séances n'est pas lisible, la « semaine » devient une **semaine active** — une semaine civile où au moins 3 groupes du cours ont rendu — et non une semaine civile quelconque : voir §7.

### M2 — Décrochage

- **Définition** : un groupe qui a rendu au moins un exercice dans la fenêtre S et qui ne rend **rien** dans les **2 fenêtres consécutives** suivantes (k = 2, pré-enregistré) est *en décrochage* à partir de la fenêtre S+k.
- **Dénominateur** (utilisé par M3) : taux de décrochage d'une fenêtre S = groupes en décrochage depuis S / **groupes ayant rendu au moins un exercice dans S** (population ancrée). Le taux de rendu garde son dénominateur M1 (groupes déclarés).
- **Fenêtres censurées** : les **deux dernières fenêtres** d'une cohorte sont **exclues** de M2 — sans fenêtre suivante, le décrochage k = 2 n'est pas observable ; seules les fenêtres dont les 2 fenêtres suivantes sont closes entrent dans la mesure.
- **Séance sans exercice** : une séance **sans exercice publié** (pas de carnet de rendu) ne crée **pas** de fenêtre — elle est distincte d'une séance avec exercice sans rendu (qui, elle, est une absence mesurée).
- **Agrégats publiés** : nombre de groupes en décrochage par fenêtre ; distribution du **dernier exercice rendu avant décrochage** (le carnet où le décrochage s'installe) ; répartition par cours.
- **Seuil** : même seuil de 3 groupes (rien ne se publie en dessous) — appliqué à **chaque sous-cellule publiée**, distribution par carnet comprise (§1).
- **Usage** : un décrochage mesuré sur un carnet déclenche sa relecture « comme un apprenant » (fille 5 de l'Epic) et une recherche de trou en amont dans le graphe des prérequis (jalon de #31411).

### M3 — Avant / après

- **Définition** : comparaison de **deux agrégats mesurés** (M1 ou M2) entre deux fenêtres de mesure — deux cohortes, ou deux fenêtres d'une même cohorte close. Jamais de valeur individuelle, même agrégée à un seul apprenant.
- **Agrégats publiés** : écart de taux de rendu (dénominateur M1 : groupes déclarés) et de taux de décrochage (dénominateur M2 : groupes ancrés dans la fenêtre de référence) entre les deux fenêtres, avec les numérateurs/dénominateurs de chaque côté et la version de métrique utilisée.
- **Limite déclarée** : la première mesure d'une cohorte est sa **référence** ; avant/après ne vaut qu'entre mesures successives. Les soutenances et contrôles continus n'entrent pas dans la mesure publique : leurs agrégats restent dans les dossiers privés.

### Signal complémentaire — questions posées

Compte d'issues ouvertes par cours (déjà lisible : `gh issue list --state open`). Publiée en nombre seul, jamais avec le corps (règle HARD du §1). Deux dépôts étudiants ont les issues désactivées (mesuré) : le signal y est absent, pas nul.

## 3 bis — Exemple synthétique vérifiable

Cohorte **fictive** de 6 groupes (G1..G6), 3 fenêtres de séance (S1, S2, S3), un exercice (carnet X). Rendus bucketés sur `createdAt` (dépôt) :

| Fenêtre | Groupes ayant rendu | M1 (taux de rendu) |
| --- | --- | --- |
| S1 | G1, G2, G3, G4 | 4/6 = 66,7 % |
| S2 | G1, G2, G5 | 3/6 = 50,0 % |
| S3 | G1, G6 | 2/6 = 33,3 % |

**M2 (k = 2)** — seule S1 est observable : S2 et S3 sont les deux dernières fenêtres, **censurées** (§3 M2). Depuis S1 : G3 et G4 ne rendent rien en S2 ni en S3 → décrochage ; G1 et G2 continuent. Taux = 2 / 4 (population ancrée de S1) = 50 % — mais la sous-cellule « décrochage » compte **2 groupes < 3 → non publiée** (seuil §1).

**M3** — écart M1(S2) − M1(S1) = 50,0 − 66,7 = **−16,7 points**, dénominateurs 6/6 de chaque côté, version v1.0 citée.

**Séance sans exercice** — si le cours B n'avait aucun exercice publié en S2, sa cellule S2 serait marquée **« sans exercice »**, pas « 0 rendu » : elle n'entre ni au dénominateur M2 du cours B ni dans la distribution par carnet.

Chaque nombre se recalcule à la main depuis le tableau (comptes de groupes, divisions) : c'est le rôle de l'exemple — rendre le format du rapport **falsifiable avant** la première cohorte réelle.

## 4. Format du rapport agrégé

Un rapport par cohorte mesurée, publié seulement si le seuil de 3 groupes est tenu :

- **Un fichier JSON machine** (`scripts/results/` ou dossier équivalent hors dépôt selon la taille) : cours, fenêtre, nombre de groupes, pour chaque métrique : version (`v1.0`), numérateur, dénominateur, taux.
- **Sous-cellules** : la distribution par carnet et les cellules cours × fenêtre respectent le seuil de 3 groupes (§1) ; une sous-cellule sous le seuil est omise, et les valeurs publiées ne doivent pas permettre de la reconstituer par différence.
- **Un tableau markdown** dans le rapport de cycle ou la fiche de cours : mêmes champs, en prose lisible.
- **Interdits dans les deux** : tout login, tout nom, toute note individuelle, tout corps de PR ou d'issue.
- Les séries complètes restent hors dépôt (politique des artefacts : l'agrégé falsifiable se publie, les séries complètes non).

## 5. Ce que la mesure ne fait pas

Reprise des non-objectifs de l'Epic, valables pour cette fille :

- Pas d'expérimentation sur une cohorte en cours de trimestre : le premier relevé (fille 4) s'applique à une cohorte **close**.
- Pas de notation des apprenants : la mesure porte sur le cours à travers eux.
- Pas de publication de donnée individuelle, même anonymisée à la main.

## 6. Versionnage

- **v1.0 — 2026-12-17** : première version, écrite avant la première cohorte mesurée (au plus tard avant la rentrée du trimestre ECE, décision du 06/12). Les corrections de la revue du 17/12 (dates de dépôt, pagination des métadonnées, dénominateurs de M2/M3, censure des fenêtres, séance sans exercice, seuil des sous-cellules, exemple synthétique) sont intégrées **avant figeage** : la pré-enregistrement lie la version figée, pas le brouillon.
- Toute modification ultérieure produit une **nouvelle version datée** ; l'ancienne reste publiée et citée dans les rapports qui l'utilisent.
- Une métrique qui se révèle mauvaise est **remplacée**, pas corrigée à la marge : la correction rétroactive trahirait la pré-enregistrement.

## 7. Version v1.1 — 2026-12-24 (fenêtres actives)

**Motif mesuré** (lecture du 24/12, fille 3, #34547) : sur la cohorte EPITA printemps 2026, les rendus arrivent par à-coups (S17 : 28 comptes, S21 : 15, S23 : 22 ; 88 PR sur 94). Avec des semaines civiles, les 28 comptes de S17 ne rendent rien en S18 ni en S19 : la règle k = 2 les déclare tous en décrochage. La mesure porterait sur le calendrier, pas sur les apprenants. Avec les trois semaines actives pour fenêtres, 16 des 28 reviennent et 12 ne reviennent pas.

**Changement unique** : quand le calendrier des séances n'est pas lisible, une **fenêtre** est une semaine civile où **au moins 3 groupes du cours ont rendu** (seuil §1), numérotées dans l'ordre chronologique. Les semaines sans activité ne créent pas de fenêtre. Tout le reste de v1.0 est inchangé : seuil de 3 groupes par sous-cellule, suppression complémentaire, censure des deux dernières fenêtres, k = 2, population ancrée de M2, dénominateur M1 des groupes déclarés, date de dépôt pour le bucket.

**v1.0 reste publiée** ci-dessus et citée par les rapports qui l'utilisent. Les rapports produits à partir de cette version portent `version: v1.1`. L'organe `scripts/curriculum/curriculum_metrics.py` implémente les deux modes (`--windows active` par défaut, `--windows civil` pour le contrôle négatif : sur la cohorte ci-dessus, les semaines civiles donnent bien 28 décrochages sur 28 en S17).

## 8. Correctifs de l'organe — 2026-12-29 (définitions inchangées)

La relecture de l'organe avant le premier relevé (#34547) a trouvé trois défauts. Ils portaient sur le code, pas sur les métriques : la version reste **v1.1**. Aucun relevé n'avait été publié avec l'organe.

1. **Soustraction.** Une case omise se retrouvait à partir du numérateur, publié sur la même ligne. Désormais, la plus petite valeur publiée est omise à son tour dans deux cas : ce qui manque au total vaut 1 ou 2 groupes, ou il vaut exactement 2 groupes par carnet omis (complété le 31/12). Tous les carnets qui ont cette valeur partent ensemble : en garder un dirait lequel a été retiré. S'il n'y a plus rien à retirer, la ligne entière est masquée, comme une ligne de moins de 3 groupes : par exemple quatre carnets rendus par 2 groupes chacun. Le rapport dit que des carnets sont omis, sans dire lesquels ni combien.
2. **Semaines civiles.** Les semaines sans aucun rendu n'étaient pas créées, et le contrôle de v1.0 donnait le même résultat que les semaines actives. Elles sont maintenant toutes là, de la première à la dernière.
3. **Lecture.** L'organe s'arrêtait à la millième PR du dépôt sans le dire. Il lit maintenant une période donnée, la découpe quand elle dépasse le plafond de l'API, et s'arrête avec une erreur plutôt que de rendre un relevé incomplet.

**Vérification sur la cohorte du §7**, relue le 29/12 (PR ouvertes du 01/03 au 31/07/2026) : 46 comptes avec fork, 38 avec au moins une PR, 94 PR dont 20 fusionnées, 72 à un seul carnet, 87 dans une seule des deux familles. En S17, les semaines civiles donnent 28 décrochages sur 28, les semaines actives 12 sur 28. Ce sont les chiffres de #34547.

**Trois faits à connaître avant le premier relevé** :

- La règle des 3 groupes rend active une quatrième semaine, S24, avec tout juste 3 comptes. Le §7 en comptait trois. Le résultat de S17 n'en dépend pas ; en revanche S21 devient observable à l'échelle de la cohorte.
- **Cours par cours, M2 est vide.** Chacun des deux cours n'a que deux semaines actives, et les deux dernières fenêtres sont censurées. Sur cette cohorte, le décrochage ne se mesure que pour les deux cours réunis : une seule entrée du fichier de cohorte, avec les deux dépôts.
- 14 comptes ont rendu un carnet dans la famille d'un cours dont ils n'ont pas le fork. La définition du dénominateur (§3, M1) les écarte de ce cours : le nombre de rendus par cours est donc un minimum.

**Ce que vérifient les tests.** Un lecteur qui connaît la règle et la liste des carnets proposés ne peut déduire aucune case omise : pour chaque sortie possible, au moins deux répartitions restent ouvertes. Toutes les répartitions de 2 à 5 carnets sont essayées, jusqu'à 12 groupes par carnet pour 2 carnets et 4 pour 5, y compris quand un groupe rend plusieurs carnets (jusqu'à 4 carnets).

**Pas encore rendu** : le **taux de fusion par fenêtre** (§3, M1).

## Voir aussi

- EPIC [#31411](https://github.com/jsboige/CoursIA/issues/31411) — mesurer la compréhension réelle des apprenants.
- Inventaire [#31421](https://github.com/jsboige/CoursIA/issues/31421) — table des signaux par dépôt (10/12) et constats mécaniques (12/12).
- [#31402](https://github.com/jsboige/CoursIA/issues/31402) — relecture pédagogique comme un apprenant (la boucle de retour de la fille 5 y branche).
- [taxonomy/README.md](taxonomy/README.md) — taxonomie et graphe des prérequis (trou en amont d'un décrochage).
