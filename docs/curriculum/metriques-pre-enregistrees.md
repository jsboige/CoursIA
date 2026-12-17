# Métriques pré-enregistrées — compréhension des apprenants

**Version : v1.0 — 2026-12-17** · Fille 2 de l'EPIC [#31411](https://github.com/jsboige/CoursIA/issues/31411) · Fond : inventaire [#31421](https://github.com/jsboige/CoursIA/issues/31421) (clos le 15/12, table du 10/12 et constats du 12/12)

Ce document est écrit **avant** la première cohorte mesurée, conformément au corps de l'Epic : les métriques, leurs définitions et leurs seuils sont fixés ici et versionnés ; ils ne se modifient pas après coup. Une métrique qui se révèle mauvaise est remplacée par une nouvelle version **datée**, et l'ancienne reste publiée.

## 1. Règle de confidentialité (HARD, rappel de l'Epic)

- Aucune donnée nominative d'apprenant dans ce dépôt : ni nom, ni identifiant GitHub, ni note individuelle.
- Seuls des **agrégats** sortent : nombre de groupes, taux, distributions.
- **Seuil d'effectif** : en dessous de **3 groupes**, rien ne se publie (seuil mesuré et retenu de l'inventaire #31421).
- Les données par cohorte restent dans les dossiers de notation privés hors dépôt (`dotnet/GradeBookApp/configs/README.md`, moteur de notation générique).
- Un organe de mesure ne lit **jamais** le corps d'une PR ou d'une issue : les gabarits EPF et ECE y imposent des données nominatives (constat du 12/12, inventaire #31421). Comptes, dates, labels et agrégats seulement.

## 2. Contraintes mécaniques mesurées (pour l'organe de la fille 3)

Ces quatre contraintes proviennent des constats mesurés de l'inventaire ; l'organe de mesure doit les respecter, elles ne se négocient pas :

1. **Comptes utilisateurs, pas organisations** : `GET /orgs/<compte>/repos` répond 404 pour les trois comptes étudiants ; l'organe cible `GET /users/<compte>/repos`.
2. **Deux circuits de rendu distincts** : le projet fil rouge se rend en PRs vers le **dépôt du cours** ; les TP par groupe se rendent en PRs vers **`jsboige/CoursIA`**. Un compte de PRs du dépôt étudiant ne mesure donc que le fil rouge.
3. **Filtre `head.repo.fork == true`** : sans ce filtre, le flux de travail de l'enseignant pollue le compte (mesuré : 2 261 PRs ouvertes sur 2 280 dans un dépôt EPITA 2025). Le filtre est appliqué à toute mesure de rendu étudiant.
4. **Troncature `gh pr list` à 200** : au-delà, passer par `search/issues?q=repo:<dépôt>+type:pr` et lire `total_count` (mesuré sur un dépôt EPITA à 2 266 PRs).

Deux signaux sont **non lisibles par API** et ne sont pas mesurés : le calendrier des séances (hors dépôt, Moodle) et les fils rouges consignés (absence de déclaration dans les dépôts). La mesure par séance utilise les fenêtres de dates publiées dans les README de rendu, à défaut des séances déclarées.

## 3. Les métriques

### M1 — Taux de rendu d'exercice

- **Unité de compte** : groupe × exercice (carnet) × fenêtre de séance.
- **Définition** : un groupe *rend* un exercice lorsqu'une PR relative à ce exercice (TP : vers `jsboige/CoursIA`, filtre fork ; fil rouge : vers le dépôt du cours) est ouverte ou mergée dans la fenêtre de rendu de la séance.
- **Agrégats publiés** : nombre de groupes ayant rendu (numérateur), nombre de groupes déclarés (dénominateur), taux = numérateur / dénominateur, par carnet et par fenêtre.
- **Dénominateur** : nombre de forks déclarés du cours (proxy mesuré dans l'inventaire — 14 à 23 forks par dépôt). La limite du proxy est déclarée : un fork créé mais jamais rendu compte au dénominateur ; un groupe non forké ne compte nulle part. Tant qu'une liste de groupes déclarée n'est pas versionnée, ce proxy est la seule base honnête.
- **Fenêtres** : bucket sur les dates de rendu (`mergedAt` d'abord, `createdAt` à défaut), par séance déclarée quand le calendrier est lisible, par semaine sinon.

### M2 — Décrochage

- **Définition** : un groupe qui a rendu au moins un exercice dans la fenêtre S et qui ne rend **rien** dans les **2 fenêtres consécutives** suivantes (k = 2, pré-enregistré) est *en décrochage* à partir de la fenêtre S+k.
- **Agrégats publiés** : nombre de groupes en décrochage par fenêtre ; distribution du **dernier exercice rendu avant décrochage** (le carnet où le décrochage s'installe) ; répartition par cours.
- **Seuil** : même seuil de 3 groupes (rien ne se publie en dessous).
- **Usage** : un décrochage mesuré sur un carnet déclenche sa relecture « comme un apprenant » (fille 5 de l'Epic) et une recherche de trou en amont dans le graphe des prérequis (jalon de #31411).

### M3 — Avant / après

- **Définition** : comparaison de **deux agrégats mesurés** (M1 ou M2) entre deux fenêtres de mesure — deux cohortes, ou deux fenêtres d'une même cohorte close. Jamais de valeur individuelle, même agrégée à un seul apprenant.
- **Agrégats publiés** : écart de taux de rendu et de taux de décrochage entre les deux fenêtres, avec les numérateurs/dénominateurs de chaque côté et la version de métrique utilisée.
- **Limite déclarée** : la première mesure d'une cohorte est sa **référence** ; avant/après ne vaut qu'entre mesures successives. Les soutenances et contrôles continus n'entrent pas dans la mesure publique : leurs agrégats restent dans les dossiers privés.

### Signal complémentaire — questions posées

Compte d'issues ouvertes par cours (déjà lisible : `gh issue list --state open`). Publiée en nombre seul, jamais avec le corps (règle HARD du §1). Deux dépôts étudiants ont les issues désactivées (mesuré) : le signal y est absent, pas nul.

## 4. Format du rapport agrégé

Un rapport par cohorte mesurée, publié seulement si le seuil de 3 groupes est tenu :

- **Un fichier JSON machine** (`scripts/results/` ou dossier équivalent hors dépôt selon la taille) : cours, fenêtre, nombre de groupes, pour chaque métrique : version (`v1.0`), numérateur, dénominateur, taux.
- **Un tableau markdown** dans le rapport de cycle ou la fiche de cours : mêmes champs, en prose lisible.
- **Interdits dans les deux** : tout login, tout nom, toute note individuelle, tout corps de PR ou d'issue.
- Les séries complètes restent hors dépôt (politique des artefacts : l'agrégé falsifiable se publie, les séries complètes non).

## 5. Ce que la mesure ne fait pas

Reprise des non-objectifs de l'Epic, valables pour cette fille :

- Pas d'expérimentation sur une cohorte en cours de trimestre : le premier relevé (fille 4) s'applique à une cohorte **close**.
- Pas de notation des apprenants : la mesure porte sur le cours à travers eux.
- Pas de publication de donnée individuelle, même anonymisée à la main.

## 6. Versionnage

- **v1.0 — 2026-12-17** : première version, écrite avant la première cohorte mesurée (au plus tard avant la rentrée du trimestre ECE, décision du 06/12).
- Toute modification ultérieure produit une **nouvelle version datée** ; l'ancienne reste publiée et citée dans les rapports qui l'utilisent.
- Une métrique qui se révèle mauvaise est **remplacée**, pas corrigée à la marge : la correction rétroactive trahirait la pré-enregistrement.

## Voir aussi

- EPIC [#31411](https://github.com/jsboige/CoursIA/issues/31411) — mesurer la compréhension réelle des apprenants.
- Inventaire [#31421](https://github.com/jsboige/CoursIA/issues/31421) — table des signaux par dépôt (10/12) et constats mécaniques (12/12).
- [#31402](https://github.com/jsboige/CoursIA/issues/31402) — relecture pédagogique comme un apprenant (la boucle de retour de la fille 5 y branche).
- [taxonomy/README.md](taxonomy/README.md) — taxonomie et graphe des prérequis (trou en amont d'un décrochage).