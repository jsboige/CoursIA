---
paths: "{**/*.py,**/*.ipynb}"
---

# CodeQL `# codeql[rule-id]` — suppressions inertes sur ce dépôt

Source : issue **#12100** (CodeQL: les commentaires `# codeql[rule-id]` sont INERTES sur ce dépot, 2 commits déjà perdus dessus). Constat vérifié firsthand via check-run CodeQL `96714903857` (ee8823b55, terminé 2026-08-21T08:29:38Z) : les alertes restent ouvertes après déplacement des commentaires. Cause = pas un probleme de placement, mais une **mécanique du dépot** : CodeQL y tourne depuis le **27/10/2026** par le **workflow du dépôt** (`.github/workflows/codeql.yml`, PR **#22553**, issue #22548) et le setup par défaut de GitHub est désactivé — l'upload SARIF avancé est accepté (run `51560709544` du 24/12 : `Upload SARIF | success`). Le dépôt n'a pour autant **aucun** mécanisme de suppression au niveau du repo : pas de `.github/codeql/` (pack de requêtes), pas de `codeql-config.yml`, et le workflow se sert des packs par défaut — il n'existe donc toujours **aucun** point d'insertion pour `AlertSuppression.ql` ni pour `dismiss-alerts`.

PRs illustratives :
- **#12294** (po-2024, MERGED 2026-08-22) : retrait du `# codeql[py/weak-sensitive-data-hashing]` inerte sur `scripts/secrets/render_settings_json.py:121` + consignation dans le commentaire.
- **#12102** (autre lane, MERGED) : autre aspect de #12100 (bcrypt inline de `validate_auth`).

## Regle HARD

**NE JAMAIS ajouter de commentaire `# codeql[rule-id]` au source pour « supprimer » une alerte CodeQL sur ce dépot.** Le commentaire **ne produit rien dans le SARIF** : il n'est pas lu par CodeQL (le SARIF est produit par l'action CodeQL du workflow du dépôt, qui n'expose aucun point d'insertion repo-level), il ne leve rien, il ajoute juste du bruit à la lecture et donne une fausse impression de sécurité. **Les commits déplaçant le commentaire sont du travail gaspillé** (#11905 a déjà payé 2 commits pour ça).

## Anti-patterns interdits

| Anti-pattern | Pourquoi c'est un piège | Alternative |
|---|---|---|
| Déplacer un `# codeql[...]` d'un endroit à l'autre du source en supposant « ça va lever l'alerte » | CodeQL ne lit pas ces commentaires, quel que soit le setup : l'alerte reste ouverte. Coût : 1 commit gaspillé + bruit visuel. | Ouvrir une **issue dédiée** (`codeql: alerte XYZ ouvre sur fichier:ligne — mécanisme de suppression absent`) pour escalader vers le coordinateur. Ne pas modifier le source avant résolution. |
| Ajouter un `# codeql[...]` à un nouveau fichier « par symétrie » avec un voisin qui en a un | Le voisin est lui-même inerte : la symétrie propage le pattern inutile. | Ne pas ajouter le `# codeql[...]`. Si la symétrie est visuelle (vieux réflexe), ignorer. |
| Mettre un `# noqa: S324` / `# noqa: ...` **et** un `# codeql[...]` sur la même ligne | Seul `# noqa: ...` est actif (lu par ruff/bandit/flake8). Le `# codeql[...]` est mort. | Garder `# noqa: ...` seul. Retirer le `# codeql[...]`. |
| Croire que `AlertSuppression.ql` dans le repo résoudra le probleme | Le dépôt tourne en advanced setup, mais **sans point d'insertion** : pas de `.github/codeql/` (pack de requêtes), pas de `codeql-config.yml`, et le workflow se sert des packs par défaut. Un fichier `.ql` écrit à la main serait ignoré comme les commentaires. | Le seul levier repo-level est un `codeql-config.yml` (query-filters) ou un pack local **référencé par le workflow** — c'est une décision user-level, pas un geste de PR worker. D'ici là : la rationale va dans le **commentaire du body de PR**. |

## Verdict pour les commentaires existants

Pour chaque commentaire `# codeql[...]` rencontré :

1. **Vérifier qu'il est bien inerte** : la check-run CodeQL la plus récente sur la tete main doit montrer que l'alerte reste **non-resolved** malgré le commentaire. Si l'alerte a disparu = le setup a changé depuis, redocumenter dans le commentaire.
2. **Si inerte** : retirer le commentaire (consigner l'intention dans un commentaire explicatif de 3-4 lignes, comme le pattern #12294). Le retrait est lui-même un mini-gain de lisibilité.
3. **Si la suppression de l'alerte est légitime** (= faux positif, accepté) : la voie dépend du setup. **État actuel** (advanced setup par le workflow du dépôt, sans pack de requêtes local) : ajouter au PR un **commentaire PR body** avec la rationale (pour audit trail), **pas** un `# codeql[...]` dans le source. **Levier repo-level s'il existe un jour** : un `codeql-config.yml` (query-filters) ou un pack `.github/codeql/queries/` référencé par le workflow — décision user-level.

## Détection (sans modifier le dépot)

```bash
# Liste des # codeql[rule-id] dans le source
git grep -n '# codeql\[' 'MyIA.AI.Notebooks/**/*.py' 'scripts/**/*.py' 2>/dev/null

# Pour chacun, vérifier la check-run CodeQL sur origin/main :
#   https://github.com/jsboige/CoursIA/security/code-scanning
# Si l'alerte est résolue → le commentaire est actif (rare quel que soit le setup, à redocumenter).
# Si l'alerte est ouverte → le commentaire est inerte (à retirer).
```

## Setup CodeQL — advanced setup, fait ; point d'insertion, pas fait (sign-off user requis)

La bascule du dépôt en **advanced setup** est **faite** : `.github/workflows/codeql.yml` est sur `main` depuis le 27/10/2026 (PR #22553, issue #22548) et le setup par défaut de GitHub est désactivé (upload SARIF avancé accepté — run `51560709544` du 24/12). Ce qui reste ouvert n'est plus le setup mais le **point d'insertion** :

1. Créer `.github/codeql/codeql-config.yml` (query-filters) **ou** un pack `.github/codeql/queries/`, et le référencer dans le workflow.
2. Sign-off user (breaking change sur la posture de sécurité).

Ce n'est **pas dans le scope** d'une PR worker : c'est une décision user-level (R5 coordinator discipline + global user-only). Le **présent fichier** consigne l'état actuel sans proposer le geste.

## Acceptance #12100 — état

| Sous-acceptance | État | PR |
|---|---|---|
| Retrait du `# codeql[...]` inerte sur `render_settings_json.py:121` | FAIT | #12294 MERGED |
| Fix bcrypt inline de `validate_auth` | FAIT | #12102 MERGED |
| Consignation en `.claude/rules/` du constat d'inertie | **LIVRÉ (cette PR)** | (cette PR #12893) |
| Setup CodeQL du dépôt (advanced setup, workflow du dépôt) | FAIT | #22553 MERGED 2026-10-27 |
| Point d'insertion repo-level (`codeql-config.yml` / pack de requêtes) | **NON FAIT** — décision user requise | — |

L'acceptance **substantielle** de #12100 (le « comment ») est close ; l'**option** (rendre les suppressions actives, donc un point d'insertion repo-level) reste ouverte tant que la décision user n'est pas prise.

## Voir aussi

- Issue **#12100** — fil de discussion et verdict-delivered (po-2027 c.1331p483).
- PR **#12294** (po-2024, MERGED) — patron de retrait + consignation en commentaire.
- [verify-before-claiming.md](verify-before-claiming.md) — règle générale G.1 (vérifier avant de clamer « CodeQL va ignorer »).
- [secrets-hygiene.md](secrets-hygiene.md) règle 6 — Stop & Repair (fix cause + re-execute, ne pas maquiller).
- [sota-not-workaround.md](sota-not-workaround.md) — un workaround qui ne fait rien n'est pas un workaround, c'est du bruit.