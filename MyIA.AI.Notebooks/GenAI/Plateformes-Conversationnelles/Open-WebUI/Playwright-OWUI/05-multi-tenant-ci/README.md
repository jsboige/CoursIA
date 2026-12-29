# Module 05 - Multi-tenant, API Testing & CI/CD

> **Format** : deux artefacts. Le fichier TypeScript `05-api-multi-tenant.spec.ts` (tests commentés) est le **moteur de test** ; le notebook `OWUI-05-Multi-Tenant-CI-QA-Python.ipynb` (section ci-dessous) en est la **couche pédagogique**. Ouvrez le `.spec.ts` dans VS Code. Ce module utilise l'API REST (pas le navigateur) pour la plupart des tests. Configurez `OWUI_TENANT2_*` dans `.env` pour activer les tests multi-tenant.

## Objectifs pédagogiques

À la fin de ce module, vous serez capable de :

- Tester des APIs REST directement avec Playwright (sans navigateur)
- Comprendre l'architecture multi-tenant d'Open WebUI
- Vérifier l'isolation des données entre tenants
- Valider le partage de ressources (KBs, modèles) entre instances
- Intégrer les tests Playwright dans un pipeline CI/CD

## Durée estimée

**3 à 4 heures**

## Contenu du module

### Partie théorique

**Tests API vs Tests UI :**
Playwright n'est pas limité aux interactions navigateur.
Sa classe `APIRequestContext` permet de faire des requêtes HTTP directes.

```typescript
// Test UI (lent, mais teste l'expérience utilisateur)
await page.goto('/admin');
await expect(page.getByText('Users')).toBeVisible();

// Test API (rapide, teste les données et la logique métier)
const response = await request.get('/api/v1/users');
const users = await response.json();
expect(users.length).toBeGreaterThan(0);
```

**Quand utiliser l'API vs le navigateur :**

| Scénario | Approche |
|----------|----------|
| Vérifier un rendu visuel | Navigateur (page) |
| Comparer des données entre instances | API (request) |
| Tester l'authentification | Les deux |
| Vérifier la performance | API + metrics |

**Architecture multi-tenant :**
Chaque "tenant" est une instance indépendante d'Open WebUI :
- Base de données PostgreSQL séparée
- Configuration indépendante (modèles, fonctions, users)
- Certaines ressources partagées (KBs via Qdrant, modèles LLM)

### Partie pratique

| Test | Description | Concepts |
|------|-------------|----------|
| Auth API | Login via API, obtenir un token JWT | `request.post()`, JWT |
| Modèles API | Lister les modèles via API | `request.get()`, headers |
| KBs API | Lister les knowledge bases via API | Pagination API |
| Multi-tenant auth | Authentification sur deux instances | Isolation |
| KB partagées | Vérifier le partage de KBs | Comparison cross-tenant |
| Modèles identiques | Vérifier la parité des modèles | Assertions en boucle |
| Isolation données | Vérifier l'isolation des users | Sécurité multi-tenant |

Deux précisions issues de l'exécution réelle :

- La **comparaison entre instances** se fait par **différence d'ensembles** : la
  liste des modèles d'un tenant comparée à celle de l'autre. Une assertion
  « liste non vide » est satisfaite par les deux classes ; c'est l'écart qui
  répond à la question.

  ```python
  classe_1 = {"A", "B"}
  classe_2 = {"B", "C"}
  print(sorted(classe_1 - classe_2))
  print(sorted(classe_2 - classe_1))
  ```

  Le premier calcul donne `['A']` et le second `['C']`. Reprenez cet exemple dans
  l'exercice Python sur les modèles.
- Les inventaires de **bases de connaissances** et de **fonctions** peuvent être
  marqués `skipped` si leur lecture échoue.
- Dans le dernier scénario, le résultat du **contrôle d'accès entre instances** est
  consigné dans le **journal** mais **ne commande pas le verdict du test** : un
  rapport vert ne suffit donc pas à établir l'isolation.

## Couche pédagogique (notebook)

Le notebook [`OWUI-05-Multi-Tenant-CI-QA-Python.ipynb`](OWUI-05-Multi-Tenant-CI-QA-Python.ipynb) est la cinquième et dernière étape de la mission (voir le notebook chapeau [`OWUI-00-Parcours-QA-Python.ipynb`](../OWUI-00-Parcours-QA-Python.ipynb)). Il quitte le navigateur pour l'API REST, explique l'architecture multi-tenant (isolation et partage des données entre tenants) et ouvre sur l'industrialisation CI/CD. Il lit `05-api-multi-tenant.spec.ts`, en dresse l'inventaire (`npx playwright test --list`, sans exécution) et propose des exercices en Python : décodage du payload d'un JWT, modèles présents sur un tenant et absents de l'autre, choix entre API et navigateur. Il explique aussi comment lire un rapport où la seconde partie du module (05b) est sautée sur une instance mono-tenant. Quand les dépendances Node sont absentes de la machine, la cellule d'inventaire bascule sur un inventaire statique du spec ; les sorties committées, elles, viennent d'une collecte réelle de Playwright (après `npm install`), exécutées sur le noyau Python 3.13. Sa note de reproductibilité rappelle que l'exécution live sur une flotte à deux tenants est le capstone final, et que la suite a été revalidée sur la flotte v0.11.0 (campagne #9854), dont les pièges mesurés sont consignés dans [`WHATS-NEW-v0.11.md`](../WHATS-NEW-v0.11.md).
La sortie du carnet recense les **huit scénarios** et la préparation commune : le
bilan à **quatre réussites et quatre sauts** est une **simulation sur une seule
instance**, et laisse ouverte toute la comparaison entre instances.

## Commandes

```bash
npm run test:module5
npx playwright test --grep "05" --headed
```

```bash
npm ci
npm run typecheck
npx playwright test 05-multi-tenant-ci --list
```

Une première étape d'intégration continue peut vérifier les types et la
découverte des scénarios **sans compte de cours**.

> **Réservation.** Réservez `npm run test:module5` à ces environnements de cours :
> l'instance principale, le compte de test, et les **trois paramètres du second
> espace**, décrits dans [`../.env.example`](../.env.example). Le
> [projet](../playwright.config.ts) conserve une préparation de session par
> navigateur, même pour ce module centré sur les requêtes.

## Pour aller plus loin : CI/CD

### GitHub Actions

```yaml
# .github/workflows/e2e-tests.yml
name: E2E Tests
on: [push, pull_request]
jobs:
  test:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
      - uses: actions/setup-node@v4
        with:
          node-version: 20
      - run: npm ci
      - run: npx playwright install --with-deps chromium
      - run: npx playwright test
        env:
          OWUI_URL: ${{ secrets.OWUI_URL }}
          OWUI_EMAIL: ${{ secrets.OWUI_EMAIL }}
          OWUI_PASSWORD: ${{ secrets.OWUI_PASSWORD }}
      - uses: actions/upload-artifact@v4
        if: always()
        with:
          name: playwright-report
          path: playwright-report/
```

### Bonnes pratiques CI/CD

1. **Secrets** : Ne jamais hardcoder les credentials — utiliser les secrets CI
2. **Retries** : Activer 1-2 retries en CI (réseaux instables)
3. **Rapports** : Toujours uploader le rapport HTML comme artefact
4. **Timeouts** : Augmenter les timeouts en CI (machines plus lentes)
5. **Screenshots** : `only-on-failure` pour le débogage post-mortem

### Pour aller plus loin — Recherche

Préparez deux jeux de listes fictives. Dans le premier, une ressource commune
manque par erreur. Dans le second, les différences de catalogue sont voulues.
Quelle information sur les règles de partage faut-il joindre au rapport pour que
le même écart conduise à deux décisions différentes ?

### Ressources

- [Accès aux données](../helpers/api.ts) — opérations API utilisées par les
  scénarios du module
- [Commandes de la série](../package.json) — scripts npm disponibles
- [Diagnostic d'une exécution](../TRIAGE-INFRA-VS-TEST.md) — distinguer une panne
  d'infrastructure d'un échec de test
6. **Secrets et traces** : injecter les paramètres depuis le gestionnaire de
   secrets et limiter l'accès au rapport et aux traces
