# Demo 2 - Agent Plan

[← Explorer le projet](../demo-1-agent-explore/README.md) · [Orchestration des tâches](../README.md) · [Recherche documentaire →](../demo-3-recherche-web/README.md)

## Objectif

Utiliser le mode Plan de Claude Code pour concevoir des implémentations structurées avant de coder.

Pour découvrir la démarche, commencez par le cas de validation d'adresse ; pour relire un plan, confrontez-le au scénario de cache à deux processus. Pour animer l'atelier, préparez une copie et distinguez la proposition de sa réalisation, puis utilisez le plan d'authentification comme exercice.

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

## Durée estimée

**40 minutes**

## Concepts

### Qu'est-ce que le mode Plan ?

Le mode Plan est une approche de travail où Claude :

1. **Analyse** le problème et le contexte existant
2. **Propose** un plan d'implémentation détaillé
3. **Attend** votre validation avant de modifier le code
4. **Exécute** le plan étape par étape

### Avantages du mode Plan

| Sans Plan | Avec Plan |
|-----------|-----------|
| Modifications immédiates | Réflexion préalable |
| Risque de mauvaise direction | Vision globale validée |
| Corrections en cascade | Approche structurée |
| Difficile à réviser | Facile à ajuster |

### Quand utiliser Plan ?

- ✅ Nouvelles fonctionnalités complexes
- ✅ Refactoring important
- ✅ Changements d'architecture
- ✅ Intégration de nouvelles dépendances
- ❌ Petites corrections de bugs
- ❌ Ajouts simples et isolés

## Étapes

### Étape 1 : Activer le mode Plan (5 min)

Dans une copie de travail, préparez [Claude Code](../../docs/INSTALLATION-CLAUDE-CODE.md) et un accès au modèle. Consultez `claude --help` pour les options de votre version avant de démarrer. Relisez le plan assez tôt pour pouvoir changer d'avis, comme si vous alliez le transmettre à une autre personne.

Distinguez le mode de permissions Plan d'une simple demande textuelle de plan :

#### Mode de permissions : via la ligne de commande

```bash
claude --permission-mode plan
```

Le mode de permissions Plan encadre les actions possibles. Vérifiez le mode actif et les permissions proposées par votre version avant toute modification.

#### Demande textuelle : sans changer le mode

```
Planifie comment implémenter [fonctionnalité] sans modifier le code pour l'instant.
```

### Étape 2 : Décrire le besoin (10 min)

Pour un bon plan, fournissez :
- Le contexte du projet
- L'objectif de la fonctionnalité
- Les contraintes techniques
- Les critères de succès

#### Exemple de demande

```
Contexte : J'ai une API Flask qui gère des utilisateurs.

Objectif : Ajouter un système de cache Redis pour les requêtes GET fréquentes.

Contraintes :
- Doit fonctionner avec et sans Redis (fallback)
- Cache invalidé quand les données changent
- TTL configurable

Planifie cette implémentation en détaillant :
1. Les fichiers à créer/modifier
2. Les dépendances à ajouter
3. L'ordre des étapes
4. Les tests nécessaires
```

#### Cas concret : définir un test avant la correction

Dans une copie du [projet d'exemple](../../01-decouverte/demo-2-references-contexte/ressources/projet-exemple/README.md), examinez `src/utils.py` et `tests/test_utils.py` ; dans une demande assistée depuis cette copie, vous pouvez les désigner par `@src/utils.py` et `@tests/test_utils.py`. Devant une adresse acceptée à tort, faut-il changer le programme, étendre les tests ou d'abord clarifier le besoin ? Pour cet exercice, choisissez la règle « refuser un domaine se terminant par un point » : demandez un plan où `a@b.` révèle le défaut avant correction et où `a@b.c` reste accepté. Cette règle locale ne prétend pas couvrir toutes les adresses valides.

Dans l'état initial, `a@b` est refusé mais `a@b.` est accepté : la présence d'un point dans le domaine ne vérifie pas qu'un caractère le suit. Les tests existants couvrent notamment un domaine sans point et un domaine absent ; recherchez-les avant d'ajouter le cas manquant : un exemple proche peut laisser le cas précis sans réponse.

Demandez les premiers tests, leurs résultats attendus avant et après correction, le changement minimal et un retour arrière qui préserve les modifications antérieures. Dans la copie fournie, les tests des utilitaires réussissent alors que le lancement du programme principal échoue séparément à l'import de `models.user` ; conservez cette distinction dans le plan. La commande `python -m pytest -q tests/` est un critère observable, contrairement à une promesse vague comme « le code sera plus robuste ».

Relisez le périmètre proposé : quelle exigence justifierait une nouvelle dépendance ou une modification du programme principal ? Sans besoin établi, limitez le plan aux utilitaires et à leurs tests. Pour le retour arrière, identifiez les changements propres à cette intervention et la commande à rejouer après leur retrait.

Dans le livrable, distinguez les composants déjà présents de ceux à créer, justifiez chaque dépendance et ordonnez les étapes avec leurs premiers essais, les risques et les possibilités de retour arrière. Listez les décisions encore ouvertes ; pour un plan d'authentification, faites relire notamment la conduite à tenir lorsqu'un jeton a expiré. Quels choix seraient difficiles à revoir si vous aviez commencé par écrire les routes ?

Le scénario Redis correspond à la [troisième tâche de l'atelier](../taches-demo.md) : l'API Flask envisagée est distincte du petit programme Python de l'exercice précédent. Pour ce scénario, comparez aussi un cache en mémoire et un fichier local : pour chaque option, prévoyez l'invalidation après modification, l'expiration, l'indisponibilité et un test de correction des réponses. Ajoutez un cas à deux processus : l'un modifie une fiche, l'autre la lit aussitôt. Un taux élevé de réponses servies depuis le cache ne prouve pas leur fraîcheur ; avant de choisir, prévoyez un contrôle de fraîcheur et un essai d'indisponibilité.

Distinguez le mode de permissions Plan, une demande textuelle de plan et le sous-agent Plan : ce sont trois mécanismes différents. Vérifiez le mode actif et les fichiers effectivement examinés avant d'autoriser une modification.

### Étape 3 : Analyser le plan proposé (10 min)

Claude va proposer un plan structuré. Analysez :

- **Complétude** : Toutes les étapes sont-elles couvertes ?
- **Ordre** : La séquence est-elle logique ?
- **Risques** : Les cas limites sont-ils gérés ?
- **Tests** : La stratégie de test est-elle adéquate ?

#### Questions de validation

```
Quels sont les risques de cette approche ?
```

```
Comment gères-tu le cas où Redis n'est pas disponible ?
```

```
Y a-t-il des alternatives à considérer ?
```

### Étape 4 : Affiner le plan (10 min)

Demandez des ajustements :

```
Ajoute au plan :
- Une stratégie de monitoring du cache
- Des métriques de hit/miss ratio
```

```
Simplifie l'étape 3, je préfère commencer sans le fallback complexe.
```

### Étape 5 : Exécuter le plan (5 min)

L'exercice peut s'arrêter au plan relu. Si vous choisissez de le réaliser, sélectionnez explicitement les permissions adaptées, demandez d'abord le seul test qui révèle le défaut, puis examinez le diff et le résultat avant d'autoriser la suite.

Une fois satisfait :

```
Le plan me convient. Exécute-le étape par étape.
```

Selon les permissions et la configuration de la session, Claude peut proposer ou effectuer des étapes et présenter les changements. Ne supposez pas qu'une validation sera demandée entre chaque action : choisissez les permissions avant de poursuivre, puis vérifiez le diff et les résultats obtenus.

## Exercice pratique

### Mission

Planifiez l'ajout d'une fonctionnalité d'authentification à un projet.

### Contexte fourni

Utilisez le projet exemple de l'atelier 01 ou créez un nouveau projet simple.

### Demande

```
Je veux ajouter un système d'authentification JWT à mon API.

Fonctionnalités requises :
- Inscription (email/mot de passe)
- Connexion (retourne un JWT)
- Route protégée nécessitant un token valide
- Refresh token

Contraintes :
- Stockage des utilisateurs en base de données
- Hachage bcrypt pour les mots de passe
- Tokens avec expiration configurable

Planifie cette implémentation complète.
```

### Livrable

Document `plan-authentification.md` contenant :
- Le plan validé
- Vos questions/ajustements
- La version finale du plan

## Exemples de plans bien structurés

### Structure type d'un bon plan

```markdown
# Plan d'implémentation : [Fonctionnalité]

## 1. Vue d'ensemble
[Description de l'approche choisie]

## 2. Dépendances à ajouter
- package1 : [raison]
- package2 : [raison]

## 3. Fichiers à créer
- `src/auth/jwt.py` : Gestion des tokens
- `src/auth/middleware.py` : Middleware de vérification

## 4. Fichiers à modifier
- `src/routes/api.py` : Ajouter les routes auth
- `src/models/user.py` : Ajouter champs password_hash

## 5. Étapes d'implémentation
### Étape 1 : Configuration (5 min)
[Détails]

### Étape 2 : Modèle User (10 min)
[Détails]

### Étape 3 : Service Auth (15 min)
[Détails]

## 6. Tests à créer
- `tests/test_auth.py` : Tests unitaires auth
- `tests/test_integration.py` : Tests d'intégration

## 7. Documentation à mettre à jour
- README.md : Section authentification
- API.md : Nouveaux endpoints

## 8. Risques et mitigations
| Risque | Mitigation |
|--------|------------|
| [Risque 1] | [Solution] |
```

Pour relire votre livrable, utilisez le [guide de séance](docs/guide-agent.md) et l'[aide-mémoire](../../docs/CHEAT-SHEET.md). La [référence de la CLI](https://code.claude.com/docs/en/cli-reference) et la [documentation des sous-agents](https://code.claude.com/docs/en/sub-agents) permettent de distinguer mode de session et délégation dans votre version. Pour une hypothèse que le dépôt seul ne permet pas de vérifier, poursuivez avec la [recherche documentaire](../demo-3-recherche-web/README.md).

## Points clés à retenir

1. **Plan avant d'agir** : Pour les tâches complexes, toujours planifier

2. **Itérez sur le plan** : N'hésitez pas à demander des ajustements

3. **Validez les risques** : Un bon plan identifie les problèmes potentiels

4. **Gardez une trace** : Le plan devient documentation

## Commandes utiles

```bash
# Démarrer en mode plan
claude --permission-mode plan

# Dans une session, demander un plan
> Planifie [tâche] sans modifier le code

# Valider et exécuter
> Exécute le plan

# Exécuter une seule étape
> Exécute uniquement l'étape 1 du plan
```

---

**Prochaine étape** : [Demo 3 - Recherche Web](../demo-3-recherche-web/)
