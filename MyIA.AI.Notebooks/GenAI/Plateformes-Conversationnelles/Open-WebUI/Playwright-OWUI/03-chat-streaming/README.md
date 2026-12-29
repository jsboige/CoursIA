# Module 03 - Tests de Chat & Streaming LLM

> **Format** : deux artefacts. Le fichier TypeScript `03-chat-streaming.spec.ts` (tests commentés) est le **moteur de test** ; le notebook `OWUI-03-Chat-Streaming-QA-Python.ipynb` (section ci-dessous) en est la **couche pédagogique**. Ouvrez le `.spec.ts` dans VS Code. C'est le module le plus riche — il couvre les defis uniques du test d'applications d'IA générative.

La réponse commence par « Hel ». Une pause. Puis viennent « lo » et le reste de la phrase. Si le test lit la bulle pendant la pause, il a bien vu du texte et il peut pourtant échouer en cherchant « hello ». Ce module prolonge le travail sur les attentes de Playwright : pour tester une interface qui affiche la réponse au fil de sa production, il faut décider si l'on veut constater l'apparition d'un message, observer sa progression ou lire le résultat complet.

## Objectifs pédagogiques

A la fin de ce module, vous serez capable de :

- Tester une interface de chat avec un éditeur rich text (TipTap)
- Gérer le streaming de réponses LLM (tokens progressifs)
- Implementer des patterns d'attente adaptes aux IA génératives
- Écrire des assertions sur du contenu généré par IA (non deterministe)
- Utiliser `test.skip()` pour gérer les services indisponibles

## Durée estimée

**3 heures**

## Contenu du module

### Partie théorique

**Le defi du test E2E avec des LLMs :**
Tester une application d'IA générative pose des defis uniques :

1. **Non-determinisme** : Le même prompt peut donner des réponses differentes
2. **Latence variable** : De 2s (GPT-4.1-mini) a 2min (modèle local en reflexion)
3. **Streaming** : Les tokens arrivent progressivement, le DOM change en continu
4. **Disponibilite** : Les services LLM peuvent être temporairement indisponibles

**Solutions implementees :**
- Assertions souples : `toContain('hello')` au lieu de `toBe('Hello from GPT')`
- Timeouts généreux : 120s par test, polling toutes les secondes
- Skip gracieux : `test.skip(!response, 'Service indisponible')`
- Helper `waitForResponse()` : Attend que le contenu soit stable

**Le seuil de stabilité de `waitForResponse()` :**
La [fonction de dialogue](../helpers/chat.ts) donne le focus à l'éditeur TipTap, simule la frappe au clavier et valide avec Entrée. `waitForResponse` attend la visibilité de la dernière bulle, puis interroge le contenu toutes les secondes. Dès que le texte débarrassé de ses espaces extérieurs dépasse deux caractères, elle attend encore 500 ms avant de le lire. Un seul relevé positif suffit : le scénario consacré à la diffusion progressive peut donc réussir avec une réponse arrivée d'un seul bloc. À l'inverse, une pause assez longue peut laisser lire une phrase inachevée. Dans le scénario du modèle local, le mode facultatif tolère l'expiration de l'attente de texte et permet d'inspecter ce qui est déjà affiché.

**Le premier scénario et la recherche de `hello` :**
Dans le premier scénario, le modèle reçoit une phrase à répéter exactement. Le test convertit la réponse en minuscules et y cherche le fragment `hello`. « HELLO ! » convient. « I didn't say hello » aussi. La question ouverte est alors : quelle propriété de la réponse vouloir conserver en acceptant plusieurs formulations ?

**Le test d'édition cible le dernier message de l'utilisateur :**
Le test d'édition cherche « Modifier » dans le dernier message **de l'utilisateur**. Chercher le dernier bouton de la page risquerait de sélectionner la réponse de l'assistant. Le contrôle s'arrête aux commandes « Enregistrer » et « Envoyer ». L'exercice consiste à les utiliser et à observer laquelle relance la génération.

**Les autres vérifications du fichier :**
Ailleurs, le fichier vérifie la visibilité d'un bloc de code, la présence de texte après régénération et, pour le modèle doté d'un rôle, une longueur minimale. Pour évaluer le respect du rôle, il resterait à définir un critère sur le contenu.

**Un cas instable dans le rapport simulé :**
Le rapport simulé contient un cas instable qui réussit après une nouvelle tentative. Sur un exemple contrôlé, il faut relever le premier texte visible, la première modification ultérieure et la fin annoncée par l'interface — un relevé permettant de départager une réponse lente et une réponse tronquée.

**L'éditeur TipTap :**
Open WebUI utilise TipTap (un éditeur ProseMirror) au lieu d'un `<textarea>`.
Consequence : `fill()` ne fonctionne pas ! Il faut utiliser `keyboard.type()`.

```typescript
// FAUX — ne declenche pas les evenements TipTap
await page.locator('#chat-input').fill('Bonjour');

// CORRECT — simule une vraie saisie clavier
await page.locator('#chat-input').click();
await page.keyboard.type('Bonjour', { delay: 10 });
await page.keyboard.press('Enter');
```

### Partie pratique

Pour choisir votre vitesse de lecture, suivez [le guide de lecture de la série](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) : essayez d'abord les assertions sur quelques réponses inventées, ouvrez ensuite la fonction d'attente, terminez en imaginant une expérience qui sépare la vitesse de réponse de sa qualité.

| Test | Description | Concepts |
|------|-------------|----------|
| Chat cloud | Envoyer un message a un modèle cloud | `keyboard.type()`, TipTap |
| Chat local | Tester un modèle local (vLLM) | `test.skip()`, resilience |
| Streaming | Vérifier que le texte apparait progressivement | `waitForFunction()`, polling |
| Markdown | Vérifier le rendu des blocs de code | Sélecteurs CSS imbriques |
| Régénérer | Tester le bouton "Régénérer la réponse" | Boutons localises, regex |
| Éditer | Modifier un message envoyé | Workflow multi-étapes |
| Modèle avec rôle | Vérifier qu'un modèle doté d'un rôle respecte son rôle | Longueur minimale, critère sur le contenu |

## Couche pédagogique (notebook)

Le notebook [`OWUI-03-Chat-Streaming-QA-Python.ipynb`](OWUI-03-Chat-Streaming-QA-Python.ipynb) est la troisième étape de la mission (voir le notebook chapeau [`OWUI-00-Parcours-QA-Python.ipynb`](../OWUI-00-Parcours-QA-Python.ipynb)). C'est le cœur métier de la série : le chat avec un modèle d'IA générative. Il traite les difficultés propres au test d'un chat IA : le non-déterminisme des réponses (assertions souples), l'éditeur TipTap (saisie au clavier avec `keyboard.type()`, et non `fill()`) et le streaming (attendre une réponse stable par polling). Il lit `03-chat-streaming.spec.ts`, en dresse l'inventaire (`npx playwright test --list`, sans exécution) et propose des exercices en Python : assertion souple, relation test/concept, regex du bouton « Régénérer » multilingue. Ses cellules tournent sans navigateur, sans instance Open WebUI et sans appel à un modèle : leurs sorties committées viennent d'une exécution complète sur le noyau Python 3.13 (les appels de sous-processus y précisent l'encodage des sorties, pour rester lisibles d'une machine à l'autre). Sa note de reproductibilité rappelle que la suite a été revalidée sur la flotte v0.11.0 (campagne #9854), dont les pièges mesurés sont consignés dans [`WHATS-NEW-v0.11.md`](../WHATS-NEW-v0.11.md).

Le carnet Python propose des exercices de comparaison, de classement et de reconnaissance des libellés de régénération. La sortie publiée s'appuie sur le fichier TypeScript, les dépendances Node étant absentes. Dans la série, le carnet est aussi désigné `03-Chat-Streaming-QA-OWUI.ipynb` et le parcours `00-Parcours-QA-OWUI.md`. Pour approfondir, le [diagnostic des attentes](../TRIAGE-INFRA-VS-TEST.md) distingue une panne d'infrastructure d'un test en échec.

## Commandes

```bash
npm run test:module3
npx playwright test --grep "03" --headed
npx playwright test 03-chat-streaming --list
```

`npm run test:module3` envoie de vrais messages aux modèles configurés sur l'instance de test. Vérifiez les [options du projet](../.env.example). L'absence de modèle local ou de modèle doté d'un rôle peut laisser des scénarios de côté. Après l'[installation](../01-decouverte/README.md), utilisez `npx playwright test 03-chat-streaming --list` depuis le dossier de la série.

## Points cles a retenir

- TipTap = `keyboard.type()`, JAMAIS `fill()` pour le chat input
- Les réponses LLM sont non-deterministes → assertions souples
- `test.skip()` est votre ami pour gérer les services down
- Le polling (`waitForFunction()`) est préférable a `waitForTimeout()`
- La réponse peut être lue « Hel » puis « lo » : lire trop tôt, c'est lire une phrase inachevée
- `waitForResponse()` lit au-delà de deux caractères, après 500 ms supplémentaires
- Pour « Modifier », ciblez le dernier message de l'utilisateur, pas le dernier bouton de la page
- Un cas instable peut réussir à la nouvelle tentative : le rapport simulé en contient un
