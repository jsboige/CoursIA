# Consultation simulée — suivre un appel d’outil dans un dialogue

[↑ Études de cas](../README.md) · [← Une recette à plusieurs voix](../Recipe-Maker/README.md) · [Fort Boyard →](../Fort-Boyard/README.md)

Une question apparaît dans la réponse du premier agent. Qui l’a formulée ? Le modèle sait poser une question de suivi. Une fonction Python peut aussi la choisir dans un dictionnaire. À la seule lecture du dialogue, il est difficile de savoir quel chemin a été pris. Le journal de cette consultation permet de le retracer.

**La consultation est fictive.** Les trois rôles sont joués par des modèles, y compris celui qui porte le nom `Docteur_Humain`. Aucun professionnel ne valide les échanges. Utilisez uniquement des cas inventés, sans données personnelles ou médicales réelles. Les réponses et les tables d’exemple n’ont aucune valeur clinique.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Pour découvrir l’orchestration, suivez [le premier tour de parole](#une-question-deux-requêtes). Pour comprendre la durée du dialogue, [reconstituez la rotation](#quand-la-consultation-prend-fin). Pour travailler sur les erreurs, examinez [l’alerte qui disparaît](#un-accent-suffit).

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 03 | [Trois rôles autour d’un cas fictif](CaseStudy-03-medical_chatbot-Python.ipynb) | Relier la configuration de Semantic Kernel aux sélections d’agents, aux appels de fonctions et à la fin de la conversation. | Licence | [Contrôler les entrées](#un-accent-suffit) |

La [version anglaise](CaseStudy-03-medical_chatbot-Python_en.ipynb) reprend le même code et le même journal. Les instructions adressées aux agents et les réponses enregistrées restent en français.

### Des rôles distincts sur un noyau commun

La fonction `create_kernel` prépare le service de conversation. Une fois le noyau créé, le carnet y enregistre des fonctions Python décorées par `@kernel_function`. Chacune consulte une petite table et prévoit une réponse de repli quand la clé manque.

| Nom enregistré | Classe | Opération illustrée |
|---|---|---|
| `doctor` | `DoctorPlugin` | Choisir une question de suivi |
| `medical` | `MedicalAIPlugin` | Chercher une catégorie dans une table |
| `pharmacist` | `PharmacistPlugin` | Restituer un texte associé à une entrée |

Les agents partagent ce noyau. Leurs consignes répartissent les rôles, tandis que le registre rend les fonctions disponibles. Pour savoir si l’une d’elles a servi, cherchez maintenant son nom dans le journal d’exécution.

### Une question, deux requêtes

Le carnet affecte explicitement `FunctionChoiceBehavior.Auto()` aux paramètres de `ai_medical_agent`. Pourtant, l’appel que l’on peut suivre dans la sortie intervient dès le premier tour de `Docteur_Humain`. C’est une bonne raison de lire la configuration et la trace côte à côte.

1. Repérez la sélection du premier agent puis la première requête au service de conversation.
2. Cherchez `doctor-ask_followup_questions`. Les mentions `invoking` puis `succeeded` attestent que la fonction demandée a bien été exécutée.
3. Relevez la seconde requête avant la réponse de cet agent. Le modèle a pu reprendre la parole après l’appel de la fonction.

Sur l’ensemble du dialogue conservé, on peut compter **six requêtes HTTP et un appel d’outil réussi**. Le commentaire qui suit la sortie en annonce sept et deux. Pour reproduire le décompte, relevez les mentions `HTTP Request` et associez chaque début d’appel à sa fin. Le seul nom d’une fonction dans une explication ne permet pas de lui attribuer une exécution.

### Quand la consultation prend fin

Le message initial, saisi au clavier ou fourni par `SYMPTOMES_DEMO` en mode automatisé, entre dans l’historique avant le premier appel au groupe. Le médecin simulé ouvre le dialogue, l’agent d’analyse répond et le pharmacien intervient. La rotation reprend avec le médecin puis l’agent d’analyse.

Pourquoi s’arrêter à cet endroit, en pleine rotation ? `MedicalTerminationStrategy` vérifie que l’historique atteint six messages. L’amorce et les cinq réponses suffisent. Le volume des requêtes n’intervient pas dans ce calcul, et la stratégie ne cherche aucune conclusion dans le texte.

## Approfondissements — Pratique

### Un accent suffit

Dans un exemple guidé, le carnet appelle `AllergyPlugin` directement, en dehors du groupe. Gardez la première chaîne, `amoxicilline`, et changez seulement l’écriture de la seconde.

| Texte reçu | Clé après `strip().lower()` | Début de la sortie |
|---|---|---|
| `penicilline` | `penicilline` | `ALERTE` |
| `Pénicilline` | `pénicilline` | `OK` |

La majuscule disparaît, l’accent reste. La seconde clé manque dans le dictionnaire. Le programme utilise alors la liste vide fournie par défaut et finit par afficher `OK`. **Une entrée inconnue passe pour une vérification réussie.** Le même défaut peut se produire dans tout contrôle qui assimile une donnée manquante à une réponse négative.

### Trois exercices à compléter

Commencez par normaliser les entrées du `PrescriptionPlugin` et agréger les résultats de plusieurs recherches sur des chaînes fictives. Conservez un état distinct pour les clés inconnues. Le tableau précédent donne un premier test de régression.

Reprenez ensuite les consignes des trois rôles pour le scénario pédiatrique fictif. Suivez les questions et les appels obtenus après le changement de vocabulaire. Enfin, écrivez `DiagnosticTerminationStrategy` et confrontez une conclusion à une phrase qui la cite pour la contester. Dans [Fort Boyard](../Fort-Boyard/README.md), cette distinction entre mention et affirmation décide du score.

## Prérequis et installation

Le parcours suppose une pratique de Python, des décorateurs et des boucles asynchrones. Le [cours sur Semantic Kernel](../../SemanticKernel/README.md) détaille les appels de fonctions et les stratégies du groupe.

```bash
python -m pip install jupyter semantic-kernel python-dotenv
```

Pour une nouvelle exécution, suivez le [guide de configuration](../../00-GenAI-Environment/README.md). `load_dotenv()` charge la clé `OPENAI_API_KEY`. Vérifiez aussi l’accès au modèle indiqué dans `create_kernel`. Le service distant peut choisir d’autres outils ou produire un dialogue différent.

Ce cas reprend une [production étudiante](../README.md#généalogie-et-provenance) de janvier 2026.
