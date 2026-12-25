# Autour de 08 — exécution, restitution et sûreté

[↑ Argumentation](../README.md) · [Entrée : capstone 08](Argumentation-08-Capstone-Python.ipynb)

Ce dossier rassemble les carnets d'exécution et de restitution du rung 08 — l'agent argumentatif en conditions réelles. On entre par le capstone [08 — valeur démontrée](Argumentation-08-Capstone-Python.ipynb), avec sa mesure de valeur. Les carnets lettrés et numérotés du dossier prolongent chacun une face de ce socle : la préparation du texte, l'exécution du pipeline multi-agents, la restitution en trois actes, la fiche d'identité d'un argument, le catalogue de niveaux, puis les gardes de sûreté — bouclier de pipeline, confidentialité d'export et protocole de débat.

Ils gardent leur numéro d'origine (08b à 08f, puis 09, 10, 11) : le numéro dit où le carnet se situe dans le parcours, le dossier dit seulement où il se trouve. Le capstone 08 vit dans le même dossier depuis le 25 décembre 2026, nom inchangé. Le `argumentation_lib` partagé, les données et le `.env` restent à la racine de la série : les carnets de ce dossier les localisent par remontée, quel que soit le répertoire de travail du noyau.

## Parcours principal — lecture guidée et prérequis

| Étape | Carnet | Ce qu'il ajoute | Noyau | Public |
|-------|--------|-----------------|-------|--------|
| 08 | [Capstone d'intégration — valeur démontrée](Argumentation-08-Capstone-Python.ipynb) | Comparer une baseline où le modèle répond seul au pipeline complet sur un même texte : lectures à déclencheurs disjoints, verdicts convergents et value-gates qui vérifient que la synthèse cite les artefacts sur lesquels elle s'appuie | Python | Parcours |
| 08c | [UI et configuration](Argumentation-08c-UI-Configuration-Python.ipynb) | Sélectionner une source de texte, extraire son contenu via Jina ou Tika, et charger ou sauvegarder la configuration des sources dans un fichier chiffré | Python | Parcours |
| 08b | [Exécuteur](Argumentation-08b-Executor-Python.ipynb) | Orchestrer et exécuter le pipeline multi-agents de trois phases sur un texte préparé, et mesurer les budgets de tours réellement consommés | Python | Parcours |
| 08d | [Restitution en 3 actes](Argumentation-08d-Restitution-3-Actes-Python.ipynb) | Transformer l'état d'analyse en récit en trois actes sous un contrat d'honnêteté déterministe, avec narration LLM *gated* | Python | Approfondissement |
| 08e | [Profil d'argument](Argumentation-08e-Argument-Profile-Python.ipynb) | Réunir les cinq dimensions de l'analyse sur un même argument dans une fiche agrégée, et comparer remplissage injecté et remplissage par les agents | Python | Approfondissement |
| 08f | [Synthèse multidimensionnelle](Argumentation-08f-Synthese-Multidimensionnelle-Python.ipynb) | Appliquer le catalogue de niveaux light / standard / full et restituer le résultat en trois actes, hors ligne et à l'identique | Python | Approfondissement |
| 09 | [Guardrails AI Shield](Argumentation-09-Guardrails-AI-Shield-Python.ipynb) | Mesurer le contrat des gardes de pipeline : seuils stricts, politiques d'échec fail-open et fail-closed, verdict borné lu avec son `error_type` | Python · Rust | Approfondissement |
| 10 | [Privacy et export](Argumentation-10-Privacy-Export-Python.ipynb) | Identifier, assainir puis miner des motifs sur des données synthétiques : les agrégats survivent, les textes nominatifs partent | Python | Approfondissement |
| 11 | [Protocole de débat et sécurité](Argumentation-11-Debate-Protocol-Safety-Python.ipynb) | Mettre à l'épreuve le pari du débat adversarial sur des images de chiffres puis avec des modèles de langage, et lire l'issue dans le cadre de Dung | Python | Recherche |

Le capstone 08 suppose, pour sa cellule agentique, un identifiant de modèle et une clé dans `ArgumentAnalysis/.env` ; le carnet 08c suppose l'interface widgets et, pour l'extraction, un accès réseau ; le carnet 08b suppose un service LLM OpenAI-compatible ou une clé ; le carnet 08d tourne en scaffold déterministe sans JVM ni clé, la narration restant *gated* ; le carnet 08e suppose, pour sa seconde partie, un service LLM ; le carnet 08f suppose la JVM Tweety et spaCy ; le carnet 09 ne demande que la bibliothèque standard et la lib portée ; le carnet 10 ne demande que Python standard, sans réseau ni clé ; le carnet 11 suppose, pour sa section 2, des modèles servis à distance, les autres sections tournant sur processeur ordinaire.

## Pour aller plus loin

- **Orchestration** : [07 — Orchestration](../Argumentation-07-Orchestration-Python.ipynb) compose les briques de la série en pipeline.
- **Vérification formelle** : [05 — Formal Verification](../Argumentation-05-Formal-Verification-Python.ipynb) outille la chaîne déterministe que 08b invoque en amont.

[Retour à Argumentation](../README.md) · [Catalogue du dépôt](../../../../COURSE_CATALOG.generated.md)
