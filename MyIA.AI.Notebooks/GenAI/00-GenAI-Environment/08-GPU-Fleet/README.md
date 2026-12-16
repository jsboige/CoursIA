# 08-GPU-Fleet — Régie d'un GPU partagé par une flotte d'agents

[← 00-GenAI-Environment](../README.md) | [↑ ..](../README.md)

Ce dossier est une **sous-série** de l'environnement technique GenAI. Il enseigne la **régie GPU** de la flotte CoursIA : le protocole qui décide, sur un poste partagé par plusieurs agents, si un job peut être lancé sur un GPU — et comment cette décision reste tracée après coup.

## Objectifs d'apprentissage

À l'issue de cette sous-série, vous serez capable de :

1. **Admettre** un job sur un poste partagé : distinguer la charge de commit de la RAM disponible, appliquer la porte de charge, et juger de la marge restante.
2. **Router** une demande vers le bon GPU : tenir la file de réservation, son ordre *oldest-first*, et le routage vers une autre machine quand le GPU demandé est déjà pris.
3. **Lancer et surveiller** un job : fixer l'ordre des périphériques (`CUDA_DEVICE_ORDER=PCI_BUS_ID`, `CUDA_VISIBLE_DEVICES`), distinguer un job qui n'a pas démarré d'un job qui a échoué, et ne jamais committer une sortie dégradée.

## Parcours

| Étape | Carnet | Ce qu'il enseigne |
|---|---|---|
| 1 | [GenAIEnv-08-1-Admission-et-charge-partagee-Python](GenAIEnv-08-1-Admission-et-charge-partagee-Python.ipynb) | la grandeur que la porte regarde réellement (la charge de commit), le seuil, la marge restante, et la raison datée d'un refus |
| 2 | *à venir* | la file de réservation et l'équité : premier arrivé, premier servi, *oldest-first*, routage inter-machines, et un témoin négatif (une réservation qui ne doit pas être servie) |
| 3 | *à venir* | le lancement d'un job (ordre des périphériques, `CUDA_VISIBLE_DEVICES`) et l'observabilité : un job qui n'a pas démarré, rendu tel quel et non maquillé |

Les deux carnets à venir sont annoncés ici sans lien : un lien vers un carnet inexistant casse la vérification des liens du dépôt.

## Ce que cette sous-série n'est pas

- Elle n'enseigne **aucun modèle**. Le GPU y est un **environnement** partagé — matériel, mémoire, admission — et non un sujet de modèle.
- Elle ne demande **aucun GPU**. La série s'exécute sans CUDA, par mesure de l'hôte et simulation. Un environnement sans GPU ne doit pas produire un carnet « à peu près ».
- Elle ne **change pas** la régie. La série enseigne le protocole ; elle ne le modifie ni dans `CLAUDE.md`, ni dans les règles, ni dans les organes du harnais.

## Les sources canoniques

- **L'organe qui mesure** : `MyIA.AI.Notebooks/IIT/ICT-Series/scripts/ict25_commit_guard.py` (série IIT/ICT-Series) — la lecture de commit que la CI elle-même interroge avant de lancer un job.
- **Le protocole** : `docs/coordination/gpu-reservation.md` (le ledger et ses six champs) et `docs/coordination/gpu-ledger-transport.md` (le transport entre machines).
- **Le registre** : `scripts/coordination/debt_ledger.py` — l'empreinte de l'observation, son repli, et les rejets.
- **Les tickets** : l'EPIC de la régie `#4427`, la file d'expériences GPU `#1454`, cette instance `#31609`.

Voir #31609 · #4427 · #1454
