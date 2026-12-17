---
paths: MyIA.AI.Notebooks/**
---

# Organ-first implementation — nommer l'organe natif avant de réimplémenter

S'applique à toute PR qui ajoute ou modifie une implémentation de sémantique dans une série de notebooks, quand une **autre série du dépôt possède déjà l'organe** correspondant (librairie, lake, module, service). Justification, exemple fondateur, détecteur et renvois : [le détail](../../docs/reference/harness-rules-detail.md#organ-first-implementation).

## Règle

**Avant d'implémenter une opération qu'une autre série pourrait posséder, répondre par écrit dans le body de la PR aux 5 questions :**

1. Quelle série possède déjà la sémantique de cette opération ?
2. Peut-on invoquer son module / librairie / service réel ?
3. Sinon, que faut-il exporter ou refactorer **dans la série source** pour la rendre consommable ?
4. Quel témoin négatif l'organe natif fournit-il ?
5. Quelle autre série assure la vérification indépendante du résultat ?

Une réimplémentation locale sans ces cinq réponses = `CHANGES_REQUESTED` (reviewers humains et bots).

## Périmètre

Toute série, pas seulement `IIT/`. La forme visée : **la série demandeuse pose le problème, l'organe natif calcule**, et l'écart entre organes est rapporté plutôt que moyenné.

## Porte de sortie (faux positif assumé)

Une **copie pédagogique déclarée** (montrer comment marche Dung en 30 lignes) est légitime : elle se déclare par **une phrase dans le body** (« copie pédagogique déclarée, motif : … ») et satisfait alors les questions 1-2 par construction. Jamais de skip silencieux ; une copie déclarée qui **dure** (plusieurs notebooks consommateurs) devient une extraction à demander à la série source (question 3).

## Organe

La règle ne vit que par son détecteur : `scripts/audit/detect_organ_duplication.py` (spec, contrôles et acceptance : **#16776**). Jusqu'à son merge, les reviewers appliquent les 5 questions à la main.
