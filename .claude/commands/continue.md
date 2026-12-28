# Continue — cycle worker

Reprendre le travail de la lane et poursuivre tant qu'une tâche actionnable reste. Un worker ne lance jamais `/coordinate`, ne merge pas et ne ferme pas l'issue d'autrui. Le détail opérationnel préservé mot pour mot est dans [continue-cycle-detail.md](../../docs/reference/continue-cycle-detail.md#slim-29600-continue-full-detail).

## Ordre du cycle

1. Vérifier la session, l'hygiène et les changements locaux ; ne jamais écraser le travail présent. Si le clone principal est en retard ou sale, utiliser une branche/worktree isolé à partir d'`origin/main`.
2. Lire l'inbox puis les dashboards workspace pertinents. Traiter d'abord les missions urgentes du coordinateur et accuser réception.
3. Réparer les blocages/nits propres à ses PRs, puis exécuter les dispatchs et claims actifs de la lane dans l'ordre. Ne pas attendre CI, review, merge ou un tiers : consigner les vérifications différées et continuer.
4. Avant un grain neuf, vérifier les `[main-red]` et utiliser le tapis rapide une seule fois par session ; traiter les candidates dans l'ordre, vérifier chaque claim avec les chemins exacts avant édition, et ne pas reprendre une `candidate-delivered` sans vérification firsthand.
5. Produire et valider le livrable avec les outils réels. Pour les notebooks, respecter l'exécution et les sorties requises ; pour tout blocage, réparer l'environnement plutôt que contourner.
6. Avant de finir : commit et PR avant le rapport, `[DELIVERED]` avec chemins exacts quand le grain est livré, puis `[DONE]` lane-specific avec les résiduels. Reprendre immédiatement une autre tâche si la fenêtre continue ; ne jamais conclure idle tant que le pool offre du travail.

## Références de procédure

- [Contexte, hygiène et reprise](../../docs/reference/continue-cycle-detail.md#slim-29600-continue-context)
- [Inbox et dashboards RooSync](../../docs/reference/continue-cycle-detail.md#slim-29600-continue-roosync)
- [Sélection et claim](../../docs/reference/continue-cycle-detail.md#slim-29600-continue-selection)
- [Réparation P0](../../docs/reference/continue-cycle-detail.md#slim-29600-continue-p0-repair)
- [Dispatch P1](../../docs/reference/continue-cycle-detail.md#slim-29600-continue-p1-dispatch)
- [Travail en cours P2](../../docs/reference/continue-cycle-detail.md#slim-29600-continue-p2-resume)
- [Tapis P3](../../docs/reference/continue-cycle-detail.md#slim-29600-continue-p3-picker)
- [Ne pas bloquer](../../docs/reference/continue-cycle-detail.md#slim-29600-continue-nonblocking)
- [Livraison et clôture](../../docs/reference/continue-cycle-detail.md#slim-29600-continue-closure)

Commande sans paramètre : choisir automatiquement le prochain travail ; détails et exceptions dans le document de référence.