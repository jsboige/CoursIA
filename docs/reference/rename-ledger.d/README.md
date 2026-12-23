> REFERENCE — vivante — dernière révision 2026-12-23

# Registre des renommages — un fichier par déplacement

Ce répertoire porte le registre des renommages de carnets sous la forme
**un fichier par PR de déplacement**. Il complète, sans le réécrire, le
fichier historique `docs/reference/rename-ledger.tsv`, qui est **gelé** : on
le lit toujours, on n'y ajoute plus rien.

## Pourquoi cette forme

Le fichier unique était appendu en fin de fichier par chaque PR de
déplacement. Deux PRs en vol ajoutaient chacune une ligne à la même fin :
`.gitattributes` déclare bien `merge=union`, mais le merge **serveur** de
GitHub n'honore pas les drivers custom, donc chaque paire de PRs ouvertes
conflictuit (mesure : 7 des 8 PRs de déplacement ouvertes bloquées, #30717).

La forme retenue est celle qui avait déjà supprimé cette classe de conflit
pour les paires jumelles (`scripts/notebook_tools/twin_pairs.d/`, #8542 et
#14911) : deux fichiers différents ne se disputent pas les mêmes octets.

## Nom et format

- Nom : `<AAAA-MM-JJ>-<slug>.tsv`. La date est celle du déplacement, le slug
  vient du nom de branche assaini (`fix/30717-rename-ledger-dir` donne
  `fix-30717-rename-ledger-dir`). Le module
  `scripts/notebook_tools/nommage/rename_ledger_io.py` calcule ces deux valeurs.
- Format : TSV à quatre colonnes, avec la **même** ligne d'en-tête que le
  fichier gelé :

  ```
  ancien	nouveau	date	lane
  ```

  Une ligne par carnet déplacé, colonnes séparées par des tabulations, date
  ISO `AAAA-MM-JJ`, lane au format `machine:workspace`.

## Lecture

Toute lecture passe par `scripts/notebook_tools/nommage/rename_ledger_io.py` :
`iter_rows` / `read_rows` rendent d'abord les lignes du fichier gelé, puis
celles de ce répertoire, fichiers triés par nom, en sautant l'en-tête de
chacun. Aucun outil ne doit ouvrir le fichier gelé directement.

## PR en vol qui auraient déjà écrit dans le fichier gelé

```
python scripts/notebook_tools/nommage/rename_ledger_io.py absorb --slug <slug>
```

La commande déplace dans `<AAAA-MM-JJ>-<slug>.tsv` les lignes ajoutées
au-delà de la base de référence du fichier gelé (date et lane d'origine
préservées), puis restaure ce dernier octet pour octet.
