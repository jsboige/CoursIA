# Verify Before Claiming

Incidents fondateurs (2026-04-24, 2026-05-07, #11900) : [regles-vigilance-detail.md](../../docs/reference/regles-vigilance-detail.md#slim-29600-verify-sources).

## Regles HARD

1. **VERIFY avant de diagnostiquer "X is missing"** : `grep -r "X"` ou `Read` le source AVANT. Dashboard reports doivent inclure : "I verified the code and [feature] exists at [file:line] / does not exist (grep returned 0 results)". Pas de claim non-verifie sur architecture/library/function/config.

2. **No inflated DONE** : sorry 8→7 = "1/8 elimine, 87% restant", PAS "DONE". Metrics (PR count, commit count) != progres. PR sans changement sorry count = 0 proof progress.

3. **Doubt self before blaming the tool** : "le LLM ne peut pas X" / "l'outil est insuffisant" → ai-je utilise la MEILLEURE architecture (multi-agent vs single) ? Ai-je grep le codebase pour features existantes ? Ai-je liste ce que je n'ai PAS tente ?

4. **Coordinator merge scrutiny** : pour toute PR claim de progres technique, verifier (a) evidence verifiable (sorry diff, test output, exec log), (b) description match le diff (`git diff --stat`), (c) si "missing features" claimed : verifie par lecture code. Vague claims = request proof avant merge.

5. **FIRSTHAND picker delaisse** : avant de conclure qu'un grain issu du picker est « bloqué sur autrui », « saturated », « done elsewhere », ou « narrow structural », vérifier **FIRSTHAND** que la situation décrite dans son body est toujours vraie. Un body d'issue/PR est daté de **sa rédaction**, pas de sa lecture ; `gh issue view N` est un status condensé de plus dès qu'un merge, une décision user, ou une PR résolue est passée après.

   **Les 3 organes de vérification** (au moins un doit montrer que la situation a changé pour que le grain soit « pas ce que son body dit ») :

   1. **L'artefact** sur `main` courant — `git log -- <fichier>` + lecture du fichier (`Read` direct, pas un résumé).
   2. **Le plateau** — `gh api "repos/jsboige/CoursIA/pulls?state=all&head=jsboige:<branch>"` + `gh pr list --state open --json files` sur le chemin visé.
   3. **Le commentaire de fermeture / décision** — `gh issue view N --comments` pour les commentaires après le dernier commit de référence du body.

   Le verdict (4 cases), les anti-patterns et le test de détection systématique vivent dans le [détail déporté](../../docs/reference/picker-delaisse-detail.md) — **cette règle ne detaille pas**, elle pose le **geste obligatoire** : vérifier avant de conclure.

6. **Contrôle négatif et verdict fermé** : un résultat calculé ne se dit « fait » que si le contrôle positif passe **et** que le contrôle négatif échoue visiblement au chiffre attendu ; le verdict n'est `CLOSED` que toutes cases cochées, sinon `OPEN` avec ce qui reste. Détail : [regles-vigilance-detail.md, E1](../../docs/reference/regles-vigilance-detail.md#e1--contrôle-négatif-daté-acceptance-gate).

7. **Référence de certification indépendante** : avant de certifier un résultat, nommer la référence qui certifie et la déclarer disjointe du claim — absente de son historique de contact, non produite par le code testé —, le test contrefactuel passant (si la référence avait différé, le résultat aurait pu différer). Détail : [regles-vigilance-detail.md, E2](../../docs/reference/regles-vigilance-detail.md#e2--référence-de-certification-indépendante-independence-bookkeeping).

