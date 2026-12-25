# Atelier 3 — Que vaut la note attribuée à un CV ?

[← Atelier 2 — L'appel d'offres](../Lab2-RFP-Analysis/README.md) · [↑ Agents de données](../../../README.md) · [Atelier 4 — Les transactions →](../../../Day3-Data-Agents/Labs/Lab4-DataWrangling/README.md)

L'offre demande un niveau « expert » en Python. Le premier CV indique « avancé ». Le modèle cite Python parmi les compétences reconnues et le niveau expert parmi les compétences qui restent à démontrer. Peut-il avoir raison dans les deux cas ?

Après l'extraction de besoins, vous abordez un cas d'avant-vente et de ressources humaines, le *screening* de candidatures : comparer deux CV à une même offre d'emploi de référence, pour un poste de Data Scientist. Le geste technique change peu. L'enjeu de lecture change beaucoup. **Une compétence peut manquer au dossier sans manquer à la personne.** Les profils de cet atelier sont fictifs.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Commencez par les textes, en masquant les notes. Pour comprendre comment le modèle les justifie, examinez [les quatre champs](#quatre-champs-pour-un-jugement). Pour tester la stabilité du jugement, reformulez une phrase.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 03 | [Lire deux candidatures à la lumière d'une offre](AgD-03-CV-Screening-Python.ipynb) | Réutiliser une consigne et obtenir pour chaque CV une réponse JSON (correspondances, manques, note, résumé) ; classer plusieurs candidats fait l'objet de l'exercice 3. | Après l'atelier 2 | [Examiner les notes](#quatre-champs-pour-un-jugement) |

Dans [l'offre](offre_datascience.txt), soulignez les compétences que vous pouvez vérifier dans chaque dossier. Le [CV A](cv_candidat_A.txt) mentionne la prévision de la demande par séries temporelles et des présentations en comité de direction. Le [CV B](cv_candidat_B.txt) décrit des requêtes SQL et la création de tableaux de bord. Quelle question poseriez-vous à chaque personne pour apprécier sa capacité à expliquer un résultat technique ?

## Approfondissements — Licence avancée

### Quatre champs pour un jugement

Une même chaîne `ChatPromptTemplate | llm` reçoit chaque fois l'offre et un seul CV. Elle demande une liste de correspondances, une liste de manques, une note et un résumé. Le programme lit chaque réponse avec `json.loads`.

Regardez la valeur exacte de `score_adequation`. Le modèle écrit `"8"` pour A et `"2/10"` pour B. Les deux chaînes sont valides en JSON. Un programme qui tente de les convertir directement en entiers échoue sur la seconde. Avant de trier les dossiers, il faut déjà convenir d'une représentation commune.

La consigne demande une note de 1 à 10. Elle ne fixe ni le poids des critères ni la manière de traiter une information absente. La différence de six points dépend donc de choix que la note seule ne permet pas de reconstituer. Revenez au niveau de Python. Où rangeriez-vous une compétence attestée à un niveau différent de celui qui est demandé ?

Les exercices proposent une grille à cinq critères, un courriel de retour et un classement. Pour chaque critère, ajoutez à votre grille une citation ou la mention « à vérifier ». Toute décision et tout retour à une personne appellent une lecture humaine des pièces.

## Installation — tous niveaux

Pour lire les résultats, les fichiers de ce dossier suffisent. Pour reproduire les appels à `gpt-5-mini`, utilisez Python 3.10 ou plus récent, les [dépendances communes](../../../requirements.txt) et la variable d'environnement `OPENAI_API_KEY`. Lancez le carnet depuis ce dossier. Les textes partent vers un service distant. Gardez les exemples fictifs fournis.

## Pour aller plus loin — Recherche

Réécrivez la phrase sur les présentations en conservant son sens. Relancez la même comparaison sur les deux versions de A. Si la note varie, retrouvez le premier champ où les appréciations divergent. Le code demande `temperature=0` ; cela ne garantit pas des réponses identiques d'une exécution à l'autre.

## Ressources — tous niveaux

[La chaîne d'extraction](../Lab2-RFP-Analysis/README.md) · [Traiter une quantité absente dans un tableau](../../../Day3-Data-Agents/Labs/Lab4-DataWrangling/README.md)
