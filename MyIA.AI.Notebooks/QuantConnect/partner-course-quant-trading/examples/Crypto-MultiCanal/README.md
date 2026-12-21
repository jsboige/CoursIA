# Canaux de prix — Quand faut-il écarter une droite ?

[↑ Cours de trading quantitatif](../../README.md) · [Ouvrir le carnet de recherche](research.ipynb)

Deux sommets suffisent pour tracer une droite. Un troisième peut suffire à la disqualifier. Sur un graphique de BTCUSDT, comment choisir entre les nombreuses droites que l’on pourrait appeler « résistance » ? Ce projet propose de tester d’abord leur validité géométrique, puis de départager celles qui restent. Le passage de cette figure à un ordre simulé pose une autre question. À quelle date les sommets étaient-ils déjà connus ?

## Description — Du sommet au canal

Imaginez trois sommets consécutifs de hauteurs 100, 105 et 102, à intervalles réguliers. La droite passant par les deux extrémités vaut 101 au milieu. Le sommet à 105 la traverse. Si la résistance doit surplomber tous les sommets, cette candidate est éliminée avant même de calculer son score. Pour un support, inversez le raisonnement et travaillez sur les creux.

Le détecteur ZigZag suit les clôtures horaires et retient les retournements selon un seuil de 5 %. Il ajoute aussi le dernier extrême encore provisoire. Celui-ci peut se déplacer lorsque les cours suivants arrivent. Pour étudier un signal ancien, reconstruisez donc les pivots avec les seules observations disponibles à cet instant.

| Décision | Comment la vérifier |
|---|---|
| Admettre une droite | Relier deux pivots de même nature dans la période retenue. Même aux échelles intermédiaire et fine, tester la résistance contre tous les sommets disponibles et le support contre tous les creux. |
| Choisir entre deux droites valides | Comparer la moyenne pondérée des carrés des écarts. La fraction de pivots récents et leur poids interviennent dans le score. |
| Changer d’échelle | Repérer le deuxième pivot le plus récent parmi ceux qui définissent le grand canal. Sa date borne la recherche du canal intermédiaire. La même règle conduit ensuite au canal fin. |
| Interpréter le contact | Suivre d’abord la recherche d’un rebond. En l’absence de signal, le programme examine la cassure, sous réserve du filtre de tendance. |

Les paramètres affichent des horizons de 500, 150 et 50 jours. L’historique initial s’appuie sur le plus long. Pour retrouver les pivots autorisés à définir une droite aux deux échelles suivantes, cherchez les dates de coupure dans le code. Deux graphiques arrêtés à des dates voisines peuvent ainsi présenter des canaux très différents.

## Fichiers — Suivre un signal de bout en bout

| Fichier | Point de lecture |
|---|---|
| [Calculs géométriques](channel_helpers.py) | `classic_chart_zigzag` extrait les pivots. `find_best_channel_line_strict_weighted` teste les paires et classe les droites admissibles. |
| [Construction des canaux](channel_mixin.py) | `RecalculateChannels` délimite les échelles et `CheckTrend` examine la tendance. |
| [Algorithme LEAN](main.py) | `RunEntryLogic` choisit le signal, `PlaceTrade` dimensionne la position et `OnOrderEvent` suit les ordres. |
| [Configuration](config.json) | Comparer les paramètres du projet aux valeurs effectivement lues dans `Initialize`. |
| [Utilitaire de réparation du carnet](fix_ipynb_quotes.py) | Examiner son effet sur une copie si le fichier JSON doit être réparé. Il n’intervient pas dans la simulation. |

## Résultats — Deux valeurs finales très proches

Le [carnet courant](research.ipynb) et sa [version anglaise](research_en.ipynb) conservent les mêmes sorties. Dans les deux expériences ci-dessous, le capital de départ est de 10 000 USDT.

| Expérience du carnet | Période observée | Valeur finale affichée |
|---|---|---:|
| Achat puis conservation | Du 1er janvier 2022 au 21 avril 2025 | 18 478,67 USDT |
| Nouvelle simulation du réglage issu de la recherche génétique | Du 1er janvier 2024 au 21 avril 2025 | 18 523,23 USDT |

Avant de comparer ces montants, alignez les dates et réservez une période que la recherche de paramètres n’a jamais vue. Le second essai utilise le canal fin, les cassures et le filtre de tendance du grand canal. Il rapporte 41 entrées, 45 % de transactions gagnantes et un recul maximal de 12,1 %. L’algorithme de `main.py` intervient à l’échelle intermédiaire et autorise aussi les rebonds.

Une vérification comptable reste ouverte. La variation de valeur est de 8 523,23 USDT, tandis que le gain net affiché est de 7 973,89 USDT. Pour expliquer les 549,34 USDT d’écart, il faut rapprocher les opérations clôturées, les positions encore ouvertes et le détail des frais. Le journal indique seulement 0,01 USDT de frais. Il conserve aussi une exception sur `datetime.time.sleep` dans un fil d’exécution secondaire.

## Exécution — Deux expériences à séparer

Pour vérifier la géométrie hors ligne, utilisez Python avec NumPy et pandas depuis ce dossier. Le dernier argument demande que le sommet reste sous la droite ou sur celle-ci.

```python
from channel_helpers import get_line_params_time, check_point_position

pente, origine = get_line_params_time(0, 100, 2, 102)
print(pente + origine)
print(check_point_position(1, 105, pente, origine, False))
```

On obtient `101.0` puis `False`. Remplacez 105 par 101 pour tester le cas limite.

Pour étudier les ordres, réunissez les trois modules de la stratégie dans un projet Python LEAN disposant de l’historique horaire de BTCUSDT. Lancez une simulation du 9 août 2020 au 1er avril 2025 en prévoyant les 510 jours de préchauffage. `Initialize` appelle `SetCash(10000)`, alors que le paramètre `cash` de la configuration vaut 100 000. Relevez le montant et la devise du compte au démarrage.

À la première entrée exécutée, suivez l’ordre de protection et l’ordre de prise de bénéfice. Lorsque l’un s’exécute, le programme demande l’annulation de l’autre. Vérifiez le retour du moteur, notamment pour un signal vendeur sur un compte au comptant. Un tel signal ne garantit pas la possibilité d’ouvrir une position courte.

## Références — Remonter à l’expérience

- Les [archives françaises](research_archive.ipynb) et [anglaises](research_archive_en.ipynb) commencent par un historique vide. Les erreurs `KeyError` et `NameError` qui suivent expliquent pourquoi elles ne fournissent aucune simulation de référence.
- Le [cours sur la gestion du risque](../../../Python/QC-Py-10-Risk-Portfolio-Management-Python.ipynb) développe le lien entre distance à la protection et taille de position. Utilisez-le pour examiner ce qui se passe quand le canal se resserre.
