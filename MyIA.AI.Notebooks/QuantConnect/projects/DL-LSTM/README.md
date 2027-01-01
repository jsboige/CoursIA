# DL-LSTM — Prévoir la clôture de SPY avec un LSTM

Ce projet QuantConnect recharge dans l'Object Store le modèle qu'entraîne le carnet compagnon [QC-Py-Research-02-LSTM-Python](../../Python/research/QC-Py-Research-02-LSTM-Python.ipynb) : un LSTM PyTorch unidirectionnel, deux couches de 50 unités, qui prévoit la clôture suivante de SPY à partir des soixante dernières. L'algorithme LEAN achète quand la hausse prévue dépasse 1 % et liquide sous −1 % ; sans modèle lisible, il s'arrête avec un message explicite. Un backtest Cloud du 10 juin 2026 au 1er janvier 2027 donne un Sharpe de 0,707 et un rendement annualisé de 14,0 %. Sa fenêtre est postérieure à celle du carnet compagnon — observé : 756 jours, du 2023-06-05 au 2026-06-09 — et à celle du checkpoint régénéré par le trainer Cloud — **inférée** : une sonde qui rejoue sa demande lit 756 barres, du 2023-06-05 au 2026-06-09, et les bornes de normalisation du checkpoint en sont les extrêmes (écart nul à quatre décimales), mais le run du trainer lui-même n'a pas été observé (voir « Borne temporelle de l'apprentissage »).

**Classe d'actifs :** actions US via ETF (SPY)
**Cloud project ID :** aucun dans `config.json` (le backtest de ce README a tourné dans le projet Cloud `CoursIA-DL-LSTM-36433`, créé pour l'occasion)

## Le dernier prix est un adversaire difficile

Pour prévoir la prochaine clôture de SPY, commencez par recopier celle d’aujourd’hui. Cette règle de persistance ne demande aucun entraînement. Sur les dates de test du [carnet du projet](quantbook.ipynb), elle se trompe en moyenne de 3,63 dollars. Le réseau LSTM de ce carnet se trompe de 9,94 dollars. Sa simulation de portefeuille affiche pourtant un Sharpe de 1,691. Comment ces résultats peuvent-ils coexister ?

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Regardez [la courbe des prix](lstm_results.png) en gardant la persistance sous les yeux. Retrouvez ensuite [les erreurs sur les mêmes dates](#le-carnet-de-recherche-du-projet--un-lstm-bidirectionnel) et [les jours où la prévision déclenche un ordre](#mesures--quand-une-erreur-change-la-position). Pour lancer LEAN, vérifiez d’abord [le format attendu de la clé du modèle](#exécution).

## L'algorithme LEAN et le modèle du carnet compagnon

`main.py` charge dans l'Object Store la clé `lstm_spy_model`, au format écrit par [QC-Py-Research-02-LSTM-Python](../../Python/research/QC-Py-Research-02-LSTM-Python.ipynb) : un dictionnaire `torch.save` contenant `model_state_dict`, `hidden_size`, `num_layers`, `seq_length`, `scaler_min` et `scaler_max`. Le réseau est **unidirectionnel** — `nn.LSTM(input_size=1, hidden_size=50, num_layers=2, batch_first=True, dropout=0.2)` puis une couche linéaire `fc` (50 → 1) —, exactement la classe que définit le carnet. Les clés du `state_dict` sont donc `lstm.*` et `fc.*` ; un réseau bidirectionnel ou muni de `fc1`/`fc2` est refusé au chargement.

À chaque barre journalière, l'algorithme ajoute la clôture à sa fenêtre, la borne à `seq_length` cours (soixante pour le modèle en Object Store) et attend la fin de l'échauffement avant de prévoir. La fenêtre est normalisée avec les bornes `scaler_min` / `scaler_max` enregistrées dans le checkpoint — celles de l'apprentissage du carnet, pas celles du backtest —, passée au réseau, puis dénormalisée en prix. Le rendement prévu qui en découle déclenche l'achat au-delà de +1 %, la liquidation sous −1 %, et la position est conservée entre les deux.

| Paramètre | Valeur |
|--------|-------|
| Modèle | LSTM unidirectionnel (PyTorch), deux couches de 50 unités, puis `fc` (50 → 1) |
| Fenêtre | `seq_length` lue dans le checkpoint — 60 pour le modèle en Object Store |
| Rééquilibrage | Quotidien (une décision à chaque barre journalière) |
| Seuils | achat au-dessus de +1 % de hausse prévue, liquidation sous −1 % |
| Clé Object Store lue | `lstm_spy_model` |
| Échauffement | `seq_length` clôtures accumulées sans négocier |
| Période et capital | 2026-06-10 → 2027-01-01, 100 000 dollars sur marge |

Les bornes de normalisation et la longueur de séquence viennent du checkpoint : un modèle ré-entraîné sur une autre fenêtre se substitue sans modifier `main.py`, tant que le format du dictionnaire reste celui du carnet.

**Modèle absent ou illisible.** `LoadModel` lève une `RuntimeError` — et l'algorithme s'arrête — quand la clé manque dans l'Object Store, quand la lecture est nulle, quand `torch.load` échoue, quand une clé du checkpoint manque ou quand le `state_dict` ne correspond pas à la classe attendue. Le message nomme la clé et le carnet à ré-exécuter (`Re-executer QC-Py-Research-02-LSTM-Python.ipynb pour le regenerer.`). Aucun réseau neuf n'est construit pour trader à la place.

## Contrôle joint : même fenêtre, même prévision

`check_prediction_parity.py` fait tourner côte à côte le carnet et l'algorithme, sans QuantConnect :

- un checkpoint au format du carnet (mêmes clés, bornes écrites en `float` Python) est écrit dans un faux Object Store ; `LoadModel` le charge et donne des clés `state_dict` identiques (`lstm.*`, `fc.*`), `seq_length` 60 ;
- une même fenêtre de soixante clôtures passe des deux côtés : l'entrée normalisée est identique et les deux prévisions coïncident au chiffre près (`-0.0650420263` → 88,27 dollars sur la série synthétique de graine 20270101) ;
- **chargement sûr** : `main.py` charge avec `torch.load(..., weights_only=True)`, un mode qui ne matérialise que des tenseurs et des nombres Python ordinaires, jamais un objet arbitraire. Le carnet compagnon écrit désormais les bornes en `float` (`float(scaler.data_min_[0])`, `float(scaler.data_max_[0])`) : c'est la condition de ce mode. Le contrôle négatif le montre — un checkpoint qui porterait des scalaires NumPy, l'ancien format, est **refusé** par `weights_only=True`. **Réserve de plateforme (2027-01-01)** : la revue de sécurité de QuantConnect Cloud refuse le motif `torch.load(..., weights_only=False)` sur des octets de l'Object Store, et a mis en commentaire, avec un avertissement de suspension, un algorithme de sonde qui l'employait ; le mode sûr remplace ce motif dans le carnet comme ici. Le rechargement du checkpoint par le carnet lui-même reste à rejouer sur le Cloud (voir « Exécution ») : tant qu'il n'est pas rejoué, la clé `lstm_spy_model` porte encore l'ancien format.
- clé absente, octets corrompus et ancien réseau bidirectionnel sont tous refusés avec le message explicite — la fin du contrôle affiche chaque `RuntimeError` et sort en code 0.

## Le carnet de recherche du projet — un LSTM bidirectionnel

Le carnet local [quantbook.ipynb](quantbook.ipynb) est une **expérience distincte** : un LSTM bidirectionnel sur 2015 → 2026-01-01, qui enregistre son modèle sous `lstm_spy_research_validation_model` pour ne pas écraser l'artefact que consomme `main.py`. Les chiffres qui suivent décrivent ce carnet-là, pas le modèle chargé par l'algorithme.

Stratégie LSTM de deep learning sous **PyTorch**. Prédit le **prix normalisé** de SPY à J+1 à partir d'une séquence de 20 prix normalisés (min-max scaling ajusté sur le train uniquement) ; la prédiction est dénormalisée en prix, puis convertie en rendement prédit pour la décision d'achat/liquidation.

### Objectif — Prévoir la clôture suivante

À la clôture, le réseau dispose des vingt derniers prix. Deux couches LSTM bidirectionnelles de cinquante unités parcourent cette séquence dans les deux sens. Le parcours à rebours commence au dernier cours déjà connu. Le prix de la séance suivante reste à l’extérieur de la fenêtre.

Le carnet réserve trois blocs de **dates cibles**. Les premiers jours d’un nouveau bloc peuvent prendre appui sur les vingt cours qui précèdent sa frontière. Ces prix sont alors connus. Les minimum et maximum qui servent à normaliser toutes les séquences restent ceux de l’apprentissage, soit 153,78 et 448,37 dollars. Un cours ultérieur supérieur à 448,37 donne donc une valeur normalisée supérieure à un.

| Rôle | Première cible | Dernière cible | Exemples |
|---|---|---|---:|
| Apprentissage | 2 février 2015 | 9 septembre 2022 | 1 916 |
| Validation | 12 septembre 2022 | 16 octobre 2023 | 276 |
| Test final | 17 octobre 2023 | 31 décembre 2025 | 554 |

La [figure enregistrée](lstm_results.png) juxtapose les pertes d’apprentissage et de validation sur cinquante époques et les cent premières prévisions de test. L’allure des trois courbes de prix est proche. Pour trancher, mesurez l’erreur sur toutes les dates cibles, en dollars après inversion de la normalisation.

| Prévision | Erreur absolue moyenne | Erreur quadratique moyenne | Biais signé |
|---|---:|---:|---:|
| LSTM | 9,94 $ | 161,6411 $² | −8,7390 $ |
| Dernière clôture connue | 3,63 $ | 29,7187 $² | −0,4623 $ |

Le réseau sous-estime le prix en moyenne. Il prévoit correctement la direction dans 44,2 % des cas. Annoncer systématiquement une hausse donne 58,5 % sur ces mêmes dates.

### Mesures — Quand une erreur change la position

Le portefeuille commence en liquidités. Une prévision de hausse supérieure à 1 % le fait acheter. Une prévision de baisse supérieure à 1 % en valeur absolue lui fait vendre ses parts. Entre les deux seuils, il conserve sa position. Ainsi, prévoir 100,60 dollars pour demain quand SPY clôture à 100 laisse le portefeuille investi s’il l’était déjà, en liquidités sinon.

Le carnet déduit cinq points de base par unité échangée, liquidation finale comprise. Il en compte quatre sur le test. Le portefeuille est investi 32,1 % du temps. Le Sharpe à taux nul atteint 1,691, le rendement annualisé 16,9 % et le recul maximal 5,4 %. Conserver SPY avec frais d’entrée et de sortie donne 24,1 % de rendement annualisé.

La prévision est évaluée tous les jours. Le portefeuille, lui, ne supporte les variations de SPY que lorsqu’il est investi. Quelques franchissements de seuil peuvent ainsi déterminer une grande partie de son parcours. Avec une seule séparation temporelle et la graine 42, le verdict reste **`INCONCLUSIVE`**.

<details>
<summary>Reprendre les trois exercices du carnet</summary>

1. Construisez les ensembles de dates cibles et vérifiez les deux frontières en tenant compte des vingt prix nécessaires à la première prévision.
2. Sur chaque date du test, soustrayez les deux pertes quadratiques et rapprochez la différence moyenne des biais signés.
3. Recalculez la performance à zéro, cinq et dix points de base par unité échangée. Gardez les mêmes prévisions et les mêmes positions, y compris la liquidation finale.

</details>

## Backtest relancé sur QuantConnect

Le backtest tourne sur le projet Cloud `CoursIA-DL-LSTM-36433` (id 42041292), du 10 juin 2026 au 1er janvier 2027, soit après les historiques des deux apprentissages : le carnet compagnon charge jusqu'au 2026-06-09 (observé), le carnet du projet jusqu'au 2026-01-01, et le checkpoint régénéré par le trainer Cloud jusqu'au 2026-06-09 lui aussi — fenêtre **inférée** : la sonde lit cette fenêtre dans son propre rejeu de la demande du trainer, et l'égalité des bornes du checkpoint avec les extrêmes de cette fenêtre est l'indice du rapprochement ; le run du trainer lui-même n'a pas été observé (voir « Borne temporelle de l'apprentissage »). Le modèle `lstm_spy_model` a été régénéré le 1er janvier 2027 par un algorithme d'entraînement jetable — projet Cloud `CoursIA-DL-LSTM-trainer-36433` (id 42041334) — qui rejoue la procédure du carnet compagnon : historique quotidien de 756 barres, normalisation min-max sur toute la série, séquences de 60, 100 époques en Adam à 0,001, perte MSE, lots de 32, graine 42 fixée pour la reproductibilité, puis écriture du checkpoint sous `lstm_spy_model`. La clé contenait auparavant un ancien modèle bidirectionnel : le premier backtest s'était arrêté à l'initialisation sur le message explicite de `LoadModel` (`Missing key(s) in state_dict: "fc.weight", "fc.bias". Unexpected key(s): "fc1.weight"…`), ce qui démontre le comportement attendu sans modèle compatible.

| Mesure | Valeur |
|---|---:|
| Séances négociées | 142 |
| Ordres | 8 |
| Sharpe | 0,707 |
| Rendement annualisé | 14,001 % |
| Recul maximal | 3,900 % |
| Profit net | 7,626 % (7 625,97 $) |
| Ratio de Sharpe probabiliste | 36,947 % |
| Sortino | 0,354 |
| Frais | −8,00 $ |
| Équité finale | 107 625,97 $ |

La fenêtre de backtest est courte (142 séances) et aucune comparaison à un achat-conservation de SPY n'est reportée ici. Le [relevé historique](../../../../docs/qc/qc-strategies-status.md) cite un Sharpe de 0,525 et un recul de 32,5 % sur 2 766 jours ; ces chiffres antérieurs ne se rattachent ni à cette fenêtre ni au modèle régénéré.

**Borne temporelle de l'apprentissage.** **Ce qui est observé** : (1) les sorties committées du carnet compagnon `QC-Py-Research-02-LSTM-Python.ipynb` (cellule `cell-982cac5d`, `execution_count` 3) affichent `Donnees chargees: 756 jours` puis `Periode: 2023-06-05 a 2026-06-09` ; (2) une sonde Cloud rejoue la demande du trainer — `self.History(symbol, 756, Resolution.Daily)` dans `Initialize`, départ au 2026-06-10 — et lit **756 barres, du 2023-06-05 au 2026-06-09** (projet `CoursIA-DL-LSTM-sonde-36433`, id 42057234 ; backtest `fe94c534f131c592066b8439cb728e32`, terminé le 2027-01-01 à 17:48 UTC) : la dernière barre d'apprentissage est **la veille du premier jour négocié**, et la fenêtre testée de 142 séances n'entre pas dans l'apprentissage ; (3) le checkpoint `lstm_spy_model` porte `scaler_min = 394,7747` et `scaler_max = 753,2868` : ces deux bornes **coïncident** avec les extrêmes des clôtures de la fenêtre rejouée (écart nul à quatre décimales), sans que cela suffise à établir que le checkpoint a été écrit sur cette fenêtre — le run du trainer n'ayant pas été observé. **Ce qui est inféré** : le run du trainer qui a écrit le checkpoint (2027-01-01, 09:58 UTC) a résolu la même demande aux mêmes barres — même code, même date de départ ; l'égalité des bornes en est l'indice, pas une preuve séance par séance. **Ce qui n'est pas établi** : le journal `Debug` du trainer (`history rows=… from … to …`) n'a jamais été lu ; la sonde a été désactivée ensuite par la revue de sécurité de QuantConnect (motif : `torch.load(..., weights_only=False)` sur des octets de l'Object Store — voir « Contrôle joint ») et ne se rejoue pas telle quelle.

## Fichiers

- `main.py` — stratégie (algorithme LEAN, LSTM PyTorch unidirectionnel chargé depuis l'Object Store, SPY en barres journalières)
- `check_prediction_parity.py` — contrôle joint carnet / algorithme : même fenêtre de soixante clôtures, même prévision ; refus d'un modèle absent, corrompu ou incompatible
- `quantbook.ipynb` — carnet de recherche local (LSTM bidirectionnel, 2015 → 2026-01-01, clé `lstm_spy_research_validation_model`) ; ne fournit pas le modèle de `main.py`
- `config.json` — configuration du projet (identifiant Cloud vide)
- `lstm_results.png` — pertes d'apprentissage et de validation, cent premières prévisions de test (carnet du projet)
- `ARCHIVE.md` — état antérieur aux sorties actuelles du carnet

[quantbook.ipynb](quantbook.ipynb) contient l’apprentissage PyTorch, l’évaluation et la sauvegarde du modèle de recherche. [main.py](main.py) charge le modèle du carnet compagnon et traite les barres journalières. La [configuration](config.json) laisse l’identifiant Cloud vide. [L’archive](ARCHIVE.md) décrit un état antérieur aux sorties actuelles du carnet.

## Exécution

**Lean CLI :** `lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/DL-LSTM"`
**QC Cloud :** copier `main.py` dans un projet Cloud et lancer le backtest.

**Le format de la clé `lstm_spy_model`.** Le carnet compagnon [QC-Py-Research-02-LSTM-Python](../../Python/research/QC-Py-Research-02-LSTM-Python.ipynb) écrit dans l'Object Store un dictionnaire `{'model_state_dict', 'hidden_size', 'num_layers', 'seq_length', 'scaler_min', 'scaler_max'}` produit par `torch.save`. `main.py` attend exactement ce format et cette architecture unidirectionnelle. Le carnet local du projet écrit, lui, sous une autre clé (`lstm_spy_research_validation_model`) un réseau bidirectionnel : il ne peut pas alimenter l'algorithme, et un tel réseau déposé sous `lstm_spy_model` fait échouer le chargement avec un message explicite. Pour un essai isolé, utilisez une copie du programme et une clé distincte, et conservez le modèle de recherche et ses métadonnées.

Avec [LEAN et les données journalières](../../GETTING-STARTED.md), lancez depuis la racine du dépôt la commande suivante.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/DL-LSTM"
```

Le programme couvre 2026-06-10 → 2027-01-01 avec 100 000 dollars au départ. Sans modèle lisible, l'algorithme s'arrête à l'initialisation. Sinon il remplit sa fenêtre pendant l'échauffement et attend soixante clôtures avant la première décision.

[Retrouver les projets](../README.md) · [Passer du prix au rendement](../ML-DeepLearning/README.md) · [Passer du rendement à son signe](../LSTM-Forecasting/README.md)
