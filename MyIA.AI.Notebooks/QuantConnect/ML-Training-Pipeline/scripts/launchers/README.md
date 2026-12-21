# Lanceurs d’entraînement — quelle expérience vient de démarrer ?

[↑ Apprentissage sur les marchés](../../README.md) · [Programme LSTM](../train_lstm.py) · [Programme Transformer](../train_transformer.py) · [Supervision des ressources](../../../../../scripts/ci/run_guarded.py)

Le journal annonce que l’essai court s’est terminé. Entre cet essai et le calcul que vous voulez reproduire, presque tout peut encore changer. Les cours simulés céderont la place à ceux de SPY, les fenêtres disponibles dépendront des indicateurs demandés et le système devra réserver assez de mémoire pour le modèle complet.

Commencez par une vérification qui ne demande aucun entraînement. Combien de séquences peut-on tirer de 500 observations si l’on enrichit la description de chaque journée ? La réponse explique pourquoi deux lancements portant sur les mêmes dates peuvent présenter au réseau des échantillons de tailles différentes.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Pour compter les séquences sans GPU, commencez par [l’expérience sur les entrées](#de-la-ligne-de-prix-à-la-séquence). Pour reproduire une configuration, relevez [ses paramètres](#choisir-une-configuration) et [ses prérequis](#avant-un-essai). Sur la machine partagée `ai-01`, tout entraînement doit passer par le [lanceur commun](#superviser-un-calcul), y compris depuis un autre clone. Vérifiez le chemin réellement emprunté avant de lancer un essai.

## De la ligne de prix à la séquence

Depuis `ML-Training-Pipeline/scripts/`, avec Python, NumPy et pandas, comparez les variables usuelles aux variables avancées. Les [cours synthétiques](../data_utils.py) sont identiques dans les deux cas. On impose une fenêtre de 30 pas pour isoler l’effet du choix des indicateurs.

```python
from data_utils import generate_synthetic_data
from features import FeatureEngineer
from sequence_utils import build_sequences

donnees = generate_synthetic_data(500)
groupes = FeatureEngineer.ALL_INDICATORS
for choix in (groupes[:9], groupes):
    table = FeatureEngineer(lookback=20, indicators=choix).transform(donnees)
    X, y, noms = build_sequences(table, seq_len=30)
    print(len(choix), len(noms), X.shape)
```

Avec ces données et la liste actuelle des [indicateurs](../features.py), les neuf premiers groupes fournissent 18 variables et 410 séquences. Avec les 17 groupes, on observe 37 variables et 270 séquences. Certaines statistiques ont besoin de davantage de passé. Les premières lignes où elles sont indéfinies disparaissent avant la [construction des fenêtres](../sequence_utils.py). Le groupe qui calcule les rendements à quatre horizons produit à lui seul quatre colonnes.

Pour lire la forme `(270, 30, 37)`, prenez une séquence parmi 270, puis une journée parmi 30 et enfin une variable parmi 37. La cible est séparée. Le libellé historique `advanced (19)` dans `run_metadata.json` ne donne donc pas la dimension du tenseur. Retrouvez-la dans les lignes `Features` et `Sequences` du journal.

## Choisir une configuration

Les trois configurations complètes demandent SPY du 1er janvier 2015 au 31 décembre 2024, `--seq-len 30`, `--lookback 20` et `--advanced`. Les noms de fichiers conservent les numéros des expériences.

| Configuration | PowerShell | Bash | Ce qu'on y apprend |
|---|---|---|---|
| LSTM 5 | [Script Windows](launch_ai01_lstm_run5.ps1) | [Script Bash](launch_ai01_lstm_run5.sh) | Suivre quatre couches récurrentes de largeur 384 sur 100 époques, par lots de 64. |
| LSTM 7 | [Script Windows](launch_ai01_lstm_run7_h512.ps1) | [Script Bash](launch_ai01_lstm_run7_h512.sh) | La largeur passe à 512 et la durée prévue à 150 époques. Les quatre couches et les lots de 64 restent communs. |
| Transformer 6 | [Script Windows](launch_ai01_transformer_run6.ps1) | [Script Bash](launch_ai01_transformer_run6.sh) | Étudier huit couches à huit têtes, dimension 384 et couche interne de taille 1 536, sur 200 époques par lots de 32. |

Les estimations d’origine sur RTX 4090 étaient de 30 à 50 minutes pour le premier LSTM, 5 à 10 pour le second et 60 à 90 pour le Transformer. Elles ne constituent pas une mesure comparative. Le second LSTM change simultanément la largeur et le nombre d’époques. Avant d’attribuer un écart de durée au modèle, relevez le nombre de séquences, le matériel réellement utilisé et le temps par époque.

Les quatre essais successifs de robustesse des réseaux de graphes multi-échelles relèvent des scripts voisins [PowerShell](../run_m7_overnight_sweep.ps1) et [Bash](../run_m7_overnight_sweep.sh). Ils forment une campagne distincte.

## Avant un essai

Les lanceurs visent l’environnement Conda `coursia-ml-training` avec PyTorch, pandas et NumPy. Le superviseur Python requiert `psutil`. Les variables `CUDA_VISIBLE_DEVICES=2` et `PYTHONUNBUFFERED=1` sélectionnent le périphérique prévu sur la machine d’origine et facilitent la lecture immédiate du journal. Vérifiez la visibilité du GPU et la mémoire libre avec `nvidia-smi -i 2` sur cet hôte. Si CUDA est indisponible, les programmes Python peuvent choisir le processeur.

| Point à contrôler | PowerShell sous Windows | Bash sous Linux ou macOS |
|---|---|---|
| Interpréteur | Le chemin de Python est inscrit dans les scripts. Activer un environnement différent ne le remplace pas. | Avec Bash 4 ou ultérieur, `CONDA_PREFIX` est prioritaire. Sinon, le script cherche l’environnement dans `conda env list`. |
| Répertoire des cours | `QuantConnect/datasets/yfinance/` | `QuantConnect/ML-Training-Pipeline/datasets/yfinance/` |
| Import de `FeatureEngineer` | Les chemins sont insérés dans le code Python du contrôle. | Les délimiteurs protégés du bloc `<<'PY'` laissent `${ROOT_DIR}` et `${SHARED_DIR}` littéraux. L’import peut échouer si le répertoire des scripts est absent du chemin Python. |
| Démarrage complet | Les trois scripts délèguent à [launch_capped.ps1](launch_capped.ps1). | Les trois scripts de modèles utilisent directement `nohup`. Ils ne prennent pas le verrou du [lanceur commun Bash](launch_capped.sh). |

Le [lecteur de cours](../data_utils.py) réunit les fichiers `SPY_*.csv` du répertoire désigné, trie les dates et conserve la première observation de chaque date dupliquée. Contrôlez les chevauchements avant l’essai. La présence d’un fichier suffit au contrôle initial, même si sa période ne couvre pas l’expérience.

### Ce que fait vraiment l’essai court

Avec `-DryRun` ou `--dry-run`, les lanceurs de modèles contrôlent encore les chemins, les imports et la présence du CSV SPY. Ils appellent ensuite le programme Python avec le seul argument `--dry-run`. Le programme utilise 500 observations synthétiques, entraîne pendant deux époques et [écrit un point de reprise](../checkpoint_utils.py). Les paramètres complets du lanceur et `--advanced` ne sont pas transmis.

Cet embranchement précède la supervision commune. Sur `ai-01`, confiez directement le programme Python au lanceur commun, même pour l’essai court. Pour vérifier uniquement la syntaxe Bash sans calcul, la boucle suivante examine les scripts depuis ce répertoire.

```bash
for f in ./*.sh ../run_m7_overnight_sweep.sh; do
    bash -n "$f" || exit 1
done
```

## Approfondissements — Master

### Superviser un calcul

Le [superviseur](../../../../../scripts/ci/run_guarded.py) surveille la mémoire du processus et de ses descendants, conserve une réserve de 4 Gio de mémoire disponible et prend un verrou exclusif. L’exclusion vaut pour les commandes partageant **le même fichier de verrou**. Des chemins propres à des comptes ou à des sessions distincts peuvent désigner des verrous différents. Vérifiez le chemin convenu sur l’hôte. Le plafond de mémoire système ne réserve aucune mémoire vidéo.

**Sous Windows**, le lancement complet depuis ce dossier se fait par exemple avec `.\launch_ai01_lstm_run5.ps1`. Le superviseur détaché place le processus et ses enfants dans un *Job Object*. La mémoire engagée est plafonnée à 48 Gio. Au-delà, les allocations échouent. La fermeture du dernier descripteur du groupe entraîne l’arrêt des processus associés.

Le script transmet un seuil d’admission de 90 % à la garde, désactivée par défaut si le superviseur est appelé seul. La garde vérifie la charge actuelle et la charge projetée en ajoutant la totalité du plafond du travail. Sur une machine dont la limite d’engagement est de 399,8 Gio, les 48 Gio représentent environ 12 points. Une charge de 79 % peut donc déjà provoquer un refus. Une mesure illisible ou une projection sans plafond empêche également ce démarrage dans la configuration prévue.

Pour passer un essai court sous cette même garde, depuis ce répertoire et avec l’environnement voulu activé, regroupez les journaux et le point de reprise dans un dossier neuf.

```powershell
$python = (Get-Command python.exe).Source
$sortie = Join-Path $PWD ("essai-" + (Get-Date -Format yyyyMMdd_HHmmss))
$parametres = @{
    FilePath     = $python
    PythonExe    = $python
    ArgumentList = @("..\train_lstm.py", "--dry-run", "--checkpoint-dir", "$sortie\checkpoints")
    LogPath      = "$sortie\train.log"
    ErrPath      = "$sortie\train.err"
    PidPath      = "$sortie\PID.txt"
}
.\launch_capped.ps1 @parametres -Wait
```

**Sous Linux ou macOS**, le lanceur commun reste au premier plan et transmet le code de sortie. Voici un contrôle du journal et de l’identifiant du processus sans entraîner de réseau.

```bash
sortie=$(mktemp -d)
bash launch_capped.sh --log-path "$sortie/train.log" \
    --err-path "$sortie/train.err" --pid-path "$sortie/PID.txt" \
    -- python3 -c 'import os; print(os.getpid())'
cat "$sortie/PID.txt" "$sortie/train.log"
```

Pour une expérience, vérifiez que le lanceur utilise un chemin de verrou commun à tous les calculs concernés. Sous Bash, le paramètre `--lock-path` peut le préciser. La commande après `--` doit être le programme d’entraînement lui-même avec ses arguments. Un script qui le détache et se termine ferait perdre la supervision. Le contrôle de la mémoire résidente cumulée a lieu par sondage toutes les cinq secondes par défaut. Il peut manquer un pic bref. Le contrôle de la charge d’engagement Windows ne s’applique pas ici. Un arrêt brutal du superviseur peut laisser survivre le processus enfant.

### Relire ou interrompre une expérience

Pour les configurations complètes, ouvrez le dossier horodaté sous `ML-Training-Pipeline/outputs/`. Commencez par `run_metadata.json` pour retrouver la révision et les paramètres annoncés. Lisez `train.log` pour les dimensions réellement obtenues et `train.err` pour les diagnostics. Le modèle et ses mesures se trouvent séparément dans `checkpoints/lstm/` ou `checkpoints/transformer/`, sous un répertoire horodaté contenant `model.pt` et `metadata.json`.

Dans le dossier de sortie Windows, `Get-Content .\train.log -Wait` suit la progression. `PID.txt` désigne le calcul, `PID.txt.supervisor.txt` le superviseur. Vérifiez leur identité avec `Get-Process -Id (Get-Content .\PID.txt.supervisor.txt)` avant un arrêt volontaire du superviseur. Son journal propre permet aussi de distinguer un refus d’admission d’un échec Python.

Sous Bash, depuis le dossier des journaux, utilisez `tail -f train.log` et `ps -p "$(cat PID.txt)"`. Avant d’interrompre le travail, vérifiez l’identité de la commande et son heure de lancement. Un fichier PID peut survivre à la fin du processus. Après l’arrêt, contrôlez le bilan du superviseur et la disparition des enfants.
