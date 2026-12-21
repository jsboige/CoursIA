# Tester un narrateur hors ligne — À quoi correspond une voix neutre ?

[↑ Applications audio](../../../README.md) · [Mesures de la voix](../../mesures/zonos3/README.md)

Le lecteur demande une voix neutre. Quel nombre envoyer au moteur ? Pour le degré d’éveil, le réglage central vaut 4. Pour la clarté, il vaut 2. Pour certains réglages de débit, il vaut 0. Un test qui inventerait une même origine pour tous les réglages pourrait réussir tout en laissant la voix changer à l’insu du lecteur.

Les fichiers de ce dossier fixent deux observations que les tests peuvent relire sans réseau. L’une décrit les commandes proposées par un service de synthèse vocale. L’autre garde les transcriptions de lectures dont il faut retrouver les omissions.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour explorer un réglage**, partez du curseur d’éveil et suivez sa traduction jusqu’à la valeur envoyée.
- **Pour étudier la fidélité**, comparez les transcriptions d’un même passage avant et après découpage.
- **Pour tester une évolution**, rejouez les deux suites hors ligne et conservez les captures qui fondent la comparaison.

## Parcours principal — Découverte

| Étape | Source | Ce qu'on y apprend |
|---|---|---|
| Lire les commandes | [Capture des contrôles ZONOS3](zonos3_controls_studio_mect60k_x10.json) | Retrouver la plage du curseur, la zone recommandée et la direction commandée. |
| Traduire une intention | [Tests du narrateur](../test_zonos3_narrator.py) | Prédire la valeur transmise pour une demande neutre puis pour une demande plus énergique. |
| Localiser un manque | [Relevé de narration longue](a0c_controls.json) | Aligner plusieurs transcriptions sur le texte de référence de *Boule de Suif*. |
| Vérifier le vote | [Tests des omissions](../test_p7_omission_control.py) | Distinguer une substitution isolée de la disparition d’un passage entier. |

### Du curseur à la voix

Dans `ui.controls`, cherchez le contrôle `arousal`. L’interface publie une plage de −6 à 6 (`range`) et une zone recommandée de −4 à 4 (`safe`). La correspondance `map` indique comment le déplacement agit sur `mood.arousal`. Le point neutre, lui, se lit dans `sets.mood.calibration.default`.

Pour une demande de +0,5 sur cet axe, le [module de réglage](../../zonos3_steering.py) ajoute au point neutre la moitié de la borne positive de `safe`. On obtient `4 + 0,5 × 4 = 6`. La même demande sur un autre axe appelle une nouvelle lecture de sa plage et de sa calibration. Seul le groupe `mood` publie une calibration dans cette capture. Pour les groupes sans calibration, le module retient 0 comme origine. Il signale les directions indisponibles pour éviter de les envoyer au moteur.

## Approfondissements — Reconnaître un passage disparu

Le relevé `a0c_controls.json` associe à chaque lecture les transcriptions `tiny`, `large-v3` et `large-v3-turbo`. Le [contrôle de fidélité](../../p7_verify.py) aligne chaque transcription avec la référence puis cherche les passages manquants confirmés par au moins deux transcripteurs. Le test fixe les résultats suivants.

| Lecture | Sans découpage | Avec découpage |
|---|---:|---:|
| CosyVoice3 | 2 passages | 2 passages |
| Zonos | 5 passages | 0 passage |

Dans la lecture Zonos sans découpage, les cinq passages couvrent 248 mots de la référence. Dans la lecture découpée, une ancienne détection par groupes de trois mots signalait onze passages. Une substitution suffit à rompre plusieurs groupes voisins. L’alignement retrouve ici zéro omission confirmée. Pour l’écoute, conservez donc le texte, les hypothèses et la méthode qui a produit le décompte.

## Installation — Rejouer les tests

Depuis ce dossier, le contrôle suivant utilise uniquement Python. Il permet de reconnaître la capture et de repérer une modification de sa structure.

```python
import json
from pathlib import Path

path = Path("zonos3_controls_studio_mect60k_x10.json")
data = json.loads(path.read_text(encoding="utf-8"))
print(len(data["directions"]), len(data["sets"]), len(data["ui"]["controls"]))
print([k for k, v in data["sets"].items() if v.get("calibration")])
assert all("vector" not in d for d in data["directions"].values())
```

On retrouve 65 directions, 14 groupes, 25 contrôles et la seule calibration `mood`. Dans l’environnement Python de la série audio, lancez ensuite les tests depuis `v4`. Les requêtes du narrateur y sont simulées.

```bash
cd ../..
python -m pytest -q tests/test_zonos3_narrator.py tests/test_p7_omission_control.py
```

## Pour aller plus loin — Recherche

Lors d’une évolution du service, comparez les correspondances et les fenêtres axe par axe. Le test `test_axis_mapping_uses_the_windows_the_studio_publishes` relie les réglages du code à ceux de la capture. Pour examiner une nouvelle version, interrogez `GET /v2/controls` sur le service autorisé, retirez `vector` de chaque direction et écrivez un nouveau fichier identifié par sa version. Gardez l’ancien pour rejouer l’écart.

La capture conserve le type, la norme, le groupe et l’espace de chaque direction. Ces champs permettent de tester le dialogue avec le service. Les vecteurs de dimension 192 ont été retirés. Il faut donc revenir au moteur et au son pour vérifier l’effet audible d’un réglage.

## Ressources — Tous niveaux

- La capture `studio_mect60k_x10` date du 27 novembre 2026 à 17 h 34 min 44 s UTC. Le code correspond à la révision `a50e14117d99181ba7f28047b451ba03ba1a09a9` et les poids à `2921b8821772b0bd10a04456863d21abf9d2f283`. L’empreinte SHA-256 du fichier de 38 969 octets est `4191632b182d5188656f4824a3412cb460dc2d96a2585296a09bffaaff813ad8`.
- Le [protocole de reprise](../../prosody_lab/a0c_rerun/README.md) propose une expérience en quatre mots pour comprendre les seuils du vote.
