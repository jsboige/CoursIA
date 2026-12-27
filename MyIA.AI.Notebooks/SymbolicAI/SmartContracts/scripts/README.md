# SmartContracts — quel environnement exécute le carnet ?

[↑ Contrats intelligents](../README.md) · [SC-01 · Vérifier les outils](../00-Foundations/SC-01-Setup-Foundry-Python.ipynb) · [Essayer le compteur](../mon-premier-projet/README.md)

`forge --version` fonctionne dans le terminal. Le carnet, lui, ne trouve pas `forge`. Avant de relancer une installation, demandez au noyau quel interpréteur l’exécute et où il cherche ses programmes. Sous Windows, Jupyter peut afficher le carnet dans une application Windows et exécuter son code dans Ubuntu via WSL.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Commencez par [interroger le noyau](#interroger-le-noyau). S’il manque un outil, repérez [le parcours adapté à votre système](#choisir-un-parcours). Si le noyau ne démarre pas, [suivez le fichier de connexion](#suivre-le-fichier-de-connexion-sous-windows) depuis le serveur Jupyter.

## Interroger le noyau

Dans une cellule Python du carnet, relevez les chemins.

```python
import shutil
import sys

print(sys.executable)
for outil in ("forge", "cast", "anvil"):
    print(outil, shutil.which(outil))
```

`None` indique que le noyau ne trouve pas cet exécutable. Dans le terminal Bash où vous avez installé Foundry, comparez avec `command -v forge`, `command -v cast` et `command -v anvil`. Le premier outil compile et teste les contrats, le deuxième permet d’interroger un nœud et le troisième lance un nœud local.

Pour aller plus loin, placez-vous dans le dossier **`SmartContracts`**, parent de cette page, et lancez `python setup_env.py --check`. Le [diagnostic Python](../setup_env.py) examine les paquets, les compilateurs connus de `solcx` et les outils visibles de cet interpréteur. Il essaie aussi de joindre un nœud local sur le port 8545. Un nœud arrêté est compatible avec l’exécution des tests unitaires du compteur. Le même script lance aussi l’installation avec `--setup`, puis démarre ou arrête un nœud local avec `--start-anvil` et `--stop-anvil`.

Si Jupyter tourne dans Ubuntu et que le noyau ne trouve pas `forge`, lancez `source ~/.bashrc` dans ce terminal avant de démarrer le serveur.

## Choisir un parcours

Les commandes ci-dessous partent de `SmartContracts`. Les scripts d’installation téléchargent des programmes, peuvent demander des droits d’administration et créent ou mettent à jour `~/.smartcontracts-venv`. Lisez le script choisi avant de le lancer. Les deux parcours WSL partagent le même environnement et le même fichier de lancement.

| Situation | Point d’entrée | Ce qu'on y apprend |
|---|---|---|
| macOS ou Linux avec `apt` | `bash scripts/setup.sh` avec le [script principal](setup.sh) | L’installation prépare Foundry, les [paquets Python](../requirements.txt), le compilateur 0.8.28 via `solcx` et les bibliothèques de `foundry-lib`. Elle enregistre le noyau `smartcontracts`. |
| Windows avec Ubuntu sous WSL | Depuis le dossier du cours dans Ubuntu, `bash scripts/setup.sh` | La même installation crée un lanceur Linux et tente d’enregistrer le noyau côté Windows si elle trouve le répertoire de configuration. |
| Installation WSL en deux temps | Dans Ubuntu, `bash scripts/setup_wsl_smartcontracts.sh`, puis sous PowerShell, `.\scripts\setup_wsl_kernel.ps1` | La [variante Ubuntu](setup_wsl_smartcontracts.sh) installe sa propre liste de paquets et écrit le lanceur. Le [script PowerShell](setup_wsl_kernel.ps1) enregistre le noyau `smartcontracts-wsl` dans Windows. |

Depuis PowerShell, l’installation complète se lance aussi avec `wsl -d Ubuntu -- bash /mnt/d/.../SmartContracts/scripts/setup.sh`, en remplaçant le début du chemin par celui de votre copie.

Après l’installation, redémarrez VS Code pour qu’il détecte le noyau. Sélectionnez `Python (SmartContracts + Foundry)`, ou `Python (SmartContracts WSL + Foundry)` pour le parcours en deux temps, et répétez la cellule de diagnostic. Examinez aussi les lignes d’import signalées en échec. Certains contrôles laissent le script se terminer malgré un paquet manquant.

Les carnets [07](../02-Solidity-Advanced/SC-07-Token-Standards-Python.ipynb) et [10](../02-Solidity-Advanced/SC-10-Account-Abstraction-Python.ipynb) importent des bibliothèques Solidity. Le script principal `setup.sh` installe forge-std, OpenZeppelin et account-abstraction dans `foundry-lib/lib/`, ce qui demande un accès à GitHub. Le parcours en deux temps ne les installe pas. Si l’un de ces carnets signale `Bibliotheques Foundry absentes`, lancez `bash scripts/setup.sh` depuis `SmartContracts`, sous Windows dans Ubuntu.

## Approfondissements — Licence et Master

### Suivre le fichier de connexion sous Windows

Lancez `jupyter kernelspec list` dans l’environnement qui héberge le serveur. Dans le `kernel.json` du noyau retenu, suivez le tableau `argv`. Il indique comment `wsl.exe` ouvre Ubuntu et transmet au lanceur `~/.smartcontracts-kernel-wrapper.sh` le chemin du fichier de connexion fourni par Jupyter. Le lanceur traduit ce chemin, ajuste `PATH` et démarre Python dans l’environnement virtuel.

Si le parcours en deux temps échoue, vérifiez la présence du lanceur dans Ubuntu, puis consultez son journal local `/tmp/smartcontracts-kernel-wrapper.log`. Les deux installateurs écrivent eux-mêmes leur lanceur. Le [modèle de conversion de chemins](_wrapper_template.sh) sert à en étudier le mécanisme. Les autres [scripts de SymbolicAI](../../scripts/README.md), qui concernent Clingo et l’inventaire des carnets, sont documentés à part.

### Passer de la version affichée au premier test

Les sorties conservées de [SC-01](../00-Foundations/SC-01-Setup-Foundry-Python.ipynb) montrent une session sous Windows où les trois exécutables répondent. La cellule consacrée à Solidity demande à `forge` sa version. Les cellules suivantes affichent les sources de `Hello` et ses tests. Pour vérifier réellement la compilation, ouvrez le [projet du compteur](../mon-premier-projet/README.md). C’est là que la disponibilité du compilateur et la résolution de `forge-std` deviennent observables séparément.
