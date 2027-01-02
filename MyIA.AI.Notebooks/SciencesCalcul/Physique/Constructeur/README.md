# Constructeur — les lois comme tâches possibles ou impossibles

[↑ Physique](../README.md)

Une loi physique s'énonce d'habitude comme une dynamique : un état, une équation de mouvement, des conditions initiales. La théorie du constructeur (Deutsch 2013 ; Deutsch & Marletto 2015) part d'ailleurs. Elle dit quelles transformations sont **possibles**, lesquelles sont **impossibles**, et pourquoi. Cette sous-série présente ce changement de point de vue sur des systèmes jouets, en Python, C# et Rust, sans calcul lourd.

Elle s'adresse à un lecteur qui connaît les bases de Python et qui a déjà rencontré une loi de conservation. La dernière partie du carnet manipule deux qubits et une mesure d'intrication : des notions d'algèbre linéaire aident à la suivre, mais le code est donné et commenté. Les autres sous-séries de [Physique](../README.md) font calculer contre une référence exacte ; celle-ci est conceptuelle et leur sert de contrepoint.

## Comment lire ce README — Découverte

Le principe [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) distingue le parcours principal, les approfondissements et les prolongements de recherche.

- **Vous découvrez** : suivez les deux premières étapes, du vocabulaire des tâches à leur composition.
- **Vous creusez** : revenez au témoin de non-classicité et aux exercices du premier carnet, puis comparez l'effacement d'un bit et la copie d'états.
- **Vous cherchez la recherche en cours** : « Pour aller plus loin » situe les limites des modèles et les tests proposés pour cette théorie.

## Parcours principal — Découverte

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Constructeur-01 — Les lois comme tâches](Constructeur-01-Lois-Comme-Taches-Python.ipynb) · [version C#](Constructeur-01-Lois-Comme-Taches-CSharp.ipynb) · [version Rust](Constructeur-01-Lois-Comme-Taches-Rust.ipynb) | Le vocabulaire sur l'exemple d'un dé : substrat, état, attribut, tâche, constructeur. Le passage de la dynamique aux principes. La conservation de l'énergie lue comme l'impossibilité d'un moteur perpétuel. L'information définie par son support (permutations et copie possibles), d'où le non-clonage : le bit classique passe le test, le qubit inconnu ne le passe pas. Enfin un témoin de non-classicité simulé, où un médiateur quantique intrique deux sondes et un médiateur classique n'en intrique aucune. | Licence : Python de base. La dernière partie suppose des notions de qubit et d'intrication. | Les exercices du carnet, puis [Jauge-01](../Jauge/Jauge-01-Theoreme-Noether-Python.ipynb) pour une conservation mesurée. |
| 02 | [Constructeur-02 — Composer des tâches](Constructeur-02-Composition-De-Taches-Python.ipynb) · [version C#](Constructeur-02-Composition-De-Taches-CSharp.ipynb) · [version Rust](Constructeur-02-Composition-De-Taches-Rust.ipynb) | Composer par une interface commune, vérifier le résultat par produit booléen et distinguer un chemin possible d'une sortie garantie. | Licence : ensembles et boucles. | Les exercices du carnet comparent possibilité, redondance et garantie. |

## Approfondissements — Licence et Master

### Autour de 01 : le témoin de non-classicité

Le carnet simule l'idée d'un test proposé pour la gravité. Deux sondes quantiques n'interagissent que par un médiateur. Si elles ressortent intriquées, le médiateur ne peut pas être classique. La cellule mesure l'intrication par la négativité : `0.500` avec un médiateur quantique, `0.000` avec un médiateur classique. Entre les deux, la négativité décroît de `0.318` à `0.038` quand la part classique du médiateur passe de 0,25 à 0,75.

Le médiateur du carnet est un modèle choisi, une interaction de type Ising. Ce n'est pas la gravité : le calcul illustre le raisonnement, il ne tranche aucune question expérimentale.

### Autour de 01 : exercices et auto-évaluation

Les trois exercices demandent d'écrire la fonction qui dit si un constructeur accomplit une tâche, de tester si un objet « reste le même » après l'avoir accomplie, et de vérifier le principe d'interopérabilité (deux supports d'information composés forment encore un support). Les cellules s'exécutent sans erreur tant qu'elles ne sont pas complétées. Une section « Vérifiez votre compréhension » pose ensuite trois questions, avec leurs réponses repliées.

### Constructeur-03 — Effacer un bit : logique et chaleur

[Python](Constructeur-03-Effacement-Bit-Python.ipynb) · [C#](Constructeur-03-Effacement-Bit-CSharp.ipynb) · [Rust](Constructeur-03-Effacement-Bit-Rust.ipynb)

Après le chapitre 01, comparez le retournement d'un bit, sa remise à zéro et l'échange avec une mémoire auxiliaire. L'expérience distingue deux choses : la perte d'information sur le registre, et la borne thermique, qui dépend de la distribution des entrées et du modèle physique.

### Constructeur-04 — Copier et distinguer : la matrice de Gram

[Python](Constructeur-04-Copie-Distinguabilite-Python.ipynb) · [C#](Constructeur-04-Copie-Distinguabilite-CSharp.ipynb) · [Rust](Constructeur-04-Copie-Distinguabilite-Rust.ipynb)

Comparez la matrice de Gram avant et après une copie, puis opposez une base orthogonale à deux états non orthogonaux. Le copieur classique réussit sur les états de base et intrique $|+\rangle$ ; la borne de Helstrom mesure la distinguabilité des deux paires. Trois exercices portent sur les images de CNOT, le test à trois états et la fidélité après copie. Un dernier calcul écrit un bit dans trois registres, par répétition ou par parité. Sous bruit, les deux encodages donnent le même contraste à trois lectures et ne se distinguent que par le nombre de registres qui portent la valeur ; une phase commune, elle, les sépare.

### Constructeur-04b — Qu'est-ce qu'un site ?

[Python](Constructeur-04b-Quatre-Qubits-Python.ipynb) : quatre qubits, des recodages linéaires réversibles et le choix des sites qui rend huit commandes aussi locales que possible. Une borne par graphe contrôle le minimum, puis une même porte illustre la dépendance de l'intrication au découpage.

### Constructeur-05 — Exclure un état : le théorème de Pusey, Barrett et Rudolph

[Python](Constructeur-05-Exclusion-Etats-PBR-Python.ipynb) · [C#](Constructeur-05-Exclusion-Etats-PBR-CSharp.ipynb) · [Rust](Constructeur-05-Exclusion-Etats-PBR-Rust.ipynb)

Après le chapitre 04, demandez si une mesure peut exclure à tous les coups l'une de deux préparations d'un qubit décrites par des états non orthogonaux. Le carnet montre par le calcul que rien ne l'exclut sur un seul système, construit sur deux systèmes la mesure dont chaque issue exclut une paire de préparations, puis suit le circuit de l'article jusqu'à son seuil, établit que ce seuil vaut pour toute mesure et non pour ce seul circuit, et regarde ce que les zéros deviennent sous un petit bruit. Un contre-modèle décrit l'état comme une connaissance et montre ce que le théorème laisse ouvert. Trois exercices portent sur la probabilité interdite, l'argument ontique et la frontière en nombre de systèmes.

## Installation — pratique, tous niveaux

Le carnet tourne sur le noyau `python3` et n'importe que `numpy`. Aucun GPU n'est requis.

```bash
python -m pip install jupyterlab ipykernel numpy
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Physique/Constructeur/Constructeur-01-Lois-Comme-Taches-Python.ipynb
```

Le jumeau C# suit le même plan et rend les mêmes nombres (négativité `0.500` / `0.000`, puis `0.318` · `0.155` · `0.038`). Il tourne sur le noyau `.net-csharp` (.NET Interactive) et n'utilise que la bibliothèque standard : aucun paquet NuGet, aucune dépendance externe — les matrices 4×4 et leurs valeurs propres y sont calculées à la main (rotations de Jacobi).

```bash
dotnet tool install --global Microsoft.dotnet-interactive
dotnet interactive jupyter install
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Physique/Constructeur/Constructeur-01-Lois-Comme-Taches-CSharp.ipynb
```

Le jumeau Rust suit le même plan et rend les mêmes nombres (négativité `0.500` / `0.000`, puis `0.318` · `0.155` · `0.038`). Il tourne sur le noyau `rust` (evcxr) et n'utilise que la bibliothèque standard : aucun crate, aucune dépendance externe — les matrices 4×4 et leurs valeurs propres y sont calculées à la main (rotations de Jacobi).

```bash
rustup component add rust-src
cargo install --locked evcxr_jupyter --version 0.22.0
evcxr_jupyter --install
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Physique/Constructeur/Constructeur-01-Lois-Comme-Taches-Rust.ipynb
```

L'environnement commun aux sous-séries est décrit dans la section « Installation » de [Physique](../README.md).

## Pour aller plus loin — Recherche

**Ce que le carnet laisse de côté.** Il ne démontre pas le non-clonage, dont l'énoncé et la preuve demandent la théorie quantique. Il ne traite ni la deuxième loi de la thermodynamique, ni la causalité en tant que telle : seule la localité est abordée.

**Relire une conservation.** [Jauge-01](../Jauge/Jauge-01-Theoreme-Noether-Python.ipynb) mesure une quantité conservée et montre qu'elle disparaît quand la symétrie est rompue. On peut la relire dans le langage de cette sous-série, comme un énoncé de tâche impossible.

**Localité et structure causale.** Le principe de localité (« une transformation qui agit sur A seul ne peut changer B ») a un contrepoint dans la série [IIT / ICT-Series](../../../IIT/ICT-Series/README.md), qui étudie les structures causales.

**La négativité, instrument et limite.** Le témoin de non-classicité mesure l'intrication par la transposée partielle. [InfoQuant-01](../InformationQuantique/InfoQuant-01-Intrication-Werner-PPT-Distillation-Python.ipynb) étudie ce même critère pour lui-même : il suffit en dimensions 2×2 et 2×3, et au-delà un état peut être intriqué sans que la transposée partielle le révèle. Le carnet de cette sous-série reste en dimension 2×2, où la négativité nulle du médiateur classique est un verdict et non un angle mort.

**Tests proposés.** L'article *Tests of constructor theory* (arXiv:2606.07352) recense les expériences envisagées, dont celle que le carnet simule.

**L'état quantique est-il une connaissance ?** [Constructeur-05](Constructeur-05-Exclusion-Etats-PBR-Python.ipynb) suit le théorème de Pusey, Barrett et Rudolph : si deux préparations d'un même système pouvaient laisser le même état de réalité, alors, sur plusieurs systèmes préparés indépendamment, une mesure jointe prédirait un résultat de probabilité nulle que ce modèle devrait parfois donner. Le carnet calcule cette mesure, ce qu'elle devient sous un petit bruit, et un contre-modèle où l'état est une connaissance, qui renonce à l'indépendance des préparations. Il montre aussi que le seuil en nombre de systèmes n'est pas une limite du circuit de l'article : aucune mesure ne fait mieux, et la même inégalité borne par en dessous ce que toute mesure laisse passer. Il rapproche ensuite ce calcul du principe IX de Deutsch et Marletto, selon qui deux attributs intrinsèques disjoints sont discernables sur un ensemble d'instances ; ce rapprochement est le sien, l'article ne cite pas le théorème.

## Ressources — tous niveaux

- D. Deutsch, *The Philosophy of Constructor Theory*, Synthese 190(18), 2013 — [arXiv:1210.7439](https://arxiv.org/abs/1210.7439).
- D. Deutsch, C. Marletto, *The Constructor Theory of Information*, Proc. R. Soc. A 471(2174), 2015 — [arXiv:1405.5563](https://arxiv.org/abs/1405.5563).
- C. Marletto, D. Deutsch et coll., *Tests of constructor theory*, 2026 — [arXiv:2606.07352](https://arxiv.org/abs/2606.07352).
- M. F. Pusey, J. Barrett, T. Rudolph, *The quantum state cannot be interpreted statistically*, 2011 — [arXiv:1111.3328](https://arxiv.org/abs/1111.3328).
- P. G. Lewis, D. Jennings, J. Barrett, T. Rudolph, *The quantum state can be interpreted statistically*, 2012 — [arXiv:1201.6554](https://arxiv.org/abs/1201.6554).
- Site du projet : <https://www.constructortheory.org/>.

[↑ Physique](../README.md) · [Catalogue du dépôt](../../../../COURSE_CATALOG.generated.md)
