# Tweety en C# — du JAR à la révision d’une croyance

[↑ Cours Tweety](../README.md) · [Logique propositionnelle](../Tweety-02-Basic-Logics-CSharp.ipynb) · [Révision de croyances](../Tweety-04-Belief-Revision-CSharp.ipynb)

Une base contient `a`, la règle `a ⇒ b` et `¬c`. On vient d’apprendre `¬b`. Si l’on ajoute cette information telle quelle, la base permet de déduire à la fois `b` et sa négation. Dans le carnet de révision, le programme retire d’abord ce qui permettait de conclure `b`. La base révisée contient `a`, `¬b` et `¬c`. Le contrôle final la déclare cohérente.

Pour obtenir ce résultat depuis C#, le carnet instancie `LeviMultipleBaseRevisionOperator`, une classe écrite en Java. Ce dossier contient les recettes qui rendent cette classe accessible au noyau .NET. **La dernière vérification d’une reconstruction se fait dans le carnet**, en refaisant l’expérience qui a motivé le chargement de la bibliothèque.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Pour suivre le cours, ouvrez le carnet avec les DLL déjà placées à ses côtés. Pour diagnostiquer une classe introuvable, suivez [le trajet d’un type](#du-type-java-à-la-dll). Si vous devez reconstruire une bibliothèque, commencez par [identifier sa recette](#choisir-la-recette) et son JAR d’entrée.

## Parcours principal — Licence avancée

| Étape | Support | Ce qu'on y apprend |
|---|---|---|
| Construire une formule | [Logique de base](../Tweety-02-Basic-Logics-CSharp.ipynb) | Charger `org.tweetyproject.tweety-pl.dll` et construire une `Proposition`. |
| Changer une conclusion | [Révision de croyances](../Tweety-04-Belief-Revision-CSharp.ipynb) | Distinguer une simple union de la contraction suivie d’une expansion. |
| Repérer les types accessibles | [Cadres d’argumentation étendus](../Tweety-07-Extended-Frameworks-CSharp.ipynb) | Chercher un espace de noms dans plusieurs assemblages et vérifier la visibilité d’une classe. |
| Changer de module | [Préférences](../Tweety-09-Preferences-CSharp.ipynb) | Retrouver la bibliothèque des préférences, dont la préparation suit un chemin distinct. |

## Approfondissements — Master

### Du type Java à la DLL

Ouvrez le [POM de révision](build-tweety-beliefdynamics-shade.pom.xml). Maven Shade rassemble le code de révision et ses dépendances dans un JAR. Le [projet C# correspondant](build-TweetyBeliefDynamicsShade.csproj) attend précisément `tweety-beliefdynamics-full-1.30.jar` dans ce dossier. Son élément `IkvmReference` donne à l’assemblage le nom `org.tweetyproject.tweety-beliefdynamics`. IKVM produit la DLL sous `bin/Release/net8.0/`. Le carnet référence sa copie placée dans [le dossier Tweety](../).

Si le JAR manque à l’emplacement indiqué, commencez par le produire. Si la DLL se charge mais qu’un type manque, remontez d’abord au fichier `.class`. Un JDK 17 peut compiler pour Java 8. C’est la cible demandée au compilateur qui détermine le format des classes. Les recettes visent une version majeure au plus égale à **52**. Avec des classes plus récentes, un avertissement `IKVM0101` peut signaler que certaines ont été ignorées.

Après extraction de la classe concernée, la commande suivante lit les deux octets de version majeure. Pour Java 8, attendez `0 52`.

```bash
od -An -tu1 -j6 -N2 LeviMultipleBaseRevisionOperator.class
```

Il reste à examiner la visibilité. Une classe Java accessible uniquement depuis son paquet peut exister dans la DLL et rester inaccessible au code C# du carnet. Vérifiez le nom complet et la visibilité du type, puis essayez le constructeur et la méthode dont vous avez besoin.

### Choisir la recette

Les projets ciblent `net8.0`. La version d’IKVM déclarée varie avec la recette. Les projets de logique propositionnelle, ASPIC, révision, argumentation abstraite et préférences demandent `8.15.0`. Les autres projets de ce dossier déclarent `8.14.0`. Une version commune ne suffit donc pas à déterminer quelle commande lancer.

| Module | Préparation du JAR | Projet ou étape suivante |
|---|---|---|
| `pl` | [POM propositionnel](build-tweety-pl-shade.pom.xml) | [`build-TweetyShade.csproj`](build-TweetyShade.csproj) |
| `aspic` | [POM ASPIC](build-tweety-aspic-shade.pom.xml) | [Projet ASPIC](build-TweetyAspicShade.csproj) puis [carnet](../Tweety-04-Aspic-CSharp.ipynb) |
| `beliefdynamics` | [POM de révision](build-tweety-beliefdynamics-shade.pom.xml) | [Projet de révision](build-TweetyBeliefDynamicsShade.csproj) |
| `dung` | [POM d’argumentation](build-tweety-dung-shade.pom.xml) | [Projet Dung](build-TweetyDungShade.csproj) puis [carnet](../Tweety-03-Dung-CSharp.ipynb) |
| `preferences` | [Bash](rebuild-preferences.sh) ou [PowerShell](rebuild-preferences.ps1) | [Projet des préférences](build-TweetyPreferencesShade.csproj) |
| `7a`, `causal` et `dialogues` | [Cadres abstraits](rebuild-7a.sh), [causalité](rebuild-causal-1.30.sh) et [dialogues](rebuild-dialogues.sh) | [Projet 7a](build-Tweety7aShade.csproj), [causalité](build-TweetyCausalShade.csproj) et [dialogues](build-TweetyDialoguesShade.csproj) |
| Argumentation étendue | [Construction groupée des JAR](rebuild-5shades.sh) | [Modules et types à contrôler](#trouver-un-type-dans-les-cadres-étendus) |

Pour les autres logiques, ouvrez d’abord le projet de votre module et lisez `IkvmReference Include`. Par exemple, le [projet de logique modale](build-TweetyMlShade.csproj) attend le JAR issu de [son POM](build-tweety-ml-shade.pom.xml) dans ce répertoire. Le projet des préférences, lui, attend un fichier sous `../libs/`. Les JAR intermédiaires sont à reconstruire si nécessaire.

## Reconstruction — Pratique

Les recettes Bash tournent sous Linux, sous macOS et, sous Windows, dans Git Bash. Elles demandent Python 3, `curl` et `unzip` en plus du JDK. La [recette Maven](#reconstruire-les-modules-de-la-recette-maven) demande `git`, Maven et le SDK .NET à la place de `curl` et `unzip`. Le fichier [`outils_systeme.sh`](outils_systeme.sh) réunit ce qui change d’un système à l’autre : le nom de la commande Python (`python3`, `python` ou la variable `PYTHON`), le séparateur de classpath, la notation des chemins, la modification de fichiers sur place et l’emplacement du cache IKVM. Les recettes `5shades`, `7a`, `causal-1.30` et `dialogues` demandent bash 4 ou plus. Sous macOS, installez-le avec `brew install bash`, puis lancez-les avec le `bash` de Homebrew.

### Vérifier le JDK

Depuis ce dossier, les deux tests suivants exercent [le résolveur partagé](resolve_java_home.sh) et `outils_systeme.sh` sur des chemins temporaires. Ils fonctionnent sans téléchargement et sans compilation.

```bash
bash test_resolve_java_home.sh
bash test_outils_systeme.sh
```

Les scripts Bash privilégient un `JAVA_HOME` explicite. S’il désigne une simple JRE sans `javac`, ils s’arrêtent, même si le `PATH` contient un JDK valide. En l’absence de la variable, ils recherchent `javac`. Le [test du résolveur](test_resolve_java_home.sh) couvre aussi les espaces et les liens symboliques.

### Reconstruire les modules de la recette Maven

La [recette groupée](rebuild-familyA-maven.sh) demande un JDK 17, Maven 3.9 ou supérieur, le SDK .NET 8 ou supérieur, Git, Bash et Python 3. Prévoyez l’accès aux dépôts de sources et de dépendances.

Travaillez dans une copie dédiée. Le script modifie les sources du clone de travail et vide le cache MSBuild d’IKVM avant la compilation .NET : `$TMP/ikvm/cache/1/` sous Windows, `${TMPDIR:-/tmp}/ikvm/cache/1/` sous Linux et macOS. Les opérations `clean` partagent en outre le même `target/`. Laissez le script copier chaque JAR avant de passer au POM suivant.

```bash
bash rebuild-familyA-maven.sh
```

Le script récupère la version `v1.30`, adapte le POM parent et les sources incompatibles avec Java 8, puis installe les dépendances Maven des modules demandés. Il assemble et convertit `pl`, `aspic`, `beliefdynamics` et `dung` avant de vérifier les versions des classes dans les JAR. Les POM d’`aspic`, de `beliefdynamics` et de `dung` écartent `org/jgrapht`, compilé pour Java 11, que cette vérification refuse. Comparez les DLL produites dans `bin/Release/net8.0/` aux besoins des carnets avant de les placer à côté de ceux-ci.

La reconstruction Maven et l’ancienne compilation manuelle ne produisent pas exactement la même surface publique. Les relevés de types `org.tweetyproject.*` effectués sur les DLL livrées puis reconstruites donnent les écarts suivants.

| Module | DLL livrée | Reconstruction Maven | Points à contrôler |
|---|---:|---:|---|
| `pl` | 437 | 415 | Retrait des exemples propositionnels et de `CmdLineSatSolver`. |
| `aspic` | 590 | 593 | Exclusions de raisonneurs SAT et arrivée d’utilitaires d’argumentation. |
| `beliefdynamics` | 601 | 657 | Ajout de dépendances liées aux agents, aux analyses et aux attaques déductives. |
| `dung` | 563 | 570 | Évolution des utilitaires, des classes de graphe et des raisonneurs disponibles. |

Un total plus élevé peut masquer la disparition du seul type attendu. Pour la révision, vérifiez que le carnet construit bien l’opérateur avec les objets de contraction et d’expansion, puis retrouvez la base cohérente de l’exemple initial.

### Préparer les préférences

La commande groupée laisse `preferences` à sa recette dédiée. La variante PowerShell 7 utilise un JDK 11 ou supérieur, `javac`, `jar` et `tar`. Elle récupère les sources, les adapte à Java 8, vérifie le contenu et le format du JAR avant de le copier sous `../libs/`. La seconde commande assure la conversion en DLL.

```powershell
./rebuild-preferences.ps1
dotnet build build-TweetyPreferencesShade.csproj -c Release
```

Avec Bash, remplacez la première commande par `bash rebuild-preferences.sh`. Si vous enquêtez sur une ancienne dépendance, tenez compte des archives réutilisées sous `jars/` et `sources-jar/`.

### Trouver un type dans les cadres étendus

Le [carnet des cadres étendus](../Tweety-07-Extended-Frameworks-CSharp.ipynb) fournit un exemple de diagnostic. Sa recherche du mot `bipolar` dans les noms de types de `7a` renvoie 19 faux positifs. Le préfixe exact `org.tweetyproject.arg.bipolar` n’en trouve aucun dans cet assemblage. Dans la DLL voisine consacrée au module, le carnet en relève 46. La même sonde retrouve les types SetAF et EAF dans leurs assemblages respectifs.

La commande `bash rebuild-5shades.sh` recompile les sources avec `javac --release 8` et dépose les JAR sous `../libs/`. Compilez ensuite le projet voulu, par exemple `dotnet build build-TweetyBipolarShade.csproj -c Release`. Les essais de chargement consignés ont instancié les types publics ci-dessous.

| Projet | Version du module | Type essayé sous `org.tweetyproject.arg` |
|---|---|---|
| [Bipolar](build-TweetyBipolarShade.csproj) | 1.21 | `bipolar.reasoner.evidential.GroundedReasoner` |
| [Social](build-TweetySocialShade.csproj) | 1.21 | `social.examples.SafExample` |
| [SetAF](build-TweetySetafShade.csproj) | 1.21 | `setaf.examples.SetAfTheoryTest` |
| [Extended](build-TweetyExtendedShade.csproj) | 1.30 | `extended.reasoner.SimpleRecursiveExtendedCompleteReasoner` |
| [Weighted](build-TweetyWeightedShade.csproj) | 1.30 | `weighted.reasoner.SimpleWeightedCompleteReasoner` |

Pour Social et SetAF, les objets essayés sont des classes d’exemple. Leur construction réussie laisse ouverte l’accessibilité d’un raisonneur particulier. Après avoir reconnu la bonne DLL et le bon type, choisissez un cadre d’argumentation assez petit pour prévoir son extension et comparez cette prédiction à la réponse du programme.
