# `MyIA.AgentSafetyAnalyzer` — sous-série Roslyn comme garde-fous d'agent

[↑ Vibe-Coding](../README.md) · [↑ GenAI](../../README.md) · [Intégrations .NET](../../Integrations-DotNet/README.md)

> **Axe Roslyn de l'Epic [#10473](https://github.com/jsboige/CoursIA/issues/10473)** —
> *The Unexpected AI Stack: C#/.NET, Part 1* (Charles Chen, 08/2026).
> Sub-grain [#10500b](https://github.com/jsboige/CoursIA/issues/10500) — packaging
> `.csproj` standalone des analyseurs prototypés dans
> [`Vibe-01-Roslyn-Code-Guardrails-CSharp.html`](Vibe-01-Roslyn-Code-Guardrails-CSharp.ipynb) (PR #10502).
> Sub-grain #10500c — extension `AGSEC004` (HttpClient non-constant URL).
> Sub-grain #10500d — registry de suppressions `#pragma warning disable AGSECxxx`.
> Sub-grain #10500e — extension `AGSEC005` (credentials hardcodées).

## Comment lire ce guide

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Pour un parcours de niveau licence, partez d'un nœud de l'arbre syntaxique dans le carnet, repérez le diagnostic localisé puis examinez le code proposé par l'action de correction, notamment [le cas SQL](#ce-que-les-diagnostics-établissent). Pour examiner une règle, retrouvez son test ; pour l'intégrer, essayez-la dans un projet consommateur témoin.

## Pourquoi ce dossier

Le notebook [`Vibe-01-Roslyn-Code-Guardrails-CSharp`](Vibe-01-Roslyn-Code-Guardrails-CSharp.ipynb),
désormais hébergé dans ce dossier `analyzers/`, a prototypé trois analyseurs Roslyn
en cellules .NET Interactive (cell 4) et un `CodeFixProvider` (cell 10) — c'est la
**démonstration pédagogique** de l'axe.

Cette sous-série `analyzers/` est la **forme production-ready** des mêmes
analyseurs : un projet .NET `netstandard2.0` qui peut être packagé en
`MyIA.AgentSafetyAnalyzer` (NuGet-ready, prêt à être référencé comme
`ProjectReference` ou `PackageReference` dans n'importe quel `.csproj`).

## Cinq règles

| ID | Règle | Exemple (snippet d'agent dangereux) |
|----|-------|------------------------------------|
| `AGSEC001` | `Process.Start` dont le premier argument n'est **pas** une constante de compilation | `Process.Start(userInput)` |
| `AGSEC002` | Concaténation de chaîne SQL (`"SELECT …" + variable`) | `"SELECT * FROM users WHERE name='" + userInput` |
| `AGSEC003` | Opération `File.Read/Write/Delete` sur un chemin non-constant | `File.ReadAllText(name)` |
| `AGSEC004` | `HttpClient.Get*/Post*/Put*/Delete*/Send*` avec URL non-constante (SSRF) | `httpClient.GetAsync(userInput)` |
| `AGSEC005` | Littéral de chaîne commençant par un préfixe de credential connu (`sk-`, `ghp_`, `AKIA`, `AIza`, `hf_`, `xoxb-`, ...) | `const string apiKey = "sk-proj-..."` |

Le pivot sémantique (`SemanticModel.GetConstantValue`) est ce qu'un `grep` naïf ne
peut pas distinguer : une **littérale littérale** est sûre (l'agent a écrit
`"notepad.exe"`), une **variable contrôlée par l'attaquant** ne se replie pas en
constante et déclenche le diagnostic avec localisation précise. C'est exactement
la capacité distinctive que l'axe Roslyn de l'Epic met en avant : la vérification
se fait **dans la compilation**, pas en post-processing.

La formulation « sûre » ci-dessus ne décrit que la valeur connue du compilateur : elle ne garantit pas que l'opération soit autorisée ou sans danger. De même, une valeur non constante n'est pas nécessairement contrôlée par un attaquant ; il faut examiner son origine et les vérifications appliquées.

Pour `AGSEC005`, la logique est différente : pas de constante à vérifier —
on cherche un **préfixe de credential connu** (`sk-`, `ghp_`, `AKIA`, ...)
dans n'importe quel littéral de chaîne. Le diagnostic nomme le préfixe
matché pour orienter le développeur vers le bon provider.

### Ce que les diagnostics établissent

Comparez deux appels à `Process.Start` : une recherche textuelle peut compter les deux. L'arbre syntaxique décrit la forme de chaque appel ; le modèle sémantique permet de poser une autre question pendant la compilation, avant toute exécution : `SemanticModel.GetConstantValue` détermine si le premier argument a une valeur connue. Dans l'extrait du carnet, l'analyseur signale l'argument `userCmd`, fourni à l'exécution, mais pas la chaîne littérale connue à la compilation. Une constante C# nommée peut également avoir une valeur connue, même si son nom ressemble à celui d'une variable ordinaire.

Dans la sortie enregistrée du carnet, les lignes 7, 8 et 9 de l'extrait portent respectivement `AGSEC001`, `AGSEC002` et `AGSEC003`. Relisez-les en demandant d'où vient la commande, si la valeur SQL voyage séparément du texte et quels fichiers l'application a le droit de lire. Il s'agit de la trace enregistrée, pas d'une nouvelle exécution.

Une valeur connue du compilateur n'est pas nécessairement sûre : elle peut désigner une opération interdite. Inversement, une valeur calculée peut déjà avoir été contrôlée. Les règles signalent des motifs à examiner ; elles ne vérifient pas toutes les autorisations ni les contrôles en amont. Pour `AGSEC001`, le texte de l'appel doit contenir `Process.Start` ; les autres arguments peuvent également modifier l'opération. Remontez à l'origine des données et aux vérifications qui précèdent l'appel. Pour `AGSEC002`, la présence d'un littéral SQL à gauche d'une addition peut déclencher l'alerte même si l'expression à droite est constante. Pour `AGSEC004`, le nom de méthode est reconnu par son suffixe sans établir à lui seul le type du récepteur ; `SendAsync` peut recevoir un objet requête plutôt qu'une URL.

Pour `AGSEC003`, la reconnaissance repose sur le texte de l'expression appelée : il doit commencer par `File.Read`, `File.Write` ou `File.Delete`. Ce filtre syntaxique ne reconnaît donc pas toutes les façons d'appeler les mêmes opérations, notamment via un nom de type entièrement qualifié.

Le correctif SQL remplace une concaténation par une interpolation : dans les deux cas, la valeur rejoint encore le texte de la requête. **L'interpolation ne paramètre pas la requête.** Pour protéger la commande, réservez une place au paramètre dans le texte SQL, liez la valeur à la commande avec le fournisseur SQL et vérifiez séparément le texte transmis et les valeurs liées. Un commentaire qui suggère cette liaison ne l'effectue pas.

Le diagnostic `AGSEC005` peut reproduire tout ou partie du littéral détecté : utilisez uniquement des valeurs fictives dans les essais et les journaux. Si un véritable secret a été exposé, révoquez-le et remplacez-le : modifier le fichier courant ne retire pas les anciennes copies. Son correctif lit une variable d'environnement et renvoie une chaîne vide si elle manque ; vérifiez ce comportement dans votre application. Une lecture d'environnement ne peut pas initialiser une déclaration `const` C# : recompilez le résultat, ne vous contentez pas de comparer les textes.

Dans l'exemple SQL, la disparition du signe `+` fait disparaître le motif de concaténation recherché, sans démontrer que la requête est paramétrée. Pour suivre les corrections, lisez les fournisseurs [SQL](AgentSafetyAnalyzer/SqlConcatCodeFixProvider.cs) et [credential](AgentSafetyAnalyzer/HardcodedCredentialCodeFixProvider.cs). Avec une valeur fictive, vérifiez le nom de variable d'environnement proposé ; essayez également une déclaration `const` et recompilez après correction.

L'exercice du carnet qui propose une règle d'expressions régulières sous `AGSEC004` emploie un identifiant déjà utilisé ici pour HTTP. Choisissez un identifiant libre si vous transposez cet exercice au projet autonome et ajoutez un cas témoin pour chaque règle.

## Registry de suppressions par `#pragma warning` (sub-grain #10500d)

Quand un appel **délibéré et audité** doit malgré tout passer un argument
non-constant (par exemple un `Path.Combine(baseDir, userInput)` validé par une
allow-list en amont), le développeur peut silencer la règle localement avec
la directive standard du compilateur C# :

```csharp
#pragma warning disable AGSEC001
Process.Start("/usr/bin/safe-tool", "--safe-flag", userInput);  // reviewed: whitelisted exe + safe args
#pragma warning restore AGSEC001
```

Le contrat est **per-rule** : `disable AGSEC001` n'affecte que AGSEC001. Une
directive **sans** identifiant (`#pragma warning disable`) éteint toutes les
règles AGSEC* à ce site. Les séquences `disable … restore …` à l'intérieur
d'un même bloc sont honorées (la dernière directive qui couvre la règle
l'emporte). C'est exactement la sémantique que le compilateur applique aux
CS-warnings ; la cohérence entre diagnostics compilateur et diagnostics
analyzer est volontaire.

L'implémentation (méthode `IsSuppressedByPragma`) marche les *leading trivia*
du `SyntaxNode` suspect et cherche les `PragmaWarningDirectiveTrivia`
correspondantes. C'est le pattern recommandé dans la doc Roslyn pour les
`DiagnosticSuppressor`.

Le contrôle local `IsSuppressedByPragma` examine les directives dans les *leading trivia* du nœud suspect ; il est appelé pour `AGSEC001` à `AGSEC004`, pas pour `AGSEC005`. Pour évaluer une portée de bloc, comparez les diagnostics effectivement émis par le compilateur avant, pendant et après cette portée plutôt que d'inférer le résultat du seul contrôle local.

L'exemple ci-dessus ne permet pas, à lui seul, de démontrer la suppression : son premier argument est une chaîne constante, donc `AGSEC001` ne le signalerait déjà pas sans directive. Pour éprouver le pragma, comparez un appel dont le premier argument n'est pas constant, avec et sans suppression ; gardez les mêmes arguments et contrôles dans les deux cas.

## Structure

```
analyzers/
├── AgentSafetyAnalyzer/                  # netstandard2.0, IsPackable=true
│   ├── AgentSafetyAnalyzer.csproj
│   ├── AgentSafetyAnalyzer.cs            # 5 règles + IsSuppressedByPragma
│   ├── SqlConcatCodeFixProvider.cs       # Correctif auto pour AGSEC002
│   └── HardcodedCredentialCodeFixProvider.cs  # Correctif auto pour AGSEC005
└── AgentSafetyAnalyzer.Tests/            # net8.0, xUnit
    ├── AgentSafetyAnalyzer.Tests.csproj
    └── AgentSafetyAnalyzerTests.cs       # 26 tests (6 analyseur + 5 AGSEC004 + 1 codefix + 5 pragma + 9 AGSEC005)
```

Pour étudier une règle, partez de `Initialize` dans [l'analyseur](AgentSafetyAnalyzer/AgentSafetyAnalyzer.cs), puis recherchez deux [tests](AgentSafetyAnalyzer.Tests/AgentSafetyAnalyzerTests.cs) qui diffèrent par la nature de l'argument. Les tests xUnit construisent des compilations en mémoire, recueillent les diagnostics et inspectent le document modifié pour certaines corrections. Le projet autonome cible `netstandard2.0` et référence Roslyn 4.12 ; le projet de tests cible `net8.0`. Le carnet utilise Roslyn 4.13 et définit ses classes dans des cellules .NET Interactive.

## Build & test (CPU-only, pas d'Aspire requis)

Le carnet nécessite un noyau C# .NET Interactive et l'accès aux paquets NuGet ; les tests du projet nécessitent un SDK compatible et le runtime .NET 8.

```bash
# depuis MyIA.AI.Notebooks/GenAI/Vibe-Coding/
cd analyzers/AgentSafetyAnalyzer && dotnet build
cd ../AgentSafetyAnalyzer.Tests && dotnet test
```

Le projet de tests cible .NET 8. Si seul un SDK plus récent est installé, lancez `DOTNET_ROLL_FORWARD=Major dotnet test`.

Résultat attendu : **26 tests verts**, dont
- 6 tests analyzer (3 règles × 2 — discriminant littéral littéral vs variable attaquant-contrôlée) ;
- 5 tests AGSEC004 (HttpClient no-diagnostic + 4 variants `GetAsync`/`PostAsync`/`SendAsync`/`GetStringAsync`) ;
- 1 test codefix (`AGSEC002_CodeFix_TransformsConcatToInterpolatedString`) ;
- 5 tests suppression par pragma (`AGSEC001_NoDiagnostic_OnPragmaDisable_ForSameRule`,
  `…StillDiagnostic_OnPragmaDisable_ForOtherRule`, `…NoDiagnostic_OnBarePragmaDisable`,
  `…Diagnostic_OnPragmaRestoreAfterDisable`, `AGSEC002_NoDiagnostic_OnPragmaDisable_ForSqlConcat`) ;
- 6 tests AGSEC005 (diagnostic sur `sk-`, `ghp_`, `AKIA`, `sk-ant-` + no-diagnostic sur littéral neutre et littéral vide) ;
- 3 tests du correctif automatique AGSEC005 (`AGSEC005_CodeFix_…`).

Pour vérifier le chargement dans un projet consommateur témoin, référencez le projet d'analyseur avec `OutputItemType="Analyzer"` et `ReferenceOutputAssembly="false"`. Compilez un exemple qui doit produire un avertissement et un témoin qui doit rester silencieux : une compilation du seul projet d'analyseur ne démontre pas son chargement chez le consommateur.

## Comparaison avec le notebook

| Aspect | Notebook (`Vibe-01-Roslyn-Code-Guardrails-CSharp.ipynb`) | Cette sous-série (`analyzers/`) |
|--------|------------------------------------------------|--------------------------------|
| **Forme** | Cellules .NET Interactive, classes définies en cellule | Projet .NET standard, classes en fichiers `.cs` |
| **Réutilisable** | Non (le notebook est un parcours linéaire) | Oui (NuGet-ready) |
| **Tests** | Cellule qui appelle l'analyzer sur un snippet | xUnit + `Microsoft.CodeAnalysis.CSharp.Analyzer.Testing` |
| **CI** | Exécuté dans le kernel du notebook | `dotnet build` + `dotnet test` |
| **Verdict Prong-A** | SOTA-OK (vrai `Microsoft.CodeAnalysis` 4.13) | SOTA-OK (vrai `Microsoft.CodeAnalysis` 4.12, compatible `netstandard2.0`) |

Les deux formes **ne se doublonnent pas** : le notebook enseigne le *pourquoi*
(discrimination sémantique vs grep, localisation précise, `CodeAction` vs
`CodeFixProvider`), la sous-série fournit le *livrable prêt à intégrer*. Le
reader apprend avec l'un et embarque l'autre.

## Sub-grains du ticket parent [#10500](https://github.com/jsboige/CoursIA/issues/10500)

- `10500b` (PR #10559) : packaging `.csproj` standalone — **livré**.
- `10500c` (ce grain, PR #10563) : `HttpClient.Get*/Post*/Put*/Delete*/Send*` URL non-constante (SSRF, AGSEC004) — **livré**.
- `10500d` (PR #10571) : registry de suppressions `#pragma warning disable
  AGSECxxx` pour les faux positifs assumés — **livré**.
- `10500e` (PR #10575) : `AGSEC005` — détection de credentials hardcodées
  par préfixe de provider (`sk-`, `ghp_`, `AKIA`, `AIza`, `hf_`, `xoxb-`, ...)
  — **livré**.
- `10500f` (ce grain, PR #10582) : `HardcodedCredentialCodeFixProvider` — CodeFix
  companion qui transforme un littéral credential en `Environment.GetEnvironmentVariable`
  — **livré**.

## Garde-fous respectés

- **Prong A** : vrai `Microsoft.CodeAnalysis` 4.12 (`netstandard2.0` compatible),
  verdict **SOTA-OK** (cf. infra de test `Microsoft.CodeAnalysis.CSharp.Analyzer.Testing`
  et `CSharpCodeFixTest`).
- **Prong B** : les règles AGSEC001, AGSEC003 et AGSEC004 examinent si le
  premier argument est constant ; AGSEC002 reconnaît une forme syntaxique de
  concaténation SQL et AGSEC005 compare des préfixes de littéraux. Les tests
  comprennent aussi des cas de suppression par pragma et de reconnaissance de
  préfixes (4 préfixes matchés, 1 littéral neutre et 1 littéral vide pour AGSEC005).
- **C.1** : pas d'erreur volontaire, `Build` et `Test` Successful attendus.
- **C.2** : n/a (pas de notebook ici — `.cs` + `.csproj`).
- **three-exercises-per-notebook** : n/a (pas un notebook).
- **prose FR d'abord** : README en français (cf. `[readme-french-first.md]`).
