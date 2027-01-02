# MyIA.AI.Shared

Socle .NET transverse partagé de CoursIA. Cible désignée (EPIC **#7265**) pour
récupérer, dans un équivalent C# moderne (net9.0) d'`Aricie.Shared`, les composants
techniques transverses du patrimoine endormi d'Aricie (~10 ans de travail) :
UI / sérialisation / rule-engine metadata-driven. Les modules de **domaine**
(Trading : Converter E1, Backtester E2) atterrissent dans un projet dédié à côté,
dépendant de Shared seulement quand on y mutualise des structures réutilisables.

> Cadrage user 2026-07-19 (issue #7265) : *« transverse dans Shared, domaine en
> projet dédié »*.

## A1 — Décoration metadata-driven (ancre, #7265)

Première tranche de la fondation. Pose les primitives qui font tenir tout le reste :
**décorer un type → l'introspecter par réflexion, sans inscription explicite**.

### Primitives livrées

| Type | Rôle |
|------|------|
| `ComponentModel.Attributes.MainCategoryAttribute` | Décore un type avec une catégorie principale (groupement/introspection). |
| `ComponentModel.Attributes.AttributeContainerAttribute` | Marque un type comme conteneur d'entités enfants (racine de hiérarchie). |
| `ComponentModel.Entities.IChildEntity` | Entité hiérarchique (parent + enfants) — hiérarchie infinie. |
| `ComponentModel.Entities.ISimpleEntity` | Entité simple (feuille plate, non hiérarchique). |
| `ComponentModel.Entities.IMergeable` | Entité qui sait fusionner une instance compatible en elle-même. |
| `ComponentModel.Providers.ReflectedProviderContainer` | Provider reflection-driven : discover les types décorés/marqués et les expose (par catégorie, conteneurs, interfaces marqueuses). |

### Contrat décoration → introspection

```csharp
using MyIA.AI.ComponentModel.Attributes;
using MyIA.AI.ComponentModel.Entities;
using MyIA.AI.ComponentModel.Providers;

[MainCategory("Payment")]
public sealed class PaymentGateway : ISimpleEntity { public string Name => "gw"; }

// Aucune inscription : la décoration suffit.
var provider = ReflectedProviderContainer.FromAssembly<PaymentGateway>();
provider["Payment"];        // { PaymentGateway }
provider.SimpleEntities;    // { PaymentGateway }
provider.Categories;        // { "Payment" }
```

## A2 — Sérialisation légo JSON décoration-driven (#7265)

Deuxième tranche. Pose le sérialiseur JSON qui round-trip le modèle metadata A1 : on
sérialise un graphe décoré/marqué et on le recharge en un graphe équivalent, avec la
hiérarchie `IChildEntity` (types concrets des enfants, back-references `Parent`,
catégories redécouvrables) intacte.

| Type | Rôle |
|------|------|
| `ComponentModel.Serialization.MetadataContractResolver` | Contract resolver Newtonsoft qui pilote la sérialisation depuis la décoration A1. Casse le cycle parent/enfant en dropant le back-ref `Parent` (reconstruit au load). |
| `ComponentModel.Serialization.MetadataJsonSerializer` | Façade `Serialize` / `Deserialize<T>` : `TypeNameHandling.Auto` sur `Children` polymorphes pour reconstruire les types concrets, puis re-link des `Parent` post-load. |

### Contrat round-trip

```csharp
using MyIA.AI.ComponentModel.Serialization;

var folder = new ContentFolder();
folder.AddChild(new ContentItem { Title = "release-notes" });

var json = MetadataJsonSerializer.Serialize(folder);
var back = MetadataJsonSerializer.Deserialize<ContentFolder>(json);

back.Children[0];                  // ContentItem reconstruit via $type
back.Children[0].Parent;           // re-linké sur back (cycle cassé puis reconstruit)
```

**Caveat sécurité** : `TypeNameHandling.Auto` embarque des noms de types runtime et les
lie au load — approprié pour un socle interne sérialisant des graphes **de confiance**
(configs, arbres d'entités propres). **Ne pas** nourrir ce sérialiseur avec de l'input
non fiable (construire plutôt des `JsonSerializerSettings` en `TypeNameHandling.None`).

## A2+ — Sérialisation légo XML décoration-driven (#7265)

Complément XML de la tranche A2. Même objectif de round-trip du modèle metadata A1,
cette fois sur `System.Xml.Serialization`. `XmlSerializer` ne sait pas round-tripper un
`IReadOnlyList<IChildEntity>` (read-only + polymorphe), le graphe vivant est donc projeté
vers une forme sérialisable puis reconstruit au load.

| Type | Rôle |
|------|------|
| `ComponentModel.Serialization.XmlAwareContractResolver` | Plan décoration-driven : un discriminateur de type par type concret (les enfants polymorphes se reconstruisent dans leur type concret, pas `IChildEntity`) + les propriétés de valeur round-trippables par type (get+set publics, hors `IChildEntity.Parent` — le cycle est rebâti au load). |
| `ComponentModel.Serialization.NodeSurrogate` (+ `PropertySurrogate`) | La forme arborescente sérialisable XML. Projection du graphe vivant vers discriminateur de type + sac de propriétés + enfants récursifs. |
| `ComponentModel.Serialization.MetadataXmlSerializer` | Façade `Serialize` / `Deserialize<T>` : sérialise le graphe en XML indenté ; au load reconstruit l'arbre concret (instanciation par discriminateur, restauration des propriétés de valeur, re-link des `Parent` via `AddChild`). |

## A3-T1 — Filtres metadata-driven (#7265, pépite #19088)

Première tranche de la pépite A3 (object explorer). Port des **filtres** d'
`Aricie.Shared/Libs/Aricie.Core/Components/ComponentModel/Filters/` (l'intégralité du
dossier source, mesurée sur `Aricie.PortalKeeper@master`) vers C# nullable. Logique pure,
aucune dépendance UI — le socle des tris/filtrages metadata-driven que A3-T2
(attributs PropertyEditor) et A3-T3 (pattern explorer) viendront brancher.

| Type | Rôle |
|------|------|
| `ComponentModel.Filters.IFilter` / `IDescriptor` | Contrats : `Match<T>` réflexif + signature CodeDom. |
| `ComponentModel.Filters.FilterExpression` | Expression booléenne composée `FilterInExpression` × And/Or (évaluation left-to-right, court-circuit). |
| `ComponentModel.Filters.SimpleFilter<T>` | Comparaison réflexive d'une propriété contre une valeur (`CodeBinaryOperatorType` : égalité, >, ≥, <, ≤, identité). |
| `ComponentModel.Filters.PredicateFilter<T>` | Prédicat appliqué à une propriété réflexive du contenu. |
| `ComponentModel.Filters.ListFilter<T>` (+ `ScopeOperator`) | Filtre interne appliqué à chaque élément d'une propriété-liste, agrégé Any/All. |
| `ComponentModel.Filters.SimpleComparer` / `SimpleComparer<T>` | Comparateurs réflexifs par propriété + direction, avec variantes à délégués et `IEqualityComparer<T>`. |
| `ComponentModel.Filters.SimpleSorter<T>` / `CustomSorter<T>` / `InvertComparer<T>` | Tris par valeur entière, par délégué, tri inversé. |
| `ComponentModel.Filters.InvariantCharComparer` | Égalité de chars insensible à la casse, culture invariante. |
| `ComponentModel.Filters.ReflectionCache` (internal) | Cache process-wide de `PropertyInfo` par type — remplaçant de `Aricie.Services.ReflectionHelper`. |

Dépendance ajoutée : `System.CodeDom` 8.0.0 (NuGet — les expressions CodeDom ne sont
plus dans le framework partagé net9).

### Écarts mesurés au source VB (détail dans la PR)

Le port corrige cinq défauts de l'original, chacun documenté dans le code et la PR :
branches inversées de `FilterExpression.GetCodeExpression` (Count 0/1), lecture de la
propriété-liste sur le filtre au lieu du contenu (`ListFilter`), filtre interne appliqué
au contenu au lieu des éléments, mutation d'une expression CodeDom en cache partagé
(`SimpleFilter` — corruption cross-instance), liste vide non-vraie pour `All`
(vacuité). Le chemin Workflow Foundation (`System.Workflow.Activities.Rules`) est
abandonné : le namespace n'existe pas sur net9 et la méthode était inatteignable.

## Build & tests

```bash
dotnet build dotnet/MyIA.AI.Shared/MyIA.AI.Shared.sln -c Release
dotnet test dotnet/MyIA.AI.Shared/MyIA.AI.Shared.sln -c Release
```

Solution `dotnet/MyIA.AI.Shared/MyIA.AI.Shared.sln` (socle-only : lib + tests, logée dans
le socle depuis #13751 fenêtre 2) pour un build/test isolé,
sans tirer `MyIA.AI.Notebooks`. La solution du socle .NET `dotnet/MyIA.CoursIA.sln`
référence déjà le projet lib.

## A1+ — Hiérarchie de providers : 3 stratégies de découverte (#7265)

Complément de l'ancre A1. Pose les deux autres stratégies de découverte de la famille de
providers `Aricie.Shared`, afin que `ReflectedProviderContainer` (décoration) ne soit plus
seul : `SimpleProviderContainer` (enregistrement explicite plat) et `AutoProviderContainer`
(convention de nommage/namespace). Les trois partagent le contrat de lecture
`IProviderContainer` et le classifieur `ProviderModel` — un consommateur demande des types
sans se coupler au mode de découverte.

| Type | Rôle |
|------|------|
| `ComponentModel.Providers.IProviderContainer` | Contrat de lecture commun (catégories, `Containers`, `ChildEntities`, `SimpleEntities`, `Mergeables`). |
| `ComponentModel.Providers.ProviderModel` | Classifieur partagé (internal) : répartit un set de types en catégories + buckets marqueurs, tolérant aux types non chargeables. |
| `ComponentModel.Providers.SimpleProviderContainer` | Découverte par **enregistrement explicite** : `Register<T>("cat")` (aucune réflexion, aucune décoration). Un type peut être filé sous plusieurs catégories. |
| `ComponentModel.Providers.AutoProviderContainer` | Découverte par **convention** : `Func<Type, string?>` (suffixe de nom, segment de namespace…). `null` exclut le type. |

### Contrat 3 stratégies, 1 surface de lecture

```csharp
using MyIA.AI.ComponentModel.Providers;

// Décoration (A1) — un attribut suffit.
IProviderContainer reflected = ReflectedProviderContainer.FromAssembly<PaymentGateway>();

// Enregistrement explicite (A1+) — aucun attribut requis.
IProviderContainer simple = new SimpleProviderContainer()
    .Register<PaymentGateway>("Payment")
    .Register<ContentFolder>("Content");

// Convention (A1+) — règle de nommage, zéro attribut.
IProviderContainer auto = AutoProviderContainer.FromAssembly<PaymentGateway>(
    t => t.Name.EndsWith("Gateway") ? "Payment" : null);

// Même surface de lecture quel que soit le mode.
reflected["Payment"]; simple["Payment"]; auto["Payment"];
```

## Tranches livrées (mergers 2026-07-21)

Pipeline A1→A2 absorbé par 4 PRs mergées le 2026-07-21, dans cet ordre. Chaque PR
a livré ses primitives + sa batterie de tests xUnit ; **48/48 tests PASS** sur la
solution `dotnet/MyIA.AI.Shared/MyIA.AI.Shared.sln` (couvrant les 4 tranches). Cette section sert
d'**index de traçabilité** pour quiconque navigue vers le socle depuis #7265
ou la pépite dispatch #8031 (déjà livrée avant sa création, voir note).

| Tranche | PR | Merged | Primitives livrées | Tests |
|---------|----|--------|--------------------|-------|
| **A1** ancre | [#7653](https://github.com/jsboige/CoursIA/pull/7653) | 2026-07-21 | 6 (`MainCategory`/`AttributeContainer` attrs + `IChildEntity`/`ISimpleEntity`/`IMergeable` + `ReflectedProviderContainer`) | 12 |
| **A1+** providers | [#7669](https://github.com/jsboige/CoursIA/pull/7669) | 2026-07-21 | 4 (`IProviderContainer`, `ProviderModel`, `SimpleProviderContainer`, `AutoProviderContainer`) | 18 |
| **A2** JSON | [#7661](https://github.com/jsboige/CoursIA/pull/7661) | 2026-07-21 | 2 (`MetadataContractResolver`, `MetadataJsonSerializer`) | 9 |
| **A2+** XML | [#7677](https://github.com/jsboige/CoursIA/pull/7677) | 2026-07-21 | 3 (`XmlAwareContractResolver`, `NodeSurrogate`, `MetadataXmlSerializer`) | 9 |

Vérification locale : `dotnet build dotnet/MyIA.AI.Shared/MyIA.AI.Shared.sln -c Release` (0 warning,
0 error) + `dotnet test dotnet/MyIA.AI.Shared/MyIA.AI.Shared.sln -c Release --no-build` (48/48 PASS).

> **Note** : la pépite dispatch **#8031** (« A1 socle + tests xUnit ») a été
> ouverte le 2026-07-22T20:13Z — **6h après** que les 4 PRs ci-dessus aient été
> mergées. La substance est intégralement livrée ; l'issue peut être fermée
> (coordinateur, règle worker #1502 — un worker ne ferme JAMAIS les issues).

## B2-T1 — Noyau propositionnel PL (#7265, #23584)

Première tranche du **volet B2** (port du patrimoine `Logic.cs`). Elle livre le noyau
**propositionnel** en C# nu, sous `Search/Logic/Propositional/`, sur la surface que le
wrapper Aricie expose — la base de connaissances `PLKbInfo` devient
`PlKnowledgeBase`, et `PLKbInferProcedureInfo` devient `PlKbInferProcedureInfo`.

| Élément | Rôle |
|---------|------|
| `PlFormula` et ses noeuds | arbre syntaxique (`PlAtom`, `PlNot`, `PlAnd`, `PlOr`, `PlImplies`, `PlBiconditional`), évaluation sous affectation totale |
| `PlParser` | syntaxe du chapitre 7 d'AIMA : `~` `&` `\|` `=>` `<=>`, plus `!` `->` `<->` ; erreur positionnée, jamais de formule approximative |
| `PlCnf` | mise sous forme normale conjonctive (élimination, négation normalisée, distribution), clauses tautologiques écartées |
| `PlKnowledgeBase` | phrases, clauses, satisfaction |
| `PlInference` | les sept procédures : `TTEntails`, `Resolve`, `PLFCEntails`, `DPLLEntails`, `DPLLSatisfiable`, `WalkSatKb`, `WalkSatPredicate` |

Chaque procédure publie son **coût mesuré** et son **unité** (`lignes de table de
verite`, `resolvantes derivees`, `symboles inferes`, `tentatives de branchement DPLL`,
`flips`) : c'est ce qui les rend
falsifiables entre elles, et pas seulement correctes. Une conséquence mesurée : sur
une base insatisfiable, `DPLLEntails` ne prend **aucune** décision quand
`DPLLSatisfiable` en prend, parce que la négation de la requête est elle-même une
clause unitaire qui propage. `WalkSAT` rend `Unknown` et jamais `No` quand il échoue :
une recherche locale qui n'aboutit pas ne prouve pas l'insatisfiabilité.

**Hors de cette tranche**, et pour des raisons écrites dans #23584 : FOL (point de
décision n°1 de #21909), `Probability.cs` (n°2), `Neural.cs` (n°3). `PLFCEntails` y
était aussi reportée — sa sémantique derrière `aima-core.dll` n'était pas établie.
Elle est livrée depuis (#21909) : la lecture du wrapper Aricie
(`Libraries/AI/Logic.cs`, l.126-127) montre l'appel
`new PLFCEntails().plfcEntails(kb, new PropositionSymbol(predicate))`, ce qui fixe la
requête à **un symbole** et le rendu à un booléen. Le port suit la fig. 7.15 d'AIMA
(agenda + compteurs de prémisses), publie son coût en `symboles inferes`, et déclare
son domaine au lieu de conclure hors de lui : sur clauses définies il est complet
(verdict `Yes`/`No` prouvés), et une clause sans littéral positif (contrainte) ou à
plusieurs positifs fait lever la procédure.

Vérification locale du 2026-11-01 : `dotnet test dotnet/MyIA.AI.Shared.Tests` —
**436/436 PASS** sur la suite complète, dont 39 témoins pour cette tranche.

Vérification locale du 2026-11-06 : `dotnet test dotnet/MyIA.AI.Shared.Tests` —
**487/487 PASS** sur la suite complète, dont 30 témoins `PlInferenceTests`
(10 pour `PLFCEntails`).

## B2-T2 — Noyau du premier ordre FOL (#7265, #24320)

Deuxième tranche du volet B2 : le premier ordre, sous `Search/Logic/FirstOrder/`.
Le point de décision n°1 de #21909 (KB AIMA + vrai solveur) est tranché ici :
la famille de résolution ne réimplémente pas un prouveur, elle **ancre** les
phrases sur le domaine fini et délègue la décision de satisfiabilité à
l'**organe Z3.Linq** du sous-module `SymbolicAI/SolveursSMT/Z3.Linq` (références
`.deploy`, gitlink épinglé — cf `MyIA.AI.Shared.csproj`).

| Élément | Rôle |
|---------|------|
| `FolTerm` / `FolFormula` | termes (variable, constante, fonction) et formules (prédicat, connecteurs, quantificateurs), variables libres |
| `FolParser` | syntaxe du chapitre 9 d'AIMA : `FORALL`/`EXISTS`, `AND OR NOT => <=>` et synonymes `& \| ~ -> <->` ; convention de casse (minuscule = variable) ; erreur positionnée |
| `FolDomain` | `FolDomainInfo` Aricie : constantes + déclarations `Predicat/arite` |
| `FolKnowledgeBase` | `FolKbInfo` Aricie : phrases, domaine, procédure ; clauses définies (les phrases non définies ne participent pas au chaînage) |
| `FolInference` | les cinq procédures de l'enum Aricie : `FCAsk`, `BCAsk` (chaînage AIMA en C# nu), `OTTERLikeTheoremProver`, `ModelElimination`, `TFMResolution` (pont Z3) + `NaiveEntails` (vérificateur indépendant) |
| `Unify` / `Substitution` | unification AIMA avec occurs-check, composition des substitutions |

Le pont Z3 (`Z3Entails`) traite `KB ∧ ¬∃(variables libres de la question)` :
chaque quantificateur devient itération sur les constantes (`∀` conjonction,
`∃` disjonction), chaque atome un booléen symbolique d'un théorème
`Theorem<FolGrounding>` ; l'entraînement est l'insatisfiabilité rendue par
`TrySolve == false`. **Limites honnêtes, documentées dans le code** : phrases
relationnelles (pas de fonctions dans l'ancrage — le chaînage les accepte) ;
toute constante d'une phrase doit être déclarée au domaine (garde nommant la
constante : les quantificateurs n'itèrent que les constantes déclarées, une
constante silencieuse fabriquerait un ancrage amputé) ; le chaînage arrière
borne sa profondeur à 16 — un non-démontré au-delà, désaccord avec Z3 épinglé
par un témoin dédié.

Chaque procédure publie son **coût mesuré** et son **unité** (faits ajoutés,
sous-buts explorés, atomes ancrés + contraintes, affectations essayées) : les
quatre chemins sont falsifiables entre eux sur la **même** instance. Témoin de
discrimination mesuré (chaîne de cinq prédicats binaires, 20 atomes ancrés,
même entraînement) : **Z3 26 contraintes / 40 ms** contre **naïve 1 048 576
affectations / 2 432 ms** — et la naïve refuse honnêtement au-delà de 24
atomes (seuil recalibré : 2^24 affectations ≈ 40 s au plafond).
Le chaînage arrière garde une garde anti-cycles (buts sols) + borne de
profondeur : une KB cyclique termine par un échec.

Vérification locale du 2026-11-02 : `dotnet test dotnet/MyIA.AI.Shared.Tests` —
**477/477 PASS** sur la suite complète, dont 36 témoins pour cette tranche.

## Tranches suivantes (hors cette ancre)

- **A3-T2** — Attributs PropertyEditor (le vocabulaire metadata renderer-agnostique complet).
- **A3-T3** — Pattern explorer (AdvancedGridView/PropertyEditor en pattern sur surface moderne — design-gate sur la surface de rendu avant d'ouvrir).

## Références

- EPIC **#7265** — index de la pompe patrimoine Aricie.
- `See #7265`.
