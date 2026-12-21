# 17 — Multi-agent : self-play et information asymétrique

[↑ GameTheory](../README.md) · [Entrée : capstone 17](../GameTheory-17-MultiAgent-RL-Python.ipynb) · [C#](../GameTheory-17-MultiAgent-RL-CSharp.ipynb)

Cette sous-série prolonge le capstone [17 — Apprentissage multi-agent](../GameTheory-17-MultiAgent-RL-Python.ipynb) (self-play, fictitious play, NFSP, PSRO, introduction à AlphaZero) sur deux arcs. Le premier, **17b→17f**, approfondit l'information asymétrique : les modèles fondateurs (Akerlof, Spence, Rothschild–Stiglitz, Wilson–Miyazaki), leurs certificats Lean, la persuasion bayésienne, puis la lecture du marché comme bilan d'espérances. Le second, **17g**, ramène le self-play du capstone vers le framework PettingZoo.

Le carnet 17g occupe la sixième lettre de la chaîne : la descente en sous-série (règle d'accrétion §4ter) évite d'ouvrir un palier 24 orphelin alors que le contenu prolonge directement le self-play du 17.

## Comment lire ce README — que connaît chaque joueur ?

Dans l’apprentissage par confrontation à soi-même, les partenaires changent à mesure qu’ils apprennent. Dans un marché, ils peuvent déjà différer avant la première interaction, parce que l’un connaît une caractéristique que l’autre ignore. Dans les deux cas, dessinez séparément l’état réel du monde et ce que chaque agent reçoit avant de choisir son action. Cette distinction permet de passer du calcul d’un équilibre à l’évaluation de ce qu’un joueur peut apprendre ou révéler.

Pour aborder la série depuis [l’apprentissage par renforcement](../../ML/ApprentissageParRenforcement/README.md), commencez par le [dilemme du prisonnier en jeu contre soi-même](GameTheory-17g-SelfPlay-Tabulaire-vers-PettingZoo-Python.ipynb). Relevez les actions tirées selon la politique softmax et comparez la probabilité conjointe de défection au fil des épisodes dans les deux implémentations. Lors du passage à PettingZoo, vérifiez l’ordre des observations et des récompenses. Si un joueur voit le coup courant de l’autre, vous avez modifié le jeu.

## Parcours principal — lecture guidée et prérequis

Le fil relie le capstone 17 aux deux arcs de la sous-série. L'arc information asymétrique (17b→17f) demande le palier 11 (types privés) en plus du 17 ; l'arc self-play (17g) ne demande que le capstone 17.

| Entrée | Ce qu’on y apprend | Prérequis |
|---|---|---|
| Marché et information privée | Dériver les échanges compatibles avec les croyances de l’acheteur, puis dresser le bilan de chaque participant. | Types et probabilités conditionnelles |
| Apprentissage par interaction | Mesurer ce qu’une politique entraînée contre elle-même fait face à une réponse différente. | Valeurs d’action et jeux répétés |

## Approfondissements — du type privé au prix observable

Un vendeur connaît la qualité de son bien. L’acheteur n’observe que le prix et la décision de vendre. Dans [le marché d’Akerlof](GameTheory-17b-Asymmetric-Information-Python.ipynb), une hausse du prix peut changer le groupe qui accepte l’échange, donc la qualité moyenne que l’acheteur doit anticiper. [Le certificat](GameTheory-17c-Lean-Lemons-Certificat-Lean.ipynb) explicite les inégalités à satisfaire simultanément.

Si le vendeur peut envoyer un signal coûteux ou l’acheteur proposer plusieurs contrats, la sélection change de forme. Comparez les conditions du [signal et du filtrage](GameTheory-17d-Lean-Screening-Signaling-Lean.ipynb) à la liberté laissée à l’émetteur en [persuasion bayésienne](GameTheory-17e-Bayesian-Persuasion-Python.ipynb). Dans [le bilan du marché](GameTheory-17f-Market-to-Balance-Sheet-Python.ipynb), retrouvez enfin chaque espérance en pondérant les agents qui participent réellement. Ce calcul explique pourquoi la composition de la clientèle importe autant que le tarif dans [la décision d’assurance](../../Probas/DecisionTheory/README.md).

| Lettre | Notebook | Ce qu'il ajoute | Noyau | Public |
|--------|----------|-----------------|-------|--------|
| 17b | [Information asymétrique](GameTheory-17b-Asymmetric-Information-Python.ipynb) · [C#](GameTheory-17b-Asymmetric-Information-CSharp.ipynb) · [Rust](GameTheory-17b-Asymmetric-Information-Rust.ipynb) | Les modèles fondateurs : Akerlof (marché des citrons), Spence (signal coûteux), Rothschild–Stiglitz (screening), Wilson–Miyazaki | Python · C# · Rust | Licence |
| 17c | [Certificat d'Akerlof en Lean](GameTheory-17c-Lean-Lemons-Certificat-Lean.ipynb) | Le certificat du lake `asymmetric_information_lean` exécuté : seuil de pooling exact, monotonie, spirale de prix | Lean | Recherche |
| 17d | [Screening et signaling en Lean](GameTheory-17d-Lean-Screening-Signaling-Lean.ipynb) | Les autres modules du même lake : non-existence de Rothschild–Stiglitz, intervalle séparateur de Spence et minimalité de Riley, Wilson–Miyazaki, pont bayésien | Lean | Recherche |
| 17e | [Persuasion bayésienne](GameTheory-17e-Bayesian-Persuasion-Python.ipynb) · [C#](GameTheory-17e-Bayesian-Persuasion-CSharp.ipynb) · [Rust](GameTheory-17e-Bayesian-Persuasion-Rust.ipynb) | La concavification évaluée par deux méthodes indépendantes (programme linéaire et enveloppe concave) dont l'accord est vérifié, avec un contrôle négatif | Python · C# · Rust | Recherche |
| 17f | [Du marché au bilan](GameTheory-17f-Market-to-Balance-Sheet-Python.ipynb) · [C#](GameTheory-17f-Market-to-Balance-Sheet-CSharp.ipynb) · [Rust](GameTheory-17f-Market-to-Balance-Sheet-Rust.ipynb) | L'équilibre de marché lu comme un bilan d'espérances : le pont vers la théorie de la décision — capstone de l'arc information asymétrique | Python · C# · Rust | Licence |
| 17g | [Self-play vers PettingZoo](GameTheory-17g-SelfPlay-Tabulaire-vers-PettingZoo-Python.ipynb) | Le self-play tabulaire du dilemme du prisonnier (convergence vers Nash (D,D), falsifiable) porté sur PettingZoo (`ParallelEnv`), l'organe multi-agent de la série RL | Python | Recherche |

## Pour aller plus loin

- **Arc information asymétrique** : les formalisations vivent dans le lake [`asymmetric_information_lean`](../asymmetric_information_lean/README.md) ; 17c et 17d en exécutent les certificats.
- **Arc self-play** : 17g s'appuie sur l'organe multi-agent de la [série RL](../../ML/ApprentissageParRenforcement/README.md) et sur le capstone 17.

[Retour à GameTheory](../README.md) · [Catalogue du dépôt](../../../COURSE_CATALOG.generated.md)
