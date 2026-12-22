# InformationTheory — l'information comme objet calculable

[↑ Hub Information et calcul](../README.md) · [Tous les notebooks](../../../README.md) · [Compression : contracter sans perdre](../Compression/README.md)

Combien d'information transporte une source, combien un canal bruité peut-il en transmettre, et comment approche-t-on cette borne en pratique ? La série fait des questions de Shannon des **objets calculables** : d'abord la mesure (entropie, information mutuelle, capacité d'un canal), puis la correction (distance de Hamming, décodage par syndrome), enfin le réseau, où un seul émetteur vers un seul récepteur ne suffit plus. Tous les calculs s'exécutent sur CPU avec numpy, sans GPU.

L'entrée est accessible avec Python et les probabilités discrètes : l'entropie se construit dès le carnet 01, et chaque carnet suivant introduit les outils qu'il emploie. La série est en cours de constitution : les carnets publiés couvrent la mesure (01 et 01b), la correction (03) et les réseaux (08), et la numération laisse les places des carnets suivants.

## Objectifs

À l'issue du parcours, en exécutant les carnets publiés, vous saurez :

- **Mesurer l'information** (carnet 01) : calculer l'entropie de Shannon, l'entropie conditionnelle, l'information mutuelle, la divergence de Kullback-Leibler, l'inégalité de traitement de l'information et la capacité d'un canal binaire symétrique, sur des distributions concrètes.
- **Mesurer le coût d'une langue** (carnet 01b) : calculer le nombre de bits que paie un caractère d'anglais — pour un modèle de n-grammes qui apprend, pour un modèle qui oublie son contexte, pour les codecs de production — et comparer le tout aux bornes que Shannon publia en 1951.
- **Corriger les erreurs** (carnet 03) : construire la distance de Hamming, la distance minimale d'un code et le budget de détection/correction qu'elle achète, le code de parité, le code de Hamming (7,4) avec décodage par syndrome, et la borne de Hamming qui rend le (7,4) parfait.
- **Raisonner sur les réseaux** (carnet 08) : calculer les régions de capacité au-delà du canal unique — le canal à accès multiple (pentagone), le canal de diffusion dégradé (codage par superposition), le codage de Slepian-Wolf pour des sources corrélées, et le codage réseau par coupe minimale.

Chaque objectif se vérifie par le calcul dans le carnet correspondant (CPU, numpy, sans clé d'API). Les carnets sont autonomes ; la sous-série n'appelle pas de capstone.

## Comment lire ce README — Découverte

Le principe [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) permet de choisir sa profondeur de lecture.

- **Vous découvrez** : suivez les numéros nus. Le 01 fait d'« c'est informatif » un nombre ; le 01b mesure ce que coûte un caractère d'anglais ; le 03 montre ce que la distance d'un code achète ; le 08 étend la mesure aux situations où il y a plusieurs émetteurs, plusieurs récepteurs ou des sources corrélées.
- **Vous creusez un palier** : les exercices vivent dans les carnets eux-mêmes — le régime asymptotique du théorème du codage de canal, la borne de Hamming, le pentagone du canal à accès multiple — et chacun porte un contrôle par le calcul.
- **Vous cherchez des prolongements** : « Pour aller plus loin » relie la série à la compression (l'entropie y est la même grandeur), à la complexité et aux garanties formelles du codage.

À l'issue du parcours, vous saurez calculer l'entropie et la capacité d'une source ou d'un canal, vérifier sur des mots réels le budget de détection et de correction d'un code, et raisonner sur les régions de capacité d'un canal à accès multiple.

## Parcours principal — Découverte et Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Entropie et information mutuelle](InformationTheory-01-Entropie-Et-Information-Mutuelle-Python.ipynb) · [jumeau C#](InformationTheory-01-Entropie-Et-Information-Mutuelle-CSharp.ipynb) | Calculer l'entropie de Shannon, l'entropie conditionnelle, l'information mutuelle, la divergence de Kullback-Leibler, l'inégalité de traitement de l'information et la capacité d'un canal bruité, sur des exemples exécutables. | Découverte ; Python et probabilités discrètes. | Les exercices du carnet : le théorème du codage de canal en régime asymptotique, l'entropie de taux d'une source avec mémoire, l'entropie différentielle ; [01b](InformationTheory-01b-Cout-En-Bits-De-L-Anglais-Python.ipynb) — le coût en bits de l'anglais. |
| 03 | [Code de Hamming et décodage par syndrome](InformationTheory-03-Code-de-Hamming-Et-Decodage-Par-Syndrome-Python.ipynb) · [jumeau C#](InformationTheory-03-Code-de-Hamming-Et-Decodage-Par-Syndrome-CSharp.ipynb) · [jumeau Rust](InformationTheory-03-Code-de-Hamming-Et-Decodage-Par-Syndrome-Rust.ipynb) | Construire en numpy pur la distance de Hamming, la distance minimale et ce qu'elle achète en détection et correction, le code de parité, le code de Hamming (7,4) avec décodage par syndrome, et la borne de Hamming qui le rend parfait. | Licence ; après 01, numpy. | Dans le carnet, le budget d'une distance minimale 3 sur un code de 16 mots, et le pavage exact 16 × 8 = 128 = 2⁷. |
| 08 | [Théorie de l'information des réseaux](InformationTheory-08-Theorie-De-L-Information-Des-Reseaux-Python.ipynb) · [jumeau C#](InformationTheory-08-Theorie-De-L-Information-Des-Reseaux-CSharp.ipynb) | Calculer les bornes de capacité de quatre situations au-delà du canal unique : le canal à accès multiple, le canal de diffusion dégradé, le codage de Slepian-Wolf pour des sources corrélées, le codage réseau et la coupe minimale. | Recherche ; après 01, numpy. | Dans le carnet, le pentagone du MAC binaire, le contrôle de puissance qui atteint la capacité somme du MAC gaussien, et l'XOR du réseau papillon. |

### Le fil qui relie les paliers

Le 01 pose la mesure : l'entropie est le nombre de bits qu'une source produit réellement, l'information mutuelle ce qu'une observation apprend, la capacité la borne supérieure du débit fiable d'un canal. Le 01b revient sur cette mesure avec une question plus dure : l'entropie d'une *langue* entière, non d'une distribution choisie — combien de bits paie un caractère d'anglais, selon que c'est un humain qui devine, un modèle qui a appris, ou un codec qui ne sait rien du texte. Le 03 répond à la question qu'elle laisse ouverte — comment approcher cette borne ? Un code allonge le message pour qu'une poignée d'erreurs du canal devienne détectable, voire corrigible : une distance minimale de 3 détecte 2 erreurs et en corrige 1, et la borne de Hamming montre que le (7,4) ne gaspille aucune place. Le 08 multiplie les objets : avec plusieurs émetteurs, plusieurs récepteurs ou des sources corrélées, la capacité n'est plus un nombre mais une *région* — et le codage réseau montre qu'un relais qui combine les flux obtient ce que le routage ne peut pas.

## Sous-série formelle — détection MIMO par flips (Lean)

La détection MIMO par flips de coordonnées (Papailiopoulos 2026) descend ici avec son lac [`mimo_lean`](mimo_lean/README.md) : la mesure d'information devient prouvée. C'est une sous-série de la série [Lean](../../../SymbolicAI/Lean/README.md) (décision de gradation #17545, 24/09) : l'arc interne va du geste algorithmique nu — la descente et son budget — vers le problème réel et son seuil `2·log N`, puis vers le compagnon formel qui interroge le lac énoncé par énoncé, et se referme sur la digestion : ce que les énoncés valent une fois exécutés à la main.

Les numéros de la table ci-dessous renvoient à l'ancien identifiant de série (`Lean-21c` → `MIMO-01`, `Lean-21` → `MIMO-02`, `Lean-21b` → `MIMO-03` — table de correspondance dans `docs/reference/rename-ledger.tsv`). **Escalier depuis la série principale** : le carnet d'entrée est [Lean-20 — Capstone](../../../SymbolicAI/Lean/Lean-20-Capstone-Digestions-Tao-Python.ipynb) ; la sous-série se referme sur MIMO-04, puis le parcours principal reprend à [Lean-22 — Galois](../../../SciencesCalcul/Mathematiques/Galois/GALOIS-03-Probleme-Inverse-M23-Python.ipynb).

### Parcours principal (MIMO)

| Carnet | Ce qu'on y apprend | Durée |
|---|---|---|
| [MIMO-01-Descente-Budget-Lean-Python](MIMO-01-Descente-Budget-Lean-Python.ipynb) · [jumeau C#](MIMO-01-Descente-Budget-Lean-CSharp.ipynb) | Que la décroissance du coût **borne** le nombre de flips — l'analyse qui fonde le seuil `2·log N`. Le théorème `descent_target_before_ceiling` de `Descent.lean`, la case « décroissance réfutée » (trois variantes qui violent `hstrict`, avec leurs symptômes mesurés), la lecture des sources du lac et la propagation du substrat. Expose `Descent` seul. | 35 min |
| [MIMO-02-Detection-Flips-Lean-Python](MIMO-02-Detection-Flips-Lean-Python.ipynb) | Le problème réel et son seuil : détecter MIMO par flips de coordonnées, simuler la descente et compter les flips, mesurer la probabilité d'échappement du bruit (Monte-Carlo confronté à `e^{−np}`), puis `#check` réels des quatre phases du lac et du converse complet `ml_error_prob_ge_threshold`. Expose `Objective`, `Lmmse`, la glue `Converse`, `Bridge` (partiel) et `NormTails`. | 45 min |
| [MIMO-03-Converse-Native-Lean](MIMO-03-Converse-Native-Lean.ipynb) | Le lac **importé et exécuté** dans un kernel Lean 4 réel : la frontière SLT exhibée par `#check` (ce qui est prouvé ici vs emprunté à `YuanheZ/lean-stat-learning-theory`), puis chaque module visité énoncé par énoncé et sondé par `#print axioms`. C'est le seul carnet qui montre le lac en entier. | 40 min |
| [MIMO-04-Capstone-Digestion-Python](MIMO-04-Capstone-Digestion-Python.ipynb) · [jumeau C#](MIMO-04-Capstone-Digestion-CSharp.ipynb) | Ce que valent les énoncés une fois exécutés à la main sur une instance réelle : les cinq faits de `Descent.lean` vérifiés un par un (le coût **entier** est ce qui rend `run_length_le_cost` vraie), le témoin d'échec `DescentFailure` exhibé sur un canal identité sans bruit (la règle stricte n'accepte aucun flip, la règle relâchée cycle de période 2), la borne de queue de `NormTails` vérifiée par Monte-Carlo, le seuil `√(2·log(2N/ε))` dérivé du union bound, et la **surface du lac recomptée depuis les sources** — où l'organe canonique rend `56` pour `57` déclarations, son motif de nom s'arrêtant au premier caractère grec. | 35 min |

### Comment lire ce parcours (MIMO)

Le parcours canonique est **MIMO-01 → MIMO-02 → MIMO-04** : 01 est autonome (`Descent.lean` n'a aucune dépendance Mathlib, le build est court, et la descente s'y lit sans prérequis formel), 02 apporte le problème et son seuil, 04 digère les énoncés — [en Python](MIMO-04-Capstone-Digestion-Python.ipynb) comme dans son [jumeau C#](MIMO-04-Capstone-Digestion-CSharp.ipynb), qui fait le même geste sur le noyau .NET. Pour qui veut le lac complet, 03 s'intercale après 02 : c'est la lecture de référence, celle où chaque module est interrogé, plutôt qu'un jalon.

MIMO-02 et MIMO-03 supposent les tactiques et Mathlib du tutoriel de la série principale (numéros 1 à 6) et une disposition à lire des énoncés Lean. MIMO-04 ne demande, dans sa version Python, que Python et NumPy, et son jumeau C# le noyau `.net-csharp` (.NET 9) à la place : ce sont les deux carnets de sortie, lisibles après n'importe lequel des trois.

**Statut du lac** : `mimo_lean` est **sorry-free** (baseline 0), sûr par les deux gates CI — build et intégrité de preuve (matrice `lean-ci-matrix.yml`, entrée `mimo` de `scripts/lean/ci_lakes.json` depuis #13751 — cibles dérivées au runtime, siblings i18n inclus). Il compose avec un lake externe vérifié (`YuanheZ/lean-stat-learning-theory`, épinglé via le fork `jsboige/lean-stat-learning-theory`) : la concentration de Lipschitz et Hanson–Wright sont empruntées, tout le reste — l'instanciation MIMO, le converse chi-carré, le pont vers l'erreur ML — est prouvé ici. Détail des phases et des énoncés : [`mimo_lean/README.md`](mimo_lean/README.md).

## Approfondissements — Recherche

Les approfondissements de ce parcours vivent dans les carnets eux-mêmes : chaque palier s'achève sur des exercices dont les énoncements portent la question suivante.

- **01** ouvre plusieurs fronts : pourquoi la capacité est une borne de régime asymptotique, pourquoi les corrélations font baisser l'entropie par symbole (entropie de taux), et pourquoi l'entropie différentielle peut être négative.
- **01b** ouvre le versant empirique de la série : ce que coûte un caractère d'anglais, mesuré sur un texte publié dont l'empreinte est vérifiable, avec le prix de l'oubli du contexte et le témoin i.i.d. qui prouve que le gain vient des dépendances — et la question du codage réel, confiée à la série Compression.
- **03** prépare les codes réels : les codes cycliques, Reed-Solomon et BCH (ceux des disques, des QR et de la 5G), puis les LDPC et turbo qui approchent la capacité de Shannon — la direction que la série annonce pour ses carnets suivants.
- **08** s'achève sur des exercices sur les régions MAC (atteignabilité d'un point du pentagone, choix du coefficient de contrôle de puissance) et annonce un carnet sur la sécurité au sens de l'information (canal wiretap, accord de clé secrète).

## Installation — Découverte et pratique

Utiliser un noyau Python 3.10 ou ultérieur dans un environnement virtuel, avec NumPy. Les carnets n'emploient que numpy et la bibliothèque standard, à une exception près : le codec zstd du 01b est optionnel — `pip install zstandard`, ou Python 3.14 et plus qui fournit `compression.zstd` ; sans lui, le carnet le signale et les autres codecs restent mesurés. Les expériences tournent sur CPU, sans clé d'API. Les instructions générales sont dans les [commandes de référence](../../../../docs/reference/common-commands.md).

Commencer par [01](InformationTheory-01-Entropie-Et-Information-Mutuelle-Python.ipynb), puis recalculer l'entropie d'une distribution de son choix. Le [01b](InformationTheory-01b-Cout-En-Bits-De-L-Anglais-Python.ipynb) lit un corpus anglais versionné dans le dépôt ([`data/alice_en.txt`](data/alice_en.txt), *Alice's Adventures in Wonderland*, 1865, domaine public) : il ne télécharge rien, et l'empreinte `sha256` du corpus est imprimée par le carnet lui-même. Le [08](InformationTheory-08-Theorie-De-L-Information-Des-Reseaux-Python.ipynb) est autonome : il redéfinit les fonctions qu'il emprunte au 01 pour s'exécuter seul.

## Pour aller plus loin — Recherche

- [Compression](../Compression/README.md) partage la même mesure : les codes préfixes s'y construisent contre l'entropie que le 01 calcule, et le critère MDL y paie le modèle en plus des données.
- [Complexity](../Complexity/README.md) mesure le coût de **calculer** les objets que cette série mesure — la complexité de Kolmogorov y apparaît comme miroir de la compression.
- [SignalProcessing](../SignalProcessing/README.md) calcule la capacité du canal **continu** : son carnet 04 mesure la bande passante et le rapport signal sur bruit d'un canal simulé et vérifie la formule de Shannon-Hartley, `C = B·log₂(1 + S/N)`, là où le 01 d'ici calcule celle du canal binaire symétrique, `C = 1 − H_b(δ)`. Le même carnet mesure aussi l'écart entre la capacité et le débit d'une transmission sans codage, l'écart que les codes du 03 viennent combler.
- [Cryptography](../Cryptography/README.md) change la nature du canal : le tiers ne dégrade plus le message, il l'observe. Son carnet sur le post-quantique y construit un chiffrement à base de codes (McEliece), qui renvoie au code de Hamming du 03 ; la sécurité au sens de l'information qu'annonce le 08 (canal *wiretap*) est le pont entre les deux séries.
- [Information quantique](../../Physique/InformationQuantique/README.md) transporte l'entropie et le codage aux états quantiques.

## Ressources — tous niveaux

Les carnets citent les références au fil des constructions : Shannon, *A Mathematical Theory of Communication* (1948) et Cover–Thomas, *Elements of Information Theory* (2ᵉ éd., 2006) en [01](InformationTheory-01-Entropie-Et-Information-Mutuelle-Python.ipynb) ; El Gamal et Kim, *Lecture Notes on Network Information Theory*, copie archivée au gisement, citée page à page en [08](InformationTheory-08-Theorie-De-L-Information-Des-Reseaux-Python.ipynb) ; Shannon, *Prediction and Entropy of Printed English*, Bell System Technical Journal 30-1 (1951), p. 50-64, exemplaire archivé au gisement, dont le [01b](InformationTheory-01b-Cout-En-Bits-De-L-Anglais-Python.ipynb) cite les bornes page à page.

[Retour au hub](../README.md) · [Catalogue du dépôt](../../../../COURSE_CATALOG.generated.md)
