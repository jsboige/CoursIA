# Neurones — du neurone au cerveau entier

Sous-série **Neuro** de la série Bio (`SciencesCalcul/Biologie/`), issue de l'Epic origami
[#29936](https://github.com/jsboige/CoursIA/issues/29936). Elle prolonge le pli P5 « Neurones »
de [#28135](https://github.com/jsboige/CoursIA/issues/28135) jusqu'au cerveau entier :
populations, signaux, information échangée entre régions, cartes corticales.

Chaque carnet tient le contrat des cinq points : **Modèle** · **Calcul** · **Contrôle
indépendant** · **Contre-témoin** · **Statut** (mesuré, cité ou ouvert). Les données réelles
n'entrent qu'avec leur provenance et leur licence vérifiées ; sinon, simulation.

## Comment lire ce README

Le principe [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture)
à la racine du dépôt distingue plusieurs entrées :

- **Vous découvrez** : prenez les carnets dans l'ordre des plis, du neurone seul
  ([Neurones-01](Neurones-01-Le-Neurone-Python.ipynb)) à la population et au motif
  ([Neurones-02](Neurones-02-Populations-et-Motifs-Python.ipynb)), puis la mesure d'un signal
  cérébral ([Neurones-03](Neurones-03-Signaux-et-Complexite-Python.ipynb) · [jumeau Rust](Neurones-03-Signaux-et-Complexite-Rust.ipynb)), ce qu'un spectre et des
  avalanches disent d'un réseau ([Neurones-03b](Neurones-03b-Spectre-Aperiodique-et-Criticite-Python.ipynb)) et l'information
  échangée entre deux régions ([Neurones-04](Neurones-04-Information-entre-Regions-Python.ipynb)).
  [Neurones-10](Neurones-10-Representations-et-Decodage-Python.ipynb) se lit après Neurones-03 :
  il passe aux enregistrements réels et à un modèle de fondation.
- **Vous approfondissez** : chaque carnet annonce ses statuts — **mesuré** (en simulation ou sur enregistrement),
  **cité** d'une source archivée, **ouvert** — et la section « Approfondissements » ci-dessous
  indique ce qui existe au-delà.
- **Vous cherchez les questions ouvertes** : elles sont écrites en fin de carnet, sans résultat
  prétendu. Neurones-10 utilise des enregistrements publics de volontaires, sans prétention
  clinique ; les autres carnets simulent leurs données.

## Carnets

| Carnet | Pli | Question | Ce qu'on y apprend |
|---|---|---|---|
| [01 — Le neurone en Python](Neurones-01-Le-Neurone-Python.ipynb) | N1 | Comment modéliser l'excitabilité et le seuil d'un neurone ? | Trois modèles du neurone sous Brian2 — Hodgkin-Huxley, FitzHugh-Nagumo et integrate-and-fire — et ce que chacun garde : le potentiel d'action et ses phases, le plan de phase (isoclines, point fixe), l'intégration du courant. Le contre-témoin balaie le courant soutenu et confronte la rhéobase de Hodgkin-Huxley au point de Hopf de FitzHugh-Nagumo : la réduction préserve le caractère excitable, pas les valeurs quantitatives. |
| [02 — Populations et motifs](Neurones-02-Populations-et-Motifs-Python.ipynb) | N2 | Comment des millions de neurones forment-ils des motifs ? | Trois échelles du couplage local excitation/inhibition : Wilson-Cowan (trois états stationnaires, hystérésis, cycle limite dont la fréquence croît avec l'entrée), l'instabilité de Turing sur une nappe corticale (longueur d'onde prédite par la relation de dispersion, confrontée à la FFT du motif simulé), l'attacteur en anneau (la bosse persiste sans entrée et suit la direction de la tête). Chaque instrument a son contre-témoin : sans couplage latéral aucun motif n'émerge, et à degrés conservés mais connexions mélangées la bosse s'effondre — c'est la localité du couplage qui fait la structure. Le cadre de symétrie $SE(2)$ de Bressloff et al. est cité, non reconstruit. |
| [03 — Signaux et complexité](Neurones-03-Signaux-et-Complexite-Python.ipynb) | N3 | Comment mesurer la richesse d'un signal cérébral ? | Deux estimateurs calibrés sur des signaux simulés dont la complexité est connue par construction : la complexité de Lempel-Ziv (par compression) et la dimension fractale de Higuchi (par rugosité multi-échelle). Le contre-témoin est un second estimateur, la pente du spectre de puissance : les deux convergent sur les browniens fractionnaires, et le spectre sort de son régime sur un signal lisse ou un bruit blanc — le domaine de validité de chaque instrument est consigné, l'écart est rapporté et non moyenné. |
| [03b — Spectre apériodique et criticité](Neurones-03b-Spectre-Aperiodique-et-Criticite-Python.ipynb) | N3 (suite) | Que peut-on conclure sur un réseau à partir de la pente de son spectre, de ses avalanches et de son rapport de branchement ? | Séparer le fond d'un spectre de ses rythmes avec `fooof`, puis constater qu'une seule relaxation rend des « pentes » différentes selon la bande. Un réseau à seuil dont le rapport de branchement est connu suit la loi exacte des tailles d'avalanches ; vu à 10 %, il paraît loin d'être critique à un estimateur à un seul retard, et retrouve sa vraie valeur avec plusieurs retards. Le contre-témoin est une population **sans aucune connexion** qui rend les mêmes nombres : seule une intervention, ajouter des activations et compter les suivantes, la distingue du réseau. |
| [04 — Information entre régions](Neurones-04-Information-entre-Regions-Python.ipynb) | N4 | Que s'échangent deux régions cérébrales — et comment distinguer ce qu'elles partagent, ce que chacune porte seule, et ce que seule leur combinaison porte ? | La décomposition partielle de l'information (PID) sur des distributions exactes à vérité de construction (XOR, copie, information propre, indépendance) : redondance, information propre et synergie, avec la redondance $I_{\min}$ de Williams & Beer recalculée à la main sans `dit` comme contrôle indépendant. Puis la décomposition intégrée (ΦID) sur processus couplés : chaque atome attendu est rendu et la somme égale l'information mutuelle décalée recalculée par l'organe ICT. Le contre-témoin par échantillonnage retrouve une synergie nulle sur processus découplés ; le cas `copie_de_soi` montre que la répartition dépend de la règle de double redondance, le total non. Les résultats de Luppi et al. et de Li et al. sont cités, pas rejoués. Une section finale (11) définit la couverture de Markov — l'indépendance conditionnelle nulle $I(\mu; \eta \mid b) = 0$ qui sépare une région interne du reste (Ramstead et al. 2023) — et la mesure sur un modèle exact à cinq états, avec un contournement direct comme contre-témoin. |
| [10 — Représentations et décodage](Neurones-10-Representations-et-Decodage-Python.ipynb) | N10 | Que lit-on dans les représentations d'un modèle de fondation du cerveau qu'on ne lisait pas déjà dans le signal ? | Décoder « visage célèbre ou image brouillée » à partir d'une seconde de MEG réelle (OpenNeuro ds000117, un participant), avec une sonde linéaire testée sur une acquisition entière tenue à l'écart. Le signal brut atteint 0,81 ; les jetons d'Universal Brain Model, poids figés, 0,70, comme le même réseau aux poids tirés au hasard. Moyenner tous les jetons efface tout. Deux contre-témoins, réseau au hasard et étiquettes mélangées, montrent la différence entre « mieux que le hasard » et « grâce à l'entraînement ». |

## Approfondissements

- **La série parente.** [Biologie](../README.md) porte le parcours « Bio & Médecine » : elle
  situe Neurones parmi ses sous-séries voisines, [Dynamiques](../Dynamiques/README.md),
  [Évolution](../Evolution/README.md), [Séquences](../Sequences/README.md) et
  [Structures](../Structures/README.md), dont les carnets appliquent le même contrat des cinq
  points à d'autres objets du vivant.
- **Les instruments déjà portés par la série ICT.** [Neurones-03](Neurones-03-Signaux-et-Complexite-Python.ipynb)
  prépare, sans les dupliquer, les grappes `ICT-36c` (pont Higuchi / Lempel-Ziv) et `ICT-36f`
  (spectre apériodique, `specparam`), qui existent dans
  [IIT/ICT-Series/lentilles](../../../IIT/ICT-Series/lentilles/). [Neurones-04](Neurones-04-Information-entre-Regions-Python.ipynb)
  appelle l'organe `ict.signaling_convention.mutual_information` dont le carnet de référence est
  [ICT-26 Signaling Convention](../../../IIT/ICT-Series/ICT-26-SignalingConvention-Python.ipynb) ;
  la PID et le ΦID, absents de la série ICT, sont confiés à la bibliothèque `dit`.
  [Neurones-03b](Neurones-03b-Spectre-Aperiodique-et-Criticite-Python.ipynb) renvoie aux
  grappes ICT-36, qui emploient des instruments voisins, et à
  [ICT-04c](../../../IIT/ICT-Series/ICT-04c-ScaleFreeSignatures-Python.ipynb), qui teste une loi
  de puissance sur les avalanches d'un arbre de branchement abstrait. Il y ajoute un réseau
  dont chaque connexion est connue : on peut l'observer en partie, puis intervenir dessus.
- **La bibliothèque ajoutée par Neurones-03b.** `pip install fooof`, en plus de NumPy, SciPy et
  Matplotlib ; un processeur ordinaire suffit.
- **Ce qui reste ouvert.** La dynamique tirée d'un connectome (pli N7) est annoncée par les
  carnets et n'a pas encore de feuille dans ce dossier. Neurones-03b montre pourquoi observer ne
  suffit pas à dire qu'un réseau est critique ; il ne dit rien du cerveau. Les « cartes
  corticales » annoncées en introduction n'ont pas de carnet dédié : la nappe corticale de
  Neurones-02 (instabilité de Turing, cadre de symétrie de Bressloff et al.) en est la première
  approche.
- **Les sources.** Le présent README renvoie à l'Epic origami
  [#29936](https://github.com/jsboige/CoursIA/issues/29936) et au pli P5
  [#28135](https://github.com/jsboige/CoursIA/issues/28135) ; les carnets nomment leurs sources
  (article, grappe ICT) et distinguent ce qui est mesuré de ce qui est cité.
