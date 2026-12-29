# Actuariat — fixer un prix, tenir une réserve, choisir ce qu’il faut savoir

[↑ Théorie de la décision](../README.md)

Un questionnaire à 15 € aide à distinguer les candidats les plus exposés au risque. Dans le scénario de départ, l’assureur pourrait pourtant le supprimer sans changer une seule décision de souscription. À l’inverse, un examen à 90 € mérite qu’on le paie. Comment donner un prix à ce que l’on apprend ?

La réponse dépend du tarif que l’on s’engage à proposer. Pour le construire, on suit deux portefeuilles. En automobile, les sinistres sont fréquents et relativement légers. En responsabilité civile médicale, une année calme peut précéder une indemnisation très lourde. Un jeune cabinet médical pose une difficulté supplémentaire. Avec trois ans d’historique, quelle part de son expérience faut-il retenir et quelle part emprunter au reste de la profession ?

Les données sont simulées. On connaît donc le coût moyen que le tarif cherche à retrouver et on peut mesurer l’erreur commise. Ce parcours de master suppose l’utilité espérée et l’inférence bayésienne. Il introduit le vocabulaire de l’assurance à mesure des décisions. [L’étude de cas de DecPyMC](../DecPyMC/DecPyMC-08-Actuariat-Capstone-Python.ipynb) en donne une première vue d’ensemble.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Le tableau suit les décisions de l’assureur. Les approfondissements expliquent d’où viennent les chiffres.

- **Vous découvrez** le métier en suivant le [parcours principal](#parcours-principal--master). Après 01, vous pouvez aussi passer directement à la question du capital en 04.
- **Vous creusez un palier** en ouvrant les [expériences détaillées](#approfondissements--master). Pour 01 à 03, comparez les sorties Python et C# en tenant compte des différences entre échantillons.
- **Vous cherchez la recherche en cours** dans [Pour aller plus loin](#pour-aller-plus-loin--recherche), du diagnostic d’inférence aux réactions du marché.

## Parcours principal — Master

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | Prime pure et chargement · [Python](Actuariat-01-Prime-Pure-Chargement-Python.ipynb) · [C#](Actuariat-01-Prime-Pure-Chargement-CSharp.ipynb) · [Rust](Actuariat-01-Prime-Pure-Chargement-Rust.ipynb) | Passer du coût attendu au prix proposé et observer qui reste assuré à ce prix. | Master | [Le risque et le tarif](#autour-de-01--de-la-perte-au-prix) |
| 02 | Fréquence et sévérité · [Python](Actuariat-02-Freq-Sev-Hierarchique-Python.ipynb) · [C#](Actuariat-02-Freq-Sev-Hierarchique-CSharp.ipynb) · [Rust](Actuariat-02-Freq-Sev-Hierarchique-Rust.ipynb) | Estimer séparément le nombre de sinistres et leur montant lorsque les historiques sont inégaux. | Master, modèles hiérarchiques | [Les effets de la mutualisation](#autour-de-02--emprunter-de-linformation) |
| 03 | Crédibilité actuarielle · [Python](Actuariat-03-Actuarial-Credibility-Python.ipynb) · [C#](Actuariat-03-Actuarial-Credibility-CSharp.ipynb) · [Rust](Actuariat-03-Actuarial-Credibility-Rust.ipynb) | Calculer le poids accordé à l’expérience d’un groupe et repérer les cas où le rapprochement de la moyenne lui nuit. | Master, après 02 | [Le groupe atypique](#autour-de-03--pondérer-lexpérience) |
| 04 | [Ruine et capital](Actuariat-04-Ruine-Lundberg-Python.ipynb) | Suivre les réserves au fil des mois et choisir un capital selon l’horizon à couvrir. | Master, processus de Poisson composé | [Le premier passage sous zéro](#autour-de-04--traverser-les-mauvaises-années) |
| 05 | [Information et souscription](Actuariat-05-Valeur-Info-Souscription-Python.ipynb) | Comparer ce qu’un signal rapporte en modifiant la décision à ce qu’il coûte par candidat. | Master, règle de Bayes | [Le seuil de refus](#autour-de-05--payer-pour-changer-de-décision) |

## Approfondissements — Master

### Autour de 01 — De la perte au prix

Un assuré hésite entre un gain aléatoire de 1 300 € en moyenne et un gain certain de 1 289,10 €. Dans l’exemple, les deux perspectives lui procurent la même utilité. Les 10,90 € d’écart mesurent sa **prime de risque**. Pour chiffrer le contrat, l’assureur pose une autre question. Combien devra-t-il verser en moyenne ?

La **prime pure** annuelle par assuré vaut ici $\pi=\lambda\,\mathbb{E}[S]$, où $\lambda$ est la fréquence annuelle et $S$ le montant d’un sinistre. L’automobile donne environ 1 439 € et la responsabilité médicale 8 241 €. Pour obtenir la prime commerciale, précisez sur quelle base s’applique le chargement. Si les frais, les provisions et la marge représentent une fraction $c$ du prix de vente, il faut demander $\pi/(1-c)$. Une majoration calculée sur la prime pure donne $\pi(1+c)$. À 10 %, l’écart atteint environ 91,6 € sur le second portefeuille.

Il reste à estimer la prime pure à partir de l’historique disponible. Dans la simulation Python, l’incertitude relative sur cette prime, mesurée par le rapport de l’écart-type à la moyenne, atteint 90 % pour le jeune cabinet contre 17 % avec trente ans d’historique. Le jumeau C# observe onze sinistres chez le jeune cabinet, contre neuf en Python. Il obtient un rapport de 49,9 %. Pour comparer les deux expériences, commencez donc par les observations dont dispose chaque modèle.

Augmenter le prix pour absorber cette incertitude peut à son tour changer le portefeuille. Dans le scénario d’antisélection, les assurés les moins exposés se retirent progressivement. Leur part tombe de 50 % à 2,5 %. Le coût moyen du groupe restant augmente. Pour l’exercice sur le chargement de sécurité, divisez le quantile à 80 % de la prime pure estimée par sa moyenne, puis retranchez un. Quelle majoration faudrait-il retenir pour atteindre ce quantile ? Comparez-la ensuite au chargement commercial de 10 %.

### Autour de 02 — Emprunter de l’information

Faut-il appliquer la même prime à un segment automobile peu observé et à un segment très documenté ? Le modèle hiérarchique laisse chaque segment avoir sa propre fréquence de sinistres et son propre niveau de sévérité. Les données de l’ensemble du portefeuille renseignent la distribution de ces paramètres. Un petit segment peut ainsi bénéficier de l’expérience de ses voisins.

![Primes des segments B1 à B20 selon trois modes de tarification et évolution de l’indice de lissage avec la taille du segment.](assets/readme/segments.png)

À gauche, la simulation Python permet de comparer chaque estimation au coût moyen connu du segment. À droite, un indice construit à partir des variances montre comment la place du signal propre évolue avec l’effectif. Le carnet suivant donnera une autre façon de définir ce poids.

Pour lire le tableau ci-dessous, prenez pour chaque segment l’erreur de prime divisée par sa vraie prime, élevez ces écarts au carré, puis prenez la racine de leur moyenne. Une valeur plus faible indique un meilleur ajustement au portefeuille simulé.

| Échantillon du carnet | Segments séparés | Tarif commun | Mutualisation partielle |
|---|---:|---:|---:|
| Python | 0,3058 | 0,5276 | 0,2493 |
| C# | 0,2067 | 0,3575 | 0,2659 |

Le classement change. Les générateurs produisent des échantillons différents et l’estimation par segment bénéficie de la dispersion réelle des montants dans le calcul de référence. Examinez aussi les diagnostics. En Python, la taille effective de l’échantillon pour le centre de la distribution du paramètre de dispersion tombe à 56. Dans la sortie C#, l’échantillonneur signale 178 divergences. Avant de généraliser ce classement, il faudrait améliorer l’exploration de la loi a posteriori et répéter la comparaison sur des données communes.

Pour reprendre l’exercice sur les petits segments, ouvrez d’abord la table des effectifs. B5 compte 25 polices et B15 en compte 15. Comparez les deux avant de faire varier l’hétérogénéité du portefeuille.

### Autour de 03 — Pondérer l’expérience

La crédibilité de Bühlmann–Straub ramène le problème à la fréquence. Pour une exposition $w_i$ mesurée en contrats-années, le poids de l’expérience du groupe est $Z_i=w_i/(w_i+K)$. La moyenne collective reçoit le poids complémentaire. Quand l’exposition atteint $K$, les deux sources d’information pèsent autant.

Dans l’exemple Python, $K$ vaut environ 250,69. Le poids passe de 0,166 pour 50 contrats-années à 0,952 pour 5 000. Sur le tirage C#, $K$ vaut 153,02. Le premier groupe n’y a enregistré aucun sinistre. Même dans ce cas, le tarif peut s’appuyer sur l’expérience collective.

Qui gagne à cette mise en commun ? Dans l’exemple Python, pour une exposition de 200 contrats-années, l’erreur quadratique moyenne théorique passe de 0,000552 à 0,000245 sous l’hypothèse que les groupes sont échangeables. Fixez maintenant la fréquence du groupe à 0,18, loin de la moyenne du portefeuille. L’erreur passe de 0,000900 à 0,001676. Le rapprochement de la moyenne introduit alors un biais trop coûteux. L’exercice qui tient un groupe à l’écart permet d’examiner cette tension sur une prévision.

### Autour de 04 — Traverser les mauvaises années

Le surplus initial augmente avec les primes encaissées et diminue à chaque indemnisation. Dans le modèle de Cramér–Lundberg simulé ici, on observe ce surplus chaque mois. Une trajectoire est comptée en ruine dès qu’une observation passe sous zéro. Un incident entièrement compris entre deux observations peut échapper à la mesure.

Avec un chargement de 10 % sur la prime pure et un capital initial égal à la moitié des primes annuelles, aucune des 4 000 trajectoires automobiles ne passe sous zéro en dix ans. La fréquence observée atteint 4,42 % en responsabilité médicale. Un échantillon sans franchissement laisse subsister la possibilité d’un événement rare.

![Risque de ruine simulé en fonction du capital à un, cinq et dix ans pour les deux portefeuilles.](assets/readme/ruine.png)

Pour viser un risque d’au plus 1 %, le carnet retient le premier capital de la grille qui satisfait la condition. En responsabilité médicale, il faut la moitié des primes annuelles à un an et les trois quarts à cinq et à dix ans. Le tableau arrondit cette dernière fraction à 0,8. Les montants en euros permettent de retrouver les points de grille.

Le déficit à la date finale répond à une autre question. Dans la simulation médicale à cinq ans, 32 trajectoires sur 4 000 finissent avec un surplus négatif. Une trajectoire peut passer sous zéro puis terminer avec un surplus positif. Une décision de capitalisation dépend donc aussi du moment auquel la solvabilité est exigée.

Chez le jeune cabinet, on propage l’incertitude sur la fréquence en gardant la loi des montants fixée. Les quantiles à 5 %, 50 % et 95 % du risque de ruine à cinq ans valent environ 0,255, 0,500 et 0,833. Pour comparer capital supplémentaire et réassurance en quote-part, précisez si le capital initial reste fixe en euros ou en proportion des primes conservées.

### Autour de 05 — Payer pour changer de décision

L’assureur propose ici un tarif de 2 640 €. Accepter tous les candidats rapporte en espérance 240 € par personne. Si la probabilité d’appartenir au groupe le plus coûteux dépasse 38 %, le profit attendu sur le contrat devient négatif. Le questionnaire ramène cette probabilité à 28,3 % ou la porte à 32,9 % selon la réponse. Dans les deux cas, l’assureur accepte. Voilà pourquoi ce signal a une valeur brute nulle pour cette décision.

![Le gain attendu de l’examen dépasse son coût. Le questionnaire et la télématique coûtent plus que leur gain attendu.](assets/readme/information.png)

Une information parfaite porterait le profit espéré à 798 €, soit un gain maximal de 558 € par candidat. L’examen apporte 310,80 € avant son coût de 90 €. Il reste 220,80 €. La télématique apporte davantage, 478,30 €, mais coûte 500 €. Son bilan est négatif de 21,70 €.

Ces calculs supposent les qualités des signaux connues. Une fois l’incertitude de leur calibration prise en compte, la valeur brute médiane de l’examen est de 296,90 € et les quantiles à 5 % et 95 % sont de 235,20 € et 350,90 €. Pour le questionnaire, la valeur dépasse le coût dans 8 % des tirages de calibration. Le dernier exercice inverse le point de vue. Si l’assuré finance le boîtier lui-même, quelle économie de prime peut le convaincre de révéler son risque ?

## Installation — tous niveaux

Depuis la racine du dépôt, dans un environnement Python 3.12 ou plus récent, installez les [dépendances de Probas](../../requirements.txt). Les calculs utilisent le processeur. Le noyau `python3` doit pouvoir importer PyMC, ArviZ, NumPy, SciPy, pandas et Matplotlib.

```bash
python -m pip install -r MyIA.AI.Notebooks/Probas/requirements.txt
python -m pip install jupyterlab ipykernel
jupyter lab MyIA.AI.Notebooks/Probas/DecisionTheory/Actuariat/Actuariat-01-Prime-Pure-Chargement-Python.ipynb
```

Pour les jumeaux de 01 à 03, choisissez le noyau C# de .NET Interactive. Les premières cellules chargent MathNet et Python.NET par NuGet, ainsi qu’Infer.NET en 01. Conservez l’arborescence du dépôt pour que [le chargeur Python.NET](../../../Config/PythonNetLoader.cs) puisse retrouver un interpréteur doté de PyMC et d’ArviZ. Les versions des bibliothèques et les générateurs aléatoires influent sur les sorties.

## Pour aller plus loin — Recherche

**Que couvre un intervalle ?** Dans l’expérience de 03 avec un groupe tenu à part, les bornes calculées directement pour la région de plus haute densité à 94 % diffèrent des quantiles à 3 % et 97 %. La synthèse enregistrée sous ArviZ 1.1.0 renvoie pourtant le même tableau pour les deux options. Comparez les calculs explicites avant d’interpréter les étiquettes. Les diagnostics de divergence changent aussi avec la paramétrisation du modèle.

**Quand la borne de Lundberg s’applique-t-elle ?** Le contrôle de 04 avec une sévérité exponentielle donne une fréquence de ruine simulée de 0,0060 pour une borne de 0,0067 en responsabilité médicale. Avec une loi lognormale, l’espérance de l’exponentielle du montant est infinie pour tout coefficient strictement positif. Une intégrale numérique tronquée peut donner un nombre fini sans satisfaire l’hypothèse du théorème.

**Comment le marché réagit-il ?** La [série Théorie des jeux](../../../GameTheory/README.md) regarde le même marché du côté de l’équilibre entre assurés et assureurs. Reliez la spirale de 01 à [l’information asymétrique](../../../GameTheory/MultiAgentRL/MultiAgentRL-01-Asymmetric-Information-Python.ipynb), puis le prix proposé au [bilan de l’assureur](../../../GameTheory/MultiAgentRL/MultiAgentRL-05-Market-to-Balance-Sheet-Python.ipynb). Les [jeux coopératifs](../../../GameTheory/GameTheory-15-CooperativeGames-Python.ipynb) ouvrent la question de la répartition des gains de mutualisation. [La décision séquentielle](../DecPyMC/DecPyMC-07-Sequential-Python.ipynb) permet de réviser la politique à mesure que les observations arrivent.

### Formalisations Lean

Le [module sur la prime](../decision_theory_lean/Coherence/Premium.lean) relie la cohérence des croyances à la tarification. [DecInfer-01c](../DecInfer/DecInfer-01c-Coherence-Lean.ipynb) guide la lecture des énoncés. La validation statistique d’un portefeuille réel demanderait des données et des contrôles hors échantillon.

## Ressources — tous niveaux

- [Utilité de l’argent](../DecPyMC/DecPyMC-02-Utility-Money-Python.ipynb) et [valeur de l’information](../DecPyMC/DecPyMC-05-Value-Information-Python.ipynb) pour les deux extrémités du parcours.
- [DecPyMC](../DecPyMC/README.md) et [PyMC](../../PyMC/README.md) pour l’inférence et les diagnostics.
- [Provenance des figures](assets/readme/MANIFEST.md) pour retrouver chaque graphique dans sa simulation.

[↑ Théorie de la décision](../README.md) · [Série Probas](../../README.md) · [Catalogue du dépôt](../../../../COURSE_CATALOG.generated.md)
