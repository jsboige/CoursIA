# Relire un lot en spécialiste

Vous connaissez bien l'un des sujets de ce dépôt. Vous n'avez participé à aucun de ses carnets. Une à deux heures de votre lecture nous apprennent ce que nos propres contrôles ne voient pas.

Les carnets sont écrits et relus surtout par des agents d'intelligence artificielle, sous la direction d'un enseignant. Ils se relisent entre eux, refont les calculs et rejouent le code. Il leur manque un avis extérieur, donné par quelqu'un du métier. Cette page dit ce que nous vous demandons, et ce que nous vous devons.

## 1. Ce que vous relisez

Un **lot** : trois à cinq carnets, plus la page d'accueil de leur série. Le tout se lit en une à deux heures, sans rien installer : les carnets s'affichent sur GitHub avec leurs résultats.

Pour chaque lot, nous désignons nous-mêmes les **trois affirmations les plus fragiles**. Commencez par elles si votre temps est court. Vous n'êtes pas tenu de vous y limiter.

Quand notre propre calcul montre déjà qu'une phrase est fausse, nous la corrigeons **avant** de vous envoyer le lot. Vous recevez la phrase corrigée et le calcul.

## 2. Ce que nous vous demandons

Trois avis, séparés :

- **l'exactitude** : ce qui est faux, trop fort, ou vrai seulement sous une condition que le carnet ne dit pas ;
- **la pédagogie** : ce qu'un étudiant comprendra de travers ;
- **ce qui manque** : le résultat, la référence ou le contre-exemple qu'un spécialiste attendrait ici.

Votre conclusion peut être « à refaire ». Elle nous est aussi utile que les autres.

Répondez par le [formulaire de relecture](https://github.com/jsboige/CoursIA/issues/new?template=relecture-specialiste.yml), ou par un simple message à la personne qui vous a contacté. Ne corrigez pas les fichiers vous-même, sauf si vous en avez envie.

## 3. Ce que nous vous devons

**Une réponse écrite à chacune de vos remarques.** Il n'y a que trois réponses possibles :

| Réponse | Ce qu'elle contient |
|---|---|
| Corrigée | le lien vers la modification |
| Refusée | notre argument |
| Ouverte | ce qui permettrait de trancher |

Si nous restons en désaccord, le carnet ou la page de la série le dit, avec vos raisons et les nôtres. Vous n'avez pas à nous convaincre pour que votre objection soit visible.

## 4. Votre nom

Nous vous demandons votre choix **avant** toute publication : votre nom, un pseudonyme, ou l'anonymat. Sans réponse de votre part, rien n'est publié sur vous.

Le formulaire crée une page publique qui montre votre compte GitHub. Pour rester anonyme, répondez plutôt par message : nous recopierons vos remarques sans dire de qui elles viennent.

Relire n'est pas cautionner. La mention dit quel lot vous avez lu, et dans quelle version. Elle ne dit pas que vous approuvez la série.

## 5. Ce que la série affiche

Quand chaque remarque a reçu sa réponse, la page de la série porte une ligne de cette forme :

> Relue par un spécialiste extérieur : lot « Probabilités », version `abc1234`, le 15 janvier 2027. Remarques et réponses : lien.

Avant cela, elle n'affiche rien. Une relecture faite par des agents ne donne jamais droit à cette ligne, quel que soit leur nombre. Si un carnet change ensuite, la ligne garde sa version et sa date : elle ne vaut que pour ce qui a été lu.

## Les trois premiers lots

Le temps indiqué couvre la lecture du texte et un regard sur le code. Les phrases entre guillemets sont celles des carnets au 1er janvier 2027.

### Lot « Probabilités » (environ une heure)

Page de la série : [Fondations des probabilités](../../MyIA.AI.Notebooks/Probas/Fondations/README.md).

| Carnet | Affirmation fragile | Pourquoi nous en doutons |
|---|---|---|
| [Théorème central limite](../../MyIA.AI.Notebooks/Probas/Fondations/Probas-01-CLT-Theoreme-Central-Limite-Python.ipynb) | pour obtenir une limite gaussienne, la variance finie « n'est nécessaire que pour l'obtenir à l'échelle `sqrt(n)` » | Phrase corrigée le 30 décembre : nous avions écrit que la variance finie décidait de tout. Contre-exemple : une loi symétrique avec P(\|X\| > x) = 1/x² a une variance infinie, et ses sommes, divisées par √(n ln n), tendent quand même vers une gaussienne. La nouvelle phrase est-elle juste pour toute loi ? |
| [Échantillonnage de Metropolis](../../MyIA.AI.Notebooks/Probas/Fondations/Probas-02-MCMC-Echantillonnage-Metropolis-Python.ipynb) | l'échantillonnage « devient nécessaire quand la dimension monte » | Phrase corrigée le 1er janvier : nous avions écrit qu'échantillonner était « la seule voie honnête ». Or les deux exemples du carnet ont une ou deux dimensions. Un calcul direct sur une grille y donne la variance (6,5) et la corrélation (0,8) exactes, là où les chaînes du second exemple ne se mélangent pas. La nouvelle phrase est-elle encore trop forte ? |
| [Cohérence et pari hollandais](../../MyIA.AI.Notebooks/Probas/Fondations/Probas-03-Coherence-Pari-Hollandais-Python.ipynb) | la démonstration « dépend d'un modèle de prix et d'acceptation des paris » | Le carnet nomme l'achat et la vente au même prix. Il ne dit pas que des paris acceptables un par un doivent le rester une fois réunis. Quelles hypothèses faut-il écrire ? |

### Lot « Théorie des jeux » (environ une heure et demie)

Page de la série : [Théorie des jeux](../../MyIA.AI.Notebooks/GameTheory/README.md), l'introduction seulement.

| Carnet | Affirmation fragile | Pourquoi nous en doutons |
|---|---|---|
| [Topologie des jeux 2×2](../../MyIA.AI.Notebooks/GameTheory/GameTheory-03-Topology2x2-Python.ipynb), sections 1, 2, 5 et 9 | sans équilibre pur, l'équilibre « est mixte - les joueurs doivent randomiser » | Le carnet ne connaît que l'ordre des préférences, de 1 à 4. Or les probabilités dépendent des gains chiffrés. Dans un même jeu, remplacer le gain 4 par 100 pour les deux joueurs garde tous les rangs, mais la probabilité de la première ligne passe de 1/4 à 1/100. Que peut-on dire d'un équilibre mixte quand on n'a que des rangs ? |
| [Routage et prix de l'anarchie](../../MyIA.AI.Notebooks/GameTheory/GameTheory-04h-Routing-PriceOfAnarchy-Python.ipynb) | la borne 4/3 est « une propriété de la classe affine » | Sur le même réseau, un coût en racine carrée donne 1,17, sous la borne. Quelle est la bonne classe de coûts ? |
| [Évolution de la confiance](../../MyIA.AI.Notebooks/GameTheory/GameTheory-06-EvolutionTrust-Python.ipynb), sections 4 à 5bis, 7 et 7bis | « un petit noyau suffit » : 2 % de TitForTat, de 50 à 95 % de tricheurs | Le carnet dit déjà que ce seuil dépend du pas de recherche et de la durée simulée. Il laisse en exercice l'effet de la longueur des parties, qui est fort : avec 5 tours au lieu de 200, il faut 16 % de TitForTat ou plus. Quelle condition écrire à côté de la phrase ? |

### Lot « Théorie intégrée et complexité » (environ une heure et demie)

Page de la série : [ICT](../../MyIA.AI.Notebooks/IIT/ICT-Series/README.md), l'introduction seulement. Ce lot demande un lecteur à l'aise avec la topologie des données et les jeux coopératifs.

| Carnet | Affirmation fragile | Pourquoi nous en doutons |
|---|---|---|
| [Coordonnées libres](../../MyIA.AI.Notebooks/IIT/ICT-Series/ICT-46-Strate7-FreeCoordinates-Python.ipynb), sections 9 à 11 | « le premier poseur capture la coordonnée » | La section 11 montre que non : le second ne perd que si la valeur ajoutée diminue. L'introduction et la section 9 gardent l'ancienne phrase ; une précision du 30 décembre, à la fin de la section 9, renvoie à la section 11. Ce renvoi suffit-il ? |
| [Obstruction de Čech](../../MyIA.AI.Notebooks/IIT/ICT-Series/ICT-11-Capstone-PhiFK/ICT-15d-CechObstruction-Python.ipynb) | les trois mesures « s'accordent plus que le hasard » | L'étiquette du carnet a été corrigée le 30 décembre : elle sort aussi sur du bruit. Il reste le score, comparé à des colonnes mélangées. Mais mélanger efface aussi la lenteur des signaux. Trois marches aléatoires indépendantes, de même longueur, passent sous la plus haute valeur du carnet (0,666) 132 fois sur 1 000, et sous la plus basse (0,458) 53 fois. Du bruit sans mémoire n'y passe jamais. Quel témoin faut-il prendre ? |
| [Nerf discriminant](../../MyIA.AI.Notebooks/IIT/ICT-Series/ICT-11-Capstone-PhiFK/ICT-15j-NerveDiscriminant-Python.ipynb) | au-dessus du seuil 0,05, « on accepte qu'il y a une boucle structurelle » | Trente points tirés au hasard dépassent ce seuil 399 fois sur 400, avec une valeur médiane de 0,33. Deux des trois systèmes jugés « non triviaux » sont en dessous, à 0,11 et 0,10. |

## Pour les agents du dépôt

- Le mainteneur choisit qui il contacte. Un agent n'envoie aucune invitation et n'écrit nulle part le nom d'une personne pressentie.
- Avant l'envoi, une lane qui n'a pas écrit le lot le lit en entier avec le formulaire, et corrige ce qui empêche de répondre. Cet essai à blanc ne compte pas comme une relecture extérieure.
- Un nouveau lot suit la même forme : trois à cinq carnets, trois affirmations désignées, et pour chacune le calcul qui nous fait douter.

Suivi : [#35728](https://github.com/jsboige/CoursIA/issues/35728), dans le programme [#31402](https://github.com/jsboige/CoursIA/issues/31402).
