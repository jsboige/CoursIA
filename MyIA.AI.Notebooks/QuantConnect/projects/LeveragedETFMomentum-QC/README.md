# Rotation d’ETF à levier — du seuil franchi à l’ordre exécuté

À la clôture du vendredi 13 mars 2020, la règle choisit UVXY. Pour l’acheter, il faut vendre TECL. Le lundi, cette vente s’exécute à un prix si bas que la marge disponible ne suffit plus à l’achat prévu. Le portefeuille reste en liquidités pendant une séance. Ce refus est le dernier qui subsiste dans la simulation corrigée. La première version en comptait 51.

Ce seul week-end invite à lire les résultats dans l’ordre où une décision prend effet. **Quel fonds la règle désigne-t-elle ? Combien de parts peut-on acheter ? Quelle période reste-t-il pour éprouver les seuils une fois qu’ils sont publiés ?**

La règle vient de la stratégie 60 de la Strategy Library QuantConnect, *Leveraged ETF Momentum Allocator* de Grant Forman, et [main.py](main.py) en est le clone, instrumenté pour les mesures et corrigé dans ses achats. Chaque décision porte sur un seul fonds, acheté pour 98 % du portefeuille depuis le plafonnement des achats.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

[Parcourez une branche de l’arbre](#objectif--un-seul-fonds-à-la-fois) puis vérifiez [la quantité envoyée](#fichiers--de-la-cible-au-nombre-de-parts). Les [résultats corrigés](#résultats--une-forte-croissance-et-une-question-ouverte) donnent le point de départ pour interpréter la simulation. Les tableaux repliés permettent ensuite de retrouver les essais sur [les prix](#prix-ajustés-ou-prix-bruts) et [les instruments de substitution](#changer-les-fonds-sans-changer-le-signal).

## Objectif — un seul fonds à la fois

Le programme observe chaque jour SPY et sa moyenne mobile simple sur 200 séances. Quand SPY la dépasse, il consulte l’indice de force relative (RSI) à dix séances de QQQ et de SPY. Avec un RSI de 81 pour QQQ et de 80 pour SPY, la règle retient encore TQQQ, qui vise trois fois la variation quotidienne de son indice. À 81,01 pour QQQ ou 80,01 pour SPY, la cible devient UVXY, exposé aux contrats à terme sur la volatilité. Un écart minime peut ainsi changer la nature entière du risque.

Si SPY touche sa moyenne ou passe en dessous, l’ordre des tests devient essentiel. Un RSI de TQQQ inférieur à 30 conduit à TECL. Si ce premier test échoue, un RSI de SPY inférieur à 30 conduit à SPXL. Dans les autres cas, le RSI d’UVXY détermine la suite.

<details>
<summary>Dérouler la branche de volatilité et les égalités aux seuils</summary>

| RSI d’UVXY | Condition suivante | Cible |
|---|---|---|
| Au-dessus de 74 et jusqu’à 84 inclus | Aucune | UVXY |
| Au-dessus de 84 | QQQ au-dessus de sa moyenne sur 20 séances | TECS si le RSI de SQQQ est inférieur à 31, TECL sinon |
| Au-dessus de 84 | QQQ au niveau de sa moyenne ou en dessous | Le plus fort RSI entre TECS et BSV |
| 74 ou moins | TQQQ au-dessus de sa moyenne sur 20 séances | TECS si le RSI de SQQQ est inférieur à 34, TECL sinon |
| 74 ou moins | TQQQ au niveau de sa moyenne ou en dessous | Le plus fort RSI entre TECS et BSV |

À RSI égal entre TECS et BSV, `GetMaxRsiAsset` conserve TECS, le premier testé. Ces deux possibilités recouvrent des expositions très différentes, de la baisse amplifiée du secteur technologique aux obligations courtes.

</details>

## Fichiers — de la cible au nombre de parts

Dans [main.py](main.py), `OnData` choisit le fonds et `RotateTo` calcule la quantité. En données journalières, les ordres attendent l’ouverture suivante : tout ordre devient un ordre au marché à l’ouverture (`MarketOnOpen`). La marge des ventes demandées reste indisponible jusqu’à leur exécution. Le programme déduit les ordres déjà en attente, envoie les ventes en premier puis limite l’achat en fonction de la marge encore libre.

Cette mécanique répond au défaut de l’appel d’origine, `SetHoldings(cible, 1.0, liquidateExistingHoldings=True)`, qui envoyait les ventes et l’achat ensemble. Un achat est contrôlé deux fois, à l’envoi puis au remplissage. Dimensionné à 100 % de la valeur, il était refusé faute de marge libre et la ligne restait en liquidités jusqu’à la séance suivante. Les refus, les deux itérations du correctif et leurs mesures sont décrits sur l’[issue 20388](https://github.com/jsboige/CoursIA/issues/20388), chaque itération y ayant été annoncée avec ses prédictions avant le backtest.

Deux seuils jouent des rôles différents. La cible vaut **98 % du portefeuille**. Si la ligne est déjà seule, le complément n’est demandé que sous 97 %, en comptant les achats en attente. Un autre facteur de 0,97 ménage une réserve dans le calcul de marge. Avec 250 dollars de marge, un levier de compte de deux et une part à 10 dollars, le plafond est la partie entière de `0,97 × 250 × 2 / 10`, soit 48 parts. Le levier propre au fonds agit ensuite sur le rendement de ces parts.

Ce plafond évite de nombreux refus à l’envoi. Un écart de cours peut encore changer la marge à l’ouverture, comme en mars 2020, ou faire dépasser 100 % d’exposition. En outre, un avis de dividende peut provoquer un nouvel appel avant exécution. C’est pourquoi il faut inclure les quantités en attente dans le calcul.

<details>
<summary>Suivre les deux corrections et le dernier refus d’achat</summary>

Avant correction, sur la fenêtre du 1er janvier 2012 au 30 juin 2026, 51 ordres sur 778 étaient refusés en `base` et 49 sur 633 en `ucits`. Tous étaient des achats. La première modification donne la priorité aux ventes et vise 98 %. La seconde ajoute la limite de marge. Les chiffres ci-dessous viennent du moteur QC, qui déduit un taux sans risque. La statistique `refused` compte les rejets.

| Mode | Code | Achats refusés | Ordres | Sharpe (QC) | CAGR | Pire baisse |
|---|---|---|---|---|---|---|
| `base` | avant | 51 | 778 | 1,712 | 109,7 % | 52,5 % |
| `base` | 1re itération | 39 | 629 | 1,726 | 110,2 % | 50,9 % |
| `base` | correctif | 1 | 628 | 1,650 | 104,3 % | 52,0 % |
| `ucits` | avant | 49 | 633 | 1,017 | 39,9 % | 46,1 % |
| `ucits` | 1re itération | 14 | 515 | 1,076 | 42,1 % | 40,7 % |
| `ucits` | correctif | 0 | 520 | 1,063 | 41,5 % | 40,9 % |

La première itération laissait 39 et 14 refus, tous à l’envoi. Après une rotation remplie sur un écart d’ouverture, la ligne détenue peut dépasser 100 % de la valeur, et l’achat suivant manque alors de marge. Dans les premiers essais, des refus d’achat de TECL les 12 et 16 mars 2020 ont laissé le portefeuille liquide pendant une partie de la baisse. La première correction donne un multiplicateur annuel de 23,4 en 2020 contre 13,6 après plafonnement. Le refus restant concerne l’achat d’UVXY envoyé le 13 mars. Il réapparaît à frais doublés, avec le RSI sur 14 séances et avec les moyennes courtes sur 30 séances.

Pour `ucits`, les 49 rejets initiaux concernent SHV (23), QLD (22) et SSO (4). Les deux étapes de correction donnent des multiplicateurs de 2,39 et 2,37 en 2020.

</details>

| Fichier | Rôle |
|---|---|
| `main.py` | Stratégie, clone de la stratégie 60 de la Strategy Library, instrumentée pour les mesures #19587 et #20141 ; exécution des rotations corrigée par #20388 |
| `README.md` | Ce document |
| `README.en.md` | Version anglaise, qui précède les mesures |

## Résultats — une forte croissance et une question ouverte

Sur les 3 642 séances se terminant le 30 juin 2026, les traces rapportées pour `base` corrigé donnent un Sharpe à taux nul de **1,48**, une croissance annualisée de **104,5 %** et un recul maximal de **52,0 %**. Les lignes ci-dessous utilisent la même fenêtre afin de séparer l’effet de la correction de celui de la date de fin. Les statistiques QC du volet précédent reposent sur une autre convention de calcul.

| Essai, fenêtre → 2026-06-30 | Sharpe | CAGR | Pire baisse |
|---|---|---|---|
| `base`, code initial | 1,52 | 109,9 % | −52,5 % |
| `base`, code corrigé | 1,48 | 104,5 % | −52,0 % |
| `base` corrigé, frais doublés | 1,45 | 101,1 % | −52,5 % |
| `ucits`, code initial | 1,14 | 40,0 % | −46,1 % |
| `ucits`, code corrigé | 1,19 | 41,6 % | −41,0 % |

Le verdict reste **`INCONCLUSIVE`**, par arbitrage consigné sur la [PR 19599](https://github.com/jsboige/CoursIA/pull/19599) (commentaire c.6092954192). Les seuils de la règle publiée le 31 décembre 2025 ont pu être choisis en observant l’essentiel de la période. Rééchantillonner les rendements de ces mêmes années ne les rend pas indépendants de ce choix. Le seul calcul rapporté sur les 184 séances du 2 janvier au 25 septembre 2026 concerne la version antérieure. Il donne 1,45 de Sharpe contre 1,42 pour SPY et 1,39 pour QQQ, avec un recul de −31,9 %. Ces quelques mois ne suffisent pas à trancher.

Une seconde limite tient à la capacité. Dans les premières simulations, 100 000 dollars deviennent plusieurs milliards, soit une multiplication par environ 45 000, très au-delà des 200 à 260 millions de dollars de capacité estimée. Le modèle ignore la pression de tels ordres sur les prix. Le taux de croissance décrit donc un calcul sur une série de cours, sans établir qu’un portefeuille de cette taille aurait pu le réaliser.

<details>
<summary>Examiner les écarts corrigés, les sous-périodes et les cinq réglages voisins</summary>

Le test porte sur les différences de Sharpe à taux nul face à SPY et QQQ détenus, avec les mêmes frais et la même instrumentation. Les 10 000 tirages circulaires par blocs de 21 séances utilisent la graine 18921. Contre une même référence, le protocole demande une probabilité corrigée de Holm sous 0,05, un écart positif à frais doublés et sur deux sous-périodes sur trois au moins, ainsi qu’un avantage sur au moins quatre des cinq points de grille.

Cette règle de verdict a été inscrite sur l’[issue 19587](https://github.com/jsboige/CoursIA/issues/19587) avant le premier backtest. Le recalcul sur le code corrigé y a été inscrit de même, avant tout calcul (commentaire c.6240032874), et ses résultats y sont publiés (c.6240054542, c.6240360809 ; sous-périodes d’`ucits` : c.6249696050). Il applique la règle telle quelle : mêmes conditions, même statistique, mêmes sous-périodes. Seule la fenêtre change, parce que les nœuds de backtest utilisés s’arrêtent 90 jours avant la date du jour.

| Différence de Sharpe (code corrigé) | Écart | IC 95 % | p Holm | Frais doublés | 2012-2016 | 2017-2021 | 2022 → 2026-06 |
|---|---|---|---|---|---|---|---|
| `base` − SPY | +0,55 | [0,10 à 0,98] | 0,011 | +0,52 | +0,00 | +0,89 | +0,62 |
| `base` − QQQ | +0,47 | [0,11 à 0,85] | 0,011 | +0,44 | −0,02 | +0,65 | +0,62 |
| `ucits` − SPY | +0,26 | [−0,08 à 0,58] | 0,13 | — | +0,01 | +0,41 | +0,31 |
| `ucits` − QQQ | +0,18 | [−0,05 à 0,43] | 0,13 | — | −0,01 | +0,17 | +0,32 |

Sur 2012–2016, l’écart arrondi à +0,00 face à SPY vaut +0,001. Les deux probabilités corrigées de `base` atteignent 0,011. Les conditions sont remplies dans l’échantillon, à titre descriptif : écart positif à frais doublés, sur deux sous-périodes sur trois au moins, et sur les cinq points de la grille. Le motif du verdict ne dépend pas du code : la fenêtre a pu servir à régler les seuils. La grille fait varier la période des RSI (8 et 14), celle de la moyenne de SPY (150 et 250) et celle des moyennes courtes (30). Les seuils RSI de l’auteur ne varient pas : ce protocole ne les teste pas.

| Point de grille de `base` (code corrigé) | Sharpe | Pire baisse | Contre SPY | Contre QQQ | p Holm |
|---|---|---|---|---|---|
| RSI 8 | 1,31 | −64,7 % | +0,38 | +0,30 | 0,112 |
| RSI 14 | 1,36 | −59,8 % | +0,44 | +0,35 | 0,059 |
| SMA de SPY 150 | 1,37 | −73,7 % | +0,44 | +0,36 | 0,078 |
| SMA de SPY 250 | 1,22 | −72,7 % | +0,29 | +0,21 | 0,145 |
| SMA courtes 30 | 1,39 | −57,4 % | +0,46 | +0,38 | 0,045 |

Tous les écarts restent positifs, mais un seul des cinq essais conserve une p corrigée sous 0,05. Le réglage publié dépasse ses cinq voisins, qui vont de 1,22 à 1,39. Les intervalles de RSI 8, de RSI 14 et des deux moyennes de SPY contiennent zéro. C’est ce qu’on attend de paramètres choisis sur cette fenêtre. La règle ne demande qu’un écart positif sur la grille : ce constat renforce le motif du verdict sans le changer.

Le correctif améliore `ucits` : son Sharpe gagne 0,05 et sa pire baisse recule de cinq points. Pour `ucits`, les probabilités corrigées valent 0,13 sur deux références et montent à 0,20 avec la troisième comparaison de la campagne initiale. Les intervalles contiennent zéro. Le protocole s’arrête avant l’essai à frais doublés et la grille.

Les contrôles (`sma200`, `tqqq`, `sma1x`, `sso`, `qld`), le run `orig` et les écarts hors 2020 n’ont pas été recalculés : leurs chiffres restent ceux du code initial.

</details>

## Prix ajustés ou prix bruts

Lorsqu’un fonds regroupe ses parts, l’ajustement rétrospectif peut faire apparaître un prix ancien supérieur à la valeur de tout le compte. Dans la première simulation, le premier achat d’UVXY ne survient que le 1er mai 2017, pour une part à 653 000 dollars. Celui de TECS intervient le 23 octobre 2018, pour onze parts à environ 185 000 dollars chacune. Auparavant, le nombre de parts calculé s’arrondit à zéro. À l’inverse, les anciens prix ajustés de TQQQ multiplient les quantités et les frais par part.

Pour isoler cet effet, l’essai nommé `rule` recalcule chaque jour les mêmes RSI de Wilder et les mêmes moyennes mobiles simples sur 400 séances d’historique ajusté, mais passe les ordres en prix bruts (paramètres `prices=raw` et `signal=history`). Les frais annuels passent de 1,95 % à 0,60 %. Le changement de convention modifie ce que le portefeuille peut acheter, même pour un signal identique. Cette seconde mesure a été ajoutée au protocole avant tout calcul de verdict (commentaire c.6024690039 sur l’[issue 19587](https://github.com/jsboige/CoursIA/issues/19587)).

<details>
<summary>Retrouver les mesures initiales en prix ajustés, jusqu’au 25 septembre 2026</summary>

Ces essais précèdent la correction des refus. Ils couvrent 3 703 séances, du 1er janvier 2012 au 25 septembre 2026, sur toute la période où les neuf ETF cotent, avec les frais du courtier. La fenêtre inclut donc la baisse de 2022. La rotation rapporte les échanges à la valeur du compte. Les frais annuels additionnent les frais de séance divisés par la valeur de la veille : le portefeuille est multiplié par plusieurs dizaines de milliers sur la fenêtre, et des frais rapportés au capital de départ n’auraient plus de sens. Le graphique `shadow` stocke pour sa part les frais cumulés rapportés au capital initial. Les lignes `sma200` et `tqqq` sont des contrôles descriptifs, hors verdict : le filtre de tendance seul (TQQQ quand SPY est au-dessus de sa moyenne à 200 séances, BSV sinon, sans aucun seuil RSI) et TQQQ détenu.

| Essai | Sharpe | CAGR | Pire baisse | Rotation / an | Frais / an | Ordres |
|---|---|---|---|---|---|---|
| `base` (candidate) | 1,50 | 107,1 % | −52,5 % | 35,8 | 1,95 % | 778 |
| SPY détenu | 0,93 | 15,0 % | −33,7 % | 0,1 | 0,00 % | 3 |
| QQQ détenu | 1,00 | 20,1 % | −35,1 % | 0,1 | 0,00 % | 2 |
| `sma200` (contrôle) | 0,90 | 36,3 % | −59,5 % | 8,8 | 0,54 % | 190 |
| `tqqq` (contrôle) | 0,91 | 44,4 % | −81,6 % | 0,1 | 0,03 % | 8 |
| `base`, frais doublés | 1,47 | 103,8 % | −52,8 % | 35,8 | 3,89 % | 775 |
| `orig`, `base` sur 2015-2024 | 1,52 | 117,5 % | −52,6 % | 43,0 | 1,80 % | 632 |

Le moteur indique un Sharpe de 1,68, un PSR de 83,4 % et une capacité de 260 millions de dollars pour `base`. Sur la fenêtre d’origine, il donne 1,76 et 81,3 % contre les anciens relevés de 1,779 et 79,8 % du [relevé des stratégies](../../../../docs/qc/qc-strategies-status.md). L’écart reste inexpliqué. Les chiffres de la fiche publique, 1,80 et 101 % de croissance, reposent encore sur une autre source. Le relevé demandait une confirmation qui n’a jamais eu lieu, et aucune de ces valeurs n’était comparée à une référence : aucune différence n’était testée.

| Différence de Sharpe de `base` | Écart | IC 95 % | p Holm | Frais doublés | 2012-2016 | 2017-2021 | 2022 → 2026-09 |
|---|---|---|---|---|---|---|---|
| contre SPY | +0,57 | [0,09 à 1,02] | 0,012 | +0,54 | −0,05 | +1,02 | +0,56 |
| contre QQQ | +0,50 | [0,12 à 0,88] | 0,012 | +0,47 | −0,07 | +0,78 | +0,60 |

Sur ces mesures initiales, les deux p Holm valent 0,012. La différence reste positive à frais doublés, sur deux sous-périodes sur trois, et sur les cinq points de la grille. La sous-période 2012-2016 est légèrement négative contre les deux références.

| Point de grille | Sharpe | Pire baisse | Contre SPY | Contre QQQ |
|---|---|---|---|---|
| RSI 8 | 1,31 | −66,6 % | +0,38 | +0,31 |
| RSI 14 | 1,35 | −59,0 % | +0,42 | +0,35 |
| SMA de SPY 150 | 1,36 | −72,1 % | +0,43 | +0,36 |
| SMA de SPY 250 | 1,17 | −77,8 % | +0,24 | +0,17 |
| SMA courtes 30 | 1,41 | −57,3 % | +0,48 | +0,41 |

| Différence de Sharpe | Écart | IC 95 % | 2012-2016 | 2017-2021 | 2022 → 2026-09 |
|---|---|---|---|---|---|
| `base` − `sma200` | +0,59 | [0,28 à 0,90] | +0,05 | +0,89 | +0,73 |
| `base` − `tqqq` | +0,58 | [0,20 à 0,97] | −0,04 | +0,83 | +0,76 |

Le filtre de tendance seul et TQQQ détenu ont des Sharpe proches de celui de SPY. L’écart avec les références ne tient donc ni au seul levier ni au seul filtre de tendance, mais aux branches du RSI. L’arbre complet présente des corrélations hebdomadaires de 0,41 avec SPY et de 0,55 avec QQQ. Ses 4 086 évaluations se partagent entre TQQQ (3 390), TECL (225), TECS (184), UVXY (144), BSV (128) et SPXL (15). Une séance peut comporter plusieurs évaluations ; la cause n’a pas été recherchée.

En 2020 la valeur est multipliée par 16 : UVXY prend la hausse de la volatilité de février et mars, puis TQQQ et TECL le rebond. Hors de cette année, les écarts de Sharpe restent positifs, +0,31 et +0,35, sans test supplémentaire. La baisse de 52,5 % en TQQQ va du 29 août au 24 décembre 2018, avec retour au sommet le 15 avril 2019. Sur ces dates, TQQQ détenu perd 58,1 % et QQQ 22,8 %. Sur la période entière, le recul de TQQQ atteint 81,6 %.

</details>

<details>
<summary>Comparer avec les ordres en prix bruts sur les mêmes dates, avant correction</summary>

L’essai `check` recalcule les signaux sur l’historique en conservant les prix ajustés à l’exécution. Il retrouve la même courbe, avec un écart relatif maximal nul, les mêmes comptes d’évaluations et les 778 ordres de `base` : le signal recalculé est bien celui de Lean. L’essai `rule` passe ensuite aux prix bruts. Les contrôles SPY et QQQ présentent des ordres périodiques, sans doute le réinvestissement des dividendes, versés en liquide dans ce mode ; la cause n’a pas été vérifiée dans le journal des ordres.

| Essai (prix bruts) | Sharpe | CAGR | Pire baisse | Rotation / an | Frais / an | Ordres |
|---|---|---|---|---|---|---|
| `rule` (candidate) | 1,58 | 121,7 % | −50,6 % | 38,7 | 0,60 % | 866 |
| SPY détenu | 0,93 | 15,0 % | −33,6 % | 0,1 | 0,00 % | 61 |
| QQQ détenu | 1,00 | 20,1 % | −35,0 % | 0,1 | 0,00 % | 50 |
| `sma200` (contrôle) | 0,92 | 36,9 % | −59,4 % | 8,8 | 0,08 % | 215 |
| `tqqq` (contrôle) | 0,91 | 44,4 % | −81,6 % | 0,1 | 0,00 % | 20 |
| `rule`, frais doublés | 1,57 | 121,1 % | −50,8 % | 38,6 | 1,14 % | 866 |

| Différence de Sharpe de `rule` | Écart | IC 95 % | p Holm | Frais doublés | 2012-2016 | 2017-2021 | 2022 → 2026-09 |
|---|---|---|---|---|---|---|---|
| contre SPY | +0,65 | [0,17 à 1,10] | 0,004 | +0,64 | +0,23 | +1,04 | +0,56 |
| contre QQQ | +0,58 | [0,18 à 0,97] | 0,004 | +0,57 | +0,20 | +0,80 | +0,60 |

| Différence de Sharpe (descriptive) | Écart | IC 95 % | 2012-2016 | 2017-2021 | 2022 → 2026-09 |
|---|---|---|---|---|---|
| `rule` − `sma200` | +0,66 | [0,34 à 0,97] | +0,29 | +0,90 | +0,72 |
| `rule` − `tqqq` | +0,66 | [0,27 à 1,05] | +0,23 | +0,85 | +0,75 |

| Point de grille (prix bruts) | Sharpe | Pire baisse | Contre SPY | Contre QQQ |
|---|---|---|---|---|
| RSI 8 | 1,34 | −66,4 % | +0,41 | +0,34 |
| RSI 14 | 1,33 | −59,0 % | +0,40 | +0,34 |
| SMA de SPY 150 | 1,42 | −72,8 % | +0,49 | +0,42 |
| SMA de SPY 250 | 1,27 | −78,0 % | +0,34 | +0,27 |
| SMA courtes 30 | 1,50 | −55,6 % | +0,57 | +0,50 |

Le Sharpe QC de `rule` atteint 1,83, le PSR 90,4 % et la capacité estimée 200 millions de dollars. Les corrélations hebdomadaires avec SPY et QQQ sont de 0,38 et 0,51. Sans 2020, les écarts de Sharpe à taux nul atteignent +0,41 et +0,44. Ces écarts hors 2020 sont descriptifs, non testés. Malgré les trois conditions remplies sur la fenêtre historique, la question du choix des seuils reste entière. Cette expérience n’a pas été répétée après la correction des refus.

</details>

## Changer les fonds sans changer le signal

Les six ETF que l’arbre peut détenir sont américains et sans document d’informations clés au sens du règlement PRIIPs : un investisseur particulier européen ne peut pas les acheter. Les produits UCITS à levier quotidien se limitent en pratique au facteur 2 sur des indices larges ; il n’existe ni ETF de volatilité longue, ni ETF sectoriel ×3 haussier ou baissier.

Le mode `ucits` conserve les neuf instruments du calcul initial et traduit la décision avant exécution. TQQQ et TECL deviennent QLD (Nasdaq-100 ×2), SPXL devient SSO (S&P 500 ×2), UVXY, TECS et BSV deviennent SHV. Une position de volatilité peut ainsi devenir une position en bons du Trésor de 0 à 1 an. En 2020, année décisive pour la règle initiale, la première transposition gagne environ 99 %.

QLD, SSO et SHV sont des substituts américains. Ils servent d’équivalents des produits UCITS : même exposition quotidienne, même remise à niveau du levier chaque jour. Les produits UCITS à levier ×2 répliquent en général par swap et se traitent en euros. Cette expérience ne mesure ni les prix des produits européens, ni leur écart de suivi, ni le change euro-dollar. Les fonds à levier réajustent chaque jour leur exposition. Sur plusieurs séances, la trajectoire des cours compte autant que la variation entre les deux dates.

Le mode `lrs` pose une question plus simple, celle de la *Leverage Rotation Strategy* de Gayed et Bilello : que produit un passage de SSO à SHV lorsque SPY cesse de dépasser sa moyenne sur 200 séances ? Ce sont les paramètres de l’article, sans réglage. L’étude d’origine s’arrête en octobre 2015 et paraît en mars 2016. La comparaison retient donc les 2 576 séances du 1er avril 2016 au 30 juin 2026. La position du jour ne dépend que de la moyenne du moment : la découpe ne change pas la règle. À règle de tendance égale, le levier porte la croissance de 11,4 % à 18,2 % et le recul de 19,0 % à 36,5 %. Le Sharpe baisse de 0,14, avec un intervalle étroit, de −0,16 à −0,13.

Les deux adaptations reçoivent le verdict **`NO BEATS`** au sens du protocole, faute d’avantage établi. Ce verdict veut dire « avantage non démontré », pas « désavantage démontré ». Pour `ucits`, le recalcul après correction confirme cette conclusion. `ucits` n’est pas hors échantillon : les seuils de l’arbre datent de fin 2025, et la fenêtre est celle sur laquelle ils ont pu être réglés. Pour `lrs`, seules les mesures antérieures sont disponibles : hors échantillon, son Sharpe reste sous celui de SPY détenu (p Holm 0,67), sur deux sous-périodes sur trois.

<details>
<summary>Comparer les transpositions, les placements détenus et les contrôles</summary>

La première comparaison part du 3 janvier 2012 et s’arrête au 30 juin 2026. Ces tableaux précèdent le plafonnement des achats.

| Essai | Sharpe | CAGR | Pire baisse | Rotation / an | Frais / an | Ordres |
|---|---|---|---|---|---|---|
| `ucits` (candidate) | 1,14 | 40,0 % | −46,1 % | 30,5 | 0,96 % | 633 |
| `lrs` (candidate) | 0,85 | 18,6 % | −36,5 % | 9,1 | 0,21 % | 190 |
| SPY détenu | 0,93 | 15,0 % | −33,7 % | 0,1 | 0,00 % | 3 |
| QQQ détenu | 1,01 | 20,3 % | −35,1 % | 0,1 | 0,00 % | 2 |
| `sma1x` (contrôle) | 0,97 | 11,2 % | −19,0 % | 9,0 | 0,04 % | 177 |
| `sso` (contrôle) | 0,83 | 24,7 % | −59,2 % | 0,1 | 0,01 % | 3 |
| `qld` (contrôle) | 0,94 | 34,7 % | −63,6 % | 0,1 | 0,03 % | 6 |
| `base` avant correction, même fenêtre | 1,52 | 109,9 % | −52,5 % | 36,4 | 1,98 % | — |

La tranche suivante commence après la publication de la règle de tendance en mars 2016.

| Essai | Sharpe | CAGR | Pire baisse |
|---|---|---|---|
| `lrs` (candidate) | 0,82 | 18,2 % | −36,5 % |
| SPY détenu | 0,89 | 15,3 % | −33,7 % |
| `sma1x` (contrôle) | 0,96 | 11,4 % | −19,0 % |
| `sso` (contrôle) | 0,78 | 23,8 % | −59,2 % |

Les statistiques du moteur intègrent son taux sans risque.

| Essai | Sharpe | PSR | Capacité estimée |
|---|---|---|---|
| `ucits` | 1,02 | 28,5 % | 19 M$ |
| `lrs` | 0,64 | 3,4 % | 6,4 M$ |

Les écarts ci-dessous reviennent aux traces à taux nul. Les références sont SPY et QQQ détenus pour `ucits`, et SPY détenu pour `lrs`, la référence de l’article. La statistique, les sous-périodes et les conditions du BEATS sont celles de la mesure initiale ; la correction de Holm porte sur les trois comparaisons principales.

| Différence de Sharpe de `ucits` | Écart | IC 95 % | p Holm | 2012-2016 | 2017-2021 | 2022 → 2026-06 |
|---|---|---|---|---|---|---|
| contre SPY | +0,22 | [−0,12 à 0,54] | 0,33 | −0,01 | +0,34 | +0,27 |
| contre QQQ | +0,13 | [−0,11 à 0,40] | 0,33 | −0,03 | +0,09 | +0,28 |

| Différence de Sharpe de `lrs` (hors échantillon) | Écart | IC 95 % | p Holm | 2016-04 → 2019 | 2020-2022 | 2023 → 2026-06 |
|---|---|---|---|---|---|---|
| contre SPY | −0,07 | [−0,48 à 0,32] | 0,67 | −0,26 | +0,03 | −0,34 |

L’intervalle de `lrs`, de −0,48 à 0,32, est large : dix ans de séances ne départagent pas des écarts de Sharpe de cet ordre. Le run à frais doublés et la grille n’étaient prévus que pour une candidate dont la p Holm passe sous 0,05. Aucune ne l’a fait : ils n’ont pas été lancés.

| Différence de Sharpe | Fenêtre | Écart | IC 95 % |
|---|---|---|---|
| `ucits` − `base` avant correction (coût de la transposition) | 2012-01 → 2026-06 | −0,38 | [−0,62 à −0,15] |
| `ucits` − `qld` (apport de l’arbre sur QLD détenu) | 2012-01 → 2026-06 | +0,21 | [−0,04 à 0,47] |
| `lrs` − `sma1x` (apport du levier, même temporisation) | 2016-04 → 2026-06 | −0,14 | [−0,16 à −0,13] |
| `lrs` − `sso` (apport de la temporisation, même levier) | 2016-04 → 2026-06 | +0,04 | [−0,37 à 0,42] |
| `sma1x` − SPY | 2016-04 → 2026-06 | +0,08 | [−0,34 à 0,47] |
| `lrs` − SPY, fenêtre complète | 2012-01 → 2026-06 | −0,08 | [−0,42 à 0,24] |

Les signaux initiaux pour TQQQ, TECL, TECS, UVXY, BSV et SPXL représentent respectivement 82,7 %, 5,6 %, 4,6 %, 3,6 %, 3,2 % et 0,4 % des évaluations. Les deux titres sans équivalent UCITS, UVXY et TECS, pèsent donc 8,2 % des évaluations. Après substitution, les expositions se répartissent entre QLD (88,3 %), SHV (11,3 %) et SSO (0,4 %). Les corrélations hebdomadaires montent à 0,76 avec SPY et 0,86 avec QQQ : sans UVXY ni TECS, l’arbre devient un QLD temporisé.

Entre le 19 février et le 7 avril 2020, `ucits` perd 46,1 %, QLD 37,1 % et SPY 21,2 %. Le sommet est retrouvé le 6 juillet. C’est l’épisode où `base` gagnait avec UVXY. Contre QLD détenu, l’arbre garde un écart positif, +0,21, avec un intervalle qui contient zéro, surtout en 2022, où `ucits` perd 21,3 % contre 60,4 % pour QLD. La pire baisse de `lrs` court du 3 janvier 2022 au 14 mars 2023, avec retour au sommet le 7 mars 2024. Sur les mêmes dates, SSO perd 37,8 % et SPY 16,7 %. D’après la série de clôtures de SPY du backtest, SPY franchit sa moyenne une vingtaine de fois pendant cet épisode, contre aucun franchissement en 2017, 2021 ou 2024. À chaque franchissement, la règle bascule entre SSO et SHV.

Les frais courants de QLD et SSO sont estimés à environ 0,95 % par an. Les prix de SSO incorporent aussi le financement et le réajustement quotidien, sans attribution séparée. Les frais de transaction rapportés sont sans doute gonflés : les runs sont en prix ajustés, comme `base`, et le nombre de parts y est gonflé en début de période. Même tous frais retirés, le Sharpe passerait de 1,14 à 1,17 pour `ucits` et de 0,85 à 0,86 pour `lrs` : les verdicts ne changent pas.

</details>

## Exécution et suivi

Après la [configuration de LEAN](../../GETTING-STARTED.md), lancez depuis la racine du dépôt la simulation par défaut. Elle commence avec 100 000 dollars, du 1er janvier 2015 au 31 décembre 2024, chez Interactive Brokers (`SetBrokerageModel`), sur un compte sur marge et avec le modèle de frais de ce courtier. Pour retrouver les mesures corrigées, précisez `start=2012-01-01` et `end=2026-06-30`. Le projet initial porte le numéro 29687520 (clone du 4 avril 2026) ; les projets de chaque campagne de mesure sont listés en fin de document.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/LeveragedETFMomentum-QC"
```

| Paramètre | Choix utiles |
|---|---|
| `mode` | `base` par défaut, `ucits` pour traduire la cible, `sma200` pour TQQQ ou BSV, `lrs` pour SSO ou SHV, `sma1x` pour SPY ou SHV |
| Placements détenus | `mode=spy`, `qqq`, `tqqq`, `sso` ou `qld` |
| `prices` et `signal` | `adjusted` et `indicators` par défaut. Pour l’expérience `rule`, associer `prices=raw` et `signal=history` en mode `base` ; `raw` impose `history` |
| Périodes | `rsi_period=10`, `spy_sma_period=200`, `qqq_sma_period=20`, `tqqq_sma_period=20` |
| `fee_mult` | 1 pour les frais du courtier, 2 pour les doubler |

QLD, SSO et SHV ne sont souscrits que par les modes qui les utilisent. Avec les défauts, la règle de trading est celle d’origine.

Le [registre de suivi](../../ML-Training-Pipeline/shadow/registry.json) conserve sous `levetf-base` une révision du 10 octobre 2026 (`f1a93779`, projet 37796612) **antérieure au correctif**. Seul un verdict `BEATS` déclenche une telle inscription, régie par le [suivi en ombre #18923](https://github.com/jsboige/CoursIA/issues/18923) : ni `ucits` ni `lrs` ne sont gelées. Les [relevés](../../ML-Training-Pipeline/shadow/passes.csv) comptent 3, 14 puis 35 jours au 16 octobre, au 2 novembre et au 1er décembre. Le premier passage rejoue les séances du 10 au 15 octobre au code gelé et porte une pire baisse de −6,3 % avec une rotation de 0,33, chiffres non interprétables à cette taille de fenêtre ; le dernier porte le recul à 45,37 %. Un passage par mois allonge la série, qui constitue le hors-échantillon qui manque au verdict. À cette taille, elle ne valide ni le code corrigé ni les seuils.

<details>
<summary>Retrouver les sources des simulations et la comparaison hebdomadaire</summary>

Le projet initial porte le numéro 29687520 (clone du 4 avril 2026), rappelé ci-dessus. Les traces détaillées des simulations sont conservées hors dépôt. Les protocoles et résultats publiés permettent de distinguer les fenêtres.

- [Sélection et prix](https://github.com/jsboige/CoursIA/issues/19587), projet 37445148, traces `QC-traces/19587-leveraged-etf-momentum/`.
- [Transposition et règle de tendance](https://github.com/jsboige/CoursIA/issues/20141), projet 37587862, traces `QC-traces/20141-leveraged-etf-ucits/`. Son protocole est inscrit dans le corps de l’issue avant le premier backtest, dans le cadre de la [ligue de stratégies #19821](https://github.com/jsboige/CoursIA/issues/19821). Les runs s’arrêtent au 30 juin 2026 parce que les nœuds de backtest utilisés s’arrêtent 90 jours avant la date du jour.
- [Exécution et refus](https://github.com/jsboige/CoursIA/issues/20388), projets 37801405 et 37801425, traces `QC-traces/20388-levetf-fix/`. Les résultats du recalcul des verdicts (`results-remesure.json`, `results-grid.json`) et les deux scripts qui les produisent y sont aussi.
- Suivi en ombre : les traces du premier passage sont hors dépôt, sous `QC-traces/18923-ombre-levetf-base/2026-10-16/`.
- Le [relevé des stratégies comparées](../../ML-Training-Pipeline/shadow/league_members.json) référence `leveraged-etf-ucits`, avec la série du run ci-dessus lue dans sa trace, sans nouveau backtest. Sur 755 semaines du 13 janvier 2012 au 26 juin 2026, sa corrélation au portefeuille actions (#20365) atteint 0,64, avec un intervalle à 95 % de 0,58 à 0,70 (borne supérieure non arrondie 0,696). L’intervalle s’arrête juste sous le seuil de 0,7 de la règle d’entrée du panier. La corrélation à `base` atteint 0,77. Ces mesures décrivent la proximité des rendements et ne décident pas de l’entrée au panier.

</details>

## Références

[Leveraged ETF Momentum Allocator](https://www.quantconnect.com/strategies/60), de Grant Forman, décrit la règle initiale. [*Leverage for the Long Run — A Systematic Approach to Managing Risk and Magnifying Returns in Stocks*](https://ssrn.com/abstract=2741701), de M. A. Gayed et C. V. Bilello (SSRN 2741701, 2016), fournit la règle de tendance, que la mesure #20141 reprend. La [PR 19599](https://github.com/jsboige/CoursIA/pull/19599) porte l’arbitrage du verdict, le même protocole est appliqué à [`LongShortHarvest-QC`](../LongShortHarvest-QC/README.md) (#19450). La [version anglaise](README.en.md) précède les comparaisons détaillées. [Retour aux projets](../README.md).
