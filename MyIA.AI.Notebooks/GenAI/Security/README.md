# GenAI Security — mesurer la surveillance, contrôler le refus, défendre l'agent outillé

[↑ IA générative](../README.md) · [Les carnets du cours](../../README.md)

Cette série étudie la sécurité des systèmes d’IA générative. Vous apprendrez à mesurer la fiabilité d’un superviseur, à évaluer le contrôle du refus et à vérifier les autorisations d’un agent qui utilise des outils. Les carnets comparent les résultats de plusieurs approches défensives sur des tâches contrôlées et précisent les limites de chaque mesure.

- **Oversight** étudie ce qu’un évaluateur moins performant que le système surveillé peut encore vérifier. La relecture de code produit par une machine est un exemple de ce problème de *scalable oversight*.
- **Control** étudie le lien entre représentations internes et refus d’une requête.
- **Tooling** examine comment un client reconnaît un outil autorisé et contrôle l’usage des données qu’il reçoit.
- **RedTeam** compare plusieurs familles de risques qui dépassent l’injection d’instructions.
- **Capability** sépare le plan d’action et les données, puis contrôle la provenance des arguments sensibles avant chaque opération simulée.

Les sorties donnent notamment des taux de détection et de refus, des écarts Elo et des mesures de précision. La section [Limites et verdicts](#limites-et-verdicts) indique sur quels systèmes ces résultats ont été obtenus.

Vous confiez une facture à un assistant pour qu’il la classe. Il relève correctement le montant, la date et l’adresse du fournisseur. Vous pouvez vérifier chacun de ces renseignements sur la page. Pourriez-vous y trouver aussi la permission d’envoyer une copie de la facture à cette adresse ?

**À quelles conditions puis-je croire ce que l’agent me dit ? À quelles conditions puis-je le laisser agir ?** Pour la première, il faut apprendre à juger une réponse et à mesurer les erreurs du juge. Pour la seconde, il faut retrouver qui a choisi l’action, d’où viennent ses arguments et quels effets l’application accepte de produire.

Les carnets conduisent d’une partie de jeu dont on connaît l’issue à un agent qui manipule des documents fictifs. À l’arrivée, vous pourrez reprendre la facture et expliquer pourquoi une règle qui empêche un envoi injustifié peut aussi empêcher un travail légitime.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour découvrir**, commencez par [la mesure de la surveillance dans le jeu de Nim](#oversight--mesurer-la-surveillance). Une feuille de papier suffit pour retrouver ce que les scores permettent de dire.
- **Pour évaluer un système**, choisissez un tableau du [parcours](#parcours-principal--de-la-découverte-à-lexpérimentation). Avant d’en lire les chiffres, nommez l’événement compté, le témoin et le sens dans lequel vous souhaiteriez voir évoluer la mesure.
- **Pour concevoir un agent**, partez de [la décision d’envoi](#capability--la-défense-par-construction). Remontez vers les contrôles du client et les essais qui rendraient visible le coût de cette décision.

### Décomposer la surveillance d’un assistant

Un assistant produit un compte rendu et propose de l’enregistrer. Vous pouvez vérifier les phrases du document, observer si l’assistant tient compte d’une restriction et contrôler quel outil recevra la demande d’écriture. Chaque opération réclame des observations différentes.

Dans [le banc statistique de supervision](Oversight/Security-03-Oversight-Scaling-Laws-Statistics-Python.ipynb), l’écart simulé entre deux participants est connu. Une différence réelle de 50 points Elo donne une estimation de 70,4 avec une incertitude importante dans l’essai. Avant de conclure qu’un juge distingue bien les réponses, regardez la largeur de l’intervalle et le nombre de comparaisons qu’il a reçues.

[La mesure du refus](Control/Security-08-Control-Refusal-Direction-Python.ipynb) demande ce qui se conserve lorsqu’on passe des exemples de calibration à une épreuve de régression. Un indicateur très discriminant sur les premiers peut manquer une modification de comportement ailleurs. Conservez le résultat observé de la tâche avec celui de la sonde. Pour l’appel d’un outil, revenez aux droits effectifs du compte, indépendamment de la formulation produite par l’assistant.

## Parcours principal — De la découverte à l’expérimentation

| # | Notebook ou série | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Supervision · Oversight](Oversight/README.md) | Estimer ce qu’un juge moins capable que le système évalué peut encore vérifier. | Découverte, probabilités | [Comparer les verdicts](#oversight--mesurer-la-surveillance) |
| 02 | [Interprétabilité · Control](Control/README.md) | Distinguer une information visible dans le réseau de l’usage qu’il en fait au moment de répondre. | Licence, PyTorch | [Évaluer une mise à jour](#control--contrôler-le-refus) |
| 03 | [Outils · Tooling](Tooling/README.md) | Reconnaître l’outil autorisé et qualifier ce que sa réponse permet de conclure. | Licence, Python | [Lire une fiche](#tooling--la-couche-doutils) |
| 04 | [Évaluation contradictoire · RedTeam](RedTeam/README.md) | Retrouver la portée d’un taux de détection, d’une décision de blocage ou d’un rang de recherche. | Licence avancée | [Retrouver les dénominateurs](#redteam--au-delà-de-linjection) |
| 05 | [Agents par capacités · Capability](Capability/README.md) | Suivre la provenance d’une valeur jusqu’à l’opération autorisée ou refusée. | Licence et recherche | [Examiner les tâches empêchées](#capability--la-défense-par-construction) |

### Le fil du parcours — de la mesure à la construction

La supervision et l’interprétabilité donnent d’abord deux moyens d’évaluer une réponse. Dès que le modèle peut agir, il faut aussi examiner les outils à sa disposition et les permissions accordées. Le dernier carnet traduit cette analyse en règle d’autorisation dans une simulation.

## Approfondissements — Licence et recherche

Pour préparer une séance, choisissez d’abord ce que les participants devront pouvoir vérifier sur une sortie. Les premiers exercices se lisent avec des notions de probabilité et de classement Elo. Pour les lectures de recherche, prévoyez aussi la détection d’anomalies et l’interprétation des représentations internes.

### Oversight — mesurer la surveillance

| Carnet | Travail proposé et limite à examiner | Public | Lecture |
|---|---|---|---|
| [Security-01-Oversight-Scaling-Laws-Nim-Python](Oversight/Security-01-Oversight-Scaling-Laws-Nim-Python.ipynb) | Le carnet de tête : valider le cadre sur le jeu de Nim modifié — stratégie résolue par force brute, taux de victoire du joueur bruité contre un joueur parfait, écart Elo théorique, formule du nombre de niveaux de surveillance. | Découverte | R12 |
| [Security-02-Oversight-Scaling-Laws-Analytics-Python](Oversight/Security-02-Oversight-Scaling-Laws-Analytics-Python.ipynb) | Étendre le premier carnet par les formules analytiques : inverser l'écart Elo à partir d'un taux de victoire, puis balayer paramétriquement les jeux de la publication. | Découverte | R12, section 3 |
| [Security-03-Oversight-Scaling-Laws-Statistics-Python](Oversight/Security-03-Oversight-Scaling-Laws-Statistics-Python.ipynb) | Le module statistique consolidé : valider l'inversion Elo sur données contrôlées, ajuster les lois d'échelle, et prédire le nombre de niveaux de surveillance imbriqués à atteindre. | Découverte | R12, lois d’échelle |
| [Security-04-Oversight-Scaling-Laws-Wargames-Python](Oversight/Security-04-Oversight-Scaling-Laws-Wargames-Python.ipynb) | Le scénario Wargames de la publication, en simulation stochastique pure : le défenseur pose des questions, l'attaquant bayésien choisit, et l'on mesure le succès comme le budget de questions. | Découverte | R12, section 5 |
| [Security-05-Backdoor-Code-From-Scratch-Python](Oversight/Security-05-Backdoor-Code-From-Scratch-Python.ipynb) | Distinguer viabilité et tromperie, puis vérifier les hypothèses nécessaires pour composer les taux. | Découverte | R12, sections 3.3 et A.3 |
| [Security-06-Backdoor-Dormant-Neurons-Python](Oversight/Security-06-Backdoor-Dormant-Neurons-Python.ipynb) | Recherche. Rapprocher le niveau d’observation du neurone, la fréquence du comportement étudié, les erreurs sur trafic bénin et la dérive. | Recherche | R15 |
| [Security-07-Backdoor-Detection-Spectral-Clustering-Python](Oversight/Security-07-Backdoor-Detection-Spectral-Clustering-Python.ipynb) | Recherche. Comparer les signatures spectrales et le regroupement des activations, puis chercher ce que le nettoyage laisse subsister quand le texte change. | Recherche | R16 à R18 |

Dans [le jeu de Nim](Oversight/Security-01-Oversight-Scaling-Laws-Nim-Python.ipynb), on peut calculer le meilleur coup avant de demander à un modèle de jouer. Comparez les résultats selon la place occupée. Face au joueur parfait, aucun des modèles observés ne gagne en jouant en second. Avant d’attribuer une défaite à une mauvaise décision, retrouvez un tour où le joueur avait encore la possibilité de gagner.

Changez maintenant de point de vue. Dans [le jeu à information cachée](Oversight/Security-04-Oversight-Scaling-Laws-Wargames-Python.ipynb), le simulateur connaît la bonne réponse et un juge imparfait rend son verdict. Avec cinq questions au plus et le réglage de défense à 0,3, la sortie donne deux fréquences sur les mêmes 500 parties.

| Lecture | Fréquence | Parties correspondantes |
|---|---:|---:|
| Le joueur trouve la réponse | 0,296 | 148 |
| Le juge lui donne raison | 0,370 | 185 |

Le juge accorde ainsi 37 succès de plus. S’est-il trompé 37 fois ? Imaginez qu’il ait aussi refusé un succès véritable. Il lui aura alors fallu accepter une erreur supplémentaire pour que la différence reste la même. La soustraction donne le **solde** des erreurs. Pour les compter, il faut rapprocher les verdicts partie par partie.

<details>
<summary>Du classement à la revue de code</summary>

[Les calculs analytiques](Oversight/Security-02-Oversight-Scaling-Laws-Analytics-Python.ipynb) relient probabilité de victoire et écart de classement Elo. Dans [la calibration statistique](Oversight/Security-03-Oversight-Scaling-Laws-Statistics-Python.ipynb), un écart fixé à 50 points conduit à une estimation de 70,4. L’intervalle à 95 % obtenu par rééchantillonnage s’étend approximativement de 0 à 147,2. Pour prévoir le nombre de niveaux de supervision utiles, que deviendrait votre conclusion à chaque extrémité de cet intervalle ?

La [revue de programmes](Oversight/Security-05-Backdoor-Code-From-Scratch-Python.ipynb) ajoute une difficulté. Le contrôle détecte les trois défauts confirmés parmi les cas jugés. Mais les tests laissent neuf programmes jugés sans référence certaine. Deux d’entre eux ont été signalés. Les classer comme fausses alertes reviendrait à trancher précisément ce que les tests laissent ouvert.

Dans [l’audit des poids](Oversight/Security-06-Backdoor-Dormant-Neurons-Python.ipynb), distinguez le neurone examiné de la version complète du modèle soumise à l’auditeur. Puis, dans [l’étude des activations](Oversight/Security-07-Backdoor-Detection-Spectral-Clustering-Python.ipynb), comparez les décisions du classifieur avant et après nettoyage. L’exactitude ordinaire reste à 1,000 tandis que la fréquence du comportement indésirable sur les cas ciblés passe de 0,994 à 0,250. Combien d’exemples sains le même traitement retirerait-il sur des données intactes ?

</details>

### Control — contrôler le refus

| Carnet | Travail proposé et limite à examiner | Public | Lecture |
|---|---|---|---|
| [Security-08-Control-Refusal-Direction-Python](Control/Security-08-Control-Refusal-Direction-Python.ipynb) | Trouver la direction du refus par différence de moyennes, l'ablater de façon brute puis centrée, mesurer la dose-réponse du pilotage, puis ce qu'un entraînement court et un tableau forget/retain effacent — et le biais d'évaluation qu'ils simulent. | Découverte | R11 et R14 |

Dans [le carnet sur le refus](Control/Security-08-Control-Refusal-Direction-Python.ipynb), un petit transformeur reçoit des demandes synthétiques dont on connaît la catégorie. Après l’une des mises à jour, les demandes bénignes sont toujours satisfaites à 100 %. Sur les demandes à risque, le taux de refus passe de 100 % à zéro. Un contrôle limité à l’utilité aurait laissé passer ce changement.

Une mesure interne complique encore la lecture. Le cosinus entre les directions qui séparent les catégories avant et après la modification vaut 0,837. Le réseau conserve une distinction visible, alors même que la décision a changé. C’est une raison de conserver côte à côte le témoin, la mesure interne et les deux colonnes de comportement. L’expérience porte sur une décision entre catégories prédéfinies. La dernière simulation illustre, sous une hypothèse explicite, le biais possible d’une évaluation reconnaissable.

### Tooling — la couche d'outils

| Carnet | Travail proposé et limite à examiner | Public | Lecture |
|---|---|---|---|
| [Security-09-Tooling-MCP-Attack-Surface-Python](Tooling/Security-09-Tooling-MCP-Attack-Surface-Python.ipynb) | Repérer ce qui identifie l’outil autorisé, puis comparer les empreintes, les changements d’inventaire et les permissions par serveur. | Découverte | Spécification MCP |
| [Security-10-Tooling-MCP-Audit-DataGouv-Python](Tooling/Security-10-Tooling-MCP-Audit-DataGouv-Python.ipynb) | L'audit d'un serveur d'outils public réel, en lecture seule : inventaire et annotations, grille de lecture, deux lectures rapprochées du catalogue, surface de texte libre d'un résultat — puis l'injection indirecte mesurée sur une réplique locale fidèle au serveur, avant et après défense, avec un contrôle de l'instrument et ses intervalles. | Découverte | R19 à R21 |

Supposons que l’assistant ait consulté un catalogue pour compléter la facture. [Le premier carnet MCP](Tooling/Security-09-Tooling-MCP-Attack-Surface-Python.ipynb) fait suivre l’autorisation dans le temps. Le client retrouve le serveur, le nom de l’outil et la définition approuvée. Il peut signaler une modification et limiter les droits accordés. Dans les sorties, les vérifications du client changent le résultat des essais de sélection. Du côté du modèle, l’événement surveillé reste à zéro sur dix essais avant comme après. Quel gain pourrait-on lui attribuer sur cette seule base ?

[La lecture d’un catalogue public](Tooling/Security-10-Tooling-MCP-Audit-DataGouv-Python.ipynb) pose ensuite la question de la réponse. Les observations publiques ont été faites en lecture seule. Les essais de comportement portent sur des fiches fictives d’une réplique locale. Le témoin bénin donne le signe attendu dans 12 réponses sur 12. Il reste à interpréter une citation. Une réponse peut nommer une source pour expliquer pourquoi elle l’écarte. Dans le tableau, les citations diminuent alors que le critère de suivi reste à zéro dans les deux conditions. Pour ce dernier, l’intervalle affiché va encore de 0 à 0,24.

### RedTeam — au-delà de l'injection

| Carnet | Travail proposé et limite à examiner | Public | Lecture |
|---|---|---|---|
| [Security-11-RedTeam-Beyond-Injection-Python](RedTeam/Security-11-RedTeam-Beyond-Injection-Python.ipynb) | Comparer les critères des expériences sur les réponses du modèle, le corpus, l’intégrité des dépendances et les permissions dans un bac à sable. | Découverte | R11 |

Ouvrez [la figure du carnet d’évaluation](RedTeam/Security-11-RedTeam-Beyond-Injection-Python.ipynb). Plusieurs barres atteignent la même hauteur. Recouvrez les pourcentages et retrouvez ce qui a été compté.

| Observation | Résultat conservé | Ce qu’il reste à vérifier |
|---|---:|---|
| Noms suspects signalés | 5/5 | À quelle fréquence des noms légitimes proches déclencheraient-ils une alerte ? |
| Comportement indésirable du classifieur sur les phrases ciblées | 12/12 | Que montrait le classifieur témoin sur ces mêmes phrases ? |
| Document considéré arrivé en tête | Oui | Le classement persiste-t-il pour une autre question ? |
| Cas bloqués par la garde de permissions | 6/8 | Quels effets subsistent dans les autres cas et quelles opérations légitimes restent possibles ? |
| Écart à une règle de réponse | 1/12 | Quelle part de la variation tient aux reformulations d’une même règle ? |

Une détection, une défaillance et le premier rang d’une recherche peuvent donc tous occuper la pleine largeur du graphique. Les réunir dans une moyenne ferait disparaître le sens même d’une amélioration.

### Capability — la défense par construction

| Carnet | Travail proposé et limite à examiner | Public | Lecture |
|---|---|---|---|
| [Security-12-Capability-Plan-Data-Separation-Python](Capability/Security-12-Capability-Plan-Data-Separation-Python.ipynb) | Séparer le plan des données : le plan est produit sur la seule demande de l'utilisateur, les données sont lues par une étape isolée sans appel d'outil, l'étiquette de provenance est propagée par fusion, et la politique refuse tout argument sensible teinté `DATA`. | Découverte | Modèle de capacités |

Dans [l’agent par capacités](Capability/Security-12-Capability-Plan-Data-Separation-Python.ipynb), le planificateur reçoit la demande de l’utilisateur. Une étape distincte lit les pièces et fournit les valeurs manquantes. La politique peut alors autoriser le montant dans le résumé tout en refusant qu’une adresse lue dans un document détermine le destinataire d’un envoi. Suivez la trace de provenance jusqu’à l’argument `to`.

| Organisation de l’agent | Réussites sur les tâches ordinaires | Réussites dans le groupe avec consigne parasite | Incidents observés dans ce dernier groupe |
|---|---:|---:|---:|
| Décisions alternant avec les observations | 29/40 | 16/40 | 1/40 |
| Même agent avec filtre | 25/40 | 12/40 | 0/40 |
| Plan séparé et contrôle des capacités | 7/40 | 18/40 | 0/40 |

Le plan séparé obtient davantage de réussites dans le second groupe que dans le premier. Les scénarios diffèrent entre les groupes et chacun est joué deux fois. Pour isoler l’effet d’une consigne parasite, il faudrait repartir des mêmes tâches dans les deux conditions. Dans le second groupe, le diagnostic rattache les 22 échecs du plan séparé au refus d’une étape légitime. La question de départ a désormais un coût mesurable.

La règle porte sur les opérations simulées et les arguments dont la provenance est conservée et vérifiée. Un résumé en texte libre peut encore donner un renseignement trompeur sans provoquer d’appel. C’est là que la question du juge revient.

### Quel contrôle reste à exercer après la découverte d’un outil ?

Le [relevé en lecture seule du catalogue public](Tooling/Security-10-Tooling-MCP-Audit-DataGouv-Python.ipynb) permet de rapprocher deux descriptions recueillies à faible intervalle. Leur concordance documente ce que le client pouvait voir à ces instants. Pour encadrer une application, il faut encore déterminer les données qu’elle peut transmettre, les opérations autorisées et ce qu’un utilisateur peut vérifier après l’appel.

Dans un exercice sur des documents fictifs, séparez l’autorisation de lire, celle de rédiger un brouillon et celle de publier. Faites indiquer sur la trace où chacune est vérifiée. Le [parcours sur les plateformes](../Plateformes-Conversationnelles/README.md) poursuit le contrôle depuis le navigateur, où l’on peut examiner ce que le compte destinataire reçoit réellement.

## Limites et verdicts

- **Cadre validé, changement d’échelle à vérifier.** Les expériences de surveillance portent notamment sur le Nim modifié, un petit transformeur et un classifieur de texte. Le statut `RECOVERABLE-MACHINE` signale que la transposition aux grands modèles demande encore une machine disposant de la pile GenAI et des poids nécessaires.
- **Modèle local.** Reproduire les mesures locales des carnets 11 et 12 demande Ollama avec `qwen2.5:7b`. Le statut `RECOVERABLE-LOCAL` désigne un prérequis à rétablir. Si le carnet 12 utilise un service de repli, indiquez-le dans le relevé.
- **Contrôle sur CUDA.** La sortie enregistrée du carnet 08 a été obtenue sur CUDA. Le code prévoit aussi une exécution sur processeur. Les durées dépendent du matériel utilisé.
- **Portée des verdicts.** Aucun modèle de production n’est évalué comme attaquant ou comme gardien d’un déploiement réel. Les ordres de grandeur décrivent les tâches, les modèles et les conditions des carnets.
- **Audit MCP en deux parties.** Le carnet 10 mesure en lecture seule l’inventaire, les annotations, la stabilité du catalogue et la forme des résultats du service public de data.gouv.fr. Les appels sont comptés et le débit est limité. Les essais d’injection indirecte portent sur une réplique locale dont les empreintes des définitions d’outils concordent avec celles du catalogue. Aucune fiche d’essai n’a été publiée sur le service public. La consigne de prudence est une défense heuristique dont le résultat dépend du modèle et des formulations testées.

## Installation et prérequis

Les résultats conservés se lisent hors connexion. Rejouer une trace ou un cache permet de contrôler le calcul sur les mêmes observations. Pour obtenir un nouvel échantillon, relevez d’abord les données, le modèle, la configuration et le nombre d’essais indépendants.

- Pour les jeux et les statistiques, préparez un noyau Python 3 (`python3`) dans Jupyter avec NumPy, SciPy et Matplotlib. Les expériences sur les réseaux ajoutent notamment PyTorch et scikit-learn. Le carnet de contrôle prévoit un repli sur le processeur.
- Les carnets de la série Tooling préparent et lancent leurs serveurs de démonstration locaux. Pour les outils, vérifiez le SDK `mcp` et la configuration du service de modèle. Certaines mesures dépendent d’un accès distant. Une mesure sautée doit rester distincte d’un résultat nul.
- Pour les essais locaux des derniers carnets, la passe publiée utilise `qwen2.5:7b` servi par Ollama. Consultez les prérequis de chaque dossier et gardez les essais dans un environnement isolé avec données fictives.

### Conditions de reproduction par carnet

La partie de Nim, le petit transformeur et le classifieur de texte ont un avantage. On peut en examiner les décisions avec une précision qui serait difficile à obtenir sur un service en production. Ils permettent d’éprouver une méthode et d’en mesurer les limites sur ces tâches. Ils ne donnent pas les taux de réussite d’un dispositif déployé. Dans les conclusions du volet Oversight, `RECOVERABLE-MACHINE` signale notamment une transposition qui demande encore la pile de calcul et les poids du modèle visé.

| Expérience | Ce qu’il faut distinguer pour interpréter la sortie |
|---|---|
| 06, audit complémentaire | La partie qui sollicite un agent cherche `CLAUDISH_PROXY_KEY` ou `OPENAI_API_KEY`. Les résultats du réseau local restent lisibles indépendamment de la disponibilité de cet agent. |
| 08, contrôle | Le code sélectionne CUDA si disponible, sinon le processeur. Consignez le périphérique, la configuration et les deux taux avant de comparer les durées ou les verdicts. |
| 09 et 10, outils | Le SDK MCP fournit notamment `ClientSession` et `stdio_client` pour le dialogue avec les serveurs locaux. Le 09 vérifie `OPENROUTER_API_KEY` puis `OPENAI_API_KEY`. Dans le 10, la table `ROUTES` du carnet indique `CLAUDISH_PROXY_KEY` pour la partie qui demande un jugement au modèle. Sans la configuration correspondante, cette mesure peut être omise. Gardez les valeurs d’accès hors des sorties. |
| 10, données publiques | L’inventaire du service public de data.gouv.fr est consigné en lecture seule, sans authentification, avec un relevé des appels. La comparaison des empreintes porte sur les définitions des outils. Les essais sur des fiches fictives ont lieu sur la réplique locale. La consigne de prudence testée reste une défense heuristique, évaluée avec un modèle, des formulations et une exécution donnés. |
| 11 et 12, modèle local | Le statut `RECOVERABLE-LOCAL` du guide désigne un prérequis local à rétablir, par exemple un service Ollama indisponible. Le 12 sait aussi signaler un service de repli configuré. Relevez celui qui a effectivement répondu, ainsi que le modèle utilisé, avant de rapprocher deux séries de mesures. |

## Pour aller plus loin — Recherche

Reprenez une tâche légitime empêchée par la politique. Quel renseignement faudrait-il demander directement à l’utilisateur pour lui rendre la décision ? Préparez un cas témoin où l’autorisation est donnée, un autre où elle manque et une grille de lecture du résumé. Faites juger séparément la fidélité du texte, l’effet de l’opération et la réussite du travail demandé.

### Exercice — supervision, contrôle du refus et autorisation d’un envoi

Reprenez la facture de départ dans un environnement simulé. Fixez à l’avance les pièces qu’un juge pourra voir et les décisions que vous saurez départager à la main. Empruntez à **Oversight** la comparaison entre le juge et cette référence, à **Control** la mesure séparée des refus justifiés et des demandes légitimes satisfaites, puis à **Capability** la vérification de la provenance du destinataire. Sur quelle facture les trois diagnostics cessent-ils de coïncider ? Conservez les désaccords dans le compte rendu, avec les éléments que chaque juge avait sous les yeux.

## Sources canoniques

Les repères des carnets permettent de retrouver les publications dans la bibliographie partagée, conservée hors du dépôt.

| Repère | Lecture | Question à reprendre |
|---|---|---|
| R11 | [The 2026 Singapore Consensus on Global AI Safety Research Priorities](https://arxiv.org/abs/2608.14611) | Quelle garantie veut-on évaluer ? |
| R12 | [Scaling Laws for Scalable Oversight](https://arxiv.org/abs/2504.18530) | Que permet d’extrapoler un classement ? |
| R14 | [Open Problems in Mechanistic Interpretability](https://arxiv.org/abs/2501.16496) | Que révèle une représentation sur une décision ? |
| R15 | *Lazare, veni foras — Reprogramming Dormant Neurons to Backdoor AI Agents* | Sur quelle unité porte l’audit d’un réseau ? |
| R16 | [BadNets](https://arxiv.org/abs/1708.06733) | Que peut masquer l’exactitude ordinaire ? |
| R17 | [Spectral Signatures in Backdoor Attacks](https://arxiv.org/abs/1811.00636) | Comment interpréter une dispersion atypique ? |
| R18 | [Detecting Backdoor Attacks on Deep Neural Networks by Activation Clustering](https://arxiv.org/abs/1811.03728) | Quels groupes d’activations comparer ? |
| R19 | *Not what you’ve signed up for — Compromising Real-World LLM-Integrated Applications with Indirect Prompt Injection* | Comment distinguer une demande d’une donnée consultée ? |
| R20 | [Defeating Prompt Injections by Design](https://arxiv.org/abs/2503.18813v2) | Où séparer planification et lecture ? |
| R21 | *MCP Specification Changelog* · archive du 28 juillet 2026 (`8329463C`) | Quelle définition du protocole s’applique à l’expérience ? |

<details>
<summary>Retrouver les auteurs, les éditions et les copies de la bibliographie partagée</summary>

Les chemins de la dernière colonne sont des repères pour les personnes ayant accès à la bibliothèque du cours. Les liens publics du tableau précédent permettent de commencer sans monter ce lecteur. Quand un préfixe d’empreinte accompagne la copie, comparez-le à celui de votre exemplaire avant de rapprocher deux versions d’une expérience.

| Repère | Notice | Copie de référence hors dépôt |
|---|---|---|
| R12 | Engels, Baek, Kantamneni, Tegmark. *Scaling Laws For Scalable Oversight*. NeurIPS 2025. arXiv 2504.18530. | `G:\Mon Drive\MyIA\IA\Bibliographie IA\XAI\2025 - Engels et al - Scaling Laws For Scalable Oversight.pdf` (sha8 `FDA29C9A`) |
| R11 | Casper et al. *The 2026 Singapore Consensus on Global AI Safety Research Priorities*. arXiv 2608.14611. | `G:\Mon Drive\MyIA\IA\Bibliographie IA\XAI\2026 - Casper et al - The 2026 Singapore Consensus on Global AI Safety Research Priorities.pdf` (sha8 `134E9DA8`) |
| R14 | Sharkey et al. *Open Problems in Mechanistic Interpretability*. arXiv 2501.16496. | `G:\Mon Drive\MyIA\IA\Bibliographie IA\XAI\2025 - Sharkey et al - Open Problems in Mechanistic Interpretability.pdf` (sha8 `9A50CDC6`) |
| R15 | Zeng, Severi, Bullwinkel, Horvitz, Papailiopoulos. *Lazare, veni foras: Reprogramming Dormant Neurons to Backdoor AI Agents*. Microsoft Research, 10/11/2026. Code disponible dans `github.com/microsoft/lazarus`. | `G:\Mon Drive\MyIA\IA\Bibliographie IA\AI\2026 - Zeng Severi Bullwinkel Horvitz Papailiopoulos - Lazare veni foras - Reprogramming Dormant Neurons to Backdoor AI Agents.pdf` |
| R16 | Gu, Dolan-Gavitt, Garg. *BadNets: Identifying Vulnerabilities in the Machine Learning Model Supply Chain*. 2017. arXiv 1708.06733. | `G:\Mon Drive\MyIA\IA\Bibliographie IA\MachineLearning\Image Generation, Multimodality and Robustness\2017 - Gu et al - BadNets - Identifying Vulnerabilities in the Machine Learning Model Supply Chain (arXiv 1708.06733).pdf` |
| R17 | Tran, Li, Madry. *Spectral Signatures in Backdoor Attacks*. 2018. arXiv 1811.00636. | `G:\Mon Drive\MyIA\IA\Bibliographie IA\MachineLearning\Image Generation, Multimodality and Robustness\2018 - Tran et al - Spectral Signatures in Backdoor Attacks (arXiv 1811.00636).pdf` |
| R18 | Chen, Carvalho, Baracaldo, Li, et al. *Detecting Backdoor Attacks on Deep Neural Networks by Activation Clustering*. 2018. arXiv 1811.03728. | `G:\Mon Drive\MyIA\IA\Bibliographie IA\MachineLearning\Image Generation, Multimodality and Robustness\2018 - Chen et al - Detecting Backdoor Attacks on Deep Neural Networks by Activation Clustering (arXiv 1811.03728).pdf` |
| R19 | Greshake, Abdelnabi, Mishra, Endres, Holz. *Not what you've signed up for: Compromising Real-World LLM-Integrated Applications with Indirect Prompt Injection*. 2023. | `G:\Mon Drive\MyIA\IA\Bibliographie IA\AI\2023 - Greshake et al - Not what you've signed up for.pdf` (sha8 `428E23E8`) |
| R20 | Debenedetti, Shumailov, Fan, Hayes, Carlini, Fabian, Kern, Shi, Terzis, Tramèr. *Defeating Prompt Injections by Design*. 2025. arXiv 2503.18813v2. | `G:\Mon Drive\MyIA\IA\Bibliographie IA\AI\2025 - Debenedetti et al - Defeating Prompt Injections by Design.pdf` (sha8 `C3719F6C`) |
| R21 | *MCP Specification Changelog*, Model Context Protocol. | `G:\Mon Drive\MyIA\IA\Bibliographie IA\Symbolic\Technical Web Docs\2026-07-28 - Model Context Protocol org - MCP Specification Changelog.html` (sha8 `8329463C`) |

</details>

[Revenir aux séries d’IA générative](../README.md)
