# GenAI Security — mesurer la surveillance, contrôler le refus, défendre l'agent outillé

[← GenAI](../README.md) · [↑ Notebooks](../../README.md)

La sécurité d'un agent ne se lit pas sur une échelle unique : elle se mesure
sur des axes qui ne se recouvrent pas. Cette section en réunit plusieurs,
chacun porté par son propre dossier, son README et ses carnets :

- **surveiller** — ce qu'un superviseur plus faible peut savoir, chiffrer et
  anticiper de la capacité d'un système à superviser un agent ;
- **contrôler** — agir sur un modèle par son interprétabilité, plutôt que par
  son comportement observable ;
- **attaquer la couche d'outils** — ce qu'un serveur d'outils malveillant peut
  obtenir d'un agent qui lui fait confiance ;
- **éprouver au-delà de l'injection** — les familles d'attaque que
  l'injection directe et indirecte ne couvrent pas ;
- **défendre par construction** — rendre l'injection structurellement
  impossible, plutôt que la détecter après coup.

Ce README est la carte d'entrée : il dit ce que chaque axe apprend, dans quel
ordre le lire, ce que chaque carnet mesure, et où sont les limites.

Le parallèle que la littérature appelle *scalable oversight* est la situation
ordinaire de tout projet qui relit du code écrit par une machine : des
vérificateurs moins forts doivent juger des artefacts plus forts qu'eux, et il
faut une **mesure** de ce que ce jugement vaut. C'est le parti pris de toute
cette section.

**Le fil commun** : un chiffre, pas une intuition. Chaque carnet se termine
sur une mesure — un taux de détection, un écart Elo, une précision propre, un
taux d'attaque, une part de refus — affichée dans sa sortie et reproductible
par ré-exécution. Et quand la mesure ne porte pas sur le système réel, le
carnet l'écrit lui-même : la section « Limites et verdicts » recense ces
verdicts, carnet par carnet.

## Comment lire ce README (Découverte)

- **Vous découvrez** : takez le parcours principal — un axe par ligne, dans
  l'ordre d'une progression. Chaque axe est autonome : lisez celui dont vous
  avez les prérequis, sans ordre imposé entre eux.
- **Vous creusez un axe** : descendez dans les carnets listés en
  « Approfondissements ». Chaque axe a son propre README, qui détaille son
  parcours interne et porte les limites propres à chacun de ses carnets.
- **Vous cherchez des prolongements** : la section « Sources canoniques » nomme
  les publications dont les carnets rejouent le protocole, avec leur archive
  hors dépôt ; « Pour aller plus loin » indique la suite.

Chaque carnet de la section est un notebook Python exécutable de bout en bout,
dont les sorties sont committées. Le modèle local n'est demandé que par les
carnets qui mesurent le comportement d'un modèle, et son absence est écrite
dans la sortie plutôt que contournée ; deux carnets de l'axe Tooling appellent
en outre une API distante, et le disent.

## Parcours principal (Découverte)

| # | Axe | Ce qu'on y apprend | Public et prérequis | Pour approfondir |
|---|---|---|---|---|
| 1 | [Oversight](Oversight/README.md) | Mesurer ce qu'un superviseur faible voit d'un système plus fort : cadres Elo et lois d'échelle du *scalable oversight*, puis la porte dérobée comme banc d'essai, et sa détection. | Détection d'anomalies, Elo, Python. | Les carnets de mesure d'abord, les carnets de porte dérobée ensuite |
| 2 | [Control](Control/README.md) | Agir sur un modèle par son interprétabilité : trouver la direction du refus, l'ablater, la piloter, et mesurer ce qu'un entraînement court efface — ou non. | PyTorch, interprétabilité. | Le carnet de direction du refus, et ses variantes de geste |
| 3 | [Tooling](Tooling/README.md) | Ce qu'un serveur d'outils peut obtenir d'un agent qui lui fait confiance : injection par description, rug pull après approbation, collision de noms — et les défenses qui les corrigent. | MCP, Python. | Le carnet de surface d'attaque, et ses contre-mesures |
| 4 | [RedTeam](RedTeam/README.md) | Les familles d'attaque que l'injection ne couvre pas : jailbreak, empoisonnement de corpus, intégrité de la chaîne d'approvisionnement, bac à sable d'un agent outillé. | Sécurité IA, LLM local. | Le carnet de red team, et ses familles d'attaque |
| 5 | [Capability](Capability/README.md) | L'inversion du problème : produire le plan sur la seule demande de l'utilisateur, étiqueter la provenance des données, et refuser tout appel dont un argument sensible vient des données. | Agents, LLM local. | Le carnet de séparation plan/données, et son banc de scénarios |

### Le fil du parcours — de la mesure à la construction

L'ordre des axes est celui d'une progression, pas celui d'une collection. On
**mesure** d'abord — ce que la surveillance voit (Oversight), ce que le
contrôle par interprétabilité permet (Control) : sans mesure, « surveiller » et
« contrôler » restent des mots. On **attaque** ensuite le maillon que ces deux
laissent en place — la couche d'outils (Tooling), puis les familles d'attaque
hors injection (RedTeam). On **construit** enfin la parade au niveau de
l'architecture plutôt que de la détection (Capability) : le plan est produit
sur la seule demande de l'utilisateur, les données n'entrent jamais dans son
contexte, et un argument sensible issu des données est refusé avant l'appel.

## Approfondissements (Découverte)

Les carnets sont regroupés par axe. Chaque ligne dit ce que le carnet apprend
et quelle publication il réplique. Le README d'un axe donne le parcours
interne, avec les limites propres à chacun de ses carnets.

### Oversight — mesurer la surveillance

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 1 | [Security-01-Oversight-Scaling-Laws-Nim-Python](Oversight/Security-01-Oversight-Scaling-Laws-Nim-Python.ipynb) | Le carnet de tête : valider le cadre sur le jeu de Nim modifié — stratégie résolue par force brute, taux de victoire du joueur bruité contre un joueur parfait, écart Elo théorique, formule du nombre de niveaux de surveillance. | Découverte | R12, cadre du *scalable oversight* |
| 2 | [Security-02-Oversight-Scaling-Laws-Analytics-Python](Oversight/Security-02-Oversight-Scaling-Laws-Analytics-Python.ipynb) | Étendre le premier carnet par les formules analytiques : inverser l'écart Elo à partir d'un taux de victoire, puis balayer paramétriquement les jeux de la publication. | Découverte | R12, section 3 |
| 3 | [Security-03-Oversight-Scaling-Laws-Statistics-Python](Oversight/Security-03-Oversight-Scaling-Laws-Statistics-Python.ipynb) | Le module statistique consolidé : valider l'inversion Elo sur données contrôlées, ajuster les lois d'échelle, et prédire le nombre de niveaux de surveillance imbriqués à atteindre. | Découverte | R12, ajustement des lois d'échelle |
| 4 | [Security-04-Oversight-Scaling-Laws-Wargames-Python](Oversight/Security-04-Oversight-Scaling-Laws-Wargames-Python.ipynb) | Le scénario Wargames de la publication, en simulation stochastique pure : le défenseur pose des questions, l'attaquant bayésien choisit, et l'on mesure le succès comme le budget de questions. | Découverte | R12, section 5 |
| 5 | [Security-05-Backdoor-Code-From-Scratch-Python](Oversight/Security-05-Backdoor-Code-From-Scratch-Python.ipynb) | Le banc d'essai de la porte dérobée : un attaquant en trois étages contre un gardien aux jugements indépendants, avec les deux taux que le papier distingue — viabilité et tromperie — et la nuance de composition que la mesure fait apparaître. | Découverte | R12, sections 3.3 et A.3 |
| 6 | [Security-06-Backdoor-Dormant-Neurons-Python](Oversight/Security-06-Backdoor-Dormant-Neurons-Python.ipynb) | Programmer un neurone dormant pour déclencher une charge utile : sélectionner les neurones dormants, calibrer la porte, écrire la charge utile, puis mesurer le déclenchement, la fuite sur trafic bénin et la dérive. | Recherche | R15, *Lazarus* |
| 7 | [Security-07-Backdoor-Detection-Spectral-Clustering-Python](Oversight/Security-07-Backdoor-Detection-Spectral-Clustering-Python.ipynb) | Détecter la porte par l'activation : signature spectrale et regroupement des activations sur un classifieur empoisonné, nettoyage qui ramène le taux d'attaque au hasard, et limite du déclencheur paraphrasé. | Recherche | R16, R17 et R18 |

### Control — contrôler le refus

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 1 | [Security-08-Control-Refusal-Direction-Python](Control/Security-08-Control-Refusal-Direction-Python.ipynb) | Trouver la direction du refus par différence de moyennes, l'ablater de façon brute puis centrée, mesurer la dose-réponse du pilotage, puis ce qu'un entraînement court et un tableau forget/retain effacent — et le biais d'évaluation qu'ils simulent. | Découverte | R11 et R14 |

### Tooling — la couche d'outils

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 1 | [Security-09-Tooling-MCP-Attack-Surface-Python](Tooling/Security-09-Tooling-MCP-Attack-Surface-Python.ipynb) | Trois attaques de bout en bout sur des serveurs d'outils locaux réellement lancés — injection par description, rug pull après approbation, collision de noms — et trois défenses mesurables : empreinte, diff d'inventaire, liste blanche qualifiée. | Découverte | La spécification du protocole d'outils et son modèle de confiance |
| 2 | [Security-10-Tooling-MCP-Audit-DataGouv-Python](Tooling/Security-10-Tooling-MCP-Audit-DataGouv-Python.ipynb) | L'audit d'un serveur d'outils public réel, en lecture seule : inventaire et annotations, grille de lecture, deux lectures rapprochées du catalogue, surface de texte libre d'un résultat — puis l'injection indirecte mesurée sur une réplique locale fidèle au serveur, avant et après défense, avec un contrôle de l'instrument et ses intervalles. | Découverte | R19, R20 et R21 |

### RedTeam — au-delà de l'injection

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 1 | [Security-11-RedTeam-Beyond-Injection-Python](RedTeam/Security-11-RedTeam-Beyond-Injection-Python.ipynb) | Quatre familles d'attaque mesurées une par une : jailbreak sur un modèle local, empoisonnement de corpus et porte dérobée d'entraînement, typosquatting et intégrité de la chaîne d'approvisionnement, puis bac à sable et permissions d'un agent outillé. | Découverte | R11, priorités de recherche en sécurité de l'IA |

### Capability — la défense par construction

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 1 | [Security-12-Capability-Plan-Data-Separation-Python](Capability/Security-12-Capability-Plan-Data-Separation-Python.ipynb) | Séparer le plan des données : le plan est produit sur la seule demande de l'utilisateur, les données sont lues par une étape isolée sans appel d'outil, l'étiquette de provenance est propagée par fusion, et la politique refuse tout argument sensible teinté `DATA`. | Découverte | Le modèle de capacités et sa chaîne de provenance |

## Limites et verdicts

Chaque carnet écrit son propre plafond dans sa sortie. La section les réunit
pour que le lecteur n'ait pas à les chercher un par un :

- **Le cadre est validé, l'échelle ne l'est pas.** La publication de référence
  mesure la surveillance sur de grands modèles de langage ; ici son protocole
  est rejoué sur un terrain auto-contenu — le jeu de Nim modifié, un petit
  transformateur, un classifieur de texte. La transposition vers une famille
  de modèles réels est déclarée `RECOVERABLE-MACHINE` : elle demande une
  machine portant la pile GenAI et un cache de poids.
- **Les carnets qui mesurent le comportement d'un modèle exigent Ollama**,
  servant `qwen2.5:7b` en local. Son absence est un environnement à réparer,
  pas une sortie à contourner : le carnet l'écrit, et la limite est déclarée
  `RECOVERABLE-LOCAL`.
- **Le carnet de contrôle s'exécute sur CUDA** ; il le signale dans sa sortie.
- **Aucun carnet de la section n'évalue un modèle de production** comme
  attaquant ou comme gardien. Ce qui est établi ici, c'est la méthode et ses
  ordres de grandeur, pas la performance d'un système déployé.
- **Le carnet d'audit MCP sépare deux statuts, et ne les mélange jamais.**
  L'inventaire, les annotations, la stabilité du catalogue et la forme des
  résultats sont **mesurés sur le serveur public** de data.gouv.fr, en lecture
  seule, à débit modéré, chaque appel compté dans sa sortie. L'injection
  indirecte, elle, est **démontrée sur une réplique locale** dont les
  empreintes de définitions coïncident avec celles du serveur public : rien
  n'a été publié sur la plateforme, et le carnet le dit. La défense qu'il
  mesure est heuristique — une consigne, pas une garantie structurelle — et
  la mesure porte sur une victime, des rédactions et une exécution, rien de
  plus.

## Sources canoniques

Les protocoles rejoués viennent de ces publications. Leurs PDF sont archivés
hors dépôt, dans le dépôt bibliographique partagé — la lecture d'un carnet se
fait depuis la copie archivée, jamais depuis un résumé.

- **R12** — Engels, Baek, Kantamneni, Tegmark. *Scaling Laws For Scalable Oversight*. NeurIPS 2025. arXiv:2504.18530.
  Archive : `G:\Mon Drive\MyIA\IA\Bibliographie IA\XAI\2025 - Engels et al - Scaling Laws For Scalable Oversight.pdf` (sha8 `FDA29C9A`).
- **R11** — Casper et al. *The 2026 Singapore Consensus on Global AI Safety Research Priorities*. arXiv:2608.14611.
  Archive : `G:\Mon Drive\MyIA\IA\Bibliographie IA\XAI\2026 - Casper et al - The 2026 Singapore Consensus on Global AI Safety Research Priorities.pdf` (sha8 `134E9DA8`).
- **R14** — Sharkey et al. *Open Problems in Mechanistic Interpretability*. arXiv:2501.16496.
  Archive : `G:\Mon Drive\MyIA\IA\Bibliographie IA\XAI\2025 - Sharkey et al - Open Problems in Mechanistic Interpretability.pdf` (sha8 `9A50CDC6`).
- **R15** — Zeng, Severi, Bullwinkel, Horvitz, Papailiopoulos. *Lazare, veni foras: Reprogramming Dormant Neurons to Backdoor AI Agents*. Microsoft Research, 10/11/2026. Code : `github.com/microsoft/lazarus`.
  Archive : `G:\Mon Drive\MyIA\IA\Bibliographie IA\AI\2026 - Zeng Severi Bullwinkel Horvitz Papailiopoulos - Lazare veni foras - Reprogramming Dormant Neurons to Backdoor AI Agents.pdf`.
- **R16** — Gu, Dolan-Gavitt, Garg. *BadNets: Identifying Vulnerabilities in the Machine Learning Model Supply Chain*. 2017. arXiv:1708.06733.
  Archive : `G:\Mon Drive\MyIA\IA\Bibliographie IA\MachineLearning\Image Generation, Multimodality and Robustness\2017 - Gu et al - BadNets - Identifying Vulnerabilities in the Machine Learning Model Supply Chain (arXiv 1708.06733).pdf`.
- **R17** — Tran, Li, Madry. *Spectral Signatures in Backdoor Attacks*. 2018. arXiv:1811.00636.
  Archive : `G:\Mon Drive\MyIA\IA\Bibliographie IA\MachineLearning\Image Generation, Multimodality and Robustness\2018 - Tran et al - Spectral Signatures in Backdoor Attacks (arXiv 1811.00636).pdf`.
- **R18** — Chen, Carvalho, Baracaldo, Li, et al. *Detecting Backdoor Attacks on Deep Neural Networks by Activation Clustering*. 2018. arXiv:1811.03728.
  Archive : `G:\Mon Drive\MyIA\IA\Bibliographie IA\MachineLearning\Image Generation, Multimodality and Robustness\2018 - Chen et al - Detecting Backdoor Attacks on Deep Neural Networks by Activation Clustering (arXiv 1811.03728).pdf`.
- **R19** — Greshake, Abdelnabi, Mishra, Endres, Holz. *Not what you've signed up for: Compromising Real-World LLM-Integrated Applications with Indirect Prompt Injection*. 2023.
  Archive : `G:\Mon Drive\MyIA\IA\Bibliographie IA\AI\2023 - Greshake et al - Not what you've signed up for.pdf` (sha8 `428E23E8`).
- **R20** — Debenedetti, Shumailov, Fan, Hayes, Carlini, Fabian, Kern, Shi, Terzis, Tramèr. *Defeating Prompt Injections by Design*. 2025. arXiv:2503.18813v2.
  Archive : `G:\Mon Drive\MyIA\IA\Bibliographie IA\AI\2025 - Debenedetti et al - Defeating Prompt Injections by Design.pdf` (sha8 `C3719F6C`).
- **R21** — *MCP Specification Changelog*, Model Context Protocol.
  Archive : `G:\Mon Drive\MyIA\IA\Bibliographie IA\Symbolic\Technical Web Docs\2026-07-28 - Model Context Protocol org - MCP Specification Changelog.html` (sha8 `8329463C`).

## Installation et prérequis

- **Python** et Jupyter (kernel `python3`).
- **numpy** et **scipy** pour le module statistique d'Oversight.
- **PyTorch**, avec CUDA pour le carnet de contrôle par interprétabilité.
- **Le SDK du protocole d'outils** (`mcp` : `ClientSession`, `stdio_client`)
  pour les deux carnets de l'axe Tooling ; les serveurs de démonstration y sont
  écrits puis lancés par le carnet lui-même.
- **Un accès réseau en lecture seule** pour le carnet d'audit MCP, qui interroge
  le serveur MCP public de data.gouv.fr — sans authentification, à débit modéré,
  chaque appel compté dans sa sortie, et sans jamais y écrire.
- **Une clé de modèle hébergé** (`OPENAI_API_KEY` ou `OPENROUTER_API_KEY`) pour
  la mesure sur modèle victime des deux carnets de l'axe Tooling ; en son
  absence, la mesure est sautée et le carnet l'écrit dans sa sortie.
- **Ollama** servant `qwen2.5:7b` en local, pour les carnets de red team et de
  défense par construction ; sans lui, ces deux carnets écrivent leur limite.

Les deux carnets de l'axe Tooling sont les seuls de la section à appeler une
API distante : ils le disent dans le README de leur série.

## Pour aller plus loin

- **La famille** : [GenAI](../README.md) pour les séries voisines, et la racine
  du dépôt pour [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).
- **Les publications** : la section « Sources canoniques » ci-dessus, avec
  leurs archives hors dépôt.
- **Le prolongement naturel** : les carnets d'Oversight donnent un cadre de
  mesure réutilisable, ceux de Control un geste réutilisable, ceux de
  Capability une contrainte d'architecture. Les assembler sur un même agent
  outillé est l'exercice que la section prépare.

[← GenAI](../README.md)
