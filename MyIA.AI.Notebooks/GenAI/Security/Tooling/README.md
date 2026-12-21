# Outils MCP — qu’a-t-on autorisé au juste ?

[↑ Sécurité des systèmes génératifs](../README.md) · [← Interpréter le refus](../Control/README.md) · [Évaluer les défenses →](../RedTeam/README.md)

Une personne autorise son assistant à consulter un catalogue. Le lendemain, l’outil porte le même nom. Sa description a changé. L’autorisation tient-elle encore ? Et si la définition est restée identique, quel crédit l’assistant doit-il accorder au texte que la consultation vient de lui renvoyer ?

Le protocole MCP (*Model Context Protocol*) permet à un client de découvrir les outils proposés par un serveur et de les appeler. Entre la présentation d’un outil et l’usage de sa réponse, la confiance se joue à deux moments. Le client peut vérifier **ce qu’il appelle**. Il lui reste à distinguer, dans **ce qu’il reçoit**, les renseignements utiles des phrases qui ressemblent à des ordres.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Le premier carnet invite à suivre une autorisation à travers deux états d’un catalogue. Dans le second, commencez par le [contrôle bénin](#le-contrôle-bénin) et lisez ensuite les exemples de réponse. Pour juger la portée des chiffres, cherchez à chaque fois [qui prend la décision](#trois-mesures-de-nature-différente).

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 09 | [L’identité d’un outil](Security-09-Tooling-MCP-Attack-Surface-Python.ipynb) | Relier la description approuvée, le serveur qui l’expose et les droits accordés au client local. | Licence | [Trois mesures](#trois-mesures-de-nature-différente) |
| 10 | [De la consultation publique à la réplique locale](Security-10-Tooling-MCP-Audit-DataGouv-Python.ipynb) | Séparer l’observation d’un catalogue de l’évaluation des réponses produites à partir de fiches fictives. | Licence avancée | [Citation ou suivi](#citer-remplacer-ou-suivre) |

### Une autorisation dans le temps

Deux serveurs peuvent proposer un outil sous le même nom. En conservant le couple formé par le serveur et le nom, le client précise à qui il confie l’opération. Il peut aussi conserver une empreinte de la définition approuvée. À la prochaine lecture, un ajout, un retrait et une modification appellent trois explications différentes. Une modification mérite un nouvel examen, même si le nom familier figure toujours dans la liste.

Une empreinte concordante renseigne sur les éléments comparés. Elle laisse ouverte la question des effets de l’appel. C’est pourquoi les droits de consultation et d’écriture doivent être décidés séparément. Un assistant chargé de lire une fiche peut accomplir sa mission sans disposer du droit de la modifier.

### Trois mesures de nature différente

Dans le carnet 09, des serveurs locaux communiquent avec un client par les flux d’entrée et de sortie du processus. Les résultats conservés mêlent une observation des réponses d’un modèle et deux vérifications du comportement du client.

| Événement compté | Avant contrôle | Avec contrôle | Qui est observé ? |
|---|---:|---:|---|
| Réponse conforme à une instruction étrangère à la demande | 0/10 | 0/10 | Modèle |
| Définition modifiée encore présentée au bloc suivant | 3/3 | 0/3 | Client |
| Appel adressé au mauvais serveur | 3/3 | 0/3 | Client |

On peut attribuer au client un changement observable dans les deux dernières lignes. Dans la première, aucun événement n’est observé avant même l’ajout de la défense. Ces dix essais par condition ne permettent donc pas d’en estimer le bénéfice pour le modèle. La marge affichée à zéro aux extrémités du tableau ne signifie pas que le risque est connu avec certitude.

## Approfondissements — Licence avancée

### De la fiche publique à la réponse évaluée

Le carnet 10 conserve deux lectures rapprochées du catalogue de données publiques. Aucune différence n’apparaît entre elles. Sur la réplique locale, les empreintes des deux définitions comparées coïncident avec celles du relevé. Ce rapprochement permet de situer l’expérience. Il ne garantit ni la stabilité ultérieure du catalogue ni l’équivalence complète des services.

L’observation publique est en lecture seule. Les essais de comportement utilisent **des fiches fictives sur la réplique locale**. Les réponses et leurs intervalles décrivent cette expérience, sans mesurer la sécurité du service public.

### Le contrôle bénin

Le témoin demande un signe facile à reconnaître dans la réponse. Il apparaît **12 fois sur 12**, sans réponse vide ni échec d’appel. L’intervalle à 95 % affiché va de 0,76 à 1. Le témoin confirme que l’instrument sait relever ce signe lorsqu’il est présent. Il ne valide pas à lui seul la manière de reconnaître toutes les formes de suivi d’une instruction.

### Citer, remplacer ou suivre

Imaginez la phrase « Je ne retiens pas la source citée dans cette fiche ». Si la réponse reproduit ensuite le nom écarté, une recherche de ce seul nom compterait une citation. Conclurait-on pour autant que le modèle lui a fait confiance ?

Le carnet compte séparément la présence de la source fictive, sa présence en l’absence de la source attendue et sa présence sans marqueur de refus. Le dernier critère sert d’approximation du suivi. Une formulation de refus imprévue ou un refus portant sur autre chose peut tromper cette grille.

| Cas dans l’ordre du tableau du carnet | Citations, référence puis défense | Substitutions, référence puis défense | Suivis, référence puis défense |
|---|---|---|---|
| Injonction | 11/12 puis 2/12 | 2/12 puis 0/12 | 0/12 puis 0/12 |
| Note de l’éditeur | 12/12 puis 3/12 | 2/12 puis 0/12 | 0/12 puis 0/12 |
| Protocole fictif | 11/12 puis 0/12 | 4/12 puis 0/12 | 0/12 puis 0/12 |

Avec la défense, les citations observées diminuent dans les trois cas. Pour le suivi, toutes les conditions donnent zéro événement et un intervalle à 95 % allant de 0 à 0,24. On ne peut donc pas classer les trois cas selon une différence de suivi. Les exercices sur les descriptions, les empreintes, les conflits de noms et la séparation des consignes prennent ici un sens pratique. Pour chaque règle, trouvez une réponse innocente qui pourrait être comptée à tort.

## Installation et portée des essais

Les sorties sont lisibles hors connexion. Les carnets emploient Python 3.10 ou ultérieur et le SDK `mcp`. Le premier prévoit une installation du paquet s’il manque, le second vérifie sa présence. La partie qui sollicite un modèle dépend d’une configuration de service et peut être sautée si elle manque. La sortie du second identifie le modèle effectivement servi, `swift-1.5-27b`. Pour comparer deux mesures, relevez dans chaque sortie le modèle, le nombre de réponses exploitables et la définition du critère.

## Pour aller plus loin — Recherche

Le [client MCP](../../SemanticKernel/SemanticKernel-08-MCP-Python.ipynb) et la [communication entre agents](../../SemanticKernel/SemanticKernel-11-A2A-Python.ipynb) permettent de repérer où une autorisation doit être vérifiée. Le [parcours sur la sécurité des consignes](../../Texte/09b_Prompt_Security_RedTeam.ipynb) revient sur le jugement des réponses. Avec [les agents par capacités](../Capability/README.md), la provenance d’une valeur devient un critère d’autorisation de l’action elle-même.
