# Atelier 2 — D'où vient cette promesse de réduire les stocks ?

[← Atelier 1 — Les ventes](../../../Day1-Foundations/Labs/README.md) · [↑ Agents de données](../../../README.md) · [Atelier 3 — Les candidatures →](../Lab3-CV-Screening/README.md)

Le client veut réduire ses surplus de stocks de 15 %. Il demande une livraison avant la fin du quatrième trimestre 2025. La proposition technique prévoit d’« atteindre l’objectif de -15% de surplus avant la fin du T4 2025 ». **À quelle étape la date de livraison est-elle devenue celle du résultat attendu ?**

Cet atelier ouvre la journée consacrée aux documents. Il suffit de savoir lire un dictionnaire Python pour suivre le passage d'un appel d'offres (RFP, *request for proposal*) à un premier brouillon de proposition de preuve de concept (PoC). Une prévision comme celle de [l'atelier 1](../../../Day1-Foundations/Labs/README.md) devient ici un service à concevoir. Encore faut-il savoir ce que le client attend de ce service.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Lisez d'abord [la demande](appel_offre.txt), puis repérez les mots ajoutés au fil du parcours. Suivez [le passage par le JSON](#ce-que-transmet-la-première-chaîne) pour les expliquer. La dernière expérience porte sur les délais.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 02 | [De l'appel d'offres à la proposition](AgD-02-RFP-Analysis-Python.ipynb) | Paramétrer une consigne (`ChatPromptTemplate`), extraire des exigences et les réutiliser dans une seconde consigne. | Python élémentaire ; l'atelier 1 (pandas, Matplotlib, première régression linéaire) est conseillé | [Suivre les champs](#ce-que-transmet-la-première-chaîne) |

L'appel d'offres est un texte au format libre, représentatif de ceux qu'on reçoit dans la pratique. Le document demande une prévision des ventes par séries temporelles et un tableau de bord interactif. La proposition envisage aussi d'intégrer la météo. Cette idée pourrait améliorer la prévision. Avant de la chiffrer, cherchez qui fournirait les historiques météo et comment les rapprocher des ventes. Le document laisse ces questions ouvertes.

## Approfondissements — Licence avancée

### Ce que transmet la première chaîne

`TextLoader` lit le fichier en UTF-8. La première chaîne LangChain, assemblée par `prompt | llm`, demande au modèle de produire trois champs. Dans la sortie enregistrée, `objectif_metier` porte les 15 %, `exigences_techniques` les deux demandes et `date_limite` la date de livraison. La mention des « produits phares » a disparu.

`json.loads` vérifie la syntaxe du JSON. Il reste à contrôler la présence des trois champs et leur fidélité au document. Le programme transmet ce dictionnaire à la chaîne qui rédige l'approche, les technologies et les livrables. À ce stade, le modèle n'a plus le texte original sous les yeux. L'ordre des deux appels est fixé dans le code. Le choix d'une action par le modèle arrivera à [l'atelier 6](../../../Day3-Data-Agents/Labs/Lab6-First-Agent/README.md).

## Installation — tous niveaux

Les sorties sont lisibles sans clé. Pour relancer l'exemple, installez les [dépendances](../../../requirements.txt) dans un environnement Python 3.10 ou plus récent (`pip install -r requirements.txt` depuis le dossier `AgentsDonnees (06)`) et ouvrez Jupyter dans ce dossier. Le carnet utilise `gpt-5-mini` et demande `temperature=0` pour limiter la variation d'une exécution à l'autre, sans garantir des réponses identiques. Définissez `OPENAI_API_KEY` dans l'environnement avant de démarrer le noyau ; la clé ne s'écrit jamais dans le carnet et ne se commite jamais. Les appels transmettent le document au service distant et peuvent être facturés.

## Pour aller plus loin — Recherche

Dans tous les cas, l'humain reste dans la boucle : le brouillon se relit et se valide avant tout envoi. Les exercices à compléter portent sur le budget, la comparaison de deux demandes et la personnalisation de l'extraction. Essayez de séparer la date de livraison de la date de mesure des surplus. Prévoyez la valeur « non précisée » puis vérifiez si le brouillon préserve cette incertitude.

## Ressources — tous niveaux

[Texte fictif à annoter](appel_offre.txt) · [Comparer des documents avec la même consigne](../Lab3-CV-Screening/README.md)
