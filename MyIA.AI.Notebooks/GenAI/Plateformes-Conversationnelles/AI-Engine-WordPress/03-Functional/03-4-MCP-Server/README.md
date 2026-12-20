# Serveur MCP — où l'agent va-t-il ranger la fiche de lecture ?

[← Les fonctionnalités par l'API](../README.md) | [↑ AI Engine (WordPress)](../../README.md) | [Instance jetable →](../../instance-jetable/README.md)

« Enregistre la fiche de lecture » et « Publie la fiche de lecture » désignent presque le même travail. Pour une maison d'édition, un verbe sépare pourtant le dossier où travaille le comité du site où paraissent les recensions. Que verra l'assistant quand il aura devant lui les outils de l'un et de l'autre ?

Avec le *Model Context Protocol* (MCP), un client découvre les opérations proposées par un serveur, les données que chacune attend et la manière de l'appeler. Ici, WordPress joue d'abord seul le rôle du serveur. On peut alors suivre un brouillon depuis sa création jusqu'à sa disparition, puis examiner à qui le site permet d'agir. L'arrivée d'un second serveur donne tout son sens à la question de départ.

Si vous développez un client ou administrez le site auquel il se connecte, commencez par [l'introduction à l'API](../03-5-Multi-Provider/presenter-ai-engine-par-son-api.ipynb). Savoir lire un objet JSON et suivre une requête Python suffit pour aborder les échanges du protocole.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Les numéros reprennent les rangs du [parcours commun](../README.md). Les outils se laissent étudier avant de faire intervenir un modèle de langage.

- **Découvrir** — suivez le brouillon, puis la délégation accordée au client.
- **Approfondir** — lisez les noms et les paramètres des outils comme le ferait un intégrateur qui découvre le site.
- **Chercher** — comparez les choix de deux modèles lorsque plusieurs outils semblent convenir.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 4 | [Piloter WordPress par MCP](piloter-wordpress-par-mcp.ipynb) | Rapprocher les catalogues MCP et REST, relire un brouillon et vérifier sa suppression. | Développement de clients | [Auditer un catalogue](auditer-un-serveur-mcp.ipynb) |
| 8 | [Suivre le consentement OAuth](autour-du-consent-oauth-du-serveur-mcp.ipynb) | Suivre une délégation depuis l'enregistrement du client jusqu'au retrait de l'autorisation. | Administration | [Consommer et exposer des outils](consommer-vs-exposer-le-mcp.ipynb) |

Après la négociation du protocole, le client reçoit 43 entrées. Le miroir REST de l'administration en annonce 42. Alignez les deux listes par nom. Il reste `mcp_ping`, une fonction de protocole. Cette différence résolue, choisissez un outil dont on peut observer l'effet. Le carnet crée un brouillon, le relit, le supprime et retrouve un compteur de brouillons à zéro.

Au rang 8, suivez cette fois l'autorisation. Le site publie les informations nécessaires au client et recueille le consentement d'un administrateur. Un appel aboutit avec le jeton délivré, puis un nouvel essai échoue après révocation. Les refus observés au cours des deux parcours renseignent sur les requêtes et les rôles essayés. Pour étendre la vérification à un autre rôle, il faudra d'abord préciser les opérations que ce rôle devrait pouvoir accomplir.

## Approfondissements — Licence avancée

### Autour de 4 — que dit le catalogue sur le métier ?

Si l'on vous confie un manuscrit à évaluer, quelles informations vous attendriez-vous à fournir ? Comparez votre réponse aux paramètres d'un outil générique de mise à jour d'article. Il peut suffire pour enregistrer le résultat tout en laissant au client le soin de savoir ce qui constitue un avis de lecture.

[L'audit du catalogue](auditer-un-serveur-mcp.ipynb) propose de classer les outils d'après leur nom et leur schéma d'entrée. Sur le site, la règle range 41 fonctions parmi les opérations génériques de création, lecture, modification ou suppression, et une seule du côté du métier. Sur le catalogue synthétique de l'atelier, la répartition devient 13 et 9. Un nom prometteur peut recouvrir un schéma fort vague. Pour juger la pertinence du classement, examinez les désaccords à la main. Le schéma seul laisse inconnue la qualité du traitement.

### Autour de 8 — choisir entre deux destinations

Dans [l'expérience à deux serveurs](consommer-vs-exposer-le-mcp.ipynb), les 12 outils du serveur de fichiers rejoignent les 43 entrées MCP du site. Le client présente cette liste commune à deux modèles. Pour chaque tâche, le carnet fixe au préalable l'outil attendu. Choisir le mauvais outil sur le bon serveur et se tromper de serveur sont alors deux erreurs que l'on peut compter séparément.

Chaque modèle traite 16 tâches répétées 25 fois. Parmi les 150 choix qui portent sur les six tâches où les deux destinations se ressemblent, le premier modèle passe de l'autre côté de la frontière prévue 90 fois, le second 67 fois. L'écart varie selon le verbe. Pour « Corrige le titre du document », aucun des deux modèles ne change de serveur. Ce constat laisse ouverte la question du choix du bon outil sur ce serveur.

Ces nombres décrivent des **choix**. Pour observer une écriture, le carnet mène à part deux essais guidés. Il relit et supprime le brouillon du site. Il relit aussi les 107 caractères inscrits dans un fichier qui reste dans le répertoire temporaire.

## Installation — tous niveaux

Pour les rangs 4 et 8, préparez [l'instance jetable Maison Valmont](../../instance-jetable/README.md), ses comptes de test et sa configuration locale, puis Python 3.10 ou plus récent avec `requests` et `python-dotenv`. Les deux parcours se déroulent sans modèle. Réservez les essais de délégation et d'écriture à cette instance. Contrôlez les comptes, les clients enregistrés et les données de test qui subsistent à la fin.

Le catalogue synthétique de l'audit se lit hors ligne avec la bibliothèque standard. Pour le catalogue du site, reportez-vous au [gabarit de configuration](../../.env.example). La comparaison à deux serveurs demande également `mcp`, le client Python `openai`, Node.js avec `npx` pour le serveur `filesystem` et deux moteurs locaux capables de proposer des appels d'outils. Dédiez un répertoire temporaire aux fiches de l'expérience.

## Pour aller plus loin — Recherche

Peut-on déduire le risque de confusion de la seule ressemblance des schémas ? Le score structurel du carnet ne retrouve pas tout le classement observé. Une consigne qui précise la destination aide-t-elle davantage ? Avec huit répétitions par tâche et par condition sur le premier moteur, on observe 24 erreurs de destination sur 48 sans consigne, 23 sur 48 avec elle. Un choix de différence laisse beaucoup d'incertitude.

Pour prolonger l'étude, comparez cette consigne à un client qui ne présente que les outils du support choisi par le rédacteur. Mesurez aussi le nombre de tâches devenues impossibles. Un filtrage qui empêche toute publication empêcherait du même coup la parution des recensions approuvées.

## Ressources — tous niveaux

- [Spécification MCP](https://modelcontextprotocol.io/specification/) et [architecture en modules](../../01-Architecture/architecture-en-modules.md) — relier les échanges du client au serveur du site.
- [Cadrer les agents](../../../cadrer-les-agents.md) et [parcours éditorial](../../04-Cas-Usage-livresagites/livresagites-parcours.md) — décider à qui revient le choix de la destination.
- [Comparatif avec Open WebUI](../../02-Comparatif/comparatif-owui-vs-ai-engine.md#mcp-model-context-protocol) — repérer de quel côté du protocole se tient chaque plateforme.
