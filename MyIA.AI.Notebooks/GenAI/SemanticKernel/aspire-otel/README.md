# Semantic Kernel — Retrouver dans Aspire la trace d’un appel Python

[← Semantic Kernel](../README.md) · [Filtres et observabilité en Python](../SemanticKernel-04-Filters-Observability-Python.ipynb) · [AppHost](SkOtel.AppHost/apphost.cs)

« Donne une phrase courte expliquant ce qu’est l’observabilité. » Dans le carnet 04, la réponse tient en une phrase. Le tableau de bord Aspire retrouve pourtant deux opérations pour cette seule question. Le modèle a-t-il été appelé deux fois ?

Pour le savoir, suivez le travail du noyau Python. Semantic Kernel invoque une fonction nommée `definition_observabilite`. Au cours de cette invocation, un service de conversation produit une réponse. OpenTelemetry décrit chaque opération par un **span**, un enregistrement daté qui porte un nom et des attributs. Le protocole OTLP transporte ces enregistrements jusqu’au tableau de bord .NET. C’est le carnet qui interroge le modèle et Aspire qui reçoit les traces.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour comprendre les deux opérations**, suivez le [parcours](#parcours-principal--découverte) dans les sorties du carnet, sans lancer de service.
- **Pour observer votre propre appel**, démarrez [le tableau de bord autonome](#installation--une-expérience-locale) avant la section 6.
- **Pour expliquer une trace manquante**, séparez [émission, transport et relecture](#approfondissements--retrouver-le-bon-appel), puis essayez le [contrôle sans collecteur](#pour-aller-plus-loin--recherche).

## Parcours principal — Découverte

| Étape du [carnet SemanticKernel-04](../SemanticKernel-04-Filters-Observability-Python.ipynb) | Observation | Ce qu'on y apprend |
|---|---|---|
| Entourer une fonction | Le filtre écrit une ligne avant `math.add`, puis une autre avec le résultat 8. | Pour déterminer ce qui s’est passé, on peut commencer par encadrer une seule opération. |
| Interrompre un calcul | Le filtre de validation refuse un argument négatif. | Une invocation commencée peut s’arrêter avant le calcul. Le journal aide à localiser la décision. |
| Lire une consigne | Le filtre de rendu intervient avant l’envoi au modèle. | La consigne construite par le programme peut différer du texte saisi. |
| Observer une réponse | La section 6 affiche les attributs `gen_ai.*`, puis les relit dans Aspire. | Les noms `execute_tool` et `chat` distinguent l’invocation de la fonction et l’échange avec le modèle. |

Dans la sortie enregistrée, le span `chat` porte les compteurs d’usage, avec 26 jetons en entrée et 693 en sortie. Ils décrivent cet appel précis. Compter les spans ou les mots de la phrase visible donnerait deux autres mesures.

## Approfondissements — Retrouver le bon appel

La section 6 configure deux voies d’observation. La première imprime dans le carnet quelques attributs choisis à la fin de chaque opération. La seconde envoie les traces par lots au tableau de bord. Pour distinguer un problème de collecte d’un problème d’affichage, vérifiez les étapes dans cet ordre.

1. **Émission.** Semantic Kernel lit ses réglages de diagnostic à l’import. La cellule de configuration les recharge après avoir activé les diagnostics. Cherchez ensuite les lignes `[span capturé]` dans la sortie de l’appel.
2. **Transport.** Au moment de la configuration, le carnet teste le port local 4317. S’il est fermé, l’affichage dans le carnet reste disponible. Démarrer Aspire après cette étape ne raccorde pas rétroactivement l’exportateur. Vérifiez le message de branchement de l’exportateur OTLP. La dernière ligne de configuration est imprimée même quand le branchement échoue.
3. **Relecture.** La dernière cellule de cette séquence interroge `/api/telemetry/spans` sur le port 18888. Elle retient le service `sk-filters-observability` et les opérations portant des attributs `gen_ai.*`. Elle fait jusqu’à quinze tentatives pour laisser arriver les lots.

L’heure de départ est relevée juste avant l’appel. Le filtre admet deux secondes de marge. Si vous lancez la relecture seule sans cette heure en mémoire, une ancienne trace peut réapparaître. Même avec le filtre, deux appels rapprochés du même service peuvent se confondre.

## Installation — Une expérience locale

### Préparer le tableau de bord

Sur un poste de développement isolé, prévoyez le SDK .NET 10 (10.0.110 ou ultérieur dans cette série) et la CLI Aspire. Si nécessaire, installez cette dernière avec `dotnet tool install --global aspire.cli` : elle fournit la commande `aspire`, et l’ancienne « charge de travail » (workload) Aspire est dépréciée sous .NET 10. Vérifiez les options de votre version avec `aspire dashboard run --help`.

Le tableau de bord Aspire a un mode autonome (*standalone*), conçu pour recevoir la télémétrie d’applications externes, ici le carnet Python. C’est le mode recommandé pour le carnet.

La configuration suivante ouvre le tableau de bord et son API **sans authentification**. Réservez-la à la boucle locale, sans publication de port ni tunnel. Travaillez sur des données fictives. Les diagnostics sensibles sont activés dans le carnet. Le filtrage de ce qu’il imprime à l’écran ne limite pas les données transmises par l’exportateur.

```bash
aspire dashboard run \
  --allow-anonymous \
  --otlp-grpc-url http://localhost:4317 \
  --frontend-url http://localhost:18888 \
  --non-interactive --nologo \
  -- --Dashboard:Api:Enabled=true --Dashboard:Api:AuthMode=Unsecured
```

### Émettre et relire

Ouvrez le [carnet SemanticKernel-04](../SemanticKernel-04-Filters-Observability-Python.ipynb) depuis son dossier avec les dépendances Python de la [série](../README.md), le SDK OpenTelemetry et l’exportateur `opentelemetry-exporter-otlp-proto-grpc`. La cellule d’appel de la section 6 utilise le service configuré dans le carnet et demande sa clé dédiée `CLAUDISH_PROXY_KEY`. Elle charge `../.env` depuis le dossier du carnet. La seule clé `OPENAI_API_KEY` des exemples précédents ne suffit pas. Sans accès autorisé à ce service, utilisez les sorties enregistrées.

Avec un noyau neuf, exécutez la configuration, l’appel et la relecture dans cet ordre. Si le tableau de bord a démarré trop tard, repartez d’un noyau neuf pour réinstaller correctement le fournisseur de traces. Dans un second terminal, vous pouvez aussi examiner les spans reçus.

```bash
aspire otel spans --dashboard-url http://localhost:18888 --search gen_ai --non-interactive --nologo
```

Arrêtez le tableau de bord après l’essai. Gardez les journaux détaillés privés. L’exercice d’anonymisation du carnet reste à compléter.

### Étudier le rôle de l’AppHost

Le dossier [`SkOtel.AppHost/`](SkOtel.AppHost/) contient l’AppHost minimal, que la CLI lance par `aspire run`. Pour explorer ce mode orchestré séparément, depuis `aspire-otel/`, lancez la commande suivante.

```bash
aspire run --apphost SkOtel.AppHost/apphost.cs
```

Le [programme](SkOtel.AppHost/apphost.cs) est une application *file-based* .NET 10 : un seul fichier, sans projet, dont la directive `#:sdk` charge `Aspire.AppHost.Sdk` 13.4.6 et, par lui, le paquet `Aspire.Hosting.AppHost` 13.4.6. Il n’ajoute aucune ressource. Son seul rôle est d’exposer au démarrage le tableau de bord et un point de collecte OTLP (`http://localhost:4317` en gRPC, `4318` en HTTP).

Comparez les [profils de lancement](SkOtel.AppHost/apphost.run.json) aux adresses et conditions d’accès annoncées par la CLI. Dans ce mode géré par la CLI (*CLI-managed*), le point de collecte OTLP est automatiquement protégé par une clé d’API et les variables `ASPIRE_DASHBOARD_OTLP_*` sont ignorées. Cela convient aux ressources .NET de l’AppHost, pas à un client Python externe qui n’a reçu aucune clé. Le client Python de l’exercice envoie ses traces sans clé OTLP et suppose que l’API de lecture est accessible sur 18888 : pour le carnet, gardez le tableau de bord autonome.

## Pour aller plus loin — Recherche

Démarrez un noyau neuf avec le tableau de bord arrêté. Prévoyez ce que vous verrez dans la console, puis dans la cellule de relecture. Recommencez avec le tableau de bord lancé avant la configuration. Quelle observation établit que le programme a émis une trace ? Laquelle établit qu’un autre processus l’a reçue ? Pour isoler deux appels quasi simultanés, cherchez quel identifiant de trace il faudrait suivre localement.

## Ressources — Tous niveaux

- Le [carnet SemanticKernel-03 sur les agents](../SemanticKernel-03-Agents-Python.ipynb) fournit un autre exemple de chaîne d’invocations.
- La [documentation OpenTelemetry sur les traces](https://opentelemetry.io/docs/concepts/signals/traces/) relie les spans entre eux.
- Les [considérations de sécurité du tableau de bord](https://learn.microsoft.com/dotnet/aspire/fundamentals/dashboard/security-considerations) détaillent les protections à prévoir hors de cette démonstration locale.
- L’issue [#10474](https://github.com/jsboige/CoursIA/issues/10474) porte ce grain, la section 6 du carnet 04. Elle décrit ici sa forme de parité la plus forte : un outil .NET, le tableau de bord Aspire, rend service à une chaîne Python sans que celle-ci change de langage. La frontière est le protocole OTLP.
- L’Epic [#10473](https://github.com/jsboige/CoursIA/issues/10473) porte la série *The Unexpected AI Stack: C#/.NET* dont ce dossier fait partie.
