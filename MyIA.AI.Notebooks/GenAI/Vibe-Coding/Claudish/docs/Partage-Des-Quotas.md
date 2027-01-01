# Le partage des quotas entre les agents

> Sources : [jsboige/claudish](https://github.com/jsboige/claudish) — [lecture des forfaits](https://github.com/jsboige/claudish/blob/main/docs/reference/subscription-consoles.md) et [registre d'usage](https://github.com/jsboige/claudish/blob/main/docs/reference/usage-ledger.md). Voir aussi [Claudish-Proxy.md](Claudish-Proxy.md) pour le fonctionnement du proxy. Le mécanisme de bascule d'un forfait à l'autre a sa propre page, « Les cascades de secours » (PR #36254).

**État au 2027-01-01.** Sur neuf machines, des agents se partagent quelques forfaits d'intelligence artificielle : 409 sessions différentes entre le 25 et le 31 décembre. Cette page explique qui paie quoi, comment on sait qu'un forfait va se remplir trop tôt, et ce qu'on change alors. Les pourcentages viennent du registre d'usage du proxy, qui écrit une ligne par appel à un fournisseur. Il n'y a aucun montant ici, c'est volontaire.

## 1. Le problème

Un forfait donne un droit d'usage sur une période : cinq heures, une semaine ou un mois. Ce qui n'est pas consommé à la fin de la période est perdu, et ce qui dépasse est refusé, ou facturé en plus. Avec un seul utilisateur, on s'en accommode. Avec des agents qui travaillent jour et nuit, deux choses arrivent :

- un forfait se remplit en deux jours et refuse tout pendant les cinq suivants ;
- pendant ce temps, un autre forfait expire à moitié plein.

Le proxy voit passer toutes les requêtes. C'est donc là que se décide le partage.

## 2. L'ordre : d'abord ce qui se perd le plus vite

Les agents ne demandent pas un modèle précis, mais un **rôle** : `opus` pour le raisonnement difficile, `sonnet` pour le travail courant, `haiku` pour les tâches courtes et les sous-agents, `fable` pour quelques sessions. Pour chaque rôle, le proxy suit une liste, et la règle qui ordonne cette liste est simple : **on consomme en premier ce qui expire en premier, et en dernier ce qui n'expire jamais.**

| Type de droit | Quand il se perd | Place dans la liste |
|---|---|---|
| Modèle sur nos propres cartes graphiques | à chaque seconde d'inactivité | en premier, pour les tâches qu'il sait faire |
| Fenêtre de cinq heures | plusieurs fois par jour | en premier |
| Forfait au mois ou à la semaine | à la fin de la période | ensuite |
| Paiement à l'usage | jamais | en dernier, et il sert toujours |

La qualité passe avant cet ordre : `opus` va d'abord chez Anthropic, et le modèle local ne sert pas le rôle `sonnet`.

Voici ce que cela donne en pratique, du 25 au 31 décembre 2026, sur 604 679 réponses :

| Rôle | Réponses | Qui les a servies |
|---|---|---|
| `sonnet` | 398 361 | GLM 33 %, MiniMax 27 %, DeepSeek (à l'usage) 23 %, OpenAI 12 %, Anthropic 5 % |
| `haiku` | 119 717 | modèle local (Swift) 53 %, MiniMax 31 %, OpenAI 16 % |
| `opus` | 27 268 | Anthropic 92 %, OpenAI 8 % |
| `fable` | 7 287 | Anthropic 99 %, OpenAI 1 % |

Le reste (52 046 réponses) vient d'outils qui nomment directement leur modèle : pour 72 %, c'est le modèle local.

Ces moyennes cachent de grands écarts d'un jour à l'autre. MiniMax a servi 9 % du rôle `sonnet` le 26 décembre, rien le 27, puis 40 % le 29 : son compteur de la semaine était plein, puis il est revenu à zéro. La part payée à l'usage est montée à 28 ou 29 % pendant ces jours-là.

## 3. Lire un rythme

La question utile n'est pas « combien reste-t-il ? » mais « **le forfait sera-t-il plein avant d'être remis à zéro ?** ». Le calcul tient en deux lignes :

```text
rythme       = points gagnés / heures écoulées
heure pleine = maintenant + (100 - pourcentage utilisé) / rythme
```

Exemple réel, le 1er janvier à 04:37 UTC : la semaine MiniMax est à 36 % et prend 1,94 point par heure. Il reste 64 points, donc 33 heures : elle sera pleine le 2 janvier vers 13:40, alors que la remise à zéro est le 4 janvier à minuit. Il manquera 34 heures.

Trois erreurs reviennent, et nous les avons toutes faites.

**Prendre la moyenne depuis la remise à zéro.** Une grosse journée y pèse jusqu'à la fin de la période. Le 23 décembre, le même compteur Anthropic donnait 2,1 points par heure depuis la remise à zéro, 1,7 sur les dernières 24 heures et 0,8 sur les six dernières. Selon la valeur retenue, le forfait débordait largement ou finissait la semaine avec de la marge. Nous lisons maintenant les 24 dernières heures pour une semaine ou un mois, et les trois dernières pour une fenêtre de cinq heures.

**Oublier de regarder si les agents tournaient.** Le même 23 décembre, une partie des agents étaient éteints : le rythme sur 24 heures était alors trop bas. Un rythme ne vaut que si la journée mesurée ressemble à celle qui vient.

**Croire la date de remise à zéro annoncée.** Entre le 25 décembre et le 1er janvier, un compteur hebdomadaire est revenu à zéro avant la date prévue neuf fois, chez trois fournisseurs : cadeau de fin d'année ou remise à zéro utilisée par le titulaire du compte. C'est agréable, mais aucun plan sur sept jours n'y résiste. On refait donc la projection toutes les demi-heures au lieu de suivre un plan, et le lecteur signale tout compteur qui baisse avant l'heure.

## 4. Un refus n'est pas un forfait plein

Sur la même semaine, GLM a refusé **32 % des appels** qu'on lui a envoyés (61 741 sur 193 147). On pourrait croire que sa fenêtre de cinq heures était pleine. Nous avons rapproché chaque refus des relevés du pourcentage faits juste avant et juste après : dans **neuf cas sur dix, la fenêtre n'était pas pleine**. Ces refus portent un autre code, qui veut dire « trop de requêtes en même temps ». Un tel refus est bref : il ne faut surtout pas écarter le fournisseur pour des heures, comme on le ferait pour un forfait épuisé.

Ils coûtent pourtant cher, par un chemin détourné. Un appel refusé part chez un autre fournisseur, qui n'a pas la conversation en mémoire et doit la relire en entier. Le 29 décembre, 15 % de la consommation, pondérée par le tarif des jetons, était ainsi du contexte payé une deuxième fois. Les changements de fournisseur en expliquaient les deux tiers.

## 5. Ce qu'on change quand un forfait se remplit

### Déplacer une machine, pas toute la flotte

Le rôle `sonnet` d'une machine peut être confié à un autre forfait sans toucher aux autres. Fin décembre, celui de trois machines sur neuf a été confié à OpenAI au lieu de GLM, pour soulager le paiement à l'usage. La part d'OpenAI dans le rôle `sonnet` est montée de 6 % le 28 décembre à 25 % le 31, et la part payée à l'usage est descendue de 29 % à 16 %. OpenAI n'explique pas tout : MiniMax, revenu à zéro deux fois pendant ces jours, a aussi absorbé du travail.

Le travail n'a pas baissé : sur ce dépôt, la flotte a ouvert 226 PR le 29 décembre, 252 le 30 et 250 le 31. Ce n'est pas la preuve que les deux modèles se valent. C'est seulement l'absence d'une chute, et c'est ce qu'on voulait vérifier.

### Remplir d'abord le modèle local

Le modèle local répond à dix ou douze requêtes à la fois. Au-delà, l'appel part ailleurs. Le 28 décembre, nous avons compté ces départs : **97 % avaient eu lieu alors qu'il restait de la place**. Après un seul encombrement, le proxy gardait la session chez le fournisseur de secours aussi longtemps qu'elle restait active. Elle revient désormais au bout de deux minutes. Le défaut ne se voyait dans aucun message d'erreur : les réponses étaient bonnes, elles venaient seulement du mauvais endroit.

### Garder la mémoire des conversations au chaud

Les fournisseurs facturent beaucoup moins un début de conversation qu'ils ont déjà lu. Dans une session suivie, 95 à 97 % du texte envoyé est relu ainsi, chez tous les fournisseurs de la table du § 2. Pour les appels courts envoyés sans session, c'est une autre histoire :

| Fournisseur | Part relue, avec session | Part relue, appels courts sans session |
|---|---|---|
| Modèle local (Swift) | 97 % | 90 % |
| DeepSeek | 97 % | 54 % |
| MiniMax | 97 % | 46 % |
| OpenAI | 97 % | **8 %** |

Ces appels ne viennent pas des mêmes outils d'une ligne à l'autre : ce n'est donc pas un classement des fournisseurs. Le 8 % d'OpenAI a en revanche une cause que nous avons vérifiée. OpenAI demande un identifiant de conversation pour retrouver sa mémoire, et nos outils n'en envoyaient pas. Depuis le 30 décembre, le proxy en fabrique un à partir du début du texte. L'effet se lit en production, sur le même poste, avec le même modèle et des textes de même longueur (24 000 jetons en moyenne) : **8 % de texte relu le 29 décembre (239 appels), 83 % le 1er janvier (180 appels)**.

Ce qui dépend de celui qui écrit l'appel est plus simple, et vaut partout : **mettre le texte fixe au début et ce qui change à la fin.** Une date ou un numéro placé en première ligne suffit à tout faire relire.

### Ce qui n'a pas marché : espacer les réveils

Beaucoup d'agents se réveillent à heure fixe pour regarder s'il y a du travail. Il paraissait évident qu'espacer ces réveils ferait des économies. Mesuré le 28 décembre, l'ensemble des réveils courts de la flotte pesait moins d'un dixième de la dépense à l'usage du jour. La dépense vient des sessions longues et chargées, pas des visites vides. Nous avons donc gardé la cadence, et rempli les files de travail.

## 6. Ce qui n'est pas établi

- **Le nombre de PR ne mesure pas la qualité.** La comparaison entre modèles du § 5 dit que rien ne s'est effondré en deux jours, rien de plus.
- **L'effet de l'identifiant ajouté pour OpenAI est mesuré sur un seul poste**, et sur quelques centaines d'appels. Les très gros envois, qui pèsent le plus lourd, n'ont pas repassé depuis.
- **Les plafonds exacts des forfaits ne sont pas publics.** On lit un pourcentage, pas un nombre de jetons. Deux points de pourcentage chez deux fournisseurs ne représentent pas la même quantité de travail.
- **Un mois peut se vider en quelques heures.** Un forfait mensuel renouvelé le 1er janvier a servi 693 réponses entre 01:13 et 04:29 UTC, puis a refusé. Nous ne savons pas encore s'il vaut mieux l'étaler ou le laisser partir d'un coup.

## 7. Refaire la mesure

Il suffit de deux choses : un journal qui note, pour chaque appel, l'heure, le rôle demandé, le fournisseur et le nombre de jetons lus et écrits ; et un relevé régulier du pourcentage de chaque forfait. Le premier dit qui a servi quoi, le second quand cela s'arrêtera.

Dans le fork, ce sont le [registre d'usage](https://github.com/jsboige/claudish/blob/main/docs/reference/usage-ledger.md) et le programme [`plan-quotas.py`](https://github.com/jsboige/claudish/blob/main/scripts/plan-quotas.py), qui tourne toutes les demi-heures. Le carnet [Vibe-02](../notebooks/Vibe-02-mesurer-le-trafic-claudish.ipynb) montre comment lire le trafic d'un seul poste.

---

*Page écrite le 2027-01-01 par la lane `myia-po-2025:claudish`, qui tient le proxy central. Chiffres : registre d'usage du 25 au 31 décembre 2026 (jours UTC).*
