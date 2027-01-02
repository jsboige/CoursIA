---
pagetitle: "Cryptography"
---

[← Information et calcul](../README.md) · [← Notebooks](../../../README.md)

# Cryptographie

Protéger l'information : de la confiance dans un canal à la confiance devant un adversaire. La sous-série couvre, en C# / .NET BCL (0 NuGet), la chaîne complète — hacher et chiffrer, faire passer l'information d'un canal bruité à un canal adversarial, résister aux attaques avancées (chiffrement homomorphe, preuves à divulgation nulle), préparer le passage au post-quantique, mesurer, côté classique, la difficulté qui fonde la cryptographie à courbe elliptique, lire une réfutation récente de conjecture à la mesure, puis remonter au document qui porte la confiance elle-même : le certificat, sa chaîne et sa liste de révocation. C'est le pilier **sécurité** du hub [Information et calcul](../README.md) : ce qui fait qu'une information mesurée, codée et transformée reste **digne de confiance** sur le chemin.

## Comment lire ce README

Le principe [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) distingue le parcours principal, les approfondissements et les prolongements de recherche.

- **Vous découvrez** : prenez les carnets par leur numéro. Le fil est un durcissement progressif de la confiance — les briques (01), l'adversaire (02), la donnée et le fait de l'avoir cachés (03), l'effondrement des fondations algébriques (04), puis la difficulté classique du logarithme discret, calculée et lue dans un énoncé de preuve formelle (05), ce que fait la recherche quand elle annonce la réfutation d'une conjecture de cryptographie plutôt qu'elle n'en construit une (06), et enfin le document qui relie une clé à un nom — certificat, chaîne de confiance, ancre et révocation (07) — et chaque carnet s'appuie sur le précédent.
- **Vous creusez une primitive** : la colonne « Ce qu'on y apprend » dit ce que chaque carnet établit, et la section « Approfondissements » dit où le fil s'approfondit — l'implémentation from-scratch en C# / BCL .NET, sans paquet NuGet.
- **Vous cherchez la recherche en cours** : le carnet 04 prépare le passage au post-quantique (ce qui tombe sous l'algorithme de Shor, ce qui survit, la migration) ; le carnet 05 lit une annonce de recherche récente — un algorithme sous-exponentiel pour le logarithme discret sur courbe elliptique, accompagné d'une preuve formelle — en séparant ce qui est prouvé de ce qui ne l'est pas ; le carnet 06 fait la même chose pour une **réfutation annoncée** : une conjecture de cryptographie dont on mesure la géométrie et le seuil qu'elle exige, et dont on affiche le statut épistémique (preprint, non publié) ; et la section « Ponts » confronte ces primitives à un protocole déployé sur chaîne, où le vérificateur ne peut pas faire confiance au calculateur.

## Les carnets

| # | Carnet | Ce qu'on y apprend | État |
|---|--------|------------------|------|
| 01 | [Hachage, chiffrement symétrique et HMAC](Cryptography-01-Hachage-Chiffrement-Hmac-CSharp.ipynb) (#27084) | Les briques : fonctions de hachage, chiffrement symétrique, intégrité HMAC — la confiance dans un canal | sur main |
| 02 | [Du canal bruité au canal adversarial](Cryptography-02-Du-Canal-Bruite-au-Canal-Adversarial-CSharp.ipynb) (#27127, #31580) | Le passage du bruit à l'adversaire : authentifier, détecter l'altération, ne plus supposer un canal bienveillant — puis la confidentialité **calculée** : bruiter la statistique au lieu de chiffrer | sur main |
| 03 | [Chiffrement homomorphe et preuves ZK](Cryptography-03-Chiffrement-Homomorphe-et-Preuves-ZK-CSharp.ipynb) (#27235) | La crypto avancée : calculer sur des données chiffrées, prouver sans révéler | sur main |
| 04 | [Le post-quantique](Cryptography-04-Post-Quantique-CSharp.ipynb) | Quand Shor casse RSA et ECC : ce qui tombe, ce qui survit, la migration vers la crypto post-quantique | sur main |
| 05 | [Le logarithme discret sur courbes elliptiques](Cryptography-05-Logarithme-Discret-Courbes-Elliptiques-CSharp.ipynb) (#32504) | Ce que coûte le problème dont dépend l'ECC : balayage et baby-step giant-step calculés sur une courbe de jouet, puis lecture d'un énoncé Lean — ce qu'il prouve (un `∃ c`) et ce qu'il ne prouve pas (la constante `√12`) | sur main |
| 06 | [La conjecture k-LIN bruitée, réfutée](Cryptography-06-Conjecture-Noisy-k-LIN-Refutee-CSharp.ipynb) (#35631) | Ce qu'un contredicteur de cryptographie mesure quand il confronte une annonce de réfutation à ses paramètres : la géométrie des supports d'un code à petits poids, la borne de reconnaissance du critère noisy k-LIN, et le régime de validité de l'annonce — le tout sur un preprint, avec son statut épistémique affiché | sur main |
| 07 | [Certificats X.509 et chaînes de confiance](Cryptography-07-Certificats-Chaines-de-Confiance-CSharp.ipynb) (#35974) | Le document qui relie une clé à un nom : un certificat X.509 lu octet par octet, une hiérarchie racine / intermédiaire / feuille validée par `X509Chain`, et ce que change une liste de révocation — la confiance se décide, elle ne se calcule pas | sur main |
| 08 | [Mots de passe et dérivation de clé](Cryptography-08-Mots-De-Passe-KDF-CSharp.ipynb) | Le mot de passe ne se hache pas comme un fichier : sel aléatoire, PBKDF2-HMAC-SHA256 chronométré (1 000 à 600 000 itérations), comparaison en temps constant, relève des paramètres à la connexion — et le paysage OWASP (Argon2id, scrypt, bcrypt) que la BCL ne fournit pas | à venir |

## Le fil

Le fil de la sous-série est **le durcissement progressif de la confiance** : on part d'un canal que l'on suppose honnête (01, les briques), on lui adjoint un adversaire (02), on apprend à lui cacher à la fois la donnée et le fait de l'avoir (03), puis on se prépare au jour où les fondations algébriques d'aujourd'hui s'effondrent sous l'algorithme de Shor (04). Le carnet 05 prolonge le fil côté classique : il calcule ce que coûte le logarithme discret sur une courbe elliptique de jouet, puis lit une annonce d'algorithme sous-exponentiel et sa preuve formelle, en distinguant ce que Lean prouve — l'existence d'une constante — d'une valeur de constante qui reste conditionnelle. Le carnet 06 pousse le fil **du côté de la recherche qui teste** : là où 04 et 05 annonçaient ce qui vient, on regarde ce qui vient d'être annoncé — une conjecture de cryptographie (noisy k-LIN) dont un preprint de décembre 2026 annonce la réfutation — et on sépare, à la mesure, ce que le preprint établit (la construction, et la taille du seuil qu'elle exige) de ce qu'il ne dit pas (les hypothèses de grandeurs, la diffusion des outils, le statut non publié). Le carnet 07 referme la boucle : là où les carnets 01 à 03 construisaient des primitives, il prend le document qui les fait employer — un certificat X.509, sa chaîne, son ancre, sa liste de révocation — et mesure ce que le moteur de validation accepte, ce qu'il refuse, et pour quelle raison. Chaque carnet s'appuie sur le précédent et se lit par son numéro.

Le carnet 04 est le premier **relogé sous le hub** Information et calcul, le carnet 03 l'a rejoint, puis les carnets 01 et 02 les ont rejoints à leur tour.

## Approfondissements — où le fil s'approfondit

La sous-série n'a **aucun palier lettré** : les carnets de la table sont les étapes du parcours principal, et l'approfondissement se joue à l'intérieur de chacun. Trois voies le portent.

- **L'implémentation from-scratch.** Tout est écrit en C# / BCL .NET, sans paquet NuGet : les primitives sont construites à la main — Schnorr et RSA jouet avec leurs témoins négatifs, homomorphisme multiplicatif démontré par rejeu, balayage et baby-step giant-step sur une courbe elliptique de jouet — plutôt qu'appelées d'une bibliothèque.
- **Le relogement sous le hub.** Les carnets 04 puis 03 ont rejoint le hub [Information et calcul](../README.md), puis 01 et 02 à leur tour : la sous-série devient un pilier du hub au lieu d'un satellite.
- **Le pont vers le déployé.** La section « Ponts » ci-dessous confronte les mêmes équations à un vérificateur qui ne peut pas faire confiance au calculateur : c'est l'approfondissement naturel de ce que les carnets construisent en jouet.

## Ponts — la même famille, côté chaîne

La série **Smart-Contracts** enseigne plusieurs de ces primitives depuis l'angle d'un protocole **déployé** : là, la preuve doit convaincre un tiers sans rien révéler du secret, et le chiffrement doit protéger un calcul **public**. Ce sont les mêmes équations que celles du carnet 03, avec la contrainte en plus d'un vérificateur qui ne peut pas faire confiance au calculateur.

| Ici, en BCL .NET, from-scratch | Là-bas, sur chaîne |
|---|---|
| Schnorr et RSA jouet, avec leurs témoins négatifs | [SC-15 — Zero-Knowledge Proofs](../../../SymbolicAI/SmartContracts/04-Privacy-Cryptography/SC-15-Zero-Knowledge-Proofs-Python.ipynb) : la preuve appliquée au vote vérifiable |
| l'homomorphisme multiplicatif démontré par rejeu | [SC-16 — Homomorphic Encryption](../../../SymbolicAI/SmartContracts/04-Privacy-Cryptography/SC-16-Homomorphic-Encryption-Python.ipynb) : le calcul chiffré sur une blockchain |
| le post-quantique prepares par les fondations algebriques d'aujourd'hui | [SmartContracts — index de la série](../../../SymbolicAI/SmartContracts/README.md) : le meme invariant de confiance, en production |
