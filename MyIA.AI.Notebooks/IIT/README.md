---
pagetitle: "IIT - Integrated Information Theory"
---

[← Notebooks](../README.md) | [↑ ..](../README.md) | [→ Probas](../Probas/README.md)

<a id="hook--pourquoi-cette-série"></a>

# Théorie de l’information intégrée — calculer Φ et examiner ses hypothèses

La théorie de l’information intégrée (IIT) de Giulio Tononi propose de relier la conscience d’un système à la part irréductible de son organisation causale. Dans la formulation étudiée ici, la grandeur Φ (*big phi*) mesure cette intégration. Avec **PyPhi**, la bibliothèque de référence du laboratoire Tononi, vous apprendrez à la calculer sur des réseaux binaires, à explorer la géométrie de leurs structures de cause à effet et à tester l’influence de la frontière et de l’échelle choisies. L’interprétation de Φ comme quantité de conscience est une hypothèse de la théorie.

Le premier notebook couvre le spectre fondamental : construction de graphes causaux binaires, calcul des Transition Probability Matrices (TPM), définition des sous-systèmes, extraction des Cause-Effect Structures (CES), et exploration des macro-sous-systèmes. Le second approfondit les aspects avancés : partitionnement MIP, répertoires cause-effet, MICE, comparaison big Phi vs small phi, réseaux élargis à 4+ nœuds, coarse-graining et aperçu IIT 4.0. Le troisième est consacré au **coarse-graining et à la question de l'échelle du $\Phi$** : il opérationnalise le module `pyphi.macro` (information efficace de Hoel, énumération des regroupements, comparaison micro/macro) et examine honnêtement la prédiction de *causal emergence*.

## À qui s'adresse cette série

Étudiants en sciences cognitives, neuroscience computationnelle, et philosophie de l'esprit. Les carnets PyPhi demandent environ 60 à 90 minutes chacun et utilisent Python 3.9 dans un environnement conda dédié. Les versions C# et les preuves Lean ont leurs propres prérequis. Une familiarité avec les graphes et la logique booléenne suffit. Ce cours constitue un complément théorique aux séries [Probas](../Probas/README.md) (modèles probabilistes) et [GameTheory](../GameTheory/README.md) (systèmes multi-agents), avec lesquelles il partage les concepts de causalité et d'interaction.

## Comment lire ce README — découverte

Trois vitesses, selon d'où vous arrivez :

- **En découverte** (le calcul de l’intégration sur un petit réseau, sans prérequis au-delà de Python) : commencez par [IIT-01](IIT-01-IntroToPyPhi-Python.ipynb) — le réseau XOR à 3 nœuds, le premier Φ et la Cause-Effect Structure, construits à la main — ou par son [jumeau C#](IIT-01-IntroToPyPhi-CSharp.ipynb) (le même parcours, moteur PyPhi porté en C# pur, sans NuGet) — puis, si le formalisme vous a pris, [IIT-02](IIT-02-AdvancedTopics-Python.ipynb) démonte la machine (bipartitions MIP, MICE, big Φ).
- **En licence / master** (un cours à suivre) : le parcours linéaire du notebook 1 au notebook 9 — les fondements PyPhi (1 à 3), la frontière et les théories rivales (4 à 6), puis l'escalier Lean (7 à 9) qui réénonce la controverse en théorèmes. La table [Objectifs → Parcours](#parcours-recommandés) décline ce fil par envie.
- **En recherche** (une question précise) : entrez par la porte qui la porte — la frontière du système ([IIT-04](IIT-04-Le-Probleme-de-Frontiere-Python.ipynb)), la comparaison exécutable des théories ([IIT-05](IIT-05-Lentilles-et-Dissociations-Python.ipynb) · [jumeau C#](IIT-05-Lentilles-et-Dissociations-CSharp.ipynb) · [jumeau Rust](IIT-05-Lentilles-et-Dissociations-Rust.ipynb)), l'objection Aaronson ([IIT-06](IIT-06-L-Objet-qui-a-Mordu-IIT-Python.ipynb)) ou sa moitié formelle ([IIT-09](IIT-09-Capstone-Integre-et-Trivial-Lean.ipynb)) — la table [Notebooks](#notebooks) relie chacun à sa position.

### Quel système mesure-t-on quand on calcule Φ ?

Dans [IIT-01](IIT-01-IntroToPyPhi-Python.ipynb), une matrice indique comment le réseau passe d’un état au suivant. Pour calculer Φ, il faut encore choisir un état et les nœuds dont on étudie ensemble les relations de cause à effet. Le [problème de frontière](IIT-04-Le-Probleme-de-Frontiere-Python.ipynb) montre ce que ce choix engage sur un réseau de quatre éléments.

Le réseau entier ABCD a un Φ nul dans l’état étudié. Les paires AC et BD atteignent chacune **Φ = 1**. PyPhi renvoie BD comme complexe majeur. Les deux paires sont à égalité et l’ordre d’énumération les départage. Si l’on conservait uniquement le nom fourni par le logiciel, on perdrait cette symétrie du résultat.

- **Changer d’échelle** dans [IIT-03](IIT-03-CoarseGrainingMacroPhi-Python.ipynb) revient à regrouper des éléments pour décrire le système. Notez les états que le regroupement rend indiscernables.
- **Changer de mesure** dans [IIT-05](IIT-05-Lentilles-et-Dissociations-Python.ipynb) demande de préciser les systèmes auxquels chaque mesure s’applique. Dans l’exemple de frontière, l’information effective induite privilégie ABCD sur son domaine de frontières autonomes. AC et BD ne font pas partie de ce domaine.
- **Changer d’instant** conduit aux [trajectoires causales d’ICT](ICT-Series/README.md). On peut garder le réseau et sa frontière fixes, faire évoluer son état, puis examiner l’effet d’une perturbation. Les expériences de tri abordent ensuite le cas où il faut estimer les transitions elles-mêmes.

## Objectifs d'apprentissage

À l'issue de cette série, vous serez capable de :

1. **Construire et manipuler des réseaux causaux** binaires avec PyPhi (TPM, nœuds, connexions)
2. **Calculer Phi** pour un sous-système et interpréter sa valeur (intégration vs séparabilité), puis rechercher le **complexe majeur** (postulat d'exclusion : `major_complex` / `complexes`)
3. **Analyser une Cause-Effect Structure (CES)** : identifier les concepts, mécanismes et purviews
4. **Appliquer le partitionnement MIP** pour localiser le "maillon faible" d'un système
5. **Différencier big Phi et small phi** et comprendre leur rôles respectifs dans la théorie
6. **Évaluer les limites computationnelles** de l'IIT et les stratégies de coarse-graining
7. **Discuter les implications philosophiques** de l'IIT pour la conscience artificielle

### Une expérience commune aux différents parcours

Partez du réseau XOR de [la première séance](IIT-01-IntroToPyPhi-Python.ipynb). Choisissez une configuration de ses trois nœuds. Pour retrouver le prochain état, il suffit d’appliquer la règle de chacun. Pour décrire ce que la configuration actuelle impose au passé, il faut examiner toutes les configurations qui auraient pu la produire. Certaines sorties peuvent n’avoir aucun antécédent. La table complète des transitions permet de le voir avant tout appel à PyPhi.

Recommencez en ne gardant qu’une partie des nœuds comme mécanisme observé. Sur quelles parties du passé et du futur leur état apporte-t-il de l’information ? Séparez maintenant le mécanisme en morceaux et cherchez quelles contraintes se perdent. [La deuxième séance](IIT-02-AdvancedTopics-Python.ipynb) fournit le vocabulaire pour comparer les répertoires ainsi obtenus. Le petit φ intervient à l’échelle du mécanisme. Pour passer au grand Φ, le calcul porte sur la structure des relations de cause à effet du système.

Gardez le réseau, sa table et son état avec chaque résultat. Ils serviront pour choisir entre les expériences suivantes. On peut changer le regroupement des états, déplacer la frontière du système ou remplacer la grandeur calculée. Un changement de valeur prend un sens différent dans chacun de ces cas.

## Notebooks

| # | Notebook | Ce qu'on y apprend | Durée |
|---|----------|---------|-------|
| 1 | [IIT-01-IntroToPyPhi-Python](IIT-01-IntroToPyPhi-Python.ipynb) · [jumeau C#](IIT-01-IntroToPyPhi-CSharp.ipynb) | Réseau XOR 3-nœuds : TPM, calcul de Φ, CES, états inaccessibles, causation, complexe majeur | 60-90 min |
| 2 | [IIT-02-AdvancedTopics-Python](IIT-02-AdvancedTopics-Python.ipynb) · [jumeau C#](IIT-02-AdvancedTopics-CSharp.ipynb) | MIP et bipartitions, répertoires cause-effet, MICE, big Φ sur réseau 4-nœuds, coarse-graining | 60-90 min |
| 3 | [IIT-03-CoarseGrainingMacroPhi-Python](IIT-03-CoarseGrainingMacroPhi-Python.ipynb) · [jumeau C#](IIT-03-CoarseGrainingMacroPhi-CSharp.ipynb) | Module `pyphi.macro` : information efficace (Hoel), énumération des regroupements, comparaison Φ micro/macro, causal emergence | 45-60 min |
| 4 | [IIT-04-Le-Probleme-de-Frontiere-Python](IIT-04-Le-Probleme-de-Frontiere-Python.ipynb) | Le problème de frontière : faire varier le découpage du même substrat, maximiseur de Φ, complexe majeur (`major_complex`), double dissociation Φ vs EI | 45-60 min |
| 5 | [IIT-05-Lentilles-et-Dissociations-Python](IIT-05-Lentilles-et-Dissociations-Python.ipynb) | Six théories de la conscience (GWT, GNW, FEP, AST, SMT, HOT) comme mesures exécutables sur un même substrat : dissociation accès vs autoréférence, orthogonalité AST/SMT, contre-claim FEP | 60-75 min |
| 6 | [IIT-06-L-Objet-qui-a-Mordu-IIT-Python](IIT-06-L-Objet-qui-a-Mordu-IIT-Python.ipynb) | L'échange Aaronson/Tononi (2014) exécuté : Vandermonde et le hack W en Φ_DM sur F_p, grille/ligne/feedforward en Φ 3.0 (PyPhi), les deux positions citées avec leurs grades | 75-90 min |
| 7 | [IIT-07-Integration-Par-Coupes-Lean](IIT-07-Integration-Par-Coupes-Lean.ipynb) | Marche 1 de l'escalier Lean du lake `iit_lean` : coupe et motifs (`projT`/`projF`), verdict relationnel `cutIndep`/`decomposable`/`integrated`, `product_decomposable` instancié sur un système concret, la butée du broadcast | 45-60 min |
| 8 | [IIT-08-Parite-De-Bout-En-Bout-Lean](IIT-08-Parite-De-Bout-En-Bout-Lean.ipynb) | Marche 2 de l'escalier Lean du lake `iit_lean` : la parité comme outil calculé (récurrence tête + queue, cas `n = 0`), les faits tout-faux / tout-vrai généralisés par les lemmes du lake, le bit unique et l'état constant — puis le système `broadcast` et ses orbites sur les 8 états de n = 3 (point fixe en un pas) | 45-60 min |
| 9 | [IIT-09-Capstone-Integre-et-Trivial-Lean](IIT-09-Capstone-Integre-et-Trivial-Lean.ipynb) | Marche 3, capstone de l'escalier Lean du lake `iit_lean` : le défaut cardinal mesuré par énumération (2 pour le broadcast, 0 pour l'identité), le mécanisme du théorème B compté sur les 8 états, le couple B + C réuni en théorèmes, et la mise en regard bornée avec les Φ de IIT-06-L — le grade honnête du proxy | 45-60 min |
| 10 | [IIT-10-ModeleBoucle-PhiSubstratVsDeroule-Python](IIT-10-ModeleBoucle-PhiSubstratVsDeroule-Python.ipynb) | Le modèle bouclé en miniature : le même bloc jouet de 4 nœuds, mesuré avec PyPhi en CPU — substrat récurrent (cycle fermé, Φ > 0) contre calcul déplié en T passes (DAG feed-forward, Φ = 0) ; brique 1 de l'issue #29816 (F-Lens indexée par (couche, passe)) | 45-60 min |

## Parcours recommandés

```
Notebook 1 (Fondements)
    |
    v
Notebook 2 (Sujets avancés)
    |
    v
Notebook 3 (Coarse-graining & échelle du Φ)
    |
    v
Notebook 4 (Le problème de frontière)
    |
    v
Notebook 5 (Les lentilles de conscience)
    |
    v
Notebook 6 (L'objet qui a mordu IIT)
    |
    v
Notebook 7 (La coupe et le verdict — Lean)
    |
    v
Notebook 8 (La parité, de bout en bout — Lean)
    |
    v
Notebook 9 (Le capstone — intégré pour toute coupe, trivial en deux pas)
```

Le parcours linéaire va donc 7 → 8 → 9. **Notebook 8b n'en fait pas partie** : c'est une
variante optionnelle de la marche 2, qui porte les théorèmes B et C. Il se lit à la place de 8
pour qui veut le couple énoncé formellement, et ne s'intercale pas entre 8 et 9.

| Objectif | Parcours |
|----------|----------|
| Découverte rapide | Notebook 1 seul |
| Maîtrise complète | Notebook 1 puis 2, puis 3, puis 4, puis 5 |
| Focus philosophie | Notebook 1 (sections CES + débats) + Notebook 2 (section IIT 4.0) |
| Focus emergence & échelle | Notebook 1 + Notebook 3 (causal emergence de Hoel) |
| Focus frontières & dissociation | Notebook 1 + Notebook 4 (Φ vs EI selon le découpage, complexe majeur) |
| Focus théories rivales | Notebook 1 + Notebook 5 (six lentilles, contre-claims exécutés) |
| Focus controverse fondatrice | Notebook 1 + Notebook 6 (l'objection Aaronson exécutée, la réponse assumée mesurée) |
| Focus moitié formelle | Notebook 6 puis 7 (l'objection Aaronson : mesurée en Φ_DM/PyPhi, puis énoncée en Lean — première marche de l'escalier du lake `iit_lean`) |
| Focus le couple qui a mordu IIT | Notebook 7 puis 8b — la variante qui porte les théorèmes (la coupe et le verdict, puis le broadcast : B intégré pour toute coupe + C à dynamique triviale, l'artefact du proxy mis en équation) |
| Focus escalier Lean complet | Notebook 7 puis 8, puis 9 — les trois marches assemblées : le verdict, l'outil parité et son système, puis le capstone qui mesure le défaut cardinal et réunit B et C. 8b peut tenir la place de 8 (variante optionnelle) sans changer la suite |
| Focus modèles bouclés | Notebook 2 puis 10 (l'organe `sia`/`ces` d'IIT-02, puis le contraste récurrent/déplié qui fonde l'instrumentation d'un LLM bouclé — issue #29816) |

### Parcours d'apprentissage

**Phase 1 : Fondements (~90 min, notebook 1)**

Vous installez PyPhi dans un environnement conda dédié (Python 3.9 obligatoire), puis construisez votre premier réseau causal binaire. Le calcul de Phi sur un réseau XOR à 3 nœuds illustre concrètement la notion d'intégration irréductible. L'exploration de la CES révèle comment un système "spécifie" sa propre géométrie informationnelle. Les 3 exercices vous font varier les sous-systèmes (partiel, porte AND) et explorer les concepts de la CES pour développer une intuition sur ce qui fait monter ou baisser Phi.

**Phase 2 : Approfondissement (~90 min, notebook 2)**

Le deuxième notebook déconstruit le calcul de Phi : vous manipulez les bipartitions (MIP), les répertoires cause-effet, et les MICE (Maximally Irreducible Cause or Effect). La comparaison big Phi vs small phi clarifie les deux niveaux d'analyse. L'extension à des réseaux à 4+ nœuds montre l'explosion combinatoire et justifie le coarse-graining. L'aperçu IIT 4.0 ouvre sur les évolutions récentes de la théorie. Les 3 exercices testent votre compréhension des répertoires, du Phi multi-états et des réseaux feed-forward (Phi = 0 attendu).

**Phase 3 : Échelle et emergence (~60 min, notebook 3)**

Le troisième notebook opérationnalise le module `pyphi.macro` resté conceptuel jusque-là : vous mesurez l'**information efficace** (EI) de Hoel, énumérez les regroupements (coarse-grain) possibles d'un réseau, et comparez $\Phi$ à l'échelle micro et macro sur l'exemple canonique de pyphi. Surtout, il examine **honnêtement** la prédiction contre-intuitive de *causal emergence* (Hoel 2013) : pourquoi le $\Phi$ macro ne dépasse le $\Phi$ micro que sur des réseaux probabilistes où le coarse-grain filtre du bruit, et pas sur des toys déterministes. Les 3 exercices portent sur la dégénérescence (réseau AND), l'énumération des regroupements et le test d'une hypothèse d'emergence.

**Phase 4 : Le problème de frontière (~60 min, notebook 4)**

Le quatrième notebook pose la question d'avant toute analyse de recollement : qui décide où sont les bords ? Sur un substrat inchangé (deux paires d'échange), vous énumérez les 11 frontières candidates et mesurez $\Phi$ et l'EI induit pour chacune — découpages **calculés**, jamais discutés. Le résultat est une **double dissociation** mesurée : $\Phi$ privilégie les frontières transversales (ex æquo, la mesure ne tranche pas), l'EI induit privilégie le tout, et les favorites de $\Phi$ coupent une dépendance — hors du domaine même de l'EI. Le § 4bis ajoute le verdict du moteur : `pyphi.compute.major_complex` tranche l'ex æquo (BD, $\Phi = 1$) pendant que $\Phi(ABCD) = 0$ écarte le tout — le postulat d'exclusion opérationnalisé, arbitrage d'énumération à l'appui. Le *boundary problem* (Gómez Emilsson, cité comme proposition) devient un objet de mesure. Les 4 exercices refont la démarche sur votre propre substrat, jusqu'au verdict explicite et à la vérification du complexe majeur.

**Phase 5 : Les lentilles de conscience (~75 min, notebook 5)**

Le cinquième notebook quitte la mesure de $\Phi$ pour la **comparaison des théories** : six modèles de la conscience (GWT de Baars, GNW de Dehaene, FEP de Friston, AST de Graziano, SMT de Metzinger, HOT de Rosenthal) deviennent des mesures exécutables sur un même substrat jouet, chacune soumise à la discipline des cinq champs (source primaire, objet formel, claim exact, contre-claim, mesure falsifiable) — une lentille sans contre-claim ou sans mesure est incomplète et retirée. Trois bancs de dissociation : l'accès sans autoréférence (trois lentilles mesurent OUI, trois NON sur le même substrat), l'orthogonalité AST/SMT (capacité structurelle vs accès fonctionnel — traces non corrélées), et le contre-claim FEP exécuté (un substrat à précision maximale n'est « conscient » que pour les lentilles prédictives). Les 3 exercices mesurent chaque dissociation sur le substrat, jamais en prose.

**Phase 6 : L'objet qui a mordu IIT (~90 min, notebook 6)**

Le sixième notebook exécute l'échange Aaronson/Tononi de mai 2014 des deux côtés de la frontière entre formalisations. En jambe $\Phi_{DM}$ (l'implémentation NumPy de la définition visée par l'objection, sur corps finis $\mathbb{F}_p$) : la matrice de Vandermonde rend $\Phi$ **indéfini** (égalité normalisée maximale sur toutes les bipartitions), le « hack » W obtient son minimum unique et un $\Phi = (n/2)\log_2 p$ — la moitié du contenu informationnel total —, l'identité mesure 0, la croissance est linéaire. En jambe PyPhi ($\Phi$ d'IIT 3.0) : la grille de Tononi à portes majorité mesure positivement à l'état tout éteint (le scénario assumé existe), la tendance ligne < anneau < grille soutient l'argument du mur et de la corde à petite échelle, et la grille **XOR** porte le $\Phi$ maximal de la table pendant que le réseau « riche » hétérogène mesure zéro — la dissociation intégration/richesse comportementale, mesurée dans IIT 3.0 lui-même. Les deux positions sont citées avec leurs grades (l'essai firsthand de Tononi, archivé au gisement, y corrige même le souvenir de Porto Rico rapporté par Aaronson) ; les 4 exercices font varier corps, permutations, fermeture de boucle et bruit.

**Phases 7 à 9 — Construire et prouver un exemple**

Le [parcours Lean](iit_lean/README.md) isole une question que l’on peut traiter sans calculer de distance entre distributions. Après avoir coupé les variables en deux groupes non vides, prenez deux sorties possibles. Peut-on recombiner la première moitié de l’une avec la seconde moitié de l’autre et obtenir encore une sortie possible ?

Dans l’exemple de diffusion de la parité, les nœuds reçoivent tous le même bit. On peut obtenir une sortie entièrement vraie ou entièrement fausse. Leur recombinaison contient les deux valeurs et ne peut donc pas avoir été produite par cette règle. L’image du système ne se factorise pas suivant cette coupe. Pourtant, la dynamique atteint très vite un point fixe. Les [coupes](IIT-07-Integration-Par-Coupes-Lean.ipynb), [la parité](IIT-08-Parite-De-Bout-En-Bout-Lean.ipynb) et [la synthèse](IIT-09-Capstone-Integre-et-Trivial-Lean.ipynb) construisent ainsi un exemple où l’intégration au sens relationnel coexiste avec une évolution très simple.

**Phase 10 — Revenir à la mesure**

Dans le [modèle bouclé](IIT-10-ModeleBoucle-PhiSubstratVsDeroule-Python.ipynb), un même calcul peut être décrit par des nœuds réutilisés au fil du temps ou en donnant à chaque étape sa propre couche. Le réseau booléen étudié a un Φ positif dans la première description et nul dans la seconde. Avant d’étendre cette conclusion, demandez si les deux objets ont la même organisation causale et ce qui, dans une expérience réelle, permettrait de choisir entre eux.

## Approfondissements — au-delà du parcours principal

### Autour de 08

- **[IIT-08b-Parite-et-Broadcast-Lean](IIT-08b-Parite-et-Broadcast-Lean.ipynb)** (45-60 min, kernel `lean4-wsl`). **Variante optionnelle de la marche 2**, hors du parcours linéaire : c'est elle qui porte les théorèmes — l'outil `parity`, le système `broadcast`, oracle d'orbites par énumération (point fixe en au plus deux pas), théorème B (`broadcast_integrated`) et théorème C (`broadcast_two_cycle`) — le couple qui a mordu IIT. Prérequis : IIT-07, pour le verdict relationnel `cutIndep` que les théorèmes réutilisent.

Quatre directions que le parcours linéaire ne fait que traverser, chacune avec sa porte d'entrée déjà dans ce README :

- **La controverse Aaronson, en trois jambes.** L'échange de mai 2014 se lit d'abord **mesuré** — [IIT-06](IIT-06-L-Objet-qui-a-Mordu-IIT-Python.ipynb) exécute Φ_DM sur corps finis (Vandermonde, le hack W) et PyPhi (grille XOR au Φ maximal, réseau « riche » à Φ nul) — puis **énoncé** — [IIT-08b](IIT-08b-Parite-et-Broadcast-Lean.ipynb) porte les théorèmes B (intégré pour toute coupe) et C (dynamique triviale) — puis **compté** — [IIT-09](IIT-09-Capstone-Integre-et-Trivial-Lean.ipynb) mesure le défaut cardinal par énumération et réunit le couple sur le même objet. Le lake [`iit_lean`](iit_lean/README.md) en est la source formelle.
- **Le débat empirique des théories rivales.** Les six lentilles d'[IIT-05](IIT-05-Lentilles-et-Dissociations-Python.ipynb) opèrent sur substrat jouet ; le pont falsifiable IIT ↔ GWT l'exécute sur traces réelles de LLM : [ICT-24](ICT-Series/lentilles/ICT-24-WorkspaceIgnition-Python.ipynb) conclut à une dissociation — pics d'intégration et événements d'ignition workspace non co-localisés sur S4. La section « Portée scientifique et débats » ci-dessous cadre le même débat côté théorie.
- **L'échelle et l'émergence.** [IIT-03](IIT-03-CoarseGrainingMacroPhi-Python.ipynb) examine honnêtement la *causal emergence* de Hoel — quand et pourquoi le Φ macro ne dépasse le Φ micro que sur des réseaux probabilistes ; [IIT-04](IIT-04-Le-Probleme-de-Frontiere-Python.ipynb) déplace la question vers la frontière (Φ vs EI selon le découpage du même substrat) ; l'annexe « Ponts causaux » relie le même geste à Pearl : l'information effective se mesure sous distribution d'intervention, c'est-à-dire sous `do`.
- **La moitié formelle, pour qui veut les théorèmes.** L'escalier Lean se monte marche par marche — la coupe et le verdict relationnel ([IIT-07](IIT-07-Integration-Par-Coupes-Lean.ipynb)), la parité et le broadcast ([IIT-08](IIT-08-Parite-De-Bout-En-Bout-Lean.ipynb), ou sa variante [IIT-08b](IIT-08b-Parite-et-Broadcast-Lean.ipynb) qui porte les théorèmes), le capstone ([IIT-09](IIT-09-Capstone-Integre-et-Trivial-Lean.ipynb)) — sans Mathlib, kernel `lean4-wsl`.

## Prérequis

### Connaissances requises

- Python de base (imports, fonctions, tableaux)
- Logique booléenne (états binaires 0, 1)
- Notions de théorie des graphes (nœuds, connexions)

### Environnement Python

```bash
# Setup automatise (cree l'env conda + enregistre le kernel)
# Windows (PowerShell) :
powershell -File scripts/setup_pyphi_env.ps1
# macOS/Linux :
bash scripts/setup_pyphi_env.sh

# Manual setup (Python 3.9 required for PyPhi 1.2.0)
conda create --name pyphi python=3.9 -y
conda activate pyphi
pip install pyphi==1.2.0 numpy scipy ipykernel
python -m ipykernel install --user --name pyphi --display-name "Python 3 (PyPhi/IIT)"
```

### Dépendances

| Package | Version | Utilisation |
|---------|---------|-------------|
| pyphi | 1.2.0+ | Calculs IIT |
| numpy | 1.21.6+ | Calcul numérique |
| scipy | 0.13.3+ | Fonctions scientifiques |

## Limitations connues

| Problème | Cause | Solution |
|----------|-------|----------|
| `ImportError: cannot import name 'Iterable'` | PyPhi 1.2.0 utilise `collections.Iterable` (supprimé Python 3.10+) | Utiliser Python 3.9 (`conda create -n pyphi python=3.9`) |
| StateUnreachableError | États inaccessibles | Configuration `VALIDATE_SUBSYSTEM_STATES` |
| Performance | Phi calcul intensif pour grands réseaux | Limiter taille des réseaux |

## Concepts clés

| Concept | Explication | Analogie |
|---------|-------------|----------|
| **TPM** | Règles d'évolution du système | Lois de la physique |
| **État** | Configuration binaire des nœuds (0 ou 1) | Instantané cérébral |
| **Phi (Big Phi)** | Niveau d'intégration du système | Force d'un nœud de corde |
| **Small phi** | Intégration d'un mécanisme individuel | Tension d'un fil du nœud |
| **MIP** | Point faible du système (Minimum Information Partition) | Maillon le plus faible |
| **CES** | Géométrie informationnelle (Cause-Effect Structure) | Organisation des relations de cause à effet |
| **MICE** | Cause ou effet maximalement irréductible pour un mécanisme | Partie du passé ou du futur sur laquelle le mécanisme impose ses contraintes les plus irréductibles |
| **Purview** | Ensemble de nœuds sur lesquels un mécanisme spécifie de l'information | Champ d'influence |

*Comment ces concepts s'enchaînent pour produire Φ — la chaîne de calcul de l'IIT 3.0
(réalisé par PyPhi) :*

```mermaid
flowchart TD
    NET["Réseau causal binaire<br/>TPM (Transition Probability Matrix)"]
    SUB["Sous-système S, à un état donné"]
    MEC["Mécanisme<br/>(sous-ensemble de nœuds de S)"]
    PURV["Purview + partition MIP<br/>coupe minimisant l'information"]
    MICE["MICE — small φ<br/>cause/effet maximalement irréductible"]
    CONCEPT["Concept<br/><i>si small φ &gt; 0</i>"]
    CES["CES — Cause-Effect Structure<br/>ensemble des concepts de S"]
    BIGMIP["MIP du sous-système S<br/>partition minimisant l'intégration"]
    PHI["Big Phi Φ<br/>intégration du système"]

    NET --> SUB
    SUB --> MEC
    MEC --> PURV
    PURV --> MICE
    MICE -->|"φ > 0"| CONCEPT
    CONCEPT --> CES
    CES --> BIGMIP
    BIGMIP --> PHI
```

## Contenu détaillé

### IIT-01-IntroToPyPhi-Python.ipynb

| Section | Contenu |
|---------|---------|
| Installation | `pip install pyphi`, vérification de la version de la bibliothèque |
| Réseaux | Réseau XOR 3-nœuds de référence, inspection des `node_labels` |
| TPM | Conversion *state-by-node*, dimensions de la matrice de transition |
| Sous-systèmes & Φ | Calcul de Φ d'un sous-système à un état donné, boucle sur plusieurs états |
| Complexe majeur | `major_complex` / `complexes` sur le réseau XOR : la recherche de frontière intégrée (postulat d'exclusion) |
| États inaccessibles | Validation via `StateUnreachableError`, option `VALIDATE_SUBSYSTEM_STATES` |
| CES | `pyphi.compute.ces`, décompte des concepts d'un sous-système |
| Causation actuelle | Liens causaux d'une transition (`account`), mécanisme d'un concept |
| Macro-sous-systèmes | Coarse-graining, blackboxing (section conceptuelle) |

### IIT-02-AdvancedTopics-Python.ipynb

| Section | Contenu |
|---------|---------|
| Rappels | Réseau XOR 3-nœuds, reprise des concepts du notebook 1 |
| Partitionnement MIP | `bipartition`, décompte des partitions, interprétation de la coupe minimale |
| Répertoires cause-effet | Répertoires cause, effet et non-perturbé d'un mécanisme donné |
| MICE et concepts | MICE du mécanisme {A,B}, décompte des concepts de la CES |
| Big Phi vs Small Phi | Big Phi au niveau système (SIA) face au small phi d'un mécanisme (MICE) |
| Réseaux élargis | Réseau 4-nœuds en anneau (XOR cyclique), Φ sur système élargi |
| Performance | Timing du calcul de CES, module `pyphi.macro` |
| IIT 4.0 | Concept-Style SIA, limites computationnelles, débats |

### IIT-03-CoarseGrainingMacroPhi-Python.ipynb

| Section | Contenu |
|---------|---------|
| Setup | Configuration mono-cœur déterministe de `pyphi.macro` |
| Échelle micro | Réseau copy 3-nœuds, information efficace (EI) et $\Phi$ de référence |
| Méthode coarse-grain | `all_partitions` : énumération des regroupements possibles |
| Échelle macro | Exemple canonique `macro_network`, $\Phi$ coarse-grained |
| Comparaison micro/macro | $\Phi$ macro vs $\Phi$ micro, interprétation honnête de l'emergence |
| Causal emergence | Hoel 2013 : pourquoi l'emergence positive n'est ni automatique ni garantie |

### IIT-04-Le-Probleme-de-Frontiere-Python.ipynb

| Section | Contenu |
|---------|---------|
| Substrat | Deux paires d'échange 4-nœuds, inchangées d'une section à l'autre |
| Énumération | 11 frontières candidates (≥ 2 nœuds) — le découpage comme choix explicite |
| Table centrale | Φ et EI induit calculés pour les 11 frontières du même substrat |
| Maximiseur | Extraction de argmax — l'ex æquo AC/BD est un résultat (la mesure ne tranche pas) |
| Complexe majeur | `major_complex` rend BD (Φ = 1) ; Φ(ABCD) = 0 écarte le tout — l'ex æquo est départagé par l'ordre d'énumération du moteur, pas par la théorie |
| Double dissociation | Φ privilégie les frontières transversales, EI le tout — et les favorites de Φ sont hors du domaine de l'EI (frontières coupantes) |
| Boundary problem | Gómez Emilsson cité comme proposition, jamais comme réponse établie |

### IIT-05-Lentilles-et-Dissociations-Python.ipynb

| Section | Contenu |
|---------|---------|
| Cadre | Discipline des cinq champs : source primaire, objet formel, claim exact, contre-claim, mesure falsifiable |
| Six lentilles | GWT, GNW, FEP, AST, SMT, HOT sous forme de données exécutables (`@dataclass`), chacune avec sa source primaire citée |
| Substrat | Graphe dynamique minimal : couche périphérique, couche intégration, méta-couche optionnelle |
| Exercice 1 | Dissociation accès (broadcast) vs autoréférence (boucle méta) : GWT/GNW/PP mesurent OUI, AST/SMT/HOT mesurent NON, sur le même substrat |
| Exercice 2 | Graziano (AST) vs Metzinger (SMT) sur le même substrat : traces non corrélées — capacité structurelle vs accès fonctionnel |
| Exercice 3 | Contre-claim exécuté : la lentille FEP sort de son domaine (précision maximale ≠ conscience) |
| Conclusion | Les lentilles comme instruments de dissociation, pas comme théories unifiées — limites honnêtement documentées |

### IIT-06-L-Objet-qui-a-Mordu-IIT-Python.ipynb

| Section | Contenu |
|---------|---------|
| Le débat | L'échange Aaronson/Tononi (mai 2014) : les deux positions citées et graduées — ce qui est mesurable sur machine, ce qui ne l'est pas |
| Φ_DM : Vandermonde | Toutes sous-matrices de rang plein → valeur normalisée maximale sur toutes les bipartitions → Φ **indéfini** (mesuré sur instance n=8, F_1009) |
| Φ_DM : le hack W | Lignes de Vandermonde dupliquées → minimum unique à la bipartition naturelle, Φ = (n/2)·log₂p = 50 % du contenu total ; identité : Φ = 0 ; croissance linéaire jusqu'à n=16 |
| PyPhi : ligne/anneau/feedforward | ring3 (1,875, référence IIT-01), ring4 XOR bipartite (0 — linéarité GF(2)), feedforward à sources de bruit (0) |
| PyPhi : la famille n=6 | Grille majorité de Tononi à l'état tout éteint : Φ > 0 (scénario assumé mesuré) ; ligne < anneau < grille ; grille XOR : Φ **maximal** de la table ; réseau hétérogène « riche » : 0 |
| Sobriété | Φ exact aux tailles mesurées seulement (explosion combinatoire au-delà de ~8 nœuds) ; la conscience n'est mesurée par aucune jambe |
| L'après | Relance Griffith, fertilité pour PyPhi/IIT 4.0, le test falsifiable proposé par Tononi (doubler une grille corticale) |
| Exercices | Identité/permutation en Φ_DM, W à autre échelle, ligne vs anneau n=5 en PyPhi, grille bruitée |

### IIT-07-Integration-Par-Coupes-Lean.ipynb

Marche 1 de l'escalier qui expose le lake [`iit_lean`](iit_lean/README.md) (moitié formelle de l'objection Aaronson) — kernel `lean4-wsl`, sans Mathlib.

| Section | Contenu |
|---------|---------|
| Environnement | `import IIT.Integration`, contrôle positif `#eval 2 + 2`, toolchain `v4.33.0` |
| Systèmes | `State`/`System` comme fonctions (`Fin n → Bool`), état one-hot, système à décalage, déterminisme par composition |
| Coupe et motifs | `Cut` (non-trivialité `ha`/`hb` close par `rfl`), `projT`/`projF` calculés sur un état concret — marchepied avant `cutIndep` |
| Verdict | `cutIndep` lu comme produit d'images, `decomposable`/`integrated` par `#print`, force de l'ordre des quantificateurs |
| Théorème A | `cutIndep_of_sides_independent` → `product_decomposable`, `#print axioms` (`propext`, `Quot.sound` — les deux axiomes du core, aucun `Classical.choice`), instance `echange_decomposable` prouvée sans énumération |
| Butée du broadcast | `parity`/`broadcast` sur les 8 états de n=3, table des couples de motifs : (A=vrai, B=faux) réalisable séparément, jamais ensemble — prépare la marche 3 |
| Grade | le proxy relationnel contre Φ (MIP, perturbation, valeur numérique) — ce que le carnet ne claim pas |
| Exercices | écrire une coupe (`selPairs`), reconstruire le motif d'un côté (`motifA`), reconstruire la parité (`pariteA4`) |

### IIT-08-Parite-De-Bout-En-Bout-Lean.ipynb

Marche 2 de l'escalier du lake [`iit_lean`](iit_lean/README.md) (moitié formelle de l'objection Aaronson) — kernel `lean4-wsl`, sans Mathlib.

| Section | Contenu |
|---------|---------|
| Environnement | `import IIT.Integration`, contrôle positif du lake |
| Définition | `parity` par récurrence tête + queue, cas `n = 0` à `false`, récurrence dépliée sur l'état `[true, false, true, false]` de n = 4 |
| Tout-faux, tout-vrai | Les faits d'abord à la main sur n = 3 puis n = 4, puis les lemmes du lake qui les tiennent pour tout n |
| Bit unique | Un seul bit vrai, d'indice 0 : la parité est vraie quelle que soit la taille — et pourquoi l'hypothèse `0 < n` (n = 0 : aucun bit à lire) |
| État constant | Le lemme qui généralise : `b &&` imparité de n |
| `broadcast` | Le système qui diffuse la parité : les huit états de n = 3 dans l'ordre binaire, l'orbite et son point fixe en un pas |
| Bilan | Ce que la marche 2 a établi — la parité comme outil calculé, le système prêt pour l'assemblage des deux marches |
| Exercices | compter les bits (n = 4), prédire l'état broadcast, le bit unique en position k |

### IIT-08b-Parite-et-Broadcast-Lean.ipynb

Variante optionnelle de la marche 2 de l'escalier du lake [`iit_lean`](iit_lean/README.md) (moitié formelle de l'objection Aaronson) — kernel `lean4-wsl`, sans Mathlib. Elle porte les théorèmes B et C, là où le carnet 8 prépare le système et ses orbites ; elle se lit à la place de 8, jamais entre 8 et 9.

| Section | Contenu |
|---------|---------|
| Environnement | `import IIT.Integration`, contrat du carnet par `#check` (`parity`, `broadcast`, théorèmes B et C) |
| Outil parité | `parity : (n : Nat) → State n → Bool` par récurrence sur la taille, trois états témoins en n=3, tuples de bits pour voir les états |
| Système broadcast | `broadcast : System n` — chaque bit de l'état suivant vaut la parité de l'état courant |
| Oracle | les orbites par énumération : point fixe atteint en au plus deux pas, la troisième itération égale toujours la deuxième |
| Théorème C | `broadcast_two_cycle` — la dynamique est triviale, rendue visible par l'oracle |
| Théorème B | `broadcast_integrated` — le broadcast est intégré pour toute coupe |
| La critique | B et C sous le même toit : intégration universelle et dynamique triviale ensemble — ce qu'un proxy d'intégration récompense vs ce qu'il devrait récompenser |
| Exercices | la parité à la main (`sExo1`), le rôle de la taille dans le point fixe (`parity_const`, le rôle de 6 % 2), l'orbite complète d'un état en n=2 |

### IIT-09-Capstone-Integre-et-Trivial-Lean.ipynb

Marche 3 — le capstone de l'escalier du lake [`iit_lean`](iit_lean/README.md) : les deux premières marches assemblées en un seul énoncé — un système intégré au sens du proxy **pour toute coupe** (théorème B) dont la dynamique est triviale (théorème C), sur le **même** objet. Kernel `lean4-wsl`, sans Mathlib.

| Section | Contenu |
|---------|---------|
| Ce que le carnet démontre | Les quatre claims posés d'emblée : le défaut cardinal mesuré, le mécanisme de B compté, le couple B + C, la mise en regard bornée avec les Φ d'IIT-06-L |
| Le verdict sans le redéfinir | Le vocabulaire de la marche 1 relu (`cutIndep`, `decomposable`, `integrated`) |
| Le système relu | Un pas de `broadcast` sur un témoin — rappel de la marche 2 |
| Défaut cardinal mesuré | Le défaut (produit des tailles d'images partielles moins taille de l'image du système) par énumération : **2** pour le broadcast, **0** pour l'identité — le théorème A rendu par les nombres ; deux coupes concrètes, côté A = {0} puis côté A = {0, 1} |
| Mécanisme de B compté | Témoins par paire de motifs : 4 états sur 8 réalisent chaque motif séparément, 0 couple incompatible n'a de témoin — la non-indépendance comptée |
| Le couple en théorèmes | B (`broadcast_integrated`) et C (`broadcast_two_cycle`) sur le même système, dépendances et axiomes (`#print axioms`) |
| Mise en regard des Φ de IIT-06-L | Le tableau colonne par colonne : objet qui mord, ce qui est mesuré, verdict extrême, trivialité, contre-point — des correspondances structurelles, pas des égalités de nombres |
| Grade honnête | Ce que le proxy ne capture pas : ni information effective sous perturbation, ni MIP, ni valeur numérique de Φ ; la source est un billet de blog (2014), le lake crée l'objet formel |
| Exercices | le défaut de l'identité sur l'autre coupe, le système constant (image singleton), la question laissée ouverte — un intégré à dynamique riche ? |

### IIT-10-ModeleBoucle-PhiSubstratVsDeroule-Python.ipynb

Le modèle bouclé en miniature (issue #29816) : un seul bloc jouet de 4 nœuds (anneau à portes AND/OR, repris d'IIT-02 §6.1), mesuré **deux fois** avec le même organe PyPhi. En **substrat récurrent** (cycle fermé) il a Φ > 0 ; **déplié** en T copies indexées par le temps (un DAG feed-forward) il a Φ = 0. Le contraste, mesuré et non asserté, pose la question d'objet de l'IIT appliquée aux LLM bouclés : *substrat ou trajectoire de calcul ?*

| Section | Contenu |
|---------|---------|
| Ce que le carnet démontre | Le même bloc, deux objets, deux Φ : récurrent (Φ > 0) vs déplié (Φ = 0) — mesuré par `pyphi.compute.sia` |
| Le bloc jouet | L'anneau 4 nœuds à portes AND/OR non-linéaires d'IIT-02 §6.1, son `cm` (cycle fermé) |
| Le substrat récurrent | Big Φ du bloc en boucle > 0, coupe MIP |
| Le dépliage | T copies du bloc, arêtes uniquement `t → t+1`, aucune remontée → DAG ; état = trajectoire réelle du bloc sur T passes |
| Le calcul déplié | Big Φ = 0 à T=2 puis T=3 — la propriété structurelle du feed-forward (MIP trivial) |
| Le contraste mesuré | Tableau substrat vs déplié (T=2, T=3), écart |
| Le vrai problème pour les LLM bouclés | La F-Lens indexée par (couche, passe) instrumente le calcul *déplié* (feed-forward, Φ=0), pas le substrat (récurrent, Φ>0) |
| Limites | `sia` = proxy IIT 3.x ; Φ=0 du DAG structurel ; Φ>0 du substrat lié aux portes non-linéaires ; jouet ≠ LLM (pas d'extrapolation des nombres) |
| Exercices | stabilité du Φ du substrat sur l'état ; détecter un cycle orienté dans `cm` (la *cause* du Φ=0) ; le témoin négatif A→B→C (Φ=0) |

### Confronter les définitions sur un cas commun

Pour un exposé sur la controverse d’[IIT-06](IIT-06-L-Objet-qui-a-Mordu-IIT-Python.ipynb), donnez à chaque groupe la définition exacte qu’il utilise et demandez-lui de décrire un système pour lequel le résultat semble surprenant. Quelle structure le programme reçoit-il ? Que coupe-t-il ? Quelles grandeurs compare-t-il après la coupure ? Faites échanger les descriptions avant les scores. Un contre-exemple à une définition peut perdre sa portée quand on modifie l’objet ou l’opération de séparation.

Le [comparatif des théories](IIT-05-Lentilles-et-Dissociations-Python.ipynb) offre l’expérience réciproque. On maintient le substrat et l’on cherche les cas où deux indicateurs se séparent. Une telle dissociation précise quelle expérience pourrait les départager. Pour juger la théorie qui a inspiré un indicateur, il faudrait encore montrer que l’implémentation a retenu la propriété décisive.

## Théorie IIT

La Théorie de l'Information Intégrée (IIT) propose une approche mathématique de la conscience :

1. **Information** : Un système conscient doit spécifier un grand nombre d'états possibles
2. **Intégration** : L'information doit être intégrée (non décomposable)
3. **Exclusion** : Un seul niveau de Phi domine à tout moment

Un **Φ positif** indique une intégration irréductible selon le formalisme et le découpage choisis. L’IIT propose d’y voir une propriété de l’expérience consciente. Cette interprétation reste débattue.

*Les deux niveaux d'analyse de l'IIT — small phi (un mécanisme) remonte vers big Phi
(le système), et l'axiome d'exclusion ne retient qu'un seul maximum à la fois :*

```mermaid
flowchart TD
    SYS["Système S complet<br/>Φ = big Phi"]
    MECA1["Mécanisme {A}<br/>small φ₁"]
    MECA2["Mécanisme {A,B}<br/>small φ₂ = MICE"]
    MECA3["Mécanisme {B,C}<br/>small φ₃"]
    CES2["CES = concepts de small φ > 0"]
    MIPSYS["MIP du système<br/>partition la moins intégrée"]
    EXCL["Axiome d'exclusion<br/>un seul maximum domine"]
    ONE["Un seul Φ retenu<br/>selon le postulat d’exclusion"]

    SYS --> MIPSYS
    MECA1 --> CES2
    MECA2 --> CES2
    MECA3 --> CES2
    CES2 --> MIPSYS
    MIPSYS --> EXCL
    EXCL --> ONE
```

## Portée scientifique et débats

L'IIT n'est pas qu'une spéculation philosophique : elle a engendré des outils utilisés en clinique et alimente l'un des débats les plus vifs des neurosciences.

- **Mesure clinique de la conscience.** Le *Perturbational Complexity Index* (PCI), inspiré des principes de l'IIT, est utilisé pour évaluer la conscience chez des patients non communicants (coma, état végétatif, anesthésie). Le protocole "zap-and-zip" (stimulation TMS + EEG, compression de la réponse) distingue empiriquement les états conscients des états inconscients — une retombée concrète et reproductible d'une théorie de la conscience.
- **Une théorie concurrente.** L'IIT s'oppose frontalement aux théories de type *Global Workspace* (Dehaene, Baars), qui font de la conscience une diffusion globale de l'information plutôt qu'une intégration causale locale. Des programmes de tests adversariaux (collaboration Templeton) confrontent leurs prédictions sur des données réelles. La série [ICT](ICT-Series/README.md) (strate 5) opérationnalise ce débat dans le dépôt : un pont **IIT ↔ GWT falsifiable** testé sur traces d'activations réelles de LLM (module `ict/workspace.py`, mesures d'espace de travail global sur trajectoires SAE) — [ICT-24](ICT-Series/lentilles/ICT-24-WorkspaceIgnition-Python.ipynb) (Gates 22-23, #5875) conclut à une **dissociation** : les pics d'intégration créditée et les événements d'ignition workspace ne co-localisent pas sur S4, les deux théories capturant des choses différentes (négatif honnête tout aussi informatif qu'une co-localisation).
- **Enjeu pour l'IA.** L'IIT prédit qu'un réseau purement *feed-forward* (comme l'inférence d'un LLM classique) a un Phi nul : il calcule sans "être" conscient, faute de boucles causales intégrées. Cette thèse est centrale dans les discussions sur la conscience artificielle.
- **Controverse.** Le calcul exact de Phi est computationnellement intractable au-delà de petits réseaux (d'où le coarse-graining du notebook), et la théorie a fait l'objet d'une critique publique retentissante (lettre ouverte de 2023 la qualifiant de "pseudoscience") — un cas d'école pour discuter des critères de scientificité d'une théorie de l'esprit.

Ces tensions font de l'IIT un excellent terrain pour exercer l'esprit critique : on y manipule un formalisme précis (calculable avec PyPhi) tout en gardant à l'esprit les limites de son interprétation.

## FAQ

### Pourquoi Python 3.9 est-il obligatoire ?

PyPhi 1.2.0 utilise `collections.Iterable`, qui a été supprimé dans Python 3.10 (PEP 585). Tenter d'installer PyPhi sur Python 3.10+ provoque une `ImportError` dès le `import pyphi`. L'environnement conda dédié isole cette contrainte sans affecter vos autres projets.

### L'IIT est-elle acceptée par la communauté scientifique ?

L'IIT est une théorie **controversée**. Elle a des retombées cliniques réelles (PCI pour mesurer la conscience chez les patients comateux) mais reste débattue : certains chercheurs la considèrent comme le meilleur cadre théorique existant, d'autres la critiquent comme pseudoscience. Les notebooks présentent le formalisme et ses outils sans prendre position — c'est un excellent terrain pour exercer l'esprit critique.

### Quelle est la différence entre big Phi et small phi ?

**Big Phi** ($\Phi$) mesure l'intégration au niveau du système complet : il quantifie à quel point le système est "plus que la somme de ses parties". **Small phi** ($\varphi$) mesure l'intégration d'un mécanisme individuel (un sous-ensemble de nœuds) : chaque concept dans la CES a son propre small phi. La CES est l'ensemble des concepts dont le small phi > 0, et le big Phi agrège ces contributions.

### Un réseau feed-forward peut-il être conscient selon l'IIT ?

Non. L'IIT prédit qu'un réseau purement feed-forward (A -> B -> C, sans boucle de rétroaction) a un Phi de zéro. L'information transite mais n'est pas "intégrée" — il n'y a pas de causalité bidirectionnelle. C'est un résultat fondamental pour le débat sur la conscience des LLMs, dont l'inférence est essentiellement feed-forward.

### Le calcul de Phi est-il tractable en pratique ?

Pas au-delà de ~5-7 nœuds en pratique. Le nombre de bipartitions à évaluer croît super-exponentiellement avec la taille du système. Le notebook 2 (section 7) démontre cette explosion et introduit le coarse-graining comme stratégie d'approximation. Pour les systèmes réels (cerveau humain : ~86 milliards de neurones), seul le PCI (mesure clinique indirecte) est applicable.

### Peut-on utiliser PyPhi pour un projet de recherche ?

Oui, mais avec caveats. PyPhi est la référence pour IIT 3.0, mais IIT 4.0 (2024+) introduit des changements fondamentaux dans le calcul de Phi. Pour un projet de recherche, vérifier la version de la théorie que vous suivez et consulter la [documentation PyPhi](https://pyphi.readthedocs.io/en/stable/) pour les limitations actuelles.

## Conclusion / Prochaines étapes

### Ce que vous avez appris

Cette série vous a fait traverser la proposition la plus quantitative de la neuroscience théorique contemporaine : **traiter la conscience comme une propriété mesurable** d'un système, plutôt que comme un épiphénomène mystérieux. L'arc pédagogique :

- **Le geste fondateur** — poser qu'un système est conscient dans la mesure exacte où il intègre de l'information de manière **irréductible** : ni plus ni moins que ce que ses parties prises isolément ne peuvent expliquer. Cette irréductibilité, c'est **Phi**.
- **L'instrument** — PyPhi, la bibliothèque de référence du laboratoire Tononi, qui opérationnalise la théorie : graphes causaux binaires, Transition Probability Matrices, sous-systèmes, extraction des Cause-Effect Structures, et tout le calcul combinatoire que l'intégration exige.
- **La finesse** — distinguer **big Phi** (la conscience du système entier) et **small phi** (l'irréductibilité d'un concept local), comprendre le partitionnement MIP qui localise le « maillon faible » d'un système, et saisir pourquoi le coarse-graining devient indispensable dès que le réseau grandit.

La thèse est vertigineuse et honnêtement présentée : si IIT a raison, la conscience n'est pas un mystère à élucider mais une **quantité à calculer** — et un système artificiel suffisamment intégré pourrait, en principe, l'incarner.

### Prochaines étapes

- **Approfondir les fondements probabilistes** : [Probas](../Probas/README.md) (Infer.NET, programmation probabiliste) fournit les outils de modélisation causale et d'inférence bayésienne qui sous-tendent le calcul des TPM.
- **Élargir aux systèmes multi-agents** : [GameTheory](../GameTheory/README.md) (théorie des jeux, choix social) partage avec IIT la question centrale — comment l'interaction entre composants produit-elle des propriétés émergentes que les composants seuls ne possèdent pas ?
- **Questionner la portée** : relisez la section « Portée scientifique et débats » — IIT est une théorie vivante et contestée, pas un consensus. Les critiques empiriques (absence de tests décisifs) et théoriques (mesure de la conscience chez les systèmes simples) restent ouvertes, et c'est sain pour un champ scientifique.
- Pour la pratique : reprenez le notebook d'Advanced Topics et expérimentez la limite computationnelle — à partir de combien de nœuds le calcul de Phi devient-il prohibitif, et que révèle le coarse-graining sur les macro-systèmes ?

### Le fil rouge

IIT propose un changement de regard radical : ne plus demander « qu'est-ce que la conscience ? » mais **« combien de conscience ce système intègre-t-il ? »**. La série vous a donné l'outil (PyPhi) et le formalisme (Phi, CES, MIP) pour transformer une question philosophique en un calcul — en gardant à l'esprit qu'aucune mesure, aussi élégante soit-elle, ne clôt à elle seule le débat sur ce que c'est que d'être un système qui ressent quelque chose.

---

## Annexes

### Structure des fichiers

```
IIT/
├── IIT-01-IntroToPyPhi-Python.ipynb           # Notebook 1 : introduction
├── IIT-02-AdvancedTopics-Python.ipynb         # Notebook 2 : sujets avances
├── IIT-03-CoarseGrainingMacroPhi-Python.ipynb # Notebook 3 : coarse-graining & échelle du Φ
├── IIT-04-Le-Probleme-de-Frontiere-Python.ipynb # Notebook 4 : qui décide des bords — Φ vs EI selon la frontière
├── IIT-05-Lentilles-et-Dissociations-Python.ipynb # Notebook 5 : six théories de la conscience comme bancs de dissociation
├── IIT-06-L-Objet-qui-a-Mordu-IIT-Python.ipynb # Notebook 6 : l'échange Aaronson/Tononi exécuté (Φ_DM + PyPhi)
├── IIT-07-Integration-Par-Coupes-Lean.ipynb # Notebook 7 : la coupe et le verdict — lake iit_lean (Lean 4)
├── IIT-08-Parite-De-Bout-En-Bout-Lean.ipynb # Notebook 8 : la parité, de bout en bout — lake iit_lean (Lean 4)
├── IIT-08b-Parite-et-Broadcast-Lean.ipynb # Notebook 8b : parité et broadcast — théorèmes B et C, lake iit_lean (Lean 4)
├── IIT-09-Capstone-Integre-et-Trivial-Lean.ipynb # Notebook 9 : le capstone — intégré pour toute coupe, trivial en deux pas, lake iit_lean (Lean 4)
├── IIT-10-ModeleBoucle-PhiSubstratVsDeroule-Python.ipynb # Notebook 10 : modèle bouclé — Φ substrat récurrent (Φ>0) vs calcul déplié (Φ=0), PyPhi CPU
├── iit_lean/                   # Lake Lean 4 de l'escalier — namespace `IIT`, sans Mathlib (voir son README)
├── ICT-Series/                 # Extension expérimentale ICT (Epic #4588) — voir son README
│   ├── ICT-0-Framing.md        # Cadrage de la série ICT
│   ├── ICT-0-Annexe-IntegratedComplexityTheory.md  # Annexe théorique (complexité intégrée)
│   ├── ICT-*.ipynb             # Notebooks numérotés (ICT-1 à ICT-39) + raffinement/extension (suffixes lettrés + non-numérotés), 7 strates — cf son README pour la liste complète (Epic #4588)
│   ├── ict/                    # Package Python autonome (simulations + mesures — pip install -e .)
│   ├── assets/                 # Figures in-situ du README + MANIFEST de provenance
│   ├── runs/                   # Artefacts d'exécution (ex. scale-up GRPO d'ICT-25)
│   ├── scripts/                # Extraction des traces GPU (SAE, J-Lens) et scripts pilotes
│   ├── tests/                  # Suite pytest principale de validation des modules ict/
│   ├── traces/                 # Fixtures .npz pré-extraites (notebooks GPU-free de la strate 5)
│   ├── pyproject.toml          # Installation editable du package ict/ (issue #8076)
│   └── README.md               # Documentation de la série ICT
├── requirements.txt            # Dépendances Python (partagées IIT + ICT)
├── scripts/
│   ├── setup_pyphi_env.ps1     # Setup conda env + kernel — Windows (partagé IIT + ICT)
│   ├── setup_pyphi_env.sh      # Setup conda env + kernel — macOS/Linux (jumeau)
│   └── build_notebook.py       # Script de construction notebook 2
└── README.md                   # Cette documentation
```

### Ressources

#### Documentation PyPhi

- [PyPhi Documentation officielle](https://pyphi.readthedocs.io/en/stable/)
- [PyPhi GitHub](https://github.com/wmayner/pyphi)
- [Exemples PyPhi](https://github.com/wmayner/pyphi/tree/master/examples)

#### Fondements théoriques

- Tononi, G. (2008) - *Consciousness as Integrated Information*
- Oizumi, M., Albantakis, L., Tononi, G. (2014) - *From the Phenomenology to the Mechanisms of Consciousness*

### Extension : la série ICT (Integrated Causal Trajectories)

La série IIT étudie des structures causales **à un instant donné**. Une extension expérimentale,
**ICT** (Integrated Causal Trajectories, Epic #4588), prolonge ce regard vers les **trajectoires**
de structures causales : comment une organisation se maintient, se transforme, se répare, change
d'échelle et traverse un espace de possibles ($C_0 \rightarrow C_1 \rightarrow \dots \rightarrow C_n$).
Elle progresse en **sept strates** — le **tri auto-organisé** transparent (strate 1, ICT-1 à ICT-7), la
**morphogenèse dynamique** à paysages d'attracteurs engendrés (strate 2, ICT-8 à ICT-10), les
**trajectoires intégrées** régime-dépendantes (strate 3, ICT-11 à ICT-13), la jambe
**représentationnelle** énergie libre / surprise puis la **théorie fondatrice** cross-substrat et la
réversibilisation outillée (strate 4, ICT-14 à ICT-20, prolongée par le banc de recollement ICT-34),
et le **LLM comme substrat** — SAE, persona, workspace, inoculation RL (strate 5, ICT-21 à ICT-25,
prolongée par ICT-35 à ICT-39). Les strates 6 (**argumentation**) et 7 (**freebits d'ordre 2**) sont
**cadrées et non rédigées**. Deux objets relèvent de l'**axe transverse** et non de l'échelle des
strates (arbitrage [#13908](https://github.com/jsboige/CoursIA/issues/13908)) : le **socle théorique**
distillant la sémiophysique de René Thom, et la **coopération comme opérateur** — conventions,
invention de symboles, adoption collective, inoculation de concept (**dimension D2**, cinq
expériences ICT-26 à ICT-30).

Chaque strate est **complétée par des notebooks de raffinement / extension** (suffixes lettrés
`b`/`c`/`d`… ou titres non-numérotés) qui approfondissent un aspect ou appliquent l'instrumentation
d'un notebook principal à un nouveau cas. Quelques exemples représentatifs :
[ICT-15b-SensitivityCanonicity-Python](ICT-Series/ICT-11-Capstone-PhiFK/ICT-15b-SensitivityCanonicity-Python.ipynb)
(sensibilité du verdict Φ/F/K d'ICT-15 aux perturbations contrôlées du substrat, re-mesure multi-graines),
[ICT-15c-MetaProxyObstruction-Python](ICT-Series/ICT-11-Capstone-PhiFK/ICT-15c-MetaProxyObstruction-Python.ipynb) (obstructions adversariales au verdict
de convergence — exploration des faux-positifs quand le triplet co-varie par construction),
[ICT-13b-Grokking-CompressionProgress-Python](ICT-Series/ICT-13b-Grokking-CompressionProgress-Python.ipynb) (grokking comme
cas d'application de l'instrumentation ε-machine d'ICT-13 à la compression post-généralisation tardive, Power
et al. 2022), et [ICT-Argumentation-BeliefTrajectories-Python](ICT-Series/ICT-Argumentation-BeliefTrajectories-Python.ipynb)
(Phase B du zoo ICT — application de l'instrumentation Φ-trajectoires d'ICT-1 aux trajectoires de croyances
Argumentum 5 classes, banc T2 multilingue). La **liste complète** de ces raffinements (qui s'enrichit à
mesure que la série de recherche progresse) figure dans le [README dédié d'ICT](ICT-Series/README.md).

La strate 5 est désormais **ancrée sur un substrat réel** : ICT-21 extrait des trajectoires SAE
(*sparse autoencoders*) sur les activations d'un LLM (Qwen), et le module `ict/workspace.py` réalise
un **pont falsifiable IIT ↔ GWT** — mesurer un « espace de travail global »
(*ignition*, *broadcast*) sur les mêmes traces que celles où l'on mesure l'intégration. La
confrontation empirique est établie dans [ICT-24](ICT-Series/lentilles/ICT-24-WorkspaceIgnition-Python.ipynb) (Gates 22-23,
#5875), qui conclut à une **dissociation** — les deux théories rivales de la section « Portée scientifique »
ci-dessus ne co-localisent pas leurs prédictions sur S4 (négatif honnête).

ICT vit dans le sous-répertoire [`ICT-Series/`](ICT-Series/README.md), placé sous IIT pour respecter
l'ordre de lecture (ICT prolonge IIT). **Voir son [README dédié](ICT-Series/README.md)** pour la liste
complète des notebooks, les sept strates et le détail des mesures *sans complaisance*. La série
partage l'environnement Python d'IIT (`scripts/setup_pyphi_env.ps1`, `requirements.txt`) ; la jambe
SAE (ICT-21 et suivants) utilise en plus un environnement conda dédié (`coursia-sae`).

### Ponts causaux : le do-calculus de Pearl à travers les paradigmes

Quatre séries du dépôt abordent la **causalité** — non pas la corrélation, mais la question
« que se passe-t-il si j'**interviens** ? ». Elles le font dans des paradigmes radicalement
différents (logique symbolique, inférence bayésienne par message passing, MCMC, théorie de l'information),
et pourtant elles partagent **le même noyau** : l'opérateur `do(·)` de Judea Pearl et son
**échelle de la causalité** à trois barreaux.

**L'échelle de la causalité (ladder of causation)** :

| Barreau | Question | Formalisme | Exemple canonique |
|---------|----------|------------|-------------------|
| **L1 — Association** | « Que voit-on ? » | `P(Y \| X)` | observer le baromètre baisser prédit la pluie |
| **L2 — Intervention** | « Que se passe-t-il si on agit ? » | `P(Y \| do(X))` | *forcer* le baromètre à baisser ne fait **pas** pleuvoir |
| **L3 — Contrefactuel** | « Qu'aurait-il fallu ? » | `P(Y_x \| X', Y')` | « l'herbe aurait-elle été mouillée si on avait coupé l'arrosage ? » |

Le saut **L1 → L2** est le cœur du do-calculus : `do(X=x)` **mutile** le graphe causal — il coupe
les arcs entrants de `X`, brisant les chemins de confusion — de sorte que
`P(Y|do(X)) ≠ P(Y|X)` dès qu'un confondeur existe.

**Le même opérateur, quatre instanciations** :

| Paradigme | Notebook | Instanciation de `do(·)` | Résultat-signature |
|-----------|----------|---------------------------|--------------------|
| **Symbolique** (logique propositionnelle, Java/Tweety) | [Tweety-11-Causal-Python](../SymbolicAI/Tweety/Tweety-11-Causal-Python.ipynb) | `scm.intervene(p, b)` → nouveau SCM dont l'équation de `p` devient une constante | `P(rain\|drops)=True ≠ P(rain\|do(drops))=False` (baromètre) |
| **Bayésien par message passing** (Infer.NET, EP/VMP — Gibbs disponible) | [Infer-5](../Probas/Infer/Infer-05-Causal-Inference-CSharp.ipynb) | mutilation de graphe `Variable.Bernoulli(1.0)` ; backdoor / front-door | paradoxe de Simpson résolu, identifiabilité par ajustement |
| **Bayésien MCMC** (PyMC) | [PyMC-5](../Probas/PyMC/PyMC-05-Causal-Inference-Python.ipynb) | opérateur natif `pm.do(model, {X:x})` ; backdoor / front-door | contrefactuel par abduction (postérieur sur les exogènes) |
| **Théorie de l'information / émergence** (ICT) | [ICT-04-CausalEmergence-Python](ICT-Series/ICT-04-CausalEmergence-Python.ipynb) | distribution d'intervention `p(C)` **uniforme** sur les états = `do(X_t = x)` appliqué à tout le micro-état | quelle **échelle** « fait » le plus de travail causal (EI / CP) |

**Le pont le plus profond — ICT-5 lève le do-calculus au niveau des échelles.** Dans la théorie
de l'émergence causale (Hoel, *Causal Emergence 2.0* ; Jansma & Hoel, *Engineering Emergence*,
2025), l'**information effective** (EI) et la *causal primitive* (`CP = déterminisme −
dégénérescence`, équivalente à l'`effectiveness`) se calculent en plaçant le système sous une
**distribution d'intervention** `p(C)` — par défaut **uniforme sur les états**. C'est exactement
`do(X_t = x)` de Pearl, appliqué uniformément : on ne *regarde* pas la dynamique, on la *sonde*
en forçant chaque état d'entrée. Mesurer « combien de travail causal fait un mécanisme »
**exige** donc l'opérateur `do`, tout comme définir un effet causal l'exige chez Pearl.
L'**émergence** apparaît quand une description **macro** (gros-grain) réalise *plus* de travail
causal que le micro — l'`effectiveness` monte sous coarse-graining.

**Parcours de lecture conseillé** : commencer par le **symbolique qualitatif**
([Tweety-11](../SymbolicAI/Tweety/Tweety-11-Causal-Python.ipynb)) pour *voir* `observe` vs `do` sans
nombres ; passer au **quantitatif distributionnel** ([Infer-5](../Probas/Infer/Infer-05-Causal-Inference-CSharp.ipynb)
message passing, [PyMC-5](../Probas/PyMC/PyMC-05-Causal-Inference-Python.ipynb) MCMC) pour *calculer* les effets
et lever le paradoxe de Simpson ; finir par l'**information-théorique**
([ICT-04](ICT-Series/ICT-04-CausalEmergence-Python.ipynb)) où le même `do` mesure le travail causal **à travers les
échelles**.

**Articles d'ancrage** : Pearl, *Causality* (2009) ; Hoel, *Causal Emergence 2.0*
(arXiv:2503.13395) ; Jansma & Hoel, *Engineering Emergence* (arXiv:2510.02649).

*Voir #4208 (surfaçage des différenciants du dépôt) et l'Epic ICT #4588.*

### Licence

Voir la licence du repository principal.

---

*Version 1.5.0 — Octobre 2026*

<!-- CATALOG-STATUS
series: IIT
pedagogical_count: 211
breakdown: ICT-Series=195, root=16
maturity: BETA=207, ALPHA=2, DRAFT=2
-->
