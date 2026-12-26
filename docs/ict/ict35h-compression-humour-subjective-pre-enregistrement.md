# ICT-35h — gain de régularité partagée avec un observateur de langue

**Statut :** pré-enregistrement écrit avant le code de mesure, le téléchargement des poids et la première inférence. Toute annotation des faits est fixée dans un commit ultérieur, avant cette première inférence. Aucun seuil ni verdict ne sera déplacé après mesure.

**Amendement pré-exécution v1.1 — 2026-12-26, avant code et inférence :** le contrôle inter-paires est une permutation déterministe unique des continuations humoristiques : trier les paires par longueur tokenisée de continuation (puis par identifiant), puis effectuer une rotation circulaire d’un rang. Les 10 000 inversions restent réservées au test apparié primaire de §4 ; elles ne déclenchent pas 10 000 rescoring de modèle. Ce bornage rend le témoin exécutable sans modifier les hypothèses, les seuils ni les verdicts autorisés. La valeur de cette permutation est descriptive, sans test de significativité.

**Amendement pré-exécution v1.2 — 2026-12-26, avant tout chargement de poids ou score :** la statistique du test apparié par inversion de signes est la **moyenne** des `Dᵢ`, avec alternative unilatérale positive. La médiane reste la taille d’effet minimale et la cible du bootstrap. Cette précision ne change ni les seuils, ni les comparaisons, ni le verdict autorisé ; aucun score de modèle n’a encore été calculé.

**Date de scellement :** 2026-12-26 (UTC). **Issue :** [#30657](https://github.com/jsboige/CoursIA/issues/30657), volet « humour = plaisir de compression ». **Cadre préalable :** [`humour-cadre-conceptuel.md`](humour-cadre-conceptuel.md).

**Série :** ICT-35, accrétion `h` après `ICT-35e`. Le `g` est déjà pris par une PR ouverte ; `35h` est le prochain suffixe libre vérifié avant édition.

---

## 1. Question et portée

La question n’est pas de savoir si une chute est courte, ni si un modèle la trouve « drôle ». On teste une conséquence opérationnelle de la lecture de Schmidhuber : un observateur peut décrire plus brièvement une régularité que la chute fait apparaître entre ce que le setup met en place et ce que la chute ajoute.

L’exemple visé est « Oct 31 == Dec 25 ». Sa lecture pertinente n’est pas un simple nombre de caractères : elle dépend notamment de deux lectures de `Oct` et `Dec`, de la conversion `31₈ = 25₁₀`, et des dates des fêtes. Le premier modèle de surface, qui ne disposait pas de ce savoir d’observateur, ne pouvait pas mesurer ce gain sémantique.

L’observateur de ce protocole est **un seul modèle causal pré-entraîné**, évalué par vraisemblance conditionnelle. Il ne représente ni un humain, ni un observateur universel. Le résultat portera sur ce modèle et sur les paires du banc, pas sur l’humour en général, la félicité, la connivence, l’humour cathartique ou une chronologie développementale.

## 2. Matériel et annotations

Le banc canonique fournit toutes les paires disponibles via `ict.humor_pairs.load_corpus_dur()` et `build_pairs()` : setup commun et trois variantes (`humour`, `unfun`, `ctrl_edit`). Les variantes et leur ordre ne sont ni filtrés ni remplacés après examen des résultats.

Avant la première inférence, le code contiendra **une annotation factuelle française par paire**. Elle décrira en une à trois phrases la régularité ou les faits que la chute humoristique fait se rejoindre. La même chaîne d’annotation sera évaluée contre les trois variantes de sa paire : elle ne sera jamais réécrite pour favoriser `unfun` ou `ctrl_edit`. Elle ne contiendra pas de jugement « drôle », de conclusion sur le plaisir ni d’âge de développement.

Règles d’annotation fixées :

1. énoncer les faits minimaux nécessaires à la lecture visée, sans paraphraser la chute comme une citation ;
2. distinguer les connaissances générales du lien particulier entre les éléments du setup et de la chute ;
3. ne pas ajouter de fait externe incertain ; en cas d’ambiguïté, décrire les deux lectures sans trancher ;
4. pour `joke-p02`, inclure explicitement les lectures calendaire et numérique (`31` en base huit vaut `25` en base dix), ainsi que le lien avec les dates d’Halloween et de Noël ;
5. fixer et committer toutes les annotations avant de charger le modèle pour la première fois.

Cette annotation est un **cible textuelle humaine**, pas une vérité de référence indépendante : l’annotationneur connaît les textes et le mécanisme de la blague. Ce biais est déclaré ; aucun aveuglement n’est revendiqué.

## 3. Modèle et instrument

- **Modèle :** `Qwen/Qwen3-0.6B`, modèle causal de base, dépôt public sous licence Apache-2.0.
- **Révision immuable :** `c1899de289a04d12100db370d81485cdf75e47ca` (révision relevée avant scellement, 2026-12-26).
- **Tokeniseur :** celui du même dépôt et de la même révision.
- **Calcul :** score teacher-forced des tokens de l’annotation uniquement, en `-log₂ p`, en bits. Aucun texte n’est généré pour servir de résultat ; aucun prompt de jugement ou étiquette de drôlerie n’est utilisé.
- **Format de contexte :** texte brut déterministe, sans chat template : `Setup: …\nContinuation: …\nFacts: …`. Pour le bras de base, `Continuation:` est omis. Les textes, le tokeniseur, la limite de contexte et les sommes de contrôle sont rapportés dans les sorties.
- **Appareil :** CPU, poids en précision simple, pour éviter de solliciter un GPU de flotte. La charge du modèle ne doit jamais provoquer de sortie de repli silencieuse : si le modèle ou le kernel manque, réparer l’environnement avant de produire des sorties commitables.

La référence de modèle est fixée, mais l’exposition éventuelle de ce modèle à ces blagues dans ses données d’entraînement ne peut pas être certifiée ici. Les scores ne seront donc pas présentés comme une preuve d’indépendance à l’entraînement.

### Quantité primaire

Pour la paire `i`, la variante `v` et l’annotation factuelle fixe `Fᵢ`, soit `L(Fᵢ | C)` le coût en bits des tokens de `Fᵢ`, conditionnel au contexte `C`. Le gain apporté par la continuation est :

`Gᵢ(v) = L(Fᵢ | setupᵢ) − L(Fᵢ | setupᵢ + continuationᵢ(v))`.

Un gain positif signifie que, pour cet observateur, la continuation rend la description des faits plus courte qu’avec le setup seul. Les deux différentiels appariés sont :

- `Dᵢ,u = Gᵢ(humour) − Gᵢ(unfun)` ;
- `Dᵢ,c = Gᵢ(humour) − Gᵢ(ctrl_edit)`.

L’annotation-cible est exactement la même dans les trois bras d’une paire : le nombre et l’identité de ses tokens ne peuvent donc pas fabriquer un écart entre ces trois scores. Le notebook rapportera aussi les longueurs tokenisées des contextes et une analyse de sensibilité par longueur, sans remplacer la quantité primaire.

## 4. Hypothèses et règles de décision, scellées

**H1 — différentiel contre la chute neutralisée.** Prédiction : `Dᵢ,u > 0`. H1 ne sera soutenue que si la médiane de `Dᵢ,u` est au moins `+1 bit` et si le test apparié unilatéral par inversion de signes donne `p ≤ 0,05` après correction de Holm des deux comparaisons primaires.

**H2 — spécificité face au contrôle d’édition.** Prédiction : `Dᵢ,c > 0`. H2 utilise la même règle de seuil et la même correction familiale que H1. Les scores `G(unfun)` et `G(ctrl_edit)` seront décrits ; leur proximité ne sera pas appelée équivalence sans un test d’équivalence pré-enregistré.

Les seuils d’un bit sont des effets minimaux d’intérêt, non une traduction directe de « plaisir ». Les tests utilisent les paires comme unités, la **moyenne** comme statistique d’inversion de signes, 10 000 inversions appariées, graine `42`, et correction de Holm sur les deux valeurs de `p`. Les intervalles bootstrap à 95 % des médianes utilisent 10 000 rééchantillonnages appariés, graine `7`.

Verdicts autorisés :

- **`INSTRUMENT_NON_INFORMATIF`** si un contrôle d’identité, de positivité des scores ou de sensibilité pré-enregistré échoue ; aucune conclusion sur H1/H2 n’est alors permise ;
- **`SUPPORTED_FOR_THIS_OBSERVER`** si H1 et H2 passent toutes deux leurs seuils et leurs tests corrigés ;
- **`NOT_SUPPORTED_FOR_THIS_OBSERVER`** si une hypothèse échoue ; ce libellé ne réfute pas la thèse générale de Schmidhuber ;
- **`NON_CONCLUSIVE`** si un contrôle ou une mesure rend les critères impossibles à appliquer.

Le rapport donne les valeurs observées, les intervalles, les deux valeurs de `p` avant/après Holm, les comptes de signes et chaque écart aux critères. Aucun verdict global ne sera choisi sur la seule base de l’exemple `joke-p02`.

## 5. Contrôles prévus

| Contrôle | Attendu | Portée |
|---|---|---|
| Identité | `Gᵢ(C) − Gᵢ(C) = 0` bit exactement | Détecte un défaut de bookkeeping ou de comparaison. |
| Contrôle positif transparent | Une annotation factuelle explicitement contenue dans un contexte doit coûter moins sous ce contexte que sous le setup seul. | Vérifie que le score conditionnel réagit à une information réellement présente. Ce n’est pas une preuve de compétence humoristique. |
| Cible de longueur appariée | Une annotation identique par paire dans les trois bras ; longueurs de cible donc égales par construction. | Écarte un effet de longueur de la cible. Les longueurs des contextes restent rapportées et testées en sensibilité. |
| Chutes permutées entre paires | Trier les 30 continuations humoristiques par longueur tokenisée (puis par identifiant), puis les décaler d’un rang circulaire. | Témoin descriptif de spécificité, à longueurs voisines ; rapporter les écarts de longueur et la médiane de `G`, sans test de significativité. |
| Dispersion | Scores finis, non constants entre paires ; variations conservées dans le tableau complet. | Détecte une sortie constante ou un calcul dégénéré. |

Le contrôle d’édition du corpus n’est pas supposé contrôler exactement la longueur : cela a été mesuré comme confondant dans ICT-35e. L’analyse primaire contrôle la longueur de sa **cible** par identité stricte ; une analyse de sensibilité rapporte le lien entre `D` et les différences de longueur des contextes. Les scores bruts ne seront jamais interprétés seuls comme une compression sémantique.

## 6. Limites scellées

- Un score de vraisemblance n’est ni un jugement humain de drôlerie, ni une mesure du plaisir.
- Une annotation rédigée par l’analyste peut contenir un biais d’interprétation ; elle n’est pas un label indépendant.
- Un modèle de 0,6 milliard de paramètres peut ignorer certaines connaissances ou avoir mémorisé une blague ; les deux limites seront visibles.
- Les 30 paires (et leurs contrôles) ne sont pas un échantillon aléatoire de l’humour.
- La littérature développementale sur l’ordre d’apparition des formes d’humour n’est pas archivée dans le gisement. Aucune datation des paliers ne sera ajoutée ; cette question reste distincte de la mesure présente.

## 7. Ordre des gestes

1. Ce document et son entrée dans `docs/ict/README.md` sont commités seuls, avant tout code de mesure.
2. Le code fige les annotations, les formats, les contrôles et les tests ; ce commit précède le premier chargement/inférence du modèle.
3. Le notebook est exécuté de bout en bout avec le vrai modèle et les sorties réelles ; aucun output n’est fabriqué ou retouché à la main.
4. Le protocole reste inchangé. Toute observation non prévue est signalée comme telle, sans déplacer un seuil ni changer le verdict scellé.

Source de l’hypothèse : Schmidhuber, *Driven by Compression Progress*, 2009, §2.16, p. 12 du PDF. Copie archivée et lue : `G:\Mon Drive\MyIA\IA\Bibliographie IA\MachineLearning\Deep Learning Foundations\2009 - Schmidhuber - Driven by Compression Progress (arXiv 0812.4360v2).pdf`.

Protocole consommé par : `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-35h-HumorSubjectiveCompression-Python.ipynb`.
Organe dédié : `ict/humor_subjective_compression.py`.
