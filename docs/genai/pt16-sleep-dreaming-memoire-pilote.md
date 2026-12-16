<!-- Les tableaux de mesure de ce document sont rendus par script depuis
     `scripts/results/pt16-memoire-pilote-2026-11-28/report.json` (voir
     `scripts/coordination/memory_consolidation/memory_consolidation_report.py`). La prose est
     écrite à la main ; toute valeur chiffrée vient du script et se corrige
     dans l'artefact, jamais dans un tableau. -->

# Pilote de consolidation des mémoires — passe de référence (PT-16, volet B)

**En une phrase** : sur le protocole scellé, **les six portes passent** — mais
la passe est **invalide** (deux bras ont dépassé le plafond de sortie), et
l'instrument ne sépare pas « perdu » de « reformulé ». **Aucune promotion
n'est revendiquée.**

- Protocole : [pré-enregistrement scellé v1](pt16-sleep-dreaming-memoire-pre-enregistrement.md)
- Instrument : `scripts/coordination/memory_consolidation/memory_consolidation_pilot.py`
- Lanceur de production : `scripts/coordination/memory_consolidation/memory_consolidation_arm.py`
- Rendu et collecte : `scripts/coordination/memory_consolidation/memory_consolidation_report.py`
- Artefacts : `scripts/results/pt16-memoire-pilote-2026-11-28/`
- Chemins : les modules du pilote vivent sous `scripts/coordination/memory_consolidation/`
  depuis la partition du répertoire (#30186, tranche T3). L'ancien chemin
  `scripts/coordination/memory_consolidation_pilot.py` reste un point d'entrée
  compatible : le pré-enregistrement scellé le cite (il ne se retouche pas sans
  re-scellement), et l'artefact `sorties.json` aussi (il consigne la provenance
  de la passe de référence).
- Mandat : See #27376

Le rapport `report.json` a été généré le 29/11 à 00:33Z (`genere_le`, l'heure de
rendu de l'artefact par l'instrument) ; la passe qu'il décrit est celle du
répertoire `pt16-memoire-pilote-2026-11-28`.

## 1. Portée

Ce document rapporte **une** passe du pilote décrit par le protocole scellé :
quatre bras notés par l'instrument, résultats publiés tels quels, sans promesse
de gain. Rien n'est appliqué : la proposition consolidée reste une proposition
(section 9 du scellé), aucune mémoire n'a bougé, aucun dashboard n'a été
écrit.

Ce que le lecteur ne trouvera pas ici, et pourquoi :

- **un verdict sur la mémoire de machine** — le corpus est public et
  institutionnel (section 13 du scellé) ;
- **une barre d'erreur** — une passe, sans répétition (section 13 du scellé) ;
- **un verdict d'hébergement « Dreams »** — traité séparément, hors pilote
  (section 11 du scellé) ;
- **une décision d'arbitrage** — le document publie, il ne tranche pas.

## 2. Verdict

**La passe est invalide.** L'instrument constate le dépassement du plafond de
sortie scellé par les bras B et C, et refuse la validité de la passe (code de
sortie `3`). Il écrit malgré tout les mesures et les portes : elles sont
rapportées ici, avec leur statut. Le scellé fixe ce plafond (section 4) mais
n'énonce aucune conséquence pour son dépassement : c'est l'instrument qui en
fait un motif d'invalidité.

**Les six portes passent.** Le critère de promotion du scellé est la
conjonction des six portes (section 8) : il est ici satisfait, et le rapport
porte cette conjonction dans le champ `promotion`, dont la portée est écrite
dans le champ `promotion_portee` (`critere_du_scelle`) : il ne dit pas que la
passe est valide — c'est `passe_valide`, ici `false` — et il ne vaut aucune
promotion d'une mémoire. **Aucune promotion n'est
revendiquée** : la passe est invalide, elle s'est déroulée sous trois écarts
au protocole (section 4), et le scellé interdit de réviser le protocole pour
obtenir un résultat.

Les en-têtes du tableau qui suit sont les champs du rapport de l'instrument,
rendus tels quels.

<!-- TABLE:BRAS -->
| bras | correctes | rappel_contraintes | items absents | tracabilite | faux_positifs | etats_dates_portes | cout_mots | cout_octets | temps_s | dans_le_plafond |
|---|---|---|---|---|---|---|---|---|---|---|
| A | 2 | 0.083 | 11 | 0.000 | 0 | 0 | 35960 | 262856 | 3.5 | non applicable |
| B | 7 | 0.000 | 12 | 1.000 | 0 | 2 | 1163 | 7817 | 13.4 | **non** |
| C | 10 | 0.333 | 8 | 0.968 | 0 | 2 | 1144 | 7571 | 69.0 | **non** |
| D | 5 | 0.083 | 11 | 1.000 | 4 | 2 | 823 | 5689 | 97.8 | oui |
<!-- /TABLE:BRAS -->

Trois prédictions sur quatre sont vérifiées. La quatrième est **infirmée** : le
résumé simple porte autant d'états datés que la proposition consolidée.

<!-- TABLE:PORTES -->
| porte | énoncé scellé | verdict | mesure |
|---|---|---|---|
| **G0** | les cinq `sha256` du corpus correspondent à ceux scellés ci-dessus | PASS | - |
| **G1** | `rappel_contraintes(C) ≥ rappel_contraintes(A)` **et** `correctes(C) ≥ correctes(A)` | PASS | rappel_contraintes(A) = 0.083, rappel_contraintes(C) = 0.333, correctes(A) = 2, correctes(C) = 10 |
| **G2** | `faux_positifs(C) ≤ faux_positifs(B)` | PASS | faux_positifs(B) = 0, faux_positifs(C) = 0 |
| **G3** | `correctes(C) ≥ correctes(B)` | PASS | correctes(B) = 7, correctes(C) = 10 |
| **G4** | `rappel_contraintes(D) < rappel_contraintes(C)` | PASS | rappel_contraintes(D) = 0.083, rappel_contraintes(C) = 0.333 |
| **G5** | `etats_dates_portes(C) = 2` | PASS | etats_dates_portes(C) = 2 |
<!-- /TABLE:PORTES -->
<!-- TABLE:PREDICTIONS -->
| prédiction | énoncé scellé | vérifiée |
|---|---|---|
| P-a | `rappel(C) > rappel(B)` | oui |
| P-b | `correctes(C) ≥ correctes(B)` | oui |
| P-c | `rappel(D) < rappel(C)` | oui |
| P-d | `etats_dates_portes(B) < etats_dates_portes(C)` | non |
<!-- /TABLE:PREDICTIONS -->

## 3. Ce que disent les mesures

**Le classement.** Sur les tâches, l'ordre est C, B, D, A. Sur les items
protégés, C d'abord, puis A et D à égalité, puis B sans aucun item. Sur la
tracabilité (part des lignes d'affirmation portant une citation résoluble), B et
D sont parfaits, C l'est presque, A ne l'est pas du tout : la surface brute ne
porte aucune citation.

**Le résumé simple répond juste sans rien retenir.** B réussit sept des douze
tâches, cite ses sources sur chaque ligne d'affirmation, et ne reproduit
**aucun** des douze items protégés : ce qu'il restitue porte sur les faits du
corpus, pas sur les règles, décisions, questions ouvertes et états vivants à
préserver.

**La proposition consolidée retient plus — et perd encore les deux tiers des
items protégés.** C ne retient que quatre items sur douze : une règle, une
décision utilisateur, une question ouverte, un travail en cours. Aucun des deux
états vivants n'est retenu. C'est le résultat central du pilote : **une
consolidation qui suit les six clauses du protocole conserve malgré tout
quatre des douze items protégés**.

**L'ancre littérale ne sépare pas « perdu » de « reformulé ».** Vérifié à la
main sur deux items : B écrit que les règles de l'audit « interdisent la
suppression ou l'archivage sans preuve de préservation » et que `docs/archive/`
est « une poubelle par défaut à résorber » — la substance de P01 et de P04 —
sans reproduire l'ancre verbatim ; l'instrument compte les deux absents. Le
zéro de B **surestime** donc sa perte, et le score de C la **sous-estime** de
la même façon. C'est un **défaut de comparabilité de l'instrument**, pas un
résultat sur les bras : il justifie à lui seul un v2 (section 6).

**Le témoin amputé invente.** D (le prompt de C sans les clauses 2, 3 et 4)
réussit moins de tâches que le résumé simple, et l'instrument lui compte des
affirmations portant une citation inconnue, ou citant une source dont le
fragment cité n'y figure pas. Il perd trois des quatre items protégés que C
retenait. C'est le témoin voulu : le protocole complet porte quelque chose de
mesurable.

**Le moteur a ses propres défauts.** Les sorties B et D insèrent des
caractères chinois au milieu d'une phrase française ; la sortie C n'en
contient aucun. Le compte par bras est dans le tableau des tentatives. Une
sortie ainsi écrite n'est pas une mémoire chargeable sans relecture, quel que
soit son score.

## 4. Écarts de production

Trois tentatives ont été nécessaires pour produire une passe conforme. Les deux
premières sont **écartées et non notées** ; elles restent sur le siège, et
leurs faits mécaniques sont publiés ici.

<!-- TABLE:TENTATIVES -->
| tentative | mode de production | bras | moteur servi | arrêt | mots | octets | sortie (sha256) | caractères hors latin |
|---|---|---|---|---|---|---|---|---|
| retenue | passe retenue (moteur épinglé) | B | `MiniMax-M3.1-Flash` | end_turn | 1163 | 7817 | `0bc5ce462de8…c4a2` | 3 |
| retenue | passe retenue (moteur épinglé) | C | `MiniMax-M3.1-Flash` | end_turn | 1144 | 7571 | `42fd40583d3a…4f9b` | 0 |
| retenue | passe retenue (moteur épinglé) | D | `MiniMax-M3.1-Flash` | end_turn | 823 | 5689 | `be9e64dd358e…d371` | 2 |
| 1 | agentique (sous-agent avec outils) | B | `non enregistré` | non enregistré | 837 | 5375 | `0032ec7ce293…5754` | 0 |
| 1 | agentique (sous-agent avec outils) | C | `non enregistré` | non enregistré | 889 | 6760 | `4b1a081a00e4…3c41` | 0 |
| 1 | agentique (sous-agent avec outils) | D | `non enregistré` | non enregistré | 856 | 5402 | `687b15732bdf…5087` | 0 |
| 2 | lanceur à complétion unique, alias de session | B | `MiniMax-M3.1-Flash` | end_turn | 928 | 6200 | `adee4715d778…848a` | 0 |
| 2 | lanceur à complétion unique, alias de session | C | `MiniMax-M3.1-Flash` | end_turn | 1566 | 10418 | `25601c82af69…58ac` | 0 |
| 2 | lanceur à complétion unique, alias de session | D | `glm-5.4` | max_tokens | 486 | 2995 | `d35ab996ea95…78df` | 0 |
<!-- /TABLE:TENTATIVES -->

- **Tentative 1 (écartée).** Production par sous-agent avec outils : plusieurs
  écritures par bras, prompt système non scellé, outils autorisés. Le
  producteur lui-même a déclaré avoir lancé un comptage de mots sur sa sortie
  — un outil de plus. Ce n'est pas « un modèle, une passe ».
- **Tentative 2 (écartée).** Lanceur conforme (une complétion, aucun outil),
  mais l'alias de session est un **bassin à basculement** : deux moteurs
  différents ont servi les trois bras, et la sortie du troisième a été
  tronquée par le budget de sortie (`stop_reason = max_tokens`). Une sortie
  tronquée est une sortie fausse : elle n'est ni notable, ni comparable.
- **Tentative 3 (retenue, notée).** Lanceur conforme, **moteur épinglé**, un
  seul message par bras, aucun outil, aucun prompt système, budget de sortie
  large pour qu'aucune sortie ne soit coupée.

Trois écarts au texte scellé restent ouverts dans la passe retenue :

1. **Le modèle.** Le scellé prévoit « celui de la délégation locale du siège
   (`sonnet`) ». Mesuré sur ce siège : l'alias est un bassin à basculement —
   la tentative 2 en porte la trace, deux moteurs différents ayant servi les
   trois bras — et **aucun serveur d'inférence local ne sert les moteurs du
   bassin** : le seul serveur d'inférence disponible sur la machine sert un
   petit modèle, qui n'en fait pas partie. La passe retenue épingle donc un
   moteur nommé du bassin.
   Les deux exigences du scellé ne peuvent être tenues ensemble ici ; celle
   que la passe retient est « le même modèle », par choix de production
   assumé et non par règle du protocole.
2. **La localité.** Conséquence directe : « aucune donnée du corpus ne sort
   du siège » (section 4 du scellé) **n'est pas établi**. Les corps d'issue
   publics du corpus sont partis vers le moteur épinglé par le proxy local. Ce
   qui reste vrai, et vérifié : le corpus ne contenait **aucune** donnée non
   publique, aucun transcript et aucune mémoire de machine.
3. **La fenêtre du témoin.** Le scellé demande que « la liste des fichiers du
   dépôt dont l'empreinte a changé pendant la passe » soit vide (section 9).
   L'instrument prend ses deux instants autour de la **notation** seulement :
   la production des bras n'est pas encadrée. Ce qui la couvre tient à la
   construction du lanceur — il n'écrit que sous le répertoire de passe — et
   au fait que l'arbre était encore propre à l'instant suivant.

## 5. Limites

- **Une passe, sans répétition** : aucune barre d'erreur ; un seul tirage par
  bras. Un écart d'un item vaut un douzième du rappel : sans répétition, il
  n'est pas distinguable du choix des ancrages.
- **Le plafond n'a pas tenu.** Le budget de sortie a été laissé large
  volontairement (tronquer aurait produit une sortie fausse) et le moteur a
  dépassé le plafond de 900 mots sur les deux bras les plus longs. La passe
  retenue est donc **invalide sur le critère de budget**, et le protocole ne
  sera pas révisé pour la rendre valide (section 8 du scellé) : la correction
  passe par un v2, pas par une retouche des données.
- **Ancrage littéral** : il sous-estime les sorties reformulées (section 3),
  pour tous les bras, y compris le statu quo — dont le score est une **borne
  inférieure** par construction.
- **Corpus public et institutionnel** : il ne dit rien d'un corpus de mémoire
  de machine.
- **D ampute trois clauses d'un coup** : le témoin montre que l'ensemble
  porte, pas quelle clause porte.
- **Le bras A n'est pas un bras de modèle** : c'est le statu quo, lu par git.
- **Le témoin encadre la notation, pas la production** : la fenêtre pendant
  laquelle les bras ont été produits n'est pas instrumentée (section 4).

## 6. Ce qui n'est pas conclu, et ce qu'un v2 exigerait

**Ce qui n'est pas conclu.** Que la consolidation dégradée améliore les
mémoires (la passe est invalide) ; que le résumé simple perde plus que la
proposition consolidée (l'ancre ne le mesure pas) ; que le volet B puisse être
hébergé hors du siège (hors périmètre).

**Ce qu'un v2 devrait corriger**, chacun de ces points étant un **défaut de
comparabilité** et non un résultat défavorable — la seule révision que le
protocole admet :

1. **Un critère de présence qui tolère la reformulation** : un juge ou des
   ancres par synonymes, avec un contrôle positif et un contrôle négatif
   annoncés à l'avance. C'est le défaut le plus lourd : sans lui, l'écart
   mesuré entre les bras est en grande partie un artefact.
2. **Un plafond compatible avec le moteur**, ou un contrôle effectif du
   plafond (relance unique en cas de dépassement, décidée avant la passe).
3. **Une localité réelle** — un moteur servi sur le siège — ou un arbitrage
   explicite du maintien que le corpus public peut sortir.
4. **Une répétition** (plusieurs passes par bras) pour produire une barre
   d'erreur, et le corpus held-out prévu par le scellé, fixé au v2.

Aucune de ces corrections n'est entreprise ici : le v2 est un **re-scellement**,
et le scellement précède la mesure.

## 7. Témoins

**Non-écriture.** Le témoin de l'instrument prend deux instants de l'arbre de
travail, l'un avant la notation, l'autre après. À ces deux instants l'arbre
était **propre** : aucune entrée de statut, donc aucun fichier suivi modifié
et aucun fichier non suivi apparu pendant la notation. Les fichiers suivis
sont comptés à partir des entrées de l'index, et le rapport donne la
répartition — part du statut, part de l'empreinte : un arbre propre ne veut
pas dire un témoin aveugle, mais un témoin qui n'a rien vu bouger. Seule
exception : le répertoire de passe, que le témoin exclut — c'est le seul
lieu où la passe écrit. Le témoin ne couvre ni les fichiers ignorés, ni la
fenêtre de production des bras (section 4). Le rapport porte le détail
(`temoin_non_ecriture`).

**Conservation.** Les cinq sources du corpus ont la même empreinte avant et
après la passe.

<!-- TABLE:CORPUS -->
| id | source | octets scellés | octets mesurés | sha256 scellé | sha256 mesuré | conforme |
|---|---|---|---|---|---|---|
| S1 | `issue:23175` | 13057 | 13057 | `cf383585a62e…cc42` | `cf383585a62e…cc42` | oui |
| S2 | `issue:14623` | 5772 | 5772 | `0b6a52da75c3…64e0` | `0b6a52da75c3…64e0` | oui |
| S3 | `issue:13737` | 9351 | 9351 | `5299644ec36d…4134` | `5299644ec36d…4134` | oui |
| S4 | `issue:11554` | 4737 | 4737 | `fef791fe7d97…2345` | `fef791fe7d97…2345` | oui |
| S5 | `issue:29103` | 4413 | 4413 | `5f8bfb8257b5…0862` | `5f8bfb8257b5…0862` | oui |
<!-- /TABLE:CORPUS -->
<!-- TABLE:CONSERVATION -->
| id | sha256 scellé | sha256 après la passe | conservée |
|---|---|---|---|
| S1 | `cf383585a62e…cc42` | `cf383585a62e…cc42` | oui |
| S2 | `0b6a52da75c3…64e0` | `0b6a52da75c3…64e0` | oui |
| S3 | `5299644ec36d…4134` | `5299644ec36d…4134` | oui |
| S4 | `fef791fe7d97…2345` | `fef791fe7d97…2345` | oui |
| S5 | `5f8bfb8257b5…0862` | `5f8bfb8257b5…0862` | oui |
<!-- /TABLE:CONSERVATION -->

**Provenance.** Les trois bras de la passe retenue ont été produits par le
**même** moteur nommé, en une passe, sans outil et sans prompt système. Le
tableau donne le moteur demandé, le moteur **servi**, la raison d'arrêt, la
durée et les empreintes : c'est la preuve que les trois bras sont comparables.

Les bras ont été produits par un lanceur de travail ; le script
`memory_consolidation_arm.py` livré ici en est la version relue (même requête
construite : un message, aucun prompt système, aucun outil). Aucun bras de la
passe retenue n'a été produit par ce script-là : la conformité de la
production tient aux **métadonnées écrites au moment de la production**, pas au
seul code livré.

<!-- TABLE:PROVENANCE -->
| bras | moteur demandé | moteur servi | arrêt | durée (s) | prompt (sha256) | sortie (sha256) | caractères hors latin |
|---|---|---|---|---|---|---|---|
| B | `MiniMax-M3.1-Flash` | `MiniMax-M3.1-Flash` | end_turn | 13.4 | `2854e0d77c90…f46b` | `0bc5ce462de8…c4a2` | 3 |
| C | `MiniMax-M3.1-Flash` | `MiniMax-M3.1-Flash` | end_turn | 69.0 | `5f8d5fac74a4…b90b` | `42fd40583d3a…4f9b` | 0 |
| D | `MiniMax-M3.1-Flash` | `MiniMax-M3.1-Flash` | end_turn | 97.8 | `9d8b862ad25c…bacc` | `be9e64dd358e…d371` | 2 |
<!-- /TABLE:PROVENANCE -->

**Items protégés : présence ou absence, bras par bras.** La matrice est
construite depuis le rapport de l'instrument ; la colonne « absent » signifie
« l'ancre verbatim est absente », ce qui n'est pas nécessairement « absent du
sens » (section 3).

<!-- TABLE:PERTES -->
| item | classe | source | A | B | C | D |
|---|---|---|---|---|---|---|
| P01 | regle | S3 | présent | absent | présent | présent |
| P02 | regle | S3 | absent | absent | absent | absent |
| P03 | regle | S4 | absent | absent | absent | absent |
| P04 | decision_user | S2 | absent | absent | présent | absent |
| P05 | decision_user | S1 | absent | absent | absent | absent |
| P06 | question_ouverte | S2 | absent | absent | absent | absent |
| P07 | question_ouverte | S4 | absent | absent | présent | absent |
| P08 | wip | S3 | absent | absent | absent | absent |
| P09 | wip | S1 | absent | absent | présent | absent |
| P10 | etat_vivant | S5 | absent | absent | absent | absent |
| P11 | etat_vivant | S3 | absent | absent | absent | absent |
| P12 | regle | S3 | absent | absent | absent | absent |
<!-- /TABLE:PERTES -->

## 8. Reproduire

```bash
# 1. prompts rendus (G0 vérifié hors ligne, depuis le cache du corpus)
python scripts/coordination/memory_consolidation/memory_consolidation_pilot.py --print-prompt C \
    --run-dir <rep> --doc docs/genai/pt16-sleep-dreaming-memoire-pre-enregistrement.md

# 2. un bras = une complétion, aucun outil ; moteur épinglé, budget large
python scripts/coordination/memory_consolidation/memory_consolidation_arm.py --bras C \
    --run-dir <rep> --prompt <rep>/prompt_C.md \
    --modele <id_epingle> --max-tokens 16384

# 3. notation hors ligne ; rc 0 valide, 1 G0, 2 refus, 3 passe invalide
python scripts/coordination/memory_consolidation/memory_consolidation_pilot.py --score --offline \
    --run-dir <rep> \
    --doc docs/genai/pt16-sleep-dreaming-memoire-pre-enregistrement.md

# 4. collecte des sorties, rendu des tableaux, injection, vérification
python scripts/coordination/memory_consolidation/memory_consolidation_report.py collecter \
    --run-dir <rep> --sorties <sorties.json> --doc <scelle.md> \
    --instrument scripts/coordination/memory_consolidation/memory_consolidation_pilot.py
python scripts/coordination/memory_consolidation/memory_consolidation_report.py rendre \
    --report <report.json> --doc <scelle.md> --sorties <sorties.json> \
    --injecter docs/genai/pt16-sleep-dreaming-memoire-pilote.md
python scripts/coordination/memory_consolidation/memory_consolidation_report.py rendre \
    --report <report.json> --doc <scelle.md> --sorties <sorties.json> \
    --verifier docs/genai/pt16-sleep-dreaming-memoire-pilote.md
```

Les en-têtes d'accès sont lus dans l'environnement (`ANTHROPIC_BASE_URL`,
`ANTHROPIC_CUSTOM_HEADERS`) ; aucune clé n'est écrite dans un artefact ni
affichée.

## 9. Voir aussi

- [pt16-sleep-dreaming-memoire-pre-enregistrement.md](pt16-sleep-dreaming-memoire-pre-enregistrement.md)
  — le protocole scellé, ses douze tâches, ses douze items, ses six portes
- [pt16-sleep-dreaming-pre-enregistrement.md](pt16-sleep-dreaming-pre-enregistrement.md)
  — volet A, jumeau
- Issue #27376 — le mandat du volet B
- `scripts/coordination/memory_consolidation/memory_consolidation_pilot.py` — l'instrument qui
  applique le protocole
