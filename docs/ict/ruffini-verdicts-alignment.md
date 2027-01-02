# Alignement des verdicts — distillation Ruffini (issue #30657)

Registre de lecture, écrit le 2026-01-02 (lane `myia-po-2024:CoursIA-2`). Il ne porte
aucun verdict nouveau : il aligne, en un seul endroit, les verdicts tels qu'ils sont
scellés dans les pré-enregistrements et portés par les carnets. Aucun carnet ni aucun
pré-enregistrement n'est modifié par ce document.

Source primaire : Giulio Ruffini, *Information, complexity, brains and reality
(Kolmogorov Manifesto)*, Starlab Technical Note TN00054, 9 avril 2007,
[arXiv:0704.1147](https://arxiv.org/abs/0704.1147). Copie archivée au gisement
partagé : `G:\Mon Drive\MyIA\IA\Bibliographie IA\InformationTheory\2007 - Ruffini -
Information, complexity, brains and reality (Kolmogorov Manifesto) (arXiv 0704.1147,
Starlab TN00054).pdf` (612 174 octets, SHA-256
`ff47303e5ba445b116f74832b3f28d82f85b0542f6a34fed9dcd8c12d4552e72`).

## Tableau des verdicts

| Claim | Carnet porteur | Verdict porté | Provenance du verdict |
| --- | --- | --- | --- |
| C1 — problème de Tait | [`Compression-10`](../../MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression/Compression-10-Tait-PlusCourtProgramme-Python.ipynb) | **confirmé sur 3 critères, 1 amendé** : régénération au chiffre près, neuf coefficients petits entiers, point de bascule $N^*$ (bande 3,9 à 30,7 selon la convention de coût) — confirmés ; invariance de la longueur sous $\tau \mapsto a\tau + b$ — **amendée** (la forme est invariante, le coût des paramètres ne l'est pas) | Table des quatre critères, section 6 du carnet |
| C2 — flèche du temps relue en compression | [`ICT-14c`](../../MyIA.AI.Notebooks/IIT/ICT-Series/ICT-14c-FlecheCompression-MDL-Python.ipynb) | **partiellement réfutée** : H1, H1′ et H2 réfutées ; H3 confirmée | Table de verdict §6 du pré-enregistrement [`ruffini-c2-fleche-du-temps-compression-pre-enregistrement.md`](ruffini-c2-fleche-du-temps-compression-pre-enregistrement.md), scellée avant le carnet |
| C3 — douleur et complexité non capturée | [`ICT-10c`](../../MyIA.AI.Notebooks/IIT/ICT-Series/ICT-10c-DouleurComplexiteNonCapturee-Python.ipynb) | **non concluant** : instrument déclaré non informatif (contrôles tombés), aucune des trois prédictions adjudiquée | Table des verdicts du pré-enregistrement [`ruffini-c3-douleur-complexite-non-capturee-pre-enregistrement.md`](ruffini-c3-douleur-complexite-non-capturee-pre-enregistrement.md) |
| C4 — le modèle le plus simple | [`ICT-12b`](../../MyIA.AI.Notebooks/IIT/ICT-Series/ICT-12b-ModeleLePlusSimple-MDL-Python.ipynb) | **partiellement confirmée** : P1/P2/P3/P5 tenues, P4 non tenue | Table de verdict du pré-enregistrement [`ruffini-c4-modele-le-plus-simple-pre-enregistrement.md`](ruffini-c4-modele-le-plus-simple-pre-enregistrement.md), scellé avant le carnet |
| C5 — algorithme génétique sur la règle 110 (option) | [`Complexity-08g`](../../MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-08g-Regle110AG-Compression-Python.ipynb) | **non concluant** : contrôle nul au-dessus du seuil scellé (0,6238 pour 0,60) | Table de verdict du pré-enregistrement [`ruffini-c5-regle-110-ag-compression-pre-enregistrement.md`](ruffini-c5-regle-110-ag-compression-pre-enregistrement.md) |

## Pourquoi « partiellement » n'est pas un écart au critère 1

Le critère 1 de l'issue demande un verdict parmi *confirmé*, *réfuté*, *non concluant*.
Les pré-enregistrements C2 et C4 définissent eux-mêmes, **avant la mesure**, les issues
*partiellement réfutée* et *partiellement confirmée* comme les combinaisons intermédiaires
de leurs tables de verdict (C2 §6 : trois réfutées + H3 confirmée → *partiellement
réfutée* ; C4 : prédiction directionnelle tenue, une prédiction secondaire non tenue →
*partiellement confirmée*). Aligner ces verdicts sur un seul des trois termes
aplatirait la mesure scellée ; ils sont donc reproduits ici tels quels, avec leur
provenance.

## Hors claims C1–C5 : le volet humour (R6)

[`ICT-35h`](../../MyIA.AI.Notebooks/IIT/ICT-Series/ICT-35h-HumorSubjectiveCompression-Python.ipynb)
mesure l'humour comme gain de régularité partagée avec un modèle de langue comme
compresseur subjectif. Son verdict est **borné par construction** :
`SUPPORTED_FOR_THIS_OBSERVER` sur 30 paires (médianes +11,428 et +9,707 bits, p corrigés
Holm 0,000200) — ce n'est ni une confirmation ni une réfutation de la thèse générale
de Ruffini, et le carnet le dit. Il est rapporté ici pour compléter la lecture R1–R10
sans le confondre avec les claims C1–C5.

## État des critères d'acceptation de l'issue

1. **Verdicts** : chacun des claims C1–C4 (et C5) porte une mesure, des seuils annoncés
   avant exécution et un verdict d'après sa table scellée — tableau ci-dessus.
2. **Exécution** : les carnets sont livrés exécutés de bout en bout avec sorties
   commitées (vérifié à la livraison de chaque tranche).
3. **Aucun organe réimplémenté** : les mesures consomment `ict.mdl`, `ict.compression`,
   `ict.wolfram_step`, `ict.valence`, `ict.free_energy` et les
   conventions de coût de `Compression-06`.
4. **Table R1–R10** : reprise dans le README de la série d'accueil
   ([`ICT-Series/README.md`](../../MyIA.AI.Notebooks/IIT/ICT-Series/README.md),
   section « Ruffini (2007) — les résonances, état mesuré »), avec l'état mesuré à la
   place de l'état supposé de l'issue. Ce registre en est le complément verdict par
   verdict ; l'indexation de ce fichier dans `docs/ict/README.md` reste à faire quand
   ce fichier ne sera plus touché par une PR ouverte.
5. **Source archivée citée** : en tête de ce registre et dans chaque carnet porteur.
