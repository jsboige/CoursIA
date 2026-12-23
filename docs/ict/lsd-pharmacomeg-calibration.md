# LSD et complexité MEG — rapport d'étalonnage avant exécution

Ce rapport accompagne le [pré-enregistrement](lsd-pharmacomeg-pre-enregistrement.md) de la première lecture sur données réelles de la sous-série « papier LSD » ([#20463](https://github.com/jsboige/CoursIA/issues/20463)). Il répond à une question préalable : **les instruments du protocole mesurent-ils ce qu'ils annoncent, quand la réponse est connue d'avance ?** Aucune donnée LSD n'intervient ici. Tout se rejoue sur des signaux synthétiques.

Le carnet [ICT-36j](../../MyIA.AI.Notebooks/IIT/ICT-Series/lentilles/ICT-36j-FLens-CalibrationMEG-Python.ipynb) montre ces mesures pas à pas. Le présent rapport en garde les chiffres et ce qu'ils changent au protocole.

## 1. Ce qui est livré

| Pièce | Rôle |
|---|---|
| [`ict/lsd_pharmacomeg.py`](../../MyIA.AI.Notebooks/IIT/ICT-Series/ict/lsd_pharmacomeg.py) | Le prétraitement, les mesures (HFD, LZC, spectre) et les routes de décision P1, P2 et P7 |
| [`ict/lsd_pharmacomeg_repetition.py`](../../MyIA.AI.Notebooks/IIT/ICT-Series/ict/lsd_pharmacomeg_repetition.py) | Quinze sujets synthétiques, six mondes à cause connue, le protocole joué en entier |
| [`ict/results/lsd_pharmacomeg_calibration.json`](../../MyIA.AI.Notebooks/IIT/ICT-Series/ict/results/lsd_pharmacomeg_calibration.json) | Le pont g(χ) sur ses 51 exposants, les diagnostics et les versions des bibliothèques |
| [`ict/results/lsd_pharmacomeg_repetition.json`](../../MyIA.AI.Notebooks/IIT/ICT-Series/ict/results/lsd_pharmacomeg_repetition.json) | Chaque répétition, avec les verdicts et les mesures qui les fondent |

## 2. Le pont entre la pente du spectre et la dimension

Pour chaque exposant χ de 0,5 à 3,0 par pas de 0,05, vingt bruits gaussiens en `1/f^χ` sont tirés à 1200 Hz sur 420 s, puis passés par les filtres, le découpage et la mesure du protocole. Le pont g(χ) est la médiane de HFD.

| χ | g(χ) = HFD médiane | étendue des 20 tirages | χ estimé, médiane [min ; max] | R² médian | faux pic alpha | faux pic bêta |
|---:|---:|---:|---|---:|---:|---:|
| 0,50 | 1,593 | 0,0051 | 0,49 [0,47 ; 0,51] | 0,981 | 40 % | 75 % |
| 0,75 | 1,552 | 0,0066 | 0,74 [0,72 ; 0,77] | 0,991 | 35 % | 70 % |
| 1,00 | 1,506 | 0,0062 | 1,00 [0,98 ; 1,01] | 0,995 | 60 % | 60 % |
| 1,25 | 1,456 | 0,0043 | 1,24 [1,22 ; 1,27] | 0,997 | 35 % | 70 % |
| 1,50 | 1,403 | 0,0049 | 1,50 [1,46 ; 1,52] | 0,998 | 25 % | 60 % |
| 1,75 | 1,345 | 0,0040 | 1,75 [1,73 ; 1,77] | 0,998 | 45 % | 55 % |
| 2,00 | 1,286 | 0,0041 | 2,01 [1,98 ; 2,02] | 0,999 | 5 % | 65 % |
| 2,25 | 1,224 | 0,0043 | 2,26 [2,22 ; 2,28] | 0,999 | 45 % | 60 % |
| 2,50 | 1,165 | 0,0030 | 2,51 [2,48 ; 2,53] | 0,999 | 10 % | 65 % |
| 2,75 | 1,112 | 0,0036 | 2,76 [2,73 ; 2,79] | 0,999 | 15 % | 50 % |
| 3,00 | 1,069 | 0,0041 | 3,02 [3,00 ; 3,04] | 0,999 | 20 % | 55 % |

- **Le pont est monotone** : HFD baisse à chacune de ses 51 valeurs. À une dimension correspond une seule pente.
- **Il est précis** : entre les vingt tirages d'un même exposant, HFD varie au plus de 0,008. Un aplatissement de 0,15, de 1,20 à 1,05, la fait monter de 0,031.
- **Il s'écarte de la formule `(5 − χ)/2`**, de −0,49 pour χ = 1 à +0,07 pour χ = 3, surtout parce que le filtre passe-bande retire les fréquences rapides. Le décalage dépend de la pente. Pour un fond qui passe de 1,20 à 1,05, la formule prédirait une hausse de 0,075, plus de deux fois trop forte.

## 3. La paramétrisation du spectre

La pente est lue sans biais notable : l'écart entre la médiane estimée et l'exposant vrai ne dépasse pas 0,022, et le pire tirage isolé s'écarte de 0,048. Le R² médian dépasse 0,98 partout.

Les pics sont moins sûrs. Sur ces bruits, qui ne contiennent **aucun** rythme, un pic est trouvé dans la bande alpha dans 33 % des cas en moyenne et dans la bande bêta dans 60 %. La colonne « faux pic alpha » du tableau montre que ce taux varie beaucoup d'un exposant à l'autre, vingt tirages ne suffisant pas à le fixer. La hauteur du pic sépare en revanche les deux situations : dans l'essai du carnet, au plus 0,12 sans rythme et au moins 0,65 avec un rythme alpha ordinaire, en log₁₀.

## 4. Deux mesures contrôlées contre `antropy`

- **HFD.** Notre écriture par époque et celle d'`antropy` 0.2.3 concordent à 3 × 10⁻⁵ près sur 240 dimensions. Les versions antérieures à 0.2.1 oublient le dernier accroissement de chaque sous-série, ce qui surestime HFD d'environ 0,0026 pour Kmax = 18. Un test garde la version corrigée.
- **LZC.** L'algorithme d'`antropy` a un coût quadratique : 21 s pour une session de 504 000 points et un seul capteur. Un automate des suffixes rend le même compte de phrases en 0,02 s. Les deux comptes sont identiques sur les 32 764 suites binaires de longueur 2 à 14, et sur les signaux longs du carnet.

## 5. Ce que le pont ne voit pas

Le pont décrit un fond en loi de puissance pure. Un enregistrement réel contient aussi des rythmes et un plancher de bruit du capteur. Mesure sur un même fond d'exposant 1,2 :

| Signal | Exposant estimé | HFD mesurée | HFD prédite par le pont | Écart |
|---|---:|---:|---:|---:|
| fond seul | 1,21 | 1,466 | 1,464 | +0,003 |
| fond et rythmes | 1,23 | 1,412 | 1,461 | −0,049 |
| fond et plancher (60 Hz) | 0,91 | 1,564 | 1,524 | +0,040 |
| les trois | 0,94 | 1,527 | 1,518 | +0,009 |

Les deux erreurs dépassent l'effet cherché, et leur compensation dans la dernière ligne est accidentelle. Une molécule qui affaiblit les rythmes fait monter HFD sans toucher à la pente estimée : le protocole scellé y voit un excès.

## 6. La répétition générale

Quinze sujets synthétiques ont chacun leur exposant, leurs rythmes, leur plancher et leur intermittence. Une session placebo et une session drogue de sept minutes sont tirées pour chacun, dans six mondes où l'on sait ce que la drogue change. Chaque monde est joué avec et sans plancher de capteur, sur huit graines.

« v1 » est la branche ouverte par le protocole scellé (P1 et P2), « v2 » celle de l'[amendement](lsd-pharmacomeg-pre-enregistrement.md#6bis-amendement-du-2026-12-22-avant-exécution) (P7). La branche attendue est en gras.

| Effet simulé | Plancher | v1 | v2 | Hausse médiane de HFD | Parts : pics / fond / non spectrale |
|---|---|---|---|---:|---|
| aucun | 60 Hz | **non conclusif 6** · puissance 2 | **non conclusif 8** | 0,0000 | — |
| aucun | aucun | **non conclusif 7** · puissance 1 | **non conclusif 8** | 0,0000 | — |
| rythmes affaiblis | 60 Hz | dynamique propre 5 · non conclusif 3 | **puissance 8** | +0,0180 | 0,91 / 0,12 / 0,01 |
| rythmes affaiblis | aucun | non conclusif 5 · dynamique propre 3 | **puissance 8** | +0,0242 | 1,01 / 0,06 / −0,01 |
| fond aplati | 60 Hz | non conclusif 8 | **apériodique 8** | +0,0049 | −0,22 / 1,54 / −0,22 |
| fond aplati | aucun | **apériodique 8** | **apériodique 8** | +0,0332 | 0,00 / 1,06 / −0,02 |
| rythmes et fond | 60 Hz | apériodique 6 · dynamique propre 1 · non conclusif 1 | puissance 8 | +0,0228 | 0,70 / 0,43 / −0,04 |
| rythmes et fond | aucun | dynamique propre 8 | apériodique 7 · **mixte 1** | +0,0551 | 0,43 / 0,64 / −0,01 |
| intermittence | 60 Hz | non conclusif 6 · apériodique 2 | **dynamique propre 5** · non conclusif 3 | +0,0018 | 0,08 / 0,00 / 0,87 |
| intermittence | aucun | non conclusif 7 · **dynamique propre 1** | **dynamique propre 7** · non conclusif 1 | +0,0158 | 0,02 / −0,01 / 0,77 |
| les trois | 60 Hz | apériodique 5 · dynamique propre 2 · non conclusif 1 | puissance 7 · **mixte 1** | +0,0252 | 0,61 / 0,39 / 0,05 |
| les trois | aucun | dynamique propre 8 | **mixte 6** · apériodique 2 | +0,0717 | 0,33 / 0,49 / 0,17 |

**Ce que v1 en fait.** Quand seuls les rythmes s'affaiblissent, le protocole scellé ne le dit jamais. Il conclut huit fois sur seize à une « dynamique propre » qui n'existe pas, et reste non conclusif les huit autres fois. Quand les rythmes et le fond changent ensemble, sans plancher, il conclut à une dynamique propre dans les huit répétitions. P1 rend `SURVIT` à chaque fois que les rythmes changent : c'est le biais annoncé au §6 du scellé, limite 8. P2 fait le reste, puisque le pont ignore les rythmes. Enfin, v1 nomme la puissance dans trois répétitions sur seize sans aucun effet, parce que sa première branche n'exige pas de hausse.

**Ce que v2 en fait.** Dans les trois mondes à cause unique, elle nomme la bonne cause 44 fois sur 48. Les quatre autres répétitions restent non conclusives, toutes dans le monde de l'intermittence, et aucune ne nomme une mauvaise cause. Sans effet, elle reste fermée seize fois sur seize.

**Ce que v2 ne sait pas faire.** Quand deux causes agissent ensemble, la règle « au moins la moitié de la hausse » nomme la plus forte, et rarement un mélange. La plus forte dépend elle-même du plancher : le même changement des rythmes et du fond est lu « puissance » avec plancher et « apériodique » sans plancher. Une petite part non spectrale disparaît alors derrière les deux autres. Les trois parts accompagnent donc toujours le verdict, et c'est elles qu'il faut lire en premier.

Pour l'effet « aucun », les parts ne sont pas données : ce sont des fractions d'une hausse nulle.

## 7. Ce qui n'est pas mesuré

- **La faisabilité sur données réelles** (`TGB_PLA` moins `240107_6`, 14 enregistrements). Harvard Dataverse était indisponible le 2026-12-22. La porte G1 n'est donc pas encore franchie, et cette mesure précédera toute statistique LSD.
- **P0b, P3, P4, P5 et P6**, qui portent sur des cartes de 271 capteurs ou sur le décodage. La répétition n'en simule que quatre.
- **L'origine d'une part non spectrale.** Une activité musculaire par bouffées et une dynamique cérébrale plus riche se ressemblent sur ce critère.

## 8. Refaire les mesures

Depuis `MyIA.AI.Notebooks/IIT/ICT-Series`, avec l'extra `meg` de `pyproject.toml` :

```bash
python -m ict.lsd_pharmacomeg              # pont et diagnostics
python -m ict.lsd_pharmacomeg_repetition   # répétition générale, environ une heure sur dix cœurs
python -m pytest ict/tests/test_lsd_pharmacomeg.py ict/tests/test_lsd_pharmacomeg_repetition.py
```

Versions employées : numpy 2.5.5, scipy 1.18.1, mne 1.10.2, antropy 0.2.3, fooof 1.1.1, numba 0.68.1. Chaque exposant et chaque sujet a son propre générateur de nombres aléatoires : un point isolé se recalcule seul et redonne la valeur publiée.
