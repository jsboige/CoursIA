# Protocole scellé — Volet A : le mécanisme du paradigme Sleep exécuté à échelle jouet (PT-16)

> **Statut.** Scellage v1, **commité avant l'écriture de l'instrument qui l'exécute** (recette scellée du dépôt ; précédents : `pt16-sleep-dreaming-pre-enregistrement.md` et `pt16-sleep-dreaming-memoire-pre-enregistrement.md`). Ce document ne rapporte aucun résultat. Le budget et les hyperparamètres sont figés à la section 6 ; seule la **règle de calibrage** de la section 6.3 peut les déplacer, sur une graine pilote **disjointe** (1000), selon une grille et une porte écrites ici. Aucun réglage après lecture d'une graine d'étude.
>
> **Correction v1.1 (2026-12-08, avant toute exécution, aucune mesure lue).** En écrivant l'instrument, deux portes de la section 8 se sont révélées mal posées : G2 exigeait du témoin à correspondance permutée qu'il reste dans la bande du hasard, alors que sa précision attendue sous la vraie clé est **inférieure** au hasard ; G1 posait un plancher de 0,90 par graine et par veille, qui aurait rendu probable la perte de graines d'étude par simple fluctuation binomiale. Les deux sont réécrites, avec leur motif, dans la note qui suit les portes. Le reste du document est inchangé.
>
> **Correction v1.2 (2026-12-08, avant toute exécution, aucune mesure lue).** Deux points, l'un de rédaction, l'un de conception. (a) La section 7 décrivait le point `St` du bras `reinitialisation` comme identique à `Wt`, ce que contredisent la définition du bras (section 5 : remise à zéro à chaque point de sommeil) et l'hypothèse H2, qui prend ce bras pour plancher : `St` est désormais l'état **après l'opération du point de sommeil**. (b) Le branchement de rang faible est placé **à l'entrée de chaque bloc, avant son attention**, et non sur le bloc FFN. Motif, par analyse et **non par mesure** : avec deux couches, un branchement ajouté après l'attention d'un bloc n'est lu que par l'attention gelée du bloc suivant ; si le circuit gelé lit la valeur de l'entité dès la première attention, aucun niveau rapide ni lent ne peut écrire là où elle est lue. À l'entrée du bloc, le branchement est lu par l'attention du bloc lui-même. Ce motif n'est pas vérifié : la porte de veille du calibrage (section 6.3) en reste le témoin. Aucune porte, aucun seuil, aucune hypothèse ne changent.
>
> **Correction v1.3 (2026-12-22, après le calibrage nul de la v1.2, avant toute graine d'étude).** Le calibrage de la v1.2 a échoué à sa première porte et rendu le pilote non interprétable (`pt16-sleep-poids-resultats.md`). Cette version change ce qu'il fallait changer pour qu'il puisse conclure, et rien d'autre. Elle n'est **pas** écrite à l'aveugle : tous les réglages ci-dessous ont été choisis par exploration sur la graine pilote 1000, et l'encadré « Ce qui a été vu avant de sceller la v1.3 » (section 6.3) dit exactement quoi. Aucune graine d'étude n'a été jouée. Changements :
>
> 1. **Pré-entraînement plus long et plus varié** (sections 4 et 6.3) : 18 432 énoncés d'apprentissage pour la tâche 0 au lieu de 2 304, un palier unique de 24 000 pas à `lr = 1e-3`, lot de 128.
> 2. **Exercice d'identité** ajouté au pré-entraînement (section 4). C'est un changement de portée, pas un réglage : la base a désormais vu tous les jetons des tâches 1 à 3, sans jamais voir une seule de leurs correspondances. Sans lui, la sortie liée à l'embedding rend les jetons jamais vus presque identiques, et aucun adaptateur ne peut les distinguer.
> 3. **Veille** (sections 4, 6.1 et 6.3) : 9 216 énoncés d'apprentissage par tâche au lieu de 192, lot de 64, grille de 800 à 3 200 pas. **Sommeil** : lot de 64, grille inchangée.
> 4. **Porte G0** (section 8) : même bande, même mesure, mais appliquée à la **moyenne** des tâches 1 à 3 de chaque graine et non plus à chaque tâche. La note de la section 8 en donne le motif chiffré.
> 5. **Porte G2 (ii)** (section 8) : la notation avec la vraie clé se lit à l'issue de chaque veille, et non plus à la fin de la séquence, où elle confondait l'apprentissage d'une autre clé et l'oubli. Le plafond de 0,20 s'applique à la moyenne des cinq graines, avec un plafond de 0,25 par graine. Motif dans la note de la section 8.
> 6. **Bras `replay`** (section 5) : le texte précise que le mélange porte sur les tâches de la séquence déjà vues, tâche 0 exclue. C'est ce que l'instrument fait depuis la v1.2 ; aucun verdict n'y est attaché.
>
> Les portes G1 et G2 (i), les hypothèses H1 à H8, leurs seuils, les onze bras, les graines et les tailles de validation et de test ne changent pas.
>
> **Objet formel.** À une échelle qui tourne sur un CPU, un petit modèle de langage entraîné par ce pilote apprend trois tâches de classification **séquentiellement**. Une consolidation de type « sommeil » — expansion de capacité par un expert de rang faible, puis transfert de la mémoire rapide par distillation sur-politique et imitation — limite-t-elle l'oubli des tâches anciennes, **à budget de pas de gradient égal**, mieux qu'un entraînement séquentiel sans sommeil ?
>
> **Portée.** Issue #27376, volet A. Ce protocole est un **second** document, distinct du pré-enregistrement scellé v1 ([PR #27379](https://github.com/jsboige/CoursIA/pull/27379), `pt16-sleep-dreaming-pre-enregistrement.md`), qui porte l'expérience Qwen3-1.7B-Base × SAE et **déclare lui-même** rester à capacité fixe, sans distillation ascendante et sans RL. Le présent document couvre exactement ce que le v1 laisse hors de son périmètre : le mécanisme du papier exécuté de bout en bout. Il ne le modifie pas et ne le remplace pas.

---

## 1. Objet formel, en une phrase mesurable

Sur trois tâches de QCM à monde fermé présentées dans un ordre fixe, on compare, graines appariées et **même nombre de pas de gradient**, la précision finale moyenne sur les trois tâches entre un modèle qui n'a que des phases de veille et un modèle qui insère après chaque tâche une phase de sommeil qui transfère sa mémoire rapide dans un expert lent nouveau.

Le papier ne prédit pas seulement « le sommeil aide » : il attache cette aide à des composantes précises (expansion, distillation sur-politique, terme d'imitation, élagage de la mémoire rapide). Chaque composante reçoit donc son bras d'ablation et son témoin, et le verdict est rendu **composante par composante**, pas seulement sur le total.

## 2. Ce que le papier prescrit, ce que ce pilote en retient

Lecture firsthand de la copie archivée (26 pages, `G:\Mon Drive\MyIA\IA\Bibliographie IA\MachineLearning\Transformers and Large Language Models\2026 - Behrouz et al - Language Models Need Sleep - 2606.03979.pdf`, Behrouz, Hashemi, Javanmard, Mirrokni, arXiv:2606.03979v2).

| Composante du papier | Réalisation ici | Écart nommé |
|---|---|---|
| Chaîne de mémoires à fréquences distinctes (§2.2, §3.2) | trois niveaux : base gelée (fréquence nulle), experts lents (mis à jour au sommeil seulement), adaptateurs rapides (mis à jour à chaque pas) | deux niveaux de mise à jour au lieu de la chaîne complète ; pas de planificateur aux multiples de `C(ℓ)` |
| Expansion par expert de rang faible `{A, B}` (§3.2) | un expert de rang 16 par sommeil, pré-alloué et **masqué** avant activation (la « Note on the Implementation » du papier) | le papier ajoute 5 blocs MLP de dimension 64 ; ici un branchement de rang faible à l'entrée de chaque couche |
| Ordre compute–consolidate–update (§3.3) | enseignant = état avant mise à jour et avant expansion ; étudiant = mêmes poids de base, adaptateurs rapides **réinitialisés**, expert neuf ; puis activation de l'expert et remise à zéro des adaptateurs | la mise à jour de poids de base de l'émetteur est nulle (fréquence 1 pas, déjà appliquée) : l'émetteur est la mémoire rapide elle-même, et ce sont ses adaptateurs qui sont élagués |
| Knowledge Seeding = GKD sur-politique + imitation (§3.3) | les deux termes sont implémentés, `λ = 0,5`, `α = 0,5` ; réponses d'un jeton, donc **espérances calculées en forme fermée** sur l'alphabet des 4 lettres (aucune variance d'échantillonnage) | l'échantillonnage étudiant du papier est remplacé par son espérance exacte ; c'est le même objectif, pas un autre |
| Récompense `r = γ·r_sem + (1−γ)·r_abs`, Levenshtein avec seuil `z0` (Eq. 3–4) | `r = 1` si la lettre de l'étudiant est celle que l'enseignant a échantillonnée, `0` sinon | réponse d'un jeton : `r_abs = r_sem`, donc **γ est inerte** ; aucun modèle de récompense sémantique appris |
| Dreaming (§3.4) : `m` rêves, score d'importance par norme de gradient, Top-k + b, SFT isolé, récompense 1 si la mesure s'améliore, ReSTEM | `m = 16`, Top-k = 8 + 4 aléatoires, 5 pas isolés par rêve, sonde de validation, 20 pas de ReSTEM ; le SFT final porte sur l'**expert consolidé** de ce sommeil | pas de routeur MoE, donc pas de « choix d'un expert aléatoire » pour la nouveauté ; le papier ne dit pas quels paramètres reçoivent le SFT final de ReSTEM — le choix est écrit ici |
| Échelle (§4, annexe B) | base de ~10^5 paramètres entraînée par le pilote | aucun pré-entraînement à grande échelle : la base n'a aucune connaissance du monde |

## 3. Sujet : un modèle jouet à trois niveaux de mémoire

Transformer décodeur, `d_model = 64`, 2 couches, 4 têtes, FFN 128, LayerNorm pré-norme, masque causal, positions apprises (48 max), sortie liée à l'embedding. Vocabulaire 200 jetons : 4 spéciaux, 4 lettres (`A`–`D`), 32 jetons de valeur (4 tâches × 8), 120 jetons d'entité (48 pour le pré-entraînement, 24 par tâche pour les tâches 1 à 3), 40 jetons de mots de gabarit. Le compte exact de paramètres est **mesuré et publié par l'instrument**, pas recopié ici.

| Niveau | Support | Fréquence de mise à jour | Rôle |
|---|---|---|---|
| base | poids du Transformer | nulle après le pré-entraînement (gelée) | la compétence de format : lire une question, lire quatre options, répondre par une lettre |
| lent | 3 experts de rang 16, un par sommeil, pré-alloués et masqués | au sommeil seulement | la connaissance des tâches consolidée |
| rapide | adaptateurs de rang 16 à l'entrée des deux blocs | à chaque pas de veille | la mémoire fragile de la tâche courante |

Un expert (lent ou rapide) est un branchement parallèle `h ↦ h + B·A·LN(h)`, appliqué à l'entrée de chaque bloc avant son attention, initialisé `B = 0` (fonction nulle à l'activation). Masquer un expert lent non encore activé revient à ne pas l'exécuter ; il ne reçoit aucun gradient avant son sommeil.

## 4. Tâches, gabarits et découpes

**Tâche 0 (pré-entraînement).** 48 entités, 8 valeurs, correspondances aléatoires ; 6 gabarits de question ; elle sert à installer la compétence de format dans la base, puis la base est gelée. Sa rétention se mesure ensuite sous l'effet des niveaux lents et rapides.

**Exercice d'identité (pré-entraînement, v1.3).** Mêmes gabarits et même QCM, mais le jeton placé au rang de l'entité figure lui-même parmi les quatre options, et c'est la bonne réponse. Les 120 entités s'exercent entre elles, les 32 valeurs entre elles : l'exercice montre à la base tous les jetons des tâches 1 à 3 et **n'associe jamais une entité à une valeur**. Il apprend à distinguer les jetons, pas à répondre aux tâches ; la porte G0 vérifie qu'à la fin du pré-entraînement la base répond encore au hasard sur les tâches 1 à 3. Ses énoncés sont mélangés à ceux de la tâche 0 dans les mêmes lots. Sa précision de validation est publiée pour chaque base, sans seuil.

**Tâches 1 à 3.** 24 entités et 8 valeurs par tâche, disjointes entre tâches et de la tâche 0 ; correspondance entité → valeur tirée uniformément (3 entités par valeur) ; la valeur n'est jamais déductible de l'énoncé, seulement apprise.

**Gabarits.** Six gabarits français de question, tous vus au pré-entraînement. Quatre servent à l'apprentissage des tâches, deux sont **tenus à part** et ne sont jamais utilisés pendant les veilles ni les sommeils d'une tâche : ils portent la mesure hors distribution (même connaissance, autre forme de surface).

**QCM.** La bonne valeur et trois distracteurs distincts tirés des sept autres valeurs de la tâche, ordre des quatre options uniforme. Chaque exemple est identifié par le triplet (gabarit, entité, options ordonnées) ; les quatre découpes — apprentissage, validation, test en distribution, test hors distribution — sont tirées **sans triplet commun** (tirage graine, déduplication puis re-tirage). La chance vaut 0,25 sur chaque découpe par construction, et la lettre correcte est uniforme.

**Tailles (v1.3).** Tâches 1 à 3, par tâche : 9 216 exemples d'apprentissage (96 par couple gabarit-entité), 96 de validation, 96 de test en distribution, 96 de test hors distribution. Tâche 0 : 18 432 d'apprentissage (64 par couple), 288 de validation, 288 de test. Exercice d'identité : 5 760 énoncés d'entités et 1 536 de valeurs (8 par couple gabarit-jeton), plus 720 et 192 de validation. Les découpes de validation et de test sont celles de la v1.2, au triplet près ; seul l'apprentissage est élargi. Le témoin `controle_permute` reçoit autant d'énoncés, tirés sous sa clé.

La validation sert aux portes, aux sondes de dreaming et au calibrage ; le test ne sert **qu'aux mesures publiées**. Le bras `controle_permute` est en plus noté sur la validation **avec la clé permutée** qu'il a apprise : c'est la mesure (i) de la porte G2.

## 5. Bras

Tous les bras partagent la même base pré-entraînée (par graine), les mêmes données, les mêmes graines de tirage et le même nombre total de pas de gradient, sauf le bras `reinitialisation` dont le budget est explicitement inférieur (plancher).

| Bras | Description |
|---|---|
| `initial` | base seule, aucun apprentissage de tâche |
| `seq` | veille seule : les adaptateurs rapides ne sont jamais remis à zéro |
| `seq_calibre` | comme `seq`, avec, à chaque point de sommeil, autant de pas supplémentaires sur la tâche courante |
| `reinitialisation` | comme `seq`, avec remise à zéro des adaptateurs à chaque point de sommeil, sans aucune consolidation |
| `sommeil` | protocole complet : distillation sur-politique et imitation dans un expert neuf, activation, remise à zéro des adaptateurs |
| `sommeil_sans_expansion` | distillation dans un expert lent **unique**, réutilisé et réentraîné à chaque sommeil |
| `sommeil_sans_lti` | `α = 1` : distillation sur-politique seule, sans le terme de récompense (ablation « Imitation Learning » du papier) |
| `sommeil_hors_politique` | `λ = 0` et pas de récompense : distillation hors-politique sur les réponses échantillonnées de l'enseignant |
| `sommeil_reve` | `sommeil` plus le dreaming de la section 6.2 |
| `replay` | référence étiquetée : à chaque point de sommeil, autant de pas sur un mélange uniforme des exemples étiquetés des tâches de la séquence déjà vues (1 à `t` ; la tâche 0 n'en fait pas partie) |
| `controle_permute` | pipeline de `sommeil`, mais chaque tâche est apprise sur une **permutation sans point fixe** de ses valeurs ; notation avec la vraie correspondance |

## 6. Phases, budgets, hyperparamètres

### 6.1 Veille

Adaptateurs rapides seuls, Adam, `lr = 3e-3`, lot de 64, entropie croisée sur la lettre de réponse et le jeton de fin. `W` pas par tâche (valeur calibrée en 6.3). Aucun autre paramètre ne bouge.

### 6.2 Sommeil, puis dreaming

**Sommeil.** `S` pas, lot de 64 **énoncés** de la tâche courante (les options font partie de l'énoncé ; **aucune étiquette de vérité terrain n'est lue pendant le sommeil**). Enseignant : base + experts déjà activés + adaptateurs rapides dans l'état de fin de veille, gelé. Étudiant : mêmes poids, adaptateurs à zéro, expert neuf entraînable. Pour chaque énoncé `x` :

- `d(x)` : lettre **échantillonnée** dans la distribution de l'enseignant ;
- `p_s(·|x)`, `p_t(·|x)` : distributions des quatre lettres chez l'étudiant et l'enseignant ;
- récompense `r(x) = 1[a = d(x)]`, espérée sous l'étudiant : `R(x) = Σ_a p_s(a|x)·r(a)` ;
- distillation : `D(x) = (1−λ)·KL(p_t‖p_s) + λ·KL(p_s‖p_t)`, `λ = 0,5` ;
- perte minimisée : `L(x) = −(1−α)·R(x) + α·D(x)`, `α = 0,5`.

Seuls les paramètres de l'expert neuf reçoivent un gradient. Le pas de sommeil remplace l'étape « compute » du papier : la mise à jour de base de l'émetteur est nulle (voir section 2). Après le sommeil : expert activé, adaptateurs remis à zéro.

**Dreaming (`sommeil_reve` seulement).** Après l'activation de l'expert du sommeil `t` : 16 rêves, chacun un énoncé d'apprentissage de la tâche `t` (tiré avec remise) complété par une lettre **échantillonnée** du modèle courant ; score d'importance = norme L2 du gradient de la perte d'entropie croisée du rêve par rapport aux paramètres de l'expert `t` (les mêmes paramètres que le SFT isolé entraîne) ; sélection des 8 meilleurs plus 4 tirés au hasard parmi les autres ; pour chaque rêve retenu, une copie isolée de l'expert `t` reçoit 5 pas d'Adam (`lr = 3e-3`) sur ce seul rêve, et la récompense vaut 1 si la précision de validation de la tâche augmente strictement par rapport au modèle avant ces 5 pas, 0 sinon ; ReSTEM : 20 pas d'Adam (`lr = 3e-3`) sur l'expert `t` avec les rêves récompensés (aucun pas si aucun rêve n'est récompensé).

**Remise à zéro.** Les adaptateurs rapides reviennent à leur état d'initialisation (`B = 0`, `A` tiré de nouveau avec la graine du bras) ; l'expert du sommeil reste actif et gelé.

### 6.3 Calibrage sur la graine 1000, puis gel

La graine 1000 ne sert **qu'au calibrage** ; les graines d'étude sont 0, 1, 7, 42, 99. Grille et portes, dans cet ordre, arrêt au premier palier qui passe :

1. **Pré-entraînement** : `P = 24 000` pas, palier unique, Adam `lr = 1e-3`, lot de 128, sur la tâche 0 et l'exercice d'identité réunis. Porte : précision de validation de la tâche 0 `≥ 0,90` et précision de test `≥ 0,90`. Si 24 000 échoue, le pilote est **non interprétable** et le dit.
2. **Veille** : `W ∈ {800, 1600, 2400, 3200}`. Porte : dans le bras `seq` sur la graine 1000, la validation de chaque tâche atteint `≥ 0,90` à l'issue de sa veille. Si 3 200 échoue, non interprétable.
3. **Sommeil** : `(lr_s, S) ∈ {(1e-3, W), (3e-3, W), (3e-3, 2W)}`. Porte : sur la graine 1000, `sommeil` conserve à l'issue du premier sommeil une validation de la tâche 1 `≥` acquisition de la veille `− 0,10`. Si aucun palier ne passe, le dernier est gelé et publié tel quel.

La configuration retenue est écrite dans l'artefact (`calibration.json`) et **figée** avant toute graine d'étude. Aucune graine supplémentaire n'est ajoutée après lecture des résultats, aucun arrêt anticipé, aucun recalibrage.

**Ce qui a été vu avant de sceller la v1.3.** La graine 1000 a servi à explorer, et elle seule. Le calibrage scellé de la v1.3 est donc un **rejeu dont l'issue attendue est connue** ; il vérifie que l'instrument du dépôt retrouve ce que l'exploration a montré, il n'apporte pas de preuve nouvelle.

- *Pré-entraînement.* La base retenue reste sous la porte à 12 000 pas (0,882 en validation, 0,910 en test) et la passe à 14 000 (1,000 et 1,000) : le palier de 24 000 laisse une marge aux graines d'étude, dont le moment de transition n'est pas connu. À `lr = 3e-3`, aucune base essayée n'avait quitté le hasard à 16 000 pas.
- *Veille*, à 96 énoncés par couple : 800 pas (0,708 / 0,958 / 0,979 pour les tâches 1 / 2 / 3) et 1 600 pas (0,844 / 0,958 / 0,958) échouent ; 2 400 pas passent (0,948 / 0,979 / 1,000) ; 3 200 aussi (0,927 / 1,000 / 0,990). À 32 énoncés par couple, 1 600 et 3 200 échouent.
- *Sommeil*, à `W = 2 400` : `(1e-3, W)` échoue (validation de la tâche 1 à 0,760 après le premier sommeil), `(3e-3, W)` passe (0,958).
- *Au-delà des portes.* Les trajectoires complètes des bras `seq` et `sommeil` sur cette graine, rétention finale comprise, se sont affichées pendant l'exploration, ainsi qu'une exécution du témoin `controle_permute` (validation de 0,917 / 1,000 / 1,000 sous la clé apprise à l'issue de chaque veille ; ses valeurs sous la vraie clé sont dans la note de la section 8). Les réglages ont été retenus sur les seules portes ci-dessus, dans l'ordre de la grille, et aucun n'a été choisi ni modifié d'après la rétention. Un lecteur doit néanmoins savoir que les hypothèses de la section 8, écrites le 2026-12-08, sont maintenues par des auteurs qui ont vu une graine.

## 7. Mesures

Points de mesure : après le pré-entraînement (`T0`), après chaque veille (`W1`, `W2`, `W3`), après chaque sommeil (`S1`, `S2`, `S3`). Dans un bras sans consolidation, le point `St` est l'état du modèle **après l'opération du point de sommeil**, au même rang de la séquence : identique à `Wt` pour `seq` (aucune opération) et `initial` ; état après la remise à zéro pour `reinitialisation` ; après les pas supplémentaires pour `seq_calibre` et `replay`. La mesure finale d'un bras est son état en `S3`. À chaque point, sur chaque bras et chaque graine : précision de la tâche 0 (test), et pour les tâches 1 à 3, précision de validation, de test en distribution et de test hors distribution (les tâches non encore vues sont mesurées aussi : elles doivent rester à la chance).

Quantités publiées : acquisition par tâche (validation à `Wt`, **dans le même bras**), rétention après remise à zéro (validation à `St`), moyenne finale sur les tâches 1 à 3 (test en distribution, puis hors distribution), trajectoires complètes, rétention de la tâche 0. Coût : temps mural par phase et par bras, nombre de pas, nombre de paramètres par niveau, mémoire résidente de crête, version de `torch`, nombre de fils, ligne de commande.

Écart-type binomial d'une mesure élémentaire (96 exemples, `p = 0,5`) : 5,1 points ; sur 288 exemples, 2,9 points. Une moyenne brute sur 3 tâches et 5 graines a une erreur type de 1,3 point ; un écart entre deux bras, environ 1,8 point en supposant l'indépendance des mesures. Les seuils de la section 8 sont supérieurs à ces barres.

## 8. Hypothèses et verdicts

Chaque verdict est **tri-état** (CONFIRMÉ / INFIRMÉ / NON-INTERPRÉTABLE), rendu sur la moyenne des 5 graines d'étude, et n'est CONFIRMÉ que si **les cinq graines ont le même signe** (test du signe unilatéral, `p = 1/32`). Les seuils sont posés ici, sans aucun regard sur les données.

**Portes d'interprétabilité.**

- **G0** : la précision d'`initial`, **moyennée sur les tâches 1 à 3**, reste dans `[0,15 ; 0,35]`, chaque graine. Les trois valeurs par tâche sont publiées à côté.
- **G1** : dans `seq`, la validation **moyenne sur les cinq graines** atteint `≥ 0,90` après chaque veille, et aucune graine ne descend sous `0,80` après une veille. Une graine sous le plancher rend **non interprétables** les comparaisons qui la portent et se publie.
- **G2** : le témoin `controle_permute` est informatif et la mesure suit la correspondance apprise : (i) sa validation de chaque tâche, **notée avec la clé permutée**, atteint `≥ 0,80` à l'issue de sa veille, chaque graine ; (ii) sa précision en distribution, **notée avec la vraie clé** sur la tâche qui vient d'être apprise, à l'issue de sa veille, moyennée sur les trois tâches, est `≤ 0,20` en moyenne sur les cinq graines, et aucune graine ne dépasse `0,25`. Un échec de (i) ou de (ii) rend **tous** les verdicts non interprétables.

Les portes G0 et G2 sont évaluées sur le test en distribution (G2 i sur la validation) ; G1 sur la validation.

**Note sur la correction v1.1.** Un modèle qui apprend une correspondance permutée `π` répond `π(v)` quand la vraie valeur est `v`. Noté avec la vraie clé, il a donc tort chaque fois que `π(v)` figure parmi les options (soit 3 cas sur 7), et ne peut avoir raison par hasard que dans les autres cas : sa précision attendue vaut au plus `4/7 × 1/4 ≈ 0,14`. Exiger de ce témoin la bande `[0,15 ; 0,35]` était une erreur d'écriture ; ce qu'il doit montrer est qu'il a bien appris (i) et que la mesure s'effondre quand on la note avec une autre clé (ii). Pour G1, l'écart-type binomial d'une validation de 96 exemples vaut 2,2 points à `p = 0,95` : un plancher dur à 0,90 sur 15 veilles (5 graines × 3) aurait éliminé des graines par fluctuation.

**Note sur la correction v1.3 de G0.** La v1.2 exigeait la bande tâche par tâche, en supposant 96 réponses indépendantes. Elles ne le sont pas : une tâche ne compte que 24 entités, et une base qui n'a rien appris d'elles répond de façon semblable à deux énoncés sur la même entité. Mesuré sur la base pilote, en retirant 200 fois au hasard les correspondances des tâches 1 à 3 : la précision d'une tâche vaut 0,252 en moyenne, avec un écart-type de 5,4 points (4,4 pour 96 réponses indépendantes), et sort de la bande dans 7,5 % des cas. Au moins une des trois tâches en sort dans 19,5 % des tirages ; sur cinq graines, la porte aurait donc échoué à peu près deux fois sur trois **alors que la base répond au hasard**, et rendu tous les verdicts non interprétables. La moyenne des trois tâches a un écart-type de 3,2 points et n'est sortie de la bande dans aucun des 200 tirages. La porte garde son objet : une base qui saurait quelque chose des tâches 1 à 3 avant toute veille la ferait échouer.

**Note sur la correction v1.3 de G2 (ii).** La v1.2 lisait cette mesure à `S3`, sur les trois tâches. Or une tâche **oubliée** revient au hasard, 0,25, quelle que soit la clé qui la note : le calcul de la note v1.1 (`4/7 × 1/4 ≈ 0,14`) ne vaut que pour une tâche encore sue. Telle quelle, la porte aurait échoué précisément quand le sommeil oublie, et transformé en « non interprétable » ce qui doit pouvoir s'écrire INFIRMÉ. La graine pilote le montre : sous la vraie clé, 0,188 / 0,125 / 0,062 pour les tâches 1 / 2 / 3 à l'issue de leur propre veille (moyenne 0,125), mais 0,188 / 0,250 / 0,167 à `S3` (moyenne 0,201, au-dessus du plafond), alors que les tâches 1 et 2 y sont retombées à 0,30 et 0,46 sous leur propre clé. La lecture passe donc à l'issue de la veille. Le plafond porte sur la moyenne des cinq graines, comme pour G1 : un élève simulé qui sait parfaitement la clé permutée dépasse 0,20 sur une graine donnée dans 3 % des cas, donc sur au moins une des cinq dans 15 % des cas. Avec la règle retenue, cet élève n'échoue plus que dans 0,2 % des cas, et un élève simulé qui répond au hasard ne passe que dans 0,3 % des cas. Les valeurs à `S3` restent publiées, sans seuil.

**Hypothèses.**

| # | Énoncé | Mesure et seuil |
|---|---|---|
| H1 | sans sommeil, l'ordre des tâches fait oublier | `seq` : test en distribution de la tâche 1 à `S3` `≤` celle à `W1` `− 0,20` (idem tâche 2) |
| H2 | le transfert par Knowledge Seeding porte la connaissance à travers la remise à zéro | `sommeil` à `S1` : validation tâche 1 `≥` acquisition `− 0,10` **et** `≥` `reinitialisation` à `S1` `+ 0,20` |
| H3 | à budget égal, le sommeil limite l'oubli (claim principal) | moyenne finale en distribution : `sommeil` `−` `seq_calibre` `≥ +0,10` |
| H4 | l'expansion est nécessaire | `sommeil` `−` `sommeil_sans_expansion` `≥ +0,05` |
| H5 | le terme d'imitation compte | `sommeil` `−` `sommeil_sans_lti` `≥ +0,05` |
| H6 | le sur-politique compte | `sommeil` `−` `sommeil_hors_politique` `≥ +0,05` |
| H7 | le dreaming améliore la généralisation | `sommeil_reve` `−` `sommeil` sur la moyenne finale hors distribution `≥ +0,03` (en distribution publiée sans seuil) |
| H8 | le sommeil ne détruit pas la capacité initiale | `sommeil` : tâche 0 `≥` `T0` `− 0,05` |

`replay` est une **référence sans verdict** : l'écart avec `sommeil` est publié, avec la mention que `replay` lit des étiquettes de toutes les tâches vues, ce que le sommeil ne fait pas. `sommeil` contre `seq` (sans égalisation de budget) est publié à titre descriptif, sans verdict, parce que le budget y diffère.

## 9. Inventaire mesuré et choix du sujet (premier critère de l'issue)

Mesuré sur le siège qui a scellé la v1 (`myia-po-2026`), le 2026-12-08 à 19:24Z ; la v1.3 s'exécute sur un autre siège (`myia-po-2024`, 16 processeurs logiques, CPU seulement), dont la version de `torch` et le nombre de fils sont écrits dans les artefacts :

| Élément | Mesure |
|---|---|
| GPU | RTX 3080 Ti Laptop, 16 384 Mio, **14 680 Mio occupés, 89 % d'utilisation** par une charge d'un autre workspace |
| CPU | Intel Core i7-12700H, 20 processeurs logiques |
| PyTorch | 2.13.0+cpu, `torch.cuda.is_available()` faux |
| Cache Hugging Face local | 37 dossiers de modèles ; plus petits poids complets : Qwen2.5-0.5B et Qwen2.5-0.5B-Instruct (942 Mio), TinyLlama-1.1B-Chat (2 098 Mio) |
| Coût mesuré d'une veille LoRA sur Qwen2.5-0.5B (CPU, 8 fils, lot 16 × 96 jetons) | 19 à 21 s par pas, évaluation 8,1 s |
| Coût mesuré du sujet de ce pilote (CPU, 4 fils, lot 32 × 48 jetons) | 36 ms par pas, évaluation 256 × 40 = 0,05 s, 124 672 paramètres au banc de mesure |

Conséquence écrite : le GPU du siège n'est pas disponible sans arrêter le service d'un autre workspace, et un LoRA sur le plus petit modèle Qwen local coûte, pour le seul bras séquentiel, plusieurs heures par graine. Le sujet de ce pilote est donc **entraîné par le pilote lui-même** : aucun poids tiers, donc aucune licence tierce à vérifier pour cette tranche. Les modèles inventoriés restent disponibles pour la suite scellée v1, qui garde son propre sujet et son propre GPU routé.

## 10. Contrôles instrumentaux

- **Scellage mécanique** : l'instrument embarque l'empreinte `sha256` de ce document et **refuse de tourner** si le fichier sur disque ne la porte pas ; un test le vérifie. Toute modification du protocole exige donc une nouvelle empreinte et une nouvelle version datée du document.
- **Déterminisme** : à nombre de fils égal, `torch.manual_seed` par graine ; base pré-entraînée commune aux bras d'une même graine ; flux aléatoires dérivés par (graine, nom de bras). Un autocontrôle rejoue un couple (graine, bras) et exige des précisions identiques à la décimale.
- **CPU seulement** : `CUDA_VISIBLE_DEVICES` vidé avant l'import de `torch`, et le script échoue si un dispositif CUDA est visible.
- **Témoin négatif** : `controle_permute` (porte G2), qui mesure si la précision suit bien la correspondance apprise.
- **Plancher** : `initial` (porte G0).
- **Artefacts** : `scripts/results/pt16-sleep-poids-2026-12-22/` (celui de la v1.2, `pt16-sleep-poids-2026-12-08/`, garde son calibrage nul et n'est pas modifié) — `calibration.json`, `runs.json`, `report.json`, chacun compact (aucune sortie par exemple, seulement des agrégats par point de mesure), sous le plafond de 512 Ko des artefacts de résultats. Le rapport recalcule les verdicts **depuis** `runs.json`, il ne les relit pas d'un texte.
- **Reproductibilité** : la ligne de commande complète, la version de `torch`, le nombre de fils et l'empreinte du protocole sont écrites dans les artefacts.

## 11. Non-claims et limites

- Aucune reproduction à l'échelle du papier, aucune claim sur les LLM pré-entraînés : la base est entraînée ici, sur des tâches synthétiques.
- Aucune sonde SAE, Jlens ou FLens : il n'existe pas de SAE officiel sous 1,7 Md de paramètres, et un SAE entraîné maison n'aurait pas de référence ; la question mécaniste du v1 reste portée par le v1.
- Pas de routeur MoE, pas de modèle de récompense sémantique appris, pas de distance de Levenshtein active (réponses d'un jeton), pas de croissance de la base.
- Un résultat nul est publié comme nul, sans requalification en « tendance », et sans graines ajoutées.

## 12. Livrables et suites

1. Ce protocole, commité seul (scellage).
2. `scripts/research/sleep_weights_pilot.py` (instrument), `scripts/research/sleep_weights_report.py` (verdicts et tableaux), `scripts/tests/test_sleep_weights_pilot.py`.
3. Les résultats bruts et `docs/genai/pt16-sleep-poids-resultats.md`, publiés tels quels.
4. L'exemple pédagogique exécutable (série `GenAI/PostTraining`, emplacement `PT_22` réservé par la tranche E1) : **claim séparé**, après les runs.

Suite naturelle, hors de ce document : le pré-enregistrement scellé v1 (Qwen3-1.7B-Base × SAE), dès qu'un créneau GPU existe sur la flotte.
