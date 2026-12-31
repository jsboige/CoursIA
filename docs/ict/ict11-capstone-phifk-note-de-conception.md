> REFERENCE — vivante — dernière révision 2026-12-30

# Note de conception — capstone ICT-11 : convergence Φ/F/K, obstruction et recollement

**Rattachement** : issue [#28195](https://github.com/jsboige/CoursIA/issues/28195), G4 de la carte cible v2 de [#20298](https://github.com/jsboige/CoursIA/issues/20298), §G4. La carte place la PR de contenu `ICT-11` avant le renommage du bloc fondateur en 10–15. Cette note précise le rôle du carnet et le périmètre de ses calculs.

## Thèse et périmètre

La tête ICT-15 rapporte que Φ, F et K ne convergent pas généralement sur son banc historique. Le capstone confronte cette question au quartet du fil A déjà exploité par ICT-15d : Gray–Scott, Axelrod, grokking et May. Il ne prétend pas établir une théorie générale ; il compare des diagnostics émis par les organes existants, en conservant séparées leurs populations et leurs objets.

Quatre lectures sont présentées :

1. **Φ/F/K** via `ict.synthesis` : gains natifs `ec_gain`, `fe_gain`, `k_gain`; Gate 4 compare leur classement par τ de Kendall sur cinq graines (0, 1, 7, 42, 99), avec 30 permutations.
2. **Obstruction de Čech** via `ict.cech_obstruction` : mêmes trajectoires du quartet, proxys locaux et verdict natif fondé sur le cocycle ; `s2/s1` reste un témoin de forme, pas le verdict.
3. **Nerf simplicial** via `ict.nerve_discriminant` : banc ICT-15j indépendant, incluant son Axelrod régénéré. Le nombre de cycles au seuil et leur persistance maximale sont deux observables distinctes.
4. **Recollement de frontière** via `ict.boundary_recollement.run_case14_protocol` : ses trois cas scellés et contrôles appariés, sans les confondre avec le quartet des deux premières lectures.

Le carnet consigne les règles de crédit avant la mesure : Φ reprend le booléen natif `emergence_gain["credited"]`; F et K sont crédités lorsque leurs gains natifs sont strictement positifs. Le protocole Gate 4 reste celui de l'organe ; le carnet n'en reconstruit pas les gains.

## Résultats reproduits dans le notebook

La ré-exécution Papermill du 14/12/2026 avec le kernel `python3` (Python 3.13.13) a réussi : huit cellules de code exécutées, huit réussies, aucune erreur.

- Gate 4 sur le quartet : τ moyen `+0.378`, 100 % des τ pairwise positifs, verdict **PARTIEL** (et non convergence générale). À la graine 99, Axelrod n'est crédité sur aucune des trois grandeurs ; Gray–Scott et May sont crédités sur Φ/F/K ; grokking n'est pas crédité en F, mais l'est en Φ et K.
- Čech : Gray–Scott, grokking et May sont `NON_TRIVIAL`; Axelrod est `TRIVIAL` avec cocycle nul, malgré `s2/s1 = 1`. **Contrôle du 30/12 (affaiblissement daté de l'énoncé)** : l'étiquette `NON_TRIVIAL` s'obtient aussi sur trois colonnes de bruit indépendant (210 essais sur 210) et sur les vraies colonnes aux fenêtres mélangées (210 essais sur 210) ; elle sépare une série **constante** d'une série **variable**, pas un désaccord du bruit. Ce qui survit : le cocycle moyen des vraies colonnes (0,458 à 0,666) est plus bas que celui des témoins (1,002 à 1,077). Détail et date : [`dissociations-matrix.md`](dissociations-matrix.md) § ICT-15d-corr.
- Nerf : `b1=0` aux seuils retenus pour les quatre noms du banc. La persistance maximale diffère : Axelrod porte la plus grande valeur du banc (`0.3989`), sans classe H¹ au seuil et à la convention de rapport retenus.
- Frontière : `s1` est `INVISIBLE` (médiane `1.0113`) ; `s2` et `s3` sont `VISIBLE` (médianes `2.8551` et `2.8915`), sur les graines 0, 1, 7, 42, 99.

Ces sorties ne sont pas agrégées en score unique : elles répondent à des questions différentes et l'accord apparent entre diagnostics ne vaut pas réplication indépendante.

## Organes consommés et limites

Le notebook invoque les implémentations de la série (`ict.synthesis`, `ict.cech_obstruction`, `ict.nerve_discriminant`, `ict.boundary_recollement`) et ne crée pas de nouvel organe. Il reprend les recettes de génération du quartet d'ICT-15d pour Φ/F/K et Čech ; le nerf suit son protocole ICT-15j propre, et le recollement utilise les cas et témoins de son organe.

La lecture négative Axelrod est centrale : le ratio `s2/s1` maximal du quartet (`1.0000`) ne suffit pas à conclure à une obstruction lorsque le cocycle est nul. De même, la lecture d'ICT-15d sur son propre verdict (contrôle du 30/12) est centrale : l'étiquette `NON_TRIVIAL` s'allume sur du bruit indépendant et sur des fenêtres mélangées ; le capstone doit donc lire le **cocycle moyen**, pas l'étiquette seule. Le résultat du nerf ne renverse pas ce constat : sa persistance dépend du nuage de signatures et n'est pas une preuve de l'obstruction de Čech. De même, le résultat de frontière n'est pas une mesure de Φ/F/K.

La portée est limitée aux trajectoires, graines, seuils et versions des organes exécutés. Une autre graine, un autre protocole de fenêtrage ou une autre population peut changer le résultat ; le carnet rend ces choix visibles plutôt que de revendiquer leur universalité.
