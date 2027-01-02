# Lentilles — trente-cinq carnets, six escaliers de lecture d'un substrat

Dossier de la [série ICT](../README.md) qui rassemble les carnets mesurant chacun **une lecture d'un substrat** : la géométrie factorisée d'un F-Lens, l'auto-localisation d'un S-Lens, les catastrophes de features d'un dictionnaire SAE, l'ignition du workspace, la bifurcation d'une représentation sous inoculation. Ces carnets partagent un objet — les traces internes d'un modèle — et diffèrent par l'instrument qui les lit. Le rangement suit cet instrument : un escalier par famille de lentilles.

Le dossier est né de la fournée G5 de l'Epic [#20298](https://github.com/jsboige/CoursIA/issues/20298) : les carnets étaient dispersés à la racine de la série et dans `ICT-20-FeatureCatastrophes/` ; ils sont désormais ici, **sans changement de numéro ni de nom**. Le capstone qui mesurera l'accord entre deux lentilles, `ICT-16-Capstone-Lentilles-Accord`, reste à la racine de la série : il est le point d'entrée du dossier, pas un membre d'un escalier, et il arrive après la fusion de G4 (#28195), qui libère le numéro 16.

## Comment lire ce README

Le dossier se lit par **escaliers** : chaque famille de lentilles a le sien, rangé par l'instrument qui lit le substrat. Trois entrées, selon ce qu'on vient chercher :

- **le parcours principal** — la table [Parcours principal](#parcours-principal) donne les étapes de lecture dans l'ordre, avec ce qu'on y apprend à chacune, et les paliers qui la prolongent ; c'est par elle qu'on commence ;
- **les paliers lettrés** — les accrétions (`21b`, `21c`, `22b`, `36b` à `36j`, `40a`, `42b` à `42f`) approfondissent un palier du parcours ou outillent un instrument sur le même terrain ; elles ne sont pas des étapes et se lisent dans la section [Approfondissements](#approfondissements), après le carnet dont elles dérivent ;
- **les tables d'escalier** — chaque escalier se lit dans l'ordre de sa table, sauf l'escalier « papier LSD » (36c à 36h), dont l'ordre de lecture est celui de sa propre table et non celui des lettres.

Les carnets dont le nom finit par `-CSharp` sont les jumeaux C# : même protocole, avec les outils précisés dans chaque carnet. Chaque carnet porte son statut épistémique en tête.

## Parcours principal

La table suit un ordre de lecture : chaque étape tient dans un carnet, et les paliers lettrés qui la prolongent sont cités en lien court dans la dernière colonne, puis décrits dans [Approfondissements](#approfondissements). Les tables d'escalier plus bas gardent le découpage par famille d'instrument.

| Étape | Carnet | Ce qu'on y apprend | Pour approfondir |
|---|---|---|---|
| 1 | [ICT-20-FeatureCatastrophes-Python](ICT-20-FeatureCatastrophes-Python.ipynb) · [jumeau C#](ICT-20-FeatureCatastrophes-CSharp.ipynb) | Ce que les méthodes de détection de transition mesurent sur une **transition anodine** : changepoints (CUSUM), signaux d'alerte précoce (variance, autocorrélation de retard 1) et hystérésis — d'où le fond de non-retour de l'instrument que les lectures suivantes doivent soustraire | |
| 2 | [ICT-21-SAETrajectoires-Python](ICT-21-SAETrajectoires-Python.ipynb) | Comment un **Sparse Autoencoder** posé sur le flux résiduel d'un transformer (Qwen3.5-9B couche 16, Qwen3.5-2B couche 12) fournit le substrat S4 : sélection différentielle des features, trajectoires d'états discrets, crédit d'émergence au-dessus du shuffle et du modèle-contrôle | [21b](ICT-21b-SAECalibration-Python.ipynb) · [21c](ICT-21c-SAECatastrophes-Python.ipynb) |
| 3 | [ICT-22-LLMSubstrat-Python](ICT-22-LLMSubstrat-Python.ipynb) · [jumeau C#](ICT-22-LLMSubstrat-CSharp.ipynb) | Ce qu'exige le **double contrôle** — shuffle temporel et modèle-contrôle — pour créditer une émergence causale sur un transformer, et pourquoi le même panel de features différentielles sert de capteur aux deux variantes de poids | [22b](ICT-22b-CausalInterventionEngine-Python.ipynb) |
| 4 | [ICT-23-PersonaCatastrophe-Python](ICT-23-PersonaCatastrophe-Python.ipynb) | Comment la **fronce de Thom** — potentiel V(p ; a, b), avec a = −transgression × charge et b = récompense — rend compte du désalignement émergent : bistabilité, hystérésis, signaux d'alerte de Wissel et Scheffer, signature d'inoculation | |
| 5 | [ICT-24-WorkspaceIgnition-Python](ICT-24-WorkspaceIgnition-Python.ipynb) | Ce que la lecture **Global Workspace** (Baars ; Dehaene) ajoute à la batterie IIT sur le même substrat S4 : sous-ensemble à fan-out d'influence disproportionné, co-localisation des ignitions et des pics de complexité créditée, ablation sélective des features-workspace | |
| 6 | [ICT-Dissociation-DehaeneF2-SelfReport-Python](ICT-Dissociation-DehaeneF2-SelfReport-Python.ipynb) · [jumeau C#](ICT-Dissociation-DehaeneF2-SelfReport-CSharp.ipynb) | Ce que le test F2 de Dehaene demande au self-model — reconnaît-il sa propre trajectoire quand le **store étendu** est vidé ? — et comment les régimes A (store plein), B (store vidé) et C (self-model ablate) tranchent la prédiction | |
| 7 | [ICT-SAE-JLens-TeteATete-Python](ICT-SAE-JLens-TeteATete-Python.ipynb) | Ce qui sépare deux lentilles du même substrat — la SAE de Qwen-Scope et le J-Lens d'Anthropic, couche 16 — et comment bâtir une métrique de comparaison croisée défendable dans l'espace partagé des positions, avec ablation témoin | |
| 8 | [ICT-36-FLens-FactoredGeometry-Python](ICT-36-FLens-FactoredGeometry-Python.ipynb) | L'organisation géométrique des facteurs d'un processus prédictif dans le flux résiduel : sous-espaces additifs, superposés ou orthogonaux, primitives numpy seules et témoins à vérité exacte | [36b](ICT-36b-RuzsaOnFactorGeometry-Python.ipynb) · [jumeau Rust](ICT-36b-RuzsaOnFactorGeometry-Rust.ipynb) · [36c](ICT-36c-FLens-HiguchiBridge-Python.ipynb) · [36d](ICT-36d-FLens-DecorrelationTemporelle-Python.ipynb) · [36e](ICT-36e-FLens-SNR-Python.ipynb) · [36f](ICT-36f-FLens-SpecParam-Python.ipynb) · [36g](ICT-36g-FLens-InteractionTransmodal-Python.ipynb) · [36h](ICT-36h-FLens-RFNestedCV-Python.ipynb) · [36i](ICT-36i-FLens-TroisSpectres-Python.ipynb) · [36j](ICT-36j-FLens-CalibrationMEG-Python.ipynb) |
| 9 | [ICT-37-FLens-BeliefState-Python](ICT-37-FLens-BeliefState-Python.ipynb) | Si un état prédictif suffisant est **linéairement accessible** dans le flux résiduel, où et quand : sondes Ridge à métriques hors échantillon sur les processus Mess3 et RRXOR, split gelé par identifiant | [40a](ICT-40a-TriangulationCausale-Python.ipynb) |
| 10 | [ICT-38-SLens-SelfLocation-Python](ICT-38-SLens-SelfLocation-Python.ipynb) | Si la représentation porte la **bonne référence** quand la valeur à produire se trouve à une position déterminée par le contenu : banc `copy_offset` à vérité exacte, oracle qui valide le générateur, plancher de shuffle et échange apparié avec sham | |
| 11 | [ICT-39-CompositionRegards-Python](ICT-39-CompositionRegards-Python.ipynb) · [jumeau C#](ICT-39-CompositionRegards-CSharp.ipynb) · [jumeau Rust](ICT-39-CompositionRegards-Rust.ipynb) | La différence entre la **lecture avant** (`get`/`play`) et la **demande arrière** (`put`/`coplay`), leur composition et les lois get-put et put-get, sur un banc fini où deux regards s'accordent en avant et divergent en arrière | |
| 12 | [ICT-42-InoculationBifurcation-Pilot-Python](ICT-42-InoculationBifurcation-Pilot-Python.ipynb) | Comment la représentation réagit à la **suppression partielle croissante** d'un panel de features SAE à mi-profondeur : clamp dosé par l'intensité α, contrôle de plomberie à α = 0, divergence lue au residual final | [42b](ICT-42b-InoculationBifurcation-9B-Python.ipynb) · [42c](ICT-42c-InoculationHysteresis-Python.ipynb) · [jumeau C#](ICT-42c-InoculationHysteresis-CSharp.ipynb) · [42d](ICT-42d-InoculationMatchedPair-Python.ipynb) · [jumeau C#](ICT-42d-InoculationMatchedPair-CSharp.ipynb) · [42e](ICT-42e-InoculationNegativeWitness-Python.ipynb) · [42f](ICT-42f-ReadingGrid-SignedArea-Sham-Python.ipynb) |
| 13 | [ICT-43-Calibration-MultiEchelle-Python](ICT-43-Calibration-MultiEchelle-Python.ipynb) | La **calibration multi-échelle** avant toute comparaison : inventaire des SAE réellement publiés, appariement des échelles, facteur d'expansion et profondeur relative — les écarts contre l'annonce deviennent un résultat | |
| 14 | [ICT-47-PainAxisDistillation-Python](ICT-47-PainAxisDistillation-Python.ipynb) | Si la douleur est une **direction linéaire unique** du flux résiduel ou un conglomérat de constructions : directions difference-in-means par catégorie, contrôles appariés et lecture causale sous contrat Gate 24 | |
| 15 | [ICT-49-JLensFideliteCrossTaille-Python](ICT-49-JLensFideliteCrossTaille-Python.ipynb) · [jumeau C#](ICT-49-JLensFideliteCrossTaille-CSharp.ipynb) | La **stabilité cross-taille de la fidélité J-Lens** : classement des concepts, tendance par échelle et structure de profondeur de 1.7B à 27B, en notant la provenance mêlée des lentilles (fits locaux et lentilles publiées) ; contrôle de la lecture en 4 bits à 9B, puis deux prédictions écrites avant la mesure à 14B | |
| 16 | [ICT-50-SondesJumeauConversationnel-Python](ICT-50-SondesJumeauConversationnel-Python.ipynb) | Si un SAE appris sur le **modèle de base** lit encore son **jumeau conversationnel** : trois sondes aux seuils scellés avant la mesure — fidélité du reconstructeur, classement du panel de features, contrôle de relecture — sur une paire base/jumeau de même famille, avec deux témoins de reconstruction et une nulle de permutation | |
| 17 | [ICT-51-JLensPartUniqueVsResidu-Python](ICT-51-JLensPartUniqueVsResidu-Python.ipynb) | La **part unique** du J-space face au **flux résiduel** : ce que la lecture J-Lens ajoute par-dessus son concurrent déclaré, en % d'un plafond de bruit, avec le témoin « cerveau simulé » joué dans les deux sens, le témoin d'appariement (23 décalages cycliques) et le déplacement des tokens génériques | |

## Comment exécuter un carnet du dossier

Le package `ict/` vit à la racine de la série (`../ict/`), pas dans ce dossier. Deux voies, celles de la série :

- **installation** : `pip install -e MyIA.AI.Notebooks/IIT/ICT-Series` depuis la racine du clone — `from ict import …` résout alors depuis n'importe quel répertoire de travail ;
- **repli historique** : sans installation, lancer le carnet **depuis `ICT-Series/`** (`jupyter nbconvert --execute` avec ce répertoire de travail, ou Papermill `--cwd ../`) pour que les imports résolvent.

Les liens relatifs des carnets pointent vers le parent (`../`) — package `ict/`, README de série, carnets restés à la racine : c'est la conséquence directe du rangement en dossier, et rien d'autre n'a changé dans les carnets.

## Escalier SAE — sept carnets

Le dictionnaire creux comme instrument : on lit un modèle par les features qu'un auto-encodeur parcimonieux en extrait, puis on mesure ce que ce dictionnaire fait, et ce qu'il rate.

| Carnet | Ce qu'il mesure |
|---|---|
| [ICT-20-FeatureCatastrophes-Python](ICT-20-FeatureCatastrophes-Python.ipynb) · [jumeau C#](ICT-20-FeatureCatastrophes-CSharp.ipynb) | **Calibration** — changepoints, EWS (*early-warning signals*) et hystérésis en feature-space |
| [ICT-21-SAETrajectoires-Python](ICT-21-SAETrajectoires-Python.ipynb) | **Le substrat SAE** — des features SAE aux trajectoires d'états discrets (Qwen + Qwen-Scope, jalon 9B ici ; réplication cross-échelle dans #5105 / #7396) |
| [ICT-21b-SAECalibration-Python](ICT-21b-SAECalibration-Python.ipynb) · [jumeau C#](ICT-21b-SAECalibration-CSharp.ipynb) | **Calibration des SAE par échelle** — vérité-terrain de reconstruction (FVU corpus, L0 mesuré, features mortes) des SAE officiels Qwen-Scope, à profondeur appariée |
| [ICT-21c-SAECatastrophes-Python](ICT-21c-SAECatastrophes-Python.ipynb) | **Catastrophes du dictionnaire SAE — forme et dynamique** : perturbations appariées à trois échelles × deux régimes (trained/control) |
| [ICT-43-Calibration-MultiEchelle-Python](ICT-43-Calibration-MultiEchelle-Python.ipynb) | **Calibration multi-échelle, Phase 0** — inventaire des SAE (ouverture de l'Epic #8236) |
| [ICT-SAE-JLens-TeteATete-Python](ICT-SAE-JLens-TeteATete-Python.ipynb) | **Tête-à-tête SAE↔J-space** (couche 16, 9B-Base) — les deux lentilles du workspace global confrontées sur le même modèle |
| [ICT-50-SondesJumeauConversationnel-Python](ICT-50-SondesJumeauConversationnel-Python.ipynb) | **Le transfert du dictionnaire au jumeau conversationnel** — un SAE appris sur la base, appliqué au jumeau obtenu par reprise conversationnelle des mêmes poids : fidélité du reconstructeur, classement du panel de features, contrôle de relecture, aux seuils scellés avant la mesure |

**ICT-50, entrée postérieure à la carte v2.** Comme ICT-49, ce carnet a été produit après la carte qui rangeait le dossier : il ne crée pas un escalier neuf, il rejoint celui dont l'instrument est déjà le sien — le dictionnaire. Il y mesure le **transfert** de ce dictionnaire, d'un modèle de base vers un modèle conversationnel de même famille, là où les autres carnets de l'escalier mesurent sa forme, sa calibration ou ses catastrophes.

## Escalier substrat LLM et persona — cinq carnets

Le modèle de langue lui-même comme substrat : ce qu'il porte (persona, workspace, self-model) et ce qu'une intervention sur ses activations y change.

| Carnet | Ce qu'il mesure |
|---|---|
| [ICT-22-LLMSubstrat-Python](ICT-22-LLMSubstrat-Python.ipynb) | **Le LLM comme quatrième substrat** du banc cross-substrat — des stratégies d'Axelrod (ICT-13) aux représentations internes qui les motivent |
| [ICT-22b-CausalInterventionEngine-Python](ICT-22b-CausalInterventionEngine-Python.ipynb) | **Moteur d'intervention causal — opérer, contrôler, mesurer** : `ablate`, `clamp`, `patch`, `steer`, `interchange` sous un contrat commun, avec contrôles appariés obligatoires |
| [ICT-23-PersonaCatastrophe-Python](ICT-23-PersonaCatastrophe-Python.ipynb) | **Désalignement émergent par fronce**, énergie libre et MDL — capstone de l'escalier |
| [ICT-24-WorkspaceIgnition-Python](ICT-24-WorkspaceIgnition-Python.ipynb) | **WorkspaceIgnition** — l'axe *Global Workspace* (Dehaene, Baars) comme cinquième jambe : pics d'emergence-gain et événements d'ignition |
| [ICT-Dissociation-DehaeneF2-SelfReport-Python](ICT-Dissociation-DehaeneF2-SelfReport-Python.ipynb) · [jumeau C#](ICT-Dissociation-DehaeneF2-SelfReport-CSharp.ipynb) | **Le self-model survit-il au vidage du store étendu ?** — volet direct du test F2 de Dehaene (Part of #8182) |

**Pourquoi ICT-22 et ICT-22b sont ici, et non dans l'escalier SAE.** La carte v2 de #20298 les rangeait avec les SAE ; relus par leur contenu, aucun des deux ne mesure le dictionnaire : ICT-22 installe le LLM comme substrat et se sert des features SAE comme d'une entrée, ICT-22b outille l'intervention causale sur les activations de ce substrat, indépendamment de la lentille qui les a nommées. Ils suivent donc le substrat, et l'escalier SAE garde les six carnets dont l'instrument **est** le dictionnaire. Le choix est écrit ici, comme l'arbitrage le demandait, plutôt que déduit du nom de fichier — les deux carnets portent d'ailleurs « LLMSubstrat » et « CausalInterventionEngine », qui disent la même chose que cette table.

## Escalier F-Lens et S-Lens — quinze carnets

La géométrie interne lue par sous-espaces et par sondes : le F-Lens factorise l'espace des représentations, le S-Lens demande si la représentation porte la bonne référence, et les accrétions lettrées (36b à 36j) montent des instruments externes sur le même terrain factorisé. Celles qui transposent le papier LSD (36c à 36h) se lisent dans l'ordre de l'[escalier « papier LSD »](#lescalier-papier-lsd--ordre-de-lecture-de-36c-à-36h) donné après la table, et non dans celui des lettres.

| Carnet | Ce qu'il mesure |
|---|---|
| [ICT-36-FLens-FactoredGeometry-Python](ICT-36-FLens-FactoredGeometry-Python.ipynb) | **F-Lens, mode factored-geometry** — sous-espaces et additivité, primitives numpy seules, CPU |
| [ICT-36b-RuzsaOnFactorGeometry-Python](ICT-36b-RuzsaOnFactorGeometry-Python.ipynb) · [jumeau C#](ICT-36b-RuzsaOnFactorGeometry-CSharp.ipynb) | **Distance de Ruzsa appliquée à la factor geometry** — greffe des primitives entropiques de PFR (#18405) |
| [ICT-36c-FLens-HiguchiBridge-Python](ICT-36c-FLens-HiguchiBridge-Python.ipynb) | **Pont F-Lens × Higuchi** — quatre instruments de dimensionnalité sur terrain à facteurs contrôlés |
| [ICT-36d-FLens-DecorrelationTemporelle-Python](ICT-36d-FLens-DecorrelationTemporelle-Python.ipynb) · [jumeau C# SOTA](ICT-36d-FLens-DecorrelationTemporelle-CSharp.ipynb) · [accrétion C# from scratch](ICT-36d-FLens-DecorrelationTemporelle-From-Scratch-CSharp.ipynb) | **Pont F-Lens × HFD** — la décorrélation temporelle à carte de facteurs constante |
| [ICT-36e-FLens-SNR-Python](ICT-36e-FLens-SNR-Python.ipynb) | **Pont F-Lens × SNR** — la référence au plancher de bruit |
| [ICT-36f-FLens-SpecParam-Python](ICT-36f-FLens-SpecParam-Python.ipynb) | **Pont F-Lens × specparam** — l'instrument spectral du papier LSD |
| [ICT-36g-FLens-InteractionTransmodal-Python](ICT-36g-FLens-InteractionTransmodal-Python.ipynb) | **Pont F-Lens × interaction substance × musique** — le plan factoriel de l'hypothèse H3 et la complexité par région, dans les instruments du papier LSD |
| [ICT-36h-FLens-RFNestedCV-Python](ICT-36h-FLens-RFNestedCV-Python.ipynb) · [jumeau C#](ICT-36h-FLens-RFNestedCV-CSharp.ipynb) | **Pont F-Lens × décodeur Random Forest** — le décodeur du paragraphe « Machine learning » du papier LSD et l'honnêteté de sa validation croisée |
| [ICT-36i-FLens-TroisSpectres-Python](ICT-36i-FLens-TroisSpectres-Python.ipynb) | **Trois spectres sur un même processus** — dimension des croyances, exposant temporel et spectre de valeurs propres mesurés côte à côte, un témoin exact par instrument |
| [ICT-36j-FLens-CalibrationMEG-Python](ICT-36j-FLens-CalibrationMEG-Python.ipynb) | **Étalonner une analyse avant de regarder ses données** — le protocole pré-enregistré sur les enregistrements LSD est joué sur des signaux dont la cause est connue, et corrigé là où il se trompe |
| [ICT-37-FLens-BeliefState-Python](ICT-37-FLens-BeliefState-Python.ipynb) | **F-Lens, mode belief-state** — probing linéaire et géométrie prédictive held-out |
| [ICT-38-SLens-SelfLocation-Python](ICT-38-SLens-SelfLocation-Python.ipynb) | **S-Lens — la représentation porte-t-elle la bonne référence ?** Quand la valeur à produire se trouve à un emplacement déterminé par la question |
| [ICT-39-CompositionRegards-Python](ICT-39-CompositionRegards-Python.ipynb) · [jumeau C#](ICT-39-CompositionRegards-CSharp.ipynb) | **Composition de regards** — distinguer la lecture avant (`get`/`play`) de la demande arrière (`put`/`coplay`) |
| [ICT-40a-TriangulationCausale-Python](ICT-40a-TriangulationCausale-Python.ipynb) | **Triangulation causale : SAE × J-Lens × F-Lens** sur banc factorisé — premier verdict causal multi-instrument |
| [ICT-49-JLensFideliteCrossTaille-Python](ICT-49-JLensFideliteCrossTaille-Python.ipynb) · [jumeau C#](ICT-49-JLensFideliteCrossTaille-CSharp.ipynb) | **La fidélité J-Lens tient-elle quand le modèle grossit ?** — classement stable, magnitude non monotone ; le niveau de `kl` suit la génération du modèle sur six tailles (indice cohérent, pas une dépendance établie), pas l'écart de profondeur |

**ICT-49, entrée postérieure à la carte v2.** Le carnet n'appartient à aucun escalier de la carte parce qu'il a été produit après elle. Son sujet est la fidélité du J-Lens d'une taille de modèle à l'autre : il se range avec les lentilles qu'il compare, et non dans un escalier neuf qui ne contiendrait que lui.

### L'escalier « papier LSD » — ordre de lecture de 36c à 36h

Six accrétions d'ICT-36 transposent les instruments d'un même papier sur un terrain synthétique : Subramani et al. 2026, « LSD reconfigures cortical dynamics through faster brain rhythms and increased fractal dimension », *Communications Biology* 9:1244, doi:[10.1038/s42003-026-10629-7](https://doi.org/10.1038/s42003-026-10629-7). Elles ont pris la lettre libre au fil de leurs créations, et cet ordre n'est pas un ordre de lecture : en allant de `c` à `h`, on rencontre les instruments de complexité avant le spectre qui les conditionne, et l'analyse exploratoire du papier avant son décodeur. **Les noms et les chemins ne changent pas** ; l'ordre de lecture est la table ci-dessous, de haut en bas.

Le papier pose trois hypothèses. **H1** : le LSD déplace les fréquences de pic des oscillations, région par région. **H2** : il atténue réellement la puissance oscillatoire, indépendamment du déplacement des pics. **H3** : la musique potentialise les effets du LSD. La hausse de HFD et de LZC sous LSD est un **résultat**, hors de ces hypothèses : le papier la rapporte à côté de l'aplatissement apériodique et de l'atténuation de la puissance oscillatoire, sans la conditionner à l'un ni à l'autre. C'est ce que la lecture des carnets risque de confondre, et 36d avec 36e posent la confusion côte à côte : **une HFD qui monte ne dit pas, à elle seule, si le signal s'est décorrélé dans le temps ou s'il a perdu de la puissance oscillatoire sur un fond inchangé.** Les deux causes donnent la même signature à ces instruments. Sous LSD, la puissance oscillatoire s'atténue ; le papier ne mesure pas, lui, de décorrélation temporelle. Laquelle des deux voies porte la hausse de complexité reste donc ouvert, et c'est la question que le pré-enregistrement pose sur données réelles.

| Étape | Carnet | Ce qu'il transpose du papier, et pourquoi à cette place |
|---|---|---|
| 1 | [ICT-36f-FLens-SpecParam-Python](ICT-36f-FLens-SpecParam-Python.ipynb) | **Le spectre d'abord**, comme dans le papier : la paramétrisation spectrale, le déplacement des fréquences de pic (H1) et la puissance oscillatoire mesurée après retrait de l'apériodique (H2) |
| 2 | [ICT-36c-FLens-HiguchiBridge-Python](ICT-36c-FLens-HiguchiBridge-Python.ipynb) | **La complexité face au nombre de facteurs** : à plancher de bruit fixe, HFD, LZC et les instruments géométriques décroissent quand le nombre de facteurs partagés augmente — une hausse de HFD ne s'explique donc pas par un plus grand nombre de facteurs ; le rapport signal sur bruit varie toutefois avec ce nombre, ce que le carnet ne contrôle pas |
| 3 | [ICT-36d-FLens-DecorrelationTemporelle-Python](ICT-36d-FLens-DecorrelationTemporelle-Python.ipynb) | **La complexité face à la décorrélation temporelle** : carte de facteurs constante, seule varie la persistance des facteurs. C'est la première voie, que la HFD ne sépare que marginalement sur ce terrain ; la LZC y répond en dôme, et non comme la HFD |
| 4 | [ICT-36e-FLens-SNR-Python](ICT-36e-FLens-SNR-Python.ipynb) | **La complexité face au plancher de bruit** : nombre de facteurs fixe, le bruit monte, et HFD et LZC montent avec lui. C'est la seconde voie, concurrente de la première |
| 5 | [ICT-36h-FLens-RFNestedCV-Python](ICT-36h-FLens-RFNestedCV-Python.ipynb) | **Décoder la condition** (LSD contre placebo) par forêt aléatoire sous validation croisée imbriquée : une précision rapportée se juge contre une nulle par permutation, le biais d'une validation non imbriquée et les fuites entre sujets |
| 6 | [ICT-36g-FLens-InteractionTransmodal-Python](ICT-36g-FLens-InteractionTransmodal-Python.ipynb) | **L'interaction substance × musique (H3) en dernier**, comme l'analyse exploratoire du papier : son plan factoriel et sa calibration, puis la lecture du résultat de complexité par région |

**ICT-36i se lit après l'escalier** et n'y est pas une étape : il ne transpose pas un instrument du papier, il mesure ensemble, sur les mêmes processus synthétiques, la dimension des croyances, l'exposant temporel et la pente du spectre de valeurs propres, pour établir lesquels de ces trois instruments disent la même chose et lesquels ne la disent pas.

**Ce que ces carnets établissent.** Chacun travaille sur des signaux synthétiques où la vérité est exacte, et y retrouve ce que le protocole y met. La jambe synthétique **valide l'instrument** ; elle ne reproduit aucun résultat du papier. Aucun de ces carnets ne recalcule de statistique du papier sur des enregistrements MEG.

**La marche suivante.** Le jeu public PharmacoMEG contient des enregistrements MEG sous LSD et sous placebo. Son analyse est [pré-enregistrée](../../../../docs/ict/lsd-pharmacomeg-pre-enregistrement.md) avant tout calcul : la question est de savoir si la hausse de HFD survit au retrait de la puissance oscillatoire et du fond apériodique. [ICT-36j](ICT-36j-FLens-CalibrationMEG-Python.ipynb) la prépare sans toucher à ces données : il vérifie chaque instrument sur des signaux dont la réponse est connue, montre que le protocole scellé peut attribuer à une dynamique propre ce qui vient des seuls rythmes, et motive l'amendement écrit avant exécution. Le carnet qui portera l'analyse entre ici comme septième étape ; sa place se décide alors, et non par la lettre libre suivante.

**Pourquoi six carnets, et pas une fusion.** Une branche d'accrétions trop épaisse pour se lire a deux sorties : fusionner en carnets plus lourds, ou descendre en escalier, l'ancien numéro devenant un identifiant d'étape déclaré par la table ci-dessus. ICT-36 prend la seconde pour ses six carnets du papier LSD, et elle n'est pas une dérogation : chaque carnet porte un instrument distinct du papier, et une fusion réattribuerait ou retirerait des identifiants déjà publiés, dont les chemins cités dans la demande d'accès aux données. La fusion pourra se réexaminer sur argument de contenu, une fois la marche sur données réelles livrée, à la condition que ces chemins ne cassent pas.

## Escalier inoculation — six carnets

Une représentation se laisse-t-elle déplacer par un préfixe, et à quel prix ? L'escalier part du pilote, monte à la troisième échelle, isole l'hystérésis, puis sépare la position de l'histoire avant d'installer un témoin négatif et une grille de lecture corrigée.

| Carnet | Ce qu'il mesure |
|---|---|
| [ICT-42-InoculationBifurcation-Pilot-Python](ICT-42-InoculationBifurcation-Pilot-Python.ipynb) · [jumeau C#](ICT-42-InoculationBifurcation-Pilot-CSharp.ipynb) | **Inoculation et bifurcation représentationnelle — pilote multi-échelle** |
| [ICT-42b-InoculationBifurcation-9B-Python](ICT-42b-InoculationBifurcation-9B-Python.ipynb) · [jumeau C#](ICT-42b-InoculationBifurcation-9B-CSharp.ipynb) | **3e échelle (9B) + fidélité J-lens sur cinq échelles** |
| [ICT-42c-InoculationHysteresis-Python](ICT-42c-InoculationHysteresis-Python.ipynb) | **Hystérésis de l'inoculation** — insertion contrastive séquentielle |
| [ICT-42d-InoculationMatchedPair-Python](ICT-42d-InoculationMatchedPair-Python.ipynb) | **Contrôle apparié** — la divergence dépend-elle de l'histoire ou de la position ? |
| [ICT-42e-InoculationNegativeWitness-Python](ICT-42e-InoculationNegativeWitness-Python.ipynb) · [jumeau C#](ICT-42e-InoculationNegativeWitness-CSharp.ipynb) | **Témoin négatif** — la signature d'histoire survit-elle à un préfixe vierge ? |
| [ICT-42f-ReadingGrid-SignedArea-Sham-Python](ICT-42f-ReadingGrid-SignedArea-Sham-Python.ipynb) · [jumeau C#](ICT-42f-ReadingGrid-SignedArea-Sham-CSharp.ipynb) | **Grille de lecture corrigée** — aire signée, seuil sur l'aire, sham de discrétisation |

## Escalier douleur — un carnet

| Carnet | Ce qu'il mesure |
|---|---|
| [ICT-47-PainAxisDistillation-Python](ICT-47-PainAxisDistillation-Python.ipynb) | **L'axe douleur — direction linéaire unique ou conglomérat ?** (Tagliabue, Dung et Berg, arXiv 2609.16247, adapté à l'échelle de la série) |

Un seul carnet aujourd'hui : l'escalier est ouvert, et il est nommé comme tel plutôt que fondu dans un voisin dont il ne partage pas l'instrument.

## Escalier J-Lens — un carnet

| Carnet | Ce qu'il mesure |
|---|---|
| [ICT-51-JLensPartUniqueVsResidu-Python](ICT-51-JLensPartUniqueVsResidu-Python.ipynb) | **La part unique du J-space face au flux résiduel** — le troisième comparateur que le tête-à-tête SAE↔J-Lens ne posait jamais : la part du gain de la lecture J-Lens que le résidu n'explique pas, en % d'un plafond de bruit, avec le témoin « cerveau simulé » (les deux sens), le témoin d'appariement (23 décalages cycliques) et le déplacement des tokens génériques |

**Pourquoi un escalier à part.** L'instrument de ce carnet n'est ni le dictionnaire SAE (escalier SAE) ni le substrat LLM pris comme terrain d'intervention (escalier substrat) : c'est la **mise en concurrence** du J-space et du flux résiduel, c'est-à-dire une question de compétition entre deux lectures du même espace. Il prolonge le fil J-Lens (ICT-49, ICT-SAE-JLens-TeteATete) sans partager leur instrument. Les lectures **réelles** (1,7 B / 4 B / 8 B) restent à venir : le banc existe, les activations manquent.

## Approfondissements

Les paliers lettrés ne sont pas des étapes du parcours principal : chacun approfondit le palier dont il dérive, sur le même terrain ou sur un banc voisin, et se lit après lui.

### Escalier SAE

- [21b — SAE Calibration](ICT-21b-SAECalibration-Python.ipynb) · [jumeau C#](ICT-21b-SAECalibration-CSharp.ipynb) — ce que chaque SAE reconstruit réellement du flux résiduel à profondeur appariée : vérité-terrain de reconstruction (FVU corpus, L0 mesuré, features mortes), loi d'usage des activations, et mortalité des features selon le seuil.
- [21c — SAE Catastrophes](ICT-21c-SAECatastrophes-Python.ipynb) — forme du dictionnaire (loi d'usage, Gini, spécialisation par registre) et dynamique sous perturbations appariées par trois ordres (vives, mortes, aléatoire) : seuil f50, path-divergence, analyse d'échelle, inoculation tentée puis réfutée.

### Escalier substrat LLM et persona

- [22b — Causal Intervention Engine](ICT-22b-CausalInterventionEngine-Python.ipynb) — le moteur transversal des cinq opérations (`ablate`, `clamp`, `patch`, `steer`, `interchange`) sous un contrat commun, sur un banc où la causalité est connue par construction et où une cible aléatoire appariée sert de témoin.

### Escalier F-Lens et S-Lens

- [36b — Ruzsa sur la factor geometry](ICT-36b-RuzsaOnFactorGeometry-Python.ipynb) · [jumeau C#](ICT-36b-RuzsaOnFactorGeometry-CSharp.ipynb) — la distance de Ruzsa greffée sur la géométrie factorisée : primitives entropiques de PFR importées avec attribution, et le constat que l'identité d[X; X] = 0 n'est vraie que sur un coset de sous-groupe.
- [36c — Pont F-Lens × Higuchi](ICT-36c-FLens-HiguchiBridge-Python.ipynb) — la réponse calibrée de quatre instruments de dimensionnalité au nombre de facteurs partagés, à plancher de bruit fixe.
- [36d — Décorrélation temporelle](ICT-36d-FLens-DecorrelationTemporelle-Python.ipynb) · [accrétion C# from scratch](ICT-36d-FLens-DecorrelationTemporelle-From-Scratch-CSharp.ipynb) — la même réponse quand seule varie la persistance des facteurs, carte de facteurs constante : la HFD ne sépare que marginalement, la LZC répond en dôme.
- [36e — Pont F-Lens × SNR](ICT-36e-FLens-SNR-Python.ipynb) — le plancher de bruit comme variable, à nombre de facteurs fixe : HFD et LZC montent avec lui, seuil de récupération et témoin hors du jouet.
- [36f — Pont F-Lens × specparam](ICT-36f-FLens-SpecParam-Python.ipynb) — l'instrument spectral du papier LSD : paramétrisation FOOOF vérifiée sur spectres simulés, puis décalage des fréquences de pic (H1) et suppression « genuine » de la puissance oscillatoire (H2), avec le piège de l'aire.
- [36g — Interaction substance × musique](ICT-36g-FLens-InteractionTransmodal-Python.ipynb) — l'instrument de H3 (plan factoriel, permutation appariée, correction FDR) calibré sur l'absence d'effet et sur la puissance détectable.
- [36h — Pont F-Lens × Random Forest](ICT-36h-FLens-RFNestedCV-Python.ipynb) · [jumeau C#](ICT-36h-FLens-RFNestedCV-CSharp.ipynb) — le décodeur du paragraphe « Machine learning » du papier LSD sous validation croisée imbriquée : null par permutation et fuites d'une validation non imbriquée.
- [36i — Trois spectres sur un même processus](ICT-36i-FLens-TroisSpectres-Python.ipynb) — dimension des croyances, exposant temporel et pente du spectre de valeurs propres mesurés côte à côte, un témoin exact par instrument et une tolérance écrite avant la mesure.
- [36j — Étalonner une analyse avant de regarder ses données](ICT-36j-FLens-CalibrationMEG-Python.ipynb) — filtre, dimension de Higuchi, complexité de Lempel-Ziv et paramétrisation du spectre contrôlés un par un, puis une répétition générale du protocole dans six mondes synthétiques.
- [40a — Triangulation causale](ICT-40a-TriangulationCausale-Python.ipynb) — le premier verdict causal multi-instrument sur banc factorisé Mess3 × RRXOR : F-Lens belief, SAE et J-Lens lus séparément sur la même machine hookable, avec bras cible, sham et aléatoire.

### Escalier inoculation

- [42b — Inoculation à la troisième échelle (9B)](ICT-42b-InoculationBifurcation-9B-Python.ipynb) · [jumeau C#](ICT-42b-InoculationBifurcation-9B-CSharp.ipynb) — la question du pilote reposée sur Qwen3.5-9B-Base (SAE W64K-L0_50) et la fidélité du relevé linéaire J-Lens sur cinq échelles.
- [42c — Hystérésis de l'inoculation](ICT-42c-InoculationHysteresis-Python.ipynb) — insertion contrastive séquentielle : inoculer, relâcher, ré-inoculer dans le même contexte, puis lire l'aire d'hystérésis et le retour à l'état initial.
- [42d — Contrôle apparié](ICT-42d-InoculationMatchedPair-Python.ipynb) — apparier l'intensité et la position avant de soustraire, pour séparer ce qui tient à l'histoire de ce qui tient au niveau local du clamp.
- [42e — Témoin négatif](ICT-42e-InoculationNegativeWitness-Python.ipynb) · [jumeau C#](ICT-42e-InoculationNegativeWitness-CSharp.ipynb) — même intensité et même position avec un préfixe vierge : la signature d'histoire survit-elle ?
- [42f — Grille de lecture corrigée](ICT-42f-ReadingGrid-SignedArea-Sham-Python.ipynb) · [jumeau C#](ICT-42f-ReadingGrid-SignedArea-Sham-CSharp.ipynb) — aire signée, seuil sur l'aire et sham de discrétisation, en réponse aux findings de l'audit du contrôle apparié.

## Ce que le dossier ne contient pas

- **Le capstone 16** (`ICT-16-Capstone-Lentilles-Accord`) : à la racine de la série, point d'entrée du dossier, livré après G4 (#28195).
- **Les carnets transverses** — le banc de recollement (ICT-34), la synthèse cross-substrat, la strate 7 (ICT-46) — qui ne mesurent pas une lentille unique et restent à la racine.
- **Le package `ict/`** : il sert tout le dossier depuis `../ict/`, et reste hors de ce répertoire pour que les trente-cinq carnets partagent une seule installation.

Le retour vers la [série ICT](../README.md) se fait depuis n'importe quel carnet.
