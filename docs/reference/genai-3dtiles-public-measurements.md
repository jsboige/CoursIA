> REFERENCE — vivante — dernière révision 2026-12-04

# 3D Tiles — mesures publiques et prototype local

## Objet et périmètre

Cette note distingue deux observations qui ne doivent pas être confondues : le comportement d'un viewer public observé sur une scène publiée, et un prototype local construit pour tester une diffusion hiérarchique. Elles documentent un cas d'usage et un protocole de mesure ; elles ne certifient ni la précision géométrique, ni l'exactitude d'un modèle terrain, ni les performances d'un service en production.

Le carnet pédagogique [3D-10 — SIG web : couches, repères et niveaux de détail](../../MyIA.AI.Notebooks/GenAI/3D/10-SIG-3D-Tiles-Python.ipynb) reste volontairement autonome et synthétique : il compare des grilles et illustre les niveaux de détail, sans service distant, sans Cesium et sans mesure réseau. Les observations ci-dessous ne sont donc pas des sorties de ce carnet.

## 1. Viewer public — scène monolithique

Lors de l'observation initiale du viewer public, le contenu 3D était servi sous la forme d'un unique fichier `terrain.glb` de 17 337 Ko (environ 16,9 Mio). Le transfert observé durait 23,427 s, sans compression HTTP relevée. L'affichage utile attendait la fin du téléchargement complet. Un zoom n'a déclenché aucune ressource supplémentaire dans les interactions observées. La mémoire heap JavaScript mesurée était de 44 à 45 Mo ; cette mesure ne comprend pas la mémoire GPU où réside le maillage.

Ces chiffres décrivent cette session et ce viewer, pas une propriété générale des viewers 3D. En particulier, l'absence de requêtes additionnelles au zoom concorde avec le chargement monolithique observé ; elle ne prouve pas qu'aucune variante ou ressource n'existe dans d'autres conditions.

## 2. Prototype local — hiérarchie de tuiles

Un prototype local a ensuite servi à vérifier la faisabilité d'un découpage hiérarchique avec CesiumJS 1.135. Sur le jeu d'essai utilisé, 85 tuiles sur 85 étaient prêtes ; la scène affichait 303 457 triangles. Le proxy racine comptait 764 sommets et 1 437 triangles, pour 36 588 octets. La première tuile devenait visible après 6,55 s et le chargement complet était observé après 10,6 s. Les textures GPU représentaient 111 Mo.

Ces valeurs caractérisent une exécution de prototype local et son jeu d'essai. Elles ne sont pas directement comparables au transfert du viewer public : les scènes, les machines, le réseau et les conditions de mesure ne constituent pas un protocole contrôlé commun. Elles montrent qu'une hiérarchie rend possible une première visibilité avant la fin du chargement complet dans ce prototype ; elles ne démontrent pas à elles seules un gain généralisable.

## 3. Comparaison à trois échelles et deux angles

Le prototype local de la section 2 a servi à une comparaison interne, prise en six captures : trois échelles de cadrage — 400 m, 130 m et 38 m — croisées avec deux angles de vue, 0° et 120°. Les six images ont été validées mécaniquement par la fraction de pixels non noirs de chaque rendu, qui vaut de 5,5 % à 11,5 % : chaque capture porte bien une scène rendue, et non un canevas resté blanc, et les six valeurs restent dans une plage étroite, compatible avec six cadrages d'une même scène. Ce contrôle ne dit rien de ce que chaque cadrage contient.

Cette validation établit que les six rendus existent et ne sont pas vides. Elle n'établit pas ce qu'ils montrent. La lecture visuelle de la comparaison — lisibilité des textures en vue proche, séparation de la texture et du relief par changement d'angle, zones mal reconstruites — relève de l'inspection du mainteneur du 18 novembre 2026, consignée dans le corps de l'issue #27238 : sur une référence métier privée, en vues générale, intermédiaire et rapprochée puis par changement d'angle, les premières textures floues sont remplacées par des détails nettement plus lisibles, et des rangées de tuiles, cheminées, fenêtres de toit, volets et équipements de façade deviennent discernables. Des câbles sont visibles dans la texture, ce qui ne démontre pas leur reconstruction en volume. La même inspection relève les défauts : contours irréguliers, déformations sur objets fins, végétation amalgamée, trous et découpes aux bords.

Les six captures restent hors du dépôt, à l'emplacement privé du prototype, et cette note ne les reproduit pas : le périmètre de l'issue interdit de publier une capture métier, une URL signée ou un nom de quartier. Le présent document déclare donc le protocole et son contrôle mécanique, et attribue nommément à l'inspection du mainteneur ce qui relève du jugement visuel. Il ne s'attribue pas cette lecture.

## 4. Commandes zoom et pan — ce qui a été éprouvé

Une session de mesure du 4 décembre 2026 éprouve les deux commandes de navigation sur le démonstrateur public, à l'adresse `https://drone-viewer.myia.io/viewer/`. Le geste est scripté et rejouable : la page est pilotée par Playwright, l'état de caméra est lu dans l'objet global `window.viewer` que la page expose — un `Viewer` Cesium — et la position est convertie en longitude, latitude et hauteur au-dessus de l'ellipsoïde par `Cesium.Cartographic.fromCartesian(camera.positionWC)`. Le canevas mesure 1 249 × 1 001 pixels CSS.

| Geste | Hauteur caméra avant → après | Cap et assiette | Ressources chargées |
|---|---|---|---|
| Molette −600 au centre du canevas | 230 m → 38,12 m | 0° et −70° inchangés | 6 |
| Molette +1 200 | 38,12 m → 103,9 m | inchangés | 8 |
| Glisser horizontal de 200 px | 103,9 m → 103,9 m | inchangés | 12 |
| Un cran de molette −300 depuis une vue à 300 m | 300 m → 85,62 m | inchangés | 11 |
| Second cran −300 | 85,62 m → 25,94 m | inchangés | 13 |
| `camera.zoomIn(50)` | 103,9 m → 56,91 m | inchangés | 11 |

Le glisser déplace la caméra sans changer sa hauteur : la longitude passe de 5,351832° à 5,351580°, soit 0,000252° dans ce voisinage, une vingtaine de mètres. Le cap et l'assiette ne dérivent sur aucun des gestes : le zoom et le pan agissent sur la position, sans rotation parasite. Sur l'ensemble de la première séquence — molette avant, molette arrière, glisser, puis zoom par appel d'API — le compteur de ressources du navigateur passe de 72 à 109. Les deux crans à −300 proviennent d'une seconde session, qui repart d'une vue fixée à 300 m pour isoler un seul cran.

Ce dernier point a changé depuis la section 1. Les ressources chargées par un cran de zoom sont des images PNG de tuiles, sous `/mnt-ombre/v20261202-38da2249/tiles/<niveau>/<colonne>/<ligne>.png`, aux niveaux 21 et 22 ; sur le second cran, treize fichiers de 986 à 48 720 octets, dont deux servis par le cache et onze réellement transférés. Le démonstrateur public ne sert donc plus le GLB monolithique décrit en section 1 : à la date de cette mesure, une page d'accueil mène à `/viewer/`, un viewer CesiumJS qui annonce un modèle de 44,0 Mo chargé à la demande, et qui diffuse une hiérarchie de tuiles. La section 1 reste la mesure de l'état antérieur, à sa date ; sa phrase « un zoom n'a déclenché aucune ressource supplémentaire » y était vraie du fait du chargement monolithique, et ne décrit plus le service actuel.

Ce que cette section établit, et ce qu'elle n'établit pas : les deux commandes répondent, déplacent la caméra dans le sens attendu, ne dérivent pas en rotation, et déclenchent un chargement de tuiles cohérent avec une diffusion hiérarchique. Elle ne mesure ni la fluidité perçue, ni le délai jusqu'à la première image utile après un cran, ni le comportement sur un appareil mobile ou un réseau lent ; le protocole de ces trois points est celui de la section 5.

## 5. Lecture et limites

- Le contraste observé porte d'abord sur le mode de livraison : un GLB monolithique dans le viewer public, contre un ensemble de tuiles hiérarchisées dans le prototype.
- Le délai de première visibilité et la durée de chargement complet sont deux métriques distinctes. Une mesure robuste doit aussi fixer le viewport, la caméra, la machine, le cache, la connexion et la définition de « visible » et « complet ».
- La heap JavaScript n'est pas la mémoire totale du processus : il faut relever séparément RAM, mémoire GPU et ressources réseau.
- Un maillage détaillé ou un rendu visuellement plausible ne prouve pas l'exactitude du terrain. Il faut des métadonnées, un CRS et un datum vertical explicites, ainsi que des points de contrôle indépendants.
- Le prototype ne constitue pas une comparaison contrôlée ni une validation métier. Aucune capture, donnée ou référence métier privée n'est publiée dans cette note.

Pour une comparaison reproductible, répéter chaque scénario avec cache froid puis chaud, garder une caméra et un viewport fixes, enregistrer les requêtes et leurs tailles, relever le temps jusqu'à la première image utile et jusqu'à stabilisation, puis répéter depuis un second angle. Une absence de régression des commandes se mesure de la même façon, par l'état de caméra relevé avant et après chaque geste plutôt que par le seul constat que la scène a bougé : c'est ce que fait la section 4. Présenter les résultats comme des observations de l'environnement testé, pas comme des garanties de service.

## Référence pédagogique

Le carnet [`3D-10-SIG-3D-Tiles-Python.ipynb`](../../MyIA.AI.Notebooks/GenAI/3D/10-SIG-3D-Tiles-Python.ipynb) explique les rôles différents de WMS, WMTS, services de terrain et 3D Tiles, et montre le sous-échantillonnage d'une grille synthétique. Il indique explicitement que cette simulation n'est ni un format 3D Tiles ni une mesure réseau.
