> REFERENCE — vivante — dernière révision 2026-12-24

# 3D Tiles — mesures publiques et prototype local

## Objet et périmètre

Cette note distingue deux observations qui ne doivent pas être confondues : le comportement d'un viewer public observé sur une scène publiée, et un prototype local construit pour tester une diffusion hiérarchique. Elles documentent un cas d'usage et un protocole de mesure ; elles ne certifient ni la précision géométrique, ni l'exactitude d'un modèle terrain, ni les performances d'un service en production.

Le carnet pédagogique [3D-10 — SIG web : couches, repères et niveaux de détail](../../MyIA.AI.Notebooks/GenAI/3D/Gen3D-06b-SIG-3D-Tiles-Python.ipynb) reste volontairement autonome et synthétique : il compare des grilles et illustre les niveaux de détail, sans service distant, sans Cesium et sans mesure réseau. Les observations ci-dessous ne sont donc pas des sorties de ce carnet.

## 1. Viewer public — scène monolithique

Lors de l'observation initiale du viewer public, le contenu 3D était servi sous la forme d'un unique fichier `terrain.glb` de 17 337 Ko (environ 16,9 Mio). Le transfert observé durait 23,427 s, sans compression HTTP relevée. L'affichage utile attendait la fin du téléchargement complet. Un zoom n'a déclenché aucune ressource supplémentaire dans les interactions observées. La mémoire heap JavaScript mesurée était de 44 à 45 Mo ; cette mesure ne comprend pas la mémoire GPU où réside le maillage.

Ces chiffres décrivent cette session et ce viewer, pas une propriété générale des viewers 3D. En particulier, l'absence de requêtes additionnelles au zoom concorde avec le chargement monolithique observé ; elle ne prouve pas qu'aucune variante ou ressource n'existe dans d'autres conditions.

## 2. Prototype local — hiérarchie de tuiles

Un prototype local a ensuite servi à vérifier la faisabilité d'un découpage hiérarchique avec CesiumJS 1.135. Sur le jeu d'essai utilisé, 85 tuiles sur 85 étaient prêtes ; la scène affichait 303 457 triangles. Le proxy racine comptait 764 sommets et 1 437 triangles, pour 36 588 octets. La première tuile devenait visible après 6,55 s et le chargement complet était observé après 10,6 s. Les textures GPU représentaient 111 Mo.

Ces valeurs caractérisent une exécution de prototype local et son jeu d'essai. Elles ne sont pas directement comparables au transfert du viewer public : les scènes, les machines, le réseau et les conditions de mesure ne constituent pas un protocole contrôlé commun. Elles montrent qu'une hiérarchie rend possible une première visibilité avant la fin du chargement complet dans ce prototype ; elles ne démontrent pas à elles seules un gain généralisable.

## 3. Comparaison à trois échelles et deux angles

Le prototype local de la section 2 a servi à une comparaison interne, prise en six captures : trois échelles de cadrage — 400 m, 130 m et 38 m — croisées avec deux angles de vue, 0° et 120°. Les six images ont été validées mécaniquement par la fraction de pixels non noirs de chaque rendu, qui vaut de 5,5 % à 11,5 %. Ce contrôle établit que les six canevas ne sont pas restés vides et que les six valeurs restent dans une plage étroite, compatible avec six cadrages d'une même scène. Il n'établit pas ce que chaque cadrage contient. La lecture directe des rendus décrite plus bas montre que, dans les deux vues à 0° les plus rapprochées, la fraction non noire est satisfaite par la surcouche d'état et non par une scène rendue : la formule « chaque capture porte bien une scène rendue » était donc trop forte, et a été retirée.

Une lecture visuelle directe des six rendus du prototype a été faite le 20 décembre 2026 par un agent de la lane `myia-po-2024:CoursIA-2`, sur les images restées hors du dépôt, à leur emplacement privé. Elle porte quatre observations.

- **Les textures ne sont pas lisibles en vue proche.** À 38 m en 0°, le rendu ne montre aucun terrain : l'image est uniformément sombre, hors la surcouche d'état et quelques points isolés. À 38 m en 120°, une bande diagonale de végétation verte et de surfaces grises ou blanches apparaît, mais aucune toiture, fenêtre, volet, cheminée ou rangée de tuiles n'y est identifiable : on lit des fragments de surfaces, pas des objets. À 130 m, les deux vues sont dans le même cas — l'une quasi vide, l'autre réduite à une bande de végétation et de surfaces. Cette lecture ne confirme donc pas, sur les rendus du prototype, la lecture détaillée de l'inspection du 18 novembre 2026 décrite plus bas.
- **Les zones mal reconstruites sont massives.** La scène reconstruite n'occupe qu'une bande étroite, au bas ou au bord du cadre ; tout le reste est vide. Les bords de cette bande sont déchirés, avec des lambeaux détachés, et la bande elle-même est trouée de zones noires entre les éléments. La végétation n'y est pas une canopée continue mais un ensemble de plaques vertes séparées.
- **Le changement d'angle sépare la texture, pas le relief.** Passer de 0° à 120° fait pivoter la bande et modifier la proportion de frondaisons et de surfaces grises dans la texture ; aucune ombre portée, aucun modelé, aucune lecture de volume n'apparaît à aucun des deux angles. Les écarts de teinte entre toits sont compatibles avec la texture de l'orthophoto et ne suffisent pas à établir un relief. La seule image où la scène se lit en détail est la vue à 400 m en 0°, où les toits en tuiles terracotta, la voirie grise et les frondaisons vertes sont discernables : cette lisibilité vient de la texture large de la tuile, non d'un détail géométrique.
- **Les six cadrages ne démontrent pas le raffinement de niveau de détail.** La surcouche d'état est identique sur les six images : 85 tuiles visitées pour 84 affichées, 0 requête b3dm ou tileset (0,00 Mo d'en-têtes), 1 image par seconde, compteur de triangles laissé à « ? », heap JavaScript de 28,7 à 30,5 Mo. Le passage d'un cadrage à l'autre s'est donc fait à l'intérieur d'un état de chargement unique, sans qu'aucune ressource supplémentaire n'ait été demandée : les six images documentent un même jeu de tuiles résident vu de six points de vue, et non un comportement de hiérarchie. Ce que la comparaison établit, c'est le rendu disponible ; la substitution de niveau de détail reste non observée ici.

Le contrôle mécanique établit que les six rendus existent et ne sont pas vides. Il n'établit pas ce qu'ils montrent. La lecture visuelle de la comparaison sur la **référence métier** — lisibilité des textures en vue proche, séparation de la texture et du relief par changement d'angle, zones mal reconstruites — relève de l'inspection du mainteneur du 18 novembre 2026, consignée dans le corps de l'issue #27238 : sur une référence métier privée, en vues générale, intermédiaire et rapprochée puis par changement d'angle, les premières textures floues sont remplacées par des détails nettement plus lisibles, et des rangées de tuiles, cheminées, fenêtres de toit, volets et équipements de façade deviennent discernables. Des câbles sont visibles dans la texture, ce qui ne démontre pas leur reconstruction en volume. La même inspection relève les défauts : contours irréguliers, déformations sur objets fins, végétation amalgamée, trous et découpes aux bords. Cette lecture et celle des six rendus du prototype ne coïncident pas : la seconde ne confirme ni la lisibilité des textures en vue proche, ni l'identification des détails de façade que la première décrit. Les deux sont conservées séparément, et la présente note ne les réconcilie pas.

Les six captures restent hors du dépôt, à l'emplacement privé du prototype, et cette note ne les reproduit pas : le périmètre de l'issue interdit de publier une capture métier, une URL signée ou un nom de quartier. Le présent document déclare donc le protocole, son contrôle mécanique et la lecture directe des rendus, et attribue nommément à l'inspection du mainteneur ce qui relève du jugement visuel sur la référence métier. Aucun fichier de capture, aucun chemin ni aucune coordonnée de l'emplacement privé n'y figure.

## 4. Commandes zoom et pan — ce qui a été éprouvé

Une session de mesure du 4 décembre 2026 éprouve les deux commandes de navigation sur le démonstrateur public (adresse hors dépôt). Le geste est scripté et rejouable : la page est pilotée par Playwright, l'état de caméra est lu dans l'objet global `window.viewer` que la page expose — un `Viewer` Cesium — et la position est convertie en longitude, latitude et hauteur au-dessus de l'ellipsoïde par `Cesium.Cartographic.fromCartesian(camera.positionWC)`. Le canevas mesure 1 249 × 1 001 pixels CSS.

| Geste | Hauteur caméra avant → après | Cap et assiette | Ressources chargées |
|---|---|---|---|
| Molette −600 au centre du canevas | 230 m → 38,12 m | 0° et −70° inchangés | 6 |
| Molette +1 200 | 38,12 m → 103,9 m | inchangés | 8 |
| Glisser horizontal de 200 px | 103,9 m → 103,9 m | inchangés | 12 |
| Un cran de molette −300 depuis une vue à 300 m | 300 m → 85,62 m | inchangés | 11 |
| Second cran −300 | 85,62 m → 25,94 m | inchangés | 13 |
| `camera.zoomIn(50)` | 103,9 m → 56,91 m | inchangés | 11 |

Le glisser déplace la caméra d'une vingtaine de mètres, sans changer sa hauteur. Le cap et l'assiette ne dérivent sur aucun des gestes : le zoom et le pan agissent sur la position, sans rotation parasite. Sur l'ensemble de la première séquence — molette avant, molette arrière, glisser, puis zoom par appel d'API — le compteur de ressources du navigateur passe de 72 à 109. Les deux crans à −300 proviennent d'une seconde session, qui repart d'une vue fixée à 300 m pour isoler un seul cran.

Ce dernier point a changé depuis la section 1. Les ressources chargées par un cran de zoom sont des images PNG de tuiles, sous la forme `tiles/<niveau>/<colonne>/<ligne>.png`, aux niveaux 21 et 22 ; sur le second cran, treize fichiers de 986 à 48 720 octets, dont deux servis par le cache et onze réellement transférés. Le démonstrateur public ne sert donc plus le GLB monolithique décrit en section 1 : à la date de cette mesure, une page d'accueil mène à `/viewer/`, un viewer CesiumJS qui annonce un modèle de 44,0 Mo chargé à la demande, et qui diffuse une hiérarchie de tuiles. La section 1 reste la mesure de l'état antérieur, à sa date ; sa phrase « un zoom n'a déclenché aucune ressource supplémentaire » y était vraie du fait du chargement monolithique, et ne décrit plus le service actuel.

Ce que cette section établit, et ce qu'elle n'établit pas : les deux commandes répondent, déplacent la caméra dans le sens attendu, ne dérivent pas en rotation, et déclenchent un chargement de tuiles cohérent avec une diffusion hiérarchique. Elle ne mesure ni la fluidité perçue, ni le délai jusqu'à la première image utile après un cran, ni le comportement sur un appareil mobile ou un réseau lent ; le protocole de ces trois points est celui de la section 5.

## 5. Lecture et limites

- Le contraste observé porte d'abord sur le mode de livraison : un GLB monolithique dans le viewer public, contre un ensemble de tuiles hiérarchisées dans le prototype.
- Le délai de première visibilité et la durée de chargement complet sont deux métriques distinctes. Une mesure robuste doit aussi fixer le viewport, la caméra, la machine, le cache, la connexion et la définition de « visible » et « complet ».
- La heap JavaScript n'est pas la mémoire totale du processus : il faut relever séparément RAM, mémoire GPU et ressources réseau.
- Un maillage détaillé ou un rendu visuellement plausible ne prouve pas l'exactitude du terrain. Il faut des métadonnées, un CRS et un datum vertical explicites, ainsi que des points de contrôle indépendants.
- Le prototype ne constitue pas une comparaison contrôlée ni une validation métier. Aucune capture, donnée ou référence métier privée n'est publiée dans cette note.
- Les six captures de la section 3 ne démontrent pas le raffinement de niveau de détail : d'un cadrage à l'autre, la surcouche d'état ne compte aucune requête b3dm ou tileset supplémentaire. Elles documentent le rendu disponible, non la substitution de tuiles.

Pour une comparaison reproductible, répéter chaque scénario avec cache froid puis chaud, garder une caméra et un viewport fixes, enregistrer les requêtes et leurs tailles, relever le temps jusqu'à la première image utile et jusqu'à stabilisation, puis répéter depuis un second angle. Une absence de régression des commandes se mesure de la même façon, par l'état de caméra relevé avant et après chaque geste plutôt que par le seul constat que la scène a bougé : c'est ce que fait la section 4. Présenter les résultats comme des observations de l'environnement testé, pas comme des garanties de service.

## 6. Pourquoi la vue proche est illisible — diagnostic

La section 3 décrit ce que montrent les six rendus ; cette section explique ce que ces observations impliquent, sans ajouter de mesure. Trois causes distinctes se superposent, et le tuilage ne traite qu'une d'entre elles.

- **La texture est la source de la lisibilité, pas la géométrie.** À 400 m, les toits en tuiles terracotta, la voirie et les frondaisons se lisent parce que la texture large de la tuile porte cette information. En vue proche, cette même texture ne se dégrade pas : c'est la géométrie qui manque — aucune toiture, fenêtre, volet ou cheminée n'est identifiable à 38 m, et le passage de 0° à 120° fait pivoter la bande sans révéler d'ombre portée ni de modelé. Le relief ne se lit donc pas dans la texture, et la texture ne le remplace pas. Un découpage plus fin du maillage (plus de tuiles, plus de niveaux) ne crée pas le détail absent de la reconstruction : il ne fait que servir plus vite un modèle qui ne contient pas l'information.
- **Les trous et les bords déchirés sont des trous de reconstruction, pas des artefacts d'affichage.** La scène occupe une bande étroite, trouée de zones noires, avec des lambeaux détachés aux bords et une végétation en plaques séparées. Rien dans la surcouche d'état (85 tuiles visitées, 84 affichées, aucune requête supplémentaire d'un cadrage à l'autre) ne suggère un échec de chargement : les tuiles étaient résidentes. Ces zones correspondent donc à des parties de la scène source que la photogrammétrie n'a pas reconstruites ; les combler en interpolation ou en texture donnerait une surface artificiellement complète, ce que l'inspection du 18 novembre 2026 interdisait explicitement.
- **Le contrôle mécanique masquait l'absence de scène.** La fraction de pixels non noirs (5,5 % à 11,5 %) était satisfaite par la surcouche d'état dans les vues à 0° les plus rapprochées. Un seuil de non-vide sur le canevas entier ne distingue pas la scène de l'interface ; le contrôle à reprendre pour toute mesure ultérieure est une fraction non noire mesurée sur la zone de scène hors surcouche, ou une lecture visuelle directe.

Conséquence pour la correction : il n'y a rien à « corriger » dans le viewer ou le tuilage pour rendre la vue proche lisible. La correction possible porte sur la reconstruction elle-même (densité de maillage et résolution de texture des tuiles de détail, sur un secteur où les détails témoins sont présents dans les photos source) — c'est le critère 4 de l'issue #27238, qui exige de quantifier d'abord la réduction du dérivé mobile actuel (triangles, dimensions de textures, poids, géoréférencement) avant de décider un nouveau calcul. Ce critère reste ouvert : il suppose les produits complets et le dérivé, qui sont hors dépôt.

Deux points de l'acceptation restent non mesurés, avec le geste qui les conclurait :

- **Substitution de niveau de détail.** Les six captures de la section 3 documentent un même jeu de tuiles résident vu de six points de vue ; la section 4 montre des tuiles PNG d'imagerie demandées au zoom, pas une substitution de tuiles `b3dm` par niveau. Geste : sur le prototype privé, caméra fixe à 400 m puis passage à 38 m avec le réseau enregistré, relever les requêtes `b3dm` et `tileset` avant/après et le délai jusqu'à la première image utile, cache froid puis chaud.
- **Mobile et réseau lent.** La section 4 a été mesurée sur un poste, cache chaud non contrôlé. Geste : la même session de gestes (zoom −600, pan de 200 px) sous émulation mobile et throttling de réseau, en relevant temps de première image utile et hauteur caméra avant/après chaque geste.

Aucun des deux gestes n'est exécutable depuis le dépôt public : ils portent sur le prototype privé et sur le démonstrateur dont l'adresse reste hors dépôt. Tant qu'ils ne sont pas faits, cette note ne revendique ni raffinement de niveau de détail démontré, ni utilisabilité mobile mesurée.

## Référence pédagogique

Le carnet [`3D-10-SIG-3D-Tiles-Python.ipynb`](../../MyIA.AI.Notebooks/GenAI/3D/Gen3D-06b-SIG-3D-Tiles-Python.ipynb) explique les rôles différents de WMS, WMTS, services de terrain et 3D Tiles, et montre le sous-échantillonnage d'une grille synthétique. Il indique explicitement que cette simulation n'est ni un format 3D Tiles ni une mesure réseau.
