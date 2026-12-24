---
pagetitle: "Géographie — la carte comme calcul contrôlé"
---

[↑ Parcours de notebooks](../../README.md) · [↑ Sciences et calcul](../README.md)

Que fait une carte au calcul ? Un système d'information géographique (SIG) ne « dessine » pas la Terre : il la **projette** — il choisit une manière de poser une surface courbe sur un plan, et chaque choix déforme quelque chose (des angles, des surfaces, des distances) pour en préserver un autre. Cette série apprend à **mesurer** ces déformations plutôt qu'à les subir : on projette les mêmes coordonnées dans plusieurs systèmes, on compare ce que chaque projection dit de la superficie et de l'écart d'une ligne, et on contrôle le résultat par une voie indépendante. Là où [Physique](../Physique/README.md) contrôle un modèle du monde, la géographie contrôle un modèle d'une **carte** : la question n'est pas « le territoire est-il bien là ? » mais « le chiffre que la carte affiche est-il honnête à son échelle ? ».

## Comment lire ce README — Découverte

- **Vous découvrez** : commencez par SIG-01, le point d'entrée de la série. Il pose le vocabulaire (système géographique, système projeté, projection conforme ou équivalente) que les deux carnets suivants emploient sans le redéfinir.
- **Vous approfondissez** : SIG-02, puis SIG-03, puis SIG-04, puis SIG-05, dans cet ordre. SIG-02 passe de la géométrie à la donnée attributaire (joindre, classer, agréger) ; SIG-03 passe de la carte à la décision (mesurer un accès, puis choisir où placer des sites) ; SIG-04 passe du vecteur au raster (lire un MNT, en extraire un profil, calculer une pente) ; SIG-05 passe de l'analyse à la diffusion (servir une carte web et mesurer ce que la projection déforme). La colonne « Prérequis » du tableau dit ce qu'il faut avoir lu avant chaque carnet.
- **Vous cherchez les liens avec les autres séries** : la section « Approfondissements » indique où retrouver ailleurs dans le dépôt les solveurs et les produits altimétriques que cette série emploie ou annonce.

## Méthode — le contrat des cinq points

Chaque carnet suit le même contrat que les autres séries du hub :

1. **Modèle** — il énonce les hypothèses (système de coordonnées de référence, zone de l'étude, résolution des données, unité retenue).
2. **Calcul** — il implémente la transformation à partir de l'outil réel (pyproj, GeoPandas), pour qu'on voie ce qu'il fait.
3. **Contrôle indépendant** — il compare le résultat à une voie qui ne partage pas son code : une mesure géodésique face à une mesure planaire, une superficie calculée sur la surface de la Terre face à une aire sur la projection.
4. **Contre-témoin** — il construit une variante volontairement défaillante (mauvais code EPSG, projection ignorée) et montre qu'elle est réfutée.
5. **Statut** — il sépare par écrit ce qui est **mesuré** dans le carnet, ce qui est **cité** d'une source (ODbL, documentation EPSG), et ce qui reste **ouvert** — au premier chef, les choix de projection que la carte n'impose pas.

## Parcours principal — cinq carnets

| Carnet | Ce qu'on y apprend | Prérequis | Outils |
|---|---|---|---|
| [SIG-01 — Projections et systèmes de référence](SIG-01-Projections-Systemes-Reference-Python.ipynb) | **Mesurer ce qu'une projection déforme.** Transformer une coordonnée entre WGS 84 (degrés) et Lambert-93 (mètres), et retour ; comparer l'aire d'un département en projection conforme et en projection équivalente ; chiffrer l'écart entre distance planaire et distance géodésique à l'échelle de la France ; voir ce que la simplification d'un contour (1000 m face à 100 m) change au périmètre, à l'aire et à la topologie. Le contre-témoin lit une aire en degrés carrés comme des mètres carrés et se trompe de plusieurs ordres de grandeur. | Python et pandas élémentaires ; aucune notion de SIG n'est supposée. | pyproj, GeoPandas, Matplotlib |
| [SIG-02 — Vecteur, jointure et cartes honnêtes](SIG-02-Vecteur-Jointure-Choroplethe-Python.ipynb) | **Trois décisions qui font mentir une carte bien dessinée : la clé, la classe, le niveau.** Joindre les contours 2026 aux populations de référence 2023 et compter les clés qui ne se joignent pas, en les rangeant en deux familles nommées (niveau, couverture) ; voir le classement changer de nature entre effectif et densité ; découper la même densité en quantiles, intervalles égaux et seuils naturels, et compter les départements dont la classe dépend du découpage ; agréger la même population à la commune, à l'EPCI et au département (problème de l'unité spatiale modifiable). | SIG-01 (systèmes de référence, aire en projection équivalente) ; jointures pandas. | GeoPandas, mapclassify, Matplotlib |
| [SIG-03 — Accessibilité aux équipements et localisation optimale](SIG-03-Accessibilite-Equipements-Localisation-Python.ipynb) | **Trois distances à un équipement, et laquelle on décide.** Sur les maternités de Corse : reproduire la distance à vol d'oiseau du fichier INSEE depuis la base permanente des équipements au lieu de la croire sur parole ; mesurer, seuil par seuil, l'écart entre vol d'oiseau, route et durée ; voir ce qu'un tampon ou un diagramme de Voronoï laisse croire ; puis résoudre exactement un p-médian (où placer k maternités nouvelles), contrôlé par énumération exhaustive pour k ≤ 2 et comparé à l'heuristique gloutonne. Le modèle dit *où* en distance euclidienne ; le rapport route / vol d'oiseau mesuré plus haut dit de combien la route allonge ce chiffre, et le routage des sites nouveaux reste ouvert. | SIG-01 et SIG-02 ; notions d'optimisation linéaire en nombres entiers (voir « Approfondissements »). | GeoPandas, PyArrow, SciPy, OR-Tools |
| [SIG-04 — Raster et relief](SIG-04-Raster-Relief-Python.ipynb) | **Un MNT n'est pas une carte : c'est une grille.** Lire le RGE ALTI 5 m de l'IGN en GeoTIFF, en contrôler le profil (CRS, résolution, emprise, valeurs valides) avant tout calcul, en extraire le profil d'un transect ; calculer la pente (méthode de Horn, en degrés et en pourcent, bord de grille exclu) et l'estompage du relief, puis contrôler la pente par une boucle explicite qui ne partage pas son code avec la version vectorisée — l'accord porte sur les poids et l'échelle de la fenêtre 3 × 3, l'orientation est vérifiée séparément par une rampe d'altitude connue ; mesurer ce que la résolution change au résultat (5 m, 10 m, 20 m par moyenne de blocs). L'aller-retour pyproj vérifie l'inverse de la transformation de projection, pas l'exactitude du géoréférencement — qui reste ouverte. Le contre-témoin ouvre la couche voisine « qualité » et la réfute par inspection, avant tout calcul — cinq codes entiers, trois bandes d'image, une plage de valeurs sans unités. | SIG-01 (systèmes de référence, mètres et degrés). | rasterio, NumPy, pyproj, Matplotlib |
| [SIG-05 — Diffusion : carte web et Web Mercator](SIG-05-Diffusion-Web-Mercator-Python.ipynb) | **Diffuser une carte, et dire ce que la projection déforme.** Lire les capacités du service WMTS de l'IGN (761 couches, 63 grilles), en déduire la grille Web Mercator réellement servie — origine `± R × π`, tuile de 256 px, matrice en `2^z` — et la vérifier par une voie indépendante (boîte d'une tuile déduite des capacités, puis de la formule : écart de 1,4 × 10⁻⁸ m) ; consommer le service jusqu'aux trois tuiles réellement servies, fond de plan IGN, imagerie aérienne IGN et tuile OpenStreetMap de la même case ; publier une carte lisible par un navigateur (folium : fond OSM, deux couches WMTS, contours vectoriels, contrôle de couches) et la contrôler dans son fichier même ; puis mesurer ce que la projection gonfle — l'inflation d'aire `1 / cos²φ` confrontée à une mesure géodésique, une seconde mesure par l'allongement du méridien, le contre-témoin de la plate carrée, la limite de grille à 85,05112878° et l'écart sphère / ellipsoïde. | SIG-02 (lecture de données géographiques) ; notions de projection (SIG-01). | folium, GeoPandas, pyproj, Matplotlib |

Chacun des cinq carnets livrés comporte trois exercices non résolus et se termine par une cellule de statut qui sépare ce qui est mesuré, ce qui est cité et ce qui reste ouvert ; ses sorties committées correspondent à une exécution réelle.

Le jumeau C# (NetTopologySuite, issue [#27240](https://github.com/jsboige/CoursIA/issues/27240)) a fait l'objet d'une première évaluation dans la section 6 de SIG-02 : elle est **rapportée** depuis la documentation des bibliothèques .NET et non exécutée, aucun carnet .NET de la série n'ayant encore tourné. Les carnets 3D-09/10/11 (SIG 3D-Tiles) restent dans la série GenAI/3D, en consommateurs de ces bases.

## Approfondissements

- **Le solveur de SIG-03.** Le p-médian et la couverture maximale sont des programmes linéaires en nombres entiers. [Search-09 — Programmation linéaire](../../Search/Part1-Foundations/Search-09-LinearProgramming-Python.ipynb) en pose le cadre (simplexe, problème du transport, PLNE ; son jumeau C# passe par OR-Tools), et [Search-12 — Branch-and-bound et qualité de borne](../../Search/Part1-Foundations/Search-12-BranchAndBound-Borne-LP-Python.ipynb) compare trois méthodes exactes (programmation dynamique, branch-and-bound avec borne LP, MILP) sur le sac à dos 0-1 et mesure quand la borne LP cesse de discriminer : c'est ce mécanisme qui permet à un solveur exact de certifier l'optimum que SIG-03 oppose au glouton. Le parcours complet est dans [Search — Fondations](../../Search/Part1-Foundations/README.md).
- **Le relief avant SIG-04.** La série [GenAI/3D](../../GenAI/3D/README.md) traite déjà des produits altimétriques : distinguer MNS et MNT et mesurer l'effet d'une interpolation (Gen3D-09), superposer raster, image et emprises dans un repère commun (Gen3D-10), qualifier un MNT réel en séparant le géoréférencement horizontal démontré de la précision altimétrique non certifiée (Gen3D-11).
- **Le même contrat ailleurs.** [Physique](../Physique/README.md) applique le contrat des cinq points à des modèles du monde plutôt qu'à des modèles de carte ; [Échelles](../Physique/Echelles/README.md) y pratique la même discipline des unités que SIG-01 sur les degrés et les mètres.

## Sources et licences

| Source | Contenu consulté | Licence | Fraîcheur retenue |
|---|---|---|---|
| [Contours administratifs — data.gouv.fr](https://www.data.gouv.fr/fr/datasets/683424e996857155175d4f68/) | contours des départements et des communes français, simplifiés 1000 m et 100 m (GeoJSON) | Open Database License (ODbL) — attribution requise | jeu épinglé `2026/` (identifiant stable du dépôt S3) ; dernière mise à jour des données au 4 mai 2026 |
| [Fond de carte OpenStreetMap](https://operations.osmfoundation.org/policies/tiles) | tuiles raster du fond de carte, servies par `tile.openstreetmap.org` | Open Database License (ODbL) — mention « © les contributeurs d'OpenStreetMap » obligatoire ; politique de tuiles : URL exacte, `User-Agent` identifiable, pas de téléchargement massif, cache d'au moins sept jours | tuiles de la case (32, 22) au niveau 6, consultées le 24 décembre 2026 (SIG-05) |
| [Géoplateforme — WMTS Géoplateforme](https://cartes.gouv.fr/aide/fr/guides-utilisateur/utiliser-les-services-de-la-geoplateforme/diffusion/wmts/) | capacités du service et tuiles servies : fond de plan `GEOGRAPHICALGRIDSYSTEMS.PLANIGNV2` et imagerie aérienne `HR.ORTHOIMAGERY.ORTHOPHOTOS` | Licence Ouverte 2.0 — mention de paternité obligatoire (source et date de dernière mise à jour) | capacités et tuiles consultées le 24 décembre 2026 (SIG-05) ; page de diffusion modifiée le 31 août 2026, page « Limites d'usage des API » du 17 décembre 2026 |
| [Populations de référence — INSEE, via data.gouv.fr](https://www.data.gouv.fr/fr/datasets/67e34386efc54deb6b388bac/) | trois mesures de population par niveau géographique (commune, arrondissement, département, région), millésime 2023 | Licence Ouverte 2.0 | jeu épinglé `67e34386efc54deb6b388bac` ; récupéré au plus tard le 5 décembre 2026 (SIG-02) |
| [Base permanente des équipements 2025 — INSEE](https://www.insee.fr/fr/statistiques/fichier/8217525/BPE25.parquet) | fichier-détail des équipements, dont les maternités et leurs coordonnées (Parquet) | Licence Ouverte 2.0 | récupéré au plus tard le 5 décembre 2026 (SIG-03) |
| [Localisation et accès de la population aux équipements — INSEE, via data.gouv.fr](https://www.data.gouv.fr/fr/datasets/67fe0fe2423db9c4a05d8ced/) | région Corse, millésime 2025 (ressource `donnees_2025_reg94.parquet`) : distance routière et durée d'accès par carreau habité, calculées par le distancier Metric-OSRM | Licence Ouverte 2.0 ; citation obligatoire : « Sources : Insee, base permanente des équipements, distancier Metric-OSRM, © les contributeurs d'OpenStreetMap et du projet OSRM » | jeu épinglé `67fe0fe2423db9c4a05d8ced` ; récupéré au plus tard le 5 décembre 2026 (SIG-03) |
| [RGE ALTI 5 m — IGN, via data.gouv.fr](https://www.data.gouv.fr/fr/datasets/rge-alti-r/) | modèle numérique de terrain, altitude normale, résolution 5 m : extrait GeoTIFF de 2 km × 2 km en Lambert-93, servi par le WMS Geoplateforme (`ELEVATION.ELEVATIONGRIDCOVERAGE.HIGHRES`) | Licence Ouverte / Open Licence 2.0 — attribution obligatoire (« IGN — RGE ALTI ») | jeu `rge-alti-r` ; extrait lu le 24 décembre 2026 (SIG-04) |

Les données sont téléchargées par URL stable et mises en cache **hors du dépôt** ; aucune géométrie ni table dérivée n'est committée. L'attribution est écrite dans chaque carnet qui consomme ces données, avec la méthode qui borne la date de récupération.

## Installation — pratique, tous niveaux

```bash
python -m venv .venv-geographie
source .venv-geographie/bin/activate
pip install -r MyIA.AI.Notebooks/SciencesCalcul/Geographie/requirements.txt
python -m ipykernel install --user --name coursia-geographie --display-name "Python — Géographie"
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Geographie/SIG-01-Projections-Systemes-Reference-Python.ipynb
```

Sous Windows, activer l'environnement avec `.\.venv-geographie\Scripts\Activate.ps1`. Les [commandes communes](../../../docs/reference/common-commands.md) complètent l'aide à l'environnement. Aucun carnet ne demande de GPU. Le réseau ne sert qu'au premier téléchargement des données, mises en cache ensuite : les contours pour SIG-01 et SIG-02, les populations pour SIG-02, et pour SIG-03 les contours, une table des types d'équipements et deux fichiers Parquet de l'INSEE, que PyArrow lit en ne chargeant que ce que le carnet demande ; pour SIG-04, deux extraits GeoTIFF du RGE ALTI 5 m servis par le WMS Geoplateforme (le MNT et la couche « qualité » du contre-témoin) ; pour SIG-05, les capacités du service WMTS de l'IGN, les tuiles réellement servies (plan, imagerie aérienne, fond OpenStreetMap) et les contours administratifs à 1000 m.

## Statut et gouvernance

- Un carnet ne se déclare livré qu'exécuté de bout en bout, avec ses sorties réelles committées.
- Les totaux de la série et du dépôt appartiennent à la régénération automatique du catalogue ; ce README ne les recopie pas.
- Le plan des cinq carnets est l'hypothèse de nommage consignée dans l'issue [#29879](https://github.com/jsboige/CoursIA/issues/29879) ; SIG-01 à SIG-05 l'ont suivie.

[Retour aux notebooks](../../README.md) · [Catalogue du dépôt](../../../COURSE_CATALOG.generated.md) · [Licence](../../../LICENSE)
