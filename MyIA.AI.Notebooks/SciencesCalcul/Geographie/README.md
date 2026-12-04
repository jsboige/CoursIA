---
pagetitle: "Géographie — la carte comme calcul contrôlé"
---

[↑ Parcours de notebooks](../../README.md)

Que fait une carte au calcul ? Un système d'information géographique (SIG) ne « dessine » pas la Terre : il la **projette** — il choisit une manière de poser une surface courbe sur un plan, et chaque choix déforme quelque chose (des angles, des surfaces, des distances) pour en préserver un autre. Cette série apprend à **mesurer** ces déformations plutôt qu'à les subir : on projette les mêmes coordonnées dans plusieurs systèmes, on compare ce que chaque projection dit de la superficie et de l'écart d'une ligne, et on contrôle le résultat par une voie indépendante. Là où [Physique](../../Physique/README.md) contrôle un modèle du monde, la géographie contrôle un modèle d'une **carte** : la question n'est pas « le territoire est-il bien là ? » mais « le chiffre que la carte affiche est-il honnête à son échelle ? ».

## Méthode — le contrat des cinq points

Chaque carnet suit le même contrat que les autres séries du hub :

1. **Modèle** — il énonce les hypothèses (système de coordonnées de référence, zone de l'étude, résolution des données, unité retenue).
2. **Calcul** — il implémente la transformation à partir de l'outil réel (pyproj, GeoPandas), pour qu'on voie ce qu'il fait.
3. **Contrôle indépendant** — il compare le résultat à une voie qui ne partage pas son code : une mesure géodésique face à une mesure planaire, une superficie calculée sur la surface de la Terre face à une aire sur la projection.
4. **Contre-témoin** — il construit une variante volontairement défaillante (mauvais code EPSG, projection ignorée) et montre qu'elle est réfutée.
5. **Statut** — il sépare par écrit ce qui est **mesuré** dans le carnet, ce qui est **cité** d'une source (ODbL, documentation EPSG), et ce qui reste **ouvert** — au premier chef, les choix de projection que la carte n'impose pas.

## Le plan de la série — cinq carnets

| Carnet | Sujet | Outils |
|---|---|---|
| [SIG-01 — Projections et systèmes de référence](SIG-01-Projections-Systemes-Reference-Python.ipynb) | WGS 84 (géographique, degrés) face à Lambert-93 (projectée, mètres) : transformer des coordonnées, mesurer l'étirement des surfaces (conforme face à équivalente), l'écart géodésique/planaire à l'échelle de la France, l'effet de la simplification du contour. | pyproj, GeoPandas |
| SIG-02 — Vecteur, jointure et cartographie | À venir : charger une couche vectorielle, la transformer, la joindre à une table d'attributs, la cartographier. | GeoPandas, folium |
| SIG-03 — Analyse spatiale et accessibilité | À venir : buffer, proximité, mesure d'accessibilité à partir de données vectorielles. | GeoPandas |
| SIG-04 — Raster et relief | À venir : lecture d'un MNT (RGE ALTI, IGN), extraction de profils, calculs de pente. | rasterio, GeoPandas |
| SIG-05 — Diffusion | À venir : cartographie web, services WMS/WMTS. | folium, GeoPandas |

Le jumeau C# (NetTopologySuite, issue [#27240](https://github.com/jsboige/CoursIA/issues/27240)) sera évalué au carnet 2, quand le vocabulaire vectoriel sera posé. Les carnets 3D-09/10/11 (SIG 3D-Tiles) restent dans la série GenAI/3D, en consommateurs de ces bases.

## Sources et licences

| Source | Contenu consulté | Licence | Fraîcheur retenue |
|---|---|---|---|
| [Contours administratifs — data.gouv.fr](https://www.data.gouv.fr/fr/datasets/r/683424e996857155175d4f68/) | contours des départements français, simplifiés 1000 m et 100 m (GeoJSON) | Open Database License (ODbL) — attribution requise | jeu épinglé `2026/` (identifiant stable du dépôt S3) |

Les données sont téléchargées par URL stable et mises en cache **hors du dépôt** ; aucune géométrie n'est committée. L'attribution ODbL est écrite dans chaque carnet qui consomme ces données.

## Installation — pratique, tous niveaux

```bash
python -m venv .venv-geographie
source .venv-geographie/bin/activate
pip install -r MyIA.AI.Notebooks/SciencesCalcul/Geographie/requirements.txt
python -m ipykernel install --user --name coursia-geographie --display-name "Python — Géographie"
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Geographie/SIG-01-Projections-Systemes-Reference-Python.ipynb
```

Sous Windows, activer l'environnement avec `.\.venv-geographie\Scripts\Activate.ps1`. Les [commandes communes](../../../docs/reference/common-commands.md) complètent l'aide à l'environnement. Le SIG-01 ne demande ni GPU ni réseau au-delà du téléchargement initial des contours (mis en cache).

## Statut et gouvernance

- Un carnet ne se déclare livré qu'exécuté de bout en bout, avec ses sorties réelles committées.
- Les totaux de la série et du dépôt appartiennent à la régénération automatique du catalogue ; ce README ne les recopie pas.
- Le plan des cinq carnets est l'hypothèse de nommage consignée dans l'issue [#29879](https://github.com/jsboige/CoursIA/issues/29879) ; il est corrigeable avant la première PR.

[Retour aux notebooks](../../README.md) · [Catalogue du dépôt](../../../COURSE_CATALOG.generated.md) · [Licence](../../../LICENSE)
