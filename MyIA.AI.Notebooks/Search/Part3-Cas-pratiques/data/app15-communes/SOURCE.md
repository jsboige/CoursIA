# Centroïdes des communes pour App-15

`centroides.csv` est un extrait dérivé du jeu [Contours administratifs](https://www.data.gouv.fr/datasets/contours-administratifs/), publié par **data.gouv.fr** à partir notamment d'[Admin Express de l'IGN](https://geoservices.ign.fr/adminexpress). Le jeu est diffusé sous [licence ODbL 1.0](https://opendatacommons.org/licenses/odbl/1-0/) : attribution à data.gouv.fr et aux producteurs des données sources, dont l'IGN. Le CSV est lui-même diffusé sous ODbL 1.0.

- Jeu : `683424e996857155175d4f68`.
- Ressource : [Communes 2026, contours généralisés à 100 m, GeoJSON GZ](https://www.data.gouv.fr/api/1/datasets/r/9509ed86-668a-4131-b6e9-142bdc3eb0ec), identifiant `9509ed86-668a-4131-b6e9-142bdc3eb0ec`.
- SHA-256 du fichier GZ téléchargé : `4530cbf87a3af387c2da95935376f74b93eabd0a7595eacc5b7e0ed94a0b3778` (8 237 354 octets). Le contrôle de cette empreinte permet de détecter un remplacement éventuel de la ressource distante.
- Coordonnées : colonnes `latitude_wgs84` puis `longitude_wgs84`, en degrés décimaux WGS84 (EPSG:4326), 10 chiffres après la virgule décimale. Le code INSEE est une **chaîne** pour conserver les zéros initiaux. CSV UTF-8, séparateur virgule, première ligne d'en-tête.

Pour chaque code INSEE, on transforme l'ensemble du polygone ou multipolygone, y compris les îlots, en Lambert-93 (EPSG:2154), on calcule son centroïde géométrique dans ce système métrique, puis on le transforme en WGS84. Le résultat est le centre de la géométrie administrative généralisée, **pas l'emplacement d'une mairie, d'un stade ou d'une équipe réelle**. Les codes `75056`, `69123` et `13055` désignent les communes entières de Paris, Lyon et Marseille, non leurs arrondissements municipaux. Les équipes du carnet sont fictives.

## Reproduction

La recette suivante a été vérifiée avec Python 3.12.14, Shapely 2.2.0 et pyproj 3.8.0. Elle télécharge la ressource, contrôle l'empreinte, sélectionne les 12 communes et écrit le CSV dans le répertoire courant. `always_xy=True` impose l'ordre longitude, latitude aux transformations.

```bash
python -m pip install 'shapely==2.2.0' 'pyproj==3.8.0'
python - <<'PY'
import csv
import gzip
import hashlib
import json
from urllib.request import urlopen

from pyproj import Transformer
from shapely.geometry import shape
from shapely.ops import transform

url = 'https://www.data.gouv.fr/api/1/datasets/r/9509ed86-668a-4131-b6e9-142bdc3eb0ec'
expected = '4530cbf87a3af387c2da95935376f74b93eabd0a7595eacc5b7e0ed94a0b3778'
with urlopen(url, timeout=120) as response:
    compressed = response.read()
assert hashlib.sha256(compressed).hexdigest() == expected, 'Ressource modifiée'
features = json.loads(gzip.decompress(compressed))['features']
codes = ['75056', '13055', '69123', '59350', '33063', '44109',
         '06088', '31555', '35238', '67482', '34172', '51454']
selected = {f['properties']['code']: f for f in features
            if f['properties']['code'] in codes}
assert set(selected) == set(codes)
to_lambert = Transformer.from_crs(4326, 2154, always_xy=True).transform
to_wgs84 = Transformer.from_crs(2154, 4326, always_xy=True).transform
with open('centroides.csv', 'w', encoding='utf-8', newline='') as output:
    writer = csv.writer(output, lineterminator='\n')
    writer.writerow(['code_insee', 'commune', 'latitude_wgs84', 'longitude_wgs84'])
    for code in codes:
        feature = selected[code]
        centroid = transform(to_lambert, shape(feature['geometry'])).centroid
        point = transform(to_wgs84, centroid)
        writer.writerow([code, feature['properties']['nom'],
                         f'{point.y:.10f}', f'{point.x:.10f}'])
PY
```

Pour le calendrier à six équipes affiché dans les deux carnets d'origine, la formule historique de Haversine, avec troncature de chaque distance au kilomètre, donne 7 390 km avec les coordonnées initiales et 7 395 km avec ces centroïdes. Les 15 rencontres sont fixes pour ce calcul : cet écart ne démontre aucun changement de calendrier optimal. Dans un round-robin simple où chaque paire joue une fois et où la distance est symétrique, la somme de ces distances est identique pour tous les calendriers admissibles. Ce calcul ne représente ni distances routières ni déplacements entre stades.
