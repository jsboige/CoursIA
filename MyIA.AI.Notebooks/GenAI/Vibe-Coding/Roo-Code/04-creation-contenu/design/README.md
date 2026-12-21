# Design graphique avec Roo — Le bleu du bouton convient-il au texte ?

[↑ Création de contenu](../README.md) · [Passer à la retouche d’image →](../multimedia/README.md)

Sur une affiche de boulangerie, un bleu vif attire le regard vers la date du prochain atelier. En réduisant l’affiche à la largeur d’un téléphone, vous distinguez toujours très bien la touche de bleu. Pour lire la date, en revanche, vous devez agrandir l’image.

La couleur a bien attiré votre attention. Que faudrait-il changer pour que vous puissiez aussi lire l’information ? Cet atelier permet de passer d’une impression à une demande de révision précise. Vous allez confier à Roo deux propositions de composition, attribuer un rôle à chaque couleur et contrôler le contraste du texte.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour esquisser**, partez d’une phrase que le public doit pouvoir retrouver sur l’affiche.
- **Pour choisir les couleurs**, essayez les associations du tableau sur un même fond.
- **Pour justifier une révision**, reproduisez le calcul puis remettez l’affiche à sa taille de lecture.

## Parcours principal — Découverte

| Étape | Support | Ce qu'on y apprend | Question à trancher |
|---|---|---|---|
| Hiérarchiser | [Principes du design](principes-design.md) | Se servir de l’alignement, des blancs et de la taille des caractères pour grouper les informations. | Que lit-on juste après le titre ? |
| Attribuer les couleurs | [Palettes proposées](palette-couleurs.md) | Passer d’une harmonie à des couples texte et fond. | Quelle couleur peut porter la date ? |
| Éprouver le résultat | [Exemple de site vitrine](../site-web-simple/README.md) | Retrouver la hiérarchie sur une page qui change de largeur. | La prochaine action reste-t-elle visible et lisible ? |

### Donner un ordre de lecture à Roo

Écrivez le titre « Mon premier pain », une date fictive, le lieu et la mention « Demander le programme ». Décidez si vous cherchez à faire retenir la date ou à faire découvrir l’activité. Demandez ensuite deux compositions qui utilisent exactement les mêmes mots.

> Dans la première version, commence par la date. Dans la seconde, commence par le geste que l’on apprendra. Décris la position et la taille relative des éléments, les espaces à laisser et la fonction des couleurs. Explique comment réunir la date et le lieu quand le format devient étroit.

Dessinez les deux versions sans couleur. Remettez-les à un lecteur et demandez-lui de retrouver le lieu. Si la date et le lieu semblent appartenir à deux événements distincts, rapprochez-les avant de changer de police. Une petite distance entre eux peut suffire à les faire lire ensemble.

## Installation — Du croquis à l’écran

Une feuille et un crayon suffisent pour la composition. Reproduisez ensuite un titre, une date et un bouton dans l’éditeur graphique de votre choix. Vous pouvez aussi modifier provisoirement les couleurs d’une page dans l’inspecteur du navigateur. Les guides fournissent des exemples de consignes et des codes couleur. Le croquis reste à réaliser.

Pour le calcul ci-dessous, utilisez Python 3 sans paquet supplémentaire. Choisissez des aplats opaques en sRGB. Sur une photographie ou un dégradé, le fond change sous les lettres et il faudra examiner les endroits où elles se distinguent le moins.

## Approfondissements — Mesurer un couple de couleurs

Reprenez la première palette du [guide des couleurs](palette-couleurs.md). Le bleu vif sert d’accent. Essayez de l’employer tour à tour pour la date et pour le fond du bouton.

| Texte | Fond | Rapport de contraste approximatif |
|---|---|---:|
| Bleu marine `#2C3E50` | Gris clair `#ECF0F1` | 9,57 à 1 |
| Bleu vif `#3498DB` | Gris clair `#ECF0F1` | 2,75 à 1 |
| Blanc `#FFFFFF` | Bleu vif `#3498DB` | 3,15 à 1 |

Pour du texte courant de taille ordinaire, le [critère 1.4.3 des WCAG 2.2](https://www.w3.org/TR/WCAG22/#contrast-minimum) fixe au niveau AA un minimum de 4,5 à 1. Dans ces conditions, le blanc sur le bouton bleu reste sous le seuil. Essayez de garder le bleu vif pour un motif décoratif et de placer le texte du bouton sur un fond marine.

```python
def luminance(couleur):
    def lineariser(octet):
        x = int(octet, 16) / 255
        return x / 12.92 if x <= 0.04045 else ((x + 0.055) / 1.055) ** 2.4

    code = couleur.lstrip("#")
    r, v, b = (lineariser(code[i:i+2]) for i in (0, 2, 4))
    return 0.2126 * r + 0.7152 * v + 0.0722 * b

def contraste(texte, fond):
    sombre, clair = sorted((luminance(texte), luminance(fond)))
    return (clair + 0.05) / (sombre + 0.05)

for texte, fond in [("#2C3E50", "#ECF0F1"), ("#3498DB", "#ECF0F1"),
                    ("#FFFFFF", "#3498DB"), ("#FFFFFF", "#2C3E50")]:
    rapport = contraste(texte, fond)
    print(texte, fond, round(rapport, 2), rapport >= 4.5)
```

Le test porte sur le rapport avant arrondi. Changez maintenant la part du bleu dans l’affiche selon la suggestion de répartition 60-30-10 du guide. Tant que les couleurs sous les lettres restent identiques, le contraste calculé ne bouge pas. La surface occupée par une couleur joue sur la composition, le couple de couleurs sur la lisibilité locale.

## Pour aller plus loin — Recherche

Transposez le projet à une pâtisserie qui souhaite un logo bordeaux `#7D1935` sur un fond beige `#F2D6BD`. Calculez le contraste, puis comparez deux esquisses, l’une avec un fouet et une toque, l’autre avec un seul de ces motifs. Réduisez-les à la taille d’une icône. Quel détail disparaît le premier ?

Le critère cité plus haut comporte une exception pour le texte des logotypes. Gardez donc deux questions distinctes. Reconnaît-on la marque à petite taille ? Peut-on lire les horaires ordinaires imprimés à côté ? Demandez à Roo une critique qui décrive pour chacune le problème observé et une seule modification à essayer.

## Ressources — Tous niveaux

- [Construire un message autour d’une action](../contenu-marketing/README.md)
- [Définition de la luminance relative](https://www.w3.org/TR/WCAG22/#dfn-relative-luminance)
- [Composants de page à adapter](../demo-1-web/ressources/composants-web.md)
