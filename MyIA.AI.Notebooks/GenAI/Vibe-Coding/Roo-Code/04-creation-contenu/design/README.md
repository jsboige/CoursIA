# 🎨 Assistance au Design Graphique avec Roo

## Introduction

Ce guide vous montre comment utiliser Roo pour vous assister dans vos projets de design graphique. Même si Roo ne peut pas créer directement des images, il peut vous aider à conceptualiser, planifier et améliorer vos designs grâce à des conseils experts, des descriptions détaillées et des instructions précises.

## Comment Roo peut vous aider en design graphique

### 1. Conceptualisation et idéation
- Génération d'idées créatives pour vos projets
- Brainstorming de concepts visuels
- Définition de l'identité visuelle d'une marque
- Exploration de différentes directions artistiques

### 2. Principes et théorie du design
- Conseils sur les principes fondamentaux du design
- Explications sur la théorie des couleurs
- Guidance sur la typographie et la hiérarchie visuelle
- Recommandations sur la composition et la mise en page

### 3. Assistance technique
- Suggestions de palettes de couleurs harmonieuses
- Recommandations de combinaisons typographiques
- Conseils sur les dimensions et résolutions adaptées
- Guidance sur l'accessibilité visuelle

### 4. Descriptions pour la génération d'images
- Création de prompts détaillés pour les générateurs d'images IA
- Description précise d'éléments visuels à créer manuellement
- Spécifications techniques pour les designers

### 5. Évaluation et amélioration
- Analyse critique de designs existants
- Suggestions d'améliorations spécifiques
- Identification de problèmes potentiels
- Conseils pour optimiser l'impact visuel

## Comment procéder avec Roo

### Étape 1: Définir clairement votre projet

Commencez par expliquer à Roo le type de design que vous souhaitez créer et son objectif. Plus vous serez précis, plus l'aide sera pertinente.

**Exemple de prompt:**
```
J'ai besoin de créer un logo pour une pâtisserie artisanale nommée "Douceurs d'Antan". 
L'entreprise met l'accent sur les recettes traditionnelles et les ingrédients de qualité. 
Le public cible est composé principalement de personnes de 30 à 60 ans qui apprécient 
les produits authentiques et artisanaux.
```

### Étape 2: Demander des conseils spécifiques

Une fois le contexte établi, demandez à Roo des conseils spécifiques sur les aspects qui vous intéressent.

**Exemple de prompt:**
```
Peux-tu me suggérer une palette de couleurs appropriée pour ce logo de pâtisserie? 
Je recherche quelque chose qui évoque la tradition et la qualité, tout en restant 
moderne et attrayant. Quelles typographies seraient adaptées à ce concept?
```

### Étape 3: Obtenir des descriptions détaillées

Pour la création concrète, demandez à Roo de vous fournir des descriptions détaillées que vous pourrez utiliser vous-même ou transmettre à un designer.

**Exemple de prompt:**
```
Peux-tu me décrire en détail à quoi pourrait ressembler ce logo? 
Inclus des éléments spécifiques, leur disposition, les couleurs exactes (avec codes hexadécimaux), 
et le style typographique. Je veux pouvoir transmettre cette description à un designer graphique.
```

### Étape 4: Évaluer et itérer

Une fois que vous avez créé une première version ou esquisse, vous pouvez demander à Roo de l'évaluer et de suggérer des améliorations.

**Exemple de prompt:**
```
J'ai créé une première version du logo selon tes suggestions. Les couleurs principales 
sont un bordeaux (#7D1935) et un beige doré (#F2D6BD). J'ai utilisé un fouet et une 
toque comme éléments graphiques. Quelles améliorations pourrais-je apporter pour 
renforcer l'impact et la cohérence du design?
```

## Exemples d'utilisation

### Création d'une affiche événementielle

```
Aide-moi à concevoir une affiche pour un festival de musique jazz en plein air. 
L'événement s'appelle "Jazz sous les Étoiles" et aura lieu le 15 août au Parc Municipal. 
Je veux une ambiance nocturne, élégante mais accessible.
```

### Design d'interface utilisateur

```
Je développe une application mobile de méditation. Peux-tu me suggérer une direction 
artistique, une palette de couleurs et des principes de design UI qui favoriseraient 
une sensation de calme et de bien-être? L'application s'adresse principalement aux 
débutants en méditation âgés de 25 à 40 ans.
```

### Création d'une carte de visite

```
J'ai besoin d'une carte de visite pour mon activité de photographe spécialisé en 
portraits et événements. Mon nom est Thomas Dubois, et je veux un design minimaliste 
mais mémorable. Quels éléments, couleurs et typographie me recommandes-tu?
```

## Contrôler les décisions de design

Reprenez la palette de l'affiche de jazz ou de l'interface de méditation. Si vous répartissez les couleurs selon la règle 60–30–10, attribuez d'abord les rôles : fond dominant, surfaces secondaires, accents. Ces proportions guident la composition ; elles ne disent pas si une étiquette est lisible. Vérifiez séparément chaque paire texte–fond réellement utilisée, y compris les boutons et leurs états.

Pour deux couleurs sRGB opaques, normalisez chaque canal sur [0, 1], puis linéarisez-le : `x / 12.92` si `x <= 0.04045`, sinon `((x + 0.055) / 1.055) ** 2.4`. Calculez la luminance avec `0.2126*r + 0.7152*v + 0.0722*b`, puis le rapport `(L_claire + 0.05) / (L_sombre + 0.05)`. Pour du texte ordinaire, comparez au seuil de 4,5:1 **avant** d'arrondir.

Demandez à Roo de mettre en tableau le bleu marine sur fond clair, le bleu d'accent sur fond clair, le blanc sur bleu d'accent et le blanc sur bleu marine. Pour chaque paire, notez son usage, son rapport et la correction retenue si nécessaire. Un logotype ne se juge pas comme le texte courant, mais la date du festival et le libellé d'un bouton ne sont pas des logos. Enfin, ouvrez le rendu en largeur étroite : un contraste suffisant ne garantit ni l'absence de débordement ni une hiérarchie visuelle lisible.

## Mesurer un couple de couleurs

Reprenez la première palette du [guide des couleurs](palette-couleurs.md). Le bleu vif sert d'accent. Essayez de l'employer tour à tour pour la date et pour le fond du bouton.

| Texte | Fond | Rapport de contraste approximatif |
|---|---|---:|
| Bleu marine `#2C3E50` | Gris clair `#ECF0F1` | 9,57 à 1 |
| Bleu vif `#3498DB` | Gris clair `#ECF0F1` | 2,75 à 1 |
| Blanc `#FFFFFF` | Bleu vif `#3498DB` | 3,15 à 1 |

Pour du texte courant de taille ordinaire, le seuil AA est de 4,5 à 1 : dans ces conditions, le blanc sur le bouton bleu reste sous le seuil. Essayez de garder le bleu vif pour un motif décoratif et de placer le texte du bouton sur un fond marine.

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

Le test porte sur le rapport avant arrondi. Changez maintenant la part du bleu dans l'affiche selon la suggestion de répartition 60-30-10 du guide. Tant que les couleurs sous les lettres restent identiques, le contraste calculé ne bouge pas. La surface occupée par une couleur joue sur la composition, le couple de couleurs sur la lisibilité locale.

**Exercice de transposition.** Transposez le projet à une pâtisserie qui souhaite un logo bordeaux `#7D1935` sur un fond beige `#F2D6BD`. Calculez le contraste, puis comparez deux esquisses, l'une avec un fouet et une toque, l'autre avec un seul de ces motifs. Réduisez-les à la taille d'une icône. Quel détail disparaît le premier ? Gardez donc deux questions distinctes : reconnaît-on la marque à petite taille ? Peut-on lire les horaires ordinaires imprimés à côté ? Demandez à Roo une critique qui décrive pour chacune le problème observé et une seule modification à essayer.

## Ressources complémentaires

Pour approfondir vos connaissances en design graphique, consultez les fichiers suivants dans ce répertoire:

- [Principes fondamentaux du design](principes-design.md) - Un guide des principes essentiels du design graphique
- [Palettes de couleurs](palette-couleurs.md) - Des exemples de palettes de couleurs et leur utilisation

## Conclusion

Roo est un assistant précieux pour guider votre processus créatif en design graphique. En combinant ses conseils experts avec votre vision créative, vous pouvez élever significativement la qualité de vos projets de design. N'hésitez pas à expérimenter différentes approches et à demander des conseils spécifiques adaptés à vos besoins particuliers.