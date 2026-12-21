# Tutoriels GenAI — guides pratiques complémentaires

Ce dossier rassemble des **guides pratiques approfondis** qui complètent les
notebooks de la série [GenAI](../README.md). Là où les notebooks démontrent une
technique pas à pas (cellule par cellule, sortie à l'appui), ces tutoriels
présentent une vue d'ensemble réutilisable : écosystème d'un fournisseur,
patterns d'intégration production, bibliothèques de templates pédagogiques. Ils
se lisent indépendamment ou en parallèle d'un notebook de la série.

## Comment lire ce README — préparer un support de cours

Partez d’un objectif que l’élève doit pouvoir atteindre avec l’image. Pour un schéma de circulation, par exemple, indiquez quels trajets doivent être distinguables et dans quel sens on doit les lire. [Le déroulé pédagogique](educational-workflows.md) aide à préparer la production. [Le guide d’analyse multimodale](gpt5-image-analysis-guide.md) permet ensuite de faire décrire le support et de confronter la description à l’objectif initial.

Les exemples dépendent du fournisseur et de la génération du modèle. Pour refaire un appel aujourd’hui, vérifiez l’interface dans les [carnets Image](../Image/README.md) et l’accès disponible dans [la configuration](../00-GenAI-Environment/README.md). Gardez avec le support la consigne, le modèle et la date de production.

## Sommaire des guides

| Guide | Sujet couvert | Quand le lire |
|-------|---------------|---------------|
| [DALL-E 3 — guide complet](dalle3-complete-guide.md) | Exemples historiques de génération d’images via l’API OpenAI : prompt engineering, variations, éditions, intégration aux workflows CoursIA, troubleshooting | Avant ou après les notebooks de la sous-série [Image](../Image/README.md) |
| [GPT-5 multimodal — analyse d'images](gpt5-image-analysis-guide.md) | Analyse et description d'images via OpenRouter, conversations multimodales, alt-text pour l'accessibilité, intégration avec DALL-E | Pour approfondir la boucle génération → analyse |
| [OpenRouter — écosystème](openrouter-ecosystem-guide.md) | Multi-endpoints, switching entre modèles, rate limiting, error handling, patterns d'intégration production | Avant de chaîner plusieurs fournisseurs dans un pipeline |
| [Workflows pédagogiques GenAI](educational-workflows.md) | Création automatique de supports, évaluations visuelles, story-boarding, brand building étudiant, templates par matière, accessibilité | Pour les enseignants qui industrialisent la production de matériel |

## Position dans la série

Ces guides ne remplacent pas les notebooks : ils en élargissent le contexte. Le
parcours canonique reste la [série GenAI principale](../README.md) (Environment →
Image → Audio → Vidéo → Texte → Vibe-Coding), et l'on vient ici chercher un
éclairage transverse sur un fournisseur (OpenAI, OpenRouter) ou un cas d'usage
(pédagogie, accessibilité) qui déborde d'une seule modalité.

## Approfondissements — vérifier l’accessibilité d’une illustration

Masquez l’image et donnez à un autre lecteur la description proposée. Peut-il répondre à la question de départ ? Un texte qui énumère tous les objets sans les relations entre eux peut rester inutilisable. Corrigez la description puis rouvrez le support. Le [guide OpenRouter](openrouter-ecosystem-guide.md) donne les repères nécessaires si vous souhaitez confronter plusieurs modèles sur la même entrée.

## Note de maintenance

Ce dossier est la source **autoritaire** des guides. Une copie historique
existe dans `GenAI/Image/tutorials/` (cf. #13581 T3, doublon daté) — la
consolidation qui l'a retirée est tracée dans le Epic nettoyage #9535.
