# Formulaires — du brouillon au dépôt d'un manuscrit

[← Les fonctionnalités par l'API](../README.md) | [↑ AI Engine (WordPress)](../../README.md) | [Instance jetable →](../../instance-jetable/README.md)

Une maison d'édition ouvre les soumissions. Le formulaire est publié, la page s'affiche et le visiteur peut lire les consignes. Où doit-il saisir son adresse ? Dans le fragment de page produit par la version gratuite testée, on lit trois paragraphes et on ne trouve aucun champ `<input>`. Pour comprendre ce que voit l'auteur, il a fallu quitter l'écran d'administration.

Supposons maintenant que la maison demande un résumé long pour les manuscrits de plus de deux cents pages. Un poète à qui l'on ne demande jamais la longueur de son ouvrage verra-t-il cette consigne ? La question se traite sur papier, ou presque. Un dictionnaire Python suffit à décrire qui voit quoi et à compter les parcours qui solliciteraient un modèle.

Ce parcours s'adresse aux personnes qui administrent un site ou conçoivent son formulaire de dépôt. Pour suivre l'administration, commencez par [l'introduction à l'API](../03-5-Multi-Provider/presenter-ai-engine-par-son-api.ipynb). Pour travailler sur les conditions, savoir parcourir un dictionnaire et lire un test logique suffit.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Le numéro reprend le rang du carnet dans le [parcours commun](../README.md). L'approfondissement se lit aussi séparément.

- **Découvrir** — comparez le brouillon et le formulaire publié.
- **Approfondir** — dessinez les embranchements que peut suivre un auteur de prose.
- **Chercher** — passez du nombre de parcours possibles au coût d'une campagne de soumission.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 3 | [Administrer les formulaires](administrer-les-formulaires-par-l-api.ipynb) | Distinguer le contenu enregistré, son état de publication et le fragment HTML livré au visiteur. | Administration de site | [Auditer un formulaire conditionnel](auditer-un-formulaire-conditionnel.ipynb) |

Pour refaire l'expérience, gardez en vue l'identité des deux objets. L'un est le brouillon vide que le carnet crée pour observer l'état initial. L'autre, déjà publié dans la trace, est retrouvé et mis à jour. Le carnet relit son contenu et son statut, puis visite sans compte la page existante où un code court (*shortcode*) insère le formulaire. Examiner ce seul fragment évite de prendre une boîte de recherche du site pour un champ de dépôt.

À la fin, le brouillon d'essai disparaît et le formulaire principal reste publié. Vérifiez ce dernier point avant de relancer le carnet. L'état trouvé au départ dépend de ce qui a déjà été joué sur l'instance.

## Approfondissements — Licence avancée

### Autour de 3 — quelles réponses ouvrent la question suivante ?

Dans [l'audit hors ligne](auditer-un-formulaire-conditionnel.ipynb), les conditions sont celles d'un formulaire synthétique. Le carnet modélise une fonctionnalité de l'offre payante. Il devient ainsi possible d'étudier la logique d'un dépôt sans disposer du module qui afficherait ces questions.

En poésie, le chemin s'arrête après le courriel et le genre. En prose, un manuscrit de 250 pages déjà édité conduit au résumé long et au nom de l'éditeur. À chacun de ces champs correspond un traitement simulé, la synthèse pour l'un, la vérification pour l'autre. Le champ `note_lecture`, lui, exige un nombre de pages négatif. Aucune des longueurs proposées ne satisfait cette condition.

Multipliez les tailles des listes de réponses et vous obtiendrez 108 combinaisons. Parcourez les champs dans l'ordre en sautant ceux dont la condition échoue et il reste **13 chemins terminaux**. Cinq ne solliciteraient aucun traitement, six en déclencheraient un, deux en déclencheraient deux. On peut contrôler le dernier résultat à la main. Sur le trajet du livre déjà édité de 250 pages, le choix entre les deux résumés donne précisément ces deux chemins.

## Installation — tous niveaux

Pour administrer les formulaires, préparez [l'instance jetable Maison Valmont](../../instance-jetable/README.md), sa configuration locale `.env` et Python 3.10 ou plus récent avec `requests` et `python-dotenv`. Les écritures modifient un contenu publié. Réservez-les à cette instance de test. L'audit des conditions utilise la seule bibliothèque standard de Python, hors ligne. Aucun des deux parcours ne requiert de moteur de langage.

## Pour aller plus loin — Recherche

Huit chemins sur treize déclencheraient un appel au moins. Quel budget faut-il prévoir pour cent dépôts ? Imaginons que presque tous les auteurs envoient de la poésie. Une seule branche concentrerait l'essentiel du trafic. Il manque donc au graphe une mesure de la fréquence des choix. Pour prolonger l'exercice sur le coût, affectez une probabilité à chaque réponse visible, puis des prix distincts à la synthèse et à la vérification. Vérifiez comment l'estimation change avec la proportion de manuscrits déjà édités.

Une fois la synthèse demandée, comment en contrôler la forme avant de l'insérer dans une fiche ? [Obtenir des données structurées](../03-1-Chatbots/obtenir-des-donnees-structurees-par-l-api.ipynb) reprend la question du côté de la réponse du modèle.

## Ressources — tous niveaux

- [Parcours éditorial](../../04-Cas-Usage-livresagites/livresagites-parcours.md) — replacer la soumission dans le travail de la maison d'édition.
- [Architecture en modules](../../01-Architecture/architecture-en-modules.md) — retrouver la place des formulaires dans AI Engine.
