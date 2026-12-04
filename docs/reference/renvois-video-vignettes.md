# Renvois vidéo : une vignette choisie sur mosaïque accompagne chaque renvoi horodaté

**Le geste, en une ligne** : chaque renvoi horodaté vers une vidéo externe porte une vignette — la frame qui montre l'objet du paragraphe, choisie sur une mosaïque d'une vingtaine de frames parmi quatre ou cinq candidates, légendée et créditée.

Cette convention vient du geste 4 de l'Epic #29868 (visualisations pédagogiques) et de l'issue #29781. Sa première application est la PR #29770, paragraphe « L'image du pavage » des carnets Compression.

## Forme mesurée

```markdown
![Pavage de l'arbre binaire : quatre mots de code, 0, 10, 110 et 111, dont les blocs recouvrent tout l'espace des chaînes](assets/kraft/pavage-kraft-3b1b-0904.png)

*Image extraite de [*How to invent entropy*](https://www.youtube.com/watch?v=l6DKRf-fAAM&t=544), 3Blue1Brown (Grant Sanderson), à 9:04. Quatre mots de code de longueurs 1, 2, 3 et 3 recouvrent l'espace des chaînes, de largeurs 1/2, 1/4, 1/8 et 1/8 : c'est l'inégalité de Kraft, pavage comprise.*
```

Quatre éléments, tous obligatoires :

- **l'actif** suit `assets/<sujet>/<objet>-<chaîne>-<MMSS>.png` — l'horodatage de la frame est dans le nom, donc l'image reste retrouvable sans relire la légende ;
- **le texte alternatif** décrit ce que la frame montre, jamais « image de la vidéo » ;
- **la légende** porte le titre en italique avec un **lien horodaté** (`&t=`), l'auteur, l'horodatage `M:SS`, puis une phrase qui rattache la frame au paragraphe ;
- **la provenance** s'écrit au changelog du carnet, comme toute modification de source.

Une image par renvoi. Deux images pour un même paragraphe diluent ce qu'il décrit.

## Recette

1. **Cribler le segment cité.** Télécharger l'intervalle (`yt-dlp --download-sections "*M:SS-M:SS"`), en extraire une vingtaine de frames réparties (`ffmpeg`), les assembler en une mosaïque assez détaillée pour comparer les candidates.
2. **Retenir quatre ou cinq candidates**, puis départager : la vignette gardée montre l'objet du paragraphe — le pavage, l'arbre de codes, la courbe —, pas un plan de transition.
3. **Insérer** la retenue, compressée (JPEG ou WebP, quelques dizaines de Ko, jamais la mosaïque).
4. **La mosaïque reste hors dépôt.** Elle sert au choix et se montre par un lien ou une pièce jointe à la PR.

État des outils au 2026-12-04 sur le siège qui a rédigé cette page : `ffmpeg` présent, `yt-dlp` absent. Il s'installe (`pip install yt-dlp`) — une capture d'écran ne remplace pas l'extraction, elle perd l'horodatage exact qui fait la valeur du renvoi.

## Le choix demande un agent qui voit

L'étape 2 est un jugement visuel. Une lane qui ne voit pas prépare la mosaïque et passe la main pour le choix ; elle ne fait pas choisir au hasard ni par le texte de la vidéo.

La capacité vision est une propriété de la route et du modèle, pas du siège : elle se sonde à chaque session — `Read` d'une image dont on sait ce qu'elle contient sans l'avoir imprimé, puis restitution d'un détail précis. Un verdict visuel n'est jamais une preuve seul : ce qui se vérifie par `grep`, par le DOM ou par corrélation d'image passe avant lui.

## Droits

Lire d'abord, à la source, ce que la chaîne dit de la réutilisation de ses images, et citer ce passage.

Relevé le 2026-12-04 sur <https://www.3blue1brown.com/faq>, section « Can I license these videos? Is it okay to use the material in my own work? » :

> You may use still images or clips from 3b1b videos as long as you **follow all of these criteria**:
>
> 1. You are using less than 60 seconds of material, and clearly adding to it in the surrounding context (i.e. you are not reuploading a clip whole-sale).
> 2. There is clear on-screen attribution to 3Blue1Brown.
> 3. You provide links where applicable so someone can easily find the original content.

La forme ci-dessus satisfait les trois : une seule image fixe, bien moins de 60 secondes ; l'attribution à 3Blue1Brown dans la légende, à côté de l'image ; le lien horodaté vers l'original. La même page interdit le ré-upload du contenu sur un autre canal : la vignette n'est pas un extrait de clip, et la mosaïque de criblage ne se committe pas.

Une chaîne qui ne dit rien sur la réutilisation ne s'extrapole pas : la règle du dépôt s'applique (usage à fin d'enseignement, sans usage commercial, avec crédit et lien), et tout usage plus large se demande à son propriétaire avant d'être écrit.

## Où le geste s'applique

Le relevé se rejoue : `git grep -inE "3blue1brown|grant sanderson"`.

Relevé du 2026-12-04 sur `main` (`f84a96bff1`) :

- `MyIA.AI.Notebooks/InformationCalcul/Compression/` — les renvois horodatés de #29770, première application ;
- `MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/App-07-Wordle-Python.ipynb` — une référence bibliographique sans horodatage ni lien : le renvoi doit d'abord devenir horodaté, et l'insertion attend la PR ouverte #29558 sur la même série ;
- `slides/06-apprentissage/slides.md` — une mention en prose, sans horodatage ; un renvoi horodaté s'y écrit avant d'y poser une vignette.

## Voir aussi

- [bibliography-hygiene.md](bibliography-hygiene.md) — réutilisation d'une source externe : lire avant d'attribuer, jamais de contenu sous droits committé.
- [model-delegation.md](../../.claude/rules/model-delegation.md) — capacité vision et délégation du QA visuel.
- Issue #29781, Epic #29868.
