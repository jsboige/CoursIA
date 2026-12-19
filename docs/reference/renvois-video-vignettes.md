# Renvois vidéo : une vignette choisie sur mosaïque accompagne chaque renvoi horodaté

> REFERENCE — vivante — dernière révision 2026-12-15

**Le geste, en une ligne** : chaque renvoi horodaté vers une vidéo externe porte une vignette — la frame qui montre l'objet du paragraphe, choisie sur une mosaïque d'une vingtaine de frames parmi quatre ou cinq candidates, légendée et créditée.

Cette convention vient du geste 4 de l'Epic #29868 (visualisations pédagogiques) et de l'issue #29781. Sa première application est la PR #29770, **fusionnée le 2026-12-04**, paragraphe « L'image du pavage » des carnets Compression. **Elle est sur `main`** : la forme ci-dessous est lue de la branche par défaut.

## Forme mesurée

```markdown
![Pavage de l'arbre binaire : quatre mots de code, 0, 10, 110 et 111, dont les blocs recouvrent tout l'espace des chaînes, de largeurs 1/2, 1/4, 1/8 et 1/8](assets/kraft/pavage-kraft-3b1b-0904.png)

*Image extraite de [*How to invent entropy*](https://www.youtube.com/watch?v=l6DKRf-fAAM&t=544), 3Blue1Brown (Grant Sanderson), à 9:04. Les quatre mots `0`, `10`, `110` et `111` recouvrent l'arbre sans laisser de trou : 1/2 + 1/4 + 1/8 + 1/8 = 1. Image reproduite sous les conditions données dans la [FAQ de la chaîne](https://www.3blue1brown.com/faq) (moins de 60 s de matière, crédit apparent, lien vers l'original).*
```

Exemple lu tel quel de `Compression-01-ShannonFano-Prefixe-Python.ipynb` sur `main`, caractère pour caractère ; le jumeau C# porte la même paire de lignes.

Quatre éléments, tous obligatoires :

- **l'actif** suit `assets/<sujet>/<objet>-<chaîne>-<MMSS>.<ext>` — l'horodatage de la frame est dans le nom, donc l'image reste retrouvable sans relire la légende ;
- **le texte alternatif** décrit ce que la frame montre, jamais « image de la vidéo » ;
- **la légende** porte le titre en italique avec un **lien horodaté** (`&t=`), l'auteur, l'horodatage `M:SS`, une phrase qui rattache la frame au paragraphe, et **la mention de droits** — « Image reproduite sous les conditions données dans la FAQ de la chaîne » avec le lien vers cette FAQ : c'est elle qui porte le crédit et les conditions de réutilisation, un exemple qui l'omet ne satisfait pas la forme ;
- **la provenance** s'écrit au changelog du carnet, comme toute modification de source.

Le chemin de l'actif, dans l'exemple, est relatif au carnet qui le porte. Recopié tel quel dans une page de `docs/`, il ne résout pas : `scripts/check_docs_links.py` saute les blocs de code. Depuis une page `docs/`, écrire le chemin depuis la racine du dépôt.

Une image par renvoi. Deux images pour un même paragraphe diluent ce qu'il décrit.

## Recette

1. **Cribler le segment cité.** Télécharger l'intervalle (`yt-dlp --download-sections "*M:SS-M:SS"`), en extraire une vingtaine de frames réparties (`ffmpeg`), les assembler en une mosaïque assez détaillée pour comparer les candidates.
2. **Retenir quatre ou cinq candidates**, puis départager : la vignette gardée montre l'objet du paragraphe — le pavage, l'arbre de codes, la courbe —, pas un plan de transition.
3. **Insérer** la retenue **compressée** — l'application mesurée est un PNG de 69 441 octets ; JPEG ou WebP conviennent aussi quand ils rendent le fichier plus léger — et **jamais la mosaïque**.
4. **La mosaïque reste hors dépôt.** Elle sert au choix et se montre par un lien ou une pièce jointe à la PR.

Aucun organe ne contrôle ce point (relevé du 2026-12-04 : `grep -riE "mosa[ïi]que|mosaic"` ne trouve rien dans `.github/` ni `.pre-commit-config.yaml`, et dans `scripts/` un seul motif, sans rapport — une exemption de prose sur une figure GenAI). Le contrôle se fait à la revue de la PR : `git diff --name-only --diff-filter=A origin/main...HEAD -- '*/assets/*'` liste les images ajoutées, et chacune s'ouvre — une mosaïque se reconnaît à sa grille de frames. C'est un jugement visuel, soumis à la même règle que l'étape 2.

État des outils au 2026-12-04 sur le siège qui a rédigé cette page : `ffmpeg` présent, `yt-dlp` absent. Il s'installe (`pip install yt-dlp`) — une capture d'écran ne remplace pas l'extraction, elle perd l'horodatage exact qui fait la valeur du renvoi.

## Le choix demande un agent qui voit

L'étape 2 est un jugement visuel. Une lane qui ne voit pas prépare la mosaïque et passe la main pour le choix ; elle ne fait pas choisir au hasard ni par le texte de la vidéo.

La capacité vision est une propriété de la route et du modèle, pas du siège : elle se sonde à chaque session — `Read` d'une image dont on sait ce qu'elle contient sans l'avoir imprimé, puis restitution d'un détail précis. Un verdict visuel n'est jamais une preuve seul : ce qui se vérifie par `grep`, par le DOM ou par corrélation d'image passe avant lui.

## Droits

Lire d'abord, à la source, ce que la chaîne dit de la réutilisation de ses images, et citer ce passage.

Relevé le 2026-12-04 sur <https://www.3blue1brown.com/faq>, section « Can I license these videos? Is it okay to use the material in my own work? ». L'URL redirige (301) et la page est rendue côté serveur : le passage se lit en HTTP simple, à condition de **suivre les redirections**.

```bash
curl -sL https://www.3blue1brown.com/faq | grep -i "60 seconds"
```

Mesuré : 2 redirections, réponse 200, 105 787 octets, et le passage est dans le HTML brut. Sans `-L`, on ne reçoit qu'un corps de 26 octets : de quoi croire à tort que la page est rendue en JavaScript. Une copie figée est au gisement, empreinte ci-dessous. Conséquence de méthode : la citation qui suit se rejoue contre ce fichier, pas contre la mémoire de qui l'a lue.

> You may use still images or clips from 3b1b videos as long as you **follow all of these criteria**:
>
> 1. You are using less than 60 seconds of material, and clearly adding to it in the surrounding context (i.e. you are not reuploading a clip whole-sale).
> 2. There is clear on-screen attribution to 3Blue1Brown.
> 3. You provide links where applicable so someone can easily find the original content.

> For any other use case, including uploading full lessons to an alternate educational platform, please reach out via the contact form with a licensing inquiry.

Copie figée : `G:\Mon Drive\MyIA\IA\Bibliographie IA\Légal\2026 - Sanderson - About 3Blue1Brown and reuse conditions of images and clips (3blue1brown.com about faqs, snapshot 2026-12-04).html` — 105 787 octets, sha256 `eb02f628aa7c972915e9c5482be9c43d7cac067c6a51b5109ceaca972ccbbb3d`.

La forme ci-dessus satisfait les trois : une seule image fixe, bien moins de 60 secondes ; l'attribution à 3Blue1Brown dans la légende, à côté de l'image ; le lien horodaté vers l'original. Pour tout autre usage — en particulier mettre une leçon entière sur une autre plateforme éducative —, la page demande de passer par le formulaire de contact avec une demande de licence. La vignette n'est pas un extrait de clip, et la mosaïque de criblage reste hors dépôt (voir la recette).

Une chaîne qui ne dit rien sur la réutilisation ne s'extrapole pas : la règle du dépôt s'applique (usage à fin d'enseignement, sans usage commercial, avec crédit et lien), et tout usage plus large se demande à son propriétaire avant d'être écrit.

## Où le geste s'applique

Le relevé se rejoue : `git grep -inE "3blue1brown|grant sanderson"`.

Relevé du 2026-12-09 sur `main` (`f2b6dc1b35`) — les renvois qui mentionnent 3b1b se répartissent en deux groupes. **Les renvois de `Compression/`** y portent la vignette livrée par #29770 ; **les autres**, hors `Compression/` :

- `MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/App-07-Wordle-Python.ipynb` — une référence bibliographique sans horodatage ni lien : le renvoi doit d'abord devenir horodaté. Le jumeau C# ne porte pas la mention ; l'insertion, qui devait s'appuyer sur la PR #29558 de la série Search, reste à faire — celle-ci est fusionnée le 2026-12-05 sans l'avoir posée ;
- `MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/InformationTheory-01-Entropie-Et-Information-Mutuelle-Python.ipynb` (Python) et son jumeau C# — un lien vers *How to invent entropy*, sans horodatage ni vignette : un renvoi horodaté s'y écrit avant d'y poser une vignette ;
- `slides/06-apprentissage/slides.md` — une mention en prose, sans horodatage ; un renvoi horodaté s'y écrit avant d'y poser une vignette ;
- `slides/06-apprentissage/extracted/inventory.json` — l'inventaire d'extraction du même deck, qui reprend la mention : un écho, pas un site ;
- `translations/search-applications/search-applications.csv` — la même référence dans un fichier de traduction de la série Search : un écho, pas un site ;
- les fiches `scripts/notebook_tools/twin_pairs.d/SciencesCalcul/Informatique/Compression/compression-0*.yaml` — l'indexation des jumeaux des carnets Compression (chemin miroir depuis #31742) : des échos, pas des sites ;
- la présente page et `docs/transients/2026-12-07-18220-zero-to-ai.md` — la convention et un doc transients qui citent l'exemple : des échos.

**Sur `main`, les renvois horodatés de `Compression/` portent désormais leur vignette** (livrée par #29770, fusionnée le 2026-12-04). Le relevé qu'on rejoue ne trouve plus rien à y poser ; les sites restants sont des références non encore horodatées (Wordle, InformationTheory-01, slides/06) ou des échos — une vignette s'y posera quand le renvoi sera horodaté, pas avant. C'est le résultat, pas un défaut de la recherche.

## Voir aussi

- [bibliography-hygiene.md](bibliography-hygiene.md) — réutilisation d'une source externe : lire avant d'attribuer, jamais de contenu sous droits committé.
- [model-delegation.md](../../.claude/rules/model-delegation.md) — capacité vision et délégation du QA visuel.
- Issue #29781, Epic #29868.
