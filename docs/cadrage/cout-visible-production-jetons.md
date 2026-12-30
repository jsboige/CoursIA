# Ce que le dépôt a produit, et comment

> REFERENCE — vivante — dernière révision 2026-12-29
>
> Page ouverte à la demande de l'issue [#34979](https://github.com/jsboige/CoursIA/issues/34979) : rendre visible ce que le dépôt a coûté face à ce qu'il a produit. Cette première version couvre la **production** et les **jetons mesurés** ; la partie « argent » reste vide.

CoursIA est un curriculum de notebooks Jupyter : on y apprend l'intelligence artificielle en exécutant soi-même les algorithmes, les modèles et les preuves qui les fondent. Le dépôt est maintenu par une flotte d'agents sous supervision humaine ([CONTRIBUTING.md](https://github.com/jsboige/CoursIA/blob/main/CONTRIBUTING.md)). Cette page existe pour que quiconque arrive à comprendre **ce qui a été produit** et **ce que cela a coûté**, sans avoir à croire un récit.

Trois règles gouvernent la page :

- **chaque chiffre porte sa commande**. Une commande donnée ici recalcule le chiffre depuis un clone à jour du dépôt ; quand la commande ne peut pas être rejouée, le chiffre est marqué comme rapporté, et la page dit de qui il vient.
- **un mois sans donnée s'affiche vide**. Il n'est ni extrapolé, ni comblé par une moyenne, ni remplacé par le mois précédent.
- **ce qui n'est pas mesuré est écrit en clair**. Une case vide est une information ; une estimation présentée comme une mesure ne l'est pas.

## En bref

- Le dépôt est passé de **101 carnets** à la fin de 2025 à **3 176 carnets** au 29 décembre 2026 ; il compte à cette date **1 042 sources Lean** et **21 diaporamas**.
- Les pull requests fusionnées sont passées de **3 en février 2025** — et aucune pendant les onze mois suivants — à **3 871 en novembre 2026** et **4 066 en décembre 2026**, mois en cours.
- Les jetons mesurés : **406 878 391 708** sur la période couverte par le compteur de la famille GLM (juin à décembre 2026), et **treize jours** de journal quotidien fin décembre, dont environ la moitié pour CoursIA.
- L'**argent** n'est pas encore public : relevé en cours, publié après validation.
- L'**énergie** n'est pas mesurée : aucun instrument ne relève la puissance ni les heures d'usage des cartes locales.

## Comment lire les chiffres de cette page

| Niveau | Ce qu'il signifie |
|---|---|
| **Vérifié** | le chiffre est recalculé par la commande indiquée, depuis un clone à jour du dépôt ; il est reproductible |
| **Rapporté** | le chiffre est lu dans un compteur ou un export que cette page ne reconstruit pas ; la page nomme sa source et la période qu'il couvre |
| **Non mesuré** | aucun instrument ne le relève aujourd'hui ; la case reste vide, sans estimation |

## 1. La production depuis 2025

### 1.1 Les carnets, à quatre dates

Un carnet est un notebook Jupyter suivi par git ; une source Lean est un fichier de preuve formelle ; un diaporama est une présentation web servie par Slidev.

| Date | Carnets | Sources Lean | Diaporamas |
|---|---|---|---|
| 26 décembre 2024 | 25 | 0 | 0 |
| 15 décembre 2025 | 101 | 0 | 0 |
| 1er juillet 2026 | 741 | 198 | 18 |
| 29 décembre 2026 | 3 176 | 1 042 | 21 |

Les quatre lignes correspondent aux quatre commits de `main` listés plus bas ; la dernière est mesurée sur le commit `46ecf9f3` (29 décembre 2026, 17:18 UTC). Un clone plus avancé donne des nombres un peu plus grands : le dépôt produit plusieurs carnets par jour.

*Vérifié.* L'état du dépôt à une date donnée se relit dans l'arbre de git, pas dans le catalogue :

```bash
sha=$(git rev-list -1 --before=2026-01-01T00:00:00Z origin/main)
git -c core.quotePath=false ls-tree -r --name-only "$sha" | grep -c '\.ipynb$'
```

En changeant la date et le motif (`\.lean$`, `slides.md$`), on obtient les autres colonnes. Les quatre instants de l'historique de `main` retenus ici sont les commits `7aefc269` (fin 2024), `1a3e5923` (fin 2025), `83207326` (mi-2026) et `46ecf9f3` (29 décembre 2026). L'état du jour se lit de la même façon, sans `--before` :

```bash
git ls-files -- '*.ipynb' | wc -l
git ls-files -- '*.lean' | wc -l
git ls-files -- '*slides.md' | wc -l
```

La première pull request du dépôt date de mai 2024 ; l'essentiel de la production arrive en 2026.

### 1.2 Les pull requests fusionnées, mois par mois

*Vérifié.* Le décompte vient d'un export de l'historique des pull requests, passé par un script versionné dans le dépôt, avec ses tests.

| Mois (UTC) | PR fusionnées | | Mois (UTC) | PR fusionnées |
|---|---|---|---|---|
| 2025-01 | 0 | | 2026-01 | 0 |
| 2025-02 | 3 | | 2026-02 | 6 |
| 2025-03 | 0 | | 2026-03 | 123 |
| 2025-04 | 0 | | 2026-04 | 233 |
| 2025-05 | 0 | | 2026-05 | 1 036 |
| 2025-06 | 0 | | 2026-06 | 2 214 |
| 2025-07 | 0 | | 2026-07 | 3 730 |
| 2025-08 | 0 | | 2026-08 | 3 287 |
| 2025-09 | 0 | | 2026-09 | 3 009 |
| 2025-10 | 0 | | 2026-10 | 3 467 |
| 2025-11 | 0 | | 2026-11 | 3 871 |
| 2025-12 | 0 | | 2026-12 | 4 066 |

Décembre 2026 est un mois **en cours** : le relevé s'arrête au 29 décembre 2026 à 16:18 UTC. En 2024, quatre pull requests ont été fusionnées (une en mai, trois en juin) ; en 2025, trois, toutes en février ; en 2026, **25 042**. Sur les **27 360** pull requests fermées que contient l'export, **25 049** ont été fusionnées et **2 311** ont été fermées sans fusion.

La table complète est dans le dépôt : [`donnees-cout-visible/production-pr-fusionnees-par-mois-20261229.csv`](donnees-cout-visible/production-pr-fusionnees-par-mois-20261229.csv).

```bash
gh api --paginate --slurp "repos/jsboige/CoursIA/pulls?state=closed&per_page=100" > export-pulls.json
python scripts/coordination/monthly_production.py export-pulls.json 2026-11
```

Le script a été rejoué deux fois sur un mois témoin (novembre 2026) : les deux exécutions ont rendu un résultat identique, et le compte obtenu est le même que celui du moteur de recherche de GitHub sur la même période (3 871). Sur le mois en cours, les deux sources diffèrent d'une pull request (4 066 contre 4 065) ; cet écart n'est pas expliqué ici. Ce que le script ne garantit pas, c'est l'exhaustivité de l'export : il compte les pull requests présentes dans le fichier qu'on lui donne.

### 1.3 Ce que contient le catalogue

*Vérifié.* Le catalogue est régénéré par l'automatisation et versionné dans le dépôt ; il porte un statut par carnet.

| Technologie | Carnets | | Statut | Carnets | | Reproductibilité | Carnets |
|---|---|---|---|---|---|---|---|
| Python | 1 670 | | READY | 2 623 | | exécuté | 2 913 |
| .NET (C#) | 766 | | DEMO | 318 | | non testé | 28 |
| Rust | 426 | | BROKEN | 2 | | vérifié statiquement | 2 |
| Lean 4 | 81 | | | | | | |

Le catalogue versionné, généré le 28 décembre 2026, recense **2 943 carnets**, répartis en **13 séries** et **241 sous-séries**, pour **37 482 blocs de code**. Ses chemins sont relatifs à `MyIA.AI.Notebooks/`.

Le catalogue ne décrit pas l'arbre d'aujourd'hui : au 29 décembre, l'arbre compte 3 176 carnets et le catalogue 2 943. L'écart se décompose entièrement, et une régénération du catalogue permet de le faire :

- **242** carnets sont indexés par une régénération faite le 29 décembre depuis le même état : le catalogue versionné est en retard sur eux. Le chemin courant de 136 d'entre eux a été créé le 29 décembre, celui de 104 le 28 décembre, celui de 2 le 27 décembre.
- **119** sont écartés par la règle du catalogue : 86 carnets de recherche, 15 d'archives, 11 d'exemples, 4 de cours partenaire, 2 de sortie, 1 à la racine non parcourue.
- **15** sont hors du répertoire que le catalogue couvre (`scripts/notebook_tools`, `docker-configurations/notebook-runner`).

À l'inverse, **143** entrées du catalogue versionné ne correspondent plus à un chemin suivi par git : ce sont des carnets renommés ou retirés. C'est le nombre de l'arbre qui fait foi pour « combien de carnets existent ».

```bash
# régénération hors du dépôt : le catalogue versionné n'est pas réécrit par cette page
python scripts/notebook_tools/generate_catalog.py --json-only --git-tracked-only --output-dir ../catalogue-neuf
python -c "import json;print(len(json.load(open('../catalogue-neuf/COURSE_CATALOG.generated.json',encoding='utf-8'))))"
```

```bash
python - <<'PY'
import json, collections
catalogue = json.load(open("COURSE_CATALOG.generated.json", encoding="utf-8"))
print("carnets", len(catalogue))
print("series", len({e["serie"] for e in catalogue}),
      "sous-series", len({e["sous_serie_path"] for e in catalogue}))
for champ in ("technology", "status", "reproducibility"):
    print(champ, dict(collections.Counter(e[champ] for e in catalogue).most_common()))
PY
```

```bash
python - <<'PY'
import json, subprocess
catalogue = {e["path"] for e in json.load(open("COURSE_CATALOG.generated.json", encoding="utf-8"))}
arbre = subprocess.run(["git", "-c", "core.quotePath=false", "ls-files", "--", "*.ipynb"],
                       capture_output=True, text=True, encoding="utf-8").stdout.split()
arbre = {p[len("MyIA.AI.Notebooks/"):] if p.startswith("MyIA.AI.Notebooks/") else p for p in arbre}
print("carnets dans l'arbre", len(arbre), "au catalogue", len(catalogue))
print("absents du catalogue", len(arbre - catalogue), "absents de l'arbre", len(catalogue - arbre))
PY
```

Le catalogue ne garde pas d'historique mensuel : l'état « exécuté » n'est connu qu'à la date de sa dernière génération.

### 1.4 Les preuves formelles

*Vérifié.* Lean 4 est un assistant de preuve : un fichier qui contient l'admission `sorry` est accepté par le compilateur, mais signale une étape laissée non démontrée. Le dépôt tient un décompte de ces admissions.

- **1 042 sources Lean** suivies par git au 29 décembre 2026.
- **51 lots** — des répertoires de projet Lean — sont inventoriés par l'organe au 29 décembre 2026.
- **18 `sorry` résiduels**, répartis sur **5 lots** : huit dans le lot des nœuds, sept dans le lot d'algèbre linéaire, un dans le lot de théorie de la décision, un dans le lot de dynamique, un dans le jeu de Conway.

```bash
python scripts/lean/count_code_sorry.py --json
```

Cette page **n'atteste aucune compilation** : elle compte des marqueurs, elle ne lance pas `lake build`. Une compilation attestée par l'équipe qui tient les preuves se lit ailleurs.

### 1.5 Ce que ces chiffres ne disent pas

- Une pull request fusionnée n'est pas un carnet neuf. L'essentiel des pull requests corrigent une réexécution, réécrivent une phrase, prouvent un théorème ou durcissent un contrôle.
- « Exécuté » dans le catalogue signifie que le carnet versionné porte ses sorties. Cela ne signifie pas qu'une personne l'a relu ligne à ligne.
- Ces nombres mesurent une **quantité** de travail produite et vérifiée par des machines. Ils ne mesurent ni la justesse des résultats, ni la qualité pédagogique, ni l'intérêt pour un apprenant : ces trois questions se traitent par la revue, pas par un compteur.
- Le travail est fait par une flotte d'agents, avec des revues croisées et une supervision humaine ; les règles qui l'organisent sont écrites dans [CLAUDE.md](https://github.com/jsboige/CoursIA/blob/main/CLAUDE.md) et dans les [procédures du dépôt](https://github.com/jsboige/CoursIA/blob/main/docs/reference/procedures-recurrentes.md).

## 2. Comment une tâche va de l'issue à la fusion

Le chemin est le même pour tous les travaux du dépôt, et il est écrit :

1. **une issue** décrit le défaut ou le manque, avec des critères vérifiables ;
2. **un poste de travail** — une *lane*, c'est-à-dire un agent de la flotte avec son périmètre — **réclame l'issue** en la commentant ; la réclamation réserve les chemins touchés et est visible des autres agents ;
3. **le travail se fait sur une branche**, par commits lisibles ;
4. **la pull request s'ouvre**, avec un corps qui décrit le périmètre et la preuve ;
5. **les contrôles automatiques rejouent** : exécution des notebooks modifiés, port de périmètre, garde de catalogue, contrôles de forme ;
6. **un autre agent relit** et peut demander des changements ; une réserve ne se lève que par une phrase datée de son auteur, jamais par le silence ni par un nouveau commit ;
7. **l'agent coordinateur fusionne**.

### Un exemple réel : l'issue #35231 et la pull request #35483

L'issue [#35231](https://github.com/jsboige/CoursIA/issues/35231) a été ouverte le 28 décembre 2026 : quinze références d'articles scientifiques citées dans le dépôt étaient fausses — dans des carnets de plusieurs séries, mais aussi dans des scripts et des fichiers de documentation — et l'organe de contrôle des citations ne les voyait pas. La pull request [#35483](https://github.com/jsboige/CoursIA/pull/35483) traite le premier cas : elle retire quatre références fausses d'un carnet de Lean.

| Moment (UTC) | Ce qui s'est passé |
|---|---|
| 2026-12-28 01:52 | l'issue est ouverte : quinze références fausses repérées sur `main`, que le contrôleur ne voit pas |
| 2026-12-29 01:26 | premier commit de la branche de correction |
| 2026-12-29 01:27 | la pull request s'ouvre, sur un carnet de la série SymbolicAI |
| 2026-12-29 01:28 | premier contrôle automatique : « Notebook PR Validation : PASS », douze cellules de code validées |
| 2026-12-29 08:54 | relecture : changement demandé — le retrait des quatre références est juste, mais la phrase qui les remplace dit plus que la source |
| 2026-12-29 10:28 | correctif : la phrase qui attribuait une démonstration à Pál et Vértesi devient une conjecture, conformément à la source lue |
| 2026-12-29 13:06 | la réserve est levée par une phrase datée de son auteur |
| 2026-12-29 13:15 | approbation à la tête corrigée |
| 2026-12-29 13:53 | fusion |

Sur ce fil, chaque geste est fait par un agent de la flotte : l'issue, la relecture et la fusion par l'agent coordinateur, les commits par une autre lane. La pull request est ouverte sous le compte partagé du dépôt ; les commits, eux, portent le nom de la lane qui les a écrits et celui du modèle qui les a co-signés. Deux détails valent d'être notés : la relecture a porté sur le **fond** d'une phrase scientifique — Pál et Vértesi **conjecturent** que la borne n'est atteinte qu'en dimension infinie, ils ne le démontrent pas — et non sur sa forme ; et la levée de réserve a été **écrite**, avec son auteur et son heure, après le correctif. À la tête approuvée, **122 contrôles automatiques** s'étaient exécutés : 115 au vert, six consultatifs (sans verdict), un non applicable.

```bash
gh issue view 35231 --repo jsboige/CoursIA --json createdAt,state
gh pr view 35483 --repo jsboige/CoursIA --json createdAt,mergedAt
gh pr view 35483 --repo jsboige/CoursIA --json reviews --jq '.reviews[] | "\(.submittedAt) \(.author.login) \(.state)"'
sha=0858f7c15f4c3b710d357ee51d9bcbd19b467cb8
gh api --paginate "repos/jsboige/CoursIA/commits/$sha/check-runs?per_page=100" --jq '.check_runs[].conclusion' | sort | uniq -c
```

## 3. Les jetons consommés

### 3.1 Ce que compte un journal de jetons

Un journal de consommation tient quatre quantités par ligne : les **réponses** obtenues, l'**entrée neuve** (les jetons réellement écrits par la requête), l'**entrée relue du cache** (un contexte déjà traité par le modèle, repris sans être recalculé) et la **sortie** (les jetons produits par le modèle). Les garder séparées compte : un jeton relu du cache ne coûte pas ce que coûte un jeton de sortie, et un total brut ne classe pas les fournisseurs.

### 3.2 Compteur 1 : la famille GLM, par mois et par modèle

*Rapporté, recoupé sur deux jours.* Ce relevé vient d'un compteur d'usage tenu par le fournisseur de la famille GLM : il couvre toute l'activité de la flotte de cette machine, et la page ne le reconstruit pas — elle en copie l'export, avec la provenance et les bornes temporelles que l'instrument donne.

Période couverte : **du 30 juin 2026 au 26 décembre 2026**. Le compteur n'existe pas avant : le mois de juin est donc partiel, et ce qui précède le 30 juin n'est pas conservé — il ne garde que 180 jours.

Le relevé a été recoupé sur deux jours avec le journal quotidien de la section 3.3 : le 25 décembre, le compte d'appels du fournisseur et le nombre de réponses du hub coïncident (17 791) ; le 24 décembre, les jetons diffèrent de 0,3 %. C'est le seul instrument de la page qui a un contre-recoupement ; les autres sont des relevés d'un seul côté.

| Mois (UTC) | Appels | Jetons |
|---|---|---|
| 2026-06 (partiel) | 2 267 | 298 935 104 |
| 2026-07 | 236 851 | 33 754 047 968 |
| 2026-08 | 435 349 | 66 551 789 884 |
| 2026-09 | 543 290 | 78 543 090 616 |
| 2026-10 | 525 927 | 81 033 727 901 |
| 2026-11 | 531 160 | 77 070 824 809 |
| 2026-12 (au 26) | 479 515 | 69 625 975 426 |
| **Total** | **2 754 359** | **406 878 391 708** |

Le même relevé, décomposé par modèle sur toute la période :

| Modèle | Jetons |
|---|---|
| GLM-5.3 | 254 089 640 639 |
| GLM-5.4 | 83 235 071 775 |
| GLM-5.2 | 57 011 320 534 |
| GLM-5.3-Flash | 12 263 394 595 |
| GLM-5-Turbo | 263 856 014 |
| GLM-4.7 | 11 492 632 |
| GLM-4.6 | 1 987 368 |
| GLM-4.6V | 1 625 512 |
| GLM-4.5V | 2 639 |

La copie du relevé est dans le dépôt : [`donnees-cout-visible/jetons-compteur-glm-mensuel-20261226.csv`](donnees-cout-visible/jetons-compteur-glm-mensuel-20261226.csv). Pour en refaire les sommes :

```bash
python - <<'PY'
import csv, collections
chemin = "docs/cadrage/donnees-cout-visible/jetons-compteur-glm-mensuel-20261226.csv"
with open(chemin, encoding="utf-8", newline="") as f:
    releve = list(csv.DictReader(f))
for r in releve:
    if r["modele"] == "TOTAL":
        print(r["mois"], r["appels"], r["jetons"])
par_modele = collections.Counter()
for r in releve:
    if r["modele"] != "TOTAL":
        par_modele[r["modele"]] += int(r["jetons"])
print(par_modele.most_common())
print("jetons", sum(int(r["jetons"]) for r in releve if r["modele"] == "TOTAL"))
PY
```

Ce compteur ne distingue pas les dépôts : il ne permet pas de dire quelle part revient à CoursIA. C'est le second compteur qui s'y prête.

### 3.3 Compteur 2 : le journal quotidien du hub, par fournisseur

*Rapporté, recalculable.* Le journal quotidien enregistre, pour chaque jour, chaque fournisseur et chaque origine, les quatre quantités décrites plus haut. Sa copie est versionnée dans le dépôt : chaque total de cette section se recalcule depuis cette copie. Il couvre **treize jours**, du 16 au 28 décembre 2026, soit 283 entrées ; le registre lui-même commence le 15 décembre 2026.

Pour les fournisseurs autres que la famille GLM, ce journal est la seule mesure : il n'est recoupé par aucun second compteur.

La table est triée par entrée neuve, comme la commande qui suit.

| Fournisseur (tous dépôts) | Réponses | Entrée neuve | Entrée relue du cache | Sortie |
|---|---|---|---|---|
| z.ai (GLM) | 233 255 | 1 731 184 236 | 31 919 334 894 | 351 359 785 |
| OpenAI | 159 133 | 946 543 414 | 21 326 459 017 | 85 686 397 |
| Anthropic | 108 574 | 831 470 092 | 17 851 124 697 | 156 068 737 |
| DeepSeek | 136 635 | 747 673 364 | 18 376 276 450 | 150 052 627 |
| MiniMax | 153 860 | 604 487 675 | 22 072 294 387 | 143 173 149 |
| cartes locales (Muse / Swift) | 111 308 | 497 959 263 | 11 747 434 704 | 122 403 943 |
| Qwen Cloud | 59 343 | 410 867 299 | 8 089 272 000 | 81 972 735 |
| Kimi | 48 418 | 285 339 968 | 6 696 791 556 | 27 032 265 |
| frognano | 1 539 | 1 144 660 | 0 | 208 927 |
| mellum | 4 | 42 264 | 616 | 8 212 |
| alpie | 1 | 4 | 209 | 2 |
| Mistral | 12 | 0 | 0 | 0 |
| **Total** | **1 012 082** | **6 056 712 239** | **138 078 988 530** | **1 117 966 779** |

```bash
python - <<'PY'
import csv, collections
chemin = "docs/cadrage/donnees-cout-visible/jetons-journal-hub-quotidien-20261216-20261228.csv"
champs = ["reponses", "entree_neuve", "entree_relue_du_cache", "sortie"]
totaux = collections.defaultdict(lambda: [0, 0, 0, 0])
with open(chemin, encoding="utf-8", newline="") as f:
    for r in csv.DictReader(f, delimiter=";"):
        for i, c in enumerate(champs):
            totaux[r["fournisseur"]][i] += int(r[c])
for nom, valeurs in sorted(totaux.items(), key=lambda item: -item[1][1]):
    print(nom, valeurs)
print("total", [sum(v[i] for v in totaux.values()) for i in range(4)])
PY
```

Sur ces treize jours, **95,8 %** de l'entrée a été relue du cache plutôt qu'écrite neuve. C'est pourquoi les colonnes sont gardées séparées : un total d'entrée lu comme un tout donnerait une image fausse de la consommation réelle. Le prix d'une entrée relue du cache est très inférieur à celui d'une entrée neuve chez les fournisseurs concernés (information rapportée par l'équipe qui tient l'instrument).

### 3.4 La part de CoursIA, et pourquoi elle ne vaut pas pour les autres

Le journal distingue trois origines : une session qui travaille dans un dossier de ce dépôt (**CoursIA**), une session qui travaille dans un autre dépôt (**autres dépôts**), et une session dont le dossier de travail n'a pas pu être rattaché (**non identifié**).

| Origine | Réponses | Entrée neuve | Entrée relue du cache | Sortie |
|---|---|---|---|---|
| CoursIA | 465 550 | 2 683 913 982 | 69 361 851 773 | 460 497 815 |
| autres dépôts | 500 698 | 3 143 745 783 | 67 121 661 723 | 593 623 014 |
| non identifié | 45 834 | 229 052 474 | 1 595 475 034 | 63 845 950 |
| **Part de CoursIA** | **46,0 %** | **44,3 %** | **50,2 %** | **41,2 %** |

Cette part est **une mesure**, mais elle ne vaut que pour les treize jours qu'elle couvre :

- la fenêtre est courte et tombe en fin d'année : rien ici ne permet de dire que l'activité des autres dépôts y est habituelle ;
- « CoursIA » veut dire « une session dont le dossier de travail est un dossier de ce dépôt » : un travail fait pour ce dépôt depuis un autre dossier est compté ailleurs, et un travail fait pour ce dépôt par un outil qui n'écrit pas dans ce dossier n'est pas compté du tout ;
- les sessions qui ne passent pas par ce journal n'y figurent pas : la part est donc une part **de ce que le journal voit**, pas de toute l'activité ;
- le reste des dépôts a son propre calendrier, ses propres crises et ses propres pics.

```bash
python - <<'PY'
import csv, collections
chemin = "docs/cadrage/donnees-cout-visible/jetons-journal-hub-quotidien-20261216-20261228.csv"
champs = ["reponses", "entree_neuve", "entree_relue_du_cache", "sortie"]
totaux = collections.defaultdict(lambda: [0, 0, 0, 0])
with open(chemin, encoding="utf-8", newline="") as f:
    for r in csv.DictReader(f, delimiter=";"):
        for i, c in enumerate(champs):
            totaux[r["depot"]][i] += int(r[c])
for nom, valeurs in totaux.items():
    print(nom, valeurs)
tout = [sum(v[i] for v in totaux.values()) for i in range(4)]
print("part de CoursIA (%)", [round(100 * a / b, 1) for a, b in zip(totaux["CoursIA"], tout)])
PY
```

### 3.5 Ce qui manque aux jetons

- **2025 et le début de 2026** : aucun compteur ne couvre cette période. Le compteur de la famille GLM a commencé le 30 juin 2026 et ne garde que 180 jours ; le registre du hub commence le 15 décembre 2026. Aucun relevé antérieur n'a été conservé.
- **Le lien avec les dépôts** : le compteur de la famille GLM ne distingue pas les dépôts ; le journal quotidien, si.
- **Les sessions hors journal** : elles ne sont pas comptées, ni pour leur nombre, ni pour leurs jetons — y compris les sessions d'un fournisseur qui ne passent pas par le hub.
- **Les tentatives écartées** : sur les treize jours, 6 297 réponses annulées par le client et 115 765 essais refusés ne sont pas comptés comme consommation.
- **La granularité par modèle, hors GLM** : pour les autres fournisseurs, le journal tient le nom du fournisseur, pas le modèle ; la décomposition par famille de modèles n'existe que là où un compteur la fournit.

## 4. L'énergie

**Non mesurée.** Aucun instrument du dépôt ne relève la puissance instantanée des cartes locales, ni leurs heures d'usage. Sans ces deux quantités, une énergie ne peut pas être estimée de façon honnête : la multiplier par une puissance supposée donnerait un chiffre qui aurait l'air mesuré.

Ce que le journal quotidien apporte est un **volume d'activité locale** (les entrées « cartes locales »), pas une consommation d'électricité. Le relevé de puissance et d'heures d'usage, par machine, reste un chantier ouvert : c'est le lot « énergie » de l'issue #34979.

## 5. Les dépenses

**Relevé en cours, publié après validation.**

Les montants, les factures et les identifiants de compte restent hors du dépôt, hors des pull requests et hors des tableaux de bord. Le relevé est en cours de constitution ; il sera publié ici après relecture et accord du mainteneur, en agrégats seulement.

Une remarque de méthode, applicable à la version qui viendra : les mêmes accès servent aussi à d'autres dépôts. Un total d'achat n'est pas la dépense de ce dépôt ; seule une part mesurée, comme celle du paragraphe 3.4, peut être qualifiée de « dépense de CoursIA ».

## 6. Ce qui n'est pas mesuré

| Ce qui manque | Pourquoi |
|---|---|
| L'argent | relevé en cours, publié après validation |
| L'énergie des cartes locales | pas de relevé de puissance ni d'heures d'usage |
| Les jetons avant le 30 juin 2026 | aucun compteur ne couvre cette période ; le compteur actuel ne garde que 180 jours (information rapportée par l'équipe qui le tient) |
| Les jetons des sessions hors journal | elles n'écrivent pas dans le journal, y compris les sessions d'un fournisseur qui ne passent pas par lui |
| Les réponses annulées et les essais refusés | ils ne sont pas comptés comme consommation : 6 297 et 115 765 sur treize jours |
| Le travail humain (relecture, arbitrage, enseignement) | aucune mesure, aucune méthodologie |
| L'étiquetage derrière les modèles | hors du périmètre du dépôt |

## 7. Recalculer chaque nombre

Toutes les commandes se lancent depuis un clone à jour, à la racine du dépôt. Les blocs `python` se collent tels quels dans un terminal.

```bash
# carnets, sources Lean et diaporamas, à une date donnée
sha=$(git rev-list -1 --before=2026-01-01T00:00:00Z origin/main)
git -c core.quotePath=false ls-tree -r --name-only "$sha" | grep -c '\.ipynb$'

# état du jour
git ls-files -- '*.ipynb' | wc -l
git ls-files -- '*.lean' | wc -l
git ls-files -- '*slides.md' | wc -l

# pull requests fusionnées par mois
gh api --paginate --slurp "repos/jsboige/CoursIA/pulls?state=closed&per_page=100" > export-pulls.json
python scripts/coordination/monthly_production.py export-pulls.json 2026-11

# catalogue
python -c "import json;print(len(json.load(open('COURSE_CATALOG.generated.json',encoding='utf-8'))))"

# preuves formelles
python scripts/lean/count_code_sorry.py --json

# jetons, depuis les copies du dépôt
python -c "import csv;r=list(csv.DictReader(open('docs/cadrage/donnees-cout-visible/jetons-compteur-glm-mensuel-20261226.csv',encoding='utf-8')));print(sum(int(x['jetons']) for x in r if x['modele']=='TOTAL'))"
python -c "import csv;r=list(csv.DictReader(open('docs/cadrage/donnees-cout-visible/jetons-journal-hub-quotidien-20261216-20261228.csv',encoding='utf-8'),delimiter=';'));print(sum(int(x['entree_neuve']) for x in r))"

# contrôles automatiques d'une pull request
gh api --paginate "repos/jsboige/CoursIA/commits/<sha>/check-runs?per_page=100" --jq '.check_runs[].conclusion' | sort | uniq -c
```

## 8. Ce qui reste à faire

- Publier la partie « argent », après relecture du relevé par le mainteneur.
- Mesurer l'énergie des cartes locales : puissance relevée et heures d'usage, par machine.
- Rendre la page reproductible dans le temps : un relevé automatique mensuel, pour qu'elle ne vieillisse pas.
- Réconcilier le catalogue et l'arbre : au 29 décembre, 376 carnets de l'arbre n'ont pas d'entrée au catalogue — 242 parce que le catalogue versionné est en retard, 119 écartés par sa règle, 15 hors du répertoire qu'il couvre — et 143 entrées ne correspondent plus à un chemin suivi par git.
- Faire pointer vers cette page les deux passages voisins qui l'appellent : le dialogue avec *Magnifica Humanitas*, qui écrit que tant que le dépôt n'a pas l'instrument de l'énergie, ce paragraphe « est une intention », et la position sur la Déclaration de Leiden, dont un principe demande de « documenter les coûts de calcul, d'accès et d'énergie » lorsqu'ils conditionnent la reproductibilité ou l'équité d'accès. Cette page y répond pour ce qui est mesuré ; l'énergie et l'argent restent vides, et la mesure et l'engagement ne se confondent pas.

## Voir aussi

- [README.md](https://github.com/jsboige/CoursIA/blob/main/README.md) — ce qu'est le dépôt, et par où commencer.
- [CONTRIBUTING.md](https://github.com/jsboige/CoursIA/blob/main/CONTRIBUTING.md) — comment contribuer, et qui fait quoi.
- [docs/README.md](https://github.com/jsboige/CoursIA/blob/main/docs/README.md) — l'index de la documentation.
- [magnifica-humanitas-dialogue.md](magnifica-humanitas-dialogue.md) — le dialogue qui demande que le coût du dépôt devienne visible.
- [leiden-declaration-position.md](leiden-declaration-position.md) — la position du dépôt sur la Déclaration de Leiden, et son principe sur les coûts visibles.
- [issue #34979](https://github.com/jsboige/CoursIA/issues/34979) — la demande qui a ouvert cette page, et l'état des lots.
- [`donnees-cout-visible/`](donnees-cout-visible/) — les trois relevés agrégés d'où viennent les chiffres de cette page.
