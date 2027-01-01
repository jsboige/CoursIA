#!/usr/bin/env python3
"""Refuser un notebook AJOUTE dont l'index de serie est deja pris dans son repertoire.

Origine -- #12753. Le 2026-08-24, la sous-serie `03-Deep-Learning` a recu deux
notebooks `3.1` a vingt-neuf minutes d'intervalle : `3.1-Retropropagation.ipynb`
(#12736) puis `3.1-Retropropagation-From-Scratch.ipynb` (#12468). Meme lane, meme
issue, et les deux mergés par le coordinateur. La lane n'avait pas faute : elle avait
ouvert une branche fraiche pour sortir une PR d'une file saturee -- manoeuvre
recommandee -- et l'ancienne PR est devenue mergeable derriere.

Le defaut etait cote merge-gate. Les gardes verifiaient les nits, le perimetre,
l'execution des cellules, le tag de grain, le cap de variation. Aucun ne demandait si
le contenu ajoute existait deja sur `main` sous un autre nom de fichier. Aucune dose
de vigilance supplementaire ne ferme un angle mort de cette classe.

CE QUE CE GARDE MESURE, ET CE QU'IL NE MESURE PAS
-------------------------------------------------
Il compare des **index de position dans une serie**, pas du contenu. Deux notebooks
qui traitent le meme sujet sous des index differents ne le declenchent pas ; deux
notebooks sans rapport qui se disputent l'index `3.1` le declenchent. C'est
volontaire : l'index est ce qui rend une serie navigable, et c'est la grandeur qu'une
machine peut trancher sans se tromper. La redondance de CONTENU reste un jugement
humain, et ce garde ne la certifie pas -- un vert dit « aucun index en conflit », il
ne dit jamais « aucun doublon ».

Portee : **uniquement les fichiers AJOUTES** par la revision examinee, confrontes
d'une part a la base, d'autre part **entre eux**. Les collisions deja presentes sur
`main` ne le font pas rougir -- sinon il serait rouge des sa naissance et chaque PR
echouerait sur une dette qu'elle n'a pas creee. Il empeche la recurrence, il ne solde
pas le passe. Les collisions existantes se traitent par une issue (cf. #12753), pas

Un notebook de la base **supprime par la revision** ne tient plus son slot : il est
soustrait de la confrontation (mesure #27125 fournee 1, premier renommage meme-slot
dans le perimetre du garde sur 695 renoms du ledger -- l'ancien nom etait rapporte
comme occupant alors qu'il n'existe plus a la tete). La collision renomme-contre-
son-cadavre etait un faux positif ; renomme-contre-un-SURVIVANT de la base reste un
vrai positif, et ajoute-contre-ajoute (#22059) reste couvert quel que soit deleted.
par un gate qui bloque tout le monde.

La comparaison ajoute/ajoute manquait (#22059). Mesure sur la collision `04-17` de
`GenAI/Audio/04-Applications` : deux carnets neufs y prennent le meme index dans la
meme fenetre de diff -- `Audio-04-17-MIR-Classique-Python` et `04-17-Basic-Pitch-Transcription` --
et l'organe rendait `collisions: 0`. Chacun etait libre dans la base ; aucun ne voyait
l'autre. L'organe frere `check_slot_reservation.py` documentait deja ce trou (defaut 4
de #15489) et le couvre en PREFLIGHT ; un preflight ne remplace pas un gate, parce
qu'il se saute. Le garde de merge doit voir la meme chose que lui, sinon le defaut
arrive jusqu'a `main` -- ou il n'a plus aucun organe pour le rattraper.

Cette comparaison a fait remonter un TROISIERME faux positif, cette fois cote index :
`GenAI/3D` porte `3D-01-NeRF-From-Scratch` et `3D-02-NeRF-Critic`, deux items
distincts (01 et 02) que la revue independante de #22118 (lane po-2025, temoin
f46403eb25b) a vus retomber sur la meme cle `3d`. Le `D` de `3D` n'est pas une
variante d'index mais la queue d'un prefixe de serie mixte ; la borne du canon
(`INDEX_RE`, lookahead negatif) rend ces noms `None` au lieu de les faire
collider. Le controle negatif ci-dessous le verrouille.

PORTEE DE LECTURE -- un vert ne dit pas « aucune collision dans cette serie » (#16040)
--------------------------------------------------------------------------------------
La portee ci-dessus borne les fichiers EXAMINES ; elle ne dit rien de ceux que le
lecteur d'index sait LIRE. `index_key` n'accepte que les noms dont l'index OUVRE le
nom. Mesure du 2026-09-13 sur `origin/main`, 1266 notebooks :

    223 lisibles par ce garde (17,6 %)      3.1-Retropropagation, 04-1-Educational
    641 a prefixe de serie, HORS portee     GameTheory-04c-NashExistence, SW-08-SHACL-Python
    402 sans index du tout, HORS portee     README-notes, MGS-26-Equilibrium

Le garde ne couvrait donc PAS la convention majoritaire du depot, celle que
`naming_canon.SERIES_NUM_RE` lisait pourtant deja. Depuis #16040 le denombrement
sort avant tout verdict, y compris quand la reponse est zero, pour qu'un vert se
lise « aucun index en conflit dans le perimetre affiche » et jamais « aucune
collision dans cette serie ». Cette ligne reste due maintenant que le perimetre est
plus large : elle dit ce qui demeure hors portee.

Elargir le lecteur a la forme prefixee a ete mesure puis ECARTE deux fois (#16040
point 2 en septembre, #33789 le 2026-12-22) : le filet aurait ramene des groupes
preexistants dont l'essentiel etaient des faux positifs de classes connues, et les
compter bruts (16 en septembre, 51 en decembre) ne disait pas combien resisteraient
a un tri.

LE LECTEUR PREFIXE -- la portee elargie, et le tri qui l'a permise (#33789 point 2)
----------------------------------------------------------------------------------
Mesure du 2026-12-25 sur `origin/main` (84ffb55c205c), 2999 notebooks suivis : 153
portent un index nu (5,1 %), 2646 un prefixe de serie suivi de son index (88,2 %),
200 aucun index lisible (6 a prefixe dont l'index reste illisible, 194 sans index).
Le garde ne jugeait donc plus qu'un nom sur vingt. Les
renommages au canon (#5081) ont entre-temps vide deux des classes de faux positifs
de septembre : la langue est desormais un suffixe TERMINAL (`SW-08-SHACL-CSharp` et
`-Python` sont lus comme deux rendus), et les categories a deux niveaux s'ecrivent
`Audio-04-13`. Groupes en collision sur `main`, une fois les noms prefixes lus avec
les regles d'alors : 46. Tries par classe :

    34  suffixes de rendu EMPILES   `-Python_en`, `-Lean-CSharp`, `-Lean_en` :
                                    `strip_lang` n'en retire qu'un
     4  decoupages `-PartN`         `Search-11b-...-Deep-Part2`, `-Part3`, `-Part4`
     2  artefacts `-output`         `SL-13-Discover-TPR-output-Python`, empiles
                                    eux aussi sur un suffixe de langue
     6  slots a plusieurs tenants   `Tweety-03` (5 carnets), `Tweety-04`, `App-02`,
                                    `App-17`, `App-18`, `Sudoku-10`

Les trois premieres classes sont mecaniquement separables ; le lecteur prefixe les
apprend (`render_stem`, `_same_item`) avant de juger. La derniere est une dette
reelle et preexistante : comme pour l'index nu, elle ne fait pas rougir (seuls les
AJOUTS sont juges), et un ajout qui est le RENDU d'un carnet deja en place sur le
slot -- le portage Python de `Tweety-03-Dung-CSharp` -- ne prend aucune position
neuve et n'est pas juge non plus. Sans cette regle, chaque portage de langue vers un
slot a plusieurs tenants aurait rougi contre les voisins de son jumeau.

Controle sur l'historique, rejoue commit par commit (`--first-parent`, depuis le
2026-11-25) : 4209 commits, dont 818 ajoutent des notebooks (2364 ajouts). Le garde
d'avant en aurait rougi 1, celui-ci 1 aussi -- pas le meme :

  - `a2149380214b` (#30163), rouge AVANT, vert maintenant : l'ajout
    `03b_Typed_Decisions_System1-Part1-MoteursExternes` etait lu comme un second
    tenant du slot `3b` de `03b_Typed_Decisions_System1`. C'en est la premiere
    partie ; la regle `-PartN` vaut aussi pour l'index nu, et ce faux positif tombe.
  - `ec71c869d7e8` (#31245), vert AVANT (hors portee), rouge maintenant : le portage
    `SW-11-KnowledgeGraphs-Rust` aurait rougi contre `SW-11-CSharp-KnowledgeGraphs`
    et `SW-11-Python-KnowledgeGraphs`. FAUX POSITIF d'une classe que ce lecteur ne
    sait pas trier : la langue en INFIXE, que `strip_lang` ne retire pas. Elle
    n'est pas apprise, parce qu'elle n'existe plus : ces deux carnets ont ete
    renommes au canon, et aucun nom de `main` ne porte `-CSharp-`, `-Python-`,
    `-Rust-` ou `-FSharp-` suivi d'un titre (0 sur 2999 a la tete mesuree ; le
    `-Lean-` en infixe y est un mot du titre ou la tete d'un suffixe empile). Un
    nom de cette forme qui reviendrait ferait rougir les portages de son slot --
    la reponse est de le renommer.

Les cas cites en septembre comme matiere a arbitrage (`GameTheory-06f`, `-06g`,
`-17c`, `SL-12b`) ne sont plus en collision sur `main`.

Restent HORS portee, et comptes comme tels : les noms a prefixe dont l'index n'est
pas lisible (`Gen3D-04-3DGS-...` : la borne du canon refuse un index suivi d'un
niveau qui commence par un chiffre puis une lettre) et les noms sans index.

RENAMES -- un ajout deguise (#15489)
------------------------------------
Un `git mv vers-un-index-deja-pris` est precisement la collision que ce garde
existe pour attraper, et c'etait le seul chemin qui lui echappait : par defaut Git
presente un rename de contenu identique comme `R100`, que `--diff-filter=A` ecarte.
La revision est donc lue en `--no-renames`, ou le rename apparait pour ce qu'il est
du point de vue de l'index : une position liberee et une position occupee. Le
rename reste une manoeuvre legitime (cf. #12753) ; c'est l'index en conflit qui est
fautif, pas le deplacement.

DEUX FAUX POSITIFS QUE LE PREMIER JET PRODUISAIT
------------------------------------------------
Mesure repo-wide au moment d'ecrire ce fichier : 1116 notebooks sur `main`, un
prefixe numerique naif accusait **17** collisions dont **1** seule etait reelle.

1. Series a DEUX niveaux. `GenAI/Audio/04-Applications` porte `04-1-...` a
   `04-13-...` : le premier nombre est la **categorie**, le second l'**item**. La cle
   est `04-1`, pas `04`. Lire seulement le premier nombre transforme une serie bien
   formee de treize notebooks en treize collisions.
2. Paires de langue. `GameTheory/SocialChoice` porte
   `ChoixSocial-01-Arrow-Impossibility-Theorem-Python.ipynb` et son frere `-Csharp`. Ce sont deux
   rendus du meme item, par convention du depot -- pas deux items en conflit. Idem
   pour les siblings `_en` de la convention i18n #4980.

Les deux sont couverts par des tests. Un motif de detection se valide par ses **faux
negatifs et ses faux positifs**, jamais par ses hits.

Usage
-----
    python scripts/notebook_tools/check_duplicate_notebook_index.py --base origin/main
    python scripts/notebook_tools/check_duplicate_notebook_index.py --base origin/main --json
    python scripts/notebook_tools/check_duplicate_notebook_index.py --self-test

Sortie : 0 = aucune collision introduite ; 1 = collision ; 2 = erreur d'invocation.
Le denombrement des fichiers examines est TOUJOURS imprime, y compris quand la
reponse est zero : « rien trouve » et « rien regarde » ne doivent jamais partager la
meme sortie.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from pathlib import Path

# Grammaire de nom partagee avec les autres gardes de nommage (#5081/#15489).
# `LANG_SUFFIXES`, `INDEX_RE` (index multi-niveaux + lettre d'accretion) et les
# deux primitives vivaient ici avant d'etre extraites dans `nommage/naming_canon.py` :
# le garde de zero-pad lisait la meme realite avec un autre motif. Une seule
# lecture, un seul endroit ou la corriger.
_here = str(Path(__file__).resolve().parent)
if _here not in sys.path:
    sys.path.insert(0, _here)
from nommage.naming_canon import (  # noqa: E402
    SERIES_NUM_RE,
    SERIES_PREFIX_PATTERN,
    index_key,
    is_from_scratch_accretion,
    strip_lang,
)

# Prefixe de serie SUIVI d'un index : `GameTheory-04c-...`, `Audio-04-13-...`. Le
# fragment de prefixe est celui du canon (#31973 : partage, jamais recopie) ; le
# lookahead exige un chiffre, donc `Lab2-RFP-Analysis` (aucun niveau numerique apres
# un tiret) n'ouvre pas un index.
_PREFIXED_RE = re.compile(r"^(?P<prefix>" + SERIES_PREFIX_PATTERN + r")-(?=\d)")
# Decoupage d'un carnet long : `-Part2`, `-Part3-SousTitre`. Borne par un tiret ou
# la fin du nom, pour ne pas lire `-Partition` ni `-Particules`.
_PART_RE = re.compile(r"-part(\d+)(?=-|$)", re.IGNORECASE)
# Rendu execute conserve a cote de sa source (`SL-13-...-output-Python`).
_OUTPUT_RE = re.compile(r"-output$", re.IGNORECASE)


def render_stem(filename: str) -> str:
    """Nom debarrasse de TOUTES ses marques de rendu, pas seulement de la derniere.

    `strip_lang` retire un suffixe terminal, et un seul. Les noms au canon en
    empilent : `-Python_en` (traduction d'un rendu Python), `-Lean-CSharp` (rendu
    C# d'un carnet qui pilote Lean), `-output-Python` (rendu execute). Lus avec un
    seul retrait, `X-Python` et `X-Python_en` deviennent `X` et `X-Python` -- deux
    carnets distincts sur le meme slot, c'est-a-dire 36 des 46 groupes mesures le
    2026-12-25 (34 par la langue seule, 2 avec `-output`). Le retrait est donc
    repete jusqu'au point fixe.
    """
    stem = strip_lang(filename)
    while True:
        shorter = _OUTPUT_RE.sub("", strip_lang(stem))
        if shorter == stem:
            return stem
        stem = shorter


def slot_key(filename: str) -> str | None:
    """Position de serie d'un nom, ou None si le garde ne sait pas la lire.

    Deux formes : l'index qui OUVRE le nom (`3.1-...` -> `3.1`, lecture d'origine,
    inchangee) et l'index qui suit un prefixe de serie (`GameTheory-04c-...` ->
    `gametheory:4c`, `Audio-04-13-...` -> `audio:4.13`). Le prefixe fait partie de
    la cle : deux series qui cohabitent dans un repertoire (`App-02`, `CSP-02`) ne
    se disputent rien.
    """
    key = index_key(filename)
    if key is not None:
        return key
    stem = render_stem(filename)
    m = _PREFIXED_RE.match(stem)
    if not m:
        return None
    # Le tiret ajoute donne a `INDEX_RE` le separateur qu'il attend apres l'index,
    # y compris quand le nom s'arrete la (`MIMO-01`, une fois le rendu retire).
    key = index_key(stem[m.end():] + "-")
    if key is None:
        return None
    return "%s:%s" % (m.group("prefix").lower(), key)


def _item(filename: str) -> tuple[str, int | None]:
    """(tete du nom, numero de partie) d'un carnet, rendus retires."""
    stem = render_stem(filename).lower()
    m = _PART_RE.search(stem)
    if not m:
        return stem, None
    return stem[: m.start()], int(m.group(1))


def _same_item(a: str, b: str) -> bool:
    """Deux noms du meme slot designent-ils le MEME carnet ?

    Oui s'ils ne different que par leurs marques de rendu (langue, traduction,
    `-output`). Oui aussi si l'un est une PARTIE de l'autre : numeros de partie
    differents, et la tete de l'un prolonge celle de l'autre
    (`...-ArbreCouvrant-Part2-...` continue `...-ArbreCouvrantLineaireDeterministe`).
    Oui enfin si l'un est l'accretion C# « from scratch » de l'autre
    (`<parent>-From-Scratch-CSharp`, #34786) : elle se range derriere son parent.
    Deux noms qui portent le MEME numero de partie sous des titres differents ne
    sont pas la suite l'un de l'autre : ils se disputent la position.
    """
    if render_stem(a).lower() == render_stem(b).lower():
        return True
    if is_from_scratch_accretion(a, b):
        return True
    head_a, part_a = _item(a)
    head_b, part_b = _item(b)
    if part_a == part_b:
        return False
    return head_a.startswith(head_b) or head_b.startswith(head_a)


def _git(args):
    env = dict(os.environ, MSYS_NO_PATHCONV="1")
    r = subprocess.run(["git", "-c", "core.quotePath=false"] + args, capture_output=True, text=True,
                       encoding="utf-8", errors="replace", env=env)
    if r.returncode != 0:
        raise RuntimeError("git %s -> %s" % (" ".join(args), (r.stderr or "").strip()[:200]))
    return r.stdout


def added_notebooks(base, head):
    """Notebooks AJOUTES par la revision, RENAMES repliés en suppressions + additions.

    `--no-renames` est le coeur du garde, pas un detail d'invocation. Sans lui,
    `git mv 3.1-Autre.ipynb 3.1-Retropropagation.ipynb` sort en `R` (similarite
    100 %), `--diff-filter=A` ne le retient pas, et la collision d'index -- qui est
    exactement ce qu'un rename produit -- reste invisible. Le rename est une
    manoeuvre legitime (cf. #12753) ; c'est l'index occupe qui est fautif, et une
    vue qui l'efface transforme le garde en filtre a trous.
    """
    out = _git(["diff", "--no-renames", "--diff-filter=A", "--name-only",
                "%s...%s" % (base, head)])
    return [l.strip() for l in out.splitlines() if l.strip().lower().endswith(".ipynb")]


def deleted_notebooks(base, head):
    """Notebooks SUPPRIMES par la revision (renames deplies compris).

    Un rename sort ici ET dans ``added_notebooks`` sous ``--no-renames``. Soustraire
    ces chemins des tenants de la base est ce qui distingue « le slot est libere par
    le renommage lui-meme » (faux positif, #27125) de « le slot reste tenu a la tete »
    (vrai positif) : la suppression est lue dans la MEME fenetre --no-renames que
    l'ajout, jamais dans un etat de l'arbre.
    """
    out = _git(["diff", "--no-renames", "--diff-filter=D", "--name-only",
                "%s...%s" % (base, head)])
    return [l.strip() for l in out.splitlines() if l.strip().lower().endswith(".ipynb")]


def notebooks_at(ref):
    out = _git(["ls-tree", "-r", "--name-only", ref])
    return [l.strip() for l in out.splitlines() if l.strip().lower().endswith(".ipynb")]


def _same_slot(b, other):
    """Deux noms se disputent-ils le meme index dans le meme repertoire ?

    Trois conditions : position lisible et identique (`slot_key` : index nu ou
    index a prefixe de serie), noms distincts, et pas deux formes du meme carnet
    (`_same_item` : rendus de langue, siblings i18n `_en` de #15489, artefact
    `-output`, parties d'un decoupage). Elles sont celles deja appliquees a la
    base ; la comparaison ajoute/ajoute les reutilise telles quelles plutot que
    d'en ecrire une variante -- deux jeux de regles divergeraient au premier
    amendement.
    """
    key = slot_key(b)
    if key is None or other == b or slot_key(other) != key:
        return False
    return not _same_item(b, other)


def collisions(added, base_files, deleted=frozenset()):
    """Chaque fichier ajoute dont l'index est deja tenu -- dans la base OU par un
    autre ajout de la MEME revision (#22059). Les chemins de ``deleted`` sont des
    notebooks de la base supprimes par la revision : ils ne tiennent plus rien.

    Un ajout qui est une autre FORME d'un carnet deja en place sur le slot (son
    portage dans une autre langue, sa traduction, sa partie suivante) ne prend
    aucune position neuve : il n'est pas juge, meme si le slot porte par ailleurs
    d'autres tenants. Ces tenants-la sont une dette de la base, que cette revision
    n'a ni creee ni aggravee (#33789 : `Tweety-03` porte cinq carnets ; le portage
    de l'un d'eux ne se dispute rien avec les quatre autres)."""
    by_dir = {}
    for p in base_files:
        if p in deleted:
            continue
        d, b = os.path.split(p)
        by_dir.setdefault(d, []).append((b, "base"))
    for p in added:
        d, b = os.path.split(p)
        by_dir.setdefault(d, []).append((b, "added"))

    found = []
    seen = set()
    for p in added:
        d, b = os.path.split(p)
        key = slot_key(b)
        if key is None:
            continue
        if any(origin == "base" and other != b and slot_key(other) == key
               and _same_item(b, other)
               for other, origin in by_dir.get(d, [])):
            continue
        for other, origin in by_dir.get(d, []):
            if not _same_slot(b, other):
                continue
            # Chemin de depot : separateur POSIX, jamais os.sep (backslash sous
            # Windows). La sortie est lue par des humains ET comparee a des chemins
            # git, qui n'utilisent que "/".
            conflict = "%s/%s" % (d, other) if d else other
            # La relation se lit deux fois (A contre B, puis B contre A). Une
            # collision est une relation, pas deux evenements : la rapporter une
            # fois garde le compte lisible quand les deux cotes sont ajoutes.
            pair = tuple(sorted((p, conflict)))
            if pair in seen:
                continue
            seen.add(pair)
            found.append({"added": p, "index": key,
                          "conflicts_with": conflict,
                          "conflicts_with_origin": origin})
    return found


def perimeter(files):
    """Portee MESUREE du lecteur d'index sur une population de notebooks (#16040).

    Le garde compare les noms dont il sait lire la position (`slot_key`) : ceux
    dont l'index OUVRE le nom, et ceux dont l'index suit un prefixe de serie
    (`<Prefixe>-<num>`, la convention MAJORITAIRE du depot, lue depuis #33789).
    Les autres restent hors portee : un prefixe de serie dont l'index n'est pas
    lisible (reconnu par `SERIES_NUM_RE`, refuse par la borne de `INDEX_RE`), ou
    aucun index du tout.

    Ce denombrement existe parce qu'un vert ne doit jamais se lire « aucune
    collision dans cette serie » quand il ne dit que « aucune collision dans mon
    perimetre ». Mesures sur `origin/main` : 223 lisibles sur 1266 le 2026-09-13
    (17,6 %, index nu seul) ; 153 sur 2999 le 2026-12-25 avec le meme lecteur
    (5,1 %), et 2799 sur 2999 une fois la forme prefixee lue (93,3 %).

    Les trois anciennes cles gardent leur sens : `index_readable` compte les
    index nus, `series_prefix_out_of_scope` les prefixes restes ILLISIBLES,
    `no_index` le reste. `series_prefix_readable` et `readable` sont neuves.
    """
    bare = prefixed = unread_prefix = 0
    for p in files:
        b = os.path.basename(p)
        if index_key(b) is not None:
            bare += 1
        elif slot_key(b) is not None:
            prefixed += 1
        elif SERIES_NUM_RE.match(strip_lang(b)):
            unread_prefix += 1
    return {"examined": len(files), "readable": bare + prefixed,
            "index_readable": bare,
            "series_prefix_readable": prefixed,
            "series_prefix_out_of_scope": unread_prefix,
            "no_index": len(files) - bare - prefixed - unread_prefix}


def perimeter_line(per):
    """Rendu humain du perimetre. Imprime AVANT tout verdict, sans exception."""
    n = per["examined"]
    pct = (100.0 * per["readable"] / n) if n else 0.0
    return ("PERIMETRE du lecteur d'index : %d/%d notebooks lisibles (%.1f%%), "
            "dont %d a index nu et %d a prefixe de serie -- %d a prefixe d'index "
            "illisible et %d sans index sont HORS de portee : ce garde ne les "
            "compare jamais."
            % (per["readable"], n, pct, per["index_readable"],
               per["series_prefix_readable"],
               per["series_prefix_out_of_scope"], per["no_index"]))


# ---------------------------------------------------------------- self-test
_CASES = [
    ("3.1-Retropropagation.ipynb", "3.1"),
    ("3.1-Retropropagation-From-Scratch.ipynb", "3.1"),
    ("04-13-Audiobook-Agentique-Python.ipynb", "4.13"),
    ("04-01-Educational-Audio-Content-Python.ipynb", "4.1"),
    ("22_Evaluating_Generated_Text.ipynb", "22"),
    ("22_TensorSharp_DotNet_Inference.ipynb", "22"),
    ("01-Arrow-Impossibility-Theorem-Python.ipynb", "1"),
    # Prefixe de serie mixte (chiffre + lettre) : `3D` est un prefixe, `01`/`02` le
    # vrai index. Le lookahead de INDEX_RE rend ces noms None (hors portee) au lieu
    # de les faire retomber sur une cle `3d` commune -- le faux positif #22118.
    ("3D-01-NeRF-From-Scratch.ipynb", None),
    ("3D-02-NeRF-Critic.ipynb", None),
    # Variantes a suffixe de lettre (serie 02-ML-Cours). Trouvees par le balayage
    # repo-wide, pas par ce jeu de cas : c'est pourquoi le balayage existe.
    ("2.3b-Naive-Bayes-Generatif.ipynb", "2.3b"),
    ("2.8b-Theorie-PAC-Lean.ipynb", "2.8b"),
    ("2.8c-Borne-Temoin-Concentration.ipynb", "2.8c"),
    ("MGS-26-EquilibriumOptimizer-vs-Mealpy.ipynb", None),
    ("README-notes.ipynb", None),
]

# Position lue par le garde (#33789) : l'index nu d'origine, plus l'index qui suit
# un prefixe de serie. Les noms sont des jouets -- aucune serie `Serie-` ou
# `Atelier-` n'existe dans l'arbre.
_SLOT_CASES = [
    ("3.1-Retropropagation.ipynb", "3.1"),
    ("Serie-04c-Equilibre-Python.ipynb", "serie:4c"),
    ("Serie-04-Equilibre-CSharp.ipynb", "serie:4"),
    # Deux niveaux APRES le prefixe : categorie puis item, comme pour l'index nu.
    ("Atelier-04-13-Livre-Audio-Python.ipynb", "atelier:4.13"),
    ("Atelier-04-01-Contenu-Python.ipynb", "atelier:4.1"),
    # Prefixe a plusieurs tokens (#31801) : il entre en entier dans la cle.
    ("Serie-Py-Cloud-07-Deploiement.ipynb", "serie-py-cloud:7"),
    # Le nom s'arrete a l'index une fois le rendu retire.
    ("Serie-01-Lean.ipynb", "serie:1"),
    # Hors portee, et rendus None plutot qu'une cle fausse : index suivi d'un
    # niveau chiffre+lettre (la borne #22118 du canon), prefixe sans index.
    ("Vol3D-04-3DGS-Reconstruction-Python.ipynb", None),
    ("Lab2-Analyse-Appel-Offres.ipynb", None),
]

_SCENARIOS = [
    ("VRAI POSITIF  index 3.1 deja pris",
     ["a/03-DL/3.1-Retropropagation-From-Scratch.ipynb"],
     ["a/03-DL/3.1-Retropropagation.ipynb"], 1),
    ("VRAI POSITIF  index 22 deja pris",
     ["g/Texte/22_TensorSharp_DotNet_Inference.ipynb"],
     ["g/Texte/22_Evaluating_Generated_Text.ipynb"], 1),
    ("FAUX POSITIF  serie a deux niveaux 04-1 vs 04-2",
     ["g/Audio/04-02-Transcription-Pipeline-Python.ipynb"],
     ["g/Audio/04-01-Educational-Audio-Content-Python.ipynb"], 0),
    ("FAUX POSITIF  paire de langue Csharp",
     ["s/01-Arrow-Impossibility-Theorem-CSharp.ipynb"],
     ["s/01-Arrow-Impossibility-Theorem-Python.ipynb"], 0),
    ("FAUX POSITIF  sibling i18n _en",
     ["s/07-Shapley_en.ipynb"], ["s/07-Shapley.ipynb"], 0),
    ("FAUX POSITIF  meme index, repertoire different",
     ["x/3.1-Autre.ipynb"], ["y/3.1-Retropropagation.ipynb"], 0),
    ("FAUX POSITIF  prefixe alphabetique sans index",
     ["s/MGS-27-Forensic.ipynb"], ["s/MGS-26-Equilibrium.ipynb"], 0),
    ("FAUX POSITIF  variantes a lettre 2.8b vs 2.8c",
     ["m/02-ML/2.8c-Borne-Temoin-Concentration.ipynb"],
     ["m/02-ML/2.8b-Theorie-PAC-Lean.ipynb"], 0),
    ("FAUX POSITIF  variante a lettre vs numerique nu 2.3b vs 2.5b",
     ["m/02-ML/2.5b-Calibration-Probabilites.ipynb"],
     ["m/02-ML/2.3b-Naive-Bayes-Generatif.ipynb"], 0),
    ("VRAI POSITIF  meme lettre, meme index 2.8b",
     ["m/02-ML/2.8b-Autre-Sujet.ipynb"],
     ["m/02-ML/2.8b-Theorie-PAC-Lean.ipynb"], 1),
    ("NEGATIF       aucun ajout",
     [], ["a/03-DL/3.1-Retropropagation.ipynb"], 0),
    # --- ajoute contre ajoute (#22059) : la base ne porte AUCUN des deux index
    # en conflit, c'est la fenetre de diff elle-meme qui les met face a face.
    ("VRAI POSITIF  deux AJOUTS, meme index, meme repertoire",
     ["g/Audio/04-17-MIR-Classique-Python.ipynb",
      "g/Audio/04-17-Basic-Pitch-Transcription.ipynb"],
     ["g/Audio/04-16-SheetSage2.ipynb"], 1),
    ("FAUX POSITIF  deux ajouts, meme index, repertoires differents",
     ["g/Audio/04-17-MIR.ipynb", "q/Audio/04-17-Basic.ipynb"],
     ["g/Audio/04-16-SheetSage2.ipynb"], 0),
    ("FAUX POSITIF  deux ajouts, siblings de langue du meme item",
     ["s/07-Shapley.ipynb", "s/07-Shapley_en.ipynb"],
     ["s/06-Trust.ipynb"], 0),
    ("VRAI POSITIF  deux ajouts, meme index, la base en tient deja un troisieme",
     ["a/03-DL/3.1-From-Scratch.ipynb", "a/03-DL/3.1-Autre.ipynb"],
     ["a/03-DL/3.1-Retropropagation.ipynb"], 3),
    # Controle negatif #22118 (revue independante po-2025, temoin f46403eb25b) :
    # deux ajouts de la MEME fenetre, meme repertoire, prefixe mixte 3D -- indices
    # reels 01 et 02 distincts. Sans la borne du canon, les deux retombaient sur la
    # cle `3d` et cette comparaison les faisait rougir. Attendu : 0.
    ("FAUX POSITIF  deux ajouts, prefixe mixte 3D-01 vs 3D-02",
     ["g/3D/3D-01-NeRF-From-Scratch.ipynb",
      "g/3D/3D-02-NeRF-Critic.ipynb"],
     [], 0),
    # --- index a prefixe de serie (#33789) : la convention majoritaire du depot.
    # Chaque classe de faux positif triee le 2026-12-25 a son controle negatif, et
    # chaque regle qui absout a un controle positif voisin qui prouve qu'elle
    # n'absout pas tout.
    ("VRAI POSITIF  prefixe de serie, index 3 deja pris",
     ["s/Serie-03-Autre-Sujet-Python.ipynb"],
     ["s/Serie-03-Graphes-Python.ipynb"], 1),
    ("VRAI POSITIF  prefixe, deux niveaux 04-13 deja pris",
     ["s/Atelier-04-13-Beta-Python.ipynb"],
     ["s/Atelier-04-13-Alpha-Python.ipynb"], 1),
    ("FAUX POSITIF  prefixe, deux niveaux 04-13 vs 04-01",
     ["s/Atelier-04-13-Beta-Python.ipynb"],
     ["s/Atelier-04-01-Alpha-Python.ipynb"], 0),
    ("FAUX POSITIF  prefixe, lettre d'accretion 03b vs 03",
     ["s/Serie-03b-Variante-Python.ipynb"],
     ["s/Serie-03-Graphes-Python.ipynb"], 0),
    ("FAUX POSITIF  deux series dans le meme repertoire",
     ["s/Atelier-03-Graphes-Python.ipynb"],
     ["s/Serie-03-Graphes-Python.ipynb"], 0),
    ("FAUX POSITIF  rendus empiles -Python_en",
     ["s/Serie-03-Graphes-Python_en.ipynb"],
     ["s/Serie-03-Graphes-Python.ipynb"], 0),
    ("FAUX POSITIF  rendus empiles -Lean-CSharp vs -Lean-Python",
     ["s/Serie-05-Preuve-Lean-CSharp.ipynb"],
     ["s/Serie-05-Preuve-Lean-Python.ipynb"], 0),
    ("FAUX POSITIF  artefact -output avant le suffixe de langue",
     ["s/Serie-06-Mesure-output-Python.ipynb"],
     ["s/Serie-06-Mesure-Python.ipynb"], 0),
    ("FAUX POSITIF  partie 2 d'un carnet decoupe",
     ["s/Serie-07-Long-Part2-Suite-Python.ipynb"],
     ["s/Serie-07-LongTitre-Python.ipynb"], 0),
    ("VRAI POSITIF  meme numero de partie, titres differents",
     ["s/Serie-07-Long-Part2-Autre-Python.ipynb"],
     ["s/Serie-07-Long-Part2-Suite-Python.ipynb"], 1),
    ("VRAI POSITIF  -Partition n'est pas une partie",
     ["s/Serie-08-Partition-Python.ipynb"],
     ["s/Serie-08-Graphes-Python.ipynb"], 1),
    ("FAUX POSITIF  portage d'un tenant d'un slot a plusieurs tenants",
     ["s/Serie-09-Dung-Python.ipynb"],
     ["s/Serie-09-Dung-CSharp.ipynb", "s/Serie-09-QBF-CSharp.ipynb"], 0),
    ("VRAI POSITIF  tenant NEUF sur un slot a plusieurs tenants",
     ["s/Serie-09-Revision-Python.ipynb"],
     ["s/Serie-09-Dung-CSharp.ipynb", "s/Serie-09-QBF-CSharp.ipynb"], 2),
    ("VRAI POSITIF  deux ajouts prefixes, meme index",
     ["s/Serie-10-Alpha-Python.ipynb", "s/Serie-10-Beta-Python.ipynb"],
     ["s/Serie-09-Dung-CSharp.ipynb"], 1),
    ("FAUX POSITIF  deux ajouts prefixes, jumeaux de langue",
     ["s/Serie-10-Alpha-Python.ipynb", "s/Serie-10-Alpha-Rust.ipynb"],
     ["s/Serie-09-Dung-CSharp.ipynb"], 0),
    # Accretion C# « from scratch » (#34786) ; autres controles : test_from_scratch_accretion.py
    ("FAUX POSITIF  jumeau C# et accretion from scratch ajoutes ensemble",
     ["s/Serie-11-Donnees-CSharp.ipynb", "s/Serie-11-Donnees-From-Scratch-CSharp.ipynb"],
     ["s/Serie-11-Donnees-Python.ipynb"], 0),
    ("VRAI POSITIF  accretion from scratch d'un AUTRE sujet",
     ["s/Serie-11-Autre-From-Scratch-CSharp.ipynb"],
     ["s/Serie-11-Donnees-Python.ipynb"], 1),
    # Limite DITE, pas couverte : l'index de ces deux noms n'est pas lisible, ils
    # restent hors portee et le perimetre imprime les compte comme tels.
    ("HORS PORTEE   prefixe d'index illisible, meme position",
     ["s/Vol3D-04-3DGS-Alpha-Python.ipynb"],
     ["s/Vol3D-04-3DGS-Beta-Python.ipynb"], 0),
    # --- les deux ecarts du rejeu d'historique (2026-11-25 -> 2026-12-25), tels
    # que les commits les portaient. Le premier est un faux positif du garde
    # d'avant, leve par la regle `-PartN` qui vaut aussi pour l'index nu.
    ("FAUX POSITIF  index nu, partie 1 du carnet en place (a2149380214b)",
     ["g/Texte/03b_Typed_Decisions_System1-Part1-MoteursExternes.ipynb"],
     ["g/Texte/03b_Typed_Decisions_System1.ipynb"], 0),
    # Le second est un faux positif du lecteur prefixe, DIT et non trie : la
    # langue en infixe n'est pas un rendu que `strip_lang` sait retirer. Aucun nom
    # de `main` n'a plus cette forme ; ce cas fige la limite pour qu'un
    # amendement qui l'apprendrait le fasse en connaissance de cause.
    ("LIMITE DITE   langue en infixe lue comme un autre carnet (ec71c869d7e8)",
     ["w/SW-11-KnowledgeGraphs-Rust.ipynb"],
     ["w/SW-11-CSharp-KnowledgeGraphs.ipynb",
      "w/SW-11-Python-KnowledgeGraphs.ipynb"], 2),
]

# --- renommages meme-slot (#27125) : la suppression soustrait le tenant ---------
# Un --no-renames deplie un rename en suppression + ajout : sans soustraire la
# suppression, le garde rapportait le renomme contre son propre ancien nom.
_SCENARIOS_DELETED = [
    ("FAUX POSITIF  rename meme-slot, l'ancien nom est supprime",
     ["g/Video/02-2-Generation-Video-Legere-Python.ipynb"],
     ["g/Video/02-2-LTX-Video-Lightweight.ipynb"],
     {"g/Video/02-2-LTX-Video-Lightweight.ipynb"}, 0),
    ("VRAI POSITIF  rename meme-slot, un AUTRE tenant survit",
     ["g/Video/02-2-Generation-Video-Legere-Python.ipynb"],
     ["g/Video/02-2-LTX-Video-Lightweight.ipynb",
      "g/Video/02-2-Ancien-Autre.ipynb"],
     {"g/Video/02-2-LTX-Video-Lightweight.ipynb"}, 1),
    ("VRAI POSITIF  suppression etrangere, le tenant reste",
     ["g/Video/04-5-Video-Cloud-API-Python.ipynb"],
     ["g/Video/04-5-MiniMax-H3-Cloud-Video.ipynb",
      "g/Audio/02-03-MusicGen-Generation-Python.ipynb"],
     {"g/Audio/02-03-MusicGen-Generation-Python.ipynb"}, 1),
]


_PERIMETER_CASES = [
    # Un denombrement d'absence se valide par controles positif ET negatif : le
    # positif prouve que le compteur TIRE, le negatif qu'il ne compte pas n'importe
    # quoi, et la population vide qu'il ne divise pas par zero en s'affichant.
    # Attendu : (index nu, prefixe lu, prefixe illisible, sans index).
    ("POSITIF    une de chaque classe",
     ["m/03-DL/3.1-Retropropagation.ipynb",
      "g/GameTheory-04c-NashExistence-CSharp.ipynb",
      "s/Vol3D-04-3DGS-Reconstruction-Python.ipynb",
      "g/README-notes.ipynb"], (1, 1, 1, 1)),
    ("POSITIF    la convention majoritaire compte desormais DANS la portee",
     ["g/GameTheory-04c-NashExistence.ipynb",
      "g/GameTheory-06f-Bounded-Agents.ipynb",
      "G/SW-08-SHACL-Python.ipynb"], (0, 3, 0, 0)),
    ("FRONTIERE  prefixe alphabetique et index nu s'excluent (^\\d vs ^[A-Za-z])",
     ["g/MGS-26-Equilibrium.ipynb", "m/22_Evaluating_Generated_Text.ipynb"],
     (1, 1, 0, 0)),
    ("NEGATIF    un prefixe sans index n'est lu par aucun des deux lecteurs",
     ["s/Lab2-Analyse-Appel-Offres.ipynb"], (0, 0, 0, 1)),
    ("NEGATIF    population vide",
     [], (0, 0, 0, 0)),
]


def self_test():
    ko = 0
    print("--- extraction d'index (%d cas) ---" % len(_CASES))
    for name, want in _CASES:
        got = index_key(name)
        ok = got == want
        ko += 0 if ok else 1
        print("  %-4s %-46s -> %-6s (attendu %s)"
              % ("OK" if ok else "KO", name, got, want))

    print("")
    print("--- position lue, index nu ou a prefixe de serie (%d cas) ---"
          % len(_SLOT_CASES))
    for name, want in _SLOT_CASES:
        got = slot_key(name)
        ok = got == want
        ko += 0 if ok else 1
        print("  %-4s %-46s -> %-18s (attendu %s)"
              % ("OK" if ok else "KO", name, got, want))

    print("")
    print("--- collisions (controles positifs ET negatifs) ---")
    for label, added, base, want in _SCENARIOS:
        got = len(collisions(added, base))
        ok = got == want
        ko += 0 if ok else 1
        print("  %-4s %-62s -> %d (attendu %d)"
              % ("OK" if ok else "KO", label, got, want))

    print("")
    print("--- collisions avec suppressions soustraites (renommages #27125) ---")
    for label, added, base, deleted, want in _SCENARIOS_DELETED:
        got = len(collisions(added, base, deleted=deleted))
        ok = got == want
        ko += 0 if ok else 1
        print("  %-4s %-48s -> %d (attendu %d)"
              % ("OK" if ok else "KO", label, got, want))

    print("")
    print("--- perimetre du lecteur d'index (#16040) ---")
    for label, files, want in _PERIMETER_CASES:
        per = perimeter(files)
        got = (per["index_readable"], per["series_prefix_readable"],
               per["series_prefix_out_of_scope"], per["no_index"])
        ok = got == tuple(want)
        ko += 0 if ok else 1
        print("  %-4s %-52s -> %s (attendu %s)"
              % ("OK" if ok else "KO", label, got, tuple(want)))
        # La ligne doit s'afficher sur tous les cas, population vide comprise.
        print("        %s" % perimeter_line(per))

    total = (len(_CASES) + len(_SLOT_CASES) + len(_SCENARIOS)
             + len(_SCENARIOS_DELETED) + len(_PERIMETER_CASES))
    print("")
    print("%s : %d cas, %d echec(s)" % ("ECHEC" if ko else "SUCCES", total, ko))
    return 1 if ko else 0


def main():
    ap = argparse.ArgumentParser(
        description="Refuser un notebook ajoute dont l'index de serie est deja pris.")
    ap.add_argument("--base", default="origin/main", help="revision de base (defaut: origin/main)")
    ap.add_argument("--head", default="HEAD", help="revision examinee (defaut: HEAD)")
    ap.add_argument("--json", action="store_true", help="sortie machine")
    ap.add_argument("--self-test", action="store_true", help="controles positifs et negatifs")
    a = ap.parse_args()

    if a.self_test:
        return self_test()

    try:
        added = added_notebooks(a.base, a.head)
        deleted = deleted_notebooks(a.base, a.head)
        base_files = notebooks_at(a.base)
    except RuntimeError as e:
        print("ERREUR git : %s" % e, file=sys.stderr)
        return 2

    hits = collisions(added, base_files, deleted=frozenset(deleted))
    per = perimeter(base_files)

    if a.json:
        print(json.dumps({"base": a.base, "head": a.head,
                          "added_notebooks": len(added),
                          "deleted_notebooks": len(deleted),
                          "base_notebooks": len(base_files),
                          "perimeter": per,
                          "collisions": hits}, indent=2, ensure_ascii=False))
        return 1 if hits else 0

    # Le denominateur est imprime meme quand la reponse est zero : « rien trouve »
    # et « rien regarde » ne doivent jamais avoir la meme sortie.
    print("notebooks ajoutes examines : %d   (base %s : %d notebooks)"
          % (len(added), a.base, len(base_files)))
    if deleted:
        print("notebooks supprimes par la revision (slots liberes, #27125) : %d"
              % len(deleted))
    print(perimeter_line(per))
    if not added:
        print("VERDICT: OK -- aucun notebook ajoute, rien a verifier.")
        return 0
    for p in added:
        print("   + %s   index=%s" % (p, slot_key(os.path.basename(p)) or "(aucun)"))
    if not hits:
        print("VERDICT: OK -- aucun index de serie en conflit DANS LE PERIMETRE "
              "ci-dessus.")
        return 0
    print("")
    print("VERDICT: COLLISION D'INDEX (%d)" % len(hits))
    for h in hits:
        print("   %s" % h["added"])
        # La provenance change le geste de reparation : un index tenu par la base
        # se libere en renoncant, un index tenu par la meme revision se libere en
        # accordant les DEUX cotes -- renommer un seul laisse l'autre en place.
        origin = (" (ajoute par la MEME revision)"
                  if h.get("conflicts_with_origin") == "added" else "")
        print("      index %s deja tenu par %s%s"
              % (h["index"], h["conflicts_with"], origin))
    print("")
    print("Un index de serie designe une position, et deux notebooks ne peuvent pas")
    print("occuper la meme. Renommer l'ajout vers un index libre, OU -- si les deux")
    print("traitent le meme sujet -- les reconcilier en un seul avant de merger.")
    print("Ne PAS supprimer l'un des deux sans avoir absorbe ce qu'il porte en propre")
    print("(anti-regression : « Consolider != Archiver »).")
    return 1


if __name__ == "__main__":
    sys.exit(main())
