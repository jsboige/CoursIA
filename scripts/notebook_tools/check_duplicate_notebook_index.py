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
lecteur d'index sait LIRE. Or `index_key` n'accepte que les noms dont l'index OUVRE
le nom. Mesure du 2026-09-13 sur `origin/main`, 1266 notebooks :

    223 lisibles par ce garde (17,6 %)      3.1-Retropropagation, 04-1-Educational
    641 a prefixe de serie, HORS portee     GameTheory-04c-NashExistence, SW-08-SHACL-Python
    402 sans index du tout, HORS portee     README-notes, MGS-26-Equilibrium

Autrement dit le garde ne couvre PAS la convention majoritaire du depot, celle que
`naming_canon.SERIES_NUM_RE` lit pourtant deja (`parse_name` rend `series`/`number`
pour ces noms -- c'est `index_key`, et lui seul, qui les rend `None`). C'est assume
et desormais AFFICHE : le denombrement ci-dessus sort avant tout verdict, y compris
quand la reponse est zero, pour qu'un vert se lise « aucun index en conflit dans le
perimetre affiche » et jamais « aucune collision dans cette serie ».

Elargir `index_key` a la forme prefixee a ete mesure puis ECARTE (#16040 point 2) :
sur les 641 noms hors portee, un lecteur prefixe revelerait 16 groupes preexistants
dont l'essentiel sont des faux positifs des classes que ce garde a DEJA apprises --
categories a deux niveaux (`Tweety-3-advanced-logics` / `-dung` : le `3` est une
categorie), paires de langue ecrites au MILIEU du nom (`SW-08-SHACL-CSharp` contre
`SW-08-SHACL-Python`, que `strip_lang` ne voit pas puisqu'il ne retire qu'un suffixe
TERMINAL), artefacts `-output` et decoupages `-part2`. Elargir le filet demanderait
d'abord d'apprendre ces classes au nouveau lecteur ; le faire au passage aurait
transforme un garde a portee connue en garde bruyant a portee inconnue. Le re-scan
repo-wide du 2026-12-22 (2784 notebooks suivis hors archives, `.lake` et
checkpoints) trouve 2295 noms a prefixe lisibles par `SERIES_NUM_RE` et 51 groupes
candidats en collision si l'on les groupe par repertoire, prefixe et numero. Ce sont
des groupes bruts, pas 51 faux positifs confirmes : ils incluent notamment des
rendus alternatifs, des decoupages et des categories imbriquees. Ce chiffre ne
prouve donc pas une baisse des 16 groupes de faux positifs mesures en septembre ;
faute d'une baisse etablie apres tri des classes, le lecteur prefixe reste hors
portee. Les cas qui
resistent aux classes connues (`GameTheory-06f`, `-06g`, `-17c`, `SL-12b`) restent
matiere a arbitrage -- pas tranches ici.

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
from nommage.naming_canon import SERIES_NUM_RE, index_key, strip_lang  # noqa: E402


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

    Trois conditions : index lisible et identique, noms distincts, et pas deux
    rendus du meme item (`strip_lang` couvre les paires de langue et les siblings
    i18n `_en`, cf. #15489). Elles sont celles deja appliquees a la base ; la
    comparaison ajoute/ajoute les reutilise telles quelles plutot que d'en ecrire
    une variante -- deux jeux de regles divergeraient au premier amendement.
    """
    key = index_key(b)
    if key is None or other == b or index_key(other) != key:
        return False
    return strip_lang(other).lower() != strip_lang(b).lower()


def collisions(added, base_files, deleted=frozenset()):
    """Chaque fichier ajoute dont l'index est deja tenu -- dans la base OU par un
    autre ajout de la MEME revision (#22059). Les chemins de ``deleted`` sont des
    notebooks de la base supprimes par la revision : ils ne tiennent plus rien."""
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
        key = index_key(b)
        if key is None:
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

    Le garde ne compare que les noms dont l'index OUVRE le nom (`index_key`). Les
    autres portent une forme que ce lecteur ne lit pas : soit un prefixe de serie
    (`<Prefixe>-<num>`, la convention MAJORITAIRE du depot, reconnue par
    `SERIES_NUM_RE` mais que `index_key` rend `None`), soit aucun index du tout.

    Ce denombrement existe parce qu'un vert ne doit jamais se lire « aucune
    collision dans cette serie » quand il ne dit que « aucune collision dans mon
    perimetre ». Mesure au 2026-09-13 sur `origin/main` : 223 lisibles sur 1266,
    soit 17,6 % -- le garde ne couvre donc PAS la convention dominante, et le
    dire est le livrable (cf. #16040 point 1), pas elargir a l'aveugle (point 2 :
    un elargissement revelerait 16 groupes preexistants dont l'essentiel sont des
    faux positifs des classes DEJA connues -- categories a deux niveaux, paires de
    langue ecrites au MILIEU du nom (`SW-08-SHACL-CSharp`), artefacts `-output`).
    """
    readable = prefix = 0
    for p in files:
        b = os.path.basename(p)
        if index_key(b) is not None:
            readable += 1
        elif SERIES_NUM_RE.match(strip_lang(b)):
            prefix += 1
    return {"examined": len(files), "index_readable": readable,
            "series_prefix_out_of_scope": prefix,
            "no_index": len(files) - readable - prefix}


def perimeter_line(per):
    """Rendu humain du perimetre. Imprime AVANT tout verdict, sans exception."""
    n = per["examined"]
    pct = (100.0 * per["index_readable"] / n) if n else 0.0
    return ("PERIMETRE du lecteur d'index : %d/%d notebooks lisibles (%.1f%%) -- "
            "%d a prefixe de serie et %d sans index sont HORS de portee : ce garde "
            "ne les compare jamais."
            % (per["index_readable"], n, pct,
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
    ("POSITIF    une de chaque classe",
     ["m/03-DL/3.1-Retropropagation.ipynb",
      "g/GameTheory-04c-NashExistence-CSharp.ipynb",
      "g/README-notes.ipynb"], (1, 1, 1)),
    ("POSITIF    la convention majoritaire compte bien comme HORS portee",
     ["g/GameTheory-04c-NashExistence.ipynb",
      "g/GameTheory-06f-Bounded-Agents.ipynb",
      "G/SW-08-SHACL-Python.ipynb"], (0, 3, 0)),
    ("FRONTIERE  prefixe alphabetique et index nu s'excluent (^\\d vs ^[A-Za-z])",
     ["g/MGS-26-Equilibrium.ipynb", "m/22_Evaluating_Generated_Text.ipynb"],
     (1, 1, 0)),
    ("NEGATIF    population vide",
     [], (0, 0, 0)),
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
    print("--- collisions (controles positifs ET negatifs) ---")
    for label, added, base, want in _SCENARIOS:
        got = len(collisions(added, base))
        ok = got == want
        ko += 0 if ok else 1
        print("  %-4s %-48s -> %d (attendu %d)"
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
        got = (per["index_readable"], per["series_prefix_out_of_scope"],
               per["no_index"])
        ok = got == tuple(want)
        ko += 0 if ok else 1
        print("  %-4s %-52s -> %s (attendu %s)"
              % ("OK" if ok else "KO", label, got, tuple(want)))
        # La ligne doit s'afficher sur les quatre cas, population vide comprise.
        print("        %s" % perimeter_line(per))

    total = (len(_CASES) + len(_SCENARIOS) + len(_SCENARIOS_DELETED)
             + len(_PERIMETER_CASES))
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
        print("   + %s   index=%s" % (p, index_key(os.path.basename(p)) or "(aucun)"))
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
