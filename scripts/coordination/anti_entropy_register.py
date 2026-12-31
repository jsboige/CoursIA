#!/usr/bin/env python3
"""Registre anti-entropie (#23175) — l'instrument de resultat des issues
qui gardent le depot digérable.

Le mandat, verbatim de l'issue :

> « ... un registre des issues qui doivent etre visitées plus souvent
> (reorganisation, consolidation, reecriture des readme, densite etc.),
> celles qui luttent contre l'entropie et gardent le depot digeable ...
> je pense que tu dois pouvoir identifier toutes ces issues de
> consolidation qui n'avancent pas »

Ce que l'organe fait, et rien de plus :

  * chaque entree du registre porte un **instrument de resultat** : une
    commande, et la valeur que cette commande rend ;
  * l'organe **execute** l'instrument, lit la valeur du jour ;
  * il publie sur l'issue un commentaire **balise** `ANTI-ENTROPY-REGISTER`
    qui porte la valeur du jour, la valeur de reference (celle d'il y a
    sept jours), et le **verdict** : `AVANCE`, `STAGNE` ou `RECULE` ;
  * il ecrit un **etat** local (les verdicts) que le budget de creation
    (#23174) lit comme **cliquet** : quand l'entree « padding et nommage »
    recule, un carnet neuf qui ajouterait un nom non conforme est retenu.

Le progres se lit a la **valeur**, jamais au nombre de PRs qui citent
l'issue : c'est la demande expresse de l'issue, et la raison pour laquelle
le registre porte un instrument et non un compteur de PRs.

La **reference** (la valeur d'il y a sept jours) est lue dans le
**dernier commentaire** publie sur l'issue : il est durable, il est partage
par la flotte, et il a ete mesure par le meme organe — la comparaison est
donc homogene. Au premier passage d'une entree sans reference, le verdict
est `PREMIERE MESURE` : il ne dit rien, il constate qu'il n'y a pas encore
de reference.

Usage :

    python scripts/coordination/anti_entropy_register.py --dry-run
    python scripts/coordination/anti_entropy_register.py
    python scripts/coordination/anti_entropy_register.py --issue 5081 --json
"""

from __future__ import annotations

import argparse
import dataclasses
import datetime as dt
import hashlib
import io
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import tokenize

RACINE = pathlib.Path(__file__).resolve().parent.parent.parent
if str(RACINE) not in sys.path:
    sys.path.insert(0, str(RACINE))

REPO = "jsboige/CoursIA"

# Le marqueur du commentaire publie. Il est dans un HTML comment : il
# disparait a la lecture, et il se retrouve par une recherche exacte.
MARQUEUR = "ANTI-ENTROPY-REGISTER"

# Le compte sous lequel l'organe publie. Le trousseau `gh` de la machine
# est partage et le compte actif bascule : une ecriture faite sous le
# mauvais compte n'est plus levable par le coordinateur. L'organe
# refuse donc de publier si l'identite n'est pas etablie.
COMPTE_EPINGLE = "jsboige"

# L'etat local des verdicts (lu par le budget de creation, cf #23174).
ENV_ETAT = "COURSIA_ANTI_ENTROPY_FILE"

VERDICTS = ("AVANCE", "STAGNE", "RECULE", "PREMIERE MESURE",
            "INSTRUMENT ILLEGIBLE")

# Le fichier d'etat, par defaut sous LOCALAPPDATA (le meme perimetre que
# l'etat du budget de creation).
def chemin_etat_defaut() -> pathlib.Path:
    base = os.environ.get("LOCALAPPDATA") or str(pathlib.Path.home())
    return pathlib.Path(base) / "CoursIA" / "anti_entropy_register.json"


# ---------------------------------------------------------------------------
# Le registre
# ---------------------------------------------------------------------------

@dataclasses.dataclass(frozen=True)
class Reference:
    """La valeur de reference : celle d'il y a sept jours.

    `instrument` est l'IDENTITE de l'instrument qui a produit la valeur.
    Sans elle, une reference n'est pas comparable a la valeur du jour : deux
    instruments qui ne sont pas le meme ne produisent pas la meme grandeur
    (cf `comparables` et `identite_instrument`).

    `empreinte` est le meme instrument sous une identite QUI NE NOMME AUCUN
    COMMIT : le sha256 de son CODE (commentaires et lignes vides retires, la
    grandeur de `instrument_inchange`). Un sha de branche meurt a la fusion
    en squash -- l'objet n'existe plus dans un clone frais -- et la voie de
    la date ne le retrouve que si le squash tombe le jour meme de la mesure
    (mesure du 2026-11-29 sur #29127 : reference du 28, squash date du 29,
    `INSTRUMENT ILLEGIBLE`). L'empreinte, elle, suit le contenu. Elle se
    releve par `empreinte_du_script` sur l'identite de l'instrument qui a
    produit la mesure.
    """

    valeur: float
    mesure_le: str
    source: str = ""
    instrument: str = ""
    empreinte: str = ""


@dataclasses.dataclass(frozen=True)
class Entree:
    """Une entree du registre : une issue, un instrument, un sens, une cible.

    `extraction` dit comment lire la valeur dans la sortie de l'instrument :

      * `("chemin", "a.b.c")` — un chemin dans un JSON ;
      * `("lignes",)` — le nombre de lignes non vides ;
      * `("somme_listes", ("a.b", "c.d"))` — la somme des longueurs de deux
        listes d'un JSON.
    """

    cle: str
    issue: int
    titre: str
    commande: tuple[str, ...]
    extraction: tuple
    sens: str                 # "descend" (moins c'est mieux) ou "ascend"
    cible: float = 0.0
    reference: Reference | None = None
    note: str = ""
    # Le sous-arbre dont le contenu l'instrument LIT dans l'arbre local.
    # Vide = l'instrument ne lit que la revision qu'il nomme (un builtin
    # git comme `git ls-tree`) : il n'y a alors rien a verifier. Voir
    # `arbre_aligne`.
    arbre: str = ""
    # Les points HISTORIQUES de la serie, anterieurs a la reference courante.
    #
    # Ils ne portent PAS d'identite d'instrument : l'organe la derive
    # lui-meme, a la DATE du point (`identite_instrument(..., au=...)`).
    # C'est ce qui rend la serie cumulative sans la faire mentir : une
    # valeur datee du 2026-10-21 est attribu a l'instrument qui etait
    # alors dans l'arbre, pas a celui d'aujourd'hui.
    #
    # Chaque point porte sa SOURCE (le fil ou la publication qui l'a
    # produit) : une valeur sans source est une valeur inventee.
    historique: tuple[Reference, ...] = ()


# Le registre, version 1 (les trois cas cites par l'issue).
#
# Chaque entree a un instrument REEL, deja dans le depot : l'issue demande
# « une commande, et la valeur que cette commande rend ».
REGISTRE: tuple[Entree, ...] = (
    Entree(
        cle="padding-nommage",
        issue=5081,
        titre="Padding et nommage — carnets au nom non conforme",
        commande=(sys.executable, "scripts/notebook_tools/inventory_notebook_names.py",
                  "--json", "--base", "origin/main"),
        extraction=("chemin", "by_classification.ambigu"),
        sens="descend",
        cible=0.0,
        # La reference REBASEE sur l'instrument courant, mesuree sur un
        # checkout ALIGNE sur la revision nommee.
        #
        # Pourquoi ce rebasage : la reference d'origine (776, mesuree le
        # 2026-10-21) a ete produite par l'AVANT dernier instrument. Le
        # correctif #23193 (d818b008b) a change ce que l'instrument compte
        # : sur le meme arbre, l'ancien instrument rend 776 et le nouveau
        # 44. Comparer 44 a 776, c'est fabriquer un AVANCE (ou un RECULE)
        # qui ne dit rien du depot -- c'est ce qui produisait le verdict
        # « AVANCE » affiche sur l'entree « padding et nommage » au lieu
        # du RECULE attendu, et le cliquet du budget de creation
        # (#23174) s'ouvrait a contresens sur cette base.
        #
        # Pourquoi 38 et non 44 (mesure du 2026-10-31, meme `origin/main`
        # = 6135a06, deux checkouts, instrument d818b008b) : l'instrument
        # prend sa LISTE de carnets dans la revision nommee (`git ls-tree`)
        # mais lit le CONTENU de chaque carnet dans l'ARBRE LOCAL
        # (`open(path)`). Les deux ne concordent que si le checkout EST
        # sur la revision nommee. Sur un checkout aligne (worktree sur
        # 6135a06) l'instrument rend **38** ; sur un checkout en retard
        # (clone principal a d9aee247) il rend **44** : l'ecart est
        # exactement la serie Wavelet renommee par 6135a06 -- son nom
        # nouveau est dans la liste (prise sur la revision), son contenu
        # est absent du checkout (nom ancien), donc le kernel n'est pas lu
        # et le carnet compte `ambigu`. La valeur mesuree dependait donc
        # du CHECKOUT, sans que rien ne le dise.
        #
        # La reference retenue est donc 38 : c'est la valeur de l'arbre
        # que l'instrument nomme (`origin/main` a 6135a06), mesuree dans
        # les conditions ou l'instrument mesure ce qu'il dit mesurer. Le
        # garde `arbre_aligne` refusait alors un checkout divergent.
        # L'instrument courant lit depuis les blobs de la revision :
        # ce garde reste utile aux autres instruments lisant le checkout.
        #
        # SECOND rebasage (2026-10-31, apres le merge de #23625) :
        # #23625 a touche l'instrument LUI-MEME (6144b71eb), donc
        # l'identite portee par la reference (d818b008b) n'etait plus celle
        # de l'instrument courant. La comparaison tombait alors sur
        # « reference transverse refusee » et le verdict DISPARAISSAIT.
        # La reference est rebasee sur le nouvel instrument : 39, mesuree
        # sur l'arbre aligne (`origin/main` a f798021d4).
        #
        # Pourquoi 39 et non 38 : l'ecart vient de l'ARBRE, pas de
        # l'instrument. Mesure sur le meme arbre aligne, l'ANCIEN
        # instrument (d818b008b) rend LUI AUSSI 39 : les deux instruments
        # concordent, donc le delta 38 -> 39 dit qu'un carnet au nom
        # ambigu de plus est apparu dans l'arbre nomme -- et non que
        # l'instrument compte autrement.
        #
        # Apres ce rebasage, la comparaison est « valeur du jour » contre
        # « valeur du jour du rebasage » : elle est STAGNE, ce qui est
        # exact. Elle redeviendra une comparaison de sept jours le
        # 2026-11-07, quand une publication portant l'identite de
        # l'instrument aura sept jours : la reference sera alors relue
        # dans le commentaire publie, avec l'identite a cote de la valeur.
        # TROISIEME rebasage (2026-11-02, correctif UTF-8 #23175) : le
        # correctif a de nouveau touche l'instrument LUI-MEME, meme raison
        # que le second -- l'identite portee par la reference (6144b71eb)
        # n'etait plus celle de l'instrument courant, et la comparaison
        # serait tombee sur « reference transverse refusee ».
        # Correctif d'encodage seul, sans effet sur le classement : la
        # valeur est 39 avant et apres sur le meme arbre aligne. Il ne
        # produit donc pas un point de serie distinct : sa mesure est celle
        # du 2026-10-31 (39, instrument 6144b71eb), et le sha de branche
        # qu'il declarait n'est pas un ancetre de `main` (cf `historique`).
        #
        # QUATRIEME rebasage (2026-11-05, #24678) -- et le premier qui
        # change la GRANDEUR, pas seulement l'instrument :
        # `_index_zero_padded` lit la lettre d'accretion, donc 14 carnets
        # zero-pades (`03b_`, `09e_`, `01b-`) sortent du bucket `ambigu`.
        # Comparer 26 a 39 fabriquerait un AVANCE qui ne dit rien du depot :
        # exactement ce que la doctrine de ce module interdit, et ce qui a
        # produit le verdict « AVANCE » fabrique de #23193. L'entree repart
        # donc d'une reference NEUVE, comme le demande le critere 2 de
        # l'issue. Le point d'avant le correctif reste dans la serie
        # (`historique`, valeur 40).
        #
        # L'instrument declare est le commit de branche du correctif
        # (687bb25856a) : il ne survivra pas au squash, et c'est prevu --
        # `instrument_inchange` compare la SOURCE du script, et
        # `reference_comparable` retombe sur l'identite derivee a la fin du
        # jour de la reference. C'est ce qui manquait aux trois rebasages
        # precedents, chacun n'ayant tenu que jusqu'a la fusion suivante.
        #
        # CINQUIEME rebasage (2026-11-06, #23655) : le correctif du protocole
        # `_kernelspecs_at` (compter les blobs lus, pas les kernelspec
        # trouves) touche l'instrument LUI-MEME, meme raison que le
        # troisieme -- l'identite portee par la reference (687bb25856a)
        # n'est plus celle de l'instrument courant, et la comparaison
        # tomberait sur « reference transverse refusee ». Correctif de
        # protocole seul, sans effet sur la grandeur : `ambigu` vaut 26
        # avant et apres sur le meme arbre aligne (`origin/main` a
        # a284df8293f). Il ne produit donc pas un point de serie distinct :
        # sa mesure reste celle du 2026-11-05 (26, instrument 687bb25856a).
        # Meme mecanique d'instrument declare que le quatrieme : le sha de
        # branche (18c887da79d) ne survivra pas au squash, la comparaison
        # tiendra par la SOURCE du script puis par l'identite derivee a la
        # fin du jour de la reference.
        #
        # SIXIEME rebasage (2026-11-13, #5081, arrive sur main entre-temps)
        # -- et le deuxieme qui change la GRANDEUR : l'instrument reconnait
        # desormais le prefixe de kernel d'env `coursia-py313` (publie dans
        # la table des kernels du depot : `coursia-py313-argu`, meme
        # mecanique que le bloc #23193). Deux carnets au nom canonique
        # sortent du bucket (`Argumentation-08b-Executor-Python`, nomme le
        # 09/11 dans la visite du registre, et `Complexity-02c-XOR-SAT-
        # Phase-Transition-Python`, meme famille de nommage). Comparer 25 a
        # 26 fabriquerait un AVANCE qui ne dit rien du depot : l'entree
        # repart d'une reference NEUVE, comme le demande le critere 2 de
        # l'issue.
        #
        # SEPTIEME rebasage (2026-11-13, PR #26349) : le renommage T8 de
        # SocialChoice touche l'instrument par son balayage de referents
        # (un cas de self-test et un exemple de docstring citaient l'ancien
        # nom), puis le correctif du cas (idx attendu None pour une serie a
        # prefixe). Correctif sans effet sur la grandeur : la logique de
        # classification ne change pas, `ambigu` vaut 27 sur l'arbre de la
        # PR comme sur `origin/main` nu (eac923be842) -- l'ecart 26 -> 27
        # depuis la reference du 2026-11-06 vient de l'arbre main (un
        # carnet de plus dans le bucket), pas de l'instrument ni des 16
        # renommages (net neutres : mesure egale sur les deux arbres).
        #
        # HUITIEME rebasage (2026-11-13, PR #26349, review ai-01 point 2) :
        # l'organe APPREND l'index d'accretion des series a prefixe -- le
        # nom livre ChoixSocial-01b-...-Lean echouait l'organe d'inventaire
        # que la PR modifie (self-test KO). Correctif qui change ce que
        # l'instrument COMPTE, comme le quatrieme rebasage : un nom a
        # prefixe PORTANT une lettre d'accretion rend son numero+lettre
        # comme index, et la conformite se lit alors sur le NOM seul
        # (zero-pad) au lieu de la branche base implicite gatee sur le
        # kernel. Sur le meme arbre, ambigu passe de 27 a 21 : 6 carnets
        # paddes (`02b`, `01b`) a kernel non lu quittent le bucket. En
        # retour, 2 dettes reelles non paddes (SC-7b, SL-1b) deviennent
        # visibles `rename_proposed` -- hors de cette grandeur, mais
        # documentees ici pour la lecture croisee.
        #
        # NEUVIEME point (2026-11-15, PR #26349, merge de main b73e66c94e4)
        # : les deux correctifs se COMBINENT dans l'instrument du merge --
        # prefixe coursia-py313 (#5081) ET index d'accretion (PR #26349).
        # Ils se recouvrent sur les carnets a lettre d'accretion ET kernel
        # d'env (Argumentation-08b, Complexity-02c : sortis par l'une ou
        # l'autre voie) : la re-mesure sur l'arbre fusionne rend 21. La
        # reference NEUVE du #5081 (25, instrument e7c3de1b, arbre
        # 9f2ffff292b9) rejoint l'historique comme point reel de la serie
        # de CET instrument. Meme mecanique d'instrument declare : le sha
        # de branche ne survivra pas au squash, la comparaison tiendra par
        # la SOURCE du script puis par l'identite derivee a la fin du jour
        # de la reference.
        #
        # NEUVIEME REBASAGE (2026-11-22, #23175) -- et le troisieme qui
        # change la GRANDEUR : l'instrument reconnait le kernel `rust`.
        # La vague de portage Python->Rust a pose 25 carnets `-Rust.ipynb`
        # sur main entre le 19 et le 22/11 (git log --diff-filter=A), plus
        # le temoin docker `witness-rust.ipynb` — soit 26 kernelspec
        # `rust` -- kernel absent de la liste connue, meme
        # classe de retard que .net-csharp (245), coursia-ml-training (49),
        # pyphi (10) et coursia-py313 (2). Sur le meme arbre aligne
        # (origin/main = cd62365c02), l'instrument d'avant rend 46 et
        # l'instrument corrige 28 : le pouls RECULE publie ce jour par
        # l'organe (25 -> 46) portait donc 18 unites d'artefact d'instrument
        # pour ~3 d'increment reel du depot. Comparer 28 a 21 fabriquerait
        # un verdict sur deux grandeurs : la reference repart NEUVE, comme
        # le demande le critere 2 de l'issue. Le suffixe `-rust` reste
        # hors LANG_SUFFIXES (langue potentiellement single-rendering) :
        # c'est le kernel connu qui empeche l'ambiguite, pas le suffixe.
        #
        # Instrument re-declare le 2026-11-23 sur le squash de #28037 dans
        # main (19644801). Le sha de branche 60e0bd6f portait un blob que le
        # squash n'a pas garde : un commentaire du script a ete retouche
        # APRES la declaration (diff de commentaire seul, 2+/1-, aucune
        # ligne de code), donc ni la voie « meme source » ni la voie
        # « identite a la fin du 22/11 » (instrument d'avant la fusion du
        # 23/11) ne tenaient, et `test_la_reference_du_padding_est_celle_de_l_issue`
        # rougissait `Scripts Tests (CPU)` sur toutes les PRs. La mesure 28
        # reste celle du 22/11 : le code de l'instrument est identique.
        #
        # DIXIEME rebasage (2026-11-28, #29039, canon #5081) -- et le
        # quatrieme qui change la GRANDEUR : la connaissance d'un kernel ne
        # se deduit plus d'une liste de prefixes, elle se lit dans une TABLE
        # DE FAMILLES (langues du depot + noyaux d'environnement declares,
        # chacun avec sa source publiee) ; et les carnets temoins du
        # notebook-runner Docker sortent du corpus pedagogique par une
        # regle de chemin explicite. Sur le meme arbre aligne (origin/main =
        # 8c1391e8b7d), l'instrument d'avant rend 31 et l'instrument corrige
        # 5 : 23 carnets au nom canonique y etaient `ambigu` pour un noyau
        # mesure et publie mais absent de la liste, et 3 temoins pour un
        # chemin jamais declare ; les 5 qui restent nomment leur raison
        # (`noyau-absent` : le carnet ne porte pas de `metadata.kernelspec`).
        # Quatre autres temoins, deja classes `conforme`, sortent du corpus
        # en `exception` sans toucher a cette grandeur. Comparer 5 a 28
        # fabriquerait un verdict sur deux grandeurs : la reference repart
        # NEUVE, comme le demande le critere 2 de l'issue, et la reference
        # precedente (28) rejoint l'historique.
        #
        # L'instrument declare est le commit de branche du correctif
        # (ba4592df110). Ce sha ne survivra pas au squash : l'objet de
        # branche est absent d'un clone frais, et l'identite derivee a la
        # fin du 2026-11-28 est l'instrument d'AVANT des que le squash est
        # date d'un jour ulterieur -- mesure du 2026-11-29 sur la PR : un
        # squash date du 29 rendait la reference `INSTRUMENT ILLEGIBLE` sur
        # `main`. Meme classe que les deux fois ou cette reference a deja
        # ete `INSTRUMENT ILLEGIBLE` sur `main` (#24678 le 05/11, #28257
        # le 23/11, cf `instrument_inchange`) : la reference declare
        # desormais aussi l'EMPREINTE du code de l'instrument, qui ne nomme
        # aucun commit. C'est elle qui tient apres la fusion, quel que soit
        # le jour du squash ; le sha de branche reste l'identite declaree du
        # produisant (c'est elle qui groupe la serie).
        #
        # ONZIEME rebasage (2026-12-06, #30854, canon #5081) -- et le
        # cinquieme qui change la GRANDEUR : deux familles de noyaux
        # mesurees et publiees entrent dans la table
        # (`arviz110`, `ml313-cuda` ; tuple mesure et source dans
        # `docs/reference/kernels-runtime.md`). Sur le meme arbre aligne
        # (origin/main = 9668b55a88), l'instrument d'avant rend 2 et
        # l'instrument corrige 1 : DecPyMC-07-Sequential-Python, au nom canonique
        # sans index, y etait `ambigu` pour un noyau mesure et publie mais
        # absent de la table ; le dernier qui reste nomme sa raison
        # (`noyau-absent` : ICT-38-SLens-SelfLocation, sans
        # `metadata.kernelspec`). Comparer 1 a 5 fabriquerait un verdict sur
        # deux grandeurs : la reference repart NEUVE, comme le demande le
        # critere 2 de l'issue, et la reference precedente (5) rejoint
        # l'historique.
        #
        # DOUZIEME rebasage (2026-12-08, #23175, noyau #30552/#31140) -- et le
        # sixieme qui change la GRANDEUR : le kernelspec
        # `coursia-argumentanalysis` a ete pose sur les 21 carnets Python de
        # `SymbolicAI/ArgumentAnalysis` par #31140 (merge le 08/12 a 08:09Z),
        # avec l'env conda dedie que la section F du CLAUDE.md demande ; le nom
        # est publie dans `docs/reference/kernels-runtime.md` (rangee de
        # versions + section « Env dedie ArgumentAnalysis »). La table ne le
        # connaissait pas : sur l'arbre aligne `8fe63d0ff1`, l'instrument
        # d'avant rend 21 et l'instrument corrige 0. Ces carnets portent un
        # nom canonique et tombaient en `ambigu` par `noyau-inconnu` ; sans ce
        # correctif le registre aurait publie un `RECULE` 0 -> 21 sur ce seul
        # artefact d'instrument, alors que le depot n'avait pas regresse.
        #
        # Meme mecanique d'instrument declare que les deux precedents : le sha
        # de branche du correctif ne survivra pas au squash ; l'EMPREINTE du
        # code de l'instrument est la voie qui tient apres la fusion, quel que
        # soit le jour du squash.
        #
        # DIX-SEPTIEME rebasage (2026-12-31, #23175, lane
        # myia-po-2026:CoursIA) -- et le septieme qui change la GRANDEUR :
        # trois noyaux d'environnement, mesures `python` dans leur carnet
        # porteur et publies dans `docs/reference/kernels-runtime.md`,
        # entrent dans la table (`acestep`, `clipspy-31476`,
        # `coursia-maf`). Sur le meme arbre aligne (origin/main =
        # ba710e8ce9), l'instrument d'avant rend 5 et l'instrument corrige
        # 1 : 4 carnets au nom canonique y etaient `ambigu` pour un noyau
        # mesure et publie mais absent de la table ; celui qui reste nomme
        # sa raison (`noyau-inconnu` : PhysiqueML-14, noyau `physiqueml14`,
        # mesure `python`, publie nulle part hors le manifeste de
        # dependances genere). Comparer 1 a 5 fabriquerait un verdict sur
        # deux grandeurs : la reference repart NEUVE, comme le demande le
        # critere 2 de l'issue, et la reference precedente (0) rejoint
        # l'historique.
        #
        # Le code de l'instrument change pour un autre motif que la table :
        # depuis le 2026-12-12 elle vit dans le module de classification
        # voisin, hors de l'identite `path@commit` du seul script -- une
        # extension de la table n'y changeait ni l'identite ni l'empreinte,
        # et la serie du registre aurait lu la baisse 5 -> 1 comme un
        # progres du depot. La docstring de l'instrument date l'extension.
        # L'identite declaree est le commit de branche (le squash de la PR
        # la remplacera ; l'empreinte du code normalise est la voie qui
        # tient apres la fusion) ; une identite d'instrument a plusieurs
        # fichiers reste a ecrire.
        reference=Reference(1.0, "2026-12-31",
                            "issue #23175 (noyaux mesures et publies), visite "
                            "du 2026-12-31 -- instrument corrige : les noyaux "
                            "`acestep`, `clipspy-31476` et `coursia-maf`, "
                            "publies dans kernels-runtime.md, entrent dans la "
                            "table ; les 4 carnets porteurs, au nom "
                            "canonique, repassent en conforme ; reste 1 "
                            "(`physiqueml14`, noyau non publie)",
                            instrument=("scripts/notebook_tools/"
                                        "inventory_notebook_names.py"
                                        "@e9b0839080724a8c55019948168a2e3c2efe4670"),
                            empreinte=("8354d96ee5faa5463c144b4b0654188f"
                                       "cf070fd50c263ef28edbf7aa63c09bc7")),
        # Les points anterieurs de la serie, avec leur SOURCE et
        # l'IDENTITE de l'instrument qui les a produits. L'identite
        # declaree est celle du PRODUISANT : c'est elle qui fait le
        # groupe de la serie (cf `serie_par_instrument`), et c'est elle
        # qui permet de lire la serie de l'instrument d'avant #23193 —
        # celle-la meme qui vaut « RECULE » (776 -> 813 -> 840).
        historique=(
            # Reference rebassee precedente (dix-septieme rebasage, #23175,
            # 2026-12-31) : la reference 0.0 du 2026-12-08, vivante jusqu'a
            # ce rebasage. Elle declarait l'identite de branche f169e031
            # (PR #34140), morte au squash 2a5e3950 pose sur main le
            # 2026-12-27 ; le code de l'instrument est le meme (empreinte
            # fb47e650 inchangee). Comme pour les points 28 et 5 de la
            # serie, le point declare l'identite RESOLVABLE de main -- le
            # squash 2a5e3950 -- et date le point du jour ou cette
            # identite est devenue derivable : a la fin du 08/12 le
            # squash n'existait pas encore. Les commentaires internes
            # retracent les rebasages d'identite qui l'ont reconduite
            # jusqu'au seizieme.
            Reference(0.0, "2026-12-27",
                            "issue #23175 (noyau #30552/#31140), "
                            "reference rebassee precedente (reference "
                            "vivante jusqu'au dix-septieme rebasage ; "
                            "instrument corrige : le "
                            "noyau `coursia-argumentanalysis`, publie dans "
                            "kernels-runtime.md, entre dans la table ; les 21 "
                            "carnets de SymbolicAI/ArgumentAnalysis, au nom "
                            "canonique, repassent en conforme ; identite "
                            "resoluble = squash 2a5e3950 de #34140)",
                            # Rebasage du 2026-12-12 (tranche T7 de #26364, lane
                            # mcode-cloud-74) : la couche de CLASSIFICATION sort de
                            # l'instrument dans un module pur voisin. Le code de
                            # l'instrument change, donc son identite et son empreinte
                            # changent ; la GRANDEUR ne change pas -- le harnais
                            # d'equivalence rejoue l'instrument d'avant et d'apres
                            # sur le corpus reel (2 582 carnets) et rend les memes
                            # octets. La valeur de reference est donc conservee.
                            #
                            # Rebasage du 2026-12-13 (PR #31851, lane
                            # myia-po-2027:CoursIA-2) : le MODE STRICT du canon se
                            # branche sur l'instrument (option `--strict`, lecture
                            # du registre d'exemptions declarees, rendu des ecarts
                            # par serie). Le code de l'instrument change encore
                            # (identite et empreinte), meme raison que le rebasage
                            # du 12/12 : sans ce rebasage, la comparaison tombe
                            # sur « reference transverse refusee » et le verdict
                            # DISPARAIT.
                            #
                            # La GRANDEUR, elle, ne change pas -- mesure sur
                            # l'arbre aligne d'aujourd'hui (origin/main a
                            # 9e752eac3bf), l'instrument d'AVANT (#31851 touche
                            # le mode strict, pas la classification) et celui
                            # d'apres rendent le MEME inventaire : 2 596 entrees,
                            # `ambigu` = 3, et les 2 596 entrees sont
                            # identiques octet pour octet. La valeur de reference
                            # est donc conservee (0.0, point du 2026-12-08) :
                            # l'ecart 0 -> 3 vient de l'ARBRE (des carnets ont ete
                            # ajoutes ou renommes sur `main` depuis le 08/12),
                            # pas de l'instrument -- exactement le cas documente
                            # au huitieme rebasage.
                            #
                            # Treizieme rebasage (2026-12-15, PR #32263, lane
                            # myia-ai-01:CoursIA-2) : l'instrument change de
                            # code pour la SIXIEME fois, et pour la meme
                            # raison que les precedents -- la reference porte
                            # l'IDENTITE et l'EMPREINTE de l'instrument qui
                            # l'a produite, et sans rebasage la comparaison
                            # tombe sur « reference transverse refusee » et
                            # le verdict DISPARAIT.
                            #
                            # Ce que la PR ajoute a l'instrument : une couche
                            # de RAPATRIEMENT (le prefetch groupe des blobs
                            # d'un clone PARTIEL, `git fetch --stdin`), qui
                            # porte sur l'ACCES aux contenus, pas sur leur
                            # lecture ni sur la classification.
                            #
                            # La GRANDEUR, elle, ne change pas -- et c'est
                            # MESURE, pas suppose : sur le meme arbre
                            # (`origin/main` a eb26ebad1158, la meme commande,
                            # `--base origin/main`), l'instrument d'AVANT et
                            # celui d'APRES rendent le MEME inventaire --
                            # 2 624 entrees, `ambigu` = 4, `conforme` = 2 498,
                            # `exception` = 122 -- et les 2 624 entrees sont
                            # identiques octet pour octet ; le SEUL bloc qui
                            # differe est `instrument` (commit, identite,
                            # blob), qui nomme precisement l'instrument
                            # employe. La valeur de reference est donc
                            # conservee (0.0, point du 2026-12-08) : l'ecart
                            # 0 -> 4 vient de l'ARBRE (des carnets ont ete
                            # ajoutes ou renommes sur `main` depuis le 08/12),
                            # pas de l'instrument -- exactement le cas
                            # documente au huitieme rebasage.
                            #
                            # Quatorzieme rebasage (2026-12-18, PR #32853, lane
                            # myia-ai-01:CoursIA-2) : l'instrument change de
                            # code pour la SEPTIEME fois, et pour la meme
                            # raison que les precedents -- la reference porte
                            # l'IDENTITE et l'EMPREINTE de l'instrument qui
                            # l'a produite, et sans rebasage la comparaison
                            # tombe sur « reference transverse refusee » et le
                            # verdict DISPARAIT.
                            #
                            # Ce que la PR ajoute a l'instrument : une LECTURE
                            # CIBLEE du kernelspec (le seul
                            # `metadata.kernelspec` est lu dans la revision
                            # mesuree, par `git grep` sur cette revision ou
                            # par blob, au lieu de transiter chaque carnet
                            # complet), la lecture exhaustive restant le
                            # repli. Elle porte sur l'ACCES aux contenus, pas
                            # sur leur lecture ni sur la classification.
                            #
                            # La GRANDEUR, elle, ne change pas -- et c'est
                            # MESURE, pas suppose : sur le meme arbre
                            # (`origin/main` a 94d4535976d4, la meme commande,
                            # `--base origin/main`), l'instrument d'AVANT et
                            # celui d'APRES rendent le MEME inventaire --
                            # 2 674 entrees, `ambigu` = 4, `conforme` = 2 548,
                            # `exception` = 122, `rename_proposed` = 0,
                            # denominateur 2 674 -- et les 2 674 entrees sont
                            # identiques octet pour octet (empreinte SHA-256 de
                            # la liste des entrees : 92611ed6cce8cb6d dans les
                            # DEUX sorties) ; le SEUL bloc qui differe est
                            # `instrument` (chemin, blob, commit, identite),
                            # qui nomme precisement l'instrument employe. Le
                            # reste du JSON -- `baseline`, `denominator`,
                            # `ref`, `entries` -- est identique cle par cle.
                            #
                            # La valeur de reference est donc CONSERVEE
                            # (0.0, point du 2026-12-08) : l'ecart 0 -> 4
                            # vient de l'ARBRE (des carnets ont ete ajoutes ou
                            # renommes sur `main` depuis le 08/12), pas de
                            # l'instrument -- exactement le cas documente au
                            # huitieme rebasage. L'empreinte remplace
                            # l'identite comme voie qui tient apres le squash
                            # : c'est le CODE de l'instrument qui sera pose
                            # sur `main`, pas le sha de sa branche.
                            #
                            # SEPTIEME rebasage (2026-12-25, PR #34140, lane
                            # myia-po-2027:CoursIA-2) : l'instrument change de
                            # code pour la huitieme fois, et pour la meme
                            # raison que les precedents -- la reference porte
                            # l'IDENTITE et l'EMPREINTE de l'instrument qui
                            # l'a produite, et sans rebasage la comparaison
                            # tombe sur « reference transverse refusee » et le
                            # verdict DISPARAIT.
                            #
                            # Ce que la PR change dans l'instrument : le
                            # canon de nommage passe sous `nommage/`, donc
                            # l'instrument et ses voisins (classification,
                            # mode strict) importent le canon par son NOUVEL
                            # chemin ; le CODE de la grammaire est le MEME
                            # (sha256 du blob identique des deux cotes :
                            # 88f69d331d86f8ead9728e40773f19e33f64325d sur
                            # main et sur la fusion). C'est un ACCES au
                            # contenu, pas sa lecture ni sa classification.
                            #
                            # La GRANDEUR, elle, ne change pas -- et c'est
                            # MESURE, pas suppose : sur le meme arbre
                            # (`origin/main` a 9ad9a8218a483, la meme commande,
                            # `--base origin/main`), l'instrument de `main` et
                            # celui de la fusion rendent le MEME inventaire --
                            # 2 999 entrees, `ambigu` = 6, `conforme` = 2 871,
                            # `exception` = 122, `rename_proposed` = 0,
                            # denominateur 2 999 -- et les 2 999 entrees sont
                            # identiques cle par cle (empreinte SHA-256 de la
                            # liste des entrees :
                            # 041d02f838a17e90bc7ba1456492629adacb64aaa6c0fdb132c18930c25f6e8f
                            # dans les DEUX sorties) ; le SEUL bloc qui differe
                            # est `instrument` (chemin, blob, commit, dirty) et
                            # le chemin du `grammar` qui nomme le canon.
                            #
                            # La valeur de reference est donc CONSERVEE
                            # (0.0, point du 2026-12-08) : l'ecart 0 -> 6 vient
                            # de l'ARBRE (des carnets ont ete ajoutes ou
                            # renommes sur `main` depuis le 08/12), pas de
                            # l'instrument -- exactement le cas documente au
                            # huitieme rebasage.
                            #
                            # SEIZIEME rebasage (2026-12-21, PR #33213, lane
                            # myia-ai-01:CoursIA-2) : la fusion de `main` dans
                            # la branche reunit DEUX rebasages distincts --
                            # celui de #32907 (invariant `core.quotePath=false`,
                            # pose sur `main` par 0d77f51aa31928) et celui de
                            # cette PR (lecture du kernelspec en FLUX).
                            # L'instrument change donc de code une fois de
                            # plus, et pour la meme raison que les precedents :
                            # la reference porte l'IDENTITE et l'EMPREINTE de
                            # l'instrument qui l'a produite, et sans rebasage la
                            # comparaison tombe sur « reference transverse
                            # refusee » et le verdict DISPARAIT.
                            #
                            # Ce que cette PR ajoute a l'instrument : la LECTURE
                            # du kernelspec par `git grep` se consomme FLUIDE
                            # (ligne par ligne) au lieu de capturer la sortie
                            # d'un bloc. La sortie brute fait 262 Mio (1 451
                            # 235 lignes) sur `origin/main` (mesure du
                            # 2026-12-20) et le pic du processus montait a
                            # 2 373,40 Mio -- au-dela du cgroup de 4 Gio du
                            # runner, qui tuait le job en SIGKILL (#33210).
                            # Cela porte sur l'ACCES aux contenus, pas sur
                            # leur lecture ni sur leur classification.
                            #
                            # La GRANDEUR, elle, ne change pas -- et c'est
                            # MESURE, pas suppose : sur le meme arbre
                            # (`origin/main` a 548f6dd2a693e18, la meme
                            # commande, `--base origin/main --json`),
                            # l'instrument de `main` et celui de la fusion
                            # rendent le MEME inventaire -- 2 737 entrees,
                            # `ambigu` = 4, `conforme` = 2 611, `exception` =
                            # 122, `rename_proposed` = 0, denominateur 2 737 --
                            # et les 2 737 entrees sont identiques cle par cle
                            # (empreinte SHA-256 de la liste des entrees :
                            # 5b9b182a0e3fc464c6970d8675fe8f9671f8fa73c9f1dbb1629b640e8751e504
                            # dans les DEUX sorties) ; le SEUL bloc qui differe
                            # est `instrument` (chemin, blob, commit, dirty),
                            # qui nomme precisement l'instrument employe. Le
                            # reste du JSON -- `baseline`, `denominator`,
                            # `ref`, `by_classification`, `entries` -- est
                            # identique cle par cle. La valeur de reference est
                            # donc CONSERVEE (0.0, point du 2026-12-08) :
                            # l'ecart 0 -> 4 vient de l'ARBRE (des carnets
                            # ont ete ajoutes ou renommes sur `main` depuis le
                            # 08/12), pas de l'instrument -- exactement le cas
                            # documente au huitieme rebasage.
                            instrument=("scripts/notebook_tools/"
                                        "inventory_notebook_names.py"
                                        "@2a5e3950252c7d4bfd4758e7af888bf7f32c7aa2"),
                            empreinte=("fb47e6501290eb83984e721f7202fe9a"
                                       "60619ef34c383317f1bff85c72579136")),
            Reference(1.0, "2026-12-07",
                      "issue #30854 (canon #5081), reference rebassee "
                      "precedente (mesuree le 2026-12-06 sur la branche du "
                      "correctif afb4284158, arbre aligne 9668b55a88, ou "
                      "l'instrument d'avant rend 2 ; instrument corrige : deux "
                      "familles de noyaux dans la table, arviz110 et "
                      "ml313-cuda ; identite resoluble = squash aa8d64af5e de "
                      "#30887, meme sujet, pose sur main le 2026-12-07)",
                      instrument=("scripts/notebook_tools/"
                                  "inventory_notebook_names.py"
                                  "@aa8d64af5e14e6d157cf46b07d64cdb83888c793"),
                      empreinte=("b9dbf5321136b261ce68f7ce6be24f4b347e94cc"
                                 "db0474c81bd8e71e88cfe89c")),
            Reference(776.0, "2026-10-21",
                      "issue #23175, reference inscrite dans le corps",
                      instrument=("scripts/notebook_tools/"
                                  "inventory_notebook_names.py"
                                  "@4ee8a58dfee62fc7e8cc3bff3329c17493822c01")),
            Reference(840.0, "2026-10-30",
                      "issue #23175, commentaire de mesure du "
                      "2026-10-30T23:46Z (lane myia-po-2028:CoursIA-2)",
                      instrument=("scripts/notebook_tools/"
                                  "inventory_notebook_names.py"
                                  "@4ee8a58dfee62fc7e8cc3bff3329c17493822c01")),
            # La reference precedente (38), mesuree le meme jour sur
            # l'arbre aligne a 6135a06 avec l'instrument d818b008b. Elle
            # reste dans la serie avec l'identite de son instrument : elle
            # est un point de mesure reel, pas une valeur recopiee.
            Reference(38.0, "2026-10-31",
                      "issue #23175, reference rebasee precedente (arbre "
                      "aligne a 6135a06, instrument d818b008b ; lane "
                      "myia-po-2028:CoursIA-2)",
                      instrument=("scripts/notebook_tools/"
                                  "inventory_notebook_names.py"
                                  "@d818b008b5558d9a755c81d3d05e29ac23a9f823")),
            # La reference precedente (39), mesuree le 2026-10-31 sur
            # l'arbre aligne a f798021d4 avec l'instrument 6144b71eb.
            # Point de mesure reel : le correctif UTF-8 ne change pas la
            # valeur sur le meme arbre -- 39 avant et apres.
            #
            # Le 3e rebasage (2026-11-02) ne fait donc PAS un point de plus :
            # meme valeur, meme instrument. Le sha de branche qu'il declarait
            # (735ada5ba) n'est pas un ancetre de `main` -- mesure du
            # 2026-11-05, `compare/735ada5ba...main` rend « diverged » -- et
            # le declarer dans la serie rejouerait exactement le defaut que ce
            # correctif retire : une identite de branche, morte au squash.
            Reference(39.0, "2026-10-31",
                      "issue #23175, reference rebasee precedente (arbre "
                      "aligne a f798021d4, instrument 6144b71eb)",
                      instrument=("scripts/notebook_tools/"
                                  "inventory_notebook_names.py"
                                  "@6144b71ebfcd588d5347e16e7d2ba984dd6af2e5")),
            # Mesure du 2026-11-05 sur l'arbre 536cf434700, AVANT le
            # correctif de la lettre d'accretion : 40. C'est le point qui
            # documente la croissance de l'arbre depuis 39 (et non une
            # derive de l'instrument). Identite resolvable sur `main`.
            Reference(40.0, "2026-11-05",
                      "issue #24678, mesure du 2026-11-05 sur l'arbre "
                      "536cf434700, avant le correctif",
                      instrument=("scripts/notebook_tools/"
                                  "inventory_notebook_names.py"
                                  "@30c90b42b6b19ead9d2872495cba9547d6bf1c58")),
            # Mesure du 2026-11-06 (cinquieme rebasage, #23655) : 26.
            # Reference vivante jusqu'au sixieme rebasage. En serie,
            # l'identite declaree ne peut pas etre le sha de branche
            # (18c887da79d, mort au squash -- meme defaut que le 3e
            # rebasage documente pour 735ada5ba) : le point declare
            # l'identite RESOLVABLE de main (400799b0f43, meme contenu,
            # mesurant 26 puis 27 sur les arbres de l'epoque).
            Reference(26.0, "2026-11-06",
                      "issue #23655, re-mesure du 2026-11-06 sur "
                      "l'arbre a284df8293f (contenu = 400799b0f4 sur main)",
                      instrument=("scripts/notebook_tools/"
                                  "inventory_notebook_names.py"
                                  "@400799b0f4362e2c87982cd5631f6a745d0b3ab4")),
            # Mesure du 2026-11-13 (septieme rebasage, PR #26349) : 27, sur
            # l'instrument AVANT l'apprentissage de l'index d'accretion des
            # series a prefixe. Reference vivante jusqu'au huitieme
            # rebasage (meme PR, review ai-01 point 2). Le sha de branche
            # 8434d7f3a8f (blob b7fd82ef de l'instrument) est mort au
            # squash de #26349 (27e3e88afb7) : il n'est ancetre de rien sur
            # main, et le test d'identite a la date rougissait main. Le
            # septieme rebasage ne touchait pas la classification : la
            # mesure vaut 27 sur l'origin/main nu du jour (eac923be842),
            # dont l'instrument est le blob 8d3dd65 de 400799b0f43. Le
            # point declare donc cette identite, resoluble sur main, comme
            # le 3e rebasage (735ada5ba) et le point de #23655 ci-dessus.
            Reference(27.0, "2026-11-13",
                      "PR #26349, re-mesure du 2026-11-13 ; meme valeur "
                      "27 sur origin/main nu eac923be842, instrument de "
                      "main 400799b0f43",
                      instrument=("scripts/notebook_tools/"
                                  "inventory_notebook_names.py"
                                  "@400799b0f4362e2c87982cd5631f6a745d0b3ab4")),
            # Mesure du 2026-11-13 (sixieme rebasage, #5081, sur main) :
            # 25 -- l'instrument reconnait le prefixe `coursia-py313`, la
            # grandeur change (26 -> 25), la comparaison transverse est
            # refusee. La valeur 27 mesuree les 09/11 et 12/11 documentait
            # deux carnets arrives sur main ; le correctif les reconnait,
            # ils ne comptent plus. Le producteur vivait sur la branche
            # #5081 (e7c3de1b, arbre 9f2ffff292b9) : comme pour le point
            # #23655, la serie declare l'identite RESOLVABLE de main -- le
            # squash #26304 (dfa29e000a1, 2026-11-14T23:52+01:00, meme
            # contenu de l'instrument) -- et date le point du jour ou
            # cette identite est devenue derivable. Un sha de branche
            # mort n'est l'ancetre de rien : le declarer ferait rougir le
            # controle d'ancetre sur tout arbre qui ne porte pas la
            # branche.
            Reference(25.0, "2026-11-14",
                      "issue #5081, re-mesure du 2026-11-13 sur "
                      "l'arbre 9f2ffff292b9",
                      instrument=("scripts/notebook_tools/"
                                  "inventory_notebook_names.py"
                                  "@dfa29e000a1cb77d13b825b90f0d5a2165214ab6")),
            # Reference rebassee precedente (neuvieme point) : la mesure
            # combinee des correctifs #5081 et #26349 sur l'arbre fusionne
            # b73e66c94e4 (merge de branche 0ed9229a, 2026-11-15). Le sha
            # de branche est mort au squash : comme pour le point 25
            # ci-dessus, la serie declare l'identite RESOLVABLE de main —
            # le squash #26349 (27e3e88afb, 2026-11-17, instrument
            # byte-identique au merge : diff vide sur le fichier) — et date
            # le point du jour ou cette identite est devenue derivable.
            Reference(21.0, "2026-11-17",
                      "issue #23175, reference rebassee precedente "
                      "(PR #26349 merge de main b73e66c94e4 ; identite "
                      "resoluble = squash 27e3e88afb)",
                      instrument=("scripts/notebook_tools/"
                                  "inventory_notebook_names.py"
                                  "@27e3e88afb76b73335b7651e064629573c96ec45")),
            # Pouls du 2026-11-22 AVANT le neuvieme rebasage, publie par
            # l'organe sur #5081 : la vague de portage -Rust (25 carnets
            # `-Rust.ipynb` + le temoin docker witness-rust, kernelspec
            # rust non reconnu) portait
            # la grandeur de 21 a 46 -- dont 18 unites d'artefact
            # d'instrument, revelees par le correctif (46 -> 28 sur le meme
            # arbre). Le point reste dans la serie : l'increment REEL du
            # depot se lit 21 -> 28, pas 21 -> 46.
            # Produit par l'instrument au merge de branche 0ed9229a
            # (2026-11-15), sha mort au squash et non ancetre de main :
            # comme pour les points 25 et 21 ci-dessus, le point declare
            # l'identite RESOLVABLE de main -- le squash #26349
            # (27e3e88afb, instrument byte-identique au merge, diff vide
            # sur le fichier) -- ancetre de toute derivee du 2026-11-22.
            Reference(46.0, "2026-11-22",
                      "issue #23175, pouls du 2026-11-22 publie par "
                      "l'organe sur #5081 (avant correctif kernel rust ; "
                      "identite resoluble = squash 27e3e88afb)",
                      instrument=("scripts/notebook_tools/"
                                  "inventory_notebook_names.py"
                                  "@27e3e88afb76b73335b7651e064629573c96ec45")),
            # Reference rebassee precedente (neuvieme rebasage, #23175) :
            # la mesure 28 du 2026-11-22 sur l'arbre aligne cd62365c02,
            # reference vivante jusqu'au dixieme rebasage (#29039). Le sha
            # de branche (60e0bd6f) est mort au squash de #28037 ; comme
            # pour les points 25, 21 et 46 ci-dessus, le point declare
            # l'identite RESOLVABLE de main -- le squash 19644801
            # (2026-11-23T05:48+01:00, meme code que la branche, diff de
            # commentaire seul) -- et date le point du jour ou cette
            # identite est devenue derivable : a la fin du 22/11
            # l'instrument de main est encore 27e3e88afb, et 19644801 n'y
            # est l'ancetre de rien.
            Reference(28.0, "2026-11-23",
                      "issue #23175, reference rebassee precedente (mesuree "
                      "le 2026-11-22 sur l'arbre aligne cd62365c02 ; "
                      "identite resoluble = squash 19644801 de #28037)",
                      instrument=("scripts/notebook_tools/"
                                  "inventory_notebook_names.py"
                                  "@19644801035d0fcd2085f399898033d5ca6ec362")),
            # Reference rebassee precedente (dixieme rebasage, #29039) : la
            # mesure 5 du 2026-11-28 sur l'arbre aligne d4f9ee1a7e9,
            # reference vivante jusqu'au onzieme rebasage (#30854). Le sha
            # de branche (ba4592df110) est mort au squash de #29127 ; le
            # blob de l'instrument y est byte-identique (f6284450). Comme
            # pour les points 25, 21, 46 et 28 ci-dessus, le point declare
            # l'identite RESOLVABLE de main -- le squash e5ed848e1df
            # (2026-11-30T07:51+01:00) -- et date le point du jour ou cette
            # identite est devenue derivable : a la fin du 28/11
            # l'instrument de main est encore 19644801, le squash
            # n'existait pas encore.
            Reference(5.0, "2026-11-30",
                      "issue #29039 (canon #5081), reference rebassee "
                      "precedente (mesuree le 2026-11-28 sur l'arbre aligne "
                      "d4f9ee1a7e9, meme valeur 5 sur 8c1391e8b7d ; "
                      "instrument corrige : table des familles de noyaux, "
                      "temoins du notebook-runner hors corpus ; identite "
                      "resoluble = squash e5ed848e1df de #29127)",
                      instrument=("scripts/notebook_tools/"
                                  "inventory_notebook_names.py"
                                  "@e5ed848e1df12206cf71573ceef883986d9f6263")),
        ),
        note="`ambigu` = nom non parsé ou kernel non verifie.",
        # Chemins et contenus sont lus dans la revision mesuree.
    ),
    Entree(
        cle="catalogue-fraicheur",
        issue=5081,
        titre="Catalogue — fraicheur de la derniere regeneration sur main",
        commande=("git", "log", "-1", "--format=%ct", "--grep",
                  "scheduled auto-regenerate", "origin/main"),
        extraction=("age_jours",),
        sens="descend",
        cible=0.0,
        note="Age en jours du dernier commit de regeneration du catalogue "
             "sur main. L'issue nomme « l'age de la PR longue dure "
             "chore(catalog): scheduled auto-regenerate » et conclut que "
             "« le goulot est le merge du coordinateur, pas "
             "l'automatisation » : cet age mesure les DEUX (cron arrete ET "
             "PR non mergee), et c'est le second que le coordinateur "
             "pilote. Un complement possible : l'ecart entre le catalogue "
             "publie et l'arbre (`check_catalog_freshness.py --json`).",
    ),
    Entree(
        cle="dynamics-escalier",
        issue=20381,
        titre="GameTheory/Dynamics — carnets materialises de l'escalier 01-08",
        commande=("git", "ls-tree", "-r", "--name-only", "origin/main", "--",
                  "MyIA.AI.Notebooks/GameTheory/Dynamics/"),
        extraction=("lignes", ".ipynb"),
        sens="ascend",
        cible=11.0,
        note="Le carnet est la valeur : l'escalier doit se materialiser. "
             "Cible 11 = les 8 marches de l'escalier (01 a 08) + les deux "
             "jumeaux qui ne comptent pas comme marche (01 C#, 05 Lean) + "
             "le carnet 09 greffe apres GT-03 — le perimetre annonce par "
             "#20381 (« 11 carnets + README »). La mesure ne compte que "
             "les FICHIERS `.ipynb` : la cible est en carnets, et un README "
             "de plus ne doit pas faire bouger l'escalier. Mesure au "
             "2026-10-28 : 1 (seul `Dynamics-09` etait alors present ; la "
             "descente T3 #20374 n'avait pas ete mergee).",
    ),
    Entree(
        cle="trous-numerotation-lean",
        issue=26707,
        titre="SymbolicAI/Lean — trous de numérotation des numéros nus",
        commande=(sys.executable,
                  "scripts/notebook_tools/nommage/numbering_holes.py",
                  "MyIA.AI.Notebooks/SymbolicAI/Lean", "--json"),
        extraction=("chemin", "totals.holes"),
        sens="descend",
        cible=0.0,
        note="Nombre de numéros nus absents entre 1 et le maximum de la "
             "racine SymbolicAI/Lean, mesuré par numbering_holes.py sur "
             "origin/main (l'organe de tranche 0 de #26707). Les lettres "
             "orphelines (`NNx` sans `NN` nu) ne comptent pas dans cette "
             "grandeur : elles sont rendues à côté (`totals.orphan_letters`) "
             "et relèvent du même geste de fournée. Cible 0 : #26707 "
             "interdit d'ajouter un numéro en queue tant qu'il reste un "
             "trou. Mesure du 2026-12-29 : 14 trous (18, 22-25, 30-32, "
             "34, 35, 38, 40, 41, 43) contre 7 mesurés le 2026-11-15 sur la "
             "même racine — la série a grandi sans boucher les trous. "
             "PREMIERE MESURE à l'inscription : pas de reference, donc pas "
             "de verdict fabriqué ; la reference sera la publication "
             "balisee suivante.",
    ),
)


# ---------------------------------------------------------------------------
# L'instrument
# ---------------------------------------------------------------------------

def _run(cmd: tuple[str, ...] | list[str], timeout: int = 600) -> tuple[int, str, str]:
    """Execute l'instrument. Rend `(code, stdout, stderr)`.

    `core.quotePath=false` est injecte ici, et non dans les `commande`
    declarees (#28809) : sans lui, `git ls-tree` et `git diff --name-only`
    citent les chemins non ASCII (`Cr\\303\\251ateur...ipynb`), et l'organe
    compare des chemins qui n'existent pas. Le drapeau ne peut pas vivre
    dans la commande elle-meme : `identite_instrument` derive l'identite
    publique du litteral (`git:<commande>`), et l'y ajouter romprait la
    serie deja publiee. L'injection a l'execution couvre TOUS les appels
    git de ce fichier, y compris ceux de `arbre_aligne`.
    """
    argv = list(cmd)
    if argv and str(argv[0]) == "git":
        argv[1:1] = ["-c", "core.quotePath=false"]
    try:
        out = subprocess.run(argv, capture_output=True, text=True,
                             encoding="utf-8", timeout=timeout, cwd=str(RACINE),
                             check=False)
    except Exception as exc:  # noqa: BLE001 - un instrument muet = pas de valeur
        return 2, "", f"{type(exc).__name__}: {exc}"
    return out.returncode, out.stdout or "", out.stderr or ""


def _chemin(obj, chemin: str):
    """Lit un chemin `a.b.c` dans un JSON. Raise KeyError si absent."""
    cur = obj
    for part in chemin.split("."):
        cur = cur[part]
    return cur


# ---------------------------------------------------------------------------
# L'identite de l'instrument
# ---------------------------------------------------------------------------
#
# Deux valeurs ne sont comparables que si le MEME instrument les a
# produites. Or un instrument change : #23193 (d818b008b) a corrige
# `inventory_notebook_names.py`, et sur le meme arbre l'ancien instrument
# rend 776 la ou le nouveau rend 44. Comparer les deux, c'est fabriquer un
# verdict qui ne dit rien du depot -- et un verdict fabrique est pire
# qu'une absence de verdict, parce qu'il est lu comme une mesure.
#
# L'identite d'un instrument est donc la grandeur qui change quand
# l'instrument change :
#
#   * un instrument qui est un SCRIPT du depot : `<chemin>@<sha du dernier
#     commit qui a touche ce script>` -- le sha est precisement la
#     grandeur qui bouge a chaque correction de l'instrument ;
#   * un instrument qui est une COMMANDE git (`git log`, `git ls-tree`) :
#     la commande elle-meme. Elle n'a pas de version, elle est stable par
#     construction, et c'est ce qui la rend comparable d'une publication a
#     l'autre.
#
# Une identite qu'on ne sait pas etablir vaut "" : elle ne veut pas dire
# « identique », elle veut dire « inconnue » -- et une reference d'identite
# inconnue n'est PAS comparable (cf `comparables`).

def _script_de_la_commande(commande) -> str:
    """Le script du depot que la commande appelle, ou "" si elle n'en appelle pas."""
    for mot in commande:
        mot = str(mot)
        if mot.endswith((".py", ".sh")) and "/" in mot:
            return mot
    return ""


def identite_instrument(commande) -> str:
    """L'identite de l'instrument que la commande constitue.

    Une commande git a une identite stable (la commande). Une commande
    qui appelle un script du depot a pour identite le script et le sha du
    dernier commit qui l'a touche -- c'est la grandeur qui change quand
    l'instrument change. Si le sha ne peut pas etre etabli, l'identite
    est inconnue (""), jamais « identique ».
    """
    return _identite(commande, None)


def identite_instrument_a(commande, au: str) -> str:
    """L'identite de l'instrument **tel qu'il etait a la date** `au`.

    C'est ce qui rend la serie lisible : une valeur mesuree le 2026-10-21
    appartient a l'instrument de cette date-la, pas a celui d'aujourd'hui.
    Sans elle, la serie historique disparaitrait — et avec elle, la seule
    comparaison qui dise si le chantier recule.

    La resolution est au JOUR, par `git log --before=<date>`, la date
    etant remplacee par la FIN de ce jour (`_borne_de`) : un jour se
    resout a sa fin, jamais a l'heure de l'horloge — git interprete
    une date SANS heure avec l'HEURE COURANTE du moment ou la commande
    est lancee (son `approxidate` remplit les champs d'heure manquants
    par l'heure de l'horloge), et une identite derivee qui bouge avec
    l'heure n'est pas une identite.

    L'identite DECLAREE d'un point — celle de l'instrument qui l'a
    produit — est verifiee contre l'identite derivee par un rapport
    d'ANCETRE et non d'egalite : l'instrument peut avoir evolue depuis
    la mesure (le point a ete produit par une version anterieure de
    celle qui existe en fin de jour), et c'est alors l'ecart qui doit
    rester visible. Une identite declaree qui n'est ni l'identite
    derivee ni un de ses ancetres — ou qui porte un autre script —
    est un mensonge, et c'est ce que le controle refuse.
    """
    return _identite(commande, au)


#: Une date SANS heure (`2026-10-31`) designe un JOUR, pas un instant.
_DATE_SEULE = re.compile(r"^\d{4}-\d{2}-\d{2}$")


def _borne_de(au: str) -> str:
    """La borne haute d'un jour : la FIN de ce jour.

    `git log --before=2026-10-31` lit la date SANS heure avec l'HEURE
    COURANTE de l'horloge : l'identite derivee d'un jour passe depend
    donc de l'heure a laquelle on interroge le depot, et le meme jour
    rend une identite differente apres le passage d'un commit de ce
    jour-la. Un point declare par un instrument modifie PLUS TARD dans
    la journee se retrouvait alors posterieur a l'identite derivee, et
    le controle d'ANCETRE le lisait comme un mensonge -- alors que la
    mesure etait exacte. C'est ce que le job `Scripts Tests (CPU)`
    mesurait le 05/11 (CI a 01:27Z) : un point du 2026-10-31 declare par
    l'instrument de 05:18, compare a une identite derivee du 30/10.

    Resoudre le jour a sa FIN rend l'identite derivee STABLE : c'est la
    derniere version de l'instrument qui a existe CE JOUR-LA, donc celle
    qui a pu produire le point -- et l'identite declaree en est toujours
    l'egalite ou un ancetre. Une date qui porte DEJA une heure n'est pas
    touchee : l'appelant a demande un instant, pas un jour.
    """
    au = str(au).strip()
    if _DATE_SEULE.match(au):
        return au + " 23:59:59"
    return au


def _identite(commande, au: str | None) -> str:
    """Le coeur de l'identite : le sha du dernier commit qui a touche le
    script de l'instrument, avant la date `au` si elle est donnee."""
    script = _script_de_la_commande(commande)
    if not script:
        return "git:" + " ".join(str(m) for m in commande)
    # HEAD d'abord : c'est le code qui TOURNE. `origin/main` ne decrit le
    # script execute que si le checkout est sur la branche par defaut, ce
    # qui n'est vrai ni sur une branche de PR, ni sur un clone en retard
    # (le clone principal de ce depot l'est de plus de mille commits). Une
    # identite qui nomme un autre fichier que celui qui tourne est une
    # identite fausse, meme quand les deux se ressemblent aujourd'hui.
    for ref in ("HEAD", "origin/main"):
        if au:
            cmd = ("git", "log", "-1", "--format=%H",
                   f"--before={_borne_de(au)}",
                   ref, "--", script)
        else:
            cmd = ("git", "log", "-1", "--format=%H", ref, "--", script)
        code, out, _ = _run(cmd)
        sha = out.strip()
        if code == 0 and sha:
            # L'identite doit decrire le code qui TOURNE. Un script modifie
            # dans l'arbre de travail n'est pas le script du sha : le
            # declarer identique fabrique un verdict sur une mesure que
            # personne ne peut reproduire depuis le depot. Mesure du
            # 2026-11-05 (#24678) : instrument edite non commite => le
            # registre rendait `AVANCE` 39 -> 26, un progres fabrique par
            # l'edition elle-meme. Sale = identite inconnue, donc refus.
            statut, modifs, _ = _run(("git", "status", "--porcelain", "--", script))
            if statut == 0 and modifs.strip():
                return ""
            return f"{script}@{sha}"
    return ""


def comparables(identite: str, identite_reference: str) -> bool:
    """Deux valeurs sont-elles produites par le meme instrument ?

    Le principe : on ne presume **jamais** la comparabilite. Une identite
    inconnue (l'un des deux cotes vide) n'est pas une identite : elle ne
    permet pas de comparer, donc elle ne vaut pas comparaison.
    """
    return bool(identite) and bool(identite_reference) and identite == identite_reference


def _blob_du_script(identite: str) -> str:
    """Blob du script nomme par une identite `<script>@<sha>`, ou "".

    C'est le CONTENU de l'instrument, pas son sha : deux fusions differentes
    qui posent le meme contenu designent le meme instrument.
    """
    if "@" not in identite:
        return ""
    script, sha = identite.rsplit("@", 1)
    if not script or not sha:
        return ""
    code, out, _ = _run(("git", "rev-parse", "%s:%s" % (sha, script)))
    return out.strip() if code == 0 else ""


def _lignes_avec_code(source: str) -> list[str] | None:
    """Les lignes qui portent du CODE, commentaires retires.

    `tokenize` fait le travail pour du Python : une ligne qui ne porte
    qu'un commentaire (ou rien) disparait, une ligne de code reste. Les
    chaines et les docstrings restent -- les retirer changerait le sens
    d'un instrument.

    Un jeton qui s'etend sur plusieurs lignes (chaine triple-quotee,
    docstring) conserve **tout** son contenu, pas seulement sa ligne de
    depart : ne garder que l'ouverture faisait normaliser a l'identique
    deux scripts dont la **seconde** ligne d'une chaine differe, et
    l'instrument paraissait alors inchange (reserve du 25/11, #28259).

    `None` quand `tokenize` ne sait pas lire la source (script non Python,
    fichier tronque) : l'appelant compare alors les octets (reserve du
    26/11, #28259).
    """
    try:
        jetons = tokenize.generate_tokens(io.StringIO(source).readline)
        numeros = set()
        for jeton in jetons:
            if jeton.type in (tokenize.COMMENT, tokenize.NL,
                               tokenize.NEWLINE, tokenize.INDENT,
                               tokenize.DEDENT, tokenize.ENDMARKER):
                continue
            numeros.update(range(jeton.start[0], jeton.end[0] + 1))
    except (tokenize.TokenError, IndentationError, SyntaxError, ValueError):
        return None
    lignes = source.splitlines()
    return [ligne for numero, ligne in enumerate(lignes, 1)
            if numero in numeros]


def _code_normalise(source: str, python: bool = True) -> str:
    """Le CODE d'un script : commentaires et lignes vides retires.

    C'est la grandeur qui dit « l'instrument a-t-il change ? ». Un
    commentaire retouche ne change pas l'instrument ; le comparer blob par
    blob le rendait change a chaque retouche (#28257).

    Cette lecture est celle du **Python** : `tokenize` y distingue le code
    d'un commentaire. Hors Python (un script `.sh`), et quand `tokenize` ne
    sait pas lire la source, la comparaison est **exacte** : le repli
    ligne-a-ligne applique `strip()` a chaque ligne, et rendait identiques
    deux documents dont une ligne differe par son indentation -- alors que
    le shell imprime des octets differents (reserve du 26/11, #28259).
    """
    if not python:
        return source
    lignes = _lignes_avec_code(source)
    if lignes is None:
        # `tokenize` ne sait pas lire la source : on compare les octets.
        return source
    return "\n".join(lignes)


def _code_du_script(identite: str) -> str:
    """Le CODE du script nomme par une identite `<script>@<sha>`, ou "".

    Le contenu est lu par `git cat-file` puis normalise : commentaires et
    lignes vides retires pour le Python, comparaison exacte sinon. Un script
    illisible (blob absent, source illisible) rend "" -- jamais de code a
    moitie.
    """
    blob = _blob_du_script(identite)
    if not blob:
        return ""
    code, out, _ = _run(("git", "cat-file", "blob", blob))
    if code != 0:
        return ""
    script = identite.rsplit("@", 1)[0]
    return _code_normalise(out, python=script.endswith(".py"))


def empreinte_du_script(identite: str) -> str:
    """sha256 du CODE du script nomme par une identite `<script>@<sha>`, ou "".

    Meme grandeur que `instrument_inchange` (le code normalise), ecrite sous
    une forme qui ne nomme AUCUN commit : une reference la declare une fois,
    et la comparaison ne demande plus au depot que le script execute ait ce
    code-la. Un code illisible rend "" -- jamais une empreinte fabriquee sur
    un contenu a moitie lu.
    """
    code = _code_du_script(identite)
    if not code:
        return ""
    return hashlib.sha256(code.encode("utf-8")).hexdigest()


def instrument_inchange(identite: str, identite_reference: str) -> bool:
    """Les deux identites designent-elles le MEME instrument (meme code) ?

    L'egalite des shas est un PROXY de « meme instrument », et ce proxy se
    casse a chaque fusion : une PR mergee en squash laisse sur `main` un sha
    different de celui de sa branche, donc une reference qui declare le sha
    de la branche n'est plus jamais comparable une fois mergee. C'est ce qui
    a rendu `padding-nommage` `INSTRUMENT ILLEGIBLE` sur `main` (mesure du
    2026-11-05, #24678) apres trois rebasages successifs -- et ce qui a fait
    passer le controle pour vert, la constante de test recopiant la meme
    identite que le registre.

    L'egalite des BLOBS a le meme defaut, un cran plus bas : un COMMENTAIRE
    retouche apres la declaration d'une reference suffisait a re-orpheliner
    la reference au squash suivant, alors que l'instrument n'avait pas
    change (mesure du 2026-11-23, #28257 : les blobs `ea8f8263` et
    `c1697629` de `scripts/notebook_tools/inventory_notebook_names.py` ne
    different que par des commentaires).

    La grandeur qui compte est donc le CODE du script, commentaires et
    lignes vides retires. Aucune presomption : un code illisible d'un des
    deux cotes ne rend pas `True`.
    """
    if not identite or not identite_reference:
        return False
    code_reference = _code_du_script(identite_reference)
    code_courant = _code_du_script(identite)
    return bool(code_reference) and code_reference == code_courant


def reference_comparable(commande, identite: str, ref: "Reference") -> bool:
    """La reference est-elle comparable a la mesure du jour ?

    Quatre voies, de la plus stricte a la plus toleree, aucune n'etant une
    presomption :

      1. egalite des identites -- le meme sha, donc le meme instrument ;
      2. MEME EMPREINTE (`empreinte_du_script`), quand la reference en
         declare une : le code execute est celui que la reference a nomme,
         et aucun commit n'a a exister dans le clone. C'est la seule voie
         qui tient sur `main` apres un squash date d'un autre jour que la
         mesure ;
      3. MEME SOURCE du script (`instrument_inchange`) : une fusion en
         squash reecrit le sha sans changer le contenu -- tant que l'objet
         de la branche est encore dans le clone ;
      4. identite derivee a la FIN du jour de la reference (l'instrument tel
         qu'il etait dans `main` ce jour-la).

    Deux shas introuvables ne rendent jamais `True`.
    """
    if comparables(identite, ref.instrument):
        return True
    if ref.empreinte and empreinte_du_script(identite) == ref.empreinte:
        return True
    if instrument_inchange(identite, ref.instrument):
        return True
    if ref.mesure_le:
        derivee = identite_instrument_a(commande, ref.mesure_le + "T23:59:59")
        if derivee and (comparables(identite, derivee)
                        or instrument_inchange(identite, derivee)):
            return True
    return False


# ---------------------------------------------------------------------------
# La serie a instrument constant
# ---------------------------------------------------------------------------
#
# Le controle positif de l'issue exige que le padding rende « RECULE » a la
# mesure. Depuis le merge de #23193 (l'instrument corrige), la valeur du jour
# et la reference ne viennent plus du meme instrument : comparer les deux
# fabriquerait un verdict, et le controle ne testerait plus ce qu'il croit
# testerer.
#
# Refuser la comparaison transverse (fait par `comparables`) suffit a ne plus
# mentir, mais cela laisse le lecteur sans la MESURE qui compte : le
# chantier recule-t-il, lui ? Cette question a une reponse, et elle se lit
# dans la serie **a instrument constant** : le groupe des valeurs produites
# par un meme instrument, dans leur ordre chronologique.
#
# Pour l'entree « padding et nommage », ce groupe est celui de l'instrument
# d'avant #23193 : 776 (2026-10-21) -> 813 (2026-10-28) -> 840 (2026-10-30).
# Il rend RECULE (+64 en neuf jours) — le controle positif est donc
# VIVANT : il s'exerce sur des mesures reelles, et non sur des constantes
# ecrites en dur dans un test.
#
# L'identite d'un point est celle de l'instrument TEL QU'IL ETAIT a la date
# du point (`identite_instrument(..., au=...)`) : sans cela, une valeur du
# 2026-10-21 serait attribuee a l'instrument d'aujourd'hui, et la serie
# historique disparaitrait.

def _valeur_publiee(body: str, cle: str) -> float | None:
    """La valeur du jour d'une publication balisee, pour l'entree `cle`.

    La colonne `valeur` du tableau de la publication. Une cellule qui n'est
    pas un nombre (un tiret, une mention) donne `None` : une absence de
    valeur n'est pas une valeur.
    """
    for ligne in (body or "").splitlines():
        m = _LIGNE_TABLE.match(ligne)
        if not m or m.group("cle") != cle:
            continue
        cellules = [c.strip() for c in ligne.strip().strip("|").split("|")]
        if len(cellules) < 3:
            return None
        brut = cellules[2].replace(",", ".").strip()
        try:
            return float(brut)
        except ValueError:
            return None
    return None


def points_publies(issue: int, cle: str) -> list[tuple[str, float, str, str]]:
    """Les points `(date, valeur, source, instrument)` de chaque publication.

    Les publications sont lues dans l'ordre chronologique. L'identite de
    l'instrument est celle portee par le tableau de la publication depuis le
    rebasage du 2026-10-30 ; avant elle, elle est vide et sera derivee a la
    date de la publication (cf `serie_par_instrument`).
    """
    points: list[tuple[str, float, str, str]] = []
    for commentaire in _commentaires_marques(issue):
        corps = commentaire.get("body") or ""
        valeur = _valeur_publiee(corps, cle)
        if valeur is None:
            continue
        ident = identite_du_commentaire(corps, cle)
        source = (f"publication balisee du {commentaire.get('created_at') or '?'}"
                  + (f" (instrument `{ident}`)" if ident else ""))
        points.append((commentaire.get("created_at") or "", valeur, source, ident))
    return points


def serie_par_instrument(commande, sens: str,
                         points: list[tuple[str, float, str, str]]
                         ) -> list[dict]:
    """Regroupe les points par l'instrument qui les a produits.

    Chaque point est un quadruplet `(date, valeur, source, instrument)`.
    L'instrument **declare** est utilise quand il est connu (c'est la
    version de l'instrument avec laquelle la valeur a ete MESUREE) ; sinon
    l'identite est derivee a la date du point. Un point dont l'identite ne
    peut pas etre etablie est **laisse de cote** (il ne se compare a rien).

    Chaque groupe porte sa TENDANCE : le verdict entre sa premiere et sa
    derniere valeur. Deux valeurs du meme groupe sont, par construction,
    produites par le meme instrument — c'est la seule comparaison qui se
    defend.
    """
    groupes: dict[str, list[dict]] = {}
    for date, valeur, source, declaree in points:
        identite = declaree or identite_instrument_a(commande, date)
        if not identite:
            continue
        groupes.setdefault(identite, []).append(
            {"date": date, "valeur": valeur, "source": source})
    sortie: list[dict] = []
    for identite, lot in groupes.items():
        lot.sort(key=lambda p: (p["date"], p["valeur"]))
        # Deux publications du meme jour et de meme valeur sont le MEME
        # point : il en faut une seule, sinon la serie compte des
        # repetitions comme des etapes.
        dedupes: list[dict] = []
        for p in lot:
            if dedupes and dedupes[-1]["date"][:10] == p["date"][:10] \
                    and dedupes[-1]["valeur"] == p["valeur"]:
                continue
            dedupes.append(p)
        lot = dedupes
        if len(lot) >= 2:
            # `verdict(valeur, reference)` : la valeur du jour est la
            # DERNIERE de la serie, la reference en est la PREMIERE. Inverser
            # les deux inverserait la tendance — c'est ce qui faisait
            # rendre « AVANCE » a une serie qui recule.
            #
            # La tendance se lit entre le PREMIER jour et le DERNIER jour :
            # deux mesures du meme jour ne font pas une tendance (c'est un
            # ecart de minutes, pas un ecart de jours).
            jours = {p["date"][:10] for p in lot}
            if len(jours) >= 2:
                tendance = verdict(lot[-1]["valeur"], lot[0]["valeur"], sens)
            else:
                tendance = "SANS TENDANCE (mesures du meme jour)"
        else:
            tendance = "PREMIERE MESURE"
        sortie.append({"instrument": identite, "points": lot,
                        "tendance": tendance})
    sortie.sort(key=lambda g: g["points"][0]["date"])
    return sortie


def _ref_de_la_commande(commande) -> str:
    """La revision que la commande nomme (l'argument apres `--base`)."""
    args = [str(m) for m in commande]
    for i, mot in enumerate(args):
        if mot == "--base" and i + 1 < len(args):
            return args[i + 1]
    return ""


def arbre_aligne(commande, rayon: str = "") -> tuple[bool, str]:
    """L'arbre mesure est-il celui que l'instrument nomme ?

    Un instrument qui appelle un SCRIPT du depot peut lire le CONTENU de
    ses fichiers dans l'ARBRE LOCAL, alors que sa LISTE de fichiers vient
    de la revision nommee. Les deux ne concordent que si l'arbre local
    porte le MEME contenu que la revision, dans le rayon que l'instrument
    lit.

    Le rayon est declare par l'entree (`Entree.arbre`) : c'est le
    sous-arbre dont le contenu l'instrument lit. Un instrument qui ne lit
    que la revision qu'il nomme (un builtin git comme `git ls-tree`)
    declare un rayon vide : il n'y a alors rien a verifier.

    La verification compare la revision nommee a l'ARBRE LOCAL
    (`git diff <ref> -- <rayon>` compare une revision a l'arbre de
    travail, commits non compris) : c'est exactement ce que l'instrument
    lit. Comparer les SHA de HEAD et de la revision serait trop grossier
    — une branche de travail qui ne touche que des scripts diverge
    aussi, alors que les carnets qu'elle mesure sont identiques. Les
    divergences qui sont des gitlinks (mode 160000) sont exclues : le
    depot parent ne contient pas les fichiers de ces sous-modules, et
    `git ls-tree -r`/`git cat-file` de la revision nommee n'y accedent pas.
    Les changements dans les fichiers suivis du rayon restent bloquants.

    Exemple historique de l'ancien inventaire (2026-10-31, meme
    `origin/main` = 6135a06, deux checkouts) :
    un checkout aligne rend **38** carnets `ambigu`, un checkout en retard
    (main a d9aee247) en rend **44** : l'ecart est exactement la serie
    Wavelet renommee par 6135a06 — son nom nouveau est dans la liste
    (prise sur la revision), son contenu absent du checkout (nom ancien),
    donc le kernel n'est pas lu et le carnet compte `ambigu`. La valeur
    de l'instrument dependait donc du checkout, sans que rien ne le
    dise. L'inventaire courant lit les blobs dans la revision et ne
    requiert plus ce garde ; celui-ci reste necessaire aux lectures mixtes.
    """
    ref = _ref_de_la_commande(commande)
    if not ref or not rayon:
        return True, ""
    code, out, _ = _run(("git", "diff", "--name-only", ref, "--", rayon))
    if code != 0:
        return False, f"la revision nommee `{ref}` n'est pas lisible"
    divergents = [l.strip() for l in out.splitlines() if l.strip()]
    divergences_reelles = []
    for chemin in divergents:
        code, entree, _ = _run(("git", "ls-tree", ref, "--", chemin))
        if code != 0:
            return False, f"impossible de classifier la divergence `{chemin}` dans `{ref}`"
        # ls-tree sans -r rend l'entree directe, dont le mode 160000
        # distingue un gitlink du contenu versionne dans le depot parent.
        if not any(l.split(maxsplit=1)[0] == "160000"
                   for l in entree.splitlines() if l.strip()):
            divergences_reelles.append(chemin)
    if not divergences_reelles:
        return True, (f"l arbre local porte le meme contenu que `{ref}` "
                      f"sur `{rayon}` (divergences de gitlinks exclues)")
    return False, (
        f"l arbre local ne porte pas le contenu de `{ref}` sur `{rayon}` "
        f"({len(divergences_reelles)} fichier(s) divergent(s), dont "
        f"`{divergences_reelles[0]}`) : l'instrument prend sa liste dans `{ref}` et "
        f"lit son contenu dans l'arbre local — les deux ne concordent "
        f"pas, et la valeur mesuree n'est pas celle de l'arbre nomme")


def identite_du_commentaire(body: str, cle: str) -> str:
    """L'identite de l'instrument, d'apres un commentaire publie.

    Deux sources, dans cet ordre :

      * la colonne `instrument` du tableau — elle est portee par les
        publications qui suivent le rebasage du 2026-10-30 ;
      * a defaut, la ligne de detail, qui porte la commande : pour une
        commande git elle suffit (l'identite EST la commande) ; pour un
        script elle ne suffit PAS (le sha du script n'y est pas), et
        l'identite reste inconnue — donc non comparable.
    """
    for ligne in (body or "").splitlines():
        m = _LIGNE_TABLE.match(ligne)
        if not m or m.group("cle") != cle:
            continue
        cellules = [c.strip() for c in ligne.strip().strip("|").split("|")]
        if len(cellules) >= 7 and cellules[6] and cellules[6] != "—":
            return cellules[6]
        break
    for ligne in (body or "").splitlines():
        if not ligne.startswith(f"- `{cle}`"):
            continue
        for bout in re.findall(r"`([^`]+)`", ligne):
            if bout == cle:
                continue
            if bout.startswith("git "):
                return "git:" + bout
            if _script_de_la_commande(bout.split()):
                return ""
        return ""
    return ""


def extraire(sortie: str, spec: tuple, maintenant: dt.datetime | None = None):
    """La valeur de l'instrument, lue par sa specification.

      * `("lignes",)` — le nombre de lignes non vides ;
      * `("lignes", ".ipynb")` — idem, **filtre par suffixe** : seules les
        lignes qui se terminent par ce suffixe comptent ;
      * `("chemin", "a.b.c")` — un chemin dans un JSON ;
      * `("somme_listes", ("a.b", "c.d"))` — la somme des longueurs de deux
        listes d'un JSON ;
      * `("age_jours",)` — l'age en jours d'un timestamp epoch (la sortie
        est un nombre de secondes depuis l'epoch).
    """
    kind = spec[0]
    if kind == "lignes":
        suffixe = spec[1] if len(spec) > 1 else ""
        return float(sum(1 for ln in sortie.splitlines()
                          if ln.strip() and ln.strip().endswith(suffixe)))
    if kind == "age_jours":
        # La valeur est POSITIVE : le nombre de jours ecoules depuis le
        # timestamp. Un timestamp dans le futur (horloge de la machine
        # en avance) rendrait un age negatif, et un age negatif signifie
        # « plus recent que maintenant » — ce qui n'est pas un ecart de
        # mesure. On borne a zero.
        epoch = float(sortie.strip().splitlines()[0])
        now = maintenant or dt.datetime.now(dt.UTC)
        age = (now.timestamp() - epoch) / 86400.0
        # Arrondi a deux decimales (environ 21 minutes) : la valeur doit
        # faire un aller-retour EXACT entre la mesure et le commentaire
        # publie, parce que la detection de « la valeur a bouge » relit la
        # valeur dans le commentaire et la compare a la mesure du jour. Un
        # affichage a 14 decimales serait relu different.
        return round(max(0.0, age), 2)
    data = json.loads(sortie)
    if kind == "chemin":
        return float(_chemin(data, spec[1]))
    if kind == "somme_listes":
        total = 0
        for chemin in spec[1]:
            valeur = _chemin(data, chemin)
            total += len(valeur) if isinstance(valeur, list) else float(valeur)
        return float(total)
    raise ValueError(f"specification d'extraction inconnue : {spec!r}")


def mesurer(entree: Entree,
             maintenant: dt.datetime | None = None) -> tuple[float | None, str, str]:
    """Execute l'instrument de l'entree. Rend `(valeur, erreur, note)`.

    Une valeur absente n'est PAS un zero : c'est une **mesure non faite**,
    et elle est rendue telle quelle (l'issue demande un instrument de
    resultat, pas un silence).

    Le **code de sortie** ne decide pas de la validite de la mesure :
    plusieurs organes du depot rendent `1` quand l'ecart constate est
    REEL (`scripts/ci/check_catalog_freshness.py` sort 1 des qu'il y a
    une divergence — c'est sa maniere de dire « l'ecart existe »). Ce qui
    decide, c'est l'**extraction** : si la valeur se lit, la mesure est
    faite, et le code de sortie est note.
    """
    code, stdout, stderr = _run(entree.commande)
    if code != 0 and not stdout.strip():
        # Un instrument qui ECHOUE et ne dit rien n'a pas mesure : sa
        # sortie vide ne vaut pas un zero (il rendrait « 0 » la valeur
        # d'une panne). C'est la distinction entre « l'ecart constate »
        # (rc != 0, sortie exploitable) et « l'instrument est tombe ».
        detail = (stderr.strip().splitlines() or [""])[-1][:300]
        motif = f"instrument rc={code} : {detail}" if detail else \
            f"instrument rc={code} : aucune sortie"
        return None, motif, ""
    try:
        if entree.cle == "padding-nommage" and _ref_de_la_commande(entree.commande):
            data = json.loads(stdout)
            entries = data["entries"]
            if (data["ref"] != _ref_de_la_commande(entree.commande)
                    or not isinstance(entries, list)
                    or any(not isinstance(e, dict) or e.get("kernel_lu") is not True
                           for e in entries)
                    or data["denominator"] != len(entries)):
                raise ValueError("inventaire incomplet ou revision differente")
        valeur = extraire(stdout, entree.extraction, maintenant=maintenant)
    except Exception as exc:  # noqa: BLE001 - extraction illisible = pas de valeur
        detail = (stderr.strip().splitlines() or [""])[-1][:300]
        if code != 0 and detail:
            return None, f"instrument rc={code} : {detail}", ""
        return None, f"extraction illisible : {type(exc).__name__}: {exc}", ""
    note = "" if code == 0 else f"instrument rc={code} : ecart constate"
    return valeur, "", note


# ---------------------------------------------------------------------------
# Le verdict
# ---------------------------------------------------------------------------

def verdict(valeur: float | None, reference: float | None, sens: str) -> str:
    """Le verdict, en fonction pure — elle se teste sans reseau.

    `sens` = le sens du progres :

      * `descend` — moins c'est mieux (le padding doit baisser) ;
      * `ascend`  — plus c'est mieux (l'escalier doit se materialiser).

    `AVANCE` : la valeur se rapproche de la cible. `STAGNE` : elle ne bouge
    pas. `RECULE` : elle s'en eloigne. Sans reference, `PREMIERE MESURE` :
    l'organe constate qu'il n'a pas encore de point de comparaison.

    **Une valeur absente n'est pas une valeur** : l'instrument a ete muet
    (absent, casse, sortie illisible), et la mesure n'a pas ete faite. Le
    verdict est alors `INSTRUMENT ILLEGIBLE` — jamais une comparaison, et
    surtout jamais un `None` compare a une reference (le `TypeError` que
    cela produisait cassait le cycle entier au premier instrument muet,
    alors qu'une reference existe presque toujours : c'est le cas de
    `padding-nommage`, dont la reference de repli est portee par l'issue).
    """
    if valeur is None:
        return "INSTRUMENT ILLEGIBLE"
    if reference is None:
        return "PREMIERE MESURE"
    if sens == "descend":
        if valeur < reference:
            return "AVANCE"
        if valeur > reference:
            return "RECULE"
        return "STAGNE"
    if sens == "ascend":
        if valeur > reference:
            return "AVANCE"
        if valeur < reference:
            return "RECULE"
        return "STAGNE"
    raise ValueError(f"sens inconnu : {sens!r}")


def vers_cible(valeur: float, reference: float, cible: float,
               sens: str = "descend") -> bool:
    """La valeur se rapproche-t-elle de la cible ? (controle negatif)

    Le sens n'entre pas dans le calcul : la distance a la cible se compare
    dans les deux sens. C'est ce qui rend le controle negatif valable pour
    les deux familles d'entrees.
    """
    return abs(cible - valeur) < abs(cible - reference)


# ---------------------------------------------------------------------------
# La reference : le dernier commentaire publie
# ---------------------------------------------------------------------------

_LIGNE_TABLE = re.compile(r"^\|\s*`(?P<cle>[^`]+)`\s*\|", re.MULTILINE)


def _pages_json(sortie: str) -> list:
    """Les valeurs JSON d'une sortie `gh api --paginate`.

    `--paginate` **concatene les pages**, et le `--jq` est applique a
    CHACUNE d'elles : la sortie porte donc **un tableau JSON par page**,
    pas un tableau unique. Un `json.loads` de la sortie entiere echoue
    des la deuxieme page — et l'except rendait `[]` en silence, ce qui
    effacait silencieusement tout l'historique des references.

    Le contournement mesure : `--slurp` est **incompatible avec `--jq`**
    dans `gh` (message « the `--slurp` option is not supported with
    `--jq` or `--template` », gh 2.83.2). On lit donc la sortie comme un
    flux de documents JSON : `raw_decode` enchaîne les valeurs sans
    dependre du decoupage en lignes, et tolere aussi bien un objet par
    ligne (selection `.[] | ...`) qu'un tableau par page.
    """
    valeurs: list = []
    decodeur = json.JSONDecoder()
    texte = sortie or ""
    index = 0
    longueur = len(texte)
    while index < longueur:
        while index < longueur and texte[index].isspace():
            index += 1
        if index >= longueur:
            break
        try:
            valeur, index = decodeur.raw_decode(texte, index)
        except ValueError:
            # Queue illisible : on s'arrete sur ce qui est deja lu.
            break
        if isinstance(valeur, list):
            valeurs.extend(valeur)
        else:
            valeurs.append(valeur)
    return valeurs


def _commentaires_marques(issue: int) -> list[dict]:
    """Les commentaires `ANTI-ENTROPY-REGISTER` de l'issue, du plus ancien
    au plus recent. Vide si l'issue n'en porte pas ou si la lecture echoue.

    La lecture **pagine** et aplatit les pages : une issue de plus de
    trente commentaires porte ses publications au-dela de la premiere
    page, et une lecture limitee a la premiere page perdrait les
    references les plus anciennes — c'est-a-dire l'historique dont la
    reference de sept jours est tiree.
    """
    try:
        raw = subprocess.run(
            ["gh", "api", f"repos/{REPO}/issues/{issue}/comments",
             "--paginate", "--jq", (f".[] | select(.body | contains(\"{MARQUEUR}\")) | "
             "{created_at, body}")],
            capture_output=True, text=True, encoding="utf-8", timeout=120,
            check=False)
    except Exception:  # noqa: BLE001 - reseau muet = pas de reference
        return []
    if raw.returncode != 0:
        return []
    data = [c for c in _pages_json(raw.stdout) if isinstance(c, dict)]
    # Le `--jq` filtre deja cote serveur ; on re-filtre ici pour que la
    # fonction tienne sa promesse meme si la requete change de forme
    # (une page sans marqueur ne doit rien.contribuer).
    marques = [c for c in data if MARQUEUR in (c.get("body") or "")]
    return sorted(marques, key=lambda c: c.get("created_at") or "")


def lire_reference(issue: int, cle: str,
                   now: dt.datetime | None = None) -> Reference | None:
    """La reference de l'entree : la valeur mesuree **il y a sept jours**.

    L'issue demande « la valeur actuelle, la valeur 7 jours plus tot ». La
    reference se lit donc dans l'**historique des publications**, et non
    dans la derniere : une publication declenchee par un changement de
    valeur peut dater de la veille, et s'y fier daterait la reference d'un
    jour faux — le verdict `RECULE`/`AVANCE` porterait alors sur un
    intervalle de 24 h au lieu de 7 jours.

    Regle : on retient la publication la plus recente **dotee d'au moins
    sept jours**. Tant qu'aucune publication n'a cet age, la fonction ne
    rend RIEN : l'appelant garde alors la reference de l'issue (la
    valeur mesuree il y a sept jours, publiee dans l'issue elle-meme).

    Le repli sur « la plus ancienne publication » serait tentant, et
    faux : il remplacerait la reference de sept jours par une valeur de
    la veille, et le verdict porterait sur un intervalle d'un jour au
    lieu de sept. L'intervalle de mesure fait partie de la mesure.

    La valeur se lit dans la colonne `valeur` du commentaire ; la date est
    celle de la PUBLICATION (la colonne `reference` du commentaire, elle,
    date la reference de la reference).

    Un commentaire absent ou illisible donne `None` — c'est une absence de
    MESURE, pas une reference nulle.
    """
    commentaires = _commentaires_marques(issue)
    if not commentaires:
        return None
    reference = now or dt.datetime.now(dt.UTC)
    # L'eligibilite se joue sur le JOUR, pas sur l'horodatage : avec une
    # cadence quotidienne, un decalage de quelques minutes ferait basculer
    # la reference d'un jour, en silence.
    seuil = (reference - dt.timedelta(days=7)).date()
    eligible = [d for d in commentaires
                if (_date_iso(d.get("created_at")) or reference).date() <= seuil]
    if not eligible:
        return None
    choisi = eligible[-1]
    body = choisi.get("body") or ""
    for ligne in body.splitlines():
        m = _LIGNE_TABLE.match(ligne)
        if not m or m.group("cle") != cle:
            continue
        cellules = [c.strip() for c in ligne.strip().strip("|").split("|")]
        if len(cellules) < 3:
            continue
        try:
            valeur = float(cellules[2].replace(",", ".").split()[0])
        except Exception:  # noqa: BLE001 - valeur illisible
            continue
        date = (choisi.get("created_at") or "")[:10]
        return Reference(valeur, date, "commentaire publie",
                         instrument=identite_du_commentaire(body, cle))
    return None


def _date_iso(texte: str | None) -> dt.datetime | None:
    """Un timestamp GitHub (`2026-10-28T20:00:00Z`) en datetime UTC."""
    if not texte:
        return None
    try:
        return dt.datetime.fromisoformat(texte.replace("Z", "+00:00"))
    except Exception:  # noqa: BLE001 - date illisible
        return None


def dernier_commentaire_issue(issue: int) -> dict | None:
    """Le dernier commentaire `ANTI-ENTROPY-REGISTER` de l'issue (brut)."""
    commentaires = _commentaires_marques(issue)
    return commentaires[-1] if commentaires else None


def _commande_affichee(commande) -> str:
    """La commande telle qu'elle est affichee dans le commentaire publie.

    L'instrument s'execute avec `sys.executable` (l'interpreteur qui
    tourne), mais le commentaire est **public** : y afficher le chemin
    absolu de l'interpreteur publie une empreinte de la machine
    (`C:\\Python314\\python.exe`). On affiche donc `python`.
    """
    mots = []
    for mot in commande:
        mot = str(mot)
        if mot == sys.executable:
            mot = "python"
        mots.append(mot)
    return " ".join(mots)


def commentaire_du_jour(entrees: list[dict], mesure_le: str) -> str:
    """Le corps du commentaire balise.

    Le format est impose par l'issue : **valeur actuelle**, **valeur 7
    jours plus tot**, et **verdict**. Le marqueur est un HTML comment :
    il se retrouve par une recherche exacte, et il ne pollue pas la lecture.
    """
    lignes = [
        f"<!-- {MARQUEUR} -->",
        "",
        "**Registre anti-entropie — mesure du " + mesure_le + "**",
        "",
        "| entree | issue | valeur | reference (7 j) | sens | verdict | instrument |",
        "|---|---|---:|---:|---|---|---|",
    ]
    for e in entrees:
        if e.get("erreur"):
            ref = "—"
        elif e.get("reference") is None:
            ref = "— (pas de reference)"
        elif e.get("comparaison_suspendue"):
            ref = (f"{_fmt(e['reference']['valeur'])} "
                   f"(rebascage {e['reference']['mesure_le']})")
        else:
            ref = f"{_fmt(e['reference']['valeur'])} ({e['reference']['mesure_le']})"
        lignes.append(
            f"| `{e['cle']}` | #{e['issue']} | {_fmt(e.get('valeur'))} | {ref} "
            f"| {e.get('sens')} | **{e.get('verdict')}** | "
            f"{e.get('instrument') or '—'} |")
    lignes += ["", "Instrument, sens et cible de chaque entree :", ""]
    for e in entrees:
        detail = (f"- `{e['cle']}` (#{e['issue']}) — {e['titre']} : "
                  f"`{_commande_affichee(e['commande'])}`")
        detail += f" — sens {e.get('sens')}, cible {_fmt(e.get('cible'))}"
        if e.get("instrument"):
            detail += f" — instrument `{e['instrument']}`"
        if e.get("revision"):
            detail += f" — revision mesuree `{e['revision']}`"
        if e.get("alignement"):
            detail += f" — arbre : {e['alignement']}"
        if e.get("fenetre"):
            detail += f" — **{e['fenetre']}**"
        if e.get("erreur"):
            detail += f" — **INSTRUMENT ILLEGIBLE** : {e['erreur']}"
        elif e.get("non_comparable"):
            # Un refus de la publication ne condamne pas la reference de repli.
            libelle = ("publication ecartee, repli applique"
                       if e.get("reference") else "comparaison refusee")
            detail += f" — **{libelle}** : {e['non_comparable']}"
        elif e.get("note"):
            detail += f" — {e['note']}"
        lignes.append(detail)
    # La SERIE a instrument constant : elle porte la reponse a la question
    # que le verdict de sept jours ne peut plus poser — « le chantier
    # recule-t-il ? ». Elle est ce qui rend le controle positif de l'issue
    # VIF : il s'exerce sur des mesures reelles, groupees par l'instrument
    # qui les a produites, et non sur des constantes ecrites en dur.
    if any(e.get("serie") for e in entrees):
        lignes += ["", "**Serie a instrument constant** — chaque groupe est "
                  "l'ensemble des valeurs produites par le MEME instrument ; "
                  "a instrument constant, la valeur se compare.", "",
                  "| entree | instrument | points | tendance |",
                  "|---|---|---|---|"]
        for e in entrees:
            for groupe in e.get("serie") or []:
                points = " → ".join(
                    f"{_fmt(p['valeur'])} ({p['date'][:10]})"
                    for p in groupe["points"])
                lignes.append(
                    f"| `{e['cle']}` | `{groupe['instrument']}` | {points} "
                    f"| **{groupe['tendance']}** |")
    lignes += [
        "",
        ("Le progres se lit a la **valeur** de l'instrument, jamais au nombre "
        "de PRs qui citent l'issue."),
        "",
        ("L'**identite de l'instrument** est portee avec la valeur : deux "
        "valeurs ne sont comparables que si le meme instrument les a "
        "produites. Si la publication est incompatible, le registre "
        "cherche une reference de rebasage comparable. Il affiche "
        "`INSTRUMENT ILLEGIBLE` si aucune des deux ne convient."),
        "",
        ("La **serie a instrument constant** est publiee en regard : c'est la "
         "seule comparaison qui se defend quand l'instrument a change. "
         "Elle porte la tendance de chaque groupe — c'est la que se lit "
         "le controle positif de l'issue (le padding rend `RECULE` a "
         "instrument constant)."),
        "",
        ("L'**arbre mesure** est nomme avec la valeur : un instrument qui "
         "prend sa liste de fichiers dans une revision et lit leur contenu "
         "dans l'arbre local ne mesure l'arbre nomme que si le checkout EST "
         "sur cette revision. Sinon la mesure est refusee (`INSTRUMENT "
         "ILLEGIBLE`) — un melange de deux arbres ne porte pas de verdict."),
    ]
    return "\n".join(lignes) + "\n"


def _fmt(valeur) -> str:
    if valeur is None:
        return "—"
    if isinstance(valeur, float) and valeur.is_integer():
        return str(int(valeur))
    return str(valeur)


# ---------------------------------------------------------------------------
# La publication
# ---------------------------------------------------------------------------

def due_pour_publier(dernier: dict | None, entrees: list[dict], now: dt.datetime,
                      jours_fraicheur: float = 1.0) -> tuple[bool, str]:
    """Faut-il publier ?

    Le mandat dit « l'organe publie son commentaire a chaque cycle, et les
    verdicts `STAGNE` et `RECULE` sont servis ou dispatches nomment dans le
    cycle qui les lit ». Un registre qui ne se republie que tous les sept
    jours masquerait un `RECULE` pendant une semaine : le verdict serait
    lu dans un cycle qui ne l'a pas observe.

    D'ou la regle : on publie au plus une fois par jour et par issue, et
    des que la valeur a bouge. Ce qui rend la publication idempotente
    dans la journee (deux passages du meme cycle ne commentent pas deux
    fois) tout en gardant le verdict lisible le jour ou il apparait.
    """
    if not dernier:
        return True, "premiere publication"
    try:
        date = dt.datetime.fromisoformat(
            dernier.get("created_at") or "")
    except Exception:  # noqa: BLE001 - date illisible = on republie
        return True, "date du dernier commentaire illisible"
    age = (now - date).total_seconds() / 86400.0
    if age >= jours_fraicheur:
        return True, f"dernier commentaire vieux de {age:.2f} j"
    # La valeur a-t-elle bouge depuis le dernier commentaire ?
    for e in entrees:
        ligne = _valeur_du_commentaire(dernier.get("body") or "", e["cle"])
        if ligne is None:
            return True, f"valeur de `{e['cle']}` absente du dernier commentaire"
        if e.get("valeur") is not None and abs(ligne - e["valeur"]) > 1e-9:
            return True, f"valeur de `{e['cle']}` changee ({_fmt(ligne)} -> {_fmt(e['valeur'])})"
    return False, f"rien n'a bouge et le dernier commentaire a {age:.2f} j"


def _valeur_du_commentaire(body: str, cle: str) -> float | None:
    for ligne in body.splitlines():
        m = _LIGNE_TABLE.match(ligne)
        if not m or m.group("cle") != cle:
            continue
        cellules = [c.strip() for c in ligne.strip().strip("|").split("|")]
        if len(cellules) < 3:
            return None
        try:
            return float(cellules[2].replace(",", ".").split()[0])
        except Exception:  # noqa: BLE001
            return None
    return None


def publier(issue: int, corps: str, dry_run: bool = False) -> bool:
    """Poste le commentaire balise sur l'issue. Rend `True` si poste.

    Deux garde-fous de publication, tous deux issus d'incidents mesures :

      * **l'identite est epinglee** (`GH_TOKEN` sous le compte `jsboige`) :
        le trousseau `gh` de la machine est partage et le compte actif
        bascule ; une ecriture faite sous le mauvais compte n'est plus
        levable par le coordinateur. Si l'identite ne peut pas etre
        etablie (ni jeton resolvable, ni compte actif verifie), l'organe
        **refuse** de publier : il prefere un cycle sans publication a une
        publication sous une identite inconnue.
      * **le corps vient d'un fichier** (`--body-file`), jamais de `-f
        body=@fichier` : le prefixe `@` n'est expandu que par `-F`, et
        l'echec est SILENCIEUX (le corps atterrit litteral). Le fichier est
        un **temporaire** : un nom fixe laisse des debris quand `TEMP` est
        absent, et se fait ecraser par une execution concurrente.
    """
    if dry_run:
        return False
    token = _token_gh()
    env = dict(os.environ)
    if token:
        env["GH_TOKEN"] = token
    elif _compte_actif_gh() != COMPTE_EPINGLE:
        # L'identite n'est PAS etablie : le trousseau `gh` de la machine
        # est partage et le compte actif bascule. Publier sous une identite
        # non verifiee, c'est publier sous le mauvais compte -- et une
        # reserve levee par le mauvais compte n'est pas leveable par le
        # coordinateur. On refuse (fail-CLOSED) plutot que publier muet.
        print(f"IDENTITE NON EPINGLEE : ni jeton '{COMPTE_EPINGLE}' ni "
              f"compte actif '{COMPTE_EPINGLE}' -- publication refusee.",
              file=sys.stderr)
        return False
    # Le payload est un fichier TEMPORAIRE : un nom fixe dans `TEMP` laisse
    # des debris quand `TEMP` est absent (Linux), et se fait ecraser par
    # une execution concurrente (organe cron + relance manuelle) entre
    # l'ecriture et le POST.
    fd, chemin = tempfile.mkstemp(prefix="anti_entropy_", suffix=".md")
    payload = pathlib.Path(chemin)
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="") as fh:
            fh.write(corps)
        out = subprocess.run(["gh", "issue", "comment", str(issue), "--repo", REPO,
                              "--body-file", str(payload)],
                             capture_output=True, text=True, encoding="utf-8",
                             timeout=120, check=False, env=env)
    except Exception:  # noqa: BLE001 - l'ecriture du payload a echoue
        return False
    finally:
        try:
            payload.unlink(missing_ok=True)
        except Exception:  # noqa: BLE001, S110 - le fichier temporaire reste, sans consequence
            pass
    if out.returncode != 0:
        return False
    return _verifier_publication(issue, corps,
                                 _identifiant_commentaire(out.stdout))


def _identifiant_commentaire(sortie: str) -> int | None:
    """L'identifiant du commentaire publie, lu dans la sortie du POST.

    `gh issue comment` rend l'URL du commentaire qu'il vient de creer :
    `https://github.com/<repo>/issues/<n>#issuecomment-<id>`. Cet
    identifiant permet une relecture **exacte** du commentaire publie,
    sans parcourir le fil — donc sans dependre du nombre de commentaires
    de l'issue. `None` quand la sortie ne porte pas d'URL : la relecture
    retombe alors sur la lecture paginee du fil.
    """
    trouve = re.search(r"issuecomment-(\d+)", sortie or "")
    if not trouve:
        return None
    return int(trouve.group(1))


def _token_gh() -> str:
    """Le jeton `gh` du compte de la flotte, ou vide si introuvable."""
    try:
        raw = subprocess.run(["gh", "auth", "token", "--user", COMPTE_EPINGLE],
                             capture_output=True, text=True, encoding="utf-8",
                             timeout=60, check=False)
    except Exception:  # noqa: BLE001 - pas de jeton = on verifie l'identite autrement
        return ""
    if raw.returncode != 0:
        return ""
    return (raw.stdout or "").strip()


def _compte_actif_gh() -> str:
    """Le compte `gh` actif, ou vide si la lecture echoue.

    C'est le **repli** de l'identite : quand le jeton du compte de la
    flotte n'est pas resolvable, on verifie que le compte actif EST ce
    compte. Une identite non verifiable ne publie rien.
    """
    try:
        raw = subprocess.run(["gh", "api", "user", "--jq", ".login"],
                             capture_output=True, text=True, encoding="utf-8",
                             timeout=60, check=False)
    except Exception:  # noqa: BLE001 - identite illisible
        return ""
    if raw.returncode != 0:
        return ""
    return (raw.stdout or "").strip()


def _verifier_publication(issue: int, corps: str,
                          identifiant: int | None = None) -> bool:
    """Relire le corps PUBLIE et verifier deux predicats.

    1. **longueur** : un corps < 100 caracteres apres une publication depuis
       un fichier = le piege `-f body=@` a tire ;
    2. **structure** : le corps publie ne doit pas parser en objet JSON
       portant une cle `body` — c'est le payload JSON complet passe comme
       corps, et la garde de longueur est structurellement aveugle a ce cas.

    La relecture se fait **par identifiant de commentaire** quand on le
    sait : `gh issue comment` rend l'URL du commentaire publie, qui porte
    son `id`. Relire exactement CE commentaire dispense de parcourir le
    fil et rend la relecture insensible au volume de commentaires de
    l'issue.

    **Sans identifiant**, on retombe sur une lecture du fil, et cette
    lecture **pagine** : `.[-10:]` sans `--paginate` selectionne les dix
    derniers elements de la **premiere page** — sur une issue de plus de
    trente commentaires, notre publication recente n'y est pas, et une
    publication reelle est declaree en echec. On collecte donc toutes les
    pages avant de selectionner.

    Dans les deux cas, on cherche le commentaire **balise** et non « le
    dernier commentaire » : le fil est actif et plusieurs lanes y
    ecrivent, donc un commentaire tiers arrive entre le POST et la
    relecture. Lire `last` produirait un faux echec — et un cliquet
    avance sur une publication reelle mais non verifiee.
    """
    if identifiant is not None:
        return _verifier_par_identifiant(identifiant, corps)
    try:
        raw = subprocess.run(
            ["gh", "api", f"repos/{REPO}/issues/{issue}/comments",
             "--paginate", "--jq", ".[-10:] | map({body, created_at})"],
            capture_output=True, text=True, encoding="utf-8", timeout=120,
            check=False)
    except Exception:  # noqa: BLE001 - relecture impossible = publie quand meme
        print("RELECTURE IMPOSSIBLE : publication non verifiee", file=sys.stderr)
        return True
    if raw.returncode != 0:
        print("RELECTURE IMPOSSIBLE : publication non verifiee", file=sys.stderr)
        return True
    commentaires = _pages_json(raw.stdout)
    if not commentaires:
        print("RELECTURE ILLISIBLE : publication non verifiee", file=sys.stderr)
        return True
    marques = [c for c in commentaires
               if isinstance(c, dict) and MARQUEUR in (c.get("body") or "")]
    if not marques:
        return False
    publie = marques[-1].get("body") or ""
    return _corps_conforme(publie, corps)


def _verifier_par_identifiant(identifiant: int, corps: str) -> bool:
    """Relire le commentaire PUBLIE par son identifiant exact.

    C'est la voie sans pagination : on lit le commentaire que le POST a
    designe, pas « les derniers commentaires de l'issue ». Un fil de plus
    de trente commentaires, ou un commentaire tiers intercale entre le
    POST et la relecture, ne peuvent plus faire echouer une publication
    reelle.
    """
    try:
        raw = subprocess.run(
            ["gh", "api", f"repos/{REPO}/issues/comments/{identifiant}",
             "--jq", "{body, created_at}"],
            capture_output=True, text=True, encoding="utf-8", timeout=120,
            check=False)
    except Exception:  # noqa: BLE001 - relecture impossible = publie quand meme
        print("RELECTURE IMPOSSIBLE : publication non verifiee", file=sys.stderr)
        return True
    if raw.returncode != 0:
        print("RELECTURE IMPOSSIBLE : publication non verifiee", file=sys.stderr)
        return True
    commentaires = _pages_json(raw.stdout)
    if not commentaires:
        print("RELECTURE ILLISIBLE : publication non verifiee", file=sys.stderr)
        return True
    publie = commentaires[-1].get("body") or ""
    return _corps_conforme(publie, corps)


def _corps_conforme(publie: str, corps: str) -> bool:
    """Le corps publie est-il bien le notre, et conforme aux deux
    predicats de transport (longueur, structure JSON) ?"""
    if publie.strip() != corps.strip():
        return False
    if len(publie) < 100:
        return False
    try:
        parse = json.loads(publie)
    except Exception:
        parse = None
    if isinstance(parse, dict) and isinstance(parse.get("body"), str):
        return False
    return True


# ---------------------------------------------------------------------------
# L'etat (lu par le cliquet du budget de creation)
# ---------------------------------------------------------------------------

def ecrire_etat(etat: dict, chemin: str | None = None) -> pathlib.Path:
    p = pathlib.Path(chemin or os.environ.get(ENV_ETAT, "") or chemin_etat_defaut())
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(json.dumps(etat, ensure_ascii=False, indent=2) + "\n",
                 encoding="utf-8")
    return p


def _chemin_etat(chemin: str | None = None) -> pathlib.Path:
    """Le chemin de l'etat SANS l'ecrire.

    Un `--dry-run` qui ecrit l'etat a un effet de bord mesurable : l'etat
    est l'ENTREE du cliquet du budget de creation (#23174), et l'ecrire
    c'est activer ou desactiver la retenue, sans que le lecteur sache qu'il
    a agi. Le dry-run mesure et affiche ; il n'ecrit rien.
    """
    return pathlib.Path(chemin or os.environ.get(ENV_ETAT, "") or chemin_etat_defaut())


def lire_etat(chemin: str | None = None) -> dict:
    p = pathlib.Path(chemin or os.environ.get(ENV_ETAT, "") or chemin_etat_defaut())
    try:
        data = json.loads(p.read_text(encoding="utf-8"))
    except Exception:  # noqa: BLE001 - etat illisible = pas de cliquet
        return {}
    return data if isinstance(data, dict) else {}


# ---------------------------------------------------------------------------
# Le cycle
# ---------------------------------------------------------------------------

def _resoudre_revision(ref: str) -> tuple[str, str]:
    """Resout une ref en commit, ou explique pourquoi elle est illisible."""
    if not ref.strip():
        return "", "revision vide"
    code, sortie, detail = _run(("git", "rev-parse", "--verify",
                                 "--end-of-options", ref + "^{commit}"))
    sha = sortie.strip()
    if code or not re.fullmatch(r"(?:[0-9a-f]{40}|[0-9a-f]{64})", sha):
        return "", f"revision `{ref}` illisible : {detail.strip() or 'resolution impossible'}"
    return sha, ""


def mesurer_tout(registre: tuple[Entree, ...] = REGISTRE,
                 issue_filtre: int | None = None,
                 now: dt.datetime | None = None,
                 revision: str | None = None) -> list[dict]:
    """Mesure toutes les entrees, avec leur reference et leur verdict.

    `now` est l'instant de la mesure : il sert a choisir la reference
    (la publication dotee d'au moins sept jours). Le caller doit passer
    le MEME instant que celui qu'il affiche dans le commentaire — sinon
    la reference annoncee et la reference appliquee divergent.
    """
    reference = now or dt.datetime.now(dt.UTC)
    out = []
    for entree in registre:
        if issue_filtre and entree.issue != issue_filtre:
            continue
        if revision is not None and entree.cle != "padding-nommage":
            # Ne pas joindre a ce releve le catalogue courant de la meme issue.
            continue
        commande_locale = entree.commande
        revision_mesuree = ""
        erreur_revision = ""
        base = _ref_de_la_commande(commande_locale)
        if entree.cle == "padding-nommage" and base:
            ref_demandee = revision if revision is not None else base
            revision_mesuree, erreur_revision = _resoudre_revision(ref_demandee)
            if revision_mesuree:
                commande = list(commande_locale)
                commande[commande.index("--base") + 1] = revision_mesuree
                entree = dataclasses.replace(entree, commande=tuple(commande))
        if erreur_revision:
            valeur, erreur, note = None, erreur_revision, ""
        else:
            valeur, erreur, note = mesurer(entree, maintenant=reference)
        identite = identite_instrument(commande_locale)
        aligne, motif_alignement = arbre_aligne(entree.commande, entree.arbre)
        ref = lire_reference(entree.issue, entree.cle, now=reference)
        origine_reference = "publication" if ref is not None else ""
        non_comparable = ""
        if not aligne:
            # La mesure ne mesure pas l'arbre qu'elle nomme : elle est
            # refusee, reference comprise. Une valeur publiee dans ces
            # conditions decrirait un melange de deux arbres.
            non_comparable = f"mesure refusee : {motif_alignement}"
            ref = None
        elif ref is not None and not reference_comparable(entree.commande, identite, ref):
            # La reference vient d'une publication qui n'a pas ete mesuree
            # par l'instrument courant : la comparer fabriquerait un verdict
            # qui ne dit rien du depot. Elle est refusee, et le motif est
            # nomme -- un refus sans motif se lit comme une panne.
            non_comparable = (
                f"reference transverse refusee : la reference "
                f"{ref.valeur:g} (mesuree le {ref.mesure_le}) a ete "
                f"produite par `{ref.instrument or 'instrument d identite inconnue'}`, "
                f"l instrument courant est `{identite or 'instrument d identite inconnue'}`")
            ref = None
        if ref is None and aligne and entree.reference is not None:
            if reference_comparable(entree.commande, identite, entree.reference):
                ref = entree.reference
                origine_reference = "rebase"
            elif not non_comparable:
                non_comparable = (
                    f"reference de repli incompatible : la reference "
                    f"{entree.reference.valeur:g} (mesuree le "
                    f"{entree.reference.mesure_le}) a ete produite par "
                    f"`{entree.reference.instrument or 'instrument d identite inconnue'}`, "
                    f"l instrument courant est `{identite or 'instrument d identite inconnue'}`")
        # La FENETRE de comparaison est un element de la mesure : pendant
        # la fenetre de rebasage, la reference n'est pas une publication de
        # sept jours, et le verdict porte sur un autre intervalle. Un
        # lecteur qui ne le voit pas lit « STAGNE » comme « le chantier
        # n'a pas bouge depuis sept jours » -- c'est exactement le faux
        # « AVANCE » qu'on a corrige. Le marqueur est donc porte par la
        # mesure, la publication et l'etat ecrit.
        fenetre = ""
        comparaison_suspendue = False
        if ref is not None:
            if origine_reference == "rebase":
                seuil = (dt.date.fromisoformat(ref.mesure_le)
                         + dt.timedelta(days=7)).isoformat()
                comparaison_suspendue = True
                fenetre = (f"comparaison de 7 j SUSPENDUE faute de publication "
                           f"compatible assez ancienne. Reference de rebasage "
                           f"du {ref.mesure_le}, seuil de sept jours le {seuil}.")
            else:
                fenetre = (f"comparaison de 7 j active (reference publiee "
                           f"le {ref.mesure_le})")
        # La SERIE a instrument constant : les points anterieurs declares
        # (avec leur source), les publications, et la mesure du jour. Elle
        # repond a la question que le verdict de sept jours ne peut plus
        # poser — « le chantier recule-t-il ? » — et elle est ce qui rend
        # le controle positif de l'issue VIF : il s'exerce sur des
        # mesures reelles, groupees par l'instrument qui les a produites.
        points_serie = [(h.mesure_le, h.valeur, h.source, h.instrument)
                        for h in entree.historique]
        if entree.reference is not None:
            points_serie.append((entree.reference.mesure_le,
                                 entree.reference.valeur,
                                 f"reference portee par l'entree "
                                 f"({entree.reference.source})",
                                 entree.reference.instrument))
        points_serie.extend(points_publies(entree.issue, entree.cle))
        if valeur is not None and aligne and not erreur:
            # Seule une mesure ACCEPTEE entre dans la serie : une mesure
            # refusee (arbre divergent, instrument muet) ne decrit rien et
            # ne se compare a rien.
            points_serie.append((reference.date().isoformat(), valeur,
                                 "mesure du jour", identite))
        serie = serie_par_instrument(entree.commande, entree.sens,
                                     points_serie)
        if valeur is None:
            verdict_final = "INSTRUMENT ILLEGIBLE"
        elif ref is None:
            verdict_final = ("INSTRUMENT ILLEGIBLE" if non_comparable
                             else "PREMIERE MESURE")
        else:
            verdict_final = verdict(valeur, ref.valeur, entree.sens)
        out.append({
            "cle": entree.cle,
            "issue": entree.issue,
            "titre": entree.titre,
            "commande": list(entree.commande),
            **({"revision": revision_mesuree} if revision_mesuree else {}),
            "sens": entree.sens,
            "cible": entree.cible,
            "valeur": valeur,
            "erreur": erreur,
            "note_mesure": note,
            "instrument": identite,
            "alignement": motif_alignement,
            "non_comparable": non_comparable,
            "fenetre": fenetre,
            "comparaison_suspendue": comparaison_suspendue,
            "reference": ({"valeur": ref.valeur,
                           "mesure_le": ref.mesure_le,
                           "source": ref.source,
                           "instrument": ref.instrument}
                          if ref else None),
            "serie": serie,
            "verdict": verdict_final,
        })
    return out


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Registre anti-entropie")
    ap.add_argument("--dry-run", action="store_true",
                    help="mesurer et afficher sans publier ni ecrire l'etat")
    ap.add_argument("--issue", type=int, default=None,
                    help="ne mesurer que cette issue")
    ap.add_argument("--json", default=None, help="ecrire le rapport JSON ici")
    ap.add_argument("--etat", default=None, help="chemin du fichier d'etat")
    ap.add_argument("--revision", help="revision a mesurer pour padding-nommage (dry-run #5081)")
    args = ap.parse_args(argv)
    if args.revision is not None and (not args.dry_run or args.issue != 5081):
        ap.error("--revision exige --dry-run --issue 5081")

    now = dt.datetime.now(dt.UTC)
    mesure_le = now.strftime("%Y-%m-%dT%H:%M:%SZ")
    entrees = mesurer_tout(issue_filtre=args.issue, now=now, revision=args.revision)

    par_issue: dict[int, list[dict]] = {}
    for e in entrees:
        par_issue.setdefault(e["issue"], []).append(e)

    publies = []
    echecs = []
    for issue, lot in sorted(par_issue.items()):
        dernier = dernier_commentaire_issue(issue)
        due, motif = due_pour_publier(dernier, lot, now)
        corps = commentaire_du_jour(lot, mesure_le)
        poste = False
        echec = False
        if due:
            poste = publier(issue, corps, dry_run=args.dry_run)
            # Un echec de publication n'est pas « rien a publier » : la
            # chaine des references se lit dans les commentaires publies,
            # et une publication qui echoue en silence fait perdre la
            # fenetre de sept jours SANS que personne ne le voie.
            echec = not poste and not args.dry_run
            if echec:
                echecs.append(issue)
        publies.append({"issue": issue, "poste": poste, "echec": echec,
                        "motif": motif})

    etat = {
        "mesure_le": mesure_le,
        "entrees": {e["cle"]: {"issue": e["issue"], "valeur": e["valeur"],
                               "verdict": e["verdict"],
                               "instrument": e.get("instrument"),
                               "erreur": e["erreur"],
                               # La fenetre de comparaison, avec son motif :
                               # un lecteur de l'etat doit voir si la
                               # comparaison de sept jours est ACTIVE ou
                               # SUSPENDUE (fenetre de rebasage). Sans ce
                               # marqueur, « aucune retention » se lit
                               # comme « le chantier s'est ameneliore ».
                               "fenetre": e.get("fenetre"),
                               "comparaison_suspendue": e.get(
                                   "comparaison_suspendue", False),
                               "reference": e.get("reference")}
                    for e in entrees},
    }
    chemin = ecrire_etat(etat, args.etat) if not args.dry_run else _chemin_etat(args.etat)

    for e in entrees:
        print(f"{e['cle']:<22} #{e['issue']:<6} valeur="
              f"{_fmt(e.get('valeur')):>6}  reference="
              f"{_fmt((e.get('reference') or {}).get('valeur')):>6}  "
              f"verdict={e['verdict']}"
              + (f"  revision={e['revision']}" if e.get("revision") else "")
              + (f"  ERREUR: {e['erreur']}" if e.get("erreur") else ""))
    for p in publies:
        if p["poste"]:
            etat_publication = "commentaire publie"
        elif p.get("echec"):
            etat_publication = f"ECHEC de publication — {p['motif']}"
        elif args.dry_run:
            etat_publication = "publie (dry-run)"
        else:
            etat_publication = f"pas de publication — {p['motif']}"
        print(f"issue #{p['issue']} : {etat_publication}")
    print(f"etat ecrit : {chemin}" if not args.dry_run
          else f"etat NON ecrit (dry-run) : {chemin}")

    if args.json:
        pathlib.Path(args.json).write_text(
            json.dumps({"mesure_le": mesure_le, "entrees": entrees,
                        "publications": publies}, ensure_ascii=False,
                       indent=2, default=str) + "\n", encoding="utf-8")
    # Un echec de publication est un ECHEC du cycle : la reference se lit
    # dans les commentaires publies, et une publication qui echoue en
    # silence fait perdre la fenetre de sept jours sans que personne ne le
    # voie. L'etat reste ecrit (le verdict est mesure, independamment de
    # la publication) — mais le code de sortie le dit.
    if echecs:
        print(f"ECHEC de publication sur {len(echecs)} issue(s) : "
              f"{', '.join('#' + str(i) for i in echecs)}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
