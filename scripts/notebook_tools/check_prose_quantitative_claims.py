"""Refuse les compteurs quantitatifs ecrits a la main dans la prose.

Mandat user 2026-08-04 : « les donnees quantitatives doivent etre tenues par le
CI, pas dans la prose manuelle ». Registre : issue #9377 (compteurs d'artefacts
du depot) ET issue #9434 (mesures non reproductibles : machine/env/stochastique).

Le catalogue genere (`COURSE_CATALOG.generated.*` + marqueurs `CATALOG-STATUS`)
a ete mis en place parce que les agents ouvraient des PR sans fin pour
resynchroniser des decomptes de notebooks. Le genre n'a pas disparu : il a
migre vers la prose, ou aucun generateur ne l'atteint. 11 PR de resynchro
mergees en 3 semaines au 2026-08-04, dont une (#9153) dont le titre avoue
« re-drift post #6914 ».

Le tri est celui de l'issue : **calcule = legitime, prose = interdit**.

  - Une cellule *code* qui compte et affiche est la bonne facon de porter un
    chiffre : il se recalcule a chaque execution. On ne la regarde pas --
    ni ses sorties, ni son code source (docstrings et commentaires compris :
    « forward 1 ligne » decrit un appel, « negligeables sur 1 ligne » une
    empreinte memoire ; aucun des deux n'est une mesure figee, #22564 D3).
  - Une cellule *markdown* qui affirme « (140 lignes) » fige une mesure que
    rien ne remesure. Elle derive des qu'un tiers touche au fichier cite --
    y compris pour une raison sans rapport (sur game_theory_lean, 4 des 6
    commits de juillet sont des flips de docstrings FR/EN, qui changent le
    nombre de lignes sans toucher une ligne de mathematiques).

Ce qui reste autorise : les predicats (`0 sorry` dit que la preuve est
complete), et tout nombre qui n'est pas une mesure d'artefact du depot.

Angle mort connu -- mesure VIVANTE vs mesure FIGEE
--------------------------------------------------
Le scanner voit la forme (« N lignes »), pas le temps du recit. Il flague donc
aussi les chiffres qui datent d'un incident **clos**, ou le nombre decrit un
fait passe et ne peut plus deriver : personne n'ouvrira de PR pour
resynchroniser une mesure d'evenement. Exemple rencontre a la mise en service
(`variation-protocol-detail.md`) : « ~98 lignes redigees trois fois » chiffre
le doublon #8961/#8983/#8996 du 2026-07-31 -- c'est la PIECE qui fonde le
verdict, pas un compteur a tenir.

La ligne de partage : un decompte d'**artefact vivant** derive et revient au
CI ; un decompte **fige dans un recit au passe** est une preuve, et se garde.
D'ou le mode advisory par defaut -- l'arbitrage est humain. Ne PAS « corriger »
un chiffre d'incident au motif que le guard l'a signale : ce serait supprimer
la preuve pour faire taire l'organe.

Taxonomie #9434 -- quatre classes de mesures non reproductibles
---------------------------------------------------------------
Le scanner couvre desormais, en plus du compteur d'artefacts #9377, les quatre
classes de l'EPIC #9434 (mesures que la prose ne devrait pas figer parce qu'elles
ne se recalculent pas a l'execution) :

  - ``artifact``   (defaut, #9377) : nombre colle a un artefact du depot
                    (« 140 lignes », « 224 notebooks »). Derive a chaque commit.
  - ``machine``    (#9434) : duree absolue machine-dependante (« 24-127 ms »,
                    « ~530 ms », « 1.9 s »). Derive avec la charge machine.
  - ``env``        (#9434) : version de librairie / ecosystem / interprete
                    figee en prose (« NumPy 2.4.2 », « Python 3.13.3 », ligne
                    de tableau « | numpy | 2.2.6 | »). Derive quand
                    l'environnement monte de version -- doit etre tenu par le
                    fichier d'environnement (toolchain, requirements), pas la prose.
  - ``stochastic`` (#9434) : valeur a flotant non reproductible (« fitness 41.71 »)
                    quand le carnet ne seme pas (pas de seed amont). Derive a
                    chaque execution.
  - ``structural`` (#9434) : ordre de grandeur d'un speedup determine par la
                    taille du probleme (« 2.78e24x », « 4x »). **LEGITIME en
                    prose** : deterministe, ne derive pas. Explicitement EXCLU
                    du signalement -- il faut le demander explicitement
                    (``--class structural``) pour le voir inventorier, et il
                    ne fait jamais echouer.

Exemption ligne-complet (arbitrage jsboige 14:05:37Z sur #9434) : un
« (Durée|Duree) (estimée|estimee) : X minutes » dans une cellule markdown
reflete l'effort demande a l'etudiant (pacing pedagogique), pas une mesure
machine. Le mot-cle bascule la ligne entiere en TN pour la classe ``machine``
(cf STUDENT_PACING_RE). Les autres classes (artifact/env/stochastic) restent
actives : un « ~50 minutes » colle a un autre artefact reste flague. Les
vraies wall-clock measures (sans le mot-cle pacing) restent capturees.

La classe par defaut reste ``artifact`` : le contrat CI
(``prose-counts-guard.yml`` appelle ``--diff`` sans ``--class``) est preserve
exact. Les classes #9434 s'auditent en opt-in, pour poser le before/after d'un
drainage par classe.

Certaines occurrences sont des faux positifs de SENS, pas des mesures d'etat :
« 36 cellules vivantes » d'un canon du Jeu de la Vie compte des cellules de
l'automate, et « 248 818 lignes » d'un depot externe pine mesure un run, pas un
compteur du depot. Les supprimer n'aurait pas de sens, et les laisser flaguer
fait re-trancher le meme arbitrage a chaque tranche. Elles sont couvertes par
une allowlist ``(fichier, motif)`` -- ``ARTIFACT_EXEMPTIONS`` -- ou chaque
entree porte son motif ECRIT, et dont le motif ne couvre que son propre span
sur la ligne. Une entree qui ne couvre plus rien est signalee
``[ALLOWLIST-PERIMEE]`` en ``--all`` : une exemption se perime en silence si
rien ne la relit (#23111).

Usage
-----
    # CI sur une PR : ne juge que les lignes AJOUTEES (classe artifact, defaut)
    python check_prose_quantitative_claims.py --diff origin/main...HEAD

    # Inventaire du stock #9377 restant
    python check_prose_quantitative_claims.py --all

    # Inventaire d'une classe #9434 (drainage)
    python check_prose_quantitative_claims.py --all --class machine
    python check_prose_quantitative_claims.py --all --class env
    python check_prose_quantitative_claims.py --all --class stochastic
    python check_prose_quantitative_claims.py --all --class structural  # legitime, rc=0

    # Toutes les classes flaggables (artifact + machine + env + stochastic)
    python check_prose_quantitative_claims.py --all --class all

    # Bloquant -- contrat CI actif depuis #17636 (seules les lignes AJOUTEES
    # sont jugees : le stock #9377 ne fait echouer aucune PR)
    python check_prose_quantitative_claims.py --diff origin/main...HEAD --strict
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path
from typing import NamedTuple

# ----------------------------------------------------------------------------
# Tranche T7 (#26364) : la COUCHE DE CONSTAT sort dans un module PUR voisin
# ----------------------------------------------------------------------------
# `prose_claims_findings` est le module du CONSTAT : il reçoit du texte (ou des
# structures déjà lues) et rend des constats -- les compteurs d'une ligne de
# prose, la carte des lignes non-prose d'un carnet, les lignes ajoutees d'un
# diff. L'organe garde ce qui lui appartient : le disque, `git`, l'horloge. Il
# ne fait plus que MESURER puis TOURNER le constat.
#
# Le module vit dans LE MEME dossier que l'organe : il est donc trouvable par
# le meme `sys.path` que l'organe lui-même. Le repli ne sert qu'aux
# consommateurs qui importent l'organe par un chemin (importlib) sans avoir
# ajoute ce dossier au `sys.path`.
try:
    import prose_claims_findings as pcf
except ImportError:  # pragma: no cover - même shim que check_twin_parity.py
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    import prose_claims_findings as pcf

# Le VOCABULAIRE du constat (les motifs, les marqueurs) est RELU depuis le
# module, jamais recopie : une seule definition, deux consommateurs. Les noms
# restent accessibles dans l'espace de noms de l'organe -- d'autres scripts du
# depot (`check_machine_dep_timing.py`) et des tests les importent d'ici.
ARTIFACT_NOUNS = pcf.ARTIFACT_NOUNS
COUNT_RE = pcf.COUNT_RE
DOMAIN_GRID_CELLS_RE = pcf.DOMAIN_GRID_CELLS_RE
DOMAIN_GRID_CELLS_REVERSED_RE = pcf.DOMAIN_GRID_CELLS_REVERSED_RE
DOMAIN_COVERAGE_FACTOR_RE = pcf.DOMAIN_COVERAGE_FACTOR_RE
DOMAIN_COVERAGE_MATRIX_DIMENSION_RE = pcf.DOMAIN_COVERAGE_MATRIX_DIMENSION_RE
DOMAIN_COVERAGE_PAIR_RE = pcf.DOMAIN_COVERAGE_PAIR_RE
DOMAIN_GRID_ENUMERATION_RE = pcf.DOMAIN_GRID_ENUMERATION_RE


def _is_domain_model_quantity(line: str, count: re.Match[str]) -> bool:
    """Dit si cette occurrence décrit explicitement un modèle mathématique.

    Le JUGEMENT lui-même vit dans le module pur `prose_claims_findings` ; ce
    nom reste exposé ici parce que les consommateurs de l'organe lisent
    l'organe, pas le module.
    """
    return pcf.is_domain_model_quantity(line, count)

# ----------------------------------------------------------------------------
# Allowlist MOTIVEE de la classe « artifact » (#23111)
# ----------------------------------------------------------------------------
# Un compte peut etre un faux positif de SENS et non une mesure d'etat : « 36
# cellules vivantes » d'un canon du Jeu de la Vie compte les cellules de
# l'automate, pas celles d'un carnet ; « 248 818 lignes » d'un depot externe
# pine mesure un run, il ne derive pas avec CE depot. Supprimer le nombre
# n'aurait alors aucun sens -- il faudrait reecrire le propos -- et le laisser
# flaguer fait re-trancher le meme arbitrage a chaque tranche.
#
# Trois proprietes rendent l'exemption auditable plutot que commode :
#
# 1. Elle est un TRIO (chemin exact, motif de ligne, raison ECRITE). Pas de
#    glob : une exemption large se perime en silence.
# 2. Le motif ne couvre que les compteurs dont le span tombe DANS un de ses
#    matches. Un « 87 cellules » sur la meme ligne reste flague, et un compte
#    de cellules de carnet ajoute ailleurs dans le meme fichier aussi.
# 3. Le motif est ETROIT : il nomme le contexte, pas seulement le nombre. S'il
#    cesse de matcher apres une reecriture, l'occurrence est re-signalee et un
#    humain re-tranche -- le sens contraire (motif large qui avale en silence
#    un vrai compteur ajoute plus tard) est le seul vrai danger.
#
# L'allowlist est relue a chaque ``--all`` : ce qu'elle couvre est restitue,
# et une entree qui ne couvre plus rien est nommee PERIMEE.


class ArtifactExemption(NamedTuple):
    """Une exemption motivee de la classe ``artifact``."""

    path: str                  # chemin relatif POSIX exact, jamais un glob
    motif: re.Pattern[str]     # motif de LIGNE ; couvre les compteurs dans son span
    raison: str                # pourquoi ce nombre n'est pas un etat du depot


ARTIFACT_EXEMPTIONS: tuple[ArtifactExemption, ...] = (
    ArtifactExemption(
        path="translations/README.md",
        motif=re.compile(r"24 470 cellules au 2026-08-06"),
        raison=(
            "Mesure HISTORIQUE datee, conservée par arbitrage #17636 volet 2 "
            "(option a, coord 19/11) : total d'epoque produit par l'audit c.1252 "
            "au 2026-08-06, pas un etat courant -- les comptes courants vivent "
            "dans les CSV, la prose y renvoie. Le motif est etroit (nombre ET "
            "date) : une reecriture re-signale l'occurrence."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/conway_lean/README.en.md",
        motif=re.compile(r"Pulsar \(48 cells\)"),
        raison=(
            "Sibling anglais du README precedent : meme Pulsar, memes cellules de "
            "l'automate. Une paire FR/EN se traite ensemble, sinon le drainage "
            "rouvre le meme arbitrage sur l'autre langue."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/SymbolicAI/Lean/README.md",
        motif=re.compile(r"248 818 lignes compil"),
        raison=(
            "Mesure d'un run de reproduction sur le depot externe pine "
            "plby/HopfProblem : ce ne sont pas les lignes de CE depot, et le "
            "nombre decrit le resultat du run (248 818 lignes compilees en "
            "1154 s), pas un etat de CoursIA qui derive a chaque ajout."
        ),
    ),
    # Cryptography-05 (#32504, PR #32556) : la citation de l'audit de l'issue
    # nº 2 du depot externe kzoacn/math porte le compte de modules que le
    # critere 5 demande. Mesure d'un depot externe fige (revision 90fe9f2b),
    # non recomptee par le carnet -- meme classe que HopfProblem ci-dessus.
    ArtifactExemption(
        path="MyIA.AI.Notebooks/SciencesCalcul/Informatique/Cryptography/Cryptography-05-Logarithme-Discret-Courbes-Elliptiques-CSharp.ipynb",
        motif=re.compile(r"Kernel declaration audit passed for 522 modules"),
        raison=(
            "Citation verbatim de l'audit rapporte par l'auteur de l'issue nº 2 du "
            "depot externe kzoacn/math (reconstruction independante, revision "
            "90fe9f2b) : le chiffre est celui que le tiers publie sur ce depot "
            "externe, le carnet ne le recompte pas et il ne derive pas avec "
            "CoursIA ; le critere 5 de #32504 demande ce nombre. Motif etroit "
            "(la ligne d'audit quotee) : toute reecriture re-signale l'occurrence."
        ),
    ),
    # Mesures de la page DarkSnail (EPIC #21310, PR #23302) : toutes decrivent
    # le depot externe sneed-and-feed/projectdarksnail tel que fige a la tete
    # 043c9d26 du 2026-10-29 (blobs cites dans la page de mesure). Ces nombres
    # ne derivent pas avec CoursIA -- upstream peut bouger, la tete mesuree
    # reste celle de son blob. Meme classe que l'entree HopfProblem ci-dessus.
    ArtifactExemption(
        path="docs/lean/darksnail/concern-2026-10-29-build-verification.md",
        motif=re.compile(
            r"Taille d'`OcclusionTriad\.lean` \| 510 lignes \(blob `72b0b676`\) \| \*\*999 lignes\*\*"
        ),
        raison=(
            "Tailles du fichier OcclusionTriad.lean du depot externe "
            "projectdarksnail aux deux tetes mesurees (18/10 et 29/10), blobs "
            "cites sur la ligne : la derive constatee EST le propos de la page."
        ),
    ),
    ArtifactExemption(
        path="docs/lean/darksnail/concern-2026-10-29-build-verification.md",
        motif=re.compile(
            r"BlockBridge\.lean` \| inexistant \| \*\*nouveau, 289 lignes\*\*"
        ),
        raison=(
            "Taille du nouveau fichier BlockBridge.lean du depot externe "
            "projectdarksnail a la tete 043c9d26 : pas une ligne de CE depot."
        ),
    ),
    ArtifactExemption(
        path="docs/lean/darksnail/concern-2026-10-29-build-verification.md",
        motif=re.compile(
            r"lake exe cache get` \(rc=0, 8 690 fichiers déjà en cache\)"
        ),
        raison=(
            "Compte du cache Mathlib local au moment du run de build (WSL, "
            "environnement jete) : resultat d'un run, pas un etat du depot."
        ),
    ),
    ArtifactExemption(
        path="docs/lean/darksnail/concern-2026-10-29-build-verification.md",
        motif=re.compile(r"41 357 lignes Python au même commit"),
        raison=(
            "Inventaire structurel du code Python du depot externe "
            "projectdarksnail au commit fige 043c9d26 : mesure de clone "
            "externe, ne derive pas avec CoursIA."
        ),
    ),
    ArtifactExemption(
        path="docs/lean/darksnail/concern-2026-10-29-build-verification.md",
        motif=re.compile(r"5 fichiers de tests \(`test_darksnail\.py`"),
        raison=(
            "Denombrement des fichiers de tests du depot externe "
            "projectdarksnail (noms cites sur la ligne) au commit fige : "
            "mesure de clone externe."
        ),
    ),
    ArtifactExemption(
        path="docs/lean/darksnail/concern-2026-10-29-build-verification.md",
        motif=re.compile(r"OcclusionTriad\.lean` \| 999 lignes, blob"),
        raison=(
            "Table de provenance : taille du fichier amont au blob SHA cite "
            "sur la meme ligne -- le blob fige le nombre, pas le depot."
        ),
    ),
    ArtifactExemption(
        path="docs/lean/darksnail/concern-2026-10-29-build-verification.md",
        motif=re.compile(r"BlockBridge\.lean` \| 289 lignes, blob"),
        raison=(
            "Table de provenance : taille du fichier amont au blob SHA cite "
            "sur la meme ligne -- le blob fige le nombre, pas le depot."
        ),
    ),
    ArtifactExemption(
        path="docs/lean/README.md",
        motif=re.compile(r"inventaire Python \(41 357 lignes\)"),
        raison=(
            "Index README de la page de mesure DarkSnail : meme inventaire du "
            "clone externe fige a 043c9d26 (exemption detaillee ci-dessus), "
            "resume en une ligne d'index."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/conway_lean/scripts/README.md",
        motif=re.compile(r"la v1 du gun, 36 cellules fausses"),
        raison=(
            "« 36 cellules » = population d'une transcription FABRIQUEE du canon "
            "de Gosper, citee comme temoin d'echec du self-check d'identite. Le "
            "nombre appartient au recit de l'incident (la v1 fausse), pas a un "
            "etat du depot : il ne derive pas avec CoursIA, il ne doit pas etre "
            "mis a jour."
        ),
    ),
    # GOL-02-Golly-Python (tranche JeuDeLaVie, #29533) : tous les compteurs
    # « N cellules » ci-dessous sont des cellules de l'AUTOMATE (Jeu de la Vie),
    # pas des cellules de carnet. Le carnet parait en lignes ajoutees dans le
    # diff de la tranche (similitude sous le seuil de git apres re-execution),
    # ce qui expose sa prose deja presente sur main. Meme arbitrage que les
    # exemptions conway_lean/README.md ci-dessus : faux positif de SENS, le
    # nombre decrit le motif ou le comportement de l'automate.
    ArtifactExemption(
        path="MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/GOL-02-Golly-Python.ipynb",
        motif=re.compile(r"planeur 3x3 \(5 cellules\)"),
        raison=(
            "« 5 cellules » = les cinq cellules vivantes d'un planeur du Jeu de "
            "la Vie ; propriete du motif, pas une mesure d'artefact du depot."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/GOL-02-Golly-Python.ipynb",
        motif=re.compile(r"population constante de 3 cellules"),
        raison=(
            "« 3 cellules » = population du blinker (periode 2) dans le Jeu de "
            "la Vie ; propriete du motif, pas une mesure d'artefact du depot."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/GOL-02-Golly-Python.ipynb",
        motif=re.compile(r"chaque planeur emis ajoute 5 cellules"),
        raison=(
            "« 5 cellules » = population ajoutee par un planeur emis, mesuree "
            "par la cellule de code voisine ; cellules de l'automate, pas du carnet."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/GOL-02-Golly-Python.ipynb",
        motif=re.compile(r"~850 000 cellules\. C'est strictement"),
        raison=(
            "« ~850 000 cellules » = taille de la machine de Turing Gemini dans "
            "le Jeu de la Vie ; propriete du motif de reference, pas un etat du depot."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/GOL-02-Golly-Python.ipynb",
        motif=re.compile(r"~850 000 cellules vivantes"),
        raison=(
            "« ~850 000 cellules vivantes » = population de Gemini, l'automate "
            "du Jeu de la Vie decrit par le paragraphe ; cellules de l'automate."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/GOL-02-Golly-Python.ipynb",
        motif=re.compile(r"\*\*Gemini\*\* \(~850 000 cellules"),
        raison=(
            "« ~850 000 cellules » = population de la machine de Turing Gemini "
            "dans le Jeu de la Vie ; propriete du motif, pas un etat du depot."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/GOL-02-Golly-Python.ipynb",
        motif=re.compile(r"Catacryst \(~10\^8 cellules\)"),
        raison=(
            "« ~10^8 cellules » = ordre de grandeur de la population de "
            "Catacryst dans le tableau du Jeu de la Vie ; cellules de l'automate."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/GOL-02-Golly-Python.ipynb",
        motif=re.compile(r"OTCA Metapixel \(64 691 cellules\)"),
        raison=(
            "« 64 691 cellules » = population initiale de l'OTCA Metapixel dans "
            "le tableau des piliers ; propriete du motif du Jeu de la Vie."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/GOL-02-Golly-Python.ipynb",
        motif=re.compile(r"Machine de Turing \(36 549 cellules\)"),
        raison=(
            "« 36 549 cellules » = population initiale de la machine de Turing "
            "du Jeu de la Vie dans le tableau des piliers ; cellules de l'automate."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/GOL-02-Golly-Python.ipynb",
        motif=re.compile(r"ecart de \+6 cellules"),
        raison=(
            "« +6 cellules » = ecart de population d'un cycle OTCA Metapixel "
            "dans le Jeu de la Vie ; les debris transitoires de l'automate."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/GOL-02-Golly-Python.ipynb",
        motif=re.compile(r"L'ecart de 6 cellules"),
        raison=(
            "« 6 cellules » = les debris transitoires du meme cycle OTCA "
            "Metapixel dans le Jeu de la Vie ; cellules de l'automate."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/GOL-02-Golly-Python.ipynb",
        motif=re.compile(r"diminue de ~263 cellules"),
        raison=(
            "« ~263 cellules » = variation de population observee dans le Jeu "
            "de la Vie quand la machine de Turing consomme des signaux."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/GOL-02-Golly-Python.ipynb",
        motif=re.compile(r"\(1 cellule / generation\)"),
        raison=(
            "« 1 cellule / generation » = definition de la vitesse c de la "
            "lumiere cellulaire du Jeu de la Vie ; unite du modele, pas du depot."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/GOL-02-Golly-Python.ipynb",
        motif=re.compile(r"1 cellule toutes les 4 generations"),
        raison=(
            "« 1 cellule toutes les 4 generations » = vitesse diagonale d'un "
            "planeur du Jeu de la Vie (c/4) ; propriete du modele."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/GOL-02-Golly-Python.ipynb",
        motif=re.compile(r"planeur \(5 cellules\) toutes les 30 generations"),
        raison=(
            "« 5 cellules » = population d'un planeur emis par le canon de "
            "Gosper, dans l'indice en bloc de code ; cellules de l'automate."
        ),
    ),
    # Journaux de session du guide enricher (PR #25008) : les compteurs « N
    # cells / N notebooks » de la section « Successful Enrichment Sessions »
    # datent chaque evenement (2026-02 a 2026-06) et l'en-tete du fichier les
    # declare « conserves comme provenance historique ». Denombrements FIGES
    # d'un recit au passe (doctrine du header de cet organe : « un decompte
    # fige dans un recit au passe est une preuve, et se garde »). Ils
    # apparaissent en lignes ajoutees uniquement par la renormalisation EOL
    # du renommage T4 (#25008) -- leur valeur ne derive pas avec le depot.
    ArtifactExemption(
        path="docs/reference/notebook-enricher-guide.md",
        motif=re.compile(
            r"QC-Py-24-Autoencoders-Anomaly(?:-Python)? \(11 cells added"
        ),
        raison=(
            "Journal de session du 2026-02-15 : decompte figure des cellules "
            "ajoutees ce jour-la a QC-Py-24. Provenance historique declaree "
            "en en-tete du fichier, pas un compteur d'etat du depot."
        ),
    ),
    ArtifactExemption(
        path="docs/reference/notebook-enricher-guide.md",
        motif=re.compile(r"insertion strategy flawless \(11 cells, no errors\)"),
        raison=(
            "Journal de session (2026-02-15, QC-Py-24 et QC-Py-23) : le "
            "« no errors » chiffre le bilan d'une session passee, identique "
            "au decompte de son en-tete date. Recit au passe."
        ),
    ),
    ArtifactExemption(
        path="docs/reference/notebook-enricher-guide.md",
        motif=re.compile(r"QC-Py-23-Attention-Transformers \(11 cells added"),
        raison=(
            "Journal de session du 2026-02-15 : decompte figure des cellules "
            "ajoutees ce jour-la a QC-Py-23. Provenance historique, meme "
            "classe que l'entree QC-Py-24 ci-dessus."
        ),
    ),
    # Audit date du 2026-08-13 (#10678) : l'en-tete de section compte les
    # constats releves dans ce carnet ce jour-la. La ligne reapparait en ajout
    # par le seul renommage canonique de la serie QC Python (#31813), qui
    # reecrit le chemin du carnet ; le nombre ne derive pas avec le depot.
    ArtifactExemption(
        path="docs/transients/2026-08-13-10678-interp-positioning-audit.md",
        motif=re.compile(
            r"QC-Py-08-Multi-Asset-Strategies(?:-Python)?\.ipynb` \(1 cellules\)"
        ),
        raison=(
            "Audit date du 2026-08-13 : nombre de constats releves dans ce "
            "carnet ce jour-la. Recit au passe, pas un compteur d'etat du depot."
        ),
    ),
    # Meme audit date : l'en-tete de section du carnet TorchLean compte les
    # constats releves ce jour-la. La ligne reapparait en ajout par le seul
    # renommage canonique de la serie Lean (#16231), qui reecrit le chemin du
    # carnet ; le nombre ne derive pas avec le depot.
    ArtifactExemption(
        path="docs/transients/2026-08-13-10678-interp-positioning-audit.md",
        motif=re.compile(
            r"Lean-11-TorchLean(?:-Lean)?\.ipynb` \(2 cellules\)"
        ),
        raison=(
            "Audit date du 2026-08-13 : nombre de constats releves dans ce "
            "carnet ce jour-la. Recit au passe, pas un compteur d'etat du depot."
        ),
    ),

    # Audit date du 2026-08-13 (#10678) : meme mecanisme que l'entree QC-Py-08
    # ci-dessus. Le renommage canonique Search/Part1-Foundations (#32015, #31808)
    # reecrit le chemin de ces deux carnets ; la ligne reapparait en ajout, le
    # nombre ne derive pas avec le depot.
    ArtifactExemption(
        path="docs/transients/2026-08-13-10678-interp-positioning-audit.md",
        motif=re.compile(
            r"Search-(?:03-Informed|10-SymbolicAutomata)(?:-Python)?\.ipynb` \(1 cellules\)"
        ),
        raison=(
            "Audit date du 2026-08-13 : nombre de constats releves dans ce "
            "carnet ce jour-la. Recit au passe, pas un compteur d'etat du depot."
        ),
    ),
    ArtifactExemption(
        path="docs/reference/notebook-enricher-guide.md",
        motif=re.compile(
            r"DataScienceWithAgents Labs \(3 notebooks, 11 cells added\)"
        ),
        raison=(
            "Journal de session du 2026-02-07 : bilan figure d'une session "
            "passee (le journal local est cite hors depot sur la ligne). Ne "
            "derive pas avec l'etat courant de la serie."
        ),
    ),
    ArtifactExemption(
        path="docs/reference/notebook-enricher-guide.md",
        motif=re.compile(r"Sudoku-10-ORTools \(anciennement.*4 cells added"),
        raison=(
            "Journal de session du 2026-02-16 : decompte figure des cellules "
            "ajoutees ce jour-la, nom d'avant la renumerotation #5081 cite "
            "sur la ligne. Fait passe."
        ),
    ),
    ArtifactExemption(
        path="docs/reference/notebook-enricher-guide.md",
        motif=re.compile(
            r"notebook métaheuristiques \(anciennement.*3 cells added"
        ),
        raison=(
            "Journal de session du 2026-02-16 : meme classe que l'entree "
            "Sudoku-10-ORTools ci-dessus -- bilan date d'une session passee."
        ),
    ),
    ArtifactExemption(
        path="docs/reference/notebook-enricher-guide.md",
        motif=re.compile(
            r"Video GPU Notebooks Pedagogical Enhancement \(6 notebooks\)"
        ),
        raison=(
            "Journal de session du 2026-02-19 : les 6 carnets de la session "
            "sont nommes sur les lignes suivantes. Denombrement figure d'un "
            "evenement passe."
        ),
    ),
    ArtifactExemption(
        path="docs/reference/notebook-enricher-guide.md",
        motif=re.compile(
            r"GameTheory Series Header Standardization \(12 notebooks reviewed"
        ),
        raison=(
            "Journal de session du 2026-03-16 : bilan figure d'une passe de "
            "standardisation passee ; l'etat courant de la serie est porte "
            "par le catalogue genere, pas par ce recit."
        ),
    ),
    ArtifactExemption(
        path="docs/reference/notebook-enricher-guide.md",
        motif=re.compile(
            r"DataScienceWithAgents Exercise Stubs \(8 notebooks, 17 exercise pairs"
        ),
        raison=(
            "Journal de session du 2026-06-03 : bilan figure des stubs "
            "ajoutes ce jour-la (See #2161 cite sur la ligne). Fait passe."
        ),
    ),
    ArtifactExemption(
        path="docs/reference/notebook-enricher-guide.md",
        motif=re.compile(
            r"Lean-11-TorchLean(?:-Lean)? Pedagogical Enhancement \(4 cells added"
        ),
        raison=(
            "Journal de session du 2026-03-03 : decompte figure des cellules "
            "ajoutees ce jour-la a Lean-11. Provenance historique. Le suffixe "
            "-Lean optionnel suit le renommage canonique de la serie Lean "
            "(#16231), qui reecrit le seul nom du carnet."
        ),
    ),
    ArtifactExemption(
        path="docs/reference/notebook-enricher-guide.md",
        motif=re.compile(r"insertion strategy flawless \(4 cells, no errors\)"),
        raison=(
            "Journal de session (2026-03-03, Lean-11) : bilan chiffre d'une "
            "session passee, meme classe que l'entree « 11 cells » ci-dessus."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/GameTheory/assets/readme/MANIFEST.md",
        motif=re.compile(r"4 cellules 2×2"),
        raison=(
            "« 4 cellules 2×2 » = les quatre cases de la MATRICE DE GAINS "
            "dessinee dans la figure (Cooperer/Defaire x Cooperer/Defaire), pas "
            "des cellules de carnet. Le nombre decrit l'image ; il est fige par "
            "le SHA de l'asset cite sur la meme entree, pas par l'etat du depot "
            "(meme classe que les « 36 cellules vivantes » du canon de Gosper)."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/GameTheory/SocialChoice/assets/readme/MANIFEST.md",
        motif=re.compile(r"\*\*9 cellules totales\*\*"),
        raison=(
            "« 9 cellules totales » = la grille 3 panneaux x 3 barres de la "
            "figure du theoreme d'Arrow (Borda / Pluralite / Dictature x Pareto "
            "/ IIA / Non-dictature), pas des cellules de carnet. Le nombre est "
            "une propriete de l'image, fige par le SHA de l'asset."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/GameTheory/SocialChoice/assets/readme/MANIFEST.md",
        motif=re.compile(r"3 lignes de convergence"),
        raison=(
            "« 3 lignes de convergence » = les trois courbes tracees dans la "
            "figure du modele de Downs (parti de gauche, parti de droite, "
            "electeur median), pas des lignes de fichier. Description d'une "
            "image figee par son SHA, pas une mesure du depot."
        ),
    ),
    # Manifeste de preservation des branches (issue #14238, PR #25120 pour la
    # v5, PR #29277 pour la v6) : le README accumule les instantanes par
    # version (v2 a v6). Chaque compte de lignes y est un fait FIGE de la
    # curation de cette version -- la preuve du geste, re-mesurable a la
    # commande de la section « Verification » -- et non un etat du depot qui
    # deriverait a chaque ajout. Les supprimer reecrirait la preuve (angle-mort
    # du guard).
    ArtifactExemption(
        path="docs/reference/branch-cleanup-manifest.README.md",
        motif=re.compile(r"13 187\*\* lignes"),
        raison=(
            "« 13 187 lignes » = total du manifeste a la date de la v5 "
            "(tranche 4, 2026-11-07) : fait fige de la curation, jamais un "
            "etat du depot resynchronise a chaque version."
        ),
    ),
    ArtifactExemption(
        path="docs/reference/branch-cleanup-manifest.README.md",
        motif=re.compile(r"2 930 lignes"),
        raison=(
            "« 2 930 lignes nouvelles » = lignes greffees au manifeste par la "
            "tranche 4 (2026-11-07) : le delta fige entre la v4 et la v5, "
            "pas un compteur qui deriverait a chaque ajout ulterieur."
        ),
    ),
    ArtifactExemption(
        path="docs/reference/branch-cleanup-manifest.README.md",
        motif=re.compile(r"13 187 lignes"),
        raison=(
            "« 13 187 lignes » = taille du .tsv.gz a la v5 (2026-11-07), "
            "reformulee dans l'en-tete de format : mesure figee au snapshot, "
            "re-mesurable a la commande de la section Verification."
        ),
    ),
    ArtifactExemption(
        path="docs/reference/branch-cleanup-manifest.README.md",
        motif=re.compile(r"2 927 lignes"),
        raison=(
            "« 2 927 lignes » = lignes du fichier de selection selected_*.tsv "
            "liste dans le journal de tranche : fait fige de la tranche 4 "
            "(2026-11-07), piece de restauration, pas un etat du depot."
        ),
    ),
    ArtifactExemption(
        path="docs/reference/branch-cleanup-manifest.README.md",
        motif=re.compile(r"Refus motives \(9 lignes\)"),
        raison=(
            "« 9 lignes » = refus motives du fichier refused_*.tsv liste dans "
            "le journal de tranche : le compte fige des refus du geste de la "
            "tranche 4 (2026-11-07), pas un compteur du depot."
        ),
    ),
    # v6 (re-mesure du plateau, 2026-11-29, PR #29277) : meme classe que la
    # v5 -- le total du manifeste au snapshot du jour, et le compte de lignes
    # ajoutees par la re-mesure. Les deux sont des faits figes de la curation
    # (le .tsv.gz est joint et se recompte a la commande de « Verification du
    # v6 »), pas des etats a resynchroniser.
    ArtifactExemption(
        path="docs/reference/branch-cleanup-manifest.README.md",
        motif=re.compile(r"16 201\*\* lignes"),
        raison=(
            "« 16 201 lignes » = total du manifeste a la date de la v6 "
            "(re-mesure du 2026-11-29) : fait fige de la curation, jamais un "
            "etat du depot resynchronise a chaque version."
        ),
    ),
    ArtifactExemption(
        path="docs/reference/branch-cleanup-manifest.README.md",
        motif=re.compile(r"16 201 lignes"),
        raison=(
            "« 16 201 lignes » = taille du .tsv.gz a la v6 (2026-11-29), "
            "reformulee dans l'en-tete de format : mesure figee au snapshot, "
            "re-mesurable a la commande de la section « Verification du v6 »."
        ),
    ),
    # v7 (tranche 5, 2026-11-30) : meme classe que la v5 et la v6 — la taille
    # du .tsv.gz au snapshot du jour du geste est un fait FIGE de la curation
    # (le fichier est joint, et se recompte a la commande de la section
    # « Verification du v7 »), pas un etat qui deriverait a chaque ajout.
    # L'entree « 16 512** lignes » (total du manifeste v7) a ete RETIREE le
    # 14/12 : perimee — le formatage du manifeste a change (le total n'apparait
    # plus qu'en « **16 512 lignes** ») et la soeur vivante ci-dessous couvre
    # toujours le meme compteur ; l'organe --all la signalait [ALLOWLIST-PERIMEE].
    ArtifactExemption(
        path="docs/reference/branch-cleanup-manifest.README.md",
        motif=re.compile(r"16 512 lignes"),
        raison=(
            "« 16 512 lignes » = taille du .tsv.gz a la v7 (2026-11-30), "
            "reformulee dans l'en-tete de format : mesure figee au snapshot, "
            "re-mesurable a la commande de la section « Verification du v7 »."
        ),
    ),
    # v10 (tranche 8, 2026-12-05) : meme classe que les v5, v6 et v7. Les
    # neuf nombres de la section v10 mesurent la lecture L576 des 508 lignes
    # de classe C -- un geste date, dont la commande de la section
    # « Verification du v10 » recalcule chaque valeur a partir du manifeste
    # joint, du JSON de verdicts et de `blobs()`. Ce ne sont pas des etats du
    # depot qui deriveraient au prochain commit : les supprimer retirerait la
    # preuve de ce que la lecture a trouve, pas un compteur a resynchroniser.
    ArtifactExemption(
        path="docs/reference/branch-cleanup-manifest.README.md",
        motif=re.compile(r"le manifeste v9 porte \*\*508\*\* lignes"),
        raison=(
            "« 508 lignes » = population mesuree au depart (lignes de classe C "
            "du manifeste v9) : la mesure du lot, pas un total du depot."
        ),
    ),
    ArtifactExemption(
        path="docs/reference/branch-cleanup-manifest.README.md",
        motif=re.compile(r"exactement \*\*508\*\* lignes modifiées"),
        raison=(
            "« 508 lignes modifiees » = controle de l'application `--apply` sur "
            "la tranche 8 : delta fige du geste, recalcule par le manifeste."
        ),
    ),
    ArtifactExemption(
        path="docs/reference/branch-cleanup-manifest.README.md",
        motif=re.compile(r"\*\*7 842\*\* lignes ajoutées"),
        raison=(
            "« 7 842 lignes ajoutees » = cumul des diffs des branches "
            "`superseded` mesure au 2026-12-05, re-mesurable par la tranche."
        ),
    ),
    ArtifactExemption(
        path="docs/reference/branch-cleanup-manifest.README.md",
        motif=re.compile(r"sur 165 fichiers"),
        raison=(
            "« 165 fichiers » = fichiers touches par les diffs des 73 branches "
            "`superseded` a cette lecture, pas un inventaire du depot."
        ),
    ),
    ArtifactExemption(
        path="docs/reference/branch-cleanup-manifest.README.md",
        motif=re.compile(r"\*\*1 584\*\* lignes \*\*absentes"),
        raison=(
            "« 1 584 lignes absentes » = suppressions portees par les branches "
            "`superseded` et absentes de `main` : fait fige de la tranche 8."
        ),
    ),
    ArtifactExemption(
        path="docs/reference/branch-cleanup-manifest.README.md",
        motif=re.compile(r"\*\*177 233\*\* lignes ajoutées"),
        raison=(
            "« 177 233 lignes ajoutees » = cumul des diffs des 433 branches "
            "`arbitration_pending`, mesure du lot et non du depot."
        ),
    ),
    ArtifactExemption(
        path="docs/reference/branch-cleanup-manifest.README.md",
        motif=re.compile(r"\*\*42 392\*\* lignes"),
        raison=(
            "« 42 392 lignes absentes » = suppressions des branches en "
            "arbitrage, mesure fige de la tranche 8."
        ),
    ),
    ArtifactExemption(
        path="docs/reference/branch-cleanup-manifest.README.md",
        motif=re.compile(r"6 465 lignes absentes"),
        raison=(
            "« 6 465 lignes absentes » = la plus lourde branche en arbitrage "
            "(`feature/27544-kernel-manifest`), citee comme exemple du lot."
        ),
    ),
    ArtifactExemption(
        path="docs/reference/branch-cleanup-manifest.README.md",
        motif=re.compile(r"\*\*17 212\*\* lignes avant et après"),
        raison=(
            "« 17 212 lignes » = taille du manifeste mesuree avant et apres "
            "`--apply` le 2026-12-05 : invariant du geste, re-mesurable."
        ),
    ),
    # Cartographie de la soumission externe yang-mills-group/OpenAI-YM-20261028
    # (PR #25826) : chaque nombre mesure le depot externe tel que fige au pin
    # audite (main 2026-11-05, clone verifie par scripts/ym_openai_20261028/
    # inventory.py contre SOURCES.sha256). Meme classe que HopfProblem et
    # DarkSnail ci-dessus : upstream peut bouger, la tete mesuree reste
    # celle du blob -- ces nombres ne derivent pas avec CoursIA.
    ArtifactExemption(
        path="docs/research/yang-mills-openai-20261028-analyse.md",
        motif=re.compile(r"\(9 508 fichiers, commit unique\)"),
        raison=(
            "Taille du clone externe audite (pin main du 2026-11-05) : fait "
            "du depot externe OpenAI-YM-20261028, pas un etat de CoursIA."
        ),
    ),
    ArtifactExemption(
        path="docs/research/yang-mills-openai-20261028-analyse.md",
        motif=re.compile(r"réélaboration des 9 457 modules"),
        raison=(
            "Table d'obstacles de la synthese : compte des modules du depot "
            "externe, marque RAPORTE (journaux de la soumission, section 6)."
        ),
    ),
    ArtifactExemption(
        path="docs/research/yang-mills-openai-20261028-analyse.md",
        motif=re.compile(
            r"Architecture : 613 lignes de spécification, ~988 000 lignes"
        ),
        raison=(
            "Titre de section : tailles de l'enonce et de l'implementation "
            "du depot externe, mesurees par l'inventaire rejouable."
        ),
    ),
    ArtifactExemption(
        path="docs/research/yang-mills-openai-20261028-analyse.md",
        motif=re.compile(
            r"(l'énoncé complet, en 190 lignes|réseau de Wilson, loi, limite \(92 lignes\)"
            r"|Wightman W0–W3 \(325 lignes\))"
        ),
        raison=(
            "Arbre d'architecture (section 3) : tailles des fichiers de "
            "specification du depot externe, mesurees au pin audite."
        ),
    ),
    ArtifactExemption(
        path="docs/research/yang-mills-openai-20261028-analyse.md",
        motif=re.compile(
            r"\*\*9 477\*\* fichiers `\.lean` pour \*\*987 586\*\* lignes"
        ),
        raison=(
            "Comptes du manifeste SOURCES.sha256 du depot externe : le pin "
            "fige les nombres, pas le depot CoursIA."
        ),
    ),
    ArtifactExemption(
        path="docs/research/yang-mills-openai-20261028-analyse.md",
        motif=re.compile(
            r"(closure = 4 module\(s\) de specification"
            r"|\+ 1 externe\(s\) ; 0 module\(s\) d'implementation atteint)"
        ),
        raison=(
            "Inventaire de la closure de Challenge.lean : decomposition "
            "spec/implementation du depot externe (section 3)."
        ),
    ),
    ArtifactExemption(
        path="docs/research/yang-mills-openai-20261028-analyse.md",
        motif=re.compile(
            r"(atteint \*\*9 467\*\* modules du projet"
            r"|263 modules externes : le travail)"
        ),
        raison=(
            "Closure de Solution.lean du depot externe : portee mesuree au "
            "pin, temoin du cloisonnement spec/implementation."
        ),
    ),
    ArtifactExemption(
        path="docs/research/yang-mills-openai-20261028-analyse.md",
        motif=re.compile(
            r"(compilation des 9 457 modules YM"
            r"|outside=149891 modules=9457"
            r"|\*\*2 950 modules\*\* ne contribuent"
            r"|laquelle « 9 477 fichiers)"
        ),
        raison=(
            "Journaux verification/*.log de la soumission cites verbatim "
            "(section 4) : mesures rapportees du depot externe, non "
            "rejouees ici (section 6)."
        ),
    ),
    ArtifactExemption(
        path="docs/research/yang-mills-openai-20261028-analyse.md",
        motif=re.compile(r"\*\*9 506 fichiers sur 9 507\*\*"),
        raison=(
            "Obstacle CRLF du checkout (section 6) : ecarts de hachage "
            "constates sur le clone externe, fait du run d'inventaire."
        ),
    ),
    ArtifactExemption(
        path="docs/research/yang-mills-openai-20261028-analyse.md",
        motif=re.compile(
            r"(integrite_manifeste +9507 fichiers"
            r"|cloisonnement_reference +0 module\(s\) d'implementation"
            r"|travail_dans_la_solution +9467 module\(s\) projet)"
        ),
        raison=(
            "Sortie verbatim de l'outil rejouable inventory.py sur le pin "
            "audite (section 7) : preuve du run, pas un etat de CoursIA."
        ),
    ),
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/GenAI/3D/"
            "Gen3D-07-Flow-Matching-Voxel-Joint-Python.ipynb"
        ),
        motif=re.compile(r"exactement \d{1,6} cellules passent le seuil"),
        raison=(
            "« 8 cellules » = cellules de niveau 0 (grille 4^3) dont la "
            "probabilite predite passe 0,5, sur le jouet de generation de "
            "voxels du carnet. Mesure du domaine, reproductible (graines "
            "fixees) et recalculee a chaque execution : ce n'est pas un "
            "compteur d'artefact du depot."
        ),
    ),
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/GenAI/3D/"
            "Gen3D-07-Flow-Matching-Voxel-Joint-Python.ipynb"
        ),
        motif=re.compile(r"une médiane de \d{1,6} cellules"),
        raison=(
            "« mediane de 6 cellules » = nombre de cellules fines connues dans "
            "le voisinage 3x3x3 d'une decision de niveau 0 : quantite mesuree "
            "par l'experience, pas un etat du depot."
        ),
    ),
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/GenAI/3D/"
            "Gen3D-07-Flow-Matching-Voxel-Joint-Python.ipynb"
        ),
        motif=re.compile(r"\d{1,6} cellules en joint et \d{1,6} en séquentiel"),
        raison=(
            "« 95 cellules en joint » = voxels generes par l'echantillonneur "
            "joint, compares au sequentiel et aux formes reelles ; compte "
            "produit par l'execution du carnet, pas un compteur de carnets."
        ),
    ),
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/GenAI/3D/"
            "Gen3D-07-Flow-Matching-Voxel-Joint-Python.ipynb"
        ),
        motif=re.compile(r"\(\d{1,6} à \d{1,6} cellules contre \d{1,6}\)"),
        raison=(
            "« 95 a 104 cellules contre 68 » = reprise du meme compte de "
            "voxels generes dans la conclusion du carnet. La phrase nomme "
            "l'experience, pas un artefact du depot."
        ),
    ),
    # Grille Sudoku de la serie Z3 (tranche #17636 volet 2) : les « N
    # cellules » de Z3-18, 02, 05 et du README comptent les cases de la
    # grille pedagogique (4x4 = 16 cases dont 4 par rangee/colonne/bloc,
    # 9x9 = 81 cases dont 9 par ligne/colonne/sous-grille, rangee de 4 du
    # mini-Sudoku 1D du bloc B8) -- le probleme mathematique enseigne, pas
    # des cellules de carnet. Le « 81 lignes de proprietes » designe la
    # classe C# explicite du carnet 02 : une propriete par case de la
    # grille 9x9, fixee par le domaine. Ces nombres ne derivent pas avec
    # le depot ; les reecrire n'aurait pas de sens.
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3/"
            "Z3-18-Sudoku-Modes-Python.ipynb"
        ),
        motif=re.compile(r"(par \*\*16 cellules\*\*|ces 16 cellules)"),
        raison=(
            "« 16 cellules » = cases de la grille Sudoku 4x4 encodant le "
            "probleme (4x4 = 16) ; deux modeles d'encodage de CES cases "
            "sont compares. Cellules de grille, pas de carnet."
        ),
    ),
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3/"
            "Z3-18-Sudoku-Modes-Python.ipynb"
        ),
        motif=re.compile(r"les 4 cellules de chaque (rangée|colonne|bloc)"),
        raison=(
            "« 4 cellules » par rangee/colonne/bloc 2x2 = structure de la "
            "grille Sudoku 4x4 enseignee. Propriete du domaine."
        ),
    ),
    # Meme grille, cote Rust : le jumeau Rust de Z3-18 porte la PROSE
    # identique du jumeau Python (c'est la condition d'un jumeau : les
    # contraintes enseignees sont les memes, donc les memes « 16 cellules »
    # et « 4 cellules par rangee/colonne/bloc »). Sans ces deux entrees,
    # `prose-counts` refuse le carnet NEUF alors qu'il accepte le jumeau
    # Python deja en place : meme nombre, meme domaine, verdict oppose.
    # Les motifs restent identiques a ceux du jumeau Python -- seule la
    # clause de chemin change, et elle est exacte (jamais un glob).
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3/"
            "Z3-18-Sudoku-Modes-Rust.ipynb"
        ),
        motif=re.compile(r"(par \*\*16 cellules\*\*|ces 16 cellules)"),
        raison=(
            "« 16 cellules » = cases de la grille Sudoku 4x4 encodant le "
            "probleme (4x4 = 16) ; deux modeles d'encodage de CES cases "
            "sont compares. Cellules de grille, pas de carnet. Jumeau Rust "
            "du fichier precedent, meme domaine, meme nombre."
        ),
    ),
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3/"
            "Z3-18-Sudoku-Modes-Rust.ipynb"
        ),
        motif=re.compile(r"les 4 cellules de chaque (rangée|colonne|bloc)"),
        raison=(
            "« 4 cellules » par rangee/colonne/bloc 2x2 = structure de la "
            "grille Sudoku 4x4 enseignee. Propriete du domaine. Jumeau Rust "
            "du fichier precedent, meme domaine, meme nombre."
        ),
    ),
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3-Linq2Z3/"
            "Linq2Z3-02-Sudoku-Theorem-vs-Array-CSharp.ipynb"
        ),
        motif=re.compile(r"\(81 cellules\)"),
        raison=(
            "« 81 cellules » (noeud mermaid) = cases de la grille Sudoku "
            "9x9 (9x9 = 81). Cellules de grille, pas de carnet."
        ),
    ),
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3-Linq2Z3/"
            "Linq2Z3-02-Sudoku-Theorem-vs-Array-CSharp.ipynb"
        ),
        motif=re.compile(r"les 9 cellules de chaque (ligne|colonne|sous-grille)"),
        raison=(
            "« 9 cellules » par ligne/colonne/sous-grille 3x3 = structure "
            "de la grille Sudoku 9x9 enseignee. Propriete du domaine."
        ),
    ),
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3-Linq2Z3/"
            "Linq2Z3-02-Sudoku-Theorem-vs-Array-CSharp.ipynb"
        ),
        motif=re.compile(r"81 lignes de proprietes"),
        raison=(
            "« 81 lignes de proprietes » = la classe C# explicite du carnet "
            "emets une propriete PAR CASE de la grille 9x9 : le compte est "
            "fixe par le domaine (9x9 = 81), il ne derive pas avec le depot."
        ),
    ),
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3-Linq2Z3/"
            "Linq2Z3-02-Sudoku-Theorem-vs-Array-CSharp.ipynb"
        ),
        motif=re.compile(r"parcourt les 81 cellules"),
        raison=(
            "La boucle C# demontree parcourt les 81 cases de la grille "
            "Sudoku 9x9. Cellules de grille, pas de carnet."
        ),
    ),
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3-Linq2Z3/"
            "Linq2Z3-02-Sudoku-Theorem-vs-Array-CSharp.ipynb"
        ),
        motif=re.compile(r"9 lambdas enumerant 9 cellules chacune"),
        raison=(
            "« 9 lambdas enumerant 9 cellules chacune » (contraintes de "
            "ligne et de boite de la grille 9x9) : les deux 9 sont fixes "
            "par la structure du Sudoku enseigne."
        ),
    ),
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3-Linq2Z3/"
            "Linq2Z3-02-Sudoku-Theorem-vs-Array-CSharp.ipynb"
        ),
        motif=re.compile(r"une \*\*rangee\*\* de 4 cellules"),
        raison=(
            "« rangee de 4 cellules » = le mini-Sudoku 1D du bloc B8 "
            "(palette {1,2,3,4}) : terrain du contraste ForAll/Exists. "
            "Cellules du probleme, pas du carnet."
        ),
    ),
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3-Linq2Z3/"
            "Linq2Z3-05-Nested-Arrays-2D-CSharp.ipynb"
        ),
        motif=re.compile(r"(les|des) 4 cellules du bloc"),
        raison=(
            "« 4 cellules du bloc » = cases d'un bloc 2x2 de la grille "
            "Sudoku 4x4 demontree. Cellules de grille, pas de carnet."
        ),
    ),
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3-Linq2Z3/"
            "Linq2Z3-05-Nested-Arrays-2D-CSharp.ipynb"
        ),
        motif=re.compile(r"`Z3Methods\.Distinct` sur les 9 cellules"),
        raison=(
            "« Distinct sur les 9 cellules » = contrainte sur les cases "
            "d'une ligne de la grille Sudoku demontree. Cellules de grille."
        ),
    ),
    # --- Tranche GenAI/Audio (#17636 volet 2, lane myia-po-2023:CoursIA) ---
    # Le stock Audio comptait 38 compteurs sur 9 fichiers. 17 ont ete RETIRES
    # par edition de prose (doctrine #9377 : supprimer la mesure, garder le
    # predicat) : comptes de cellules et de lignes de code dans 06-3, taille
    # de dialogue/version dans 01-1 et 02-3, inventaire d'export et de contrat
    # dans 04-8. Les 21 restants decrivent une propriete du DOMAINE (norme de
    # sous-titrage broadcast, axe MFCC d'une figure, longueur de section de
    # paroles, classes de hauteur d'un chromagramme) ou un RECIT D'AUDIT DATE :
    # les supprimer demanderait de reecrire le propos, ou de falsifier un
    # constat date. Chemins exacts et motifs etroits, comme les entrees
    # precedentes ; une occurrence ajoutee ailleurs dans le meme fichier reste
    # signalee.
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/"
            "Audio-02-09-Text-to-Song-Multilingue-Python.ipynb"
        ),
        motif=re.compile(r"Chaque section devrait contenir 2-6 lignes de texte"),
        raison=(
            "« 2-6 lignes de texte » = longueur usuelle d'une section de "
            "paroles (couplet/refrain) en ecriture de chanson, pas un compte "
            "de lignes de carnet. Regle de metier, elle ne derive pas avec le "
            "depot."
        ),
    ),
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/GenAI/Audio/04-Applications/"
            "Audio-04-14-VoiceLeading-Rendu-GenAI-Python.ipynb"
        ),
        motif=re.compile(r"donne 12 lignes \(classes\)"),
        raison=(
            "« 12 lignes » = les douze classes de hauteur que rend "
            "librosa.feature.chroma_cqt (l'axe du chromagramme), pas des "
            "lignes de code. Propriete de l'outil et de la theorie musicale."
        ),
    ),
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/GenAI/Audio/04-Applications/"
            "Audio-04-02-Transcription-Pipeline-Python.ipynb"
        ),
        motif=re.compile(r"chaque bloc a 2 lignes maximum"),
        raison=(
            "« 2 lignes maximum » = norme de sous-titrage broadcast (42 "
            "caracteres par ligne, 2 lignes par bloc). Constante du domaine, "
            "pas un compte de lignes du carnet."
        ),
    ),
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/GenAI/Audio/04-Applications/"
            "Audio-04-02-Transcription-Pipeline-Python.ipynb"
        ),
        motif=re.compile(r"2 lignes max"),
        raison=(
            "Meme norme broadcast, dans ses trois autres formulations du "
            "carnet (consigne, indice, bonnes pratiques). Le motif ne couvre "
            "que la locution « 2 lignes max » : une mesure de carnet ajoutee "
            "ailleurs dans le fichier reste signalee."
        ),
    ),
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/GenAI/Audio/01-Foundation/"
            "assets/readme/MANIFEST.md"
        ),
        motif=re.compile(r"40 lignes"),
        raison=(
            "« 40 lignes » = l'axe des 40 coefficients MFCC de la figure "
            "decrite (0→39), pas des lignes de fichier. Propriete de l'image, "
            "figee par le SHA de l'asset cite sur la meme entree."
        ),
    ),
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/GenAI/Audio/01-Foundation/"
            "assets/readme/MANIFEST.md"
        ),
        motif=re.compile(r"0 notebook re-exécuté"),
        raison=(
            "Bilan d'un audit DATE (G.1, 2026-07-15, c.445) : « 0 notebook "
            "re-execute » qualifie ce qui a ete fait ce jour-la, avec le "
            "detail des corrections apportees. Recit au passe."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/GenAI/Audio/assets/readme/MANIFEST.md",
        motif=re.compile(r"\d\d-\d cell\[\d+\]"),
        raison=(
            "« 01-3 cell[12] », « 03-1 cell[29] » : le nombre fait partie de "
            "l'IDENTIFIANT du carnet source (01-3, 02-4, 03-1), suivi d'un "
            "index de cellule. Faux positif structurel de la classe artifact "
            "-- ce n'est pas un compte. Chaque reference est de surcroit "
            "epinglee par le MD5 et la taille en octets cites sur la meme "
            "ligne (table de provenance c.529)."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/GenAI/Audio/assets/readme/MANIFEST.md",
        motif=re.compile(r"les 3 notebooks référencés"),
        raison=(
            "Constat d'audit DATE (c.529, 2026-07-16) : « les 3 notebooks "
            "references » designe les trois carnets sources de l'audit de "
            "provenance, nommes dans le fichier. Recit au passe, il ne se "
            "re-mesure pas."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/GenAI/Audio/assets/readme/MANIFEST.md",
        motif=re.compile(r"les 3 notebooks 01-3 / 02-4 / 03-1"),
        raison=(
            "Les trois carnets sources sont NOMMES sur la ligne meme : le "
            "nombre ne peut pas deriver sans que la ligne change. Provenance "
            "d'une figure (audio3) dont la cellule source n'est pas committee."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/GenAI/Audio/assets/readme/MANIFEST.md",
        motif=re.compile(r"des 3 notebooks sources"),
        raison=(
            "En-tete du scan nbformat de l'audit c.529 : les trois carnets "
            "sources y sont nommes (01-3, 02-4, 03-1). Meme classe que "
            "l'entree precedente -- fait d'audit date."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/GenAI/Audio/assets/readme/MANIFEST.md",
        motif=re.compile(r"\*\*0 notebook ré-exécuté\*\*"),
        raison=(
            "Bilan d'un audit DATE (c.751, 2026-07-22) : « 0 notebook "
            "re-execute » qualifie le respect de C.3 pendant la migration "
            "description_visuelle. Recit au passe. Le motif inclut les "
            "asterisques de gras parce que COUNT_RE les capture dans son "
            "span, et l'exemption exige une containment STRICTE."
        ),
    ),
    # --- Tranche GenAI/Image MANIFESTs (#17636 volet 3, lane myia-po-2023:CoursIA) ---
    # Stock Image : 23 compteurs sur 4 MANIFEST.md d'assets/readme. Tous vivent
    # dans les recits d'audit vision dates (c.482/c.750/c.913/c.928/c.977,
    # doctrine #5780) ou dans les entrees par figure qu'ils ont figees : les
    # decomptes decrivent une passe passee verifiee par vision, pas l'etat
    # courant de la serie. Aucun retrait de prose : supprimer ces bilans
    # falsifierait le journal d'audit. Un cas est un faux positif de
    # composition (« DALL-E 3 cellule 14 ») : nom de modele + pointeur.
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/GenAI/Image/01-Foundation/"
            "assets/readme/MANIFEST.md"
        ),
        motif=re.compile(
            r"les 6 fichiers restent sur disque\. \*\*0 notebook "
            r"ré-exécuté\*\* \(C\.3"
        ),
        raison=(
            "Bilan de l'audit vision c.482 (2026-07-14) : les 6 fichiers "
            "audites un par un, 0 notebook re-execute (C.3 strict). Recit "
            "d'une passe passee, chaque chiffre nomme un fait de ce jour-la."
        ),
    ),
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/GenAI/Image/01-Foundation/"
            "assets/readme/MANIFEST.md"
        ),
        motif=re.compile(r"des 6 fichiers \(lecture directe"),
        raison=(
            "Re-visions c.750 (2026-07-22) et c.913 (2026-07-24) : les "
            "6 fichiers relus par vision MiniMax M3. Denombrement figure "
            "d'une passe d'audit datee."
        ),
    ),
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/GenAI/Image/01-Foundation/"
            "assets/readme/MANIFEST.md"
        ),
        motif=re.compile(
            r"permutation swappée entre 3 fichiers|des 3 fichiers "
            r"swappés correspond"
        ),
        raison=(
            "Recits c.750/c.913 : les 3 fichiers dont c.750 a (a tort) "
            "claime la permutation, refutee par vision firsthand. Fait "
            "d'audit passe, fige par sa date."
        ),
    ),
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/GenAI/Image/01-Foundation/"
            "assets/readme/MANIFEST.md"
        ),
        motif=re.compile(
            r"\*\*0 notebook ré-exécuté\*\* \(C\.3 strict respecté\)"
        ),
        raison=(
            "Formule de cloture des blocs d'audit dates (c.482/c.750/"
            "c.913) : le « 0 » atteste le respect de C.3 pendant une "
            "passe passee. Le gras fait partie du span car COUNT_RE "
            "capture l'asterisk initial."
        ),
    ),
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/GenAI/Image/01-Foundation/"
            "assets/readme/MANIFEST.md"
        ),
        motif=re.compile(r"\*\*0 fichier PNG/WebP renommé\*\*"),
        raison=(
            "Constat c.913 (2026-07-24) : aucun fichier figure renomme "
            "pendant l'audit. Fait passe figure."
        ),
    ),
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/GenAI/Image/01-Foundation/"
            "assets/readme/MANIFEST.md"
        ),
        motif=re.compile(
            r"les 2 fichiers en byte-identique depuis le même buffer"
        ),
        raison=(
            "Recit c.977 (2026-07-31) : les 2 jumeaux regeneres en "
            "byte-identique depuis un unique buffer, SHA cite sur la "
            "ligne. Fait passe figure."
        ),
    ),
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/GenAI/Image/01-Foundation/"
            "assets/readme/MANIFEST.md"
        ),
        motif=re.compile(r"sur les 2 fichiers \(modèle correctement attribué\)"),
        raison=(
            "Meme recit c.977, deuxieme mention des 2 jumeaux : "
            "attribution du modele verifiee sur les deux. Fait passe."
        ),
    ),
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/GenAI/Image/01-Foundation/"
            "assets/readme/MANIFEST.md"
        ),
        motif=re.compile(r"vision M3 firsthand des 6 fichiers sur disque"),
        raison=(
            "Recit c.913 (2026-07-24) : les 6 fichiers confirmes sur "
            "disque par vision directe. Denombrement d'audit date."
        ),
    ),
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/GenAI/Image/02-Advanced/"
            "assets/readme/MANIFEST.md"
        ),
        motif=re.compile(
            r"comparatif de ratios d'aspect\*\* 4 cellules "
            r"\(1:1/16:9/9:16/4:3\)"
        ),
        raison=(
            "Les « 4 cellules » sont les quatre cadrans de la grille de "
            "ratios d'aspect de la figure decrite (1:1/16:9/9:16/4:3) -- "
            "propriete de l'image figee par son SHA, pas un compte de "
            "cellules de carnet."
        ),
    ),
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/GenAI/Image/02-Advanced/"
            "assets/readme/MANIFEST.md"
        ),
        motif=re.compile(
            r"les 6 fichiers restent sur disque\. \*\*0 notebook "
            r"ré-exécuté\*\* \(C\.3"
        ),
        raison=(
            "Bilan d'audit vision date de la serie 02-Advanced : 6 "
            "fichiers passes en revue, 0 notebook re-execute. Recit "
            "passe, meme classe que l'entree 01-Foundation."
        ),
    ),
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/GenAI/Image/02-Advanced/"
            "assets/readme/MANIFEST.md"
        ),
        motif=re.compile(r"Toutes les 4 cellules montrent"),
        raison=(
            "Les 4 cadrans de la grille de ratios montrent la meme scene "
            "reduite -- description de la figure, pas un compte de carnet."
        ),
    ),
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/GenAI/Image/02-Advanced/"
            "assets/readme/MANIFEST.md"
        ),
        motif=re.compile(r"mosaïque 4 cellules sous le titre"),
        raison=(
            "Contenu reel verifie de la figure : mosaique a 4 cadrans "
            "de ratios d'aspect. Propriete de l'image figee."
        ),
    ),
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/GenAI/Image/02-Advanced/"
            "assets/readme/MANIFEST.md"
        ),
        motif=re.compile(r"0 PNG régénéré, 0 notebook ré-exécuté \(C\.3 strict\)"),
        raison=(
            "Cloture d'un bloc d'audit date : double zero attestant un "
            "choix editorial byte-safe pendant une passe passee."
        ),
    ),
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/GenAI/Image/03-Orchestration/"
            "assets/readme/MANIFEST.md"
        ),
        motif=re.compile(
            r"\*\*0 notebook ré-exécuté\*\* \(C\.3 strict respecté\)"
        ),
        raison=(
            "Meme formule de cloture d'audit datee pour la serie "
            "03-Orchestration. Fait passe figure."
        ),
    ),
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/GenAI/Image/assets/readme/MANIFEST.md"
        ),
        motif=re.compile(r"DALL-E 3 cellule 14 output 3"),
        raison=(
            "Faux positif de composition : « DALL-E 3 » est un nom de "
            "modele et « cellule 14 output 3 » un pointeur de provenance "
            "du notebook source -- le span « 3 cellule » n'est pas une "
            "mesure de carnet."
        ),
    ),
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/GenAI/Image/assets/readme/MANIFEST.md"
        ),
        motif=re.compile(
            r"les 2 fichiers en byte-identique depuis le même buffer"
        ),
        raison=(
            "Recit c.977 (2026-07-31) sur le jumeau racine : les 2 "
            "fichiers regeneres byte-identiques, SHA cite. Fait passe."
        ),
    ),
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/GenAI/Image/assets/readme/MANIFEST.md"
        ),
        motif=re.compile(r"sur les 2 fichiers \(modèle correctement attribué\)"),
        raison=(
            "Meme recit c.977, attribution du modele sur les 2 jumeaux. "
            "Fait passe figure."
        ),
    ),
    # Parametre DEFINITOIRE de l'enonce de l'exercice exact-cover de
    # Search-08 (review Hermes #28088, 22/11) : la grille de l'exercice EST
    # 3x5 par construction -- le pavage par trominos se definit sur ces
    # dimensions. Meme classe que le canon de Gosper ci-dessus : propriete
    # du probleme enonce, pas un compteur d'etat du depot qui derive.
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/Search/Part1-Foundations/"
            "Search-08-DancingLinks-Python.ipynb"
        ),
        motif=re.compile(r"grille de 3 lignes par 5 colonnes"),
        raison=(
            "« 3 lignes par 5 colonnes » = dimensions de la grille de "
            "l'exercice de couverture exacte (enonce) : parametre du probleme, "
            "pas une mesure qui derive avec le depot. Les dimensions vivent "
            "dans l'enonce ET dans la cellule de code de l'exercice."
        ),
    ),
    # Reference d'attribution MBML (docs/reference/mbml-source-attribution.md,
    # audit de distillation #8081, c.803 du 2026-07-23). Sa « Methode » et ses
    # « Notes sur la tracabilite » racontent l'audit au passe ; la
    # renumerotation #26707 (07..19 -> 06..18) y a decale les identifiants de
    # carnets, et ces lignes sont devenues « ajoutees » au diff. Leurs
    # compteurs sont de deux natures, ni l'une ni l'autre un etat courant du
    # depot (la reference le dit elle-meme : instantane date du c.803) :
    #   - fait d'audit date : 6 cellules pivots, 5 hits sur 38 carnets ;
    #   - identifiant de carnet + index de cellule (« Infer-1 cell 37 »), le
    #     meme faux positif structurel que « NN-M cell[i] » ci-dessus.
    # Motif litteral et etroit par ligne : une reecriture re-signale.
    ArtifactExemption(
        path="docs/reference/mbml-source-attribution.md",
        motif=re.compile(r"sur les 6 cellules pivots"),
        raison=(
            "Fait d'audit date : les 6 cellules pivots de la verification G.1 "
            "firsthand de l'audit de distillation #8081 (c.803, 2026-07-23). "
            "Recit au passe d'un audit, pas un etat du depot -- le suivi vit "
            "dans #8081."
        ),
    ),
    ArtifactExemption(
        path="docs/reference/mbml-source-attribution.md",
        motif=re.compile(r"Infer-1 cell 37 et Infer-14 cell 76 \(footers"),
        raison=(
            "Le nombre fait partie de l'IDENTIFIANT du carnet source (Infer-1, "
            "Infer-14), suivi d'un index de cellule (37, 76). Faux positif "
            "structurel de la classe artifact -- ce n'est pas un compte."
        ),
    ),
    ArtifactExemption(
        path="docs/reference/mbml-source-attribution.md",
        motif=re.compile(r"seulement 5 hits sur 38 notebooks"),
        raison=(
            "Fait d'audit date : resultat de l'inventaire automatise de "
            "l'audit #8081 (c.803, 2026-07-23), 5 occurrences de MBML en "
            "ligne sur les 38 carnets d'alors. Recit au passe, pas un etat "
            "courant -- le compte courant se mesure sur les carnets."
        ),
    ),
    ArtifactExemption(
        path="docs/reference/mbml-source-attribution.md",
        motif=re.compile(
            r"\(Infer-3 cell 7, Infer-1 cell 37 footer, Infer-14 cell 76 footer, "
            r"PyMC-3 cell 0, PyMC-7 cells 2 et 24\)"
        ),
        raison=(
            "Les nombres font partie de l'IDENTIFIANT des carnets sources "
            "(Infer-3, Infer-1, Infer-14, PyMC-3, PyMC-7), suivis d'index de "
            "cellule (7, 37, 76, 0, 2 et 24). Faux positif structurel de la "
            "classe artifact -- ce ne sont pas des comptes."
        ),
    ),
    # Tranche accents de la serie Sudoku (#16638) : trois lignes PRE-EXISTANTES
    # que la restauration canonique des accents re-touche, donc rendues comme
    # ajoutees. Meme classe que la renormalisation EOL du renommage T4
    # (#25008) : la valeur chiffree n'a pas ete ecrite par la tranche et ne
    # derive pas avec le depot -- c'est une propriete du domaine (taille de la
    # grille, definition d'une technique, contenu du corpus fourni).
    ArtifactExemption(
        path="MyIA.AI.Notebooks/Sudoku/Sudoku-08-HumanStrategies-CSharp.ipynb",
        motif=re.compile(r"Naked Triples\*\* \(3 cellules, 3 candidats\)"),
        raison=(
            "Definition d'une technique de Sudoku : un Naked Triple porte "
            "exactement trois cellules et trois candidats. Ce n'est pas un "
            "decompte d'artefacts du depot ; il ne derive pas."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/Sudoku/Sudoku-08-HumanStrategies-Python.ipynb",
        motif=re.compile(r"ou les 81 cellules deviennent des sommets"),
        raison=(
            "Taille du plateau de Sudoku (9x9 = 81 cellules), transposee en "
            "sommets pour la coloration de graphe. Propriete du domaine, pas "
            "un compteur d'etat du depot."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/Sudoku/Sudoku-11-Choco-Python.ipynb",
        motif=re.compile(r"\*\*Fichiers disponibles\*\* \| 3 fichiers \.txt"),
        raison=(
            "Description du corpus fourni a l'exercice, dont les trois "
            "fichiers sont nommes sur la meme ligne (Easy51, hardest, "
            "top95). Contenu pedagogique fige, pas un decompte du depot."
        ),
    ),
    # Rapport de scan V3 (EPIC #4362, PR #27414) : les deux exemptions posees
    # initialement couvraient des ELISIONS ecrites a la main, pas des sorties
    # d'outil (review ai-01 du 2026-11-20 : ni le script de scan ni l'organe
    # de cache n'impriment une elision). Elles sont RETIREES depuis que le
    # rapport cite les sorties INTEGRALES des deux outils en blocs verbatim :
    # un bloc verbatim complet ne porte plus de compte fait a la main, et les
    # compteurs d'etat du depot restent surveilles.
    #
    # Mesures FIGEES du film Gource 4K de la serie Vibe-Coding (EPIC #28070,
    # PR #28786) -- page docs/film-du-depot/fabrication.md depuis #36235 (la
    # section a demenage du README de la serie) : les « N lignes » ci-dessous
    # comptent les lignes de texte
    # que l'OCR de Windows lit sur une TRAME du film, pas les lignes d'un
    # fichier du depot. Le film est livre hors depot et ne change pas : la
    # mesure ne derive avec aucun commit de CoursIA. Meme classe que le run
    # HopfProblem ci-dessus (resultat d'une mesure hors depot). Les comptes
    # d'artefacts VIVANTS de la meme page (fichiers et repertoires de `main`
    # au jour du rendu) ne sont PAS exempte : ils ont ete retires de la prose
    # au profit du predicat.
    ArtifactExemption(
        path="docs/film-du-depot/fabrication.md",
        motif=re.compile(r"la date : 151 lignes"),
        raison=(
            "Film Gource 4K livre hors depot (PR #28786) : lignes de texte "
            "lues par l'OCR sur un extrait du film, en profondeur 2 -- pas "
            "les lignes d'un fichier du depot. Le film est fige, la mesure "
            "ne derive avec aucun commit de CoursIA."
        ),
    ),
    ArtifactExemption(
        path="docs/film-du-depot/fabrication.md",
        motif=re.compile(r"profondeur 2 ; 66 lignes"),
        raison=(
            "Meme film, meme compteur OCR, meme extrait en profondeur 1. "
            "Mesure figee d'une trame, pas un etat du depot."
        ),
    ),
    ArtifactExemption(
        path="docs/film-du-depot/fabrication.md",
        motif=re.compile(r"profondeur 1 ; 41 lignes"),
        raison=(
            "Meme film, meme compteur OCR, meme extrait en profondeur 1 avec "
            "--max-file-lag 0.3. Mesure figee d'une trame, pas un etat du depot."
        ),
    ),
    ArtifactExemption(
        path="docs/film-du-depot/fabrication.md",
        motif=re.compile(r"mesure donne 828 lignes"),
        raison=(
            "Meme compteur OCR sur le film entier livre (182 trames) : total "
            "des lignes de texte lues sur les trames du film, qui est fige. "
            "Pas un decompte de lignes de CoursIA."
        ),
    ),
    # Gabarit de SYNTAXE d'une clause d'asymetrie de famille (doc de l'organe
    # d'alignement des carnets jumeaux, #29531). La clause RECONNAIT
    # obligatoirement un compte en chiffres : le motif de l'organe de jumeaux
    # est `(python|c#|csharp|rust) \(\d+ cellules\)` -- une clause sans compte
    # n'est pas reconnue et ne declare rien. Les nombres de l'exemple sont
    # donc un GABARIT, pas un etat du depot : la verification reelle se fait
    # ailleurs, `check_twin_alignment.py` confrontant chaque declaration
    # REELLE au nombre de cellules du carnet (une declaration qui cite un
    # compte perime devient un finding `declaration_perimee`).
    ArtifactExemption(
        path="docs/reference/twin-alignment-organ.md",
        motif=re.compile(r"(Python|C#) \(\d+ cellules\)"),
        raison=(
            "Gabarit de syntaxe de la clause d'asymetrie de famille : le "
            "compte en chiffres y est OBLIGATOIRE (motif de l'organe de "
            "jumeaux), donc l'exemple doit en montrer un. Ce nombre ne "
            "decrit aucun etat du depot -- la mesure reelle est faite par "
            "check_twin_alignment.py sur chaque declaration concrete."
        ),
    ),
    # Tranche T4 de l'EPIC #26793 (re-point des 48 jetons de chemin cites) :
    # six compteurs PRE-EXISTANTS que le re-point mecanique re-touche, donc
    # rendues comme ajoutees. Meme classe que la renormalisation EOL du
    # renommage T4 (#25008) et que la tranche accents Sudoku (#16638) : la
    # valeur chiffree n'a pas ete ecrite par la tranche et ne derive pas avec
    # le depot -- elle decrit le contenu d'un module cite, d'un lot de tests,
    # d'un carnet ou d'une famille de carnets.
    ArtifactExemption(
        path="docs/ict/dissociations-matrix.md",
        motif=re.compile(r"ICT-Series/ict/sae_traces\.py` \(167 lignes"),
        raison=(
            "Taille du module `ict/sae_traces.py` (167 lignes) : propriete du "
            "fichier cite, la ou le perimetre des loaders est situe. Le "
            "re-point du chemin ne change ni le module ni sa taille."
        ),
    ),
    ArtifactExemption(
        path="docs/lean/prover_iteration_history.md",
        motif=re.compile(r"import smoke des 3 modules"),
        raison=(
            "Nombre de modules du lot de tests cite (3 modules) : propriete du "
            "lot, reprise a l'identique ; le re-point du chemin du fichier de "
            "tests ne change pas le nombre de modules."
        ),
    ),
    ArtifactExemption(
        path="docs/ledgers/3801-sota-axe2.md",
        motif=re.compile(r"Tier analyse research \(SOTA-OK, 14 notebooks\)"),
        raison=(
            "Taille de la famille de carnets de recherche ML citee (14 "
            "notebooks) : propriete de la famille, le re-point du chemin du "
            "script de preparation ne change pas son effectif."
        ),
    ),
    ArtifactExemption(
        path="docs/ledgers/3801-sota-axe2.md",
        motif=re.compile(r"Infer-5 cellules markdown 0/13/36/37"),
        raison=(
            "Le nombre fait partie de l'IDENTIFIANT du carnet source "
            "(Infer-5), suivi de l'index de ses cellules markdown (0/13/36/37). "
            "Faux positif structurel de la classe artifact -- ce ne sont pas "
            "des comptes ; le re-point du chemin PyMC-4 ne change rien."
        ),
    ),
    ArtifactExemption(
        path="docs/ledgers/3801-sota-axe2.md",
        motif=re.compile(r"Cross-check PyMC-4\*\* cell 14"),
        raison=(
            "Le nombre fait partie de l'IDENTIFIANT du carnet source "
            "(PyMC-4), suivi de l'index de la cellule citee (14). Faux positif "
            "structurel de la classe artifact -- ce ne sont pas des comptes."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/GenAI/Integrations-DotNet/Aspire/distilled-axes-registry.md",
        motif=re.compile(r"4 lignes ci-dessous|0 notebook sur disque"),
        raison="Correction historique datee d'une mesure erronee, pas inventaire courant.",
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claw-Systems/docs/09-Patterns-Anti-Patterns.md",
        motif=re.compile(r"≤ 3 lignes\*\* par message Telegram|pavé de 30 lignes dans Telegram"),
        raison="Seuil de concision et exemple de message, pas compte du depot.",
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/GenAI/Vibe-Coding/Roo-Code/Corrections/02-orchestration-taches/demo-1-planification/roo_task_sep-7-2025_0640pm_lecture_Full.md",
        motif=re.compile(r"plan de 438 lignes constitue un exemple complet"),
        raison="Compte rapporte dans une trace historique de correction d'exercice.",
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/GenAI/Vibe-Coding/Roo-Code/Corrections/03-assistant-pro/demo-2-presentation/roo_task_sep-8-2025_0240am.md",
        motif=re.compile(r"présentation de 164 lignes constitue un exemple de référence"),
        raison="Compte rapporte dans une trace historique de correction d'exercice.",
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/GenAI/Vibe-Coding/Roo-Code/Corrections/04-creation-contenu/demo-1-web-orchestration-dirigee/RAPPORT_MISSION_ORCHESTRATION.md",
        motif=re.compile(r"Trace d'Exécution de 37 261 Lignes"),
        raison="Taille d'une trace precise analysee, pas total courant du depot.",
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/GenAI/Vibe-Coding/Roo-Code/Corrections/04-creation-contenu/demo-1-web-orchestration-dirigee/SYNTHESE_TRACE_EXECUTION.md",
        motif=re.compile(r"ANALYSE TRACE EXECUTION 37261 LIGNES"),
        raison="Taille de la trace historique resumee, pas total courant du depot.",
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/GenAI/Vibe-Coding/Roo-Code/Corrections/04-creation-contenu/demo-1-web-orchestration-dirigee/roo_task_sep-8-2025_0641am.md",
        motif=re.compile(r"\.\.\.<3 lines>\.\.\.|plus de 200 lignes de CSS manquantes"),
        raison="Ellipses du traceback et diagnostic CSS dans une trace d'execution historique.",
    ),
    # PR #34840 (amincissement de la regle catalogue) : le VERBATIM de la
    # « Regle HARD 3 » depose dans `docs/reference/catalog-pr-hygiene-detail.md`
    # les seuils « 4 notebooks / 3000 lignes / 15 fichiers ». Ce sont les
    # seuils de non-composite DEFINIS par la regle, pas un etat du depot.
    # L'organe saute `.claude/` par conception (le harnais n'est pas son
    # champ) ; la depose du texte verbatim dans `docs/reference/` le fait
    # entrer dans le champ, d'ou cette exemption motivee. Motif etroit : la
    # phrase exacte du seuil.
    ArtifactExemption(
        path="docs/reference/catalog-pr-hygiene-detail.md",
        motif=re.compile(
            r"« 4 notebooks \+ refactor script \+ docs » : split\. Seuils "
            r"CHANGES_REQUESTED : > 3000 lignes hors notebooks / > 15 fichiers"
        ),
        raison=(
            "Seuils de non-composite DEFINIS par la regle catalogue (PR #34840) "
            "et cites verbatim dans le detail : ils ne decrivent aucun etat du "
            "depot -- le perimetre reel d'une PR se mesure par "
            "check_pr_perimeter.py, pas par cette phrase."
        ),
    ),
    # #17636 volet 2, tranche serie Sudoku (re-mesure firsthand 2026-12-29 :
    # 53 compteurs sur 18 fichiers, chaque cellule flaguee lue). Aucune
    # occurrence n'est un etat du depot : constantes de domaine (grille 9x9,
    # dimensions des patterns humains, tables de verite du mini-Sudoku),
    # faits de donnees (puzzle temoin charge) ou resultats mesures sur
    # puzzle fixe et solveur deterministe. Supprimer le nombre retirerait
    # le propos, pas un compteur a resynchroniser.
    ArtifactExemption(
        path="MyIA.AI.Notebooks/Sudoku/Sudoku-02-DancingLinks-Python.ipynb",
        motif=re.compile(r"2N colonnes, N\^2 lignes"),
        raison=(
            "Dimensions de la matrice de couverture exacte du probleme "
            "N-Reines (2N colonnes, N^2 lignes) : mathematiques du modele, "
            "pas un etat du depot."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/Sudoku/Sudoku-03-Genetic-Python.ipynb",
        motif=re.compile(
            r"Puzzle facile avec 36 cellules vides|Chaque bloc 3x3 a 9 cellules|"
            r"~ 40 cellules fixes reparties dans 9 blocs"
        ),
        raison=(
            "36 cellules vides = propriete du puzzle temoin charge ; "
            "9 cellules = structure du bloc 3x3 ; ~40 fixes = ordre de "
            "grandeur de la methode par permutations de blocs."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/Sudoku/Sudoku-04-SimulatedAnnealing-Python.ipynb",
        motif=re.compile(r"Echange de 2 cellules non-fixees"),
        raison="Definition du voisinage du recuit simule : un echange de 2 cellules.",
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/Sudoku/Sudoku-06-AIMA-CSP-CSharp.ipynb",
        motif=re.compile(
            r"les 81 cellules|81 assignations|81 cellules remplies|"
            r"36 cellules vides sur 81|81/81 cellules"
        ),
        raison=(
            "81 = cellules de la grille 9x9 ; 36 vides / 45 imposees = fait "
            "du puzzle temoin AIMA ; 81 assignations, 0 backtrack = resultat "
            "mesure du MAC, deterministe sur ce puzzle fixe."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/Sudoku/Sudoku-07-Norvig-CSharp.ipynb",
        motif=re.compile(
            r"64 cellules à déduire au lieu de 36|20 cellules par cellule|"
            r"soit 20 cellules"
        ),
        raison=(
            "64 / 36 = cellules vides des grilles temoins (81 - 17, 81 - 45) ; "
            "20 = voisins d'une cellule, definition de la structure de peers."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/Sudoku/Sudoku-08-HumanStrategies-CSharp.ipynb",
        motif=re.compile(
            r"X-Wing \| 2 lignes ou|Y-Wing \| Chaîne de 3 cellules|"
            r"Swordfish \| Extension de X-Wing a 3 lignes|"
            r"Jellyfish \| Extension de X-Wing a 4 lignes|"
            r"exactement 2 colonnes\*\* dans \*\*2 lignes|"
            r"dans les 2 lignes, alors|"
            r"Swordfish \(3 lignes, 3 colonnes\) et le Jellyfish \(4 lignes|"
            r"les mêmes 2 cellules|Y-Wing utilisé 3 cellules|"
            r"Unique Rectangle\*\* : 4 cellules|"
            r"generalisant le X-Wing a 3 lignes et 3 colonnes|"
            r"de chacune de 3 lignes|"
            r"dans 23 fichiers C#"
        ),
        raison=(
            "Dimensions des patterns de strategies humaines (X-Wing 2, "
            "Swordfish 3, Jellyfish 4) : constantes du domaine ; 23 fichiers "
            "C# = fait sur le depot externe Sudoku.Human, pas sur ce depot."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/Sudoku/Sudoku-08-HumanStrategies-Python.ipynb",
        motif=re.compile(
            r"que dans deux cellules d'une même unité|les mêmes 2 cellules"
        ),
        raison="Definition de la technique Hidden Pair : deux valeurs, deux cellules.",
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/Sudoku/Sudoku-09-GraphColoring-CSharp.ipynb",
        motif=re.compile(r"sur 81 cellules|nombre total de cellules \(81\)"),
        raison="81 = sommets du graphe de coloration, c'est-a-dire cellules de la grille 9x9.",
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/Sudoku/Sudoku-11-Choco-CSharp.ipynb",
        motif=re.compile(r"36 cellules à déduire"),
        raison="36 = cellules vides du puzzle de validation partage avec Sudoku-06.",
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/Sudoku/Sudoku-12b-Z3-Linq2Z3-CSharp.ipynb",
        motif=re.compile(r"81 cellules, index"),
        raison="Grille 1D aplatissement de la grille 9x9 : 81 cellules par construction.",
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/Sudoku/Sudoku-13-SymbolicAutomata-CSharp.ipynb",
        motif=re.compile(
            r"chacune des 9 lignes d'une grille|3 cellules = \*\*6 variables|"
            r"2\^6 = 64 lignes|énumération exhaustive des 64 lignes|"
            r"\*\*64 lignes\*\* en \*\*90 nœuds\*\*, dénombre exactement les \*\*6 lignes valides\*\*|"
            r"énumération brute des 64 lignes|vraie ligne Sudoku \(9 cellules|"
            r"6 lignes valides"
        ),
        raison=(
            "Table de verite du mini-Sudoku a 3 cellules : 2^6 = 64 lignes, "
            "6 permutations valides ; resultats mesures identiques au jumeau "
            "Python, deterministes."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/Sudoku/Sudoku-13-SymbolicAutomata-Python.ipynb",
        motif=re.compile(
            r"table de verite de 64 lignes|les 6 lignes valides|"
            r"vraie ligne Sudoku \(9 cellules"
        ),
        raison=(
            "Table de verite du mini-Sudoku a 3 cellules : 64 lignes, 6 "
            "permutations valides ; resultat mesure deterministe."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/Sudoku/Sudoku-14-BDD-CSharp.ipynb",
        motif=re.compile(
            r"ligne de 9 cellules|Sudoku complet \(81 cellules\)|bloc 3x3 \(9 cellules"
        ),
        raison="9 cellules par ligne ou bloc 3x3, 81 pour la grille complete : geometrie du Sudoku.",
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/Sudoku/Sudoku-14-BDD-Python.ipynb",
        motif=re.compile(r"81 cellules de Sudoku|\(3 cellules, valeurs 1-3\)"),
        raison="81 cellules = grille complete ; 3 cellules = grille 3x3 de test.",
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/Sudoku/Sudoku-15-Infer-Python.ipynb",
        motif=re.compile(
            r"36 cellules a determiner|Chaque étape fixe 1 cellule|"
            r"modèle C# : 81 cellules|avec 6 cellules données"
        ),
        raison=(
            "36 cellules a determiner = fait du puzzle Easy charge ; 1 cellule "
            "par etape = parametre cells_per_iteration ; 81 = graphe complet ; "
            "6 cellules donnees = construction de la demonstration Hall."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/Sudoku/Sudoku-19-Lean-Propagation-Lean.ipynb",
        motif=re.compile(r"chaque portée a 9 cellules pour 9 valeurs"),
        raison="Hypothese pleine maison du theoreme capstone : 9 cellules pour 9 valeurs par portee.",
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/Sudoku/sudoku_lean/README.md",
        motif=re.compile(r"27 portées \(9 lignes · 9 colonnes · 9 blocs\)"),
        raison="27 portees = 9 lignes + 9 colonnes + 9 blocs : structure du Sudoku 9x9.",
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/Sudoku/assets/readme/MANIFEST.md",
        motif=re.compile(
            r"9 lignes × 9 colonnes|sur les 81 cellules|sur 81 cellules|"
            r"capté sur 81 cellules|1 sous-dossier, 6 fichiers|\(6/6 fichiers conservés"
        ),
        raison=(
            "Descriptions de figures (grille 9x9) et inventaire du MANIFEST "
            "lui-meme : pas des compteurs de carnet."
        ),
    ),
    # PR #35777 (carne 19 de la serie Riemann200, reecrit) : les mesures de ce
    # carnet portent sur un DEPOT EXTERNE epingle (constantterm/gln, commit
    # 2e2c0bf), dont la copie archivee au gisement est verifiee par empreinte
    # sha256 (controle H0). Aucun de ces chiffres ne derive avec CE depot :
    # les retirer de la prose detruirait la comparaison que le carnet fait
    # entre ce qu'il mesure lui-meme et ce que la page publie. Meme categorie
    # que l'exemption plby/HopfProblem plus haut.
    ArtifactExemption(
        path=(
            "MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/"
            "19-baez-post-millennium-1.ipynb"
        ),
        motif=re.compile(
            r"37 779 lignes|18 164 373 lignes|129 496 fichiers|516 lignes"
            r"|29 lignes|29\*\* lignes|779 lines|667 lines|000 000 lignes"
        ),
        raison=(
            "Mesures du depot EXTERNE epingle constantterm/gln (commit 2e2c0bf), "
            "relues sur la copie archivee au gisement et verifiees par empreinte "
            "sha256 (controle H0 du carnet) : elles ne derivent pas avec le depot "
            "CoursIA, et la prose doit pouvoir les opposer a ce que publie la "
            "page de verification. Motif etroit : les seuls nombres cites."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/README.md",
        motif=re.compile(r"37 779 lignes"),
        raison=(
            "Index de serie : meme mesure du depot externe epingle que dans le "
            "carnet, citee pour que le lecteur sache de quoi il parle."
        ),
    ),
    # Revue du 22/12 sur #33428 (commentaire 7938465099) : ces quatre tournures
    # chiffrees sont des CONSIGNES de redaction (gabarit de message, longueur
    # conseillee d'un exemple, ordre de grandeur illustratif, regle de
    # repetition d'un fait critique) -- pas un etat du depot. Le guard les
    # signalait avant #33428, qui les avait neutralisees ; la revue demande de
    # les retablir, d'ou ces exemptions motivees. Motifs etroits : la phrase
    # exacte, toute reecriture re-signale l'occurrence.
    ArtifactExemption(
        path="MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claw-Systems/docs/08-Multi-Bot-Coordination.md",
        motif=re.compile(r"<corps concis — 3 à 10 lignes max>"),
        raison=(
            "Longueur conseillee du corps d'un message de coordination dans le "
            "gabarit (3 a 10 lignes) : consigne de redaction, pas une mesure "
            "d'un artefact du depot. Tournure retablie par la revue du 22/12 "
            "(#33428)."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claude-Code/04-creation-code/demo-3-documentation/README.md",
        motif=re.compile(r"Exemple minimal fonctionnel en 5 lignes max\."),
        raison=(
            "Longueur conseillee de l'exemple Quick Start (5 lignes max) : "
            "consigne de redaction, pas une mesure d'un artefact du depot. "
            "Tournure retablie par la revue du 22/12 (#33428)."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claw-Systems/docs/00-Philosophie-Agentic-Engineering.md",
        motif=re.compile(r"Un humain qui lit un fichier de 1500 lignes scrolle"),
        raison=(
            "Ordre de grandeur illustratif pour un lecteur humain (un fichier "
            "de 1500 lignes), pas la taille mesuree d'un fichier du depot. "
            "Tournure retablie par la revue du 22/12 (#33428, point "
            "facultatif)."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claw-Systems/docs/00-Philosophie-Agentic-Engineering.md",
        motif=re.compile(r"un fait critique répété 3 fois dans 3 fichiers proches"),
        raison=(
            "Regle de redaction (un fait critique repete dans trois fichiers "
            "proches -- CLAUDE.md, MEMORY.md, rule file), pas un compte de "
            "fichiers du depot. Tournure retablie par la revue du 22/12 "
            "(#33428)."
        ),
    ),
    # Pages d'exploitation Maintenance (#4427) : mesures d'INCIDENT DATEES,
    # relevees sur un disque ou par un outil de recuperation a la date citee
    # dans la page. Elles ne derivent pas avec CoursIA -- un disque exFAT du
    # 2026-12-23, une analyse en lecture seule du 2026-12-23, un rsync de
    # recuperation du 2026-04-28 : ce sont les PIECES du recit, pas des
    # comptes d'artefacts du depot. Motifs etroits (nombre ET contexte) : une
    # reecriture re-signale l'occurrence. Meme classe que les mesures de la
    # page DarkSnail et de yang-mills ci-dessus.
    ArtifactExemption(
        path="MyIA.AI.Notebooks/GenAI/Vibe-Coding/docs/exploitation-disques.md",
        motif=re.compile(r"Les 570 000 fichiers occupaient 671 Gio"),
        raison=(
            "Mesure d'incident datee (2026-12-23, disque exFAT du siege ai-01) : "
            "contenu du disque tel que mesure ce jour-la, piece du raisonnement "
            "sur la taille de bloc ; pas un etat du depot CoursIA."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/GenAI/Vibe-Coding/docs/exploitation-disques.md",
        motif=re.compile(r"Une copie de 36 665 fichiers \(1,1 Gio de contenu\)"),
        raison=(
            "Second point de mesure du meme incident exFAT (2026-12-23) : petit "
            "jeu de fichiers dont l'espace occupe verifie le calcul par bloc ; "
            "mesure figee a cette date, pas un compte d'artefacts du depot."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/GenAI/Vibe-Coding/docs/exploitation-disques.md",
        motif=re.compile(r"a parcouru 701 746 fichiers et 94 547 index"),
        raison=(
            "Compte rendu d'une analyse de disque en lecture seule (2026-12-23), "
            "cite comme preuve que l'analyse avait deja eu lieu ; c'est un fait "
            "passe qui ne derive pas avec CoursIA."
        ),
    ),
    ArtifactExemption(
        path="MyIA.AI.Notebooks/GenAI/Vibe-Coding/docs/exploitation-redemarrages.md",
        motif=re.compile(r"112 Go, 552 037 fichiers r.cup.r.s"),
        raison=(
            "Bilan de la recuperation apres destruction d'un disque virtuel "
            "(2026-04-28) : decompte de la copie de l'epoque, figure dans le "
            "postmortem ; pas un decompte d'artefacts vivants du depot."
        ),
    ),
)

# ----------------------------------------------------------------------------
# Classe « machine » (#9434) -- durees absolues machine-dependantes
# ----------------------------------------------------------------------------
# Formes attrapees : « 24-127 ms », « ~144 ms », « 0.006 ms », « ~1.9 sec »,
# « 0.2 s », « 2 min ». Unite monolettre « s » (secondes) exige un espace
# avant elle pour eviter les collisions (suffixes, abreviations) ; les unites
# multilettres (ms/sec/min/...) tolerent un espace optionnel. Advisory : un FP
# residuel est acceptable, l'arbitrage est humain (cf angle-mort header).
#
# Note fix (#9434 angle-mort t2, incident ICT-21) : le lookbehind exclut « # »
# -- sinon un numero d'issue « #5101 s'en dérive » (cell26 ICT-21) etait matche
# comme la duree « 5101 s ». Idem pour toute reference « #NNNN » suivie d'un mot
# en s-/m-/ms/sec/min (144 occurrences repertoriees : issues, couleurs hex).
# Une vraie mesure « ~50 s » (precedee de ~, pas de #) reste capturee.
#
# Note fix (#9434 angle-mort t3) : le lookahead final exclut aussi les
# apostrophes (' et '). Sinon « s » (secondes) collidait avec le debut d'un
# verbe reflechi francais : « les annees 80 s'ecoulent », « 3 s'appliquent »
# etaient matches comme les durees « 80 s », « 3 s ». Une mesure reelle n'est
# JAMAIS suivie immediatement d'une apostrophe (toujours espace/fin/ponctuation) ;
# un « s' » est le debut de s'en/s'applique/s'etend, pas l'unite secondes. Les
# vraies mesures (« ~50 s sur GPU », « 12 s ») restent capturees.
MACHINE_RE = re.compile(
    r"(?<![\w.#])~?\d{1,6}(?:[.,]\d{1,3})?"
    r"(?:"
    r"\s?(?:ms|millisecondes?|sec(?:ondes?)?|min(?:utes?)?)"
    r"|\ss"
    r")"
    r"(?![\w\-'’-])",
    re.IGNORECASE,
)

# ----------------------------------------------------------------------------
# Classe « env » (#9434) -- versions de librairie / ecosystem / interprete
# ----------------------------------------------------------------------------
# Formes attrapees : « NumPy 2.4.2 », « JAX 0.4 », « Mathlib v4.31.0-rc1 »,
# « PyTorch 2.1.0 ». Une version en prose derive quand l'env monte ; elle doit
# etre portee par le fichier d'environnement (lean-toolchain, requirements,
# .csproj), pas par la prose. Liste curee des libs presentes dans le depot,
# interprete « Python » compris : sa version est une mesure env au meme titre.
#
# Note fix (#14314) : le separateur nom/version ne se limite plus a l'espace
# simple. Le critere 2 de #9434 (tableaux de regression env) presente la forme
# « | numpy | 2.2.6 | » : nom et version separes par « | », spans code
# « `numpy` `2.2.6` » compris (le nom ET la version peuvent etre trenchés).
# Le separateur tolere tout melange espace/pipeline/backtick -- c'est la forme
# reelle d'une ligne de tableau markdown. Un FP residuel (ligne de statistiques
# « | numpy | 2.2.6 | 0.1 | » voisine) est advisory, l'arbitrage est humain.
# Garde anti-FP (le mot le plus courant de la liste) : « X.Y (fois|×) » est un
# multiplicateur, pas une version citee -- « Python 2.5 fois plus rapide » ne
# doit pas matcher comme version d'interpreteur.
ENV_LIBS = (
    r"NumPy|Pandas|PyTorch|TensorFlow|Keras|scikit-learn|sklearn|SciPy|"
    r"Transformers|LangChain|spaCy|OpenCV|cv2|Matplotlib|Seaborn|NetworkX|"
    r"SymPy|PyMC|ArviZ|Statsmodels|XGBoost|LightGBM|ONNX|vLLM|fastembed|"
    r"jpype|Tweety|OpenSpiel|SemanticKernel|Mathlib|JAX|PyPhi|pyphi|Python"
)
ENV_RE = re.compile(
    r"\b(?:" + ENV_LIBS + r")[|`\s]+v?\d+(?:\.\d+){1,3}(?!\s*(?:fois\b|×))\b",
    re.IGNORECASE,
)

# ----------------------------------------------------------------------------
# Classe « stochastic » (#9434) -- valeurs non reproductibles sans seed
# ----------------------------------------------------------------------------
# Une mesure a virgule (>=2 decimales, signature d'un resultat numerique) co-
# occurrent avec un mot-clef de metrique stochastique sur la meme ligne. Pour
# un .ipynb, on n'accepte le signalement QUE si le carnet ne seme pas (aucun
# seed amont) ; un carnet seme est reproductible, le chiffre est legitime. Pour
# un .md isole (pas de cellule code amont a verifier), on signale en advisory
# en documentant l'incertitude. Heuristique conservatrice : un carnet avec un
# seed n'importe ou est suppose reproductible.
STOCHASTIC_KW_RE = re.compile(
    r"\b(?:fitness|accuracy|pr[eé]cision|score|scores|loss|perte|pertes|"
    r"rendement|f1|wer|bleu|entropy|entropie|exactitude|rappel|recall|"
    r"auc|roc|moyenne|moyen)\b",
    re.IGNORECASE,
)
STOCHASTIC_NUM_RE = re.compile(r"(?<![\w.#])~?\*{0,2}\d{1,6}\.\d{2,}\*{0,2}(?![\w])")
SEED_RE = re.compile(
    r"(?:np\.random\.seed|numpy\.random\.seed|random\.seed|"
    r"torch\.manual_seed|tf\.random\.set_seed|jax\.random\.PRNGKey|"
    r"random_state\s*=|seed\s*=\s*\d|rng\s*=\s*\d)",
    re.IGNORECASE,
)

# ----------------------------------------------------------------------------
# Classe « structural » (#9434) -- speedup deterministe par taille (LEGITIME)
# ----------------------------------------------------------------------------
# Formes attrapees : « 2.78e24x », « 2.78e24 », « 4x », « 1,5x ». C'est l'ordre
# de grandeur d'un speedup fixe par la taille du probleme : deterministe, ne
# derive pas. Explicitement EXCLU du signalement (header taxonomie #9434) ;
# ne figure que sur demande explicite ``--class structural``, en banniere LEGITIME.
#
# Note fix (#9434 angle-mort t1) : la forme « 2.78e24x » (notation scientifique
# SUIVIE du suffixe 'x', PR #9427 App-11-Picross-Python) n'etait PAS attrapee par
# l'alternance originale ``(?:e\d+|x)`` : apres avoir consomme « e24 », le
# ``\b`` echouait car le 'x' suivant est un caractere mot. La branche est
# desormais ``(?:e\d+x?|x)`` : la notation scientifique peut etre suivie d'un
# 'x' optionnel. Les dimensions WxH (ex. « 100x100 », « 1280x720 ») restent
# exclues : le ``\b`` apres le premier 'x' echoue (suivi d'un chiffre).
STRUCTURAL_RE = re.compile(
    r"(?<![\w.#])~?\d+(?:[.,]\d+)?(?:e\d+x?|x)\b",
    re.IGNORECASE,
)

# Classes reconnues par --class. L'ordre sert seulement a l'affichage.
CLASS_CHOICES = ("artifact", "machine", "env", "stochastic", "structural", "all")
# Classes flaggables (peuvent faire echouer en --strict). « structural » exclu.
FLAGGABLE = ("artifact", "machine", "env", "stochastic")


def _resolve_classes(klass: str) -> tuple[set[str], bool]:
    """Rend (ensemble de classes a detecter, est_purement_structural)."""
    if klass == "all":
        return set(FLAGGABLE), False
    if klass == "structural":
        return {"structural"}, True
    return {klass}, False


# Une ligne de diff .ipynb qui ouvre un champ JSON autre que "source" est une
# metadonnee machine-ecrite, pas de la prose.
JSON_KEY_RE = re.compile(r'"(?!source")[A-Za-z_][A-Za-z0-9_]*"\s*:')

# Blocs generes : le catalogue a le droit de porter des chiffres, c'est son role.
GENERATED_MARKERS = ("CATALOG-STATUS", "COURSE_CATALOG.generated")

# Pacing pedagogique : un « ### Durée estimée : X minutes » (ou son pendant ASCII
# « Duree estimee : X minutes ») dans une cellule markdown reflete l'effort
# demande a l'etudiant, pas une mesure machine. Le scanner FP sur l'unite
# « minutes » des qu'elle apparait dans ce contexte. Arbitrage jsboige 14:05:37Z
# sur #9434 : TN structurel/pédagogique, HORS scope drainage, à GARDER. Ligne
# entiere exoneree de la classe ``machine`` : la presence du motif (avec ou sans
# « : » final, entre « ** ** » ou en tete H2/H3 suivant le prefixe) bascule la
# ligne en TN. Les vraies wall-clock measures (sans le mot-cle pacing) restent
# capturees.
#
# Note fix (#9434 angle-mort t4) : la cle d'exemption est le mot-cle
# « (?:Durée|Duree) + estimée? » (avec ou sans accent, en ASCII ou UTF-8). Le
# suffixe (:, **, espace) est optionnel, le mot-cle seul suffit. L'exemption
# est ligne-complet : un « env. 5 min » isole (sans le mot-cle) reste flague.
# Cf test_machine_re_exempts_student_pacing_lines.
STUDENT_PACING_RE = re.compile(
    r"(?:Dur[ée])e\s+estim[ée]e?",
    re.IGNORECASE,
)

# Hors perimetre. `.claude` est le harnais (regles, memoires d'agents, plans,
# worktrees d'autres sessions) : ce n'est pas de la prose livree a un etudiant,
# et il y cite legitimement des seuils chiffres (« > 3000 lignes »).
SKIP_PARTS = (
    ".claude",
    ".lake",
    "node_modules",
    ".git",
    "_peters",
    "foundry-lib/lib",
    ".pytest_cache",
    "bin",
    "obj",
    "tmp",  # gitignore:582 -- scratch d'execution, pas du contenu livre
)

# Le catalogue genere porte des chiffres : c'est exactement son role.
SKIP_NAME_PREFIXES = ("COURSE_CATALOG.generated",)

# Un fichier qui se declare genere a le droit de porter des chiffres : c'est
# precisement le motif vise (« les donnees quantitatives sont tenues par le
# CI »). L'exemption n'est donc pas une liste de noms a maintenir, mais la
# presence d'un generateur proprietaire, declaree en tete de fichier.
GENERATED_HEADER_RE = re.compile(
    r"fichier\s+g[eé]n[eé]r[eé]"
    r"|ne\s+pas\s+[eé]diter\s+[aà]\s+la\s+main"
    r"|n'est\s+pas\s+maintenu\s+[aà]\s+la\s+main"
    r"|do\s+not\s+edit\s+(?:this\s+file\s+)?(?:by\s+hand|manually)"
    r"|auto(?:matically)?[-\s]generated",
    re.IGNORECASE,
)


def _declares_generated(text: str) -> bool:
    """Vrai si l'en-tete revendique un generateur proprietaire."""
    return pcf.declares_generated(text)


def _skipped(path: Path) -> bool:
    if any(part in SKIP_PARTS for part in path.parts):
        return True
    return path.name.startswith(SKIP_NAME_PREFIXES)


def _iter_markdown_sources(nb_path: Path):
    """Rend (index_cellule, source) pour les seules cellules markdown."""
    try:
        nb = json.loads(nb_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return
    for idx, cell in enumerate(nb.get("cells", [])):
        if cell.get("cell_type") != "markdown":
            continue
        src = cell.get("source", "")
        if isinstance(src, list):
            src = "".join(src)
        yield idx, src


def _notebook_is_seeded(nb_path: Path) -> bool:
    """Vrai si le carnet seme (une cellule code contient un seed).

    Heuristique conservatrice : un seed n'importe ou dans le carnet rend le
    resultat reproductible, donc la mesure stochastique est legitime.
    """
    try:
        nb = json.loads(nb_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return False  # indetermine -> on ne supprime pas le signalement
    for cell in nb.get("cells", []):
        if cell.get("cell_type") != "code":
            continue
        src = cell.get("source", "")
        if isinstance(src, list):
            src = "".join(src)
        if SEED_RE.search(src):
            return True
    return False



def _findings_in_text(
    text: str, location: str, classes: set[str], path: str | None = None
) -> list[tuple[str, str, str]]:
    """Rend [(location, classe, snippet)] pour les classes demandees.

    Le CONSTAT lui-même vit dans le module pur `prose_claims_findings` : il
    reçoit le texte, les classes et l'allowlist motivée, et rend les constats.
    L'organe ne fait que TOURNER la table d'exemptions -- une table de
    decisions humaines, pas un constat -- et le chemin du fichier.

    ``path`` (defaut : la partie fichier de ``location``, qui porte un suffixe
    `` MD[<i>]`` pour une cellule de carnet) selectionne les exemptions motivees
    de la classe ``artifact`` (cf ARTIFACT_EXEMPTIONS).
    """
    return pcf.findings_in_text(
        text, location, classes, exemptions=ARTIFACT_EXEMPTIONS, path=path
    )


# Racine du depot PORTANT cet organe : les exemptions de ``ARTIFACT_EXEMPTIONS``
# sont ecrites depuis cette racine-la, pas depuis le perimetre scanne (#24587).
_REPO_ROOT = Path(__file__).resolve().parents[2]


def _scan_rel(path: Path, root: Path, repo_root: Path | None) -> str:
    """Chemin rendu par le scan : relatif au DEPOT quand il y est rattachable.

    Les exemptions declarees par ``ArtifactExemption.path`` sont ecrites depuis la
    racine du depot. Sous ``--root <sous-arbre>``, un chemin relatif a la racine
    *scannee* n'apparie donc plus aucune entree : l'exemption vivante ne
    s'appliquait plus, et le compteur pourtant arbitre etait re-signale (#24587).
    Le chemin rendu est donc celui du depot, et le chemin relatif au scan ne sert
    que de repli pour un arbre qui n'appartient pas au depot (fixture, copie).
    """
    if repo_root is not None and repo_root != root:
        try:
            return path.resolve().relative_to(repo_root).as_posix()
        except (OSError, ValueError):
            pass
    return path.relative_to(root).as_posix()


def scan_all(
    root: Path, classes: set[str], repo_root: Path | None = None
) -> list[tuple[str, str, str]]:
    """Rend les constats du STOCK : tous les fichiers du perimetre scanne.

    L'organe PARCOURT le depot et LIT les fichiers ; le CONSTAT ligne a ligne
    vit dans le module pur.
    """
    findings: list[tuple[str, str, str]] = []

    for nb in root.rglob("*.ipynb"):
        if _skipped(nb):
            continue
        rel = _scan_rel(nb, root, repo_root)
        # stochastic : un carnet seme est reproductible -> on ne signale pas
        # cette classe pour lui (les autres classes restent actives).
        eff_classes = set(classes)
        if "stochastic" in eff_classes and _notebook_is_seeded(nb):
            eff_classes = eff_classes - {"stochastic"}
        for idx, src in _iter_markdown_sources(nb):
            findings += _findings_in_text(src, f"{rel} MD[{idx}]", eff_classes)

    for md in root.rglob("*.md"):
        if _skipped(md):
            continue
        rel = _scan_rel(md, root, repo_root)
        try:
            text = md.read_text(encoding="utf-8")
        except OSError:
            continue
        if _declares_generated(text):
            continue
        # Neutralise les blocs generes delimites par des marqueurs.
        text = pcf.neutralize_catalog_block(text)
        # Pour un .md isole, on n'a pas de cellule code amont a verifier : on
        # garde stochastic en advisory (incertitude documentee, pas de gate seed).
        findings += _findings_in_text(text, rel, classes)

    return findings


# Ouverture d'un bloc `outputs` dans un notebook pretty-print. Le `\s*$` final
# est load-bearing : `"outputs": []` (cellule jamais executee) se referme sur sa
# propre ligne, l'ouvrir ferait avaler tout le reste du fichier.
OUTPUTS_OPEN_RE = re.compile(r'^(\s*)"outputs"\s*:\s*\[\s*$')

# Un bloc "source" ouvre sur sa propre ligne : `"source": [` (un tableau vide
# ou mono-ligne ne colle pas au motif et n'ouvre rien, comme `"outputs": []`).
SOURCE_OPEN_RE = re.compile(r'^(\s*)"source"\s*:\s*\[\s*$')

# Type de la cellule courante : le "source" d'une cellule code est du code
# (region non-prose), celui d'une cellule markdown est LA prose visee.
CELL_TYPE_RE = re.compile(r'^\s*"cell_type"\s*:\s*"(\w+)"')

# En-tete de hunk : `@@ -<a>[,<b>] +<c>[,<d>] @@`. Seul <c> (numero de depart dans
# le fichier NOUVEAU) nous interesse -- c'est lui qui ancre la numerotation.
HUNK_RE = re.compile(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,\d+)? @@")


def _ipynb_non_prose_lines(rel: str) -> set[int]:
    """Lignes (1-based) situees dans une region NON-PROSE d'un notebook.

    L'organe LIT le fichier (c'est sa mesure) ; la CARTE des regions non-prose
    est un constat pur, elle vit dans le module.
    """
    try:
        text = Path(rel).read_text(encoding="utf-8", errors="replace")
    except OSError:
        return set()
    return pcf.non_prose_lines(text)


class DiffUnreadable(RuntimeError):
    """git diff n'a pas produit de diff exploitable (rc != 0, binaire absent, timeout).

    Un organe injoignable n'est pas une ardoise propre (#20194) : jamais de
    ``[OK]`` sur un diff non mesure.
    """


def scan_diff(diff_range: str, classes: set[str]) -> list[tuple[str, str, str]]:
    """Ne juge que les lignes AJOUTEES : le stock existant ne fait pas echouer.

    ``--ignore-cr-at-eol`` (#25090) : un diff EOL-pur (renormalisation
    CRLF -> LF d'un fichier existant) reecrit chaque ligne du fichier, et
    git les rend toutes comme ajoutees -- le garde jugerait alors des
    compteurs PRE-EXISTANTS comme s'ils venaient d'etre ecrits. Le drapeau
    rend le diff neutre en contenu invisible, ce qu'il est.

    Leve :class:`DiffUnreadable` quand git ne resout pas la plage -- l'echec
    d'infrastructure ne se confond pas avec un diff propre.

    L'organe MESURE (git, les fichiers) ; le module pur DECIDE de ce qui est
    de la prose, et de ce qui est un constat.
    """
    try:
        proc = subprocess.run(
            ["git", "diff", "--unified=0", "--ignore-cr-at-eol", diff_range],
            capture_output=True, text=True, encoding="utf-8", errors="replace",
            timeout=180, check=False,
        )
    except (OSError, subprocess.SubprocessError) as exc:
        raise DiffUnreadable(f"git diff a echoue : {exc}") from exc
    if proc.returncode != 0:
        detail = (proc.stderr or "").strip().splitlines()
        hint = detail[-1] if detail else "sortie d'erreur vide"
        raise DiffUnreadable(f"git diff rc={proc.returncode} : {hint}")
    diff = proc.stdout

    findings: list[tuple[str, str, str]] = []
    generated_cache: dict[str, bool] = {}
    non_prose_cache: dict[str, set[int]] = {}

    def _is_generated_file(rel: str) -> bool:
        if rel not in generated_cache:
            try:
                head = Path(rel).read_text(encoding="utf-8", errors="replace")
                generated_cache[rel] = _declares_generated(head)
            except OSError:
                generated_cache[rel] = False
        return generated_cache[rel]

    def _is_non_prose(rel: str, ln: int) -> bool:
        if rel not in non_prose_cache:
            non_prose_cache[rel] = _ipynb_non_prose_lines(rel)
        return ln in non_prose_cache[rel]

    # Pour le mode diff, la verification seed par carnet est couteuse et le
    # contrat CI ne demande que la classe artifact par defaut : on applique le
    # gate seed stochastic seulement en --all (scan_all). En diff, stochastic
    # reste advisory brut (incertitude documentee).
    for rel, ln, text in pcf.added_lines(diff):
        if _skipped(Path(rel)):
            continue
        if rel.endswith(".md") and _is_generated_file(rel):
            continue
        # La charge utile d'une SORTIE et le SOURCE d'une cellule CODE
        # ressemblent a s'y meprendre a de la prose : le premier est le
        # compte-rendu d'une cellule *code* qui compte et affiche, le second
        # est du code -- docstrings et commentaires compris --, et la doctrine
        # de l'en-tete declare les deux legitimes ("On ne la regarde pas.").
        # Le filtre ligne-a-ligne ne peut pas les attribuer a un type de
        # cellule ; la carte par fichier, si.
        if rel.endswith(".ipynb"):
            if _is_non_prose(rel, ln):
                continue
            # Dans un .ipynb, seule une valeur de "source" est de la prose.
            # Les champs de metadonnees ("notes": "... 14/14 cells executed.",
            # ecrit par le populateur metadata.cost) sont machine-ecrits : ils
            # portent legitimement des chiffres et ne derivent pas en prose.
            if not pcf.is_ipynb_prose_line(text):
                continue
        findings += _findings_in_text(text, rel, classes)

    return findings


def _emit_grouped(findings: list[tuple[str, str, str]], strict: bool, structural_only: bool) -> int:
    """Sortie multi-classes : une section par classe, ou banniere LEGITIME."""
    if structural_only:
        # structural est legitime (speedup deterministe) : on inventorie sans signaler.
        if not findings:
            print("[OK] classe structural : aucun speedup deterministe en prose.")
            return 0
        by_file = pcf.group_by_file(findings)
        print(
            f"[LEGITIME -- structural] {len(findings)} speedup(s) deterministe(s) en "
            f"prose, {len(by_file)} fichier(s). Exclus du signalement (ne derive pas). :\n"
        )
        for path in sorted(by_file):
            preview = ", ".join(sorted(set(by_file[path]))[:6])
            print(f"  {path}  ({len(by_file[path])})  {preview}")
        return 0  # structural ne fait jamais echouer

    if not findings:
        print("[OK] aucun compteur quantitatif en prose (classe(s) demandee(s)).")
        return 0

    # Regroupe les findings par classe, puis par fichier dans chaque classe.
    by_class = pcf.group_by_class(findings)

    total = len(findings)
    label = "REFUS" if strict else "ADVISORY"
    classes_hdr = "/".join(by_class.keys())
    print(f"[{label}] {total} compteur(s) quantitatif(s) en prose ({classes_hdr}), {len(by_class)} classe(s) :\n")
    for klass in (k for k in FLAGGABLE if k in by_class):  # ordre stable
        files = by_class[klass]
        nclass = sum(len(v) for v in files.values())
        print(f"=== [{klass}] {nclass} compteur(s), {len(files)} fichier(s) ===")
        for path in sorted(files):
            preview = ", ".join(sorted(set(files[path]))[:6])
            print(f"  {path}  ({len(files[path])})  {preview}")
        print()

    print(
        "Les donnees quantitatives sont tenues par le CI, pas par la prose "
        "(#9377 compteurs d'artefacts, #9434 mesures non reproductibles).\n"
        "Supprimer la mesure, garder le predicat : `(140 lignes, 0 sorry)` -> `(0 sorry)`."
    )
    return 1 if strict else 0


def _emit_legacy(findings: list[tuple[str, str, str]], strict: bool) -> int:
    """Sortie mono-classe artifact (format d'origine, contrat CI preserve)."""
    if not findings:
        print("[OK] aucun compteur quantitatif en prose.")
        return 0

    by_file = pcf.group_by_file(findings)

    label = "REFUS" if strict else "ADVISORY"
    print(f"[{label}] {len(findings)} compteur(s) quantitatif(s) en prose, {len(by_file)} fichier(s) :\n")
    for path in sorted(by_file):
        snippets = by_file[path]
        preview = ", ".join(sorted(set(snippets))[:6])
        print(f"  {path}  ({len(snippets)})  {preview}")

    print(
        "\nLes donnees quantitatives sont tenues par le CI, pas par la prose (issue #9377)."
        "\nSupprimer la mesure, garder le predicat : `(140 lignes, 0 sorry)` -> `(0 sorry)`."
    )
    return 1 if strict else 0


def _exemption_audit(
    root: Path, repo_root: Path | None = None
) -> tuple[list[tuple[ArtifactExemption, int]], list[ArtifactExemption]]:
    """Rend (exemptions vivantes avec le nombre de compteurs couverts, perimees).

    « Vivante » veut dire : le motif matche encore ET il couvre au moins un
    compteur que COUNT_RE aurait flague. Un motif qui matche sans couvrir de
    compteur ne protege rien non plus : il est perime au meme titre.

    ``root`` est le perimetre SCANNE, pas forcement le depot. Sous
    ``--root <sous-arbre>``, ``root / exemption.path`` ne designe aucun fichier
    de l'allowlist (les chemins sont ecrits depuis la racine du depot) : les 12
    entrees se lisaient perimees, avec pour consigne de les retirer -- 100 % de
    faux positifs (#24587). Une declaration se juge donc contre le fichier
    qu'elle NOMME : ``root`` d'abord (depot entier, arbre de test), puis
    ``repo_root`` quand le scan est borne. Un fichier introuvable dans les deux
    reste perime : c'est la seule peremption que cet audit puisse conclure.
    """
    live: list[tuple[ArtifactExemption, int]] = []
    stale: list[ArtifactExemption] = []
    bases = [root] if repo_root in (None, root) else [root, repo_root]
    for exemption in ARTIFACT_EXEMPTIONS:
        text: str | None = None
        for base in bases:
            try:
                text = (base / exemption.path).read_text(encoding="utf-8")
            except OSError:
                continue
            break
        if text is None:
            stale.append(exemption)
            continue
        covered = 0
        for line in text.splitlines():
            spans = [m.span() for m in exemption.motif.finditer(line)]
            if not spans:
                continue
            covered += sum(
                1
                for m in COUNT_RE.finditer(line)
                if any(start <= m.start() and m.end() <= end for start, end in spans)
            )
        if covered:
            live.append((exemption, covered))
        else:
            stale.append(exemption)
    return live, stale


def _report_exemptions(root: Path, repo_root: Path | None = None) -> None:
    """Restitue l'allowlist en ``--all`` : ce qu'elle couvre, et ce qui est mort.

    Jamais un echec : le stock ne fait rougir aucune PR (#17636). Ce qui est
    rendu visible, c'est la DECISION -- et son eventuelle peremption, qui sans
    cette ligne se lirait comme une exemption encore vivante. La peremption se
    juge contre le fichier nomme, jamais contre le perimetre scanne (#24587).
    """
    if not ARTIFACT_EXEMPTIONS:
        return
    live, stale = _exemption_audit(root, repo_root)
    if live:
        total = sum(n for _exemption, n in live)
        print(
            f"\n[ALLOWLIST] {len(live)} exemption(s) motivee(s) de la classe artifact, "
            f"{total} compteur(s) couvert(s) :"
        )
        for exemption, covered in live:
            print(f"  {exemption.path}  ({covered})  {exemption.motif.pattern}")
            print(f"    pourquoi : {exemption.raison}")
    if stale:
        print(
            f"\n[ALLOWLIST-PERIMEE] {len(stale)} entree(s) ne couvre(nt) plus aucun "
            f"compteur -- retirer l'entree : une decision morte se lit comme une "
            f"decision vivante."
        )
        for exemption in stale:
            print(f"  {exemption.path}  {exemption.motif.pattern}")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--all", action="store_true", help="inventaire complet du stock (suivi #9377/#9434)")
    g.add_argument("--diff", metavar="RANGE", help="ne juge que les lignes ajoutees (ex: origin/main...HEAD)")
    ap.add_argument(
        "--class",
        dest="klass",
        default="artifact",
        choices=CLASS_CHOICES,
        help="classe a auditer (defaut: artifact=#9377 ; machine/env/stochastic=#9434 ; "
             "structural=legitime-exclu ; all=toutes les flaggables)",
    )
    ap.add_argument("--strict", action="store_true", help="rc=1 sur finding (defaut : advisory, rc=0)")
    ap.add_argument("--root", default=".", help="racine du depot")
    args = ap.parse_args()

    classes, structural_only = _resolve_classes(args.klass)
    scan_root = Path(args.root).resolve()

    if args.all:
        findings = scan_all(scan_root, classes, repo_root=_REPO_ROOT)
    else:
        try:
            findings = scan_diff(args.diff, classes)
        except DiffUnreadable as exc:
            # #20194 : le check-run CI doit distinguer « diff propre » (rc=0,
            # [OK]) de « diff non mesurable » -- jamais le meme verdict.
            print(f"[NON-MESURABLE] {exc}", file=sys.stderr)
            print("[NON-MESURABLE] diff non mesurable : aucune conclusion de "
                  "proprete n'est valable (#20194).")
            return 2

    # Format legacy exact pour la classe artifact seule (contrat CI : --diff sans --class).
    if args.klass == "artifact":
        rc = _emit_legacy(findings, args.strict)
    else:
        rc = _emit_grouped(findings, args.strict, structural_only)

    # L'allowlist ne se relit qu'en inventaire : en mode --diff, un fichier non
    # touche par la PR n'est pas "perime", il est simplement hors champ.
    if args.all and "artifact" in classes:
        _report_exemptions(scan_root, repo_root=_REPO_ROOT)

    return rc


if __name__ == "__main__":
    sys.exit(main())
