# -*- coding: utf-8 -*-
"""Comparatif des corpus d'humour publies depuis 2023 (#20301).

Ce module **consomme** l'organe de droits ``ict/corpus_registry.py``
(#26911) : il ne redclare ni licence, ni conditions, ni redistribution,
ni provenance. Une seule forme de « candidat a corpus » existe dans la
serie : la dataclass ``CorpusCandidat`` de l'organe, avec ses quatre
champs de droits et leurs sources.

Ce que le comparatif ajoute, et que l'organe ne porte pas :

* la **grille** du premier comparatif du 20/11/2026 (taille, langue,
  licence, granularite, controles non humoristiques) ;
* le **census** mesure sur l'API HuggingFace le 30/11/2026 ;
* les **candidats 2023+**, absents du registre de l'organe (qui date du
  16/11/2026 et porte les sondes ICT, pas le remplacement du corpus
  d'humour) ;
* la **recommandation**, avec la porte de licence de chaque candidat.

La **porte** de telechargement n'est pas declaree a cote des droits : elle
en est **derivee** (:func:`porte_de`). Une porte et un droit qui
divergent, ce serait deux etats.

Rien n'est telecharge : ce module est un registre de decisions, il ne
charge aucun corpus et n'ecrit rien sur disque.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any

from .corpus_registry import (
    ACCES_TELECHARGEMENT,
    CANDIDATS,
    LONGUEUR_MAX_CHAMP,
    CorpusCandidat,
    par_cle as par_cle_organe,
)

# --------------------------------------------------------------------------- #
# Grille de comparaison
# --------------------------------------------------------------------------- #

#: Axes de la grille, dans l'ordre du premier comparatif du 20/11/2026.
GRILLE: tuple[str, ...] = (
    "taille",
    "langue",
    "licence",
    "granularite",
    "controles_non_humoristiques",
)

#: Axe que le corpus porte. Un corpus image ne porte pas la typologie
#: textuelle pun/sociale/topical : le dire explicitement vaut mieux qu'un
#: prefixe de prose qu'un lecteur devrait interpreter.
AXE_TEXTE = "texte"
AXE_IMAGE = "image"
AXES = (AXE_TEXTE, AXE_IMAGE)

#: Porte de telechargement. Ce sont des **verdicts**, pas des etats
#: d'avancement : une porte fermee ne s'ouvre pas par un contournement
#: (regle F : reparer, jamais contourner).
PORTE_OUVERTE = "ouverte"
PORTE_FERMEE = "fermee"
PORTE_GATED = "gated"
PORTE_SUR_DEMANDE = "sur_demande"
STATUTS_PORTE = (PORTE_OUVERTE, PORTE_FERMEE, PORTE_GATED, PORTE_SUR_DEMANDE)

#: Cle du corpus de reference dans l'organe de droits. C'est le corpus en
#: service sur ICT-35, et le point de comparison que le Concern du
#: mainteneur interroge.
BASELINE = "CreativeLang/ColBERT_Humor_Detection"

#: Cle du meme corpus dans la grille du comparatif (le nom de l'organe
#: ne dit rien de sa granularite ni de ses controles).
BASELINE_GRILLE = "colbert-200k"


def typologie_canonique() -> tuple[str, ...]:
    """Les types de mecanique comique, charges depuis ``ict/humor_typology``.

    L'organe tire sa typologie de ``GameTheory/humour_banc/humour_typology.json``
    (extraction #20316) : la lire ici, c'est obeir a la source de verite ;
    la recopier ici, ce serait creer un second etat susceptible de diverger.

    L'import est **differe** : ``ict.humor_typology`` tire ``numpy`` et
    l'organe GameTheory, que le comparatif n'a pas besoin pour etre lu.
    """
    from .humor_typology import TYPES

    return tuple(TYPES)


# --------------------------------------------------------------------------- #
# Candidats 2023+ -- memes objets de droits que l'organe
# --------------------------------------------------------------------------- #

_HF = "https://huggingface.co/datasets/{cle}"
_HF_API = "https://huggingface.co/api/datasets/{cle}"
_GISEMENT = (
    "G:\\Mon Drive\\MyIA\\IA\\Bibliographie IA\\MachineLearning\\Computational Humor"
)

#: Racine du gisement bibliographique partage, au-dessus du rayon
#: ``Computational Humor``. C'est l'**ancetre** de toutes les archives citees
#: par le comparatif : le control de forme s'y accroche, sans jamais
#: supposer que le volume soit monte.
RACINE_GISEMENT = "G:\\Mon Drive\\MyIA\\IA\\Bibliographie IA"

#: Les candidats publies depuis 2023, absents du registre de l'organe.
#: Ils sont des ``CorpusCandidat`` : memes champs de droits, memes sources,
#: meme vocabulaire de statut. Seule la grille (granularite, controles,
#: axe, apport) est portee par :data:`GRILLE_LIGNES`.
CANDIDATS_2023: tuple[CorpusCandidat, ...] = (
    CorpusCandidat(
        cle="kreimanlab/HumorDB",
        nom="HumorDB — 3 542 images, 1 271 paires minimalement contrastives",
        url=_HF.format(cle="kreimanlab/HumorDB"),
        licence="cc-by-4.0",
        licence_source=(
            "Carte HF (front-matter `license: cc-by-4.0`, `gated` = false) ; "
            "depot GitHub kreimanlab/HumorDB, fichier LICENSE de 18 650 octets "
            "(Creative Commons Attribution 4.0 International, lu en entier)"
        ),
        conditions=(
            "CC BY 4.0 : attribution obligatoire (auteurs, source, licence) et "
            "mention des modifications. Les images qui ne sont pas open-source "
            "sont liees a leurs sources d'origine, dont la liste est portee par "
            "all_image_links.csv."
        ),
        redistribution=(
            "Autorisee avec attribution. Le corpus pese 327 Mo : aucune copie "
            "dans le depot, telechargement a l'execution."
        ),
        langue="en (visuel : le corpus ne porte pas de texte d'humour)",
        provenance=(
            "3 542 images de cartoons (1 771 drôles / 1 771 non drôles) dont "
            "1 271 paires minimalement contrastives ; 6 a 8 notes par image, "
            "note de funniness graduee de 1 a 10."
        ),
        provenance_source=(
            "Carte HF (features et splits) ; depot GitHub (README, mod2org.csv) ; "
            "publication archivee au gisement partage"
        ),
        taille_lignes=3542,
        taille_source=(
            "Carte HF, dataset_info : train 2 136 / validation 703 / test 706, "
            "download_size 327 221 375 octets ; mesure du 2026-11-30"
        ),
        statut="candidat",
        motif=(
            "Droits etablis et lus a la source, porte ni fermee ni gated : c'est "
            "le seul corpus 2023+ dont la structure de paires minimalement "
            "contrastives est analogue a celle d'ict/humor_pairs.py. Mais il "
            "est visuel : il n'est pas un substitut du corpus textuel pour la "
            "typologie pun/sociale/topical."
        ),
        acces=ACCES_TELECHARGEMENT,
        publication_archivee=(
            _GISEMENT
            + "\\2024 - Jain et al - HumorDB Can AI Understand Graphical Humor "
            "(arXiv 2406.13564).pdf"
        ),
    ),
    CorpusCandidat(
        cle="MichiganNLP/Chumor",
        nom="Chumor 2.0 — 1 951 blagues chinoises et leurs explications",
        url=_HF.format(cle="MichiganNLP/Chumor"),
        licence="mit",
        licence_source=(
            "Carte HF (front-matter `license: mit`, `cardData.license` = mit) ; "
            "`gated` = auto"
        ),
        conditions=(
            "MIT declaree sur la carte, mais le depot est `gated=auto` : l'acces "
            "suppose l'acceptation de la condition de non-divulgation des "
            "exemples en clair ou en image."
        ),
        redistribution=(
            "Non etablie tant que la condition de non-divulgation n'est pas "
            "acceptee."
        ),
        langue="zh",
        provenance=(
            "1 951 blagues chinoises ; pour chacune, une explication de l'humour "
            "redigee par 5 locuteurs natifs (accord inter-annotateurs 61,4 %)."
        ),
        provenance_source=(
            "Carte HF (features et splits) ; publication archivee au gisement "
            "partage ; le depot GitHub cite par la carte (dnaihao/Chumor-dataset) "
            "n'est plus joignable"
        ),
        taille_lignes=1951,
        taille_source=(
            "Carte HF, dataset_info : splits train/test, fichier test.tsv de "
            "1 608 051 octets ; mesure du 2026-11-30"
        ),
        statut="a-verifier",
        motif=(
            "Tache d'explication, pas de detection : le corpus evalue la "
            "comprehension d'une explication d'humour et n'a pas de controles "
            "non humoristiques. Corpus chinois : la typologie pun/sociale/topical "
            "devrait etre reetalonnee sur des exemples chinois."
        ),
        acces=ACCES_TELECHARGEMENT,
        publication_archivee=(
            _GISEMENT + "\\2024 - He et al - Chumor 2.0 (arXiv 2412.17729).pdf"
        ),
    ),
    CorpusCandidat(
        cle="Standup4AI/dataset",
        nom="StandUp4AI — 3 617 videos de stand-up, rire etiquete au mot",
        url="https://github.com/Standup4AI/dataset",
        licence="other",
        licence_source=(
            "API GitHub /repos/Standup4AI/dataset : `license` = null ; "
            "GET /repos/Standup4AI/dataset/license repond 404 ; le .gitignore "
            "du depot exclut l'entree `dataset` ; README : 'Dataset available "
            "on demand (research purposes only)'"
        ),
        conditions=(
            "Non etablies : aucune licence declaree au depot de distribution, "
            "corpus exclu du depot par .gitignore, distribution sur demande et "
            "pour la recherche seulement. La licence CC BY 4.0 du papier "
            "(arXiv 2505.18903) ne se transfere pas au corpus."
        ),
        redistribution="Non etablie : ni licence, ni accord de redistribution.",
        langue="en, fr, es, it, pt, hu, cz (7 langues)",
        provenance=(
            "3 617 videos de stand-up (334,2 h, 2 887 402 mots) transcriptionnees ; "
            "le rire est etiquete au mot qui le precede (128 194 labels). La leg "
            "francaise compte 652 videos (86,0 h, 814 727 mots, 26 789 labels)."
        ),
        provenance_source=(
            "Publication archivee au gisement partage (Table 1) ; depot GitHub "
            "(README, .gitignore)"
        ),
        taille_lignes=3617,
        taille_source=(
            "Publication archivee, Table 1 : Total MLing 3 617 videos / 334,2 h / "
            "2 887 402 mots ; mesure du 2026-11-30"
        ),
        statut="a-verifier",
        motif=(
            "Meilleur candidat textuel 2023+ pour ICT-35 : seule leg francaise "
            "substantielle, annotations au mot. Mais la porte de licence est "
            "fermee des deux cotes : sans licence ni redistribution, rien "
            "n'est telechargeable."
        ),
        acces=ACCES_TELECHARGEMENT,
        publication_archivee=(
            _GISEMENT
            + "\\2025 - Barriere et al - StandUp4AI A New Multilingual Dataset "
            "for Humor Detection in Stand-up Comedy Videos (arXiv 2505.18903).pdf"
        ),
    ),
    CorpusCandidat(
        cle="atreydesai/humorbench",
        nom="HumorBench — paires minimales de legendes de cartoons",
        url="https://github.com/atreydesai/humorbench",
        licence="other",
        licence_source=(
            "API GitHub /repos/atreydesai/humorbench : `license` = null ; "
            "aucune licence declaree au depot"
        ),
        conditions=(
            "Non etablies : le depot ne declare aucune licence et la publication "
            "n'est pas archivee au gisement partage."
        ),
        redistribution="Non etablie.",
        langue="en, es",
        provenance=(
            "Paires minimales de legendes de cartoons ; la contre-legende est le "
            "controle non humoristique, natif au format."
        ),
        provenance_source=(
            "Carte de la publication (arXiv 2507.21476) ; depot GitHub ; "
            "publication non archivee au gisement partage"
        ),
        taille_lignes=300,
        taille_source=(
            "Carte de la publication (arXiv 2507.21476) : environ 300 paires ; "
            "mesure du 2026-11-30"
        ),
        statut="ecarte",
        motif=(
            "Volume insuffisant pour l'usage massif demande par #20301 : "
            "environ 300 paires, trois ordres de grandeur sous le corpus de "
            "reference. Licence non declaree."
        ),
        acces=ACCES_TELECHARGEMENT,
    ),
    CorpusCandidat(
        cle="Plachtaa/UR-FUNNY-V2",
        nom="UR-FUNNY-V2 — transcriptions de stand-up en anglais",
        url=_HF.format(cle="Plachtaa/UR-FUNNY-V2"),
        licence="other",
        licence_source=(
            "API HuggingFace /api/datasets/Plachtaa/UR-FUNNY-V2 : acces refuse "
            "(401), depot gated ; les deux derivees publiques "
            "(jayavibhav/urfunnyv2_transcripts, jayavibhav/urfunny_synth) ne "
            "declarent aucune licence"
        ),
        conditions=(
            "Non etablies : le depot canonique est gated (401) et les derivees "
            "publiques ne declarent aucune licence -- une derivee sans licence "
            "n'est pas utilisable, meme si son contenu est celui du corpus "
            "d'origine."
        ),
        redistribution="Non etablie.",
        langue="en",
        provenance=(
            "Transcriptions de stand-up en anglais, etiquetees au niveau du "
            "document ; derivee publique de 9 588 lignes (train 7 614 / test 994 "
            "/ dev 980) et derivee synthetique de 30 437 lignes."
        ),
        provenance_source=(
            "API HuggingFace des deux derivees (features et splits) ; depot "
            "canonique inaccessible ; publication non archivee au gisement "
            "partage"
        ),
        taille_lignes=9588,
        taille_source=(
            "API HuggingFace, derivee jayavibhav/urfunnyv2_transcripts : "
            "train 7 614 / test 994 / dev 980 ; mesure du 2026-11-30"
        ),
        statut="ecarte",
        motif=(
            "Candidat massif theorique (stand-up en anglais) mais aucune instance "
            "utilisable : canonique gated, derivees sans licence."
        ),
        acces=ACCES_TELECHARGEMENT,
    ),
    CorpusCandidat(
        cle="2603.17759",
        nom="Harm or Humor — humour benchmark contre humour nuisible",
        url="https://arxiv.org/abs/2603.17759",
        licence="cc-by-4.0",
        licence_source=(
            "Licence CC BY 4.0 du papier (arXiv 2603.17759) ; statut du corpus "
            "non mesure"
        ),
        conditions=(
            "Non etablies pour le corpus : la licence concerne le papier, dont "
            "l'homologue reste a verifier."
        ),
        redistribution="Non etablie.",
        langue="en, ar",
        provenance=(
            "3 000 textes, 6 000 images et 1 200 videos ; deux classes "
            "explicitement opposees (humour benchmark / humour nuisible)."
        ),
        provenance_source=(
            "Publication (arXiv 2603.17759) ; corpus non archive au gisement "
            "partage"
        ),
        taille_lignes=3000,
        taille_source=(
            "Publication (arXiv 2603.17759) : 3 000 textes ; mesure du "
            "2026-11-30"
        ),
        statut="ecarte",
        motif=(
            "Hors perimetre du besoin de #20301 : l'issue vise la detection "
            "d'humour, ce benchmark mesure sa nocivite. Axe complementaire, "
            "pas un corpus de substitution."
        ),
        acces=ACCES_TELECHARGEMENT,
    ),
)


# --------------------------------------------------------------------------- #
# Grille : ce que le comparatif ajoute aux droits
# --------------------------------------------------------------------------- #


@dataclass(frozen=True)
class GrilleLigne:
    """La ligne de grille d'un candidat : ce que les droits ne disent pas.

    Les champs ``granularite`` et ``controles_non_humoristiques`` sont les
    deux cases de la grille que l'organe de droits ne porte pas (il porte
    les droits, pas l'aptitude a la mesure). Les champs ``axe``,
    ``annotation_types``, ``apport_ict35`` et ``limite`` disent ce que le
    corpus est ou n'est pas pour ICT-35.
    """

    cle: str
    annee: int
    axe: str
    granularite: str
    controles_non_humoristiques: str
    annotation_types: tuple[str, ...] = ()
    apport_ict35: str = ""
    limite: str = ""
    #: Attribution ecrite **depuis la copie archivee**. Vide quand aucune
    #: copie n'est archivee : la publication est alors citee sans auteur
    #: (regle ``bibliography-hygiene``).
    attribution: str = ""
    #: Chemin de la copie archivee au gisement GDrive. Vide si la
    #: publication n'est pas archivee -- et alors ``attribution`` est vide.
    archive: str = ""
    #: Cle du candidat dans l'organe de droits (ou dans
    #: :data:`CANDIDATS_2023`).
    cle_droits: str = ""


GRILLE_LIGNES: tuple[GrilleLigne, ...] = (
    GrilleLigne(
        cle=BASELINE_GRILLE,
        annee=2020,
        axe=AXE_TEXTE,
        granularite="binaire (humoristique / non)",
        controles_non_humoristiques=(
            "OUI, equilibres par construction : les 100k non-humoristiques sont "
            "des textes formels (news, Wikipedia, tweets), pas des blagues"
        ),
        annotation_types=("pun", "sociale", "topical"),
        apport_ict35=(
            "texte -- corpus en service ; l'etiquette binaire et l'heterogeneite "
            "des sources non humoristiques sont le point faible designe par le "
            "Concern"
        ),
        limite=(
            "corpus de 2020 ; pas de paires minimales ; les controles non "
            "humoristiques viennent d'autres sources que les blagues -- un "
            "classifieur peut donc separer les classes sur le style plutot que "
            "sur l'humour"
        ),
        attribution="Annamoradnejad et Zoghi",
        archive=(
            _GISEMENT
            + "\\2022 - Annamoradnejad and Zoghi - ColBERT Using BERT Sentence "
            "Embedding in Parallel Neural Networks for Computational Humor "
            "(arXiv 2004.12765).pdf"
        ),
        cle_droits=BASELINE,
    ),
    GrilleLigne(
        cle="humordb",
        annee=2024,
        axe=AXE_IMAGE,
        granularite=(
            "trois niveaux : binaire, note de funniness graduee 1-10, comparaison "
            "apparee de deux images"
        ),
        controles_non_humoristiques=(
            "OUI, natifs et minimaux : la contre-image est l'image d'origine "
            "retouchee (edition Photoshop ou generatif), donc un controle "
            "minimalement different de la version humoristique"
        ),
        apport_ict35=(
            "image -- complement multimodal, PAS un substitut : c'est le seul "
            "corpus 2023+ dont la structure de paires minimalement contrastives "
            "est analogue a celle d'ict/humor_pairs.py, mais sur des images"
        ),
        limite=(
            "corpus visuel : aucun texte d'humour en francais ou en anglais a "
            "annoter, donc la typologie pun/sociale/topical ne s'y applique pas ; "
            "les images non open-source sont liees a leurs sources "
            "(all_image_links.csv) et la redistribution exige l'attribution CC BY"
        ),
        attribution="Jain, Feitosa et Kreiman",
        archive=(
            _GISEMENT
            + "\\2024 - Jain et al - HumorDB Can AI Understand Graphical Humor "
            "(arXiv 2406.13564).pdf"
        ),
        cle_droits="kreimanlab/HumorDB",
    ),
    GrilleLigne(
        cle="chumor-2",
        annee=2024,
        axe=AXE_TEXTE,
        granularite=(
            "explication de l'humour par blague (4 champs : Joke, Explanation, "
            "Label, Source) ; explications redigees par 5 locuteurs natifs"
        ),
        controles_non_humoristiques=(
            "NON : corpus de blagues sans contre-exemples non humoristiques ; "
            "l'etiquette est la presence d'une explication, pas un controle"
        ),
        annotation_types=("pun", "sociale", "topical"),
        apport_ict35=(
            "texte -- complement de tache (expliquer l'humour), pas de corpus de "
            "detection : il evalue la comprehension d'une explication, pas la "
            "presence d'humour"
        ),
        limite=(
            "chinois ; porte fermee par `gated=auto` tant que la condition de "
            "non-divulgation n'est pas acceptee ; pas de controles non "
            "humoristiques ; le depot GitHub cite par la carte n'est plus "
            "joignable, seules la carte HF et le papier font foi ; la typologie "
            "devrait etre reetalonnee sur des exemples chinois"
        ),
        attribution="He, He, Bai, Liu, Sun, Tang, Wang, Xia, Mihalcea et Deng",
        archive=(
            _GISEMENT + "\\2024 - He et al - Chumor 2.0 (arXiv 2412.17729).pdf"
        ),
        cle_droits="MichiganNLP/Chumor",
    ),
    GrilleLigne(
        cle="standup4ai",
        annee=2025,
        axe=AXE_TEXTE,
        granularite=(
            "binaire au MOT (le label porte sur le mot qui precede le rire), et "
            "non binaire-sequence ; jeu de test manuel de 70 videos (10 par langue)"
        ),
        controles_non_humoristiques=(
            "PARTIEL : le non-humour est delimite par l'absence de rire dans la "
            "transcription, non par un contre-exemple editorial ; pas de paires "
            "minimales"
        ),
        annotation_types=("pun", "sociale", "topical"),
        apport_ict35=(
            "texte -- le meilleur candidat textuel 2023+ pour ICT-35 : seul "
            "corpus avec une leg francaise substantielle, et les annotations "
            "portent le rire au mot"
        ),
        limite=(
            "porte de licence fermee : la licence du papier (CC BY 4.0 pour "
            "l'article) ne se transfere pas au corpus ; la distribution se fait "
            "sur demande et pour la recherche seulement, et l'accord de "
            "redistribution n'est pas etabli ; le .gitignore du depot exclut le "
            "corpus, donc rien n'est telechargeable ; le label de rire n'est pas "
            "un label de mecanique comique, l'annotation typologique serait a "
            "definir"
        ),
        attribution="Barriere, Gomez, Hemamou, Callejas et Ravenet",
        archive=(
            _GISEMENT
            + "\\2025 - Barriere et al - StandUp4AI A New Multilingual Dataset "
            "for Humor Detection in Stand-up Comedy Videos (arXiv 2505.18903).pdf"
        ),
        cle_droits="Standup4AI/dataset",
    ),
    GrilleLigne(
        cle="humorbench",
        annee=2025,
        axe=AXE_TEXTE,
        granularite="binaire par paire (paires minimales de legendes)",
        controles_non_humoristiques="OUI, natifs : la paire est la contre-legende",
        annotation_types=("pun", "sociale", "topical"),
        apport_ict35=(
            "texte -- trop petit pour un corpus massif : environ 300 paires, "
            "trois ordres de grandeur sous le corpus de reference"
        ),
        limite=(
            "volume insuffisant pour l'usage massif demande par #20301 ; licence "
            "non declaree ; publication non archivee au gisement, donc citee ici "
            "sans attribution"
        ),
        cle_droits="atreydesai/humorbench",
    ),
    GrilleLigne(
        cle="ur-funny-v2",
        annee=2023,
        axe=AXE_TEXTE,
        granularite="binaire (label entier) ; transcriptions de stand-up",
        controles_non_humoristiques="NON mesure : le depot canonique est inaccessible",
        annotation_types=("pun", "sociale", "topical"),
        apport_ict35=(
            "texte -- candidat theorique (corpus massif de stand-up en anglais), "
            "mais aucune instance utilisable : le canonique est gated et les "
            "deux derivees publiques ne declarent aucune licence"
        ),
        limite=(
            "porte fermee des deux cotes : 401 sur le depot canonique, licence "
            "absente sur les derivees ; une derivee publique sans licence n'est "
            "pas utilisable, meme si son contenu est celui du corpus d'origine"
        ),
        cle_droits="Plachtaa/UR-FUNNY-V2",
    ),
    GrilleLigne(
        cle="harm-or-humor",
        annee=2026,
        axe=AXE_TEXTE,
        granularite="binaire axe surete (humour benchmark / humour nuisible)",
        controles_non_humoristiques=(
            "OUI par construction : les deux classes sont explicitement opposees"
        ),
        apport_ict35=(
            "texte -- axe de securite complementaire (humour qui nuit), pas un "
            "corpus de detection : le grain ICT-35 mesure l'humour, pas sa "
            "nocivite"
        ),
        limite=(
            "hors perimetre du besoin de #20301 (detection d'humour) ; licence du "
            "corpus non mesuree"
        ),
        cle_droits="2603.17759",
    ),
)

#: Le census mesure au 30/11/2026 sur l'API HuggingFace : 580 datasets
#: d'humour publies depuis 2023 (reponses aux requetes humor, humour,
#: laughter, joke, jokes, comedy, humorous, standup, stand-up, sarcasm, wit),
#: dont 171 avec licence declaree. Parmi ces 171, aucun corpus d'humour
#: declare une taille superieure ou egale a 1M d'exemples : les deux seuls
#: entites au-dela sont sans rapport avec l'humour (synthese de plans).
CENSUS_2023 = {
    "requetes": 11,
    "datasets_2023_plus": 580,
    "avec_licence": 171,
    "sans_licence": 409,
    "avec_licence_et_taille_1M_plus": 0,
    "mesure_le": "2026-11-30",
}


# --------------------------------------------------------------------------- #
# Fonctions
# --------------------------------------------------------------------------- #


def droits_de(cle: str) -> CorpusCandidat:
    """Le candidat de droits portant cette cle.

    Cherche d'abord dans :data:`CANDIDATS_2023`, puis dans le registre de
    l'organe : la ligne de base vient de la, ce qui evite d'en recopier
    les droits.
    """
    for candidat in CANDIDATS_2023:
        if candidat.cle == cle:
            return candidat
    return par_cle_organe(cle)


def racine_gisible() -> bool:
    """Le gisement est-il **monte** sur ce poste ?

    Le gisement est un volume Google Drive monte sous ``G:``. La lecture
    d'une archive est donc possible sur le poste qui porte ce lecteur, et
    impossible partout ailleurs -- la CI tourne sur ``ubuntu-24.04``, ou ce
    chemin Windows ne peut pas exister.

    Cette fonction distingue les deux et **ne presume rien** : elle mesure
    la presence de la racine, pas la presence des archives. Un ``False`` dit
    « le volume n'est pas la », jamais « rien n'a ete archive ».

    Le chemin est lu en **semantique Windows** (``PureWindowsPath``) quel que
    soit le systeme : sur un poste non-Windows, ``Path(racine)`` traiterait
    la chaine comme un nom de fichier relatif et designerait un faux
    « present » ou un faux « absent » selon le repertoire courant.
    """
    from pathlib import Path, PureWindowsPath

    racine = PureWindowsPath(RACINE_GISEMENT)
    if not racine.drive:
        # Cas degrade : une racine sans lettre de lecteur n'est pas le
        # volume du gisement. On ne la declare pas visible.
        return False
    try:
        return Path(str(racine)).exists()
    except OSError:
        return False


def par_cle(cle: str) -> GrilleLigne:
    """La ligne de grille de cette cle ; leve KeyError sur cle inconnue."""
    for ligne in GRILLE_LIGNES:
        if ligne.cle == cle:
            return ligne
    raise KeyError(f"ligne inconnue : {cle!r}")


def ligne_grille(ligne: GrilleLigne) -> dict[str, str]:
    """Les cinq cases de la grille pour cette ligne, dans l'ordre annonce.

    Trois cases viennent des droits (taille, langue, licence), deux de la
    ligne de grille elle-meme (granularite, controles non humoristiques) :
    la grille est donc une **lecture transversale** de l'organe, jamais une
    copie de ses donnees.
    """
    droits = droits_de(ligne.cle_droits)
    return {
        "taille": f"{droits.taille_lignes} lignes",
        "langue": droits.langue,
        "licence": droits.licence,
        "granularite": ligne.granularite,
        "controles_non_humoristiques": ligne.controles_non_humoristiques,
    }


def porte_de(candidat: CorpusCandidat) -> str:
    """La porte de telechargement, **derivee** des droits de l'organe.

    Elle n'est pas declaree a cote : une porte et un droit qui divergent,
    ce serait deux etats. Les regles, dans l'ordre :

    1. une condition de non-divulgation ou une distribution sur demande
       donne une porte **gated** ou **sur demande** ;
    2. des droits non etablis donne une porte **fermee** ;
    3. sinon la porte est **ouverte**.
    """
    conditions = candidat.conditions.lower()
    redistribution = candidat.redistribution.lower()
    if "gated" in conditions:
        return PORTE_GATED
    if "sur demande" in conditions or "on demand" in conditions:
        return PORTE_SUR_DEMANDE
    if "non etabli" in conditions or "non etabli" in redistribution:
        return PORTE_FERMEE
    return PORTE_OUVERTE


def candidats_textuels() -> tuple[GrilleLigne, ...]:
    """Les lignes de grille dont l'axe ICT-35 est le texte."""
    return tuple(l for l in GRILLE_LIGNES if l.axe == AXE_TEXTE)


def portes_ouvertes() -> tuple[str, ...]:
    """Les cles des lignes dont la porte de telechargement est ouverte."""
    return tuple(
        ligne.cle
        for ligne in GRILLE_LIGNES
        if porte_de(droits_de(ligne.cle_droits)) == PORTE_OUVERTE
    )


def tableau_comparatif() -> list[dict[str, Any]]:
    """Le comparatif rendu ligne par ligne, dans l'ordre des axes de la grille.

    Chaque ligne porte la cle, l'annee, l'axe, la porte, le statut de
    droits et les cinq cases de la grille : elle est autoporteur et
    relisible sans le module.
    """
    lignes: list[dict[str, Any]] = []
    for ligne in GRILLE_LIGNES:
        droits = droits_de(ligne.cle_droits)
        lignes.append(
            {
                "cle": ligne.cle,
                "nom": droits.nom,
                "annee": ligne.annee,
                "axe": ligne.axe,
                "porte": porte_de(droits),
                "statut": droits.statut,
                "licence": droits.licence,
                "langue": droits.langue,
                "taille": f"{droits.taille_lignes} lignes",
                "granularite": ligne.granularite,
                "controles_non_humoristiques": ligne.controles_non_humoristiques,
                "apport_ict35": ligne.apport_ict35,
            }
        )
    return lignes


def recommandation() -> dict[str, str]:
    """La recommandation du comparatif, et sa justification en une ligne.

    La recommandation ne propose **aucun telechargement** : elle nomme le
    corpus dont la porte est ouverte, et elle separe ce qui est
    immediatement actionnable de ce qui reste conditionne.
    """
    return {
        "corpus_actionnable": "humordb",
        "motif": (
            "seul corpus 2023+ dont la licence CC BY 4.0 est etablie par un "
            "LICENSE dans le depot de distribution, dont la porte n'est ni "
            "gated ni sur demande, et dont la structure de paires "
            "minimalement contrastives reproduit celle d'ict/humor_pairs.py"
        ),
        "reserve": (
            "corpus VISUEL : il ne remplace pas un corpus textuel pour la "
            "typologie pun/sociale/topical ; il ouvre un axe multimodal "
            "complementaire"
        ),
        "corpus_textuel_conditionne": "standup4ai",
        "motif_conditionne": (
            "meilleur candidat textuel (leg francaise de 86,0 h, annotations "
            "au mot) mais porte de licence fermee : depot sans LICENSE, "
            "corpus exclu par .gitignore, distribution sur demande pour la "
            "recherche seulement"
        ),
        "complement_immediat": "chumor-2",
        "motif_complement": (
            "MIT et tache d'explication ; porte fermee par gated=auto et "
            "corpus chinois, donc complement de tache plutot que corpus de "
            "detection"
        ),
        "corpus_conserve": BASELINE_GRILLE,
        "motif_conserve": (
            "reste en service tant qu'aucun corpus textuel de remplacement "
            "n'a sa porte ouverte ; son defaut designe (corpus de 2020, "
            "etiquette binaire, controles non humoristiques issus d'autres "
            "sources que les blagues) est mesure et nomme"
        ),
        "gate_d_attente": (
            "pour standup4ai : une licence explicite du depot de "
            "distribution (ou l'accord ecrit des auteurs sur la "
            "redistribution), qui est la seule barriere restante"
        ),
    }


def verifier_registre() -> list[str]:
    """Verifie la coherence du comparatif ; retourne la liste des ecarts.

    Un ecart vide signifie que le comparatif se tient. Le controle est
    volontairement **fail-CLOSED** : une ligne sans droits, une porte
    ouverte sans licence etablie, une archive sans attribution ou un
    echantillon recopie dans l'arbre sont des ecarts, pas des details.
    """
    ecarts: list[str] = []
    cles = [l.cle for l in GRILLE_LIGNES]
    if len(cles) != len(set(cles)):
        ecarts.append("cles de ligne dupliquees")
    for ligne in GRILLE_LIGNES:
        droits = droits_de(ligne.cle_droits)
        if ligne.axe not in AXES:
            ecarts.append(f"{ligne.cle}: axe inconnu {ligne.axe!r}")
        if not ligne.granularite.strip():
            ecarts.append(f"{ligne.cle}: granularite vide")
        if not ligne.controles_non_humoristiques.strip():
            ecarts.append(f"{ligne.cle}: controles non humoristiques vides")
        if bool(ligne.archive) != bool(ligne.attribution):
            ecarts.append(
                f"{ligne.cle}: archive et attribution desynchronisees -- "
                "on n'attribue une publication que depuis une copie archivee"
            )
        if ligne.axe == AXE_IMAGE and ligne.annotation_types:
            ecarts.append(f"{ligne.cle}: corpus image portant une typologie textuelle")
        porte = porte_de(droits)
        if porte == PORTE_OUVERTE and "non etabli" in (
            droits.conditions.lower() + droits.redistribution.lower()
        ):
            ecarts.append(f"{ligne.cle}: porte ouverte alors que les droits ne sont pas etablis")
        if porte not in STATUTS_PORTE:
            ecarts.append(f"{ligne.cle}: porte inconnue {porte!r}")
        # Le garde de l'organe contre la recopie d'un corpus dans l'arbre
        # s'applique aussi aux lignes de grille : un champ long ressemble a
        # une ligne de donnees.
        for champ in (
            "granularite",
            "controles_non_humoristiques",
            "apport_ict35",
            "limite",
        ):
            valeur = getattr(ligne, champ)
            if len(valeur) > LONGUEUR_MAX_CHAMP:
                ecarts.append(
                    f"{ligne.cle}.{champ} depasse {LONGUEUR_MAX_CHAMP} caracteres : "
                    "ressemble a un echantillon"
                )
    reference = dict(CENSUS_2023)
    if (
        reference.get("avec_licence", 0) + reference.get("sans_licence", 0)
        != reference.get("datasets_2023_plus", -1)
    ):
        ecarts.append(
            "census incoherent : avec_licence + sans_licence != datasets_2023_plus"
        )
    if reference.get("avec_licence_et_taille_1M_plus", 0) != 0:
        ecarts.append(
            "census incoherent : la mesure du 30/11 ne trouve aucun corpus "
            "d'humour avec licence ET taille >= 1M"
        )
    return ecarts


def verifier_typologie() -> list[str]:
    """Verifie que les types declares appartiennent a la typologie de l'organe.

    Le comparatif ne redefinit pas la nomenclature : il la **consomme**. Ce
    controle attrape le cas ou l'organe change de nomenclature et ou le
    comparatif en garde une copie perimee.
    """
    canon = set(typologie_canonique())
    ecarts: list[str] = []
    for ligne in GRILLE_LIGNES:
        hors_canon = sorted(set(ligne.annotation_types) - canon)
        if hors_canon:
            ecarts.append(
                f"{ligne.cle}: types hors nomenclature de l'organe : {hors_canon}"
            )
    return ecarts
