#!/usr/bin/env python3
"""Detecte la perte de contenu markdown entre la base d'une PR et sa tete (#8655).

Pourquoi cet outil existe
-------------------------
Le rollout #3966 (demotion des titres-H1/H2 en callouts blockquote `> **X :**`)
a un defaut mecanique silencieux : quand le correcteur one-shot opere "a la
granularite ligne" sur une cellule dont le `source` est une **chaine unique
jointe** (et non une liste de lignes), remplacer la "ligne" du titre remplace
la **cellule entiere**. Une cellule de 941 caracteres se reduit a 16 ; un
bloc `**Navigation**` + 5 objectifs + contexte disparait au profit d'un simple
titre H2. Et la CI reste verte : `scan_md_hierarchy`, le verificateur de liens,
le catalogue, la parite des jumeaux -- aucun ne mesure le **volume de prose
markdown**. Une cellule 941c -> 16c compte pour `1-/1+` au `git diff --stat`.

Deux PR reelles ont passe tous les gardes en detruisant du contenu
(issue #8655, verifie firsthand) :

  | PR    | Notebook                              | Cell | Avant | Apres | Contenu perdu                    |
  |-------|---------------------------------------|------|-------|-------|----------------------------------|
  | #8654 | Sudoku/Sudoku-01-...Python.ipynb       | 9    | 941 c | 16 c  | enonce + 4 contraintes + 3 indices|
  | #8630 | GenAI/Texte/Texte-11-Quantization-Python.ipynb     | 3    | 998 c | 28 c  | Navigation + duree + prerequis   |
  | #8630 | GenAI/Texte/Texte-12-Test_Time_Scaling-Python.ipynb| 2    | 1655c | 61 c  | Navigation + ref Snell 2024      |

Comment ca marche
-----------------
Pour chaque notebook compare entre sa base git (defaut origin/main) et sa tete
(working tree ou ref explicite), cet outil :

  1. NORMALISE le contenu markdown de chaque cellule : retire les marqueurs de
     titre `#{1,6}` et les callouts `> **... :**` (la transformation LEGITIME
     du rollout #3966), plus les espaces. La demotion d'un titre en callout
     laisse alors une empreinte NORMALISEE IDENTIQUE -> invisible. Une perte
     reelle de contenu se traduit par une chute du volume normalise.

  2. COMPARAISON PAR FICHIER (total normalise) puis, **uniquement quand le
     nombre de cellules est inchange**, descente au niveau cellule (design #1
     de l'issue #8655). Une fusion/scission de cellule decale les index et
     produirait des faux positifs position-par-position : on s'en garde en
     restant au niveau fichier quand le compte bouge.

  3. SEUIL DE CHUTE RELATIVE par cellule : signal si le volume normalise
     devient < 75 % du volume d'origine, ET l'original etait substantiel
     (>= MIN_ORIG_CHARS, pour ignorer les cellules triviales). Les 3 cas reels
     chutent a 1-4 %, avec une marge enorme sous le seuil ; une reformulation
     honnete qui resserre de 10-20 % reste au-dessus de 75 %.

  4. MOTIFS STRUCTURANTS PERDUS : signale explicitement la disparition de
     `**Navigation**`, `**Objectif(s)**`, `**Prerequis**`, `### Enonce`, et
     la perte de CIBLES de navigation vivantes `[...](*.ipynb)` /
     `[...](README.md)` -- des elements dont la perte est un signal fort
     independamment du seuil de caracteres. Depuis #17392, les liens de
     navigation se comparent par CIBLES DISTINCTES VIVANTES (ancre ignoree),
     pas par nombre d'occurrences : une cible de base absente de la tete
     n'est PERDUE que si elle etait vivante en base (une cible morte qui
     disparait est une reparation), si aucun libelle de son lien ne survit
     en tete (retarget assumee), et si les cibles nouvelles gagnees en tete
     ne compensent pas les perdues (e3 bornee 1:1 : une barre qui perd 3
     cibles vivantes et en gagne 1 n'est pas reconstruite), et -- pour le
     retarget e2 -- si aucun libelle de son lien n'a REELLEMENT ete deplace
     (decision ai-01 2026-09-24, option a : un libelle n'excuse que si son
     appariement libelle->cible a change ; un libelle generique ``Index``
     qui survit sur une cible qu'il pointait deja en base n'est pas un
     deplacement). Dedoublonner un bloc de navigation legacy duplique ne
     perd aucune cible -> vert, mais la perte d'une cible vivante reste
     SIGNALEE (a justifier dans le body de la PR qui la fait) : #17392,
     7 instances -> 4, 4 cibles -> 3 -- la cible perdue (README de serie,
     vivante) n'est plus excusee par le seul ``Index`` survivant.

  5. NE BLOQUE PAS LA REFORMULATION LEGITIME : le detecteur SIGNALE, la PR
     justifie en review (design #4). Sortie exploitable : fichier / cellule /
     avant-apres / ratio / motifs perdus.

  6. EXEMPT LES NOTEBOOKS NOUVEAUX : un fichier absent a la base (creation)
     n'a rien a perdre (tout est ajout). On le distingue d'un notebook
     existant illisible via ``path_exists_at_ref`` (``git cat-file -e``) pour
     ne pas confondre "nouveau fichier" et "detecteur casse" -- sinon le garde
     anti-auto-desarmement (#8655/#8662) fail-loud sur toute creation de
     notebook. Un nouveau fichier renvoie rc=0 (exempt), un fichier existant
     illisible renvoie toujours rc=2 (fail loud preserve).

  7. MODE TRADUCTION (#13548) : un artefact ``*_<lang>.ipynb`` dont le sibling
     FR existe a la MEME revision est compare au sibling FR (pas a sa propre
     base git, qui est l'ancien rendu souvent contamine FR -- comparer du FR a
     de l'EN mesure la difference de langue, pas une perte). Seuil de chute
     recalibre (0.5 : l'anglais fidele est ~26 % plus court ; les troncatures
     reelles mesurent 0.04-0.36) et motifs comptes avec leurs aliases EN
     (Objectif/Objective). Une troncature de traduction (cellule reduite au
     titre) RESTE detectee -- c'est le contre-exemple fondateur : ce garde est
     le seul a avoir vu les 6 cellules "titre seul" de #12850. Un artefact
     sans sibling FR retombe sur la comparaison mono-langue standard.

  8. JUSTIFICATION PAR BODY (#13491, #17727) : un garde qui dit "justifie en
     review" sans rien lire laisse la bande intermediaire (4 % < ratio < 75 %)
     sans porte. Le detecteur accepte un drapeau ``--pr-body-file <f>``
     pointant vers le body de la PR, et y cherche des marqueurs de la forme

         md-content-loss: reecriture assumee -- <notebook> cell <N> : <raison>
         md-content-loss: navigation assumee -- <notebook> target <cible> : <raison>

     Le premier supprime de la sortie le finding ``TRUNCATED_CELL`` qui porte
     le meme couple ``(notebook, cell_idx)`` -- et UNIQUEMENT celui-la. Le
     second supprime le finding ``LOST_NAV_LINKS`` quand TOUTES ses cibles
     perdues sont nommees par un marker (une cible par marker) ; si une seule
     cible perdue reste non nommee, le finding RESTE bloquant, reduit a ces
     cibles-la (justification partielle : la porte couvre ce qu'elle nomme,
     pas le finding entier). La cible se compare en IDENTITE canonique
     (``_nav_target_identity`` : ancre retiree, chemin normalise) -- c'est
     exactement la cle de ``lost_targets``, et ``../../README.md`` y est
     distinct de ``../../../../README.md`` : c'est ce cas-la (#17392, deux
     « Index » divergents) que la justification doit nommer, pas moyenner.

     Un marker malforme (mauvais notebook, mauvaise cellule, mauvaise cible,
     ou non-trouve : pas de finding a cette cle) reste inerte ; un marker qui
     pointe vers une cellule ou une cible intacte n'invalide rien ; une raison
     vide n'est pas un marker valide. Les autres categories de findings
     (``LOST_MOTIF``, ``STRUCTURE_DRIFT``, ``FRONTMATTER_COST_DIVERGENCE``) ne
     sont pas couvertes par ce dispositif -- une perte de structuration n'est
     pas couverte par une reecriture assumee de cellule tronquee, et la
     disparition TOTALE des liens de navigation est classee ``LOST_MOTIF``
     (motif ``nav_links``), hors de la porte keyee sur une cible. La trace de
     la decision reste dans le body PR, lisible par un auditeur ulterieur --
     c'est la propriete que la baseline fichier ne donne pas avec la meme
     qualite.

  9. EXEMPT LES ARTEFACTS DE RUN GENERES (#15349) : un notebook dont le
     markdown est une SORTIE non deterministe d'un agent/LLM
     (ex. ``SemanticKernel-99-Notebook-Generated-Python.ipynb`` : la
     conversation multi-agents ECrit les cellules a chaque run) est dispense
     du content-loss -- base-vs-head mesure la variance de la generation, pas
     une perte de contenu. La dispense n'est pas path-based aveugle : elle
     exige le nom canonique (``GENERATED_ARTIFACT_NAMES``) ET une trace
     papermill dans ``metadata`` -- un fichier edite a la main qui porterait
     le nom sans avoir ete execute par papermill reste verifie.

 10. DEPLACEMENT DE FRONTIERE (#22307) : l'appariement par index compare deux
     POSITIONS. Quand un bloc de prose quitte une cellule pour sa voisine --
     exactement le geste que demande #17040 (fusionner deux lectures
     consecutives) -- la cellule source parait tronquee alors que le texte est
     intact dans le fichier. Le garde nomme "pas de perte de contenu" doit
     repondre a la question litterale -- ce texte existe-t-il encore ? -- donc
     quand une cellule tombe sous le seuil, le texte RETIRE est calcule
     (``difflib`` sur les lignes, opcodes ``delete``/``replace``), decoupe en
     paragraphes, et cherche verbatim dans les AUTRES cellules markdown de la
     tete. Tout retrouve -> ``RELOCATED_CELL``, informatif, hors du verdict
     ``--check``, avec la cellule cible et les volumes nommes.

     Deux bornes interdisent le blanc-seing : la presence est cherchee HORS de
     la cellule appariee (se deplacer dans soi-meme n'est pas un deplacement),
     et un paragraphe retire de moins de ``RELOC_MIN_SEGMENT_CHARS`` caracteres
     normalises ne beneficie pas de l'excuse -- il pese au denominateur sans
     jamais grossir le numerateur, donc une cellule qui perd 900 c dont 100 c
     sont retrouves ailleurs reste une perte bloquante. Le marqueur de body
     (#13491) reste honore tel quel : la voie declarative n'est pas retiree.

Usage
-----
    # un notebook, diff vs origin/main (head = working tree)
    python detect_md_content_loss.py NB.ipynb --check
    python detect_md_content_loss.py NB.ipynb --base origin/main --head origin/fix/ma-branche --check
    # sortie machine
    python detect_md_content_loss.py NB.ipynb --json
    # CI gate avec justification par body (#13491 cellules, #17727 navigation)
    python detect_md_content_loss.py NB.ipynb --check --pr-body-file /tmp/pr-body.md

Exit codes
----------
    0 -- aucune perte de contenu detectee (ou mode non --check), y compris un
         notebook NOUVEAU (absent a la base : rien a comparer -> exempt) ou un
         artefact de run genere (markdown non deterministe, #15349)
    1 -- une ou plusieurs pertes detectees (--check). Les findings ``TRUNCATED_CELL``
         et ``LOST_NAV_LINKS`` pour lesquels un marker de body valide a ete
         trouve sont SUPPRIMES du verdict et la sortie les mentionne comme
         ``TRUNCATED_CELL_JUSTIFIED_BY_BODY`` /
         ``LOST_NAV_LINKS_JUSTIFIED_BY_BODY`` (transparence : la PR a
         assume la reecriture ou la re-cible, le garde ne masque rien).
         Un ``RELOCATED_CELL`` (#22307, texte retire retrouve verbatim dans
         une autre cellule) ne produit PAS ce code : il est mesure, nomme
         dans la sortie, et hors du verdict.
    2 -- erreur (notebook EXISTANT illisible, ref git introuvable). Un notebook
         absent a la base (nouveau fichier) ne declenche PAS rc=2 : il est exempt.

Voir aussi
----------
- detect_link_target_regression.py -- modele de detecteur base-vs-head
- detect_caps_regression.py (#7198) -- autre regression markdown base-vs-head
- scan_md_hierarchy / check_notebook_navlinks -- gardes existants (volume-aveugles)
- Issue #8655 -- cahier des charges + 3 cas reels
- Issue #13491 -- justification par cellule (option (a) du choix de porte)
- Issue #17727 -- justification par body des cibles de navigation perdues
- Issue #15349 -- artefacts de run generes (exemption content-loss)
- Registre #3966 -- le rollout demotion-de-titres dont provient le defaut
"""
from __future__ import annotations

import argparse
import difflib
import json
import os
import posixpath
import re
import subprocess
import sys
from pathlib import Path

# Seuil de chute relative : une cellule signale si son volume normalise devient
# strictement inferieur a DROP_THRESHOLD x le volume d'origine (issue #8655 :
# "p. ex. < 75 % du volume d'origine"). Les 3 cas reels chutent a 1-4 %.
DROP_THRESHOLD = 0.75
# Volume normalise minimal d'origine pour qu'une chute soit signalee : evite
# le bruit sur les cellules triviales (un titre seul, un separateur).
MIN_ORIG_CHARS = 100

# Deplacement de frontiere (#22307). Un garde nomme "pas de perte de contenu"
# doit repondre a la question litterale -- ce texte existe-t-il encore dans la
# tete ? L'appariement par index compare deux POSITIONS ; quand un bloc quitte
# une cellule pour sa voisine (geste de #17040 : fusionner deux lectures
# consecutives), la cellule source parait tronquee alors que le texte est
# intact dans le fichier. Le finding devient alors RELOCATED_CELL, informatif.
# Deux bornes empechent le blanc-seing : la presence est cherchee HORS de la
# cellule appariee (se deplacer dans soi-meme n'est pas un deplacement), et un
# segment retire trop court ne compte pas comme explique -- seule une quantite
# significative et continue est reconnue comme deplacee.
RELOC_MIN_SEGMENT_CHARS = 80
RELOC_MIN_ACCOUNTED_RATIO = 0.85

# Findings informatifs : conserves dans result["findings"] pour la transparence
# (un auditeur voit ce que l'organe a mesure), mais hors du verdict binaire
# --check. RELOCATED_CELL qualifie un deplacement de frontiere mesure, pas une
# perte ; les *_JUSTIFIED_BY_BODY sont la porte assumee par l'auteur (#13491).
NON_BLOCKING_KINDS = frozenset({"RELOCATED_CELL"})

# ---------------------------------------------------------------------------
# Mode traduction (#13548). Un artefact *_<lang>.ipynb dont le sibling FR
# existe a la MEME revision n'est PAS compare a sa propre base git (qui est
# l'ancien rendu, souvent contamine FR : comparer du FR a de l'EN mesure la
# difference de langue, pas une perte) mais au sibling FR. L'anglais fidele
# est plus court que le francais a contenu egal (~26 % mesures sur
# medical_chatbot) : le seuil mono-langue (0.75) faux-positiverait une
# traduction honnete (cellule fidele mesuree a 0.734 sur FT-05, #13542).
# Calibration sur les mesures reelles du cycle #13542 :
#   - troncatures "titre seul" de medical_chatbot : ratios 0.04 a 0.36 ;
#   - traductions fideles : ratios 0.734 a 0.92.
# Le seuil 0.5 separe les deux classes avec ~0.14 de marge de chaque cote.
# L'univers ordonne des langues vient de la source unique de verite
# ``check_perimeter.TARGET_LANGS`` (#10109) -- une copie locale divergente est
# un bug latent silencieux (garde test_lang_single_source).
# ---------------------------------------------------------------------------
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "translation"))
from check_perimeter import TARGET_LANGS  # noqa: E402  -- single source of truth

TRANSLATION_DROP_THRESHOLD = 0.5
_TRANSLATION_SUFFIX_RE = re.compile(
    r"_(?:" + "|".join(TARGET_LANGS) + r")\.ipynb$", re.IGNORECASE
)


def _fr_sibling_path(nb_path: Path) -> Path:
    """Chemin du sibling FR d'un artefact de traduction (X_en.ipynb -> X.ipynb)."""
    return nb_path.with_name(_TRANSLATION_SUFFIX_RE.sub(".ipynb", nb_path.name))


def _is_translation_artifact(nb_path: Path) -> bool:
    """True si le notebook est un artefact de traduction (*_<lang>.ipynb)."""
    return _TRANSLATION_SUFFIX_RE.search(nb_path.name) is not None

# ---------------------------------------------------------------------------
# Artefacts de RUN generes (#15349). Un notebook dont le contenu est une
# SORTIE non deterministe d'un agent/LLM (ex. SemanticKernel/
# SemanticKernel-99-Notebook-Generated-Python.ipynb : la conversation
# multi-agents ECrit les cellules a chaque run) a un markdown qui varie d'un
# run a l'autre. Le comparer base-vs-head mesure la VARIANCE de la
# generation, pas une perte : la "perte" detectee est la variance normale de
# deux runs distincts (cf #15209 pour la classe de defaut), et restaurer
# l'ancien texte a la main pour verdir le garde fabriquerait un artefact de
# run (interdit, Stop & Repair). On exempte donc ce notebook du content-loss,
# comme un nouveau fichier.
#
# Pas path-based aveugle : la predicate exige le nom canonique (un seul
# Notebook-Generated dans le depot, nomme au canon de serie depuis #31806 :
# `SemanticKernel-99-Notebook-Generated-Python.ipynb`) ET une trace
# d'execution papermill (un vrai artefact de run est execute in-place). Un
# notebook EDITE A LA MAIN qui porterait le meme nom sans cette trace reste
# verifie -- on ne dispense pas un fichier au seul motif de son nom.
# ---------------------------------------------------------------------------
GENERATED_ARTIFACT_NAMES = {"SemanticKernel-99-Notebook-Generated-Python.ipynb"}


def _is_generated_artifact(nb_path: Path, nb_head: dict | None = None) -> bool:
    """True si le notebook est un artefact de run genere (issue #15349).

    Le predicat exige le nom canonique (``GENERATED_ARTIFACT_NAMES``) ET une
    trace d'execution papermill dans ``metadata``, pour ne pas etre path-based
    aveugle : un fichier edite a la main qui porterait le nom sans avoir ete
    execute par papermill n'est pas dispense.

    ``nb_head`` : la tete deja chargee par l'appelant (evite une relecture du
    fichier) ; si ``None``, le notebook est relu depuis le disque.
    """
    if nb_path.name not in GENERATED_ARTIFACT_NAMES:
        return False
    metadata = nb_head.get("metadata") if isinstance(nb_head, dict) else None
    if metadata is None:
        try:
            nb = json.loads(nb_path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            return False
        metadata = nb.get("metadata") if isinstance(nb, dict) else None
    return isinstance(metadata, dict) and "papermill" in metadata


# Aliases EN des motifs structurants : en mode traduction, un motif FR disparu
# mais present sous sa forme anglaise dans le rendu N'EST PAS une perte --
# c'est une traduction fidele (Objectif -> Objective, #13548).
def _anchored_motif(word: str) -> "re.Pattern[str]":
    """Motif structurant ancre a une forme de section, jamais a la prose (#17473).

    Trois formes comptent : un titre markdown qui contient le mot
    (``## Objectifs pedagogiques``), un callout en gras qui commence par le mot
    (``**Navigation** : ...``, ``> **Prerequis :**``), et une etiquette en debut
    de ligne, sous ``>`` ou non (``> Prerequis conseilles : [ICT-0](...)``).
    Le mot dans une phrase (« sert de prerequis ») ne compte plus : il faisait
    naitre un LOST_MOTIF bloquant quand une cellule de prose disparaissait, et
    masquait une vraie section supprimee des qu'une phrase ajoutee ailleurs
    contenait le mot.
    """
    return re.compile(
        rf"^[ \t]*#{{1,6}}[^\n]*\b{word}\b"
        rf"|\*\*[ \t]*{word}\b[^*\n]*\*\*"
        rf"|^[ \t]*(?:>[ \t]*)*{word}\b[^\n:]{{0,30}}:",
        re.I | re.M,
    )


MOTIF_TRANSLATION_ALIASES = {
    "Navigation": _anchored_motif("Navigation"),  # identique en EN
    "Objectif(s)": _anchored_motif("Objectives?"),
    "Prerequis": _anchored_motif("Prerequisites?"),
    "Enonce": re.compile(r"^#{1,6}\s*(?:Statement|Problem|Task)\b", re.I | re.M),
}

# Motifs structurants dont la disparition est un signal fort (design #3 #8655).
# Notes : "Navigation" / "Objectif(s)" / "Prerequis" sont matches en titre
# (`## Navigation`), en callout (`> **Navigation :**`) ou en etiquette de debut
# de ligne, jamais dans la prose (`_anchored_motif`, #17473). Les liens de
# navigation sont comptes collectivement (perte = N liens disparus).
#
# La cible comptee inclut le `README.md` de serie (`[Index](README.md)`,
# `[Index](../README.md)`) au meme titre qu'un notebook. Compter les seules
# cibles `*.ipynb` rendait une RE-CIBLE legitime indiscernable d'une PERTE :
# un lien de navigation dont la cible passe d'un notebook au `README.md` de
# serie -- la convention majoritaire, et celle du sommaire haut du meme
# fichier -- faisait chuter le compte de 4 a 3 et etait rapporte comme
# `LOST_NAV_LINKS`. Le lien n'a pas disparu, sa cible a change. Un lien
# reellement supprime decremente toujours le compte (la somme des deux cibles
# reste la mesure du nombre de liens de navigation presents).
NAV_LINK_RE = re.compile(r"\[[^\]]+\]\([^)]*(?:\.ipynb|README\.md)\)")
# Decomposition texte/cible d'un match NAV_LINK_RE (regle des cibles distinctes,
# #17392) : l'identite d'un lien de navigation est son COUPLE (libelle, cible
# normalisee), pas son occurrence -- un bloc de navigation duplique en base puis
# dedoublonne en tete conserve chaque couple, donc rien n'est perdu.
_NAV_LINK_PARTS_RE = re.compile(r"\A\[(?P<text>[^\]]*)\]\((?P<url>[^)]*)\)\Z")


def _nav_target_identity(url: str) -> str:
    """Identite canonique d'une cible de lien de navigation (#17392).

    L'ancre est retiree (``foo.ipynb#section`` et ``foo.ipynb`` ouvrent le
    meme fichier : l'affleurement de navigation survit) et le chemin est
    normalise lexicalement (``./x.ipynb`` == ``x.ipynb``). Les liens externes
    (``http://``) et les ancres pures gardent leur URL brute comme identite.
    """
    path = url.split("#", 1)[0].strip()
    if not path or "://" in path or path.startswith("mailto:"):
        return url
    return posixpath.normpath(path)


def _nav_target_live(target: str, nb_path: Path, ref: str | None) -> bool:
    """True si la cible est vivante (fichier existant) a la revision de la BASE.

    Resolution relative au dossier du notebook de base. ``ref`` git -> ``git
    cat-file -e`` ; ``ref=None`` -> existence disque (working tree). Une cible
    NON VERIFIABLE (lien externe, ancre pure) est reputee VIVE : le garde
    reste conservateur (il signale) quand il ne peut pas trancher. Une cible
    verifiable et ABSENTE a la base est MORTE : sa disparition en tete est une
    REPARATION, pas une perte de contenu (ex. : un footer legacy pointant un
    README jamais commis).
    """
    path = target.split("#", 1)[0].strip()
    if not path or "://" in path or path.startswith("mailto:"):
        return True
    resolved = posixpath.normpath(posixpath.join(nb_path.parent.as_posix(), path))
    if ref is None:
        try:
            return (nb_path.parent / path).resolve().exists()
        except OSError:
            return True
    return path_exists_at_ref(Path(resolved), ref)
MOTIF_PATTERNS = [
    (_anchored_motif("Navigation"), "Navigation"),
    (_anchored_motif("Objectifs?"), "Objectif(s)"),
    (_anchored_motif("Pr[eé]requis"), "Prerequis"),
    # « Énoncé » : `re.I` replie la CASSE mais pas la LETTRE accentuee -- `E` ne
    # matche pas `É` (deux lettres differentes, pas deux casses). Sans la
    # variante accentuee en tete, un carnet dont le titre est « ### Énoncé »
    # comptait ZERO motif : la base « ### Enonce » (1) contre la tete
    # « ### Énoncé » (0) se lisait comme une perte de motif, et la lane devait
    # desaccentuer sa prose pour faire taire le garde (#31203). La classe
    # `[EÉ]` couvre les deux graphies, cote base comme cote tete.
    (re.compile(r"^#{1,6}\s*[EÉ]nonc[eé]", re.I | re.M), "Enonce"),
]

# Bloc frontmatter YAML `---\n...\n---` en TETE de cellule markdown (#8904/#8919).
# Quand un notebook migre son cost de ce bloc vers nb['metadata']['cost'], le bloc
# disparait de la cellule -> chute mecanique du ratio -> faux positif de content-loss.
# On detecte ce cas pour le distinguer d'une troncature reelle (issue #8919).
FRONTMATTER_RE = re.compile(r"\A---\s*\n(.*?)\n---[ \t]*(?:\n|\Z)", re.DOTALL)
# Une cle cost dans le frontmatter : ligne indentee `  key: value` sous un `cost:`.
_COST_KEY_LINE = re.compile(r"^([ \t]+)([A-Za-z_][\w]*)\s*:\s*(.*?)\s*$")


def _strip_yaml_inline_comment(s: str) -> str:
    """Retire un commentaire YAML inline (`` # ...``) hors d'une valeur quotee.

    Un ``#`` ne compte comme debut de commentaire que s'il est precede d'un blanc
    (espace/tab) : un ``#`` colle a un caractere (ex: URL ``http://h#frag``) ou a
    l'interieur de guillemets est preserve (issue #8921-1 : les frontmatters reels
    portent leur justification en commentaire de fin de ligne -- ``cpu_min: 1  #
    cpu-only`` -- qu'il faut ignorer pour juger l'equivalence, sans quoi ``1`` est
    declare divergent de... ``1``).
    """
    quote = None
    for i, ch in enumerate(s):
        if quote:
            if ch == quote:
                quote = None
        elif ch in "\"'":
            quote = ch
        elif ch == "#" and i > 0 and s[i - 1] in " \t":
            return s[:i].rstrip()
    return s


def _normalize_cost_value(v) -> str:
    """Normalise une valeur cost (str YAML du frontmatter OU objet JSON de metadata)
    en une cle de comparaison canonique, insensible aux commentaires inline, a la
    casse, aux guillemets et a l'ecriture numerique (issues #8919 + #8921-1/#8921-2).

    Rend str YAML ("none", "true", "0.10", "1  # cpu-only") et objet JSON (None,
    True, 0.1, 1) comparables : ``None`` / "none" / "null" / "~" -> "none" ;
    booleens -> "true"/"false" ; nombres -> forme canonique ``str(float)``
    (``0.10`` == ``0.1``, ``1`` == ``1.0`` -- #8921-2 : la comparaison est
    numerique la ou elle etait textuelle) ; chaines -> depouillees du commentaire
    inline (#8921-1), des guillemets et lowercasees.
    """
    if v is None:
        return "none"
    if isinstance(v, bool):  # NB: avant int (bool sous-classe de int en Python)
        return "true" if v else "false"
    if isinstance(v, (int, float)):
        f = float(v)
        if f != f or f in (float("inf"), float("-inf")):  # nan/inf -> texte brut
            return str(v)
        return str(f)  # #8921-2 : forme canonique (1 -> "1.0", 0.1 -> "0.1")
    s = str(v).strip()
    s = _strip_yaml_inline_comment(s).strip()  # #8921-1 : retire ` # commentaire`
    if len(s) >= 2 and s[0] in "\"'" and s[-1] == s[0]:
        s = s[1:-1]
    low = s.lower()
    if low in ("none", "null", "~", ""):
        return "none"
    try:  # #8921-2 : comparaison NUMERIQUE (0.10 == 0.1, pas textuelle)
        f = float(low)
    except ValueError:
        return low
    if f != f or f in (float("inf"), float("-inf")):  # nan/inf -> texte brut
        return low
    return str(f)


def _parse_frontmatter_cost(md_text: str) -> dict | None:
    """Parse le sous-bloc ``cost:`` d'un frontmatter YAML en tete de cellule.

    Parser manuel (le detecteur reste stdlib-only, sans PyYAML -- cf
    ``check_cost_metadata.parse_cost_frontmatter`` qui, lui, import yaml mais
    n'est pas un gate CI leger). Structure attendue (cas #8904/#8916) :

        ---
        title: Foo/bar
        cost:
          api_usd_est: 0.0
          cpu_min: 15
          reduced_pedagogical: path/to/nb.ipynb
          free_alternative: null
        ---
        # H1 ...

    Retourne ``{key: raw_value_str}`` pour les cles du bloc ``cost:`` (None si la
    cellule n'a pas de frontmatter ou pas de bloc ``cost:``). Les valeurs brutes
    sont normalisees plus tard par ``_normalize_cost_value``.
    """
    m = FRONTMATTER_RE.match(md_text)
    if not m:
        return None
    cost: dict[str, str] = {}
    in_cost = False
    cost_indent: str | None = None
    for line in m.group(1).split("\n"):
        if not in_cost:
            if re.match(r"^cost\s*:\s*$", line):
                in_cost = True
            continue
        kv = _COST_KEY_LINE.match(line)
        if kv and kv.group(1) and not line.lstrip().startswith("#"):
            # Ligne indentee `  key: value` -> cle du bloc cost.
            cost[kv.group(2)] = kv.group(3)
        elif line.strip() == "":
            continue  # ligne vide dans le bloc cost -> on reste dedans
        elif re.match(r"^\S", line):
            # Ligne non indentee -> on sort du bloc cost (ex: autre cle top-level).
            in_cost = False
    return cost or None


def _cost_equivalent(base_frontmatter_cost: dict, head_metadata_cost: dict | None
                     ) -> tuple[bool, list[str]]:
    """Compare champ-par-champ le cost du frontmatter base vs le metadata.cost head.

    Retourne ``(equivalent, divergent_fields)``. Un champ diverge si sa valeur
    normalisee differe (ou s'il manque d'un cote) -- SAUF deux progres legitimes
    d'une migration (issue #8921-3) :

    * ``base=none -> head=valeur`` (ex: ``free_alternative`` null -> chemin reel) :
      une apparition de valeur est un GAIN, jamais une perte de contenu.
    * ``metadata_written`` : horodatage d'ecriture, rafraichi au moment de la
      migration -> exclu (une date plus recente est le comportement attendu, pas
      une divergence).

    Le test reste mordant sur le piege de #8908/#8912/#8914 : ``metadata.cost`` y
    existait deja mais n'etait PAS equivalent (``cpu_min`` 0 au lieu de 20/45,
    ``reduced_pedagogical`` None au lieu d'un chemin) -> la "suppression seche"
    doit rester signaler.
    """
    head = head_metadata_cost or {}
    divergent: list[str] = []
    for key, base_val in base_frontmatter_cost.items():
        if key == "metadata_written":  # #8921-3b : date rafraichie = attendue
            continue
        base_norm = _normalize_cost_value(base_val)
        if base_norm == "none":  # #8921-3a : none -> valeur = gain, pas perte
            continue
        if base_norm != _normalize_cost_value(head.get(key)):
            divergent.append(key)
    return (len(divergent) == 0, divergent)


def _frontmatter_non_cost_keys(md_text: str) -> list[str]:
    """Cles top-level du frontmatter autres que ``title`` et le sous-bloc ``cost:``.

    Une cle informative colocataire (ex: ``notes:``) doit etre migree vers
    ``metadata.cost`` (``notes`` -> ``metadata.cost.notes``) pour que la
    suppression du frontmatter soit invisible ; sinon sa perte est signalee
    (issue #8921-4, cas Claudish : 5 lignes de routage perdues en silence parce
    que le strip retirait le frontmatter ENTIER sur la seule foi du ``cost:``).
    """
    m = FRONTMATTER_RE.match(md_text)
    if not m:
        return []
    extras: list[str] = []
    in_cost = False
    for line in m.group(1).split("\n"):
        if re.match(r"^cost\s*:\s*$", line):
            in_cost = True
            continue
        if in_cost:
            if re.match(r"^\S", line):  # non-indente -> on sort du bloc cost
                in_cost = False
            else:
                continue  # encore dans le bloc cost
        kv = re.match(r"^([A-Za-z_][\w]*)\s*:", line)  # cle top-level (non indente)
        if kv and kv.group(1) != "title":
            extras.append(kv.group(1))
    return extras


def _normalize(md_text: str) -> str:
    """Normalise le contenu markdown pour la comparaison de volume.

    Retire les transformations LEGITIMES du rollout #3966 (titre H1-H6 ->
    callout blockquote `> **X :**`) afin qu'une demotion honnete laisse une
    empreinte identique (pas de signal), puis retire les espaces. Une perte
    reelle de contenu (cellule tronquee) se traduit par une chute du volume.
    """
    # 1. Marqueurs de titre en debut de ligne : "## Foo" -> "Foo".
    t = re.sub(r"^[ \t]*#{1,6}[ \t]+", "", md_text, flags=re.M)
    # 2. Callouts blockquote de la forme "> **Mot :** ..." (leger data du
    #    rollout #3966) : on retire la LIGNE-entiere de callout quand elle
    #    n'est QU'un marqueur (pas de contenu supplaitre apres). Cela evite
    #    qu'un titre legitiment demote en callout soit compte comme "nouveau"
    #    contenu par rapport au titre original.
    t = re.sub(r"^[ \t]*>\s*\*\*[^*\n]*:\*\*\s*$", "", t, flags=re.M)
    # 3. Contenu des blocs fenced (code/mermaid) : on ne retient que les
    #    caracteres de MOTS (lettres/chiffres/accents). Le remplacement d'un
    #    bloc ASCII par un bloc Mermaid equivalent (#11962/#3801) conserve
    #    chaque label mais debarrasse le padding box-drawing (`+---+`, `->`,
    #    espaces d'alignement) -- le volume BRUT chute mecaniquement sous le
    #    seuil alors que l'information est intacte (mesure sur PR #11998 :
    #    ratio 0.656 sur une conversion sans perte). Symetriquement, une
    #    VRAIE troncature de bloc fenced (labels effaces) reste detectee :
    #    ce sont les mots qui portent l'information, pas l'art ASCII.
    #    Meme slot design que l'exception frontmatter-cost (#8904/#8919) :
    #    distinguer la transformation legitime de la troncature reelle.
    def _fence_words(content: str) -> str:
        return re.sub(r"[^0-9A-Za-zÀ-ÿ_]+", "", content)
    t = re.sub(r"(```[^\n`]*\n)(.*?)(```)", lambda m: m.group(1) + _fence_words(m.group(2)) + m.group(3), t, flags=re.DOTALL)
    # 4. Espaces : on compare le volume de PROSE, pas la mise en forme.
    t = re.sub(r"\s+", "", t)
    return t


def _norm_len(md_text: str) -> int:
    return len(_normalize(md_text))


def extract_md_cells(nb: dict) -> list[tuple[int, str | None, str]]:
    """Retourne [(cell_idx, cell_id, source_str)] pour les cellules markdown.

    ``cell_id`` est l'attribut ``id`` nbformat 4.5+ quand present, sinon ``None``.
    L'ID est utilise par ``_compare_cells`` pour matcher cellule-par-cellule
    quand les reorderings preservent les IDs (cf. c.8254, bug fondateur : un
    reorder pur qui preserve le count + le multiset d'IDs etait signale a tort
    comme truncated parce que la comparaison index-par-index croisait des cellules
    differentes apres decalage).
    """
    out = []
    for idx, c in enumerate(nb.get("cells", [])):
        if c.get("cell_type") != "markdown":
            continue
        src = c.get("source", [])
        src = "".join(src) if isinstance(src, list) else (src or "")
        cid = c.get("id") or None
        out.append((idx, cid, src))
    return out


def _collect_motifs(nb: dict, include_aliases: bool = False) -> dict:
    """Compte les occurrences de chaque motif structurant dans le notebook.

    Retourne {motif_label: count} + {'nav_links': count}. La comparaison
    base/head revelera les motifs disparus (count tombe a 0).

    ``include_aliases`` (mode traduction #13548) : ajoute au compte les formes
    EN des motifs (Objectives, Prerequisites, ...) -- cote FR comme cote EN --
    de sorte qu'un motif traduit fidement n'est pas lu comme disparu.
    """
    counts: dict = {}
    full_md = "\n".join(src for _, _, src in extract_md_cells(nb))
    for pat, label in MOTIF_PATTERNS:
        n = len(pat.findall(full_md))
        if include_aliases:
            alias = MOTIF_TRANSLATION_ALIASES.get(label)
            if alias is not None:
                n += len(alias.findall(full_md))
        counts[label] = n
    # Liens de navigation : le compte d'INSTANCES reste publie (statistique de
    # volume), mais la decision de perte se prend ailleurs, sur les CIBLES
    # DISTINCTES vivantes (``nav_map``, regle #17392) : compter les instances
    # faisait passer un dedoublonnage de bloc legacy pour une perte.
    nav_map: dict[str, set[str]] = {}
    for m in NAV_LINK_RE.finditer(full_md):
        parts = _NAV_LINK_PARTS_RE.match(m.group(0))
        if parts is None:
            continue
        tgt = _nav_target_identity(parts.group("url"))
        nav_map.setdefault(tgt, set()).add(parts.group("text").strip())
    counts["nav_links"] = len(NAV_LINK_RE.findall(full_md))
    counts["nav_map"] = nav_map
    return counts


def read_notebook_at_ref(nb_path: Path, ref: str) -> dict | None:
    """Lit le contenu d'un notebook a un ref git donne via `git show ref:path`."""
    rel = nb_path.as_posix()
    try:
        out = subprocess.run(
            ["git", "show", f"{ref}:{rel}"],
            capture_output=True, text=True, encoding="utf-8", check=False,
        )
    except (FileNotFoundError, OSError):
        return None
    if out.returncode != 0 or not out.stdout:
        return None
    try:
        return json.loads(out.stdout)
    except json.JSONDecodeError:
        return None


def path_exists_at_ref(nb_path: Path, ref: str) -> bool:
    """True si le chemin existe a ce ref (``git cat-file -e``), False sinon.

    Permet de distinguer un notebook **NOUVEAU** (absent a la base -> il n'y a
    rien a comparer, on l'exempte) d'un notebook **existant mais illisible**
    (``read_notebook_at_ref`` renvoie None -> detecteur casse ou ref git
    manquant -> on le signale en rc=2 pour que le garde anti-auto-desarmement
    (#8655/#8662) continue de fail loud). Sans cette distinction, toute creation
    de notebook tripe le garde : un fichier absent a la base est lu comme
    "unreadable" et fait echouer la CI sur une fausse perte de contenu.

    NB: un ref git **invalide** fait aussi echouer ``cat-file -e`` (sur tous les
    chemins) ; on valide donc le ref separement via ``ref_resolves`` AVANT
    d'appeler cette fonction, sinon un BASE casse desarmerait silencieusement le
    garde (tout semblerait "nouveau").
    """
    rel = nb_path.as_posix()
    try:
        out = subprocess.run(
            ["git", "cat-file", "-e", f"{ref}:{rel}"],
            capture_output=True, check=False,
        )
    except (FileNotFoundError, OSError):
        return False
    return out.returncode == 0


def ref_resolves(ref: str) -> bool:
    """True si le ref git existe (``git cat-file -e <ref>``), False sinon.

    Garde anti-regression : si le ref de base est invalide (ref manquant,
    actions/checkout rate), ``path_exists_at_ref`` renverrait False pour tous
    les chemins et toute la PR semblerait "nouveau fichier" -> rc=0 ->
    desarmement silencieux du garde #8655/#8662. On valide le ref en amont pour
    que ce cas reste un rc=2 (fail loud preserve).
    """
    try:
        out = subprocess.run(
            ["git", "cat-file", "-e", ref],
            capture_output=True, check=False,
        )
    except (FileNotFoundError, OSError):
        return False
    return out.returncode == 0


_MERGE_BASE_WARNED = False


def resolve_base(base_ref: str, head_ref: str | None = None) -> str:
    """Renvoie le ref de BASE DE FUSION a comparer, ou ``base_ref`` tel quel.

    #29309 : le garde comparait le carnet au blob de la POINTE de la branche
    de base (``origin/main``). Sur une branche en retard, tout ce que ``main``
    a gagne depuis le point de branchement passait pour une perte de la PR :
    un ``LOST_NAV_LINKS`` bloquait alors que la fusion ne perd rien. La base
    pertinente est le POINT DE BRANCHEMENT : ``git merge-base <base_ref>
    <tete>`` -- la meme forme trois-points que les autres ratchets base-vs-PR
    (``check_exec_ratchet.resolve_base``, ``check_kernel_drift.resolve_base``,
    ``check_output_collapse.resolve_base``...). Le nom et la forme suivent la
    convention de la famille.

    ``head_ref`` ``None`` = working tree : la tete lue est alors ``HEAD`` (le
    checkout de la CI est le commit de fusion de la PR -- son parent 1 est
    ``main`` a l'instant de la synchronisation, pas sa pointe).

    ECHEC = base conservee telle quelle. Un ``merge-base`` illisible (clone
    partiel ``--filter=blob:none``, objets manquants) ne doit pas DESARMER le
    garde : on compare alors a la base fournie, c'est-a-dire au comportement
    d'avant -- plus strict, donc fail loud. La base de fusion est un
    perfectionnement de la base de comparaison, jamais une porte de sortie.
    L'echec est signale sur stderr (une fois par processus) pour que le
    verdict ne soit jamais juge plus strict sans que cela se voie.
    """
    global _MERGE_BASE_WARNED
    head = head_ref or "HEAD"

    def _fallback(reason: str) -> str:
        global _MERGE_BASE_WARNED
        if not _MERGE_BASE_WARNED:
            _MERGE_BASE_WARNED = True
            print(f"[MERGE-BASE] indisponible ({reason}) -- comparaison sur la "
                  f"base fournie {base_ref} (comportement d'avant, plus "
                  "strict) ; le verdict n'est pas desarme pour autant",
                  file=sys.stderr)
        return base_ref

    try:
        out = subprocess.run(
            ["git", "merge-base", base_ref, head],
            capture_output=True, text=True, check=False,
            encoding="utf-8", errors="replace",
        )
    except (FileNotFoundError, OSError) as exc:
        return _fallback(str(exc))
    if out.returncode != 0:
        return _fallback(out.stderr.strip() or f"exit {out.returncode}")
    sha = out.stdout.strip()
    return sha or _fallback("merge-base vide")


def _compare_cells(base_md: list[tuple[int, str | None, str]],
                   head_md: list[tuple[int, str | None, str]],
                   head_cost: dict | None = None,
                   drop_threshold: float = DROP_THRESHOLD) -> list[dict]:
    """Compare cellule-par-cellule (INDEX STABLE requis, design #1 #8655).

    Ne descend au niveau cellule QUE quand le nombre de cellules markdown est
    inchange entre base et head ; sinon une fusion/scission decale les index et
    produirait des faux positifs position-par-position (26 FP observes sur
    Texte-10-Inference-LLM-Locale-Python.ipynb, cite dans l'issue). Retourne les cellules tronquees.

    **c.8254 (reorder-safe matching)** : l'appariement par ``cell_id``
    (attribut nbformat 4.5+ ``id``) porte sur le **sous-ensemble id-e stable** :
    les cellules qui exposent un ``id`` sont appariees par ID quand les deux
    versions ont le **meme ensemble** d'IDs (non vide) ; les cellules **sans
    id** (le residu) sont appariees par index. Un reorder pur n'est donc plus
    confondu avec une perte de contenu **meme quand une seule cellule markdown
    manque d'``id``** (fix #10873) -- l'ancienne politique all-or-nothing
    basculait le notebook entier en mode index des qu'une cellule etait sans
    id (150/1017 notebooks exposes, FP #10725). Si les ensembles d'IDs
    different ou sont vides des deux cotes (substitution, ajout/suppression),
    on retombe sur l'appariement par index (legacy) : le multiset-stable est
    un signal fort "la PR a reordonne, sans toucher au contenu" vs "la PR a
    ajoute/supprime une cellule, l'index-parallel n'est pas une hypothese
    sure".

    ``head_cost`` = ``nb_head['metadata']['cost']`` : permet de reconnaitre une
    migration LEGITIME frontmatter ``cost:`` -> ``metadata.cost`` (issue #8919).
    Quand la cellule base porte un bloc ``cost:`` equivalent champ-par-champ au
    ``head_cost``, on retire le frontmatter du texte de base AVANT le ratio (la
    cellule migree est invisible, comme une demotion #3966). Si le cost diverge
    ou disparait sans migration, on signale ``FRONTMATTER_COST_DIVERGENCE`` -- le
    gate reste mordant sur la suppression seche (piege #8908/#8912/#8914).

    #8921 : le strip n'a lieu QUE si (a) le cost est equivalent ET (b) aucune cle
    informative colocataire (ex: ``notes:``) n'est reste sur le carreau. Une cle
    non migree vers ``metadata.cost`` est nommee divergente (cas Claudish : le
    strip du frontmatter entier faisait disparaitre ``notes:`` en silence). Les
    commentaires YAML inline sont ignores (#8921-1), la comparaison est numerique
    (#8921-2), et ``none -> valeur`` / ``metadata_written`` sont des progres
    legitimes, pas des divergences (#8921-3).
    """
    findings: list[dict] = []
    if len(base_md) != len(head_md):
        return findings  # compte modifie -> la comparaison fichier suffit

    # #22307 : vue (index, texte NORMALISE) de TOUTES les cellules markdown de
    # la tete, utilisee pour reconnaitre un deplacement de frontiere entre deux
    # cellules voisines. Construite une fois : la recherche du texte retire est
    # un balayage sur du texte deja normalise, pas une re-normalisation par
    # couple (segment x cellule) -- #22308 (review, reserve 2) : le commentaire
    # decrivait deja cette optimisation, il est maintenant vrai.
    head_cells_view = [(h_idx, _normalize(h_src)) for h_idx, _cid, h_src in head_md]

    # Fix #10873 (court-circuit multiset) : si le multiset des contenus
    # normalises est identique entre base et head, aucune perte de contenu
    # n'est possible -- c'est une permutation pure. On retourne zero finding
    # AVANT toute strategie d'appariement (il subsume le cas id-e sans le
    # contredire) : une strategie d'appariement ne peut produire un finding
    # que si un contenu a change, et un multiset identique garantit que
    # chaque contenu est preserve. Une vraie troncature ou substitution
    # produit une chaine differente, donc un multiset different, et le
    # court-circuit ne s'arme pas (le gate reste mordant).
    # NB : egalite du MULTISET DES CHAINES (tri des contenus normalises),
    # PAS des totaux de caracteres -- deux chaines distinctes peuvent
    # totaliser la meme longueur (une substitution meme-longueur serait un
    # blanc-seing sur un critere de totaux, cf #10873 commentaire 08:09).
    base_multiset = sorted(_normalize(b_src) for _, _, b_src in base_md)
    head_multiset = sorted(_normalize(h_src) for _, _, h_src in head_md)
    if base_multiset == head_multiset:
        return findings

    # c.8254 + fix #10873 : apparier par ID le sous-ensemble id-e stable
    # (cellules exposant un ``cell_id``), par index le residu (cellules sans
    # id). L'ancienne politique all-or-nothing basculait le notebook entier en
    # mode index des qu'une cellule md etait sans id.
    base_with_id = [(b_idx, cid, b_src) for b_idx, cid, b_src in base_md if cid is not None]
    head_with_id = [(h_idx, cid, h_src) for h_idx, cid, h_src in head_md if cid is not None]
    base_id_set = {cid for _, cid, _ in base_with_id}
    head_id_set = {cid for _, cid, _ in head_with_id}
    # Paires (b_idx, b_src, h_idx, h_src) retenues par la strategie
    # d'appariement. On les COLLECTE avant d'emettre : le budget de croissance
    # par cellule cible (#22307) se calcule sur l'ensemble des paires, donc il
    # doit etre connu avant le premier finding.
    pairs: list[tuple[int, str, int, str]] = []
    if base_id_set == head_id_set and base_id_set:
        # Meme ensemble d'IDs (non vide) : on apparie par ID le sous-ensemble
        # id-e (iterant sur head, donc h_idx = position actuelle dans le
        # notebook modifie, ce que le reviewer veut voir), puis par index le
        # residu sans id (compte identique garanti par le garde de longueur
        # ci-dessus : len(base_with_id) == len(head_with_id) car les deux
        # ensembles d'IDs sont egaux et de meme cardinal).
        base_by_id = {cid: (b_idx, b_src) for b_idx, cid, b_src in base_with_id}
        for h_idx, h_cid, h_src in head_with_id:
            b_idx, b_src = base_by_id[h_cid]
            pairs.append((b_idx, b_src, h_idx, h_src))
        base_residue = [t for t in base_md if t[1] is None]
        head_residue = [t for t in head_md if t[1] is None]
        for (b_idx, _, b_src), (h_idx, _, h_src) in zip(base_residue, head_residue):
            pairs.append((b_idx, b_src, h_idx, h_src))
    else:
        # IDs absents OU ensembles differents (#19870 substitution pure) : on
        # ne peut pas apparier par ID. Avant l'appariement par index legacy,
        # on retire l'**intersection multiset** des contenus normalises : pour
        # chaque chaine presente cote base ET cote head, on enleve ``min(count_base,
        # count_head)`` exemplaires de chaque cote. Ces cellules-la etaient
        # byte-identiques apres normalisation et ne peuvent pas etre une perte
        # de contenu (issue #19870 PyMC-04 : 6 cellules intactes sur 36
        # declenchaient 15 faux positifs TRUNCATED_CELL parce que
        # l'index-legacy croisait des cellules sans rapport apres la
        # substitution `fuse-16 -> lecture-marginales`). Le residu qui reste
        # n'est compose QUE de cellules reellement modifiees (les 8 reductions
        # + la cellule creee) ; l'appariement par index sur ce residu, devenu
        # trivial, ne produit plus de faux positifs croises.
        #
        # Garde anti-blanc-seing (review #19893) : le court-circuit
        # ci-dessus epingle le MULTISET DES CHAINES, PAS les TOTAUX de
        # caracteres. ``test_zero_id_equal_totals_truncation_compensated_signals``
        # est le temoin : totaux normalises egaux (vraie troncature d'une
        # cellule compensee par l'expansion d'une autre) mais multiset
        # different -- le court-circuit ne s'arme pas, l'intersection ne
        # retire rien (4 chaines distinctes), l'appariement index residual
        # signale la troncature. Une substitution MEME-LONGUEUR preservee,
        # elle, ne signale pas (ratio 1.0) : voir
        # ``test_zero_id_same_length_substitution_preserved_no_signal``.
        from collections import Counter
        base_counter: Counter[str] = Counter(_normalize(b_src) for _, _, b_src in base_md)
        head_counter: Counter[str] = Counter(_normalize(h_src) for _, _, h_src in head_md)
        # Cles presentes des deux cotes (count > 0 base ET count > 0 head).
        shared_keys = set(base_counter) & set(head_counter)

        def _residue(items: list[tuple[int, str | None, str]]) -> list[tuple[int, str | None, str]]:
            seen: Counter[str] = Counter()
            out: list[tuple[int, str | None, str]] = []
            for tup in items:
                n = _normalize(tup[2])
                if n in shared_keys and seen[n] < min(base_counter[n], head_counter[n]):
                    seen[n] += 1
                    continue
                out.append(tup)
            return out

        base_residue = _residue(base_md)
        head_residue = _residue(head_md)
        # Si la multiset est differente (donc court-circuit ci-dessus n'a pas
        # arme) mais les residus sont de meme longueur, on apparie par index
        # sur le residu -- c'est l'appariement trivial : seules les cellules
        # reellement modifiees y figurent, dans l'ordre du notebook.
        for (b_idx, _, b_src), (h_idx, _, h_src) in zip(base_residue, head_residue):
            pairs.append((b_idx, b_src, h_idx, h_src))
        # Comptes inegaux apres intersection : la difference releve de la
        # comparaison fichier (deja faite par l'appelant au-dela de
        # ``_compare_cells``) -- ici on ne double-compte pas.

    # #22307 : budget de croissance par cellule de tete. Un deplacement de
    # frontiere ne peut etre credite qu'a une cellule qui a REELLEMENT grossi
    # par rapport a sa version de base ; sans cette mesure, une cellule qui
    # perd son texte alors qu'une AUTRE cellule en portait deja une copie
    # identique (duplication en base) passerait pour un deplacement -- c'est
    # le faux negatif que les temoins de troncature mesurent.
    head_growth: dict[int, int] = {}
    for _b_idx, b_src, h_idx, h_src in pairs:
        # #22308 (review, reserve 1) : la croissance se mesure sur le MEME
        # texte de base que le ratio -- le frontmatter cost migre (#8919)
        # n'est pas une decroissance de la cellule d'accueil.
        ratio_src, _div = _cost_migration_view(b_src, head_cost)
        head_growth[h_idx] = head_growth.get(h_idx, 0) + (
            _norm_len(h_src) - _norm_len(ratio_src))

    for b_idx, b_src, h_idx, h_src in pairs:
        _emit_cell_finding(b_idx, b_src, h_idx, h_src, head_cost, findings,
                           drop_threshold, head_cells=head_cells_view,
                           head_growth=head_growth)
    return findings


def _is_blocking_finding(finding: dict) -> bool:
    """True si ce finding participe au verdict binaire ``--check``.

    Deux familles n'y participent pas : les ``*_JUSTIFIED_BY_BODY`` (porte
    assumee par l'auteur de la PR, #13491/#17727) et les
    ``NON_BLOCKING_KINDS`` (``RELOCATED_CELL``, #22307). Les trois restent
    dans ``result["findings"]`` : le garde ne masque rien, il qualifie.
    """
    kind = str(finding.get("kind", ""))
    if kind.endswith("JUSTIFIED_BY_BODY"):
        return False
    return kind not in NON_BLOCKING_KINDS


def _cost_migration_view(b_src: str, head_cost: dict | None) -> tuple[str, list[str] | None]:
    """Texte de base pour tout calcul de volume (ratio, croissance).

    Applique la migration frontmatter ``cost:`` (#8919) : si la cellule base
    porte un bloc cost equivalent au ``head_cost`` et qu'aucune cle
    informative colocataire n'est restee sur le carreau (#8921-4), le
    frontmatter est retire -- une migration n'est ni une perte ni une
    decroissance. Retourne ``(texte de base, divergences)`` ; les divergences
    ne servent qu'a l'emission du finding FRONTMATTER_COST_DIVERGENCE.

    #22308 (review NanoClaw, reserve 1) : ``head_growth`` doit se mesurer sur
    CE meme texte. Calcule sur le ``b_src`` brut, la croissance d'une cellule
    d'accueil qui avait le frontmatter dans sa propre base est sous-estimee
    du volume du frontmatter absorbe, et la garde comptable peut refuser un
    deplacement legitime (TRUNCATED_CELL bloquant a tort).
    """
    base_cost = _parse_frontmatter_cost(b_src)
    if base_cost is None:
        return b_src, None
    equiv, divergent = _cost_equivalent(base_cost, head_cost)
    unmigrated = [k for k in _frontmatter_non_cost_keys(b_src)
                  if not (head_cost and k in head_cost)]
    if equiv and not unmigrated:
        return FRONTMATTER_RE.sub("", b_src, count=1), None
    return b_src, divergent + unmigrated


def _relocated_targets(b_src: str, h_idx: int, h_src: str,
                       head_cells: list[tuple[int, str]],
                       head_growth: dict[int, int] | None = None) -> dict | None:
    """Ce que la cellule a perdu survit-il verbatim dans une AUTRE cellule ?

    Compare les lignes de la cellule de base a celles de la cellule appariee
    (``difflib.SequenceMatcher``, opcodes ``delete``/``replace``), decoupe le
    retire en paragraphes (separateur : ligne blanche) et cherche chaque
    paragraphe d'au moins ``RELOC_MIN_SEGMENT_CHARS`` caracteres normalises
    dans le texte normalise d'une cellule markdown de la tete **dont l'index
    differe de** ``h_idx``.

    ``head_growth`` est le discriminant qui empeche le blanc-seing : le texte
    « deplace » doit avoir fait **grossir** sa cellule d'accueil par rapport a
    la version de base de celle-ci. Chercher une simple presence verbatim
    suffirait a absoudre une vraie troncature des lors qu'une cellule du carnet
    portait deja une copie identique du meme texte (duplication) : le contenu
    perdu y serait « retrouve » sans avoir jamais bouge. Trois temoins de
    troncature mesurent exactement cette forme -- une cellule ``alpha`` et une
    cellule ``bravo`` de meme corps, ``bravo`` tronquee : sans ce budget, la
    copie d'``alpha`` absoudrait la perte de ``bravo``.

    Retourne ``None`` -- donc ``TRUNCATED_CELL`` bloquant -- des qu'un
    paragraphe significatif ne se retrouve nulle part ailleurs, quand une
    cellule d'accueil n'a pas grossi, ou quand la fraction expliquee n'atteint
    pas ``RELOC_MIN_ACCOUNTED_RATIO`` : une cellule qui perd 900 c dont 100 c
    sont retrouves ailleurs reste une perte. Les paragraphes courts ne sont
    jamais « excuses » ; ils pesent au denominateur sans jamais grossir le
    numerateur.

    ``b_src`` est le texte de base APRES strip du frontmatter ``cost:`` migre
    (#8919/#8921) : une migration de frontmatter n'est pas un retrait.

    ``head_cells`` porte le texte deja NORMALISE (vue construite une fois par
    l'appelant) : la recherche interne est un balayage, sans re-normalisation.

    Le finding parle du **corpus**, pas de la cellule citee (#22308 review,
    reserve 4) : un bloc deplace vers une cellule sans rapport avec son
    origine est quand meme un contenu conserve -- c'est l'arbitrage assume
    face a #17040 (fusion de lectures voisines), qui justifie de sortir
    RELOCATED_CELL du verdict binaire.
    """
    b_lines = b_src.splitlines()
    if not b_lines:
        return None
    matcher = difflib.SequenceMatcher(a=b_lines, b=h_src.splitlines(), autojunk=False)
    removed: list[str] = []
    for tag, i1, i2, _j1, _j2 in matcher.get_opcodes():
        if tag in ("delete", "replace"):
            removed.extend(b_lines[i1:i2])
    if not removed:
        return None
    removed_chars = len(_normalize("\n".join(removed)))
    if removed_chars < RELOC_MIN_SEGMENT_CHARS:
        return None

    # Decoupage en paragraphes : une ligne blanche separe deux blocs de prose.
    # Le separateur lui-meme n'est jamais du contenu a retrouver.
    segments: list[str] = []
    current: list[str] = []
    for line in removed:
        if line.strip():
            current.append(line)
        elif current:
            segments.append("\n".join(current))
            current = []
    if current:
        segments.append("\n".join(current))

    hits: list[int] = []
    accounted = 0
    for seg in segments:
        seg_norm = _normalize(seg)
        if len(seg_norm) < RELOC_MIN_SEGMENT_CHARS:
            continue  # trop court pour beneficier de l'excuse
        found_in: int | None = None
        for other_idx, other_norm in head_cells:
            if other_idx == h_idx:
                continue  # se deplacer dans sa propre cellule n'est pas un deplacement
            if head_growth is not None and head_growth.get(other_idx, 0) <= 0:
                # La cellule d'accueil n'a pas grossi : elle portait deja ce
                # texte en base (duplication), rien n'y a ete deplace.
                continue
            if seg_norm in other_norm:
                found_in = other_idx
                break
        if found_in is None:
            return None
        accounted += len(seg_norm)
        if found_in not in hits:
            hits.append(found_in)
    if not hits:
        return None
    if accounted < RELOC_MIN_ACCOUNTED_RATIO * removed_chars:
        return None
    # Comptabilite : ce qui est declare deplace doit tenir dans la croissance
    # reellement mesuree des cellules d'accueil.
    if head_growth is not None and accounted > sum(head_growth.get(i, 0) for i in hits):
        return None
    return {
        "relocated_to": sorted(hits),
        "relocated_chars": accounted,
        "removed_chars": removed_chars,
    }


def _emit_cell_finding(b_idx: int, b_src: str,
                       h_idx: int, h_src: str,
                       head_cost: dict | None,
                       findings: list[dict],
                       drop_threshold: float = DROP_THRESHOLD,
                       head_cells: list[tuple[int, str]] | None = None,
                       head_growth: dict[int, int] | None = None) -> None:
    """Emet un finding TRUNCATED_CELL, RELOCATED_CELL ou FRONTMATTER_COST_DIVERGENCE.

    Facteur commun aux deux strategies d'appariement (ID stable / index legacy)
    dans ``_compare_cells``. La migration frontmatter cost (#8919) et le strip
    des cles informatives colocataires (#8921) s'appliquent identiquement.

    ``head_cells`` = toutes les cellules markdown de la tete, ``(idx, texte
    normalise)`` -- la normalisation est faite une fois par l'appelant.
    Fourni, il permet de reconnaitre un **deplacement de frontiere** (#22307) :
    le texte retire d'ici existe-t-il encore ailleurs dans le carnet ? Si oui,
    le finding est qualifie ``RELOCATED_CELL`` et sort du verdict binaire.
    Omis (``None``), le comportement historique est preserve a l'identique.
    """
    # Migration frontmatter cost -> metadata.cost (#8919, #8921-4) : le texte
    # de base pour le ratio est calcule par _cost_migration_view, PARTAGE avec
    # le budget de croissance head_growth (#22308 review, reserve 1) -- meme
    # texte, meme mesure, sinon la garde comptable du deplacement desynchronise.
    b_src_ratio, divergent_cost = _cost_migration_view(b_src, head_cost)
    b_norm = _norm_len(b_src_ratio)
    h_norm = _norm_len(h_src)
    if b_norm < MIN_ORIG_CHARS:
        return  # cellule d'origine trop courte pour qu'une chute soit du bruit
    if h_norm < drop_threshold * b_norm:
        ratio = (h_norm / b_norm) if b_norm else 0.0
        finding = {
            "kind": "TRUNCATED_CELL",
            "cell_idx": h_idx,
            "before_chars": b_norm,
            "after_chars": h_norm,
            "ratio": round(ratio, 3),
            "threshold": drop_threshold,
            "before_excerpt": b_src.strip().split("\n", 1)[0][:90],
            "after_excerpt": h_src.strip().split("\n", 1)[0][:90],
        }
        # #22307 : avant de declarer une perte, verifier que le texte retire
        # n'a pas simplement change de cellule. La question du garde est
        # "ce contenu existe-t-il encore dans la tete ?", pas "cette position
        # a-t-elle garde son volume".
        if head_cells:
            relocated = _relocated_targets(b_src_ratio, h_idx, h_src, head_cells,
                                           head_growth)
            if relocated:
                finding["kind"] = "RELOCATED_CELL"
                finding.update(relocated)
        findings.append(finding)
    if divergent_cost:
        # Le bloc cost a disparu de la cellule SANS migration equivalente :
        # perte reelle de cost (le squelette metadata.cost ne suffit pas).
        findings.append({
            "kind": "FRONTMATTER_COST_DIVERGENCE",
            "cell_idx": h_idx,
            "divergent_fields": divergent_cost,
        })


def _compare_motifs(base_counts: dict, head_counts: dict,
                    nav_base_path: Path | None = None,
                    nav_base_ref: str | None = None) -> list[dict]:
    """Signale les motifs structurants disparus (present en base, absent en head).

    Liens de navigation -- regle des CIBLES DISTINCTES VIVANTES (#17392).
    L'identite d'un lien est sa cible normalisee (ancre ignoree), pas son
    occurrence : dedoublonner un bloc de navigation legacy conserve chaque
    cible et n'est pas une perte. Une cible de base absente de la tete est
    PERDUE si et seulement si AUCUNE de ces trois excuses ecrites ne
    s'applique :

      (e1) la cible etait MORTE en base (fichier inexistant a la revision de
           base, verifie via ``nav_base_path``/``nav_base_ref``) -- sa
           disparition est une REPARATION, pas une perte ;
      (e2) un libelle de son lien de base a REELLEMENT ete deplace : il
           survit en tete pointant une cible qu'il ne pointait PAS deja
           en base (appariement libelle->cible change ; decision ai-01
           2026-09-24, option a). Un libelle generique qui survit sur une
           cible qu'il pointait deja en base n'est PAS un deplacement --
           la perte reste visible ;
      (e3) les cibles distinctes NOUVELLES gagnees en tete compensent les
           perdues (BORNEE 1:1 : N cibles gagnees n'excusent que N cibles
           perdues -- une seule cible nouvelle n'efface pas une hecatombe ;
           re-cible historique notebook -> README de serie, cf. la note de
           ``NAV_LINK_RE``).

    Sans contexte de resolution (``nav_base_path=None``, tests unitaires sur
    fixtures sans depot), la liveness est reputee VIVE (conservateur : le
    garde signale). La qualite des liens de la TETE (cibles mortes nouvelles)
    reste du ressort du verificateur de liens, pas de ce garde.
    """
    findings: list[dict] = []
    for key, b_count in base_counts.items():
        if key == "nav_map" or isinstance(b_count, dict):
            continue
        h_count = head_counts.get(key, 0)
        if b_count > 0 and h_count == 0:
            findings.append({
                "kind": "LOST_MOTIF",
                "motif": key,
                "before_count": b_count,
            })

    base_map: dict = base_counts.get("nav_map") or {}
    head_map: dict = head_counts.get("nav_map") or {}
    head_targets = set(head_map)
    base_pairs = {(lbl, t) for t, lbls in base_map.items() for lbl in lbls}
    gained = [t for t in head_targets if t not in base_map]

    lost_targets: list[str] = []
    repaired_dead: list[str] = []
    for tgt in sorted(base_map):
        if tgt in head_targets:
            continue
        if nav_base_path is not None and not _nav_target_live(tgt, nav_base_path, nav_base_ref):
            repaired_dead.append(tgt)
            continue
        # (e2) retarget, restreint aux libelles REELLEMENT deplaces (option
        # a, decision ai-01 2026-09-24, c.5809336658) : le libelle du lien
        # perdu n'excuse que s'il pointe en tete une cible qu'il ne pointait
        # PAS deja en base. Un libelle generique (`Index`) qui survit sur
        # une cible deja pointee en base n'est pas un deplacement -- la
        # perte reste signalee, a justifier dans le body de la PR.
        if any(lbl in head_map[t2] and (lbl, t2) not in base_pairs
               for lbl in base_map[tgt] for t2 in head_map):
            continue
        lost_targets.append(tgt)

    # (e3) reconstruction, BORNEE 1:1 : les cibles nouvelles n'excusent les
    # perdues qu'a nombre egal ou superieur (une cible nouvelle seule
    # n'excuse pas plusieurs cibles vivantes perdues).
    if lost_targets and len(lost_targets) <= len(gained):
        lost_targets = []

    if lost_targets:
        findings.append({
            "kind": "LOST_NAV_LINKS",
            "motif": "nav_links",
            "before_count": len(base_map),
            "after_count": len(head_map),
            "delta": len(lost_targets),
            "lost_targets": lost_targets,
            "repaired_dead_targets": repaired_dead,
        })
    return findings


def _load_fr_sibling(nb_path: Path, head_ref: str | None):
    """Charge le sibling FR d'un artefact de traduction a la MEME revision que le head.

    head = working tree -> lecture disque du sibling ; head = ref git ->
    ``read_notebook_at_ref``. Retourne (sibling_nb | None, sibling_label).
    None = pas de sibling FR a cette revision (artefact orphelin) -> l'appelant
    retombe sur la comparaison mono-langue standard.
    """
    sibling = _fr_sibling_path(nb_path)
    if head_ref is None:
        if not sibling.exists():
            return None, None
        try:
            return json.loads(sibling.read_text(encoding="utf-8")), str(sibling)
        except (OSError, json.JSONDecodeError):
            return None, None
    if not path_exists_at_ref(sibling, head_ref):
        return None, None
    nb = read_notebook_at_ref(sibling, head_ref)
    if nb is None:
        return None, None
    return nb, f"{head_ref}:{sibling.as_posix()}"


def scan_notebook(nb_path: Path, base_ref: str, head_ref: str | None = None) -> dict:
    """Compare le contenu markdown d'un notebook entre base_ref et head_ref."""
    if head_ref is None:
        try:
            nb_head = json.loads(nb_path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError) as e:
            return {"notebook": str(nb_path), "error": f"head unreadable: {e}"}
        head_label = "working_tree"
    else:
        nb_head = read_notebook_at_ref(nb_path, head_ref)
        if nb_head is None:
            return {"notebook": str(nb_path), "error": f"head_ref {head_ref} unreadable"}
        head_label = head_ref

    # Ref de base invalide (ref manquant, checkout rate) = detecteur/ref casse,
    # PAS un nouveau fichier. On le signale en erreur (rc=2) pour que le garde
    # anti-auto-desarmement (#8655/#8662) fail loud -- sinon un BASE casse
    # ferait passer tous les chemins pour "nouveaux" et desarmerait le gate.
    if not ref_resolves(base_ref):
        return {"notebook": str(nb_path), "error": f"base_ref {base_ref} introuvable (ref git invalide)"}

    # BASE DE FUSION (#29309) : on compare au POINT DE BRANCHEMENT, pas a la
    # pointe de ``base_ref``. Sans cela, une branche en retard se voit
    # reprocher les gains de `main` comme une perte de la PR (faux
    # `LOST_NAV_LINKS` bloque, alors que la fusion ne perd rien).
    # La LIVENESS des cibles de navigation reste resolue a `base_ref` : une
    # cible morte sur `main` demeure une REPARATION, meme sur une branche
    # en retard (c'est l'etat apres fusion qui compte pour le lien).
    compare_ref = resolve_base(base_ref, head_ref)

    # Cas limite : `main` a CREE le carnet APRES le point de branchement. Le
    # carnet est alors absent de la base de fusion mais present a la pointe de
    # `main` : le comparer a la base de fusion le ferait passer pour un carnet
    # NEUF (aucune comparaison = perte de couverture silencieuse). On compare
    # alors a la pointe de `main`, qui est la version que la fusion reprend.
    if (compare_ref != base_ref
            and not path_exists_at_ref(nb_path, compare_ref)
            and path_exists_at_ref(nb_path, base_ref)):
        compare_ref = base_ref

    # MODE TRADUCTION (#13548) : artefact *_<lang>.ipynb dont le sibling FR
    # existe a la meme revision. La comparaison pertinente n'est pas
    # head-vs-sa-base-git (l'ancien rendu, souvent contamine FR : cela mesure
    # la difference de langue, pas une perte) mais head-vs-sibling-FR. Seuil
    # de chute recalibre (TRANSLATION_DROP_THRESHOLD) car l'anglais fidele est
    # plus court que le francais ; motifs comptes avec leurs aliases EN.
    # Un artefact SANS sibling FR (orphelin) retombe sur la comparaison
    # mono-langue ci-dessous. NB : ce mode s'applique AUSSI aux artefacts
    # nouveaux (le cas #12850 -- creation d'un _en tronque "au titre seul" --
    # aurait ete vu ici des la creation, au lieu d'etre exempt new_file).
    if _is_translation_artifact(nb_path):
        nb_sibling, sibling_label = _load_fr_sibling(nb_path, head_ref)
        if nb_sibling is not None:
            sibling_md = extract_md_cells(nb_sibling)
            head_md_t = extract_md_cells(nb_head)
            if len(sibling_md) != len(head_md_t):
                # Divergence de STRUCTURE (#13552) : scission/fusion de
                # cellules markdown entre sibling FR et artefact traduit.
                # La comparaison cellule-par-cellule est desalignee par
                # construction -- l'emettre produirait une volee de
                # TRUNCATED_CELL faux dans leur categorie. On categorise
                # en UN finding de structure (bloquant), et on garde les
                # motifs (comptes sur le notebook entier, insensibles aux
                # scissions).
                findings = [{
                    "kind": "STRUCTURE_DRIFT",
                    "base_md_cells": len(sibling_md),
                    "head_md_cells": len(head_md_t),
                    "detail": (
                        "l'artefact traduit n'a pas le meme nombre de "
                        "cellules markdown que le sibling FR (scission ou "
                        "fusion) -- divergence de structure, pas une perte "
                        "de contenu mesurable cellule par cellule"
                    ),
                }]
            else:
                findings = _compare_cells(
                    sibling_md, head_md_t,
                    nb_head.get("metadata", {}).get("cost"),
                    drop_threshold=TRANSLATION_DROP_THRESHOLD,
                )
            findings.extend(_compare_motifs(
                _collect_motifs(nb_sibling, include_aliases=True),
                _collect_motifs(nb_head, include_aliases=True),
                # La "base" du mode traduction est le sibling FR : la liveness
                # des cibles se resout depuis son dossier, a la revision du
                # head (git ref, ou disque si working tree).
                nav_base_path=_fr_sibling_path(nb_path),
                nav_base_ref=head_ref,
            ))
            sib_total = sum(_norm_len(x) for _, _, x in sibling_md)
            head_total = sum(_norm_len(x) for _, _, x in head_md_t)
            return {
                "notebook": str(nb_path),
                "base_ref": base_ref,
                "head_ref": head_label,
                "mode": "translation",
                "fr_sibling": sibling_label,
                "merge_base": compare_ref,
                "findings": findings,
                "stats": {
                    "base_md_cells": len(sibling_md),
                    "head_md_cells": len(head_md_t),
                    "cell_count_stable": len(sibling_md) == len(head_md_t),
                    "base_total_normalized_chars": sib_total,
                    "head_total_normalized_chars": head_total,
                    "findings_count": len(findings),
                },
            }

    # Notebook NOUVEAU (absent a la base) : rien a perdre (tout est ajout),
    # donc exempt de content-loss. On retourne un resultat propre (pas
    # d'erreur, pas de findings) plutot que de laisser read_notebook_at_ref
    # renvoyer None -> "unreadable" -> declenchement intempestif du garde
    # anti-auto-desarmement (#8655/#8662) sur toute creation de notebook.
    if not path_exists_at_ref(nb_path, compare_ref):
        head_md_new = extract_md_cells(nb_head)
        head_total_new = sum(_norm_len(s) for _, _, s in head_md_new)
        return {
            "notebook": str(nb_path),
            "base_ref": base_ref,
            "head_ref": head_label,
            "new_file": True,
            "merge_base": compare_ref,
            "findings": [],
            "stats": {
                "base_md_cells": 0,
                "head_md_cells": len(head_md_new),
                "cell_count_stable": False,
                "base_total_normalized_chars": 0,
                "head_total_normalized_chars": head_total_new,
                "findings_count": 0,
            },
        }

    # Artefact de run genere (issue #15349) : un notebook dont le markdown est
    # une sortie non deterministe de run. La comparaison base-vs-head mesure la
    # variance de la generation, pas une perte de contenu -- on l'exempte, comme
    # un nouveau fichier (voir _is_generated_artifact pour le predicat non
    # path-based aveugle).
    if _is_generated_artifact(nb_path, nb_head):
        head_md_gen = extract_md_cells(nb_head)
        head_total_gen = sum(_norm_len(s) for _, _, s in head_md_gen)
        return {
            "notebook": str(nb_path),
            "base_ref": base_ref,
            "head_ref": head_label,
            "generated_artifact": True,
            "merge_base": compare_ref,
            "findings": [],
            "stats": {
                "base_md_cells": 0,
                "head_md_cells": len(head_md_gen),
                "cell_count_stable": False,
                "base_total_normalized_chars": 0,
                "head_total_normalized_chars": head_total_gen,
                "findings_count": 0,
            },
        }

    nb_base = read_notebook_at_ref(nb_path, compare_ref)
    if nb_base is None:
        return {"notebook": str(nb_path),
                "error": f"base_ref {base_ref} (base de fusion {compare_ref}) unreadable"}

    base_md = extract_md_cells(nb_base)
    head_md = extract_md_cells(nb_head)
    # metadata.cost du head : permet de reconnaitre la migration frontmatter->cost
    # (#8919). absent (None) si le head n'a pas de cost metadata.
    head_cost = nb_head.get("metadata", {}).get("cost")

    findings: list[dict] = []
    findings.extend(_compare_cells(base_md, head_md, head_cost))
    findings.extend(_compare_motifs(
        _collect_motifs(nb_base), _collect_motifs(nb_head),
        nav_base_path=nb_path, nav_base_ref=base_ref,
    ))

    base_total = sum(_norm_len(s) for _, _, s in base_md)
    head_total = sum(_norm_len(s) for _, _, s in head_md)

    return {
        "notebook": str(nb_path),
        "base_ref": base_ref,
        "merge_base": compare_ref,
        "head_ref": head_label,
        "findings": findings,
        "stats": {
            "base_md_cells": len(base_md),
            "head_md_cells": len(head_md),
            "cell_count_stable": len(base_md) == len(head_md),
            "base_total_normalized_chars": base_total,
            "head_total_normalized_chars": head_total,
            # Compte des findings BLOQUANTS : RELOCATED_CELL et les
            # *_JUSTIFIED_BY_BODY restent visibles dans "findings" mais ne
            # pesent pas sur le verdict (#22307/#13491).
            "findings_count": sum(1 for f in findings if _is_blocking_finding(f)),
            "relocated_cells": sorted({f["cell_idx"] for f in findings
                                       if f.get("kind") == "RELOCATED_CELL"}),
        },
    }


def _parse_pr_body_markers(pr_body: str, notebook_path: Path) -> set[int]:
    """Parse les markers ``md-content-loss: reecriture assumee -- <nb> cell <N> : <raison>``.

    Retourne l'ensemble des ``cell_idx`` JUSTIFIES pour CE notebook. La regex
    accepte le ``-`` ou le em-dash (U+2014) entre "assumee" et le chemin : les
    PR body GitHub sont rendus en UTF-8 et les editeurs transposent souvent
    ``--`` en em-dash automatiquement. Le chemin du notebook est compare en
    SUFFIXE (egalite de basename OU chemin se terminant par ``/basename``),
    pour absorber les variantes de cwd du CI runner.

    Un marker est valide si TOUT est present : mot-cle ``md-content-loss``,
    token ``reecriture assumee``, chemin ou basename du notebook, token
    ``cell <N>`` (N = entier >= 0), et une raison non vide (au moins un
    caractere non-blanc apres les deux-points). Un marker incomplet est
    IGNORE (et serait de toute façon sans cible s'il ne nommait pas la
    cellule).

    .. note::
       Cette fonction est exportee pour les tests unitaires. Elle NE lit
       PAS le notebook ni n'ouvre de ref git : c'est une simple regex sur
       le body de la PR (le stdin du gate CI, sous forme de fichier).
    """
    if not pr_body:
        return set()
    # Em-dash tolerant : les PR GitHub sont souvent editees avec un editeur
    # intelligent qui transpose -- en em-dash a l'affichage. Le pattern
    # `[-—]` dans une classe matche UNIQUEMENT un caractere (NB : -- != un
    # seul - dans une classe), il faut une alternation explicite pour
    # matcher les deux formes textuelles.
    NB_TAIL_RE = r"[^\s:]+"
    PAT = re.compile(
        r"^md-content-loss\s*:\s*re[eé]criture\s+assum[eé]+\s*(?:--|—)\s*"
        r"(?P<nb>" + NB_TAIL_RE + r")"
        r"\s+cell\s+(?P<cell>\d+)"
        r"\s*:\s*(?P<reason>\S.*?)$",
        re.MULTILINE,
    )
    nb_name = notebook_path.name
    justified: set[int] = set()
    for m in PAT.finditer(pr_body):
        if not _marker_nb_token_matches(m.group("nb"), nb_name):
            continue
        justified.add(int(m.group("cell")))
    return justified


def _marker_nb_token_matches(nb_token: str, notebook_name: str) -> bool:
    """Le token notebook d'un marker designe-t-il CE notebook ?

    Le token est compare au basename OU au chemin se terminant par
    ``/basename`` -- le cwd du CI runner peut varier, et un reviewer peut citer
    ``MyIA.AI.Notebooks/.../notebook.ipynb`` ou simplement ``notebook.ipynb``
    (deux formes valides). Le ``/`` et le ``:`` finaux sont retires : un marker
    colle a la ponctuation de la phrase reste lisible. Les deux formes de
    marker (#13491 cellules, #17727 navigation) partagent ce predicat : deux
    copies divergeraient au premier amendement.
    """
    token = nb_token.rstrip("/").rstrip(":")
    return token == notebook_name or token.endswith("/" + notebook_name)


def _parse_pr_body_nav_markers(pr_body: str, notebook_path: Path) -> set[str]:
    """Parse les markers ``md-content-loss: navigation assumee -- <nb> target <cible> : <raison>``.

    Retourne l'ensemble des CIBLES de navigation JUSTIFIES pour CE notebook,
    sous leur IDENTITE canonique (``_nav_target_identity`` : ancre retiree,
    chemin normalise). C'est exactement le format des ``lost_targets`` du
    finding ``LOST_NAV_LINKS`` (#17392) : la porte s'ouvre sur la meme cle que
    celle que le garde mesure, et ``../../README.md`` y reste distinct de
    ``../../../../README.md``.

    Memes tolerances que le marker par cellule : ``--`` ou em-dash, accent du
    mot-cle, chemin du notebook compare en suffixe. Un marker est valide si
    TOUT est present : mot-cle ``md-content-loss``, token ``navigation
    assumee``, chemin ou basename du notebook, token ``target <cible>``, et une
    raison non vide -- un marker sans raison ne justifie rien. Les backticks et
    guillemets qui encadrent la cible (un auteur cite volontiers un chemin en
    code inline) sont retires : c'est une decoration, pas la cible.

    .. note::
       Cette fonction est exportee pour les tests unitaires. Elle NE lit ni le
       notebook ni la ref git : c'est une regex sur le body de la PR.
    """
    if not pr_body:
        return set()
    NB_TAIL_RE = r"[^\s:]+"
    PAT = re.compile(
        r"^md-content-loss\s*:\s*navigation\s+assum[eé]+\s*(?:--|—)\s*"
        r"(?P<nb>" + NB_TAIL_RE + r")"
        r"\s+target\s+(?P<target>[^\s:]+)"
        r"\s*:\s*(?P<reason>\S.*?)$",
        re.MULTILINE,
    )
    nb_name = notebook_path.name
    justified: set[str] = set()
    for m in PAT.finditer(pr_body):
        if not _marker_nb_token_matches(m.group("nb"), nb_name):
            continue
        justified.add(_nav_target_identity(m.group("target").strip("`\"'")))
    return justified


def _apply_body_justifications(findings: list[dict], justified_cells: set[int],
                               justified_nav_targets: set[str] | None = None) -> list[dict]:
    """Supprime les findings justifies par le body, en gardant une trace.

    ``justified_cells`` couvre ``TRUNCATED_CELL`` (#13491) : chaque finding sur
    une cellule justifiee devient ``TRUNCATED_CELL_JUSTIFIED_BY_BODY``.
    ``justified_nav_targets`` couvre ``LOST_NAV_LINKS`` (#17727) : un finding
    dont TOUTES les cibles perdues sont nommees devient
    ``LOST_NAV_LINKS_JUSTIFIED_BY_BODY`` ; s'il reste une cible non nommee, le
    finding RESTE ``LOST_NAV_LINKS`` -- bloquant -- reduit aux cibles
    restantes, les cibles couvertes restant visibles dans
    ``justified_targets``. Un finding sans ``lost_targets`` (aucune cle a
    opposer au marker) n'est jamais couvert : fail-closed.

    La sortie n'est pas masquee (un auditeur en review voit ce qui s'est
    passe), seul le verdict binaire du ``--check`` ignore les JUSTIFIED. Les
    autres categories de findings restent intactes (la justification par
    cellule ou par cible ne couvre pas les pertes de structuration).
    """
    justified_nav_targets = justified_nav_targets or set()
    if not justified_cells and not justified_nav_targets:
        return findings
    out: list[dict] = []
    for f in findings:
        if f.get("kind") == "TRUNCATED_CELL" and f.get("cell_idx") in justified_cells:
            f2 = dict(f)
            f2["kind"] = "TRUNCATED_CELL_JUSTIFIED_BY_BODY"
            out.append(f2)
        elif f.get("kind") == "LOST_NAV_LINKS" and justified_nav_targets:
            out.append(_justify_nav_finding(f, justified_nav_targets))
        else:
            out.append(f)
    return out


def _justify_nav_finding(finding: dict, justified_targets: set[str]) -> dict:
    """Applique une justification par cible a un finding ``LOST_NAV_LINKS``.

    Justification PARTIELLE : le finding n'est retire que si chaque cible
    perdue est nommee par un marker. Sinon il reste bloquant, reduit aux
    cibles restantes -- declarer une seule de ses cibles n'exempte pas le
    finding entier. ``delta`` est re-ancree sur les cibles restantes
    (upstream : ``delta == len(lost_targets)``).
    """
    lost = finding.get("lost_targets") or []
    if not lost:
        # Aucune cible connue : pas de cle a opposer au marker -> fail-closed,
        # le finding reste tel quel.
        return finding
    remaining = [t for t in lost if t not in justified_targets]
    covered = [t for t in lost if t in justified_targets]
    if not remaining:
        f2 = dict(finding)
        f2["kind"] = "LOST_NAV_LINKS_JUSTIFIED_BY_BODY"
        return f2
    f2 = dict(finding)
    f2["lost_targets"] = remaining
    f2["delta"] = len(remaining)
    f2["justified_targets"] = covered
    return f2


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    p.add_argument("notebook", type=Path, help="Chemin vers le .ipynb")
    p.add_argument("--base", default="origin/main", help="Ref git de la base (defaut origin/main)")
    p.add_argument("--head", default=None, help="Ref git du head (defaut working tree)")
    p.add_argument("--check", action="store_true", help="Exit 1 si perte detectee (CI)")
    p.add_argument("--json", action="store_true", help="Sortie JSON machine")
    p.add_argument(
        "--pr-body-file", type=Path, default=None,
        help="Chemin vers un fichier contenant le body de la PR (CI). Y cherche les "
             "markers `md-content-loss: reecriture assumee -- <notebook> cell <N> : "
             "<raison>` qui justifient un finding TRUNCATED_CELL sur le meme "
             "couple (notebook, cell_idx) (#13491). Marker absent ou invalide = "
             "comportement actuel (rc=1 inchangé). Defaut : la variable d'env "
             "`MD_CONTENT_LOSS_PR_BODY_FILE` si definie, sinon aucun (comportement "
             "actuel strict : aucun marker n'est lu).",
    )
    p.add_argument(
        "--pr-body", default=None,
        help="Contenu literal du body de la PR (CI). Equivalent a `--pr-body-file` "
             "mais evite d'ecrire le body dans un fichier sur le runner (CodeQL "
             "`actions/code-injection` sur le pattern `printf '%s' \"${{ ...body }}\" "
             "> file`). Defaut : la variable d'env `MD_CONTENT_LOSS_PR_BODY` si "
             "definie (prioritaire sur --pr-body-file / MD_CONTENT_LOSS_PR_BODY_FILE).",
    )
    args = p.parse_args(argv)

    if not args.notebook.exists():
        print(f"ERROR: notebook introuvable: {args.notebook}", file=sys.stderr)
        return 2

    # Resolution du body de la PR :
    #   1. CLI --pr-body (litteral) prime, sinon env var MD_CONTENT_LOSS_PR_BODY
    #      (canal in-memory, evite d'ecrire le body dans un fichier sur le runner
    #      et contourne CodeQL `actions/code-injection` sur `printf '%s' "..."`).
    #   2. Sinon CLI --pr-body-file, sinon env var MD_CONTENT_LOSS_PR_BODY_FILE
    #      (canal historique, conserve pour les tests unitaires et le workflow
    #      dedie md-content-loss-gate.yml).
    #   3. Sinon aucun : pas de marker, comportement actuel strict.
    pr_body: str | None = None
    if args.pr_body is not None:
        pr_body = args.pr_body
    elif env_body := os.environ.get("MD_CONTENT_LOSS_PR_BODY"):
        pr_body = env_body
    else:
        pr_body_file: Path | None = args.pr_body_file
        if pr_body_file is None:
            env_file = os.environ.get("MD_CONTENT_LOSS_PR_BODY_FILE")
            if env_file:
                pr_body_file = Path(env_file)
        if pr_body_file is not None:
            try:
                pr_body = pr_body_file.read_text(encoding="utf-8", errors="replace")
            except (OSError, UnicodeDecodeError) as e:
                print(f"ERROR: --pr-body-file illisible: {e}", file=sys.stderr)
                return 2

    result = scan_notebook(args.notebook, args.base, args.head)

    if "error" in result:
        print(f"ERROR: {result['error']}", file=sys.stderr)
        return 2

    # Justification par body de la PR (#13491 cellules, #17727 navigation).
    # Le body est lu une fois (cf bloc de resolution ci-dessus) et parse en
    # un ensemble de cell_idx et de cibles de navigation justifies pour CE
    # notebook. Les findings TRUNCATED_CELL / LOST_NAV_LINKS couverts sont
    # convertis en *_JUSTIFIED_BY_BODY (trace preservee, le verdict binaire
    # --check passe a 0 ; une cible de navigation non nommee laisse le
    # finding bloquant pour les cibles restantes). Marker absent, malforme,
    # ou visant une autre cellule/cible/ce notebook n'a aucun effet
    # (comportement actuel preserve : cf Acceptance 1 du cahier des charges).
    if pr_body is not None:
        justified = _parse_pr_body_markers(pr_body, args.notebook)
        justified_targets = _parse_pr_body_nav_markers(pr_body, args.notebook)
        if justified or justified_targets:
            result["findings"] = _apply_body_justifications(
                result["findings"], justified, justified_targets,
            )
            # Recompte utile : les JUSTIFIED restent visibles en sortie
            # machine (transparence), mais le verdict --check ignore
            # les JUSTIFIED_BY_BODY : le marqueur est la PORTE assumee par
            # l'auteur, pas une dispense systematique.
            result["stats"]["findings_count"] = sum(
                1 for f in result["findings"] if _is_blocking_finding(f)
            )
            result["stats"]["findings_count_with_justified"] = len(result["findings"])
            if justified:
                result["stats"]["justified_by_body_cells"] = sorted(justified)
            if justified_targets:
                result["stats"]["justified_by_body_targets"] = sorted(justified_targets)

    if args.json:
        print(json.dumps(result, ensure_ascii=False, indent=2))
    else:
        nb = result["notebook"]
        st = result["stats"]
        fins = result["findings"]
        print(f"[NOTEBOOK] {nb}")
        print(f"[BASE]     {result['base_ref']}")
        if result.get("merge_base") and result["merge_base"] != result["base_ref"]:
            print(f"[MERGE-BASE] {result['merge_base']} -- base de fusion "
                  f"(point de branchement) ; la base {result['base_ref']} a "
                  "avance depuis, ses gains ne sont pas une perte de la PR "
                  "(#29309).")
        print(f"[HEAD]     {result['head_ref']}")
        if result.get("new_file"):
            print("[NEW FILE] absent a la base -> exempt de content-loss "
                  "(rien a perdre, tout est ajout ; #8655/#8662).")
        if result.get("mode") == "translation":
            print(f"[TRANSLATION] artefact *_<lang>.ipynb -> comparaison au sibling FR "
                  f"de la meme revision ({result.get('fr_sibling')}), seuil "
                  f"{TRANSLATION_DROP_THRESHOLD}, motifs bilingues (#13548).")
        if result.get("generated_artifact"):
            print("[GENERATED-ARTEFACT] notebook de run genere -- markdown non "
                  "deterministe, comparaison base-vs-head sans objet -> exempt "
                  "de content-loss (#15349).")
        print(f"[STATS]    md_cells base={st['base_md_cells']} head={st['head_md_cells']} "
              f"stable={st['cell_count_stable']} | "
              f"normalized_chars base={st['base_total_normalized_chars']} "
              f"head={st['head_total_normalized_chars']} | findings={st['findings_count']}")
        if st.get("justified_by_body_cells"):
            print(f"[JUSTIFIED_BY_BODY] cellules {st['justified_by_body_cells']} "
                  f"-- reecritures assumees par marqueur de body (#13491).")
        if st.get("justified_by_body_targets"):
            print(f"[JUSTIFIED_BY_BODY] cibles de navigation "
                  f"{st['justified_by_body_targets']} -- pertes assumees par "
                  f"marqueur de body (#17727).")
        if fins:
            print("\n[FINDINGS]")
            for f in fins:
                if f["kind"] == "TRUNCATED_CELL":
                    print(f"  - cell {f['cell_idx']} {f['kind']}: "
                          f"{f['before_chars']}c -> {f['after_chars']}c "
                          f"(ratio {f['ratio']}, seuil {f.get('threshold', DROP_THRESHOLD)})")
                    print(f"      before: {f['before_excerpt']!r}")
                    print(f"      after:  {f['after_excerpt']!r}")
                elif f["kind"] == "TRUNCATED_CELL_JUSTIFIED_BY_BODY":
                    print(f"  - cell {f['cell_idx']} {f['kind']}: "
                          f"{f['before_chars']}c -> {f['after_chars']}c "
                          f"(ratio {f['ratio']}, seuil {f.get('threshold', DROP_THRESHOLD)}) -- "
                          "reecriture assumee par marqueur de body (#13491).")
                    print(f"      before: {f['before_excerpt']!r}")
                    print(f"      after:  {f['after_excerpt']!r}")
                elif f["kind"] == "RELOCATED_CELL":
                    cibles = ", ".join(str(i) for i in f.get("relocated_to", []))
                    print(f"  - cell {f['cell_idx']} {f['kind']}: "
                          f"{f['before_chars']}c -> {f['after_chars']}c "
                          f"(ratio {f['ratio']}, seuil {f.get('threshold', DROP_THRESHOLD)}) -- "
                          f"{f['relocated_chars']}c sur {f['removed_chars']}c retires "
                          f"retrouves verbatim en cellule(s) {cibles} : contenu "
                          "deplace, pas perdu (#22307).")
                    print(f"      before: {f['before_excerpt']!r}")
                    print(f"      after:  {f['after_excerpt']!r}")
                elif f["kind"] == "LOST_MOTIF":
                    print(f"  - {f['kind']}: '{f['motif']}' disparu "
                          f"(base={f['before_count']})")
                elif f["kind"] == "LOST_NAV_LINKS":
                    print(f"  - {f['kind']}: {f['delta']} cible(s) de navigation "
                          f"vivante(s) perdue(s) ({f['before_count']} -> "
                          f"{f['after_count']} cibles distinctes) : "
                          f"{', '.join(f.get('lost_targets', []))}")
                    if f.get("justified_targets"):
                        print(f"      (cible(s) deja assumee(s) par le body : "
                              f"{', '.join(f['justified_targets'])})")
                    if f.get("repaired_dead_targets"):
                        print(f"      (cibles mortes en base reparées, ignorées : "
                              f"{', '.join(f['repaired_dead_targets'])})")
                elif f["kind"] == "LOST_NAV_LINKS_JUSTIFIED_BY_BODY":
                    print(f"  - {f['kind']}: cible(s) "
                          f"{', '.join(f.get('lost_targets', []))} perdue(s) et "
                          f"assumee(s) par marqueur de body (#17727).")
                elif f["kind"] == "FRONTMATTER_COST_DIVERGENCE":
                    print(f"  - cell {f['cell_idx']} {f['kind']}: le bloc cost du "
                          f"frontmatter a disparu sans migration equivalente ; "
                          f"champ(s) divergent(s) ou manquant(s) dans metadata.cost "
                          f"du head : {', '.join(f['divergent_fields'])}")

    if args.check and result["findings"]:
        # Les findings marques *_JUSTIFIED_BY_BODY ne bloquent PAS le verdict
        # binaire : le marker de body est la PORTE assumee par l'auteur de la
        # PR (#13491). Idem RELOCATED_CELL (#22307) : le contenu retire a ete
        # retrouve verbatim ailleurs dans la tete, c'est un deplacement mesure.
        # La trace reste dans result["findings"] et est listee dans la sortie
        # non-JSON, ce qui preserve la transparence pour un auditeur en review.
        blocking = [f for f in result["findings"] if _is_blocking_finding(f)]
        if blocking:
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
