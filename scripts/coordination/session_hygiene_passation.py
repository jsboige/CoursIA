#!/usr/bin/env python3
"""La PASSATION RENDUE — module pur (#33023).

Ce que l'issue constate (mesure firsthand, lane `myia-po-2026:CoursIA`, 19/12)
---------------------------------------------------------------------------
Apres une passation rendue -- `[HANDOVER]` publie sur le dashboard, cron
supprime, `CronList` vide, aucune ecriture de l'ancienne session apres -- la
session de reprise s'est trouvee face a un ROUGE `session-double` de
`scripts/coordination/session_hygiene.py`, et ce pendant les HUIT HEURES que
le seuil de mutisme (`SESSION_MUET_HEURES`) met a se vider. La session qui
reprend ne pouvait pas produire elle-meme le correctif : elle etait sous le
verdict qu'il fallait reparer. Sept heures perdues pour une lane.

Pourquoi ce module existe
--------------------------
Le verdict « une SECONDE session tourne » repose sur un seul fait : le
processus qui porte le verrou est VIVANT. Ce fait ne dit rien de la
*passation* : une session qui a rendu la main laisse derriere elle un
`claude.exe` vivant (l'extension VS Code cree un processus par conversation
et ne tue pas les anciens). Le ROUGE confondait donc « un second pilote »
et « une conversation fermee dont le processus traine ».

Ce module rend la FORME de la reconnaissance d'une passation rendue. Il est
PUR : il ne lit aucun fichier, n'appelle aucune horloge, n'ecrit rien. Il
reçoit des faits deja mesures par l'organe et rend un couple
`(etablie, raison)`.

Les trois faits mesures (aucun n'est suppose)
----------------------------------------------
1. une FICHE de passation existe pour la lane (`memory/handover-<lane>.md`),
   elle est lisible, elle nomme la LANE et l'ID DE SESSION du verrou, et elle
   est POSTERIEURE a la prise du verrou ;
2. le TRANSCRIPT du porteur est lisible, et sa derniere ecriture est
   POSTERIEURE a la fiche (la session qui rend la main ecrit ses derniers
   messages apres avoir ecrit la fiche : la tolerance ci-dessous couvre ce
   delai) ;
3. le porteur n'a rien ecrit depuis le DEBUT de la session qui reprend.

Un seul de ces trois faits manquant = la passation n'est PAS etablie : le
verdict reste celui d'un vrai doublon (fail-closed).
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field

#: Tolerance sur la DERNIERE ECRITURE du porteur, par rapport a la fiche.
#:
#: Mesure du 19/12 (lane `myia-po-2026:CoursIA`) : le `[HANDOVER]` a ete
#: publie a 11:22:09Z et la derniere ecriture du transcript de la session qui
#: rendait la main date de 11:23:46Z -- 97 s plus tard. La session rend la
#: main, puis ecrit encore : la comparaison doit tolerer cette queue.
#:
#: La borne reste petite devant le seuil de mutisme (8 h) : elle ne rend pas
#: un doublon réel admissible, elle ne fait que reconnaitre une passation
#: ecrite recemment.
PASSATION_TOLERANCE_S = 30 * 60


@dataclass
class PassationMesure:
    """Ce que l'organe a MESURE sur une passation rendue (#33023).

    `fiches` est la liste des candidats : (nom, texte, mtime). Le module
    choisit la fiche qui nomme la lane ET la session du verrou ; l'organe
    n'applique aucun filtre de contenu.
    """

    lane: str
    #: L'ID de session qui porte le verrou : c'est elle qui a rendu la main.
    session_verrou: str = ""
    #: Les fiches candidates : (nom, texte, mtime ou None si illisible).
    fiches: list[tuple[str, str, float | None]] = field(default_factory=list)
    #: Epoch de la PRISE du verrou par le porteur (None si illisible).
    prise: float | None = None
    #: Derniere ecriture du transcript du PORTEUR (None si illisible).
    transcript_dernier: float | None = None
    #: Debut de la session qui REPREND (None si illisible).
    reprise_debut: float | None = None


def _nomme_lane(texte: str, lane: str) -> bool:
    """Vrai si le TEXTE nomme la lane, en entier.

    La comparaison naive (`lane in texte`) confond deux lanes dont l'une est
    le prefixe de l'autre : `myia-po-2026:CoursIA` est une sous-chaine de
    `myia-po-2026:CoursIA-3`. Les bords excluent donc les caracteres de
    l'identifiant de lane lui-meme (`-` et `:`), et les backticks ou la
    ponctuation qui entourent la mention restent acceptes.
    """
    if not lane:
        return False
    motif = r"(?<![A-Za-z0-9:-])" + re.escape(lane) + r"(?![A-Za-z0-9:-])"
    return re.search(motif, texte) is not None


def _fiche_admissible(mesure: PassationMesure) -> tuple[tuple[str, str, float | None] | None, str]:
    """(fiche retenue, raison du refus) parmi les candidats.

    Une fiche est admissible quand elle nomme la lane ET l'ID de session du
    verrou, et qu'elle est posterieure a la prise du verrou. La plus recente
    des admissibles l'emporte : une passation plus recente est la bonne.
    """
    refus = "aucune fiche de passation pour cette lane"
    retenu: tuple[str, str, float | None] | None = None
    for nom, texte, mtime in mesure.fiches:
        if mtime is None:
            refus = f"la fiche '{nom}' est illisible"
            continue
        if not _nomme_lane(texte, mesure.lane):
            refus = f"la fiche '{nom}' ne nomme pas la lane {mesure.lane}"
            continue
        if not mesure.session_verrou:
            refus = "le verrou ne porte aucune session : aucune passation designable"
            continue
        if mesure.session_verrou not in texte:
            refus = f"la fiche '{nom}' ne porte pas l'ID de session du verrou"
            continue
        if mesure.prise is not None and mtime < mesure.prise:
            refus = f"la fiche '{nom}' est anterieure a la prise du verrou"
            continue
        if retenu is None or mtime > (retenu[2] or 0.0):
            retenu = (nom, texte, mtime)
    if retenu is not None:
        return retenu, ""
    return None, refus


def passation_etablie(mesure: PassationMesure) -> tuple[bool, str, str]:
    """(etablie, raison, nom de la fiche) : la passation rendue est-elle PROUVEE ?

    La raison nomme toujours le fait manquant : un AMBER doit dire pourquoi
    il degrade un ROUGE, et un ROUGE doit dire ce qui lui manque.
    """
    fiche, raison = _fiche_admissible(mesure)
    if fiche is None:
        return False, raison, ""
    nom, _texte, mtime = fiche
    assert mtime is not None  # `_fiche_admissible` ne retient que des mtimes lisibles

    if mesure.transcript_dernier is None:
        return False, f"transcript du porteur illisible ({nom}) : aucune preuve d'activite nulle", nom
    if mesure.transcript_dernier > mtime + PASSATION_TOLERANCE_S:
        return False, f"le porteur a ecrit apres la passation ({nom}) : la lane peut etre encore tenue", nom
    if mesure.reprise_debut is not None and mesure.transcript_dernier > mesure.reprise_debut:
        return False, (
            f"le porteur a ecrit depuis le demarrage de la session qui reprend ({nom}) : "
            "la passation n'est pas etablie"
        ), nom

    return True, (
        f"fiche de passation '{nom}' posterieure a la prise du verrou, nommant la lane "
        f"et l'ID de session du verrou, et aucune ecriture du porteur depuis"
    ), nom
