#!/usr/bin/env python3
"""La DÉCISION de dérive d'une paire de carnets jumeaux (#26364, tranche T7).

`scripts/notebook_tools/check_twin_parity.py` parle à git : il mesure les
empreintes COURANTES de chaque côté DÉCLARÉ (`git ls-tree` pour le blob SHA,
`git show` pour l'empreinte de contenu et pour l'empreinte structurelle), et
il passe ces MESURES à ce module. Ce module rend la DÉCISION : le MOUVEMENT
de chaque côté, la CLASSE de variation de la paire, et la FORME du verdict.

Ce module ne parle à PERSONNE : ni réseau, ni disque, ni horloge, ni journal,
ni git. Il n'applique que des règles à des mesures reçues en paramètre --
c'est ce qui permet de le tester hors ligne, sur des fixtures enregistrées.

Ce qui se DÉCIDE ici
---------------------
* le MOUVEMENT d'un côté : `True` (le contenu diffère de celui qui est
  enregistré), `False` (il y est identique), `None` (la mesure est
  impossible -- carnet illisible à HEAD, ou aucune référence enregistrée
  pour ce côté au dernier audit) ;
* la RAISON d'un mouvement impossible, et celle d'une COMPARAISON
  structurelle impossible (empreinte d'avant relue hors de l'historique) ;
* l'ÉTAT de chaque côté (`inchange`, `structurel`, `non-structurel`,
  `non-comparable`, `inconnu`) ;
* la CLASSE de variation de la paire (`ok`, `non-structurel`,
  `indetermine`, `non-comparable`, `symetrique`, `divergent`,
  `asymetrique`) ;
* la FORME du verdict rendu (les clés et leur ordre).

Ce qui reste dans l'organe
--------------------------
* la MESURE : les `git ls-tree`, les `git show` et les `git cat-file` ;
* la LECTURE du registre (le dernier audit) et les côtés DÉCLARÉS ;
* les CODES DE SORTIE : ce module ne rend aucun code, il rend un verdict.

Un organe propose, il ne fait pas autorité : ce module ne rend AUCUN code de
sortie et ne dit PAS quel carnet est absent de git. `classify_pair_drift`
reste le seul à mesurer les empreintes (git) et à appliquer le verdict.

Le vocabulaire des classes de variation (les compteurs, la comparaison des
deltas, `side_status`, `classify`) vit dans `twin_parity_fingerprint`, un
module pur déjà éprouvé : il est RELU ici, jamais recopié -- une seule
définition, deux consommateurs. C'est aussi la source unique des MOTIFS qui
interdisent d'écrire (`REFUSED_CLASSES`).
"""
from __future__ import annotations

import dataclasses

# L'organe `check_twin_parity.py` ajoute déjà `scripts/notebook_tools` au
# `sys.path` AVANT de charger ce module (c'est ce qui lui permet d'importer
# `twin_parity_fingerprint`). Un consommateur isolé doit faire de même :
# ce module ne fait aucun `sys.path` de son propre chef, pour rester pur.
from jumeaux import twin_parity_fingerprint


@dataclasses.dataclass(frozen=True)
class MesureCote:
    """Les MESURES d'un côté, relevées par l'organe (git).

    `rec_*` : ce que le dernier audit ENREGISTRE (empreinte de contenu et
    git blob SHA). `None` = rien d'enregistré pour ce côté.

    `cur_*` : ce que l'organe MESURE à HEAD. `cur_content_sha` vaut `None`
    quand le carnet est illisible à HEAD (absent de git, non commis, ou
    pas un carnet) : le MOUVEMENT est alors impossible à mesurer.

    `empreinte_avant` / `empreinte_apres` : les empreintes structurelles du
    carnet au blob enregistré et à HEAD. `None` = empreinte indisponible
    (objet absent de l'historique, clone partiel, ou carnet illisible) --
    c'est la COMPARAISON qui est alors impossible, pas le mouvement.
    """

    side: str
    path: str
    rec_content_sha: str | None = None
    rec_blob_sha: str | None = None
    cur_content_sha: str | None = None
    cur_blob_sha: str | None = None
    empreinte_avant: dict | None = None
    empreinte_apres: dict | None = None


#: Les classes de variation qui INTERDISENT d’écrire une attestation : la
#: parité ne se présume pas sur une variation asymétrique, divergente, ou
#: illisible. RELU depuis le module d’empreinte -- une seule définition, deux
#: consommateurs (ce module, et `twin_parity_attest`, qui refuse d’écrire).
CLASSES_ECRITURE_REFUSEE = twin_parity_fingerprint.REFUSED_CLASSES


def ecriture_refusee(classification: str) -> bool:
    """Cette classe de variation interdit-elle d’écrire une attestation ?

    Vrai pour `asymetrique` (un côté a bougé sans que les autres suivent),
    `divergent` (les côtés ont bougé différemment) et `indetermine` (le
    mouvement lui-même est impossible à mesurer). Dans les trois cas, la
    parité ne se présume pas : la lecture humaine des côtés est requise, et
    sa raison se nomme.

    `non-comparable` n’est PAS refusée : le mouvement de chaque côté est
    mesuré (les deux ont bougé, donc l’asymétrie est écartée par le mouvement
    lui-même) et la comparaison structurelle est simplement impossible.
    L’écriture est honorée : la raison le dit, et le genre de l’attestation le
    dit aussi.

    `ok`, `non-structurel` et `symetrique` ne sont pas refusés non plus : la
    variation est soit nulle, soit structurelle et mesurée des deux côtés de
    façon équivalente -- la parité y est plausible et se re-atteste sur cette
    mesure.
    """
    return classification in CLASSES_ECRITURE_REFUSEE


def mouvement_cote(mesure: MesureCote,
                  premiere: bool) -> tuple[bool | None, str | None]:
    """Le MOUVEMENT d'un côté depuis le dernier audit, et la raison de son
    impossibilité.

    Le mouvement se lit EN DEUX TEMPS, et les deux temps ne se confondent pas
    (la charnière de #22267) :

    1. **le mouvement** : le contenu courant diffère-t-il de celui qui est
       enregistré ? Cette mesure ne dépend PAS de la lisibilité du blob
       d'avant -- elle est donc toujours disponible ;
    2. **la comparaison** structurelle (le delta), qui exige l'empreinte
       d'AVANT : c'est l'organe qui la mesure, pas ce module.

    `changed` vaut `None` quand la mesure est impossible : on ne le confond
    jamais avec `False`, qui est un fait établi. Le second élément du
    couple est la RAISON, en clair, ou `None` quand le mouvement est mesuré.

    * aucune empreinte enregistrée pour ce côté (et la paire n'a jamais été
      auditée) : `aucun audit enregistre pour cette paire` ;
    * aucune empreinte enregistrée pour ce côté (la paire est auditée) :
      `aucune empreinte enregistree pour ce cote au dernier audit` ;
    * le carnet est illisible à HEAD : `carnet illisible a HEAD (...)`.

    La comparaison se fait d'abord sur l'empreinte de CONTENU quand le
    dernier audit l'enregistre (metadata-immune, #9399 volet c) ; sinon on
    retombe sur les git blob SHA (legacy). Un tampon `metadata.cost` seul ne
    fait donc PAS bouger un côté : c'est le faux positif que le volet (c) a
    été construit pour tuer.
    """
    if not (mesure.rec_content_sha or mesure.rec_blob_sha):
        # Aucune référence : le mouvement est INCONNU, pas « inchangé ».
        if premiere:
            return None, "aucun audit enregistre pour cette paire"
        return None, ("aucune empreinte enregistree pour ce cote au "
                      "dernier audit")
    if mesure.cur_content_sha is None:
        # Le carnet n'est pas lisible à HEAD : impossible de dire s'il a bougé.
        return None, ("carnet illisible a HEAD (absent, non commis, ou lance "
                      "depuis le mauvais arbre)")
    if mesure.rec_content_sha:
        return mesure.cur_content_sha != mesure.rec_content_sha, None
    # Legacy : l'audit n'enregistre pas d'empreinte de contenu, on compare
    # les git blob SHA.
    return bool(mesure.cur_blob_sha
                and mesure.cur_blob_sha != mesure.rec_blob_sha), None


def cote_decide(mesure: MesureCote, premiere: bool) -> dict:
    """La DÉCISION d'un côté, et sa forme exacte.

    Rend le dictionnaire d'un côté : son `side`, son `path`, son `changed`
    (le mouvement), son `status` (l'état), la raison `unreadable` s'il y en a
    une, les quatre empreintes tronquées à douze caractères, la disponibilité
    de l'empreinte d'AVANT et le `delta` structurel mesuré.

    La raison `unreadable` dit POURQUOI la mesure est incomplète : soit le
    mouvement est impossible (mesure `None`), soit la COMPARAISON l'est --
    l'empreinte d'AVANT n'a pas pu être relue (objet absent de
    l'historique, ou clone partiel). Les deux ne s'appellent pas de la même
    façon : dans le premier cas on ignore si le côté a bougé, dans le second
    on sait qu'il a bougé mais on ne peut pas dire COMMENT.
    """
    changed, illisible = mouvement_cote(mesure, premiere)
    avant, apres = mesure.empreinte_avant, mesure.empreinte_apres
    delta = (twin_parity_fingerprint.delta(avant, apres)
             if avant is not None and apres is not None else None)
    if changed and delta is None and illisible is None:
        # Le côté a bougé (c'est un fait) mais on ne peut pas dire COMMENT :
        # l'empreinte d'AVANT n'a pas pu être relue.
        illisible = (f"blob d'avant {(mesure.rec_blob_sha or '?')[:12]} "
                     "illisible (objet absent de l'historique, ou clone "
                     "partiel)")
    return {
        "side": mesure.side,
        "path": mesure.path,
        "changed": changed,
        "status": twin_parity_fingerprint.side_status(changed, delta),
        "unreadable": illisible,
        "rec_content_sha": (mesure.rec_content_sha or "")[:12],
        "cur_content_sha": (mesure.cur_content_sha or "")[:12],
        "rec_blob_sha": (mesure.rec_blob_sha or "")[:12],
        "cur_blob_sha": (mesure.cur_blob_sha or "")[:12],
        "before_fingerprint_available": avant is not None,
        "delta": delta,
    }


def classification_drift(cotes: list[dict]) -> str:
    """La CLASSE de variation de la paire, à partir de l'état de ses côtés.

    `cotes` : la liste des côtés DÉCIDÉS (les dictionnaires rendus par
    `cote_decide`), dans l'ordre des côtés déclarés.

    La classification se lit sur le MOUVEMENT seul quand elle peut : une
    asymétrie -- un côté a bougé sans que l'autre suive -- se lit sans aucun
    delta. C'est ce qui rend la détection fiable même quand l'empreinte
    d'avant est illisible, et c'est la classe que #22267 veut voir passer en
    premier.
    """
    return twin_parity_fingerprint.classify(
        *[(c["changed"], c["delta"]) for c in cotes])


def verdict_drift(pair: dict, latest: dict, mesures: list[MesureCote]) -> dict:
    """Le VERDICT de dérive d'une paire, et sa forme exacte.

    `pair` : l'entrée du registre (nom, famille, `parity_level`,
    `bridge_verdict`...).

    `latest` : le dernier enregistrement d'audit de la paire (le dict vide
    quand la paire n'a jamais été auditée -- c'est ce qui rend `first_audit`
    vrai).

    `mesures` : les mesures des côtés DÉCLARÉS, dans l'ordre (python,
    csharp, rust). Un côté non déclaré n'a pas de mesure : il n'est jamais
    évalué.

    Rend le dictionnaire du verdict : `name`, `family`, `parity_level`,
    `bridge_verdict`, `last_audit_date`, `last_audit_by`,
    `last_audit_has_reason`, `first_audit`, `classification` et `sides`. Les
    CLÉS et leur ORDRE sont un contrat : le mode `--fingerprint --json` rend
    ce dictionnaire tel quel.
    """
    premiere = not latest
    cotes = [cote_decide(m, premiere) for m in mesures]
    return {
        "name": pair.get("name", "?"),
        "family": pair.get("family", ""),
        "parity_level": pair.get("parity_level", ""),
        "bridge_verdict": pair.get("bridge_verdict", ""),
        "last_audit_date": (latest.get("date") or ""),
        "last_audit_by": (latest.get("by") or ""),
        "last_audit_has_reason": bool(str(latest.get("reason") or "").strip()),
        "first_audit": premiere,
        "classification": classification_drift(cotes),
        "sides": cotes,
    }
