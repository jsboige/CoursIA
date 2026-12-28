"""Discrimination d'une LEVEE B.0 et d'un ARBITRAGE de claim.

Le marqueur `[OVERRIDE]` porte DEUX actes distincts, que l'organe de claims
confondait :

- l'ARBITRAGE de claim (`docs/reference/lane-claim-detail.md` §Override) : le
  coordinateur tranche une collision de claims et attribue le grain a une
  lane -- un acte du registre des claims, donc de l'ISSUE ;
- la LEVEE B.0 (CLAUDE.md §B.0) : le coordinateur leve une reserve de revue
  qu'il a lui-meme posee, en tete d'un commentaire de PR.

L'organe lisait les deux comme un arbitrage epic-wide : une levee B.0
verrouillait alors toute la surface aux autres lanes. Mesure du 03/12
(issue #30136) : 5 PRs ouvertes bloquees par une levee sans `[RELEASED]`
apres elle (#29050, #29593, #29731, #29814, #30004) ; 60 levees de la lane
`myia-ai-01:CoursIA` depuis le 01/12, dont 59 sans `[RELEASED]`.

Ce module est le predicat de discrimination, et rien d'autre : aucun appel
reseau, aucun etat, une seule question -- « ce marqueur est-il une levee B.0
(donc sans effet de claim) ? ».

La regle, et sa mesure (235 marqueurs `[OVERRIDE]` releves depuis le 01/10) :

  (a) SURFACE PR : l'URL du commentaire porte `/pull/`. Un arbitrage vit sur
      l'issue, une levee sur la PR ;
  (b) AUCUNE clause `paths:` sur la ligne du marqueur : une clause de portee
      est une decision explicite d'arbitrage, jamais une levee ;
  (c) la FORME de levee (`leve`, `levee`, `leves`, `levees` -- texte normalise
      sans accent) dans les 3 PREMIERES LIGNES du corps : la levee s'annonce
      en tete du commentaire.

Echec CLOSED : en cas de doute (pas d'URL, surface inconnue, phrase absente),
le marqueur reste un arbitrage -- l'effet actuel est conserve. Une levee
reconnue ne produit AUCUN evenement de claim : ni ouverture, ni fermeture, ni
portee.

Mesure : 170 levees reconnues (sans effet de claim), 65 arbitrages conserves
-- dont 9 sur PR, lus un par un : « arbitrage de la collision #21224 /
#21226 », « fermeture pour doublon, la branche est conservee ».

Ce module ne SE SUBSTITUE PAS a `scripts/check_unaddressed_nits.py` (la
grammaire `LIFT_MARKERS`, ~40 formes, et son `has_live_lift`) : cet organe
repond a « ce commentaire dissipe-t-il un nit ? » -- vocabulaire large
(« ferme », « dissipe ») --, la question posee ici est « ce marqueur est-il
un acte de claim ou une levee ? ». Mesure de l'ecart sur les memes 235
marqueurs : `has_live_lift` produit 2 faux positifs sur PR (#21234, #21236 --
des arbitrages de collision lus « levee ») et 2 faux negatifs sur PR (#19177,
#20371), plus 3 faux positifs sur issue (#18739, #19236, #28713). Il est
aussi un module RESEAU : l'importer ici violerait le contrat de purete du
module de grammaire (`test_module_sans_reseau_import`).
"""
from __future__ import annotations

import re
import unicodedata

# La FORME de levee : `leve`, `levee`, `leves`, `levees` -- sur texte
# normalise (NFD, sans accent, minuscule). La borne de MOT a gauche est
# indispensable : sans elle, `leve` matchait « releve », « cloture » -- faux
# positifs mesures sur #18586, #16754, #21425, #28713, #29642, #29610,
# #29704. La forme est volontairement ETROITE : la famille large de l'organe
# B.0 (« ferme », « dissipe », ...) lit des arbitrages de collision comme des
# levees (2 faux positifs sur PR, mesures -- voir la note du module).
_PHRASE_LEVEE = re.compile(r"\blevee?s?\b")

# La levee s'ANNONCE en tete du commentaire : marqueur, ligne vide, phrase.
# La borne est MESUREE, pas posee : sur les 235 marqueurs releves, 1 ligne ->
# 59 levees reconnues, 2 lignes -> 59, 3 lignes -> 170, 5 lignes -> 170,
# corps entier -> 170. Aucune PR ne porte la phrase au-dela de la tete sans
# l'avoir dans la tete ; la borne protege #18758 (issue, « Ses trois points
# sont leves » en ligne 5) d'une levee d'arbitrage.
FENETRE_TETE = 3


def normaliser(texte: str) -> str:
    """Minuscule sans accent (NFD, suppression de la categorie Mn)."""
    sans_accent = "".join(
        c for c in unicodedata.normalize("NFD", texte)
        if unicodedata.category(c) != "Mn"
    )
    return sans_accent.lower()


def est_levee_b0(corps_masque: str, url: str, paths) -> bool:
    """`[OVERRIDE]` de levee B.0 -- donc SANS effet de claim ?

    Args:
        corps_masque: corps du commentaire, blocs de fences blanchis (une
            citation n'est pas un acte) ; la structure de lignes est
            preservee par le masque.
        url: `html_url` du commentaire -- distingue la surface PR
            (`/pull/N`) de la surface issue (`/issues/N`).
        paths: clause `paths:` deja extraite de la ligne du marqueur
            (`None` quand elle est absente).

    Returns:
        True si le marqueur est une levee B.0 ; False sinon -- et False est
        la valeur par defaut : le marqueur reste alors un arbitrage de claim,
        avec son effet actuel.
    """
    if not url or "/pull/" not in url:
        return False
    if paths:
        return False
    tete = corps_masque.strip().splitlines()[:FENETRE_TETE]
    return bool(_PHRASE_LEVEE.search(normaliser("\n".join(tete))))
