"""Les lecteurs du tag `Grain:` doivent dire la **meme** chose (#35798).

Trois lecteurs du meme tag coexistaient :

- le lecteur **canonique** (`scripts/grain_tag_parse.py`, celui du garde de CI
  et de `check_lane_claim.py`) : il supprime le bruit markdown avant de
  chercher la lane, donc il lit la forme usuelle ``lane `m:w` `` ;
- le lecteur de la **voie legere** du tapis (`tapis_marqueurs.lane_de_pr`) :
  il la lit aussi ;
- le lecteur de l'etage de **qualification** du tapis
  (`tapis_occupation.lane_de_pr`) et celui du **dossier de l'adjoint**
  (`adjoint_prevalidation_dossier.GRAIN_LANE_RE`) : ils etaient **aveugles**
  a cette forme.

Une PR bien ecrite devenait alors **inattribuable** : le tapis la traitait
comme celle d'une autre lane -- donc **occupante** pour toute la fleet, meme
pour sa propre lane -- et le dossier de l'adjoint ne pouvait pas l'attribuer
(mesure du 30/12 : sept PRs ouvertes de `myia-ai-01:CoursIA-2` dont la lane
n'etait pas lue).

Ces tests verrouillent l'**accord** des lecteurs, pas leur implementation.
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ci"))

import grain_tag_parse

import adjoint_prevalidation_dossier as apd
from coordination import tapis_marqueurs, tapis_occupation

LANE = "myia-ai-01:CoursIA-2"
AUTRE = "myia-po-2025:CoursIA-2"

TAG_BACKTICKS = f"Grain: DEEP/tooling — lane `{LANE}` — prev: MED/tooling #35795"
TAG_NU = f"Grain: DEEP/tooling — lane {LANE} — prev: MED/tooling #35795"


def _pr(body: str, numero: int = 101) -> dict:
    return {"number": numero, "title": "fix(outil): #12", "body": body}


def test_le_lecteur_de_qualification_lit_la_forme_backtiquee():
    """Avant : None (le motif strict ne.passait pas les backticks)."""
    assert tapis_occupation.lane_de_pr(_pr(TAG_BACKTICKS)) == LANE


def test_les_deux_etages_du_tapis_disent_la_meme_lane():
    """Les deux etages du meme organe ne doivent pas se contredire."""
    pr = _pr(TAG_BACKTICKS)
    assert tapis_marqueurs.lane_de_pr(pr) == LANE
    assert tapis_occupation.lane_de_pr(pr) == tapis_marqueurs.lane_de_pr(pr)


def test_le_dossier_de_l_adjoint_lit_la_forme_backtiquee():
    """Avant : [] (le motif du dossier ne toluidait pas les backticks)."""
    assert apd.GRAIN_LANE_RE.findall(TAG_BACKTICKS) == [LANE]


def test_les_lecteurs_disent_la_meme_chose_que_le_canonique():
    for tag in (TAG_BACKTICKS, TAG_NU):
        canonique = grain_tag_parse.extract_lane(tag)
        assert canonique == LANE
        pr = _pr(tag)
        assert tapis_occupation.lane_de_pr(pr) == canonique
        assert tapis_marqueurs.lane_de_pr(pr) == canonique
        assert apd.GRAIN_LANE_RE.findall(tag) == [canonique]


def test_une_pr_sans_tag_de_lane_restera_sans_lane():
    """Une PR sans tag n'est attribuable a personne : elle reste telle quelle."""
    assert tapis_occupation.lane_de_pr(_pr("Un corps sans tag de grain.")) is None
    assert tapis_marqueurs.lane_de_pr(_pr("Un corps sans tag de grain.")) is None


def test_la_pr_de_la_lane_ne_s_occupe_pas_de_son_issue():
    """P0 : la PR de la lane ne bloque pas l'issue qu'elle sert."""
    pr = {"number": 101, "title": "fix(outil): #12",
          "body": TAG_BACKTICKS + "\n\nCloses #12"}
    assert tapis_occupation.marques_pr([pr], LANE) == {}


def test_la_pr_d_une_autre_lane_occupe_toujours():
    autre = (f"Grain: DEEP/tooling — lane {AUTRE} — prev: none (premier grain)"
             "\n\nCloses #12")
    pr = {"number": 202, "title": "fix(outil): #12", "body": autre}
    assert tapis_occupation.marques_pr([pr], LANE) == {12: "occupee:#202"}
