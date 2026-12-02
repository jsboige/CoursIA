#!/usr/bin/env python3
"""Les gestes de levee et de livraison du claim (#28873).

Deux gestes distincts, deux marqueurs distincts :

- `--release` pose le marqueur de **levee simple** (`[RELEASED]`) : la lane
  rend la main ;
- `--deliver <PR>` pose le marqueur de **livraison** (`[DELIVERED] … -- PR
  #N`), qui atteste que la substance du grain est sur cette PR -- et qui
  reste lie a l'etat de la PR (tant qu'elle est ouverte, la lane garde un
  claim actif sur le grain ; une fois mergee, le claim devient `locked`).

Le defaut corrige ici : `--release` choisissait le marqueur de livraison
quand la lane avait une PR ouverte citant l'issue. Sans clause `paths:`, ce
marqueur arme l'issue ENTIERE alors que la lane venait de rendre la main --
mesure du coordinateur sur #16231 (commentaire 7213719654). Le marqueur de
livraison devient donc un geste NOMME, jamais un effet de bord.

Les deux premiers temoins ECHOUENT sur le code d'avant (le `--release` y
posait `[DELIVERED]`) et passent apres : ils sont le signe discriminant, pas
une description.

Run: python -m pytest scripts/tests/test_lane_claim_release_marker.py
"""
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import check_lane_claim as clc  # noqa: E402

LANE = "myia-po-2024:CoursIA-2"


@pytest.fixture
def poster(monkeypatch):
    """Capture les commentaires posterts, sans reseau."""
    posted: list[tuple[str, str]] = []
    monkeypatch.setattr(clc, "_post_comment",
                        lambda issue, body: posted.append((issue, body)))
    # La selection intelligente d'une PR ouverte : sur le code d'avant, c'est
    # elle qui faisait poser `[DELIVERED]`. Le temoin la neutralise pour que
    # la difference vienne du MARQUEUR pose, pas du scan.
    monkeypatch.setattr(clc, "_find_open_pr_for_issue_by_lane",
                        lambda issue, lane, prs=None: 1234)
    monkeypatch.setattr(clc, "_gh_open_prs_with_files", lambda: [])
    return posted


def test_le_release_pose_toujours_le_marqueur_de_levee_simple(poster):
    """`--release` pose `[RELEASED]`, meme avec une PR ouverte de la lane.

    Sur le code d'avant, la PR ouverte de la lane (qui cite l'issue) faisait
    poser `[DELIVERED] … -- PR #1234` : l'issue restait armee en entier par
    une lane qui rendait la main.
    """
    rc = clc.main(["28873", "--lane", LANE, "--release", "grain repris"])
    assert rc == 0
    assert len(poster) == 1
    issue, body = poster[0]
    assert issue == "28873"
    assert body.startswith("[RELEASED] lane myia-po-2024:CoursIA-2")
    assert "[DELIVERED]" not in body


def test_le_release_ne_dit_pas_le_marqueur_de_livraison(poster, capsys):
    """Un `--note delivered:#N` ne ressuscite pas le marqueur de livraison.

    Le geste de levee reste simple ; l'outil dit ou poser le marqueur de
    livraison (desormais : `--deliver <PR>`).
    """
    rc = clc.main(["28873", "--lane", LANE, "--release", "delivered:#1234"])
    assert rc == 0
    assert len(poster) == 1
    _, body = poster[0]
    assert body.startswith("[RELEASED]")
    assert "[DELIVERED]" not in body
    err = capsys.readouterr().err
    assert "--deliver" in err


def test_le_deliver_pose_le_marqueur_de_livraison_nomme(poster):
    """`--deliver <PR>` pose le marqueur de livraison, avec la PR nommee."""
    rc = clc.main(["28873", "--lane", LANE, "--deliver", "1234"])
    assert rc == 0
    assert len(poster) == 1
    issue, body = poster[0]
    assert issue == "28873"
    assert body.startswith("[DELIVERED] lane myia-po-2024:CoursIA-2 -- PR #1234")


def test_le_deliver_refuse_un_numerot_de_pr_illisible(poster, capsys):
    """Un `--deliver` illisible ne poste RIEN (aucun marqueur sans PR)."""
    rc = clc.main(["28873", "--lane", LANE, "--deliver", "pas-un-numero"])
    assert rc == 2
    assert poster == []
    assert "--deliver" in capsys.readouterr().err


def test_le_deliver_rend_la_clause_de_portee(poster):
    """La clause `paths:` du geste nommee est rendue, jamais perdue."""
    rc = clc.main(["28873", "--lane", LANE, "--deliver", "1234",
                   "--paths", "x/**"])
    assert rc == 0
    _, body = poster[0]
    assert "paths: x/**" in body.split("\n")[0]
