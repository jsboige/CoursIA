"""La lecture des revendications d'ordinal : UNE fois par passe, et son
delai distingue de l'illisible (`merge_ready`, #29987).

CE QUE LE GRAIN REPAIRE

L'etape 5bis (`twin_collision_reason`) lisait les revendications d'ordinal des
PRs ouvertes -- via `twin_open_claims.py --json` -- **pour chaque PR candidate
qui touche le registre twin**. Or cette lecture est une propriete de l'ETAT
des PRs ouvertes, pas de la PR evaluee, et elle est COUTEUSE : elle interroge
l'API des PRs ouvertes et lit les FICHIERS de chacune d'elles.

Mesure du 2026-12-02 (c0227, machine de la lane) : **165 s** pour l'etat
courant des PRs ouvertes. Rejouee par PR candidate, la passe payait N x 165 s
alors que son budget (`PASS_BUDGET_S = 2700 s`) et l'echeance de PR
(`PR_DEADLINE_S = 600 s`) n'en permettent qu'une poignee ; le delai commun
par sous-processus (`CMD_TIMEOUT_S = 300 s`) interrompait les lectures
suivantes, et une PR mergeable etait refusee avec le motif
`twin-collision-unreadable:open-claims` -- observe sur #29506 par le
coordinateur.

Le correctif donne a la lecture (1) UN cache par passe, invalide au debut de
chaque passe, et (2) un motif distinct pour le delai depasse
(`twin-collision-timeout:open-claims`) : une MESURE IMPOSSIBLE se distingue
d'un REGISTRE ILLISIBLE. Le fail-closed est conserve dans les deux cas -- la PR
est sautee, jamais fusionnee a l'aveugle.

LES QUATRE TEMOINS

1. deux PRs candidates qui touchent le registre declenchent **une** lecture ;
2. une lecture qui expire rend `twin-collision-timeout:open-claims`, et la PR
   est sautee (fail-closed intact) ;
3. une lecture qui echoue (rc 2, registre illisible) garde le motif
   `twin-collision-unreadable:open-claims` ;
4. une nouvelle passe RELIT les revendications (le cache ne survit pas a la
   passe), et un echec n'est pas memorise (il est rejoue au candidat suivant).

Aucun reseau, aucun `gh` : la lecture est un script local, remplace par le
runner fake.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

from scripts.tests.test_merge_ready import (
    HEAD,
    ScriptedRunner,
    default_view,
    mr,
    run_organ,
)

#: Un fichier du registre twin : c'est ce qui fait basculer la PR dans
#: l'etape 5bis, donc dans la lecture des revendications.
TWIN_FILE = "scripts/notebook_tools/twin_pairs.d/sw-5-linked-data/0012-2026-09-25-lane.yaml"


def _lectures_claims(runner: ScriptedRunner) -> list[list[str]]:
    """Les appels a l'organe des revendications, dans l'ordre."""
    return [
        cmd for cmd in runner.cmds()
        if len(cmd) > 1 and "twin_open_claims.py" in cmd[1]
    ]


def test_une_seule_lecture_pour_deux_candidats_qui_touchent_le_registre(tmp_path: Path):
    """Les revendications sont une propriete de l'etat des PRs ouvertes, pas de
    la PR evaluee : deux candidats qui touchent le registre declenchent UNE
    lecture, pas deux. Sans le cache, la passe payait N x 165 s."""
    vue1 = default_view(pr=123, files=(TWIN_FILE,), head=HEAD)
    vue2 = default_view(pr=456, files=(TWIN_FILE,), head=HEAD)
    runner = ScriptedRunner(prs=(123, 456), views={123: vue1, 456: vue2})
    rc, lines, _ = run_organ(tmp_path, runner)
    assert rc == 0
    assert len(lines) == 2
    lectures = _lectures_claims(runner)
    assert len(lectures) == 1, (
        "la lecture des revendications a ete rejouee par PR candidate : "
        f"{len(lectures)} lectures"
    )


def test_une_lecture_pour_un_candidat_unique(tmp_path: Path):
    """Le chemin nominal : une PR qui touche le registre paie une lecture."""
    vue = default_view(files=(TWIN_FILE,))
    runner = ScriptedRunner(views={123: vue})
    rc, lines, _ = run_organ(tmp_path, runner)
    assert rc == 0
    assert lines[0]["verdict"] == "would-merge"
    assert len(_lectures_claims(runner)) == 1


def test_delai_depasse_rend_un_motif_de_timeout(tmp_path: Path):
    """Un delai depasse est une MESURE IMPOSSIBLE, pas un registre illisible :
    le motif le dit, et la PR reste sautee (fail-closed conserve)."""
    vue = default_view(files=(TWIN_FILE,))
    runner = ScriptedRunner(views={123: vue}, claims_rc=124)
    rc, lines, _ = run_organ(tmp_path, runner)
    assert rc == 0
    assert lines[0]["verdict"] == "skipped"
    assert lines[0]["reason"] == "twin-collision-timeout:open-claims"


def test_registre_illisible_garde_le_motif_historique(tmp_path: Path):
    """Un echec de l'organe n'est pas un delai : le motif historique tient."""
    vue = default_view(files=(TWIN_FILE,))
    runner = ScriptedRunner(views={123: vue}, claims_rc=2)
    rc, lines, _ = run_organ(tmp_path, runner)
    assert rc == 0
    assert lines[0]["verdict"] == "skipped"
    assert lines[0]["reason"] == "twin-collision-unreadable:open-claims"


def test_une_nouvelle_passe_relit_les_revendications(tmp_path: Path):
    """Le cache vaut pour UNE passe : l'etat des PRs ouvertes a pu changer
    entre deux passes."""
    vue = default_view(files=(TWIN_FILE,))
    runner = ScriptedRunner(views={123: vue})
    run_organ(tmp_path, runner)
    run_organ(tmp_path, runner)
    assert len(_lectures_claims(runner)) == 2


def test_un_echec_de_lecture_n_est_pas_memorise(tmp_path: Path):
    """Une lecture en echec n'est pas memorisee : le candidat suivant, qui a
    son propre budget, la rejoue. Memoriser l'echec condamnerait toute la
    passe sur une lecture isolee."""
    vue1 = default_view(pr=123, files=(TWIN_FILE,), head=HEAD)
    vue2 = default_view(pr=456, files=(TWIN_FILE,), head=HEAD)
    runner = ScriptedRunner(prs=(123, 456), views={123: vue1, 456: vue2},
                            claims_rc=2)
    rc, lines, _ = run_organ(tmp_path, runner)
    assert rc == 0
    assert len(lines) == 2
    assert all(line["verdict"] == "skipped" for line in lines)
    assert len(_lectures_claims(runner)) == 2


def test_le_temoin_meurt_avec_la_regle(tmp_path: Path):
    """La falsification du temoin 1 : sans le cache, la lecture est rejouee
    par PR candidate. Le temoin doit TOMBER quand la regle est retiree."""
    vue1 = default_view(pr=123, files=(TWIN_FILE,), head=HEAD)
    vue2 = default_view(pr=456, files=(TWIN_FILE,), head=HEAD)
    runner = ScriptedRunner(prs=(123, 456), views={123: vue1, 456: vue2})

    def _sans_cache(r) -> tuple[int, str]:
        """Une lecture par PR candidate : le comportement d'avant le grain.

        La falsification porte sur la REGLE elle-meme (le cache), pas sur son
        implementation : on remplace la lecture par un appel direct, sans
        memoire. Le temoin doit alors TOMBER -- deux lectures pour deux
        candidats, la ou la regle en impose une.
        """
        res = r.run([sys.executable, mr._repo_relative(mr.TWIN_CLAIMS_PATH), "--json"])
        return res.returncode, res.stdout

    origin = mr._read_open_claims
    mr._read_open_claims = _sans_cache
    try:
        run_organ(tmp_path, runner)
    finally:
        mr._read_open_claims = origin

    assert len(_lectures_claims(runner)) == 2, (
        "la falsification n'a pas produit deux lectures : le temoin ne prouve "
        "rien s'il ne tombe pas"
    )
