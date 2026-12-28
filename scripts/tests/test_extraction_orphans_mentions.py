"""Mentions generiques neutralisees de la garde extraction-orphelins (#13902).

Revue #32518 (geste B de #17417) : une premiere version classait 24 fichiers
entiers comme des registres d'historique, parce qu'ils citent une queue
partagee (`assets/readme/MANIFEST.md`) sans designer le fichier deplace --
`MyIA.AI.Notebooks/README.md` compris -- et les retirait des consommateurs
AVANT la recherche des occurrences. La regle est desormais par OCCURRENCE :
seul le jeton inscrit (consommateur, forme, jeton) est neutralise, et le
fichier reste un consommateur vivant.

Ces temoins rejouent la regle sur un depot jouet, avec l'inscription REELLE
de `scripts/notebook_tools/README.md`, puis verifient que le registre dit
vrai sur l'arbre de travail : chaque fichier inscrit existe, et chacun de
ses jetons y est encore present.

Les litteraux de ce fichier sont eux-memes lus par la garde sur la vraie
branche : un chemin jouet y est assemble a l'execution, jamais ecrit en
entier.
"""

from __future__ import annotations

import contextlib
import io
import json
import subprocess
import sys
from pathlib import Path

import pytest

RACINE = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ci"))
import check_extraction_orphans as organe  # noqa: E402
import extraction_orphans_coverage as cov  # noqa: E402
import extraction_orphans_data  # noqa: E402

# Inscription REELLE du registre : un README qui cite la queue partagee en
# prose, sans designer de fichier.
LECTURE = "scripts/notebook_tools/README.md"
QUEUE = "assets/readme/MANIFEST.md"
SERIES = "MyIA.AI.Notebooks/"
MENTION = f"Six champs de provenance d'un `{QUEUE}` declenchaient un filtre."


def _git(repo: Path, *args: str) -> None:
    r = subprocess.run(
        ["git", "-C", str(repo), *args],
        capture_output=True, text=True, encoding="utf-8",
    )
    assert r.returncode == 0, f"git {args}: {r.stderr}"


def _commit_all(repo: Path, msg: str) -> None:
    _git(repo, "add", "-A")
    _git(repo, "-c", "user.email=t@t.t", "-c", "user.name=t", "commit", "-m", msg)


def _verdict(tmp_path, monkeypatch, texte, lecture=LECTURE):
    """Depot jouet : trois MANIFESTs de meme queue, un fichier qui lit.

    A la tete, le MANIFEST de la serie `Retiree` a disparu ; la queue reste
    partagee (deux MANIFESTs voisins la portent encore), donc non couverte
    par la regle des queues vivantes -- c'est la situation mesuree sur
    #17417. Rend (rc, sortie JSON) de l'organe sur ce depot.
    """
    repo = tmp_path / "depot"
    repo.mkdir(parents=True)
    _git(repo, "init", "-q")
    for serie in ("Retiree", "VoisineA", "VoisineB"):
        manifest = repo / SERIES / serie / QUEUE
        manifest.parent.mkdir(parents=True)
        manifest.write_text("fiche", encoding="utf-8")
    lecteur = repo / lecture
    lecteur.parent.mkdir(parents=True)
    lecteur.write_text(texte, encoding="utf-8")
    _commit_all(repo, "base")
    _git(repo, "rm", "-q", SERIES + "Retiree/" + QUEUE)
    _commit_all(repo, "drop")
    monkeypatch.setattr(organe, "REPO_ROOT", str(repo))
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        rc = organe.main(["--base", "HEAD~1", "--head", "HEAD", "--json"])
    return rc, json.loads(buf.getvalue())


def _seul_constat(sortie):
    assert len(sortie["findings"]) == 1, sortie["findings"]
    return sortie["findings"][0]


def test_la_mention_generique_seule_ne_rougit_pas(tmp_path, monkeypatch):
    """Le fichier inscrit reste un consommateur scrute ; sa mention generique
    (le jeton inscrit) ne produit aucun constat."""
    rc, sortie = _verdict(tmp_path, monkeypatch, MENTION + "\n")
    assert rc == 0, sortie["findings"]


def test_sans_inscription_la_mention_rougit(tmp_path, monkeypatch):
    """CONTROLE : c'est bien l'inscription qui neutralise -- le registre vide,
    la meme mention est un constat de forme tail."""
    # Le REGISTRE vide : l'organe ne neutralise plus rien (#34505 : les
    # registres sont charges dans un dossier, pas lus dans le module).
    monkeypatch.setattr(extraction_orphans_data, "_CACHE",
                        cov.Registries(frozenset(), {}, frozenset()))
    rc, sortie = _verdict(tmp_path, monkeypatch, MENTION + "\n")
    assert rc == 1
    constat = _seul_constat(sortie)
    assert constat["consumer"] == LECTURE
    assert constat["form"] == "tail"


def test_une_queue_non_inscrite_du_meme_fichier_rougit_encore(tmp_path, monkeypatch):
    """BORNE : dans le fichier inscrit, une queue NON inscrite qui designe la
    cible retiree reste un constat de forme tail."""
    rc, sortie = _verdict(tmp_path, monkeypatch,
                          "l'ancienne serie : Retiree/" + QUEUE + "\n")
    assert rc == 1
    constat = _seul_constat(sortie)
    assert constat["consumer"] == LECTURE
    assert constat["form"] == "tail"


def test_temoin_mixte_mention_et_lien_complet_vers_la_cible_retiree(
        tmp_path, monkeypatch):
    """TEMOIN MIXTE (revue #32518) : dans le MEME fichier, la mention generique
    legitime ET un lien complet vers la cible retiree -- le lien doit encore
    rougir."""
    cible = SERIES + "Retiree/" + QUEUE
    texte = MENTION + f"\n[le manifeste deplace]({cible})\n"
    rc, sortie = _verdict(tmp_path, monkeypatch, texte)
    assert rc == 1
    constat = _seul_constat(sortie)
    assert constat["consumer"] == LECTURE
    assert "path" in constat["form"]
    assert "tail" in constat["form"]


def test_temoin_mixte_glob_et_lien_complet_dans_le_meme_readme(
        tmp_path, monkeypatch):
    """TEMOIN MIXTE, glob : un glob legitime inscrit et, dans le MEME README,
    un lien complet vers la cible retiree -- le glob seul ne rougit pas, le
    lien rougit encore."""
    lecture = "doc/README.md"
    registres = extraction_orphans_data.registries()
    monkeypatch.setattr(extraction_orphans_data, "_CACHE", registres._replace(
        generic_mentions={
            **registres.generic_mentions,
            lecture: {"tail": ("/assets/readme/MANIFEST.md",)}}))
    glob = "chaque serie : `**/assets/readme/MANIFEST.md`\n"
    rc, sortie = _verdict(tmp_path, monkeypatch, glob, lecture)
    assert rc == 0, sortie["findings"]
    cible = SERIES + "Retiree/" + QUEUE
    rc, sortie = _verdict(tmp_path / "mixte", monkeypatch,
                          glob + f"[le manifeste deplace]({cible})\n", lecture)
    assert rc == 1
    constat = _seul_constat(sortie)
    assert constat["consumer"] == lecture
    assert "path" in constat["form"]


@pytest.mark.parametrize(
    "consommateur", sorted(extraction_orphans_data.registries().generic_mentions))
def test_le_registre_dit_vrai_sur_l_arbre_de_travail(consommateur):
    """Chaque fichier inscrit existe, et chacun de ses jetons y est encore
    present : une mention qui disparait desarme son entree."""
    chemin = RACINE / consommateur
    assert chemin.is_file(), f"inscrit, absent de l'arbre : {consommateur}"
    texte = chemin.read_text(encoding="utf-8", errors="replace")
    for jetons in extraction_orphans_data.registries().generic_mentions[consommateur].values():
        for jeton in jetons:
            assert jeton in texte, (
                f"jeton inscrit sans occurrence : {consommateur} :: {jeton}")
