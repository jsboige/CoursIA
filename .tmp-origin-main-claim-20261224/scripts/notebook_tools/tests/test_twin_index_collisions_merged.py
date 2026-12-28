"""Tests du mode `--merged` de `check_twin_index_collisions.py`.

Le mode `--merged` juge l'ARBRE DE FUSION (base x tete) plutot que la
seule union base+tete. C'est la seule revision qui repond a la question qui
compte au merge : « `main` sera-t-il rouge apres ce merge ? ».

Trois predicats sont testes :
  * le merge INTRODUIT un doublon -> il bloque (le concurrent est arrive sur
    `main` entre le push et le merge ; l'union base+tete, elle, ne le voit pas) ;
  * le doublon est une DETTE DE LA BASE, que la tete REPAIRE -> il ne bloque
    pas (une PR de renumerotation ne peut pas etre bloquee par la dette
    qu'elle supprime) ;
  * le merge n'introduit rien -> il ne bloque pas.

Le test d'integration rejoue le cas historique mesure le 2026-11-03 :
#23832 et #24010 ont alloue les memes ordinals 0024-0026 sur
`search-05-geneticalgorithms`, et les deux PRs sont passees.
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_twin_index_collisions import (  # noqa: E402
    merged_gate_reasons,
    merge_tree_sha,
)

ORG = "scripts/notebook_tools/twin_pairs.d"
PAIR = "app"


def _reg(spec: dict) -> dict:
    """{paire: [(index, nom), ...]} -> {paire: {index: [noms]}}."""
    out: dict = {}
    for pair, entries in spec.items():
        d: dict = {}
        for idx, name in entries:
            d.setdefault(idx, []).append(name)
        out[pair] = {k: sorted(v) for k, v in d.items()}
    return out


# --- predicat pur ------------------------------------------------------------


def test_le_merge_qui_introduit_un_doublon_bloque():
    """La base porte 0007 ; la tete ajoute un AUTRE nom au meme index. Le
    merge porte deux noms a 0007 : c'est une introduction, donc un refus."""
    base = _reg({PAIR: [("0007", "0007-a.yaml")]})
    merged = _reg({PAIR: [("0007", "0007-a.yaml"), ("0007", "0007-b.yaml")]})
    reasons = merged_gate_reasons(base, merged)
    assert len(reasons) == 1
    assert reasons[0]["pair"] == PAIR
    assert reasons[0]["index"] == "0007"
    assert reasons[0]["added"] == ["0007-b.yaml"]
    assert "git mv" in reasons[0]["gist"]


def test_la_dette_de_la_base_non_reperee_ne_bloque_pas():
    """La base porte deja deux noms a 0007 ; le merge ne change rien. C'est
    une dette de la base : la PR qui ne la touche pas ne doit pas etre
    bloquee par elle."""
    base = _reg({PAIR: [("0007", "0007-a.yaml"), ("0007", "0007-b.yaml")]})
    merged = _reg({PAIR: [("0007", "0007-a.yaml"), ("0007", "0007-b.yaml")]})
    assert merged_gate_reasons(base, merged) == []


def test_la_pr_qui_repare_la_dette_ne_bloque_pas():
    """La base porte deux noms a 0007 ; la tete en renumerote un. L'arbre de
    fusion ne porte plus qu'un nom a 0007 : la PR REPAIRE, elle passe."""
    base = _reg({PAIR: [("0007", "0007-a.yaml"), ("0007", "0007-b.yaml")]})
    merged = _reg({PAIR: [("0007", "0007-b.yaml"), ("0009", "0009-a.yaml")]})
    assert merged_gate_reasons(base, merged) == []


def test_un_index_libre_reste_libre():
    """Le cas nominal : la tete ajoute un nom a un index que personne ne
    porte. Le merge n'introduit rien."""
    base = _reg({PAIR: [("0007", "0007-a.yaml")]})
    merged = _reg({PAIR: [("0007", "0007-a.yaml"), ("0009", "0009-a.yaml")]})
    assert merged_gate_reasons(base, merged) == []


def test_aggraver_un_doublon_existant_bloque():
    """La base porte deux noms a 0007 ; la tete en ajoute un troisieme. Le
    merge aggrave la dette : l'introduction est le nom nouveau, et elle
    bloque."""
    base = _reg({PAIR: [("0007", "0007-a.yaml"), ("0007", "0007-b.yaml")]})
    merged = _reg({PAIR: [("0007", "0007-a.yaml"), ("0007", "0007-b.yaml"),
                           ("0007", "0007-c.yaml")]})
    reasons = merged_gate_reasons(base, merged)
    assert len(reasons) == 1
    assert reasons[0]["added"] == ["0007-c.yaml"]


# --- integration : un vrai depot, un vrai merge ------------------------------

def _git(repo: Path, *args: str) -> str:
    return subprocess.run(
        ["git", "-C", str(repo), "-c", "user.name=lane",
         "-c", "user.email=lane@example.invalid", *args],
        capture_output=True, text=True, encoding="utf-8",
        errors="replace", check=True).stdout


def _write_registry(repo: Path, entries: dict[str, str]) -> None:
    for rel, content in entries.items():
        path = repo / ORG / PAIR / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")


def _make_repo(tmp_path: Path) -> Path:
    repo = tmp_path / "repo"
    repo.mkdir()
    _git(repo, "init", "-q", "-b", "main")
    _write_registry(repo, {"0007-2026-10-01-a.yaml": "date: '2026-10-01'\n"})
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "base")
    return repo


def _run_organ(repo: Path, base: str, head: str) -> dict:
    out = subprocess.run(
        [sys.executable,
         str(Path(__file__).resolve().parents[1] /
             "check_twin_index_collisions.py"),
         "--repo", str(repo), "--base", base, "--head", head,
         "--merged", "--gate", "--json"],
        capture_output=True, text=True, encoding="utf-8",
        errors="replace")
    return json.loads(out.stdout)


def test_le_mode_merged_signale_le_doublon_que_le_merge_cree(tmp_path):
    """Scenario de concurrence de lanes : la base porte 0007, la tete ajoute
    un second nom a 0007. L'arbre de fusion porte les deux -> le mode
    `--merged` refuse."""
    repo = _make_repo(tmp_path)
    _git(repo, "checkout", "-q", "-b", "pr")
    _write_registry(repo, {"0007-2026-10-02-b.yaml": "date: '2026-10-02'\n"})
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "commit")

    data = _run_organ(repo, "main", "pr")
    assert data["merged_checked"] is True
    assert data["merged_unreadable"] is None
    assert data["gate_fail"] is True, data
    pairs = {(r["pair"], r["index"]) for r in data["merged_reasons"]}
    assert pairs == {(PAIR, "0007")}
    # Le classique jugement base+tete voit la MEME collision ici (la base ne
    # porte qu'un nom) : les deux jugements concordent sur ce scenario.
    assert data["gate_reasons"], data


def test_le_mode_merged_laisse_passer_la_pr_qui_repare(tmp_path):
    """La base porte deux noms a 0007 (dette) ; la tete renumerote l'un. Le
    merge ne porte plus qu'un nom a 0007 : la porte reste verte.

    La renumerotation porte ici sur le fichier LE PLUS RECENT (#26795) :
    c'est la variante qui laisse l'audit de parite lire une attestation a
    jour. Renumeroter le fichier le plus ANCIEN vers le haut ferait passer
    l'ordinal le plus haut devant une attestation plus recente -- l'audit
    comparerait alors le carnet a une attestation perimee (le cas mesure
    sur #26381). Ce second cas est teste plus bas.
    """
    repo = tmp_path / "repo"
    repo.mkdir()
    _git(repo, "init", "-q", "-b", "main")
    _write_registry(repo, {
        "0007-2026-10-01-a.yaml": "date: '2026-10-01'\n",
        "0007-2026-10-02-b.yaml": "date: '2026-10-02'\n",
    })
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "base")
    _git(repo, "checkout", "-q", "-b", "pr")
    _git(repo, "mv", f"{ORG}/{PAIR}/0007-2026-10-02-b.yaml",
         f"{ORG}/{PAIR}/0009-2026-10-02-b.yaml")
    _git(repo, "commit", "-q", "-m", "renumerotation")

    data = _run_organ(repo, "main", "pr")
    assert data["gate_fail"] is False, data
    assert data["merged_reasons"] == []


def test_le_mode_merged_refuse_la_reparation_qui_inverse_la_fraicheur(tmp_path):
    """La meme reparation de doublon, mais renumerotant le fichier le plus
    ANCIEN vers le haut : le sommet de la paire devient une attestation
    perimee, et l'audit de parite (qui lit l'ordinal le plus haut)
    comparerait le carnet a une attestation perimee.

    C'est le cas mesure sur #26381 (`0044` du 13/11 renumerote au-dessus
    de `0043` du 15/11) -- d'ou la porte (#26795). Le remede est dans le
    message : renumeroter l'attestation la plus RECENTE, ou rebaseliner la
    paire."""
    repo = tmp_path / "repo"
    repo.mkdir()
    _git(repo, "init", "-q", "-b", "main")
    _write_registry(repo, {
        "0007-2026-10-01-a.yaml": "date: '2026-10-01'\n",
        "0007-2026-10-02-b.yaml": "date: '2026-10-02'\n",
    })
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "base")
    _git(repo, "checkout", "-q", "-b", "pr")
    _git(repo, "mv", f"{ORG}/{PAIR}/0007-2026-10-01-a.yaml",
         f"{ORG}/{PAIR}/0009-2026-10-01-a.yaml")
    _git(repo, "commit", "-q", "-m", "renumerotation")

    data = _run_organ(repo, "main", "pr")
    assert data["gate_fail"] is True, data
    kinds = {r["kind"] for r in data["merged_reasons"]}
    assert "ordinal_date_inversion" in kinds, data
    inversions = [r for r in data["merged_reasons"]
                   if r["kind"] == "ordinal_date_inversion"]
    assert inversions[0]["pair"] == PAIR
    assert inversions[0]["index"] == "0009"


def test_un_merge_en_conflit_reste_juge_sur_ses_fichiers_non_conflits(tmp_path):
    """Un merge en conflit rend rc=1 mais `merge-tree --write-tree` ecrit
    quand meme l'arbre fusionne en premiere ligne : les fichiers non conflits
    (dont les attestations ajoutees des deux cotes) y figurent, et l'arbre
    est jugeable. Le rejeter comme illisible rendait l'inversion
    ordinal/date invisible exactement sur les PRs dont la base avait avance
    (#34050 : #32015 portait 0031-2026-12-13 pendant que `main` portait deja
    0030-2026-12-17).

    Le conflit est construit comme un vrai conflit : les DEUX cotes modifient
    le meme fichier depuis la meme base (une seule partie modifiee se fusionne
    sans conflit, et ne prouverait rien)."""
    repo = _make_repo(tmp_path)
    # La branche `pr` part de la base, avant que `main` ne modifie le fichier.
    _git(repo, "branch", "pr")
    _write_registry(repo, {"0007-2026-10-01-a.yaml": "date: 'main'\n"})
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "main modifie")
    _git(repo, "checkout", "-q", "pr")
    _write_registry(repo, {"0007-2026-10-01-a.yaml": "date: 'pr'\n"})
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "pr modifie")

    sha = merge_tree_sha("main", "pr", repo)
    assert len(sha) == 40 and all(c in "0123456789abcdef" for c in sha)

    data = _run_organ(repo, "main", "pr")
    assert data["merged_checked"] is True
    assert data["merged_unreadable"] is None, data
    assert data["merged_ref"] == sha
    # Aucune collision twin n'est introduite par ce merge : la porte reste
    # verte, mais pour une raison MESUREE, pas parce que l'arbre etait
    # declare illisible.
    assert data["merged_reasons"] == []
    assert data["gate_fail"] is False, data


def test_un_merge_en_conflit_juge_l_inversion_ordinal_date(tmp_path):
    """Le cas #34050, rejoue : la base porte 0030 du 17/12, la tete ajoute
    0031 du 13/12 (saine seule, saine seule cote base), et les deux cotes
    modifient le meme fichier hors registre. L'arbre de fusion porte
    l'inversion : la porte refuse, conflit ou non."""
    repo = tmp_path / "repo"
    repo.mkdir()
    _git(repo, "init", "-q", "-b", "main")
    _write_registry(repo, {
        "0030-2026-12-17-a.yaml": "date: '2026-12-17'\n",
    })
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "base")
    _git(repo, "branch", "pr")
    _write_registry(repo, {"0030-2026-12-17-a.yaml": "date: 'main'\n"})
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "main modifie")
    _git(repo, "checkout", "-q", "pr")
    _write_registry(repo, {
        "0030-2026-12-17-a.yaml": "date: 'pr'\n",
        "0031-2026-12-13-b.yaml": "date: '2026-12-13'\n",
    })
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "pr ajoute 0031")

    data = _run_organ(repo, "main", "pr")
    assert data["merged_checked"] is True
    assert data["merged_unreadable"] is None, data
    assert data["gate_fail"] is True, data
    inversions = [r for r in data["merged_reasons"]
                  if r["kind"] == "ordinal_date_inversion"]
    assert len(inversions) == 1, data
    assert inversions[0]["pair"] == PAIR
    assert inversions[0]["index"] == "0031"
    assert inversions[0]["top_date"] == "2026-12-13"
    assert inversions[0]["recent_date"] == "2026-12-17"
