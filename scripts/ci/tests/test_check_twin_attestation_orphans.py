#!/usr/bin/env python3
"""Temoins de la garde des attestations orphelines (#27969).

La garde doit :
- **laisser vert** une attestation dont le sha est le blob du jumeau a la tete
  de la revision (cas normal : attestation emise en derniere operation) ;
- **laisser vert** une attestation dont le sha est un blob deja present sur la
  base (etat anterieur legitime) ;
- **rougir** une attestation qui cite un blob qui n'existe ni sur la base ni a
  la tete : c'est l'orphelin qui rougeira `main` apres le squash ;
- **rougir** une attestation prise a la TETE de la branche quand `main` bouge
  ensuite sur le meme carnet : le squash ecrira un troisieme blob (variante
  mesuree sur #28094, rejoue le 23/11) ;
- **laisser vert** (`META-ONLY`, #31988) une attestation dont le blob n'est
  plus celui de l'arbre de fusion parce que `main` a frappe les identifiants
  (`metadata.coursia.id`) : le contenu atteste est identique, seules les
  metadonnees de niveau carnet different -- rejoue depuis #31649 ;
- **rougir** la meme frappe quand l'attestation ne porte pas d'empreinte de
  contenu, ou quand `main` a aussi change une cellule (fail-closed) ;
- **ne jamais examiner** une attestation deja presente sur la base (heritage
  herite, pas un motif de refus) ;
- **classer le cote rust** quand la paire le declare au registre (#32026) :
  un `rust_sha` orphelin sur la derniere attestation rougit ; une paire qui
  ne declare pas rust ignore un `rust_sha` porte quand meme (cote declare seul) ;
- **rendre un incident** (rc 2), jamais un verdict, quand l'instrument ne peut
  pas lire.

Les tests sont hermetiques : ils construisent un depot git jetable, pas une
copie du depot (un test qui depend du reseau ou de `main` ne prouve rien).

Run: python -m pytest scripts/ci/tests/test_check_twin_attestation_orphans.py -q
"""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "scripts" / "ci"))

import check_twin_attestation_orphans as organ  # noqa: E402

# L'organe importe `scripts/notebook_tools` dans `sys.path`. `_content_sha` est
# la fonction qui ECRIT `content_<cote>_sha` : l'attestation du depot
# synthetique est ecrite par elle, pas par une imitation.
from check_twin_parity import _content_sha  # noqa: E402

REGISTRY = "scripts/notebook_tools/twin_pairs.d"
PY_NOTEBOOK = "MyIA.AI.Notebooks/Serie/A-01-Python.ipynb"
CS_NOTEBOOK = "MyIA.AI.Notebooks/Serie/A-01-CSharp.ipynb"
RUST_NOTEBOOK = "MyIA.AI.Notebooks/Serie/A-01-Rust.ipynb"
PAIR = "serie-a-01"


def _git(repo: Path, *args: str) -> str:
    proc = subprocess.run(["git", "-c", "core.quotePath=false", *args], cwd=repo, capture_output=True,
                          text=True, encoding="utf-8", errors="replace")
    assert proc.returncode == 0, f"git {' '.join(args)} : {proc.stderr}"
    return proc.stdout


def _write(path: Path, contenu: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(contenu, encoding="utf-8")


def _repo(tmp_path: Path) -> Path:
    repo = tmp_path / "repo"
    repo.mkdir()
    _git(repo, "init", "-q", "-b", "main")
    _git(repo, "config", "user.email", "t@example.invalid")
    _git(repo, "config", "user.name", "t")
    _write(repo / PY_NOTEBOOK, '{"cells": []}\n')
    _write(repo / CS_NOTEBOOK, '{"cells": []}\n')
    _write(repo / REGISTRY / f"{PAIR}.yaml",
           f'- name: "Serie A 01"\n'
           f'  family: Serie\n'
           f'  python: {PY_NOTEBOOK}\n'
           f'  csharp: {CS_NOTEBOOK}\n')
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "base")
    return repo


def _attestation(repo: Path, index: int, py_sha: str, cs_sha: str, jour: str = "2026-11-22",
                 contenu: tuple[str, str] | None = None, rust_sha: str | None = None,
                 contenu_rust: str | None = None) -> str:
    """Attestation d'index donne. Sans `contenu`, ses empreintes valent zero :
    elles n'egalent jamais une empreinte reelle, donc l'etat reste `ORPHAN`
    (fail-closed) -- la forme legacy, et celle des temoins d'avant #31988.
    `rust_sha` n'est porte que quand la paire declare le cote rust (#32026)."""
    empreintes = contenu or ("0" * 64, "0" * 64)
    lignes = [
        f"date: '{jour}'",
        "by: lane",
        f"python_sha: {py_sha}",
        f"csharp_sha: {cs_sha}",
        f"content_python_sha: {empreintes[0]}",
        f"content_csharp_sha: {empreintes[1]}",
    ]
    if rust_sha is not None:
        lignes.append(f"rust_sha: {rust_sha}")
        lignes.append(f"content_rust_sha: {contenu_rust or '0' * 64}")
    rel = f"{REGISTRY}/{PAIR}/{index:04d}-{jour}-lane.yaml"
    _write(repo / rel, "\n".join(lignes) + "\n")
    return rel


def _repo_avec_rust(tmp_path: Path) -> Path:
    """Depot ou la paire declare le cote Rust au registre (forme depuis #27098)."""
    repo = _repo(tmp_path)
    _write(repo / RUST_NOTEBOOK, '{"cells": []}\n')
    registre = repo / REGISTRY / f"{PAIR}.yaml"
    _write(registre, registre.read_text(encoding="utf-8") + f"  rust: {RUST_NOTEBOOK}\n")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "cote rust declare")
    return repo


def _carnet(cellules: list[str], identifiant: str | None = None) -> str:
    """Un carnet JSON : ses cellules, puis sa `metadata` de niveau carnet.

    `identifiant` est la cle `metadata.coursia.id` que la frappe
    d'identifiants pose : c'est la SEULE chose qu'elle change.
    """
    metadata: dict = {"coursia": {"id": identifiant}} if identifiant else {}
    return json.dumps(
        {"cells": [{"cell_type": "markdown", "source": [texte]}
                   for texte in cellules],
         "nbformat": 4, "nbformat_minor": 5, "metadata": metadata},
        indent=1, ensure_ascii=False,
    ) + "\n"


def _frappe_d_identifiants(tmp_path: Path, avec_contenu: bool = True,
                           contenu_main: bool = False) -> Path:
    """Depot ou `main` frappe les identifiants APRES l'attestation de la branche.

    Meme forme que #31649 (attestation 0033) : la branche enrichit son jumeau
    C# et l'atteste ; puis `main` pose `metadata.coursia.id` sur les deux
    carnets. Rend le depot, sur la branche. `avec_contenu=False` ecrit une
    attestation sans empreinte reelle ; `contenu_main=True` fait aussi
    corriger par `main` la PREMIERE cellule du jumeau C# (loin de la cellule
    ajoutee par la branche) : un vrai changement de contenu.
    """
    repo = _repo(tmp_path)
    _write(repo / PY_NOTEBOOK, _carnet(["# Titre", "Cellule python"]))
    _write(repo / CS_NOTEBOOK, _carnet(["# Titre", "Cellule csharp"]))
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "carnets au format carnet")
    repo = _branche(repo)
    _write(repo / CS_NOTEBOOK,
           _carnet(["# Titre", "Cellule csharp", "Cellule ajoutee"]))
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "la branche enrichit son jumeau C#")
    contenu = None
    if avec_contenu:
        contenu = (_content_sha(repo, PY_NOTEBOOK, "HEAD"),
                   _content_sha(repo, CS_NOTEBOOK, "HEAD"))
    _attestation(repo, 1, _blob(repo, PY_NOTEBOOK), _blob(repo, CS_NOTEBOOK),
                 contenu=contenu)
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "attestation de la branche")
    # `main` frappe les identifiants pendant que la PR est ouverte.
    _git(repo, "checkout", "-q", "main")
    titre = "# Titre corrige sur main" if contenu_main else "# Titre"
    _write(repo / PY_NOTEBOOK, _carnet(["# Titre", "Cellule python"], "nb-serie-a-01-python"))
    _write(repo / CS_NOTEBOOK,
           _carnet([titre, "Cellule csharp"], "nb-serie-a-01-csharp"))
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "frappe d'identifiants sur main")
    _git(repo, "checkout", "-q", "branche")
    return repo


def _blob(repo: Path, path: str, ref: str = "HEAD") -> str:
    return _git(repo, "ls-tree", ref, "--", path).split()[2]


def _run(repo: Path, base: str = "main", head: str = "HEAD") -> int:
    return organ.main(["--base", base, "--head", head, "--repo-root", str(repo)])


def _branche(repo: Path) -> Path:
    """Les commits de la PR se font HORS de `main` : `main` reste la base."""
    _git(repo, "checkout", "-q", "-b", "branche")
    return repo


def test_attestation_sur_la_tete_passe(tmp_path):
    repo = _branche(_repo(tmp_path))
    _write(repo / PY_NOTEBOOK, '{"cells": ["modifie"]}\n')
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "modification du carnet")
    _attestation(repo, 1, _blob(repo, PY_NOTEBOOK), _blob(repo, CS_NOTEBOOK))
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "attestation")
    assert _run(repo) == 0


def test_attestation_sur_un_etat_anterieur_de_la_base_passe(tmp_path):
    repo = _branche(_repo(tmp_path))
    py_principal = _blob(repo, PY_NOTEBOOK)
    cs_principal = _blob(repo, CS_NOTEBOOK)
    _write(repo / PY_NOTEBOOK, '{"cells": ["modifie"]}\n')
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "modification du carnet")
    # l'attestation cite l'etat ANTERIEUR (deja sur la base) : legitime
    _attestation(repo, 1, py_principal, cs_principal)
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "attestation")
    assert _run(repo) == 0


def test_attestation_orpheline_rougit(tmp_path):
    repo = _branche(_repo(tmp_path))
    cs_principal = _blob(repo, CS_NOTEBOOK)
    # etat intermediaire : le blob existe dans l'historique de la branche,
    # il n'est ni sur la base ni le blob de la tete
    _write(repo / PY_NOTEBOOK, '{"cells": ["intermediaire"]}\n')
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "etat intermediaire")
    sha_intermediaire = _blob(repo, PY_NOTEBOOK)
    _write(repo / PY_NOTEBOOK, '{"cells": ["final"]}\n')
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "etat final")
    _attestation(repo, 1, sha_intermediaire, cs_principal)
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "attestation orpheline")
    assert _run(repo) == 1


def test_une_attestation_intermediaire_orpheline_ne_rougit_pas(tmp_path):
    """`main` ne lit que la DERNIERE attestation d'une paire : une attestation
    intermediaire orpheline ne rougit rien, elle est un avertissement.

    Cas fondateur (#27335) : 0034-0036 orphelines, puis 0037 aux blobs de la
    tete -- la PR est legitime et ne doit pas etre refusee.
    """
    repo = _branche(_repo(tmp_path))
    cs_principal = _blob(repo, CS_NOTEBOOK)
    _write(repo / PY_NOTEBOOK, '{"cells": ["intermediaire"]}\n')
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "etat intermediaire")
    sha_intermediaire = _blob(repo, PY_NOTEBOOK)
    _write(repo / PY_NOTEBOOK, '{"cells": ["final"]}\n')
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "etat final")
    # 0001 : orpheline, mais INTERMEDIAIRE
    _attestation(repo, 1, sha_intermediaire, cs_principal)
    # 0002 : la derniere attestation de la paire, aux blobs de la tete
    _attestation(repo, 2, _blob(repo, PY_NOTEBOOK), _blob(repo, CS_NOTEBOOK))
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "attestations")
    assert _run(repo) == 0


def test_une_attestation_de_la_base_n_est_jamais_examinee(tmp_path):
    repo = _repo(tmp_path)
    cs_principal = _blob(repo, CS_NOTEBOOK)
    _write(repo / PY_NOTEBOOK, '{"cells": ["intermediaire"]}\n')
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "etat intermediaire")
    sha_intermediaire = _blob(repo, PY_NOTEBOOK)
    _write(repo / PY_NOTEBOOK, '{"cells": ["final"]}\n')
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "etat final")
    _attestation(repo, 1, sha_intermediaire, cs_principal)
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "attestation orpheline")
    # cette attestation est desormais dans la BASE : la revision examinee
    # n'en ajoute aucune -> rien a examiner -> vert
    _git(repo, "checkout", "-q", "-b", "branche")
    _write(repo / "MyIA.AI.Notebooks/Serie/autre.txt", "contenu\n")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "changement sans attestation")
    assert _run(repo) == 0


def test_base_introuvable_rend_un_incident(tmp_path):
    repo = _repo(tmp_path)
    assert _run(repo, base="ref-inexistante") == 2


def test_attestation_prise_a_la_tete_que_main_bouge_avant_le_squash_rougit(tmp_path):
    """La variante du 23/11 : attestation a la TETE de la branche, `main` bouge
    ensuite sur le meme carnet -- le squash ecrira un TROISIEME blob.

    Instance mesuree (#28094) : rejeu de la garde sur la tete de la PR
    (`5f6191fd8492`), avec la base = `main` juste avant son squash
    (`7f8ba531f481`) -> **3 refus bloquants** (`csharp_sha` ORPHAN) sur
    `csp-2-consistency`, `csp-6-hybridization` et `csp-8-temporal` : exactement
    les paires qui ont rouge sur `main` le 23/11, re-scellees par #28188.

    Le cas ne se voyait pas sur la branche : le test de branche est vert (le
    blob atteste EST celui de la tete) et la porte n'existait pas encore
    (#27969 ouvert). Le carnet porte ici six lignes pour que les deux cotes
    modifient une ligne LOINTAINTE l'une de l'autre : la fusion est propre et
    ecrit bien un troisieme blob, ni celui de la tete ni celui de la base.
    """
    base = ('{"cells": []}\n{"a": 1}\n{"b": 1}\n'
            '{"c": 1}\n{"d": 1}\n{"e": 1}\n')
    repo = _repo(tmp_path)
    _write(repo / PY_NOTEBOOK, base)
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "carnet a six lignes")
    repo = _branche(repo)
    # la branche modifie le carnet, puis atteste SON propre etat (la tete)
    _write(repo / PY_NOTEBOOK, base.replace('{"a": 1}', '{"a": 2}'))
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "modification du carnet sur la branche")
    _attestation(repo, 1, _blob(repo, PY_NOTEBOOK), _blob(repo, CS_NOTEBOOK))
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "attestation a la tete")
    # `main` bouge ensuite sur le meme carnet (front-matter, navigation) :
    # la fusion ecrira un troisieme blob, different de l'etat atteste.
    _git(repo, "checkout", "-q", "main")
    _write(repo / PY_NOTEBOOK, base.replace('{"e": 1}', '{"e": 2}'))
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "main bouge sur le carnet")
    _git(repo, "checkout", "-q", "branche")
    assert _run(repo) == 1


def test_frappe_d_identifiants_sur_main_est_meta_only_et_passe(tmp_path):
    """#31988, rejoue depuis #31649 : `main` a pose `metadata.coursia.id` sur
    les deux jumeaux apres l'attestation. Le blob C# atteste n'est ni sur la
    base ni dans l'arbre de fusion, mais le contenu atteste est identique :
    `META-ONLY`, la porte reste verte, et l'etat est rapporte."""
    repo = _frappe_d_identifiants(tmp_path)
    rapport = organ.examine(repo, "main", "HEAD")
    # La forme mesuree sur le cas reel : cote Python MAIN, cote C# reconcilie.
    assert rapport["attestations"][0]["etats"] == {
        "python_sha": "MAIN", "csharp_sha": "META-ONLY",
    }, rapport
    assert [(e["cle"], e["etat"]) for e in rapport["meta_only"]] == [
        ("csharp_sha", "META-ONLY"),
    ]
    assert rapport["orphelines"] == []
    assert rapport["avertissements"] == []
    assert rapport["gate_fail"] is False
    assert "[META-ONLY][derniere]" in organ.render(rapport)
    assert _run(repo) == 0


def test_la_meme_frappe_sans_empreinte_attestee_rougit(tmp_path):
    """Fail-closed : sans empreinte de contenu dans l'attestation, rien ne
    prouve que le carnet est inchange. L'etat reste `ORPHAN`, la porte rougit."""
    repo = _frappe_d_identifiants(tmp_path, avec_contenu=False)
    rapport = organ.examine(repo, "main", "HEAD")
    assert rapport["attestations"][0]["etats"] == {
        "python_sha": "MAIN", "csharp_sha": "ORPHAN",
    }, rapport
    assert rapport["meta_only"] == []
    assert [e["cle"] for e in rapport["orphelines"]] == ["csharp_sha"]
    assert _run(repo) == 1


def test_un_changement_de_contenu_sur_main_rougit_malgre_l_empreinte(tmp_path):
    """Fail-closed : `main` corrige aussi une cellule du jumeau atteste. Le
    blob et le contenu different tous deux : l'empreinte attestee ne reconcilie
    rien, la porte rougit comme avant #31988."""
    repo = _frappe_d_identifiants(tmp_path, contenu_main=True)
    rapport = organ.examine(repo, "main", "HEAD")
    assert rapport["attestations"][0]["etats"] == {
        "python_sha": "MAIN", "csharp_sha": "ORPHAN",
    }, rapport
    assert rapport["meta_only"] == []
    assert rapport["gate_fail"] is True
    assert _run(repo) == 1


def test_attestation_rust_sur_la_tete_passe(tmp_path):
    """#32026 : le cote rust declare au registre est classe comme les autres —
    un `rust_sha` qui est le blob de la tete (FUSION) laisse la porte verte."""
    repo = _branche(_repo_avec_rust(tmp_path))
    _write(repo / RUST_NOTEBOOK, '{"cells": ["modifie"]}\n')
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "modification du jumeau rust")
    _attestation(repo, 1, _blob(repo, PY_NOTEBOOK), _blob(repo, CS_NOTEBOOK),
                 rust_sha=_blob(repo, RUST_NOTEBOOK))
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "attestation")
    rapport = organ.examine(repo, "main", "HEAD")
    assert "rust_sha" in rapport["attestations"][0]["etats"]
    assert _run(repo) == 0


def test_attestation_rust_orpheline_rougit(tmp_path):
    """#32026 : un `rust_sha` qui n'existe ni sur la base ni dans l'arbre de
    fusion, sur la derniere attestation, est un ORPHAN bloquant — exactement
    le trou que l'organe de squash couvre et pas la porte des orphelins."""
    repo = _branche(_repo_avec_rust(tmp_path))
    py_principal = _blob(repo, PY_NOTEBOOK)
    cs_principal = _blob(repo, CS_NOTEBOOK)
    # etat intermediaire du jumeau rust : ni sur la base, ni le blob de la tete
    _write(repo / RUST_NOTEBOOK, '{"cells": ["intermediaire"]}\n')
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "etat intermediaire rust")
    sha_intermediaire = _blob(repo, RUST_NOTEBOOK)
    _write(repo / RUST_NOTEBOOK, '{"cells": ["final"]}\n')
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "etat final rust")
    _attestation(repo, 1, py_principal, cs_principal, rust_sha=sha_intermediaire)
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "attestation orpheline rust")
    rapport = organ.examine(repo, "main", "HEAD")
    assert [e["cle"] for e in rapport["orphelines"]] == ["rust_sha"], rapport
    assert rapport["gate_fail"] is True
    assert _run(repo) == 1


def test_cote_rust_non_declare_est_ignore(tmp_path):
    """#32026, regle « cote declare seul » (check_twin_parity.py, organe de
    squash) : une paire qui ne declare pas rust au registre ne voit pas son
    `rust_sha` classe, meme quand l'attestation en porte un."""
    repo = _branche(_repo(tmp_path))
    _write(repo / RUST_NOTEBOOK, '{"cells": ["modifie"]}\n')
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "carnet rust non declare")
    _attestation(repo, 1, _blob(repo, PY_NOTEBOOK), _blob(repo, CS_NOTEBOOK),
                 rust_sha=_blob(repo, RUST_NOTEBOOK))
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "attestation")
    rapport = organ.examine(repo, "main", "HEAD")
    assert "rust_sha" not in rapport["attestations"][0]["etats"]
    assert _run(repo) == 0
