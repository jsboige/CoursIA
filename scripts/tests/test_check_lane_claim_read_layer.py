#!/usr/bin/env python3
"""Couche de lecture de `check_lane_claim.py` : deux seaux, separes site par site.

Source : #17437 (P1 #28462). Le seau GitHub est PAR COMPTE : toutes les lanes
sortent sous `jsboige` et vident le meme quota. Une App porte un seau PAR
INSTALLATION, donc les LECTURES de cet organe peuvent partir ailleurs -- mais
les ECRITURES doivent rester sous le compte, parce qu'un jeton d'installation
ne peut pas commenter (`Resource not accessible by integration`, 403 mesure).

Ce fichier epingle les deux moities :

1. le **contrat structurel** -- tout appel `gh` du module choisit explicitement
   son seau, et cette enumeration est faite sur l'AST du module : un futur site
   d'appel ajoute sans `env=` fait echouer ce test, il ne peut pas passer
   silencieusement dans le seau partage ;
2. le **comportement** des deux fonctions -- delegation a `gh_identity`,
   repli muet quand la couche est injoignable, une seule forge par processus,
   et l'ecartement du jeton d'App sur le chemin d'ecriture.

Run: python -m pytest scripts/tests/test_check_lane_claim_read_layer.py
"""
import ast
import os
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import check_lane_claim as clc  # noqa: E402

MODULE = Path(clc.__file__)

#: Les fonctions qui ECRIVENT sur GitHub : elles gardent le jeton du compte.
FONCTIONS_ECRITURE = {"_post_comment", "_post_comment_rest"}
#: Leurs appels a `gh` doivent porter `env=_write_env()`.
BUCKET_ECRITURE = "_write_env"
#: Tous les autres appels a `gh` sont des LECTURES.
BUCKET_LECTURE = "_read_env"


# --- 1. contrat structurel ---------------------------------------------------

def _premier_argument(node: ast.Call) -> str:
    """Le premier mot de l'argv, meme quand la liste est partiellement construite.

    `["git", "-C", repo_root, "ls-files"]` n'est pas litteral (un nom y figure) :
    on lit donc le premier ELEMENT, qui lui est une constante. Un argv entier
    construit (`_run_bounded(cmd, ...)`) rend `<construit>`.
    """
    if not node.args:
        return ""
    arg = node.args[0]
    if isinstance(arg, (ast.List, ast.Tuple)) and arg.elts:
        premier = arg.elts[0]
        if isinstance(premier, ast.Constant) and isinstance(premier.value, str):
            return premier.value
        return "<construit>"
    return "<construit>"


def _sites_gh() -> list[tuple[int, str, str | None, str]]:
    """(ligne, fonction englobante, env nomme ou None, premier argument argv).

    Enumere les appels du module qui lancent un processus, sur l'AST -- pas par
    grep : un `env=` ajoute dans une chaine de commentaire ne tromperait pas ce
    test, et un appel construit dynamiquement (`_run_bounded(cmd, ...)`) est vu
    comme les autres. Les appels `git` locaux sont exclus : ils ne parlent pas
    a GitHub et n'ont pas de seau. `_run_bounded` est le TRANSPORT, pas un
    site : c'est lui qui recoit l'`env` que ses appelants choisissent.

    Un site = une ligne. `ast.walk` descend aussi dans les fonctions IMBRIQUEES
    (`_rest_issue_payload._api`), donc un appel y est atteint deux fois -- par
    la fonction englobante et par la sienne ; sans ce dedoublonnage le compte
    cite dans une PR serait d'un site trop haut.
    """
    tree = ast.parse(MODULE.read_text(encoding="utf-8"))
    vus: dict[int, tuple[int, str, str | None, str]] = {}
    for fn in ast.walk(tree):
        if not isinstance(fn, ast.FunctionDef) or fn.name == "_run_bounded":
            continue
        for node in ast.walk(fn):
            if not isinstance(node, ast.Call):
                continue
            cible = _nomme_appel_processus(node.func)
            if cible is None:
                continue
            env = None
            for kw in node.keywords:
                if kw.arg == "env":
                    env = ast.unparse(kw.value)
            vus.setdefault(node.lineno, (node.lineno, fn.name, env,
                                         _premier_argument(node)))
    return [vus[ligne] for ligne in sorted(vus)]


def _nomme_appel_processus(func: ast.expr) -> str | None:
    if isinstance(func, ast.Attribute):
        if getattr(func.value, "id", "") == "subprocess" and func.attr == "run":
            return "subprocess.run"
        return None
    if isinstance(func, ast.Name) and func.id in {"_run_bounded"}:
        return func.id
    return None


def test_tout_appel_gh_choisit_son_seau():
    """Aucun site `gh` ne lit ou n'ecrit en heritant d'un seau implicite."""
    manquants = [
        (ligne, fonction, premier)
        for ligne, fonction, env, premier in _sites_gh()
        if premier != "git" and env is None
    ]
    assert not manquants, (
        "appel(s) `gh` sans seau declare -- ajouter env=_read_env() ou "
        f"env=_write_env() : {manquants}"
    )


def test_les_ecritures_ne_prennent_jamais_le_jeton_de_lecture():
    """Le POST garde le compte : un jeton d'App y rendrait un 403."""
    fautifs = [
        (ligne, fonction, env)
        for ligne, fonction, env, premier in _sites_gh()
        if premier != "git" and fonction in FONCTIONS_ECRITURE
        and env != f"{BUCKET_ECRITURE}()"
    ]
    assert not fautifs, f"ecriture(s) hors du seau du compte : {fautifs}"


def test_les_lectures_prennent_le_seau_de_l_app():
    """Toute lecture part sur le seau de l'App de la lane."""
    fautifs = [
        (ligne, fonction, env)
        for ligne, fonction, env, premier in _sites_gh()
        if premier != "git" and fonction not in FONCTIONS_ECRITURE
        and env != f"{BUCKET_LECTURE}()"
    ]
    assert not fautifs, f"lecture(s) hors du seau App : {fautifs}"


def test_l_enumeration_voit_les_sites_attendus():
    """Controle positif : sans lui, une enumeration vide passerait pour un succes.

    Les comptes sont EXACTS, pas des planchers : un site `gh` ajoute au module
    sans reflechir a son seau doit se voir ici autant que dans les deux tests
    precedents.
    """
    lecture = [s for s in _sites_gh() if s[2] == f"{BUCKET_LECTURE}()"]
    ecriture = [s for s in _sites_gh() if s[2] == f"{BUCKET_ECRITURE}()"]
    assert len(lecture) == 11, [s[:3] for s in lecture]
    assert len(ecriture) == 2, [s[:3] for s in ecriture]
    fonctions = {s[1] for s in lecture + ecriture}
    for attendue in ("_rest_issue_payload", "_gh_issue_comments",
                     "_fetch_pr_files", "_fetch_pr_state",
                     "_issue_comment_count", "_gh_repo_name_with_owner",
                     "_gh_graphql", "_gh_pr_files_rest",
                     "_pr_last_lane_activity", "_post_comment",
                     "_post_comment_rest", "_fetch_pr_patches"):
        assert attendue in fonctions, f"{attendue} absente de l'enumeration"


# --- 2. comportement des deux fonctions -------------------------------------

class _IdentiteFactice:
    def __init__(self, env):
        self.env = env
        self.appels = 0

    def read_env(self, base=None):
        self.appels += 1
        return self.env


@pytest.fixture(autouse=True)
def _caches_vides(monkeypatch):
    """Chaque test part d'un processus neuf : aucune forge heritee."""
    monkeypatch.setattr(clc, "_GH_IDENTITY", [])
    monkeypatch.setattr(clc, "_READ_ENV", [])


def test_read_env_delegue_a_gh_identity(monkeypatch):
    factice = _IdentiteFactice({"GH_TOKEN": "ghs_app", "PATH": "x"})
    monkeypatch.setattr(clc, "_gh_identity", lambda: factice)
    assert clc._read_env() == {"GH_TOKEN": "ghs_app", "PATH": "x"}
    assert factice.appels == 1


def test_read_env_no_forge_qu_une_fois(monkeypatch):
    factice = _IdentiteFactice({"GH_TOKEN": "ghs_app"})
    monkeypatch.setattr(clc, "_gh_identity", lambda: factice)
    clc._read_env()
    clc._read_env()
    assert factice.appels == 1


def test_read_env_sans_couche_de_lecture_rend_none(monkeypatch):
    """Couche injoignable : heritage de l'environnement, jamais une exception."""
    monkeypatch.setattr(clc, "_gh_identity", lambda: None)
    assert clc._read_env() is None


def test_read_env_absorbe_une_panne_de_la_couche(monkeypatch):
    """Une forge qui leve degrade le quota, pas le verdict."""
    class _Cassee:
        def read_env(self, base=None):
            raise RuntimeError("coffre indisponible")

    monkeypatch.setattr(clc, "_gh_identity", lambda: _Cassee())
    assert clc._read_env() is None


def test_write_env_est_une_copie_de_l_environnement(monkeypatch):
    monkeypatch.setenv("GH_TOKEN", "compte")
    env = clc._write_env()
    assert env["GH_TOKEN"] == "compte"
    assert env is not os.environ


def test_write_env_ecarte_le_jeton_de_l_app(monkeypatch):
    """Si le jeton d'App traine dans le processus, il n'atteint pas le POST."""
    monkeypatch.setattr(clc, "_READ_ENV", [{"GH_TOKEN": "ghs_app"}])
    monkeypatch.setenv("GH_TOKEN", "ghs_app")
    assert "GH_TOKEN" not in clc._write_env()


def test_write_env_garde_un_jeton_qui_n_est_pas_celui_de_l_app(monkeypatch):
    monkeypatch.setattr(clc, "_READ_ENV", [{"GH_TOKEN": "ghs_app"}])
    monkeypatch.setenv("GH_TOKEN", "compte")
    assert clc._write_env()["GH_TOKEN"] == "compte"


# --- 3. bout en bout sur les deux chemins ------------------------------------

def _recorder(monkeypatch, sortie: str = "{}"):
    """Capture `subprocess.run` et rend un CompletedProcess neutre."""
    vus: list[dict] = []

    def _run(argv, *args, **kwargs):
        vus.append({"argv": argv, "env": kwargs.get("env")})
        return subprocess.CompletedProcess(argv, 0, sortie, "")

    monkeypatch.setattr(subprocess, "run", _run)
    return vus


def test_post_comment_ecrit_sous_le_compte(monkeypatch):
    """Le POST d'un marqueur ne porte jamais le jeton de l'App (#17437)."""
    monkeypatch.setattr(clc, "_READ_ENV", [{"GH_TOKEN": "ghs_app"}])
    monkeypatch.setenv("GH_TOKEN", "ghs_app")
    comptes = iter([1, 2])  # avant, apres : le POST doit avoir augmente de 1
    monkeypatch.setattr(clc, "_issue_comment_count", lambda *a, **k: next(comptes))
    vus = _recorder(monkeypatch)
    clc._post_comment("123", "[CLAIMED] lane x:y -- test")
    post = [v for v in vus if "comment" in " ".join(map(str, v["argv"]))]
    assert post, "aucun POST enregistre"
    for appel in post:
        assert (appel["env"] or {}).get("GH_TOKEN") != "ghs_app"


def test_lecture_d_issue_part_sur_le_seau_app(monkeypatch):
    """Une lecture de fil porte le jeton d'installation quand il existe."""
    monkeypatch.setattr(clc, "_READ_ENV", [{"GH_TOKEN": "ghs_app"}])
    vus = _recorder(monkeypatch, sortie='{"number": 1, "comments": []}')
    try:
        clc._gh_issue_comments("1")
    except Exception:  # noqa: BLE001 -- la charge utile est hors sujet
        pass
    assert vus, "aucun appel `gh` enregistre"
    assert all((v["env"] or {}).get("GH_TOKEN") == "ghs_app" for v in vus)
