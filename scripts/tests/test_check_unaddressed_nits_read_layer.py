"""Contrat de quota du chemin de lecture B.0 (#17437).

Le seau GitHub est PAR COMPTE : toutes les lanes sortent sous `jsboige` et
vident le meme quota. Une App porte un seau PAR INSTALLATION. Le sweep B.0
(`check_unaddressed_nits --audit`) est une LECTURE DE MASSE : il doit partir
sur le seau de l'App de la lane, sinon il vide le seau partage des ecritures.

Ce fichier epingle le contrat **structurel**, sur l'AST du chemin de lecture
(modele : `test_check_lane_claim_read_layer.py`) :

1. chaque TRANSPORT du chemin (sous-processus `gh`, appel du funnel, GET
   conditionnel) declare explicitement son seau -- un site ajoute sans
   `env=` fait echouer ce test, il ne peut pas passer silencieusement dans le
   seau partage ;
2. les points d'entree choisissent la couche de lecture (`gh_identity
   .read_env`) ; le funnel et le transport RECOIVENT le seau de leur appelant
   et ne choisissent jamais a sa place ;
3. un temoin ROUGE : une lecture ajoutee hors couche est detectee par la meme
   enumeration.

Run: python -m pytest scripts/tests -k "unaddressed and (read_layer or audit)"
"""
import ast
import importlib.util
import os
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SCRIPTS = ROOT / "scripts"
CI = SCRIPTS / "ci"

#: Les modules du chemin de lecture B.0.
CHEMIN = {
    "check_unaddressed_nits.py": "point d'entree du sweep B.0",
    "check_run_state.py": "lecteur d'etat de run (CI)",
    "ci/gh_app_failover.py": "funnel d'appel",
    "ci/gh_etag.py": "transport conditionnel (ETag)",
}

#: Les formes de transport reconnues : (base, attribut).
TRANSPORTS = {
    ("subprocess", "run"),
    ("gh_app_failover", "call"),
    ("gh_etag", "conditional_get"),
}

#: L'expression de seau des points d'entree : la couche de lecture de l'App.
COUCHE_LECTURE = "gh_identity.read_env"


# --- 1. enumeration des sites de transport ---------------------------------

def _arbre(path: Path) -> ast.Module:
    return ast.parse(path.read_text(encoding="utf-8"), filename=str(path))


def _nom_appel(node: ast.Call) -> str | None:
    func = node.func
    if not isinstance(func, ast.Attribute):
        return None
    base = getattr(func.value, "id", None)
    if base is None:
        return None
    if (base, func.attr) not in TRANSPORTS:
        return None
    return f"{base}.{func.attr}"


def _env_du_site(node: ast.Call) -> str | None:
    for kw in node.keywords:
        if kw.arg == "env":
            return ast.unparse(kw.value)
    return None


def _noeud_env(node: ast.Call) -> ast.expr | None:
    for kw in node.keywords:
        if kw.arg == "env":
            return kw.value
    return None


def _sources_de_seau(fn: ast.AST) -> dict[str, str]:
    """Les affectations de seau de la fonction : `env = gh_identity.read_env()`."""
    sources: dict[str, str] = {}
    for node in ast.walk(fn):
        if isinstance(node, ast.Assign) and len(node.targets) == 1 \
                and isinstance(node.targets[0], ast.Name):
            sources.setdefault(node.targets[0].id, ast.unparse(node.value))
        elif isinstance(node, ast.AnnAssign) and isinstance(node.target, ast.Name) \
                and node.value is not None:
            sources.setdefault(node.target.id, ast.unparse(node.value))
    return sources


def _sur_le_seau_de_l_app(arbre: ast.Module) -> set[tuple[int, str, str]]:
    """Les sites dont le seau PROVIENT de la couche de lecture de l'App.

    Deux formes acceptees, parce que les deux sont idiomatiques :
    - `env=gh_identity.read_env` -- la fabrique passee en clair ;
    - `env=env` avec `env = gh_identity.read_env()` dans la fonction -- le
      seau est resolu une fois, puis propage aux deux transports.
    """
    sur_le_seau: set[tuple[int, str, str]] = set()
    for fn in ast.walk(arbre):
        if not isinstance(fn, (ast.FunctionDef, ast.AsyncFunctionDef)):
            continue
        sources = _sources_de_seau(fn)
        for node in ast.walk(fn):
            if not isinstance(node, ast.Call):
                continue
            transport = _nom_appel(node)
            if transport is None:
                continue
            env = _noeud_env(node)
            if env is None:
                continue
            if isinstance(env, ast.Name):
                origine = sources.get(env.id, "")
            else:
                origine = ast.unparse(env)
            if origine.startswith(COUCHE_LECTURE):
                sur_le_seau.add((node.lineno, fn.name, transport))
    return sur_le_seau


def _sites(arbre: ast.Module) -> list[tuple[int, str, str, str | None]]:
    """(ligne, fonction englobante, transport, env declare ou None).

    Un site = une ligne. `ast.walk` descend aussi dans les fonctions
    IMBRIQUEES : la deduplication par ligne evite de compter un site deux
    fois (une fois pour la fonction englobante, une fois pour la sienne).
    """
    vus: dict[int, tuple[int, str, str, str | None]] = {}
    for fn in ast.walk(arbre):
        if not isinstance(fn, (ast.FunctionDef, ast.AsyncFunctionDef)):
            continue
        for node in ast.walk(fn):
            if not isinstance(node, ast.Call):
                continue
            transport = _nom_appel(node)
            if transport is None:
                continue
            vus.setdefault(node.lineno, (node.lineno, fn.name, transport,
                                         _env_du_site(node)))
    return [vus[ligne] for ligne in sorted(vus)]


def _seaux_manquants(source: str) -> list[tuple[int, str, str]]:
    """Les sites de transport SANS seau declare -- le rouge du temoin.

    Prend un SOURCE (texte), pas un module charge : le temoin peut donc
    injecter une lecture hors couche et verifier que l'enumeration la voit.
    """
    arbre = ast.parse(source)
    return [(ligne, fonction, transport)
            for ligne, fonction, transport, env in _sites(arbre)
            if env is None]


# --- 2. contrat structurel -------------------------------------------------

def test_chaque_transport_du_chemin_declare_son_seau():
    """Aucun transport du chemin de lecture n'herite d'un seau implicite."""
    manquants = []
    for relatif in CHEMIN:
        for ligne, fonction, transport, env in _sites(_arbre(SCRIPTS / relatif)):
            if env is None:
                manquants.append(f"{relatif}:{ligne} ({fonction} -> {transport})")
    assert not manquants, (
        "transport(s) sans seau declare -- passer env=gh_identity.read_env "
        f"au point d'entree, ou propager le seau recu : {manquants}"
    )


def test_l_enumeration_voit_les_sites_attendus():
    """Controle POSITIF : sans lui, une enumeration vide passerait.

    Les comptes sont EXACTS, pas des planchers : un transport ajoute au
    chemin doit se voir ici autant que dans le test precedent.
    """
    comptes = {relatif: len(_sites(_arbre(SCRIPTS / relatif)))
               for relatif in CHEMIN}
    assert comptes == {
        "check_unaddressed_nits.py": 1,
        "check_run_state.py": 2,
        "ci/gh_app_failover.py": 2,
        "ci/gh_etag.py": 1,
    }, comptes


def test_les_points_entree_choisissent_la_couche_de_lecture():
    """Les deux points d'entree demandent le seau de l'App de la lane."""
    for relatif in ("check_unaddressed_nits.py", "check_run_state.py"):
        arbre = _arbre(SCRIPTS / relatif)
        sur_le_seau = _sur_le_seau_de_l_app(arbre)
        for ligne, fonction, transport, env in _sites(arbre):
            assert (ligne, fonction, transport) in sur_le_seau, (
                f"{relatif}:{ligne} ({fonction} -> {transport}) : "
                f"env={env!r}, attendu {COUCHE_LECTURE}()"
            )


def test_le_funnel_et_le_transport_recoivent_le_seau_de_l_appelant():
    """Le transport ne CHOISIT pas de seau : il propage celui qu'il reçoit."""
    for relatif, attendu in (("ci/gh_app_failover.py", "_env_du_transport(env)"),
                              ("ci/gh_etag.py", "env")):
        for ligne, fonction, transport, env in _sites(_arbre(SCRIPTS / relatif)):
            assert env == attendu, (
                f"{relatif}:{ligne} ({fonction} -> {transport}) : "
                f"env={env!r}, attendu {attendu!r}"
            )


def test_le_temoin_hors_couche_est_rouge():
    """Une lecture ajoutee hors couche est detectee par la meme enumeration.

    Controle negatif : sans ce temoin, une enumeration qui ne verrait rien
    passerait aussi bien le test structurel.
    """
    source = (SCRIPTS / "check_run_state.py").read_text(encoding="utf-8")
    assert _seaux_manquants(source) == [], "la source reelle doit etre propre"

    hors_couche = source + (
        "\n\ndef _lecture_hors_couche():\n"
        "    subprocess.run(['gh', 'api', 'user'])\n"
    )
    manquants = _seaux_manquants(hors_couche)
    assert len(manquants) == 1, manquants
    assert manquants[0][2] == "subprocess.run", manquants


def test_une_lecture_hors_couche_dans_le_funnel_est_rouge():
    """Meme temoin dans le funnel : le seau choisi ne peut pas contourner."""
    source = (CI / "gh_app_failover.py").read_text(encoding="utf-8")
    hors_couche = source + (
        "\n\ndef _lecture_hors_couche():\n"
        "    subprocess.run(['gh', 'api', 'user'], capture_output=True)\n"
    )
    manquants = _seaux_manquants(hors_couche)
    assert len(manquants) == 1, manquants


# --- 3. comportement : le seau arrive jusqu'au transport -------------------

def _charger(nom: str, chemin: Path):
    spec = importlib.util.spec_from_file_location(nom, chemin)
    module = importlib.util.module_from_spec(spec)
    sys.modules[nom] = module
    spec.loader.exec_module(module)
    return module


sys.path.insert(0, str(CI))
sys.path.insert(0, str(SCRIPTS))

gh_app_failover = _charger("gh_app_failover_b0", CI / "gh_app_failover.py")
gh_etag = _charger("gh_etag_b0", CI / "gh_etag.py")
gh_identity = _charger("gh_identity_b0", CI / "gh_identity.py")


def test_le_funnel_passe_le_seau_recu_au_transport(monkeypatch):
    """`call(env=...)` pose le seau sur le sous-processus `gh`."""
    vus: list[dict] = []

    def _run(argv, *args, **kwargs):
        vus.append({"argv": argv, "env": kwargs.get("env")})
        return subprocess.CompletedProcess(argv, 0, "{}", "")

    monkeypatch.setattr(subprocess, "run", _run)
    gh_app_failover.call(["pr", "list", "--json", "number"], timeout=30,
                          env=lambda: {"GH_TOKEN": "ghs_app"})
    assert vus, "aucun transport enregistre"
    assert all(v["env"] == {"GH_TOKEN": "ghs_app"} for v in vus), vus


def test_le_funnel_resout_la_fabrique_a_chaque_tentative(monkeypatch):
    """La fabrique est une FABRIQUE : elle est appelee a chaque tentative.

    C'est ce qui garde la bascule de quota visible : le failover ecrit
    `GH_TOKEN` dans l'environnement du processus, la fabrique le relit.
    """
    appels: list[int] = []

    def _fabrique():
        appels.append(1)
        return {"GH_TOKEN": "ghs_app"}

    vus: list[dict] = []

    def _run(argv, *args, **kwargs):
        vus.append({"env": kwargs.get("env")})
        return subprocess.CompletedProcess(argv, 0, "{}", "")

    monkeypatch.setattr(subprocess, "run", _run)
    gh_app_failover.call(["pr", "list", "--json", "number"], timeout=30,
                          env=_fabrique)
    assert len(appels) == len(vus) >= 1, (appels, vus)


def test_le_get_conditionnel_passe_le_seau_au_transport(monkeypatch):
    """`conditional_get(env=...)` pose le seau sur le `gh api -i`."""
    vus: list[dict] = []

    def _run(argv, *args, **kwargs):
        vus.append({"argv": argv, "env": kwargs.get("env")})
        return subprocess.CompletedProcess(
            argv, 0, "HTTP/1.1 200 OK\n\n{\"a\": 1}", "")

    monkeypatch.setattr(subprocess, "run", _run)
    corps, servi_304 = gh_etag.conditional_get(
        "repos/jsboige/CoursIA/issues/1", env={"GH_TOKEN": "ghs_app"})
    assert not servi_304
    assert corps == {"a": 1}
    assert vus, "aucun transport enregistre"
    assert all(v["env"] == {"GH_TOKEN": "ghs_app"} for v in vus), vus


def test_la_couche_de_lecture_pose_le_jeton_de_l_app(monkeypatch):
    """`read_env` rend l'environnement du processus avec le jeton App."""
    monkeypatch.setenv("GH_TOKEN", "compte_partage")
    monkeypatch.setattr(gh_identity, "lecture_token",
                        lambda *a, **k: "ghs_app")
    env = gh_identity.read_env()
    assert env["GH_TOKEN"] == "ghs_app"
    assert env is not os.environ
    assert os.environ["GH_TOKEN"] == "compte_partage", "l'ecriture est intacte"
