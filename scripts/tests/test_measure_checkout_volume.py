#!/usr/bin/env python3
"""L'organe de mesure du volume de checkout mesure ce qu'il annonce (#26383).

Ce que ce fichier garde
-----------------------
`scripts/ci/measure_checkout_volume.py` remplace deux tableaux qui etaient
rediges a la main sur l'issue #26383 : le tableau hote par hote (taille du
miroir, fraicheur, branchement) et le tableau avant/apres des octets recus par
job. Un organe de mesure qui ne mesure rien est pire que pas d'organe : il
produit un tableau qui a l'air verifie. Ce test rejoue donc la mesure sur un
depot synthetique dont le contenu est connu, et verifie les invariants
numeriques -- pas seulement que le script ne leve pas.

Les invariants verifies
-----------------------
- les blobs de HEAD sont comptes exactement (octet pour octet) ;
- le poids "avant" (historique complet) est superieur ou egal au poids "apres"
  (historique sans blobs), et le "delta" annonce vaut la difference des deux ;
- le regime "chemins d'outillage" est plus leger que le regime "blobs de HEAD"
  (c'est tout l'interet du levier) ;
- un blob au-dessus du seuil est signale, un blob en dessous ne l'est pas ;
- le mode miroir signale un miroir non branche (`insteadOf` absent) et un
  miroir branche -- les deux etats que le tableau hote doit distinguer.
"""

import os
import subprocess
import sys

import pytest

sys.path.insert(0, os.path.join(
    os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))),
    "scripts", "ci"))

import measure_checkout_volume  # noqa: E402
from measure_checkout_volume import (  # noqa: E402
    BIG_BLOB_DEFAULT_MIB,
    _git_env,
    measure_clone,
    measure_mirror,
    render_clone,
)

BIG_BYTES = 6 * 1024 * 1024

# Taille du blob de la fixture *minimale* : le temoin hors ligne porte sur la
# PRESENCE du blob dans le magasin local, pas sur sa taille. Un blob de 6 Mio
# fait dependre le temoin du debit du runner (ecriture du pack, lecture de
# l'inventaire) -- facteur qui n'a rien a voir avec le contrat verifie, et
# qui rend le verdict dependant du runner. Mesure du 03/12 : le meme temoin
# bloquait 120 s sur `myia-po-2023-linux-docker-2` (deux tentatives
# identiques de #29953), le poste etant l'inventaire local de l'organe.
MINI_BLOB_BYTES = 64 * 1024

# Delai maximal d'un appel git du test : un blocage devient un echec nomme au
# lieu de figer le job. Ce n'est pas une commodite : le slot CI qui execute
# ces tests exporte `GIT_HTTP_LOW_SPEED_LIMIT=1` /
# `GIT_HTTP_LOW_SPEED_TIME=300` (job "Scripts Tests (CPU)" de
# `.github/workflows/scripts-tests.yml`, env l.319-321 ; le superviseur des
# slots propage 1024/90 a tous ses conteneurs, l.288-289). Un transfert qui
# stalle tient alors des minutes sans jamais lever.
GIT_TIMEOUT_S = 120

# Variables GIT_* heritees qui peuvent fausser ou bloquer un appel git.
# - redirection de depot : `GIT_DIR`, `GIT_WORK_TREE`, `GIT_INDEX_FILE` et
#   voisines font porter les appels sur un AUTRE depot que celui du test ;
# - configuration injectee : `GIT_CONFIG_COUNT` (avec `GIT_CONFIG_KEY_*` /
#   `GIT_CONFIG_VALUE_*`) ajoute des clefs a la configuration ;
# - invite de credentials : `GIT_ASKPASS` peut lancer un programme qui attend
#   une saisie.
_GIT_ENV_DROP = (
    "GIT_DIR",
    "GIT_WORK_TREE",
    "GIT_INDEX_FILE",
    "GIT_OBJECT_DIRECTORY",
    "GIT_COMMON_DIR",
    "GIT_ALTERNATE_OBJECT_DIRECTORIES",
    "GIT_QUARANTINE_PATH",
    "GIT_NAMESPACE",
    "GIT_CONFIG_COUNT",
    "GIT_ASKPASS",
)


def _hermetic_git_env() -> dict[str, str]:
    """Environnement hermetique des appels git du test.

    Le test mesure un depot SYNTHETIQUE : rien de ce qu'il mesure ne doit
    dependre du poste qui l'execute.

    - **la configuration est neutralisee** (globale ET systeme pointent sur
      le device nul) : `core.autocrlf` decide si un fichier ecrit en mode
      texte est normalise en blob, donc si la mesure des octets vaut 6 ou 7 ;
      `commit.gpgsign` ferait signer le commit du depot synthetique (echec,
      ou attente d'une phrase de passe) ; `init.defaultBranch` decide le nom
      de la branche. La valeur de l'invariant ne doit dependre d'aucune de
      ces clefs.
      Mesure du 02/12 sur ce siege : la configuration globale
      (`core.autocrlf=false`) l'emportait sur celle du systeme (`true`), le
      fichier ecrit en mode texte laissait 7 octets sur le disque (CRLF), le
      blob en comptait 7, et l'invariant attendu (6) echouait d'un octet. Le
      meme depot valait 6 octets sur un poste dont la configuration globale
      est absente : le test ne verifiait rien d'hermetique, il verifiait la
      configuration du poste.
    - **la redirection de depot est retiree** (voir `_GIT_ENV_DROP`).
    - **`GIT_TERMINAL_PROMPT=0`** : une invite de credentials ne peut pas
      bloquer l'appel.
    - **`GIT_NO_LAZY_FETCH=1`** : le contrat hors-ligne, comme dans l'organe.
    """
    env = {k: v for k, v in os.environ.items() if k not in _GIT_ENV_DROP}
    env["GIT_CONFIG_GLOBAL"] = os.devnull
    env["GIT_CONFIG_SYSTEM"] = os.devnull
    env["GIT_CONFIG_NOSYSTEM"] = "1"
    env["GIT_TERMINAL_PROMPT"] = "0"
    env["GIT_NO_LAZY_FETCH"] = "1"
    return env


def _git_call(repo, *args, stdin=None):
    """Appel git hermetique : environnement fige, delai maximal.

    L'echec est rendu avec la sortie d'erreur de git : un test qui echoue
    doit nommer la cause, pas lever un `CalledProcessError` muet.
    """
    try:
        return subprocess.run(
            ["git", "-c", "safe.directory=*", "-C", str(repo), *args],
            check=False,
            capture_output=True,
            input=stdin,
            env=_hermetic_git_env(),
            timeout=GIT_TIMEOUT_S,
        )
    except subprocess.TimeoutExpired as exc:
        raise AssertionError(
            f"git {' '.join(args)} a depasse {GIT_TIMEOUT_S} s : l'appel etait bloque"
        ) from exc


def _git_error(proc, args) -> AssertionError:
    return AssertionError(
        f"git {' '.join(args)} a echoue ({proc.returncode}) : "
        f"{proc.stderr.decode('utf-8', 'replace').strip()}"
    )


def _run(repo, *args):
    proc = _git_call(repo, *args)
    if proc.returncode != 0:
        raise _git_error(proc, args)


def _run_output(repo, *args):
    proc = _git_call(repo, *args)
    if proc.returncode != 0:
        raise _git_error(proc, args)
    return proc.stdout.decode("utf-8", "replace").strip()


def _clone(source, cible, *args):
    """Clone hermetique (delai maximal compris) : un clone bloque figeait le job.

    Le clone est une **fabrique de fixture**, pas une mesure : il doit pouvoir
    materialiser ce qu'il checkout (le clone de travail de
    `test_working_clone_reports_its_refs_and_warns` ecrit les blobs sur le
    disque). `GIT_NO_LAZY_FETCH=1` y est donc retire -- le contrat hors-ligne
    porte par l'organe s'applique a ses LECTURES, pas a la fabrication du
    depot de depart. Le clone partiel (`--filter=blob:none`) reste partiel
    grace au FILTRE, pas grace au garde.
    """
    env = {k: v for k, v in _hermetic_git_env().items() if k != "GIT_NO_LAZY_FETCH"}
    try:
        proc = subprocess.run(
            ["git", "clone", *args, source.resolve().as_uri(), str(cible)],
            check=False,
            capture_output=True,
            env=env,
            timeout=GIT_TIMEOUT_S,
        )
    except subprocess.TimeoutExpired as exc:
        raise AssertionError(
            f"git clone {cible} a depasse {GIT_TIMEOUT_S} s : le clone etait bloque"
        ) from exc
    if proc.returncode != 0:
        raise AssertionError(
            f"git clone {cible} a echoue ({proc.returncode}) : "
            f"{proc.stderr.decode('utf-8', 'replace').strip()}"
        )
    return proc


def _make_repo(path, blob_bytes=BIG_BYTES):
    path.mkdir(parents=True, exist_ok=True)
    _run(path, "init", "-q", "-b", "main")
    # Ecriture en octets explicites : `write_text` traduit le `\n` en `\r\n`
    # sous Windows, donc le fichier laissait 7 octets sur le disque au lieu de
    # 6. Le contenu du depot synthetique doit etre une propriete du test, pas
    # du systeme qui l'execute.
    (path / "a.txt").write_bytes(b"a" * 100)
    (path / "scripts").mkdir()
    (path / "scripts" / "x.py").write_bytes(b"x = 1\n")
    # Contenu incompressible : des zeros se compresseraient en quelques
    # kilo-octets et l'octet disque mesure ne vaudrait plus l'octet transfere.
    (path / "big.bin").write_bytes(os.urandom(blob_bytes))
    _run(path, "add", "-A")
    _run(path, "-c", "user.email=t@t", "-c", "user.name=t",
         "-c", "commit.gpgsign=false", "commit", "-q", "-m", "init")
    return path


def test_measure_clone_sums_blobs_exactly(tmp_path):
    repo = _make_repo(tmp_path / "repo")
    report = measure_clone(repo, big_blob_mib=BIG_BLOB_DEFAULT_MIB)

    head = report["head_blobs"]
    assert head["files"] == 3
    assert head["bytes"] == 100 + len("x = 1\n") + BIG_BYTES

    by_dir = head["by_top_dir"]
    assert by_dir["(racine)"]["bytes"] == 100 + BIG_BYTES
    assert by_dir["scripts"]["bytes"] == len("x = 1\n")


def test_before_after_is_ordered_and_consistent(tmp_path):
    repo = _make_repo(tmp_path / "repo")
    ba = measure_clone(repo)["before_after"]

    assert ba["avant_octets_par_job"] >= ba["apres_blob_none_octets"] > 0
    assert ba["apres_blob_none_octets"] > ba["apres_outillage_octets"]
    assert ba["delta_blob_none_octets"] == ba["avant_octets_par_job"] - ba["apres_blob_none_octets"]
    assert ba["delta_outillage_octets"] == ba["avant_octets_par_job"] - ba["apres_outillage_octets"]
    # L'historique sans blobs ne peut pas peser plus que l'historique complet.
    assert ba["apres_outillage_octets"] < ba["avant_octets_par_job"]


def test_big_blob_detection_uses_the_threshold(tmp_path):
    repo = _make_repo(tmp_path / "repo")

    gros = measure_clone(repo, big_blob_mib=BIG_BLOB_DEFAULT_MIB)["big_blobs"]
    assert gros["count"] == 1
    assert gros["top"][0]["path"] == "big.bin"

    lenient = measure_clone(repo, big_blob_mib=100.0)["big_blobs"]
    assert lenient["count"] == 0


def _blob_is_missing(repo, path):
    """Le blob est-il absent du MAGASIN LOCAL ? (lecture sans fetch paresseux)

    #26383 -- la verification passe par l'**inventaire local**
    (`cat-file --batch-all-objects`), jamais par `cat-file --batch-check <sha>`.
    L'inventaire enumere le magasin et ne declenche aucun fetch ; la lecture
    d'un objet absent, elle, part le chercher sur le distant des que
    `GIT_NO_LAZY_FETCH=1` est ignoree (tout git < 2.45, dont le runner CI).
    Mesure du 02/12 : l'ancienne verification MATERIALISAIT l'objet qu'elle
    cherchait a prouver absent -- elle ne verifiait plus rien, et elle
    transformait un depot partiel en depot complet pour la mesure qui suit.
    """
    sha = _run_output(repo, "rev-parse", f"HEAD:{path}")
    inventaire = _run_output(
        repo, "cat-file", "--batch-all-objects", "--batch-check=%(objectname)")
    return sha not in inventaire.split()


def _is_partial_clone(repo, path):
    """Le depot est-il reellement un clone partiel (`blob:none`) ?

    Deux marqueurs, tous deux necessaires : le depot declare le filtre
    (`remote.origin.promisor` / `extensions.partialclone`) et le blob teste
    est reellement absent du magasin local. Un serveur qui refuse le filtre
    produit un clone **complet** : la declaration y est absente, et le test
    doit alors sauter au lieu de tester autre chose.
    """
    config = _run_output(repo, "config", "--list")
    declare = "promisor" in config or "partialclone" in config
    return declare and _blob_is_missing(repo, path)


def test_partial_clone_is_flagged_and_stays_offline(tmp_path):
    """Un clone partiel ne doit ni sortir en reseau, ni rester bloque.

    Dans un clone partiel (`--filter=blob:none`), une lecture d'objets peut
    declencher un fetch paresseux des objets manquants : l'organe a alors
    rompu son contrat « hors-ligne » et pouvait se figer (mesure le 28/11 sur
    ce siege : 5 h 40 sans sortie). Le test rejoue la mesure sur un vrai
    clone partiel et verifie qu'elle aboutit, qu'elle signale l'etat du
    clone, et surtout qu'**aucun objet manquant n'a ete telecharge**.

    Le support du filtre par le serveur local depend de la version de git
    (mesure : vert en git 2.47.3 sur le siege de l'auteur, rouge en git
    2.43.0 sur le runner CI). Quand le clone produit n'est pas reellement
    partiel, le test **saute** en le disant : il ne peut pas verifier ce
    qu'il pretendre verifier.
    """
    source = _make_repo(tmp_path / "source")
    # Le serveur local doit accepter le filtre, sinon le clone n'est pas partiel
    # ("filtering not recognized by server, ignoring") et le test ne testerait rien.
    _run(source, "config", "uploadpack.allowfilter", "true")
    partiel = tmp_path / "partiel"
    _clone(source, partiel, "--filter=blob:none", "--no-checkout")

    # Preconditions : le depot declare bien le filtre, et le blob n'est pas
    # dans le magasin local. Si l'une des deux tombe, l'hypothese du test
    # n'est pas remplie : on saute plutot que d'echouer sur une cause
    # d'environnement (git du runner, support du filtre par le serveur).
    if not _is_partial_clone(partiel, "big.bin"):
        pytest.skip(
            "le clone local n'est pas reellement partiel (filtre non supporte "
            "par ce git / ce serveur) : le contrat hors-ligne ne peut pas etre "
            "exerce ici"
        )

    report = measure_clone(partiel, big_blob_mib=BIG_BLOB_DEFAULT_MIB)

    assert report["clone_partiel"] is True
    assert report["filtre_partiel"] == "blob:none"
    assert report["avertissements"], "un clone partiel doit porter un avertissement"
    assert "historique complet" in report["avertissements"][0]
    # La mesure aboutit : les objets presents localement sont comptes.
    assert report["history"]["total_bytes"] > 0
    # Et surtout : l'organe n'a rien telecharge.
    assert _blob_is_missing(partiel, "big.bin"), "l'organe a declenche un fetch paresseux"


def test_partial_clone_publishes_no_measured_after(tmp_path):
    """En mode partiel, le « apres » est **non mesurable**, pas « -0,0 % ».

    Sur un clone partiel, « avant » ne couvre que les objets presents sur ce
    disque : le comparer a un « apres » construit sur le magasin distant
    mettrait deux bases de mesure en regard, et le delta afficherait « le
    filtre ne coute rien » — ce qui est faux, un job `filter: blob:none`
    telecharge bel et bien les blobs de HEAD. L'organe doit donc refuser de
    publier les lignes « apres ».

    Ce test ne depend pas du support du filtre par git : il force le marqueur
    de partialite sur un depot ordinaire.
    """
    repo = _make_repo(tmp_path / "repo")
    _run(repo, "config", "extensions.partialclone", "origin")
    _run(repo, "config", "remote.origin.promisor", "true")
    _run(repo, "config", "remote.origin.partialclonefilter", "blob:none")

    report = measure_clone(repo, big_blob_mib=BIG_BLOB_DEFAULT_MIB)
    ba = report["before_after"]

    assert report["partialite"] == "partiel"
    assert report["clone_partiel"] is True
    assert ba["mesurable"] is False
    for champ in ("apres_blob_none_octets", "apres_outillage_octets",
                  "delta_blob_none_octets", "delta_outillage_octets"):
        assert ba[champ] is None, f"{champ} ne doit pas etre publie en mode partiel"

    rendu = render_clone(report)
    assert "non mesurable" in rendu
    assert "-0,0 %" not in rendu


def test_missing_head_blobs_publishes_no_head_figures(tmp_path, monkeypatch):
    """Des blobs de HEAD absents du magasin local : les chiffres de HEAD sont vides
    **par construction**, pas mesures.

    « Poids de HEAD par repertoire » et « blobs volumineux » se lisent sur
    les blobs de HEAD. Si ces blobs sont absents du magasin local, la liste
    est vide non parce que HEAD est leger, mais parce que la mesure n'a rien
    pu lire : l'afficher comme « 0 o » ferait croire a un HEAD vide.
    """
    repo = _make_repo(tmp_path / "repo")
    monkeypatch.setattr(measure_checkout_volume, "head_blobs", lambda _repo: [])

    report = measure_clone(repo, big_blob_mib=BIG_BLOB_DEFAULT_MIB)
    ba = report["before_after"]

    assert ba["head_mesurable"] is False
    assert ba["part_reelle_blobs_octets"] is None
    assert ba["outillage_octets"] is None

    rendu = render_clone(report)
    assert "non mesurable" in rendu
    assert "0 repertoires" not in rendu


def test_config_timeout_does_not_erase_the_partiality_marker(tmp_path, monkeypatch):
    """Un timeout n'est pas une absence : le marqueur de partialite doit survivre.

    Si la lecture de la configuration expire, l'organe ne sait plus si le
    depot est un clone partiel. Le confondre avec « pas partiel » ferait
    presenter la masse d'un magasin local partiel comme un historique
    complet, sur le chemin precisement interdit par cette PR. L'etat
    incertain se dit « indetermine », et aucun chiffre « apres » n'est publie.
    """
    repo = _make_repo(tmp_path / "repo")

    def _timeout(repo, key):
        raise RuntimeError(f"git config --get {key} a depasse 120 s")

    monkeypatch.setattr(measure_checkout_volume, "_config_get", _timeout)

    report = measure_clone(repo, big_blob_mib=BIG_BLOB_DEFAULT_MIB)

    assert report["partialite"] == "indetermine"
    assert report["clone_partiel"] is None
    assert any("partialite indeterminee" in avert for avert in report["avertissements"])
    assert report["before_after"]["mesurable"] is False
    assert report["before_after"]["apres_blob_none_octets"] is None


def test_working_clone_reports_its_refs_and_warns(tmp_path):
    """Un clone de travail n'est pas un job : la masse mesuree n'est pas celle d'un job.

    Le clone de travail suit N branches distantes : sa masse de magasin n'est
    pas le volume telecharge par un job qui ne clone qu'une branche. L'organe
    doit donc compter les refs et le dire, plutot que de laisser le lecteur
    lire un chiffre qui n'a pas le sens qu'il lui prête.
    """
    source = _make_repo(tmp_path / "source")
    _run(source, "config", "uploadpack.allowfilter", "true")
    travail = tmp_path / "travail"
    _clone(source, travail, "--filter=blob:none")

    report = measure_clone(travail)
    assert report["refs"]["total"] >= 1
    assert report["refs"]["distantes"] >= 1
    assert any("magasin multi-branches" in avert for avert in report["avertissements"])

    # Un depot sans remote suivi ne porte pas cet avertissement.
    nu = _make_repo(tmp_path / "nu")
    rapport_nu = measure_clone(nu)
    assert rapport_nu["refs"]["distantes"] == 0
    assert not any("magasin multi-branches" in avert for avert in rapport_nu["avertissements"])


def test_git_calls_forbid_the_lazy_fetch(tmp_path):
    """Le contrat « hors-ligne » est porte par l'environnement des appels git.

    #26383 -- cet environnement est aussi un contrat de REDIRECTION :
    `GIT_DIR`, `GIT_WORK_TREE`, `GIT_INDEX_FILE` et voisines feraient porter
    la mesure sur un AUTRE depot que celui demande.
    """
    repo = _make_repo(tmp_path / "repo")
    env = _git_env()
    assert env["GIT_NO_LAZY_FETCH"] == "1"
    assert env["GIT_TERMINAL_PROMPT"] == "0"
    for var in ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE",
                "GIT_OBJECT_DIRECTORY", "GIT_COMMON_DIR",
                "GIT_ALTERNATE_OBJECT_DIRECTORIES", "GIT_ASKPASS"):
        assert var not in env, f"{var} heritee peut rediriger ou bloquer l'appel"
    assert measure_clone(repo)["head"] == _run_output(repo, "rev-parse", "HEAD")


def test_mirror_mode_reports_wiring_state(tmp_path):
    repo = _make_repo(tmp_path / "repo")
    mirror = tmp_path / "mirror.git"
    _clone(repo, mirror, "--mirror")

    config_sans = tmp_path / "gitconfig.sans"
    config_sans.write_text("[http]\n\tlowSpeedLimit = 1024\n", encoding="utf-8")

    report = measure_mirror(mirror, config_sans)
    assert report["wired_instead_of"] is False
    assert report["wiring_evidence"] == []
    assert report["pack_bytes"] > 0
    assert report["refs"] >= 1
    assert report["alternates"] is None

    config_avec = tmp_path / "gitconfig.avec"
    config_avec.write_text(
        '[url "/home/u/mirror.git"]\n\tinsteadOf = https://github.com/jsboige/CoursIA.git\n',
        encoding="utf-8",
    )
    branche = measure_mirror(mirror, config_avec)
    assert branche["wired_instead_of"] is True
    assert any("insteadOf" in item for item in branche["wiring_evidence"])


# --- #26383 -- hermeticite des appels git du test --------------------------
#
# Le test mesure un depot SYNTHETIQUE. Trois etats exterieurs peuvent le
# fausser ou le figer, et les trois ont ete mesures.


def test_the_git_calls_of_the_test_are_hermetic():
    """L'environnement des appels git du test est fige.

    Trois fuites, chacune fermee explicitement :

    - **la configuration** (globale ET systeme) : `core.autocrlf` decide si
      un fichier ecrit en mode texte est normalise en blob -- la mesure des
      octets changeait avec la configuration du poste ; `commit.gpgsign`
      ferait signer le commit du depot synthetique (echec, ou attente d'une
      phrase de passe) ; `init.defaultBranch` decide le nom de la branche.
    - **la redirection de depot** (`GIT_DIR`, `GIT_WORK_TREE`,
      `GIT_INDEX_FILE` et voisines) : heritee, elle ferait porter les appels
      sur un autre depot que celui du test.
    - **le delai maximal** : absent, un appel qui stalle figeait le job au
      lieu d'echouer -- le slot CI qui execute ces tests exporte
      `GIT_HTTP_LOW_SPEED_LIMIT=1` / `GIT_HTTP_LOW_SPEED_TIME=300`, si bien
      qu'un transfert arrete tient des minutes.
    """
    env = _hermetic_git_env()
    assert env["GIT_CONFIG_GLOBAL"] == os.devnull
    assert env["GIT_CONFIG_SYSTEM"] == os.devnull
    assert env["GIT_CONFIG_NOSYSTEM"] == "1"
    assert env["GIT_TERMINAL_PROMPT"] == "0"
    assert env["GIT_NO_LAZY_FETCH"] == "1"
    for var in ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE",
                "GIT_OBJECT_DIRECTORY", "GIT_COMMON_DIR",
                "GIT_ALTERNATE_OBJECT_DIRECTORIES", "GIT_CONFIG_COUNT",
                "GIT_ASKPASS"):
        assert var not in env, f"{var} heritee peut rediriger ou bloquer l'appel"


def test_the_measured_size_does_not_depend_on_the_ambient_config(tmp_path, monkeypatch):
    """Le nombre d'octets mesure est une propriete du depot synthetique.

    TEMOIN NEGATIF : sur le main pre-#26383, les appels git du test heritaient
    l'environnement du poste, et la fixture etait ecrite en mode texte. Sur ce
    siege, la configuration globale (`core.autocrlf=false`) l'emportait sur
    celle du systeme (`true`) : le fichier laissait 7 octets sur le disque
    (CRLF), le blob en comptait 7, et l'invariant attendu (6) echouait d'un
    octet. Le meme depot valait 6 octets sur un poste dont la configuration
    globale est absente : le test ne verifiait rien d'hermetique, il
    verifiait la configuration du poste.

    Ici, une configuration globale qui impose `core.autocrlf=false` et une
    qui l'impose a `true` laissent la MEME mesure.
    """
    for valeur in ("false", "true"):
        cfg = tmp_path / f"gitconfig.{valeur}"
        cfg.write_text(f"[core]\n\tautocrlf = {valeur}\n", encoding="utf-8")
        monkeypatch.setenv("GIT_CONFIG_GLOBAL", str(cfg))
        monkeypatch.setenv("GIT_CONFIG_SYSTEM", str(cfg))
        repo = _make_repo(tmp_path / f"repo.{valeur}")
        assert (repo / "scripts" / "x.py").read_bytes() == b"x = 1\n", (
            "la fixture doit etre ecrite en octets explicites : `write_text` "
            "traduit le `\\n` en `\\r\\n` sous Windows"
        )
        report = measure_clone(repo, big_blob_mib=BIG_BLOB_DEFAULT_MIB)
        assert report["head_blobs"]["bytes"] == 100 + len(b"x = 1\n") + BIG_BYTES, (
            f"la mesure depend de la configuration du poste (autocrlf={valeur})"
        )


def test_the_measurement_stays_offline_even_without_the_lazy_fetch_guard(tmp_path, monkeypatch):
    """Le contrat hors-ligne ne doit pas reposer sur la version de git.

    `GIT_NO_LAZY_FETCH=1` n'est respecte qu'a partir de git 2.45 ; le runner
    CI tourne git 2.43, ou la variable est IGNOREE. Mesure du 02/12 sur ce
    siege (git 2.48, garde neutralise pour simuler le git ancien) : la
    lecture d'un objet absent partait chercher l'objet sur le distant, le
    blob distant se retrouvait DANS le magasin local apres la mesure, et le
    contrat hors-ligne de l'organe etait rompu en silence -- la mesure
    annoncait un HEAD que le disque local ne portait pas.

    Ce test neutralise donc le garde et verifie que la mesure reste
    hors-ligne : le blob distant n'est toujours pas dans le magasin local
    apres la mesure.

    #29904 -- la neutralisation ne doit porter que sur le garde.
    Mesure du 02/12 sur les journaux de CI : ce test bloquait 120 s sur le
    runner `myia-po-2027-linux-docker-1` (job 143467056433) et passait sur
    `myia-ai-01-linux-main-1`, a git identique (2.43.0). La cause exacte du
    blocage n'est pas etablie ; ce qui l'est, c'est que le test neutralisait
    l'hermetisme ENTIER de l'organe (l'environnement brut remplacait
    `_git_env`) : la mesure heritait alors de la configuration globale, des
    variables de redirection de depot et des invites de credentials du
    runner, et son verdict dependait de la machine qui l'executait. La
    neutralisation porte donc desormais sur le SEUL garde, et un
    environnement ambient HOSTILE est plante pour que la mesure ne puisse
    pas y lire : sans cette garantie, le test reste une mesure du runner.

    Mesure du 03/12 : le meme temoin bloquait 120 s sur le runner
    `myia-po-2023-linux-docker-2` -- deux tentatives identiques de #29953,
    donc **pas un aleas**. Le mecanisme du blocage est nomme : le job
    "Scripts Tests (CPU)" exporte `GIT_HTTP_LOW_SPEED_LIMIT=1` /
    `GIT_HTTP_LOW_SPEED_TIME=300` (`.github/workflows/scripts-tests.yml`
    l.324-325) -- un transfert qui stalle est alors tolere 300 s -- et le
    delai maximal de l'organe (`GIT_TIMEOUT_S` = 120 s) fire AVANT lui. Un
    blocage de 120 s n'est donc pas une lecture locale lente : c'est un
    appel git parti sur le reseau. Deux facteurs sont donc retires du
    temoin : la **taille** de la fixture (desormais miniature -- le contrat
    porte sur la presence du blob, pas sur sa taille) et la **configuration
    de l'hote** (desormais neutralisee -- c'est elle qui peut reecrire une
    URL de depot vers le reseau, via `insteadOf`).
    """
    source = _make_repo(tmp_path / "source", blob_bytes=MINI_BLOB_BYTES)
    _run(source, "config", "uploadpack.allowfilter", "true")
    partiel = tmp_path / "partiel"
    _clone(source, partiel, "--filter=blob:none", "--no-checkout")

    # Environnement AMBIANT hostile, plante AVANT la construction de
    # l'environnement de la mesure : c'est lui que la mesure ne doit pas lire.
    # - une configuration globale ILLISIBLE (ligne invalide) : git echoue net
    #   sur tout appel qui la lit ;
    # - une redirection de depot vers le magasin d'objets du depot source :
    #   l'inventaire y compterait les blobs distants.
    cfg_hostile = tmp_path / "gitconfig.hostile"
    cfg_hostile.write_text(
        "[core]\n\tautocrlf = true\nligne invalide\n", encoding="utf-8"
    )
    monkeypatch.setenv("GIT_CONFIG_GLOBAL", str(cfg_hostile))
    monkeypatch.setenv(
        "GIT_ALTERNATE_OBJECT_DIRECTORIES", str(source / ".git" / "objects")
    )

    # Simulation d'un git < 2.45 : le SEUL garde d'environnement est inerte.
    # L'hermetisme de l'organe (configuration globale neutralisee, variables
    # de redirection retirees, pas d'invite de credentials) est conserve.
    env_hermetique = measure_checkout_volume._git_env()
    env_sans_garde = {k: v for k, v in env_hermetique.items() if k != "GIT_NO_LAZY_FETCH"}
    monkeypatch.setattr(
        measure_checkout_volume, "_git_env", lambda hermetique=True: env_sans_garde
    )

    # Un blocage doit echouer VITE : la jambe CI execute 28 045 tests dans un
    # budget de 44 min ; une lecture bloquee ne doit pas en consommer deux.
    monkeypatch.setattr(measure_checkout_volume, "GIT_TIMEOUT_S", 30)

    assert _blob_is_missing(partiel, "big.bin"), (
        "le blob distant doit etre absent du magasin local avant la mesure"
    )
    report = measure_clone(partiel, big_blob_mib=BIG_BLOB_DEFAULT_MIB)
    assert report["clone_partiel"] is True
    assert report["filtre_partiel"] == "blob:none"
    assert "blob" not in report["history"]["by_type"], (
        "la mesure a lu le magasin d'objets AMBIANT : l'inventaire depend de "
        "l'environnement du runner, pas du depot mesure"
    )
    assert _blob_is_missing(partiel, "big.bin"), (
        "la mesure a declenche un fetch paresseux : le contrat hors-ligne "
        "repose encore sur la version de git"
    )


# --- Delai maximal d'un appel git : configurable (degradation mesuree) -------
#
# Mesure fondatrice (14/12, ce siege) : sur le clone principal (64,5 M objets),
# l'inventaire local (`cat-file --batch-all-objects`) depasse le plafond fixe
# de 120 s ; l'organe echouait donc au lieu de mesurer, et son defaut n'etait
# pas parametrable. Le plafond reste un garde-fou (28/11 : 5 h 40 sans sortie
# sur ce siege) : ce qui change, c'est qu'il soit reglable -- et qu'une valeur
# invalide n'arme jamais un delai nul ou negatif.


def test_le_delai_par_defaut_ne_bouge_pas(monkeypatch):
    """Le contrat anti-blocage du 28/11 reste le defaut de l'organe."""
    monkeypatch.delenv(measure_checkout_volume.GIT_TIMEOUT_ENV, raising=False)
    assert measure_checkout_volume.GIT_TIMEOUT_S_DEFAULT == 120
    assert measure_checkout_volume._timeout_depuis_environnement() == 120


def test_le_delai_se_lit_dans_l_environnement(monkeypatch):
    monkeypatch.setenv(measure_checkout_volume.GIT_TIMEOUT_ENV, "900")
    assert measure_checkout_volume._timeout_depuis_environnement() == 900


def test_un_delai_illisible_ou_non_positif_retombe_sur_le_defaut(monkeypatch):
    for brute in ("", "   ", "abc", "0", "-5"):
        monkeypatch.setenv(measure_checkout_volume.GIT_TIMEOUT_ENV, brute)
        assert measure_checkout_volume._timeout_depuis_environnement() == 120


def test_le_delai_configure_atteint_l_appel_git(tmp_path, monkeypatch):
    """Le delai configure est celui qui borne l'appel git : pas un decor."""
    repo = _make_repo(tmp_path / "repo", blob_bytes=1024)
    captures = []
    vrai_run = subprocess.run

    def _run_capture(cmd, **kwargs):
        captures.append(kwargs.get("timeout"))
        return vrai_run(cmd, **kwargs)

    monkeypatch.setattr(measure_checkout_volume.subprocess, "run", _run_capture)
    monkeypatch.setattr(measure_checkout_volume, "GIT_TIMEOUT_S", 77)
    measure_checkout_volume._git(repo, "rev-parse", "HEAD")
    assert captures == [77]


def test_l_option_de_ligne_de_commande_ecrase_le_delai(tmp_path, monkeypatch):
    """L'option passe devant l'environnement, et l'appel git la respecte."""
    repo = _make_repo(tmp_path / "repo", blob_bytes=1024)
    monkeypatch.setenv(measure_checkout_volume.GIT_TIMEOUT_ENV, "900")
    monkeypatch.setattr(measure_checkout_volume, "GIT_TIMEOUT_S", 120)
    captures = []
    vrai_run = subprocess.run

    def _run_capture(cmd, **kwargs):
        captures.append(kwargs.get("timeout"))
        return vrai_run(cmd, **kwargs)

    monkeypatch.setattr(measure_checkout_volume.subprocess, "run", _run_capture)
    code = measure_checkout_volume.main(
        ["--path", str(repo), "--git-timeout-s", "42", "--json"])
    assert code == 0
    assert captures, "l'organe n'a appelle git sur aucun objet"
    assert all(valeur == 42 for valeur in captures)


def test_un_delai_non_positif_est_refuse():
    """On ne desarme pas le garde-fou : l'organe refuse et l'explique."""
    assert measure_checkout_volume.main(["--git-timeout-s", "0"]) == 1
