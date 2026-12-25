#!/usr/bin/env python3
"""Garde anti-corruption silencieuse du registre `--update` (#8508).

Avant c.909 : `python check_twin_parity.py --update` (sans selecteur)
reecrivait le `last_audit` de TOUTES les paires du registre (88 paires
au moment de la PR). Un agent qui suivait la remediation affichee par
la CI twin-parity pour rebaseliner UNE paire marquait « audite
aujourd'hui » TOUTES les paires en derive -- y compris celles qui
derivaient pour une raison qui meritait un examen.

Depuis c.909 : `--update` exige un selecteur explicite (`--family`,
`--pair`, ou opt-in `--yes-all-pairs`). Sans selecteur : argparse
refuse avec un message qui reference l'issue #8508 et les lecons
L963/L974. `--pair <name>` rebaseline une seule paire nommee.

Ces tests couvrent :
    1. `--update` seul -> argparse.error (exit != 0)
    2. `--update --pair <existing>` -> succes sur 1 paire
    3. `--update --pair <unknown>` -> erreur explicite (exit 1)
    4. `--update --pair X --family Y` -> argparse.error (mutuellement exclusifs)
    5. Le registre de reference reste byte-identique apres chaque test
       (chaque test restore via backup).
    6. `--update --pair X` sans `--by` non vide -> argparse.error, rien
       n'est ecrit (#32391)

Depuis #8542 (Option C) le registre est le **repertoire** `twin_pairs.d/`
(un fichier par paire + `_schema.yaml` documentaire). La fixture sauvegarde
donc le repertoire, et l'agregation passe par `load_registry` -- le meme
chargeur que la production, pour que le test ne reimplemente pas la lecture.

Note de conception -- **pas de `pytest.skip` sur registre absent**. #8586 a
repointe la production vers `twin_pairs.d/` en laissant ce module sur
l'ancien `twin_pairs.yaml` : les 4 gardes sont passees en SKIP silencieux et
la suite est restee verte pendant que la garde anti-corruption #8508 ne
gardait plus rien. Un test qui skippe ne signale rien. D'ou `pytest.fail`.

Run:
    pytest scripts/notebook_tools/tests/test_check_twin_parity_update_guard.py
"""
from __future__ import annotations

import importlib.util
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

# Make the script importable from the tests dir.
SCRIPT_DIR = (
    Path(__file__).resolve().parent.parent  # scripts/notebook_tools/tests/../
)
SCRIPT = SCRIPT_DIR / "check_twin_parity.py"
REGISTRY_DIR = SCRIPT_DIR / "twin_pairs.d"

REPO_ROOT = SCRIPT_DIR.parents[1]  # scripts/notebook_tools -> scripts -> repo


def _load_module():
    spec = importlib.util.spec_from_file_location("check_twin_parity", SCRIPT)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


ctp = _load_module()


# Borne la copie du registre (sentinelle main-red #27163, 3 rouges consecutifs
# meme signature #16288). La fixture d'origine copiarait le registre COMPLET --
# 264 paires + 4224 audits file-per-audit (4489 fichiers) -- et `load_registry`
# les charge tous en memoire. `test_..._succeeds_on_existing_pair` fait deux
# `load_registry` + un sous-processus qui en fait un troisierme : sous xdist
# `-n 4` sur un cgroup 4 Gio, ce pic (~0.57 Gio mesure) OOM le worker a 99 % et
# bloque TOUS les merges de la flotte. La croissance du registre (17 fichiers
# entre le dernier vert cdf792ad et le 1er rouge 7280568f/#26896) a franchi le
# seuil. Le test n'a besoin que de la cible + quelques soeurs pour son invariant
# "seule la cible changee, les autres byte-identiques" : une borne fixe rend le
# pic constant, independant de la croissance du registre.
_BOUNDED_PAIRS = 8


def _bounded_registry_copy(src: Path, dst: Path, max_pairs: int) -> None:
    """Copie `_schema.yaml` + jusqu'a `max_pairs` paires (fiche `<slug>.yaml`
    + son dossier d'audits file-per-audit).

    Deterministe : premieres paires par tri du chemin relatif. La cible du test
    est `all_pairs[0]` (le nom "Search-1 StateSpace" n'est plus dans le
    registre) = premiere paire par chemin = toujours presente dans la borne.

    Disposition (#31742) : les fiches vivent en arborescence miroir
    (`<famille>/<paire>/<slug>.yaml`) comme en plat. `discover_fiches` les
    recense quelle que soit la profondeur ; chaque fiche est copiee en
    preservant son chemin relatif ainsi que son dossier d'audits adjacent
    (`audit_dirs_for`), pour que `load_registry` et `--update --pair` sur la
    copie voient la meme arborescence que le registre source.
    """
    from twin_pairs_layout import discover_fiches, audit_dirs_for

    dst.mkdir(parents=True)
    schema = src / "_schema.yaml"
    if schema.is_file():
        shutil.copy2(schema, dst / "_schema.yaml")
    fiches = sorted(discover_fiches(src), key=lambda p: p.relative_to(src).as_posix())
    for fiche in fiches[:max_pairs]:
        target = dst / fiche.relative_to(src)
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(fiche, target)
        for audit_dir in audit_dirs_for(src, fiche.stem):
            if not audit_dir.is_dir():
                continue
            target_audit = dst / audit_dir.relative_to(src)
            if target_audit.is_dir():
                continue
            target_audit.parent.mkdir(parents=True, exist_ok=True)
            shutil.copytree(audit_dir, target_audit)


@pytest.fixture
def registry_copy(tmp_path):
    """Copie PRIVEE du registre, passee au script via `--registry`.

    Cette fixture sauvegardait puis restaurait le repertoire partage
    `twin_pairs.d/` : `copytree` -> `rmtree(REGISTRY_DIR)` -> `move`. Le
    rollback etait correct en execution sequentielle et invisible ; sous
    `-n 4` (#14598), la fenetre pendant laquelle le registre n'existe pas
    casse tout module concurrent qui le lit -- `test_twin_registry_integrity.py`
    rougit en `FileNotFoundError`. `--dist loadscope` n'y peut rien : il
    epingle un module a un worker, et la collision est ENTRE modules.

    Le test n'a jamais eu besoin de toucher le registre partage :
    `check_twin_parity.py` accepte `--registry <dir>`, et son chemin d'ecriture
    `--update` en derive tout (`_pair_file`, `_write_audit_file`). On travaille
    donc sur une copie sous `tmp_path` : isolee par worker, jetee par pytest,
    et le registre du depot reste intact meme si `--update` deraille.

    Echoue -- ne skippe pas -- si le registre est introuvable : c'est
    exactement la panne #8586 que ces gardes doivent attraper.
    """
    if not REGISTRY_DIR.is_dir():
        pytest.fail(
            f"registre introuvable : {REGISTRY_DIR}. "
            "Si le registre a demenage, ce module doit suivre : un skip ici "
            "rendrait la suite verte sans rien garder (regression #8586)."
        )
    copy = tmp_path / REGISTRY_DIR.name
    _bounded_registry_copy(REGISTRY_DIR, copy, _BOUNDED_PAIRS)
    return copy


def _run_update(registry: Path, *extra_args: str) -> subprocess.CompletedProcess:
    """Execute le script en sous-processus (subprocess.run) pour capturer
    l'exit code reel et le stderr -- c'est l'integration-test de la garde
    argparse, pas un mock.

    `--registry` pointe la copie privee du test (cf `registry_copy`) : le
    registre partage du depot n'est ni lu ni ecrit par ce module. `cwd=REPO_ROOT`
    laisse `--repo-root` se detecter via `git rev-parse --show-toplevel`, pour
    que les SHAs compares restent ceux des vrais notebooks du depot.
    """
    return subprocess.run(
        [sys.executable, str(SCRIPT), "--update", "--registry", str(registry),
         *extra_args],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        cwd=str(REPO_ROOT),
    )


def test_update_without_selector_refuses(registry_copy):
    """`--update` seul DOIT etre refuse par argparse (cf #8508).

    Avant c.909 : exit 0, registre re-ecrit silencieusement (corruption).
    Apres c.909 : exit != 0, stderr contient une mention de l'issue #8508
    ou des lecons L963/L974.
    """
    result = _run_update(registry_copy)
    assert result.returncode != 0, (
        f"--update sans selecteur aurait du etre refuse (exit != 0). "
        f"stdout={result.stdout!r} stderr={result.stderr!r}"
    )
    # Le message argparse doit pointer vers la garde pour que l'agent
    # comprenne pourquoi sa commande est refusee (issue + lecons).
    combined = (result.stdout + result.stderr).lower()
    assert any(
        needle in combined
        for needle in ("#8508", "l963", "l974", "selecteur explicite")
    ), f"Message de garde absent. stderr={result.stderr!r} stdout={result.stdout!r}"


def test_update_with_pair_selector_succeeds_on_existing_pair(registry_copy):
    """`--update --pair <existing>` rebaseline exactement 1 paire.

    Verifie qu'apres l'operation, **seule la cible** est affectee :
    ses SHAs `last_audit` correspondent aux blobs git courants, et
    les autres paires sont **byte-identiques** a la sauvegarde pre-test.

    Note : l'invariant teste ici est « les SHAs de la cible sont les
    blobs courants, les autres paires n'ont pas ete modifiees ». La
    fraicheur de `date`/`by` (rafraichis depuis #8570, ils ne peuvent
    plus heriter de l'audit precedent) est couverte separement par
    `test_check_twin_parity_surgical.py::test_update_pair_stamps_fresh_provenance`.
    """
    import subprocess as _sp

    all_pairs_before = ctp.load_registry(registry_copy)
    assert isinstance(all_pairs_before, list) and all_pairs_before, "registre vide"
    # Choisir une cible connue (Search-1 StateSpace existe dans le registre actuel).
    target_entry = next(
        (p for p in all_pairs_before if p.get("name") == "Search-1 StateSpace"),
        all_pairs_before[0],
    )
    target_name = target_entry["name"]
    target_py_path = target_entry["python"]
    target_cs_path = target_entry["csharp"]

    # SHAs courants pour comparaison (HEAD working tree).
    def _cur_sha(rel_path: str) -> str | None:
        r = _sp.run(
            ["git", "-c", "core.quotePath=false", "ls-tree", "HEAD", "--", rel_path],
            capture_output=True, text=True, cwd=str(REPO_ROOT),
        )
        if r.returncode != 0 or not r.stdout.strip():
            return None
        parts = r.stdout.split()
        return parts[2] if len(parts) >= 3 else None

    expected_py_sha = _cur_sha(target_py_path)
    expected_cs_sha = _cur_sha(target_cs_path)

    # Rendre la cible DETERMINISTEMENT stale avant --update.
    #
    # Avant ce garde-fou, le test dependait de l'etat reel de la paire hardcoded
    # "Search-1 StateSpace" : il supposait que son `last_audit.date` etait en
    # retard sur aujourd'hui (afin que --update ait du travail -> "1 paire").
    # Mais une PR legitime qui rebaseline cette paire (C868-L : un twin edite =
    # rebaseline meme PR) met son `date` a aujourd'hui -> --update n'a plus rien
    # a faire -> "0 paire" -> faux echec (regression observee : PR #8660 a
    # rebaseline Search-1 avec date=2026-07-28, cassant ce test en CI).
    #
    # Fix robuste : on corrompt DELIBEREMENT la cible (date ancienne + SHAs
    # bogus) AVANT --update. Ainsi --update a TOUJOURS du travail, et les
    # assertions ci-dessous (SHA == HEAD blob apres rebaseline, autres paires
    # intactes) verifient le comportement reel -- pas un accident d'etat.
    import yaml as _yaml
    _BOGUS_SHA = "0" * 40
    # Depuis #14911 (file-per-audit), les SHAs vivent dans le sous-repertoire
    # `<slug>/` (un fichier par audit), plus dans le fichier d'intention
    # `<slug>.yaml` (qui n'a plus que name/family/python/csharp/...). Pour rendre
    # la cible DETERMINISTEMENT stale, on corrompt les SHAs (blob ET content) du
    # DERNIER fichier d'audit -- sinon `_shas_match` (content d'abord) verrait
    # « rien n'a change » et --update refuserait en no-op.
    slug = ctp._slug(target_name)
    audit_dir = ctp._audit_dir(registry_copy, slug)
    _audit_files = sorted(audit_dir.glob("*.yaml"))
    assert _audit_files, f"aucun audit file-per-audit pour {target_name!r} : {audit_dir}"
    last_audit_file = _audit_files[-1]
    _audit_d = _yaml.safe_load(last_audit_file.read_text(encoding="utf-8"))
    for _k in ("python_sha", "csharp_sha", "content_python_sha", "content_csharp_sha"):
        _audit_d[_k] = _BOGUS_SHA
    last_audit_file.write_text(ctp._dump_audit_yaml(_audit_d), encoding="utf-8")

    result = _run_update(registry_copy, "--pair", target_name, "--by", "test")
    assert result.returncode == 0, (
        f"--update --pair {target_name!r} aurait du reussir. "
        f"stdout={result.stdout!r} stderr={result.stderr!r}"
    )
    assert "1 paire(s)" in result.stdout or "1 paire" in result.stdout, (
        f"Le script aurait du annoncer 1 paire mise a jour. stdout={result.stdout!r}"
    )

    after = ctp.load_registry(registry_copy)

    # 1) La cible a les SHAs courants (= ce que `git rev-parse HEAD:<path>` retourne).
    # Depuis #9399, la cible drift est MIGREE vers la forme append-only `audits:` ;
    # `_latest_audit` lit le dernier enregistrement quelle que soit la forme
    # (legacy `last_audit:` ou liste `audits:`).
    target_after = next(p for p in after if p.get("name") == target_name)
    a_audit = ctp._latest_audit(target_after)
    assert a_audit.get("python_sha") == expected_py_sha, (
        f"Cible {target_name!r}.python_sha = {a_audit.get('python_sha')!r}, "
        f"attendu {expected_py_sha!r} (git ls-tree HEAD)."
    )
    assert a_audit.get("csharp_sha") == expected_cs_sha, (
        f"Cible {target_name!r}.csharp_sha = {a_audit.get('csharp_sha')!r}, "
        f"attendu {expected_cs_sha!r} (git ls-tree HEAD)."
    )

    # 2) Les AUTRES paires sont byte-identiques (memes SHAs qu'avant).
    by_name_before = {p["name"]: p for p in all_pairs_before}
    drifted = []
    for p in after:
        name = p.get("name")
        if name == target_name:
            continue
        before = by_name_before.get(name)
        if before is None:
            drifted.append(f"{name}: disparu du registre")
            continue
        b_audit = ctp._latest_audit(before)
        a_audit_other = ctp._latest_audit(p)
        for sha_key in ("python_sha", "csharp_sha"):
            if b_audit.get(sha_key) != a_audit_other.get(sha_key):
                drifted.append(
                    f"{name}.{sha_key}: {b_audit.get(sha_key)} -> {a_audit_other.get(sha_key)}"
                )
    assert not drifted, (
        "D'autres paires que la cible ont ete modifiees -- "
        "la garde anti-corruption silencieuse a-t-elle casse ?\n"
        + "\n".join(drifted)
    )


def test_update_with_pair_selector_refuses_on_unknown_pair(registry_copy):
    """`--update --pair <unknown>` retourne une erreur explicite.

    Important : on doit obtenir un message qui liste des noms connus
    pour que l'agent puisse corriger son selecteur.
    """
    result = _run_update(registry_copy, "--pair", "ThisPairDoesNotExist-9999",
                         "--by", "test")
    assert result.returncode != 0, (
        f"--pair <unknown> aurait du echouer. "
        f"stdout={result.stdout!r} stderr={result.stderr!r}"
    )
    combined = result.stdout + result.stderr
    assert "ThisPairDoesNotExist-9999" in combined, (
        f"Le message devrait citer le nom inconnu. "
        f"stdout={result.stdout!r} stderr={result.stderr!r}"
    )


def test_update_with_pair_and_family_is_mutually_exclusive(registry_copy):
    """`--pair` et `--family` ne peuvent pas cohabiter avec `--update`.

    L'intersection des deux filtres peut etre vide par accident ;
    argparse.error les rejette en amont (plus clair que de retourner
    silencieusement 0 paires mises a jour).
    """
    result = _run_update(registry_copy, "--pair", "AnyPair", "--family", "AnyFamily")
    assert result.returncode != 0, (
        f"--pair + --family simultanes aurait du etre rejete. "
        f"stdout={result.stdout!r} stderr={result.stderr!r}"
    )
    combined = (result.stdout + result.stderr).lower()
    assert "mutuellement exclusifs" in combined or "incompatible" in combined, (
        f"Message d'incompatibilite attendu. "
        f"stdout={result.stdout!r} stderr={result.stderr!r}"
    )


def _registry_snapshot(registry: Path) -> dict[str, bytes]:
    """Octets de chaque fichier de la copie, indexes par chemin relatif."""
    return {
        f.relative_to(registry).as_posix(): f.read_bytes()
        for f in sorted(registry.rglob("*")) if f.is_file()
    }


@pytest.mark.parametrize("by_args", [(), ("--by", ""), ("--by", "   ")],
                         ids=["sans-by", "by-vide", "by-blanc"])
def test_update_without_by_refuses_and_writes_nothing(registry_copy, by_args):
    """`--update --pair <existing>` sans `--by` non vide est refuse (#32391).

    Avant le garde : `update_pair` heritait `by` du dernier audit, et
    l'attestation neuve (SHAs et date du jour) sortait signee de la lane
    precedente -- exit 0, rien ne le signalait. La cible est rendue stale
    comme dans le test de succes ci-dessus : sans le garde, `--update`
    ECRIRAIT un fichier d'audit, donc ce controle echoue sur le code d'avant.
    """
    import yaml as _yaml

    pairs = ctp.load_registry(registry_copy)
    assert pairs, "registre vide"
    target_name = pairs[0]["name"]
    audit_dir = ctp._audit_dir(registry_copy, ctp._slug(target_name))
    audit_files = sorted(audit_dir.glob("*.yaml"))
    assert audit_files, f"aucun audit file-per-audit pour {target_name!r} : {audit_dir}"
    last = audit_files[-1]
    data = _yaml.safe_load(last.read_text(encoding="utf-8"))
    for key in ("python_sha", "csharp_sha", "content_python_sha", "content_csharp_sha"):
        data[key] = "0" * 40
    last.write_text(ctp._dump_audit_yaml(data), encoding="utf-8")

    before = _registry_snapshot(registry_copy)
    result = _run_update(registry_copy, "--pair", target_name, *by_args)

    assert result.returncode == 2, (
        f"--update sans --by non vide aurait du etre refuse (rc 2). "
        f"rc={result.returncode} stdout={result.stdout!r} stderr={result.stderr!r}"
    )
    assert "--by" in result.stderr and "#32391" in result.stderr, (
        f"Le refus doit nommer --by et #32391. stderr={result.stderr!r}"
    )
    assert _registry_snapshot(registry_copy) == before, (
        "Le registre a change alors que --update a ete refuse."
    )
