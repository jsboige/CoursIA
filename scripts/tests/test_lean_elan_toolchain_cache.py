#!/usr/bin/env python3
"""La toolchain Lean est servie par le cache Actions, pas retelechargee a chaque job (#29945).

Mesure fondatrice : job ``lean-matrix / Lean CI (planning_lean)`` (job
143384954094, run 46810210075, PR #28804, 02/12 10:23Z) -- elan a echoue deux
fois au telechargement de ``lean-4.33.0-linux.tar.zst`` :

    error: could not download file from
      'https://releases.lean-lang.org/lean4/v4.33.0/lean-4.33.0-linux.tar.zst'
    info: caused by: [28] Timeout was reached
      (Connection timed out after 30001 milliseconds)

Le cache Actions du depot ne portait ni ``~/.elan`` ni la toolchain : chaque job
repartait d'un elan vide sur un runner ``ubuntu-latest`` et retelechargeait
~250 Mo. elan a un delai de connexion de 30 s et ne retente qu'une fois de
lui-meme : une connexion degradee faisait **echouer** le job au lieu de le
ralentir.

Ce test pin le correctif ET sa TRIPLICATION, comme
``test_lean_shared_mathlib_step.py`` : l'organe est unique
(``.github/actions/lean-elan``) et les trois points d'entree Lean l'utilisent.
Une copie-inline oubliee rouvrirait le defaut sur la jambe qu'elle sert, et une
quatrieme copie hors ``.github`` echapperait au garde sans qu'on le voie.
"""
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
ORGAN = REPO / ".github" / "actions" / "lean-elan" / "action.yml"
COPIES = (
    REPO / ".github" / "actions" / "lean-build" / "action.yml",
    REPO / ".github" / "workflows" / "lean-build.yml",
    REPO / ".github" / "workflows" / "lean-axiom.yml",
)
USE = "uses: ./.github/actions/lean-elan"
TOOLCHAIN_DIR = "~/.elan/toolchains"
CACHE_KEY = "elan-toolchain-"


def test_organ_exists_and_caches_the_toolchain():
    assert ORGAN.exists(), "l'organe .github/actions/lean-elan/action.yml est absent"
    text = ORGAN.read_text(encoding="utf-8")
    assert TOOLCHAIN_DIR in text, "le cache de la toolchain est absent"
    assert CACHE_KEY in text, "la cle de cache de la toolchain est absente"
    assert "actions/cache/restore@v4" in text, "la restauration du cache est absente"
    assert "actions/cache/save@v4" in text, "le save du cache est absent"


def test_the_save_is_conditioned_to_main():
    """Un SAVE non conditionne dupliquerait une entree de ~250 Mo par PR.

    Le quota Actions du depot est borne (10 Go) : une entree par version, pas
    une entree par PR -- meme discipline que le cache `lake-*`.
    """
    lignes = ORGAN.read_text(encoding="utf-8").splitlines()
    index = next(
        i for i, ligne in enumerate(lignes) if "actions/cache/save@v4" in ligne
    )
    condition = "\n".join(lignes[max(0, index - 3):index])
    assert "github.ref == 'refs/heads/main'" in condition, (
        "le SAVE de la toolchain doit etre conditionne a main"
    )


def test_the_install_retries():
    """elan ne retente qu'une fois de lui-meme : le defect est une connexion
    qui expire au bout de 30 s, pas un install casse. Sans reprises, le job
    echoue au lieu de reussir a la tentative suivante."""
    text = ORGAN.read_text(encoding="utf-8")
    assert "toolchain install" in text, "l'installation explicite de la toolchain est absente"
    assert "for attempt in 1 2 3 4 5" in text, "la boucle de reprises est absente"
    assert "sleep $((attempt * 15))" in text, "l'arret croissant entre reprises est absent"


def test_the_three_entry_points_use_the_organ():
    for copie in COPIES:
        text = copie.read_text(encoding="utf-8")
        assert USE in text, f"{copie}: l'organe lean-elan n'est pas utilise"
        assert "elan-init" not in text, (
            f"{copie}: une copie-inline de l'install elan subsiste -- "
            "elle echouerait comme l'organe"
        )


def test_no_fourth_copy_escapes_the_guard():
    trouve = set()
    for motif in ("*.yml", "*.yaml"):
        for chemin in (REPO / ".github").rglob(motif):
            if "elan-init" in chemin.read_text(encoding="utf-8", errors="replace"):
                trouve.add(chemin)
    assert trouve == {ORGAN}, sorted(
        str(p.relative_to(REPO)) for p in trouve
    )


def test_save_prunes_non_requested_toolchains():
    """#27727 : le `path` archive tout `~/.elan/toolchains`, or le runner
    porte deja une toolchain preinstallee -- sans prune, chaque entree
    archive deux toolchains (mesure du 31/12 : l'entree v4.35.0 pèse
    1474 MiB, contre ~700 MiB pour les autres versions). Le prune doit
    preceder le save et ne garder que le repertoire de la version
    demandee, nom ecape par elan (`/` -> `--`, `:` -> `---`)."""
    lignes = ORGAN.read_text(encoding="utf-8").splitlines()
    index_save = next(
        i for i, ligne in enumerate(lignes) if "actions/cache/save@v4" in ligne
    )
    prune = next(
        i for i, ligne in enumerate(lignes)
        if "Prune non-requested toolchains before save" in ligne
    )
    assert prune < index_save, "le prune doit preceder le save"
    bloc = "\n".join(lignes[prune:index_save])
    assert "sed 's|/|--|g; s|:|---|g'" in bloc, "le nom ecape d'elan doit etre recalcute"
    assert '! -name "$ESCAPED"' in bloc, "seul le repertoire de la version demandee doit etre garde"
    assert 'github.ref == \'refs/heads/main\'' in bloc, (
        "le prune ne doit tourner que quand le save va tourner (main)"
    )


def test_prune_fails_open_when_escaped_name_is_absent():
    """Si le schema d'echappement d'elan change, le prune ne doit rien
    supprimer : le save integral reste le comportement d'avant, jamais
    un repertoire vide archive."""
    lignes = ORGAN.read_text(encoding="utf-8").splitlines()
    prune = next(
        i for i, ligne in enumerate(lignes)
        if "Prune non-requested toolchains before save" in ligne
    )
    bloc = "\n".join(lignes[prune:prune + 20])
    assert '[ ! -d "$HOME/.elan/toolchains/$ESCAPED" ]' in bloc
    assert "Prune saute" in bloc


def test_save_is_skipped_on_cache_hit():
    """Sans garde sur le HIT, chaque restauration reussie tente une
    reservation sur une cle existante et le save echoue en avertissement
    (mesure : job 159141730866, run 51495252866, 24/12)."""
    lignes = ORGAN.read_text(encoding="utf-8").splitlines()
    index = next(
        i for i, ligne in enumerate(lignes) if "actions/cache/save@v4" in ligne
    )
    condition = lignes[index - 1]
    assert "steps.toolchain-cache.outputs.cache-hit != 'true'" in condition
