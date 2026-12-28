"""Le parallélisme de la passe `git grep` ne change que le COUT, jamais le VERDICT.

La passe `_referents` de `scripts/ci/cited_paths_diff.py` rend un ENSEMBLE de
chemins (`git grep -l`) : l'ordre n'a aucune valeur semantique, le
parallélisme ne peut donc pas changer le verdict de l'organe. Il ne change
que le temps de la passe -- et cette passe est celle qui BLOQUE : le
plafond interne est de 540 s (`timeout 540` dans
`.github/workflows/always-on-guards.yml`), et son depassement rend un
ROUGE NOMME « mesure INCOMPLETE » qui bloque le `PR gate` sans qu'aucune
citation ne soit en cause.

Ce que ces tests prouvent :

1. **le temoin mord** : la passe n'est JAMAIS une passe serie. Deux
   regimes : peu de motifs -> une passe avec le nombre de threads de la
   constante ; beaucoup de motifs -> une passe par paquet, chacune avec
   `--threads=1`, mais lancees EN PARALLELE : la somme des threads reste
   celle de la constante. Sur le code d'avant (une seule passe), le second
   regime ne se produit pas ;
2. **le verdict ne bouge pas** : les DEUX executions rendent le MEME
   ensemble de chemins, sur un depot jetable construit pour l'occasion ;
3. **la valeur est bornee** : elle suit le nombre de coeurs reels, avec un
   plancher de 1 et un plafond de 8.

Le decoupage en paquets lui-meme (et l'egalite de l'ensemble rendu) est
prouve dans `test_cited_paths_preselection.py`.

Ce que ces tests ne prouvent pas : que la passe passe sous 540 s sur le
runner de la CI. Cela se mesure sur le merge ref de #32023 (8 195 fichiers
perdus, 5 660 noms de surface), pas sur une fixture de test ; la mesure est
consignée séparément.
"""

import os
import pathlib
import subprocess
import sys

import pytest

ICI = pathlib.Path(__file__).resolve().parent
CI = ICI.parent
sys.path.insert(0, str(CI))

import cited_paths_diff as CPD  # noqa: E402


# ---------------------------------------------------------------------------
# Outils
# ---------------------------------------------------------------------------

def _depot(tmp_path: pathlib.Path) -> pathlib.Path:
    """Un depot jetable suivi par git, avec des surfaces qui cite."""
    root = tmp_path / "depot"
    root.mkdir()
    subprocess.run(["git", "init", "-q"], cwd=str(root), check=True,
                   capture_output=True)
    subprocess.run(["git", "-C", str(root), "config", "user.name", "Test"],
                   check=True, capture_output=True)
    subprocess.run(["git", "-C", str(root), "config", "user.email",
                    "test@example.invalid"], check=True, capture_output=True)
    # Une surface qui cite un nom present dans une AUTRE surface : la
    # preselection doit la trouver.
    (root / "docs").mkdir()
    (root / "docs").joinpath("page.md").write_text(
        "Voir scripts/outil.py pour le detail.\n", encoding="utf-8")
    (root / "scripts").mkdir()
    (root / "scripts").joinpath("outil.py").write_text("x = 1\n", encoding="utf-8")
    subprocess.run(["git", "-C", str(root), "add", "-A"], check=True,
                   capture_output=True)
    subprocess.run(["git", "-C", str(root), "commit", "-qm", "base"],
                   check=True, capture_output=True)
    return root


def _preselection(root: pathlib.Path, noms: list[str], threads: str):
    """La passe de preselection, avec un nombre de threads impose."""
    arbre = CPD.Arbre(root, "HEAD")
    argv_threads = f"--threads={threads}"
    lignes = ("\n".join(sorted(noms)) + "\n").encode("ascii")
    globs = [":(glob,icase)**/*" + ext for ext in CPD.SURFACES]
    brut = CPD._git(arbre.root, "grep", argv_threads, "--no-textconv", "-z",
                    "-l", "-F", "-f", "-", arbre.rev, "--", *globs,
                    stdin=lignes, codes=(0, 1))
    return {p.removeprefix(arbre.rev + ":")
            for p in CPD._chemins(brut)}


# ---------------------------------------------------------------------------
# 1. le temoin mord
# ---------------------------------------------------------------------------

def test_la_passe_ne_reste_pas_serie(monkeypatch):
    """Le temoin mord : la passe n'est JAMAIS une passe serie.

    On observe l'argv reellement passe a `git`, en interceptant `_git`.

    Deux regimes :
    - peu de motifs -> une passe, avec le nombre de threads de la constante ;
    - beaucoup de motifs -> une passe par paquet, chacune avec
      `--threads=1`, mais lancees EN PARALLELE : le nombre de processus est
      celui des coeurs, donc la somme des threads reste celle de la
      constante.

    Sur le code d'avant, une seule passe est lancee : le second regime
    n'existe pas, et ce test echoue la-bas.
    """
    vus: list[list[str]] = []

    def _espion(root, *args, stdin=None, codes=(0, 1)):
        vus.append(list(args))
        return b""

    monkeypatch.setattr(os, "cpu_count", lambda: 8)
    monkeypatch.setattr(CPD, "_git", _espion)
    arbre = CPD.Arbre.__new__(CPD.Arbre)
    arbre.root = pathlib.Path(".")
    arbre.rev = "HEAD"
    arbre.fichiers = {}
    arbre.liens = {}
    arbre.dossiers = set()
    arbre.racine = set()
    arbre.prefiltre_carnets = {}

    CPD._referents(arbre, ["outil.py"])

    greps = [a for a in vus if a and a[0] == "grep"]
    assert greps, f"la passe de preselection n'a pas lance de grep : {vus}"
    for argv in greps:
        assert f"--threads={CPD.threads_grep()}" in argv, (
            f"la passe doit utiliser la constante de threads, pas un "
            f"nombre en dur : {argv}"
        )
        assert "--threads=1" not in argv, (
            f"le --threads=1 en dur est le cout qui bloque la mesure : {argv}"
        )

    # Regime des motifs multiples : une passe par paquet, en parallele.
    vus.clear()
    noms = [f"absent_{i:04d}.yaml" for i in range(CPD.SEUIL_DECOUPAGE + 10)]
    CPD._referents(arbre, noms)
    greps = [a for a in vus if a and a[0] == "grep"]
    greps_f = [a for a in greps if "-F" in a]
    assert len(greps_f) > 1, (
        f"les motifs multiples ne sont pas traites en paquets paralleles : "
        f"une seule passe lancee ({greps})"
    )
    assert all("--threads=1" in argv for argv in greps_f), (
        f"chaque paquet se traite dans un seul thread : {greps_f}"
    )
    assert len(greps_f) == CPD.threads_grep(), (
        f"le nombre de paquets doit suivre le nombre de coeurs : {greps_f}"
    )


# ---------------------------------------------------------------------------
# 2. le verdict ne bouge pas
# ---------------------------------------------------------------------------

def test_le_parallelisme_ne_change_pas_le_verdict(tmp_path, monkeypatch):
    """Les deux executions rendent le MEME ensemble de chemins.

    C'est le pari de fond : `git grep -l` rend un ensemble, dont l'ordre
    n'a aucune valeur semantique. Si les deux ensembles divergeaient, le
    parallélisme pourrait changer le verdict de l'organe -- et le correctif
    serait alors interdit.
    """
    monkeypatch.setattr(os, "cpu_count", lambda: 8)
    root = _depot(tmp_path)
    noms = ["outil.py", "page.md"]
    serie = _preselection(root, noms, "1")
    parallele = _preselection(root, noms, str(CPD.threads_grep()))
    assert serie, "la fixture doit produire une preselection non vide"
    assert serie == parallele, (
        "le parallélisme a change l'ensemble des chemins : le correctif "
        "changerait le verdict, pas seulement le cout"
    )


# ---------------------------------------------------------------------------
# 3. la valeur est bornee
# ---------------------------------------------------------------------------

@pytest.mark.parametrize(("coeurs", "attendu"), [
    (1, 1),
    (2, 2),
    (8, 8),
    (16, 8),
    (64, 8),
    (None, 1),
])
def test_le_nombre_de_threads_suit_le_nombre_de_coeurs(monkeypatch, coeurs,
                                                        attendu):
    """La valeur suit les coeurs reels, avec un plancher de 1 et un plafond de 8.

    Sans le plancher, une machine a un seul coeur lancerait un `git grep`
    multi-thread sur un disque ou le gain est nul. Sans le plafond, une
    machine a 64 coeurs lancerait 64 threads sur un arbre de 8 000 fichiers,
    ou le cout de synchronisation depasse le gain.
    """
    monkeypatch.setattr(os, "cpu_count", lambda: coeurs)
    assert CPD.threads_grep() == attendu
