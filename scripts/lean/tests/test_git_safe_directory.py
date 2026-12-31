"""Temoins du helper `safe.directory` (#35443).

Le helper est un script bash : le temoin s'exerce dans bash, ou la
fabrique est ENTIREMENT construite sur place (un depot factice, un
paquet ordinal, un paquet pose par lien symbolique). Le chemin du
helper est resolu par l'execution elle-meme, pour que le test s'exerce
aussi bien sous WSL que sous un bash natif.

Ce fichier est distinct de `test_lean_exec.py` : la PR #35554 ajoute
ses temoins a la FIN de ce fichier-la, et les deux PRs modifieraient la
meme zone (conflit de fusion avoidable).
"""

from __future__ import annotations

import base64
import re
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import lean_exec as le  # noqa: E402

HELPER = Path(__file__).resolve().parent.parent / "git_safe_directory.sh"
SCRIPT_PARTAGE = Path(__file__).resolve().parent.parent / "setup_shared_mathlib.sh"

# Fabrique : un depot avec un `.git` factice, un paquet ordinal, un
# paquet pose par lien symbolique vers un "cache partage" (ce que fait
# `setup_shared_mathlib.sh` avec Mathlib), et un sous-repertoire de
# travail profond -- le cas normal, ou le projet Lake lance est un
# sous-repertoire du depot.
FABRIQUE = r'''
set -e
racine="$(mktemp -d)"
projet="$racine/projet"
mkdir -p "$projet/.git" "$projet/sous/profonde" "$projet/.lake/packages/ordinal"
printf 'gitdir: %s/ailleurs\n' "$racine" > "$projet/.lake/packages/ordinal/.git"
cache="$racine/cache/mathlib"
mkdir -p "$cache"
printf 'gitdir: %s/ailleurs\n' "$racine" > "$cache/.git"
ln -s "$cache" "$projet/.lake/packages/mathlib"
echo "RACINE=$racine"
echo "PROJET=$projet"
echo "CACHE=$cache"
# MSYS (Git Bash) emule `ln -s` sur un repertoire par une COPIE, et le
# vrai lien exige un privilege que la session n'a pas ("Operation not
# permitted"). On mesure donc ce que l'environnement sait faire, plutot
# que de laisser le temoin echouer sur une contrainte de la machine.
if [ -L "$projet/.lake/packages/mathlib" ]; then
  echo "LIEN_REEL=oui"
else
  echo "LIEN_REEL=non"
fi
'''

DUMP = r'''
echo "COUNT=${GIT_CONFIG_COUNT:-0}"
i=0
while [ "$i" -lt "${GIT_CONFIG_COUNT:-0}" ]; do
  cle="GIT_CONFIG_KEY_$i"; val="GIT_CONFIG_VALUE_$i"
  echo "D$i=${!cle}=${!val}"
  i=$((i+1))
done
rm -rf "$racine"
'''


def _bash() -> str:
    bash = shutil.which("bash")
    if not bash:
        pytest.skip("bash absent de l'image")
    return bash


def _chemin_vu_par_bash(bash: str, chemin: Path) -> str:
    """Le chemin tel que l'execution bash le voit.

    Sous Windows, `bash` est soit WSL (`/mnt/d/...`), soit un bash
    MSYS (`/d/...`), soit Git Bash (chemin brut accepte) : on essaie
    les formes et on garde la premiere que l'execution confirme.
    """
    brut = str(chemin)
    candidats: list[str] = []
    if len(brut) > 1 and brut[1] == ":":
        lettre = brut[0].lower()
        reste = brut[2:].replace("\\", "/")
        candidats.append(f"/mnt/{lettre}{reste}")
        candidats.append(f"/{lettre}{reste}")
    candidats.append(brut.replace("\\", "/"))
    for candidat in candidats:
        r = subprocess.run(
            [bash, "-c", f'test -f "{candidat}" && echo OK'],
            capture_output=True, text=True, encoding="utf-8", errors="replace",
            timeout=60)
        if r.stdout.strip() == "OK":
            return candidat
    pytest.skip(f"chemin invisible d'aucun bash disponible : {chemin}")


def _executer(bash: str, corps: str, tmp_path: Path) -> dict[str, str]:
    """Execute le script bash et rend ses lignes `cle=valeur`.

    Le script est ecrit dans un FICHIER : passe en argument sur la
    ligne de commande, il est quoting-ise par la couche Windows, qui
    mange l'expansion indirecte `${!cle}`.
    """
    fichier = tmp_path / "temoin.sh"
    fichier.write_text(corps, encoding="utf-8", newline="\n")
    visible = _chemin_vu_par_bash(bash, fichier)
    out = subprocess.run([bash, visible], capture_output=True, text=True,
                         encoding="utf-8", errors="replace", timeout=120)
    assert out.returncode == 0, out.stderr
    return dict(ligne.split("=", 1) for ligne in out.stdout.splitlines()
                if "=" in ligne)


def _exiger_un_lien_reel(valeurs: dict[str, str]) -> None:
    """Saute si l'environnement ne sait pas creer de lien symbolique.

    MSYS (Git Bash) emule `ln -s` sur un repertoire par une COPIE ; le
    vrai lien exige `SeCreateSymbolicLink` ("Operation not permitted" sur
    cette session). Le cas -- un paquet pose par lien symbolique -- est
    alors inexprimable, et le temoin doit le dire plutot que echouer sur
    une contrainte de la machine. Sous WSL (ou sous Linux, ou sur un
    runner CI) le lien est reel et le temoin s'exerce.
    """
    if valeurs.get("LIEN_REEL") != "oui":
        pytest.skip(
            "cet environnement ne cree pas de lien symbolique reel "
            "(emulation MSYS : `ln -s` copie le repertoire) ; le temoin "
            "s'exerce sous WSL ou sur un runner Linux"
        )


def test_le_helper_declara_les_paquets_du_projet_lance(tmp_path):
    """#35443 -- les paquets du projet lance sont declares.

    Avant la correction, la recherche des paquets ne regardait que le
    repertoire de depart : appelee depuis un sous-repertoire -- le cas
    normal, le projet Lake lance est un sous-repertoire du depot --,
    elle ne trouvait rien et ne declarait que la racine du depot. Les
    etapes `git` dans `.lake/packages` echouaient alors comme avant le
    correctif.
    """
    bash = _bash()
    helper = _chemin_vu_par_bash(bash, HELPER)
    corps = (
        FABRIQUE
        + f'. "{helper}"\n'
        + 'cd "$projet/sous/profonde"\n'
        + 'coursia_git_safe_directory "$PWD"\n'
        + DUMP
    )
    valeurs = _executer(bash, corps, tmp_path)
    _exiger_un_lien_reel(valeurs)
    projet = valeurs["PROJET"]
    cache = valeurs["CACHE"]

    # La racine du depot, le paquet ordinal et le paquet lie sont
    # declares : trois entrees. L'ordre des paquets n'a pas de sens
    # (il vient de `find`), seule la racine occupe l'indice 0.
    assert int(valeurs["COUNT"]) == 3, valeurs
    assert valeurs["D0"] == f"safe.directory={projet}", valeurs
    declare = {valeurs[k] for k in valeurs if k.startswith("D") and k != "D0"}
    assert declare == {
        f"safe.directory={projet}/.lake/packages/ordinal",
        # Le paquet pose par lien symbolique est declare par sa RACINE
        # REELLE : c'est le chemin que Git compare.
        f"safe.directory={cache}",
    }, valeurs


def test_le_helper_ne_declaire_pas_le_chemin_du_lien_mais_sa_cible(tmp_path):
    """#35443 -- le lien symbolique est declare par sa cible resolue.

    Le cache partage remplace `mathlib` par un lien ; c'est la racine
    reelle que Git compare, donc c'est elle qui doit etre declaree.
    """
    bash = _bash()
    helper = _chemin_vu_par_bash(bash, HELPER)
    corps = (
        FABRIQUE
        + f'. "{helper}"\n'
        + 'coursia_git_safe_directory "$projet"\n'
        + DUMP
    )
    valeurs = _executer(bash, corps, tmp_path)
    _exiger_un_lien_reel(valeurs)
    projet = valeurs["PROJET"]
    cache = valeurs["CACHE"]
    declare = {v for k, v in valeurs.items() if k.startswith("D")}
    assert f"safe.directory={projet}/.lake/packages/mathlib" not in declare, valeurs
    assert f"safe.directory={cache}" in declare, valeurs


def test_le_partage_du_cache_appelle_le_helper_dans_le_sous_shell():
    """#35443 -- chaque membre construit appelle le helper, apres le `cd`.

    Sans cet appel, les paquets du membre construit -- dont `mathlib`,
    pose en lien par le script lui-meme -- ne sont jamais declares.
    """
    corps = SCRIPT_PARTAGE.read_text(encoding="utf-8")
    assert (
        'cd "${m_projdir}" && coursia_git_safe_directory "$PWD" && lake build'
        in corps
    ), "le build d'un membre ne declare pas les depots du projet"


def test_le_prefixe_transporte_le_helper_sans_caractere_developpable():
    """#35443 -- le helper traverse l'invite en base64, pas en clair.

    L'argument de la commande WSL passe par DEUX shells : `wsl.exe` fait
    developper la ligne de commande par un shell de l'invite AVANT le
    `bash -lc` vise. Un texte brut y voyait ses backticks et ses
    `$(...)` developpes par le shell externe -- les commentaires du
    helper devenaient des commandes, et la fonction recueillait un
    `find` deja developpe (rouge mesure : 7 echecs du verificateur
    RLVR, `raw_output` = « safe.directory: command not found »).

    Le prefixe ne doit donc porter ni backtick, ni `$(`, ni `${`, ni
    variable simple ; et la charge doit decoder vers le helper
    lui-meme.
    """
    prefix = le.git_safe_directory_prefix("/mnt/c/dev/projet")
    assert "coursia_git_safe_directory /mnt/c/dev/projet" in prefix, prefix

    trouve = re.search(r"printf %s '([A-Za-z0-9+/=]+)'", prefix)
    assert trouve, prefix
    decode = base64.b64decode(trouve.group(1)).decode("utf-8")
    assert decode == HELPER.read_text(encoding="utf-8")

    reste = prefix.replace(trouve.group(1), "")
    assert "`" not in reste, reste
    assert "$(" not in reste, reste
    assert "${" not in reste, reste
    assert not re.search(r"\$[A-Za-z_(]", reste), reste
