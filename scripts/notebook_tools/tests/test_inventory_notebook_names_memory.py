#!/usr/bin/env python3
"""Temoin -- la lecture du kernelspec ne capture plus la sortie de `git grep`.

#33210 : `scripts/notebook_tools/inventory_notebook_names.py` lisait le
kernelspec par `git grep` en capturant TOUTE la sortie d'un bloc
(`capture_output=True`). Mesure du 2026-12-20 sur `origin/main` : cette
sortie fait 262 Mio (1 451 235 lignes) et le pic du processus montait a
2 264,89 Mio -- au-dela du cgroup de 4 Gio du runner, qui tuait le job en
SIGKILL (`returncode -9`).

Ce temoin dit trois choses :

  * l'ORGANE ne capture plus : il lit un FLUX, et le garde `0/1` sur le
    code de sortie du sous-processus tient toujours ;
  * le CONTENU est le MEME : la lecture fluide rend le meme resultat que
    la lecture en bloc -- reference COPIEE dans ce fichier, sur un corpus
    de synthese qui couvre les cas difficiles (kernelspec orphelin,
    metadata et kernelspec sur la meme ligne, objet JSON tronque,
    cellule qui parle de kernelspec) ;
  * le PIC est BORNE : la lecture fluide retient une fraction de ce que
    la lecture en bloc retenait, sur un corpus de synthese de meme taille.

Le deuxieme et le troisieme points sont les temoins qui ECHOIENT AVANT
(l'organe d'avant n'a pas de lecture fluide du tout) et PASSENT APRES.
"""
import importlib.util
import io
import json
import os
import re
import subprocess
import tracemalloc

import pytest

REPO_ROOT = subprocess.check_output(
    ["git", "rev-parse", "--show-toplevel"],
    cwd=os.path.dirname(os.path.abspath(__file__)) + "/../..",
    text=True,
    encoding="utf-8",
).strip()

REF = "ref"

#: Noyau rendu par les carnets nominaux du corpus de synthese.
NOYAU = "python3"


def _load_organe():
    """Charge l'organe comme module (test unitaire direct)."""
    script = os.path.join(
        REPO_ROOT, "scripts/notebook_tools/inventory_notebook_names.py")
    spec = importlib.util.spec_from_file_location(
        "inventory_notebook_names_memory_under_test", script)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


# --- LIGNES RENDUES PAR `git grep` ---------------------------------------

def _occ(chemin, num, texte):
    """Ligne d'OCCURRENCE : `<ref>:<chemin>:<ligne>:<texte>`."""
    return "%s:%s:%d:%s\n" % (REF, chemin, num, texte)


def _ctx(chemin, num, texte):
    """Ligne de CONTEXTE : `<ref>:<chemin>-<ligne>-<texte>`."""
    return "%s:%s-%d-%s\n" % (REF, chemin, num, texte)


# --- REFERENCE : la lecture EN BLOC d'avant (#33210) ---------------------

def _specs_en_bloc(ref, lignes):
    """La lecture d'AVANT, COPIEE : la sortie est capturee d'un bloc et
    toutes les lignes d'un carnet sont conservees jusqu'a la fin.

    C'est la REFERENCE du temoin : la lecture fluide doit rendre le meme
    resultat, carnet par carnet.
    """
    prefixe = "%s:" % ref
    blocs = {}
    courant = None
    for ligne in lignes:
        ligne = ligne[:-1] if ligne.endswith("\n") else ligne
        if not ligne.startswith(prefixe):
            continue
        reste = ligne[len(prefixe):]
        morceaux = reste.split(":", 2)
        if len(morceaux) == 3 and morceaux[1].isdigit():
            courant = morceaux[0]
            blocs.setdefault(courant, []).append(morceaux[2])
            continue
        if courant is None:
            continue
        reste_c = reste[len(courant) + 1:]
        numero, sep, texte = reste_c.partition("-")
        if sep and numero.isdigit():
            blocs[courant].append(texte)
    specs = {}
    for chemin, ls in blocs.items():
        trouve, nom = _objet_kernelspec("\n".join(ls))
        if trouve:
            specs[chemin] = nom
    return specs


def _objet_kernelspec(texte):
    """Le lecteur de kernelspec de l'organe (meme semantique).

    Copie de reference : l'organe la definit lui-meme, on la reprend
    pour que le temoin n'ait pas a charger l'organe pour comparer les
    deux lectures.
    """
    KS_PATTERN = '"kernelspec"'
    KS_METADATA_PATTERN = '"metadata"'
    occurrences_ks = [m.start() for m in
                      re.finditer(re.escape(KS_PATTERN), texte)]
    occurrences_meta = [m.start() for m in
                        re.finditer(re.escape(KS_METADATA_PATTERN), texte)]
    if not occurrences_ks or not occurrences_meta:
        return False, None
    accepte = None
    for pos in occurrences_ks:
        if any(m < pos for m in occurrences_meta):
            accepte = pos
    if accepte is None:
        return False, None
    debut = texte.find("{", accepte + len(KS_PATTERN))
    if debut < 0:
        return False, None
    profondeur = 0
    dans_chaine = False
    echappe = False
    for i in range(debut, len(texte)):
        c = texte[i]
        if dans_chaine:
            if echappe:
                echappe = False
            elif c == "\\":
                echappe = True
            elif c == '"':
                dans_chaine = False
            continue
        if c == '"':
            dans_chaine = True
        elif c == "{":
            profondeur += 1
        elif c == "}":
            profondeur -= 1
            if profondeur == 0:
                try:
                    obj = json.loads(texte[debut:i + 1])
                except ValueError:
                    return False, None
                if not isinstance(obj, dict):
                    return False, None
                nom = obj.get("name") or obj.get("display_name")
                if isinstance(nom, str) and nom.strip():
                    return True, nom
                return True, None
    return False, None


# --- CORPUS DE SYNTHESE --------------------------------------------------

def _corpus():
    """Cinq formes de carnet, dans l'ordre des lignes rendues par git.

    A -- nominal : cellules, puis metadata du carnet, puis kernelspec ;
    B -- une cellule PARLE de kernelspec (sans les guillemets) ;
    C -- kernelspec orphelin : aucune metadata avant lui ;
    D -- metadata et kernelspec sur la MEME ligne ;
    E -- objet JSON tronque (pas de fermeture).
    """
    lignes = []
    num = 1

    # A -- nominal.
    ch = "Serie/A-Nominal-Python.ipynb"
    for _ in range(3):
        lignes.append(_occ(ch, num, '  "metadata": {')); num += 1
        lignes.append(_ctx(ch, num, '   "cell_type": "code",')); num += 1
    lignes.append(_occ(ch, num, '  "metadata": {')); num += 1
    lignes.append(_occ(ch, num, '   "kernelspec": {')); num += 1
    lignes.append(_ctx(ch, num, '    "display_name": "Python 3",')); num += 1
    lignes.append(_ctx(ch, num, '    "name": "python3"')); num += 1
    lignes.append(_ctx(ch, num, '   },')); num += 1
    lignes.append(_ctx(ch, num, '  "language": "python"')); num += 1
    lignes.append(_ctx(ch, num, ' }')); num += 1

    # B -- une cellule parle de kernelspec, sans les guillemets du motif.
    ch = "Serie/B-Cellule-Parlante-Python.ipynb"
    for _ in range(2):
        lignes.append(_occ(ch, num, '  "metadata": {')); num += 1
        lignes.append(_ctx(ch, num, '   "source": ["parle de kernelspec"]')); num += 1
    lignes.append(_occ(ch, num, '  "metadata": {')); num += 1
    lignes.append(_occ(ch, num, '   "kernelspec": {')); num += 1
    lignes.append(_ctx(ch, num, '    "name": "python3"')); num += 1
    lignes.append(_ctx(ch, num, '   }')); num += 1

    # C -- kernelspec orphelin : aucune metadata avant lui.
    ch = "Serie/C-Orphelin-Python.ipynb"
    lignes.append(_occ(ch, num, '   "kernelspec": {')); num += 1
    lignes.append(_ctx(ch, num, '    "name": "python3"')); num += 1
    lignes.append(_ctx(ch, num, '   }')); num += 1

    # D -- metadata et kernelspec sur la meme ligne.
    ch = "Serie/D-Meme-Ligne-Python.ipynb"
    lignes.append(_occ(ch, num, '  "metadata": { "kernelspec": {')); num += 1
    lignes.append(_ctx(ch, num, '    "name": "python3"')); num += 1
    lignes.append(_ctx(ch, num, '  } }')); num += 1

    # E -- objet JSON tronque.
    ch = "Serie/E-Tronque-Python.ipynb"
    lignes.append(_occ(ch, num, '  "metadata": {')); num += 1
    lignes.append(_occ(ch, num, '   "kernelspec": {')); num += 1
    lignes.append(_ctx(ch, num, '    "name": "python3"')); num += 1

    return lignes


#: Ce que le corpus doit rendre : A, B et D ont un noyau ; C et E non.
ATTENDU = {
    "Serie/A-Nominal-Python.ipynb": NOYAU,
    "Serie/B-Cellule-Parlante-Python.ipynb": NOYAU,
    "Serie/D-Meme-Ligne-Python.ipynb": NOYAU,
}


def _flux_bulk(n_carnets, n_cellules):
    """Flux VOLUME : `n_carnets` carnets de `n_cellules` cellules.

    Le flux est un GENERATEUR : le corpus n'est jamais materialise, la
    mesure de memoire porte donc sur ce que l'algorithme RETIENT, pas
    sur la taille du corpus.
    """
    for i in range(n_carnets):
        ch = "Serie/Bulk-%04d-Python.ipynb" % i
        num = 1
        for _ in range(n_cellules):
            yield _occ(ch, num, '  "metadata": {'); num += 1
            yield _ctx(ch, num, '   "cell_type": "code",'); num += 1
        yield _occ(ch, num, '  "metadata": {'); num += 1
        yield _occ(ch, num, '   "kernelspec": {'); num += 1
        yield _ctx(ch, num, '    "name": "python3"'); num += 1
        yield _ctx(ch, num, '   }'); num += 1


# --- LES TROIS PREUVES ---------------------------------------------------

def test_la_lecture_fluide_rend_le_meme_resultat_que_la_lecture_en_bloc():
    """Preuve 1 -- le CONTENU est le meme, carnet par carnet."""
    org = _load_organe()
    lignes = _corpus()
    fluide = org._specs_depuis_flux(REF, iter(lignes))
    bloc = _specs_en_bloc(REF, list(lignes))
    assert fluide == bloc, "la lecture fluide s'ecarte de la lecture en bloc"
    assert fluide == ATTENDU


def test_le_pic_de_memoire_de_la_lecture_fluide_est_borne():
    """Preuve 2 -- le PIC est borne, la lecture en bloc ne l'est pas."""
    org = _load_organe()
    n_carnets, n_cellules = 40, 1500
    limite = 4 * 1024 * 1024

    tracemalloc.start()
    try:
        org._specs_depuis_flux(REF, _flux_bulk(n_carnets, n_cellules))
        pic_fluide = tracemalloc.get_traced_memory()[1]
    finally:
        tracemalloc.stop()

    tracemalloc.start()
    try:
        _specs_en_bloc(REF, _flux_bulk(n_carnets, n_cellules))
        pic_bloc = tracemalloc.get_traced_memory()[1]
    finally:
        tracemalloc.stop()

    assert pic_fluide < limite, (
        "pic de la lecture fluide : %d octets, la borne est %d" % (pic_fluide, limite))
    assert pic_bloc > 4 * pic_fluide, (
        "la lecture en bloc ne retient plus rien de plus (%d vs %d) -- "
        "le temoin ne prouve plus rien" % (pic_bloc, pic_fluide))


class _FauxProc:
    """Sous-processus factice : un flux de lignes et un code de sortie."""

    def __init__(self, lignes, code=0):
        self.stdout = io.StringIO("".join(lignes))
        self._code = code

    def wait(self):
        return self._code


def test_l_organe_ne_capture_plus_la_sortie_du_grep(monkeypatch):
    """Preuve 3 -- l'organe LIT UN FLUX, et le garde `0/1` tient."""
    org = _load_organe()
    lignes = _corpus()

    def _boom(*args, **kwargs):
        raise AssertionError(
            "subprocess.run ne doit plus servir a la lecture du kernelspec")

    def _faux_popen(*args, **kwargs):
        assert kwargs.get("stdout") is subprocess.PIPE, (
            "la sortie doit etre un PIPE consume ligne a ligne")
        assert "capture_output" not in kwargs, (
            "la sortie ne doit pas etre capturee d'un bloc")
        return _FauxProc(lignes)

    monkeypatch.setattr(org.subprocess, "run", _boom)
    monkeypatch.setattr(org.subprocess, "Popen", _faux_popen)

    specs = org._kernelspecs_par_grep(REF, [])
    assert specs == ATTENDU


def test_le_garde_sur_le_code_de_sortie_tient(monkeypatch):
    """Preuve 3 bis -- un code de sortie inattendu ne publie rien."""
    org = _load_organe()

    def _faux_popen(*args, **kwargs):
        return _FauxProc(_corpus(), code=2)

    monkeypatch.setattr(org.subprocess, "Popen", _faux_popen)
    assert org._kernelspecs_par_grep(REF, []) is None


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-q"]))
