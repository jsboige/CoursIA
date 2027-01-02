"""Runner confine : executer un programme Sand3D comme code non fiable, puis exporter et relire.

Un programme Sand3D est du Python qui pilote Blender (``bpy``). Le programme
vient d'un modele de langue (Dust) ou d'un etudiant : on ne l'execute jamais
dans le noyau du carnet. Le runner fait trois choses, dans cet ordre.

1. **Analyse syntaxique** (``analyse``) : les imports sont limités à ``sand3d``
   et ``math`` ; les noms et attributs qui ouvrent sur le système (``open``,
   ``exec``, ``__import__``, ``__builtins__``, ``__init__``, ``system``,
   ``environ``...) sont refusés avant toute exécution. Les deux voies que le
   capteur laisse passer (``getattr(__builtins__, '__import__')`` et
   ``s3d.box.__init__``) sont couvertes par ``__builtins__`` et ``__init__``.
   C'est un capteur, pas un bac à sable : un programme décidé
   peut s'en affranchir, parce que Python n'offre pas d'isolement dans un même
   processus.
2. **Exécution isolée** (``executer``) : le programme tourne dans un
   sous-processus jetable -- interpréteur séparé, répertoire de travail vide,
   environnement réduit à quelques variables (chemin, répertoires temporaires,
   encodage), délai maximal. Ce que ce cadre garantit vraiment : un programme
   qui boucle est tué au bout du délai, un plantage de Blender n'emporte pas
   le noyau, et rien n'est hérité du carnet. Ce qu'il ne garantit pas : accès
   au disque et au réseau du compte qui lance le carnet (aucun bac à sable au
   niveau du système d'exploitation).
3. **Construction, export, lecture** : scène vide, programme exécuté, fonction
   de construction appelée, export GLB en mètres par ``s3d.export``, puis
   re-import du seul fichier GLB dans une scène vide et rendu Workbench :
   l'image montre ce que le fichier contient, pas ce que le processus avait en
   mémoire. ``lire_glb`` relit l'en-tête du fichier (JSON du glTF) côté carnet,
   sans importer Blender.

Usage en ligne de commande (c'est le sous-processus qui l'appelle) :

    python sand3d_runner.py <programme.py> <sortie.glb> [--render]
"""

from __future__ import annotations

import ast
import json
import os
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any

IMPORTS_AUTORISES = frozenset({"sand3d", "math"})
NOMS_REFUSES = frozenset({
    "__import__", "eval", "exec", "compile", "open", "input", "globals", "locals",
    "vars", "breakpoint", "exit", "quit", "help",
    # `getattr(__builtins__, '__import__')` est un nom, pas un attribut :
    # sans cette entree, le capteur laissait passer la voie la plus evidente.
    "__builtins__",
})
ATTRIBUTS_REFUSES = frozenset({
    "__globals__", "__builtins__", "__subclasses__", "__bases__", "__mro__",
    "__code__", "__closure__", "__func__", "__self__", "__getattribute__",
    "__reduce__", "__reduce_ex__", "__loader__", "__spec__", "__import__",
    # `s3d.box.__init__` atteint le constructeur d'un objet Sand3D par le bas.
    "__init__",
    "system", "popen", "spawn", "fork", "execv", "execve", "urlopen", "request",
    "environ", "putenv", "getenv", "remove", "unlink", "rmtree", "kill",
})
MARQUEUR_RAPPORT = "RAPPORT_JSON"
RESOLUTION = (640, 480)
CAPTEUR_MM = 36.0        # largeur du capteur, par defaut dans Blender
OBJECTIF_MM = 50.0       # focale de la camera de rendu
MARGE_CADRE = 0.85       # part du cadre que l'objet peut occuper au plus


def analyse(source: str) -> list[str]:
    """Renvoie les motifs refusés d'un programme (liste vide s'il passe l'analyse)."""
    refus: list[str] = []
    for noeud in ast.walk(ast.parse(source)):
        if isinstance(noeud, ast.Import):
            refus += [f"import {a.name}" for a in noeud.names
                      if a.name.split(".")[0] not in IMPORTS_AUTORISES]
        elif isinstance(noeud, ast.ImportFrom):
            if (noeud.module or "").split(".")[0] not in IMPORTS_AUTORISES:
                refus.append(f"import depuis {noeud.module or '?'}")
        elif isinstance(noeud, ast.Name) and noeud.id in NOMS_REFUSES:
            refus.append(f"nom {noeud.id}")
        elif isinstance(noeud, ast.Attribute) and noeud.attr in ATTRIBUTS_REFUSES:
            refus.append(f"attribut {noeud.attr}")
    return refus


def lire_glb(chemin: str | Path) -> dict[str, Any]:
    """Relit l'en-tête d'un fichier GLB : magic, version, puis le chunk JSON du glTF."""
    brut = Path(chemin).read_bytes()
    magic, version, longueur = struct.unpack("<III", brut[:12])
    taille_json, type_chunk = struct.unpack("<II", brut[12:20])
    doc = json.loads(brut[20:20 + taille_json]) if type_chunk == 0x4E4F534A else {}
    return {
        "magic": hex(magic),
        "version": version,
        "octets_declares": longueur,
        "octets_lus": len(brut),
        "asset": doc.get("asset", {}),
        "noeuds": [(n.get("name"), n.get("scale")) for n in doc.get("nodes", [])],
        "maillages": [m.get("name") for m in doc.get("meshes", [])],
        "materials": [m.get("name") for m in doc.get("materials", [])],
        "glb": doc,
    }


def _environnement_reduit(tampon: str) -> dict[str, str]:
    """L'environnement du sous-processus : quelques variables, pas l'héritage complet."""
    return {
        "PATH": os.environ.get("PATH", ""),
        "SYSTEMROOT": os.environ.get("SYSTEMROOT", ""),
        "TEMP": tampon, "TMP": tampon, "HOME": tampon,
        "PYTHONIOENCODING": "utf-8", "PYTHONDONTWRITEBYTECODE": "1",
    }


def verbes(*, env: dict[str, str] | None = None) -> list[str]:
    """Liste les verbes publics de `sand3d`, lus dans un sous-processus.

    Le carnet n'importe jamais `bpy` : importer Blender dans un noyau
    Jupyter est fragile. La liste est donc demandée à un interpréteur
    jetable, qui répond sur une seule ligne.

    `env` fixe l'environnement de cet interpréteur. Par défaut c'est le même
    environnement réduit que celui de l'exécution confinée : la liste décrit
    alors la bibliothèque telle qu'un programme la verra, et non telle qu'elle
    se présente avec un environnement hérité du carnet.
    """
    code = (
        "import sand3d, json\n"
        "noms = sorted(n for n in dir(sand3d) if not n.startswith('_')\n"
        "              and callable(getattr(sand3d, n))\n"
        "              and getattr(getattr(sand3d, n), '__module__', '').startswith('sand3d'))\n"
        "print(json.dumps(noms))\n"
    )
    with tempfile.TemporaryDirectory() as tampon:
        environnement = env if env is not None else _environnement_reduit(tampon)
        fini = subprocess.run([sys.executable, "-c", code], capture_output=True, text=True,
                              encoding="utf-8", errors="replace", timeout=120, check=False,
                              env=environnement, cwd=tampon)
        if fini.returncode != 0:
            return []
        for ligne in fini.stdout.splitlines():
            ligne = ligne.strip()
            if ligne.startswith("["):
                return json.loads(ligne)
    return []


def _sous_processus(programme: Path, sortie: Path, rendre: bool, delai_s: float) -> dict[str, Any]:
    """Lance le runner dans un sous-processus jetable et relit son rapport."""
    with tempfile.TemporaryDirectory() as tampon:
        environnement = _environnement_reduit(tampon)
        commande = [sys.executable, str(Path(__file__).resolve()), str(programme), str(sortie)]
        if rendre:
            commande.append("--render")
        depart = time.time()
        try:
            fini = subprocess.run(
                commande, cwd=tampon, env=environnement, capture_output=True, text=True,
                encoding="utf-8", errors="replace", timeout=delai_s, check=False,
            )
        except subprocess.TimeoutExpired:
            return {"statut": "delai_depasse", "delai_s": delai_s,
                    "s": round(time.time() - depart, 1)}
    rapport = None
    for ligne in fini.stdout.splitlines():
        if ligne.startswith(MARQUEUR_RAPPORT):
            rapport = json.loads(ligne[len(MARQUEUR_RAPPORT):].strip())
    if rapport is None:
        return {"statut": "echec", "code_retour": fini.returncode,
                "s": round(time.time() - depart, 1), "stderr": fini.stderr[-1200:]}
    rapport["s"] = round(time.time() - depart, 1)
    return rapport


def executer(programme: str | Path, sortie: str | Path, *, rendre: bool = True,
             delai_s: float = 180.0) -> dict[str, Any]:
    """Exécute un programme Sand3D (texte ou chemin) de façon isolée.

    Renvoie un rapport : ``statut`` vaut ``ok``, ``refuse_analyse``,
    ``erreur_programme``, ``echec`` ou ``delai_depasse``. En cas de succès, le
    GLB est écrit en ``sortie`` et le rendu à côté (même radical, ``.png``).
    """
    sortie = Path(sortie)
    sortie.parent.mkdir(parents=True, exist_ok=True)
    deja_un_fichier = isinstance(programme, Path) or (
        isinstance(programme, str) and "\n" not in programme and Path(programme).is_file())
    if deja_un_fichier:
        chemin_programme = Path(programme)
        return _sous_processus(chemin_programme, sortie, rendre, delai_s)
    with tempfile.NamedTemporaryFile("w", suffix=".py", prefix="sand3d_",
                                     encoding="utf-8", newline="\n", delete=False) as f:
        f.write(str(programme))
    chemin_programme = Path(f.name)
    try:
        return _sous_processus(chemin_programme, sortie, rendre, delai_s)
    finally:
        chemin_programme.unlink(missing_ok=True)  # copie temporaire du programme, à nous


def _cadre(points: list[Any]) -> tuple[Any, Any]:
    """Position et orientation de la caméra pour que la boîte englobante tienne dans le cadre.

    Ne s'appelle que dans le sous-processus (importe ``mathutils``). La distance
    est résolue coin par coin : pour chacun, la profondeur qui garde sa
    projection dans le champ de la caméra, avec une marge.
    """
    from mathutils import Vector

    centre = Vector((0.0, 0.0, 0.0))
    if points:
        centre = Vector([(min(p[i] for p in points) + max(p[i] for p in points)) / 2
                         for i in range(3)])
    direction = Vector((0.9, -0.9, 0.75)).normalized()  # du centre vers la caméra
    matrice = (-direction).to_track_quat("-Z", "Y").to_matrix()
    droite, haut = matrice.col[0], matrice.col[1]
    demi_champ = (CAPTEUR_MM / 2) / OBJECTIF_MM
    rapport = RESOLUTION[1] / RESOLUTION[0]
    distance = 0.0
    for point in points:
        relatif = point - centre
        distance = max(distance, relatif.dot(direction) + max(
            abs(relatif.dot(droite)) / demi_champ,
            abs(relatif.dot(haut)) / (demi_champ * rapport)) / MARGE_CADRE)
    return centre + direction * max(distance, 0.05), (-direction).to_track_quat("-Z", "Y").to_euler()


def _avertissements(captures: Any) -> list[str]:
    """Avertissements capturés, dédoublonnés avec leur effectif.

    Une bibliothèque peut lever le même avertissement sur chaque pièce : on
    compte au lieu de répéter, pour que la lecture du rapport reste lisible.
    """
    compte: dict[str, int] = {}
    for capture in captures:
        cle = f"{type(capture.message).__name__}: {capture.message}"
        compte[cle] = compte.get(cle, 0) + 1
    return [f"{cle} (x{n})" if n > 1 else cle for cle, n in compte.items()]


def _construire(source: str, sortie: Path, rendre: bool) -> dict[str, Any]:
    """Le cœur du sous-processus : tout ce qui suit importe Blender."""
    import warnings

    import bpy
    import sand3d as s3d
    from mathutils import Vector

    rapport: dict[str, Any] = {
        "statut": "ok", "sand3d": s3d.__version__, "bpy": bpy.app.version_string,
        "avertissements": [], "parties": [], "bbox_mm": None,
    }

    def boites() -> list[Vector]:
        bpy.context.view_layer.update()  # les matrices monde ne valent qu'après évaluation
        return [o.matrix_world @ Vector(v) for o in bpy.data.objects
                if o.type == "MESH" for v in o.bound_box]

    try:
        with warnings.catch_warnings(record=True) as captures:
            warnings.simplefilter("always")
            bpy.ops.wm.read_factory_settings(use_empty=True)
            espace: dict[str, Any] = {"__name__": "programme_sand3d"}
            exec(compile(source, "programme.py", "exec"), espace)  # noqa: S102
            entrees = [nom for nom, valeur in espace.items()
                       if callable(valeur) and getattr(valeur, "__module__", "") == "programme_sand3d"]
            if not entrees:
                raise ValueError("aucune fonction définie dans le programme")
            rapport["point_entree"] = entrees[0]
            racine = espace[entrees[0]]()
            points = boites()
            for o in bpy.data.objects:
                if o.type != "MESH":
                    continue
                coins = [o.matrix_world @ Vector(v) for v in o.bound_box]
                rapport["parties"].append({
                    "nom": o.name,
                    "sommets": len(o.data.vertices),
                    "faces": len(o.data.polygons),
                    "min": [round(min(c[i] for c in coins), 2) + 0.0 for i in range(3)],
                    "max": [round(max(c[i] for c in coins), 2) + 0.0 for i in range(3)],
                })
            if points:
                rapport["bbox_mm"] = [
                    [round(min(p[i] for p in points), 2) + 0.0 for i in range(3)],
                    [round(max(p[i] for p in points), 2) + 0.0 for i in range(3)],
                ]
            rapport["unites"] = s3d.units()
            rapport["facettes"] = s3d.facets()
            debut = time.time()
            s3d.export(racine, str(sortie))
            rapport["export_s"] = round(time.time() - debut, 3)
            rapport["glb_octets"] = sortie.stat().st_size

            if rendre:
                bpy.ops.wm.read_factory_settings(use_empty=True)
                bpy.ops.import_scene.gltf(filepath=str(sortie))
                scene = bpy.context.scene
                camera = bpy.data.objects.new("camera", bpy.data.cameras.new("camera"))
                scene.collection.objects.link(camera)
                camera.data.lens = OBJECTIF_MM
                camera.location, camera.rotation_euler = _cadre(boites())
                scene.camera = camera
                scene.render.engine = "BLENDER_WORKBENCH"
                scene.render.resolution_x, scene.render.resolution_y = RESOLUTION
                scene.render.resolution_percentage = 100
                scene.render.filepath = str(sortie.with_suffix(".png"))
                debut = time.time()
                bpy.ops.render.render(write_still=True)
                rapport["rendu_s"] = round(time.time() - debut, 2)
        rapport["avertissements"] = _avertissements(captures)
    except Exception as exc:  # noqa: BLE001 - le programme est non fiable : on rapporte, on ne propage pas
        rapport["statut"] = "erreur_programme"
        rapport["erreur"] = f"{type(exc).__name__}: {exc}"
        cadre = exc.__traceback__
        ligne = None
        while cadre is not None:
            if cadre.tb_frame.f_code.co_filename == "programme.py":
                ligne = cadre.tb_lineno
            cadre = cadre.tb_next
        rapport["ligne"] = ligne
    return rapport


def principal(argv: list[str] | None = None) -> int:
    """Entrée du sous-processus."""
    arguments = sys.argv[1:] if argv is None else argv
    programme, sortie = Path(arguments[0]), Path(arguments[1])
    rendre = "--render" in arguments
    source = programme.read_text(encoding="utf-8")
    refus = analyse(source)
    if refus:
        rapport: dict[str, Any] = {"statut": "refuse_analyse", "motifs": refus}
    else:
        rapport = _construire(source, sortie, rendre)
    print(MARQUEUR_RAPPORT, json.dumps(rapport, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(principal())
