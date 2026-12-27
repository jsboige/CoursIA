#!/usr/bin/env python3
"""La racine de lac RESIDENTE dans l'invite WSL (`--guest-root`).

Pourquoi cette racine existe (mesure du 15/12, #32283) : le chemin
d'ecriture que `lean.exe` doit produire depasse le plafond mesure sur cet
hote. Le plafond est **249 caracteres** (mesure, pas doctrine) et
`lean.exe` n'est pas `longPathAware`. La forme physique Windows d'un lac de
ce depot (`D:/CoursIA-2-wt/<pr>/.../differential_lean`) depasse ce plafond ;
passer par `/mnt/d` ne le raccourcit pas -- le prefixe `/mnt/d/` (7
caracteres) remplace `d:/` (3) et ALLONGE le chemin. La seule forme qui
reste sous le plafond est une racine **residente de l'invite** : mesure du
15/12 sur `/home/jesse/diff-build/differential_lean`, le chemin d'ecriture
le plus long vaut **92 caracteres** (marge 157).

Le contrat, en cinq points :

1. **FORME POSIX** : la racine est un chemin de l'invite
   (`/home/<user>/<dir>`), jamais un chemin hote. `normalize_guest_root`
   refuse toute forme Windows, toute forme relative, toute remontee et
   la forme UNC (`//serveur/partage`).

2. **CLE D'EPINGLAGE SUR LA FORME POSIX** : la cle du registre
   `backends.json` est la forme POSIX de la racine, **verbatim** (ni
   resolue, ni abaissee : POSIX distingue la casse). Les deux espaces de
   cles sont disjoints **par la forme** : la cle invite commence par un
   `/` simple, une cle native de l'hote ou vit l'invite commence par une
   lettre de lecteur (`d:/...`), et la forme UNC est refusee des deux
   cotes. La cle POSIX ne peut donc pas tomber sur un epinglage
   existant. **Aucune bascule n'est demandee** -- ni `--repin`, ni purge
   de cache -- et les pivots natifs restent intouches (le cache chaud
   natif n'est ni lu ni ecrit par ce chemin).

3. **LE CODE ATTESTE EST CELUI DE LA TETE** : l'organe materialise les
   sources *trackees* de la tete dans la racine invite (`git archive` de la
   tete, extraction dans l'invite). Sans cette synchronisation, l'organe
   construirait un arbre residue et attesterait un vert qui ne porte pas
   sur la PR -- un faux vert.

4. **AUCUNE SUPPRESSION DANS L'INVITE** : la synchronisation ECRIT par
   dessus les fichiers trackees ; elle ne supprime rien (un fichier retire
   par la tete reste sur place). La racine invite appartient a
   l'exploitant : la preparer (lac + `.lake/packages` chaud) est son geste,
   et le diagnostic nomme ce qui manque quand il manque.

5. **LE BUILD PASSE PAR L'ORGANE** : `lean_exec.py run --guest-cwd
   <racine>` -- jamais une invocation directe de `lake build` (garde
   `check_lake_direct_invocation.py`).

Ce module ne decide rien : il normalise, il sonde, il synchronise, il
mesure. La DECISION du backend reste dans `lean_exec_command.py`, et
l'ecriture de l'epinglage reste dans `lean_exec.py`.
"""

from __future__ import annotations

import os
import posixpath
import shlex
import subprocess
import tempfile
from pathlib import Path

#: Plafond d'ecriture mesure sur cet hote (`lean.exe` n'est pas
#: `longPathAware`). La valeur est MESUREE, pas supposee : voir
#: `scripts/lean/attest_local_build.py` (`LEAN_WRITE_MAX_PATH`).
LEAN_WRITE_MAX_PATH = 249

#: Le nom du binaire WSL. La commande passe par l'utilisateur de session
#: (le `bash -lc` voit `~/.elan/bin`), comme le backend `wsl` de
#: `lean_exec.py`.
WSL_EXE = "wsl.exe"


class GuestRootError(ValueError):
    """Racine invite refusable : forme non POSIX, relative, ou remontee."""


class GuestRoot:
    """La racine d'un lac RESIDENT dans l'invite.

    Ce n'est pas un `Path` hote : c'est une forme POSIX, celle que
    l'invite comprend. Le `str()` de cet objet est cette forme -- c'est
    elle qui sert de cle d'epinglage, de racine d'arbre au lease et de
    repertoire de travail de l'enfant (`wsl --cd`).
    """

    __slots__ = ("posix",)

    def __init__(self, posix: str) -> None:
        self.posix = normalize_guest_root(posix)

    def __str__(self) -> str:
        return self.posix

    def __repr__(self) -> str:
        return "GuestRoot({!r})".format(self.posix)

    def __eq__(self, other: object) -> bool:
        return isinstance(other, GuestRoot) and other.posix == self.posix

    def __hash__(self) -> int:
        return hash(self.posix)


def normalize_guest_root(raw: str) -> str:
    """Normalise une racine invite en FORME POSIX.

    Refuse : le vide, une forme relative, une forme Windows (`C:/...`,
    `\\\\serveur\\partage`), une remontee (`..`) et un chemin qui n'est pas
    absolu. La casse est PRESERVEE : POSIX est sensible a la casse, et
    l'epinglage doit distinguer deux racines qui ne diffèrent que par elle.

    Fonction **pure** : ni disque, ni processus, ni horloge.
    """
    text = str(raw or "").strip()
    if not text:
        raise GuestRootError("racine invite vide")
    if "\\" in text:
        raise GuestRootError(
            "racine invite en forme Windows : {} -- une racine invite est "
            "un chemin POSIX de l'invite (/home/<user>/<dir>)".format(text)
        )
    if len(text) > 1 and text[1] == ":":
        # `C:/...` : la forme Windows a barre oblique ausi -- la detecter
        # sur la lettre de lecteur, sinon le refus dirait "relative".
        raise GuestRootError(
            "racine invite en forme Windows : {} -- une racine invite est "
            "un chemin POSIX de l'invite (/home/<user>/<dir>)".format(text)
        )
    if not text.startswith("/"):
        raise GuestRootError(
            "racine invite relative : {} -- une racine invite est un chemin "
            "POSIX ABSOLU de l'invite (/home/<user>/<dir>)".format(text)
        )
    if text.startswith("//"):
        # `//serveur/partage` : POSIX laisse la forme UNC telle quelle, et
        # c'est exactement la forme d'une cle native UNC sur l'hote
        # (`\\serveur\partage` -> `//serveur/partage`). La refuser garde les
        # deux espaces de cles disjoints par la FORME, sur tout hote.
        raise GuestRootError(
            "racine invite en forme UNC : {} -- une racine invite est un "
            "chemin POSIX de l'invite (/home/<user>/<dir>)".format(text)
        )
    if ".." in text.split("/"):
        # La remontee est refusee AVANT normalisation : `/home/jesse/../etc`
        # se normalise en `/etc`, qui est absolu mais n'est pas la racine
        # demandee. La forme demandee est la forme executee.
        raise GuestRootError(
            "racine invite avec remontee : {}".format(text)
        )
    normalized = posixpath.normpath(text)
    if normalized == "/":
        raise GuestRootError(
            "racine invite racine de l'invite : {} -- la racine doit "
            "porter le lac".format(text)
        )
    return normalized


def guest_lake_key(root: str) -> str:
    """La CLE d'epinglage d'une racine invite : sa forme POSIX normalisee.

    Elle ne peut pas tomber sur une cle native : les deux espaces sont
    disjoints **par la forme** -- la cle invite commence par un `/`
    simple (la forme UNC est refusee a la normalisation) et une cle
    native de l'hote ou vit l'invite commence par une lettre de lecteur.
    Une racine invite n'est donc jamais en conflit d'epinglage avec un
    lac natif -- d'ou l'absence de `--repin` et de purge (le point 2 du
    contrat).

    Fonction **pure**.
    """
    return normalize_guest_root(root)


def guest_lake_root(base: str, lake: dict) -> str:
    """Racine invite du lac sous une base commune ``--guest-base``.

    Le ``project-path`` du manifeste reste intact sous la base : deux lacs
    d'une meme PR recoivent donc deux racines, deux epinglages et deux
    caches distincts. La normalisation preserve les refus de forme POSIX
    (une remontee ``..`` du ``project-path`` est refusee comme celle de la
    base).
    """
    project_path = str(lake["project-path"]).replace("\\", "/").strip("/")
    return normalize_guest_root(
        normalize_guest_root(base) + "/" + project_path)


def check_guest_roots(roots: dict[str, str], limit: int) -> dict:
    """Sonde et mesure chaque racine ; un manque n'est ni partage ni masque.

    Rend `cache_check` (une entree par lac), `guest_write_paths` (une
    mesure par lac), et le verdict `ok`/`reason` sur l'ENSEMBLE : une seule
    racine absente ou trop longue suffit a refuser.
    """
    checks = []
    measures = []
    mauvais = []
    for name, root in roots.items():
        probe = probe_guest_root(root)
        measure = measure_guest_write_path(root)
        checks.append({
            "lake": name, "ok": bool(probe.get("ok")),
            "reason": probe.get("reason", ""),
            "checks": ["invite:racine", "invite:lakefile",
                       "invite:lean-toolchain", "invite:packages"],
            "pivot": None, "guest_root": root,
            "toolchain": probe.get("toolchain_version", ""),
        })
        measures.append({"lake": name, "guest_root": root, **measure})
        if not probe.get("ok"):
            mauvais.append("{} ({})".format(name, probe.get("reason", "")))
        elif not measure.get("within_limit"):
            mauvais.append("{} (chemin d'ecriture mesure {} caracteres, "
                           "plafond {})".format(
                               name, measure.get("longest"), limit))
    return {
        "cache_check": checks,
        "guest_write_paths": measures,
        "ok": not mauvais,
        "reason": (
            "racines invitees pretes, chemins d'ecriture sous le plafond "
            "de {} caracteres".format(limit) if not mauvais
            else "racine invite inutilisable : " + ", ".join(mauvais)),
    }


def _mesure(mesure: dict) -> dict:
    """Une mesure de chemin d'ecriture, sous les memes cles partout."""
    return {
        "lake": mesure.get("lake", ""),
        "guest_root": mesure.get("guest_root") or mesure.get("root", ""),
        "longest": int(mesure.get("longest") or 0),
        "path": mesure.get("longest_path") or mesure.get("path", ""),
        "limit": LEAN_WRITE_MAX_PATH,
        "headroom": int(mesure.get("headroom", LEAN_WRITE_MAX_PATH)),
        "within_limit": bool(mesure.get("within_limit")),
    }


def guest_measurements(payload: dict) -> list[dict]:
    """Les mesures de chemin d'ecriture **par lac** d'une charge d'attestation.

    Deux formes de charge : le dry-run porte `guest_write_paths` (une mesure
    par lac, avant tout build) ; le run reel porte la mesure dans chaque
    build. Les deux sont rendues de la meme facon : une entree par lac.
    """
    mesures: list[dict] = []
    for mesure in payload.get("guest_write_paths") or []:
        mesures.append(_mesure(mesure))
    for build in payload.get("builds") or []:
        mesure = build.get("guest_write_path") or {}
        if not mesure:
            continue
        mesures.append(_mesure({**mesure,
                                "lake": build.get("lake"),
                                "guest_root": build.get("guest_root")}))
    return mesures


def render_guest_measure(mesure: dict) -> str:
    """Une ligne de mesure, nommant le lac et sa racine invite."""
    return ("[ATTEST] mesure lac {} : racine invite `{}` -- chemin "
            "d'ecriture le plus long {} caracteres (plafond {}, marge {})".format(
                mesure.get("lake", "?"), mesure.get("guest_root", ""),
                mesure.get("longest", 0), mesure.get("limit", LEAN_WRITE_MAX_PATH),
                mesure.get("headroom", 0)))


def guest_shell(script: str, *, timeout: float = 120.0) -> tuple[int, str, str]:
    """Execute un script dans l'invite et rend (rc, stdout, stderr).

    Le script passe par l'ENTREE STANDARD de `bash -ls`, jamais par
    `-c` : `wsl.exe` reconstruit sa ligne de commande en JOIGNANT ses
    arguments, et le shell exterieur de l'invite developpe alors les
    `$...` du script AVANT que bash ne le voie (mesure du 15/12 : un
    script passe par `-c` perdait sa variable `root`, et la sonde rendait
    une racine absente). Par l'entree standard, le script arrive intact
    et c'est bash qui le developpe.

    Le `-l` garde le shell de session : c'est lui qui voit `~/.elan/bin`
    (mesure po-2026, meme raison que le backend `wsl` de `lean_exec.py`).
    """
    try:
        proc = subprocess.run(
            [WSL_EXE, "--", "bash", "-ls"],
            input=script.encode("utf-8"),
            capture_output=True,
            timeout=timeout,
            creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0),
        )
    except (OSError, subprocess.SubprocessError) as exc:
        return 127, "", "invite injoignable : {}".format(exc)
    return (
        proc.returncode,
        (proc.stdout or b"").decode("utf-8", errors="replace"),
        (proc.stderr or b"").decode("utf-8", errors="replace"),
    )


#: Le SONDE d'une racine invite. Elle rend l'ETAT, jamais un verdict : les
#: faits sont nommes un par un, l'appelant en tire la consequence.
_PROBE_SCRIPT = r"""
root={root}
if [ ! -d "$root" ]; then
  echo "state=absent"
  exit 3
fi
echo "state=present"
if [ -f "$root/lakefile.lean" ] || [ -f "$root/lakefile.toml" ]; then
  echo "lakefile=1"
else
  echo "lakefile=0"
fi
if [ -f "$root/lean-toolchain" ]; then
  echo "toolchain=1"
  echo "toolchain_version=$(head -n 1 "$root/lean-toolchain" | tr -d '\r')"
else
  echo "toolchain=0"
fi
if [ -d "$root/.lake/packages" ]; then
  echo "packages=1"
  echo "packages_count=$(ls -1 "$root/.lake/packages" 2>/dev/null | wc -l | tr -d ' ')"
else
  echo "packages=0"
  echo "packages_count=0"
fi
if [ -d "$root/.lake/build" ]; then
  echo "build=1"
else
  echo "build=0"
fi
"""


def probe_guest_root(root: str, *, timeout: float = 60.0) -> dict:
    """Sonde une racine invite : elle existe ? porte-t-elle un lac ? un
    toolchain ? des paquets ?

    Rend un dict de faits (`state`, `lakefile`, `toolchain`, `packages`,
    `build`, ...) et un `reason` nomme quand un etat manque. Ne leve pas :
    le manque est un etat, pas une exception.
    """
    try:
        normalized = normalize_guest_root(root)
    except GuestRootError as exc:
        return {"ok": False, "state": "refuse", "reason": str(exc)}
    script = _PROBE_SCRIPT.format(root=shlex.quote(normalized))
    rc, out, err = guest_shell(script, timeout=timeout)
    facts: dict = {"ok": False, "root": normalized, "rc": rc}
    for line in out.splitlines():
        if "=" in line:
            key, _, value = line.partition("=")
            facts[key.strip()] = value.strip()
    if rc != 0 or facts.get("state") != "present":
        facts["state"] = facts.get("state") or "absent"
        facts["reason"] = (
            "racine invite absente ou injoignable : {} ({})".format(
                normalized, (err or out).strip()[:200])
        )
        return facts
    manques = []
    if facts.get("lakefile") != "1":
        manques.append("lakefile.lean/lakefile.toml")
    if facts.get("toolchain") != "1":
        manques.append("lean-toolchain")
    if facts.get("packages") != "1":
        manques.append(".lake/packages (cache chaud)")
    if manques:
        facts["reason"] = (
            "racine invite {} prete a moitie : il manque {}".format(
                normalized, ", ".join(manques))
        )
        return facts
    facts["ok"] = True
    facts["reason"] = "racine invite prete"
    return facts


#: La MESURE du chemin d'ecriture le plus long, mesure DANS l'invite.
#: C'est la forme physique qui decide (le `subst` ne raccourcit pas
#: l'ecriture), donc la mesure se fait sur place, pas par prediction.
#: Le chemin mesure est celui des ARTEFACTS (`.lake/build`) : c'est la
#: que Lean ecrit. Les paquets sont des liens vers un cache deja construit,
#: ils se lisent, ils ne s'ecrivent pas.
_MEASURE_SCRIPT = r"""
root={root}
find "$root/.lake/build" -mindepth 1 2>/dev/null | awk '
  length($0) > m {{ m = length($0); p = $0 }}
  END {{ print "longest=" m; print "longest_path=" p }}
'
"""


def measure_guest_write_path(root: str, *, timeout: float = 60.0) -> dict:
    """Mesure, DANS l'invite, le chemin le plus long que l'invite porte
    sous la racine -- la grandeur contre laquelle le plafond de 249
    caracteres se compare.

    Fonction d'EFFET : elle mesure, elle ne decide pas.
    """
    try:
        normalized = normalize_guest_root(root)
    except GuestRootError as exc:
        return {"ok": False, "reason": str(exc)}
    script = _MEASURE_SCRIPT.format(root=shlex.quote(normalized))
    rc, out, err = guest_shell(script, timeout=timeout)
    facts: dict = {"ok": rc == 0, "root": normalized}
    for line in out.splitlines():
        if "=" in line:
            key, _, value = line.partition("=")
            facts[key.strip()] = value.strip()
    try:
        facts["longest"] = int(facts.get("longest") or 0)
    except ValueError:
        facts["longest"] = 0
    facts["headroom"] = LEAN_WRITE_MAX_PATH - int(facts["longest"])
    facts["within_limit"] = int(facts["longest"]) <= LEAN_WRITE_MAX_PATH
    if rc != 0:
        facts["reason"] = "mesure impossible : {}".format((err or out).strip()[:200])
    return facts


def archive_head_sources(repo_root: Path, head: str, project_path: str,
                         *, timeout: float = 180.0) -> dict:
    """Archive les sources TRACKEES d'un lac a la tete donnee.

    L'archive est produite par `git archive` : elle ne contient que ce que
    git suit (jamais `.lake`, jamais un artefact). Elle est la MATIERE de
    la synchronisation dans l'invite.

    Rend `ok`, le chemin du fichier d'archive (a retirer par l'appelant --
    un fichier nomme, jamais une arborescence) et sa taille.
    """
    tmp_dir = tempfile.mkdtemp(prefix="attest-guest-src-")
    tar_path = Path(tmp_dir) / "sources.tar"
    proc = subprocess.run(
        ["git", "-C", str(repo_root), "archive", "--format=tar",
         "-o", str(tar_path), "{}:{}".format(head, project_path)],
        capture_output=True, text=True, encoding="utf-8",
        errors="replace", timeout=timeout,
    )
    if proc.returncode != 0:
        return {
            "ok": False,
            "reason": (
                "git archive de la tete {} ({}) a echoue (rc={}) : {} -- "
                "la tete est-elle presente dans le clone ? "
                "`git fetch origin pull/<pr>/head`".format(
                    head[:12], project_path, proc.returncode,
                    (proc.stderr or proc.stdout or "").strip()[:200])
            ),
        }
    return {"ok": True, "path": str(tar_path),
            "bytes": tar_path.stat().st_size}


def sync_guest_sources(repo_root: Path, head: str, project_path: str,
                       guest_root: str, *, timeout: float = 300.0) -> dict:
    """Materjalise dans l'invite les sources trackees de la tete.

    L'archive est produite sur l'hote, puis extraite dans l'invite par
    `tar` ; l'invite la lit par `wslpath` (le chemin `/mnt/...` n'est
    employe qu'a la LECTURE de l'archive : le build, lui, se fait dans
    l'invite, sur la racine courte). L'extraction ECRIT par-dessus les
    fichiers trackees ; elle ne supprime rien.

    Rend `ok`, le nombre d'octets deposes, et une raison nommee en cas
    d'echec.
    """
    try:
        normalized = normalize_guest_root(guest_root)
    except GuestRootError as exc:
        return {"ok": False, "reason": str(exc)}
    archive = archive_head_sources(repo_root, head, project_path,
                                   timeout=timeout)
    if not archive.get("ok"):
        return archive
    try:
        script = (
            "set -e\n"
            "tar -xf \"$(wslpath {host})\" -C {root}\n"
            "echo SYNC_OK\n"
        ).format(host=shlex.quote(archive["path"]),
                 root=shlex.quote(normalized))
        rc, out, err = guest_shell(script, timeout=timeout)
        if rc != 0:
            return {
                "ok": False,
                "reason": (
                    "extraction des sources dans la racine invite {} a echoue "
                    "(rc={}) : {}".format(
                        normalized, rc, (err or out).strip()[:200])
                ),
            }
        return {
            "ok": True,
            "root": normalized,
            "bytes": archive["bytes"],
            "project_path": project_path,
            "head": head,
        }
    finally:
        # Le fichier d'archive est un fichier NOMME : il se retire, il ne
        # se supprime pas en cascade.
        try:
            os.unlink(archive["path"])
        except OSError:
            pass
