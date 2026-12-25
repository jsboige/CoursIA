"""Index exact de l'environnement Lean -- oracle d'admission (#31082).

`prover/lemma_admission.py` confirme un nom de lemme par deux sources qui
lisent le **texte** des sources : les `.lean` du projet, puis l'index statique
de Mathlib (`scripts/lean/mathlib_decl_index.py`). Ces sources sont une
sous-approximation de ce que Lean sait : l'index statique range les noms
**sans leur espace de noms** (`mem_univ`, jamais `Finset.mem_univ`) et ne voit
ni le cœur de Lean, ni les constructeurs, ni les projections de structure, ni
les alias. Mesure du 07/12 : sur 22 vrais noms, 4 confirmés, 18 manqués. Une
admission qui refuserait sur leur silence refuserait `Nat.add_zero`,
`Eq.refl` et `Finset.mem_univ`.

Seul l'environnement de Lean lui-même est exact : `env.constants`, 795 212
constantes après `import Mathlib` (toolchain v4.33.0, 07/12). Cet organe
l'écrit **une fois** dans un fichier hors dépôt, sous une clé
`(toolchain, révision de Mathlib)` ; l'admission le consulte ensuite par un
simple test d'appartenance.

## Option retenue : A (index d'environnement construit hors dépôt)

La question ouverte par #31082 était de choisir entre deux formes :

* **Option A** -- cet organe : un vidage, hors dépôt, construit à la demande et
  rattaché à une clé `(toolchain, révision Mathlib)`. L'admission le lit sans
  Lean, en millisecondes.
* **Option B** -- une sonde `lake env lean` par tour du SearchAgent sur le
  chemin de sonde existant (`lean_exec.py`). Le coût est celui de l'import de
  Mathlib, ~98 s par appel d'après la note de `_search_via_lsp` -- il domine
  le tour et se paierait à chaque nom, pour un résultat identique.

A gagne : coût payé une fois par clé, lecture hors Lean, et une clé qui **périme**
explicitement (toolchain ou Mathlib changés -> l'oracle n'est plus consulté,
l'admission retombe sur l'étiquette `[unconfirmed name]`, jamais sur un refus
fondé sur un index périmé).

## Ce que l'organe ne fait pas

Il ne décide pas d'un refus : il fournit un ensemble de noms. La doctrine de
l'absence de verdict (#24581) est tenue par l'appelant -- vidage absent, vide,
illisible ou d'une autre clé = pas d'oracle, donc pas de refus.

## Construction

    python scripts/lean/lean_environment_index.py \
        --lake-root MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/grothendieck_lean

L'écriture passe par `scripts/lean/lean_exec.py` (#15666) : l'appelant nouveau
n'épingle pas un lac dans son dos (l'organe y répond, `--backend auto` lit
l'épingle du lake et échoue proprement si elle est absente pour un backend
disputé). Le vidage écrit nom par nom : une concaténation unique
(`String.intercalate`) sur 795 212 noms a dépassé 590 s (07/12, cause non
établie).

La sonde s'exécute à l'**élaboration** (`lake env lean <sonde>`) : `run_cmd`
tourne alors, et `lean --run` n'est pas utilisé. Mesure fondatrice du 08/12 :
avec `--run`, un vidage **complet** était rendu avec un code de sortie 1 (pas
de `main` à exécuter) — le code de sortie ne prouvait donc rien sur l'artefact.
`dump_integrity` juge l'artefact : l'en-tête annonce N constantes, le fichier
doit en porter exactement N ; c'est ce que le manifeste écrit (`complete`).

Le fichier vit hors dépôt (`%LOCALAPPDATA%/CoursIA/lean-environment-index/`) :
au-delà de 512 Ko il ne peut pas être un artefact de dépôt, et le chemin est
cité dans le corps de la PR (#31082).

    1.0.0 (08/12/2026) -- creation, option A de #31082.
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import time
from pathlib import Path
from typing import Callable, Optional

SCRIPT_VERSION = "1.0.0"

#: Variable d'environnement qui designe l'index a lire (consommateur).
INDEX_ENV_VAR = "LEAN_ENVIRONMENT_INDEX_PATH"

#: Nom du fichier de noms, sous le repertoire de la cle.
NAMES_FILE = "env_names.txt"

#: Nom du manifeste, sous le repertoire de la cle.
MANIFEST_FILE = "manifest.json"

#: En-tete ecrit par la sonde Lean : le nombre de constantes, puis un nom par
#: ligne. Le lecteur le reconnait a ce prefixe et le saute.
HEADER_PREFIX = "-- constants:"

#: Timeout par defaut du vidage. Mesure du 07/12 : 18 s a 276 s selon l'appel
#: (cause de l'ecart non etablie), sur un lac deja construit.
DEFAULT_TIMEOUT_S = 900.0

_PROBE_TEMPLATE = """import Lean
import Mathlib

open Lean Elab Command in
run_cmd do
  let env ← liftCoreM getEnv
  let names := env.constants.toList.map (fun (n, _) => n.toString)
  let out ← IO.FS.Handle.mk __OUT_LITERAL__ .write
  out.putStr s!"-- constants: {names.length}\\n"
  for n in names do
    out.putStr n
    out.putStr "\\n"
  out.flush
"""


def repo_root_from_script() -> Path:
    """Racine du depot, depuis le CHEMIN DU SCRIPT (jamais le cwd).

    Les scripts de `scripts/lean/` vivent a deux niveaux sous la racine : un
    appel depuis un worktree resout donc le worktree, pas le clone principal.
    """
    return Path(__file__).resolve().parents[2]


def default_index_dir() -> Path:
    """Repertoire des index : hors depot, sous le profil de l'agent."""
    base = os.environ.get("LOCALAPPDATA") or str(Path.home() / ".local" / "share")
    return Path(base) / "CoursIA" / "lean-environment-index"


def read_toolchain(lake_root: Path) -> Optional[str]:
    """Contenu de `lean-toolchain` du lac, ou None s'il est absent."""
    candidate = Path(lake_root) / "lean-toolchain"
    try:
        text = candidate.read_text(encoding="utf-8").strip()
    except OSError:
        return None
    return text or None


def read_mathlib_rev(lake_root: Path) -> Optional[str]:
    """Revision epinglee de Mathlib dans le manifeste du lac, ou None.

    Meme lecture que `scripts/lean/mathlib_decl_index.py::read_pinned_rev` :
    la cle du manifeste est `packages[].name == "mathlib"`.
    """
    root = Path(lake_root).resolve()
    for candidate in (root / "lake-manifest.json",
                      root / ".lake" / "lake-manifest.json"):
        if not candidate.is_file():
            continue
        try:
            data = json.loads(candidate.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            continue
        for package in data.get("packages", []):
            if package.get("name") == "mathlib":
                return package.get("rev")
    return None


def _sanitize(text: str) -> str:
    """Fragment de nom de fichier : alphanumeriques, point, tiret, souligne."""
    return "".join(char if (char.isalnum() or char in "._-") else "-"
                   for char in text)


def index_key(toolchain: Optional[str], mathlib_rev: Optional[str]) -> str:
    """Cle d'un index : le couple (toolchain, revision Mathlib).

    Un index dont la cle ne correspond plus au lac n'est **pas** consulte :
    c'est ce qui rend un oracle perime inoffensif. Sans Mathlib epingle, la
    part de revision vaut `local` -- deux lacs sans manifeste ne partagent
    donc pas leur index, ce qui est le comportement sur.
    """
    tool = _sanitize(toolchain or "unknown-toolchain")
    rev = _sanitize((mathlib_rev or "local")[:12])
    return f"{tool}__{rev}"


def lake_key(lake_root: Path) -> str:
    """Cle du lac : `index_key` de son `lean-toolchain` et de son manifeste."""
    return index_key(read_toolchain(lake_root), read_mathlib_rev(lake_root))


def names_path(index_dir: Path, key: str) -> Path:
    """Chemin du fichier de noms pour une cle donnee."""
    return Path(index_dir) / key / NAMES_FILE


def manifest_path(index_dir: Path, key: str) -> Path:
    """Chemin du manifeste pour une cle donnee."""
    return Path(index_dir) / key / MANIFEST_FILE


def lean_string_literal(value: str) -> str:
    """Chaine Lean litterale d'un chemin hote.

    Les antislashs Windows sont echappes : sans cela, `D:\\Dev` deviendrait
    `D:\\Dev` interprete (`\\D` n'etant pas une sequence valide, Lean refuse
    le littéral). Les guillemets et antislashs sont les deux seuls caracteres
    a proteger.
    """
    body = value.replace("\\", "\\\\").replace('"', '\\"')
    return f'"{body}"'


def probe_source(out_path: Path) -> str:
    """Source Lean qui ecrit `env.constants` dans `out_path`, un nom par ligne."""
    return _PROBE_TEMPLATE.replace("__OUT_LITERAL__",
                                   lean_string_literal(str(out_path)))


def read_names(path: Path) -> set:
    """Ensemble des noms d'un vidage, en sautant l'en-tete.

    Un fichier absent ou vide rend un ensemble vide : l'appelant le traite
    comme « pas d'oracle », jamais comme « rien n'existe ».
    """
    names: set = set()
    try:
        with Path(path).open("r", encoding="utf-8", errors="replace") as handle:
            for line in handle:
                line = line.rstrip("\r\n")
                if not line or line.startswith(HEADER_PREFIX):
                    continue
                names.add(line)
    except OSError:
        return set()
    return names


def lean_exec_path() -> Path:
    """Chemin de l'organe d'execution confinee, dans le meme depot."""
    return repo_root_from_script() / "scripts" / "lean" / "lean_exec.py"


def lean_exec_argv(lake_root: Path, payload: list[str],
                   *options: str) -> list[str]:
    """Argv complet : l'organe canonique, ses options, puis la commande.

    `payload` decrit la commande que **L'ORGANE** lancera apres `--` ; ce
    n'est jamais un argv execute ici. La fonction construit elle-meme le
    chemin de l'organe, ce qui la designe comme conducteur aupres de la garde
    `check_lake_direct_invocation.py` : un jeton `lake` passe EN ARGUMENT
    DIRECT est un payload confine, alors que le meme jeton concatene a une
    liste locale (``argv += [...]``) se lit comme une voie directe -- defaut
    mesure sur la CI du 08/12.
    """
    return [sys.executable, str(lean_exec_path()), "run",
            "--cwd", str(lake_root), *options, "--", *payload]


def build_argv(lake_root: Path, probe_file: Path, timeout_s: float,
               caller: str, backend: str = "auto",
               stdout_file: Optional[Path] = None,
               stderr_file: Optional[Path] = None,
               wait_s: float = 0.0) -> list[str]:
    """Commande `lean_exec run` qui execute la sonde dans le lac.

    `--cwd` porte le lac : l'organe y cherche le lakefile et y lit l'epingle
    de backend. `--stdout-file`/`--stderr-file` sont obligatoires sous
    Windows : l'enfant confine n'herite pas le stdout du grand-pere (#15666
    case 1), donc sans ces fichiers la sortie de la sonde serait perdue.
    """
    options = ["--timeout", f"{timeout_s:g}",
               "--caller", caller,
               "--backend", backend,
               "--json"]
    if wait_s:
        options += ["--wait", f"{wait_s:g}"]
    if stdout_file is not None:
        options += ["--stdout-file", str(stdout_file)]
    if stderr_file is not None:
        options += ["--stderr-file", str(stderr_file)]
    return lean_exec_argv(lake_root,
                          ["lake", "env", "lean", str(probe_file)],
                          *options)


def _default_runner(argv: list[str], cwd: Path) -> dict:
    """Lance `argv`, rend un dict avec `exit_code`, `seconds`, `tail`."""
    started = time.time()
    try:
        completed = subprocess.run(
            argv, cwd=str(cwd), capture_output=True, text=True,
            encoding="utf-8", errors="replace", timeout=None)
        tail = (completed.stdout or "")[-800:] + (completed.stderr or "")[-800:]
        code = completed.returncode
    except OSError as exc:  # organe absent : un etat nomme, pas un crash
        return {"exit_code": -1, "seconds": round(time.time() - started, 3),
                "tail": f"{type(exc).__name__}: {exc}"}
    return {"exit_code": code, "seconds": round(time.time() - started, 3),
            "tail": tail}


def dump_integrity(path: Path) -> dict:
    """Ce que le vidage PROUVE de lui-meme, sans faire confiance au code de sortie.

    Un vidage est complet quand son en-tete annonce N constantes et que le
    fichier porte exactement N noms. Le controle a deux membres parce que
    chacun attrape un echec different : le compte attrape une ecriture
    interrompue, l'en-tete attrape un fichier etranger.

    Mesure fondatrice (08/12) : un `lean --run` rendait 1 apres avoir ecrit un
    vidage complet -- `run_cmd` s'execute a l'elaboration, puis `--run` cherche
    un `main` absent. Le code de sortie ne prouvait donc rien sur l'artefact.
    """
    header = None
    names = 0
    try:
        with Path(path).open("r", encoding="utf-8", errors="replace") as handle:
            for line in handle:
                line = line.rstrip("\r\n")
                if not line:
                    continue
                if header is None and line.startswith(HEADER_PREFIX):
                    try:
                        header = int(line.split(":", 1)[1].strip())
                    except ValueError:
                        header = None
                    continue
                names += 1
    except OSError:
        return {"header": None, "names": 0, "complete": False}
    return {"header": header, "names": names,
            "complete": header is not None and header > 0 and header == names}


def build_index(lake_root: Path, index_dir: Optional[Path] = None,
                timeout_s: float = DEFAULT_TIMEOUT_S, backend: str = "auto",
                caller: str = "lean-environment-index",
                runner: Optional[Callable[[list[str], Path], dict]] = None,
                keep_probe: bool = False, wait_s: float = 0.0) -> dict:
    """Construit le vidage, ecrit le manifeste et rend ce manifeste.

    `runner` est injectable : les tests verifient l'ecriture, le manifeste et
    la cle sans Lean. En production, l'organe passe par `lean_exec.py`.

    Le manifeste est ecrit **apres** le vidage, jamais avant : un manifeste
    present est donc la preuve qu'un vidage a abouti, et le lecteur peut s'y
    fier pour la cle.
    """
    lake_root = Path(lake_root)
    index_dir = Path(index_dir) if index_dir is not None else default_index_dir()
    toolchain = read_toolchain(lake_root)
    mathlib_rev = read_mathlib_rev(lake_root)
    key = index_key(toolchain, mathlib_rev)
    out_path = names_path(index_dir, key)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    # Un vidage tronque d'une construction precedente ne doit pas etre lu
    # comme un oracle : il est efface avant l'ecriture.
    if out_path.exists():
        out_path.unlink()
    probe_file = out_path.parent / "probe.lean"
    probe_file.write_text(probe_source(out_path), encoding="utf-8", newline="\n")
    stdout_file = out_path.parent / "stdout.txt"
    stderr_file = out_path.parent / "stderr.txt"
    argv = build_argv(lake_root, probe_file, timeout_s, caller, backend,
                      stdout_file, stderr_file, wait_s)
    runner = runner or _default_runner
    run = runner(argv, lake_root)
    integrity = dump_integrity(out_path)
    manifest = {
        "script_version": SCRIPT_VERSION,
        "key": key,
        "toolchain": toolchain,
        "mathlib_rev": mathlib_rev,
        "lake_root": str(lake_root),
        "names_path": str(out_path),
        "bytes": out_path.stat().st_size if out_path.exists() else 0,
        "constants": integrity["header"] or 0,
        "names": integrity["names"],
        "complete": integrity["complete"],
        "backend": backend,
        "exit_code": run.get("exit_code"),
        "seconds": run.get("seconds"),
        "built_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "tail": run.get("tail", "")[-800:],
    }
    manifest_path(index_dir, key).write_text(
        json.dumps(manifest, ensure_ascii=False, indent=2, sort_keys=True) + "\n",
        encoding="utf-8", newline="\n")
    if not keep_probe:
        for leftover in (probe_file, stdout_file, stderr_file):
            try:
                leftover.unlink()
            except OSError:
                pass
    manifest["names_path"] = str(out_path)
    return manifest


def main(argv: Optional[list[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description=("Ecrit l'environnement de Lean (env.constants) hors "
                     "depot, sous une cle (toolchain, revision Mathlib) : "
                     "l'oracle exact de l'admission des lemmes (#31082)."))
    parser.add_argument("--lake-root", required=True,
                        help="Racine du lac Lean (celle qui porte lean-toolchain).")
    parser.add_argument("--out-dir", default=None,
                        help="Repertoire d'ecriture. Defaut : profil de l'agent.")
    parser.add_argument("--timeout", type=float, default=DEFAULT_TIMEOUT_S,
                        help="Timeout du vidage, en secondes.")
    parser.add_argument("--backend", default="auto",
                        choices=("auto", "native", "wsl"),
                        help="Backend transmis a lean_exec (defaut: auto).")
    parser.add_argument("--caller", default="lean-environment-index",
                        help="Identite enregistree dans le bail de l'organe.")
    parser.add_argument("--wait", type=float, default=0.0,
                        help="Attente bornee (s) en file de l'organe ; 0 = refus immediat.")
    parser.add_argument("--key", action="store_true",
                        help="Imprime la cle du lac et s'arrete (lecture seule).")
    parser.add_argument("--print-source", action="store_true",
                        help="Imprime la sonde Lean et s'arrete (lecture seule).")
    args = parser.parse_args(argv)

    lake_root = Path(args.lake_root)
    if not lake_root.is_dir():
        print(f"ERREUR : racine du lac introuvable : {lake_root}", file=sys.stderr)
        return 2
    if args.key:
        print(json.dumps({"key": lake_key(lake_root),
                          "toolchain": read_toolchain(lake_root),
                          "mathlib_rev": read_mathlib_rev(lake_root)},
                         ensure_ascii=False, sort_keys=True))
        return 0
    if args.print_source:
        target = names_path(Path(args.out_dir) if args.out_dir
                            else default_index_dir(), lake_key(lake_root))
        print(probe_source(target))
        return 0
    manifest = build_index(lake_root, args.out_dir, args.timeout, args.backend,
                           args.caller, wait_s=args.wait)
    print(json.dumps(manifest, ensure_ascii=False, sort_keys=True))
    # Le verdict porte sur l'ARTEFACT, pas sur le code de sortie du fils : un
    # vidage complet est un oracle, un vidage tronque n'en est pas un.
    if not manifest.get("complete"):
        return 3
    return 0


if __name__ == "__main__":
    sys.exit(main())
