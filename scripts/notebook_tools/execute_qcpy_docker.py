#!/usr/bin/env python3
"""Execute QC-Py notebooks via Docker Jupyter Lab (lean research).

Uses the Jupyter REST API + WebSocket to execute cells one-by-one
in the Docker container running lean research with QuantBook support.

Usage:
    # Start lean research first:
    lean research <project-dir> --lean-config <config> --port 8888

    # Then run this script:
    python execute_qcpy_docker.py [--notebooks QC-Py-12 QC-Py-15 ...]
                                  [--all] [--dry-run] [--timeout 120]
                                  [--base-url http://localhost:8888]

Exit codes:
    0 - All notebooks executed successfully
    1 - One or more notebooks had errors
    2 - Setup/runtime error
"""

import argparse
import json
import os
import sys
import time
import uuid
from pathlib import Path

import requests
import websocket

from _papermill_meta import strip_stale_papermill_metadata

BASE_URL_DEFAULT = "http://localhost:8888"
REPO_ROOT = Path(__file__).resolve().parent.parent.parent
QCPY_DIR = REPO_ROOT / "MyIA.AI.Notebooks" / "QuantConnect" / "Python"


def _save_executed(nb: dict, nb_path: Path) -> None:
    """Ecrit le notebook execute en retirant un bloc papermill perime (#12722).

    Fonction separee pour etre testable sans Docker/quantbook : c'est le point
    d'ecriture de cet executeur, le strip doit y vivre.
    """
    strip_stale_papermill_metadata(nb)
    nb_path.write_text(json.dumps(nb, indent=1, ensure_ascii=False) + "\n",
                       encoding="utf-8")


def _stream_output(text: str) -> dict:
    """Sortie nbformat d'un flux stdout, chaque ligne gardant sa fin de ligne.

    nbformat concatene les elements de la liste ``text`` sans separateur :
    ``text.split("\\n")`` retirait les fins de ligne, et un rapport de vingt
    lignes s'affichait sur une seule (#21836, QC-Py-27).
    """
    return {"output_type": "stream", "name": "stdout",
            "text": text.splitlines(keepends=True)}


def _build_outputs(result: dict, exec_count: int) -> list:
    """Sorties nbformat d'un resultat d'execution, quel que soit son statut.

    Le meme constructeur sert la reussite ET l'echec. Ce n'est pas une
    factorisation cosmetique : la branche d'echec construisait sa liste a
    partir des seules erreurs, donc un flux deja collecte etait **jete**.
    Un `timeout` (cellule plus longue que `--timeout`) n'emet aucune entree
    `error` : la cellule sortait avec un `execution_count` conserve et
    `outputs == []`, c'est-a-dire l'aspect exact d'une sortie effacee a la
    main (#22181, QC-Py-32 cellule de boucle DQN : 1337 -> 0 caracteres,
    reproduit au defaut de 120 s puis a 900 s). Les flux captures avant
    l'interruption sont une preuve, pas un dechet : ils sont ecrits.
    """
    outputs = []
    for text in result["streams"]:
        outputs.append(_stream_output(text))
    for err in result["errors"]:
        outputs.append({
            "output_type": "error",
            "ename": err["ename"],
            "evalue": err["evalue"],
            "traceback": err.get("traceback", [])
        })
    if result["result"]:
        outputs.append({
            "output_type": "execute_result",
            "execution_count": exec_count,
            "data": result["result"],
            "metadata": {}
        })
    for dd in result["display_data"]:
        outputs.append({
            "output_type": "display_data",
            "data": dd,
            "metadata": {}
        })
    return outputs


def _summarize_cell(cell_index: int, result: dict, exec_count: int
                    ) -> tuple[list, dict]:
    """Sorties et ligne de rapport d'une cellule, issues du MEME constructeur.

    `outputs_count` vaut `len(_build_outputs(...))` par construction : la
    metrique du rapport ne peut plus diverger de ce qui est ecrit dans le
    notebook. C'est la reserve du contre-audit NanoClaw sur #22181, qui
    portait exactement sur cette divergence — la liste etait recomposee a la
    main pour le rapport, donc aveugle aux `display_data`.

    Extraire ce calcul de la boucle d'execution est ce qui le rend testable
    sans kernel : c'est le seul point de la reprise qui n'exige ni websocket
    ni conteneur.
    """
    outputs = _build_outputs(result, exec_count)
    is_error = (result["status"] == "error" or result["status"] == "timeout"
                or len(result["errors"]) > 0)
    summary = {
        "cell_index": cell_index,
        "status": "error" if is_error else "ok",
        "exec_count": exec_count,
        "outputs_count": len(outputs),
    }
    return outputs, summary

# Shared session for XSRF token handling
_http_session = None


def _get_session(base_url: str) -> requests.Session:
    """Get or create an HTTP session with XSRF token."""
    global _http_session
    if _http_session is None:
        _http_session = requests.Session()
        _http_session.get(f"{base_url}/login")
    return _http_session


def _xsrf_headers(base_url: str) -> dict:
    """Get XSRF headers from session cookies."""
    s = _get_session(base_url)
    xsrf = s.cookies.get("_xsrf", "")
    return {"X-XSRFToken": xsrf} if xsrf else {}


def get_ws_kernel_id(base_url: str) -> str:
    """Get or create a kernel via API with XSRF handling."""
    s = _get_session(base_url)
    headers = _xsrf_headers(base_url)

    # Try to find existing kernel
    r = s.get(f"{base_url}/api/kernels", timeout=10, headers=headers)
    kernels = r.json()
    active = [k for k in kernels if k.get("execution_state") != "dead"]
    if active:
        return active[0]["id"]

    # Create new kernel directly
    r = s.post(f"{base_url}/api/kernels",
               json={"name": "python3"}, timeout=10, headers=headers)
    if r.status_code != 201:
        raise RuntimeError(f"Cannot create kernel: {r.text}")
    return r.json()["id"]


def exec_code(ws: websocket.WebSocket, code: str, session_id: str,
              timeout: int = 120) -> dict:
    """Execute code via websocket, return collected outputs."""
    msg_id = str(uuid.uuid4())
    msg = {
        "header": {
            "msg_id": msg_id, "msg_type": "execute_request",
            "username": "executor", "session": session_id,
            "version": "5.3",
            "date": time.strftime("%Y-%m-%dT%H:%M:%SZ")
        },
        "parent_header": {}, "metadata": {},
        "content": {
            "code": code, "silent": False, "store_history": True,
            "user_expressions": {}, "allow_stdin": False,
            "stop_on_error": False
        },
        "buffers": [], "channel": "shell"
    }
    ws.send(json.dumps(msg))

    result = {"status": "unknown", "streams": [], "errors": [],
              "result": None, "display_data": []}
    # execute_reply (shell) et le statut idle (iopub) arrivent sur deux canaux
    # sans ordre garanti : attendre les deux, dans n'importe quel ordre. Sinon un
    # idle recu avant la reponse laissait la boucle courir jusqu'au timeout, et
    # la cellule etait comptee en erreur, ses sorties perdues (#21836, QC-Py-27).
    got_reply = False
    got_idle = False
    start = time.time()

    while time.time() - start < timeout:
        try:
            ws.settimeout(5)
            raw = ws.recv()
            resp = json.loads(raw)
            parent = resp.get("parent_header", {}).get("msg_id", "")
            if parent != msg_id:
                continue

            mt = resp.get("msg_type",
                          resp.get("header", {}).get("msg_type", ""))
            content = resp.get("content", {})

            if mt == "stream":
                result["streams"].append(content.get("text", ""))
            elif mt == "error":
                result["errors"].append({
                    "ename": content.get("ename", ""),
                    "evalue": content.get("evalue", ""),
                    "traceback": content.get("traceback", [])
                })
            elif mt == "execute_result":
                result["result"] = content.get("data", {})
            elif mt == "display_data":
                result["display_data"].append(content.get("data", {}))
            elif mt == "execute_reply":
                got_reply = True
                result["status"] = content.get("status", "unknown")
            elif mt == "status":
                got_idle = got_idle or content.get("execution_state", "") == "idle"
            if got_reply and got_idle:
                return result
        except websocket.WebSocketTimeoutException:
            continue
        except Exception as e:
            result["errors"].append({"ename": "WebSocketError",
                                     "evalue": str(e), "traceback": []})
            return result

    result["status"] = "timeout"
    return result


def cell_needs_execution(cell: dict) -> bool:
    """Toute cellule de code non vide occupe un rang du noyau (#35342).

    Le ratchet exec-sequence (``check_exec_sequence.code_exec_counts``) exige
    exactement ``1..N`` sur toutes les cellules de code non vides. Sauter une
    cellule (commentaire seul, ``[REFERENCE QC]``) lui laisse son ancien
    ``execution_count`` pendant que les cellules executees, renumerotees depuis
    1, entrent en collision avec lui : le produit de l'executeur rendait
    ``CLEAN -> DUPLICATE`` (mesure sur #35322, QC-Py-11, sequence
    ``1,2,3,2,5,6,7,8,3,...``).

    Dans le conteneur QuantBook, les cellules ``[REFERENCE QC]`` s'executent
    sans erreur (mesure de #35342) : elles ne sont plus sautees. Seules les
    cellules markdown et les cellules de code vides (hors compteur, sans rang
    dans ``code_exec_counts``) restent hors execution.
    """
    if cell.get("cell_type") != "code":
        return False
    return bool("".join(cell.get("source", [])).strip())


def execute_notebook(nb_path: Path, base_url: str, kernel_id: str,
                     timeout: int, exec_count_start: int = 1
                     ) -> tuple[dict, int]:
    """Execute a single notebook via Docker Jupyter API.

    Returns (result_dict, cells_executed_count).
    """
    nb = json.loads(nb_path.read_text(encoding="utf-8"))
    cells = nb["cells"]

    ws_url = f"ws://{base_url.replace('http://', '')}/api/kernels/{kernel_id}/channels"
    ws = websocket.create_connection(ws_url, timeout=60)
    ws_session = str(uuid.uuid4())

    exec_count = exec_count_start
    cells_executed = 0
    cells_ok = 0
    cells_err = 0
    cell_results = []

    for i, cell in enumerate(cells):
        if not cell_needs_execution(cell):
            continue

        src = "".join(cell.get("source", []))
        result = exec_code(ws, src, ws_session, timeout=timeout)

        # Le rapport et la cellule relevent du MEME constructeur : la metrique
        # ne peut plus diverger de ce qui est ecrit (display_data compris).
        outputs, summary = _summarize_cell(i, result, exec_count)
        is_error = summary["status"] == "error"

        cell_results.append(summary)

        if not is_error:
            cells_ok += 1
        else:
            cells_err += 1
        # Meme constructeur dans les deux branches : sur echec (dont le
        # timeout) les flux capturables avant l'interruption sont conserves.
        cell["execution_count"] = exec_count
        cell["outputs"] = outputs

        exec_count += 1
        cells_executed += 1

    ws.close()

    # Save executed notebook
    _save_executed(nb, nb_path)

    return {
        "path": str(nb_path.relative_to(REPO_ROOT)),
        "cells_executed": cells_executed,
        "cells_ok": cells_ok,
        "cells_err": cells_err,
        "cell_results": cell_results
    }, cells_executed


def main():
    parser = argparse.ArgumentParser(
        description="Execute QC-Py notebooks via Docker lean research"
    )
    parser.add_argument("--notebooks", nargs="+", help="Specific notebook names")
    parser.add_argument("--all", action="store_true",
                        help="Execute all QC-Py notebooks with null cells")
    parser.add_argument("--dry-run", action="store_true",
                        help="Show what would be executed without running")
    parser.add_argument("--timeout", type=int, default=120,
                        help="Per-cell timeout in seconds (default: 120)")
    parser.add_argument("--base-url", default=BASE_URL_DEFAULT,
                        help=f"Jupyter Lab URL (default: {BASE_URL_DEFAULT})")
    parser.add_argument("--restart-kernel", action="store_true",
                        help="Restart kernel between each notebook for clean state")
    args = parser.parse_args()

    # Collect target notebooks
    targets = []
    all_nbs = sorted(QCPY_DIR.glob("QC-Py-*.ipynb"))
    all_nbs = [n for n in all_nbs if "_output" not in n.name]

    if args.notebooks:
        for name in args.notebooks:
            path = QCPY_DIR / name
            if not path.exists():
                print(f"WARNING: {name} not found, skipping")
                continue
            targets.append(path)
    elif args.all:
        for nb_path in all_nbs:
            nb = json.loads(nb_path.read_text(encoding="utf-8"))
            has_null = any(
                cell_needs_execution(c) and c.get("execution_count") is None
                for c in nb["cells"]
            )
            if has_null:
                targets.append(nb_path)
    else:
        parser.print_help()
        return 2

    if not targets:
        print("No notebooks to execute.")
        return 0

    print(f"Target notebooks: {len(targets)}")
    for t in targets:
        print(f"  {t.name}")

    if args.dry_run:
        for nb_path in targets:
            nb = json.loads(nb_path.read_text(encoding="utf-8"))
            null_cells = [
                i for i, c in enumerate(nb["cells"])
                if cell_needs_execution(c) and c.get("execution_count") is None
            ]
            print(f"  {nb_path.name}: {len(null_cells)} cells to execute")
        return 0

    # Check Jupyter is reachable
    try:
        s = _get_session(args.base_url)
        r = s.get(f"{args.base_url}/api/kernelspecs", timeout=5)
        r.raise_for_status()
    except Exception as e:
        print(f"ERROR: Cannot reach Jupyter at {args.base_url}: {e}")
        print("Start lean research first:")
        print("  lean research <project-dir> --lean-config <config> --port 8888")
        return 2

    # Get kernel
    try:
        kernel_id = get_ws_kernel_id(args.base_url)
        print(f"Using kernel: {kernel_id}")
    except Exception as e:
        print(f"ERROR: Cannot create kernel: {e}")
        return 2

    # Execute notebooks
    total_executed = 0
    total_ok = 0
    total_err = 0
    failed_nbs = []

    for nb_path in targets:
        # Restart kernel between notebooks if requested
        if args.restart_kernel and targets.index(nb_path) > 0:
            try:
                s = _get_session(args.base_url)
                headers = _xsrf_headers(args.base_url)
                s.delete(f"{args.base_url}/api/kernels/{kernel_id}",
                         timeout=10, headers=headers)
            except Exception:
                pass
            try:
                kernel_id = get_ws_kernel_id(args.base_url)
                print(f"  Fresh kernel: {kernel_id[:12]}...")
            except Exception:
                print("  CRITICAL: Cannot create fresh kernel, aborting")
                return 2

        print(f"\nExecuting {nb_path.name}...")
        try:
            result, n = execute_notebook(nb_path, args.base_url, kernel_id,
                                         args.timeout)
            total_executed += result["cells_executed"]
            total_ok += result["cells_ok"]
            total_err += result["cells_err"]

            status = "OK" if result["cells_err"] == 0 else "PARTIAL"
            print(f"  {status}: {result['cells_ok']}/{result['cells_executed']} cells ok")
            if result["cells_err"] > 0:
                failed_nbs.append(nb_path.name)
                for cr in result["cell_results"]:
                    if cr["status"] == "error":
                        print(f"    cell {cr['cell_index']}: ERROR")
        except Exception as e:
            print(f"  FAILED: {e}")
            failed_nbs.append(nb_path.name)
            # Restart kernel on failure
            try:
                kernel_id = get_ws_kernel_id(args.base_url)
                print(f"  Restarted kernel: {kernel_id}")
            except Exception:
                print("  CRITICAL: Cannot restart kernel, aborting")
                return 2

    print(f"\n{'='*60}")
    print(f"Total: {len(targets)} notebooks, {total_executed} cells executed")
    print(f"  OK: {total_ok}, Errors: {total_err}")
    if failed_nbs:
        print(f"  Failed notebooks: {', '.join(failed_nbs)}")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
