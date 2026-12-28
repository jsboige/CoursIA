#!/usr/bin/env python
"""
Execute .NET Interactive notebooks cell-by-cell and save outputs.
Required because Papermill does not work with .NET kernels.
"""

import json
import sys
from pathlib import Path
from queue import Empty as QueueEmpty
from jupyter_client import KernelManager

from _papermill_meta import strip_stale_papermill_metadata

def execute_dotnet_notebook(notebook_path: str, timeout: int = 300):
    """
    Execute a .NET notebook cell-by-cell and save outputs.

    Args:
        notebook_path: Path to the .ipynb file
        timeout: Timeout per cell in seconds

    Returns:
        dict: Execution summary with success status and details
    """
    notebook_path = Path(notebook_path).resolve()

    print(f"=== Executing .NET Notebook: {notebook_path.name} ===")

    # Read notebook
    with open(notebook_path, 'r', encoding='utf-8') as f:
        notebook = json.load(f)

    # Get working directory from notebook location
    working_dir = str(notebook_path.parent)

    # Start the .NET C# kernel IN the notebook's directory so relative
    # `#load`/`#r` directives resolve against the notebook. The `cwd` must be
    # given to `start_kernel`, NOT to the constructor: `KernelManager(...,
    # cwd=...)` is swallowed by `**kwargs` and leaves no `cwd` attribute at
    # all (measured 2026-11-21 -- kernel then starts in the launcher's own
    # directory and every `#load "file.cs"` fails with CS1504). This replaces
    # the former `SetCurrentDirectory(...)` setup execution, which worked too
    # but consumed execution_count 1 before the notebook started, shifting
    # every cell's count by one.
    print("Starting .NET C# kernel...")
    km = KernelManager(kernel_name='.net-csharp')
    km.start_kernel(cwd=working_dir)
    kc = km.client()

    results = {
        'notebook': str(notebook_path),
        'total_cells': len(notebook.get('cells', [])),
        'code_cells': 0,
        'executed': 0,
        'successful': 0,
        'errors': 0,
        'cells': []
    }

    try:
        kc.wait_for_ready(timeout=timeout)

        # Configure future submissions without consuming a notebook count.
        reply = kc.execute(
            'System.Globalization.CultureInfo.DefaultThreadCurrentCulture = '
            'System.Globalization.CultureInfo.GetCultureInfo("fr-FR");',
            silent=True, store_history=False, reply=True, timeout=timeout)
        if reply.get('content', {}).get('status') != 'ok':
            raise RuntimeError(f"Failed to initialize C# culture: {reply.get('content', {})}")

        # Execute cells
        for idx, cell in enumerate(notebook.get('cells', [])):
            if cell.get('cell_type') != 'code':
                continue

            results['code_cells'] += 1
            source = cell.get('source', '')
            if isinstance(source, list):
                source = ''.join(source)

            print(f"\n[Cell {idx}] Executing...")
            print(f"  Preview: {source[:80]}..." if len(source) > 80 else f"  Code: {source}")

            cell_result = {
                'index': idx,
                'success': False,
                'output': None,
                'error': None
            }

            # Clear previous outputs
            cell['outputs'] = []

            try:
                # Execute code
                exec_id = kc.execute(source)

                # Collect outputs
                outputs = []
                has_error = False
                error_msg = None
                # Set True when the iopub loop broke on a timeout (no idle
                # message arrived within `timeout`). Distinguished from
                # `has_error` (a real execute error) so the post-loop success
                # accounting does not count a timed-out cell as successful.
                timed_out = False

                while True:
                    try:
                        msg = kc.get_iopub_msg(timeout=timeout)

                        # Only attach messages belonging to THIS submission.
                        # Late iopub messages from an earlier execution (the
                        # setup cell, #r nuget installs of a previous cell)
                        # linger in the queue; without this filter their
                        # inherited `idle` breaks the loop before the cell's
                        # own output arrives and every output cascades into
                        # the next cell (shift +1, observed 2026-09-04 on
                        # CSP-08-Temporal-CSharp).
                        if msg.get('parent_header', {}).get('msg_id') != exec_id:
                            continue

                        # Check for execution_state (if present)
                        if 'execution_state' in msg.get('content', {}):
                            if msg['content']['execution_state'] == 'idle':
                                break

                        # Skip status messages
                        if msg['msg_type'] == 'status':
                            continue

                        if msg['msg_type'] == 'stream':
                            outputs.append({
                                'output_type': 'stream',
                                'name': msg['content'].get('name', 'stdout'),
                                'text': msg['content'].get('text', '')
                            })

                        elif msg['msg_type'] == 'execute_input':
                            # The kernel's OWN count for this submission. Storing
                            # it is what makes the notebook C.2-complete: without
                            # it every cell kept `execution_count: null`, which
                            # check_exec_sequence reports as PARTIAL (not a
                            # sequence, no proof the cell ever ran).
                            cell['execution_count'] = msg['content'].get('execution_count')

                        elif msg['msg_type'] == 'execute_result':
                            outputs.append({
                                'output_type': 'execute_result',
                                'data': msg['content'].get('data', {}),
                                'metadata': msg['content'].get('metadata', {}),
                                'execution_count': msg['content'].get('execution_count', 0)
                            })

                        elif msg['msg_type'] == 'display_data':
                            outputs.append({
                                'output_type': 'display_data',
                                'data': msg['content'].get('data', {}),
                                'metadata': msg['content'].get('metadata', {})
                            })

                        elif msg['msg_type'] == 'error':
                            has_error = True
                            error_msg = msg['content'].get('evalue', 'Unknown error')
                            traceback = '\n'.join(msg['content'].get('traceback', []))
                            outputs.append({
                                'output_type': 'error',
                                'ename': msg['content'].get('ename', 'Error'),
                                'evalue': error_msg,
                                'traceback': msg['content'].get('traceback', [])
                            })
                            print(f"  ERROR: {error_msg}")

                    except Exception as e:
                        # jupyter_client's get_iopub_msg raises queue.Empty when
                        # no message arrives within `timeout`. The previous
                        # `str(e).lower()` check never matched: str(QueueEmpty())
                        # is the empty string '', so the branch was dead by
                        # construction and the timeout surfaced as an empty
                        # error message via the outer handler. Detect the actual
                        # type (QueueEmpty) and ALSO keep a string fallback for
                        # any other exception whose message mentions a timeout.
                        is_timeout = isinstance(e, QueueEmpty) or (
                            'timeout' in str(e).lower())
                        if is_timeout:
                            print(f"  TIMEOUT after {timeout}s")
                            cell_result['error'] = f'Timeout after {timeout}s'
                            results['errors'] += 1
                            timed_out = True
                            break
                        raise

                # Save outputs to cell
                cell['outputs'] = outputs

                # A cell is successful only if the kernel went idle (the iopub
                # loop ended via the idle break, not a timeout) with no execute
                # error. Previously `not has_error` alone reported a timed-out
                # cell as successful while it was ALSO counted in `errors` --
                # a timed-out cell must be neither successful nor double-counted.
                cell_result['success'] = not has_error and not timed_out
                cell_result['output'] = outputs

                if has_error or timed_out:
                    # `errors` was already incremented for a timeout (inside
                    # the except branch); only increment here for a real
                    # execute error to avoid double-counting.
                    if has_error:
                        results['errors'] += 1
                        cell_result['error'] = error_msg or 'Unknown error'
                else:
                    results['successful'] += 1
                    print(f"  SUCCESS ({len(outputs)} output(s))")

                results['executed'] += 1

            except Exception as e:
                results['errors'] += 1
                cell_result['error'] = str(e)
                print(f"  EXCEPTION: {e}")

                # Add error as output
                cell['outputs'] = [{
                    'output_type': 'error',
                    'ename': 'ExecutionError',
                    'evalue': str(e),
                    'traceback': [str(e)]
                }]

            results['cells'].append(cell_result)

        # Save notebook with outputs
        # Un bloc Papermill anterieur ne doit pas survivre a cette reecriture :
        # il daterait ces sorties fraiches du mauvais run (STALE_BLOCK du
        # ratchet #11155). Meme cablage que dotnet_executor.py:365, qui manquait
        # ici — residu de couverture de #12722.
        strip_stale_papermill_metadata(notebook)
        print(f"\nSaving notebook to: {notebook_path}")
        with open(notebook_path, 'w', encoding='utf-8') as f:
            json.dump(notebook, f, indent=1, ensure_ascii=False)

        return results

    finally:
        # Stop kernel
        print("\nStopping kernel...")
        km.shutdown_kernel()
        kc.stop_channels()


def print_summary(results: dict):
    """Print execution summary."""
    print("\n" + "="*60)
    print("EXECUTION SUMMARY")
    print("="*60)
    print(f"Notebook: {results['notebook']}")
    print(f"Total cells: {results['total_cells']}")
    print(f"Code cells: {results['code_cells']}")
    print(f"Executed: {results['executed']}")
    print(f"Successful: {results['successful']}")
    print(f"Errors: {results['errors']}")

    if results['errors'] > 0:
        print("\n--- Cells with errors ---")
        for cell in results['cells']:
            if not cell['success']:
                print(f"  Cell {cell['index']}: {cell['error']}")

    print("="*60)


if __name__ == '__main__':
    if len(sys.argv) < 2:
        print("Usage: python execute_dotnet_notebook.py <notebook.ipynb> [timeout]")
        sys.exit(1)

    notebook_path = sys.argv[1]
    timeout = int(sys.argv[2]) if len(sys.argv) > 2 else 300

    results = execute_dotnet_notebook(notebook_path, timeout)
    print_summary(results)

    # Exit with error code if any cell failed
    sys.exit(0 if results['errors'] == 0 else 1)
