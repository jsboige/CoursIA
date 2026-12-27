Execute a Jupyter notebook with full lifecycle management: $ARGUMENTS

Use the `execute-notebook` and `mcp-jupyter` skills for detailed execution patterns.

Arguments: `<notebook_path> [--mode=full|selective|papermill] [--cells=0,5,10] [--timeout=300] [--batch] [--save]`

Execution methods (choose based on kernel):
- **Python + Papermill** (batch, preferred): `python scripts/notebook_tools/notebook_tools.py execute {path} --timeout 300`
- **Python + cell-by-cell** (control): `python scripts/notebook_tools/notebook_helpers.py execute {path} --verbose`
- **Python + MCP** (interactive): `manage_kernel(action="start", kernel_name="python3")` + `execute_on_kernel`
- **.NET + Papermill** (preferred): Papermill `.net-csharp` runs the whole notebook, `#!import` cells included ; set working directory first
- **GenAI**: Check `.env` first with `/validate-genai`, use `--batch` for interactive widgets

Scripts in `scripts/` are the PRIMARY tool for Python notebooks. MCP is for interactive debugging ; it is never the re-execution path for a .NET notebook (cf [kernels-runtime.md](../../docs/reference/kernels-runtime.md)).
