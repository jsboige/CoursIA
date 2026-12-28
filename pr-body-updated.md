Grain: DEEP/notebook-python — lane myia-po-2026:CoursIA-2 — prev: MED/readme #32459

## Summary

Adds a new Section 7 on extracting QBF strategies to the existing `ICT-Argumentation-QBFAcceptance-Python.ipynb` notebook, then adds a navigation link from the palier-20 capstone to that section. The change does not add or rename an `ICT-00` notebook.

The section separates the validity verdict returned by `ict.qbf.check_qbf` from the locally enumerated witness strategy. It compares `∀x ∃y` with `∃y ∀x` on the same Boolean equality, enumerates candidate functions, adds a negative control and four guided exercises (Exercises 4–7), and computes a Skolem family from the earlier universal observations. It explicitly limits these finite examples and does not claim general program synthesis or equivalence to #30948.

## Review and scope notes

- This head modifies the existing Python QBF-acceptance notebook and the capstone navigation link; it does not rename a file or create a new notebook.
- The maintainer's earlier naming concern is therefore not claimed as resolved by this diff: the existing notebook name remains unnumbered.
- PR #32189 is still open and also modifies `ICT-Argumentation-QBFAcceptance-Python.ipynb`. This PR has an overlapping path; coordinate integration and any notebook re-execution before either change is merged.
- The pair registry now records Section 7 as a Python-only extension. Semantic parity is scoped to the shared sections 1–6; the manual pair audit documents the 19 unpaired section headings and four Python-only exercises.
- README changes are not part of this diff.

## Validation recorded for this head

- Papermill MCP: 12 code cells executed, 12 succeeded, 0 failed.
- Notebook validation: 1 notebook OK, 0 warnings, 0 errors; the capstone change is navigation-only.
- Exercise count: 4, above the threshold of 3.
- `check_notebook_nav_chain.py --check --diff-files <diff>`: 0 new findings.
- `check_notebook_navlinks.py --check --diff-base origin/main`: 0 new broken links.
- `check_activity_leak.py --diff origin/main...HEAD`: 0 dense passages.
- `python -m pytest MyIA.AI.Notebooks/IIT/ICT-Series/ict/tests/test_qbf.py -q`: 25 passed.
- `check_split_reading_cells.py` on the modified notebook: clean; targeted tests: 159 passed, 1 expected failure.
- `check_twin_alignment.py --pair "ICT-Argumentation QBF Acceptance"`: 0 undeclared differences (23 declared).
- `check_twin_parity.py --check --per-pair --base origin/main --pair "ICT-Argumentation QBF Acceptance"`: base and head OK, 0 introduced drift; recorded SHA verification also OK.
- Code cells in the notebook are committed with outputs; no output was edited by hand.

See #32049.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
