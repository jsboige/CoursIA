# Instructions for AI assistants working in this repository

This repository is a **generated, localized edition** of the CoursIA teaching
notebooks. Read [`CONTRIBUTING.md`](CONTRIBUTING.md) first: this page only states what
an assistant may do here, and the boundary is the same for human contributors.

The upstream repository, [`jsboige/CoursIA`](https://github.com/jsboige/CoursIA), holds
the French originals and the translation data. This edition is rebuilt from it.

## The boundary in one line

**You may edit prose. You may not edit code, outputs, or the notebook tree.**

## You may

- Correct a markdown cell: a mistranslation, a typo, an unclear sentence, a wrong
  cross-reference. Keep the correction inside the cell that carries the defect.
- Correct the prose of a rendered README, when the file you edit is markdown and not a
  generated catalogue.
- Explain a cell to the contributor, and draft the correction for them to review.
- Check the diff: the change must be confined to markdown `source` fields. A reliable
  check is `git diff` on the notebook file, reading the changed lines, plus
  `python -c "import json,sys; json.load(open(sys.argv[1]))" <notebook>` to confirm the
  file still parses.
- Tell the contributor that a change cannot land here, and where it belongs instead.

## You must not

- Modify a code cell, a cell output, an `execution_count`, or the `metadata.t4` block.
  Outputs are the record of the French run; replacing them with a local run is a
  falsified proof, not an improvement.
- Re-execute a notebook and commit its outputs, even "to verify" a prose fix.
- Add, delete, move or rename a notebook, or add data files, to make a contribution
  fit. A new notebook has no translation data and the next generation removes it; the
  route is an issue here, then adoption upstream.
- Translate code, code comments, or printed literals. They are shared by every edition
  and stay in French.
- Open a pull request that mixes a prose correction with anything else. A mixed pull
  request cannot be classified by the synchronization and is sent back.

## When the task needs code or a new notebook

Stop and say so. The correct deliverable is an issue in this repository (proposal for a
new notebook) or a pull request upstream against the French notebook (code
correction). Do not improvise a local copy of the content: it would be erased, and it
would leave the other editions with the defect.

If the contributor insists that a code change is the only fix, the answer is still the
upstream route. Say why in one sentence: every language runs the same code cells.

## What a good pull request from an assistant contains

- The notebook path and the cell touched.
- The old text and the new text, quoted in the description.
- One sentence on why the new wording is better, in the contributor's language.
- A statement that the diff is markdown-only, and how it was checked.
- No claim of verification that was not performed. If the change was only read and not
  checked, say that.

## Uncertain cases

Escalate rather than guess when a change touches attribution or licensing, a secret or
personal data, student work, or a pedagogical choice (which exercise, which level,
which example). Those decisions belong to the maintainers; a plausible-looking edit is
not a decision.

## After the pull request

The synchronization reads the markdown diff, writes the correction into the translation
data upstream, and the next generation keeps it. A correction confined to code cells is
reported as `CODE_DIFF` and is never copied: it is a porting request, not a fix.
