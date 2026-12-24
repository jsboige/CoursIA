# Instructions for AI assistants working in this repository

This repository is a **generated, localized edition** of the CoursIA teaching
notebooks. Read [`CONTRIBUTING.md`](CONTRIBUTING.md) first: this page only states what
an assistant may do here, and the boundary is the same for human contributors.

The upstream repository, [`jsboige/CoursIA`](https://github.com/jsboige/CoursIA), holds
the French originals and the translation data. This edition is rebuilt from it.

## The boundary in one line

**You may edit prose and code. You may not edit the notebook structure, the outputs, or the notebook tree.**

## You may

- Translate a markdown cell, or a code cell: its comments, its printed literals, and
  the identifiers the pivot translates. The translated code must behave exactly as
  the pivot's: same cells, same order, same data, same dependencies.
- Correct a markdown cell: a mistranslation, a typo, an unclear sentence, a wrong
  cross-reference. Keep the correction inside the cell that carries the defect.
- Correct the prose of a rendered README, or any other markdown file of this edition,
  when the file you edit is markdown and not a generated catalogue.
- Explain a cell to the contributor, and draft the correction for them to review.
- Check the diff: the change must be confined to markdown or code `source` fields. A reliable
  check is `git diff` on the notebook file, reading the changed lines, plus
  `python -c "import json,sys; json.load(open(sys.argv[1]))" <notebook>` to confirm the
  file still parses.
- Tell the contributor that a change cannot land here, and where it belongs instead.

## You must not

- Modify a cell output, an `execution_count`, or the `metadata.t4` block. The outputs
  of this edition are the record of its own execution; replacing them by hand is a
  falsified proof, not an improvement.
- Re-execute a notebook and commit its outputs, even "to verify" a translation. The
  generation produces the outputs; a hand-made run is not the edition's proof.
- Add, delete, move or rename a notebook, or add data files, to make a contribution
  fit. A new notebook has no translation data and the next generation removes it; the
  route is an issue here, then adoption upstream.
- Translate the identifiers the pivot keeps in the original language: library, API
  and algorithm names as they are published. Renaming them makes the notebook harder
  to use, not easier.
- Open a pull request that mixes a prose correction with anything else. A mixed pull
  request cannot be classified by the synchronization and is sent back.

## When the task needs code or a new notebook

Three cases, three routes. A **translation** of a code cell belongs here, like prose:
the synchronization writes it into the translation data upstream, and the next
generation keeps it. A **correction of substance** — a formula, a parameter, a broken
cell — belongs upstream, against the French notebook: it is the pivot that every
edition is rendered from, and a fix made only here would leave the other editions with
the defect. A **new notebook** belongs in an issue here, then adoption upstream in
French, before it can have a localized edition.

Do not improvise a local copy of the content: it would be erased, and it would leave
the other editions with the defect. If the contributor insists that a code change is
the only fix, the answer is still the upstream route, with one sentence of why: the
correction of substance goes to the pivot, the translation of the code stays here.

## What a good pull request from an assistant contains

- The notebook path and the cell touched.
- The old text and the new text, quoted in the description.
- One sentence on why the new wording is better, in the contributor's language.
- A statement that the diff touches only markdown or code cells, and how it was checked.
- No claim of verification that was not performed. If the change was only read and not
  checked, say that.

## Uncertain cases

Escalate rather than guess when a change touches attribution or licensing, a secret or
personal data, student work, or a pedagogical choice (which exercise, which level,
which example). Those decisions belong to the maintainers; a plausible-looking edit is
not a decision.

## After the pull request

The synchronization reads the diff and writes the correction into the translation data
upstream: a markdown cell, and a translated code cell, go into the same columns
(`text_<lang>` and `hash_<lang>`), and the next generation keeps them. A change that is
a correction of substance, confined to code cells, is reported as `CODE_DIFF` and is
never copied: it is a porting request to the French pivot, not a fix.
