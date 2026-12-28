# Contributing to this localized edition

Thank you for helping improve the notebooks in your language.

This repository is a **generated edition** of the CoursIA teaching notebooks. It is
produced from the translation data of the upstream repository
[`jsboige/CoursIA`](https://github.com/jsboige/CoursIA), which keeps the French
originals and the single source of the translations. Everything you see here can be
regenerated: what you write here survives only if it travels back upstream.

Read this page before opening a pull request. It tells you what you can change here,
where a change actually lands, and what the next generation would overwrite.

## The one rule that explains the rest

**Code is shared by every language; only prose is translated.**

A notebook in this repository copies its code cells, and their outputs, byte for byte
from the French notebook upstream. Only the markdown cells, and the comments inside
code that T1 treats as prose, differ between editions. Each notebook carries a
provenance block in its metadata:

```json
"t4": {
  "tool": "render_notebook.py",
  "lang": "<your language code>",
  "source": "<path of the French notebook in the upstream repository>",
  "source_papermill": { "...the execution that produced the copied outputs..." }
}
```

The `source` field is how your correction finds its way back. Do not edit or remove
this block.

## Three kinds of contribution

| You want to | Open it here | What happens next |
|---|---|---|
| Fix prose: a mistranslation, a typo, an unclear explanation in a markdown cell or in a rendered README | A pull request in this repository | Accepted. The synchronization reads your correction, writes it into the translation data upstream by a pull request, and the next generation keeps it |
| Fix code: change a formula, a parameter, repair a broken cell | A pull request on the **upstream** repository, against the French notebook | Required. A code change made here is reported as `CODE_DIFF`, never copied upstream, and the next generation overwrites it |
| Propose a new notebook in your language | An issue here, marked as a proposal | The notebook must first be adopted upstream, in French, before it can have a localized edition. Until then it has no translation data, and the next generation does not carry it |

If you are unsure which row your change belongs to, open an issue first and describe
the change in one paragraph. That costs you a minute and avoids a pull request that
cannot land.

### Fixing prose: what to include

A prose pull request is small and easy to review when it carries:

- the notebook path, and the cell it touches (the first words of the cell are enough
  to find it);
- the current text and the proposed text, side by side in the description;
- one sentence saying why the new wording is better: a mistranslation, a term that is
  wrong in your field, a sentence that cannot be followed.

Keep the change inside the markdown cell. Do not reformat the rest of the notebook,
do not reorder cells, do not touch code cells in the same pull request: a mixed pull
request cannot be classified, and it will be sent back.

### Fixing code: why it goes upstream

Every edition, in every language, executes the same code cells. If a correction lived
only in one edition, the other editions would keep the defect, and the next generation
would erase the correction. So a code correction is proposed once, upstream, against
the French notebook, and reaches every language through the normal generation.

A code change opened here is not silently dropped: the synchronization reports it as
`CODE_DIFF` and lists it for manual porting upstream. But it is a detour, and the
generated file is replaced at the next generation. Prefer the direct route.

### Proposing a new notebook

A new notebook is welcome, and the project wants editions that teach in your language,
not only translations of French material. The durable route is:

1. open an issue here describing the subject, the audience, and what the reader will
   be able to do at the end;
2. the maintainers decide whether the upstream repository adopts it, in French, as
   part of a series;
3. once adopted, translated and rendered here, it appears in your edition.

Writing the whole notebook in this repository before step 2 is possible, but be aware
that it is a draft: it has no translation data, the synchronization classifies it as
`NO_CSV`, and the next generation replaces the notebook tree. If you have already
written it, mention the draft in the issue so it can be adopted instead of rewritten.

## What the next generation overwrites

A generation rebuilds the notebook tree from upstream. In practice:

- any change to a code cell is lost;
- any change to a cell output is lost (outputs are copied from the French run);
- any notebook that has no translation data upstream is not carried;
- a change confined to a markdown cell, or to a rendered README, survives because the
  synchronization has already recorded it upstream.

Do not re-execute the notebooks of this repository and commit the new outputs. The
outputs are the record of the French run, documented in `metadata.t4.source_papermill`.
Committing outputs produced on your machine would replace a real record with a local
one and is rejected at review.

## Language conventions

- Prose is in your language. Code, code comments and printed literals stay in French:
  they are shared by all editions, and translating them would make the editions
  diverge in code, which the generation forbids.
- Keep the terms of the field that are standard in your language, and the names of
  libraries, APIs and algorithms as they are published. A translation that renames
  `softmax` or `gradient descent` makes the notebook harder to use, not easier.
- Diacritics and non-Latin scripts are expected; write them correctly rather than
  approximating them with ASCII.

## Working with an AI assistant

An assistant can help you draft a correction, check that your change stays inside
markdown cells, or explain a cell you do not understand. If you use one, give it the
repository's [`AGENTS.md`](AGENTS.md) first: it lists what an agent may and may not do
here, and the boundaries are the same for a human contributor.

You remain responsible for what the assistant produced. Read the diff before you open
the pull request, and do not describe a change as verified if you did not look at it.

## Review, and what happens to your pull request

The project is maintained by a coordinated team of AI agents under human supervision.
A first answer to an issue or a pull request may therefore come from an agent.

Reviews follow the same principles in every edition:

- we thank you and restate what we understood, without distorting it;
- we say what was checked first-hand, and what remains uncertain;
- we propose the next concrete step when something is missing, instead of a bare
  refusal;
- we escalate to a human maintainer when the decision involves attribution or
  licensing, a secret or personal data, student content, or a pedagogical choice.

A contribution is credited when it is integrated: tell us the name or pseudonym you
want, and we link the pull request.

## Before you open a pull request

- [ ] The diff touches only markdown cells (or the rendered README).
- [ ] No code cell, no cell output, no `metadata.t4` block was modified.
- [ ] The notebook file is still valid JSON and still opens as a notebook.
- [ ] The description names the notebook, the cell, the old text and the new text.
- [ ] No notebook was added to the tree, no file was moved or renamed.

Thank you for contributing.
