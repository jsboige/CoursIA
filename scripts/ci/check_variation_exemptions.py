#!/usr/bin/env python3
"""Vérifie les références à la liste G-VAR-3, même sur une PR documentaire."""

from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import variation_adjacency_decision as decision  # noqa: E402
import variation_adjacency_guard as guard  # noqa: E402

RACINE = Path(__file__).resolve().parents[2]
MODULE = Path(decision.__file__).resolve()
DOCUMENTS = {
    ".claude/rules/variation-protocol.md": 1,
    ".claude/skills/variation-protocol/SKILL.md": 1,
    "docs/reference/variation-protocol-detail.md": 2,
}


def erreurs():
    """Chaque mention canonique doit conduire au module qui porte la liste."""
    if guard.G_VAR3_EXEMPT_LANES is not decision.EXEMPT_LANES:
        yield "G_VAR3_EXEMPT_LANES doit réexporter EXEMPT_LANES sans copie"
    cible = MODULE.relative_to(RACINE).as_posix()
    lien = re.compile(r"\[`" + re.escape(cible) + r"`\]\(([^)]+)\)")
    for fichier, attendu in DOCUMENTS.items():
        chemin = RACINE / fichier
        lignes = chemin.read_text(encoding="utf-8").splitlines()
        mentions = 0
        for numero, ligne in enumerate(lignes, 1):
            if "`EXEMPT_LANES`" not in ligne:
                continue
            mentions += 1
            match = lien.search(ligne)
            if "#26988" not in ligne or not match or (chemin.parent / match[1]).resolve() != MODULE:
                yield f"{fichier}:{numero} — référence attendue à #26988 et à {cible}"
        if mentions != attendu:
            yield f"{fichier} — {attendu} mention(s) de EXEMPT_LANES attendue(s), {mentions} trouvée(s)"


if __name__ == "__main__":
    problemes = list(erreurs())
    for probleme in problemes:
        print(probleme, file=sys.stderr)
    sys.exit(int(bool(problemes)))
