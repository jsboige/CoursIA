"""Libellés des liens vers un jumeau de langage (#32047, point 5).

Un carnet Python porte souvent un nom nu (``2.5b-Calibration-Probabilites``),
et son jumeau C# ou Rust le même nom suivi du noyau. Un lien vers le jumeau
s'écrit alors ``[2.5b-Calibration-Probabilites](2.5b-Calibration-Probabilites-CSharp.ipynb)``.

Le motif du nom nu appartient au carnet Python : appliqué au texte entier, il
donnait au libellé le nouveau nom PYTHON alors que la cible mène au carnet C#
(deux libellés faux au renommage de 02-ML-Cours : un dans un carnet, un dans le
CSV de traduction). Un nom nu dans un libellé se résout donc par la CIBLE du
lien, avant le passage des motifs.

Module pur : ni disque, ni git. ``rename_notebooks.rewrite_file`` l'appelle.
"""
from __future__ import annotations

import re
from urllib.parse import unquote

from nommage.rename_notebooks_plan import RefForms, _new_stem, _strip_final_kernel

#: Lien markdown vers un carnet : libellé sans crochet imbriqué, cible jusqu'à
#: ``.ipynb``, suivie d'une ancre, d'un titre ou de la parenthèse fermante.
LINK_RE = re.compile(
    r"\[(?P<label>[^\[\]\n]*)\]"
    r"\(<?(?P<target>[^()<>\s]+\.ipynb)(?=[#?)>\s])",
    re.IGNORECASE,
)

#: Contexte de DOCUMENTATION d'un renommage (D2, #24807) : la forme ancienne
#: est le membre GAUCHE d'une expression de transformation. La reecrire ferait
#: `nouveau -> nouveau` et detruirait la phrase qui documente le geste
#: (mesure : PARITY-INVENTORY.md, 21 remplacements, `X -> Y` devenus `Y -> Y`).
#:
#: L'EXTENSION de carnet peut s'interposer entre la forme citee et le
#: marqueur : la forme citee est le plus souvent la TIGNE, sans extension, et le
#: texte continue par `.ipynb devient ...` (#28323). Sans cette tolerance, la
#: garde lisait `.ipynb` la ou elle attendait le marqueur, ne reconnaittait pas
#: `devient`, et la ligne d'historique du registre devenait
#: `Y-CSharp.ipynb devient Y-CSharp.ipynb` -- une tautologie qui FAUSSAIT
#: l'historique du renommage.
#:
#: Seule l'extension `.ipynb` est toleree : c'est la seule extension que le
#: pilote renomme. Un `.rst` ou un `.py` qui suivrait la forme n'ouvre aucun
#: contexte de documentation et reste un referent a reecrire.
_RENAME_DOC_CONTEXT = re.compile(
    r"\s*(?:\.ipynb)?\s*(?:->|=>|→|⟶|devient\b|renomm[ée]e?\s+en\b)",
    re.IGNORECASE,
)

Patterns = list[tuple[RefForms, "re.Pattern[str]", str, str]]


def _bare_names(target_stem: str, patterns: Patterns) -> tuple[str, list[str]]:
    """Nouveau nom de la cible, et anciens noms nus qui la désignent.

    Seules comptent les formes dont ``build_patterns`` réécrit le nom sans
    extension : la règle qui écarte un nom trop générique reste à un seul
    endroit. Une cible au nom ambigu (deux carnets homonymes renommés
    différemment) ne rend aucun nom.
    """
    porteuses = [f for f, _pat, old, _new in patterns if old == f.stem]
    renommees = {_new_stem(f) for f in porteuses if f.stem == target_stem}
    if len(renommees) > 1:
        return target_stem, []
    nouveau = renommees.pop() if renommees else target_stem
    nus = {f.stem for f in porteuses
           if _strip_final_kernel(f.stem) == f.stem
           and _strip_final_kernel(_new_stem(f)) == _strip_final_kernel(nouveau)}
    if nouveau != target_stem:
        nus.add(_strip_final_kernel(target_stem))
    return nouveau, sorted(nus - {target_stem, nouveau}, key=len, reverse=True)


def relabel_twin_links(text: str, patterns: Patterns) -> tuple[str, int]:
    """Donne à chaque nom nu d'un libellé le nouveau nom de la cible du lien.

    Une phrase qui documente un renommage (``X -> Y``) garde son ancien nom.
    Rend le texte et le nombre de noms réécrits.
    """
    out: list[str] = []
    fait = 0
    dernier = 0
    for lien in LINK_RE.finditer(text):
        cible = unquote(lien.group("target")).rsplit("/", 1)[-1][:-len(".ipynb")]
        nouveau, nus = _bare_names(cible, patterns)
        if not nus:
            continue
        # Mêmes frontières que `build_patterns` pour un nom sans extension.
        motif = re.compile(r"(?<![\w-])(?:" + "|".join(map(re.escape, nus))
                           + r")(?![\w/-])")
        for m in motif.finditer(text, *lien.span("label")):
            if _RENAME_DOC_CONTEXT.match(text, m.end()):
                continue
            out += [text[dernier:m.start()], nouveau]
            dernier = m.end()
            fait += 1
    return "".join(out) + text[dernier:], fait
