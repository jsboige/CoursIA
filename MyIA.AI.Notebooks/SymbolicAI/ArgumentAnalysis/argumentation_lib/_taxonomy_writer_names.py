# ==============================================================================
# Copy from EPITA-IS (2025-Epita-Intelligence-Symbolique), adaptation locale declaree
# Source file : argumentation_analysis/utils/taxonomy_loader.py
# Source commit: 303aa6cd
# Source LICENSE: MIT (Copyright (c) 2025 jsboigeEpita)
# CoursIA copy: MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/argumentation_lib/_taxonomy_writer_names.py
# Copy LICENSE : MIT (inherited from upstream)
# Issue de pilotage #16457 (tronc EPITA, lot 3) -- See #16457 ; decision sur #29732
#
# ADAPTATION LOCALE DECLAREE : la constante et la fonction amont sont telles
# quelles (SHA1 de la fonction : 01f0f3d605b55fb622e624d08effebaa16906e63). Elles appellent deux resolveurs du
# module amont, ``taxonomy_definition`` et ``taxonomy_chain``, qui lisent le CSV
# de la taxonomie ; ce module amont (622 lignes) n'est pas vende, et le
# ``_taxonomy_loader.py`` du dossier (a8025f60, juillet) ne les connait pas.
# Les deux resolveurs sont donc fournis ici sous leur forme vide : ``""`` et
# ``None``. La fonction amont retombe alors sur son dernier repli, qui retire le
# segment entre guillemets du nom enregistre -- un nom sans son exemple reste
# vrai (commentaire amont). Tout nom sans guillemet est rendu octet pour octet.
# ==============================================================================
from __future__ import annotations

import re
from typing import List, Optional

_QUOTED_SEGMENT_RE = re.compile(r"«[^»]*»")


def taxonomy_definition(fallacy_type: str, taxonomy_path: Optional[str]) -> str:
    """Resolution de taxonomie non portee : aucune definition ne se resout."""

    return ""


def taxonomy_chain(taxonomy_path: str) -> Optional[List[str]]:
    """Resolution de taxonomie non portee : aucune chaine ne se resout."""

    return None


def generic_fallacy_name(fallacy_type: str, taxonomy_path: Optional[str] = None) -> str:
    """The name a WRITER may print for one detection (#3493).

    A leaf name carrying an example in guillemets is not a quotation from the
    document. Cycle 4b's judge read « la France qui se lève tôt » as the
    speaker's own appeal on a document that never uses the slogan (M2, 4/6):
    the writer had received the taxonomy's name for the procedure and wrote it
    as the text's words. At the writers' entry the fix is subtraction — the
    leaf's generic line (``desc_fr``, measured present for all four rows)
    replaces the name, and the label's chain still names the branch. The
    slogan never reaches a prompt.

    Every other name is returned unchanged, byte for byte. The detector, the
    state and the export keep the taxonomy's real name: only this
    writer-facing view changes, and the CSV stays untouched (it is upstream
    Argumentum data, integrity guard #1956 — a renaming proposal goes to the
    partner).
    """
    name = str(fallacy_type or "")
    if not _QUOTED_SEGMENT_RE.search(name):
        return name
    generic = taxonomy_definition(name, taxonomy_path)
    if generic:
        return generic
    chain = taxonomy_chain(str(taxonomy_path or "")) or []
    if len(chain) > 1 and not _QUOTED_SEGMENT_RE.search(chain[-2]):
        return chain[-2]
    # Unreachable on the vendored file (all four resolve above); a frame
    # without its example is still true, and the slogan stays out either way.
    return _QUOTED_SEGMENT_RE.sub("", name).strip(" «»()")
