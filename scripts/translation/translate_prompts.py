#!/usr/bin/env python3
"""Consignes de traduction du moteur T3 (#35372, étape 1).

Source unique des textes envoyés au modèle et du budget de sortie d'une
requête. La passe unitaire (`translate_csv.py`) et l'API Batch
(`translate_batch.py`) lisent les mêmes consignes : un lot et un appel unitaire
doivent recevoir mot pour mot la même demande, sinon les deux voies ne
produiraient pas le même genre de traduction.

Module feuille : ni réseau, ni clé, ni CSV. Les noms affichés des langues
cibles vivent ici (`LANG_NAMES`) ; l'univers des langues, lui, appartient à
`check_perimeter.TARGET_LANGS`.

La consigne des cellules de code (commentaires et chaînes affichées traduits,
logique intacte, contrôle mécanique) est l'étape 2 de #35372.
"""
from __future__ import annotations

# Noms affichés des cibles, dans leur propre langue : ils entrent dans la
# consigne (« Translate the following French Markdown into {lang_name} »).
# Les clés sont les codes de check_perimeter.TARGET_LANGS.
LANG_NAMES = {
    "en": "English",
    "ru": "Russian",
    "pt": "Portuguese",
    "es": "Spanish",
    "ar": "Arabic",
    "fa": "Persian",
    "zh": "Chinese (Simplified)",
}


def max_tokens_for(fr_text: str, max_tokens_cap: int = 8000, max_tokens_floor: int = 1500) -> int:
    """Budget de sortie d'une cellule : proportionnel à la source, borné.

    Quatre caractères par jeton en entrée, marge de 1,6 plus 800 jetons ;
    hérité du fork Argumentum (floor 1500 / cap 8000, dimensionné au champ).
    Une réponse qui bute sur ce budget est tronquée : l'appelant ne la garde
    pas (`stop_reason` différent de `end_turn`).
    """
    approx_in = len(fr_text) / 4
    return max(max_tokens_floor, min(max_tokens_cap, int(approx_in * 1.6) + 800))


def markdown_messages(fr_text: str, target_lang: str) -> tuple[str, str]:
    """Messages (system, user) d'une cellule markdown, dans la langue cible.

    Prompt adapté d'Argumentum (HTML prose) -> markdown pédagogique CoursIA :
    préserve fences de code, inline code, math ($...$), structure markdown
    (headings, listes, liens). Rendu natif dans la langue cible (Cyrillic / CJK /
    arabe). Le code lui-même n'est PAS traduit (seul le prose markdown l'est).

    CONTRAT : ces textes sont envoyés tels quels au modèle, par les deux
    fournisseurs. Toute modification change la sortie de toutes les passes
    suivantes ; `test_anthropic_provider.py` les épingle.
    """
    lang_name = LANG_NAMES[target_lang]
    sys_msg = (
        "You are a professional translator for CoursIA, a French educational repository "
        "of AI notebooks (machine learning, symbolic AI, probabilistic programming). "
        "You translate pedagogical Markdown content from French.")
    user_msg = (
        f"Translate the following French Markdown into {lang_name}.\n"
        "STRICT RULES:\n"
        "- Preserve ALL fenced code blocks (```...```), inline code (`...`), and math "
        "($...$, $$...$$) EXACTLY as-is. Never translate code or formulas — only the "
        "prose around them.\n"
        "- Preserve Markdown structure (headings #, lists -/*, links [text](url), "
        "blockquotes >, tables). Keep the same number and order of structural elements.\n"
        "- Keep proper nouns, library/API names, and identifiers consistent.\n"
        "- Write in the target language's native script (Cyrillic for Russian, CJK for "
        "Chinese, Arabic script for Arabic/Persian).\n"
        "- Return ONLY the translated Markdown. No explanation, no fences around the "
        "whole output, no preamble.\n\n"
        f"FRENCH MARKDOWN TO TRANSLATE:\n{fr_text}")
    return sys_msg, user_msg


def code_messages(code_text: str, target_lang: str) -> tuple[str, str]:
    """Messages (system, user) d'une cellule de code, dans la langue cible.

    Consigne propre aux cellules de code (étape 2 de #35372) : seuls les
    commentaires et les chaînes affichées sont traduits ; la logique, les
    identifiants, les clés de données et les directives restent intacts, et
    le contrôle mécanique de ``check_code_translation`` vérifie la réponse.

    CONTRAT : ces textes sont envoyés tels quels au modèle, par les deux
    voies (passe unitaire et API Batch). Toute modification change la sortie
    de toutes les passes suivantes ; les tests les épingle.
    """
    lang_name = LANG_NAMES[target_lang]
    sys_msg = (
        "You are a professional translator for CoursIA, a French educational repository "
        "of AI notebooks (machine learning, symbolic AI, probabilistic programming). "
        "You translate only the comments and user-facing strings of code cells "
        "from French.")
    user_msg = (
        f"Translate the following French code cell into {lang_name}.\n"
        "STRICT RULES:\n"
        "- Translate ONLY comments and user-facing strings: arguments of "
        "print/display/Console.WriteLine/println!/Console.Write, docstrings, "
        "and similar display calls. Translate the text around interpolation "
        "holes, never the holes themselves.\n"
        "- NEVER change: the logic, identifiers (variable, function, class and "
        "imported names), data keys (dict keys, DataFrame indexes, column "
        "names), non-displayed strings (paths, keys, format specifiers), "
        "directives (#r \"nuget: ...\", #load, #nullable, #! magics, import, "
        "open), or interpolation holes {...} — keep them byte-identical.\n"
        "- Keep the same number of string literals, the same structure, and "
        "the same indentation as the source.\n"
        "- Write in the target language's native script (Cyrillic for Russian, "
        "CJK for Chinese, Arabic script for Arabic/Persian).\n"
        "- Return ONLY the complete translated code. No explanation, no "
        "fences around the whole output, no preamble.\n\n"
        f"FRENCH CODE TO TRANSLATE:\n{code_text}")
    return sys_msg, user_msg


def messages_for(cell_type: str, fr_text: str, target_lang: str) -> tuple[str, str]:
    """Consignes d'une cellule selon son type : ``"code"`` vers
    ``code_messages``, tout le reste vers ``markdown_messages``."""
    if cell_type == "code":
        return code_messages(fr_text, target_lang)
    return markdown_messages(fr_text, target_lang)
