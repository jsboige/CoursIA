#!/usr/bin/env python3
"""Retire la formule « sous-series = recherche en cours » des READMEs de serie (#29933).

Le defaut
---------
La phrase type des READMEs de serie range les sous-series parmi les **vitesses de
lecture**, au titre de la « recherche en cours » :

    Un README de serie se lit a plusieurs vitesses : le parcours principal par les
    numeros nus, l'approfondissement par les lettres, la recherche en cours par les
    sous-series et la section « Pour aller plus loin ».

Le depot ne connait que trois vitesses (#3973) : parcours principal, approfondisse-
ment, recherche -- et la recherche se lit dans les sections « Pour aller plus loin ».
Une sous-serie n'est pas une vitesse : c'est un **espace a part entiere**, qui prend
l'une des deux formes du mainteneur (mandat du 02/12, #29933) :

* **sous-domaine** -- des connaissances aussi accessibles et aussi importantes que
  celles de la serie mere ; leur escalier entre **tot** dans la numerotation
  principale, au palier ou leur sujet entre ;
* **banc de recherche** -- une partie plus speculative, isolee dans son repertoire,
  qui n'est pas necessaire au parcours principal ; un capstone **en extension**, en
  fin de numerotation, est acceptable.

Aucun script n'emet la phrase. Elle vient du gabarit de l'agent ``readme-updater``
et de la fixture ``conforming.md`` de l'organe de forme : aligner les deux emetteurs
ferme la classe, et ce fixer la purge du corpus.

La reparation
-------------
Remplacement **literal, au niveau de la clause**. Chaque URL et chaque ancre du
fichier reste byte-identique (seule la clause defectueuse change) : aucun lien ne
se casse. Six regles, toutes litterales :

=====================  ======================================================
Regle                  Portee
=====================  ======================================================
``PLURAL``             la clause au pluriel des READMEs (12 fichiers mesures)
``SINGULAR``           la clause au singulier de ``Search/Part4-Metaheuristics``
``BULLET``             la puce « Vous cherchez la recherche en cours » de Part4,
                       qui rangeait la sous-serie en tete de la recherche
``AGENT_BULLET``       la puce « recherche en cours » du gabarit de l'agent
``AGENT_SECTION``      la description de « ## Sous-series » du gabarit
``AGENT_CHECKLIST``    la ligne d'escalier de la checklist du gabarit
=====================  ======================================================

**Invariants**, verifies sur chaque fichier traite -- sans drapeau pour les
contourner ; le script refuse d'ecrire si l'un echoue :

1. **Idempotence** -- appliquer une seconde fois ne trouve plus rien.
2. **Conservation des liens** -- le multiensemble des destinations ``](...)`` est
   identique avant et apres (aucun lien ne disparait, aucun n'apparait). Seule la
   regle ``BULLET`` change l'**ordre** : elle remet la recherche avant la
   sous-serie, ce qui est le fond de la reparation ; les autres regles preservent
   l'ordre.
3. **Pas de caractere non-ASCII ajoute sous ``.claude/agents/``** -- le gabarit de
   l'agent est ecrit sans accents sur ses lignes reglees ; les regles ``AGENT_*``
   sont ASCII et le compte de caracteres non-ASCII du fichier ne bouge pas.

Ce que le script NE fait PAS
---------------------------
Il ne reecrit **pas** les sections « Sous-series » des READMEs : dire la forme de
chaque sous-serie demande de lire ses carnets, ce n'est pas une classe mecanique.
Il ne choisit pas ses cibles : un README dont le chemin est tenu par une PR ouverte
d'une autre lane se repare quand son porteur livre. Il ne verifie aucune autre
regle de forme -- ``check_readme_series_form.py`` reste l'organe de la structure.

Usage
-----
    python scripts/notebook_tools/reparation/fix_readme_subseries_formula.py --check <fichier|dossier>...
    python scripts/notebook_tools/reparation/fix_readme_subseries_formula.py --apply  <fichier|dossier>...
    python scripts/notebook_tools/reparation/fix_readme_subseries_formula.py --check --json .

``--check`` (par defaut) sort en 1 quand la vieille formule reste. Un dossier est
parcouru en ``rglob("*.md")``.
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

# --- les deux formes, dites une seule fois -----------------------------------
# Une sous-serie n'est pas une vitesse de lecture ; elle prend l'une des deux
# formes du mandat du 02/12. Les READMEs portent la forme plurielle, Part4 la
# forme singuliere (une seule sous-serie).
FORME_PLURIEL = (
    "Les sous-séries ne sont pas une vitesse de lecture : chacune est un espace à part entière, "
    "soit un sous-domaine aussi accessible que la série mère, soit un banc de recherche "
    "en extension du parcours principal."
)
FORME_SINGULIER = (
    "La sous-série n'est pas une vitesse de lecture : c'est un espace à part entière, "
    "soit un sous-domaine aussi accessible que la série mère, soit un banc de recherche "
    "en extension du parcours principal."
)

# --- les regles : (nom, ancien litteral, nouveau litteral) -------------------
# Ancien et nouveau sont des litteraux EXACTS, releves sur `origin/main` le
# 2026-12-05 (ec99c4a8d0e) : 12 READMEs et la fixture au pluriel, Part4 au
# singulier. Les regles AGENT_* ne matchent que le gabarit de l'agent.
RULES: tuple[tuple[str, str, str], ...] = (
    (
        "PLURAL",
        "la recherche en cours par les sous-séries et la section « Pour aller plus loin ».",
        "la recherche en cours dans la section « Pour aller plus loin ». " + FORME_PLURIEL,
    ),
    (
        "SINGULAR",
        "la recherche en cours par la sous-série et « Pour aller plus loin ».",
        "la recherche en cours dans la section « Pour aller plus loin ». " + FORME_SINGULIER,
    ),
    (
        "BULLET",
        "- **Vous cherchez la recherche en cours** : la [sous-série MGS vs mealpy]"
        "(#sous-séries-découverte), puis [« Pour aller plus loin »]"
        "(#pour-aller-plus-loin--niveau-recherche).",
        "- **Vous cherchez la recherche en cours** : [« Pour aller plus loin »]"
        "(#pour-aller-plus-loin--niveau-recherche). La [sous-série MGS vs mealpy]"
        "(#sous-séries-découverte) a son propre parcours : ce n'est pas une vitesse de lecture.",
    ),
    (
        "AGENT_BULLET",
        "- Vous cherchez la recherche en cours : **Sous-series** et **Pour aller plus loin**.",
        "- Vous cherchez la recherche en cours : **Pour aller plus loin**.\n"
        "- Vous cherchez une sous-serie : la section **Sous-series** dit sa forme. Une sous-serie "
        "n'est pas une vitesse de lecture, c'est un espace a part entiere.",
    ),
    (
        "AGENT_SECTION",
        "(Dossier de la sous-serie, notebook d'escalier (capstone) qui la presente depuis "
        "le parcours principal, et sa propre table au meme format. La ligne du capstone dans "
        "la table du parcours principal renvoie a la sous-serie.)",
        "(Dossier de la sous-serie, notebook d'escalier (capstone) qui la presente depuis "
        "le parcours principal, et sa propre table au meme format. La ligne du capstone dans "
        "la table du parcours principal renvoie a la sous-serie. La section annonce la forme "
        "de la sous-serie : sous-domaine -- aussi accessible et aussi important que la serie "
        "mere, escalier tot dans la numerotation principale, au palier ou son sujet entre ; "
        "banc de recherche -- plus speculatif, non necessaire au parcours principal, capstone "
        "en extension.)",
    ),
    (
        "AGENT_CHECKLIST",
        "- [ ] Chaque sous-serie a son escalier : une ligne du parcours principal (idealement "
        "son capstone) qui la presente et y renvoie",
        "- [ ] Chaque sous-serie a son escalier, et sa forme annoncee : une ligne du parcours "
        "principal (idealement son capstone) qui la presente et y renvoie, et une section qui "
        "dit si elle est sous-domaine ou banc de recherche",
    ),
)

RULE_NAMES = tuple(name for name, _, _ in RULES)

# Les destinations de liens markdown : la liste doit etre inchangee par le passage.
_DESTINATION = re.compile(r"\]\(([^)]+)\)")


def destinations(text: str) -> list[str]:
    """Destinations des liens markdown, dans l'ordre du texte."""
    return _DESTINATION.findall(text)


def check_text(text: str) -> dict[str, int]:
    """Nombre d'occurrences de chaque vieux litteral encore present dans ``text``."""
    return {name: text.count(old) for name, old, _ in RULES if text.count(old)}


def apply_text(text: str) -> tuple[str, dict[str, int]]:
    """Rend le texte repare et le compte de remplacements par regle."""
    hits: dict[str, int] = {}
    for name, old, new in RULES:
        n = text.count(old)
        if n:
            hits[name] = n
            text = text.replace(old, new)
    return text, hits


def _non_ascii(text: str) -> int:
    return sum(1 for ch in text if ord(ch) > 127)


def process(path: Path, apply: bool) -> tuple[dict[str, int], dict[str, int]]:
    """Verifie (ou repare) un fichier : ``(corriges par regle, restants par regle)``.

    En mode ``check`` (ou si le fichier est deja sain), rien n'est ecrit et le
    premier membre est vide. En mode ``apply``, les trois invariants de la
    docstring sont verifies avant l'ecriture ; une violation leve ``SystemExit``
    et rien n'est ecrit.
    """
    raw = path.read_bytes()
    text = raw.decode("utf-8")
    before = check_text(text)
    if not apply or not before:
        return {}, before

    fixed, hits = apply_text(text)
    # Invariant 1 : idempotence.
    again = check_text(fixed)
    if again:
        raise SystemExit(
            "INVARIANT VIOLE (idempotence) sur %s : %s reste(nt) apres passage"
            % (path, ", ".join(again))
        )
    # Invariant 2 : conservation des liens (multiensemble : l'ordre peut changer
    # pour BULLET, qui remet la recherche avant la sous-serie).
    if sorted(destinations(fixed)) != sorted(destinations(text)):
        raise SystemExit(
            "INVARIANT VIOLE (liens) sur %s : les destinations markdown ont change"
            % path
        )
    # Invariant 3 : pas de non-ASCII ajoute au gabarit d'un agent.
    if ".claude" in path.parts and "agents" in path.parts and _non_ascii(fixed) != _non_ascii(text):
        raise SystemExit(
            "INVARIANT VIOLE (ASCII) sur %s : %d -> %d caracteres non-ASCII"
            % (path, _non_ascii(text), _non_ascii(fixed))
        )
    # ``newline="\n"`` n'est pas cosmetique : sans lui, ``write_bytes`` mis a part,
    # l'ecriture texte traduirait chaque ``\n`` en CRLF sous Windows et noierait
    # le diff. On passe par les octets pour ne rien traduire du tout.
    path.write_bytes(fixed.encode("utf-8"))
    return hits, check_text(fixed)


# --- controles positifs : le fixer DOIT tirer sur le connu-mauvais -----------
_SENTENCE_PLURAL = (
    "Un README de série se lit à plusieurs vitesses : le parcours principal par les numéros nus, "
    "l'approfondissement par les lettres, la recherche en cours par les sous-séries et la section "
    "« Pour aller plus loin ». Le principe est exposé à la racine du dépôt, dans "
    "[« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture)."
)
_SENTENCE_SINGULAR = (
    "Un README de série se lit à plusieurs vitesses : le parcours principal par les numéros nus, "
    "l'approfondissement par les lettres, la recherche en cours par la sous-série et "
    "« Pour aller plus loin ». Le principe est exposé à la racine du dépôt, dans "
    "[« Choisir sa vitesse de lecture »](../../../README.md#choisir-sa-vitesse-de-lecture)."
)
_BULLET_BAD = (
    "- **Vous cherchez la recherche en cours** : la [sous-série MGS vs mealpy]"
    "(#sous-séries-découverte), puis [« Pour aller plus loin »]"
    "(#pour-aller-plus-loin--niveau-recherche)."
)
# Formes deja conformes ou hors classe : une regle trop large les casserait.
_CONFORMANT_PLANNERS = (
    "Un README de série se lit à plusieurs vitesses : le parcours principal par les numéros nus, "
    "l'approfondissement par les lettres, la recherche en cours par la section « Pour aller plus loin »."
)
_HORS_CLASSE = (
    "Un README de série se lit à plusieurs vitesses : le parcours principal par les numéros nus, "
    "l'approfondissement par les lettres, la recherche en cours par les ponts inter-séries.",
    "Un README de série se lit à plusieurs vitesses : le parcours principal par les numéros nus, "
    "l'approfondissement par les lettres, la recherche en cours par les carnets de niveau Recherche.",
    "- **Vous cherchez la recherche en cours** : allez directement à "
    "[« Pour aller plus loin »](#pour-aller-plus-loin--niveau-recherche).",
)

_fixed_plural, _hits_plural = apply_text(_SENTENCE_PLURAL)
assert _hits_plural == {"PLURAL": 1}, "CONTROLE: aveugle a la phrase pluriel connue-mauvaise"
assert FORME_PLURIEL in _fixed_plural, "CONTROLE: la forme pluriel manque a la sortie"
assert sorted(destinations(_fixed_plural)) == sorted(destinations(_SENTENCE_PLURAL)), \
    "CONTROLE: casse un lien"
assert destinations(_fixed_plural) == destinations(_SENTENCE_PLURAL), \
    "CONTROLE: change l'ordre des liens"
assert "par les sous-séries" not in _fixed_plural, "CONTROLE: la formule survit au passage"
assert check_text(_fixed_plural) == {}, "CONTROLE: non idempotent"

_fixed_singular, _hits_singular = apply_text(_SENTENCE_SINGULAR)
assert _hits_singular == {"SINGULAR": 1}, "CONTROLE: aveugle a la phrase singuliere"
assert FORME_SINGULIER in _fixed_singular, "CONTROLE: la forme singuliere manque a la sortie"
assert destinations(_fixed_singular) == destinations(_SENTENCE_SINGULAR), "CONTROLE: casse un lien"

_fixed_bullet, _hits_bullet = apply_text(_BULLET_BAD)
assert _hits_bullet == {"BULLET": 1}, "CONTROLE: aveugle a la puce de Part4"
assert sorted(destinations(_fixed_bullet)) == sorted(destinations(_BULLET_BAD)), \
    "CONTROLE: la puce perd un lien"
assert _fixed_bullet.index("(#pour-aller-plus-loin") < _fixed_bullet.index("(#sous-séries"), \
    "CONTROLE: la sous-serie reste en tete de la recherche"

for _name, _old, _new in RULES:
    assert _old != _new, "CONTROLE: regle %s sans effet" % _name
    # Une regle qui « complete » une ligne en gardant son ancien litteral comme
    # prefixe du nouveau se re-triggerait a chaque passage (mesure du 2026-12-05 :
    # l'invariant d'idempotence a refuse l'ecriture du gabarit pour cette raison).
    # Chaque regle REMPLACE : son nouveau litteral ne contient jamais l'ancien.
    assert _old not in _new, "CONTROLE: regle %s re-emet l'ancien litteral" % _name
    if _name.startswith("AGENT_"):
        assert all(ord(ch) < 128 for ch in _old + _new), \
            "CONTROLE: la regle %s n'est pas ASCII" % _name
assert {n for n in RULE_NAMES if n.startswith("AGENT_")} == {
    "AGENT_BULLET", "AGENT_SECTION", "AGENT_CHECKLIST"}, "CONTROLE: une regle AGENT_* sans garde ASCII"

assert check_text(_CONFORMANT_PLANNERS) == {}, "CONTROLE: tire sur la forme deja conforme"
for _line in _HORS_CLASSE:
    assert check_text(_line) == {}, "CONTROLE: tire sur une ligne hors classe : %r" % _line[:60]

assert len({name for name in RULE_NAMES}) == len(RULES), "CONTROLE: deux regles de meme nom"


def _iter_targets(targets: list[Path]) -> list[Path]:
    files: list[Path] = []
    for target in targets:
        if target.is_dir():
            files.extend(sorted(target.rglob("*.md")))
        else:
            files.append(target)
    return files


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("targets", nargs="+", type=Path, help="fichiers ou dossiers a parcourir")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="rapporter sans ecrire (defaut)")
    mode.add_argument("--apply", action="store_true", help="ecrire les corrections")
    parser.add_argument("--json", action="store_true", help="sortie machine")
    args = parser.parse_args(argv)

    apply = bool(args.apply)
    files = _iter_targets(args.targets)
    report: list[dict] = []
    missing: list[str] = []
    for path in files:
        try:
            done, remaining = process(path, apply)
        except (OSError, UnicodeDecodeError) as exc:
            missing.append(path.as_posix())
            print("  SKIP %s (%s)" % (path, exc), file=sys.stderr)
            continue
        if done or remaining:
            report.append({
                "chemin": path.as_posix(),
                "corriges": done,
                "restent": remaining,
            })

    total_rest = sum(sum(item["restent"].values()) for item in report)
    total_done = sum(sum(item["corriges"].values()) for item in report)
    if args.json:
        print(json.dumps(
            {
                "mode": "apply" if apply else "check",
                "corrigees": total_done,
                "occurrences": total_rest,
                "fichiers": report,
                "illisibles": missing,
            },
            ensure_ascii=False, indent=1,
        ))
    else:
        for item in report:
            parts = ["%s x%d" % kv for kv in sorted(item["corriges"].items())]
            parts += ["RESTE %s x%d" % kv for kv in sorted(item["restent"].items())]
            print("  %s : %s" % (item["chemin"], ", ".join(parts)))
        print("\n%d corrigee(s), %d occurrence(s) restantes de la vieille formule, "
              "dans %d fichier(s) sur %d"
              % (total_done, total_rest, len(report), len(files)))
    return 1 if total_rest else 0


if __name__ == "__main__":
    raise SystemExit(main())
