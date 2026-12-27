#!/usr/bin/env python3
"""Recensement des cellules de lecture scindees « Lecture » puis « Lecture chiffree ».

Demande user (nit #16554, 2026-09-17, parapluie #16762) : quand un notebook
porte deja une cellule « Lecture », la tranche de densite suivante ajoute une
seconde cellule d'interpretation -- « Lecture chiffree » -- au lieu de
fusionner. Resultat : deux cellules d'interpretation consecutives avec
recouvrement PARTIEL de contenu, l'une derriere l'autre. Ce n'est pas un
doublon franc (les deux cellules disent des choses differentes ET se
repetent en partie) : un detecteur de duplication verbatim ne le voit pas,
et pedagogiquement le lecteur ne sait plus laquelle fait foi.

Tranche T7 (#26364) : la COUCHE de DETECTION des cellules de lecture (les
predicats de cellule, le classement en paires consecutives, le DIFF base /
tete et le compte de lectures par sortie) vit dans
`scripts/notebook_tools/split_reading_detect.py` -- un module PUR (ni disque,
ni reseau, ni horloge, ni ecriture, ni code de sortie). Cet organe garde la
MESURE (le disque, git), le RENDU et les CODES DE SORTIE : il ne fait plus que
poser la QUESTION au module pur et appliquer ce qu'il decide. Les noms restent
accessibles depuis cet organe -- l'espace de noms public ne change pas.

Ce script fait le RECENSEMENT structurel + la mesure de recouvrement :

  1. Signal structurel : paires de cellules markdown CONSECUTIVES dont les
     titres sont des en-tetes d'interpretation (Lecture / Lecture chiffree /
     Interpretation / Analyse). Sous-classes :
       - ``named_split``   : « Lecture ... » puis « Lecture chiffree ... » --
                             le defaut nomme par le user ;
       - ``generic_pair``  : autre couple d'en-tetes d'interpretation consecutifs.
  2. Mesure de recouvrement entre les deux cellules : Jaccard sur les mots
     pleins + containment des mots rares intra-notebook (df <= 4, meme
     mecanique que detect_repeated_prose.py signal B, reutilise par import).

Variante secondaire ``separated_by_code`` : meme couple d'en-tetes separe par
UNE cellule de code (la lecture chiffree interprete la sortie) -- signale
separement, le defaut user est la paire consecutive.

Le seuil de recouvrement N'EST PAS un verdict de fusion : la fusion est une
decision pedagogique par notebook (acceptance #16762). Le recensement dit
ou regarder ; il ne dit pas quoi couper.

Mode DIFF (#17464) : ``detect_added_readings`` signale les cellules markdown
INSEREES dans une PR qui violent la regle user « une sortie = une lecture » :

  - ``SECOND_READING``      : cellule markdown ajoutee sous une sortie de code
                              qui porte **plus de lectures en tete qu'en base**
                              (les bases de la campagne #13410 ajoutaient des
                              paragraphes *sans en-tete* derives de la lecture --
                              invisibles au detecteur consecutive). Le constat
                              est un **compte par sortie**, pas un jugement par
                              cellule : voir la decision #17044 ci-dessous ;
  - ``READING_BEFORE_CODE`` : cellule markdown ajoutee directement devant une
                              cellule de code AVEC sortie ET sans code execute
                              au-dessus d'elle (la lecture doit suivre la
                              sortie, pas la preceder ; sous un code execute,
                              le compte par sortie prend le relais -- #17044,
                              decision c.5877090210) ;
  - ``EXERCISE_READING``    : cellule markdown ajoutee juste apres une cellule
                              d'exercice (stub sans sortie) -- l'etudiant ne
                              verra pas la lecture tant qu'il n'a pas complete.

Le mode diff prend deux notebooks en argument (``--base``) et signale chaque
cellule ajoutee (par multiset de sources) dont la **nouvelle** position viole
la regle. La difference des en-tetes vides vient de la campagne #17021
(26 lectures inserees sur App-01-NQueens-Python, 16 sur App-14b-ConnectFour) qui
passait sous l'organe consecutive d'origine -- le veto user dit pourtant la
meme regle.

Decision #17044 (ai-01, c.5836401913) : le cliquet **compte**, il ne diffe pas
les sources. Un ``SECOND_READING`` n'existe que si le nombre de lectures
rattachees a une MEME sortie de code augmente entre la base et la tete ; la
sortie est identifiee par la source de sa cellule de code. Une cellule markdown
dont la source est neuve n'est pas, a elle seule, un ajout. Trois
discriminants topologiques accumules avant cette decision (revision au meme
slot, id de base encore present, « premiere lecture legitime ») sont retires :
chacun ne couvrait qu'une variante du meme geste, et le dernier *avalait une
addition reelle* -- une lecture posee a un slot ou la base portait deja de la
markdown etait classee en revision meme quand le compte montait (#17062, 6
sites). Un 4e discriminant « fusion par absorption » (recouvrement de mots) a
ete ecarte : il ajoutait un seuil de plus a un empilement qui avait deja rate
deux fois cette classe.

Carve-out #17777 (decision ai-01 2026-09-25, « option a ») : deux formes
canoniques du depot n'ont jamais ete des lectures, et le mode diff les
signalait :

  - l'**enonce d'exercice** ``## Exercice N`` place a cote de son stub
    (enonce visible, stub separe, compte par ``count_exercises``) -- il tombait
    dans ``READING_BEFORE_CODE`` quand il precede son stub, dans
    ``EXERCISE_READING`` quand il suit le stub precedent. Replier ces enonces
    en commentaires ``#`` degraderait la lecture pour satisfaire l'organe :
    c'est l'option ecartee. Le carve-out ne s'applique PAS a une interpretation
    deguisee sous un titre d'exercice (en-tete d'interpretation dissimule, ou
    citation d'une sortie) -- elle reste signalee ;
  - l'**en-tete de section** (``## 2. Tests statistiques``, ``## Conclusion``,
    meme suivi de plusieurs paragraphes) n'est pas une « lecture deja
    presente » : la premiere lecture posee derriere un code qui n'en avait pas
    est le geste prescrit, pas un doublonnage. Le discriminant est le titre,
    pas la longueur du corps. ``is_reading_or_prose`` le porte -- c'est le
    predicat que le releve par sortie (#17044) consomme aussi. Le principe
    s'etend a ``READING_BEFORE_CODE`` (``is_section_intro``) : un en-tete de
    section devant une cellule de code AVEC sortie introduit ce code, il ne
    commente pas une sortie -- mesure #18050 : 3 FPs ``### 8.x R0N`` devant
    leur ``#check``. L'exemption ne couvre PAS l'en-tete devant un stub
    d'exercice (garde-fou d'origine, test
    ``test_carveout_ne_couvre_pas_un_titre_de_section``).

Carve-out #18602 -- conversion code->md en place : quand
une cellule de code EXECUTE (avec ``execution_count`` ou ``outputs``) est
convertie en cellule markdown (fence ````python``, meme id, meme position
index), elle n'est PAS une lecture ajoutee : la lecture md qui suit reste
legitime et son rattachement a la sortie precedente (compte par sortie) ne
bouge pas. La garde discrimine par id commun positionnel entre la tete et
la base : un id neuf (cellule ajoutee reellement) n'est pas couvert, ce qui
preserve la sensibilite du cliquet aux ajouts reels. Deuxieme pass couvert
dans la liste ``attached`` : exclure les cellules dont l'id existait deja en
base (le main loop les a traitees comme reecritures, pas comme ajouts).
Repro : self-test 7 (negatif 4 dans ``self_test()`` ci-dessous), qui pinne
la topologie du FP #18602 (PR #18440, Lean-10 c.60-c.65).

Mode CLIQUET (#17044) : ``--base-ref <ref> [--head HEAD]`` compare chaque carnet
modifie entre la base et la tete et rend le verdict du cliquet -- rouge
seulement si la PR **augmente** ce que l'organe voit sur un carnet qu'elle
touche :

  - ``regressed`` = au moins un CONSTAT nomme. Le constat est lui-meme
    l'augmentation : pour ``SECOND_READING``, le nombre de lectures rattachees a
    une MEME sortie de code monte entre la base et la tete (decision #17044,
    c.5836401913) ; pour les deux autres buckets, la place de la cellule ajoutee.
    Le compte des paires consecutives n'est plus un verdict -- une hausse qui ne
    vient d'aucune sortie (encarts, transitions) n'est pas une violation. Les
    findings deja sur ``main`` sont donc *grandfathered* : c'est un cliquet, pas
    un plancher absolu.
  - les renames sont resolus via ``--name-status -M`` (un carnet renomme est lu
    a son ANCIEN chemin dans la base -- sans quoi le renommage passerait pour un
    ajout et tous ses findings pour des augmentations) ;
  - une base irresoluble est une ERREUR (rc=1), jamais un cliquet vide : lire un
    carnet absent de la base comme « ajoute » ferait rougir la PR entiere sur un
    probleme de fetch.

``--self-test`` joue sept controles, hors git et hors reseau : trois positifs
(lecture empilee nommee ; lecture ajoutee SANS en-tete, invisible au detecteur
consecutive ; fusion blanche **plus** une lecture ajoutee sur une AUTRE sortie)
et quatre negatifs (deux lectures fusionnees en une ; modification de code sans
lecture ajoutee ; encart sans code execute au-dessus ; carve-out #18602
code->md : la lecture legitime qui suit la conversion n'est pas ajoutee -- voir
bloc dedie ci-dessus).

Codes de retour : 0 = aucun finding ; 1 = cible introuvable, fichier designe
illisible, ou base irresoluble ; 2 = findings (avec --fail-on-findings). En mode
dossier, un carnet illisible est **rapporte sur stderr et saute** : il
n'interrompt pas le recensement et ne fait pas rougir le scan (cf #17044).
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

# Tranche T7 (#26364) : la COUCHE de DETECTION des cellules de lecture sort
# dans `split_reading_detect.py` -- un module PUR (ni disque, ni reseau, ni
# horloge, ni ecriture, ni code de sortie), dont l'ARBRE SYNTAXIQUE est verifie
# par `scripts/tests/test_split_reading_detect.py`. L'organe garde la MESURE
# (le disque, git), le RENDU et les CODES DE SORTIE : il ne fait plus que
# poser la QUESTION au module pur et appliquer ce qu'il decide.
#
# Les noms ci-dessous sont RE-EXPORTES tels quels : l'espace de noms public de
# l'organe ne change pas -- les imports existants (`detect`,
# `detect_added_readings`, `is_exercise_statement`, `is_reading_or_prose`...)
# restent valides pour les appelants comme pour les suites de tests.
from split_reading_detect import (  # noqa: E402,F401
    CLOSING_NAV_TITLE_RE,
    EXERCISE_STATEMENT_TITLE_RE,
    EXERCISE_TOKENS,
    HIDDEN_INTERPRETATION_HEADING_RE,
    INTERPRETATION_RE,
    MAX_DF,
    META_NOTICE_TAGS,
    NAMED_FIRST_RE,
    NAMED_SECOND_RE,
    OUTPUT_CITATION_RE,
    SECTION_TITLE_AFTER_EXERCISE_RE,
    STEP_BOLD_LABEL_RE,
    STEP_LABEL_WORD_RE,
    TITLE_STRIP_RE,
    _PURE_FENCE_RE,
    _attached_sources,
    _bucket_for,
    _classify_context,
    _finding,
    _first_title_line,
    _governing_header,
    _is_pure_fence,
    _output_key_above,
    _section_header,
    cell_output_text,
    cell_source,
    cell_title,
    deaccent,
    detect,
    detect_added_readings,
    increased_outputs,
    is_credited_example_code,
    is_exercise_cell,
    is_exercise_statement,
    is_interpretation_title,
    is_named_second,
    is_reading_cell,
    is_reading_or_prose,
    is_section_intro,
    is_step_transition,
    looks_like_reading_after_exercise,
    meta_notice_tag,
    overlap_metrics,
    readings_by_output,
    title_line_index,
)

REPO_ROOT = Path(__file__).resolve().parents[2]



def iter_notebooks(root: Path) -> list[Path]:
    skip_parts = {".lake", "_output", ".ipynb_checkpoints", "node_modules", "_peters"}
    return sorted(
        p for p in root.rglob("*.ipynb")
        if not (skip_parts & set(p.parts))
    )


def _read_nb(path: Path) -> dict:
    """Lecture tolerante : un carnet corrompu leve JSONDecodeError, handled
    par l'appelant (cf #17044)."""
    return json.loads(path.read_text(encoding="utf-8"))


# --- #17044 : mode CLIQUET -- delta base vs PR -------------------------------

SKIP_PARTS = {".lake", "_output", ".ipynb_checkpoints", "node_modules", "_peters"}


def _git(args: list[str], cwd: str | Path | None = None) -> str | None:
    """Sortie stdout d'une commande git, ou None si elle echoue."""
    try:
        out = subprocess.run(
            ["git", "-c", "core.quotePath=false", *args], cwd=cwd, capture_output=True,
            encoding="utf-8", errors="replace", check=False,
        )
    except OSError:
        return None
    return out.stdout if out.returncode == 0 else None


def resolve_base(base: str, head: str = "HEAD",
                 cwd: str | Path | None = None) -> str | None:
    """merge-base(base, head), ou None si la base est irresoluble.

    Le point de comparaison est ``head``, pas le HEAD du depot : la lane passe
    toujours ``HEAD``, mais rejouer une PR non encore mergee (controle
    positif) exige de comparer a SA tete, pas a la branche courante.
    """
    out = _git(["merge-base", base, head], cwd=cwd)
    if out and out.strip():
        return out.strip()
    # merge-base echoue aussi quand l'historique est superficiel ; on accepte
    # alors la ref elle-meme, mais seulement si elle existe vraiment.
    verify = _git(["rev-parse", "--verify", f"{base}^{{commit}}"], cwd=cwd)
    return verify.strip() if verify and verify.strip() else None


def changed_notebook_pairs(base: str, head: str = "HEAD",
                           cwd: str | Path | None = None) -> list[tuple[str | None, str]]:
    """(chemin en base, chemin en tete) pour chaque carnet touche.

    ``--name-status -M`` : un rename sort en ``R<score>  ancien  nouveau``, et
    c'est l'ANCIEN chemin qui porte le contenu de base. Le lire au nouveau
    chemin rendrait ``None``, et le carnet renomme serait vu comme ajoute --
    tous ses findings deviendraient des augmentations (#17044).
    """
    out = _git(["diff", "--name-status", "-M", base, head, "--", "*.ipynb"], cwd=cwd)
    if out is None:
        return []
    pairs: list[tuple[str | None, str]] = []
    for line in out.splitlines():
        parts = line.split("\t")
        if len(parts) < 2:
            continue
        status = parts[0].strip()
        if status.startswith("D"):
            continue  # carnet supprime : rien a comparer
        if status.startswith("R") or status.startswith("C"):
            if len(parts) < 3:
                continue
            base_path, head_path = parts[1], parts[2]
        else:
            base_path, head_path = parts[1], parts[1]
        head_posix = head_path.strip().replace("\\", "/")
        base_posix = base_path.strip().replace("\\", "/")
        if SKIP_PARTS & set(Path(head_posix).parts):
            continue
        pairs.append((base_posix, head_posix))
    return sorted(pairs, key=lambda p: p[1])


def read_notebook_at(ref: str, path: str,
                     cwd: str | Path | None = None) -> dict | None:
    """Carnet JSON a une ref git (None = absent ou illisible)."""
    raw = _git(["show", f"{ref}:{path}"], cwd=cwd)
    if raw is None:
        return None
    try:
        return json.loads(raw)
    except ValueError:
        return None


def ratchet_rows(base_ref: str, head: str = "HEAD",
                 cwd: str | Path | None = None) -> list[dict] | None:
    """Lignes du cliquet : une par carnet touche. None = base irresoluble."""
    base = resolve_base(base_ref, head, cwd=cwd)
    if base is None:
        return None
    rows: list[dict] = []
    for base_path, head_path in changed_notebook_pairs(base, head, cwd=cwd):
        if "/_archive/" in f"/{head_path}":
            # Convention `_archive/` (docs/reference/_archive-convention.md) :
            # chaque carnet archive porte une banniere tombstone en tete de
            # fichier -- markdown avant code par construction. La regle
            # pedagogique ne s'applique plus a un carnet sorti du parcours.
            continue
        head_nb = read_notebook_at(head, head_path, cwd=cwd)
        if head_nb is None:
            continue  # illisible en tete : le recensement ne peut rien dire
        base_nb = read_notebook_at(base, base_path, cwd=cwd) if base_path else None
        base_total = len(detect(base_nb)) if base_nb is not None else 0
        head_total = len(detect(head_nb))
        exempted: list[dict] = []
        added = detect_added_readings(head_nb, base_nb, exempted_out=exempted)
        rows.append({
            "notebook": head_path,
            "base_total": base_total,
            "head_total": head_total,
            "delta": head_total - base_total,
            "added": added,
            # Garde 3 de la decision #18606 : le carve-out reste VISIBLE --
            # chaque cellule exemptionnee par tag est listee (notebook, id de
            # cellule, tag) ; elle sort du compte bloquant, pas du regard.
            "exempted": exempted,
            # Le verdict EST le constat (#17044, decision c.5836401913) : le
            # cliquet compte les lectures par sortie, il ne diffe plus les
            # sources. Les deux totaux restent rendus, mais pour l'information
            # -- une hausse de paires qui ne vient d'aucune sortie (encarts,
            # transitions) n'est pas une violation. Corollaire : jamais de rouge
            # sans constat nomme, ce que la consommation du budget garantit.
            "regressed": bool(added),
        })
    return rows


def _nb(cells: list[tuple[str, str, str | None]]) -> dict:
    """Carnet minimal pour les controles : (cell_type, source, id).

    Les cellules de code portent une sortie et un execution_count : c'est la
    condition d'une lecture (« rien a lire » sinon, cf ``_output_key_above``),
    donc l'omettre rendrait les controles positifs vacues.
    """
    out = []
    for t, s, i in cells:
        c: dict = {"cell_type": t, "source": s}
        if i:
            c["id"] = i
        if t == "code":
            c["execution_count"] = 1
            c["outputs"] = [{"output_type": "stream", "text": "1\n"}]
        out.append(c)
    return {"cells": out}


def self_test() -> int:
    """Controles positifs et negatifs du cliquet, sans git ni reseau."""
    code = ("code", "print(1)", "c0")
    lecture = ("markdown", "### Lecture\nLe total vaut 1.", "m1")
    lecture_chiffree = ("markdown", "### Lecture chiffree\nLe total vaut 1, mesure.", "m2")
    base = _nb([code, lecture])

    checks: list[tuple[str, bool, str]] = []

    # Positif 1 -- une lecture NOMMEE empilee derriere une lecture existante.
    head = _nb([code, lecture, lecture_chiffree])
    added = detect_added_readings(head, base)
    checks.append((
        "positif 1 lecture nommee empilee",
        any(f["type"] == "SECOND_READING" for f in added)
        and len(detect(head)) > len(detect(base)),
        f"added={[f['type'] for f in added]} "
        f"compte {len(detect(base))} -> {len(detect(head))}",
    ))

    # Positif 2 -- lecture ajoutee SANS en-tete apres un code qui en portait
    # deja une : le compte consecutive ne bouge pas, le mode diff mord.
    base2 = _nb([code, lecture])
    head2 = _nb([
        code,
        lecture,
        ("markdown", "Le total vaut 1, et c'est bien le total attendu ici.", "m3"),
    ])
    added2 = detect_added_readings(head2, base2)
    checks.append((
        "positif 2 lecture sans en-tete (invisible au consecutive)",
        bool(added2) and len(detect(head2)) == len(detect(base2)),
        f"added={[f['type'] for f in added2]} "
        f"compte {len(detect(base2))} -> {len(detect(head2))}",
    ))

    # Negatif 1 -- deux lectures FUSIONNEES en une (le remede prescrit).
    merged = ("markdown", "### Lecture\nLe total vaut 1, mesure et verifie.", "m1")
    head3 = _nb([code, merged])
    base3 = _nb([code, lecture, lecture_chiffree])
    added3 = detect_added_readings(head3, base3)
    checks.append((
        "negatif 1 lectures fusionnees",
        not added3 and len(detect(head3)) <= len(detect(base3)),
        f"added={[f['type'] for f in added3]} "
        f"compte {len(detect(base3))} -> {len(detect(head3))}",
    ))

    # Negatif 2 -- modification de code, aucune lecture ajoutee.
    head4 = _nb([("code", "print(2)", "c0"), lecture])
    added4 = detect_added_readings(head4, base)
    checks.append((
        "negatif 2 code modifie sans lecture ajoutee",
        not added4 and len(detect(head4)) == len(detect(base)),
        f"added={[f['type'] for f in added4]} "
        f"compte {len(detect(base))} -> {len(detect(head4))}",
    ))

    # Negatif 3 -- encart de prose sans code a sortie au-dessus (preamble,
    # bandeau de statut) : il n'y a rien a lire, ce n'est pas une seconde
    # lecture (mesure : #17484, bandeau « statut epistemique »).
    titre = ("markdown", "# Titre du carnet\n\nPublic : Decouverte.", "m0")
    head5 = _nb([titre, ("markdown", "> **Statut epistemique** -- sans verdict a ce jour.", "m1")])
    added5 = detect_added_readings(head5, _nb([titre]))
    checks.append((
        "negatif 3 encart sans code au-dessus",
        not added5,
        f"added={[f['type'] for f in added5]}",
    ))

    # Positif 3 -- critere 3 de la decision #17044 : une fusion reste VERTE,
    # mais une lecture ajoutee sur une AUTRE sortie reste ROUGE. Le cliquet
    # compte par sortie : il ne blanchit pas la PR entiere des qu'une de ses
    # sorties a ete fusionnee, et il ne rougit pas la fusion elle-meme.
    # `suite` est inchange entre les deux cotes : sans elle, la lecture
    # fusionnee deviendrait adjacente a la cellule de code suivante et serait
    # signalee READING_BEFORE_CODE -- un autre constat, qui masquerait celui
    # qu'on veut eprouver.
    a1 = ("markdown", "### Lecture\nA1.", "a1")
    a2 = ("markdown", "### Lecture chiffree\nA2.", "a2")
    fused = ("markdown", "### Lecture\nA1 et A2 fusionnes.", "a1")
    suite = ("markdown", "## 4. Suite du parcours", "h1")
    b1 = ("markdown", "### Lecture\nB1.", "b1")
    b2 = ("markdown", "### Lecture chiffree\nB2 ajoutee.", "b2")
    code2 = ("code", "print(2)", "c1")
    base6 = _nb([code, a1, a2, suite, code2, b1])
    head6 = _nb([code, fused, suite, code2, b1, b2])
    added6 = detect_added_readings(head6, base6)
    checks.append((
        "positif 3 fusion verte + lecture ajoutee sur une autre sortie rouge",
        [f["type"] for f in added6] == ["SECOND_READING"]
        and added6[0]["cells"] == [5],
        f"added={[(f['type'], f['cells']) for f in added6]} "
        f"compte par sortie {dict(readings_by_output(base6))} -> "
        f"{dict(readings_by_output(head6))}",
    ))

    # Negatif 4 -- carve-out #18602 : conversion code->md en place NE signale
    # PAS la lecture legitime qui suit. Topologie mesuree sur Lean-10-LeanDojo-Lean-Python
    # c.60-c.65 (PR #18440) : un code execute (sortie) devient une fence
    # markdown a meme id / meme position ; la lecture md qui suit reste
    # legitime et n'est pas ajoutee. La garde discrimine par id commun
    # positionnel (cf. decision c.935-L1 ★★).
    code_md_conv = (
        "code",
        "print(pattern_llm_pseudo)",
        "3bd10c11",
    )
    fence = (
        "markdown",
        "```python\nprint(pattern_llm_pseudo)\n```",
        "3bd10c11",
    )
    base7 = _nb([
        code_md_conv,
        lecture,
    ])
    head7 = _nb([
        fence,
        lecture,
    ])
    added7 = detect_added_readings(head7, base7)
    checks.append((
        "negatif 4 carve-out #18602 code->md ne signale pas la lecture suivante",
        not added7,
        f"added={[f['type'] for f in added7]}",
    ))

    ok = True
    for label, passed, detail in checks:
        print(f"  {'PASS' if passed else 'ECHEC'}  {label} -- {detail}")
        ok = ok and passed
    print(f"self-test cliquet : {'PASS' if ok else 'ECHEC'} "
          f"({sum(1 for _, p, _ in checks if p)}/{len(checks)})")
    return 0 if ok else 1


def scan_root(root: Path, as_json: bool, fail_on_findings: bool = False,
              base_root: Path | None = None) -> int:
    """Mode dossier. Si ``base_root`` est fourni, applique le mode diff : pour
    chaque carnet du head, cherche son pendant dans base (par chemin relatif).
    Un carnet present dans head mais absent dans base est scanne en mode
    standalone (toutes ses lectures sont des ajouts). Un carnet present dans
    base mais absent dans head est ignore : on ne signale pas des retraits.
    """
    total = 0
    per_kind: Counter[str] = Counter()
    unreadable: list[str] = []
    rows = []

    targets = list(iter_notebooks(root))
    base_by_rel: dict[str, Path] = {}
    if base_root is not None:
        for p in iter_notebooks(base_root):
            try:
                rel = p.relative_to(base_root)
            except ValueError:
                continue
            base_by_rel[str(rel).replace("\\", "/")] = p

    for head_path in targets:
        try:
            rel = head_path.relative_to(root)
        except ValueError:
            rel = Path(head_path.name)
        rel_str = str(rel).replace("\\", "/")
        try:
            head_nb = _read_nb(head_path)
        except (OSError, json.JSONDecodeError) as e:
            # #17044 : un carnet illisible ne doit PAS annuler le recensement.
            print(f"ERREUR lecture {head_path}: {e}", file=sys.stderr)
            unreadable.append(str(head_path.relative_to(root)))
            continue

        base_nb = None
        if base_root is not None:
            base_path = base_by_rel.get(rel_str)
            if base_path is not None:
                try:
                    base_nb = _read_nb(base_path)
                except (OSError, json.JSONDecodeError) as e:
                    print(f"ERREUR lecture base {base_path}: {e}", file=sys.stderr)
                    # base illisible : degrade en mode standalone (pas de diff)

        if base_root is not None:
            findings = detect_added_readings(head_nb, base_nb)
        else:
            findings = detect(head_nb)

        if not findings:
            continue
        total += len(findings)
        for f in findings:
            per_kind[f["type"]] += 1
            rows.append({"file": rel_str, **f})

    if unreadable:
        print(
            f"\nATTENTION : {len(unreadable)} carnet(s) illisible(s), NON recenses "
            f"-- le total ci-dessous est partiel :",
            file=sys.stderr,
        )
        for u in unreadable:
            print(f"  - {u}", file=sys.stderr)
    if as_json:
        print(json.dumps(rows, ensure_ascii=False, indent=1))
    else:
        for r in rows:
            extra = ""
            if "prev_role" in r:
                extra = (
                    f" prev={r['prev_role']:8s} next={r['next_role']:8s}"
                    f" src[:120]={r.get('src_first_120','')[:90]}"
                )
            print(
                f"{r['type']:22s} {r['file']}  cellules {r['cells']}{extra}"
            )
        suffix = f" -- {len(unreadable)} illisible(s)" if unreadable else ""
        print(f"\nTotal : {total} ({dict(per_kind)}){suffix}")
    return 2 if (fail_on_findings and total) else 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("path", nargs="?", default=str(REPO_ROOT / "MyIA.AI.Notebooks"),
                    help="notebook ou dossier a scanner (head, en mode diff)")
    ap.add_argument("--json", action="store_true", dest="as_json")
    ap.add_argument("--fail-on-findings", action="store_true")
    ap.add_argument(
        "--base",
        default=None,
        help=(
            "Chemin du notebook ou dossier de BASE pour le mode diff "
            "(#17464). Avec --base, l'organe signale les cellules markdown "
            "INSEREES dans head qui violent la regle 'une sortie = une "
            "lecture' ; sans --base, comportement historique (recensement "
            "consecutive d'en-tetes)."
        ),
    )
    ap.add_argument(
        "--base-ref",
        default=None,
        help=(
            "Ref git de BASE pour le mode CLIQUET (#17044) : l'organe resout "
            "le merge-base, lit chaque carnet modifie a sa version de base, et "
            "rougit seulement si la tete AUGMENTE ce qu'il voit (lecture "
            "ajoutee, ou compte de paires superieur). Les findings deja sur la "
            "base sont grandfathered."
        ),
    )
    ap.add_argument("--head", default="HEAD",
                    help="Ref git examinee en mode cliquet (defaut: HEAD)")
    ap.add_argument(
        "--self-test",
        action="store_true",
        help="Controles positif et negatif du cliquet, sans git ni reseau",
    )
    args = ap.parse_args(argv)

    if args.self_test:
        return self_test()

    if args.base_ref:
        rows = ratchet_rows(args.base_ref, args.head)
        if rows is None:
            print(f"base irresoluble : {args.base_ref}", file=sys.stderr)
            return 1
        bad = [r for r in rows if r["regressed"]]
        if args.as_json:
            print(json.dumps({
                "base_ref": args.base_ref, "head": args.head,
                "changed": len(rows), "regressed": len(bad), "rows": rows,
            }, ensure_ascii=False, indent=1))
        else:
            print(f"base {args.base_ref} | {len(rows)} carnet(s) modifie(s) | "
                  f"{len(bad)} en regression")
            for r in rows:
                tag = "REGRESSED" if r["regressed"] else "OK"
                delta = f"+{r['delta']}" if r["delta"] >= 0 else str(r["delta"])
                print(f"  {tag:9s} {r['notebook']}  "
                      f"paires {r['base_total']} -> {r['head_total']} ({delta})")
                for f in r["added"]:
                    print(f"      {f['type']:22s} cellules {f['cells']} "
                          f"src[:120]={f.get('src_first_120', '')[:80]}")
                for e in r.get("exempted", []):
                    # Garde 3 (#18606) : l'exemption est rendue dans le resume.
                    print(f"      {'EXEMPT-' + e['tag']:22s} cellule "
                          f"{e['cell_index']} id={e.get('cell_id')} "
                          f"src[:120]={e.get('src_first_120', '')[:60]}")
            if bad:
                print("\nCliquet : la PR augmente les lectures scindees sur au "
                      "moins un carnet qu'elle touche. Fusionner la lecture "
                      "ajoutee dans la lecture existante (le mandat user : "
                      "« si on rajoute une lecture, on modifie le paragraphe "
                      "de lecture existant, on n'en rajoute pas un deuxieme »).")
        return 2 if (args.fail_on_findings and bad) else 0

    target = Path(args.path)
    if not target.exists():
        print(f"introuvable : {target}", file=sys.stderr)
        return 1
    base_path = Path(args.base) if args.base else None
    if base_path is not None and not base_path.exists():
        print(f"introuvable : {base_path}", file=sys.stderr)
        return 1

    if target.is_file():
        try:
            head_nb = _read_nb(target)
        except (OSError, json.JSONDecodeError) as e:
            print(f"ERREUR lecture {target}: {e}", file=sys.stderr)
            return 1
        if base_path is not None:
            if base_path.is_file():
                try:
                    base_nb = _read_nb(base_path)
                except (OSError, json.JSONDecodeError) as e:
                    print(f"ERREUR lecture {base_path}: {e}", file=sys.stderr)
                    return 1
            else:
                # base is a folder but target is a file -- mismatch
                print(
                    f"mode diff fichier-a-dossier non supporte : --base={base_path}",
                    file=sys.stderr,
                )
                return 1
            findings = detect_added_readings(head_nb, base_nb)
        else:
            findings = detect(head_nb)
        if args.as_json:
            print(json.dumps(findings, ensure_ascii=False, indent=1))
        elif findings:
            for f in findings:
                if "prev_role" in f:
                    print(
                        f"{f['type']:22s} cellules {f['cells']} "
                        f"prev={f['prev_role']:8s} next={f['next_role']:8s} "
                        f"src[:120]={f.get('src_first_120','')[:90]}"
                    )
                else:
                    print(
                        f"{f['type']} cellules {f['cells']} J={f['jaccard']} "
                        f"C={f['rare_containment']} «{f['titles'][0]}» + «{f['titles'][1]}»"
                    )
        else:
            print("clean")
        return 2 if (args.fail_on_findings and findings) else 0
    rc = scan_root(target, args.as_json, args.fail_on_findings, base_path)
    return rc


if __name__ == "__main__":
    sys.exit(main())
