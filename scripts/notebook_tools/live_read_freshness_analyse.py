#!/usr/bin/env python3
"""La couche d'ANALYSE de la fraîcheur des lectures en direct (#26364, T7).

``check_live_read_freshness.py`` lit le registre, les carnets et les fichiers
lus, puis juge si la sortie commitée d'une cellule reste cohérente avec l'état
courant du fichier qu'elle lit. Ce module ne lit rien : il n'ouvre aucun
fichier, ne lance aucun processus, n'écrit rien, ne rend aucun code de sortie,
ne lit pas l'horloge, ne journalise rien et n'imprime rien. Il reçoit du texte
ou des structures DÉJÀ LUS et rend des structures.

Ce qui est décidé ici
---------------------
* les INVARIANTS extraits de la sortie commitée d'une cellule : compte de
  lignes accolé au nom du fichier lu (``count_claims``), sections et
  citations ``L<n>: <texte>`` (``file_sections``, ``citations``) ;
* la COMPARAISON d'une citation à la ligne source (``citation_matches``) et le
  VERDICT d'une cellule (``audit_cell``) ;
* l'EMPREINTE sha256 du texte lu (``content_digest``) et ses constats
  (``digest_findings``) ;
* les CONSTATS de la signature d'exécution d'un carnet (``signature_findings``),
  qui délègue à ``execution_signature.verify`` -- pur lui aussi : il ne
  recalcule que des empreintes sur le carnet reçu ;
* la SIGNATURE textuelle d'une cellule live-read (``_live_read_candidates``) ;
* le VERDICT d'une déclaration du registre (``analyse_declaration``) : la
  décision seule, à partir du carnet, de la sortie et de la source déjà lus ;
* la SÉPARATION des cellules non déclarées entre hors socle et socle résolu
  (``partager_declarations``).

Ce qui reste dans l'organe
--------------------------
* la LECTURE : le registre et ses fragments, les carnets, les fichiers lus,
  l'arbre de travail ou un ref git ;
* la MESURE : les noms de fichiers du dépôt (``_repo_basenames``), le parcours
  des carnets, les codes de sortie ;
* l'ASSEMBLAGE du rapport (``run``), le cache par carnet de la signature ;
* la ligne de commande et l'auto-test.

Le contrat de l'organe est INCHANGÉ : mêmes arguments, mêmes résultats, mêmes
codes de sortie, sur les mêmes entrées.
"""
from __future__ import annotations

import hashlib
import re
from pathlib import Path

from execution_signature import verify as verify_signature

__all__ = [
    "ANSI_RE",
    "CITE_RE",
    "COUNT_RE",
    "FILEISH_RE",
    "READ_CALL_RE",
    "SOURCE_EXTS",
    "STR_LIT_RE",
    "_live_read_candidates",
    "_norm",
    "analyse_declaration",
    "audit_cell",
    "cell_output_text",
    "citation_matches",
    "citations",
    "content_digest",
    "count_claims",
    "digest_findings",
    "file_sections",
    "partager_declarations",
    "source_requise",
    "signature_findings",
]


ANSI_RE = re.compile(r"\x1b\[[0-9;]*[A-Za-z]")
COUNT_RE = re.compile(r"(\d[\d   ]*)\s*lignes?\b", re.IGNORECASE)
CITE_RE = re.compile(r"\bL\s*(\d+)\s*:\s*(.*)")
# #20076 (reserve 2) : un nom de fichier dans la sortie, pour distinguer « la
# ligne voisine porte le compte du fichier declare » de « elle porte celui d'un
# AUTRE fichier ». Exige une lettre avant le point, donc un decimal (« 0.9326 »)
# n'est pas pris pour un nom de fichier.
FILEISH_RE = re.compile(r"[\w/-]*[A-Za-z_][\w/-]*\.[A-Za-z]\w{0,7}")
# Invariant INVERSE (#22041, reserve 2) : le registre ne dit que « ces cellules
# lisent ces fichiers ». Rien ne dit « aucune AUTRE cellule ne lit un fichier »
# -- une cellule live-read ajoutee sans declaration ne declenche donc ni le
# garde ni un test, par l'autre bout du mode de defaillance de #21899.
READ_CALL_RE = re.compile(r"\bopen\s*\(|\.read_text\s*\(|\.readlines\s*\(")
STR_LIT_RE = re.compile(r"[\"']([^\"'\n]{3,200})[\"']")
SOURCE_EXTS = (".lean", ".py", ".cs", ".md", ".txt", ".json", ".yml", ".yaml", ".tex")


def _norm(text: str) -> str:
    """Retire les sequences ANSI et normalise les espaces."""
    return " ".join(ANSI_RE.sub("", text).split())


def cell_output_text(cell: dict) -> str:
    """Concatene le texte de toutes les sorties d'une cellule."""
    chunks: list[str] = []
    for out in cell.get("outputs", []) or []:
        if isinstance(out.get("text"), list):
            chunks.append("".join(out["text"]))
        elif isinstance(out.get("text"), str):
            chunks.append(out["text"])
        data = out.get("data") or {}
        plain = data.get("text/plain")
        if isinstance(plain, list):
            chunks.append("".join(plain))
        elif isinstance(plain, str):
            chunks.append(plain)
    return "\n".join(chunks)


def count_claims(text: str, basename: str) -> list[tuple[int, str]]:
    """Nombres de lignes affirmes par la sortie, accoles au nom du fichier lu.

    L'accollement tolere UNE ligne d'ecart (#20076, reserve 2). Une sortie
    reflowee peut porter le nom du fichier sur une ligne et son compte sur la
    suivante (« Pillars.lean » puis « 348 lignes »), ou les repartir dans un
    tableau a deux colonnes ; exiger l'identite stricte de ligne laissait alors
    le compte NON confronte, et ``NO_INVARIANT`` ne rattrapait rien puisque les
    citations rendaient ``citations(text)`` non vide. L'organe rendait FRESH
    sur un compte perime par simple mise en forme -- le defaut meme qu'il ferme.

    La ligne voisine n'est retenue que si elle ne nomme AUCUN autre fichier :
    sans cette borne, le compte d'un fichier voisin serait attribue au fichier
    declare (cf ``test_count_claims_scoped_to_basename``). Le compte est
    dedoublonne : une meme ligne voisine de deux occurrences du basename n'est
    confrontee qu'une fois.
    """
    lines = text.splitlines()
    claims: list[tuple[int, str]] = []
    seen: set[tuple[int, str]] = set()

    def _add(line: str) -> None:
        for m in COUNT_RE.finditer(line):
            digits = re.sub(r"\D", "", m.group(1))
            if not digits:
                continue
            item = (int(digits), _norm(line))
            if item not in seen:
                seen.add(item)
                claims.append(item)

    for i, line in enumerate(lines):
        if basename not in line:
            continue
        _add(line)
        for j in (i - 1, i + 1):
            if not 0 <= j < len(lines):
                continue
            if any(Path(t).name != basename for t in FILEISH_RE.findall(lines[j])):
                continue
            _add(lines[j])
    return claims


def file_sections(text: str) -> list[str | None]:
    """Basename du fichier dont depend chaque ligne de sortie.

    Une ligne ouvre une section quand elle nomme UN seul fichier et qu'elle se
    presente comme un en-tete (compte de lignes, ou separateur ``---``). Une
    simple mention en prose ne reouvre rien : sans cette borne, « voir
    Pillars.lean » au milieu d'un commentaire detournerait les citations
    suivantes vers un fichier qu'elles ne decrivent pas.

    Une ligne de citation ne reouvre jamais de section : elle porte le numero
    de ligne d'un fichier deja annonce.
    """
    owners: list[str | None] = []
    current: str | None = None
    for line in text.splitlines():
        if not CITE_RE.search(line):
            names = {Path(t).name for t in FILEISH_RE.findall(line)}
            looks_like_header = bool(COUNT_RE.search(line)) or "---" in line
            if len(names) == 1 and looks_like_header:
                current = next(iter(names))
        owners.append(current)
    return owners


def citations(text: str, basename: str | None = None) -> list[tuple[int, str]]:
    """Citations ``L<n>: <texte>`` portees par la sortie.

    Avec ``basename``, une citation n'est retenue que si sa section nomme ce
    fichier. Sans portee de section, les citations d'un fichier etaient
    confrontees a l'AUTRE : une cellule qui lit deux fichiers ne pouvait donc
    jamais etre declaree fraiche -- les 19 citations de ``CHSHRandomized.lean``
    sortaient « hors du fichier (88 lignes) » contre ``CHSH.lean`` (#22129).
    Une citation hors de toute section est conservee : sans attribution
    possible, elle reste confrontee au fichier declare (fail-closed).
    """
    found: list[tuple[int, str]] = []
    owners = file_sections(text) if basename else []
    for i, line in enumerate(text.splitlines()):
        m = CITE_RE.search(line)
        if not m:
            continue
        if basename and owners[i] is not None and owners[i] != basename:
            continue
        found.append((int(m.group(1)), m.group(2).strip()))
    return found


def citation_matches(src_line: str, cited: str) -> bool:
    """La ligne source commence-t-elle par le texte cite (ellipse toleree) ?

    #20076 (nit) : sur le chemin NON-ellipse, l'acceptation par prefixe exige
    une frontiere de mot. Sans elle, un symbole renomme en gardant le prefixe
    commun (« theorem foo » -> « theorem foobar ») restait vert : la citation ne
    designait plus la meme ligne, et LINE_CITATION -- dont le metier est de
    detecter qu'une ligne a bouge -- laissait passer le cas qu'il ferme.

    Le chemin ellipse (``...``) reste volontairement lenient : l'ellipse
    DECLARE la troncature, et une coupe peut tomber a l'interieur d'un
    identifiant. Le residu est donc nomme, pas silencieux -- une collision de
    prefixe sur une citation TRONQUEE reste attestable.
    """
    c = _norm(cited)
    s = _norm(src_line)
    if not c:
        return True  # citation sans texte : rien a confronter
    if s.startswith(c):
        rest = s[len(c):]
        return not rest or not (rest[0].isalnum() or rest[0] == "_")
    core = c.rstrip(". …")
    return bool(core) and s.startswith(core)


def audit_cell(src_lines: list[str], text: str, basename: str) -> list[str]:
    """Findings d'une cellule : liste vide = fraiche."""
    findings: list[str] = []
    n_lines = len(src_lines)

    for claimed, line in count_claims(text, basename):
        if claimed != n_lines:
            findings.append(
                f"LINE_COUNT: la sortie affirme « {claimed} lignes » pour "
                f"{basename}, le fichier en porte {n_lines} ({line!r})"
            )

    for n, cited in citations(text, basename):
        if n < 1 or n > n_lines:
            findings.append(
                f"LINE_CITATION: la sortie cite L{n}, hors du fichier "
                f"({n_lines} lignes)"
            )
            continue
        if not citation_matches(src_lines[n - 1], cited):
            findings.append(
                f"LINE_CITATION: la sortie cite L{n} = {_norm(cited)!r}, le "
                f"fichier porte {_norm(src_lines[n - 1])!r}"
            )
    return findings


def signature_findings(notebook: dict) -> list[str]:
    """Constats de la signature d'execution du carnet (#23390), ou liste vide.

    La signature est l'opt-in : sans ``metadata.execution_signature``, la
    fonction rend une liste vide -- un carnet non signe est IGNORE, jamais
    signale comme non conforme (critere 3 de #23390). L'empreinte confrontee
    est celle des cellules code, recalculee ici : en schema 2, toutes les
    cellules code avec leur etat d'execution (editer une cellule non executee
    perime donc l'attestation), en schema 1 les seules cellules executees
    (empreinte historique). C'est le temoin negatif de l'axe : une source
    editee apres l'execution attestee ne peut pas rester verte (critere 2).

    Les constats sont prefixes du code rendu par
    ``execution_signature.verify`` : un lecteur doit pouvoir dire quel axe
    rougit -- la fraicheur du fichier lu, ou celle du carnet lui-meme.

    Granularite assumee : le CARNET, pas la cellule declaree. ``verify``
    atteste le carnet entier ; une cellule annexe commise sans
    ``execution_count`` emet ``CELLULE_NON_EXECUTEE`` et rougit TOUTES les
    declarations du carnet, meme celles dont la cellule est fraiche. C'est
    voulu (un carnet partiellement execute n'est pas une attestation
    fiable) et pinné par
    ``test_cellule_annexe_non_executee_rougit_le_carnet_entier``.
    """
    return [f"{f['code']}: {f['detail']}"
            for f in verify_signature(notebook, require_signature=False)]


def content_digest(text: str) -> str:
    """Empreinte sha256 du TEXTE lu, sauts de ligne normalises.

    La normalisation est celle de ``read_text`` (mode texte universal : les
    fins de ligne ``\\r\\n`` et ``\\r`` deviennent ``\\n``). Les deux chemins de
    lecture de l'organe la partagent : ``git show`` avec ``text=True``
    normalise aussi, donc l'empreinte d'un fichier est la meme dans l'arbre de
    travail et dans un ref.
    """
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def digest_findings(src: str, text: str, expected: str) -> list[str]:
    """Constats de l'axe EMPREINTE (#30295) d'une source `repo`, ou liste vide.

    L'axe se combine avec les invariants de FORME de l'axe `repo` (compte de
    lignes, citations ``L<n>``) : ceux-ci sont LINEAIRES et ne voient pas une
    edition interieure qui conserve le nombre de lignes et laisse intactes
    les lignes citees. L'empreinte porte sur le fichier ENTIER et ferme ce
    residu.

    Deux predicats, dans cet ordre :

    1. ``CONTENT_DIGEST`` -- l'empreinte declaree est confrontee a celle du
       fichier courant ; toute edition, interieure comprise, perime la
       declaration ;
    2. ``DIGEST_ABSENT`` -- la sortie committeee doit porter l'empreinte
       declaree (la cellule l'imprime) ; sans quoi elle n'est rattachee a
       aucune version du fichier.

    L'axe est OPT-IN : une entree sans ``sha256`` rend une liste vide et le
    comportement de l'organe est inchange. Une entree dont l'empreinte est
    declaree mais absente de la sortie est un rouge (`DIGEST_ABSENT`), pas un
    silence : c'est la sortie qui ne prouve rien, pas la declaration.
    """
    expected = (expected or "").strip().lower()
    if not expected:
        return []
    actual = content_digest(src)
    if actual != expected:
        return [f"CONTENT_DIGEST: sha256 declare {expected[:12]}... != "
                f"empreinte du fichier courant {actual[:12]}... -- le "
                "fichier a change depuis la declaration (edition interieure "
                "comprise)"]
    if expected not in text.lower():
        return [f"DIGEST_ABSENT: sha256 attendu absent de la sortie "
                f"commitee ({expected[:12]}...) -- la cellule ne prouve pas "
                "qu'elle a lu la version declaree du fichier"]
    return []


def _live_read_candidates(source: str, output: str, known: set[str]) -> list[str]:
    """Litteraux qui font d'une cellule une lecture live-read, ou vide.

    La signature exige trois choses ensemble : un appel de lecture, un
    litteral designant un fichier source REEL du depot, et un invariant
    (compte de lignes ou citation) dans la sortie COMMITTEE. Le troisieme
    critere est ce qui distingue une cellule qui lit un fichier pour
    l'afficher d'une cellule qui en committent les numeros de ligne.
    """
    if not READ_CALL_RE.search(source):
        return []
    cites = citations(output)
    found: list[str] = []
    for lit in STR_LIT_RE.findall(source):
        name = lit.replace("\\", "/").rsplit("/", 1)[-1]
        if not (name.endswith(SOURCE_EXTS) and name in known):
            continue
        # L'invariant doit etre RATTACHE au fichier, comme le fait deja
        # `count_claims` pour le verdict : un compte de lignes voisin ne
        # qualifie pas une lecture. Mesure : sans ce scoping, un carnet qui
        # affiche « 12 lignes » d'un tableau apres avoir nomme un script
        # (m3_har_asymmetric) entrait dans la liste.
        if count_claims(output, name) or (cites and name in output):
            found.append(lit)
    return found


def analyse_declaration(entry: dict, notebook: dict | None,
                        source_text: str | None,
                        sig: list[str] | None = None,
                        notebook_error: str | None = None) -> dict:
    """Verdict d'UNE declaration du registre, sur des donnees DEJA LUES.

    L'organe lit le carnet (`notebook`, ou `notebook_error` si la lecture a
    echoue), la source du depot (`source_text`, ou None si le fichier est
    introuvable) et la signature d'execution du carnet (`sig`, calculee par
    l'organe et cachee par carnet). La fonction rend la ligne du rapport :
    ``notebook``, ``cell_id``, ``source``, ``verdict``, ``findings`` et
    ``signature_findings``. Elle ne lit rien et ne compte rien : le compteur
    ``stale`` et le cache de signature restent dans l'organe.

    Les branches et leurs verdicts sont ceux de l'organe, dans le meme ordre :
    carnet illisible, cellule absente, source externe (pin, empreinte),
    source du depot (introuvable, sortie vide, empreinte, invariants).
    """
    nb_path = entry["notebook"]
    cell_id = entry["cell_id"]
    src_path = entry["source"]
    sig = list(sig or [])
    row = {"notebook": nb_path, "cell_id": cell_id, "source": src_path,
           "verdict": None, "findings": [], "signature_findings": []}

    if notebook_error is not None:
        row["verdict"] = "NOTEBOOK_UNREADABLE"
        row["findings"] = [notebook_error]
        return row

    row["signature_findings"] = sig
    cell = next((c for c in notebook.get("cells", [])
                 if c.get("id") == cell_id), None)
    if cell is None:
        row["verdict"] = "CELL_NOT_FOUND"
        row["findings"] = [
            f"aucune cellule d'id {cell_id!r} dans {Path(nb_path).name} -- "
            "la declaration est perimee, pas le fichier lu"
        ]
        return row

    # Source EXTERNE au depot (#23499, Pli 2 de l'EPIC #18205) : le fichier
    # lu vit dans un clone Lake amont, epingle par un tag. Il est donc
    # IMMUABLE -- l'invariant de fraicheur du fichier n'a pas d'objet (rien
    # ne bouge dans le depot) -- et la declaration porte le PIN de l'amont et
    # l'empreinte sha256 du fichier lu ; la cellule doit imprimer cette
    # empreinte, sans quoi la sortie commitee n'est rattachee a rien.
    if entry.get("source_kind", "repo") == "external":
        pin = str(entry.get("pin") or "").strip()
        expected_sha = str(entry.get("sha256") or "").strip().lower()
        text = cell_output_text(cell)
        if not pin:
            row["verdict"] = "EXTERNAL_NON_ECINGLE"
            row["findings"] = [
                "source externe sans pin : la fraicheur serait "
                "deleguee a rien -- le fichier lu peut changer sans "
                "que rien ne le distingue"
            ]
        elif not expected_sha:
            row["verdict"] = "EXTERNAL_SANS_EMPREINTE"
            row["findings"] = [
                f"source externe pinnee ({pin}) sans sha256 : la sortie "
                "commitee ne peut pas etre rattachee au fichier lu"
            ]
        elif not text.strip():
            row["verdict"] = "NO_OUTPUT"
            row["findings"] = ["cellule sans sortie committee"]
        elif expected_sha not in text.lower():
            row["verdict"] = "EXTERNAL_EMPREINTE_ABSENTE"
            row["findings"] = [
                f"sha256 attendu absent de la sortie commitee "
                f"({expected_sha[:12]}...) -- la cellule ne prouve pas "
                f"qu'elle a lu le fichier epingle ({pin})"
            ]
        else:
            row["verdict"] = "FRESH"
            row["findings"] = list(sig)
            if sig:
                row["verdict"] = "STALE"
        return row

    if source_text is None:
        row["verdict"] = "SOURCE_MISSING"
        row["findings"] = [f"fichier lu introuvable : {src_path}"]
        return row

    text = cell_output_text(cell)
    if not text.strip():
        row["verdict"] = "NO_OUTPUT"
        row["findings"] = ["cellule sans sortie committee"]
        return row

    # Axe EMPREINTE (#30295), opt-in : une entree `repo` qui porte un
    # `sha256` est jugee sur le fichier ENTIER, pas sur les invariants de
    # forme -- c'est ce qui voit une edition interieure a nombre de lignes
    # constant. L'empreinte est elle-meme un invariant : une cellule qui
    # n'imprime QUE l'empreinte n'est pas un cas sans invariant (le
    # `NO_INVARIANT` plus bas ne s'applique donc pas).
    basename = Path(src_path).name
    expected_digest = str(entry.get("sha256") or "").strip().lower()
    digest_problems = digest_findings(source_text, text, expected_digest)
    if digest_problems:
        row["verdict"] = digest_problems[0].split(":", 1)[0]
        row["findings"] = digest_problems
        return row

    findings = audit_cell(source_text.splitlines(), text, basename) + sig
    if (not expected_digest and not count_claims(text, basename)
            and not citations(text)):
        row["verdict"] = "NO_INVARIANT"
        row["findings"] = [
            "aucun invariant extractible de la sortie (ni compte de "
            "lignes accole au fichier, ni citation L<n>) -- rien a "
            "verifier, la declaration ne sert a rien"
        ]
        return row

    row["verdict"] = "STALE" if findings else "FRESH"
    row["findings"] = findings
    return row


def source_requise(entry: dict, notebook: dict) -> bool:
    """La declaration exige-t-elle la lecture d'une source du depot ?

    Oui, sauf source externe (pin + empreinte : rien a lire dans le depot) et
    sauf cellule absente du carnet (``CELL_NOT_FOUND`` se decide sans lire la
    source). L'organe lit la source SI ET SEULEMENT SI la decision en a
    besoin -- l'ordre des constats reste celui d'avant : la cellule d'abord,
    la source ensuite.
    """
    if entry.get("source_kind", "repo") == "external":
        return False
    return any(c.get("id") == entry["cell_id"]
               for c in notebook.get("cells", []))


def partager_declarations(findings: list[dict],
                          baseline: set[tuple[str, str | None]],
                          ) -> tuple[list[dict], list[tuple[str, str | None]]]:
    """Cellules non declarees HORS socle (rouge) et socle deja resolu (info).

    Le socle est un cliquet : une cellule qui n'y figure pas et n'est pas
    declaree rougit ; une cellule du socle qui est desormais declaree est
    rendue pour que la liste puisse retrecir. L'organe mesure (``undeclared_
    live_read_cells`` lit les carnets) ; cette fonction ne fait que PARTAGER
    la mesure.
    """
    found = {(f["notebook"], f["cell_id"]) for f in findings}
    new = [f for f in findings
           if (f["notebook"], f["cell_id"]) not in baseline]
    resolved = sorted(baseline - found)
    return new, resolved
