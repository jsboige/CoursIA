"""Organe de fraicheur des cellules qui lisent un fichier du depot en direct.

Issue #20049 (``Part of #17465``), ouverte pour fermer la CLASSE du cas
fondateur ``Lean-16b`` / ``Pillars.lean``.

Le defaut structurel
--------------------

Une cellule code peut lire un fichier du depot et en committer la sortie : le
compte de lignes du fichier, ses declarations, leur numero de ligne. Rien ne
la relie ensuite a ce fichier. Le jour ou une tranche reecrit le fichier lu,
la sortie committee devient un temoignage du PASSE -- et aucun organe du depot
ne le voit :

  ``check_kernel_drift.py``        derive de kernel
  ``scan_native_both_drift.py``    derive de jumeaux FR/EN
  ``check_catalog_freshness.py``   fraicheur du catalogue
  ``check_output_collapse.py``     perte de sortie entre base et tete
  ``check_source_collapse.py``     perte de source entre base et tete

Les deux derniers comparent une base a une tete ; ce n'est pas la question ici.
Ce qui est demande est une comparaison entre la sortie COMMITTEE d'une cellule
et l'etat COURANT du fichier qu'elle lit -- un troisieme axe, que personne ne
mesure. Consequence : la peremption est invisible, et c'est un lecteur humain
qui la decouvre (ici une revue de bot structurelle, pas un gate).

Aucun seuil sur le contenu du fichier ne peut remplacer cette mesure : le
fichier lu n'est pas en cause, c'est la COHERENCE entre les deux artefacts qui
derive. L'organe est donc un invariant, pas un ratchet de volume.

Ce que l'organe verifie
-----------------------

Une cellule est declaree dans ``live_read_registry.json`` (notebook, ``id`` de
cellule, chemin du fichier lu). Pour chaque declaration, l'organe derive de la
sortie COMMITTEE les invariants qu'elle affirme, puis les confronte au fichier :

  LINE_COUNT     un nombre accole au nom du fichier lu sur la meme ligne
                 (« Pillars.lean (246 lignes) ») doit egaler son compte de
                 lignes courant ;
  LINE_CITATION  chaque citation ``L<n>: <texte>`` doit designer, a la ligne
                 ``n`` du fichier, une ligne qui COMMENCE par le texte cite.
                 Prefixe et non egalite : la sortie tronque volontiers une
                 ligne longue (ellipse), et une citation tronquee reste
                 attestable ; une citation dont la ligne a BOUGE ne l'est pas.
                 Le prefixe se clore a une frontiere de mot -- une declaration
                 renommee en gardant le prefixe commun ne l'atteste pas ; sur le
                 chemin ellipse, la troncature est declaree et reste toleree.

Le discriminant est mecanique et falsifiable : les deux invariants sont
extraits de la sortie elle-meme, pas d'une configuration par cellule. Une
re-execution fraiche du carnet suffit a les satisfaire ; c'est exactement le
geste de reparation attendu (``Stop & Repair``, regle 6 de secrets-hygiene --
jamais d'edition a la main de la sortie).

Controles (mesures le 2026-10-09, a la pose de l'organe)
--------------------------------------------------------

  POSITIF   ``feature/otca-real-grid`` (#20019, ouverte) reecrit ``Pillars.lean``
            a 348 lignes alors que la cellule ``50dcfe8c`` de ``Lean-16b``
            atteste « 246 lignes » et cite ``L88: unitcell_witness``. La branche
            ne touche PAS ``Lean-16b`` : le rouge est authentique, pas fabrique.
  NEGATIF   ``main`` est coherent au meme instant (246 lignes, symboles cites
            aux lignes citees) -- l'organe y reste vert.

Un organe qui resterait vert sur le controle positif ne serait pas livre ;
c'est la seule chose qui separe un invariant d'un blanc-seing.

L'invariant INVERSE (#22041)
----------------------------

Le registre et l'organe vont registre -> cellule. Rien ne verifiait l'autre
sens : une cellule live-read AJOUTEE sans declaration ne declenchait ni le
garde ni un test, par l'autre bout du mode de defaillance de #21899. Le meme
passage desormais part aussi des carnets et remonte vers le registre ; une
cellule non declaree hors du socle mesure ci-dessous fait rougir l'organe.

La source EXTERNE au depot (#23499)
-----------------------------------

Une cellule peut lire un fichier qui n'est PAS dans le depot : le module d'un
clone Lake amont, epingle par un tag. Ce fichier est IMMUABLE -- un tag ne
bouge pas -- donc l'invariant de fraicheur n'a pas d'objet. Mais la
resolution par nom de fichier de l'invariant inverse confond alors la source
amont avec un fichier du depot de MEME nom (mesure : la source amont
``DifferentialGeometry/Topology/ThreeManifold/Poincare.lean`` et le temoin
``differential_poincare_lean/Poincare.lean`` du depot), ce qui produit un rouge sans
remede dans le cadre d'une source repo.

Une entree de registre declare alors ``source_kind: "external"``, le ``pin``
de l'amont epingle et le ``sha256`` du fichier lu. La fraicheur est DELEGUEE
au pin, et le lien entre la sortie commitee et le fichier lu est ferme par
l'empreinte : la cellule doit IMPRIMER le sha256 du fichier qu'elle a lu.
Sont rouges : une source externe sans pin, une source externe sans
empreinte, et une source externe dont l'empreinte n'apparait pas dans la
sortie commitee.

L'axe SIGNATURE D'EXECUTION (#23390)
------------------------------------

La fraicheur live-read atteste la coherence entre une sortie committee et
l'etat COURANT du fichier lu. Elle ne dit rien de la coherence entre la source
du CARNET et l'execution qui a produit cette sortie : une cellule reecrite sans
re-execution laisse une sortie d'apparence fraiche, que rien ne distingue d'une
sortie attestee. C'est la reserve (C) de la PR #22210, dont cet axe est la
levee par l'outillage plutot que par une re-execution manuelle.

L'organe consomme la signature produite par ``execution_signature.py``
(``metadata.execution_signature``, ecrite par
``check_execution_signature.py --stamp`` apres une execution reelle) : pour
chaque carnet declare au registre, l'empreinte de la source executee est
recalculee et confrontee a l'attestation.

**La signature est elle-meme l'opt-in** : un carnet qui n'en porte pas est
IGNORE, pas signale comme non conforme. Aucun carnet existant ne rougit donc a
l'introduction de l'axe (critere 1 de #23390), et le temoin negatif -- source
editee apres l'execution attestee -- est prouve par ``--self-test`` et par un
test a fixture (critere 2). Verification deduite par carnet : les quatre
entrees de ``Dynamics-02`` ne pesent qu'une verification.

Usage
-----

    python check_live_read_freshness.py                 # arbre de travail (+ socle)
    python check_live_read_freshness.py --ref origin/main
    python check_live_read_freshness.py --json
    python check_live_read_freshness.py --check-declarations
    python check_live_read_freshness.py --no-signature  # diagnostic : axe seule
    python check_live_read_freshness.py --self-test

Sortie 0 si toutes les declarations sont fraiches ET si aucun nouveau couple
cellule/source n'est apparu, 1 sinon (un rouge est un findings nommant la
ligne et les deux textes, ou la cellule a declarer).
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from execution_signature import stamp, verify as verify_signature  # noqa: E402

# La couche d'ANALYSE (la decision) vit dans un module PUR
# (`live_read_freshness_analyse.py`) : il ne lit aucun fichier, ne parle a
# personne, ne rend aucun code de sortie ; il recoit des donnees DEJA LUES et
# rend des structures. L'organe garde les EFFETS (la lecture du registre et des
# carnets, la mesure, l'assemblage du rapport) et expose les MEMES noms
# qu'avant : le comportement observable ne change pas.
from live_read_freshness_analyse import (  # noqa: E402
    READ_CALL_RE,
    SOURCE_EXTS,
    _live_read_candidates,
    _norm,
    analyse_declaration,
    audit_cell,
    cell_output_text,
    citation_matches,
    citations,
    content_digest,
    count_claims,
    digest_findings,
    file_sections,
    partager_declarations,
    signature_findings,
    source_requise,
)

REPO_ROOT = Path(__file__).resolve().parents[2]
REGISTRY = Path(__file__).resolve().parent / "live_read_registry.json"
REGISTRY_FRAGMENTS = Path(__file__).resolve().parent / "live_read_registry.d"

# Prefiltre texte de l'invariant inverse (#22041) : un superset du test par
# cellule, applique au JSON brut avant json.loads.
CITATION_PREFILTER_RE = re.compile(r"L\s*\d+\s*:")
NOTEBOOK_ROOT = REPO_ROOT / "MyIA.AI.Notebooks"
# Socle pose le 2026-10-23 a l'invariant inverse de #22041 avec deux cellules
# nommees, VIDE par #22129 apres mesure : les deux sont desormais declarees au
# registre. Ce socle ne peut que RETRECIR -- une cellule qui n'y figure pas et
# n'est pas declaree rougit l'organe -- donc il doit rester vide.
#
# Ce que la mesure de #22129 a corrige : la seconde entree (`chsh-code-inv`)
# etait un FAUX POSITIF. La sortie committee de cette cellule reproduit
# exactement la source courante (CHSH.lean 88 lignes, declarations L33/39/44/
# 52/58/70/75) ; les lignes L43 `abbrev Profile` et L53 `def Profile.score`
# appartiennent a CHSHRandomized.lean et figurent bien dans la sortie, sous ce
# fichier. Il n'y avait la aucune peremption, et re-executer ce carnet n'aurait
# produit aucun changement. Seule `lean13b-project-overview` etait perimee
# (Grothendieck.lean 414 -> 490 lignes) et a ete re-executee.
UNDECLARED_BASELINE = set()


def read_from_ref(rel_path: str, ref: str) -> str:
    proc = subprocess.run(
        ["git", "-C", str(REPO_ROOT), "show", f"{ref}:{rel_path}"],
        capture_output=True, text=True, encoding="utf-8",
    )
    if proc.returncode != 0:
        raise FileNotFoundError(proc.stderr.strip() or f"{ref}:{rel_path}")
    return proc.stdout


def load(ref: str | None):
    def _load_text(rel_path: str) -> str:
        if ref:
            return read_from_ref(rel_path, ref)
        return (REPO_ROOT / rel_path).read_text(encoding="utf-8")

    def _load_nb(rel_path: str) -> dict:
        return json.loads(_load_text(rel_path))

    return _load_text, _load_nb


def load_registry(registry_path: Path | None = None,
                  fragments_dir: Path | None = None) -> dict:
    """Union ordonnee du registre gele et des fragments un-fichier-par-lane."""
    frozen_path = Path(registry_path) if registry_path is not None else REGISTRY
    directory = (Path(fragments_dir) if fragments_dir is not None
                 else frozen_path.with_name("live_read_registry.d"))
    frozen = json.loads(frozen_path.read_text(encoding="utf-8"))
    if not isinstance(frozen, dict) or not isinstance(frozen.get("cells"), list):
        raise ValueError(f"registre live-read gele mal forme : {frozen_path}")
    merged = dict(frozen)
    cells = list(frozen["cells"])
    seen = {(c.get("notebook"), c.get("cell_id"), c.get("source"))
            for c in cells}
    if directory.is_dir():
        for fragment in sorted(directory.glob("*.json")):
            payload = json.loads(fragment.read_text(encoding="utf-8"))
            if not isinstance(payload, dict) or not isinstance(payload.get("cells"), list):
                raise ValueError(f"fragment live-read mal forme : {fragment}")
            for entry in payload["cells"]:
                if not isinstance(entry, dict):
                    raise ValueError(f"entree live-read mal formee : {fragment}")
                key = (entry.get("notebook"), entry.get("cell_id"), entry.get("source"))
                if key not in seen:
                    cells.append(entry)
                    seen.add(key)
    merged["cells"] = cells
    return merged


def run(ref: str | None = None, with_signature: bool = True) -> dict:
    registry = load_registry()
    load_text, load_nb = load(ref)
    rows: list[dict] = []
    stale = 0
    # La signature est portee par le CARNET, pas par l'entree du registre : un
    # carnet declare plusieurs fois (Dynamics-02 porte quatre entrees) ne se
    # verifie qu'une fois, et chaque ligne herite des memes constats.
    sig_cache: dict[str, list[str]] = {}
    signed: set[str] = set()
    # Carnets signes dont l'axe signature a produit des constats : le compte
    # se lit au niveau CARNET, alors que ``stale`` compte des DECLARATIONS
    # (un carnet perime a quatre entrees y compte quatre fois -- reserve 1
    # de la review #24669 : les deux unites ne s'affichent pas dans la meme
    # phrase).
    sig_stale: set[str] = set()

    for entry in registry.get("cells", []):
        nb_path = entry["notebook"]
        src_path = entry["source"]

        try:
            nb = load_nb(nb_path)
        except (FileNotFoundError, json.JSONDecodeError) as exc:
            rows.append(analyse_declaration(entry, None, None,
                                            notebook_error=str(exc)))
            stale += 1
            continue

        sig: list[str] = []
        if with_signature:
            sig = sig_cache.get(nb_path)
            if sig is None:
                sig = signature_findings(nb)
                sig_cache[nb_path] = sig
                if (nb.get("metadata") or {}).get("execution_signature"):
                    signed.add(nb_path)
            if sig:
                sig_stale.add(nb_path)

        # L'organe MESURE (lecture du carnet, de la signature du carnet, et de
        # la source quand la decision en a besoin) ; le module DECIDE du
        # verdict de la declaration sur ces donnees deja lues.
        source_text: str | None = None
        if source_requise(entry, nb):
            try:
                source_text = load_text(src_path)
            except FileNotFoundError:
                source_text = None
        row = analyse_declaration(entry, nb, source_text, sig=sig)
        rows.append(row)
        if row["verdict"] != "FRESH":
            stale += 1

    return {"ref": ref or "WORKTREE", "declared": len(rows),
            "stale": stale, "rows": rows,
            "signature_notebooks": len(signed),
            "signature_stale_notebooks": len(sig_stale)}


def _repo_basenames(repo_root: Path) -> set[str]:
    """Noms de fichiers source du depot, pour resoudre un chemin construit par
    SEGMENTS aussi bien qu'un chemin complet.

    La cellule declaree de `GOL-01` ecrit `WIN_LEAN_PROJECT / 'Conway' /
    'Life' / 'Pillars.lean'` : aucun litteral n'est un chemin resolvable, mais
    le dernier segment est un nom de fichier reel. Un detecteur qui n'accepterait
    que les chemins complets serait AVEUGLE a la cellule qu'il est cense
    proteger -- c'est pourquoi la resolution se fait par nom de fichier.
    """
    proc = subprocess.run(
        ["git", "-c", "core.quotePath=false", "-C", str(repo_root), "ls-files"],
        capture_output=True, text=True, encoding="utf-8",
    )
    if proc.returncode == 0:
        return {
            p.replace("\\", "/").rsplit("/", 1)[-1]
            for p in proc.stdout.split()
            if p.endswith(SOURCE_EXTS)
        }
    return {p.name for p in repo_root.rglob("*") if p.suffix in SOURCE_EXTS}


def undeclared_live_read_cells(notebook_root: Path | None = None,
                               registry_path: Path | None = None) -> list[dict]:
    """Cellules a signature live-read absentes du registre (#22041, reserve 2).

    Le registre et l'organe de fraicheur vont tous deux registre -> cellule.
    Cette fonction remonte le chemin inverse : elle part des carnets et rend
    les cellules qui ont la signature d'une lecture live-read sans declaration.
    Sans elle, ajouter une telle cellule ne rougit nulle part -- exactement ce
    qui a laisse passer #21899.
    """
    root = Path(notebook_root) if notebook_root is not None else NOTEBOOK_ROOT
    registry = Path(registry_path) if registry_path is not None else REGISTRY
    try:
        data = load_registry(registry)
    except (OSError, ValueError) as exc:
        raise RuntimeError(f"registre live-read illisible : {registry} ({exc})") from exc
    declared = {(entry.get("notebook"), entry.get("cell_id"))
                for entry in data.get("cells", [])}
    repo_base = root.parent
    known = _repo_basenames(repo_base)

    findings: list[dict] = []
    for nb_path in sorted(root.rglob("*.ipynb")):
        try:
            raw = nb_path.read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        # Prefiltre texte : eviter de parser 1 600 carnets (mesure : 30 s de
        # json.loads contre 19 s avec le prefiltre, sur 235 candidats). Il doit
        # etre un SUPERSET du test par cellule : dans le JSON brut, `\nL1: a`
        # n'a pas de frontiere de mot avant le `L`, donc `CITE_RE` y est muet
        # et un prefilter qui l'utiliserait rendrait le scan AVEUGLE a toute
        # cellule dont les citations sont la seule signature.
        if not READ_CALL_RE.search(raw):
            continue
        if "lign" not in raw.lower() and not CITATION_PREFILTER_RE.search(raw):
            continue
        try:
            nb = json.loads(raw)
        except ValueError:
            continue
        rel = nb_path.relative_to(repo_base).as_posix()
        for cell in nb.get("cells", []) or []:
            if cell.get("cell_type") != "code":
                continue
            source = "".join(cell.get("source") or [])
            candidates = _live_read_candidates(
                source, cell_output_text(cell), known)
            if not candidates:
                continue
            if (rel, cell.get("id")) in declared:
                continue
            findings.append({"notebook": rel, "cell_id": cell.get("id"),
                             "literals": candidates})
    return findings


def _declaration_verdict(report: dict | None = None):
    """Cellules non declarees HORS socle (rouge) et socle deja resolu (info)."""
    findings = undeclared_live_read_cells()
    new, resolved = partager_declarations(findings, UNDECLARED_BASELINE)
    if report is not None:
        report["undeclared_new"] = new
        report["undeclared_resolved"] = resolved
    return new, resolved


def _print_declarations(new: list[dict], resolved: list[tuple]) -> None:
    if resolved:
        print(f"\n{len(resolved)} cellule(s) du socle desormais declaree(s) -- "
              "retrecir UNDECLARED_BASELINE :")
        for nb, cid in resolved:
            print(f"  {nb}::{cid}")
    if new:
        print(f"\n{len(new)} cellule(s) live-read NON declaree(s) :")
        for f in new:
            print(f"  {f['notebook']}::{f['cell_id']} "
                  f"(litteraux : {', '.join(f['literals'])})")
        print("Declarer la cellule dans live_read_registry.json, sinon une "
              "revision de la source ne declenchera rien (#22041).")


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(
        description="Fraicheur des cellules qui lisent un fichier du depot.")
    ap.add_argument("--ref", default=None,
                    help="git-ref a evaluer (defaut : l'arbre de travail)")
    ap.add_argument("--json", action="store_true", dest="as_json")
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--check-declarations", action="store_true",
                    help="invariant inverse seul : toute cellule live-read des "
                         "carnets est-elle declaree au registre ?")
    ap.add_argument("--no-declarations", action="store_true",
                    help="ne pas passer l'invariant inverse (diagnostic rapide)")
    ap.add_argument("--no-signature", action="store_true",
                    help="ne pas confronter la signature d'execution des carnets "
                         "declares (axe seule ou diagnostic rapide)")
    args = ap.parse_args(argv)

    if args.self_test:
        return _self_test()

    if args.check_declarations:
        new, resolved = _declaration_verdict()
        if args.as_json:
            print(json.dumps({"undeclared_new": new,
                              "undeclared_resolved": resolved},
                             ensure_ascii=False, indent=2))
        elif new or resolved:
            _print_declarations(new, resolved)
        else:
            print("Registre complet : toutes les cellules live-read sont declarees.")
        return 1 if new else 0

    report = run(args.ref, with_signature=not args.no_signature)
    new: list[dict] = []
    resolved: list[tuple] = []
    if not args.no_declarations:
        new, resolved = _declaration_verdict(report)
    if args.as_json:
        print(json.dumps(report, ensure_ascii=False, indent=2))
    else:
        print(f"Cellules live-read declarees : {report['declared']} "
              f"(ref {report['ref']})")
        if not args.no_signature:
            print(f"Signature d'execution : {report['signature_notebooks']} "
                  f"carnet(s) declare(s) porteur(s) d'une signature -- les "
                  f"autres sont ignores (opt-in, #23390)")
            if report.get("signature_stale_notebooks"):
                print(f"  dont {report['signature_stale_notebooks']} carnet(s) "
                      "signe(s) perime(s) par l'axe signature")
        for row in report["rows"]:
            mark = "OK  " if row["verdict"] == "FRESH" else "ROUGE"
            print(f"  [{mark}] {row['verdict']} -- {Path(row['notebook']).name}"
                  f"::{row['cell_id']} -> {Path(row['source']).name}")
            for f in row["findings"]:
                print(f"          {f}")
        if report["stale"]:
            # ``stale`` compte des DECLARATIONS (entrees du registre), pas des
            # cellules : un carnet perime declare quatre fois y compte quatre
            # fois -- reserve 1 de la review #24669.
            print(f"\n{report['stale']} declaration(s) perimee(s) : re-executer "
                  "le carnet (Stop & Repair), jamais editer la sortie a la "
                  "main.")
        if not args.no_declarations:
            _print_declarations(new, resolved)
    return 1 if (report["stale"] or new) else 0


def _self_test() -> int:
    """Verifie le discriminant sur des cas construits a la main."""
    src = ["alpha", "def unitcellInitial : Grid := ([] : Grid)", "| x | y |"]
    ok = [
        ("fichier (3 lignes)", 0),
        ("L2: def unitcellInitial", 0),
        ("L3: | x | y |", 0),
        ("L1: alpha ...", 0),
        ("fichier\n3 lignes", 0),     # #20076 : nom et compte sur deux lignes
    ]
    bad = [
        ("fichier (4 lignes)", 1),
        ("L2: def otcaInitial", 1),
        ("L9: alpha", 1),
        ("fichier\n4 lignes", 1),     # idem, compte faux : doit rougir
    ]
    failures = 0
    for text, expected in ok + bad:
        got = len(audit_cell(src, text, "fichier"))
        if bool(got) != bool(expected):
            failures += 1
            print(f"  ECHEC self-test : {text!r} -> {got} (attendu "
                  f"{'rouge' if expected else 'vert'})")

    # Temoin negatif de l'axe signature (#23390), construit a la main : la
    # source est attestee par une execution, puis editee -- l'axe doit rougir.
    # Un carnet SANS signature doit rester muet : c'est l'opt-in lui-meme, et
    # sans lui l'introduction de l'axe rendrait rouges des carnets existants.
    nb = {
        "cells": [{"cell_type": "code", "execution_count": 1,
                   "source": ["x = 1\n"], "outputs": []}],
        "metadata": {"kernelspec": {"name": "python3",
                                    "display_name": "Python 3"}},
    }
    stamp(nb, {}, "2026-01-01T00:00:00Z")
    sig_cases = [("signature fraiche", signature_findings(nb), True)]
    nb["cells"][0]["source"] = ["x = 2\n"]
    sig_cases.append(
        ("source editee apres execution", signature_findings(nb), False))
    sig_cases.append(
        ("carnet sans signature", signature_findings({"cells": [],
                                                      "metadata": {}}), True))
    for label, got, expected_fresh in sig_cases:
        if bool(got) == expected_fresh:
            failures += 1
            print(f"  ECHEC self-test signature : {label} -> {got} (attendu "
                  f"{'vert' if expected_fresh else 'rouge'})")

    # Temoin de l'axe EMPREINTE (#30295), construit a la main : l'edition
    # interieure que les invariants de forme ne voient pas (meme nombre de
    # lignes, lignes citees intactes) doit rougir, l'absence d'empreinte dans
    # la sortie doit rougir, et une entree sans empreinte doit rester muette
    # (l'opt-in).
    digest_src = "ligne 1\nligne 2\nligne 3\n"
    digest = content_digest(digest_src)
    digest_cases = [
        ("empreinte juste", digest_findings(digest_src, f"sha256: {digest}",
                                            digest), True),
        ("edition interieure",
         digest_findings("ligne 1\nligne DEUX\nligne 3\n",
                         f"L1: ligne 1\nsha256: {digest}", digest), False),
        ("empreinte absente de la sortie",
         digest_findings(digest_src, "3 lignes", digest), False),
        ("entree sans empreinte", digest_findings(digest_src, "3 lignes", ""),
         True),
    ]
    for label, got, expected_fresh in digest_cases:
        if bool(got) == expected_fresh:
            failures += 1
            print(f"  ECHEC self-test empreinte : {label} -> {got} (attendu "
                  f"{'vert' if expected_fresh else 'rouge'})")

    if failures:
        print(f"self-test : {failures} echec(s)")
        return 1
    print(f"self-test : {len(ok) + len(bad) + len(sig_cases) + len(digest_cases)} cas, "
          f"discriminant conforme")
    return 0


if __name__ == "__main__":
    sys.exit(main())
