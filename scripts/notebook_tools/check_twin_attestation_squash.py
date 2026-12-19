"""Verifie, sur l'arbre de FUSION, que les attestations jumelles decrivent
le contenu que `main` va porter.

Pourquoi cette garde existe
---------------------------
Le squash-merge re-hashe l'arbre : un blob atteste sur la branche peut ne
jamais atterrir sur `main`. Le test
`scripts/notebook_tools/tests/test_twin_registry_integrity.py::
test_audit_shas_exist_in_file_history` verifie que le sha atteste par la
DERNIERE attestation d'une paire est un blob que le carnet a reellement eu
dans son historique, sous le path declare. Un sha qui n'atterrit jamais sur
`main` le fait rougir.

La CI de PR ne voit pas cette classe : elle travaille sur `refs/pull/N/merge`,
ou les commits intermediaires restent joignables. Seul l'ARBRE DE FUSION
revele l'orphelin.

Ce que fait l'organe
--------------------
Pour chaque paire dont la PR touche le registre (`twin_pairs.d/`) :

1. l'arbre de fusion est calcule (`git merge-tree --write-tree base head`) --
   c'est lui, et non la base et la tete isolees, qui repond a « `main` sera-t-il
   rouge apres ce merge ? » ;
2. la DERNIERE attestation de la paire est lue dans cet arbre ;
3. chaque sha atteste (`python_sha`, `csharp_sha`, `rust_sha`) est compare au
   blob que l'arbre de fusion porte au path declare.

Verdicts : `OK` / `META-ONLY` / `MISMATCH` / `NODESC` / `CONFLICT`. Le verdict
d'ensemble est `OK` sans defaut, sinon la classe du defaut trouve : `MISMATCH`
l'emporte sur `NODESC`, qui l'emporte sur `META-ONLY`. Un carnet absent de
l'arbre de fusion est un `MISMATCH` (detail « absent de l'arbre de fusion »),
pas un verdict a part.

Le remede (`remedy`), quand l'attestation ne decrit pas l'arbre
----------------------------------------------------------------
Deux MISMATCH se ressemblent et ne se voient pas par les memes organes :

- le carnet a bouge SUR LA BRANCHE apres l'attestation (23/11) : la branche
  elle-meme est en derive, un check de PR la voit ;
- l'attestation est EXACTE pour la branche, et `main` a bouge depuis la base
  sur le meme carnet (27/11, #28892) : #28532 atteste `python_sha 47311f41`,
  le blob de sa branche ; #28520 ajoute deux liens sur `main` entre-temps ;
  le squash pose un troisieme blob, `45868ebb`, que personne n'a atteste.
  Aucun check de PR ne la voit : il a joue sur l'ancien arbre de fusion et
  ne rejoue pas quand `main` avance. Seule une porte jouee a l'instant du
  merge la voit.

Sur un MISMATCH le rapport porte un champ `remedy` : rafraichir la branche,
relire la parite sur le carnet fusionne, puis rebaseliner. La commande vient
du gabarit unique `REBASELINE_TEMPLATE` de l'organe de parite. Sans elle, la
lane lit « atteste X / arbre de fusion Y » et n'a pas le geste. `NODESC`,
`CONFLICT` et une lecture impossible n'en portent pas : leur geste n'est pas
une re-attestation.

L'ecart de metadonnees seul (`META-ONLY`, #31988)
------------------------------------------------
Deux blobs differents ne sont pas deux contenus differents. Une frappe
d'identifiants sur `main` (`metadata.coursia.id`, #31836 et #31843) re-hashe
le blob de tous les carnets d'une serie sans toucher une seule cellule. Une
PR ouverte qui atteste le blob d'avant partait en `MISMATCH` : la lane devait
rafraichir et re-attester -- un commit de contenu, qui re-arme le DWELL et
perime l'APPROVE -- pour un carnet au contenu inchange (mesure du 14/12 sur
#31649, les deux cotes : seuls `metadata.coursia.id` different, empreintes de
contenu identiques).

Quand le sha atteste differe du blob de l'arbre de fusion, l'organe compare
donc l'empreinte de contenu de l'attestation (`content_<side>_sha` -- ecrite
par l'organe de parite, qui exclut `metadata` du carnet) a celle du carnet de
l'arbre de fusion. Egales : `META-ONLY`, code 0, aucun geste de lane --
l'attestation decrit le CONTENU que `main` va porter, et le test d'integrite
de `main` la reconcilie sur la meme empreinte (#13100).

Fail-closed : une attestation sans `content_<side>_sha` (forme legacy), un
carnet illisible ou une empreinte differente ne sont JAMAIS `META-ONLY` --
ils restent `MISMATCH`. Un vrai changement de contenu sur `main` (#28892)
reste refuse.

Fail-closed
-----------
Une lecture impossible (erreur git, timeout, sortie vide) rend le code 2 :
« je n'ai pas pu lire » n'est jamais « c'est propre ». Le code 1 signifie que
la lecture a reussi et qu'un defaut a ete trouve ; le code 0 que tout est
conforme, ou que le seul ecart est de metadonnees (`META-ONLY`).

Usage
-----
    python scripts/notebook_tools/check_twin_attestation_squash.py \
        --base origin/main --head <sha|ref> [--repo .] [--json]
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

#: Le module frere qui porte les decisions partagees avec l'organe epingle
#: `check_twin_parity.py` (regle du registre : `twin_parity_base`).
sys.path.insert(0, str(Path(__file__).resolve().parent))

import twin_parity_base

#: Gabarit UNIQUE de la commande de rebaseline : il vit dans l'organe de
#: parite et n'est pas recopie ici. `_content_sha` vient de la MEME source :
#: c'est la fonction qui ECRIT `content_*_sha` dans une attestation qui la
#: relit ici, pour que le canon (carnet sans `metadata`, JSON trie) n'ait
#: qu'une seule definition.
from check_twin_parity import REBASELINE_TEMPLATE, _content_sha  # noqa: E402

#: Repertoire du registre des paires jumelles (relatif a la racine du depot).
REGISTRY = "scripts/notebook_tools/twin_pairs.d"

#: Bornes de temps : une garde qui depasse n'a pas repondu, elle n'a pas
#: le droit de laisser croire que tout va bien.
GIT_TIMEOUT = 120

#: Cles de sha d'une attestation : le nom du cote, puis ``_sha``.
SHA_KEYS = ("python", "csharp", "rust")

_HEX40 = re.compile(r"^[0-9a-f]{40}$")

#: Nom d'un fichier de journal d'attestation : ordinal (zero-pade `NNNN-...`,
#: cle de tri du journal, #14911) suivi de la date `YYYY-MM-DD`. Les anciens
#: journals a ordinal sur 2 chiffres (`01-2026-...`, `03-2026-...`) existent
#: toujours dans le registre et doivent rester des journals : le motif accepte
#: 2 a 4 chiffres. Sert a distinguer un journal d'un descripteur de paire au
#: moment dederive le slug (#31742).
_JOURNAL_NAME_RE = re.compile(r"^\d{2,4}-\d{4}-\d{2}-\d{2}-")


class Unreadable(Exception):
    """La mesure n'a pas pu etre faite (erreur git, timeout, sortie vide)."""


def _git(repo: Path, args: list[str], timeout: int = GIT_TIMEOUT) -> str:
    """Execute une lecture git ; leve `Unreadable` si elle echoue."""
    try:
        proc = subprocess.run(
            ["git", "-C", str(repo), *args],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout,
        )
    except subprocess.TimeoutExpired:
        raise Unreadable(f"timeout sur `git {' '.join(args)}` ({timeout}s)") from None
    if proc.returncode != 0:
        detail = (proc.stderr or proc.stdout or "").strip()[:200]
        raise Unreadable(f"git {' '.join(args)} rc={proc.returncode} : {detail}")
    return proc.stdout


def _git_merged_tree(repo: Path, base: str, head: str) -> tuple[str, str | None]:
    """Calcule l'arbre de fusion `base` + `head`.

    Rend (arbre, incident). `incident` vaut None en cas de succes, sinon la
    raison pour laquelle l'arbre n'est pas definissable (conflit inclus).
    """
    try:
        proc = subprocess.run(
            ["git", "-C", str(repo), "merge-tree", "--write-tree", base, head],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=GIT_TIMEOUT,
        )
    except subprocess.TimeoutExpired:
        raise Unreadable("timeout sur `git merge-tree --write-tree`") from None
    out = (proc.stdout or "").strip()
    if proc.returncode != 0:
        detail = (proc.stderr or out or "").strip()[:200]
        return "", f"merge-tree rc={proc.returncode} : {detail}"
    if not out:
        raise Unreadable("`git merge-tree --write-tree` a rendu une sortie vide")
    tree = out.splitlines()[0].strip()
    if not _HEX40.match(tree):
        raise Unreadable(f"arbre de fusion illisible : {tree[:60]!r}")
    return tree, None


def _touched_pairs(repo: Path, base: str, head: str) -> list[str]:
    """Paires dont la PR touche le registre."""
    merge_base = _git(repo, ["merge-base", base, head]).strip()
    if not merge_base:
        raise Unreadable(f"merge-base vide entre {base} et {head}")
    out = _git(repo, [
        "diff", "--name-status", "--find-renames=20%", merge_base, head,
        "--", REGISTRY,
    ])
    pairs = set()
    prefix = REGISTRY.split("/")

    def slug_of(path: str) -> str | None:
        parts = path.split("/")
        if parts[:3] != prefix:
            return None
        # Dispositions (#31742) : plat `<REGISTRY>/<slug>.yaml` +
        # `<REGISTRY>/<slug>/<fichier>.yaml` ; miroir
        # `<REGISTRY>/<fam>/<slug>.yaml` +
        # `<REGISTRY>/<fam>/<slug>/<fichier>.yaml`, `fam` pouvant porter
        # plusieurs niveaux. Le slug se lit depuis la FIN du chemin,
        # independamment de la profondeur : un fichier `NNNN-...` est un
        # journal (le slug est le dossier qui le contient), un `.yaml` sans
        # ordinal est un descripteur de paire (le slug est son nom sans
        # extension).
        last = parts[-1]
        if _JOURNAL_NAME_RE.match(last):
            return parts[-2]
        if last.endswith(".yaml"):
            return last[: -len(".yaml")]
        return None

    for row in out.splitlines():
        fields = row.split("\t")
        status = fields[0]
        path = fields[-1]
        if status.startswith("R") and len(fields) == 3:
            old_slug = slug_of(fields[1])
            new_slug = slug_of(fields[2])
            if old_slug and new_slug:
                # Un descripteur renomme ne vit plus sous son ancien nom dans
                # l'arbre de fusion. Ne garder que sa destination : sans ce
                # filtre, l'ancien nom produisait un NODESC fantome (#32003).
                # Un renommage HORS du registre garde son ancien nom, donc
                # continue d'echouer ferme comme une suppression.
                pairs.discard(old_slug)
                path = fields[2]
        slug = slug_of(path)
        if slug is None:
            continue
        if twin_parity_base.est_documentation_registre(slug):
            # `_schema.yaml` est la DOCUMENTATION du format, pas le
            # descripteur d'une paire (regle du lecteur canonique,
            # `check_twin_parity.load_registry`). Lue comme une paire, elle
            # n'a ni descripteur ni attestations : la garde rendait NODESC
            # sur une PR conforme (mesure du 26/11 sur #28276).
            continue
        pairs.add(slug)
    return sorted(pairs)


def _tree_blobs(repo: Path, tree: str) -> dict[str, str]:
    """Tous les blobs de l'arbre : chemin -> sha (une seule lecture)."""
    out = _git(repo, ["ls-tree", "-r", tree])
    blobs: dict[str, str] = {}
    for line in out.splitlines():
        head, _, path = line.partition("\t")
        parts = head.split()
        if len(parts) == 3 and parts[1] == "blob" and path:
            blobs[path] = parts[2]
    return blobs


def _cat_files(repo: Path, tree: str, paths: list[str]) -> dict[str, str | None]:
    """Contenu de plusieurs fichiers de l'arbre, en UNE lecture (batch).

    La lecture se fait en OCTETS : la taille annoncee par `cat-file` est une
    taille en octets, et les carnets portent des caractere non-ASCII -- un
    decodage par caracteres decalerait la lecture sur le fichier suivant.

    Les chemins sont passes sur un FICHIER, pas sur un tube : mesure du
    2026-11-23 sur ce depot, `cat-file --batch` mis en lecture sur un tube
    ecrit par le parent met 115 s la ou le meme lot par fichier met 3,7 s
    (le tube n'est pas vu comme ferme par git avant chaque ecriture).
    """
    if not paths:
        return {}
    payload = b"".join(f"{tree}:{path}\n".encode("utf-8") for path in paths)
    handle = tempfile.NamedTemporaryFile(prefix="twin-attest-", suffix=".txt",
                                         delete=False)
    tmp_path = handle.name
    try:
        with handle:
            handle.write(payload)
        with open(tmp_path, "rb") as stdin:
            try:
                proc = subprocess.run(
                    ["git", "-C", str(repo), "cat-file", "--batch"],
                    stdin=stdin,
                    capture_output=True,
                    timeout=GIT_TIMEOUT,
                )
            except subprocess.TimeoutExpired:
                raise Unreadable(
                    "timeout sur `git cat-file --batch`"
                ) from None
    finally:
        try:
            os.unlink(tmp_path)
        except OSError:
            pass
    if proc.returncode != 0:
        detail = (proc.stderr or b"").decode("utf-8", "replace").strip()[:200]
        raise Unreadable(f"git cat-file rc={proc.returncode} : {detail}")
    out = proc.stdout or b""
    files: dict[str, str | None] = {}
    pos = 0
    for path in paths:
        newline = out.find(b"\n", pos)
        if newline == -1:
            raise Unreadable("sortie `cat-file --batch` tronquee")
        header = out[pos:newline].decode("utf-8", "replace")
        pos = newline + 1
        parts = header.split()
        if parts and parts[-1] == "missing":
            files[path] = None
            continue
        if len(parts) < 3:
            raise Unreadable(f"en-tete `cat-file` illisible : {header[:80]}")
        size = int(parts[2])
        files[path] = out[pos:pos + size].decode("utf-8", "replace")
        pos += size + 1
    return files


def _descriptor_paths(raw: str | None) -> dict[str, str]:
    """Paths declares par le descripteur de la paire."""
    if not raw:
        return {}
    paths: dict[str, str] = {}
    for side in SHA_KEYS:
        match = re.search(
            rf"^\s*{side}:\s*\"?([^\"\n]+)\"?\s*$", raw, re.MULTILINE
        )
        if match:
            paths[side] = match.group(1).strip()
    return paths


def _attested_shas(raw: str | None) -> dict[str, str]:
    """Shas attestes par l'attestation, cote par cote."""
    if not raw:
        return {}
    found: dict[str, str] = {}
    for side in SHA_KEYS:
        match = re.search(rf"^{side}_sha:\s*([0-9a-f]{{40}})", raw, re.MULTILINE)
        if match:
            found[side] = match.group(1)
    return found


def _pair_paths_in_tree(blobs: dict[str, str], pair: str) -> tuple[str | None, list[str]]:
    """(descripteur, attestations triees) d'une paire dans un arbre git (#31742).

    Meme regle que `twin_pairs_layout.discover_fiches`, appliquee aux chemins
    de l'arbre : un descripteur est un `<slug>.yaml` dont le dossier parent
    n'est PAS un dossier d'attestation (homonyme `<parent>.yaml` absent) ;
    une attestation vit dans un dossier d'attestation porte le nom de la
    paire. Plat comme miroir.
    """
    fiche: str | None = None
    audits: list[str] = []
    for path in blobs:
        if not path.endswith(".yaml"):
            continue
        parts = path.split("/")
        parent = "/".join(parts[:-1])
        if parts[-1] == f"{pair}.yaml":
            if f"{parent}.yaml" not in blobs:
                fiche = path
        elif len(parts) >= 2 and parts[-2] == pair \
                and f"{parent}.yaml" in blobs:
            audits.append(path)
    return fiche, sorted(audits)


def _attested_content_shas(raw: str | None) -> dict[str, str]:
    """Empreintes de contenu attestees (`content_<cote>_sha`), cote par cote.

    Une attestation ancienne n'en porte aucune : la collection rendue est
    alors vide, et l'ecart de blob reste un `MISMATCH` (fail-closed).
    """
    if not raw:
        return {}
    found: dict[str, str] = {}
    for side in SHA_KEYS:
        match = re.search(
            rf"^content_{side}_sha:\s*([0-9a-f]{{64}})", raw, re.MULTILINE
        )
        if match:
            found[side] = match.group(1)
    return found


def _content_sha_of_tree(repo: Path, tree: str, path: str) -> str | None:
    """Empreinte de contenu d'un carnet de l'arbre de fusion ; None si illisible.

    Meme canon que l'attestation : le writer et ce lecteur importent tous
    deux `_content_sha`. Un carnet illisible (git muet, delai depasse, JSON
    qui n'est pas un carnet) ne prouve RIEN : il rend None, et `check` laisse
    l'ecart en `MISMATCH` -- le `META-ONLY` exige une egalite constatee,
    jamais une mesure qui n'a pas pu etre faite.
    """
    try:
        return _content_sha(repo, path, tree)
    except Exception:  # fail-closed : rien de mesure, rien de promu
        return None


def _remedy(bad: list[dict]) -> str:
    """Le geste qui rend chaque paire fusionnable ; vide sans ecart de blob.

    Seul un sha atteste qui DIFFERE du blob de l'arbre de fusion SANS que
    le contenu atteste soit identique appelle une re-attestation. Les autres
    defauts ne s'y reparent pas : un ecart de metadonnees seul (`META-ONLY`,
    #31988), un descripteur sans ce cote, un carnet absent de l'arbre (deplace
    ou supprime -- le rebaseline n'efface rien), un `NODESC`, un `CONFLICT`.
    Leur nommer la commande enverrait la lane sur une fausse piste.
    """
    lines: list[str] = []
    for entry in bad:
        if not entry.get("diverged"):
            continue
        lines.append(
            "rafraichir la branche sur main (gh pr update-branch), relire la "
            "parite sur le carnet fusionne, puis "
            + REBASELINE_TEMPLATE % entry["pair"]
        )
    return " ; ".join(lines)


def check(repo: Path, base: str, head: str) -> dict:
    """Verdict d'ensemble sur l'arbre de fusion."""
    # Les deux refs doivent resoudre : une ref inconnue est une MESURE
    # IMPOSSIBLE (code 2), pas un conflit de fusion (code 1).
    for ref in (base, head):
        _git(repo, ["rev-parse", "--verify", "--quiet", f"{ref}^{{commit}}"])
    tree, incident = _git_merged_tree(repo, base, head)
    if incident:
        return {
            "verdict": "CONFLICT",
            "base": base,
            "head": head,
            "tree": None,
            "pairs": [],
            "reason": incident,
            "remedy": "",
        }
    pairs = _touched_pairs(repo, base, head)
    if not pairs:
        return {
            "verdict": "OK",
            "base": base,
            "head": head,
            "tree": tree,
            "pairs": [],
            "reason": "",
            "remedy": "",
        }
    blobs = _tree_blobs(repo, tree)
    # Derniere attestation de chaque paire : la numerotation est append-only,
    # le tri lexicographique des noms est donc l'ordre chronologique.
    wanted: list[str] = []
    attestations: dict[str, str] = {}
    descriptors: dict[str, str | None] = {}
    for pair in pairs:
        fiche, names = _pair_paths_in_tree(blobs, pair)
        descriptors[pair] = fiche
        if names:
            attestations[pair] = names[-1]
            wanted.append(names[-1])
        if fiche:
            wanted.append(fiche)
    contents = _cat_files(repo, tree, wanted)

    entries: list[dict] = []
    for pair in pairs:
        entry = {"pair": pair, "verdict": "OK",
                 "attestation": attestations.get(pair), "details": [],
                 "diverged": [], "meta_only": []}
        descriptor = descriptors.get(pair)
        paths = _descriptor_paths(contents.get(descriptor) if descriptor else None)
        if not paths:
            entry["verdict"] = "NODESC"
            entry["details"].append(
                f"descripteur {descriptor or REGISTRY + '/' + pair + '.yaml'} "
                "illisible dans l'arbre de fusion"
            )
            entries.append(entry)
            continue
        attestation = attestations.get(pair)
        if not attestation:
            entry["verdict"] = "NODESC"
            entry["details"].append(f"aucune attestation pour la paire {pair!r}")
            entries.append(entry)
            continue
        attested = _attested_shas(contents.get(attestation))
        if not attested:
            entry["verdict"] = "NODESC"
            entry["details"].append(f"attestation {attestation} sans sha de cote")
            entries.append(entry)
            continue
        attested_content = _attested_content_shas(contents.get(attestation))
        for side, sha in sorted(attested.items()):
            declared = paths.get(side)
            if not declared:
                entry["verdict"] = "MISMATCH"
                entry["details"].append(
                    f"{side}_sha atteste mais path non declare dans le descripteur"
                )
                continue
            blob = blobs.get(declared)
            if blob is None:
                entry["verdict"] = "MISMATCH"
                entry["details"].append(
                    f"{side}_sha atteste {sha[:12]} mais {declared} est absent de "
                    "l'arbre de fusion"
                )
                continue
            if blob == sha:
                continue
            # Ecart de blob. Il n'est reconcilie (`META-ONLY`, #31988) que sur
            # une EGALITE constatee entre l'empreinte de contenu attestee et
            # celle du carnet de l'arbre de fusion : une attestation sans
            # `content_<cote>_sha`, un carnet illisible ou un contenu qui a
            # vraiment bouge restent un `MISMATCH` (#28892).
            contenu = attested_content.get(side)
            empreinte = (
                _content_sha_of_tree(repo, tree, declared) if contenu else None
            )
            if contenu and empreinte == contenu:
                if entry["verdict"] == "OK":
                    entry["verdict"] = "META-ONLY"
                entry["meta_only"].append(side)
                entry["details"].append(
                    f"{side}_sha atteste {sha[:12]} / arbre de fusion {blob[:12]} "
                    f"({declared}) : contenu identique ({contenu[:12]}), "
                    "metadonnees seules"
                )
                continue
            entry["verdict"] = "MISMATCH"
            entry["diverged"].append(side)
            detail = (
                f"{side}_sha atteste {sha[:12]} / arbre de fusion {blob[:12]} "
                f"({declared})"
            )
            if contenu:
                lu = empreinte[:12] if empreinte else "illisible"
                detail += f" ; contenu atteste {contenu[:12]} / arbre de fusion {lu}"
            entry["details"].append(detail)
        entries.append(entry)

    bad = [e for e in entries if e["verdict"] != "OK"]
    # Le verdict d'ensemble nomme la CLASSE du defaut : sans cela un
    # descripteur illisible se rapportait « MISMATCH », et la porte
    # (`merge_ready`) publiait `twin-attestation-mismatch:` sur un cas ou
    # aucune attestation n'avait ete comparee a un blob. `META-ONLY` vient
    # en dernier : un defaut qui empeche le merge l'emporte toujours.
    verdict = "OK"
    for classe in ("MISMATCH", "NODESC", "META-ONLY"):
        if any(e["verdict"] == classe for e in bad):
            verdict = classe
            break
    return {
        "verdict": verdict,
        "base": base,
        "head": head,
        "tree": tree,
        "pairs": entries,
        "reason": (
            "; ".join(
                f"{e['pair']} {e['verdict']} : {' ; '.join(e['details'])}"
                for e in bad
            )
            if bad else ""
        ),
        "remedy": _remedy(bad),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description=(
            "Verifie que les attestations jumelles d'une PR decrivent "
            "l'arbre de fusion (garde pre-merge, fail-closed)."
        )
    )
    parser.add_argument("--base", default="origin/main", help="base de fusion")
    parser.add_argument("--head", required=True, help="tete de la PR (sha ou ref)")
    parser.add_argument("--repo", default=".", help="racine du depot")
    parser.add_argument("--json", action="store_true", help="sortie structuree")
    args = parser.parse_args(argv)

    repo = Path(args.repo).resolve()
    try:
        report = check(repo, args.base, args.head)
    except Unreadable as exc:
        report = {
            "verdict": "UNREADABLE",
            "base": args.base,
            "head": args.head,
            "tree": None,
            "pairs": [],
            "reason": str(exc),
            "remedy": "",
        }

    verdict = report["verdict"]
    if args.json:
        print(json.dumps(report, ensure_ascii=False, sort_keys=True))
    else:
        print(f"verdict : {verdict}")
        if report.get("tree"):
            print(f"arbre de fusion : {report['tree']}")
        for entry in report["pairs"]:
            detail = (" ; ".join(entry["details"])) if entry["details"] else ""
            print(f"  {entry['pair']} [{entry['verdict']}] {detail}")
        if report.get("reason"):
            print(f"raison : {report['reason']}")
        if report.get("remedy"):
            print(f"remede : {report['remedy']}")
        if verdict == "META-ONLY":
            print(
                "note : ecart de metadonnees seul -- le contenu atteste est "
                "identique a celui de l'arbre de fusion, aucune re-attestation due."
            )

    if verdict == "UNREADABLE":
        # Fail-closed : « je n'ai pas pu lire » n'est jamais « c'est propre ».
        return 2
    if verdict == "META-ONLY":
        # Le blob atteste differe de l'arbre de fusion, le contenu non
        # (#31988). Rien a reparer : code 0, donc aucune raison publiee par la
        # porte (`merge_ready`) et aucun commit de la lane -- un commit
        # re-armerait DWELL et invaliderait les approbations.
        return 0
    if verdict != "OK":
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
