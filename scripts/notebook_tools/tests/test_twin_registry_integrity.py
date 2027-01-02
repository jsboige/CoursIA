"""Integrite structurelle du registre twin_pairs.d/ (#8057, file-per-entry #8542 Option C).

Historique : le registre etait un mono-fichier YAML `twin_pairs.yaml` (liste
append-only) sur lequel un merge driver `union` etait declare dans
`.gitattributes`. Les lanes y ajoutaient des entrees disjointes en fin de
fichier, ce qui produisait un conflit serie systematique (une seule PR
mergeable a la fois -- recurrences #8415 consolidation, #8476 re-apply, #8499
recovery tranche, #8505, #8526, #8492, toutes resolues a la main).

#8542 Option C supprime cette classe de conflit a la source : **un fichier par
paire** sous `twin_pairs.d/`. Deux PRs enregistrant des paires differentes
touchent des fichiers differents -- plus rien a fusionner. Cette suite de tests
est portee du mono-fichier vers le file-per-entry : les garanties
(comptage, doublons, schema, SHAs) sont preserves, le mode de defaillance
qu'elles couvraient (corruption silencieuse du merge union) disparait, et deux
nouveaux tests valident la structure file-per-entry elle-meme.

Le registre utilise des git blob SHAs (pas des hashes de contenu) : un notebook
edite (meme markdown-only) deplace son blob et doit etre re-audite via
`check_twin_parity.py --update --pair "<name>" --by "<lane>"`.
"""

from __future__ import annotations

import functools
import json
import re
import sys
import tempfile
from pathlib import Path, PurePosixPath

import pytest

yaml = pytest.importorskip("yaml")

# Source unique de verite : le loader de check_twin_parity (evite de dupliquer
# la logique d'agregation du repertoire file-per-entry).
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check_twin_parity as _ctp  # noqa: E402
from check_twin_parity import (
    load_registry, _slug, _latest_audit, _content_sha, verify_recorded_sha,
    update_pair, surgical_rebaseline, migrate_registry_files_per_audit,
    _audit_filename, _AUDIT_LANE_SLUG_MAX, REBASELINE_TEMPLATE,
)  # noqa: E402
from jumeaux.twin_pairs_layout import AUDIT_NAME_RE, discover_fiches  # noqa: E402

REGISTRY_DIR = Path(__file__).resolve().parents[1] / "twin_pairs.d"
SCHEMA = REGISTRY_DIR / "_schema.yaml"
SHA_RE = re.compile(r"^[0-9a-f]{40}$")
# Cles structurelles qu'une entree doit POSSEDER (sous-ensemble). L'enregistrement
# d'audit n'est pas liste ici : depuis #9399 volet (a) il peut prendre deux formes
# -- le singleton legacy `last_audit:` ou la liste append-only `audits:` -- et une
# entree valide possede l'UN des deux (cf `_has_audit_record` / `test_has_audit_record`).
# `csharp` n'y figure plus (#27098) : le second cote est `csharp` OU `rust`, et
# l'invariant « python + au moins un second cote » se verifie par `_has_second_side`
# -- la meme regle fail-closed que l'organe applique (`cotes_declarees`).
REQUIRED_KEYS = {"name", "family", "python", "parity_level"}
SECOND_SIDES = ("csharp", "rust")
ALLOWED_KEYS = {
    "name", "family", "python", "csharp", "parity_level",
    "last_audit", "audits", "known_differences",
    # Optionnel (#10439) : verdict de bridge SOTA structure (INTRINSIC/SOTA-OK/
    # RECOVERABLE-*), orthogonal a parity_level. La plupart des paires n'en portent pas.
    "bridge_verdict", "bridge_verdict_reason",
    # Optionnel (#12933) : justification d'une divergence de numerotation python/csharp
    # documentee (lue par check_twin_parity.py au verdict NUMBERING-DRIFT).
    "numbering_exception",
    # Optionnel (#27098 organe 1) : troisieme jumeau Rust d'un triplet. Lu par
    # check_twin_parity.py (empreintes blob+contenu, DRIFT sur le cote Rust,
    # numbering aligne sur le python). Les paires binaires ne la portent pas.
    "rust",
    # Optionnel (#34219) : moteur appele par chaque cote, et independance des
    # implementations. Valides par check_twin_parity.py (bridge_verdict) et exiges
    # par son mode --per-pair sur les entrees nouvelles.
    "engines", "implementation_independence",
}
# Plancher d'entrees (post-migration #8542 : 116 paires sur origin/main). En
# mode file-per-entry, une entree perdue = un fichier supprime ; ce plancher le
# transforme en echec CI bruyant. A LEVER au fur et a mesure que le registre
# grossit (jamais baisser sans investiguer une perte, cf #8542 Constat 2).
MIN_ENTRIES = 116


@functools.lru_cache(maxsize=1)
def _entries_lues() -> tuple:
    return tuple(load_registry(REGISTRY_DIR))


def _entries() -> list:
    """Les entrees du registre, lues une fois par processus de test.

    Une quinzaine de tests les parcourent, sans les modifier : relire a chaque
    fois des milliers de fichiers ne mesurait rien de plus, et portait la suite
    au-dela du delai de l'arbre combine sur une machine chargee.
    """
    return list(_entries_lues())


def _has_audit_record(entry: dict) -> bool:
    """Une entree valide possede un enregistrement d'audit sous l'une des deux
    formes (#9399) : le singleton legacy `last_audit:` ou la liste append-only
    `audits:` (non vide, chaque element un dict)."""
    if "last_audit" in entry and isinstance(entry["last_audit"], dict):
        return True
    audits = entry.get("audits")
    return isinstance(audits, list) and len(audits) > 0 and all(
        isinstance(a, dict) for a in audits
    )


def _all_audit_records(entry: dict) -> list:
    """Tous les enregistrements d'audit d'une entree (last_audit + chaque
    element de audits:). Sert a valider les SHAs PARTOUT, pas seulement le
    dernier -- un ancien enregistrement migre doit garder des SHAs valides
    (anti-regression : on ne jette pas l'historique, cf #9399 critere 4)."""
    records = []
    if isinstance(entry.get("last_audit"), dict):
        records.append(entry["last_audit"])
    for a in (entry.get("audits") or []):
        if isinstance(a, dict):
            records.append(a)
    return records


def _has_second_side(entry: dict) -> bool:
    """Le second cote d'une paire de jumeaux (#27098) : `csharp` ou `rust`.

    Un carnet seul n'est pas une paire : l'organe refuse une telle entree en
    fail-closed (`cotes_declarees`), le registre ne doit pas en porter.
    """
    return any(entry.get(side) for side in SECOND_SIDES)


def _sha_valide(rec: dict, key: str) -> bool:
    """Vrai si `rec[key]` est un SHA blob bien forme (absent ou nul -> faux)."""
    sha = rec.get(key)
    return isinstance(sha, str) and bool(SHA_RE.match(sha))


def _pair_files() -> list[Path]:
    """Fiches du registre (un fichier = une paire), plate ou miroir (#31742).

    `discover_fiches` rend les descripteurs a n'importe quelle profondeur et
    ecarte les fichiers d'audit par nom et la documentation `_`-prefixee.
    """
    return list(discover_fiches(REGISTRY_DIR))


class _DupKeyLoader(yaml.SafeLoader):
    """SafeLoader qui refuse les cles dupliquees au lieu de garder la derniere.

    Signaturait historique d'un merge union mal tombe (deux `python_sha:` dans
    un meme bloc) ; en file-per-entry c'est le signe d'une main-edit corrompue
    d'un fichier d'entree. PyYAML l'accepte silencieusement par defaut.
    """


def _no_duplicate_keys(loader, node, deep=False):
    mapping = {}
    for key_node, value_node in node.value:
        key = loader.construct_object(key_node, deep=deep)
        if key in mapping:
            raise yaml.constructor.ConstructorError(
                None, None, f"cle dupliquee dans le registre : {key!r}", key_node.start_mark
            )
        mapping[key] = loader.construct_object(value_node, deep=deep)
    return mapping


_DupKeyLoader.add_constructor(
    yaml.resolver.BaseResolver.DEFAULT_MAPPING_TAG, _no_duplicate_keys
)


# --- Tests portes du mono-fichier (garanties preservees) ---


def test_registry_parses_as_list():
    assert len(_entries()) > 0


def test_no_duplicate_keys_anywhere():
    """Une cle dupliquee dans un fichier d'entree = structure corrompue."""
    for p in _pair_files():
        yaml.load(p.read_text(encoding="utf-8"), Loader=_DupKeyLoader)


def test_no_duplicate_pair_names():
    names = [e.get("name") for e in _entries()]
    dupes = sorted({n for n in names if names.count(n) > 1})
    assert not dupes, f"noms de paires dupliques : {dupes}"


def _relation_path_collisions(entries: list[dict]) -> list[str]:
    """Refuse les doublons de relation sans interdire plusieurs variantes.

    Un même notebook peut être relié à plusieurs variantes de sa famille
    (par exemple un port C# et un jumeau natif). En revanche, une relation
    identique ne peut pas être enregistrée deux fois, ni un notebook partagé
    entre des familles différentes.
    """
    path_families: dict[str, set[str]] = {}
    relations: dict[tuple[str, frozenset[str]], str] = {}
    collisions = []
    for entry in entries:
        name = entry.get("name", "?")
        family = entry.get("family", "?")
        paths = [entry.get(side) for side in ("python", "csharp", "rust")
                 if entry.get(side)]
        if len(paths) != len(set(paths)):
            collisions.append(f"{name} : un notebook apparait plusieurs fois dans la relation")
        relation = (family, frozenset(paths))
        previous = relations.setdefault(relation, name)
        if previous != name:
            collisions.append(f"relation {sorted(paths)} : {previous} et {name}")
        for path in paths:
            families = path_families.setdefault(path, set())
            if families and family not in families:
                collisions.append(
                    f"{path} : familles distinctes {sorted(families)} et {family}"
                )
            families.add(family)
    return collisions


def test_no_duplicate_notebook_paths():
    """Les variantes partagent un notebook seulement dans des relations distinctes."""
    collisions = _relation_path_collisions(_entries())
    assert not collisions, "relations de notebooks en collision : " + "; ".join(collisions)


def test_path_partage_entre_variantes_distinctes_est_accepte():
    """Un même carnet peut avoir plusieurs variantes dans la même famille."""
    entries = [
        {"name": "Pair A", "family": "Probas", "python": "shared.ipynb",
         "csharp": "native.ipynb"},
        {"name": "Pair B", "family": "Probas", "python": "shared.ipynb",
         "csharp": "port.ipynb"},
    ]
    assert _relation_path_collisions(entries) == []


def test_path_partage_entre_familles_distinctes_reste_refuse():
    """Le partage accidentel d'un carnet entre familles distinctes reste rouge."""
    entries = [
        {"name": "Pair A", "family": "Probas", "python": "shared.ipynb",
         "csharp": "a.ipynb"},
        {"name": "Pair B", "family": "Decision", "python": "shared.ipynb",
         "csharp": "b.ipynb"},
    ]
    assert _relation_path_collisions(entries)


def test_required_keys_present():
    missing = [
        f"{e.get('name', '?')} -> {sorted(REQUIRED_KEYS - set(e))}"
        for e in _entries()
        if not REQUIRED_KEYS.issubset(e)
    ]
    assert not missing, f"entrees incompletes : {missing}"


def test_every_entry_has_a_second_side():
    """`python` + AU MOINS UN second cote : `csharp` ou `rust` (#27098).

    Fail-closed au meme titre que l'organe : une entree qui ne declare qu'un
    carnet python n'est pas une paire de jumeaux.
    """
    orphans = [e.get("name", "?") for e in _entries()
               if not e.get("python") or not _has_second_side(e)]
    assert not orphans, f"entrees sans second cote declare : {orphans}"


def test_has_audit_record():
    """Chaque entree porte un enregistrement d'audit (last_audit OU audits:, #9399).

    Les deux formes coexistent pendant la migration paresseuse a la volee : une
    entree n'en avoir AUCUNE est une corruption (paire enregistree sans jamais
    etre auditee -> DRIFT permanent non trace).
    """
    no_record = [
        e.get("name", "?") for e in _entries() if not _has_audit_record(e)
    ]
    assert not no_record, f"entrees sans enregistrement d'audit : {no_record}"


def test_audit_shas_are_git_blob_shas():
    """Les shas sont des blob SHA git (40 hex), pas des hashes de contenu.

    Valide les SHAs de TOUS les enregistrements (singleton last_audit + chaque
    element de la liste audits:) : un ancien enregistrement migre doit conserver
    des SHAs valides (#9399 critere 4 : on ne jette pas l'historique).
    """
    bad = []
    for entry in _entries():
        for audit in _all_audit_records(entry):
            # rust_sha (#27098) : valide SEULEMENT si present (les audits des
            # paires binaires n'en portent jamais -- absence != invalide).
            for key in ("python_sha", "csharp_sha", "rust_sha"):
                sha = audit.get(key)
                if sha is None:
                    continue
                if not isinstance(sha, str) or not SHA_RE.match(sha):
                    bad.append(f"{entry.get('name', '?')}.{key} = {sha!r}")
    assert not bad, f"shas invalides : {bad}"


def test_registered_notebooks_exist_on_disk():
    repo_root = REGISTRY_DIR.resolve().parents[2]
    missing = [
        f"{e.get('name', '?')} -> {p}"
        for e in _entries()
        for p in (e.get("python"), e.get("csharp"), e.get("rust"))
        if p and not (repo_root / p).exists()
    ]
    assert not missing, f"notebooks introuvables : {missing}"


def test_entries_have_exact_key_set():
    """Chaque entree possede EXACTEMENT l'ensemble de cles canonique (ni plus, ni moins)."""
    bad = []
    for entry in _entries():
        keys = set(entry.keys())
        extra = keys - ALLOWED_KEYS
        missing = REQUIRED_KEYS - keys
        if extra or missing or not _has_second_side(entry):
            name = entry.get("name", "?")
            if extra:
                bad.append(f"{name} -> cles inattendues: {sorted(extra)}")
            if missing:
                bad.append(f"{name} -> cles manquantes: {sorted(missing)}")
            if not _has_second_side(entry):
                bad.append(f"{name} -> aucun second cote (ni `csharp`, ni `rust`)")
    assert not bad, "entrees au schema corrompu : " + "; ".join(bad)


def test_entry_count_floor():
    """Plancher anti-perte-silencieuse (une entree supprimee = un fichier manquant)."""
    n = len(_entries())
    assert n >= MIN_ENTRIES, (
        f"le registre a perdu des entrees : {n} < {MIN_ENTRIES} "
        f"(fichier d'entree supprime ou fusion accidentee ? cf #8542)"
    )


# --- Forme append-only `audits:` (#9399 volet a) ---


def test_audit_form_is_exclusive():
    """Une entree ne porte pas BOTH `last_audit` ET `audits` (source de verite unique).

    La migration (#9399) REMPLACE le singleton par la liste (l'ecrivain retire
    `last_audit:` quand il migre). Coexistence = main-edit corrompue ou migration
    a moitie faite -> le reader `_latest_audit` privilegierait `audits` et le
    `last_audit` residuel mentirait (SHAs potentiellement perimes).
    """
    both = [
        e.get("name", "?") for e in _entries()
        if "last_audit" in e and "audits" in e
    ]
    assert not both, f"entrees avec les deux formes d'audit : {both}"


def test_latest_audit_resolves_for_every_entry():
    """`_latest_audit` resout en un enregistrement a SHAs pour CHAQUE entree.

    Valide le reader polyvalent (#9399) sur le registre reel : quelle que soit la
    forme (legacy `last_audit` ou append-only `audits`), le dernier enregistrement
    porte des SHAs exploitables par le gate. Une entree dont le reader renvoie
    `{}` ou des SHAs absents -> DRIFT silencieux si la paire n'est pas checkee.
    """
    unresolved = []
    for entry in _entries():
        latest = _latest_audit(entry)
        if not isinstance(latest, dict) or not latest.get("python_sha"):
            unresolved.append(entry.get("name", "?"))
            continue
        # Second cote DECLARE (#27098) : son empreinte doit etre resolue. Une
        # paire Python+Rust n'a pas de csharp_sha -- exiger la cle la
        # declarerait non resolue a tort. Pour un triplet, c'est `csharp`.
        side = "csharp" if entry.get("csharp") else "rust"
        if not latest.get(f"{side}_sha"):
            unresolved.append(f"{entry.get('name', '?')} ({side}_sha)")
    assert not unresolved, f"entrees sans dernier audit resolu : {unresolved}"


def test_append_only_entries_well_formed():
    """Toute entree `audits:` est une liste non vide de dicts a SHAs valides.

    Un enregistrement d'audit (ancien ou nouveau) sans python_sha, ou sans le
    sha d'AU MOINS UN second cote declare, est inutilisable par le gate (le
    reader renverrait None -> DRIFT bruyant, mais silencieux si la paire n'est
    pas checkee). On valide a l'inscription.
    """
    bad = []
    for entry in _entries():
        audits = entry.get("audits")
        if not isinstance(audits, list):
            continue
        # Seconds cotes DECLARES (#27098) : les audits d'une paire Python+Rust
        # ne portent jamais csharp_sha, ceux d'une paire Python+C# jamais
        # rust_sha. Un cote s'AJOUTE a une paire deja attestee (Rust apres C#
        # en #27098 ; C# apres Rust depuis le degel C# du 2026-12-25, lot 28
        # #34978) : un audit anterieur a l'ajout reste valide sans le sha de
        # ce cote. Chaque enregistrement doit donc porter le sha d'AU MOINS UN
        # second cote declare ; que le DERNIER porte le cote declare est
        # verifie par `test_latest_audit_resolves_for_every_entry`.
        sides = tuple(s for s in SECOND_SIDES if entry.get(s))
        for idx, rec in enumerate(audits):
            if not isinstance(rec, dict):
                bad.append(f"{entry.get('name', '?')}[{idx}] n'est pas un dict")
                continue
            if not _sha_valide(rec, "python_sha"):
                bad.append(
                    f"{entry.get('name', '?')}[{idx}].python_sha = {rec.get('python_sha')!r}"
                )
            if not any(_sha_valide(rec, f"{side}_sha") for side in sides):
                for side in sides:
                    bad.append(
                        f"{entry.get('name', '?')}[{idx}].{side}_sha = "
                        f"{rec.get(f'{side}_sha')!r}"
                    )
    assert not bad, f"entrees audits: mal formees : {bad}"


# --- Nouveaux tests : validation de la structure file-per-entry (#8542) ---


def test_one_file_per_pair_and_slug_roundtrip():
    """Chaque paire a son propre fichier `<slug(name)>.yaml`, contenant exactement
    cette paire (round-trip name -> slug -> fichier -> name)."""
    files = _pair_files()
    assert len(files) == len(_entries()), (
        f"{len(files)} fichiers pour {len(_entries())} entrees (un fichier par paire attendu)"
    )
    seen_files = set()
    by_stem = {p.stem: p for p in files}
    for entry in _entries():
        name = entry.get("name", "?")
        # Plate (`twin_pairs.d/<slug>.yaml`) ou miroir (#31742,
        # `twin_pairs.d/<famille>/<slug>.yaml`) : la fiche se localise par
        # son slug dans la decouverte, jamais par un chemin plat suppose.
        matches = [f for f in files if f.stem == _slug(name)]
        assert len(matches) == 1, (
            f"fiche attendue manquante ou ambigue pour {name!r} "
            f"(slug {_slug(name)!r}) : {len(matches)} occurrence(s)"
        )
        seen_files.add(matches[0])
    assert len(seen_files) == len(files), "doublon de fichiers de paires"


def test_schema_file_present_and_excluded_from_pairs():
    """`_schema.yaml` est la documentation du repertoire (schema + provenance) :
    present, et correctement exclu du decompte de paires (parse a None/non-dict)."""
    assert SCHEMA.exists(), "_schema.yaml (doc schema + provenance) doit survivre (#8542)"
    data = yaml.safe_load(SCHEMA.read_text(encoding="utf-8"))
    assert not isinstance(data, dict), (
        "_schema.yaml doit etre de la documentation (comments), pas une paire ; "
        "sinon le loader `_`-skip doit etre durci."
    )


def test_audit_filenames_bounded_for_windows():
    """Les noms de fichiers d'audit restent sous le budget Windows MAX_PATH : le
    `git checkout` de la CI windows-latest (sans `core.longpaths`) echoue sur un
    chemin de plus de 260 chars (incident 2026-09-07 : un `by` narratif de 250+
    chars a produit un fichier de 308, cassant ArgumentAnalysis windows). Le
    prefixe fixe (repo + `twin_pairs.d/<pair-slug>/` + `<idx:04d>-<date>-`)
    consomme deja ~100 chars, d'ou la borne sur la part lane du nom."""
    max_name = 4 + 1 + 10 + 1 + _AUDIT_LANE_SLUG_MAX + len(".yaml")
    for f in (p for p in REGISTRY_DIR.rglob("*.yaml") if AUDIT_NAME_RE.match(p.name)):
        assert len(f.name) <= max_name, (
            f"nom de fichier d'audit trop long ({len(f.name)} > {max_name}) : {f.name}"
        )
    long_by = "myia-po-2099:CoursIA-9 -- " + "justification narrative apres audit " * 10
    name = _audit_filename("2026-09-08", long_by, index=8)
    assert len(name) <= max_name
    assert name.startswith("0008-2026-09-08-myia-po-2099-CoursIA-9"), (
        "la troncature doit preserve l'index, la date et le debut de l'id de lane"
    )


def test_audit_index_unique_and_no_identical_duplicates_per_pair():
    """#15345 : deux invariants du journal file-per-audit, invisibles a tout
    garde de nommage (les deux cas constates portaient des noms canoniques ou
    bornes).

    1. Unicite du prefixe ``NNNN`` dans une paire : l'index zero-pade est la
       cle de tri du journal (``sorted(glob)`` = ordre d'append, #14911) ;
       deux fichiers au meme index rendent leur ordre relatif dependant du
       reste du nom. Incident fondateur : #15225 (cap du lane slug a 48
       chars) a AJOUTE la copie cappee sans retirer l'original long -- deux
       ``0008`` dans gametheory-6-evolutiontrust.

    2. Absence de deux attestations byte-identiques dans une paire : des
       octets identiques ne portent aucune information incrementale (date,
       lane et shas identiques), et ``_load_audits_from_files`` append chaque
       fichier -- le journal double-compterait un audit unique. Incident
       fondateur : gametheory-13-imperfectinfo-cfr 0003/0005, herites de la
       liste inline de l'ancien registre mono-fichier (la migration #14940 a
       copie 12 entrees vers 12 fichiers, doublon compris).

    Controle positif : ce test est ROUGE sur le registre pre-deduplication
    (les deux classes ci-dessus) et VERT apres suppression des deux copies
    redundantes.
    """
    import hashlib

    bad_index: list[str] = []
    bad_dup: list[str] = []
    # Repertoires d'audits, plate ou miroir (#31742) : un dossier de famille
    # n'est pas une paire -- on groupe par repertoire reellement porteur de
    # fichiers d'audit (nom `NNNN-20YY-...`), a n'importe quelle profondeur.
    audit_dirs = sorted(
        {f.parent for f in REGISTRY_DIR.rglob("*.yaml") if AUDIT_NAME_RE.match(f.name)}
    )
    for pair_dir in audit_dirs:
        seen_idx: dict[str, str] = {}
        seen_digest: dict[str, str] = {}
        for f in sorted(p for p in pair_dir.glob("*.yaml") if AUDIT_NAME_RE.match(p.name)):
            idx = f.name.split("-", 1)[0]
            prev = seen_idx.setdefault(idx, f.name)
            if prev != f.name:
                bad_index.append(f"{pair_dir.name}: {prev} et {f.name}")
            digest = hashlib.sha256(f.read_bytes()).hexdigest()
            twin = seen_digest.setdefault(digest, f.name)
            if twin != f.name:
                bad_dup.append(f"{pair_dir.name}: {twin} et {f.name}")
    assert not bad_index, (
        f"prefixe NNNN duplique dans une paire (l'index est la cle de tri du "
        f"journal, #14911/#15345) : {bad_index}"
    )
    assert not bad_dup, (
        f"attestations byte-identiques intra-paire (le journal double-compte "
        f"un audit unique, #15345) : {bad_dup}"
    )


# --- Verification d'integrite des sha attestes (#9399 volet b) ---


def _repo_root() -> Path:
    # scripts/notebook_tools/tests/<file> -> repo root.
    return Path(__file__).resolve().parents[3]


# Signatures par lesquelles git nomme LUI-MEME un graphe d'objets incomplet
# (#15387). Le pool self-hosted reutilise son work dir : un job a profondeur
# par defaut y laisse un clone shallow, le job suivant en `fetch-depth: 0`
# tente un `fetch --unshallow`, et l'echec de ce fetch est avale par
# actions/checkout (mesure #15492, run 34542167016). Volontairement ETROIT :
# toute AUTRE sortie non nulle du walk reste un `RuntimeError`.
_GRAPH_INCOMPLETE_SIGNATURES = (
    "Could not read ",
    "Failed to traverse parents of commit ",
)


# Refs candidates pour la base de comparaison (#21828). La base est la
# branche sur laquelle la PR est posee : ``merge-base(base, HEAD)``.
_BASE_REF_CANDIDATES = ("origin/main", "origin/master", "main", "master")


def _resolve_base_commit(repo_root: Path) -> str | None:
    """Commit de base contre lequel HEAD est compare (#21828).

    Le ``merge-base`` de la branche de base et de HEAD : tout ce qui n'est pas
    atteignable depuis ce commit est un commit **de branche**, dont les blobs
    intermediaires disparaitront au squash-merge. Un sha atteste qui n'existe
    que sur la branche est donc condamne par construction (#21828) -- c'est
    exactement ce que le test doit voir **en PR**, et non apres le squash.

    ``None`` = base introuvable (checkout sans ref de base) -> l'appelant
    retombe sur le walk de HEAD entier (comportement historique) plutot que de
    rouiller sur une base inventee.
    """
    import subprocess

    for ref in _BASE_REF_CANDIDATES:
        rev = subprocess.run(
            ["git", "rev-parse", "--verify", "--quiet", f"{ref}^{{commit}}"],
            cwd=repo_root, capture_output=True, text=True,
            encoding="utf-8", errors="replace",
        )
        if rev.returncode != 0 or not rev.stdout.strip():
            continue
        mb = subprocess.run(
            ["git", "merge-base", ref, "HEAD"],
            cwd=repo_root, capture_output=True, text=True,
            encoding="utf-8", errors="replace",
        )
        if mb.returncode == 0 and mb.stdout.strip():
            return mb.stdout.strip()
    return None


def _build_blob_history(repo_root: Path) -> tuple[dict, dict]:
    """Map ``(path_blobs, blob_paths)`` : base + arbre de HEAD (#21828).

    Un seul appel ``git log <base> --raw --abbrev=40`` (perf CI : ~1 appel pour
    tout le repo, lookup O(1) ensuite). #9399 volet (b) : un sha atteste qui
    n'est JAMAIS apparu comme blob du fichier = fabrication/typo/cross-file ->
    doit rougir, or ``test_audit_shas_are_git_blob_shas`` ne valide que le format.

    **La base, pas tout l'historique de HEAD (#21828).** Parcourir les ancetres
    de HEAD rend le verdict *different* en PR et sur ``main`` : en PR l'historique
    contient les commits de branche, et le squash les fait disparaitre -- le
    meme test est vert en PR puis rouge sur ``main`` (mesure : #20262, attestation
    ``search-02-uninformed/0014`` portant un ``csharp_sha`` qui n'existait que
    sur la branche). L'historique est donc construit depuis la **base**
    (``merge-base(base, HEAD)``) **plus l'arbre de HEAD** : un blob intermediaire
    de branche n'y est pas, le blob de la tete y est (il survivra au squash).

    Sur ``main``, la base est ``main`` lui-meme -> le comportement historique
    est conserve ; une attestation faite sur une branche mergee en methode
    ``merge`` voit ses commits, qui restent ancetres de ``main`` (#21828
    criteres 3).

    On parcourt l'historique de la base (pas ``--all``) : ``--all`` est
    non-deterministe entre un clone local (qui voit les branches distantes) et un
    checkout CI (qui ne fetch que la branche de la PR), ce qui ferait varier le
    verdict du test.

    Deux index derives du MEME flux ``--raw`` (determinisme preserve, pas de
    detection heuristique de renommage) :

    - ``path_blobs`` : ``{rel_path: set(blob sha)}`` -- les blobs qu'un path a eus.
    - ``blob_paths`` : ``{blob sha: set(rel_path)}`` -- les paths sous lesquels un
      blob est apparu. Sert a distinguer un carnet RENOMME (sha apparu sous un
      ancien path, legitime) d'une fabrication (sha apparu sous aucun path) -- cf
      ``_classify_attested_sha`` et le residuel note par ai-01 sur #9471.
    """
    import subprocess

    # Base de comparaison (#21828) : sans base resolue, on retombe sur le walk
    # historique (HEAD entier) -- le comportement d'avant, permissif, plutot
    # qu'un verdict sur une base inventee.
    base = _resolve_base_commit(repo_root)
    walk_ref = base or "HEAD"

    def _walk() -> subprocess.CompletedProcess:
        # ``-m`` : montre le diff des merge commits contre chaque parent. Sans
        # cette option, ``git log --raw`` supprime les diffs de merge -> un blob
        # nee d'une resolution de merge (header-hoist + fix runtime combines)
        # est invisible au walker alors que c'est un vrai blob git. ``-m``
        # reste dans les ancetres de la base (determinisme CI/local, cf note sur
        # le rejet de ``--all``) ; le parser deduplique via ``set()``.
        return subprocess.run(
            ["git", "log", walk_ref, "-m", "--raw", "--no-renames", "--abbrev=40", "--format="],
            cwd=repo_root, capture_output=True, text=True, encoding="utf-8", errors="replace",
        )

    # #15387 : le job CI checkout en clone blobless (``filter: blob:none``,
    # scripts-tests.yml) ou le walk peut echouer en cours de route (fetch lazy
    # d'un tree). Le stdout PARTIEL d'un walk en echec ne doit JAMAIS etre
    # parse comme un historique complet : les blobs tombes hors de la portion
    # parcourue classifiaient « fabricated » a tort (6 faux rouges ML-8/SW-8/
    # Z3-Python-06 sur des attestations legitimes, runs 2026-09-09). Un walk
    # qui echoue n'est pas une absence mesuree : 1 retry, puis verdict
    # d'infrastructure distinct -- jamais un verdict de fond.
    proc = _walk()
    if proc.returncode != 0:
        proc = _walk()
    if proc.returncode != 0:
        # Un `RuntimeError` EST un echec de test ordinaire : le rollup ne le
        # distingue pas d'un verdict de fond, si bien qu'une panne de runner
        # faisait rougir un check REQUIS sur toute la flotte (#15492, #15513,
        # #15517, #15523). Quand git NOMME lui-meme le graphe troue, on rend
        # un SKIP -- c'est le « verdict d'infrastructure distinct » que #15387
        # demandait, et que lever une exception ne pouvait pas produire. Le
        # garde ne s'affaiblit pas : il cesse seulement de parler de FOND
        # quand il n'a pas pu mesurer, et toute autre sortie non nulle leve.
        stderr = proc.stderr.strip()
        if any(sig in stderr for sig in _GRAPH_INCOMPLETE_SIGNATURES):
            pytest.skip(
                "HISTORY_WALK_INCOMPLETE (#15387) : graphe d'objets incomplet "
                "sur le runner (work dir reutilise, unshallow avorte) -- panne "
                "d'infrastructure, PAS un verdict de fond. La couverture de "
                "test_audit_shas_exist_in_file_history est perdue pour ce run "
                "seulement. stderr=" + stderr[:300]
            )
        raise RuntimeError(
            "HISTORY_WALK_INCOMPLETE (#15387) : git log -m --raw a terminé "
            f"avec le code {proc.returncode} ; l'historique parcouru est "
            "incomplet et un verdict « fabricated » ne serait pas fiable. "
            "stderr=" + proc.stderr.strip()[:500]
        )
    path_blobs: dict[str, set[str]] = {}
    blob_paths: dict[str, set[str]] = {}
    for line in proc.stdout.splitlines():
        if not line.startswith(":"):
            continue
        parts = line.split("\t")
        if len(parts) < 2:
            continue
        meta = parts[0].split()
        path = parts[-1].strip()
        if len(meta) < 5:
            continue
        for sha in (meta[2], meta[3]):  # old blob, new blob (40 hex ou zeros)
            if len(sha) == 40 and not sha.startswith("0" * 7):
                path_blobs.setdefault(path, set()).add(sha)
                blob_paths.setdefault(sha, set()).add(path)
    _add_head_tree_blobs(repo_root, path_blobs, blob_paths)
    return path_blobs, blob_paths


def _add_head_tree_blobs(repo_root: Path, path_blobs: dict, blob_paths: dict) -> None:
    """Ajoute les blobs de l'arbre de HEAD a l'historique (#21828).

    L'arbre de HEAD est ce qui **survit** au squash : le blob du carnet a la
    tete de la branche se retrouve dans le commit de squash. Les blobs
    intermediaires de branche, eux, n'y sont pas -- c'est exactement ce que le
    test doit refuser.

    ``git ls-tree -r -z HEAD`` : un appel, l'arbre complet. En cas d'echec, on
    ne leve rien : l'historique reste celui de la base (verdict plus strict,
    jamais un faux « fabricated » sur un etat de fichier absent).
    """
    import subprocess

    proc = subprocess.run(
        ["git", "ls-tree", "-r", "-z", "HEAD"],
        cwd=repo_root, capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    if proc.returncode != 0:
        return
    for record in proc.stdout.split("\0"):
        if not record:
            continue
        meta, _, path = record.partition("\t")
        parts = meta.split()
        if len(parts) < 3 or parts[1] != "blob":
            continue
        sha = parts[2]
        if len(sha) != 40:
            continue
        path_blobs.setdefault(path, set()).add(sha)
        blob_paths.setdefault(sha, set()).add(path)


def _declared_paths() -> set[str]:
    """Ensemble des paths de carnets declares dans le registre (python + csharp
    + rust optionnel, #27098), normalises en ``/``. Sert a distinguer un
    cross-file (sha d'un AUTRE carnet enregistre) d'un renommage (sha d'un
    ancien path non declare -- ex. carnet renomme avant d'etre enregistre sous
    son nom courant)."""
    out: set[str] = set()
    for entry in _entries():
        for side in ("python", "csharp", "rust"):
            rel = entry.get(side)
            if rel:
                out.add(str(rel).replace("\\", "/"))
    return out


def _classify_attested_sha(
    sha: str,
    path: str,
    path_blobs: dict,
    blob_paths: dict,
    declared: set,
) -> tuple[str, str]:
    """Classe un sha atteste sous ``path`` en exactement un verdict.

    Retourne ``(verdict, detail)`` ou ``verdict`` est l'un de :

    - ``"ok"`` : le sha est un blob du carnet sous son path declare -> conforme.
    - ``"renamed"`` : le sha fut un blob sous un path ANTERIEUR non declare
      (carnet renomme/deplace). Legitime : on ne faille pas, mais on le signale
      pour diagnostic (residuel ai-01 #9471 : ``--no-renames`` dissocie
      l'historique du path courant -> faux positif « fabrique » sans ceci).
    - ``"fabricated"`` : le sha n'apparait sous AUCUN path -> fabrication/typo
      (le seul vrai defaut que ce gate doit rougir, #9399 4e manifestation).
    - ``"crossfile"`` : le sha apparait sous le path d'un AUTRE carnet enregistre
      -> copie cross-file (on garde la detection que ai-01 a valide sur #9471).

    ``detail`` est un message humain (path ancien / path voisin) pour l'assertion.
    """
    if sha in path_blobs.get(path, set()):
        return "ok", ""
    others = blob_paths.get(sha, set()) - {path}
    if not others:
        return "fabricated", f"jamais blob d'aucun fichier (ni {path})"
    # Le sha fut un blob, mais sous d'autres paths. Cross-file si l'un de ces
    # paths est un carnet declare d'une autre paire ; sinon c'est un ancien path
    # du carnet (renomme) -- legitime.
    cross = sorted(others & declared)
    if cross:
        return "crossfile", f"sha d'un autre carnet enregistre : {cross}"
    return "renamed", f"sha apparu sous ancien(s) path(s) (renommage ?) : {sorted(others)}"


def _content_matches_head(repo_root, latest: dict, sha_key: str, rel: str) -> bool:
    """Reconciliation ``orphelin par squash`` (#13100) cote test.

    Vrai si le `content_*_sha` enregistre dans le dernier audit est present ET
    egal au content hash calcule a HEAD par `_content_sha` (qui exclut
    ``nb["metadata"]``, papermill compris -- les normalisations sanctionnees).
    Un sha (git blob) atteste sur une branche puis orpheline par squash-merge
    n'est PAS une fabrication quand le contenu qu'il attestait est porteur de ce
    que main porte aujourd'hui : le hash de contenu le prouve.
    """
    ckey = "content_" + sha_key
    rec = latest.get(ckey)
    if not isinstance(rec, str) or len(rec) != 64:
        return False
    try:
        return _content_sha(repo_root, rel) == rec
    except Exception:
        return False


# --- Attestation depassee par une fusion concurrente (#33360) -----------------
#
# Une PR atteste le blob de SA branche, exact. Une autre PR modifie le meme
# carnet et passe avant elle. Le squash fusionne les deux changements : il pose
# sur `main` un troisieme blob, et celui que l'attestation cite n'entre dans
# aucun historique. Le sha n'est pas fabrique, mais il en a la forme, et le
# contenu a bouge : `_content_matches_head` ne le reconcilie pas non plus.
# Mesure du 21/12 : #32713 puis #33287 fusionnees a cinq minutes d'intervalle
# ont rougi ce test sur `main` et sur toutes les PR pendant trois heures vingt.

#: Racine du registre dans l'arbre git (toujours en `/`).
_REGISTRE_GIT = "scripts/notebook_tools/twin_pairs.d"
_NOM_D_AUDIT = re.compile(r"^\d{4}-\d{4}-\d{2}-\d{2}-.*\.yaml$")
#: Blobs anterieurs essayes comme ancetre commun. Mesure sur les 26
#: attestations depassees du 25/10 au 21/12 : 24 fois le premier, 2 fois le deuxieme.
_ANCETRES_ESSAYES = 10


def _git_octets(repo_root: Path, *args: str, entree: bytes | None = None) -> bytes | None:
    """Sortie brute d'une lecture git ; ``None`` si git n'a pas repondu."""
    import subprocess

    proc = subprocess.run(
        ["git", "-c", "core.quotePath=false", *args],
        cwd=repo_root, input=entree, capture_output=True,
    )
    return proc.stdout if proc.returncode == 0 else None


def _blob_avant_fusion(repo_root: Path, squash: str, rel: str, sha: str) -> bool:
    """Vrai si ``sha`` est le blob que la branche portait avant ``squash``.

    La branche a disparu, mais son carnet se recalcule : c'est celui que le
    squash a pose, moins ce que `main` avait gagne entre l'ancetre commun et le
    commit parent. La fusion a trois voies ``(pose, parent, ancetre)`` rend ces
    octets, et l'empreinte git du resultat est comparee au sha atteste. L'egalite
    est une preuve : un sha invente, emprunte, ou celui d'un commit
    intermediaire de la branche n'est l'empreinte d'aucun de ces calculs.
    """
    pose = _git_octets(repo_root, "cat-file", "blob", f"{squash}:{rel}")
    parent = _git_octets(repo_root, "cat-file", "blob", f"{squash}^:{rel}")
    passe = _git_octets(repo_root, "log", "--format=", "--raw", "--no-renames",
                        "--abbrev=40", f"{squash}^", "--", rel)
    if pose is None or parent is None or passe is None or pose == parent:
        return False
    # Le premier blob est celui du parent : l'ancetre cherche est plus ancien.
    anciens = list(dict.fromkeys(
        ligne.split()[3] for ligne in passe.decode("utf-8", "replace").splitlines()
        if ligne.startswith(":")
    ))[1:1 + _ANCETRES_ESSAYES]
    for ancien in anciens:
        ancetre = _git_octets(repo_root, "cat-file", "blob", ancien)
        if ancetre is None:
            continue
        with tempfile.TemporaryDirectory(prefix="attestation-") as dossier:
            trois_voies = []
            for nom, octets in (("pose", pose), ("parent", parent), ("ancetre", ancetre)):
                fichier = Path(dossier) / nom
                fichier.write_bytes(octets)
                trois_voies.append(str(fichier))
            branche = _git_octets(repo_root, "merge-file", "-p", *trois_voies)
        if branche is None:  # conflit : rien de recalcule, rien de prouve
            continue
        empreinte = _git_octets(repo_root, "hash-object", "--stdin", entree=branche)
        if empreinte is not None and empreinte.decode().strip() == sha:
            return True
    return False


def _squash_qui_a_depasse(
    repo_root: Path, nom: str, latest: dict, sha_key: str, rel: str
) -> str | None:
    """Commit de la BASE dont la fusion a depasse l'attestation, ou ``None``.

    Quatre conditions, toutes constatees ; une lecture impossible rend ``None``
    et le sha reste compte comme fabrique :

    - l'attestation porte son empreinte de contenu : la forme legacy n'est
      jamais reconciliee, ici comme dans ``_content_matches_head`` ;
    - l'attestation est deja dans la base. Celle qu'une PR apporte elle-meme
      reste rouge dans cette PR, ou sa lane peut encore re-attester ;
    - le commit qui l'a introduite dans la base cite bien ``sha`` ;
    - ``sha`` est, au bit pres, le carnet de la branche avant ce commit
      (``_blob_avant_fusion``).
    """
    sha, contenu = latest[sha_key], latest.get("content_" + sha_key)
    if not isinstance(contenu, str) or len(contenu) != 64:
        return None
    base = _resolve_base_commit(repo_root)
    arbre = _git_octets(repo_root, "ls-tree", "-r", "--name-only", "HEAD",
                        "--", _REGISTRE_GIT)
    if base is None or arbre is None:
        return None
    slug = _slug(nom)
    chemins = [PurePosixPath(c) for c in arbre.decode("utf-8", "replace").splitlines()]
    audits = [c.name for c in chemins
              if c.parent.name == slug and _NOM_D_AUDIT.match(c.name)]
    if not audits:
        return None
    # `**` : le dossier de la paire est retrouve quelle que soit sa profondeur.
    dernier = f":(glob){_REGISTRE_GIT}/**/{slug}/{max(audits)}"
    introductions = _git_octets(repo_root, "log", "--diff-filter=A", "--format=%H",
                                base, "--", dernier)
    for commit in (introductions or b"").decode().split():
        cite = _git_octets(repo_root, "grep", "-l", "-F", sha, commit, "--", dernier)
        if cite and _blob_avant_fusion(repo_root, commit, rel, sha):
            return commit
    return None


def test_audit_shas_exist_in_file_history():
    """Ferme la faille #9399 (4e manifestation) : le sha du DERNIER audit d'une
    paire doit etre un blob que le carnet a REELLEMENT eu dans son historique git
    (sous son path declare).

    `test_audit_shas_are_git_blob_shas` ne valide que le FORMAT (40 hex). Un sha
    fabrique, typo, ou copie du carnet voisin -- 40 hex valides mais n'ayant
    JAMAIS correspond au fichier -- passait silencieusement : « rien ne verifie
    qu'elle est vraie » (#9399). Ce test verifie l'assertion reelle sur le
    dernier enregistrement (celui qui atteste l'etat de parite courant) :
    python_sha / csharp_sha existent dans l'historique des blobs du carnet declare.

    Scope = dernier audit uniquement (pas les audits historiques migres) : un
    audit ancien peut legitiment porter le sha d'un path ANTERIEUR (carnet
    renomme/deplace, ex. restructuration Search/Applications). ``--no-renames``
    dissocie l'historique du path courant, donc la classification 3-branches
    (``_classify_attested_sha``) distingue ce cas (``renamed``, legitime) d'une
    fabrication (``fabricated``) ou d'une copie cross-file (``crossfile``) -- cf
    residuel note par ai-01 sur #9471. Le FORMAT des sha historiques reste couvert
    par ``test_audit_shas_are_git_blob_shas``.

    Distinction avec le drift (sha != HEAD) : un sha qui fut vrai a un commit
    passe ce test (il est dans l'historique) mais reste detecte comme drift par
    ``check_twin_parity --check`` au moment d'une PR. Ce test cible exclusivement
    les sha qui ne correspondent JAMAIS au carnet (fabrication), qui ne
    rougiraient nulle part autrement. La reserve de drifts legittimes
    (Sudoku-08/14-BDD/9, ai-01) reste donc verte ici.

    Une attestation exacte pour sa branche, puis depassee par une autre fusion
    du meme carnet (``_squash_qui_a_depasse``), est un drift de cette famille :
    la paire est a re-attester, et ``twin-parity-cron`` la nomme en rouge. Ici
    elle rend un avertissement -- a condition d'etre deja sur la base et d'etre
    recalculee au bit pres. Dans la PR qui l'apporte, elle reste un echec.
    """
    import subprocess

    repo_root = _repo_root()
    # Skip defensif si git absent / hors work-tree (env degrade non-CI).
    try:
        subprocess.run(
            ["git", "rev-parse", "--is-inside-work-tree"],
            cwd=repo_root, capture_output=True, check=True,
        )
    except Exception:
        pytest.skip("hors d'un work-tree git (git indisponible) -- test d'historique saute")

    path_blobs, blob_paths = _build_blob_history(repo_root)
    declared = _declared_paths()
    fabricated, crossfile, renamed, orphaned, depassees = [], [], [], [], []
    for entry in _entries():
        latest = _latest_audit(entry)
        if not isinstance(latest, dict):
            continue
        for sha_key, path_key in (("python_sha", "python"), ("csharp_sha", "csharp"),
                                  ("rust_sha", "rust")):
            rel = entry.get(path_key)
            sha = latest.get(sha_key)
            if not rel or not isinstance(sha, str) or not SHA_RE.match(sha):
                continue
            relf = str(rel).replace("\\", "/")
            verdict, detail = _classify_attested_sha(
                sha, relf, path_blobs, blob_paths, declared
            )
            label = f"{entry.get('name', '?')}.{sha_key} = {sha[:12]} ({detail})"
            if verdict == "fabricated":
                # Reconciliation orphelin par squash (#13100) : un squash-merge
                # re-hashe le blob sans toucher au contenu pedagogique. Le sha
                # atteste etait le vrai blob du carnet sur la branche, mais
                # l'historique de HEAD ne le contient plus -> faux « fabrique ».
                # Un `content_*_sha` enregistre egal au content hash calcule a
                # HEAD prouve que l'attestation correspond a un contenu
                # reellement porte par main (modulo normalisations sanctionnees
                # -- `_content_sha` exclut `nb["metadata"]`, papermill compris).
                # Ce n'est PAS une fabrication : on signale (orpheline), on ne
                # faille pas. Le vrai defaut (fabrication/typo/cross-file) n'a
                # AUCUN content_sha concordant -> rougit toujours.
                if _content_matches_head(repo_root, latest, sha_key, relf):
                    orphaned.append(label)
                    continue
                nom = str(entry.get("name", "?"))
                squash = _squash_qui_a_depasse(repo_root, nom, latest, sha_key, relf)
                if squash:
                    depassees.append(f"{nom}.{sha_key} = {sha[:12]} (depasse par "
                                     f"{squash[:12]}) : " + REBASELINE_TEMPLATE % nom)
                else:
                    fabricated.append(label)
            elif verdict == "crossfile":
                crossfile.append(label)
            elif verdict == "renamed":
                renamed.append(label)
    assert not fabricated, (
        f"sha(s) du dernier audit jamais apparu(s) comme blob : {fabricated}"
    )
    assert not crossfile, (
        f"sha(s) du dernier audit emprunte(s) a un autre carnet enregistre : {crossfile}"
    )
    # ``renamed`` est legitime (carnet renomme) -> on ne faille pas, mais on le
    # rend visible (warning pytest) pour prevenir qu'un faux rename masque un
    # futur cross-file. Vide sur le registre courant.
    if renamed:
        import warnings
        warnings.warn(
            "sha attestes sous un ancien path (carnet renomme ?) : " + "; ".join(renamed)
        )
    # ``orphaned`` est legitime (squash-merge a contenu preserve) -> warning,
    # pas de FAIL : le `--update` de la prochaine PR re-rebaseline le blob. Ne
    # pas le remonter en ''fabricated'' : ce serait rougir `main` pour une
    # attestation veridique.
    if orphaned:
        import warnings
        warnings.warn(
            "blob(s) orphelins par squash mais contenu atteste identique a HEAD "
            "(un --update re-baseline le git blob SHA) : " + "; ".join(orphaned)
        )
    if depassees:
        import warnings
        warnings.warn(
            "attestation(s) depassee(s) par une fusion concurrente, parite a "
            "relire puis re-attester : " + "; ".join(depassees)
        )


# --- #31988 : apres une frappe d'identifiants, `main` reste vert -----------------
#
# La frappe (`metadata.coursia.id`, #31836) re-hashe les jumeaux sur `main` sans
# toucher une cellule. Une PR qui attestait le blob d'avant est fusionnee en
# squash : son attestation cite un blob que l'historique de `main` ne contient
# plus. Ce qui suit rejoue cet etat sur un depot synthetique et appelle le VRAI
# test -- pas une copie de sa logique : il doit reconciler (avertissement), et
# rester rouge sur la forme legacy, que rien ne reconcilie.

#: Chemins du depot synthetique : une paire, deux jumeaux.
_SQ_REGISTRY = "scripts/notebook_tools/twin_pairs.d"
_SQ_PY = "MyIA.AI.Notebooks/X/Pair-X-Python.ipynb"
_SQ_CS = "MyIA.AI.Notebooks/X/Pair-X-CSharp.ipynb"


def _carnet_json(cellules: list[str], identifiant: str | None = None) -> str:
    """Un carnet JSON : ses cellules, puis sa `metadata` de niveau carnet."""
    metadata: dict = {"coursia": {"id": identifiant}} if identifiant else {}
    return json.dumps(
        {"cells": [{"cell_type": "markdown", "source": [texte]}
                   for texte in cellules],
         "nbformat": 4, "nbformat_minor": 5, "metadata": metadata},
        indent=1, ensure_ascii=False,
    ) + "\n"


def _depot_apres_squash_meta_only(tmp_path: Path, avec_contenu: bool = True) -> tuple[Path, Path]:
    """Depot qui modele `main` APRES le squash d'une PR frappee par #31988.

    Trois commits sur `main`, AUCUN commit de branche (un squash n'en garde
    pas) : la base ; la frappe d'identifiants ; le squash de la PR, qui porte
    le jumeau C# enrichi par la branche et l'attestation de la branche. Cette
    attestation cite le blob que la branche avait sous la main, d'AVANT la
    frappe : objet ecrit dans le depot, joignable d'aucun commit -- c'est
    l'orphelin. Son contenu est pourtant celui de HEAD. `avec_contenu=False`
    omet les empreintes de contenu : la forme legacy, que rien ne reconcilie.
    Rend (racine du depot, repertoire du registre).
    """
    import subprocess

    repo = tmp_path / "apres-squash"
    repo.mkdir()

    def _git(*args: str) -> str:
        return subprocess.run(
            ["git", "-C", str(repo), *args], capture_output=True, text=True,
            encoding="utf-8", errors="replace", check=True,
        ).stdout.strip()

    def _ecrire(path: str, texte: str) -> None:
        cible = repo / path
        cible.parent.mkdir(parents=True, exist_ok=True)
        # `newline` force les LF : le sha d'un blob ne depend pas de la machine.
        with open(cible, "w", encoding="utf-8", newline="\n") as flux:
            flux.write(texte)

    def _commit(message: str) -> None:
        _git("add", "-A")
        _git("commit", "-q", "-m", message)

    _git("init", "-q", "-b", "main")
    _git("config", "user.name", "Test")
    _git("config", "user.email", "test@example.invalid")
    _git("config", "core.autocrlf", "false")
    _ecrire(_SQ_PY, _carnet_json(["# Titre", "Cellule python"]))
    _ecrire(_SQ_CS, _carnet_json(["# Titre", "Cellule csharp"]))
    _ecrire(f"{_SQ_REGISTRY}/_schema.yaml", "# schema du registre\n")
    _ecrire(f"{_SQ_REGISTRY}/pair-x.yaml",
            "name: \"Pair X\"\nfamily: Test\n"
            f"python: {_SQ_PY}\ncsharp: {_SQ_CS}\nparity_level: native-both\n")
    _commit("base")

    # Ce que la branche avait sous la main quand elle a atteste : son jumeau C#
    # y porte une cellule de plus. Les empreintes viennent du canon de
    # l'organe de parite (`_content_sha`), pas d'une imitation.
    _git("checkout", "-q", "-b", "branche")
    _ecrire(_SQ_CS, _carnet_json(["# Titre", "Cellule csharp", "Cellule ajoutee"]))
    _commit("la branche enrichit son jumeau C#")
    shas_branche = {cote: _git("rev-parse", f"branche:{path}")
                    for cote, path in (("python", _SQ_PY), ("csharp", _SQ_CS))}
    empreintes_branche = {cote: _content_sha(repo, path, "branche")
                          for cote, path in (("python", _SQ_PY), ("csharp", _SQ_CS))}
    _git("checkout", "-q", "main")

    # `main` frappe les identifiants, puis squashe la PR.
    _ecrire(_SQ_PY, _carnet_json(["# Titre", "Cellule python"], "nb-pair-x-python"))
    _ecrire(_SQ_CS, _carnet_json(["# Titre", "Cellule csharp"], "nb-pair-x-csharp"))
    _commit("frappe d'identifiants sur main")
    _ecrire(_SQ_CS, _carnet_json(
        ["# Titre", "Cellule csharp", "Cellule ajoutee"], "nb-pair-x-csharp"))
    attestation = ["date: '2026-12-12'", "by: lane",
                   f"python_sha: {shas_branche['python']}",
                   f"csharp_sha: {shas_branche['csharp']}"]
    if avec_contenu:
        attestation += [
            f"content_python_sha: {empreintes_branche['python']}",
            f"content_csharp_sha: {empreintes_branche['csharp']}",
        ]
    _ecrire(f"{_SQ_REGISTRY}/pair-x/0001-2026-12-12-lane.yaml",
            "\n".join(attestation) + "\n")
    _commit("squash de la PR")
    # Un squash ne garde AUCUN commit de branche : les blobs attestes restent
    # des objets du depot, joignables d'aucun commit -- c'est l'orphelin.
    _git("branch", "-q", "-D", "branche")
    return repo, repo / _SQ_REGISTRY


def test_apres_un_squash_meta_only_l_attestation_est_orpheline_pas_fabriquee(
    tmp_path, monkeypatch
):
    """Critere de sortie de #31988 : apres une frappe d'identifiants, `main`
    reste vert. Le sha atteste n'est dans l'historique d'aucun commit, mais
    l'empreinte de contenu attestee est celle de HEAD : le VRAI test previent,
    il ne tombe pas en echec."""
    repo, registre = _depot_apres_squash_meta_only(tmp_path)
    # La forme du cas, mesuree et non supposee : le blob C# atteste existe,
    # mais l'historique de `main` ne l'a jamais porte.
    dernier = _latest_audit(load_registry(registre)[0])
    orphelin = dernier["csharp_sha"]
    path_blobs, _ = _build_blob_history(repo)
    assert orphelin not in path_blobs.get(_SQ_CS, set())
    assert _content_sha(repo, _SQ_CS) == dernier["content_csharp_sha"]

    monkeypatch.setattr(sys.modules[__name__], "_repo_root", lambda: repo)
    monkeypatch.setattr(
        sys.modules[__name__], "_entries", lambda: load_registry(registre)
    )
    with pytest.warns(UserWarning, match="orphelins par squash") as releve:
        test_audit_shas_exist_in_file_history()
    (message,) = [str(w.message) for w in releve if "orphelins" in str(w.message)]
    assert "csharp_sha" in message, message
    assert "python_sha" not in message, message


def test_apres_un_squash_sans_empreinte_l_attestation_reste_fabriquee(
    tmp_path, monkeypatch
):
    """Temoin negatif du critere : sans empreinte de contenu, rien ne prouve
    que l'attestation decrit ce que `main` porte. Le test reste rouge, exactement
    comme avant #31988."""
    repo, registre = _depot_apres_squash_meta_only(tmp_path, avec_contenu=False)
    monkeypatch.setattr(sys.modules[__name__], "_repo_root", lambda: repo)
    monkeypatch.setattr(
        sys.modules[__name__], "_entries", lambda: load_registry(registre)
    )
    with pytest.raises(AssertionError, match="jamais apparu.*csharp_sha"):
        test_audit_shas_exist_in_file_history()


# --- #33360 : une fusion concurrente depasse l'attestation, `main` reste vert ----
#
# Meme principe que ci-dessus : un depot synthetique, le VRAI test. Un cas doit
# prevenir ; cinq cas voisins, qui ont la meme forme (un sha que l'historique de
# la base ne contient pas), doivent rester rouges.

def _depot_fusion_concurrente(tmp_path: Path, atteste: str = "branche",
                              etat: str = "fusionnee", autres: int = 1,
                              reecrit: str | None = None) -> tuple[Path, Path]:
    """Depot ou deux PR modifient le jumeau Python, la seconde l'attestant.

    ``atteste`` choisit le sha cite : le blob de la tete de la branche, celui de
    son commit ``intermediaire``, ou un sha ``fabrique``. ``etat`` dit ou en est
    la PR : ``fusionnee`` dans `main` ; ``ouverte``, HEAD etant son commit de
    fusion comme ``refs/pull/N/merge`` en CI ; ``essai``, HEAD etant son squash
    joue d'avance sur `main`, qui ne le porte pas encore. ``autres`` compte les PR
    passees entre-temps sur le meme carnet : l'ancetre commun recule d'autant.
    ``reecrit`` nomme le sha qu'un commit pose apres coup dans l'attestation.
    Rend (racine du depot, repertoire du registre).
    """
    import subprocess

    repo = tmp_path / "fusion-concurrente"
    repo.mkdir()

    def _git(*args: str) -> str:
        return subprocess.run(
            ["git", "-C", str(repo), *args], capture_output=True, text=True,
            encoding="utf-8", errors="replace", check=True,
        ).stdout.strip()

    def _commit(message: str, fichiers: dict[str, str]) -> None:
        for path, texte in fichiers.items():
            cible = repo / path
            cible.parent.mkdir(parents=True, exist_ok=True)
            cible.write_bytes(texte.encode("utf-8"))
        _git("add", "-A")
        _git("commit", "-q", "-m", message)

    cellules = ["# Titre", "Lien", "Corps", "Interpretation", "Conclusion"]
    _git("init", "-q", "-b", "main")
    for cle, valeur in (("user.name", "Test"), ("user.email", "test@example.invalid"),
                        ("core.autocrlf", "false")):
        _git("config", cle, valeur)
    _commit("base", {
        _SQ_PY: _carnet_json(cellules),
        _SQ_CS: _carnet_json(["# Titre", "Cellule csharp"]),
        f"{_SQ_REGISTRY}/_schema.yaml": "# schema du registre\n",
        f"{_SQ_REGISTRY}/pair-x.yaml":
            "name: \"Pair X\"\nfamily: Test\n"
            f"python: {_SQ_PY}\ncsharp: {_SQ_CS}\nparity_level: native-both\n",
    })

    # La branche touche la fin du carnet en deux commits, puis atteste.
    _git("checkout", "-q", "-b", "branche")
    _commit("premier jet", {_SQ_PY: _carnet_json(cellules[:4] + ["Premier jet"])})
    shas = {"fabrique": "a1" * 20,
            "intermediaire": _git("rev-parse", f"HEAD:{_SQ_PY}")}
    _commit("version finale", {_SQ_PY: _carnet_json(cellules[:4] + ["Version finale"])})
    shas["branche"] = _git("rev-parse", f"HEAD:{_SQ_PY}")
    audit = f"{_SQ_REGISTRY}/pair-x/0001-2026-12-21-lane.yaml"
    attestation = (
        "date: '2026-12-21'\nby: lane\n"
        f"python_sha: {shas[atteste]}\n"
        f"csharp_sha: {_git('rev-parse', 'HEAD:' + _SQ_CS)}\n"
        f"content_python_sha: {_content_sha(repo, _SQ_PY, 'HEAD')}\n"
        f"content_csharp_sha: {_content_sha(repo, _SQ_CS, 'HEAD')}\n"
    )
    _commit("attestation", {audit: attestation})

    # Entre-temps `main` a recu l'autre PR, qui touche le debut du meme carnet.
    _git("checkout", "-q", "main")
    for n in range(autres):
        _commit(f"autre PR {n}", {
            _SQ_PY: _carnet_json(["# Titre", f"Lien Rust {n}"] + cellules[2:])})
    if etat != "fusionnee":
        _git("checkout", "-q", "-b", "a-part")
    if etat == "ouverte":
        _git("merge", "-q", "--no-ff", "-m", "commit de fusion de la PR", "branche")
    else:
        _git("merge", "-q", "--squash", "branche")
        _git("commit", "-q", "-m", "squash de la PR")
    if reecrit:
        _commit("attestation reecrite sur place",
                {audit: attestation.replace(shas[atteste], shas[reecrit])})
    _git("branch", "-q", "-D", "branche")
    return repo, repo / _SQ_REGISTRY


def _brancher_sur(monkeypatch, repo: Path, registre: Path) -> None:
    """Le vrai test lit le depot synthetique au lieu du depot reel."""
    monkeypatch.setattr(sys.modules[__name__], "_repo_root", lambda: repo)
    monkeypatch.setattr(
        sys.modules[__name__], "_entries", lambda: load_registry(registre)
    )


@pytest.mark.parametrize("autres", [1, 2], ids=["une-autre-pr", "deux-autres-pr"])
def test_une_attestation_depassee_par_une_fusion_concurrente_previent(
    tmp_path, monkeypatch, autres
):
    """`main` porte un blob que personne n'a atteste, et l'attestation cite le
    blob exact de sa branche : avertissement qui nomme la paire, le commit et le
    geste, pas un rouge sur toutes les PR. Avec deux autres PR passees entre-temps,
    l'ancetre commun est le DEUXIEME blob anterieur, pas le premier."""
    repo, registre = _depot_fusion_concurrente(tmp_path, autres=autres)
    # Le cas est bien celui-la : sha absent de l'historique, contenu different.
    dernier = _latest_audit(load_registry(registre)[0])
    path_blobs, blob_paths = _build_blob_history(repo)
    assert dernier["python_sha"] not in blob_paths
    assert dernier["csharp_sha"] in path_blobs[_SQ_CS]
    assert not _content_matches_head(repo, dernier, "python_sha", _SQ_PY)

    _brancher_sur(monkeypatch, repo, registre)
    with pytest.warns(UserWarning, match="fusion concurrente") as releve:
        test_audit_shas_exist_in_file_history()
    (message,) = [str(w.message) for w in releve if "concurrente" in str(w.message)]
    assert f"Pair X.python_sha = {dernier['python_sha'][:12]}" in message, message
    assert REBASELINE_TEMPLATE % "Pair X" in message, message
    assert "csharp_sha" not in message, message


@pytest.mark.parametrize("cas", [
    {"atteste": "fabrique"},
    {"atteste": "intermediaire"},
    {"etat": "ouverte"},
    {"etat": "essai"},
    {"atteste": "intermediaire", "reecrit": "branche"},
], ids=["sha-fabrique", "commit-intermediaire-de-branche", "pr-ouverte",
        "squash-d-essai", "sha-pose-apres-coup"])
def test_les_voisins_de_l_attestation_depassee_restent_rouges(
    tmp_path, monkeypatch, cas
):
    """Temoins negatifs : un sha invente, un sha de commit intermediaire (perdu
    au squash), une attestation deja depassee dans la PR qui l'apporte, vue par
    la CI ou par un squash d'essai avant la fusion, et un sha de branche ecrit
    apres coup : sur `main`, on n'atteste plus que le carnet de `main`."""
    repo, registre = _depot_fusion_concurrente(tmp_path, **cas)
    _brancher_sur(monkeypatch, repo, registre)
    with pytest.raises(AssertionError, match="jamais apparu.*python_sha"):
        test_audit_shas_exist_in_file_history()


def test_classify_attested_sha_ok_fabricated_crossfile_renamed():
    """Unitarise la classification 3-branches (pas de git, dicts factices).

    Couvre les 4 verdicts de ``_classify_attested_sha`` : ``ok`` (sha sous le
    path declare), ``fabricated`` (sha absent de tout path), ``crossfile`` (sha
    sous le path d'un autre carnet enregistre), ``renamed`` (sha sous un ancien
    path non declare). Garantit que le durcissement rename-aware (residuel ai-01
    #9471) ne regresse pas la detection de fabrication ni de cross-file.
    """
    declared = {"A/X.ipynb", "B/Y.ipynb"}
    path_blobs = {
        "A/X.ipynb": {"shaX_ok"},
        "B/Y.ipynb": {"shaY_ok"},
        "A/X_old.ipynb": {"shaX_renamed"},  # ancien path (renomme), non declare
    }
    blob_paths = {
        "shaX_ok": {"A/X.ipynb"},
        "shaY_ok": {"B/Y.ipynb"},
        "shaX_renamed": {"A/X_old.ipynb"},
        "sha_crossfile": {"B/Y.ipynb"},  # blob d'un autre carnet declare
    }
    v, _ = _classify_attested_sha("shaX_ok", "A/X.ipynb", path_blobs, blob_paths, declared)
    assert v == "ok"
    v, d = _classify_attested_sha("e" * 39 + "f", "A/X.ipynb", path_blobs, blob_paths, declared)
    assert v == "fabricated"
    assert "jamais blob" in d
    v, d = _classify_attested_sha("sha_crossfile", "A/X.ipynb", path_blobs, blob_paths, declared)
    assert v == "crossfile"
    assert "B/Y.ipynb" in d
    v, d = _classify_attested_sha("shaX_renamed", "A/X.ipynb", path_blobs, blob_paths, declared)
    assert v == "renamed"
    assert "X_old" in d


# --- tests _build_blob_history walk en echec (#15387) ------------------------
#
# En CI (checkout blobless, scripts-tests.yml), le walk `git log -m --raw`
# peut terminer en erreur avec un stdout PARTIEL. L'ancien code parsait ce
# stdout comme un historique complet -> les blobs hors de la portion
# parcourue classifiaient « fabricated » a tort (6 faux rouges ML-8/SW-8/
# Z3-Python-06 sur des attestations legitimes, runs 2026-09-09). Un walk en
# echec doit avorter avec un verdict d'infrastructure distinct, apres 1
# retry -- jamais se deguiser en verdict de fond.


def _fake_raw_line(old: str, new: str, path: str) -> str:
    return f":100644 100644 {old} {new} M\t{path}"


def test_walk_en_echec_avorte_avec_verdict_infrastructure(monkeypatch):
    """git log exit != 0 deux fois -> RuntimeError HISTORY_WALK_INCOMPLETE,
    pas un « fabricated » sur stdout partiel."""
    import subprocess

    calls = []

    def fake_run(cmd, **kw):
        calls.append(cmd)
        return subprocess.CompletedProcess(
            cmd, 128,
            stdout=_fake_raw_line("f" * 40, "e" * 40, "A/X.ipynb") + "\n",
            stderr="fatal: promisor fetch failure",
        )

    monkeypatch.setattr(subprocess, "run", fake_run)
    with pytest.raises(RuntimeError, match="HISTORY_WALK_INCOMPLETE"):
        _build_blob_history(Path("."))
    log_calls = [c for c in calls if c[:2] == ["git", "log"]]
    assert len(log_calls) == 2, "1 essai + 1 retry avant l'abort"


@pytest.mark.parametrize(
    "stderr_git",
    [
        # Les deux moities de la signature mesuree sur #15492 (run 34542167016).
        "error: Could not read 0102d652b3e7e328f7e9d710e99e0098745bc4cd",
        "fatal: Failed to traverse parents of commit bb02b3d1cf2e09a4e438260601e38b8e105f50f3",
    ],
)
def test_graphe_incomplet_rend_un_skip_pas_un_echec_de_fond(monkeypatch, stderr_git):
    """git NOMME le graphe troue -> SKIP (verdict d'infrastructure #15387).

    Un `RuntimeError` ici est indiscernable d'un verdict de fond dans le
    rollup : c'est ce qui bloquait #15492/#15513/#15517/#15523 sur une panne
    de runner. Le retry reste du, le skip ne vient qu'apres.
    """
    import subprocess

    calls = []

    def fake_run(cmd, **kw):
        calls.append(cmd)
        return subprocess.CompletedProcess(
            cmd, 128,
            stdout=_fake_raw_line("f" * 40, "e" * 40, "A/X.ipynb") + "\n",
            stderr=stderr_git,
        )

    monkeypatch.setattr(subprocess, "run", fake_run)
    with pytest.raises(pytest.skip.Exception, match="HISTORY_WALK_INCOMPLETE"):
        _build_blob_history(Path("."))
    assert len([c for c in calls if c[:2] == ["git", "log"]]) == 2, (
        "1 essai + 1 retry avant le verdict d'infrastructure"
    )


def test_signature_inconnue_leve_toujours(monkeypatch):
    """Le skip est ETROIT : une sortie non nulle non nommee reste un echec.

    Contre-controle du test ci-dessus -- sans lui, elargir accidentellement
    ``_GRAPH_INCOMPLETE_SIGNATURES`` transformerait le garde en no-op muet.
    """
    import subprocess

    def fake_run(cmd, **kw):
        return subprocess.CompletedProcess(
            cmd, 1, stdout="", stderr="fatal: not a git repository",
        )

    monkeypatch.setattr(subprocess, "run", fake_run)
    with pytest.raises(RuntimeError, match="HISTORY_WALK_INCOMPLETE"):
        _build_blob_history(Path("."))


def test_walk_transitoire_retraye_puis_parse(monkeypatch):
    """1er essai exit != 0 (stdout partiel avec un VRAI blob), retry OK :
    c'est le stdout du RETRY qui est parse -- l'historique partiel du 1er
    essai ne doit jamais alimenter path_blobs/blob_paths."""
    import subprocess

    real_line = _fake_raw_line("a" * 40, "b" * 40, "P/Y.ipynb")
    state = {"n": 0}

    def fake_run(cmd, **kw):
        if cmd[:2] == ["git", "log"]:
            state["n"] += 1
            if state["n"] == 1:
                return subprocess.CompletedProcess(
                    cmd, 1, stdout=_fake_raw_line("c" * 40, "d" * 40, "A/X.ipynb"),
                    stderr="fatal: transient",
                )
            return subprocess.CompletedProcess(cmd, 0, stdout=real_line + "\n", stderr="")
        if cmd[:2] == ["git", "rev-parse"]:
            return subprocess.CompletedProcess(cmd, 0, stdout="deadbeef\n", stderr="")
        if cmd[:2] == ["git", "merge-base"]:
            return subprocess.CompletedProcess(cmd, 0, stdout="deadbeef\n", stderr="")
        return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

    monkeypatch.setattr(subprocess, "run", fake_run)
    path_blobs, blob_paths = _build_blob_history(Path("."))
    assert "P/Y.ipynb" in path_blobs
    assert ("b" * 40) in blob_paths
    assert "A/X.ipynb" not in path_blobs, (
        "la portion parcourue du walk echoue ne doit pas etre indexee"
    )


def test_le_walk_part_de_la_base_et_l_arbre_de_head_s_y_ajoute(monkeypatch):
    """#21828 : le walk vise la BASE, et l'arbre de HEAD complete l'historique.

    Trois garanties dans un seul test unitarise (pas de git reel) :

    - le ``git log`` est parametré sur la **base** resolue, pas sur ``HEAD``
      (un blob intermediaire de branche ne doit pas entrer dans l'historique) ;
    - le ``git ls-tree`` de HEAD **ajoute** les blobs de la tete (ceux qui
      survivront au squash) ;
    - une base introuvable retombe sur ``HEAD`` (comportement historique),
      jamais sur une base inventee.
    """
    import subprocess

    seen = {"log": [], "ls_tree": 0}

    def fake_run(cmd, **kw):
        if cmd[:2] == ["git", "rev-parse"]:
            return subprocess.CompletedProcess(cmd, 0, stdout="deadbeef\n", stderr="")
        if cmd[:2] == ["git", "merge-base"]:
            return subprocess.CompletedProcess(cmd, 0, stdout="base123\n", stderr="")
        if cmd[:2] == ["git", "log"]:
            seen["log"].append(cmd)
            return subprocess.CompletedProcess(
                cmd, 0,
                stdout=_fake_raw_line("a" * 40, "b" * 40, "P/Y.ipynb") + "\n",
                stderr="",
            )
        if cmd[:1] == ["git"] and "ls-tree" in cmd:
            seen["ls_tree"] += 1
            return subprocess.CompletedProcess(
                cmd, 0,
                stdout="100644 blob " + "c" * 40 + "\tP/Y.ipynb\0",
                stderr="",
            )
        return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

    monkeypatch.setattr(subprocess, "run", fake_run)
    path_blobs, blob_paths = _build_blob_history(Path("."))
    assert seen["log"], "le walk doit avoir ete execute"
    assert seen["log"][0][2] == "base123", (
        "le walk doit partir de la base, pas de HEAD : "
        f"{seen['log'][0][2]!r}"
    )
    assert seen["ls_tree"] == 1, "l'arbre de HEAD doit etre lu une fois"
    assert ("c" * 40) in blob_paths, "le blob de HEAD doit etre indexe"
    assert ("c" * 40) in path_blobs["P/Y.ipynb"]


# --- tests verify_recorded_sha (#9399 volet b) ------------------------------
#
# Le mode CI --verify-recorded-sha detecte un SHA enregistre dans le YAML qui
# ne correspond pas au SHA reel du carnet a HEAD. Cible l'acceptance verbatim
# « la CI calcule python_sha/csharp_sha/content_*_sha et echoue si le YAML
# committé diverge ». On unitarise les 4 branches (OK/PY-NOPE/CS-NOPE/BOTH-NOPE)
# en mockant _git_blob_sha et _content_sha pour controler les valeurs
# calculees, sans dependre de l'etat du repo.


def test_verify_recorded_sha_ok_when_recorded_matches_calculated(tmp_path, monkeypatch):
    """Recorded == calculated -> OK, pas de mismatch."""
    fake_pair = {
        "name": "Test-OK",
        "family": "Test",
        "python": "X.ipynb",
        "csharp": "Y.ipynb",
        "parity_level": "surface",
        "last_audit": {
            "date": "2026-08-05",
            "by": "test",
            "python_sha": "a" * 40,
            "csharp_sha": "b" * 40,
            "content_python_sha": "c" * 64,
            "content_csharp_sha": "d" * 64,
        },
    }
    # Mock les helpers de hash pour retourner des valeurs connues.
    import check_twin_parity as ct
    monkeypatch.setattr(ct, "_git_blob_sha", lambda *a, **kw: "a" * 40 if kw.get("git_ref") is None or "Y" not in str(a[1] if len(a) > 1 else "") else "b" * 40)
    # Mock plus precis : return different sha based on path.
    def _hash_blob(repo_root, path, git_ref="HEAD"):
        return "a" * 40 if path == "X.ipynb" else "b" * 40
    def _hash_content(repo_root, path, git_ref="HEAD"):
        return "c" * 64 if path == "X.ipynb" else "d" * 64
    monkeypatch.setattr(ct, "_git_blob_sha", _hash_blob)
    monkeypatch.setattr(ct, "_content_sha", _hash_content)

    r = verify_recorded_sha(tmp_path, fake_pair)
    assert r["status"] == "OK"
    assert r["mismatches"] == []
    assert r["name"] == "Test-OK"


def test_verify_recorded_sha_mismatch_on_python_sha(tmp_path, monkeypatch):
    """Recorded python_sha diverge du SHA reel -> MISMATCH sur python_sha."""
    fake_pair = {
        "name": "Test-Mismatch-Py",
        "family": "Test",
        "python": "X.ipynb",
        "csharp": "Y.ipynb",
        "parity_level": "surface",
        "last_audit": {
            "date": "2026-08-05",
            "by": "test",
            "python_sha": "0" * 40,  # recorded = zeros
            "csharp_sha": "b" * 40,
        },
    }
    import check_twin_parity as ct
    monkeypatch.setattr(ct, "_git_blob_sha", lambda rr, p, git_ref="HEAD": "a" * 40 if p == "X.ipynb" else "b" * 40)
    monkeypatch.setattr(ct, "_content_sha", lambda rr, p, git_ref="HEAD": None)  # not used

    r = verify_recorded_sha(tmp_path, fake_pair)
    assert r["status"] == "MISMATCH"
    assert len(r["mismatches"]) == 1
    assert "python_sha" in r["mismatches"][0]
    assert ("0" * 12) in r["mismatches"][0]
    assert ("a" * 12) in r["mismatches"][0]


@pytest.mark.parametrize("cote", ["python", "csharp"])
@pytest.mark.parametrize("etat", ["retire", "illisible"])
def test_verify_recorded_sha_empreinte_courante_indisponible(tmp_path, monkeypatch, cote, etat):
    """Carnet retire de git, ou present mais illisible -> MISMATCH qui dit sa raison.

    Occurrences soeurs du defaut releve par la review ai-01 du 2026-11-25 sur la
    PR #28276 (cote rust) : les quatre diagnostics py/cs de `verify_recorded_sha`
    formataient l'empreinte courante sans accepter None. Un carnet retire
    levait TypeError -- et le mode entier, qui evalue toutes les paires d'une
    liste en comprehension, tombait au lieu de rendre le mismatch.
    """
    chemin = "X.ipynb" if cote == "python" else "Y.ipynb"
    fake_pair = {
        "name": "Test-Indisponible",
        "family": "Test",
        "python": "X.ipynb",
        "csharp": "Y.ipynb",
        "parity_level": "surface",
        "last_audit": {
            "date": "2026-11-25",
            "by": "test",
            "python_sha": "a" * 40,
            "csharp_sha": "b" * 40,
            "content_python_sha": "c" * 64,
            "content_csharp_sha": "d" * 64,
        },
    }
    import check_twin_parity as ct
    blob = {"X.ipynb": "a" * 40, "Y.ipynb": "b" * 40}
    contenu = {"X.ipynb": "c" * 64, "Y.ipynb": "d" * 64}
    if etat == "retire":
        blob[chemin] = None
    contenu[chemin] = None
    monkeypatch.setattr(ct, "_git_blob_sha", lambda rr, p, git_ref="HEAD": blob[p])
    monkeypatch.setattr(ct, "_content_sha", lambda rr, p, git_ref="HEAD": contenu[p])

    r = verify_recorded_sha(tmp_path, fake_pair)
    assert r["status"] == "MISMATCH", r["mismatches"]
    lignes = {m.split(":", 1)[0]: m for m in r["mismatches"]}
    # Seul le cote touche est mis en cause. Un carnet retire laisse DEUX
    # empreintes indisponibles (blob et contenu) ; un carnet illisible une
    # seule (le blob est present et inchange, seul le contenu manque).
    attendus = ({f"{cote}_sha", f"content_{cote}_sha"} if etat == "retire"
                else {f"content_{cote}_sha"})
    assert set(lignes) == attendus, r["mismatches"]
    if etat == "retire":
        assert "absent de git" in lignes[f"{cote}_sha"], lignes
    attendu = "absent de git" if etat == "retire" else "illisible"
    assert attendu in lignes[f"content_{cote}_sha"], lignes
    assert "indisponible" in lignes[f"content_{cote}_sha"], lignes


def test_verify_recorded_sha_mismatch_on_both_sides(tmp_path, monkeypatch):
    """Recorded python_sha ET csharp_sha divergent -> MISMATCH sur les 2."""
    fake_pair = {
        "name": "Test-Mismatch-Both",
        "family": "Test",
        "python": "X.ipynb",
        "csharp": "Y.ipynb",
        "parity_level": "surface",
        "last_audit": {
            "date": "2026-08-05",
            "by": "test",
            "python_sha": "0" * 40,
            "csharp_sha": "0" * 40,
        },
    }
    import check_twin_parity as ct
    monkeypatch.setattr(ct, "_git_blob_sha", lambda rr, p, git_ref="HEAD": "a" * 40 if p == "X.ipynb" else "b" * 40)
    monkeypatch.setattr(ct, "_content_sha", lambda rr, p, git_ref="HEAD": None)

    r = verify_recorded_sha(tmp_path, fake_pair)
    assert r["status"] == "MISMATCH"
    assert len(r["mismatches"]) == 2
    assert any("python_sha" in m for m in r["mismatches"])
    assert any("csharp_sha" in m for m in r["mismatches"])


def test_verify_recorded_sha_no_audit_record(tmp_path):
    """Pas de last_audit ni audits -> NO_AUDIT, pas de MISMATCH."""
    fake_pair = {
        "name": "Test-NoAudit",
        "family": "Test",
        "python": "X.ipynb",
        "csharp": "Y.ipynb",
        "parity_level": "surface",
        # pas de last_audit, pas de audits
    }
    r = verify_recorded_sha(tmp_path, fake_pair)
    assert r["status"] == "NO_AUDIT"
    assert r["mismatches"] == []


def test_verify_recorded_sha_legacy_vs_append_only_equivalent(tmp_path, monkeypatch):
    """Memes SHA dans `last_audit` (legacy) et `audits[-1]` (append-only) -> OK dans les 2 formes."""
    sha_py = "a" * 40
    sha_cs = "b" * 40
    base = {
        "name": "Test-Equiv",
        "family": "Test",
        "python": "X.ipynb",
        "csharp": "Y.ipynb",
        "parity_level": "surface",
    }
    import check_twin_parity as ct
    monkeypatch.setattr(ct, "_git_blob_sha", lambda rr, p, git_ref="HEAD": sha_py if p == "X.ipynb" else sha_cs)
    monkeypatch.setattr(ct, "_content_sha", lambda rr, p, git_ref="HEAD": None)

    legacy = dict(base, last_audit={"date": "2026-08-05", "by": "test", "python_sha": sha_py, "csharp_sha": sha_cs})
    append_only = dict(base, audits=[{"date": "2026-08-05", "by": "test", "python_sha": sha_py, "csharp_sha": sha_cs}])

    r_legacy = verify_recorded_sha(tmp_path, legacy)
    r_append = verify_recorded_sha(tmp_path, append_only)
    assert r_legacy["status"] == "OK"
    assert r_append["status"] == "OK"


def test_verify_recorded_sha_skips_none_content_sha(tmp_path, monkeypatch):
    """Recorded content_*_sha = None (migration post-volet-(c) pas faite) -> SKIP, pas MISMATCH."""
    fake_pair = {
        "name": "Test-NoContentSha",
        "family": "Test",
        "python": "X.ipynb",
        "csharp": "Y.ipynb",
        "parity_level": "surface",
        "last_audit": {
            "date": "2026-08-05",
            "by": "test",
            "python_sha": "a" * 40,
            "csharp_sha": "b" * 40,
            # content_*_sha absents -> devraient etre ignores (migration progressive)
        },
    }
    import check_twin_parity as ct
    monkeypatch.setattr(ct, "_git_blob_sha", lambda rr, p, git_ref="HEAD": "a" * 40 if p == "X.ipynb" else "b" * 40)
    # _content_sha retourne une valeur meme si recorded=None : c'est OK, on
    # ne signale pas de mismatch tant que recorded est None.
    monkeypatch.setattr(ct, "_content_sha", lambda rr, p, git_ref="HEAD": "c" * 64 if p == "X.ipynb" else "d" * 64)

    r = verify_recorded_sha(tmp_path, fake_pair)
    assert r["status"] == "OK", f"unexpected mismatches: {r['mismatches']}"


# --- tests update_pair no-op detection (#9399 critere 2) ---------------------
#
# Critere 2 du design-gate #9399 : « Le rebaseline manuel --update devient
# facultatif (ou refuse d'ecrire un SHA que la CI recalculera) ». La CI derive
# elle-meme les SHAs depuis le volet b (#9481) ; un rebaseline manuel qui
# n'apporte aucune information nouvelle (SHAs de comparaison identiques au
# `_latest_audit`) est un « faux audit » au sens du design-gate -- dater une
# attestation identique.
#
# On unitarise `update_pair` (retourne (audit, cur_py, is_noop)) et la
# discrimination no-op vs reel, en mockant _git_blob_sha et _content_sha pour
# controler les valeurs calculees sans dependre de l'etat du repo.


def test_update_pair_no_op_when_content_sha_matches(tmp_path, monkeypatch):
    """Recorded content_python_sha == calculated content_python_sha
    (et idem csharp) -> is_noop True, faux audit evite."""
    sha_py = "a" * 40
    sha_cs = "b" * 40
    cpy = "c" * 64
    ccs = "d" * 64
    fake_pair = {
        "name": "Test-NoOp-Content",
        "family": "Test",
        "python": "X.ipynb",
        "csharp": "Y.ipynb",
        "parity_level": "surface",
        "audits": [{
            "date": "2026-08-01",
            "by": "previous-auditor",
            "python_sha": sha_py,
            "csharp_sha": sha_cs,
            "content_python_sha": cpy,
            "content_csharp_sha": ccs,
        }],
    }
    import check_twin_parity as ct
    monkeypatch.setattr(ct, "_git_blob_sha", lambda rr, p, git_ref="HEAD": sha_py if p == "X.ipynb" else sha_cs)
    monkeypatch.setattr(ct, "_content_sha", lambda rr, p, git_ref="HEAD": cpy if p == "X.ipynb" else ccs)
    # Discrimination reachability (#11919) : recorded == courant (meme SHA),
    # donc trivialement accessible depuis HEAD. Pas un orphelin.
    monkeypatch.setattr(ct, "_blob_ancestor_in", lambda rr, blob_sha, ref="HEAD", rel_path=None: True)

    audit, cur_py, is_noop = update_pair(tmp_path, fake_pair)
    assert cur_py == sha_py, "cur_py should match the recorded git blob SHA"
    assert is_noop is True, "content_sha equality should trigger no-op"
    # L'audit retourne DOIT etre complet (memes SHAs, fresh date/by), c'est
    # le caller qui decide de l'ecrire ou non (refus si is_noop et pas --force).
    assert audit["python_sha"] == sha_py
    assert audit["content_python_sha"] == cpy


def test_update_pair_real_drift_when_content_sha_differs(tmp_path, monkeypatch):
    """Recorded content_python_sha != calculated content_python_sha
    -> is_noop False, vrai rebaseline legitime (pas un faux audit)."""
    fake_pair = {
        "name": "Test-Real-Drift",
        "family": "Test",
        "python": "X.ipynb",
        "csharp": "Y.ipynb",
        "parity_level": "surface",
        "audits": [{
            "date": "2026-08-01",
            "by": "previous-auditor",
            "python_sha": "a" * 40,
            "csharp_sha": "b" * 40,
            "content_python_sha": "c" * 64,  # recorded content_sha stale
            "content_csharp_sha": "d" * 64,
        }],
    }
    import check_twin_parity as ct
    monkeypatch.setattr(ct, "_git_blob_sha", lambda rr, p, git_ref="HEAD": "a" * 40 if p == "X.ipynb" else "b" * 40)
    # Calculated content_sha DIFFERENT du recorded -- vrai drift pedagogique.
    monkeypatch.setattr(ct, "_content_sha", lambda rr, p, git_ref="HEAD": "e" * 64 if p == "X.ipynb" else "f" * 64)

    audit, cur_py, is_noop = update_pair(tmp_path, fake_pair)
    assert cur_py == "a" * 40
    assert is_noop is False, "content_sha drift should NOT trigger no-op"
    assert audit["content_python_sha"] == "e" * 64
    assert audit["content_csharp_sha"] == "f" * 64


def test_update_pair_metadata_only_drift_is_noop(tmp_path, monkeypatch):
    """Le cas designe par ai-01 : un tampon `metadata.cost` seul deplace le
    git blob SHA mais preserve le content_sha (_shas_match utilise content_sha
    d'abord). -> is_noop True, NE PAS ecrire (sinon faux audit). C'est
    precisement la classe de drift Sudoku-08/14 BDD/9 GraphColoring que le
    design-gate a designee comme devant etre ignoree.

    Discrimination reachability (#11919) : le recorded git blob SHA EST
    accessible depuis HEAD (le commit qui le porte est un ancetre, juste pas
    HEAD lui-meme -- le buffer metadata a change entre ce commit et HEAD).
    C'est la difference fondamentale avec un orphelin par squash : dans le
    cas metadata-only, le blob reste reference par un commit ancetre.
    """
    fake_pair = {
        "name": "Test-Metadata-Only",
        "family": "Sudoku",
        "python": "X.ipynb",
        "csharp": "Y.ipynb",
        "parity_level": "deep",
        "audits": [{
            "date": "2026-08-01",
            "by": "previous-auditor",
            "python_sha": "a" * 40,
            "csharp_sha": "b" * 40,
            "content_python_sha": "c" * 64,  # recorded content_sha preserved
            "content_csharp_sha": "d" * 64,
        }],
    }
    import check_twin_parity as ct
    # Le carnet A BOUGE : git blob SHA different (metadata tampon), MAIS
    # content_sha preserve (la structure pedagogique n'a pas change).
    monkeypatch.setattr(ct, "_git_blob_sha", lambda rr, p, git_ref="HEAD": "1" * 40 if p == "X.ipynb" else "2" * 40)
    monkeypatch.setattr(ct, "_content_sha", lambda rr, p, git_ref="HEAD": "c" * 64 if p == "X.ipynb" else "d" * 64)
    # Discrimination reachability : le recorded blob SHA EST accessible (le
    # commit qui le porte est ancetre de HEAD). C'est ce qui distingue
    # metadata-only drift d'un orphelin par squash (#11919) -- les deux cas
    # ont la meme signature `rec_X != cur_X`, differencies par reachability.
    monkeypatch.setattr(ct, "_blob_ancestor_in", lambda rr, blob_sha, ref="HEAD", rel_path=None: True)

    audit, cur_py, is_noop = update_pair(tmp_path, fake_pair)
    assert cur_py == "1" * 40, "git blob SHA moved (metadata-only change)"
    assert audit["python_sha"] == "1" * 40
    assert audit["content_python_sha"] == "c" * 64, "content_sha preserved"
    assert is_noop is True, (
        "metadata-only drift MUST be no-op (content_sha preserved) -- "
        "c'est la classe de faux audit que critere 2 designe."
    )


def test_update_pair_no_audit_record_is_not_noop(tmp_path, monkeypatch):
    """Sans `_latest_audit` (paire non encore auditee), is_noop est False meme
    si les SHAs calcules sont triviaux -- le premier audit doit toujours
    s'ecrire. (Sinon une paire neuve ne pourrait jamais etre auditee.)"""
    fake_pair = {
        "name": "Test-NoAudit",
        "family": "Test",
        "python": "X.ipynb",
        "csharp": "Y.ipynb",
        "parity_level": "surface",
        # pas de last_audit, pas de audits
    }
    import check_twin_parity as ct
    monkeypatch.setattr(ct, "_git_blob_sha", lambda rr, p, git_ref="HEAD": "a" * 40 if p == "X.ipynb" else "b" * 40)
    monkeypatch.setattr(ct, "_content_sha", lambda rr, p, git_ref="HEAD": "c" * 64 if p == "X.ipynb" else "d" * 64)

    audit, cur_py, is_noop = update_pair(tmp_path, fake_pair)
    assert cur_py == "a" * 40
    assert is_noop is False, (
        "First audit of a never-audited pair must NOT be a no-op, sinon le "
        "registre ne peut pas demarrer (cf. migration #9405)."
    )


def test_update_pair_no_op_via_git_blob_sha_fallback(tmp_path, monkeypatch):
    """Fallback legacy : si le `_latest_audit` n'a pas de content_sha (paire
    legacy pre-volet-(c), pas encore re-auditee post-c), ET que le nouveau
    audit non plus (meme forme legacy), alors _shas_match retombe sur les
    git blob SHA. Si git blob SHA egalite, no-op quand meme.

    Note semantique : si l'ancien audit est legacy (no content_sha) et le
    nouveau est content_sha-aware, _shas_match les considere INCOMPATIBLES
    (compare content_sha recorded=None avec content_sha calculated="c"*64 :
    divergent). Ce n'est PAS un cas faux-audit -- c'est une migration de
    forme, et le nouvel audit DOIT s'ecrire (avec une nouvelle entree
    content_sha) pour mettre la paire en conformite avec le schema cible.
    """
    fake_pair = {
        "name": "Test-Legacy-NoOp",
        "family": "Test",
        "python": "X.ipynb",
        "csharp": "Y.ipynb",
        "parity_level": "surface",
        "last_audit": {  # legacy singleton, pas de content_sha
            "date": "2026-08-01",
            "by": "previous-auditor",
            "python_sha": "a" * 40,
            "csharp_sha": "b" * 40,
            # content_python_sha / content_csharp_sha absents
        },
    }
    import check_twin_parity as ct
    monkeypatch.setattr(ct, "_git_blob_sha", lambda rr, p, git_ref="HEAD": "a" * 40 if p == "X.ipynb" else "b" * 40)
    # Calculated content_sha aussi None (legacy total) : _shas_match
    # tombe en fallback git blob SHA, qui sont egaux -> no-op.
    monkeypatch.setattr(ct, "_content_sha", lambda rr, p, git_ref="HEAD": None)
    # Discrimination reachability (#11919) : recorded == courant (meme SHA),
    # donc trivialement accessible depuis HEAD.
    monkeypatch.setattr(ct, "_blob_ancestor_in", lambda rr, blob_sha, ref="HEAD", rel_path=None: True)

    audit, cur_py, is_noop = update_pair(tmp_path, fake_pair)
    assert cur_py == "a" * 40
    assert is_noop is True, (
        "Legacy form (no content_sha recorded AND no content_sha calculated) "
        "must fall back to git blob SHA equality for no-op detection."
    )


def test_update_pair_partial_drift_is_not_noop(tmp_path, monkeypatch):
    """Une seule cote drift (Python content_sha differe, C# egal) -> is_noop
    False. Une moitie de drift = vrai changement = vrai audit."""
    fake_pair = {
        "name": "Test-Partial-Drift",
        "family": "Test",
        "python": "X.ipynb",
        "csharp": "Y.ipynb",
        "parity_level": "surface",
        "audits": [{
            "date": "2026-08-01",
            "by": "previous-auditor",
            "python_sha": "a" * 40,
            "csharp_sha": "b" * 40,
            "content_python_sha": "c" * 64,  # recorded
            "content_csharp_sha": "d" * 64,  # recorded (same as calculated)
        }],
    }
    import check_twin_parity as ct
    monkeypatch.setattr(ct, "_git_blob_sha", lambda rr, p, git_ref="HEAD": "a" * 40 if p == "X.ipynb" else "b" * 40)
    # Seule la cote Python drift, C# preserved.
    monkeypatch.setattr(ct, "_content_sha", lambda rr, p, git_ref="HEAD": "e" * 64 if p == "X.ipynb" else "d" * 64)

    audit, cur_py, is_noop = update_pair(tmp_path, fake_pair)
    assert audit["content_python_sha"] == "e" * 64
    assert audit["content_csharp_sha"] == "d" * 64
    assert is_noop is False, (
        "Partial drift (one side content_sha differs) is a real change "
        "and must NOT be flagged as no-op."
    )


def test_build_blob_history_sees_merge_introduced_blob(tmp_path):
    """Regression #10732 : un blob dont la 1re apparition est le RESULTAT d'un
    merge commit doit etre vu par ``_build_blob_history``.

    Sans ``-m``, ``git log --raw`` supprime les diffs de merge -> le walker ne
    voit jamais le blob merge-resolved, et ``test_audit_shas_exist_in_file_history``
    le classe ``fabricated`` (alors que ``git cat-file`` / ``git ls-tree`` le
    confirment reel). Ce scenario est quotidien sur les PRs twin ou un merge
    ``origin/main`` combine un header-hoist + un fix de runtime en un nouveau
    blob. Constructeur : deux branches divergent editent le meme fichier, le
    merge est resolu en un contenu unique absent des deux parents.
    """
    import subprocess

    def _git(*args):
        return subprocess.run(
            ["git", *args], cwd=tmp_path, capture_output=True, text=True,
            encoding="utf-8", errors="replace", check=True,
        )

    _git("init", "-q")
    _git("config", "user.email", "t@t"); _git("config", "user.name", "t")
    _git("config", "commit.gpgsign", "false")
    (tmp_path / "f.txt").write_text("line1\nline3\n", encoding="utf-8")
    _git("add", "f.txt"); _git("commit", "-qm", "init")
    main_branch = _git("symbolic-ref", "--short", "HEAD").stdout.strip()
    _git("checkout", "-q", "-b", "branch")
    (tmp_path / "f.txt").write_text("line1\nlineB\nline3\n", encoding="utf-8")
    _git("commit", "-qam", "branch edit")
    _git("checkout", "-q", main_branch)
    # divergence cote main pour forcer un vrai merge a 2 parents
    (tmp_path / "f.txt").write_text("lineMAIN1\nline3\n", encoding="utf-8")
    _git("commit", "-qam", "main edit")
    # le merge produit un conflit (sortie non-zero attendue) -> etat de merge
    subprocess.run(
        ["git", "merge", "-q", "--no-ff", "branch"],
        cwd=tmp_path, capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    # resolution manuelle en un CONTENU UNIQUE absent des deux parents
    (tmp_path / "f.txt").write_text("lineMAIN1\nlineB\nline3\nMERGED-UNIQUE\n", encoding="utf-8")
    _git("add", "f.txt"); _git("commit", "-qm", "merge resolved unique")
    merge_blob = _git("rev-parse", "HEAD:f.txt").stdout.strip()
    assert len(merge_blob) == 40, "blob SHA attendu (40 hex)"

    path_blobs, _blob_paths = _build_blob_history(tmp_path)
    assert merge_blob in path_blobs.get("f.txt", set()), (
        f"le blob merge-introduced {merge_blob[:12]} est invisible au walker "
        f"(f.txt a eu les blobs {sorted(s[:12] for s in path_blobs.get('f.txt', set()))}). "
        f"Cause : ``git log --raw`` sans ``-m`` supprime les diffs de merge -> un sha "
        f"atteste dont la 1re apparition est une resolution de merge est classe "
        f"``fabricated`` a tort par ``test_audit_shas_exist_in_file_history``."
    )


# --- #13100 : le rebaseline d'un orphelin par squash ne doit pas etre veto --
#
# Criteres 1+2 de #13100 : un bloc d'audit en indentation CANONIQUE 2/4/6 dont
# le git blob SHA a change (squash-merge) mais dont le content_sha est preserve
# doit se rebaseliner via `surgical_rebaseline`. `update_pair` a deja tranche
# is_noop=False (discrimination reachability #11919 : le recorded blob n'est pas
# ancetre de HEAD) ; la couche d'ecriture ne doit pas RE-veto un _shas_match
# content-only qui produisait le message trompeur « aucun bloc d'audit
# reconnu ». Controle positif : ce test est ROUGE avant le fix (#13100 : la
# cause exacte du refus), VERT apres.


def test_surgical_rebaseline_orphan_blob_content_same_appends():
    """Regression #13100 : entree 2/4/6 canonique, blob deplace (squash),
    contenu preserve -> APPEND d'une nouvelle entree, touches=1.

    Avant le fix, `_transform_audit_block` vetait via `_shas_match` (content
    egal -> « rien ne change ») et `surgical_rebaseline` renvoyait touched=0,
    lis par le caller comme « aucun bloc d'audit reconnu » alors que le header
    2/4/6 est parfaitement reconnu.
    """
    raw = (
        "- name: \"Search-11 Orphan\"\n"
        "  family: Search\n"
        "  python: X.ipynb\n"
        "  csharp: Y.ipynb\n"
        "  parity_level: native-both\n"
        "  audits:\n"
        "    - date: \"2026-08-24\"\n"
        "      by: previous-auditor\n"
        "      python_sha: e032816cc66591c490c447b6bf2bc440e428ce37\n"
        "      csharp_sha: 8a882e759991dc7a0af2c82376334eaeaa884a74\n"
        "      content_python_sha: f3921b23c094a8d16d6f990a4fb6bbae2d0375c5afd774b2626b344cda74acb2\n"
        "      content_csharp_sha: 098a90cd675c7f17f5b3c5debca7305463f1abd7d4788b1ab3a34fa91ad15df4\n"
    )
    # Rebaseline sur la paire : le git blob SHA a bouge (squash) MAIS le
    # content_sha est PRESERVE -- signature exacte de l'orphelin Search-11.
    new_entry = {
        "date": "2026-08-26",
        "by": "myia-po-2026:CoursIA",
        "python_sha": "3e30af4a17a0c88489539174e669b52619139133",
        "csharp_sha": "8a882e759991dc7a0af2c82376334eaeaa884a74",
        "content_python_sha": "f3921b23c094a8d16d6f990a4fb6bbae2d0375c5afd774b2626b344cda74acb2",
        "content_csharp_sha": "098a90cd675c7f17f5b3c5debca7305463f1abd7d4788b1ab3a34fa91ad15df4",
    }
    new_raw, touched = surgical_rebaseline(raw, {"Search-11 Orphan": new_entry})
    assert touched == 1, (
        "le rebaseline d'un orphelin par squash (blob deplace, contenu preserve) "
        "doit APPEND une nouvelle entree -- le bloc d'audit 2/4/6 est reconnu, "
        "mais le veto content-only de la couche d'ecriture le refusait "
        "(« aucun bloc d'audit reconnu » trompeur, #13100)."
    )
    assert "3e30af4a17a0c88489539174e669b52619139133" in new_raw, (
        "le nouveau python_sha (blob HEAD) doit apparaitre dans la nouvelle entree"
    )
    assert raw.count("    - date:") == 1, "fixture : une seule entree au depart"
    assert new_raw.count("    - date:") == 2, (
        "un rebaseline reel APPEND une entree, il ne remplace pas l'historique"
    )


def test_surgical_rebaseline_truly_identical_still_noop():
    """Garde anti-regression : une attestation STRICTEMENT identique (content
    ET git blobs egaux) doit RESTER un no-op byte-identical (#9399 critere 2)."""
    raw = (
        "- name: \"Search-11 Noop\"\n"
        "  family: Search\n"
        "  python: X.ipynb\n"
        "  csharp: Y.ipynb\n"
        "  parity_level: native-both\n"
        "  audits:\n"
        "    - date: \"2026-08-24\"\n"
        "      by: previous-auditor\n"
        "      python_sha: 3e30af4a17a0c88489539174e669b52619139133\n"
        "      csharp_sha: 8a882e759991dc7a0af2c82376334eaeaa884a74\n"
        "      content_python_sha: f3921b23c094a8d16d6f990a4fb6bbae2d0375c5afd774b2626b344cda74acb2\n"
        "      content_csharp_sha: 098a90cd675c7f17f5b3c5debca7305463f1abd7d4788b1ab3a34fa91ad15df4\n"
    )
    same = {
        "date": "2026-08-26",
        "by": "myia-po-2026:CoursIA",
        "python_sha": "3e30af4a17a0c88489539174e669b52619139133",
        "csharp_sha": "8a882e759991dc7a0af2c82376334eaeaa884a74",
        "content_python_sha": "f3921b23c094a8d16d6f990a4fb6bbae2d0375c5afd774b2626b344cda74acb2",
        "content_csharp_sha": "098a90cd675c7f17f5b3c5debca7305463f1abd7d4788b1ab3a34fa91ad15df4",
    }
    out, touched = surgical_rebaseline(raw, {"Search-11 Noop": same})
    assert touched == 0
    assert out == raw, "une attestation identique doit rester byte-identical (faux audit)"


# --- #14911 : file-per-audit (un fichier par audit) --------------------------
#
# #8542 Option C (file-per-pair) supprime la classe de conflit ENTRE paires ;
# mais DANS une paire, la liste append-only `audits:` gardait la classe de
# conflit : deux lanes qui appendent au MOEME bloc `audits:` de la meme paire
# touchent le meme point d'ancrage (la fin de la liste) -> `git` se plaint en
# CONFLIT meme si les dates/lanes different (controle negatif ci-dessous).
#
# #14911 retire cette classe : chaque audit migre vers
# `twin_pairs.d/<slug>/<date>-<lane>.yaml`. Deux lanes ecrivent des fichiers
# differentes -> le merge serveur n'a rien a fusionner (serveur-mergeable, pas
# besoin d'un merge driver). Les tests ci-dessous couvrent :
#   1. le reader (`load_registry`) reconstitue `audits:` depuis les fichiers
#      separes, pour la forme dict ET la forme liste ;
#   2. la migration `migrate_registry_files_per_audit` est sans perte de contenu
#      (comptage + contenu exact, y compris un `reason` qui contient un `"`) ;
#   3. le CONTROLE NEGATIF de conflit (ancienne forme -> CONFLIT) vs le cas
#      positif (nouvelle forme -> merge propre) : c'est la preuve que #14911
#      elimine la classe de conflit dans une paire.


def _write_pair_list_form(yaml_dir: Path, name: str, audits: list[dict]) -> None:
    """Ecrit un fichier de paire au format LISTE d'un dict (forme reelle du
    registre : tranches verbatim de l'ancien mono-fichier)."""
    slug = _slug(name)
    lines = [f'- name: "{name}"', "  family: Test", "  python: X.ipynb",
             "  csharp: Y.ipynb", "  parity_level: surface", "  audits:"]
    for a in audits:
        lines.append("    - date: " + f'"{a["date"]}"')
        lines.append(f"      by: {a['by']}")
        lines.append(f"      python_sha: {a['python_sha']}")
        lines.append(f"      csharp_sha: {a['csharp_sha']}")
    (yaml_dir / f"{slug}.yaml").write_text("\n".join(lines) + "\n", encoding="utf-8")


def _write_audit_file_direct(yaml_dir, name, audit):
    """Ecrit un fichier d'audit separe via _write_audit_file (helper reel)."""
    from check_twin_parity import _write_audit_file
    return _write_audit_file(yaml_dir, name, audit)


def test_load_registry_reconciles_audits_from_files_list_form(tmp_path):
    """Forme liste d'un dict, sans `audits:` inline : le reader reconstitue la
    liste depuis `<slug>/<date>-<lane>.yaml` (nouvelle forme file-per-audit)."""
    reg = tmp_path / "twin_pairs.d"
    reg.mkdir()
    slug = _slug("T-List-L1")
    (reg / f"{slug}.yaml").write_text(
        '- name: "T-List-L1"\n  family: Test\n  python: X.ipynb\n'
        "  csharp: Y.ipynb\n  parity_level: surface\n",
        encoding="utf-8",
    )
    audit = {"date": "2026-08-28", "by": "myia-po-2026:CoursIA",
             "python_sha": "a" * 40, "csharp_sha": "b" * 40}
    _write_audit_file_direct(reg, "T-List-L1", audit)
    pairs = load_registry(reg)
    assert len(pairs) == 1
    assert pairs[0]["audits"] == [audit], (
        "le reader DOIT reconstituer `audits:` depuis `<slug>/` meme pour la "
        "forme liste (sinon un registre migre renvoie des paires SANS audit -> "
        "check_pair/_latest_audit sortiraient NO_AUDIT)."
    )


def test_load_registry_reconciles_audits_from_files_dict_form(tmp_path):
    """Meme garantie pour la forme dict du fichier de paire."""
    reg = tmp_path / "twin_pairs.d"
    reg.mkdir()
    slug = _slug("T-Dict-L1")
    (reg / f"{slug}.yaml").write_text(
        "name: \"T-Dict-L1\"\nfamily: Test\npython: X.ipynb\n"
        "csharp: Y.ipynb\nparity_level: surface\n",
        encoding="utf-8",
    )
    audit = {"date": "2026-08-28", "by": "myia-po-2026:CoursIA",
             "python_sha": "c" * 40, "csharp_sha": "d" * 40}
    _write_audit_file_direct(reg, "T-Dict-L1", audit)
    pairs = load_registry(reg)
    assert len(pairs) == 1
    assert pairs[0]["audits"] == [audit]


def test_migrate_registry_files_per_audit_lossless(tmp_path):
    """Migration sans perte : les audits migrent de la forme `audits:` inline
    vers des fichiers separes, sans perte de contenu (comptage + exactitude).

    Inclut un `reason` contenant un `"` (l'echappement naïf `"..."` casse le
    YAML -> `_dump_audit_yaml` doit utiliser safe_dump)."""
    reg = tmp_path / "twin_pairs.d"
    reg.mkdir()
    _write_pair_list_form(reg, "T-Mig-1", [
        {"date": "2026-08-04", "by": "myia-po-2023:CoursIA",
         "python_sha": "1" * 40, "csharp_sha": "2" * 40,
         "reason": 'f-string avec un levier "prononce" (0.746) et [16] en tete'
                   " de branche"},
        {"date": "2026-08-05", "by": "myia-po-2026:CoursIA",
         "python_sha": "3" * 40, "csharp_sha": "4" * 40},
    ])
    _write_pair_list_form(reg, "T-Mig-2", [
        {"date": "2026-08-06", "by": "myia-po-2024:CoursIA",
         "python_sha": "5" * 40, "csharp_sha": "6" * 40},
    ])

    before = {p["name"]: list(p.get("audits") or []) for p in load_registry(reg)}
    import os
    res = migrate_registry_files_per_audit(reg)
    assert res["migrated"] == 2, f"2 paires traitees attendues, got {res['migrated']}"
    assert res["audits_moved"] == 3, f"3 audits a deplacer, got {res['audits_moved']}"

    # 3 fichiers d'audit au niveau 2, aucun `audits:`/`last_audit:` au niveau 1.
    n_audit = 0
    for root, _, fs in os.walk(str(reg)):
        for f in fs:
            if root != str(reg) and f.endswith(".yaml"):
                n_audit += 1
    assert n_audit == 3, f"3 fichiers d'audit attendus, got {n_audit}"
    for f in reg.glob("*.yaml"):
        if f.name.startswith("_"):
            continue
        txt = f.read_text(encoding="utf-8")
        assert "audits:" not in txt and "last_audit:" not in txt, (
            f"le fichier d'intention {f.name} doit etre STRIP de la liste audits"
        )

    after = {p["name"]: list(p.get("audits") or []) for p in load_registry(reg)}
    assert set(after) == set(before)
    for name in before:
        assert after[name] == before[name], (
            f"perte d'audit pour {name}: {len(before[name])} -> {len(after[name])}"
        )
    # Le reader relit des dicts stables (python_sha/csharp_sha presents).
    for p in load_registry(reg):
        assert p["audits"], f"paire {p['name']} sans audit reconstitue"
        for a in p["audits"]:
            assert a["python_sha"] and a["csharp_sha"]


def test_update_append_on_non_migrated_pair_preserves_history(tmp_path):
    """Anti-regression #14911 : un `--update` sur une paire NON migree doit
    migrer les audits inline existants vers des fichiers AVANT d'appender le
    nouvel audit, sans perdre l'historique (sinon `_strip_audits_from_yaml`
    retirerait la liste entiere et seuls les fichiers restants seraient relus).
    """
    reg = tmp_path / "twin_pairs.d"
    reg.mkdir()
    slug = _slug("T-Append-Inline")
    (reg / f"{slug}.yaml").write_text(
        '- name: "T-Append-Inline"\n  family: T\n  python: X.ipynb\n'
        "  csharp: Y.ipynb\n  parity_level: surface\n"
        "  audits:\n"
        f'    - date: "2026-08-01"\n      by: old1\n      python_sha: {"1" * 40}\n      csharp_sha: {"2" * 40}\n'
        f'    - date: "2026-08-02"\n      by: old2\n      python_sha: {"3" * 40}\n      csharp_sha: {"4" * 40}\n',
        encoding="utf-8",
    )
    raw = (reg / f"{slug}.yaml").read_text(encoding="utf-8")
    import check_twin_parity as ct
    inline = ct._inline_audits_of(raw)
    assert len(inline) == 2, "fixture : 2 audits inline"
    used = set()
    for idx, a in enumerate(inline, start=1):
        ct._write_audit_file(reg, "T-Append-Inline", a, used_names=used, index=idx)
    ct._write_audit_file(reg, "T-Append-Inline",
                         {"date": "2026-08-03", "by": "newlane",
                          "python_sha": "5" * 40, "csharp_sha": "6" * 40},
                         used_names=used, index=len(inline) + 1)
    (reg / f"{slug}.yaml").write_text(ct._strip_audits_from_yaml(raw), encoding="utf-8")

    p = next(x for x in load_registry(reg) if x["name"] == "T-Append-Inline")
    assert len(p["audits"]) == 3, (
        "les 2 audits inline doivent etre preserves + 1 appende = 3 (pas 1, "
        "sinon l'historique est perdu)."
    )
    latest = ct._latest_audit(p)
    assert latest["python_sha"] == "5" * 40, "le nouvel audit doit etre le plus recent"


def test_update_append_on_migrated_pair_goes_last(tmp_path):
    """Sur une paire deja migree (intention sans audits, fichiers 0001..000N),
    `--update` appende au slot suivant (000N+1) qui trie en DERNIER -> le nouvel
    audit devient `_latest_audit`."""
    reg = tmp_path / "twin_pairs.d"
    reg.mkdir()
    slug = _slug("T-Append-Migrated")
    import check_twin_parity as _ct
    d = _ct._audit_dir(reg, slug)
    d.mkdir(parents=True)
    for i in range(1, 4):
        _ct._write_audit_file(reg, "T-Append-Migrated",
                              {"date": f"2026-08-0{i}", "by": f"lane{i}",
                               "python_sha": chr(0x61 + i - 1) * 40,
                               "csharp_sha": "b" * 40}, index=i)
    (reg / f"{slug}.yaml").write_text(
        '- name: "T-Append-Migrated"\n  family: T\n  python: X.ipynb\n'
        "  csharp: Y.ipynb\n  parity_level: surface\n",
        encoding="utf-8",
    )
    # append sans index explicite (comme `--update` sur une paire migree)
    _ct._write_audit_file(reg, "T-Append-Migrated",
                          {"date": "2026-08-04", "by": "newlane",
                           "python_sha": "9" * 40, "csharp_sha": "9" * 40})
    p = next(x for x in load_registry(reg) if x["name"] == "T-Append-Migrated")
    assert len(p["audits"]) == 4
    assert _ct._latest_audit(p)["python_sha"] == "9" * 40, (
        "l'audit appende doit trier en dernier (index 0004 > 0003) et devenir "
        "le _latest_audit."
    )


@pytest.mark.parametrize("old_form", [True, False])
def test_two_lanes_conflict_class(tmp_path, old_form):
    """Controle de la classe de conflit DANS une paire.

    - old_form=True (ancienne forme, liste `audits:` inline) : deux lanes appendent
      chacune un audit a la fin de la MEME liste -> merge git CONFLICT (meme si les
      dates/lanes different : c'est le point d'ancrage, pas la cle, qui conflit).
    - old_form=False (nouvelle forme file-per-audit) : deux lanes ajoutent chacune
      un fichier `<date>-<lane>.yaml` DISTINCT -> merge git propre (serveur-mergeable,
      aucun driver unions requis).
    """
    import subprocess

    def _git(*args):
        return subprocess.run(["git", *args], cwd=tmp_path, capture_output=True,
                              text=True, encoding="utf-8", errors="replace")

    _git("init", "-q")
    _git("config", "user.email", "t@t")
    _git("config", "user.name", "t")
    _git("config", "commit.gpgsign", "false")
    # Portabilite CI : le nom de la branche initiale depend de init.defaultBranch
    # (system config Git-for-Windows = "main", runner ubuntu = compile "master").
    # Jamais coder "main" en dur -- decouvrir le nom (pattern l.1013).
    base_branch = _git("symbolic-ref", "--short", "HEAD").stdout.strip()

    slug = _slug("T-Conflit")
    pair_dir = tmp_path / "registry" / slug
    pair_dir.mkdir(parents=True)

    if old_form:
        # Fichier d'intention avec `audits:` inline (ancienne forme).
        pair_file = tmp_path / "registry" / f"{slug}.yaml"
        pair_file.write_text(
            '- name: "T-Conflit"\n  family: Test\n  python: X.ipynb\n'
            "  csharp: Y.ipynb\n  parity_level: surface\n"
            '  audits:\n    - date: "2026-08-01"\n      by: base\n'
            f"      python_sha: {'a' * 40}\n      csharp_sha: {'b' * 40}\n",
            encoding="utf-8",
        )
    else:
        # Fichier d'intention SANS audits + fichier d'audit de base.
        (tmp_path / "registry" / f"{slug}.yaml").write_text(
            '- name: "T-Conflit"\n  family: Test\n  python: X.ipynb\n'
            "  csharp: Y.ipynb\n  parity_level: surface\n",
            encoding="utf-8",
        )
        _write_audit_file_direct(tmp_path / "registry", "T-Conflit",
                                 {"date": "2026-08-01", "by": "base",
                                  "python_sha": "a" * 40, "csharp_sha": "b" * 40})

    _git("add", "-A")
    _git("commit", "-qm", "base")

    def _lane_append(branch, name, date, sha):
        _git("checkout", "-q", "-b", branch, base_branch)
        if old_form:
            with open(pair_file, "a", encoding="utf-8") as fh:
                fh.write(f'    - date: "{date}"\n      by: lane-{name}\n'
                         f"      python_sha: {sha}\n      csharp_sha: {sha}\n")
            _git("add", pair_file)
        else:
            _write_audit_file_direct(tmp_path / "registry", name,
                                     {"date": date, "by": f"lane-{name}",
                                      "python_sha": sha, "csharp_sha": sha})
            _git("add", "-A")
        _git("commit", "-qm", f"lane {name}")

    # Deux branches divergentes depuis BASE (main), chacune modifiant la MEME
    # paire (dans la meme region de queue pour l'ancienne forme ; deux fichiers
    # DISTINCTS pour la nouvelle).
    _lane_append("lane-A", "T-Conflit", "2026-08-04", "e" * 40)
    _lane_append("lane-B", "T-Conflit", "2026-08-05", "f" * 40)

    # Merge lane-A sur la branche de base : fast-forward (base = ancestor de
    # lane-A) -> pas de conflit. Puis merge lane-B : base = base+auditA,
    # lane-B = base+auditB, merge-base = BASE -> les DEUX branches ont modifie
    # la meme region de queue -> c'est LA la classe de conflit a prouver.
    _git("checkout", "-q", base_branch)
    r1 = _git("merge", "--no-edit", "lane-A")
    assert r1.returncode == 0, "premier merge (fast-forward) doit reussir"
    r2 = _git("merge", "--no-edit", "lane-B")
    if old_form:
        # ancien controle : le merge de deux appends au MEME bord de `audits:`
        # doit CONFLICTER (meme si les dates/lanes different -- c'est le point
        # d'ancrage, pas la cle, qui conflit).
        assert r2.returncode != 0, (
            "ancien controle : deux lanes appendant au meme bloc `audits:` de la "
            "meme paire doivent CONFLICTER (classe de conflit #14911)."
        )
    else:
        # nouvelle forme : deux lanes ecrivent des fichiers d'audit DISTINCTS
        # (<pair>/2026-08-04-lane-a.yaml vs <pair>/2026-08-05-lane-b.yaml) ->
        # le merge serveur n'a rien a fusionner -> pas de conflit.
        assert r2.returncode == 0, (
            "nouvelle forme : deux lanes ajoutant des fichiers d'audit DISTINCTS "
            "doivent se merger proprement (serveur-mergeable, aucun driver union)."
        )
        assert not (tmp_path / ".git" / "MERGE_HEAD").exists()

