"""Tests du garde-fou des contraintes du verrou d'apprentissage (#31519).

Le verrou `requirements-learning.lock.txt` est le point de fuite silencieux de
la chaine `semantic-kernel -> openapi-core -> werkzeug` : une hausse de
`werkzeug` y echoue a la resolution avec un message qui ne nomme pas la cause.
Ce teste verrouille les quatre regles du garde-fou (R1 a R4) sur des
combinaisons synthetiques, et verifie que le verrou **commite** reste
coherent (regle R1/R2/R3).

Il verrouille aussi le second axe du garde-fou (#32215) : la **derive** du
verrou par rapport a ses sources (R5, R6, R7). Ces trois lectures sont
hermetiques -- empreintes et versions epinglees seules, aucun acces reseau --
et leur temoin est un jeu de **fixtures** (verrou, fichier d'exigences et
policy ecrits dans un dossier temporaire), jamais le fichier du depot.

Chargement du module : meme mecanisme que `test_check_eol_blobs.py` (le
script n'est pas dans un package).
"""
from __future__ import annotations

import importlib.util
import json
import subprocess
import sys
from pathlib import Path

import pytest

_HERE = Path(__file__).resolve().parent
_MOD_PATH = _HERE.parent / "ci" / "check_learning_lock_constraints.py"
_spec = importlib.util.spec_from_file_location("check_learning_lock_constraints", _MOD_PATH)
assert _spec is not None and _spec.loader is not None
mod = importlib.util.module_from_spec(_spec)
sys.modules["check_learning_lock_constraints"] = mod
_spec.loader.exec_module(mod)


# --- Tests du parseur de verrou ---


def test_parse_lock_lit_les_trois_epinglages_surveilles() -> None:
    text = (
        "openapi-core==0.19.5 \\\n"
        "    --hash=sha256:aaa \\\n"
        "    --hash=sha256:bbb\n"
        "semantic-kernel==1.47.0 \\\n"
        "    --hash=sha256:ccc\n"
        "werkzeug==3.1.1 \\\n"
        "    --hash=sha256:ddd\n"
    )
    pinned = mod.parse_lock(text)
    assert pinned["openapi-core"] == "0.19.5"
    assert pinned["semantic-kernel"] == "1.47.0"
    assert pinned["werkzeug"] == "3.1.1"


def test_parse_lock_ignore_les_lignes_de_continuation() -> None:
    """Les lignes `--hash=` ne doivent pas devenir un epinglage."""
    text = "werkzeug==3.1.1 \\\n    --hash=sha256:ddd\n"
    assert mod.parse_lock(text) == {"werkzeug": "3.1.1"}


def test_parse_lock_normalise_le_nom_pep_503() -> None:
    text = "Flask_SQLAlchemy==3.1.1\n"
    assert mod.parse_lock(text) == {"flask-sqlalchemy": "3.1.1"}


# --- Tests des regles ---


def _rules(verdict: dict) -> set[str]:
    return {entry["rule"] for entry in verdict["errors"]}


def test_r1_openapi_0195_avec_werkzeug_319_est_unsatisfaisable() -> None:
    """Le cas exact de dependabot (#27673) : werkzeug 3.1.9 + openapi-core 0.19.5."""
    verdict = mod._classify(
        {"werkzeug": "3.1.9", "openapi-core": "0.19.5", "semantic-kernel": "1.47.0"}
    )
    assert "R1" in _rules(verdict)


def test_r1_ne_declenche_pas_sur_le_verrou_commite() -> None:
    verdict = mod._classify(
        {"werkzeug": "3.1.1", "openapi-core": "0.19.5", "semantic-kernel": "1.47.0"}
    )
    assert "R1" not in _rules(verdict)


def test_r2_openapi_0194_avec_werkzeug_319_casse_a_l_execution() -> None:
    """La resolution aboutit, l'execution casse : c'est le piege du contournement."""
    verdict = mod._classify({"werkzeug": "3.1.9", "openapi-core": "0.19.4"})
    assert "R2" in _rules(verdict)


def test_r2_ne_declenche_pas_avec_openapi_0200() -> None:
    """`openapi-core>=0.20.0` accepte `werkzeug>=3.1.9`."""
    verdict = mod._classify({"werkzeug": "3.1.9", "openapi-core": "0.20.0"})
    assert "R2" not in _rules(verdict)


def test_r3_semantic_kernel_avec_openapi_020_est_impossible() -> None:
    """Aucune version publiee de `semantic-kernel` n'admet `openapi-core>=0.20`."""
    verdict = mod._classify(
        {"werkzeug": "3.1.9", "openapi-core": "0.20.0", "semantic-kernel": "1.47.0"}
    )
    assert "R3" in _rules(verdict)


def test_la_cible_de_31519_sans_semantic_kernel_est_coherente() -> None:
    """`werkzeug 3.1.9` + `openapi-core 0.20.0`, sans `semantic-kernel` : OK."""
    verdict = mod._classify({"werkzeug": "3.1.9", "openapi-core": "0.20.0"})
    assert verdict["errors"] == []
    assert verdict["warnings"] == []


def test_r4_signale_le_werkzeug_avant_le_correctif_cve() -> None:
    verdict = mod._classify({"werkzeug": "3.1.1"})
    warnings = {entry["rule"] for entry in verdict["warnings"]}
    assert "R4" in warnings


def test_r4_silencieux_a_partir_du_correctif_cve() -> None:
    verdict = mod._classify({"werkzeug": "3.1.4"})
    warnings = {entry["rule"] for entry in verdict["warnings"]}
    assert "R4" not in warnings


def test_note_d_impasse_nomme_la_voie_de_sortie() -> None:
    verdict = mod._classify(
        {"werkzeug": "3.1.1", "openapi-core": "0.19.5", "semantic-kernel": "1.47.0"}
    )
    notes = {entry["rule"] for entry in verdict["notes"]}
    assert "N2" in notes


# --- Test d'integration : le verrou commite ---


def test_le_verrou_commite_est_coherent() -> None:
    """Le verrou versionne ne doit jamais porter une contrainte non satisfaite."""
    lock = mod.DEFAULT_LOCK
    assert lock.is_file(), f"verrou absent : {lock}"
    verdict = mod._classify(mod.parse_lock(lock.read_text(encoding="utf-8")))
    assert verdict["errors"] == [], verdict["errors"]


# --- Tests de la CLI ---


def test_cli_sort_1_sur_un_verrou_incoherent(tmp_path: Path) -> None:
    lock = tmp_path / "lock.txt"
    lock.write_text(
        "openapi-core==0.19.5\nsemantic-kernel==1.47.0\nwerkzeug==3.1.9\n",
        encoding="utf-8",
    )
    assert mod.main(["--lock", str(lock)]) == 1


def test_cli_sort_0_sur_un_verrou_coherent(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Le câblage de la ligne de commande : un verrou **vérifié** sort 0.

    Le verrou porte l'empreinte de sa source, et la source est à la place
    attendue : le garde mesure la dérive, la trouve saine, et sort 0. Sans
    l'empreinte, il ne mesurerait rien — et ne pourrait pas dire « sain »
    (N3 bloque, voir `test_un_verrou_sans_empreintes_bloque`).
    """
    source_dir = tmp_path / "notebook-runner"
    source_dir.mkdir()
    requirements_path = source_dir / "requirements-learning.txt"
    requirements_path.write_text(
        "openapi-core==0.20.0\nwerkzeug==3.1.9\n", encoding="utf-8"
    )
    policy_path = source_dir / "learning_image_policy.json"
    policy_path.write_text("{}", encoding="utf-8")
    digest = mod._sha256_of_file(requirements_path)
    lock = tmp_path / "lock.txt"
    lock.write_text(
        f"# requirements-learning.txt sha256 : {digest}\n"
        "openapi-core==0.20.0\nwerkzeug==3.1.9\n",
        encoding="utf-8",
    )
    monkeypatch.setattr(mod, "SOURCE_ROOTS", {"requirements-learning.txt": source_dir})
    monkeypatch.setattr(mod, "DEFAULT_POLICY", policy_path)
    assert mod.main(["--lock", str(lock)]) == 0


def test_cli_sort_1_et_nomme_la_regle_quand_le_verrou_derive(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture
) -> None:
    """Le câblage de la ligne de commande : une dérive mesurée bloque et nomme R5.

    L'empreinte enregistrée ne correspond plus au fichier courant : le
    garde sort 1 et **nomme** la règle (mutant de la revue NanoClaw :
    « erreurs de dérive non intégrées -> VERDICT : OK, rc 0 »).
    """
    source_dir = tmp_path / "notebook-runner"
    source_dir.mkdir()
    requirements_path = source_dir / "requirements-learning.txt"
    requirements_path.write_text("werkzeug==3.1.9\n", encoding="utf-8")
    policy_path = source_dir / "learning_image_policy.json"
    policy_path.write_text("{}", encoding="utf-8")
    lock = tmp_path / "lock.txt"
    lock.write_text(
        "# requirements-learning.txt sha256 : " + "a" * 64 + "\nwerkzeug==3.1.9\n",
        encoding="utf-8",
    )
    monkeypatch.setattr(mod, "SOURCE_ROOTS", {"requirements-learning.txt": source_dir})
    monkeypatch.setattr(mod, "DEFAULT_POLICY", policy_path)
    assert mod.main(["--lock", str(lock)]) == 1
    sortie = capsys.readouterr().out
    assert "R5" in sortie, sortie
    assert "VERDICT : KO" in sortie, sortie


def test_cli_sort_1_quand_le_verrou_n_enregistre_aucune_empreinte(
    tmp_path: Path, capsys: pytest.CaptureFixture
) -> None:
    """Un verrou sans empreinte : le garde sort 1 et le dit (N3).

    Avant l'arbitrage « note ou erreur » de la revue NanoClaw (2026-12-17),
    ce cas sortait 0 : une vérification absente se lisait comme une
    vérification réussie.
    """
    lock = tmp_path / "lock.txt"
    lock.write_text("werkzeug==3.1.9\n", encoding="utf-8")
    assert mod.main(["--lock", str(lock)]) == 1
    sortie = capsys.readouterr().out
    assert "N3" in sortie, sortie
    assert "VERDICT : KO" in sortie, sortie


def test_cli_sort_1_quand_la_source_declaree_est_introuvable(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture
) -> None:
    """Une source déclarée introuvable : la dérive n'est pas mesurée -> KO."""
    lock = tmp_path / "lock.txt"
    lock.write_text(
        "# source-absente.txt sha256 : " + "b" * 64 + "\nwerkzeug==3.1.9\n",
        encoding="utf-8",
    )
    monkeypatch.setattr(mod, "SOURCE_ROOTS", {})
    policy_path = tmp_path / "policy.json"
    policy_path.write_text("{}", encoding="utf-8")
    monkeypatch.setattr(mod, "DEFAULT_POLICY", policy_path)
    assert mod.main(["--lock", str(lock)]) == 1
    sortie = capsys.readouterr().out
    assert "R5" in sortie, sortie
    assert "introuvable" in sortie, sortie


def test_cli_nomme_un_avertissement_de_derive(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture
) -> None:
    """Un avertissement de dérive atteint la sortie de la ligne de commande.

    Mutant de la revue NanoClaw : « avertissements non intégrés » laissait
    les 47 tests verts, parce qu'aucun témoin ne regardait la sortie du
    garde. Ici le fichier d'exigences porte une forme de specificateur que
    l'organe ne comprend pas (`mon-paquet=1.0`, un seul `=`) : la contrainte
    n'est pas mesurée, R7 le **dit**, et le garde le montre.
    """
    source_dir = tmp_path / "notebook-runner"
    source_dir.mkdir()
    requirements_path = source_dir / "requirements-learning.txt"
    requirements_path.write_text("mon-paquet=1.0\n", encoding="utf-8")
    policy_path = source_dir / "learning_image_policy.json"
    policy_path.write_text("{}", encoding="utf-8")
    digest = mod._sha256_of_file(requirements_path)
    lock = tmp_path / "lock.txt"
    lock.write_text(
        f"# requirements-learning.txt sha256 : {digest}\nmon-paquet==1.0.0\n",
        encoding="utf-8",
    )
    monkeypatch.setattr(mod, "SOURCE_ROOTS", {"requirements-learning.txt": source_dir})
    monkeypatch.setattr(mod, "DEFAULT_POLICY", policy_path)
    assert mod.main(["--lock", str(lock)]) == 0
    sortie = capsys.readouterr().out
    assert "[AVERTISSEMENT R7]" in sortie, sortie
    assert "1 avertissement(s)" in sortie, sortie


def test_cli_json_est_parseable(tmp_path: Path) -> None:
    lock = tmp_path / "lock.txt"
    lock.write_text("werkzeug==3.1.9\nopenapi-core==0.19.5\n", encoding="utf-8")
    completed = subprocess.run(
        [sys.executable, str(_MOD_PATH), "--lock", str(lock), "--json"],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    assert completed.returncode == 1
    payload = json.loads(completed.stdout)
    assert payload["status"] == "KO"
    assert payload["pinned"]["werkzeug"] == "3.1.9"
    assert payload["errors"], payload


def test_cli_verrou_absent_sort_2(tmp_path: Path) -> None:
    assert mod.main(["--lock", str(tmp_path / "absent.txt")]) == 2


# --- Second axe : la derive du verrou par rapport a ses sources (#32215) ---


def _fixture(
    requirements: str,
    pins: str,
    recorded: dict[str, str] | None = None,
    exempt: set[str] | None = None,
) -> tuple[dict[str, str], dict[str, str], dict[str, str], dict[str, str], set[str]]:
    """Fabrique les entrees du verdict de derive.

    `recorded` : les sources que le verrou **enregistre** dans son en-tete
    (nom de fichier -> empreinte). `None` = un verrou qui ne declare rien.
    """
    requirements_map = mod.parse_requirements(requirements)
    pinned = mod.parse_lock(pins)
    recorded_map = dict(recorded or {})
    current = dict(recorded_map)
    return pinned, recorded_map, requirements_map, current, set(exempt or set())


def test_parse_requirements_lit_les_exigences_avec_leurs_specificateurs() -> None:
    requirements = mod.parse_requirements(
        "# commentaire\ngeopandas>=1.0\nnumpy>=1.24,<2.0\nagent-framework-core==1.26.0\n"
    )
    assert requirements["geopandas"] == ">=1.0"
    assert requirements["numpy"] == ">=1.24,<2.0"
    assert requirements["agent-framework-core"] == "==1.26.0"


def test_parse_requirements_ignore_les_commentaires_et_les_options_pip() -> None:
    requirements = mod.parse_requirements(
        "--index-url https://pypi.org/simple\n# geopandas>=1.0\nflask>=3.0  # comment\n"
    )
    assert requirements == {"flask": ">=3.0"}


def test_parse_recorded_fingerprints_lit_les_empreintes_de_l_en_tete() -> None:
    recorded = mod.parse_recorded_fingerprints(
        "# manifeste-dependances.json sha256 : " + ("a" * 64) + "\n"
        "# requirements-learning.txt   sha256 : " + ("b" * 64) + "\n"
        "# autre ligne sans empreinte\n"
    )
    assert recorded == {
        "manifeste-dependances.json": "a" * 64,
        "requirements-learning.txt": "b" * 64,
    }


def test_r5_detecte_une_empreinte_perimee() -> None:
    """Le verrou n'est plus la projection de sa source : c'est R5."""
    pinned, recorded, requirements, current, exempt = _fixture(
        "geopandas>=1.0\n",
        "geopandas==1.0.0\n",
        recorded={"requirements-learning.txt": "a" * 64},
    )
    current["requirements-learning.txt"] = "b" * 64
    verdict = mod.classify_drift(pinned, recorded, requirements, current, exempt)
    rules = {entry["rule"] for entry in verdict["errors"]}
    assert "R5" in rules


def test_r5_ne_declenche_pas_quand_les_empreintes_sont_conformes() -> None:
    pinned, recorded, requirements, current, exempt = _fixture(
        "geopandas>=1.0\n",
        "geopandas==1.0.0\n",
        recorded={"requirements-learning.txt": "a" * 64},
    )
    verdict = mod.classify_drift(pinned, recorded, requirements, current, exempt)
    rules = {entry["rule"] for entry in verdict["errors"]}
    assert "R5" not in rules


def test_r6_nomme_les_exigences_non_epinglees() -> None:
    """Une exigence sans epinglage : l'image ne l'installera pas."""
    pinned, recorded, requirements, current, exempt = _fixture(
        "geopandas>=1.0\nshapely>=2.0\n",
        "geopandas==1.0.0\n",
        recorded={"requirements-learning.txt": "a" * 64},
    )
    verdict = mod.classify_drift(pinned, recorded, requirements, current, exempt)
    errors = [entry for entry in verdict["errors"] if entry["rule"] == "R6"]
    assert errors, verdict
    assert "shapely" in errors[0]["detail"]
    assert "geopandas" not in errors[0]["detail"]


def test_r6_ignore_les_paquets_installes_par_un_pas_separe(tmp_path: Path) -> None:
    """`pip_installed` est absent du verrou par construction : pas R6."""
    policy_path = tmp_path / "learning_image_policy.json"
    policy_path.write_text(
        json.dumps(
            {
                "pip_installed": [
                    {"package": "python-constraint", "motif": "sdist non PEP 625"},
                ],
                "exclude": [{"package": "pyphi", "motif": "requires-python <3.10"}],
            }
        ),
        encoding="utf-8",
    )
    exempt = mod._policy_exemptions(policy_path)
    assert exempt == {"python-constraint", "pyphi"}
    pinned, recorded, requirements, current, _ = _fixture(
        "python-constraint>=1.4.0\n",
        "",
        recorded={"requirements-learning.txt": "a" * 64},
    )
    verdict = mod.classify_drift(pinned, recorded, requirements, current, exempt)
    rules = {entry["rule"] for entry in verdict["errors"]}
    assert "R6" not in rules


def test_r7_signale_un_epinglage_contredit() -> None:
    """Le `.txt` exige une version, le verrou en epingle une autre."""
    pinned, recorded, requirements, current, exempt = _fixture(
        "agent-framework-core==1.26.0\n",
        "agent-framework-core==1.25.0\n",
        recorded={"requirements-learning.txt": "a" * 64},
    )
    verdict = mod.classify_drift(pinned, recorded, requirements, current, exempt)
    errors = [entry for entry in verdict["errors"] if entry["rule"] == "R7"]
    assert errors, verdict
    assert "1.26.0" in errors[0]["detail"]
    assert "1.25.0" in errors[0]["detail"]


def test_un_verrou_sans_empreintes_bloque_le_verdict() -> None:
    """Un verrou qui ne declare pas ses sources n'est compare a rien : il bloque.

    L'absence d'empreinte est une **verification absente**, pas une
    verification reussie : le generateur du depot (`check_lock`) tranche
    deja dans ce sens. C'est l'arbitrage « note ou erreur » de la revue
    NanoClaw du 2026-12-17, tranche en faveur de l'erreur.
    """
    pinned, recorded, requirements, current, exempt = _fixture(
        "geopandas>=1.0\n", "geopandas==1.0.0\n", recorded=None
    )
    verdict = mod.classify_drift(pinned, recorded, requirements, current, exempt)
    rules = {entry["rule"] for entry in verdict["errors"]}
    assert "N3" in rules
    assert verdict["warnings"] == []


def test_la_derive_se_measure_de_bout_en_bout_sur_un_dossier_temporaire(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Temoin de bout en bout : sources, verrou et policy ecrits sur disque.

    Les racines de sources et la policy sont remplacees par des chemins
    temporaires : le test ne lit aucun fichier du depot.
    """
    source_dir = tmp_path / "notebook-runner"
    source_dir.mkdir()
    requirements_path = source_dir / "requirements-learning.txt"
    requirements_path.write_text("geopandas>=1.0\nshapely>=2.0\n", encoding="utf-8")

    policy_path = source_dir / "learning_image_policy.json"
    policy_path.write_text("{}", encoding="utf-8")

    digest = mod._sha256_of_file(requirements_path)
    lock_path = tmp_path / "lock.txt"
    lock_path.write_text(
        f"# requirements-learning.txt sha256 : {digest}\n"
        "geopandas==1.0.0\n",
        encoding="utf-8",
    )

    monkeypatch.setattr(mod, "SOURCE_ROOTS", {"requirements-learning.txt": source_dir})
    monkeypatch.setattr(mod, "DEFAULT_POLICY", policy_path)

    lock_text = lock_path.read_text(encoding="utf-8")
    verdict = mod._drift_verdict(lock_text, mod.parse_lock(lock_text))
    rules = {entry["rule"] for entry in verdict["errors"]}
    assert "R5" not in rules
    assert "R6" in rules
    r6 = [entry for entry in verdict["errors"] if entry["rule"] == "R6"][0]
    assert "shapely" in r6["detail"]


def test_le_verrou_commite_enregistre_les_empreintes_de_ces_deux_sources() -> None:
    """Le contrat « le verrou est la projection de ses sources » est ecrit."""
    lock = mod.DEFAULT_LOCK
    assert lock.is_file(), f"verrou absent : {lock}"
    recorded = mod.parse_recorded_fingerprints(lock.read_text(encoding="utf-8"))
    assert "requirements-learning.txt" in recorded
    assert "manifeste-dependances.json" in recorded


def test_le_verdict_de_derive_du_verrou_commite_est_calcule() -> None:
    """Le verdict de derive est calcule sur le verrou commite.

    Le contenu du verdict (KO ou pas) depend de l'etat du depot et change
    quand le verrou est regenere : le test ne l'assert pas. Il verifie que
    la lecture a lieu et que chaque entree porte ses trois champs.
    """
    lock = mod.DEFAULT_LOCK
    pinned = mod.parse_lock(lock.read_text(encoding="utf-8"))
    verdict = mod._drift_verdict(lock.read_text(encoding="utf-8"), pinned)
    assert set(verdict) == {"errors", "warnings", "notes"}
    for entry in verdict["errors"] + verdict["warnings"] + verdict["notes"]:
        assert entry["rule"] and entry["summary"] and entry["detail"]


def test_un_verrou_sans_empreintes_declenche_l_entree_qui_le_dit() -> None:
    """Une en-tete absent ou mal forme : l'etat n'est pas verifie, il bloque.

    Le garde compare le verrou a ses sources **par les empreintes qu'il
    enregistre**. S'il n'en enregistre aucune, il n'a rien a comparer : le
    verdict de derive ne peut pas etre etabli. L'entree N3 le dit, dans les
    deux cas d'en-tete (absente, ou presente mais mal formee), et elle
    **bloque** : un `OK` lairait lire une verification absente comme une
    verification reussie.
    """
    for entete in (
        "# requirements-learning.txt\ngeopandas==1.0.0\n",
        "# requirements-learning.txt sha256 : pas-un-empreinte\ngeopandas==1.0.0\n",
    ):
        verdict = mod._drift_verdict(entete, {})
        assert verdict["warnings"] == []
        rules = {entree["rule"] for entree in verdict["errors"]}
        assert "N3" in rules, f"l'entree N3 manque pour l'en-tete {entete!r}"
        entree = [e for e in verdict["errors"] if e["rule"] == "N3"][0]
        assert "n'est donc pas mesuree" in entree["detail"]


# --- Les formes que la revue NanoClaw du 2026-12-17 a signalees ---------


def test_r7_signale_un_epinglage_hors_des_bornes() -> None:
    """Les bornes du fichier d'exigences contraignent l'epinglage du verrou.

    R7 ne voyait que les `==` (5 exigences sur 107) : `numpy>=1.24,<2.0`
    face a `numpy==2.1.0` ne produisait aucune regle. La comparaison porte
    maintenant sur toutes les formes de specificateur.
    """
    pinned, recorded, requirements, current, exempt = _fixture(
        "numpy>=1.24,<2.0\n", "numpy==2.1.0\n", recorded={"requirements-learning.txt": "a" * 64}
    )
    verdict = mod.classify_drift(pinned, recorded, requirements, current, exempt)
    errors = [entry for entry in verdict["errors"] if entry["rule"] == "R7"]
    assert errors, verdict
    assert ">=1.24,<2.0" in errors[0]["detail"]
    assert "2.1.0" in errors[0]["detail"]


def test_r7_accepte_un_epinglage_dans_les_bornes() -> None:
    """Le cas nominal des bornes : l'epinglage les respecte, aucune regle."""
    pinned, recorded, requirements, current, exempt = _fixture(
        "numpy>=1.24,<2.0\n", "numpy==1.26.0\n", recorded={"requirements-learning.txt": "a" * 64}
    )
    verdict = mod.classify_drift(pinned, recorded, requirements, current, exempt)
    errors = [entry for entry in verdict["errors"] if entry["rule"] == "R7"]
    assert not errors, verdict


def test_une_exigence_avec_extras_n_est_pas_invisible() -> None:
    """Les **extras** sont un decor du nom : le paquet reste lisible.

    `eth-tester[py-evm]>=0.13.0b1` etait une ligne non lue : R6 ne la
    voyait pas, l'exigence etait invisible pour la regle.
    """
    requirements, unread = mod.parse_requirements_report(
        "eth-tester[py-evm]>=0.13.0b1\n"
    )
    assert unread == []
    assert requirements["eth-tester"] == ">=0.13.0b1"


def test_une_ligne_non_lue_bloque_le_verdict() -> None:
    """Une ligne que le parseur ne lit pas : R6 n'est pas mesuree sur elle.

    C'est le cas muet : une exigence invisible ne peut pas etre declaree
    satisfaite.
    """
    pinned, recorded, requirements, current, exempt = _fixture(
        "werkzeug==3.1.9\n", "werkzeug==3.1.9\n", recorded={"requirements-learning.txt": "a" * 64}
    )
    verdict = mod.classify_drift(
        pinned,
        recorded,
        requirements,
        current,
        exempt,
        unread=("eth-tester[py-evm]>=0.13.0b1",),
    )
    errors = [entry for entry in verdict["errors"] if entry["rule"] == "R6"]
    assert errors, verdict
    assert "eth-tester" in errors[0]["detail"]


def test_une_source_introuvable_bloque_le_verdict() -> None:
    """Une source declaree introuvable : la derive n'est pas mesurable -> KO."""
    pinned, recorded, requirements, current, exempt = _fixture(
        "werkzeug==3.1.9\n", "werkzeug==3.1.9\n", recorded={"requirements-learning.txt": "a" * 64}
    )
    verdict = mod.classify_drift(pinned, recorded, requirements, {}, exempt)
    errors = [entry for entry in verdict["errors"] if entry["rule"] == "R5"]
    assert errors, verdict
    assert "introuvable" in errors[0]["summary"]


def test_une_politique_non_lue_est_nommee(tmp_path: Path) -> None:
    """La politique de l'image fait partie du verdict : si elle n'est pas lue, on le dit."""
    assert mod._policy_illisible(tmp_path / "politique-absente.json") is True
    malformee = tmp_path / "politique.json"
    malformee.write_text("{pas-du-json", encoding="utf-8")
    assert mod._policy_illisible(malformee) is True
    lisible = tmp_path / "politique-ok.json"
    lisible.write_text("{}", encoding="utf-8")
    assert mod._policy_illisible(lisible) is False
