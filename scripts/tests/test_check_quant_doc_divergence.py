"""Tests de l'organe doc <-> quantification réelle (#23252).

Un test par verdict, et deux tests de non-régression payés par la mesure :

- le cas fondateur (`tts-fishaudio` : `NF4` dans les commentaires, `--half` dans la
  commande) doit rendre `DIVERGENT-HEAVIER` — un organe qui lit le fichier entier
  rendrait `nf4` et donc l'inverse ;
- `UNKNOWN` ne doit jamais être compté comme `OK`, et ne doit pas faire échouer la
  sortie (advisory).
"""
from __future__ import annotations

import importlib.util
import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

_MODULE_PATH = Path(__file__).resolve().parents[1] / "genai-stack" / "check_quant_doc_divergence.py"
_spec = importlib.util.spec_from_file_location("check_quant_doc_divergence", _MODULE_PATH)
assert _spec and _spec.loader
organ = importlib.util.module_from_spec(_spec)
sys.modules["check_quant_doc_divergence"] = organ
_spec.loader.exec_module(organ)


# ------------------------------------------------------------------ classement


@pytest.mark.parametrize(
    "text,expected",
    [
        ("--half", "fp16"),
        ("BnB 4-bit NF4", "nf4"),
        ("load_in_4bit", "nf4"),
        ("int8_float16", "int8"),
        ("bfloat16 (fp8 opt via VLLM_QUANTIZATION=fp8)", "bf16"),
        ("xformers fp16", "fp16"),
        ("float32", "fp32"),
        ("aucune indication", "unknown"),
    ],
)
def test_classify(text: str, expected: str) -> None:
    assert organ.classify(text)[0] == expected


def test_classify_par_position_pas_par_priorite_de_table() -> None:
    """`bfloat16 (fp8 opt)` annonce du bf16 dont le fp8 est une option."""
    assert organ.classify("bfloat16 (fp8 opt)")[0] == "bf16"
    assert organ.classify("fp8 fallback, bfloat16 par defaut")[0] == "fp8"


# ---------------------------------------------------------------- lecture YAML


def test_strip_comments_ignore_les_commentaires_mais_garde_les_diese_guillemetes() -> None:
    raw = "# image bnb4 historique\nkey: value  # fp16 en fait\npass: \"a#b\"\n"
    out = organ.strip_comments(raw)
    assert "bnb4" not in out
    assert "fp16" not in out
    assert '"a#b"' in out


def test_effective_blocks_lit_la_commande_imbriquee_et_ignore_l_entete() -> None:
    """Le cas fondateur : NF4 dans l'en-tete commente, --half dans la commande."""
    compose = (
        "# FishAudio S2-Pro - official snapshot, fp16 (--half) on GPU1\n"
        "#   - The former custom image ...-bnb4 (~5GB VRAM), checkpoints/s2-pro-bnb4/\n"
        "services:\n"
        "  tts-fishaudio:\n"
        "    image: fishaudio/fish-speech:latest\n"
        "    command:\n"
        "      - --listen\n"
        "      - 0.0.0.0:8080\n"
        "      - --half\n"
        "    ports:\n"
        "      - 8080:8080\n"
    )
    blocks = organ.effective_blocks(compose)
    assert "--half" in blocks
    assert "bnb4" not in blocks.lower()
    assert "ports" not in blocks
    assert organ.classify(blocks)[0] == "fp16"


def test_effective_blocks_ne_prend_pas_les_cles_voisines() -> None:
    compose = (
        "services:\n"
        "  s:\n"
        "    image: x:fp8\n"
        "    command: [\"python\", \"run.py\", \"--dtype\", \"bfloat16\"]\n"
        "    environment:\n"
        "      - MODEL=x\n"
    )
    blocks = organ.effective_blocks(compose)
    assert organ.classify(blocks)[0] == "bf16"
    assert "image" not in blocks


# --------------------------------------------------------------------- doc


def test_parse_doc_lit_les_lignes_de_la_table() -> None:
    doc = (
        "# Doc\n"
        "### Quantization Settings per Service\n"
        "\n"
        "| Service | Hote | Model | Quantization | Idle VRAM |\n"
        "|---------|------|-------|-------------|-----------|\n"
        "| tts-fishaudio | po-2023 | S2-Pro | BnB 4-bit NF4 | ~5 GB |\n"
        "| whisper-api | po-2023 | large | int8_float16 | ~4 GB |\n"
        "\n"
        "### Section suivante\n"
        "| a | b | c | d | e |\n"
    )
    rows = organ.parse_doc(doc)
    assert [r["service"] for r in rows] == ["tts-fishaudio", "whisper-api"]
    assert rows[0]["declared"] == "BnB 4-bit NF4"
    assert rows[0]["idle_vram"] == "~5 GB"


# ------------------------------------------------------------------ verdicts


def _make_repo(tmp_path: Path, services: dict[str, str], doc_rows: str) -> Path:
    (tmp_path / "docs" / "genai").mkdir(parents=True)
    (tmp_path / "docs" / "genai" / "genai-services.md").write_text(
        "### Quantization Settings per Service\n\n"
        "| Service | Hote | Model | Quantization | Idle VRAM |\n"
        "|---|---|---|---|---|\n" + doc_rows,
        encoding="utf-8",
    )
    for name, compose in services.items():
        d = tmp_path / "docker-configurations" / "services" / name
        d.mkdir(parents=True)
        (d / "docker-compose.yml").write_text(compose, encoding="utf-8")
    return tmp_path


def _verdicts(repo: Path) -> dict[str, str]:
    findings = organ.evaluate(organ.Loader(repo))
    return {f["service"]: f["verdict"] for f in findings}


def test_verdict_divergence_lourde_et_ok(tmp_path: Path) -> None:
    repo = _make_repo(
        tmp_path,
        {
            "tts-fishaudio": "services:\n  s:\n    command:\n      - --half\n",
            "whisper-api": "services:\n  s:\n    environment:\n      - COMPUTE_TYPE=int8_float16\n",
        },
        "| tts-fishaudio | po-2023 | S2 | BnB 4-bit NF4 | ~5 GB |\n"
        "| whisper-api | po-2023 | large | int8_float16 | ~4 GB |\n",
    )
    v = _verdicts(repo)
    assert v["tts-fishaudio"] == "DIVERGENT-HEAVIER"
    assert v["whisper-api"] == "OK"


def test_verdict_divergence_legere(tmp_path: Path) -> None:
    repo = _make_repo(
        tmp_path,
        {"svc": "services:\n  s:\n    command:\n      - --load-in-4bit\n"},
        "| svc | po-2023 | m | fp16 | ~4 GB |\n",
    )
    assert _verdicts(repo)["svc"] == "DIVERGENT-LIGHTER"


def test_verdict_unknown_n_est_jamais_ok(tmp_path: Path) -> None:
    repo = _make_repo(
        tmp_path,
        {"svc": "services:\n  s:\n    image: quelquechose\n"},
        "| svc | po-2023 | m | fp16 | ~4 GB |\n",
    )
    findings = organ.evaluate(organ.Loader(repo))
    assert findings[0]["verdict"] == "UNKNOWN"
    # advisory : un UNKNOWN seul ne fait pas echouer l'organe
    assert organ.main(["--repo", str(repo), "--quiet"]) == 0


def test_verdict_orphelin_row_et_orphelin_service(tmp_path: Path) -> None:
    repo = _make_repo(
        tmp_path,
        {
            "fantome": "services:\n  s:\n    command:\n      - --half\n",
            "gpu-absent-de-la-table": (
                "services:\n  s:\n    deploy:\n      resources:\n"
                "        reservations:\n          devices:\n"
                "            - driver: nvidia\n              capabilities: [gpu]\n"
            ),
        },
        "| service-disparu | po-2023 | m | fp16 | ~4 GB |\n",
    )
    v = _verdicts(repo)
    assert v["service-disparu"] == "ORPHAN-ROW"
    assert v["gpu-absent-de-la-table"] == "ORPHAN-SERVICE"
    assert organ.main(["--repo", str(repo), "--quiet"]) == 1


def test_resolution_par_appartenance_evite_un_faux_orphelin(tmp_path: Path) -> None:
    """`tts-kokoro` n'a pas de répertoire homonyme : pas un orphelin pour autant.

    Forme RÉELLE de l'arbre (corrigée le 2026-10-29, revue #23343) : le service
    vit dans `services/tts-multi/` (clé `tts-kokoro:` du compose) et
    `services/tts-api/` ne fait que le **mentionner** (commentaire d'en-tête,
    `DEFAULT_TTS_MODEL=kokoro`). La version précédente de ce test faisait
    déclarer le service par `tts-api` — elle consacrait la fausse prémisse au
    lieu de la mesurer.
    """
    repo = _make_repo(
        tmp_path,
        {"tts-api": "services:\n  api:\n    command:\n      - --half\n",
         "tts-multi": "services:\n  tts-kokoro:\n    build:\n"
                      "      context: ./kokoro\n"},
        "| tts-kokoro | po-2023 | Kokoro | fp16 | ~1 GB |\n",
    )
    hybrid = (repo / "docker-configurations" / "services" / "tts-api"
              / "docker-compose-hybrid.yml")
    hybrid.write_text(
        "# TTS API - Text-to-Speech with Kokoro (Hybrid Configuration)\n"
        "services:\n  api:\n    environment:\n"
        "      - DEFAULT_TTS_MODEL=kokoro\n"
        "      - KOKORO_SERVICE_URL=http://tts-kokoro:8000\n",
        encoding="utf-8",
    )
    findings = organ.evaluate(organ.Loader(repo))
    assert findings[0]["verdict"] != "ORPHAN-ROW"
    assert findings[0]["source"].startswith(
        "docker-configurations/services/tts-multi/")


def test_une_mention_ne_fait_pas_un_proprietaire(tmp_path: Path) -> None:
    """« Mentionner » et « posséder » se distinguent, et c'est le propriétaire
    déclarant qui gagne — même quand son nom vient APRÈS alphabétiquement.

    Sans cette discrimination, `resolve_service` retenait `owners[0]` : sur
    l'arbre réel, `tts-api` (mention) battait `tts-multi` (propriétaire) et
    l'organe lisait la quantification du mauvais compose.
    """
    repo = _make_repo(
        tmp_path,
        {"aaa-mention": "services:\n  api:\n    environment:\n"
                        "      - SERVICE_URL=http://tts-kokoro:8000\n",
         "zzz-owner": "services:\n  tts-kokoro:\n    build:\n"
                      "      context: ./kokoro\n    command:\n"
                      "      - --fp16\n"},
        "| tts-kokoro | po-2023 | Kokoro | fp16 | ~1 GB |\n",
    )
    service_dir, resolution = organ.resolve_service(
        organ.Loader(repo), "tts-kokoro")
    assert service_dir == "zzz-owner", f"resolution={resolution}"
    assert "zzz-owner" in resolution


def test_un_depends_on_n_est_pas_une_declaration(tmp_path: Path) -> None:
    """Contrôle négatif de l'ancre d'indentation : une entrée de `depends_on:`
    nomme un service sans en être le propriétaire."""
    repo = _make_repo(
        tmp_path,
        {"consommateur": "services:\n  front:\n    depends_on:\n"
                         "      tts-kokoro:\n        condition: service_started\n"},
        "| tts-kokoro | po-2023 | Kokoro | fp16 | ~1 GB |\n",
    )
    assert organ.Loader(repo).declares_service("consommateur", "tts-kokoro") is False



def _commit_fixture(repo: Path, quote_path: str = "true") -> None:
    def git(*args: str) -> None:
        subprocess.run(["git", "-C", str(repo), *args], check=True, capture_output=True)

    git("init", "-q")
    git("config", "user.email", "test@example.invalid")
    git("config", "user.name", "Test")
    git("config", "commit.gpgsign", "false")
    git("config", "core.quotePath", quote_path)
    git("add", ".")
    git("commit", "-qm", "fixture")
    git("tag", "quant-doc/test")


def _cli(repo: Path, *args: str, encoding: str = "utf-8") -> tuple[int, dict]:
    proc = subprocess.run(
        [sys.executable, str(_MODULE_PATH), "--repo", str(repo), "--json", *args],
        capture_output=True, env={**os.environ, "PYTHONIOENCODING": encoding},
    )
    return proc.returncode, json.loads(proc.stdout.decode(encoding))


@pytest.mark.parametrize("quote_path", ["true", "false"])
@pytest.mark.parametrize(
    "services,rows,subdir,expected",
    [
        ({"café": "services:\n  s:\n    command: --half\n"},
         "| café | h | m | fp16 | 1 |\n", None, ("café", "OK")),
        ({"aaa": "services:\n  s:\n    command: --load-in-4bit # alias\n",
          "zé": "services:\n  alias:\n    command: --half\n"},
         "| alias | h | m | fp16 | 1 |\n", None, ("alias", "OK")),
        ({"aaa": "services:\n  s:\n    command: --load-in-4bit # café\n",
          "zzz": "services:\n  s:\n    command: --half # café\n"},
         "| café | h | m | fp16 | 1 |\n", "café", ("café", "OK")),
        ({"café": "services:\n  s:\n    runtime: nvidia\n"},
         "", None, ("café", "ORPHAN-SERVICE")),
        pytest.param({"tab\tservice": "services:\n  s:\n    runtime: nvidia\n"},
                     "", None, ("tab\tservice", "ORPHAN-SERVICE"),
                     marks=pytest.mark.skipif(os.name == "nt", reason="nom POSIX")),
        pytest.param({"z\t\r\n ": "services:\n  alias:\n    command: --half\n"},
                     "| alias | h | m | fp16 | 1 |\n", None, ("alias", "OK"),
                     marks=pytest.mark.skipif(os.name == "nt", reason="nom POSIX")),
        pytest.param({"z\\ propriétaire": "services:\n  alias:\n    command: --half\n"},
                     "| alias | h | m | fp16 | 1 |\n", None, ("alias", "OK"),
                     marks=pytest.mark.skipif(os.name == "nt", reason="nom POSIX")),
    ],
)
def test_cli_revision_et_arbre_noms_git_cites(
    tmp_path: Path, quote_path: str, services: dict[str, str], rows: str,
    subdir: str | None, expected: tuple[str, str],
) -> None:
    """Les chemins Git cités doivent donner les mêmes résultats que l'arbre."""
    repo = _make_repo(tmp_path, services, rows)
    if subdir:
        path = repo / "docker-configurations" / "services" / "zzz" / subdir
        path.mkdir()
        (path / "file").write_text("present\n", encoding="utf-8")
    _commit_fixture(repo, quote_path)
    tree = _cli(repo)
    revision = _cli(repo, "--as-of", "refs/tags/quant-doc/test")
    assert (expected[0], expected[1]) in {
        (finding["service"], finding["verdict"]) for finding in tree[1]["findings"]
    }
    assert revision == tree
    assert tree[0] == (1 if expected[1] == "ORPHAN-SERVICE" else 0)


@pytest.mark.skipif(os.name == "nt", reason="noms POSIX en octets non UTF-8")
@pytest.mark.parametrize("stdout_encoding", ["utf-8", "cp1252"])
def test_cli_noms_octets_non_utf8_roundtrip(tmp_path: Path, stdout_encoding: str) -> None:
    owner = os.fsdecode(b"owner-\xff")
    orphan = os.fsdecode(b"owner-\xfe")
    repo = _make_repo(
        tmp_path,
        {owner: "services:\n  alias:\n    command: --half\n",
         orphan: "services:\n  s:\n    runtime: nvidia\n"},
        "| alias | h | m | fp16 | 1 |\n",
    )
    _commit_fixture(repo)
    tree = _cli(repo, encoding=stdout_encoding)
    assert _cli(repo, "--as-of", "refs/tags/quant-doc/test", encoding=stdout_encoding) == tree
    assert tree[0] == 1
    findings = {item["service"]: item for item in tree[1]["findings"]}
    assert findings["alias"]["verdict"] == "OK"
    assert os.fsencode(findings["alias"]["source"].split("/")[2]) == b"owner-\xff"
    assert findings[orphan]["verdict"] == "ORPHAN-SERVICE"
    assert os.fsencode(findings[orphan]["service"]) == b"owner-\xfe"


@pytest.mark.parametrize("encoding", ["utf-8", "cp1252"])
def test_cli_json_caractere_hors_cp1252(tmp_path: Path, encoding: str) -> None:
    repo = _make_repo(tmp_path, {}, "| service-😀 | h | m | fp16 | 1 |\n")
    code, result = _cli(repo, encoding=encoding)
    assert code == 1
    assert result["findings"][0]["service"] == "service-😀"
