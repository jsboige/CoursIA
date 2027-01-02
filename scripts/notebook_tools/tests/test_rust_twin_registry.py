"""Registre des jumeaux Rust : lister les absents, ecrire l'entree, cliquet (#34240).

Chaque temoin joue sur un depot FICTIF (carnets, registre des jumeaux, registre
de conformite), jamais sur le corpus : l'organe y est exerce dans les deux cas
de l'issue -- paire existante (ajout de ``rust:``) et paire nouvelle (fiche
creee) -- et le cliquet y est lu contre un depôt git reel en miniature.
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

yaml = pytest.importorskip("yaml")

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import rust_twin_registry as organ  # noqa: E402

SERIE = "MyIA.AI.Notebooks/Serie"
NOTE = ("cote Rust ajoute : cellules portees a la main sur la bibliotheque "
        "standard, format des nombres a l'anglaise (2.0 contre 2,0) ; "
        "l'ecart est mesure cellule par cellule")

FICHE_EXISTANTE = """- name: "Test-04 Existant C#"
  family: Serie
  python: MyIA.AI.Notebooks/Serie/Test-04-Existant-Python.ipynb
  csharp: MyIA.AI.Notebooks/Serie/Test-04-Existant-CSharp.ipynb
  parity_level: native-both
  known_differences:
    - "phrase d'avant"
"""

FICHE_CONFORMITE = """- name: "Test-04 Existant C#"
  family: Serie
  python: MyIA.AI.Notebooks/Serie/Test-04-Existant-Python.ipynb
  rust: MyIA.AI.Notebooks/Serie/Test-04-Existant-Rust.ipynb
  measures: []
"""


def _carnet(chemin: Path, langage: str, code: list[str]) -> None:
    chemin.parent.mkdir(parents=True, exist_ok=True)
    cellules = [{"cell_type": "markdown", "metadata": {}, "source": ["# titre"]}]
    for source in code:
        cellules.append({"cell_type": "code", "execution_count": 1, "metadata": {},
                         "outputs": [], "source": [source]})
    chemin.write_text(json.dumps({
        "cells": cellules,
        "metadata": {"language_info": {"name": langage},
                     "kernelspec": {"name": langage}}}, ensure_ascii=False),
        encoding="utf-8")


def _depot(tmp_path: Path) -> tuple[Path, Path, Path]:
    root = tmp_path / "repo"
    (root / organ.NOTEBOOKS / "Serie").mkdir(parents=True)
    twin = root / "scripts" / "notebook_tools" / "twin_pairs.d"
    conf = root / "scripts" / "notebook_tools" / "rust_conformance.d"
    twin.mkdir(parents=True)
    conf.mkdir(parents=True)
    return root, twin, conf


def _git(root: Path, *args: str) -> None:
    subprocess.run(["git", "-C", str(root), *args], check=True,
                   capture_output=True, timeout=120)


def _deposer(root: Path, message: str) -> str:
    _git(root, "add", "-A")
    _git(root, "commit", "-m", message)
    return subprocess.run(["git", "-C", str(root), "rev-parse", "HEAD"],
                          check=True, capture_output=True, text=True,
                          encoding="utf-8", errors="replace",
                          timeout=60).stdout.strip()


@pytest.fixture
def depot(tmp_path):
    """Un depot miniature : une paire Python/C# inscrite, un carnet Rust absent."""
    root, twin, conf = _depot(tmp_path)
    _carnet(root / f"{SERIE}/Test-04-Existant-Python.ipynb", "python",
            ["import numpy as np", "print(np.linalg.det(np.eye(2)))"])
    _carnet(root / f"{SERIE}/Test-04-Existant-CSharp.ipynb", "csharp",
            ["Console.WriteLine(1);"])
    _carnet(root / f"{SERIE}/Test-04-Existant-Rust.ipynb", "rust",
            ['fn main() { println!("{}", 1); }'])
    (twin / "test-04-existant-c.yaml").write_text(FICHE_EXISTANTE, encoding="utf-8")
    (conf / "test-04-existant-c.yaml").write_text(FICHE_CONFORMITE, encoding="utf-8")
    return root, twin, conf


# ------------------------------------------------------------------ mode list

def test_list_rend_les_absents_avec_leur_geste(depot):
    root, twin, conf = depot
    _carnet(root / f"{SERIE}/Test-09-Orphelin-Rust.ipynb", "rust", ["fn main() {}"])
    _carnet(root / f"{SERIE}/Test-10-Libre-Python.ipynb", "python", ["print(1)"])
    _carnet(root / f"{SERIE}/Test-10-Libre-Rust.ipynb", "rust", ["fn main() {}"])
    rapport = organ.mesurer(root, twin, conf)
    gestes = {item["rust"]: item["action"] for item in rapport["absents"]}
    assert rapport["total"] == 3 and rapport["declares"] == 0
    assert gestes == {
        f"{SERIE}/Test-04-Existant-Rust.ipynb": "add-rust",
        f"{SERIE}/Test-09-Orphelin-Rust.ipynb": "no-python",
        f"{SERIE}/Test-10-Libre-Rust.ipynb": "new-pair",
    }


def test_list_ne_rapporte_pas_un_carnet_declare(depot):
    root, twin, conf = depot
    organ.ecrire(root, f"{SERIE}/Test-04-Existant-Rust.ipynb", NOTE, "test", twin, conf)
    rapport = organ.mesurer(root, twin, conf)
    assert rapport["declares"] == 1 and rapport["absents"] == []


def test_list_sans_carnet_rust_est_un_instrument_muet(tmp_path):
    root, twin, conf = _depot(tmp_path)
    with pytest.raises(organ.InstrumentError):
        organ.mesurer(root, twin, conf)


# ----------------------------------------------------------------- mode write

def test_write_paire_existante_ajoute_rust_sans_toucher_le_reste(depot):
    root, twin, conf = depot
    chemin = twin / "test-04-existant-c.yaml"
    avant = chemin.read_bytes()
    resultat = organ.ecrire(root, f"{SERIE}/Test-04-Existant-Rust.ipynb", NOTE,
                            "test", twin, conf)
    assert resultat["action"] == "add-rust"
    apres = chemin.read_bytes()
    assert len(apres.decode("utf-8").split("\n")) == \
        len(avant.decode("utf-8").split("\n")) + 2  # une ligne `rust:`, une phrase
    entree = yaml.safe_load(apres)[0]
    assert entree["rust"] == f"{SERIE}/Test-04-Existant-Rust.ipynb"
    assert entree["known_differences"] == ["phrase d'avant", NOTE]
    for cle in ("name", "family", "python", "csharp", "parity_level"):
        assert entree[cle] == yaml.safe_load(avant)[0][cle]


def test_write_paire_existante_est_idempotent(depot):
    root, twin, conf = depot
    rust = f"{SERIE}/Test-04-Existant-Rust.ipynb"
    organ.ecrire(root, rust, NOTE, "test", twin, conf)
    etat = (twin / "test-04-existant-c.yaml").read_bytes()
    assert organ.ecrire(root, rust, NOTE, "test", twin, conf)["action"] == "deja-declare"
    assert (twin / "test-04-existant-c.yaml").read_bytes() == etat


def test_write_essai_a_blanc_paire_existante_rend_zero_sans_ecrire(depot):
    """--dry-run sur une paire existante : la fiche patchee est comparee en
    memoire, le code de retour est 0 et le fichier reste identique a l'octet."""
    root, twin, conf = depot
    chemin = twin / "test-04-existant-c.yaml"
    avant = chemin.read_bytes()
    rc = _cli(root, twin, conf, "write", "--rust",
              f"{SERIE}/Test-04-Existant-Rust.ipynb", "--note", NOTE, "--dry-run")
    assert rc == organ.RC_OK
    assert chemin.read_bytes() == avant


FICHE_AVEC_MOTEURS = """- name: "Test-05 Moteurs C#"
  family: Serie
  python: MyIA.AI.Notebooks/Serie/Test-05-Moteurs-Python.ipynb
  csharp: MyIA.AI.Notebooks/Serie/Test-05-Moteurs-CSharp.ipynb
  parity_level: semantic
  known_differences:
    - "phrase d'avant"
  engines:
    python: {"engine": "numpy", "entry": "numpy.linalg.det"}
    csharp: {"engine": "System.Linq", "entry": "System.Linq.Enumerable"}
  implementation_independence: distinct-engines
"""


def _depot_moteurs(tmp_path: Path, code_rust: list[str] | None = None
                   ) -> tuple[Path, Path, Path]:
    """Une paire Python/C# inscrite avec un bloc `engines:`, un carnet Rust absent."""
    root, twin, conf = _depot(tmp_path)
    _carnet(root / f"{SERIE}/Test-05-Moteurs-Python.ipynb", "python",
            ["import numpy as np", "print(np.linalg.det(np.eye(2)))"])
    _carnet(root / f"{SERIE}/Test-05-Moteurs-CSharp.ipynb", "csharp",
            ["Console.WriteLine(1);"])
    _carnet(root / f"{SERIE}/Test-05-Moteurs-Rust.ipynb", "rust",
            code_rust or [':dep serde = "1"', "fn main() { let _ = serde::de::Error; }"])
    (twin / "test-05-moteurs-c.yaml").write_text(FICHE_AVEC_MOTEURS, encoding="utf-8")
    return root, twin, conf


def test_write_ajoute_engines_rust_et_la_fiche_passe_le_schema(tmp_path):
    """Une fiche qui porte `engines:` recoit `engines.rust`, moteur lu dans le
    carnet comme pour une paire neuve, et passe le controle de schema."""
    root, twin, conf = _depot_moteurs(tmp_path)
    resultat = organ.ecrire(root, f"{SERIE}/Test-05-Moteurs-Rust.ipynb", NOTE,
                            "test", twin, conf)
    assert resultat["action"] == "add-rust"
    entree = yaml.safe_load(
        (twin / "test-05-moteurs-c.yaml").read_text(encoding="utf-8"))[0]
    assert entree["rust"] == f"{SERIE}/Test-05-Moteurs-Rust.ipynb"
    assert entree["engines"]["rust"] == {"engine": "serde",
                                         "entry": "serde::de::Error"}
    assert organ.twin_parity_base.erreurs_moteurs(entree) == []
    assert organ._fiche_conforme(entree) == []


def test_write_refuse_quand_engines_rust_ne_peut_pas_etre_ecrit(tmp_path):
    """Bloc `engines:` inline : l'organe refuse et nomme la ligne a ajouter."""
    root, twin, conf = _depot_moteurs(tmp_path)
    chemin = twin / "test-05-moteurs-c.yaml"
    inline = FICHE_AVEC_MOTEURS.replace(
        '  engines:\n'
        '    python: {"engine": "numpy", "entry": "numpy.linalg.det"}\n'
        '    csharp: {"engine": "System.Linq", "entry": "System.Linq.Enumerable"}\n',
        '  engines: {python: {"engine": "numpy", "entry": "numpy.linalg.det"}, '
        'csharp: {"engine": "System.Linq", "entry": "System.Linq.Enumerable"}}\n')
    assert inline != FICHE_AVEC_MOTEURS
    chemin.write_text(inline, encoding="utf-8")
    avant = chemin.read_bytes()
    with pytest.raises(organ.Refus, match="ajouter a la main la ligne"):
        organ.ecrire(root, f"{SERIE}/Test-05-Moteurs-Rust.ipynb", NOTE,
                     "test", twin, conf)
    assert chemin.read_bytes() == avant


CRATE_TIRET = [':dep num-rational = "0.4"', "use num_rational::Ratio;",
               "fn main() { let _ = Ratio::new(1, 3); }"]


def test_write_ajoute_engines_rust_d_une_crate_a_tiret_sans_la_tronquer(tmp_path):
    """Une crate a tiret (`num-rational`, ecrite `num_rational` dans le code) : la
    fiche existante recoit son nom entier et le chemin reellement utilise."""
    root, twin, conf = _depot_moteurs(tmp_path, CRATE_TIRET)
    organ.ecrire(root, f"{SERIE}/Test-05-Moteurs-Rust.ipynb", NOTE, "test", twin, conf)
    entree = yaml.safe_load(
        (twin / "test-05-moteurs-c.yaml").read_text(encoding="utf-8"))[0]
    assert entree["engines"]["rust"] == {"engine": "num-rational",
                                         "entry": "num_rational::Ratio"}
    assert organ._fiche_conforme(entree) == []


def test_write_nomme_le_conflit_engines_rust_sans_cote_rust(tmp_path):
    """`engines.rust` deja ecrit alors que la cle `rust:` de premier niveau manque :
    l'organe refuse, nomme ce conflit et n'ecrase pas la valeur existante."""
    root, twin, conf = _depot_moteurs(tmp_path)
    chemin = twin / "test-05-moteurs-c.yaml"
    sans_cote = FICHE_AVEC_MOTEURS.replace(
        '    csharp: {"engine": "System.Linq", "entry": "System.Linq.Enumerable"}\n',
        '    csharp: {"engine": "System.Linq", "entry": "System.Linq.Enumerable"}\n'
        '    rust: {"engine": "serde", "entry": "serde_json::Value"}\n')
    assert sans_cote != FICHE_AVEC_MOTEURS
    chemin.write_text(sans_cote, encoding="utf-8")
    avant = chemin.read_bytes()
    with pytest.raises(organ.Refus,
                       match="porte deja `engines.rust` sans la cle `rust:`"):
        organ.ecrire(root, f"{SERIE}/Test-05-Moteurs-Rust.ipynb", NOTE,
                     "test", twin, conf)
    assert chemin.read_bytes() == avant


def test_write_nomme_la_valeur_lue_quand_le_schema_refuse(tmp_path):
    """La valeur lue (deux crates cote Rust) casse un `same-engine` de la fiche :
    l'organe refuse avant d'ecrire et nomme la valeur lue, geste a la main."""
    root, twin, conf = _depot_moteurs(tmp_path)
    chemin = twin / "test-05-moteurs-c.yaml"
    meme_moteur = FICHE_AVEC_MOTEURS.replace(
        'python: {"engine": "numpy", "entry": "numpy.linalg.det"}',
        'python: {"engine": "z3", "entry": "z3.Solver"}').replace(
        'csharp: {"engine": "System.Linq", "entry": "System.Linq.Enumerable"}',
        'csharp: {"engine": "z3", "entry": "z3.Context"}').replace(
        "implementation_independence: distinct-engines",
        "implementation_independence: same-engine")
    assert meme_moteur != FICHE_AVEC_MOTEURS
    chemin.write_text(meme_moteur, encoding="utf-8")
    avant = chemin.read_bytes()
    _carnet(root / f"{SERIE}/Test-05-Moteurs-Rust.ipynb", "rust",
            [':dep z3 = "0.12"', ':dep z3-sys = "0.8"',
             'fn main() { z3::set_global_param("x", "1"); z3_sys::Z3_get_version(); }'])
    with pytest.raises(organ.Refus, match="same-engine.*lu dans le carnet"):
        organ.ecrire(root, f"{SERIE}/Test-05-Moteurs-Rust.ipynb", NOTE,
                     "test", twin, conf)
    assert chemin.read_bytes() == avant


def test_write_paire_nouvelle_cree_une_fiche_conforme(tmp_path):
    root, twin, conf = _depot(tmp_path)
    _carnet(root / f"{SERIE}/Test-10-Libre-Python.ipynb", "python",
            ["import numpy as np", "print(np.eye(2))"])
    _carnet(root / f"{SERIE}/Test-10-Libre-Rust.ipynb", "rust",
            [':dep serde = "1"', "fn main() { let _ = serde::de::Error; }"])
    (conf / "test-10-libre.yaml").write_text(
        '- name: "Test-10 Libre"\n  family: Serie\n'
        f'  python: {SERIE}/Test-10-Libre-Python.ipynb\n'
        f'  rust: {SERIE}/Test-10-Libre-Rust.ipynb\n  measures: []\n',
        encoding="utf-8")
    resultat = organ.ecrire(root, f"{SERIE}/Test-10-Libre-Rust.ipynb", NOTE,
                            "test", twin, conf)
    assert resultat["action"] == "new-pair"
    # La fiche neuve est ecrite A PLAT dans le registre : c'est la forme que
    # la garde d'integrite du depot exige pour toute entree
    # (`test_one_file_per_pair_and_slug_roundtrip`).
    assert Path(resultat["fiche"]) == twin / "test-10-libre.yaml"
    entree = yaml.safe_load(Path(resultat["fiche"]).read_text(encoding="utf-8"))[0]
    assert organ.twin_parity_base.erreurs_entree_nouvelle(entree) == []
    assert organ.twin_parity_base.erreurs_moteurs(entree) == []
    organ.twin_parity_base.cotes_declarees(entree)
    # Les moteurs se lisent DANS les carnets, jamais dans la prose du registre.
    assert entree["engines"]["python"]["engine"] == "numpy"
    assert entree["engines"]["rust"]["engine"] == "serde"
    assert entree["implementation_independence"] == "distinct-engines"


def test_write_paire_nouvelle_lit_une_crate_a_tiret_sans_la_tronquer(tmp_path):
    """Paire neuve : meme lecture -- le moteur est le nom entier de la crate."""
    root, twin, conf = _depot(tmp_path)
    _carnet(root / f"{SERIE}/Test-10-Libre-Python.ipynb", "python",
            ["from fractions import Fraction", "print(Fraction(1, 3))"])
    _carnet(root / f"{SERIE}/Test-10-Libre-Rust.ipynb", "rust", CRATE_TIRET)
    (conf / "test-10-libre.yaml").write_text(
        '- name: "Test-10 Libre"\n  family: Serie\n'
        f'  python: {SERIE}/Test-10-Libre-Python.ipynb\n'
        f'  rust: {SERIE}/Test-10-Libre-Rust.ipynb\n  measures: []\n',
        encoding="utf-8")
    resultat = organ.ecrire(root, f"{SERIE}/Test-10-Libre-Rust.ipynb", NOTE,
                            "test", twin, conf)
    entree = yaml.safe_load(Path(resultat["fiche"]).read_text(encoding="utf-8"))[0]
    assert entree["engines"]["rust"] == {"engine": "num-rational",
                                         "entry": "num_rational::Ratio"}
    assert organ.twin_parity_base.erreurs_moteurs(entree) == []


def test_write_ne_duplique_pas_une_fiche_deja_miroir(depot):
    """Une fiche deja presente sous une disposition miroir reste la SEULE fiche
    de sa paire : l'organe la complete sur place, il n'en cree pas une seconde
    a plat (la garde d'integrite compte un fichier par paire)."""
    root, twin, conf = depot
    _carnet(root / f"{SERIE}/Test-11-Miroir-Python.ipynb", "python", ["print(1)"])
    _carnet(root / f"{SERIE}/Test-11-Miroir-Rust.ipynb", "rust", ["fn main() {}"])
    (conf / "test-11-miroir.yaml").write_text(
        '- name: "Test-11 Miroir"\n  family: Serie\n'
        f'  python: {SERIE}/Test-11-Miroir-Python.ipynb\n'
        f'  rust: {SERIE}/Test-11-Miroir-Rust.ipynb\n  measures: []\n',
        encoding="utf-8")
    miroir = twin / "Serie" / "test-11-miroir.yaml"
    miroir.parent.mkdir(parents=True)
    miroir.write_text(
        '- name: "Test-11 Miroir"\n  family: Serie\n'
        f'  python: {SERIE}/Test-11-Miroir-Python.ipynb\n'
        '  csharp: MyIA.AI.Notebooks/Serie/Test-11-Miroir-CSharp.ipynb\n'
        '  parity_level: semantic\n', encoding="utf-8")
    resultat = organ.ecrire(root, f"{SERIE}/Test-11-Miroir-Rust.ipynb", NOTE,
                            "test", twin, conf)
    assert resultat["action"] == "add-rust"
    assert Path(resultat["fiche"]) == miroir
    assert not (twin / "test-11-miroir.yaml").exists()


def test_write_sans_phrase_n_ecrit_rien_et_propose(depot, capsys):
    root, twin, conf = depot
    chemin = twin / "test-04-existant-c.yaml"
    avant = chemin.read_bytes()
    rc = _cli(root, twin, conf, "write",
              "--rust", f"{SERIE}/Test-04-Existant-Rust.ipynb")
    assert rc == organ.RC_INSTRUMENT
    assert chemin.read_bytes() == avant
    assert "Proposition mesuree" in capsys.readouterr().out


def test_write_refuse_une_phrase_trop_courte(depot):
    root, twin, conf = depot
    with pytest.raises(organ.Refus):
        organ.ecrire(root, f"{SERIE}/Test-04-Existant-Rust.ipynb", "trop courte",
                     "test", twin, conf)
    assert "rust" not in yaml.safe_load(
        (twin / "test-04-existant-c.yaml").read_text(encoding="utf-8"))[0]


def test_write_refuse_deux_fiches_pour_un_meme_jumeau(depot):
    root, twin, conf = depot
    (twin / "test-04-existant-c-2.yaml").write_text(FICHE_EXISTANTE, encoding="utf-8")
    with pytest.raises(organ.Refus):
        organ.ecrire(root, f"{SERIE}/Test-04-Existant-Rust.ipynb", NOTE,
                     "test", twin, conf)


# ----------------------------------------------------------------- moteurs

def test_moteurs_lus_dans_le_code():
    rust = organ.moteurs_du_code("rust", ':dep plotters = "0.3"\n:dep myia_nb = { path = "x" }\n'
                                 'fn main() { plotters::chart::Chart; }')
    assert rust["engine"] == "plotters" and rust["entry"].startswith("plotters::")
    # Le noyau Rust se declare "Rust" (casse du noyau, pas du code) : la
    # detection ne doit pas dependre de la casse du nom de noyau.
    std = organ.moteurs_du_code("Rust", "fn main() { println!(\"x\"); }")
    assert std["engine"] == organ.MOTEUR_STD["rust"]
    py = organ.moteurs_du_code("python", "import os\nfrom collections import defaultdict\n"
                               "import numpy as np\nprint(np.zeros(2))")
    assert py["engine"] == "numpy" and py["entry"].startswith("numpy.")


def test_moteurs_le_noyau_dotnet_csharp_ouvre_la_branche_csharp():
    """Un carnet C# sans `language_info` porte le nom de noyau `.net-csharp` :
    ce nom doit ouvrir la branche C#. Sinon l'organe lui attribue le moteur
    Python -- 19 carnets du depot etaient lus ainsi (#36564)."""
    src = 'Console.WriteLine("bonjour");\n'
    assert organ.moteurs_du_code(".net-csharp", src)["engine"] == organ.MOTEUR_STD["csharp"]
    assert organ.moteurs_du_code("dotnet", src)["engine"] == organ.MOTEUR_STD["csharp"]
    # Le noyau F# n'est pas C# : il ne doit pas ouvrir la branche .NET.
    assert organ.moteurs_du_code(".net-fsharp", src)["engine"] == organ.MOTEUR_STD["python"]


def test_faits_carnet_sans_language_info_lit_le_nom_de_noyau(tmp_path):
    """Le langage est lu dans `language_info`, puis dans le nom de noyau : un
    carnet C# sans `language_info` est un carnet C#, pas un carnet Python."""
    chemin = tmp_path / "Test-01-CSharp.ipynb"
    chemin.write_text(json.dumps({
        "cells": [{"cell_type": "code", "execution_count": 1, "metadata": {},
                   "outputs": [], "source": ['Console.WriteLine("x");']}],
        "metadata": {"kernelspec": {"name": ".net-csharp", "display_name": ".NET (C#)"}},
    }, ensure_ascii=False), encoding="utf-8")
    faits = organ.faits_carnet(chemin)
    assert faits["langage"] == ".net-csharp"
    assert faits["moteurs"]["engine"] == organ.MOTEUR_STD["csharp"]


def test_moteurs_le_nom_du_paquet_ne_porte_pas_la_virgule_de_vers():
    """`#r "nuget: MathNet.Numerics, 5.0.0"` nomme le paquet `MathNet.Numerics` :
    la virgule de la version ne doit pas rester dans la valeur du moteur."""
    src = '#r "nuget: MathNet.Numerics, 5.0.0"\n#r "nuget: Google.OrTools; 9.8"\n'
    csharp = organ.moteurs_du_code(".net-csharp", src)
    assert csharp["crates"] == ["Google.OrTools", "MathNet.Numerics"]
    assert csharp["engine"] == "Google.OrTools, MathNet.Numerics"


def test_moteurs_les_crates_a_tiret_sont_lues_entieres():
    """Une crate a tiret (`num-rational`) s'ecrit `num_rational` dans le code : ni
    le moteur ni le point d'entree ne se tronquent a `num`."""
    code = (':dep num-rational = "0.4"\n:dep plotters = "0.3"\n'
            'use num_rational::Ratio;\nfn main() { let _ = Ratio::new(1, 3); }')
    rust = organ.moteurs_du_code("rust", code)
    assert rust["crates"] == ["num-rational", "plotters"]
    assert rust["engine"] == "num-rational, plotters"
    assert rust["entry"] == "num_rational::Ratio, plotters"


# ----------------------------------------------------------------- cliquet

def _cli(root: Path, twin: Path, conf: Path, *apres: str) -> int:
    """L'organe en ligne de commande, sur les registres du depot fictif."""
    return organ.main(["--repo-root", str(root), "--registry", str(twin),
                       "--conformance-registry", str(conf), *apres])


def _init_git(root: Path) -> str:
    _git(root, "init", "-q")
    _git(root, "config", "user.email", "test@example.invalid")
    _git(root, "config", "user.name", "test")
    _git(root, "config", "commit.gpgsign", "false")
    (root / "README.md").write_text("depot fictif", encoding="utf-8")
    return _deposer(root, "base")


def test_cliquet_echoue_sur_un_carnet_ajoute_sans_entree(depot):
    root, twin, conf = depot
    base = _init_git(root)
    rust = f"{SERIE}/Test-10-Libre-Rust.ipynb"
    _carnet(root / rust, "rust", ["fn main() {}"])
    _deposer(root, "ajout")
    rapport = organ.cliquet(root, base, "HEAD", twin)
    assert rapport["manquants"] == [rust]
    assert _cli(root, twin, conf, "check", "--base", base) == organ.RC_FINDING
    (conf / "test-10-libre.yaml").write_text(
        f'- name: "Test-10 Libre"\n  family: Serie\n'
        f'  python: {SERIE}/Test-10-Libre-Python.ipynb\n  rust: {rust}\n  measures: []\n',
        encoding="utf-8")
    _carnet(root / f"{SERIE}/Test-10-Libre-Python.ipynb", "python", ["print(1)"])
    organ.ecrire(root, rust, NOTE, "test", twin, conf)
    assert _cli(root, twin, conf, "check", "--base", base) == organ.RC_OK


def test_cliquet_reste_muet_sur_le_stock(depot):
    root, twin, conf = depot  # Test-04-Existant-Rust : stock non declare des la base
    base = _init_git(root)
    (root / "README.md").write_text("prose", encoding="utf-8")
    _deposer(root, "prose")
    rapport = organ.cliquet(root, base, "HEAD", twin)
    assert rapport["ajoutes"] == [] and rapport["manquants"] == []
    assert _cli(root, twin, conf, "check", "--base", base) == organ.RC_OK


def test_cliquet_compte_un_renommage_en_nom_rust_comme_un_ajout(depot):
    root, twin, conf = depot
    (root / "brouillon.txt").write_text("x", encoding="utf-8")
    base = _init_git(root)
    _git(root, "mv", "brouillon.txt", f"{SERIE}/Test-11-Renomme-Rust.ipynb")
    _carnet(root / f"{SERIE}/Test-11-Renomme-Rust.ipynb", "rust", ["fn main() {}"])
    _deposer(root, "renommage")
    rapport = organ.cliquet(root, base, "HEAD", twin)
    assert rapport["manquants"] == [f"{SERIE}/Test-11-Renomme-Rust.ipynb"]


def test_cliquet_voit_un_carnet_au_nom_accentue(depot):
    """git cite les noms accentues par defaut : le cliquet doit lire le vrai chemin."""
    root, twin, conf = depot
    base = _init_git(root)
    _git(root, "config", "core.quotePath", "true")
    rust = f"{SERIE}/Test-12-Créé-Rust.ipynb"
    _carnet(root / rust, "rust", ["fn main() {}"])
    _deposer(root, "ajout accentue")
    assert organ.cliquet(root, base, "HEAD", twin)["manquants"] == [rust]
    assert _cli(root, twin, conf, "check", "--base", base) == organ.RC_FINDING


def test_cliquet_sans_carnet_rust_est_un_instrument_muet(tmp_path):
    root, twin, conf = _depot(tmp_path)
    base = _init_git(root)
    assert _cli(root, twin, conf, "check", "--base", base) == organ.RC_INSTRUMENT


def test_cliquet_ref_illisible_est_un_instrument_muet(depot):
    root, twin, _ = depot
    _init_git(root)
    with pytest.raises(organ.InstrumentError):
        organ.cliquet(root, "ref-inexistante", "HEAD", twin)
