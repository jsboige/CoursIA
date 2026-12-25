"""Tests du module pur des constats de versions (#26364, tranche T7).

`scripts/notebook_tools/dependances/lib_versions_findings.py` est la COUCHE DE CONSTAT
de l'organe `scripts/notebook_tools/check_lib_versions.py` : elle reçoit des
faits déjà mesurés (le carnet chargé en mémoire, le manifeste en mémoire) et
rend la forme des constats. Ce module ne parle à PERSONNE -- ni disque, ni
git, ni réseau, ni horloge, ni code de sortie ; un test le vérifie sur son
ARBRE SYNTAXTIQUE.

Les tests ci-dessous pinnent le contrat du module : les épinglages relevés,
les mentions de version périmée signalées, les déclarations de reproduction
lues, la forme des constats de binaire, la comparaison de versions -- et la
PURETÉ du module, qui est la promesse de cette tranche.
"""

from __future__ import annotations

import ast
import re
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[3]
TOOLS_DIR = REPO_ROOT / "scripts" / "notebook_tools"
sys.path.insert(0, str(TOOLS_DIR))

import check_lib_versions as clv  # noqa: E402
from dependances import lib_versions_findings as lvf  # noqa: E402

MODULE_PATH = TOOLS_DIR / "dependances" / "lib_versions_findings.py"

# Digest de 64 hexadécimaux : la forme historique (#24520) exige désormais le
# marqueur ET le digest, un `SHA256 = "abc123"` ne suffit plus (#24943).
SHA256_DIGEST = "2cde56fdd6e3b10eb89b2ee90a7c4cb39af446e6f0f6fee09268a48e9ea9731f"


# --------------------------------------------------------------------------
# Helpers
# --------------------------------------------------------------------------
def _notebook(cells: list[str], types: list[str] | None = None) -> dict:
    """Construit un carnet minimal (cellules code, ou le type demandé)."""
    types = types or ["code"] * len(cells)
    return {
        "cells": [
            {
                "cell_type": cell_type,
                "source": [text],
                "metadata": {},
                "outputs": [],
            }
            for text, cell_type in zip(cells, types)
        ],
        "metadata": {},
        "nbformat": 4,
        "nbformat_minor": 5,
    }


def _manifest(
    libraries: dict[str, dict] | None = None,
    allowlist: list[dict] | None = None,
) -> "clv.Manifest":
    """Un manifeste de travail : une bibliothèque = un dictionnaire de champs."""
    table: dict[str, "clv.Library"] = {}
    for lib_id, champs in (libraries or {}).items():
        table[lib_id] = clv.Library(
            id=champs.get("id", lib_id),
            ecosystem=champs.get("ecosystem", "nuget"),
            canonical=champs.get("canonical"),
            local_symbol=champs.get("local_symbol", ""),
            foreign_provisioning=champs.get("foreign_provisioning", []),
            divergences=champs.get("divergences", {}),
        )
    return clv.Manifest(
        libraries=table,
        allowlist=list(allowlist or []),
        path=Path("manifeste-de-travail.json"),
    )


def _avec_sorties(sources: list[str], sorties: list[dict]) -> dict:
    """Un carnet dont les cellules portent des sorties."""
    payload = _notebook(sources)
    for cell, output in zip(payload["cells"], sorties):
        cell["outputs"] = [output]
    return payload


# --------------------------------------------------------------------------
# Les épinglages
# --------------------------------------------------------------------------
def test_pins_from_payload_carnet_vide_renvoie_liste_vide():
    assert lvf.pins_from_payload(_notebook([]), _manifest()) == []


def test_pins_from_payload_sans_cellules_renvoie_liste_vide():
    assert lvf.pins_from_payload({"metadata": {}}, _manifest()) == []


def test_pins_from_payload_releve_un_epinglage_nuget():
    manifest = _manifest({"IKVM": {"ecosystem": "nuget", "canonical": "8.15.0"}})
    pins = lvf.pins_from_payload(_notebook(['#r "nuget: IKVM, 8.14.0"']), manifest)
    assert len(pins) == 1
    assert pins[0].library == "IKVM"
    assert pins[0].version == "8.14.0"
    assert pins[0].ecosystem == "nuget"
    assert pins[0].cell == 0
    assert pins[0].line_no == 1


def test_pins_from_payload_releve_un_epinglage_nuget_sans_version():
    """Un pin flottant est signalé, pas jeté (cf #23086)."""
    manifest = _manifest({"IKVM": {"ecosystem": "nuget", "canonical": "8.15.0"}})
    pins = lvf.pins_from_payload(_notebook(['#r "nuget: IKVM"']), manifest)
    assert [(p.library, p.version, p.ecosystem) for p in pins] == [
        ("IKVM", "", "nuget")
    ]


def test_pins_from_payload_releve_un_epinglage_pip():
    manifest = _manifest({"torch": {"ecosystem": "pip", "canonical": "2.14.0"}})
    pins = lvf.pins_from_payload(_notebook(["pip install torch==2.13.0"]), manifest)
    assert [(p.library, p.version, p.ecosystem) for p in pins] == [
        ("torch", "2.13.0", "pip")
    ]


def test_pins_from_payload_accepte_la_forme_python_m_pip():
    """Les QUATRE formes de commande sont couvertes (#23104)."""
    manifest = _manifest({"torch": {"ecosystem": "pip", "canonical": "2.14.0"}})
    pins = lvf.pins_from_payload(
        _notebook(["python -m pip install torch==2.13.0"]), manifest
    )
    assert [p.version for p in pins] == ["2.13.0"]


def test_pins_from_payload_ignore_une_mention_en_prose():
    """Une version citée dans une phrase n'est pas une déclaration."""
    manifest = _manifest({"torch": {"ecosystem": "pip", "canonical": "2.14.0"}})
    pins = lvf.pins_from_payload(
        _notebook(["# torch 2.13.0 est obsolète"]), manifest
    )
    assert pins == []


def test_pins_from_payload_lit_la_ligne_commande_du_markdown():
    """La ligne-commande d'une cellule MARKDOWN est une déclaration (#23104)."""
    manifest = _manifest({"torch": {"ecosystem": "pip", "canonical": "2.14.0"}})
    pins = lvf.pins_from_payload(
        _notebook(["pip install torch==2.13.0"], types=["markdown"]), manifest
    )
    assert [p.version for p in pins] == ["2.13.0"]
    assert pins[0].cell_type == "markdown"


def test_pins_from_payload_ignore_une_phrase_du_markdown():
    manifest = _manifest({"torch": {"ecosystem": "pip", "canonical": "2.14.0"}})
    pins = lvf.pins_from_payload(
        _notebook(["Installez avec pip install torch==2.13.0"], types=["markdown"]),
        manifest,
    )
    assert pins == []


def test_pins_from_payload_releve_un_symbole_local():
    """Une redéclaration locale d'un symbole d'organe reste un épinglage."""
    manifest = _manifest(
        {"TWEETY": {"ecosystem": "nuget", "canonical": "1.28", "local_symbol": "TWEETY_VERSION"}}
    )
    pins = lvf.pins_from_payload(
        _notebook(['TWEETY_VERSION = "1.28"']), manifest
    )
    assert [(p.library, p.version, p.ecosystem) for p in pins] == [
        ("TWEETY", "1.28", "local_const")
    ]


def test_pins_from_payload_releve_le_provisionnement_etranger():
    """Les motifs de provisionnement vivent au manifeste, par bibliothèque."""
    manifest = _manifest(
        {
            "tweety": {
                "ecosystem": "nuget",
                "canonical": "1.28",
                "foreign_provisioning": [
                    {"pattern": r"tweetyproject\.org/builds/([0-9.]+)/"}
                ],
            }
        }
    )
    pins = lvf.pins_from_payload(
        _notebook(['url = "https://tweetyproject.org/builds/1.28/lib.jar"']), manifest
    )
    assert [(p.library, p.version, p.ecosystem) for p in pins] == [
        ("tweety", "1.28", "provisioning")
    ]


# --------------------------------------------------------------------------
# Le préfiltre sur le texte entier : il ne doit pas RATER un épinglage
# --------------------------------------------------------------------------
def _epinglages_provisionnement_de_reference(payload, manifest):
    """Le lecteur d'avant #25510 : motif par motif, ligne par ligne.

    Il sert de RÉFÉRENTIEL : le préfiltre sur le texte entier doit rendre
    le même verdict que cette lecture exhaustive.
    """
    lus = []
    lignes = list(lvf._declaration_lines(payload))
    for lib in manifest.libraries.values():
        for motif in lib.foreign_provisioning:
            for index, line_no, line, _type in lignes:
                match = re.search(motif["pattern"], line, re.IGNORECASE)
                if match:
                    version = match.group(1) if match.groups() else ""
                    lus.append((lib.id, version, index, line_no))
    return sorted(lus)


def test_le_prefiltre_refuse_les_ancres_de_texte_et_de_ligne():
    r"""Une ancre de texte satisfait une ligne, pas le texte entier.

    `\z` est acceptée par `re` depuis Python 3.14 : une énumération
    d'interdits qui ne la connaissait pas laissait passer un motif qui
    pouvait être écarté du verdict.
    """
    refuses = (
        r"foo\A",
        r"foo\Z",
        r"foo\z",
        r"^foo",
        r"foo$",
        r"foo(?=x)",
        r"foo(?!x)",
        r"foo(?<=x)",
        r"foo(?<!x)",
        r"foo\q",
    )
    for source in refuses:
        assert lvf._whole_text_eligible(source) is False, source


def test_le_prefiltre_admet_les_formes_sans_effet_de_place():
    for source in (
        r"foo\.bar",
        r"foo\d+",
        r"(?:foo|bar)",
        r"foo[abc]",
        r"foo(?P<x>bar)",
        r"foo\b",
        r"tweetyproject\.org/builds/([0-9.]+)/",
    ):
        assert lvf._whole_text_eligible(source) is True, source


@pytest.mark.skipif(
    sys.version_info < (3, 14),
    reason="`re` n'accepte `\\z` qu'a partir de Python 3.14",
)
def test_epinglage_provisionnement_avec_ancre_z_multi_lignes():
    """`foo\\z` satisfait la première ligne d'une cellule a deux lignes.

    Sur le texte entier, `\\z` exige la FIN de la cellule : le préfiltre
    écartait la cellule et l'épinglage disparait. La lecture ligne a ligne
    le trouve -- le verdict doit rester celui du lecteur de référence.
    """
    manifest = _manifest(
        {
            "tweety": {
                "ecosystem": "nuget",
                "canonical": "1.28",
                "foreign_provisioning": [{"pattern": r"foo\z"}],
            }
        }
    )
    payload = _notebook(["foo\nbar"])
    pins = lvf.pins_from_payload(payload, manifest)
    assert [(p.library, p.version, p.ecosystem, p.cell, p.line_no) for p in pins] == [
        ("tweety", "", "provisioning", 0, 1)
    ]


def test_le_prefiltre_rend_le_verdict_du_lecteur_de_reference():
    """Sur un jeu de cellules, le préfiltre ne change aucun verdict."""
    motifs = [
        r"tweetyproject\.org/builds/([0-9.]+)/",
        r"foo\d+bar",
        r"(?:alpha|beta)",
        r"^gamma",
        r"delta\Z",
        r"epsilon(?=x)",
    ]
    manifest = _manifest(
        {
            "tweety": {
                "ecosystem": "nuget",
                "canonical": "1.28",
                "foreign_provisioning": [{"pattern": motif} for motif in motifs],
            }
        }
    )
    cellules = [
        "foo\nbar",
        "tweetyproject.org/builds/1.28/lib.jar",
        "delta",
        "epsilon x",
        "gamma ici",
        "",
    ]
    for texte in cellules:
        payload = _notebook([texte])
        pins = lvf.pins_from_payload(payload, manifest)
        obtenus = sorted(
            (p.library, p.version, p.cell, p.line_no)
            for p in pins
            if p.ecosystem == "provisioning"
        )
        assert obtenus == _epinglages_provisionnement_de_reference(payload, manifest), texte


def test_pins_from_payload_accepte_plusieurs_pins_dans_la_meme_cellule():
    manifest = _manifest(
        {
            "IKVM": {"ecosystem": "nuget", "canonical": "8.15.0"},
            "pythonnet": {"ecosystem": "nuget", "canonical": "3.1.0"},
        }
    )
    pins = lvf.pins_from_payload(
        _notebook(['#r "nuget: IKVM, 8.14.0"', '#r "nuget: pythonnet, 3.0.5"']),
        manifest,
    )
    assert sorted((p.library, p.version) for p in pins) == [
        ("IKVM", "8.14.0"),
        ("pythonnet", "3.0.5"),
    ]


def test_pins_from_payload_ignore_une_bibliotheque_absente_du_manifeste():
    manifest = _manifest({"IKVM": {"ecosystem": "nuget", "canonical": "8.15.0"}})
    pins = lvf.pins_from_payload(_notebook(['#r "nuget: Inconnu, 1.0.0"']), manifest)
    assert pins == []


def test_pins_from_payload_cellule_sans_type_est_ignoree():
    manifest = _manifest({"IKVM": {"ecosystem": "nuget", "canonical": "8.15.0"}})
    pins = lvf.pins_from_payload(
        _notebook(['#r "nuget: IKVM, 8.14.0"'], types=["raw"]), manifest
    )
    assert pins == []


def test_pins_from_payload_refuse_un_payload_qui_nest_pas_un_dictionnaire():
    """Le contrat est strict : un carnet chargé est un dictionnaire.

    L'ancien organe levait la même erreur (la couche de constat n'a pas
    rendu le module tolérant pour le compte du corpus).
    """
    manifest = _manifest({"IKVM": {"ecosystem": "nuget", "canonical": "8.15.0"}})
    with pytest.raises(AttributeError):
        lvf.pins_from_payload(None, manifest)


def test_pins_from_payload_refuse_des_cellules_qui_ne_sont_pas_une_liste():
    manifest = _manifest({"IKVM": {"ecosystem": "nuget", "canonical": "8.15.0"}})
    with pytest.raises(TypeError):
        lvf.pins_from_payload({"cells": None}, manifest)


# --------------------------------------------------------------------------
# Les mentions de version périmée
# --------------------------------------------------------------------------
def _manifest_mention() -> "clv.Manifest":
    return _manifest(
        {
            "IKVM": {
                "ecosystem": "nuget",
                "canonical": "8.15.0",
                "divergences": {
                    "8.14.0": {"decision": "a_converger", "reason": "canonique 8.15.0"}
                },
            }
        }
    )


def test_mention_findings_sans_epinglage_ne_signale_rien():
    """Une mention n'est signalée que dans un carnet qui déclare un pin."""
    payload = _notebook(["IKVM 8.14.0 est obsolète"])
    assert lvf.mention_findings("x.ipynb", payload, _manifest_mention(), {}) == []


def test_mention_findings_signale_une_mention_dans_la_source():
    payload = _notebook(['#r "nuget: IKVM, 8.15.0"', "# IKVM 8.14.0 est obsolète"])
    findings = lvf.mention_findings(
        "x.ipynb", payload, _manifest_mention(), {"IKVM": "8.15.0"}
    )
    assert len(findings) == 1
    assert findings[0]["kind"] == "mention_residuelle"
    assert findings[0]["library"] == "IKVM"
    assert findings[0]["version"] == "8.14.0"
    assert findings[0]["cell"] == 1


def test_mention_findings_signale_une_mention_dans_une_sortie():
    payload = _avec_sorties(
        ['#r "nuget: IKVM, 8.15.0"'],
        [{"output_type": "stream", "text": ["IKVM 8.14.0\n"]}],
    )
    findings = lvf.mention_findings(
        "x.ipynb", payload, _manifest_mention(), {"IKVM": "8.15.0"}
    )
    assert len(findings) == 1
    assert "sortie" in findings[0]["reason"]


def test_mention_findings_exclut_la_ligne_d_epinglage():
    """La ligne d'épinglage n'est jamais une mention (#23079, point 1)."""
    payload = _notebook(['#r "nuget: IKVM, 8.14.0"'])
    findings = lvf.mention_findings(
        "x.ipynb", payload, _manifest_mention(), {"IKVM": "8.15.0"}
    )
    assert findings == []


def test_mention_findings_respecte_l_allowlist():
    """Une entrée d'allowlist avec son motif éteint le constat."""
    manifest = _manifest_mention()
    manifest.allowlist.append(
        {
            "library": "IKVM",
            "version": "8.14.0",
            "notebooks": ["x.ipynb"],
            "reason": "dérive historique assumée",
        }
    )
    payload = _notebook(['#r "nuget: IKVM, 8.15.0"', "# IKVM 8.14.0"])
    findings = lvf.mention_findings(
        "x.ipynb", payload, manifest, {"IKVM": "8.15.0"}
    )
    assert findings == []


def test_mention_findings_ignore_une_bibliotheque_sans_divergence():
    manifest = _manifest({"IKVM": {"ecosystem": "nuget", "canonical": "8.15.0"}})
    payload = _notebook(['#r "nuget: IKVM, 8.15.0"', "# IKVM 8.14.0"])
    findings = lvf.mention_findings(
        "x.ipynb", payload, manifest, {"IKVM": "8.15.0"}
    )
    assert findings == []


def test_mention_findings_carnet_vide():
    assert lvf.mention_findings("x.ipynb", _notebook([]), _manifest_mention(), {}) == []


def test_mention_findings_refuse_un_payload_qui_nest_pas_un_dictionnaire():
    with pytest.raises(AttributeError):
        lvf.mention_findings("x.ipynb", None, _manifest_mention(), {})


# --------------------------------------------------------------------------
# Les déclarations de reproduction
# --------------------------------------------------------------------------
def test_declared_reproduction_carnet_vide():
    assert lvf._declared_reproduction(_notebook([])) == {}


def test_declared_reproduction_reconnait_une_url_avec_empreinte():
    """La forme historique exige le marqueur ET le digest (#24520)."""
    payload = _notebook(
        [
            "url = 'https://example.org/lib/Tweety.jar'\n"
            f"sha256 = '{SHA256_DIGEST}'\n"
        ]
    )
    declarations = lvf._declared_reproduction(payload)
    assert declarations["Tweety.jar"]["declared"] is True
    assert declarations["Tweety.jar"]["reproducible"] is True


def test_declared_reproduction_url_sans_empreinte_nest_pas_reproductible():
    payload = _notebook(["url = 'https://example.org/lib/Tweety.jar'"])
    declarations = lvf._declared_reproduction(payload)
    assert declarations["Tweety.jar"]["declared"] is True
    assert declarations["Tweety.jar"]["reproducible"] is False


def test_declared_reproduction_reconnait_une_directive_archive():
    payload = _notebook(
        [
            "<!-- reproduction: "
            + '{"kind": "archive", "artifact": "archive/Tweety.jar", '
            + '"url": "https://example.org/Tweety.jar", "version": "1.28", '
            + f'"entry": "Tweety.jar", "sha256": "{SHA256_DIGEST}"}}'
            + " -->"
        ]
    )
    declarations = lvf._declared_reproduction(payload)
    assert declarations["archive/Tweety.jar"]["reproducible"] is True


def test_declared_reproduction_reconnait_une_directive_build():
    payload = _notebook(
        [
            "<!-- reproduction: "
            + '{"kind": "build", "artifact": "build/MyIA.AI.Shared.dll", '
            + '"command": "dotnet build", "project": "src/Shared/Shared.csproj"}'
            + " -->"
        ]
    )
    declarations = lvf._declared_reproduction(payload)
    assert declarations["build/MyIA.AI.Shared.dll"]["declared"] is True
    assert declarations["build/MyIA.AI.Shared.dll"]["project"] == "src/Shared/Shared.csproj"


def test_declared_reproduction_ignore_une_directive_malformee():
    payload = _notebook(["<!-- reproduction: {pas du json} -->"])
    assert lvf._declared_reproduction(payload) == {}


def test_declared_reproduction_ignore_une_cellule_hors_code_et_markdown():
    payload = _notebook(["url = 'https://example.org/lib/Tweety.jar'"], types=["raw"])
    assert lvf._declared_reproduction(payload) == {}


def test_declared_reproduction_refuse_un_payload_qui_nest_pas_un_dictionnaire():
    with pytest.raises(AttributeError):
        lvf._declared_reproduction(None)


def test_reproduction_projects_extrait_les_projets_de_build():
    declarations = {
        "build/Shared.dll": {"project": "src/Shared/Shared.csproj"},
        "archive/Tweety.jar": {"project": ""},
        "build/SansProjet.dll": {"project": ""},
    }
    assert lvf.reproduction_projects(declarations) == ["src/Shared/Shared.csproj"]


def test_reproduction_projects_sans_declaration_renvoie_liste_vide():
    assert lvf.reproduction_projects({}) == []


# --------------------------------------------------------------------------
# Les constats de binaire
# --------------------------------------------------------------------------
def _load(
    path: str = "/opt/ailleurs/Tweety.jar",
    scope: str = "hors-depot",
    **kwargs,
) -> "lvf.LoadedBinary":
    """Un chargement classé, comme l'organe le rend après mesure."""
    return lvf.LoadedBinary(
        path=path,
        resolved=kwargs.get("resolved", path),
        relative=kwargs.get("relative", ""),
        form=kwargs.get("form", "#r"),
        scope=scope,
        cell=kwargs.get("cell", 0),
        line_no=kwargs.get("line_no", 1),
        line=kwargs.get("line", f'#r "{path}"'),
    )


def test_binary_findings_ignore_un_carnet_sans_chargement():
    assert lvf.binary_findings("x.ipynb", [], {}, set()) == []


def test_binary_findings_signale_un_binaire_hors_depot():
    findings = lvf.binary_findings("x.ipynb", [_load()], {}, set())
    assert len(findings) == 1
    assert findings[0]["kind"] == "binary_hors_depot"
    assert findings[0]["library"] == "Tweety.jar"
    assert findings[0]["path"] == "/opt/ailleurs/Tweety.jar"


def test_binary_findings_signale_un_binaire_non_versionne():
    findings = lvf.binary_findings(
        "x.ipynb",
        [_load(path="libs/Tweety.jar", scope="non-versionne", resolved="/depot/libs/Tweety.jar", relative="libs/Tweety.jar")],
        {},
        set(),
    )
    assert len(findings) == 1
    assert findings[0]["kind"] == "binary_non_versionne"


def test_binary_findings_ignore_un_chargement_versionne():
    """Un artefact versionné dans le dépôt est présent après un clone."""
    assert lvf.binary_findings("x.ipynb", [_load(scope="versionne")], {}, set()) == []


def test_binary_findings_ignore_un_chargement_de_sous_module():
    """Un binaire produit par un sous-module est légitime (#23103, cas a)."""
    assert lvf.binary_findings("x.ipynb", [_load(scope="sous-module")], {}, set()) == []


def test_binary_findings_tient_compte_du_mecanisme_de_reproduction():
    """Une reproduction déclarée ET prouvée éteint le constat."""
    declarations = {
        "Tweety.jar": {
            "kind": "url",
            "declared": True,
            "checksum": True,
            "reproducible": True,
        }
    }
    assert lvf.binary_findings("x.ipynb", [_load()], declarations, set()) == []


def test_binary_findings_signale_une_reproduction_incomplete():
    """Une reproduction déclarée sans preuve reste un constat (#24943)."""
    declarations = {
        "Tweety.jar": {
            "kind": "url",
            "declared": True,
            "checksum": False,
            "reproducible": False,
        }
    }
    findings = lvf.binary_findings("x.ipynb", [_load()], declarations, set())
    assert len(findings) == 1
    assert findings[0]["kind"] == "binary_sans_empreinte"


def test_binary_findings_ignore_une_recette_de_build_non_versionnee():
    """Une recette de build exige un projet suivi par git."""
    declarations = {
        "build/Tweety.jar": {
            "kind": "build",
            "declared": True,
            "checksum": False,
            "reproducible": True,
            "project": "src/Tweety/Tweety.csproj",
        }
    }
    findings = lvf.binary_findings(
        "x.ipynb", [_load()], declarations, tracked_projects=set()
    )
    assert len(findings) == 1
    assert findings[0]["kind"] == "binary_sans_empreinte"


def test_binary_findings_deduplique_les_chargements_identiques():
    findings = lvf.binary_findings("x.ipynb", [_load(), _load()], {}, set())
    assert len(findings) == 1


def test_binary_findings_nomme_le_fichier_source():
    """`#load` charge aussi des sources : le constat ne les appelle pas
    « binaire »."""
    findings = lvf.binary_findings(
        "x.ipynb", [_load(path="./Init.csx")], {}, set()
    )
    assert "fichier source" in findings[0]["reason"]


def test_binary_findings_porte_la_forme_du_constat():
    findings = lvf.binary_findings("x.ipynb", [_load()], {}, set())
    assert set(findings[0]) == {
        "notebook",
        "library",
        "kind",
        "version",
        "canonical",
        "cell",
        "line",
        "reason",
        "path",
        "form",
    }


# --------------------------------------------------------------------------
# La comparaison de versions
# --------------------------------------------------------------------------
def test_version_key_compare_numeriquement():
    """La comparaison est numérique segment par segment, pas lexicographique."""
    assert lvf.version_key("9.11") > lvf.version_key("9.9")
    assert lvf.version_key("8.15.0") < lvf.version_key("8.15.1")


def test_compare_versions_ordonne_correctement():
    assert lvf.compare_versions("8.14.0", "8.15.0") == -1
    assert lvf.compare_versions("8.15.0", "8.15.0") == 0
    assert lvf.compare_versions("8.15.1", "8.15.0") == 1


def test_version_key_traite_le_prefixe_v():
    assert lvf.version_key("v8.15.0") == lvf.version_key("8.15.0")


def test_compare_versions_complete_les_composantes():
    """`8.15` et `8.15.0` sont la MÊME version (relecture #23079, point 7)."""
    assert lvf.compare_versions("8.15", "8.15.0") == 0
    assert lvf.compare_versions("1.0.0.0", "1.0.0") == 0


def test_version_key_classe_une_version_pre_publique_inferieure():
    assert lvf.version_key("1.0.0-preview") < lvf.version_key("1.0.0")


# --------------------------------------------------------------------------
# La PURETÉ du module (vérifiée sur son ARBRE SYNTAXTIQUE)
# --------------------------------------------------------------------------
MODULES_INTERDITS = {
    "os", "sys", "subprocess", "time", "socket", "urllib", "requests",
    "pathlib", "shutil", "logging", "io", "tempfile", "threading",
    "concurrent", "importlib", "pickle", "http", "ftplib",
}

APPELS_INTERDITS = {
    "print", "open", "input", "exit", "quit", "eval", "exec", "compile",
    "breakpoint", "__import__", "system", "run", "Popen", "sleep",
    "read_text", "write_text", "read_bytes", "write_bytes",
    "resolve", "exists", "is_file", "is_dir", "mkdir", "unlink", "rmdir",
    "rename", "replace", "iterdir", "rglob", "glob", "stat",
    "now", "today", "utcnow", "monotonic", "perf_counter", "time",
    "getLogger", "urlopen", "request",
}


def _violations(source: str) -> list[str]:
    """Les fautes de pureté d'un code source, lues sur son AST."""
    fautes: list[str] = []
    arbre = ast.parse(source)
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                racine = alias.name.split(".")[0]
                if racine in MODULES_INTERDITS:
                    fautes.append(f"import {alias.name}")
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            if racine in MODULES_INTERDITS:
                fautes.append(f"import {noeud.module}")
        elif isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            if nom in APPELS_INTERDITS:
                fautes.append(f"appel {nom}()")
        elif isinstance(noeud, ast.Attribute):
            # un accès porté par un module interdit est un accès interdit :
            # `subprocess.run([])` parle à git, `open(...)` parle au disque
            if (isinstance(noeud.value, ast.Name)
                    and noeud.value.id in MODULES_INTERDITS):
                fautes.append(f"acces {noeud.value.id}.{noeud.attr}")
    # Aucun effet de bord AU NIVEAU MODULE : le corps du module ne peut
    # porter que des définitions, des imports et des affectations.
    for noeud in arbre.body:
        if isinstance(noeud, ast.Expr):
            if not (
                isinstance(noeud.value, ast.Constant)
                and isinstance(noeud.value.value, str)
            ):
                fautes.append(f"effet au niveau module (ligne {noeud.lineno})")
        elif not isinstance(
            noeud,
            (ast.Import, ast.ImportFrom, ast.Assign, ast.AnnAssign,
             ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef),
        ):
            fautes.append(f"noeud inattendu au niveau module (ligne {noeud.lineno})")
    return fautes


def test_le_module_ne_parle_a_personne():
    """Ni réseau, ni horloge, ni disque, ni journal -- sur l'ARBRE
    SYNTAXTIQUE."""
    fautes = _violations(MODULE_PATH.read_text(encoding="utf-8"))
    assert not fautes, "le module n'est plus pur : %s" % ", ".join(fautes)


def test_le_module_n_importe_jamais_l_organe():
    """L'organe ne peut pas être une dépendance du module : ce serait une
    boucle (l'organe importe le module, le module importe l'organe)."""
    arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "check_lib_versions" not in alias.name, (
                    f"le module importe {alias.name}")
        if isinstance(noeud, ast.ImportFrom):
            assert "check_lib_versions" not in (noeud.module or ""), (
                f"le module importe {noeud.module}")


def test_le_module_ne_rend_aucun_code_de_sortie():
    """Un module propose, il ne fait pas autorité : il rend des constats,
    l'organe rend les codes de sortie."""
    for nom in dir(lvf):
        if nom.startswith("_"):
            continue
        objet = getattr(lvf, nom)
        if callable(objet) and not isinstance(objet, type):
            assert not getattr(objet, "__module__", "").startswith("sys"), nom


def test_le_detecteur_de_purete_mord():
    """TEMOIN NÉGATIF : le détecteur doit voir une faute quand il y en a une.

    Sans ce témoin, le test précédent ne distingue pas « une seule
    occurrence » d'un « détecteur aveugle ».
    """
    source = (
        "import subprocess\n"
        "def a():\n"
        "    with open('x') as f:\n"
        "        return f.read()\n"
        "def b():\n"
        "    subprocess.run([])\n"
        "print('au niveau module')\n"
    )
    fautes = _violations(source)
    assert len(fautes) == 5, fautes
    assert "import subprocess" in fautes
    assert "appel open()" in fautes
    assert "acces subprocess.run" in fautes
    assert "effet au niveau module (ligne 7)" in fautes


def test_le_module_est_deterministe():
    """Mêmes entrées, mêmes sorties : le module ne tire rien de son
    environnement."""
    payload = _notebook(['#r "nuget: IKVM, 8.14.0"'])
    manifest = _manifest({"IKVM": {"ecosystem": "nuget", "canonical": "8.15.0"}})
    premier = lvf.pins_from_payload(payload, manifest)
    second = lvf.pins_from_payload(payload, manifest)
    assert premier == second


def test_le_module_ne_tient_aucun_etat():
    """Un module pur ne garde pas d'état entre deux appels."""
    payload = _notebook(['#r "nuget: IKVM, 8.14.0"'])
    manifest = _manifest({"IKVM": {"ecosystem": "nuget", "canonical": "8.15.0"}})
    assert lvf.pins_from_payload(payload, manifest) == lvf.pins_from_payload(
        payload, manifest
    )


# --------------------------------------------------------------------------
# Le CONTRAT avec l'organe
# --------------------------------------------------------------------------
def test_l_organe_expose_les_quatre_noms():
    """Les quatre noms de la couche de constat restent dans l'organe."""
    for nom in (
        "pins_from_payload",
        "mention_findings",
        "_declared_reproduction",
        "binary_findings",
    ):
        assert hasattr(clv, nom), nom


def test_l_organe_expose_la_comparaison_de_versions():
    """La comparaison reste accessible depuis l'organe (cf #23073)."""
    assert clv.compare_versions is lvf.compare_versions
    assert clv.version_key is lvf.version_key


def test_l_organe_partage_la_meme_classe_de_pin():
    """Un pin de l'organe et un pin du module sont le MÊME objet."""
    assert clv.Pin is lvf.Pin
    assert clv.LoadedBinary is lvf.LoadedBinary


def test_l_organe_garde_la_signature_du_constat_de_binaire():
    """L'organe garde les effets : sa signature ne change pas."""
    import inspect

    parametres = list(inspect.signature(clv.binary_findings).parameters)
    assert parametres == ["notebook", "payload", "repo_root"]


def test_l_organe_expose_le_module_pur():
    """L'organe voit le module : le shim de résolution fonctionne."""
    assert clv.lib_findings is lvf
