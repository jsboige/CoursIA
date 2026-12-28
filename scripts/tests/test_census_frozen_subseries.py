"""Tests de `scripts/notebook_tools/census_frozen_subseries.py` (#29534).

L'organe recense les sous-series figees en vol, l'unite etant la **famille
numerotee** (prefixe de serie + numero + accretion) et non le repertoire.

Ce qui est teste ici, et pourquoi :

1. **L'unite.** `Lean-13`, `Lean-13b` .. `Lean-13h` sont **une** famille ;
   `ICT-08` et `ICT-08b` .. `ICT-08e` en sont une autre. Un carnet sans
   prefixe de serie appartient a la famille du dossier qui le porte. La
   comparaison du numero est **numerique** : `Audio-04` et `Audio-4` ne
   font pas deux familles.

2. **Les jumeaux.** Un carnet et son jumeau .NET sont **un** carnet
   (`naming_canon.strip_lang`) : sinon une famille « Python + C# » qui
   enseigne une seule notion compterait pour deux, et le seuil « un ou
   deux carnets » ne verrait pas les vraies sous-series.

3. **La date.** Ce qui dit si une famille est figee, c'est la date du dernier
   **ajout** (la naissance d'un carnet, lue par `git log --diff-filter=A`),
   pas la date du dernier commit : les passes de masse touchent tous les
   carnets du depot le meme jour.

4. **Le verdict.** Trois controles : un **positif** (une famille de deux
   carnets, ancienne, sans issue, sort figee) et trois **negatifs** (trop de
   carnets, ajout recent, issue ouverte). Un controle negatif qui ne rougit
   pas ne prouve rien : il doit etre teste.

Le mini-depot est un vrai depot git : les dates de naissance y sont posees
par `GIT_AUTHOR_DATE`, donc le test ne dort pas et ne depend pas du jour.
"""
import json
import os
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "notebook_tools"))

import census_frozen_subseries as census  # noqa: E402


def test_issues_sans_gh_sont_inconnues_et_non_vides(monkeypatch, tmp_path):
    monkeypatch.setenv("PATH", str(tmp_path))
    assert census.open_issues(tmp_path) == ([], False)


def test_issues_vides_sont_une_mesure_valide(monkeypatch, tmp_path):
    monkeypatch.setattr(census.subprocess, "run", lambda *a, **kw:
                        subprocess.CompletedProcess(a, 0, "[]", ""))
    assert census.open_issues(tmp_path) == ([], True)


def test_plan_ignore_exemple_et_accepte_lien_avec_fragment():
    famille = census.family_of(Path("Foo-07b-Thing.ipynb"))
    membre = census.Member(path="Foo-07b-Thing.ipynb", accr="b", lang=None, concept="x")
    exemple = "```md\n[exemple](Foo-07b-Thing.ipynb)\n```"
    assert census.plan_in(exemple, famille, [membre]) == (False, None)
    trouve, preuve = census.plan_in(exemple + "\n[leçon](Foo-07b-Thing.ipynb#exercice)", famille, [membre])
    assert trouve and "#exercice" in preuve
    assert census.plan_in('[x](Foo-07b-Thing.ipynb "titre")', famille, [membre])[0]
    assert not census.plan_in('[x](https://example.org/Foo-07b-Thing.ipynb)', famille, [membre])[0]
    assert not census.plan_in('~~~md\n| 07b | exemple |\n~~~', famille, [membre])[0]
    assert not census.plan_in('~~~md\n~~~not-a-close\n| 07b | exemple |\n~~~  ', famille, [membre])[0]
    assert not census.plan_in('    | 07b | code indente |', famille, [membre])[0]
    assert census.plan_in('[x](https://[invalid)\n[ok](Foo-07b-Thing.ipynb)', famille, [membre])[0]

SCRIPT = Path(__file__).resolve().parent.parent / "notebook_tools" / "census_frozen_subseries.py"

#: Le "jour" du test : fixe, pour que l'anciennete soit deterministe.
NOW = datetime(2026, 11, 30, 8, 0, tzinfo=timezone.utc)
ANCIEN = "2026-01-15T10:00:00+00:00"
RECENT = "2026-11-29T08:00:00+00:00"


# --------------------------------------------------------------------------
# 1. L'unite : la famille numerotee
# --------------------------------------------------------------------------

@pytest.mark.parametrize("nom,attendu", [
    ("Lean-13-Kochen-Specker-Lean-Python.ipynb", "Lean-13"),
    ("Lean-13b-CHSH-Tsirelson-Lean.ipynb", "Lean-13"),
    ("Lean-13c-CHSH-Landau-Saturation-Lean.ipynb", "Lean-13"),
    ("Lean-13h-Maps-PPT-Borne-Lean-Python.ipynb", "Lean-13"),
    ("ICT-08-ValenceFieldsAndAnimats-Python.ipynb", "ICT-08"),
    ("ICT-08b-LearnedValence-Python.ipynb", "ICT-08"),
    ("ICT-08e-Value-of-Information-Animat-Python.ipynb", "ICT-08"),
    ("Complexity-03g-Barrieres.ipynb", "Complexity-03"),
])
def test_la_famille_reunit_le_prefixe_et_le_numero(nom, attendu):
    famille = census.family_of(Path(nom))
    assert famille is not None, f"{nom} ne porte pas de famille numerotee"
    assert famille.label == attendu


def test_le_prefixe_de_serie_prime_sur_le_dossier():
    """`ICT-08` est dans un dossier `ICT-Series` : le prefixe gagne.

    Le dossier ne porte pas de numero, mais le prefixe de serie est dans le
    NOM du carnet : c'est lui qui fait la famille.
    """
    famille = census.family_of(
        Path("IIT/ICT-Series/ICT-08-ValenceFieldsAndAnimats/"
             "ICT-08b-LearnedValence-Python.ipynb"))
    assert famille.label == "ICT-08"


def test_sans_prefixe_la_famille_est_le_dossier():
    famille = census.family_of(Path("GameTheory/SocialChoice/03-Voting-Methods.ipynb"))
    assert famille is not None
    assert famille.label == "SocialChoice-03"


def test_le_numero_est_compare_numeriquement():
    """`Audio-04` et `Audio-4` sont la meme famille, pas deux."""
    a = census.family_of(Path("Audio/04-Alpha.ipynb"))
    b = census.family_of(Path("Audio/4-Alpha.ipynb"))
    assert a is not None and b is not None
    assert a.key == b.key
    assert a.label == "Audio-04" and b.label == "Audio-4"


def test_un_nom_sans_numero_ne_porte_pas_de_famille():
    assert census.family_of(Path("GameTheory/GameTheory.ipynb")) is None


# --------------------------------------------------------------------------
# 1 bis. La FORME d'une sous-serie (controle de descendance)
# --------------------------------------------------------------------------

def test_un_prefixe_chiffre_ne_fabrique_pas_de_famille():
    """`04-Audiobook/` porte 6 carnets : il n'est pas une serie du canon.

    Le prefixe du canon commence par une lettre (`SERIES_NUM_RE`). Un dossier
    nomme `04-Audiobook` ne produit donc AUCUNE famille : sans ce controle,
    l'organe en fabrique une de 2 carnets (`04-Audiobook-04`) et range les
    4 autres ailleurs.
    """
    assert census.family_of(Path("GenAI/Audio/04-Applications/04-Audiobook/"
                                 "04-11-Generation-TTS.ipynb")) is None


def test_le_prefixe_chiffre_va_dans_le_seau_non_canonique(tmp_path):
    racine = _mini_depot(tmp_path)
    _ecrire_nb(racine / "MyIA.AI.Notebooks" / "GenAI" / "04-Audiobook" /
               "04-11-Generation-TTS.ipynb")
    _git(racine, "add", "-A")
    _git(racine, "commit", "-q", "-m", "nom hors canon", date=ANCIEN)
    report = _recenser(racine)
    chemins = [n["path"] for n in report["non_canonical_names"]]
    assert any("04-Audiobook" in c for c in chemins), chemins
    # ... et il n'apparait dans AUCUNE famille du verdict.
    assert not any("04-Audiobook" in f["family"] for f in report["families"])


def test_un_carnet_du_fil_principal_n_est_pas_une_sous_serie(tmp_path):
    """CONTROLE NEGATIF demande a la revue.

    Un carnet **seul** du fil principal (`Lean-01`, `Search-01`), ancien et
    sans issue : ce n'est PAS une sous-serie figee. Il n'a pas ete descendu ;
    le declarer fige le ferait passer pour une entree de dispatch qui
    n'existe pas.
    """
    racine = _mini_depot(tmp_path)
    _ecrire_nb(racine / "MyIA.AI.Notebooks" / "SerieE" / "SerieE-01-Delta.ipynb")
    _git(racine, "add", "-A")
    _git(racine, "commit", "-q", "-m", "carnet du fil principal", date=ANCIEN)
    report = _recenser(racine)
    assert "SerieE-01" not in _figees(report)
    famille = next(f for f in report["families"] if f["family"] == "SerieE-01")
    assert famille["descendue"] is False
    assert "pas la forme d'une sous-serie" in famille["reason"]


def test_une_lettre_d_accretion_fait_la_forme_de_sous_serie(tmp_path):
    """CONTROLE POSITIF de la meme forme : `SerieA-01` + `SerieA-01b`.

    La famille porte deux carnets dont l'un a une lettre d'accretion : elle
    EST une sous-serie, et reste figee si le reste du verdict le permet.
    """
    racine = _mini_depot(tmp_path)
    report = _recenser(racine)
    assert "SerieA-01" in _figees(report)
    famille = next(f for f in report["families"] if f["family"] == "SerieA-01")
    assert famille["descendue"] is True


def test_un_sous_repertoire_propre_fait_la_forme_de_sous_serie(tmp_path):
    """Seconde forme de la descendance : le carnet est seul dans son dossier.

    `ICT-08-ValenceFieldsAndAnimats/` ne porte qu'un carnet : c'est un
    sous-repertoire, pas un dossier de serie.
    """
    racine = _mini_depot(tmp_path)
    _ecrire_nb(racine / "MyIA.AI.Notebooks" / "SerieD" / "SerieD-01-Alpha" /
               "SerieD-01-Alpha.ipynb")
    _git(racine, "add", "-A")
    _git(racine, "commit", "-q", "-m", "sous-repertoire", date=ANCIEN)
    report = _recenser(racine)
    famille = next(f for f in report["families"] if f["family"] == "SerieD-01")
    assert famille["descendue"] is True
    assert famille["members"][0]["own_subdirectory"] is True


def test_un_dossier_de_serie_n_est_pas_un_sous_repertoire(tmp_path):
    """`SerieA/` porte plusieurs familles : c'est un dossier de serie.

    Le dossier de serie ne doit pas confondre le carnet du fil principal avec
    un carnet descendu dans son propre sous-repertoire.
    """
    racine = _mini_depot(tmp_path)
    report = _recenser(racine)
    famille = next(f for f in report["families"] if f["family"] == "SerieA-01")
    assert famille["members"][0]["own_subdirectory"] is False


# --------------------------------------------------------------------------
# 2. Les jumeaux : un carnet et son rendu .NET sont un carnet
# --------------------------------------------------------------------------

def test_les_jumeaux_font_un_seul_concept():
    py = census.concept_of(Path("SerieC-01-Alpha-Python.ipynb"))
    cs = census.concept_of(Path("SerieC-01-Alpha-CSharp.ipynb"))
    assert py == cs == "SerieC-01-Alpha"


def test_les_concepts_distincts_ne_sont_pas_apparies():
    assert (census.concept_of(Path("ICT-08-ValenceFieldsAndAnimats-Python.ipynb"))
            != census.concept_of(Path("ICT-08b-LearnedValence-Python.ipynb")))


# --------------------------------------------------------------------------
# Le mini-depot
# --------------------------------------------------------------------------

def _ecrire_nb(chemin: Path) -> None:
    chemin.parent.mkdir(parents=True, exist_ok=True)
    chemin.write_text(json.dumps({
        "cells": [{"cell_type": "markdown", "metadata": {}, "source": "# titre"}],
        "metadata": {}, "nbformat": 4, "nbformat_minor": 5,
    }, ensure_ascii=False), encoding="utf-8")


def _git(racine: Path, *args: str, date: str | None = None) -> None:
    env = dict(os.environ)
    if date:
        env["GIT_AUTHOR_DATE"] = date
        env["GIT_COMMITTER_DATE"] = date
    subprocess.run(["git", "-C", str(racine), *args], check=True,
                   env=env, capture_output=True, text=True,
                   encoding="utf-8", errors="replace")


def _mini_depot(tmp_path: Path) -> Path:
    """Un depot git avec quatre familles, de dates et de tailles differentes."""
    racine = tmp_path / "depot"
    racine.mkdir()
    _git(racine, "init", "-q", "-b", "main")
    _git(racine, "config", "user.email", "test@example.invalid")
    _git(racine, "config", "user.name", "Test")
    carnets = racine / "MyIA.AI.Notebooks"

    # SerieA : deux familles anciennes.
    _ecrire_nb(carnets / "SerieA" / "SerieA-01-Alpha.ipynb")
    _ecrire_nb(carnets / "SerieA" / "SerieA-01b-Beta.ipynb")
    _ecrire_nb(carnets / "SerieA" / "SerieA-02-Gamma.ipynb")
    (carnets / "SerieA" / "README.md").write_text(
        "# SerieA\n\n| Carnet | Ce qu'il montre |\n|---|---|\n"
        "| 01 | [SerieA-01-Alpha](SerieA-01-Alpha.ipynb) |\n"
        "| 01b | [SerieA-01b-Beta](SerieA-01b-Beta.ipynb) |\n",
        encoding="utf-8")
    # SerieB : trois carnets, ancienne -- trop gros pour etre une sous-serie.
    for suffixe in ("X", "Y", "Z"):
        _ecrire_nb(carnets / "SerieB" / f"SerieB-01{suffixe}.ipynb")
    # SerieC : deux jumeaux d'un seul carnet.
    _ecrire_nb(carnets / "SerieC" / "SerieC-01-Alpha-Python.ipynb")
    _ecrire_nb(carnets / "SerieC" / "SerieC-01-Alpha-CSharp.ipynb")
    _git(racine, "add", "-A")
    _git(racine, "commit", "-q", "-m", "nacence", date=ANCIEN)

    # SerieA-03 : ajout recent -- la famille n'est pas figee.
    _ecrire_nb(carnets / "SerieA" / "SerieA-03-Delta.ipynb")
    _git(racine, "add", "-A")
    _git(racine, "commit", "-q", "-m", "ajout recent", date=RECENT)
    return racine


def _recenser(racine: Path, **kwargs) -> dict:
    return census.census(racine, racine / "MyIA.AI.Notebooks",
                         now=NOW, issues=[], **kwargs)


def _figees(report: dict) -> set[str]:
    return {f["family"] for f in report["frozen_families"]}


# --------------------------------------------------------------------------
# 3 et 4. Le verdict : un positif, trois negatifs
# --------------------------------------------------------------------------

def test_controle_positif_une_famille_de_deux_carnets_ancienne_est_figee(tmp_path):
    racine = _mini_depot(tmp_path)
    report = _recenser(racine)
    assert "SerieA-01" in _figees(report)


def test_controle_negatif_trop_de_carnets_pour_etre_une_sous_serie(tmp_path):
    """SerieB porte trois carnets : ce n'est plus une « sous-serie ». """
    racine = _mini_depot(tmp_path)
    report = _recenser(racine)
    assert "SerieB-01" not in _figees(report)


def test_controle_negatif_un_ajout_recent_sort_la_figuree(tmp_path):
    """Le dernier AJOUT est recent : la famille n'est pas figee, meme si le
    reste de la famille est ancien."""
    racine = _mini_depot(tmp_path)
    report = _recenser(racine)
    assert "SerieA-03" not in _figees(report)


def test_controle_negatif_une_issue_ouverte_sort_la_figuree(tmp_path):
    racine = _mini_depot(tmp_path)
    report = census.census(racine, racine / "MyIA.AI.Notebooks", now=NOW,
                            issues=[(29534, "SerieA-01 : famille figee")])
    assert "SerieA-01" not in {f["family"] for f in report["frozen_families"]}


def test_issues_indisponibles_ne_produisent_aucune_famille_dispatchable(tmp_path):
    racine = _mini_depot(tmp_path)
    report = census.census(racine, racine / "MyIA.AI.Notebooks", now=NOW,
                            issues=[], with_issues=False)
    assert report["params"]["issues_available"] is False
    assert report["frozen_families"] == []
    famille = next(f for f in report["families"] if f["family"] == "SerieA-01")
    assert famille["frozen"] is False
    assert "issues ouvertes inconnues" in famille["reason"]
    assert "NON DISPATCHABLE" in census.dashboard_line(report)


def test_les_jumeaux_ne_comptent_pour_qu_un_carnet(tmp_path):
    """SerieC porte deux FICHIERS mais un seul carnet enseigne."""
    racine = _mini_depot(tmp_path)
    report = _recenser(racine)
    famille = next(f for f in report["families"] if f["family"] == "SerieC-01")
    assert famille["notebooks"] == 2
    assert famille["concepts"] == 1


def test_la_date_du_dernier_ajout_vient_de_la_naissance(tmp_path):
    """Le rapport porte la date de naissance, pas celle du dernier commit."""
    racine = _mini_depot(tmp_path)
    report = _recenser(racine)
    famille = next(f for f in report["families"] if f["family"] == "SerieA-01")
    assert famille["last_add"].startswith("2026-01-15")
    assert famille["members"][0]["birth"].startswith("2026-01-15")


def test_le_plan_est_relu_dans_le_readme_avec_sa_preuve(tmp_path):
    racine = _mini_depot(tmp_path)
    report = _recenser(racine)
    famille = next(f for f in report["families"] if f["family"] == "SerieA-01")
    assert famille["plan"] is True
    assert famille["plan_evidence"]
    assert "README.md" in famille["readme"]


def test_le_compte_des_concepts_et_des_familles_est_publie(tmp_path):
    racine = _mini_depot(tmp_path)
    report = _recenser(racine)
    assert report["totals"]["notebooks"] == 9
    assert report["totals"]["families"] == 5
    assert report["params"]["frozen_days"] == census.DEFAULT_FROZEN_DAYS


# --------------------------------------------------------------------------
# Le plan : une preuve, pas une sous-chaine (revue Hermes du 30/11, point 3)
# --------------------------------------------------------------------------

def _membre(nom: str, accr: str | None = None) -> census.Member:
    return census.Member(path=f"SerieA/{nom}", accr=accr, lang=None,
                         concept=nom.replace(".ipynb", ""))


def test_le_plan_exige_un_lien_vers_un_carnet_de_la_famille():
    """CONTROLE POSITIF : le lien vise un carnet de la famille."""
    famille = census.Family(serie="SerieA", number="01", key="SerieA-01",
                             label="SerieA-01")
    trouve, preuve = census.plan_in(
        "| 01 | [SerieA-01-Alpha](SerieA-01-Alpha.ipynb) |", famille,
        [_membre("SerieA-01-Alpha.ipynb")])
    assert trouve is True
    assert preuve and "SerieA-01-Alpha.ipynb" in preuve


def test_le_plan_ne_se_content_pas_d_un_nombre_de_tableau():
    """CONTROLE NEGATIF : `| 07 |` seul ne prouve aucun plan.

    Le numero seul designe un numero, pas un carnet : le plan doit etre
    designe par un lien vers un carnet de la famille.
    """
    famille = census.Family(serie="Tweety", number="07", key="Tweety-07",
                             label="Tweety-07")
    trouve, preuve = census.plan_in("| 07 | prix du billet |", famille, [])
    assert trouve is False
    assert preuve is None


def test_le_plan_ne_confond_pas_une_famille_avec_son_accretion():
    """CONTROLE NEGATIF : `Lean-03` est une sous-chaine de `Lean-03b`.

    Une mention de `Lean-03b` ne prouve pas un plan pour `Lean-03`.
    """
    famille = census.Family(serie="Lean", number="03", key="Lean-03",
                             label="Lean-03")
    trouve, preuve = census.plan_in(
        "| 03b | [Lean-03b-X](Lean-03b-X.ipynb) |", famille, [])
    assert trouve is False
    assert preuve is None


def test_le_plan_en_cellule_de_tableau_exige_l_accretion_de_la_famille():
    """La cellule de tableau vaut quand la famille porte une accretion.

    `| 01b |` designe le carnet `SerieA-01b` : c'est une preuve. `| 01 |`
    seul ne l'est pas (CONTROLE NEGATIF ci-dessus).
    """
    famille = census.Family(serie="SerieA", number="01", key="SerieA-01",
                             label="SerieA-01")
    trouve, preuve = census.plan_in("| 01b | ce que montre le carnet |",
                                     famille, [_membre("SerieA-01b.ipynb", "b")])
    assert trouve is True
    assert preuve and "01b" in preuve


# --------------------------------------------------------------------------
# Le sous-repertoire : un artefact Papermill n'est pas un carnet
# (revue Hermes du 30/11, point 4)
# --------------------------------------------------------------------------

def test_un_artefact_papermill_ne_compte_pas_comme_un_carnet(tmp_path):
    """CONTROLE NEGATIF du faux negatif : `SerieF-01-Solo/` porte son carnet
    ET sa sortie Papermill.

    Compte en brut, le dossier portait deux « carnets » : la famille perdait son
    seul critere de descendance et sortait du census en silence.
    """
    racine = _mini_depot(tmp_path)
    dossier = racine / "MyIA.AI.Notebooks" / "SerieF" / "SerieF-01-Solo"
    _ecrire_nb(dossier / "SerieF-01-Solo.ipynb")
    _ecrire_nb(dossier / "SerieF-01-Solo_output.ipynb")
    assert census.own_subdirectory(
        Path("MyIA.AI.Notebooks/SerieF/SerieF-01-Solo/SerieF-01-Solo.ipynb"),
        racine, racine / "MyIA.AI.Notebooks", "SerieF") is True


def test_une_famille_dans_son_sous_repertoire_reste_descendue_avec_un_artefact(
        tmp_path):
    """CONTROLE POSITIF de bout en bout : l'artefact Papermill **suivi par
    git** ne fait pas perdre la descendance."""
    racine = _mini_depot(tmp_path)
    dossier = racine / "MyIA.AI.Notebooks" / "SerieF" / "SerieF-01-Solo"
    _ecrire_nb(dossier / "SerieF-01-Solo.ipynb")
    _ecrire_nb(dossier / "SerieF-01-Solo_output.ipynb")
    _git(racine, "add", "-A")
    _git(racine, "add", "-f", "MyIA.AI.Notebooks/SerieF/SerieF-01-Solo/"
                              "SerieF-01-Solo_output.ipynb")
    _git(racine, "commit", "-q", "-m", "artefact papermill", date=ANCIEN)
    report = _recenser(racine)
    famille = next(f for f in report["families"] if f["family"] == "SerieF-01")
    assert famille["descendue"] is True
    assert famille["members"][0]["own_subdirectory"] is True


# --------------------------------------------------------------------------
# Les sorties
# --------------------------------------------------------------------------

def test_la_ligne_de_tableau_de_bord_est_une_ligne(tmp_path):
    racine = _mini_depot(tmp_path)
    report = _recenser(racine)
    ligne = census.dashboard_line(report)
    assert "\n" not in ligne
    assert "census sous-series figees" in ligne


def test_le_cli_rend_le_json_et_la_ligne(tmp_path):
    racine = _mini_depot(tmp_path)
    sortie = subprocess.run(
        [sys.executable, str(SCRIPT), "--repo-root", str(racine),
         "--notebooks-root", "MyIA.AI.Notebooks", "--no-gh", "--json"],
        capture_output=True, text=True, check=True,
        encoding="utf-8", errors="replace")
    rapport = json.loads(sortie.stdout)
    assert rapport["instrument"]["name"] == "census_frozen_subseries"
    assert rapport["families"]

    sortie = subprocess.run(
        [sys.executable, str(SCRIPT), "--repo-root", str(racine),
         "--notebooks-root", "MyIA.AI.Notebooks", "--no-gh", "--dashboard-line"],
        capture_output=True, text=True, check=True,
        encoding="utf-8", errors="replace")
    assert sortie.stdout.strip().count("\n") == 0


@pytest.mark.parametrize(
    ('instant', 'figee', 'relation'),
    [
        ('2026-12-04T10:59:59.999999+01:00', True, 'avant le seuil'),
        ('2026-12-04T11:00:00+01:00', False, 'au seuil ou après le seuil'),
        ('2026-12-04T11:00:00.000001+01:00', False, 'au seuil ou après le seuil'),
    ],
)
def test_verdict_explique_la_relation_exacte_au_seuil(instant, figee, relation):
    """Même jour et fuseaux différents : le texte doit suivre la comparaison réelle."""
    seuil = datetime(2026, 12, 4, 10, 0, tzinfo=timezone.utc)
    famille = census.family_of(Path('SerieA-01b-Exemple-Python.ipynb'))
    assert famille is not None
    membre = census.Member(path='SerieA-01b-Exemple-Python.ipynb', accr='b',
                           lang='Python', concept='exemple', birth=instant,
                           a_accretion=True)
    rapport = census.FamilyReport(family=famille, members=[membre])
    verdict, raison = census._verdict(rapport, seuil, max_notebooks=2)
    assert verdict is figee
    assert relation in raison
    assert instant in raison
    assert seuil.isoformat() in raison
