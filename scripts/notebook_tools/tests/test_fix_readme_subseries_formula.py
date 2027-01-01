"""Tests du fixer ``fix_readme_subseries_formula`` (#29933).

Chaque test se lit comme un bord de la regle : ce qui doit tomber, et ce qu'une
regle trop large casserait. Les deux derniers gardent les emetteurs (gabarit de
l'agent et fixture de l'organe de forme) : tant qu'ils portent la formule, chaque
nouveau README la reproduit.
"""
from __future__ import annotations

import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

import reparation.fix_readme_subseries_formula as fix  # noqa: E402

REPO = Path(__file__).resolve().parents[3]
AGENT = REPO / ".claude" / "agents" / "readme-updater.md"
FIXTURE = REPO / "scripts" / "notebook_tools" / "tests" / "fixtures" / "readme_series" / "conforming.md"

# La phrase type, telle que mesuree sur `origin/main` (ec99c4a8d0e, 2026-12-05).
PHRASE_PLURIEL = (
    "Un README de série se lit à plusieurs vitesses : le parcours principal par les numéros nus, "
    "l'approfondissement par les lettres, la recherche en cours par les sous-séries et la section "
    "« Pour aller plus loin ». Le principe est exposé à la racine du dépôt, dans "
    "[« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture)."
)
PHRASE_SINGULIER = (
    "Un README de série se lit à plusieurs vitesses : le parcours principal par les numéros nus, "
    "l'approfondissement par les lettres, la recherche en cours par la sous-série et "
    "« Pour aller plus loin ». Le principe est exposé à la racine du dépôt, dans "
    "[« Choisir sa vitesse de lecture »](../../../README.md#choisir-sa-vitesse-de-lecture)."
)
PUCE_PART4 = (
    "- **Vous cherchez la recherche en cours** : la [sous-série MGS vs mealpy]"
    "(#sous-séries-découverte), puis [« Pour aller plus loin »]"
    "(#pour-aller-plus-loin--niveau-recherche)."
)


def _rule(name: str) -> tuple[str, str]:
    for rule_name, old, new in fix.RULES:
        if rule_name == name:
            return old, new
    raise AssertionError("regle absente : %s" % name)


def test_six_regles_six_noms():
    assert fix.RULE_NAMES == (
        "PLURAL", "SINGULAR", "BULLET",
        "AGENT_BULLET", "AGENT_SECTION", "AGENT_CHECKLIST",
    )


@pytest.mark.parametrize("nom", fix.RULE_NAMES)
def test_chaque_regle_tire_sur_son_litteral_et_pas_deux_fois(nom):
    old, new = _rule(nom)
    corrige, touches = fix.apply_text("avant\n" + old + "\napres")
    assert touches == {nom: 1}
    assert new in corrige
    assert old not in corrige
    # Idempotence : un second passage ne trouve plus rien.
    assert fix.apply_text(corrige) == (corrige, {})
    assert fix.check_text(corrige) == {}


def test_phrase_pluriel_la_sous_serie_n_est_plus_une_vitesse():
    corrige, touches = fix.apply_text(PHRASE_PLURIEL)
    assert touches == {"PLURAL": 1}
    assert "par les sous-séries" not in corrige
    assert "la recherche en cours dans la section « Pour aller plus loin »." in corrige
    assert fix.FORME_PLURIEL in corrige
    # Le principe a la racine reste cite, a l'identique.
    queue = PHRASE_PLURIEL[PHRASE_PLURIEL.index("Le principe est exposé"):]
    assert corrige.endswith(queue)


def test_phrase_singuliere_de_part4():
    corrige, touches = fix.apply_text(PHRASE_SINGULIER)
    assert touches == {"SINGULAR": 1}
    assert fix.FORME_SINGULIER in corrige
    assert fix.FORME_PLURIEL not in corrige


def test_puce_part4_la_recherche_d_abord_la_sous_serie_ensuite():
    corrige, touches = fix.apply_text(PUCE_PART4)
    assert touches == {"BULLET": 1}
    assert sorted(fix.destinations(corrige)) == sorted(fix.destinations(PUCE_PART4))
    assert corrige.index("(#pour-aller-plus-loin") < corrige.index("(#sous-séries")
    assert "ce n'est pas une vitesse de lecture." in corrige


@pytest.mark.parametrize("nom", fix.RULE_NAMES)
def test_aucune_regle_ne_change_une_destination_de_lien(nom):
    old, new = _rule(nom)
    assert sorted(fix.destinations(new)) == sorted(fix.destinations(old)), nom


def test_seule_la_regle_bullet_reordonne_les_liens():
    """Une regle qui reordonne les liens doit l'annoncer : BULLET est la seule."""
    reordonnes = []
    for nom, old, new in fix.RULES:
        if fix.destinations(old) != fix.destinations(new):
            reordonnes.append(nom)
    assert reordonnes == ["BULLET"]


@pytest.mark.parametrize("nom", ["AGENT_BULLET", "AGENT_SECTION", "AGENT_CHECKLIST"])
def test_regles_agent_ascii(nom):
    old, new = _rule(nom)
    assert all(ord(car) < 128 for car in old + new)


@pytest.mark.parametrize(
    "ligne",
    [
        # Forme deja conforme (Planners/02-Classical, 03-Advanced, 04-NeuroSymbolic).
        "l'approfondissement par les lettres, la recherche en cours par la section "
        "« Pour aller plus loin ».",
        # Hors classe : la phrase nomme autre chose qu'une sous-serie.
        "la recherche en cours par les ponts inter-séries.",
        "la recherche en cours par les carnets de niveau Recherche.",
        "carnets de recherche et les ressources",
        # La puce conforme des READMEs de la classe.
        "- **Vous cherchez la recherche en cours** : allez directement à "
        "[« Pour aller plus loin »](#pour-aller-plus-loin--niveau-recherche).",
    ],
)
def test_lignes_conformes_ou_hors_classe_intactes(ligne):
    assert fix.check_text(ligne) == {}
    assert fix.apply_text(ligne) == (ligne, {})


def test_check_puis_apply_puis_check(tmp_path):
    README = tmp_path / "Serie" / "README.md"
    README.parent.mkdir()
    contenu = "# Titre\n\n" + PHRASE_PLURIEL + "\n\n## Parcours principal\n"
    README.write_bytes(contenu.encode("utf-8"))

    # Par defaut, --check n'ecrit rien et sort en 1.
    assert fix.main([str(tmp_path)]) == 1
    assert README.read_bytes() == contenu.encode("utf-8")

    assert fix.main(["--apply", str(tmp_path)]) == 0
    assert README.read_bytes() != contenu.encode("utf-8")
    assert b"\r\n" not in README.read_bytes(), "le passage a traduit les fins de ligne"
    assert fix.check_text(README.read_text(encoding="utf-8")) == {}

    # Fichier sain : check et apply rendent tous deux 0, apply n'ecrit plus.
    octets = README.read_bytes()
    assert fix.main(["--check", str(tmp_path)]) == 0
    assert fix.main(["--apply", str(tmp_path)]) == 0
    assert README.read_bytes() == octets


def test_apply_rend_l_invariant_ascii_du_gabarit_agent(tmp_path, monkeypatch):
    """Un dossier ``.claude/agents`` : le compte de caracteres non-ASCII ne bouge pas.

    On simule la violation en changeant la regle pour qu'elle emette un accent :
    le script doit refuser d'ecrire (SystemExit), fichier intact.
    """
    agent = tmp_path / ".claude" / "agents" / "readme-updater.md"
    agent.parent.mkdir(parents=True)
    old, _new = _rule("AGENT_BULLET")
    contenu = "x\n" + old + "\n« deja la »\n"
    agent.write_bytes(contenu.encode("utf-8"))

    fixe = [(nom, ancien, nouveau) for nom, ancien, nouveau in fix.RULES
            if nom != "AGENT_BULLET"]
    fixe.append(("AGENT_BULLET", old, old.replace("Sous-series", "Sous-série")))
    monkeypatch.setattr(fix, "RULES", tuple(fixe))

    with pytest.raises(SystemExit, match="ASCII"):
        fix.process(agent, True)
    assert agent.read_bytes() == contenu.encode("utf-8")


def test_json_de_deux_fichiers_dont_un_sain(tmp_path, capsys):
    sain = tmp_path / "a" / "README.md"
    malade = tmp_path / "b" / "README.md"
    sain.parent.mkdir()
    malade.parent.mkdir()
    sain.write_text("# Rien ici\n", encoding="utf-8")
    malade.write_text(PHRASE_SINGULIER + "\n", encoding="utf-8")

    assert fix.main(["--check", "--json", str(tmp_path)]) == 1
    sortie = capsys.readouterr().out
    assert '"occurrences": 1' in sortie
    assert "b/README.md" in sortie
    assert "a/README.md" not in sortie
    assert "SINGULAR" in sortie


def test_cible_absente_ne_fait_pas_tomber_le_script(tmp_path, capsys):
    absent = tmp_path / "introuvable.md"
    assert fix.main(["--check", str(absent)]) == 0
    assert "SKIP" in capsys.readouterr().err


def test_les_deux_emetteurs_ne_portent_plus_la_formule():
    """Le gabarit de l'agent et la fixture de l'organe de forme sont alignes."""
    for chemin in (AGENT, FIXTURE):
        texte = chemin.read_text(encoding="utf-8")
        assert fix.check_text(texte) == {}, "%s re-emet encore la formule" % chemin
    gabarit = AGENT.read_text(encoding="utf-8")
    assert "sous-domaine" in gabarit and "banc de recherche" in gabarit
