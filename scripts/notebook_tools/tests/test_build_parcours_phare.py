"""Tests du generateur des pages du parcours phare (pli 3.3, #27554).

Le generateur produit deux pages depuis un seul artefact de mesure :
`docs/reference/parcours-phare.md` (la mesure) et
`docs/curriculum/parcours-phare-accueil.md` (l'accueil du parcours). Ces tests
exercent les quatre conditions qui font la valeur de l'outil :

1. **Chaque chiffre de la page vient de l'artefact** — une page abimee ne
   peut pas passer : le controle `--check` la regenere et compare ;
2. **Chaque lien vise un fichier qui existe** — un carnet renomme rend le
   controle rouge, au lieu de laisser la page citer un chemin perime ;
3. **Chaque niveau annonce est celui du referentiel** — la page n'invente
   aucune strate : elle rend ce que `docs/curriculum/niveaux.json` classe ;
4. **La page reste jouable par Quarto** — pas de separateur `---` seul, et
   aucun renvoi interne a une autre page.

Le cas negatif (un artefact modifie, un carnet absent) est exerce dans les deux
sens sur une copie temporaire du depot.
"""
from __future__ import annotations

import importlib
import json
import re
import shutil
import sys
from pathlib import Path

import pytest

RACINE = Path(__file__).resolve().parents[3]
OUTILS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(OUTILS))

build = importlib.import_module("build_parcours_phare")

MESURES = json.loads((RACINE / build.MESURES_REL).read_text(encoding="utf-8"))
PAGE = (RACINE / build.PAGE_OUTPUT_REL).read_text(encoding="utf-8")
DOSSIER_PAGE = (RACINE / build.PAGE_OUTPUT_REL).parent

#: Les paragraphes « Modules : ... » de la page, dans l'ordre de la page.
PARAGRAPHES = PAGE.split("Modules : ")[1:]


def _liens_relatifs(texte: str) -> list[tuple[str, str]]:
    """Les liens relatifs d'un texte : (cible sans ancre, ancre ou chaine vide)."""
    liens = []
    for cible in re.findall(r"\]\(([^)\s]+)\)", texte):
        if cible.startswith(("http://", "https://", "#")):
            continue
        fichier, _, ancre = cible.partition("#")
        liens.append((fichier, ancre))
    return liens


def _ancres(fichier: Path) -> set[str]:
    """Les identifiants que donnent les titres d'un document markdown."""
    ancres = set()
    for ligne in fichier.read_text(encoding="utf-8").splitlines():
        titre = re.match(r"^#{1,6}\s+(.*)$", ligne)
        if titre:
            ancres.add(re.sub(r"[^\w\s-]", "", titre.group(1).lower()).strip().replace(" ", "-"))
    return ancres


# --------------------------------------------------------------------------
# L'etat de l'arbre
# --------------------------------------------------------------------------

def test_les_deux_pages_sont_a_jour():
    """Le controle `--check` passe sur l'arbre : les pages sont celles du gabarit."""
    assert build.main(["--repo-root", str(RACINE), "--check"]) == 0


def test_la_page_de_mesure_nest_pas_touchee():
    """La page de mesure reste ce que le gabarit en fait : pas de derive."""
    rendu = build.render(RACINE)
    assert rendu == (RACINE / build.OUTPUT_REL).read_text(encoding="utf-8")


def test_la_page_vit_dans_le_foyer_des_parcours():
    """La page d'accueil rejoint le foyer des parcours pedagogiques
    (`docs/curriculum/`, carte de `docs/README.md`). Ni la racine de `docs/`, qui
    ne porte que des fichiers d'entree, ni `docs/reference/`, repertoire a plat
    dont la cible est la structure (organ `check_flat_dirs.py`)."""
    dossier_page = Path(build.PAGE_OUTPUT_REL).parent
    assert dossier_page == Path(build.NIVEAUX_REL).parent == Path("docs/curriculum")
    assert dossier_page != Path(build.OUTPUT_REL).parent


def test_la_page_se_declare_generee():
    assert "ne pas éditer à la main" in PAGE


def test_la_page_ne_porte_pas_de_separateur_hr():
    """Un `---` seul ferait sauter la page de la liste de rendu de Quarto."""
    for ligne in PAGE.splitlines():
        assert ligne.strip() != "---", ligne


# --------------------------------------------------------------------------
# Les chiffres viennent de l'artefact
# --------------------------------------------------------------------------

def test_les_compteurs_de_la_page_viennent_de_l_artefact():
    assert "| Carnets jouables de bout en bout | **%d** |" % MESURES["modules_playables"] in PAGE
    assert "| Modules mesurés au total | %d |" % MESURES["modules_total"] in PAGE
    assert "| Modules qui ne se jouent pas encore | %d |" % MESURES["modules_failing"] in PAGE
    assert "| Temps de carnet cumulé | **%s** |" % MESURES["total_wall"] in PAGE
    assert "| Machine de mesure | `%s` |" % MESURES["mesure"]["machine"] in PAGE
    assert "| Image | `%s` |" % MESURES["mesure"]["image"] in PAGE
    assert "| Clés d'API | **%s** |" % MESURES["mesure"]["cle_api"] in PAGE


def test_chaque_module_jouable_est_liste_avec_son_temps_et_son_lien():
    remontee = "../" * len(Path(build.PAGE_OUTPUT_REL).parent.parts)
    for entry in MESURES["playable"]:
        lien = "%s%s/%s" % (remontee, build.NOTEBOOKS_REL, entry["path"])
        assert "| [%s](%s) |" % (entry["module"], lien) in PAGE, entry["module"]
        assert "| %s |" % entry["wall"] in PAGE


def test_le_bouton_de_lancement_est_present_pour_chaque_module():
    """Un bouton de lancement par module, calcule par l'organe des boutons."""
    boutons = re.findall(r"\[Codespaces\]\(https://github\.com/codespaces/new", PAGE)
    assert len(boutons) == len(MESURES["playable"])
    assert "[![Ouvrir dans GitHub Codespaces]" in PAGE


def test_chaque_mouvement_reporte_les_modules_de_sa_famille():
    """Le ieme mouvement de la page porte les modules de la ieme famille."""
    assert len(PARAGRAPHES) == len(build.MOUVEMENTS)
    for (cle, prefixes), paragraphe in zip(build.MOUVEMENTS, PARAGRAPHES):
        modules = re.findall(r"`([^`]+)`", paragraphe.split("\n\n", 1)[0])
        assert modules, cle
        for module in modules:
            assert any(module.startswith(prefixe) for prefixe in prefixes), module


def test_un_module_hors_mouvement_est_une_erreur():
    """Un carnet qui n'entre dans aucun mouvement leve : il n'est jamais range en silence."""
    with pytest.raises(KeyError):
        build._mouvement_de("Tweety-02-Basic-Logics")


def test_les_noms_des_modules_en_echec_ne_sont_pas_rendus():
    """Un renommage des modules en echec ne doit pas perimer la page d'accueil."""
    for entry in MESURES["failing"]:
        assert entry["module"] not in PAGE, entry["module"]


def test_les_obstacles_renvoyent_a_la_page_de_mesure():
    """Le renvoi « voir obstacle 3 » vaut pour la page de mesure, pas ici : la page
    pointe vers la section des obstacles de cette page, depuis son propre dossier."""
    assert "(voir obstacle" not in PAGE
    cibles = re.findall(r"\]\(([^)#\s]+)#trois-obstacles-trois-mesures\)", PAGE)
    assert len(cibles) == 1
    assert (DOSSIER_PAGE / cibles[0]).resolve() == (RACINE / build.OUTPUT_REL).resolve()


# --------------------------------------------------------------------------
# Les niveaux sont ceux du referentiel, jamais un jugement recopie
# --------------------------------------------------------------------------

def test_les_niveaux_annonces_sont_ceux_du_referentiel():
    """La table des niveaux est exactement ce que le referentiel classe."""
    lignes = build._niveaux(MESURES, RACINE)
    assert build._table_niveaux(lignes) in PAGE
    # La coupure de ligne du gabarit ne change pas la phrase : blancs normalises.
    phrase = "classe %d des %d modules" % (len(lignes), len(MESURES["playable"]))
    assert phrase in " ".join(PAGE.split())
    assert build._reste_niveaux(MESURES, len(lignes)) in PAGE


def test_la_phrase_sur_les_modules_non_classes_suit_le_referentiel():
    """Le referentiel classe tout : la page ne dit pas qu'il en reste."""
    total = len(MESURES["playable"])
    assert build._reste_niveaux(MESURES, total).startswith("Tous les modules")
    assert "ne sont pas encore classés" not in build._reste_niveaux(MESURES, total)


def test_la_page_n_attribue_aucune_strate_aux_modules_non_classes():
    """Un module que le referentiel ne cite n'entre dans aucune strate de la page."""
    referentiel = (RACINE / build.NIVEAUX_REL).read_text(encoding="utf-8")
    attendus = sorted(entry["module"] for entry in MESURES["playable"]
                      if entry["path"] in referentiel)
    rendus = sorted(module for module, _, _ in build._niveaux(MESURES, RACINE))
    assert rendus == attendus
    strates = {branche["id"] for branche in build._branches_niveaux(RACINE)}
    for _, strate, _ in build._niveaux(MESURES, RACINE):
        assert strate in strates


def test_une_strate_sans_prerequis_n_en_affiche_pas():
    branches = build._branches_niveaux(RACINE)
    premiere = branches[0]["id"]
    assert build._chaine_prerequis(branches, premiere) == [premiere]


# --------------------------------------------------------------------------
# Les liens de la page resolvent
# --------------------------------------------------------------------------

def test_chaque_lien_relatif_de_la_page_vise_un_fichier_existant():
    """Un lien relatif de la page se resout depuis son dossier : un carnet renomme,
    une page deplacee ou un referentiel retire rend le controle rouge ou ce test."""
    liens = _liens_relatifs(PAGE)
    assert len(liens) >= len(MESURES["playable"])
    for fichier, ancre in liens:
        cible = DOSSIER_PAGE / fichier
        assert cible.is_file(), fichier
        if ancre:
            assert ancre in _ancres(cible), (fichier, ancre)


# --------------------------------------------------------------------------
# Le cas negatif, sur une copie temporaire du depot
# --------------------------------------------------------------------------

def _copie(tmp_path: Path) -> Path:
    """Une copie minimale du depot : gabarits, artefacts, carnets (vides)."""
    racine = tmp_path / "depot"
    for rel in (build.TEMPLATE_REL, build.MESURES_REL, build.PAGE_TEMPLATE_REL, build.NIVEAUX_REL):
        cible = racine / rel
        cible.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(RACINE / rel, cible)
    for entry in MESURES["playable"]:
        carnet = racine / build.NOTEBOOKS_REL / entry["path"]
        carnet.parent.mkdir(parents=True, exist_ok=True)
        carnet.write_text("{}\n", encoding="utf-8")
    devcontainer = racine / ".devcontainer" / "devcontainer.json"
    devcontainer.parent.mkdir(parents=True, exist_ok=True)
    devcontainer.write_text("{}\n", encoding="utf-8")
    return racine


def test_le_controle_passe_sur_une_copie_fiable(tmp_path):
    racine = _copie(tmp_path)
    assert build.main(["--repo-root", str(racine)]) == 0
    assert build.main(["--repo-root", str(racine), "--check"]) == 0


def test_un_artefact_modifie_rend_le_controle_rouge(tmp_path):
    """Controle negatif : un chiffre change dans l'artefact, la page n'est plus a jour."""
    racine = _copie(tmp_path)
    assert build.main(["--repo-root", str(racine)]) == 0
    artefact = racine / build.MESURES_REL
    donnees = json.loads(artefact.read_text(encoding="utf-8"))
    donnees["playable"][0]["wall"] = "1 h 00"
    artefact.write_text(json.dumps(donnees, ensure_ascii=False, indent=2), encoding="utf-8")
    assert build.main(["--repo-root", str(racine), "--check"]) == 1


def test_un_carnet_absent_rend_le_controle_rouge(tmp_path):
    """Controle negatif : un carnet renomme ou supprime rend la page invalide."""
    racine = _copie(tmp_path)
    assert build.main(["--repo-root", str(racine)]) == 0
    (racine / build.NOTEBOOKS_REL / MESURES["playable"][0]["path"]).unlink()
    assert build.main(["--repo-root", str(racine), "--check"]) == 1


def test_un_referentiel_retire_rend_le_controle_rouge(tmp_path):
    """Controle negatif : sans referentiel des niveaux, aucune page n'est ecrite."""
    racine = _copie(tmp_path)
    assert build.main(["--repo-root", str(racine)]) == 0
    (racine / build.NIVEAUX_REL).unlink()
    assert build.main(["--repo-root", str(racine), "--check"]) == 1
