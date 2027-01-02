"""Les temoins du suivi J+7/30/90 du pli 1 de l'Origami.

Les temoins du **coeur pur** sont sans reseau et sans `git` : les commits
sont fabriques, la fenetre est une date fixe, le resultat se lit. Un
temoin de plus utilise un **depot git jetable** (cree dans `tmp_path`) pour
verifier que la lecture filtree par numero retrouve une livraison **plus
vieille que la fenetre courte** -- l'artefact mesure sur l'echantillon
reel, ou huit dossiers semblaient sans livraison alors que leur commit de
livraison datait de plus de 240 jours.

Le contrat que ces temoins verrouillent :
- un dossier **clos sans livraison appariee** est « inconnu », jamais un
  echec ; « sans objet » est reserve aux **temoins ouverts** ;
- une fenetre **non echue** est notee telle, jamais presumee ;
- une livraison appariee **sans chemins lus** est « inconnu », jamais
  « stable » : sans chemin, la fenetre n'a rien mesure ;
- une reprise qui couvre le dossier est **induite**, une reprise qui ne le
  couvre pas est **sans lien attribuable** ;
- les **temoins ouverts** ne sont jamais comptes comme des reprises.
"""
from __future__ import annotations

import os
import subprocess
import sys
from datetime import UTC, datetime, timedelta
from pathlib import Path

from coordination import origami_suivi
from coordination.origami_suivi import Commit, Suivi

DEBUT = datetime(2026, 9, 1, 12, 0, tzinfo=UTC)


def _commit(sha: str, jours: float, sujet: str = "fix(x): une livraison",
            corps: str = "", chemins: tuple[str, ...] = ("docs/a.md",)) -> Commit:
    return Commit(sha=sha, date=DEBUT + timedelta(days=jours), sujet=sujet,
                  corps=corps, chemins=chemins)


def _citations(commits: list[Commit]) -> tuple[dict[int, list[dict]], dict[str, set[int]]]:
    """Les deux tables que l'organe produit, sans toucher au depot."""
    brutes = origami_suivi.citations_brutes(commits)
    table = {numero: [c for c in entrees if c["ferme"] or c["canonique"]]
             for numero, entrees in brutes.items()}
    return table, origami_suivi.couvertures_par_commit(brutes)


def test_un_dossier_sans_citation_n_a_pas_de_livraison_appariee():
    """Aucun commit ne couvre le dossier : aucune livraison n'est mesuree."""
    commits = [_commit("aaaa", 0, corps="Closes #100")]
    table, _ = _citations(commits)
    livraison, nature = origami_suivi.livraison_du_dossier(commits, 999, table)
    assert livraison is None and nature == ""


def test_une_livraison_sans_chemins_lus_est_inconnue():
    """Une livraison appariee dont les chemins n'ont pas ete lus n'a rien mesure.

    Avant ce temoin, `chemins` vide rendait la condition de reprise fausse
    et la fenetre sortait « stable » : un dossier sans chemin lu paraissait
    sans dette, a l'envers de ce que la mesure a vu.
    """
    livraison = _commit("aaaa", 0, corps="Closes #100", chemins=())
    reprise = _commit("bbbb", 10, corps="fix(docs): une reprise",
                      chemins=("docs/a.md",))
    fenetre = origami_suivi.etat_de_la_fenetre(
        100, livraison, 30, [livraison, reprise], DEBUT + timedelta(days=200))
    assert fenetre["etat"] == origami_suivi.INCONNU
    assert fenetre["reprises"] == 0


def test_une_livraison_sans_chemins_lus_reste_non_echue_avant_la_borne():
    """L'inconnu ne se substitue pas au « non echu » : la borne prime."""
    livraison = _commit("aaaa", 0, corps="Closes #100", chemins=())
    fenetre = origami_suivi.etat_de_la_fenetre(
        100, livraison, 90, [livraison], DEBUT + timedelta(days=10))
    assert fenetre["etat"] == origami_suivi.NON_ECHU


def test_suivre_distingue_dossier_clos_sans_appariement_et_temoin(tmp_path, monkeypatch):
    """« sans objet » est reserve aux temoins ; un clos non apparie est « inconnu ».

    Le dossier 300 (clos) n'est couvert par aucun commit : son etat est
    « inconnu », parce qu'un defaut d'appariement ne vaut jamais absence
    de livraison. Le temoin 400 (ouvert a la capture) reste « sans objet ».
    """
    commits = [_commit("aaaa", 0, corps="Closes #100", chemins=("docs/a.md",))]
    brutes = origami_suivi.citations_brutes(commits)

    monkeypatch.setattr(origami_suivi, "commits_cites",
                        lambda *a, **kw: commits)
    monkeypatch.setattr(origami_suivi, "citations_brutes", lambda c: brutes)
    monkeypatch.setattr(origami_suivi, "chemins_des",
                        lambda depot, shas: {c.sha: c.chemins for c in commits})
    monkeypatch.setattr(origami_suivi, "commits_touchant",
                        lambda *a, **kw: [])
    monkeypatch.setattr(origami_suivi, "statuts_du_commit",
                        lambda depot, sha: [("M", "docs/a.md")])

    suivis = origami_suivi.suivre(tmp_path, [100, 300, 400], temoins={400},
                                  maintenant=DEBUT + timedelta(days=200))

    par_numero = {s.numero: s for s in suivis}
    assert par_numero[100].livraison is not None
    assert par_numero[100].fusion is not None
    assert par_numero[100].fusion["modifies"] == 1
    assert par_numero[300].fusion is None
    assert par_numero[100].fenetres[30]["etat"] == "stable"
    assert par_numero[300].livraison is None
    assert par_numero[300].fenetres[30]["etat"] == origami_suivi.INCONNU
    assert par_numero[400].temoignage is True
    assert par_numero[400].fenetres[30]["etat"] == origami_suivi.SANS_OBJET

    comptes = origami_suivi.effectifs(suivis, 30)
    assert comptes["dossiers_clos"] == 2
    assert comptes["livraisons_mesurees"] == 1
    assert comptes["par_etat"] == {"stable": 1, "inconnu": 1}
    assert comptes["temoins_exclus"] == 1
    assert comptes["chemins_livres"] == 1


def test_une_fermeture_prime_sur_le_lien():
    """`Closes #N` est une preuve de livraison ; `See #N` n'en est qu'une."""
    commits = [
        _commit("aaaa", 0, corps="See #100", chemins=("docs/a.md",)),
        _commit("bbbb", 2, corps="Closes #100", chemins=("docs/b.md",)),
    ]
    table, _ = _citations(commits)
    livraison, nature = origami_suivi.livraison_du_dossier(commits, 100, table)
    assert livraison is not None and livraison.sha == "bbbb"
    assert nature == "fermeture"


def test_un_lien_seul_est_nomme_lien():
    commits = [_commit("aaaa", 0, corps="See #100")]
    table, _ = _citations(commits)
    livraison, nature = origami_suivi.livraison_du_dossier(commits, 100, table)
    assert livraison is not None and livraison.sha == "aaaa"
    assert nature == "lien"


def test_une_fenetre_non_echue_est_notee_telle():
    """La borne est dans le futur : la fenetre ne se mesure pas.

    La livraison est du jour 0 ; a J+10, la fenetre de 7 jours est **echue**
    (elle se mesure), celles de 30 et 90 jours ne le sont pas.
    """
    commits = [_commit("aaaa", 0, corps="Closes #100")]
    maintenant = DEBUT + timedelta(days=10)
    etats = {j: origami_suivi.etat_de_la_fenetre(100, commits[0], j, commits,
                                                 maintenant)["etat"]
             for j in origami_suivi.FENETRES}
    assert etats[7] == "stable"
    assert etats[30] == origami_suivi.NON_ECHU
    assert etats[90] == origami_suivi.NON_ECHU


def test_une_reprise_citant_le_dossier_est_induite():
    """Une reprise qui cite le meme dossier est une dette **induite**."""
    commits = [
        _commit("aaaa", 0, corps="Closes #100"),
        _commit("bbbb", 10, corps="fix(docs): reprise\n\nCloses #100",
                chemins=("docs/a.md",)),
    ]
    fenetre = origami_suivi.etat_de_la_fenetre(100, commits[0], 30, commits,
                                               DEBUT + timedelta(days=200))
    assert fenetre["etat"] == "reprise"
    assert fenetre["reprises"] == 1
    assert fenetre["induites"] == 1
    assert fenetre["sans_lien"] == 0


def test_une_reprise_portant_la_portee_du_dossier_est_induite():
    """`fix(docs,#100):` est la forme du depot pour designer le grain."""
    commits = [
        _commit("aaaa", 0, corps="Closes #100"),
        _commit("bbbb", 10, sujet="fix(docs,#100): une reprise"),
    ]
    fenetre = origami_suivi.etat_de_la_fenetre(100, commits[0], 30, commits,
                                               DEBUT + timedelta(days=200))
    assert fenetre["etat"] == "reprise"
    assert fenetre["induites"] == 1


def test_une_reprise_sans_lien_reste_sans_lien_attribuable():
    """Une reprise qui ne cite pas le dossier : l'attribution reste inconnue."""
    commits = [
        _commit("aaaa", 0, corps="Closes #100"),
        _commit("bbbb", 10, corps="fix(docs): reprise sans lien",
                chemins=("docs/a.md",)),
    ]
    fenetre = origami_suivi.etat_de_la_fenetre(100, commits[0], 30, commits,
                                               DEBUT + timedelta(days=200))
    assert fenetre["etat"] == "reprise"
    assert fenetre["reprises"] == 1
    assert fenetre["induites"] == 0
    assert fenetre["sans_lien"] == 1


def test_une_reprise_apres_la_borne_ne_compte_pas():
    """La fenetre est fermee : une reprise posterieure a la borne est ignoree."""
    commits = [
        _commit("aaaa", 0, corps="Closes #100"),
        _commit("bbbb", 40, corps="fix(docs): reprise tardive",
                chemins=("docs/a.md",)),
    ]
    maintenant = DEBUT + timedelta(days=200)
    etats = {j: origami_suivi.etat_de_la_fenetre(100, commits[0], j, commits,
                                                 maintenant)["etat"]
             for j in origami_suivi.FENETRES}
    assert etats[7] == "stable"
    assert etats[30] == "stable"
    assert etats[90] == "reprise"


def test_une_reprise_hors_chemins_livres_ne_compte_pas():
    """Seuls les chemins livres sont suivis."""
    commits = [
        _commit("aaaa", 0, corps="Closes #100", chemins=("docs/a.md",)),
        _commit("bbbb", 10, corps="fix(autre): sans rapport", chemins=("src/b.py",)),
    ]
    fenetre = origami_suivi.etat_de_la_fenetre(100, commits[0], 30, commits,
                                               DEBUT + timedelta(days=200))
    assert fenetre["etat"] == "stable"


def test_les_temoins_ouverts_sont_exclus_des_comptes():
    """Un temoin ouvert n'est pas une livraison : il ne compte pas."""
    livre = Suivi(numero=100, livraison=_commit("aaaa", 0, corps="Closes #100"))
    livre.fenetres[30] = {"jours": 30, "etat": "stable", "reprises": 0,
                          "induites": 0, "sans_lien": 0}
    temoin = Suivi(numero=200, temoignage=True)
    temoin.fenetres[30] = {"jours": 30, "etat": "sans objet", "reprises": 0,
                           "induites": 0, "sans_lien": 0}
    comptes = origami_suivi.effectifs([livre, temoin], 30)
    assert comptes["dossiers_clos"] == 1
    assert comptes["livraisons_mesurees"] == 1
    assert comptes["temoins_exclus"] == 1
    assert comptes["reprises_induites"] == 0
    assert comptes["reprises_sans_lien"] == 0


def test_les_effets_rendent_les_effectifs_par_etat():
    stable = Suivi(numero=100, livraison=_commit("aaaa", 0), type_livraison="fermeture")
    stable.fenetres[30] = {"jours": 30, "etat": "stable", "reprises": 0,
                           "induites": 0, "sans_lien": 0}
    reprise = Suivi(numero=200, livraison=_commit("bbbb", 0), type_livraison="lien")
    reprise.fenetres[30] = {"jours": 30, "etat": "reprise", "reprises": 1,
                            "induites": 1, "sans_lien": 0}
    comptes = origami_suivi.effectifs([stable, reprise], 30)
    assert comptes["par_etat"]["stable"] == 1
    assert comptes["par_etat"]["reprise"] == 1
    assert comptes["reprises_induites"] == 1
    assert comptes["livraisons_par_type"] == {"fermeture": 1, "lien": 1}


def test_un_dossier_clos_sans_livraison_compte_inconnu_pas_livre():
    """`dossiers_clos` compte les dossiers clos, livres ou non ; l'etat dit lequel.

    Un dossier clos sans livraison appariee reste dans le denominateur --
    il est compte « inconnu », pas ignore : c'est la seule facon de ne pas
    le faire disparaitre du rapport (regle 1 du pli 1).
    """
    inconnu = Suivi(numero=300)
    inconnu.fenetres[30] = {"jours": 30, "etat": "inconnu", "reprises": 0,
                            "induites": 0, "sans_lien": 0}

    comptes = origami_suivi.effectifs([inconnu], 30)

    assert comptes["dossiers_clos"] == 1
    assert comptes["livraisons_mesurees"] == 0
    assert comptes["par_etat"] == {"inconnu": 1}
    assert comptes["livraisons_par_type"] == {"fermeture": 0, "lien": 0}
    assert comptes["chemins_livres"] == 0


def test_les_effectifs_comptent_les_chemins_livres():
    """Le total de chemins livres est rendu avec les effectifs.

    La limite sur la discriminance le cite : une livraison qui touche un
    catalogue rend la stabilite peu discriminante, et le lecteur doit
    pouvoir voir le compte.
    """
    livre = Suivi(numero=100, livraison=_commit("aaaa", 0, corps="Closes #100",
                                                chemins=("docs/a.md", "docs/b.md")),
                  type_livraison="fermeture")
    livre.fenetres[30] = {"jours": 30, "etat": "stable", "reprises": 0,
                          "induites": 0, "sans_lien": 0}

    comptes = origami_suivi.effectifs([livre], 30)

    assert comptes["chemins_livres"] == 2


def test_les_limites_disent_ce_que_la_mesure_ne_demontre_pas():
    """Les limites sont ecrites : la stabilite n'est pas l'effet."""
    limites = origami_suivi.limites([])
    assert any("stabilit" in l for l in limites)
    assert any("non echu" in l for l in limites)
    assert any("temoins" in l for l in limites)
    assert any("inconnu" in l for l in limites)
    assert any("J+0" in l for l in limites)
    assert any("preexistante" in l for l in limites)
    assert any("sans lien" in l for l in limites)


def test_un_suivi_se_serialise():
    commits = [_commit("aaaa", 0, corps="Closes #100")]
    suivi = Suivi(numero=100, livraison=commits[0], type_livraison="fermeture")
    for jours in origami_suivi.FENETRES:
        suivi.fenetres[jours] = {"jours": jours, "etat": "stable", "reprises": 0,
                                 "induites": 0, "sans_lien": 0}
    donnee = suivi.en_dict()
    assert donnee["numero"] == 100
    assert donnee["livraison"]["sha"] == "aaaa"
    assert set(donnee["fenetres"]) == {"7", "30", "90"}


def _depot_jetable(tmp_path: Path, messages: list[tuple[str, str]],
                   fichier: str = "a.md") -> Path:
    """Un depot git jetable : une branche, un commit par message (un fichier).

    Seules les dates de commit sont surchargees : le PATH herite de la
    session -- le surcharger casse les postes ou ``git`` ne vit pas dans
    ``/usr/bin`` (Windows).
    """
    depot = tmp_path / "depot"
    depot.mkdir()
    subprocess.run(["git", "init", "-q", str(depot)], check=True)
    subprocess.run(["git", "-C", str(depot), "config", "user.email", "t@t.t"],
                   check=True)
    subprocess.run(["git", "-C", str(depot), "config", "user.name", "temoin"],
                   check=True)
    cible = depot / fichier
    cible.parent.mkdir(parents=True, exist_ok=True)
    cible.write_text("contenu\n", encoding="utf-8")
    subprocess.run(["git", "-C", str(depot), "add", "."], check=True)
    for corps, date in messages:
        cible.write_text(f"{corps}\n", encoding="utf-8")
        subprocess.run(["git", "-C", str(depot), "add", "."], check=True)
        env = {**os.environ, "GIT_AUTHOR_DATE": date, "GIT_COMMITTER_DATE": date}
        subprocess.run(["git", "-C", str(depot), "commit", "-q", "-m", corps],
                       check=True, env=env)
    return depot


#: La date d'une livraison de 555 jours : plus vieille que la fenetre courte
#: (30 jours) qui produisait l'artefact, dans la fenetre de 700 jours.
DATE_ANCIENNE = (datetime.now(UTC) - timedelta(days=555)).strftime(
    "%Y-%m-%dT%H:%M:%SZ")


def _date_il_y_a(jours: int) -> str:
    """La date d'un evenement de `jours` jours avant maintenant."""
    return (datetime.now(UTC) - timedelta(days=jours)).strftime(
        "%Y-%m-%dT%H:%M:%SZ")


def test_le_filtre_par_numero_retrouve_une_livraison_ancienne(tmp_path):
    """Une livraison de 555 jours reste trouvee : la lecture est filtree.

    C'est l'artefact mesure sur l'echantillon reel : avec une fenetre de 240
    jours, huit dossiers semblaient « sans livraison » alors que leur commit
    de livraison etait plus ancien. Le commit est date de 555 jours avant
    maintenant : la fenetre de lecture est 700 jours.
    """
    depot = _depot_jetable(tmp_path, [
        ("feat(x): une livraison ancienne\n\nCloses #12345", DATE_ANCIENNE),
    ])
    vieux = origami_suivi.commits_cites(depot, [12345], jours=700, ref="HEAD")
    assert vieux, "la livraison de 555 jours doit etre trouvee"
    assert origami_suivi.commits_cites(depot, [12345], jours=30, ref="HEAD") == [], (
        "une fenetre courte ignore la livraison ancienne : c'est l'artefact")


def test_les_chemins_du_commit_de_livraison_sont_lus(tmp_path):
    """Le `git show` rend les chemins effectivement livres."""
    depot = _depot_jetable(tmp_path, [
        ("feat(x): une livraison\n\nCloses #12345", DATE_ANCIENNE),
    ])
    cites = origami_suivi.commits_cites(depot, [12345], jours=700, ref="HEAD")
    assert cites
    chemins = origami_suivi.chemins_des(depot, [c.sha for c in cites])
    assert chemins[cites[0].sha] == ("a.md",)


def test_les_chemins_accentes_sont_lus_tels_quels(tmp_path):
    """Un chemin accentue est rendu tel quel, pas cite en octal par `git`.

    Sans `core.quotepath=off`, `git show --name-only` rend
    ``"docs/\\303\\251t\\303\\251.md"`` (cite et echappe) : le chemin ne
    correspond plus a celui que `git log -- <chemins>` lit, et la reprise
    sur ce chemin est manquee.
    """
    depot = _depot_jetable(tmp_path, [
        ("feat(x): une livraison\n\nCloses #12345", DATE_ANCIENNE),
    ], fichier="docs/été.md")
    cites = origami_suivi.commits_cites(depot, [12345], jours=700, ref="HEAD")
    assert cites
    chemins = origami_suivi.chemins_des(depot, [c.sha for c in cites])
    assert chemins[cites[0].sha] == ("docs/été.md",)


def test_une_reprise_sur_un_chemin_accentue_est_comptee(tmp_path):
    """Une reprise sur un chemin accentue compte : les deux lectures s'accordent.

    Le temoin eprouve la paire `chemins_des` / `commits_touchant` : si l'une
    citait le chemin et pas l'autre, l'intersection serait vide et la
    reprise disparaitrait -- la fenetre paraissait stable.
    """
    # Les deux dates au moment de l'appel : DATE_ANCIENNE est figee a la
    # collecte, avant le gel d'horloge ; seule la paire pose 15 jours
    # d'ecart doit rester coherente sous freezeclock (#36374).
    depot = _depot_jetable(tmp_path, [
        ("feat(x): une livraison\n\nCloses #12345", _date_il_y_a(555)),
        ("fix(x): une reprise\n\nSee #12345", _date_il_y_a(540)),
    ], fichier="docs/été.md")
    suivis = {s.numero: s for s
              in origami_suivi.suivre(depot, [12345], ref="HEAD")}
    livraison = suivis[12345].livraison
    assert livraison is not None
    assert livraison.chemins == ("docs/été.md",)
    assert suivis[12345].fenetres[30]["etat"] == "reprise"
    assert suivis[12345].fenetres[30]["reprises"] == 1


def test_le_module_se_lance_comme_script():
    """`python scripts/coordination/origami_suivi.py` importe `coordination`.

    Lance comme script, ``sys.path[0]`` vaut ``scripts/coordination/`` :
    rien ne rend le paquet `coordination` importable si le module ne
    l'insere pas lui-meme. Le temoin eprouve le point d'entree complet en
    sous-processus.
    """
    racine = Path(__file__).resolve().parents[2]
    proces = subprocess.run(
        [sys.executable, "scripts/coordination/origami_suivi.py", "--help"],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
        cwd=racine, timeout=120)
    assert proces.returncode == 0, proces.stderr
    assert "--depot" in proces.stdout


# ---------------------------------------------------------------------------
# Point 2 de #32606 (#35502) : la dette preexistante, et la mesure a la fusion
# ---------------------------------------------------------------------------


def test_une_reprise_couvrant_un_autre_dossier_est_preexistante():
    """Une reprise qui couvre un autre dossier est une dette **preexistante**.

    La dette est attribuee a cet autre dossier -- pas a la livraison : la
    mesure la sort du tas `sans lien` et publie le dossier qu'elle couvre.
    """
    commits = [
        _commit("aaaa", 0, corps="Closes #100", chemins=("docs/a.md",)),
        _commit("bbbb", 10, corps="fix(docs): reprise d'un autre dossier\n\nSee #200",
                chemins=("docs/a.md",)),
    ]
    fenetre = origami_suivi.etat_de_la_fenetre(100, commits[0], 30, commits,
                                               DEBUT + timedelta(days=200))
    assert fenetre["etat"] == "reprise"
    assert fenetre["reprises"] == 1
    assert fenetre["preexistantes"] == 1
    assert fenetre["induites"] == 0
    assert fenetre["sans_lien"] == 0
    assert fenetre["dossiers_preexistants"] == [200]


def test_une_reprise_qui_couvre_les_deux_dossiers_reste_induite():
    """Un commit qui couvre le dossier livre ET un autre appartient au livre."""
    commits = [
        _commit("aaaa", 0, corps="Closes #100", chemins=("docs/a.md",)),
        _commit("bbbb", 10, corps="fix(docs): reprise\n\nSee #100\nSee #200",
                chemins=("docs/a.md",)),
    ]
    fenetre = origami_suivi.etat_de_la_fenetre(100, commits[0], 30, commits,
                                               DEBUT + timedelta(days=200))
    assert fenetre["induites"] == 1
    assert fenetre["preexistantes"] == 0
    assert fenetre["dossiers_preexistants"] == []


def test_une_reprise_sans_citation_reste_sans_lien():
    """Ni le dossier livre ni un autre : l'attribution demeure inconnue."""
    commits = [
        _commit("aaaa", 0, corps="Closes #100", chemins=("docs/a.md",)),
        _commit("bbbb", 10, corps="fix(docs): reprise muette",
                chemins=("docs/a.md",)),
    ]
    fenetre = origami_suivi.etat_de_la_fenetre(100, commits[0], 30, commits,
                                               DEBUT + timedelta(days=200))
    assert fenetre["sans_lien"] == 1
    assert fenetre["preexistantes"] == 0
    assert fenetre["induites"] == 0


def test_les_effectifs_comptent_la_dette_preexistante():
    """Les effectifs rendent la ventilation des reprises, pas seulement le total."""
    suivi = Suivi(numero=100, livraison=_commit("aaaa", 0), type_livraison="fermeture")
    suivi.fenetres[30] = {"jours": 30, "etat": "reprise", "reprises": 2,
                          "induites": 0, "preexistantes": 1, "sans_lien": 1}
    compte = origami_suivi.effectifs([suivi], 30)
    assert compte["reprises_preexistantes"] == 1
    assert compte["reprises_induites"] == 0
    assert compte["reprises_sans_lien"] == 1


def test_est_un_test_suit_la_convention_du_depot():
    """Un fichier de test se reconnait a son chemin, pas a son contenu."""
    assert origami_suivi.est_un_test("scripts/tests/test_origami_suivi.py")
    assert origami_suivi.est_un_test("scripts/ci/tests/foo.py")
    assert origami_suivi.est_un_test("scripts/foo_test.py")
    assert not origami_suivi.est_un_test("scripts/coordination/origami_suivi.py")
    assert not origami_suivi.est_un_test("docs/tests.md")


def test_la_mesure_a_la_fusion_compte_les_statuts_et_les_tests(monkeypatch):
    """J+0 : statuts des chemins livres, fichiers de test, prealable."""

    def statuts(depot, sha):
        return [("A", "scripts/tests/test_a.py"), ("M", "scripts/a.py"),
                ("R", "docs/b.md"), ("D", "docs/vieux.md")]

    monkeypatch.setattr(origami_suivi, "statuts_du_commit", statuts)
    monkeypatch.setattr(origami_suivi, "commits_touchant", lambda *a, **kw: [])
    livraison = _commit("aaaa", 0, corps="Closes #100",
                        chemins=("scripts/a.py", "scripts/tests/test_a.py"))

    fusion = origami_suivi.mesure_a_la_fusion(Path("."), 100, livraison,
                                              "fermeture")

    assert fusion["jours"] == 0
    assert fusion["sha"] == "aaaa"
    assert fusion["nature"] == "fermeture"
    assert fusion["chemins_livres"] == 4
    assert fusion["ajoutes"] == 1
    assert fusion["modifies"] == 1
    assert fusion["renommes"] == 1
    assert fusion["supprimes"] == 1
    assert fusion["tests_livres"] == 1
    assert fusion["prealable"]["commits"] == 0


def _depot_livraison(tmp_path: Path) -> Path:
    """Un depot jetable : un commit d'un autre dossier, puis la livraison."""
    depot = tmp_path / "depot"
    depot.mkdir()
    for commande in (["git", "init", "-q", str(depot)],
                     ["git", "-C", str(depot), "config", "user.email", "t@t.t"],
                     ["git", "-C", str(depot), "config", "user.name", "temoin"]):
        subprocess.run(commande, check=True)

    def commit(message: str, date: str, fichiers: dict[str, str]) -> None:
        for nom, contenu in fichiers.items():
            cible = depot / nom
            cible.parent.mkdir(parents=True, exist_ok=True)
            cible.write_text(contenu, encoding="utf-8")
        subprocess.run(["git", "-C", str(depot), "add", "."], check=True)
        env = {**os.environ, "GIT_AUTHOR_DATE": date, "GIT_COMMITTER_DATE": date}
        subprocess.run(["git", "-C", str(depot), "commit", "-q", "-m", message],
                       check=True, env=env)

    commit("fix(x): travail d'un autre dossier\n\nSee #200", _date_il_y_a(5),
           {"a.md": "v1\n"})
    commit("feat(x): la livraison\n\nCloses #12345", _date_il_y_a(1),
           {"a.md": "v2\n", "tests/test_x.py": "def test_x():\n    pass\n"})
    return depot


def test_la_mesure_a_la_fusion_sur_un_depot_jetable(tmp_path):
    """J+0 mesure sur un vrai depot : statuts, tests, dette prealable.

    L'activite prealable de la livraison est de la dette preexistante :
    un commit d'un autre dossier (#200) a touche le meme chemin cinq jours
    avant. La fenetre J+30 est non echue -- la livraison date d'hier.
    """
    depot = _depot_livraison(tmp_path)

    suivis = {s.numero: s for s in origami_suivi.suivre(depot, [12345], ref="HEAD")}
    fusion = suivis[12345].fusion

    assert fusion is not None
    assert fusion["jours"] == 0
    assert fusion["nature"] == "fermeture"
    assert fusion["chemins_livres"] == 2
    assert fusion["modifies"] == 1
    assert fusion["ajoutes"] == 1
    assert fusion["tests_livres"] == 1
    assert fusion["prealable"]["commits"] == 1
    assert fusion["prealable"]["autres_dossiers"] == 1
    assert fusion["prealable"]["meme_dossier"] == 0
    assert fusion["prealable"]["dossiers"] == [200]
    assert suivis[12345].fenetres[30]["etat"] == origami_suivi.NON_ECHU


def test_statuts_du_commit_lit_un_renommage(tmp_path):
    """Un renommage est un statut `R` ; le chemin rendu est le chemin final."""
    depot = tmp_path / "depot-renomme"
    depot.mkdir()
    for commande in (["git", "init", "-q", str(depot)],
                     ["git", "-C", str(depot), "config", "user.email", "t@t.t"],
                     ["git", "-C", str(depot), "config", "user.name", "temoin"]):
        subprocess.run(commande, check=True)
    (depot / "a.md").write_text("meme contenu\n", encoding="utf-8")
    subprocess.run(["git", "-C", str(depot), "add", "."], check=True)
    subprocess.run(["git", "-C", str(depot), "commit", "-q", "-m", "init"],
                   check=True)
    subprocess.run(["git", "-C", str(depot), "mv", "a.md", "b.md"], check=True)
    subprocess.run(["git", "-C", str(depot), "commit", "-q", "-m", "renomme"],
                   check=True)
    sha = subprocess.run(["git", "-C", str(depot), "rev-parse", "HEAD"],
                         capture_output=True, text=True, encoding="utf-8",
                         errors="replace", check=True).stdout.strip()

    assert origami_suivi.statuts_du_commit(depot, sha) == [("R", "b.md")]


def test_effectifs_fusion_compte_statuts_et_prealable():
    """Les effectifs J+0 separent les prealables par attribution."""
    livre = Suivi(numero=100, livraison=_commit("aaaa", 0),
                  type_livraison="fermeture",
                  fusion={"ajoutes": 2, "modifies": 1, "supprimes": 0,
                          "renommes": 0, "tests_livres": 1,
                          "prealable": {"commits": 3, "meme_dossier": 1,
                                        "autres_dossiers": 1, "sans_lien": 1}})
    sans_test = Suivi(numero=200, livraison=_commit("bbbb", 0),
                      type_livraison="lien",
                      fusion={"ajoutes": 0, "modifies": 0, "supprimes": 0,
                              "renommes": 0, "tests_livres": 0,
                              "prealable": {"commits": 0, "meme_dossier": 0,
                                            "autres_dossiers": 0,
                                            "sans_lien": 0}})
    temoin = Suivi(numero=300, temoignage=True)

    compte = origami_suivi.effectifs_fusion([livre, sans_test, temoin])

    assert compte["livraisons_mesurees"] == 2
    assert compte["ajoutes"] == 2
    assert compte["modifies"] == 1
    assert compte["tests_livres"] == 1
    assert compte["livraisons_sans_test"] == 1
    assert compte["prealable_commits"] == 3
    assert compte["prealable_autres_dossiers"] == 1
    assert compte["prealable_sans_lien"] == 1

