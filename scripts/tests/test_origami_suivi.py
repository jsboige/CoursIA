"""Les temoins du suivi J+7/30/90 du pli 1 de l'Origami.

Les temoins du **coeur pur** sont sans reseau et sans `git` : les commits
sont fabriques, la fenetre est une date fixe, le resultat se lit. Un
temoin de plus utilise un **depot git jetable** (cree dans `tmp_path`) pour
verifier que la lecture filtree par numero retrouve une livraison **plus
vieille que la fenetre courte** -- l'artefact mesure sur l'echantillon
reel, ou huit dossiers semblaient sans livraison alors que leur commit de
livraison datait de plus de 240 jours.

Le contrat que ces temoins verrouillent :
- un dossier **sans livraison** est « sans objet », jamais un echec ;
- une fenetre **non echue** est notee telle, jamais presumee ;
- une reprise qui couvre le dossier est **induite**, une reprise qui ne le
  couvre pas est **sans lien attribuable** ;
- les **temoins ouverts** ne sont jamais comptes comme des reprises.
"""
from __future__ import annotations

import subprocess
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


def test_un_dossier_sans_citation_est_sans_objet():
    """Aucun commit ne couvre le dossier : il n'y a rien a suivre."""
    commits = [_commit("aaaa", 0, corps="Closes #100")]
    table, _ = _citations(commits)
    livraison, nature = origami_suivi.livraison_du_dossier(commits, 999, table)
    assert livraison is None and nature == ""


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
    _, couvertures = _citations(commits)
    maintenant = DEBUT + timedelta(days=10)
    etats = {j: origami_suivi.etat_de_la_fenetre(100, commits[0], j, commits,
                                                 maintenant, couvertures)["etat"]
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
    _, couvertures = _citations(commits)
    fenetre = origami_suivi.etat_de_la_fenetre(100, commits[0], 30, commits,
                                               DEBUT + timedelta(days=200),
                                               couvertures)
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
    _, couvertures = _citations(commits)
    fenetre = origami_suivi.etat_de_la_fenetre(100, commits[0], 30, commits,
                                               DEBUT + timedelta(days=200),
                                               couvertures)
    assert fenetre["etat"] == "reprise"
    assert fenetre["induites"] == 1


def test_une_reprise_sans_lien_reste_sans_lien_attribuable():
    """Une reprise qui ne cite pas le dossier : l'attribution reste inconnue."""
    commits = [
        _commit("aaaa", 0, corps="Closes #100"),
        _commit("bbbb", 10, corps="fix(docs): reprise sans lien",
                chemins=("docs/a.md",)),
    ]
    _, couvertures = _citations(commits)
    fenetre = origami_suivi.etat_de_la_fenetre(100, commits[0], 30, commits,
                                               DEBUT + timedelta(days=200),
                                               couvertures)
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
    _, couvertures = _citations(commits)
    maintenant = DEBUT + timedelta(days=200)
    etats = {j: origami_suivi.etat_de_la_fenetre(100, commits[0], j, commits,
                                                 maintenant, couvertures)["etat"]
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
    _, couvertures = _citations(commits)
    fenetre = origami_suivi.etat_de_la_fenetre(100, commits[0], 30, commits,
                                               DEBUT + timedelta(days=200),
                                               couvertures)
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
    assert comptes["dossiers_livres"] == 1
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


def test_les_limites_disent_ce_que_la_mesure_ne_demontre_pas():
    """La limite principale est ecrite : la stabilite n'est pas l'effet."""
    limites = origami_suivi.limites([])
    assert any("stabilit" in l for l in limites)
    assert any("non echu" in l for l in limites)
    assert any("temoins" in l for l in limites)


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


def _depot_jetable(tmp_path: Path, messages: list[tuple[str, str]]) -> Path:
    """Un depot git jetable : une branche, un commit par message."""
    depot = tmp_path / "depot"
    depot.mkdir()
    subprocess.run(["git", "init", "-q", str(depot)], check=True)
    subprocess.run(["git", "-C", str(depot), "config", "user.email", "t@t.t"],
                   check=True)
    subprocess.run(["git", "-C", str(depot), "config", "user.name", "temoin"],
                   check=True)
    (depot / "a.md").write_text("contenu\n", encoding="utf-8")
    subprocess.run(["git", "-C", str(depot), "add", "a.md"], check=True)
    for corps, date in messages:
        (depot / "a.md").write_text(f"{corps}\n", encoding="utf-8")
        subprocess.run(["git", "-C", str(depot), "add", "a.md"], check=True)
        env = {"GIT_AUTHOR_DATE": date, "GIT_COMMITTER_DATE": date,
               "PATH": "/usr/bin:/bin:/mingw64/bin"}
        subprocess.run(["git", "-C", str(depot), "commit", "-q", "-m", corps],
                       check=True, env={**dict(__import__("os").environ), **env})
    return depot


def test_le_filtre_par_numero_retrouve_une_livraison_ancienne(tmp_path):
    """Une livraison de 555 jours reste trouvee : la lecture est filtree.

    C'est l'artefact mesure sur l'echantillon reel : avec une fenetre de 240
    jours, huit dossiers semblaient « sans livraison » alors que leur commit
    de livraison etait plus ancien.
    """
    depot = _depot_jetable(tmp_path, [
        ("feat(x): une livraison ancienne\n\nCloses #12345", "2025-06-15T10:00:00Z"),
    ])
    vieux = origami_suivi.commits_cites(depot, [12345], jours=700, ref="HEAD")
    assert vieux, "la livraison de 555 jours doit etre trouvee"
    assert origami_suivi.commits_cites(depot, [12345], jours=30, ref="HEAD") == [], (
        "une fenetre courte ignore la livraison ancienne : c'est l'artefact")


def test_les_chemins_du_commit_de_livraison_sont_lus(tmp_path):
    """Le `git show` rend les chemins effectivement livres."""
    depot = _depot_jetable(tmp_path, [
        ("feat(x): une livraison\n\nCloses #12345", "2025-06-15T10:00:00Z"),
    ])
    cites = origami_suivi.commits_cites(depot, [12345], jours=700, ref="HEAD")
    assert cites
    chemins = origami_suivi.chemins_des(depot, [c.sha for c in cites])
    assert chemins[cites[0].sha] == ("a.md",)
