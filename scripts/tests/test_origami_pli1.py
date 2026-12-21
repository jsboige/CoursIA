"""Temoins du pli 1 de l'Origami (#32605, #32606).

Le classement est **pur** : les temoins n'ont besoin d'aucun reseau. Une
faire de raisonnement qui n'est pas codee ici (`classer`) serait un
jugement, pas une mesure ; chaque regle du protocole a donc son temoin.
"""

from __future__ import annotations

import os
import sys

_COORD_DIR = os.path.join(
    os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "coordination"
)
if _COORD_DIR not in sys.path:
    sys.path.insert(0, _COORD_DIR)

import origami_pli1 as pli  # noqa: E402


def _faits(**kwargs) -> pli.Faits:
    base = {"numero": 1, "famille": "Portages", "titre": "", "etat": "closed"}
    base.update(kwargs)
    return pli.Faits(**base)


def test_une_pr_fusionnee_donne_la_classe_fusion():
    """Une PR liee ET fusionnee : la livraison est etablie."""
    faits = _faits(prs=[{"numero": 42, "fusionnee": True, "fusion_le": "2026-12-01T00:00:00Z"}])

    verdict = pli.classer(faits)

    assert verdict["classe"] == "fusion"
    assert "PR #42 fusionnee" in verdict["preuves"][0]


def test_une_pr_liee_non_fusionnee_donne_pr_liee():
    """Une PR liee, non fusionnee : l'occurrence est etablie, la livraison non."""
    faits = _faits(prs=[{"numero": 42, "fusionnee": False, "fusion_le": ""}])

    verdict = pli.classer(faits)

    assert verdict["classe"] == "PR liee"
    assert "non fusionnee" in verdict["preuves"][0]


def test_un_dossier_clos_sans_pr_avec_marqueur_donne_decision_sans_code():
    """Une decision portee par le fil, sans code : la classe le dit."""
    faits = _faits(marqueurs=["decision"])

    verdict = pli.classer(faits)

    assert verdict["classe"] == "decision sans code"


def test_un_abandon_prime_sur_tout():
    """L'abandon est une decision explicite : elle l'emporte."""
    faits = _faits(
        marqueurs=["abandon"],
        prs=[{"numero": 42, "fusionnee": True, "fusion_le": "2026-12-01T00:00:00Z"}],
    )

    verdict = pli.classer(faits)

    assert verdict["classe"] == "abandon"


def test_un_doublon_prime_sur_tout():
    """Le doublon est, comme l'abandon, une decision explicite du fil."""
    faits = _faits(marqueurs=["doublon"])

    verdict = pli.classer(faits)

    assert verdict["classe"] == "doublon"


def test_un_marqueur_niege_n_atteste_d_rien():
    """« aucun doublon de section » n'est PAS un doublon.

    Mesure sur le pilote #13934 : son fil dit « aucun doublon de section »,
    et le mot seul suffisait a classer le dossier en doublon -- a l'envers
    de la verite. La negation annule le marqueur.
    """
    corps = ("**Tranche 5 CLOSE -- union saine.** Verification : aucun doublon "
             "de section, les deux contributions coexistent.")

    marqueurs = pli._marqueurs_du_corps(corps)

    assert "doublon" not in marqueurs


def test_un_marqueur_non_niege_est_retenu():
    """La negation annule le marqueur ; son absence le retient."""
    assert "doublon" in pli._marqueurs_du_corps("Ce dossier est un doublon de #12.")
    assert "abandon" in pli._marqueurs_du_corps("Dossier abandonne par la lane.")
    # « pas de doublon » annule le doublon, mais pas l'abandon qui suit.
    marqueurs = pli._marqueurs_du_corps("pas de doublon ici, c'est un abandon")
    assert "doublon" not in marqueurs
    assert "abandon" in marqueurs


def test_le_marqueur_niege_est_ignore_dans_le_classement():
    """Un dossier dont le fil nie le doublon n'est pas classe doublon."""
    faits = _faits(marqueurs=pli._marqueurs_du_corps(
        "Verification : aucun doublon de section, tout est coherent."))

    verdict = pli.classer(faits)

    assert verdict["classe"] != "doublon"


def test_un_dossier_ouvert_donne_occurrence():
    """Un dossier ouvert a la capture est une occurrence, rien de plus."""
    faits = _faits(etat="open")

    verdict = pli.classer(faits)

    assert verdict["classe"] == "occurrence"


def test_un_defaut_d_appariement_ne_vaut_pas_absence_de_livraison():
    """Regle 1 du protocole : ce qui n'est pas appaire n'est pas 'non livre'.

    Le dossier passe en `inconnu` avec sa raison -- il n'est jamais range
    dans une classe de livraison negative, qui n'existe pas.
    """
    faits = _faits(prs=[], etat="closed", cloture="inconnu",
                   defaut_appariement="PR #42 lue sans reponse")

    verdict = pli.classer(faits)

    assert verdict["classe"] == "inconnu"
    assert "PR #42 lue sans reponse" in verdict["incertitude"][0]


def test_une_observation_sans_changement_coute_zero_analyse():
    """Regle 2 : `inconnu` porte la raison, il ne redemande rien."""
    faits = _faits(prs=[], etat="closed", cloture="inconnu")

    verdict = pli.classer(faits)

    assert verdict["classe"] == "inconnu"
    assert verdict["preuves"] == []
    assert verdict["incertitude"]


def test_la_famille_du_titre_suit_l_ordre_des_motifs():
    """Les cinq motifs du parent, dans l'ordre : la premiere regle gagne."""
    assert pli.famille_du_titre("Portage Rust du jumeau C#") == "Portages"
    assert pli.famille_du_titre("Le workflow CI de la lane") == "Gouvernance"
    assert pli.famille_du_titre("Preuve Lean du theoreme") == "Recherche"
    # Un titre qui porte deux motifs : c'est le PREMIER qui gagne.
    assert pli.famille_du_titre("Portage Rust : le script de lean") == "Portages"
    assert pli.famille_du_titre("Un titre hors de toute famille") is None


def test_un_ecart_de_famille_est_publie():
    """La strate lexicale est provisoire : l'ecart est publie."""
    faits = _faits(famille="Portages", titre="Preuve Lean d'un theoreme")

    ecart = pli.ecart_famille(faits)

    assert ecart["strate"] == "Portages"
    assert ecart["deduite"] == "Recherche"
    assert ecart["ecart"] is True


def test_les_effectifs_rendent_les_denominateurs():
    """Chaque dossier compte dans une classe ; le total reste le total."""
    resultats = [
        {"numero": 1, "famille": "Portages", "classe": "fusion",
         "ecart_famille": {"ecart": False}},
        {"numero": 2, "famille": "Portages", "classe": "fusion",
         "ecart_famille": {"ecart": True}},
        {"numero": 3, "famille": "Recherche", "classe": "inconnu",
         "ecart_famille": {"ecart": False}},
    ]

    compte = pli.effectifs(resultats)

    assert compte["total"] == 3
    assert compte["par_classe"] == {"fusion": 2, "inconnu": 1}
    assert compte["par_famille"]["Portages"]["fusion"] == 2
    assert compte["erreurs_de_classement"] == 1


def test_echantillon_fige_et_pilotes():
    """L'echantillon fige : 62 dossiers (50 clos, 12 ouverts), 5 pilotes."""
    assert len(pli.dossiers()) == 62
    assert len(pli.dossiers(pilotes=True)) == 5
    pilotes = pli.dossiers(pilotes=True)
    assert len({famille for _, famille in pilotes}) == 5
    assert pli.EMPREINTE_CAPTURE == (
        "661fddd4e31265057f0909bc430b5c02d977bc1e539ff70ff29eb05b95b5a958"
    )


def test_auditer_accepte_une_collecte_injectee():
    """L'audit se rejoue sur des faits deja collectes (aucun reseau)."""

    def collecte(numero: int, famille: str) -> pli.Faits:
        return _faits(numero=numero, famille=famille,
                      prs=[{"numero": 7, "fusionnee": True, "fusion_le": "x"}])

    rapport = pli.auditer([(1, "Portages"), (2, "Recherche")], collecter=collecte)

    assert rapport["effectifs"]["total"] == 2
    assert rapport["effectifs"]["par_classe"] == {"fusion": 2}
    assert rapport["echantillon"]["empreinte_capture"] == pli.EMPREINTE_CAPTURE


def test_le_cache_ecrit_la_chaine_de_preuves(tmp_path):
    """Le cache porte les faits observes : la chaine de preuves."""
    cache = tmp_path / "preuves.json"

    def collecte(numero: int, famille: str) -> pli.Faits:
        return _faits(numero=numero, famille=famille, titre=f"dossier {numero}",
                      prs=[{"numero": 7, "fusionnee": True, "fusion_le": "x"}])

    pli.auditer([(1, "Portages")], collecter=collecte, cache=cache)

    assert cache.exists()
    brut = __import__("json").loads(cache.read_text(encoding="utf-8"))
    assert brut["empreinte_capture"] == pli.EMPREINTE_CAPTURE
    assert brut["faits"]["1"]["prs"][0]["numero"] == 7


def test_le_rejou_sans_reseau_donne_le_meme_verdict(tmp_path):
    """Le rejou ne touche pas le reseau : il rend le meme verdict.

    C'est la « chaine de preuves rejouable » du parent : une fois les
    faits collectes, l'audit se refait hors ligne. La collecte est ici
    une bombe : si le rejou la touche, le test tombe.
    """
    cache = tmp_path / "preuves.json"

    def collecte(numero: int, famille: str) -> pli.Faits:
        return _faits(numero=numero, famille=famille, titre=f"dossier {numero}",
                      prs=[{"numero": 7, "fusionnee": True, "fusion_le": "x"}])

    premier = pli.auditer([(1, "Portages"), (2, "Recherche")],
                          collecter=collecte, cache=cache)

    def collecte_bombe(numero: int, famille: str) -> pli.Faits:
        raise AssertionError("le rejou ne doit pas toucher le reseau")

    second = pli.auditer([(1, "Portages"), (2, "Recherche")],
                         collecter=collecte_bombe, cache=cache, depuis_cache=True)

    assert second["dossiers"] == premier["dossiers"]
    assert second["effectifs"] == premier["effectifs"]


def test_un_dossier_absent_du_cache_est_une_erreur(tmp_path):
    """Un dossier absent du cache n'est pas un dossier vide : c'est une erreur."""
    cache = tmp_path / "preuves.json"
    cache.write_text("{\"faits\": {}}", encoding="utf-8")

    try:
        pli.auditer([(1, "Portages")], cache=cache, depuis_cache=True)
    except KeyError as exc:
        assert "absent du cache" in str(exc)
    else:
        raise AssertionError("un dossier absent du cache doit lever")


def test_les_limites_sont_rendues_avec_les_effectifs():
    """Les limites sont ecrites : la classe `fusion` ne dit pas le fond."""
    resultats = [
        {"numero": 1, "famille": "Portages", "classe": "fusion",
         "ecart_famille": {"ecart": False}, "incertitude": []},
    ]

    rendues = pli.limites(resultats)

    assert any("bon objet de cette PR" in limite for limite in rendues)
    assert any("taux de reussite" in limite for limite in rendues)


# --------------------------------------------------------------------------
# Tranche 4 : renommages, remplacements et les trois cas limites.
# --------------------------------------------------------------------------

def _api_fictive(monkeypatch, issues, chronologies=None, fils=None, pulls=None):
    """Une API GitHub fictive : le collecteur est mesure sans reseau.

    Le collecteur est ici mesure comme le serait un dossier reel -- issue,
    fil, chronologie, PR -- mais la reponse est ecrite a la main : le
    temoin ne depend d'aucun etat du depot.
    """
    chronologies = chronologies or {}
    fils = fils or {}
    pulls = pulls or {}

    def _gh(*args):
        route = args[0]
        for numero, issue in issues.items():
            if route == f"repos/{pli.REPO}/issues/{numero}":
                return [issue]
            if route == f"repos/{pli.REPO}/issues/{numero}/comments?per_page=100":
                return fils.get(numero, [])
            if route == f"repos/{pli.REPO}/issues/{numero}/timeline?per_page=100":
                return chronologies.get(numero, [])
        for numero, detail in pulls.items():
            if route == f"repos/{pli.REPO}/pulls/{numero}":
                return [detail]
        raise AssertionError(f"route inattendue : {route}")

    monkeypatch.setattr(pli, "_gh", _gh)


def test_un_dossier_remplace_par_un_dossier_livre_est_suivi():
    """Le dossier continue ailleurs : la livraison est etablie, pas perdue.

    Un dossier remplace par un autre dont une PR est fusionnee n'est pas un
    abandon : le travail a continue, et le remplacement le prouve.
    """
    faits = _faits(
        marqueurs=["abandon"],
        remplace_par=[201],
        remplacements=[{"numero": 201, "prs": [{"numero": 77, "fusionnee": True}]}],
    )

    verdict = pli.classer(faits)

    assert verdict["classe"] == "decision sans code"
    assert any("#201" in preuve for preuve in verdict["preuves"])
    assert any("PR #77" in preuve for preuve in verdict["preuves"])
    assert any("ne concordent pas" in motif for motif in verdict["incertitude"])


def test_un_remplacement_sans_livraison_porte_l_incertitude():
    """Un remplacant qui ne livre rien : l'absence reste une incertitude."""
    faits = _faits(remplace_par=[201],
                   remplacements=[{"numero": 201, "prs": []}])

    verdict = pli.classer(faits)

    assert verdict["classe"] != "fusion"
    assert any("sans livraison etablie" in motif for motif in verdict["incertitude"])


def test_une_pr_sans_commentaire_qui_cloture_le_dossier_est_cloturante(monkeypatch):
    """Cas limite 1 : une PR arrive sans commentaire et cloture le dossier.

    Son corps ne porte aucun lien canonique : seule la chronologie dit
    qu'elle a ferme l'issue. Elle est donc **cloturante**, pas une cloture
    administrative.
    """
    _api_fictive(
        monkeypatch,
        issues={100: {"title": "Dossier livre", "state": "closed", "body": ""}},
        chronologies={100: [
            {"event": "cross-referenced",
             "source": {"issue": {"number": 55, "pull_request": {"url": "u"}}}},
            {"event": "closed",
             "source": {"issue": {"number": 55, "pull_request": {"url": "u"}}}},
        ]},
        fils={100: []},
        pulls={55: {"title": "fix(coordination): une correction", "body": "",
                    "merged_at": "2026-12-01T00:00:00Z"}},
    )

    faits = pli.collecter(100, "Gouvernance")

    assert faits.cloture == "pr"
    assert faits.prs[0]["ferme"] is True
    verdict = pli.classer(faits)
    assert verdict["classe"] == "fusion"
    assert "cloturante" in verdict["preuves"][0]


def test_une_echeance_depassee_dossier_ouvert_porte_l_incertitude():
    """Cas limite 2 : l'echeance est un fait, pas une excuse."""
    faits = _faits(etat="open", echeance="2026-01-10")

    verdict = pli.classer(faits, maintenant="2026-01-20")

    assert verdict["classe"] == "occurrence"
    assert any("echeance annoncee (2026-01-10) depassee" in motif
               for motif in verdict["incertitude"])


def test_une_source_incomplete_ne_vaut_pas_absence_de_livraison(monkeypatch):
    """Cas limite 3 : une lecture qui echoue ne prouve aucune absence."""
    def _gh_casse(*args):
        if "timeline" in args[0]:
            raise RuntimeError("chronologie illisible")
        if "comments" in args[0]:
            raise RuntimeError("fil illisible")
        return [{"title": "Dossier dont on ne sait rien", "state": "closed",
                 "body": ""}]

    monkeypatch.setattr(pli, "_gh", _gh_casse)

    faits = pli.collecter(300, "Recherche")

    assert set(faits.sources_incompletes) == {"fil", "chronologie"}
    verdict = pli.classer(faits)
    assert verdict["classe"] == "inconnu"
    assert any("source incomplete" in motif for motif in verdict["incertitude"])


def test_le_collecteur_suit_les_renommages_et_les_remplacements(monkeypatch):
    """Le renommage et le remplacement sont lus, pas devines."""
    _api_fictive(
        monkeypatch,
        issues={
            200: {"title": "Consolidation des series", "state": "closed",
                  "body": "Ce dossier est remplace par #201."},
            201: {"title": "Suite du dossier", "state": "closed", "body": ""},
        },
        chronologies={
            200: [{"event": "renamed",
                   "rename": {"from": "Recherche d'un portage Rust",
                              "to": "Consolidation des series"}}],
            201: [{"event": "cross-referenced",
                   "source": {"issue": {"number": 77, "pull_request": {"url": "u"}}}},
                  {"event": "closed",
                   "source": {"issue": {"number": 77, "pull_request": {"url": "u"}}}},
                  ],
        },
        fils={200: [{"body": "Dossier repris dans #202."}], 201: []},
        pulls={77: {"title": "fix(coordination): la suite", "body": "Closes #201",
                    "merged_at": "2026-12-02T00:00:00Z"}},
    )

    faits = pli.collecter(200, "Consolidation")

    assert faits.titres == ["Recherche d'un portage Rust"]
    assert 201 in faits.remplace_par
    assert 202 in faits.remplace_par
    assert faits.remplacements[0]["numero"] == 201
    assert faits.remplacements[0]["prs"][0]["numero"] == 77
    verdict = pli.classer(faits)
    assert verdict["classe"] == "decision sans code"


def test_un_renommage_ne_cree_pas_d_ecart_de_famille():
    """Un dossier renomme est compare par son titre d'origine.

    Mesure sur le pilote #13934 (seconde lecture independante) : renomme
    le 2026-09-05, son titre d'origine relevait de la meme famille que la
    strate figee. Le titre courant n'a pas a etre le juge.
    """
    faits = _faits(famille="Consolidation",
                   titre="Enrichissement AI-Engine-WordPress : un carnet restant",
                   titres=["19/20 notebooks sous la norme 1200 c/cell"])

    ecart = pli.ecart_famille(faits)

    assert ecart["renomme"] is True
    assert ecart["ecart"] is False


def test_le_mot_drop_de_rust_n_est_pas_un_abandon():
    """« le Drop de FFIGCHandle » n'est pas un abandon.

    Mesure : le corps de #14004 (portage C# -> Rust) parle du destructeur
    `Drop` de Rust ; lu sans distinction de casse, le mot valait un
    marqueur d'abandon et le dossier passe de `fusion` a `abandon` sur ce
    seul mot.
    """
    corps = ("FFIGCHandle cote Rust comme echo du Drop : le lifetime est "
             "geree par le destructeur.")

    marqueurs = pli._marqueurs_du_corps(corps)

    assert "abandon" not in marqueurs
    assert "abandon" in pli._marqueurs_du_corps("dossier drop par la lane")
    assert "abandon" in pli._marqueurs_du_corps("grain dropped by the lane")


def test_les_ecarts_de_famille_sont_comptes_sous_leur_vrai_nom():
    """Le nom du champ ne doit pas faire croire qu'il compte autre chose."""
    resultats = [
        {"numero": 1, "famille": "Portages", "classe": "fusion",
         "ecart_famille": {"ecart": True}},
    ]

    compte = pli.effectifs(resultats)

    assert compte["ecarts_famille"] == 1
    assert compte["erreurs_de_classement"] == 1
