"""Tests de la pose : la migration ``Project -> [TAMPON]`` (#29540, residu 2).

Ces tests vivaient a la suite de ``test_tapis_tampon.py`` ; reportes la, ils
faisaient franchir au fichier le plafond des scripts neufs (``test_script_size_
ratchet.py``) et forment un sujet a part : la commande ``migrer``, et les
ecritures du Project qu'elle efface. Aucun test ne touche le reseau : les fils
et la lecture ``gh`` sont construits en memoire.
"""
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from coordination import tapis_simple as ts
from coordination import tapis_tampon as tt

#: L'identite de ``tapis_pose`` que ``tapis_simple`` tient vraiment (la raison
#: en est dans ``test_tapis_tampon.py``).
tp = ts.tapis_pose

pytestmark = pytest.mark.usefixtures("forbid_shell_escape")

SIEGE = "myia-ai-01:CoursIA"
WORKER = "myia-po-2026:CoursIA"
MAINTENANT = "2026-12-05T00:00:00Z"


def _migration(monkeypatch, decisions: dict, ouvertes: list[int], *,
               tampons: tuple = ({}, []), poses: list | None = None,
               effacees: list | None = None, projet=("jsboige", 73)) -> dict:
    """Le reseau de `migrer` est remplace : Project, issues ouvertes, tampons, poses."""
    poses = poses if poses is not None else []
    appels = {"projet": 0, "tampons": 0}

    def lire(*_a):
        appels["projet"] += 1
        return decisions

    def lister():
        return [{"number": n, "updatedAt": "", "labels_noms": []} for n in ouvertes]

    def deja(*_a, **_k):
        appels["tampons"] += 1
        return tampons

    def poser(numero: int, ligne: str) -> dict:
        poses.append((numero, ligne))
        return {"numero": numero, "id": 100 + numero, "url": "url"}

    monkeypatch.setattr(ts, "projet_cible", lambda: projet)
    monkeypatch.setattr(ts, "lire_decisions_gh", lire)
    monkeypatch.setattr(ts, "lister_issues", lister)
    monkeypatch.setattr(ts.tapis_tampon, "decisions_gh", deja)
    monkeypatch.setattr(ts.tapis_tampon, "poser_tampon", poser)
    if effacees is not None:
        monkeypatch.setattr(tp, "_projet_et_champs", lambda *a: ("PVT_x", {
            ts.CHAMP_PROCHAIN: "F_DATE", ts.CHAMP_CADENCE: "F_CAD",
            ts.CHAMP_RESTANTS: "F_REST"}))
        monkeypatch.setattr(
            tp, "effacer_decision_gh",
            lambda base, pid, champs, numero, num, d: effacees.append((pid, num, dict(d))) or True)
    return appels


def _migrer_argv(*extra: str) -> list[str]:
    return ["migrer", "--lane", SIEGE, "--projet", "jsboige/73", *extra]


def test_migrer_seche_une_ligne_par_issue_ouverte(monkeypatch, capsys):
    poses: list = []
    _migration(monkeypatch, {7: {"prochain": "2099-12-31"},
                            8: {"prochain": ts.plus_jours(ts.maintenant_iso(), 30)[:10],
                                "cadence": 14}}, [7, 8], poses=poses)
    rc = ts.main(_migrer_argv())
    sortie = capsys.readouterr()
    assert rc == 0 and poses == []
    assert f"#7 : [TAMPON] lane {SIEGE} -- prochain: 2099-12-31 ; motif: {tt.MOTIF_MIGRATION}" \
        in sortie.out
    assert "#8 : [TAMPON] lane " in sortie.out and "cadence: 14" in sortie.out
    assert f"motif: {tt.MOTIF_MIGRATION}" in sortie.out
    assert "sechage : 2 marqueur(s) a poser" in sortie.err


def test_migrer_relit_chaque_ligne_par_le_parseur(monkeypatch, capsys):
    """R1 de la revue Hermes (#30601) : la ligne que `migrer` pose repasse par le
    parseur de lecture, pas seulement par la forme generee. Un `forme_tampon` qui
    deformerait la date serait vu avant la pose, pas au tirage suivant."""
    relues: list[str] = []
    # L'identite de module que `tapis_pose` tient vraiment est celle de
    # `tapis_simple` (cf. l'alias `tp` ci-dessus) : c'est elle qu'il faut espionner.
    vrai = ts.tapis_tampon._relire

    def espion(ligne, lane, **reste):
        relues.append(ligne)
        return vrai(ligne, lane, **reste)

    monkeypatch.setattr(ts.tapis_tampon, "_relire", espion)
    poses: list = []
    _migration(monkeypatch, {7: {"prochain": "2099-12-31"}}, [7], poses=poses)
    assert ts.main(_migrer_argv("--poser")) == 0 and len(poses) == 1
    assert relues == [poses[0][1]]
    capsys.readouterr()


def test_migrer_un_motif_donne_remplace_celui_de_la_migration(monkeypatch, capsys):
    _migration(monkeypatch, {7: {"prochain": "2099-12-31"}}, [7])
    assert ts.main(_migrer_argv("--motif", "attente d'un arbitrage")) == 0
    out = capsys.readouterr().out
    assert "motif: attente d'un arbitrage" in out and tt.MOTIF_MIGRATION not in out


def test_migrer_une_date_proche_exige_consolidation(monkeypatch, capsys):
    poses: list = []
    _migration(monkeypatch, {7: {"prochain": ts.plus_jours(ts.maintenant_iso(), 2)[:10]}},
               [7], poses=poses)
    assert ts.main(_migrer_argv("--poser")) == 2 and poses == []
    assert "moins de 7 j" in capsys.readouterr().err
    assert ts.main(_migrer_argv("--consolidation", "--poser")) == 0 and len(poses) == 1


def test_migrer_passe_une_issue_fermee(monkeypatch, capsys):
    _migration(monkeypatch, {7: {"prochain": "2099-12-31"},
                             9: {"prochain": "2099-12-31"}}, [7])
    rc = ts.main(_migrer_argv())
    sortie = capsys.readouterr()
    assert rc == 0 and "#9" not in sortie.out and "1 fermee(s)" in sortie.err


def test_migrer_passe_une_issue_dont_le_fil_porte_deja_un_tampon(monkeypatch, capsys):
    """Le marqueur fait foi sur le Project, meme retirees : un tampon migre
    laisserait la date ancienne l'emporter sur la decision d'un siege."""
    _migration(monkeypatch, {7: {"prochain": "2099-12-31"}}, [7],
               tampons=({7: {"source": "tampon", "prochain": "2026-12-30"}}, []))
    assert ts.main(_migrer_argv()) == 0
    sortie = capsys.readouterr()
    assert "#7 : le fil porte deja un tampon -- passe" in sortie.out
    assert "rien a migrer" in sortie.err
    _migration(monkeypatch, {7: {"prochain": "2099-12-31"}}, [7],
               tampons=({}, [{"numero": 7, "verdict": "retire", "lane": SIEGE,
                              "quand": MAINTENANT, "motif": "le dernier tampon retire"}]))
    assert ts.main(_migrer_argv()) == 0
    assert "le fil porte deja un tampon" in capsys.readouterr().out


def test_migrer_refuse_une_lane_worker_avant_de_lire_le_projet(monkeypatch, capsys):
    appels = _migration(monkeypatch, {7: {"prochain": "2099-12-31"}}, [7])
    assert ts.main(["migrer", "--lane", WORKER, "--projet", "jsboige/73"]) == 2
    assert appels["projet"] == 0 and appels["tampons"] == 0
    assert "non autorisee" in capsys.readouterr().err


def test_migrer_sans_lane_est_refuse(monkeypatch, capsys):
    appels = _migration(monkeypatch, {7: {"prochain": "2099-12-31"}}, [7])
    assert ts.main(["migrer", "--projet", "jsboige/73"]) == 2
    assert appels["projet"] == 0 and "aucune lane" in capsys.readouterr().err


def test_migrer_sans_project_configure(monkeypatch, capsys):
    _migration(monkeypatch, {}, [7], projet=None)
    assert ts.main(["migrer", "--lane", SIEGE]) == 1
    assert "aucun Project configure" in capsys.readouterr().err


def test_migrer_un_projet_illisible_est_dit(monkeypatch, capsys):
    _migration(monkeypatch, None, [7])
    assert ts.main(_migrer_argv()) == 1
    assert "illisible" in capsys.readouterr().err


def test_migrer_un_projet_mal_forme_est_refuse(monkeypatch, capsys):
    appels = _migration(monkeypatch, {}, [7])
    assert ts.main(["migrer", "--lane", SIEGE, "--projet", "jsboige"]) == 2
    assert appels["projet"] == 0 and "<proprietaire/numero>" in capsys.readouterr().err


def test_migrer_ne_migre_pas_les_grains_restants_seuls(monkeypatch, capsys):
    """« Grains restants » est une prevision, pas une decision du tapis."""
    appels = _migration(monkeypatch, {7: {"restants": 3}}, [7])
    assert ts.main(_migrer_argv()) == 0
    assert "rien a migrer" in capsys.readouterr().err
    assert appels["tampons"] == 0  # aucun tampon a relire : personne n'est candidat


def test_migrer_limite_aux_numeros_donnes(monkeypatch, capsys):
    _migration(monkeypatch, {7: {"prochain": "2099-12-31"},
                             8: {"prochain": "2099-12-31"}}, [7, 8])
    assert ts.main(_migrer_argv("8", "999")) == 0
    out = capsys.readouterr().out
    assert "#8 : [TAMPON]" in out and "#7 :" not in out
    assert "#999 : aucune decision dans le Project -- rien a migrer" in out


def test_migrer_vider_projet_efface_apres_la_pose(monkeypatch, capsys):
    poses: list = []
    effacees: list = []
    decision = {"prochain": "2099-12-31", "cadence": 21}
    _migration(monkeypatch, {7: decision}, [7], poses=poses, effacees=effacees)
    rc = ts.main(_migrer_argv("--poser", "--vider-projet"))
    assert rc == 0 and len(poses) == 1
    assert effacees == [("PVT_x", 7, decision)]
    assert "Project vide (Prochain tirage, Cadence)" in capsys.readouterr().out


def test_migrer_une_pose_ratee_n_efface_rien(monkeypatch, capsys):
    effacees: list = []
    _migration(monkeypatch, {7: {"prochain": "2099-12-31"}}, [7], effacees=effacees)

    def boom(_numero, _ligne):
        raise RuntimeError("corps publie different")

    monkeypatch.setattr(ts.tapis_tampon, "poser_tampon", boom)
    assert ts.main(_migrer_argv("--poser", "--vider-projet")) == 1
    assert effacees == [] and "NON pose" in capsys.readouterr().err


def test_migrer_vider_projet_sans_poser_est_refuse(monkeypatch, capsys):
    appels = _migration(monkeypatch, {7: {"prochain": "2099-12-31"}}, [7])
    assert ts.main(_migrer_argv("--vider-projet")) == 2
    assert appels["projet"] == 0 and "s'emploie avec --poser" in capsys.readouterr().err


def test_effacer_decision_gh_efface_les_champs_de_l_item(monkeypatch):
    appels: list = []

    def faux(requete: str, variables: dict) -> dict:
        appels.append((requete, dict(variables)))
        if "projectItems" in requete:
            return {"repository": {"issue": {"projectItems": {"nodes": [
                {"id": "PVTI_autre", "project": {"number": 72}},
                {"id": "PVTI_73", "project": {"number": 73}}]}}}}
        return {"clearProjectV2ItemFieldValue": {"projectV2Item": {"id": "PVTI_73"}}}

    monkeypatch.setattr(ts, "_graphql", faux)
    champs = {ts.CHAMP_PROCHAIN: "F_DATE", ts.CHAMP_CADENCE: "F_CAD",
              ts.CHAMP_RESTANTS: "F_REST"}
    assert tp.effacer_decision_gh(ts, "PVT_x", champs, 73, 7,
                                  {"prochain": "2099-12-31", "cadence": 21, "restants": 3})
    mutations = [v for q, v in appels if q.startswith("mutation")]
    assert [m["f"] for m in mutations] == ["F_DATE", "F_CAD"]
    assert all(m["i"] == "PVTI_73" and m["p"] == "PVT_x" for m in mutations)


def test_effacer_decision_gh_exige_une_reponse_de_mutation(monkeypatch):
    """R2 de la revue Hermes (#30601) : un `clearProjectV2ItemFieldValue` qui ne
    rend pas l'item vise n'a rien efface -- l'appelant doit le dire, jamais
    afficher « Project vide » sur la foi de l'envoi."""

    def faux(requete: str, variables: dict) -> dict:
        if "projectItems" in requete:
            return {"repository": {"issue": {"projectItems": {"nodes": [
                {"id": "PVTI_73", "project": {"number": 73}}]}}}}
        return {}

    monkeypatch.setattr(ts, "_graphql", faux)
    with pytest.raises(ValueError, match="n'est pas confirme efface"):
        tp.effacer_decision_gh(ts, "PVT_x", {ts.CHAMP_PROCHAIN: "F_DATE"}, 73, 7,
                               {"prochain": "2099-12-31"})


def test_effacer_decision_gh_dit_quand_l_issue_n_est_pas_du_projet(monkeypatch):
    appels: list = []

    def faux(requete: str, variables: dict) -> dict:
        appels.append(requete)
        return {"repository": {"issue": {"projectItems": {"nodes": [
            {"id": "PVTI_autre", "project": {"number": 72}}]}}}}

    monkeypatch.setattr(ts, "_graphql", faux)
    assert tp.effacer_decision_gh(ts, "PVT_x", {ts.CHAMP_PROCHAIN: "F_DATE"}, 73, 7,
                                  {"prochain": "2099-12-31"}) is False
    assert not [q for q in appels if q.startswith("mutation")]


def test_projet_et_champs_nomme_les_champs_absents(monkeypatch):
    monkeypatch.setattr(ts, "_graphql", lambda q, v: {"user": {"projectV2": {
        "id": "PVT_x", "fields": {"nodes": [{"name": ts.CHAMP_PROCHAIN, "id": "F_DATE"}]}}}})
    with pytest.raises(ValueError, match="champs absents"):
        tp._projet_et_champs(ts, "jsboige", 73)


def test_planifier_gh_ecrit_les_champs_du_projet(monkeypatch):
    """La voie du Project, apres extraction des identifiants : memes mutations."""
    vus: list = []

    def faux(requete: str, variables: dict) -> dict:
        vus.append((requete, dict(variables)))
        if "projectV2(number" in requete:
            return {"user": {"projectV2": {"id": "PVT_x", "fields": {"nodes": [
                {"name": ts.CHAMP_PROCHAIN, "id": "F_DATE"},
                {"name": ts.CHAMP_CADENCE, "id": "F_CAD"},
                {"name": ts.CHAMP_RESTANTS, "id": "F_REST"}]}}}}
        if "issue(number" in requete:
            return {"repository": {"issue": {"id": "ISSUE_7"}}}
        if "addProjectV2ItemById" in requete:
            return {"addProjectV2ItemById": {"item": {"id": "PVTI_7"}}}
        return {}

    monkeypatch.setattr(ts, "_graphql", faux)
    tp.planifier_gh(ts, "jsboige", 73, [7], "2026-12-19", False, 21, 3)
    mutations = [(q, v) for q, v in vus if q.startswith("mutation")]
    date = [(v["f"], v["v"]) for q, v in mutations if "updateProjectV2ItemFieldValue" in q
            and "Date!" in q]
    nombres = [(v["f"], v["v"]) for q, v in mutations
               if "updateProjectV2ItemFieldValue" in q and "Float!" in q]
    assert date == [("F_DATE", "2026-12-19")]
    assert nombres == [("F_CAD", 21), ("F_REST", 3)]

