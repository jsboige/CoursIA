"""Témoin de l'organe de mesure du pilote nb-coder (#29237).

Le témoin **ne touche pas le réseau** : toutes les réponses de l'API sont
**enregistrées** dans ce fichier (formes relevées sur l'API GitHub : recherche
d'issues, détail d'une PR, fichiers d'une PR, revues d'une PR). Le test
rejoue ces réponses, ce qui rend la mesure **déterministe** : deux exécutions
sur la même fenêtre close rendent deux sorties identiques, et c'est vérifié ici.

Trois choses sont prouvées :

1. les six colonnes sont rendues, et leurs comptes sont exacts ;
2. toute valeur « tokens » ou « refus » **non mesurée** porte la mention
   « non mesuré » et son motif — jamais un zéro, jamais une estimation ;
3. l'organe n'écrit **rien** sur GitHub : son code ne contient ni méthode
   d'écriture HTTP, ni corps de requête ;
4. une console qui ne sait pas encoder la sortie (cp1252 sous Windows) ne fait
   pas perdre la mesure : les fichiers s'écrivent avant l'affichage, et la
   commande rend 0.
"""
import ast
import json
import sys
import urllib.parse
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ci"))

import measure_nb_coder_pilot as organ

pytestmark = pytest.mark.usefixtures("forbid_shell_escape")

REPO = "jsboige/CoursIA"
LANE = "myia-ai-01:nb-coder"
SINCE = "2026-11-14"
JUSQU_A = "2026-11-29"
CHEMIN_ORGAN = Path(__file__).resolve().parents[1] / "ci" / "measure_nb_coder_pilot.py"

# La requête est écrite **en dur** ici : si l'organe change la forme de sa
# recherche, la clé de la réponse enregistrée ne correspond plus et le témoin
# échoue — la clé n'est pas recalculée par l'organe.
REQUETE = f'repo:{REPO} is:pr "{LANE}" created:>={SINCE} created:<={JUSQU_A}'
CLE_RECHERCHE = "/search/issues?q=" + urllib.parse.quote(REQUETE) + "&per_page=100&page=1"

CORPS_101 = (
    "Grain: DEEP/notebook-python — lane myia-ai-01:nb-coder — prev: MED/test #28303\n\n"
    "model_used: `qwen3-35b`\n"
)
CORPS_102 = (
    "Grain: MED/notebook-python — lane myia-ai-01:nb-coder — prev: LIGHT/docs #28001\n\n"
    "model_used: `glm-5.3`\n"
)
CORPS_103 = "Grain: LIGHT/guard — lane myia-ai-01:nb-coder — prev: MED/test #28303\n"
CORPS_104 = "Grain: LIGHT/readme — lane myia-ai-01:nb-coder — prev: LIGHT/docs #28001\n"
CORPS_105 = "Grain: LIGHT/tooling — lane myia-ai-01:nb-coder — prev: MED/test #28303\n"


def _pr(numero, etat, corps, creee, fermee=None, fusionnee=None, sha=None):
    return {
        "number": numero,
        "title": f"PR {numero}",
        "body": corps,
        "state": etat,
        "created_at": creee,
        "closed_at": fermee,
        "merged_at": fusionnee,
        "merge_commit_sha": sha,
        "user": {"login": "myia-po-2028"},
    }


def _carnets(*noms):
    return [{"filename": f"MyIA.AI.Notebooks/Serie/{nom}.ipynb", "status": "modified"}
            for nom in noms]


# Réponses enregistrées (relevées sur l'API GitHub).
REPONSES = {
    CLE_RECHERCHE: {
        "total_count": 5,
        "items": [
            _pr(101, "closed", CORPS_101, "2026-11-20T10:00:00Z", "2026-11-21T12:00:00Z", "2026-11-21T12:00:00Z", "sha101"),
            _pr(102, "closed", CORPS_102, "2026-11-22T08:00:00Z", "2026-11-22T20:00:00Z", "2026-11-22T20:00:00Z", "sha102"),
            _pr(103, "closed", CORPS_103, "2026-11-23T09:00:00Z", "2026-11-24T09:00:00Z", None, None),
            _pr(104, "open", CORPS_104, "2026-11-25T11:00:00Z", None, None, None),
            _pr(105, "closed", CORPS_105, "2026-11-26T11:00:00Z", "2026-11-27T11:00:00Z", "2026-11-27T11:00:00Z", "sha105"),
        ],
    },
    f"/repos/{REPO}/pulls/101": _pr(101, "closed", CORPS_101, "2026-11-20T10:00:00Z", "2026-11-21T12:00:00Z", "2026-11-21T12:00:00Z", "sha101"),
    f"/repos/{REPO}/pulls/102": _pr(102, "closed", CORPS_102, "2026-11-22T08:00:00Z", "2026-11-22T20:00:00Z", "2026-11-22T20:00:00Z", "sha102"),
    f"/repos/{REPO}/pulls/103": _pr(103, "closed", CORPS_103, "2026-11-23T09:00:00Z", "2026-11-24T09:00:00Z", None, None),
    f"/repos/{REPO}/pulls/104": _pr(104, "open", CORPS_104, "2026-11-25T11:00:00Z", None, None, None),
    f"/repos/{REPO}/pulls/105": _pr(105, "closed", CORPS_105, "2026-11-26T11:00:00Z", "2026-11-27T11:00:00Z", "2026-11-27T11:00:00Z", "sha105"),
    f"/repos/{REPO}/pulls/101/files?per_page=100": _carnets("SL-01"),
    f"/repos/{REPO}/pulls/102/files?per_page=100": _carnets("SL-02"),
    f"/repos/{REPO}/pulls/103/files?per_page=100": _carnets("SL-03"),
    f"/repos/{REPO}/pulls/104/files?per_page=100": _carnets("SL-04"),
    f"/repos/{REPO}/pulls/105/files?per_page=100": [{"filename": "scripts/ci/measure_x.py", "status": "modified"}],
    f"/repos/{REPO}/pulls/101/reviews?per_page=100": [
        {"user": {"login": "myia-ai-01"}, "state": "APPROVED", "body": "ok", "submitted_at": "2026-11-21T11:00:00Z"},
    ],
    f"/repos/{REPO}/pulls/102/reviews?per_page=100": [
        {"user": {"login": "myia-ai-01"}, "state": "CHANGES_REQUESTED",
         "body": "la cellule 4 ne compile pas en execution", "submitted_at": "2026-11-22T12:00:00Z"},
        {"user": {"login": "myia-ai-01"}, "state": "CHANGES_REQUESTED",
         "body": "la prose du markdown est a reprendre", "submitted_at": "2026-11-22T15:00:00Z"},
    ],
    f"/repos/{REPO}/pulls/103/reviews?per_page=100": [],
    f"/repos/{REPO}/pulls/104/reviews?per_page=100": [],
    f"/repos/{REPO}/pulls/105/reviews?per_page=100": [],
}


def _mesurer(traces=None):
    source = organ.SourceFixtures(REPONSES)
    index, provenance = organ.lire_traces(traces)
    rapport = organ.mesurer(source, REPO, (LANE,), SINCE, JUSQU_A, 100,
                             index, provenance, {})
    return rapport


def test_les_six_colonnes_sont_rendues():
    rapport = _mesurer()
    colonnes = rapport["colonnes"]
    for cle in ("1_prs", "2_demandes", "3_causes", "4_durees",
                "5_tokens_par_modele", "6_refus_du_gate"):
        assert cle in colonnes, f"colonne absente : {cle}"
        assert colonnes[cle]["provenance"], f"colonne sans provenance : {cle}"


def test_la_population_est_les_prs_de_carnet():
    rapport = _mesurer()
    numeros = [pr["numero"] for pr in rapport["prs"]]
    assert numeros == [101, 102, 103, 104]
    # PR 105 ne touche aucun carnet : elle sort de la population et le dit.
    assert rapport["hors_carnet"] == 1


def test_la_colonne_1_compte_ouvertes_fermees_et_mergees():
    c1 = _mesurer()["colonnes"]["1_prs"]
    assert c1["ouvertes"] == 1
    assert c1["fermees_sans_merge"] == 1
    assert c1["mergees"] == 2
    assert c1["total"] == 4


def test_la_colonne_2_separe_les_mergees_sans_et_avec_demande():
    c2 = _mesurer()["colonnes"]["2_demandes"]
    assert c2["mergees_sans_demande"] == 1
    assert c2["mergees_avec_demande"] == 1
    assert c2["mergees_examines"] == 2
    assert c2["revues_incompletes"] == []


def test_la_colonne_3_classe_les_causes_dans_une_liste_fermee():
    c3 = _mesurer()["colonnes"]["3_causes"]
    assert set(c3["comptes"]) == set(organ.CAUSES)
    assert c3["comptes"]["compile"] == 1
    assert c3["comptes"]["prose"] == 1
    assert c3["demandes"] == 2
    # Une cause qui ne classe pas tombe dans « autre », jamais dans une cause inventée.
    assert c3["comptes"]["autre"] == 0


def test_une_cause_non_classable_tombe_dans_autre():
    cause, motif = organ.classer_cause("merci pour le travail")
    assert cause == "autre"
    assert motif == ""


def test_la_colonne_4_mesure_la_duree_ouverture_merge():
    c4 = _mesurer()["colonnes"]["4_durees"]
    assert c4["ouverture_merge_h"]["n"] == 2
    assert c4["ouverture_merge_h"]["moyenne"] == 19.0
    assert c4["ouverture_merge_h"]["min"] == 12.0
    assert c4["ouverture_merge_h"]["max"] == 26.0
    # Aucun `metadata.papermill.duration` lu : la cellule porte « non mesuré ».
    assert c4["papermill_duration_s"]["n"] == 0
    assert c4["papermill_duration_s"]["moyenne"] is None


def test_la_duree_papermill_est_lue_dans_le_carnet():
    carnet = {"metadata": {"papermill": {"duration": 12.34}}}
    assert organ.duree_papermill(carnet) == 12.34
    assert organ.duree_papermill({"metadata": {}}) is None
    assert organ.duree_papermill({"metadata": {"papermill": {"duration": "beaucoup"}}}) is None


def test_la_colonne_5_lit_model_used_et_ne_devine_rien():
    c5 = _mesurer()["colonnes"]["5_tokens_par_modele"]
    modeles = c5["modeles"]
    assert set(modeles) == {"qwen3-35b", "glm-5.3"}
    assert modeles["qwen3-35b"]["prs"] == 1
    # Aucune trace fournie : les tokens ne sont pas mesurés, et le disent.
    assert modeles["qwen3-35b"]["tokens"] is None
    assert "non mesuré" in modeles["qwen3-35b"]["tokens_source"]


def test_la_colonne_6_ne_valorise_rien_sans_trace():
    c6 = _mesurer()["colonnes"]["6_refus_du_gate"]
    assert c6["prs_avec_refus"] == 0
    assert c6["mesures"] == 0


def test_les_tokens_ne_viennent_que_d_une_trace_fournie():
    traces = Path(__file__).parent / "_fixtures_traces_nb_coder.jsonl"
    traces.write_text(
        json.dumps({"model_used": "qwen3-35b", "usage": {"prompt_tokens": 700, "completion_tokens": 500},
                    "verdict": "reject", "issue": 101}) + "\n",
        encoding="utf-8",
    )
    try:
        rapport = _mesurer(str(traces))
        modeles = rapport["colonnes"]["5_tokens_par_modele"]["modeles"]
        assert modeles["qwen3-35b"]["tokens"] == 1200
        assert modeles["qwen3-35b"]["tokens_source"] == str(traces)
        assert modeles["qwen3-35b"]["refus"] is True
        assert modeles["qwen3-35b"]["refus_mesure"] == 1
        assert rapport["colonnes"]["6_refus_du_gate"]["prs_avec_refus"] == 1
        assert modeles["glm-5.3"]["tokens"] is None
        assert "non mesuré" in modeles["glm-5.3"]["tokens_source"]
        refus = rapport["colonnes"]["6_refus_du_gate"]
        assert refus["mesures"] == 1
    finally:
        traces.unlink()


def test_toute_cellule_non_mesuree_porte_la_mention_non_mesure():
    rapport = _mesurer()
    markdown = organ.formater(rapport)
    for pr in rapport["prs"]:
        if pr["tokens"] is None:
            assert "non mesuré" in pr["tokens_source"]
        if pr["refus"] is None:
            assert "non mesuré" in pr["refus_source"]
    assert "non mesuré" in markdown


def test_deux_executions_rendent_deux_sorties_identiques():
    premiere = json.dumps(_mesurer(), sort_keys=True, ensure_ascii=False)
    seconde = json.dumps(_mesurer(), sort_keys=True, ensure_ascii=False)
    assert premiere == seconde


def test_la_sortie_markdown_tient_en_six_colonnes():
    markdown = organ.formater(_mesurer())
    for numero in range(1, 7):
        assert f"| {numero} |" in markdown
    assert "Requêtes d'origine" in markdown


def test_la_cli_exige_la_fenetre():
    with pytest.raises(SystemExit):
        organ.main(["--since", SINCE])


def test_la_cli_rend_un_json_reproductible(tmp_path, capsys):
    fixtures = tmp_path / "fixtures.json"
    fixtures.write_text(json.dumps(REPONSES, ensure_ascii=False), encoding="utf-8")
    sorties = []
    for _ in range(2):
        destination = tmp_path / f"sortie{len(sorties)}.json"
        code = organ.main([
            "--since", SINCE, "--until", JUSQU_A, "--repo", REPO,
            "--lanes", LANE, "--fixtures", str(fixtures),
            # La lecture `git show` a son propre test (simulée) : ici, aucun
            # processus ne doit être lancé.
            "--papermill-source", "aucun",
            "--json", str(destination),
        ])
        assert code == 0
        sorties.append(destination.read_bytes())
    assert sorties[0] == sorties[1]
    rapport = json.loads(sorties[0].decode("utf-8"))
    assert len(rapport["colonnes"]) == 6
    assert rapport["colonnes"]["1_prs"]["mergees"] == 2


def test_l_organe_n_ecrit_rien_sur_github():
    """Aucun appel en écriture : ni méthode HTTP d'écriture, ni corps de requête."""
    source = CHEMIN_ORGAN.read_text(encoding="utf-8")
    arbre = ast.parse(source)
    docstrings = set()
    for noeud in ast.walk(arbre):
        if isinstance(noeud, (ast.Module, ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            texte = ast.get_docstring(noeud, clean=False)
            if texte:
                docstrings.add(texte)
    verbes = ("POST", "PUT", "PATCH", "DELETE")
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Constant) and isinstance(noeud.value, str):
            if noeud.value in docstrings:
                continue
            for verbe in verbes:
                assert verbe not in noeud.value, f"verbe d'écriture {verbe} dans le code"
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Call):
            mots = {mot.arg for mot in noeud.keywords if isinstance(mot.arg, str)}
            assert "data" not in mots, "requête HTTP porteuse d'un corps"
            assert "method" not in mots, "méthode HTTP explicite (l'organe ne lit que)"


def test_la_lecture_de_traces_signale_une_trace_absente():
    index, provenance = organ.lire_traces(None)
    assert index == {}
    assert "traces" in provenance.lower()


def test_les_traces_enregistrees_portent_model_used_verdict_et_tokens():
    """Les traces enregistrées du driver passent sans appel réseau."""
    fixture = Path(__file__).parent / "fixtures" / "nb_coder_verify_traces.jsonl"
    index, provenance = organ.lire_traces(str(fixture))
    assert set(index["glm-5.3"]["runs"][0]) >= {"issue", "verdict", "tokens"}
    assert index["glm-5.3"]["tokens_mesures"] > 0
    assert index["glm-5.3"]["refus_mesure"] > 0
    assert index["glm-5.3-critic"]["tokens_mesures"] > 0
    assert index["glm-5.3-critic"]["refus_mesure"] > 0
    assert provenance == str(fixture)


def test_la_lecture_du_carnet_au_commit_porte_sa_provenance(monkeypatch):
    """La lecture `git show` est simulée : le témoin ne lance aucun processus."""
    carnet = json.dumps({"metadata": {"papermill": {"duration": 3.5}}}).encode("utf-8")

    class _Faux:
        returncode = 0
        stdout = carnet
        stderr = b""

    lance = {}

    def _run(argv, **kwargs):
        lance["argv"] = argv
        return _Faux()

    monkeypatch.setattr(organ.subprocess, "run", _run)
    lu, provenance, motif = organ.lecture_carnet_git("sha123", "Serie/A.ipynb")
    assert lu is not None
    assert organ.duree_papermill(lu) == 3.5
    assert provenance == "git show sha123:Serie/A.ipynb"
    assert motif == ""
    assert lance["argv"][:2] == ["git", "show"]


def test_une_lecture_qui_echoue_ne_devient_pas_une_duree_nulle(monkeypatch):
    class _Faux:
        returncode = 128
        stdout = b""
        stderr = b"fatal: bad object"

    monkeypatch.setattr(organ.subprocess, "run", lambda argv, **kw: _Faux())
    lu, provenance, motif = organ.lecture_carnet_git("sha123", "Serie/A.ipynb")
    assert lu is None
    assert provenance == ""
    assert "absent" in motif


# ---------------------------------------------------------------------------
# Écarts de la revue Hermes du 30/11 (#29586)
# ---------------------------------------------------------------------------

def _traces(tmp_path, *enregistrements):
    """Écrit un fichier de traces (JSONL) et rend son chemin."""
    chemin = tmp_path / "traces.jsonl"
    chemin.write_text(
        "".join(json.dumps(e) + "\n" for e in enregistrements),
        encoding="utf-8",
    )
    return str(chemin)


def _ligne(rapport, numero):
    for pr in rapport["prs"]:
        if pr["numero"] == numero:
            return pr
    raise AssertionError(f"PR absente du rapport : {numero}")


def test_une_trace_muette_ne_produit_pas_un_zero(tmp_path):
    """Une trace qui nomme un modèle mais porte aucun compteur ne vaut pas 0.

    Avant la correction, la ligne sortait `tokens=0` avec la trace en
    provenance : un lecteur y lisait « ce modèle n'a consommé aucun token ».
    """
    traces = _traces(tmp_path, {"model": "glm-5.3", "issue": 102, "verdict": "approve"})
    rapport = _mesurer(traces)
    ligne = _ligne(rapport, 102)
    assert ligne["tokens"] is None
    assert "non mesuré" in ligne["tokens_source"]
    modeles = rapport["colonnes"]["5_tokens_par_modele"]["modeles"]
    assert modeles["glm-5.3"]["tokens"] is None
    assert "non mesuré" in modeles["glm-5.3"]["tokens_source"]
    assert rapport["colonnes"]["5_tokens_par_modele"]["mesures"] == 0


def test_le_verificateur_est_appare_par_issue_et_publie_son_verdict(tmp_path):
    """Le critique n'est jamais dans le `model_used` du corps : il est apparié
    par issue, et ses tokens comme son refus remontent dans la ligne."""
    traces = _traces(tmp_path,
                     {"model_used": "glm-5.3", "usage": {"total_tokens": 1000},
                      "verdict": "approve", "issue": 102},
                     {"model_used": "glm-5.3-critic", "usage": {"total_tokens": 156251},
                      "verdict": "reject", "issue": 102})
    rapport = _mesurer(traces)
    ligne = _ligne(rapport, 102)
    assert ligne["tokens"] == 1000
    assert ligne["tokens_verification"] == 156251
    assert ligne["modeles_verification"] == ["glm-5.3-critic"]
    # Le refus du gate est le verdict du critique (et non celui du producteur).
    assert ligne["refus"] is True
    assert ligne["refus_source"] == traces
    c6 = rapport["colonnes"]["6_refus_du_gate"]
    assert c6["prs_avec_refus"] == 1
    modeles = rapport["colonnes"]["5_tokens_par_modele"]["modeles"]
    assert modeles["glm-5.3"]["tokens_verification"] == 156251
    assert modeles["glm-5.3"]["modeles_verification"] == ["glm-5.3-critic"]


def test_un_verificateur_sans_verdict_ne_voile_pas_le_refus_du_producteur(tmp_path):
    """Un critique muet ne remplace pas un refus mesuré par le producteur."""
    traces = _traces(tmp_path,
                     {"model_used": "glm-5.3", "usage": {"total_tokens": 1000},
                      "verdict": "reject", "issue": 102},
                     {"model_used": "glm-5.3-critic", "usage": {"total_tokens": 5},
                      "issue": 102})
    rapport = _mesurer(traces)
    ligne = _ligne(rapport, 102)
    assert ligne["refus"] is True
    assert ligne["tokens"] == 1000
    assert ligne["tokens_verification"] == 5


def test_la_colonne_3_ignore_les_prs_aux_revues_incompletes():
    """Fail-closed : une PR dont les revues n'ont pas été lues en entier ne
    compte aucune cause — la colonne 3 n'est pas plus affirmative que la
    colonne 2 sur la même PR."""
    reponses = json.loads(json.dumps(REPONSES))
    items = reponses[CLE_RECHERCHE]["items"]
    corps_106 = ("Grain: LIGHT/test — lane myia-ai-01:nb-coder — prev: MED/test #28303\n\n"
                 "model_used: `glm-5.3`\n")
    pr106 = _pr(106, "closed", corps_106, "2026-11-27T10:00:00Z",
                "2026-11-28T10:00:00Z", "2026-11-28T10:00:00Z", "sha106")
    items.append(pr106)
    reponses[CLE_RECHERCHE]["total_count"] = len(items)
    reponses[f"/repos/{REPO}/pulls/106"] = pr106
    reponses[f"/repos/{REPO}/pulls/106/files?per_page=100"] = _carnets("SL-06")
    reponses[f"/repos/{REPO}/pulls/106/reviews?per_page=100"] = [
        {"user": {"login": "myia-ai-01"}, "state": "CHANGES_REQUESTED",
         "body": "la prose du markdown est a reprendre", "submitted_at": "2026-11-28T09:00:00Z"},
    ] + [
        {"user": {"login": "myia-ai-01"}, "state": "APPROVED",
         "body": "ok", "submitted_at": "2026-11-28T08:00:00Z"}
        for _ in range(99)
    ]
    source = organ.SourceFixtures(reponses)
    index, provenance = organ.lire_traces(None)
    rapport = organ.mesurer(source, REPO, (LANE,), SINCE, JUSQU_A, 100, index, provenance, {})
    c2 = rapport["colonnes"]["2_demandes"]
    c3 = rapport["colonnes"]["3_causes"]
    assert 106 in c2["revues_incompletes"]
    assert 106 in c3["prs_revues_incompletes"]
    # La cause de la PR 106 n'est pas comptée ; celle de la PR 102 l'est.
    assert c3["comptes"]["prose"] == 1
    assert c3["demandes"] == 2


def test_le_classement_compte_les_occurrences_et_classe_le_plus_frequent():
    """La cause retenue est la plus fréquente dans le corps, pas la première
    qui matche : une réserve « sur la prose » qui contient « exécution » est
    classée `prose`, pas `compile`."""
    assert organ.classer_cause("réserve sur la prose ajoutée")[0] == "prose"
    assert organ.classer_cause("la prose recopie des versions et des temps")[0] == "prose"
    assert organ.classer_cause("la cellule 4 ne compile pas en execution")[0] == "compile"
    assert organ.classer_cause("un seul point, de périmètre : le toolchain")[0] == "structure"
    assert organ.classer_cause("merci pour le travail")[0] == "autre"


def test_le_motif_papermill_absent_dit_ce_qui_manque():
    """Un carnet lu sans `metadata.papermill.duration` porte le motif
    « clé absente » — jamais une chaîne vide muette."""
    source = organ.SourceFixtures(REPONSES)
    index, provenance = organ.lire_traces(None)
    rapport = organ.mesurer(
        source, REPO, (LANE,), SINCE, JUSQU_A, 100, index, provenance, {},
        lecture_carnet=lambda sha, chemin: ({"metadata": {}}, f"git show {sha}:{chemin}", ""),
    )
    ligne = _ligne(rapport, 101)
    assert ligne["papermill_duration_s"] is None
    assert ligne["papermill_motif"] == "clé absente"


def test_extraire_lane_accepte_les_backticks():
    """Le tag `Grain:` peut écrire la lane entre backticks."""
    assert organ.extraire_lane("Grain: DEEP/guard — lane `myia-ai-01:vllm`") == "myia-ai-01:vllm"
    assert organ.extraire_lane("Grain: DEEP/guard — lane myia-ai-01:nb-coder") == "myia-ai-01:nb-coder"


# ---------------------------------------------------------------------------
# Régression du 05/12 : une console cp1252 tuait l'organe après ses lectures
# ---------------------------------------------------------------------------

class _ConsoleCp1252:
    """Sortie qui refuse tout caractère hors cp1252, comme une console Windows.

    `write` encode comme le fait `print` avant d'écrire : la flèche de la
    colonne 4 lève `UnicodeEncodeError`, exactement comme sur le siège.
    """

    encoding = "cp1252"

    def __init__(self):
        self.texte = ""

    def write(self, texte):
        texte.encode(self.encoding)
        self.texte += texte

    def flush(self):
        pass


def test_une_console_cp1252_ne_fait_pas_perdre_la_mesure(tmp_path, monkeypatch):
    """Mesure fondatrice du 05/12 : 181 PR lues, `UnicodeEncodeError`, exit 1,
    zéro fichier écrit — les `open(..., "w")` venaient après le `print`.

    Ici la sortie exacte est écrite en UTF-8 AVANT l'affichage, et l'affichage
    remplace ce que la console ne sait pas représenter : la commande rend 0.
    """
    fixtures = tmp_path / "fixtures.json"
    fixtures.write_text(json.dumps(REPONSES, ensure_ascii=False), encoding="utf-8")
    markdown = tmp_path / "sortie.md"
    sortie = tmp_path / "sortie.json"
    console = _ConsoleCp1252()
    monkeypatch.setattr(organ.sys, "stdout", console)

    code = organ.main([
        "--since", SINCE, "--until", JUSQU_A, "--repo", REPO,
        "--lanes", LANE, "--fixtures", str(fixtures),
        "--papermill-source", "aucun",
        "--out", str(markdown), "--json", str(sortie),
    ])

    assert code == 0
    texte = markdown.read_text(encoding="utf-8")
    assert "→" in texte
    assert "| 6 |" in texte
    assert json.loads(sortie.read_text(encoding="utf-8"))["colonnes"]["1_prs"]["mergees"] == 2
    assert "?" in console.texte
