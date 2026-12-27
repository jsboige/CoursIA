"""Tests de `scripts/ci/measure_branch_cleanup_l576.py` (#14238, tranche 7).

Ce que ces tests protegent, dans l'ordre d'importance :

1. **L'identite de contenu est une egalite.** Une ligne ajoutee qui n'est qu'une
   **inclusion** dans une ligne de `main` (`    return x` dans
   `        return x + 1`) ne vaut pas preuve de livraison ; un sujet contenu
   dans un autre sujet non plus. La premiere lecture de la tranche 7 comparait
   par inclusion -- direction fail-open, celle d'un `superseded` faux -- et la
   lecture a ete refaite apres durcissement (0 verdict change sur 170).
2. **Fail-CLOSED.** Sans les ancres PR mesurees, aucun jeton ne peut etre
   `superseded` ni `delivered` par PR, meme a ratio 1,0 : le doute ne se verse
   pas au manifeste comme une preuve.
3. **`delivered` exige le commit de fusion ancetre de `main`.** Une PR fusionnee
   dans une base pilote, ou a une autre tete, ne livre pas `main` (tranche 6).
4. **Le versement ne touche que la note** (colonne 6) du manifeste, et le JSON
   de verdicts garde le reste de son fichier byte-identique -- sinon l'ecriture
   est refusee.
"""
import gzip
import json
import subprocess
from pathlib import Path

import pytest

import measure_branch_cleanup_l576 as O  # scripts/ci est sur sys.path (conftest)

SHA_A = "a" * 40
SHA_B = "b" * 40
SHA_C = "c" * 40


# ------------------------------------------------------------------ unites


def test_est_preservation_reconnait_les_deux_prefixes():
    assert O.est_preservation("backup/prune-w-1")
    assert O.est_preservation("preserve/pr-19550")
    assert not O.est_preservation("feature/29162-sw11b-analyse")


@pytest.mark.parametrize("nom,numero", [
    ("tmp8549", 8549),
    ("tmp8549-suite", 8549),
    ("pr13724", 13724),
    ("m1234", 1234),
    ("c27170-x", None),       # chassis, pas une PR : l'expression ne le lit pas
    ("feature/29162-sw11b-analyse", None),
    ("main", None),
    ("tmp12", None),          # sous le plancher de 3 chiffres
])
def test_numero_echafaudage(nom, numero):
    assert O.numero_echafaudage(nom) == numero


def test_significative_ignore_les_lignes_courtes():
    assert not O.significative("}")
    assert not O.significative("   end  ")
    assert O.significative("    return x")


# ------------------------------------------------- ancre 4c : egalite de ligne


def test_inclusion_ne_vaut_pas_preuve_de_livraison():
    """Le temoin du defaut corrige : inclusion != egalite."""
    trouvees, totales, _ = O._part(["    return x"], "def f():\n        return x + 1\n", True)
    assert (trouvees, totales) == (0, 1)


def test_ligne_egale_indentation_ignoree():
    assert O._part(["    return x"], "def f():\n    return x\n", True)[:2] == (1, 1)


def test_ligne_egale_avec_crlf():
    assert O._part(["    return x"], "def f():\r\n    return x\r\n", True)[:2] == (1, 1)


def test_multiplicite_bornee_par_les_occurrences():
    # deux ajouts identiques, une seule occurrence sur main : un seul est livre
    assert O._part(["    return x", "    return x"], "    return x\n", True)[:2] == (1, 2)


def test_lignes_triviales_exclues_du_total():
    trouvees, totales, triviales = O._part(["}", "    x"], "}", True)
    assert (trouvees, totales, triviales) == (0, 0, 2)


def test_suppressions_comptees_a_l_envers():
    # la ligne a disparu de main -> suppression deja faite
    assert O._part(["    vieille_ligne()"], "    return x\n", False)[:2] == (1, 1)
    # la ligne est encore sur main -> suppression non faite
    assert O._part(["    return x"], "    return x\n", False)[:2] == (0, 1)


def test_fichier_absent_de_main():
    assert O._part(["    return x"], None, True)[:2] == (0, 1)
    assert O._part(["    return x"], None, False)[:2] == (1, 1)


# ------------------------------------------------- ancre 4b : egalite de sujet


SUJETS_MAIN = [
    "Fix(ci): typo in X (#12)",
    "Refactor(notebooks,#29397): decouper en trois volets (#29552)",
]


def test_sujet_sur_main_egalite_et_suffixe_de_squash():
    assert O.sujet_sur_main("Fix(ci): typo in X (#12)", SUJETS_MAIN)
    assert O.sujet_sur_main("Refactor(notebooks,#29397): decouper en trois volets", SUJETS_MAIN)


def test_sujet_seulement_inclus_ne_vaut_pas_preuve():
    assert not O.sujet_sur_main("Fix(ci): typo", SUJETS_MAIN)


def test_sujet_suivi_d_autre_chose_que_le_suffixe_ne_vaut_pas_preuve():
    assert not O.sujet_sur_main("Fix(ci): typo in X (#12) bis", SUJETS_MAIN)


def test_sujet_trop_court_ignore():
    presents, absents = O.sujets_sur_main(["wip", "Fix(ci): typo in X (#12)"], SUJETS_MAIN)
    assert (presents, absents) == (1, 0)


# ------------------------------------------------------------------ le jeton


def mesure(**kw):
    """Une mesure minimale, completee par les ancres demandees."""
    base = dict(
        branch="feature/x", sha=SHA_A, main="origin/main", main_court="main",
        objet_local=True, a1_ancetre=False, commits_ahead=1, files_changed=1,
        lignes_presentes=1, lignes_totales=1,
        lignes_supprimees_absentes=0, lignes_supprimees=0, lignes_triviales=0,
        mesure="ajouts", on_main_ratio=1.0,
        sujets_presents=0, sujets_absents=1, sur_remote=True,
        prs=[], pr_nommee=None, erreur_pr=None, ancres_pr_mesurees=True,
    )
    base.update(kw)
    return base


def test_jeton_preservation_est_keep():
    verdict, preuve = O.jeton(mesure(branch="backup/prune-w-1", on_main_ratio=0.1),
                              "2026-12-04", "tranche7")
    assert verdict == "keep_2026-12-04_tranche7" and "preservation" in preuve


def test_jeton_ancetre_de_main_est_delivered():
    verdict, preuve = O.jeton(mesure(a1_ancetre=True), "2026-12-04", "tranche7")
    assert verdict.startswith("delivered") and "ancre 1" in preuve


def test_jeton_pr_ouverte_est_keep():
    prs = [dict(numero=1, ancre="ancre 3", state="open", merged_at=None,
                head_sha=SHA_B, base_ref="main", merge_commit_sha=None)]
    verdict, _ = O.jeton(mesure(prs=prs, on_main_ratio=0.2), "2026-12-04", "tranche7")
    assert verdict.startswith("keep")


def test_jeton_pr_fusionnee_sur_la_tete_est_delivered():
    prs = [dict(numero=2, ancre="ancre 2", state="closed", merged_at="2026-10-01T00:00:00Z",
                head_sha=SHA_A, base_ref="main", merge_commit_sha=SHA_C, merge_sur_main=True)]
    verdict, preuve = O.jeton(mesure(prs=prs, on_main_ratio=0.049), "2026-12-04", "tranche7")
    assert verdict.startswith("delivered") and "ancetre de main" in preuve


def test_jeton_pr_fusionnee_dans_une_base_pilote_n_est_pas_delivered():
    """La PR est fusionnee, mais dans une base pilote : ce n'est pas une livraison."""
    prs = [dict(numero=3, ancre="ancre 2", state="closed", merged_at="2026-10-01T00:00:00Z",
                head_sha=SHA_A, base_ref="fix/27242-pilote", merge_commit_sha=SHA_C,
                merge_sur_main=False)]
    verdict, preuve = O.jeton(mesure(prs=prs, on_main_ratio=0.4), "2026-12-04", "tranche7")
    assert not verdict.startswith("delivered")
    assert verdict.startswith("arbitration_pending") and "pas main" in preuve


def test_jeton_pr_fusionnee_a_une_autre_tete_n_est_pas_delivered():
    prs = [dict(numero=4, ancre="ancre 3", state="closed", merged_at="2026-10-01T00:00:00Z",
                head_sha=SHA_B, base_ref="main", merge_commit_sha=SHA_C, merge_sur_main=True)]
    verdict, preuve = O.jeton(mesure(prs=prs, on_main_ratio=0.4), "2026-12-04", "tranche7")
    assert not verdict.startswith("delivered")
    assert verdict.startswith("arbitration_pending") and "une autre tete" in preuve


def test_jeton_pr_fusionnee_a_une_autre_tete_mais_contenu_livre_est_superseded():
    """Le contenu est sur main par une autre route : superseded, jamais delivered."""
    prs = [dict(numero=5, ancre="ancre 3", state="closed", merged_at="2026-10-01T00:00:00Z",
                head_sha=SHA_B, base_ref="main", merge_commit_sha=SHA_C, merge_sur_main=True)]
    verdict, preuve = O.jeton(mesure(prs=prs, on_main_ratio=1.0), "2026-12-04", "tranche7")
    assert verdict.startswith("superseded") and "deja sur main" in preuve


def test_jeton_pr_fusionnee_dans_main_sans_commit_de_fusion_ancetre_n_est_pas_delivered():
    """Le mutant « and True » de ``livrant`` (revue 6202120011, R3).

    La PR est fusionnee dans main, a la tete de la ligne, mais son commit de
    fusion n'est pas ancetre de main : remplacer la garde par « and True » la
    declarerait delivered. La suite doit la refuser.
    """
    prs = [dict(numero=6, ancre="ancre 2", state="closed",
                merged_at="2026-10-01T00:00:00Z", head_sha=SHA_A, base_ref="main",
                merge_commit_sha=SHA_C, merge_sur_main=False)]
    verdict, preuve = O.jeton(mesure(prs=prs, on_main_ratio=0.4), "2026-12-04", "tranche7")
    assert verdict.startswith("arbitration_pending")
    assert "absent de main" in preuve


def test_une_pr_vue_par_les_deux_ancres_n_est_dite_qu_une_fois():
    """Revue 6202120011, nit : la note repetait « PR #N (ancre 2) ; PR #N (ancre 3) »."""
    a2 = dict(numero=7, ancre="ancre 2", state="open", merged_at=None,
              merge_commit_sha=None, head_sha=SHA_A, base_ref="main")
    a3 = dict(a2, ancre="ancre 3")
    prs = O.une_fois_par_pr([a2, a3])
    assert len(prs) == 1 and prs[0]["ancre"] == "ancre 2 et ancre 3"
    verdict, preuve = O.jeton(mesure(prs=prs, on_main_ratio=0.2), "2026-12-04", "tranche7")
    assert verdict.startswith("keep") and preuve.count("PR #7") == 1


def test_jeton_ratio_livre_est_superseded():
    verdict, preuve = O.jeton(mesure(on_main_ratio=1.0), "2026-12-04", "tranche7")
    assert verdict.startswith("superseded") and "deja sur main" in preuve


def test_jeton_sujets_et_ratio_moyen_est_superseded():
    verdict, _ = O.jeton(mesure(on_main_ratio=0.579, sujets_presents=1, sujets_absents=0),
                         "2026-12-04", "tranche7")
    assert verdict.startswith("superseded")


def test_jeton_delta_non_livre_est_arbitration():
    verdict, preuve = O.jeton(mesure(on_main_ratio=0.4, sujets_presents=1, sujets_absents=0),
                              "2026-12-04", "tranche7")
    assert verdict.startswith("arbitration_pending") and "delta non livre" in preuve


def test_jeton_sans_ancres_pr_ne_conclut_pas_meme_a_ratio_1():
    """Fail-CLOSED : 1,0 de contenu ne suffit pas quand les ancres PR manquent."""
    verdict, preuve = O.jeton(mesure(ancres_pr_mesurees=False), "2026-12-04", "tranche7")
    assert verdict.startswith("arbitration_pending") and "non mesurees" in preuve


def test_jeton_erreur_pr_ne_conclut_pas():
    verdict, preuve = O.jeton(mesure(erreur_pr="403 rate limit"), "2026-12-04", "tranche7")
    assert verdict.startswith("arbitration_pending") and "403" in preuve


def test_jeton_temoin_de_gate_est_arbitration():
    verdict, preuve = O.jeton(mesure(branch="witness/slow-lane-positive-control"),
                              "2026-12-04", "tranche7")
    assert verdict.startswith("arbitration_pending") and "temoin" in preuve


def test_jeton_objet_absent_et_hors_remote_est_vanished():
    verdict, _ = O.jeton(mesure(objet_local=False, sur_remote=False), "2026-12-04", "tranche7")
    assert verdict == "vanished_2026-12-04_tranche7_attrition"


def test_jeton_objet_absent_mais_sur_le_remote_est_arbitration():
    verdict, preuve = O.jeton(mesure(objet_local=False, sur_remote=True), "2026-12-04", "tranche7")
    assert verdict.startswith("arbitration_pending") and "absent localement" in preuve


def test_jeton_mesure_suppressions_parle_de_suppressions():
    verdict, preuve = O.jeton(mesure(mesure="suppressions", lignes_supprimees=4,
                                     lignes_supprimees_absentes=4, lignes_totales=0,
                                     lignes_presentes=0, on_main_ratio=1.0),
                              "2026-12-04", "tranche7")
    assert verdict.startswith("superseded") and "supprimees" in preuve


# ------------------------------------------------------- manifeste et versement


def _ligne(branche, sha, note=b"orphan_no_pr;not_ancestor_of_main"):
    return b"\t".join([branche.encode(), sha.encode(), b"E", b"", b"",
                       note])


def test_verser_ne_touche_que_la_colonne_6():
    lignes = [_ligne("feature/a", SHA_A), _ligne("feature/b", SHA_B)]
    jetons = {("feature/a", SHA_A): ("superseded_2026-12-04_tranche7", "preuve A")}
    sorties, stats = O.verser(lignes, jetons)
    assert stats == {"remplacees": 1, "intactes": 1, "sans_ligne": 0}
    assert sorties[0].split(b"\t")[:5] == lignes[0].split(b"\t")[:5]
    assert sorties[0].split(b"\t")[5] == b"superseded_2026-12-04_tranche7 -- preuve A"
    assert sorties[1] == lignes[1]


def test_verser_signale_une_cle_sans_ligne():
    lignes = [_ligne("feature/a", SHA_A)]
    jetons = {("feature/absente", SHA_B): ("keep_2026-12-04_tranche7", "x")}
    _, stats = O.verser(lignes, jetons)
    assert stats["sans_ligne"] == 1 and stats["remplacees"] == 0


def test_manifeste_aller_retour_deterministe(tmp_path):
    chemin = tmp_path / "m.tsv.gz"
    entete = b"branch\tsha\tclass\tpr_number\tpr_state\tnote"
    lignes = [_ligne("feature/a", SHA_A)]
    O.ecrire_manifeste(chemin, entete, lignes)
    brut1 = chemin.read_bytes()
    O.ecrire_manifeste(chemin, entete, lignes)
    assert chemin.read_bytes() == brut1          # mtime=0 : ecriture deterministe
    entete_lu, lignes_lues, fin = O.lire_manifeste(chemin)
    assert (entete_lu, lignes_lues, fin) == (entete, lignes, True)


def test_manifeste_sans_saut_de_ligne_final(tmp_path):
    chemin = tmp_path / "m.tsv.gz"
    O.ecrire_manifeste(chemin, b"h", [b"a\tb"], fin=False)
    _, lignes, fin = O.lire_manifeste(chemin)
    assert lignes == [b"a\tb"] and fin is False
    with gzip.open(chemin, "rb") as f:
        assert f.read() == b"h\na\tb"


# ------------------------------------------------------- JSON des verdicts


def test_nom_du_jeton_garde_les_noms_composes():
    assert O.nom_du_jeton("arbitration_pending_2026-12-04_tranche7") == "arbitration_pending"
    assert O.nom_du_jeton("vanished_2026-12-04_tranche7_attrition") == "vanished"
    assert O.nom_du_jeton("keep_2026-12-04_tranche7") == "keep"


def test_bloc_verdicts_compte_et_champs():
    lignes = [mesure(branch="backup/x"), mesure(branch="feature/y", ancres_pr_mesurees=False)]
    for m in lignes:
        m["verdict"], m["preuve"] = O.jeton(m, "2026-12-04", "tranche7")
    document = {
        "_mesure_le": "2026-12-04", "_main": SHA_A, "_filtre_note": "_tranche7",
        "_seuils": {"livre": 0.99},
        "branches": lignes,
    }
    bloc = O.bloc_verdicts(document, lane="myia-po-2026:CoursIA", population="170 lignes")
    assert bloc["compte"] == {"keep": 1, "arbitration_pending": 1}
    assert bloc["_measured_against"] == SHA_A and bloc["_lane"] == "myia-po-2026:CoursIA"
    assert bloc["_population"] == "170 lignes"
    ligne = bloc["branches"][1]
    assert ligne["verdict"] == "arbitration_pending"   # jamais « arbitration »


def test_ligne_verdict_porte_les_ancres_de_chaque_pr():
    """Revue 6202120011, R4 : tete, date et commit de fusion sont dans la ligne."""
    m = mesure(branch="feature/z", on_main_ratio=0.4, prs=[
        dict(numero=8, ancre="ancre 2", state="closed", merged_at="2026-11-14T13:23:40Z",
             merge_commit_sha=SHA_C, head_sha=SHA_A, base_ref="main", merge_sur_main=True)],
        pr_nommee=dict(numero=9, ancre="ancre 4a", state="open", merged_at=None,
                       merge_commit_sha=None, head_sha=SHA_B, base_ref="main",
                       merge_sur_main=None))
    m["verdict"], m["preuve"] = O.jeton(m, "2026-12-04", "tranche7")
    ligne = O.ligne_verdict(m)
    assert ligne["prs"][0]["head_sha"] == SHA_A
    assert ligne["prs"][0]["merged_at"] == "2026-11-14T13:23:40Z"
    assert ligne["prs"][0]["merge_commit_sha"] == SHA_C
    assert ligne["pr_nommee"]["ancre"] == "ancre 4a"
    assert ligne["ancres_pr_mesurees"] is True


def test_le_jeton_delivered_se_re_derive_de_la_ligne_seule():
    """R4 : un bloc verse doit suffire a re-deriver ses ``delivered``."""
    m = mesure(on_main_ratio=0.049, prs=[
        dict(numero=2, ancre="ancre 2", state="closed", merged_at="2026-10-01T00:00:00Z",
             head_sha=SHA_A, base_ref="main", merge_commit_sha=SHA_C, merge_sur_main=True)])
    m["verdict"], m["preuve"] = O.jeton(m, "2026-12-04", "tranche7")
    ligne = O.ligne_verdict(m)
    assert O.relire(ligne) == "delivered"
    ligne["prs"][0]["head_sha"] = None        # la tete est la piece portante
    assert O.relire(ligne) == "arbitration_pending"


def test_le_jeton_vanished_se_re_derive_de_la_ligne_seule():
    m = mesure(objet_local=False, sur_remote=False, commits_ahead=None)
    m["verdict"], m["preuve"] = O.jeton(m, "2026-12-04", "tranche7")
    assert O.relire(O.ligne_verdict(m)) == "vanished"


def test_rejouer_confirme_un_bloc_et_refuse_un_ecart():
    """La relecture enrichit sans re-mesurer, et refuse toute contradiction."""
    ancienne = {"branch": "feature/a", "sha": SHA_A, "ancetre_de_main": False,
                "commits_ahead": 1, "files_changed": 1, "added": 10, "deleted": 0,
                "on_main_ratio": 0.4, "sujets_presents": 0, "sujets_absents": 1,
                "sur_remote": True, "pr_nommee": None, "verdict": "delivered",
                "note": "PR #2 (ancre 2) fusionnee le 2026-10-01 dans main",
                "prs": [dict(numero=2, state="closed", base_ref="main",
                             merge_sur_main=True)]}
    ancien = {"_measured_against": SHA_B, "branches": [ancienne]}
    relu = dict(numero=2, ancre="ancre 2", state="closed", base_ref="main",
                merged_at="2026-10-01T00:00:00Z", head_sha=SHA_A,
                merge_commit_sha=SHA_C, merge_sur_main=True)

    def ancres(_b, _s, _base):
        return [dict(relu)], [], None, None

    mesures, posterieures = O.rejouer(ancien, ancres=ancres, jeton=O.jeton)
    ligne = O.ligne_verdict(mesures[0])
    assert ligne["prs"][0]["merged_at"] == "2026-10-01T00:00:00Z"
    assert (ligne["verdict"], O.relire(ligne)) == ("delivered", "delivered")
    assert posterieures == {}

    def ancres_ecart(_b, _s, _base):
        return [dict(relu, state="open")], [], None, None

    with pytest.raises(RuntimeError, match="contredit"):
        O.rejouer(ancien, ancres=ancres_ecart, jeton=O.jeton)


def test_rejouer_laisse_dehors_une_pr_posterieure_a_la_lecture():
    """Une ligne sans PR garde sa lecture ; la PR trouvee est dite posterieure."""
    ancienne = {"branch": "feature/b", "sha": SHA_A, "ancetre_de_main": False,
                "commits_ahead": 1, "files_changed": 1, "added": 10, "deleted": 0,
                "on_main_ratio": 0.4, "sujets_presents": 0, "sujets_absents": 1,
                "sur_remote": True, "prs": [], "pr_nommee": None,
                "verdict": "arbitration_pending", "note": "delta non livre"}
    ancien = {"_measured_against": SHA_B, "branches": [ancienne]}
    tardive = dict(numero=11, ancre="ancre 3", state="open", base_ref="main",
                   merged_at=None, head_sha=SHA_A, merge_commit_sha=None,
                   merge_sur_main=None)
    mesures, posterieures = O.rejouer(
        ancien, ancres=lambda _b, _s, _base: ([], [tardive], None, None),
        jeton=O.jeton)
    ligne = O.ligne_verdict(mesures[0])
    assert ligne["prs"] == [] and O.relire(ligne) == "arbitration_pending"
    assert posterieures == {"feature/b": [11]}


BLOC_V9 = "lecture_l576_classe_e_2026-12-04"


def test_le_bloc_verse_se_re_derive_de_ses_lignes():
    """R4, de bout en bout : chaque jeton du bloc verse se relit de sa ligne seule.

    Le temoin reste branche sur le fichier commite : une ligne compacte qui
    perdrait une ancre de sa preuve (tete, date de fusion) rougirait ici.
    """
    chemin = (Path(__file__).resolve().parents[2] / "docs" / "reference"
              / "branch-cleanup-manifest.verdicts.json")
    bloc = json.loads(chemin.read_text(encoding="utf-8"))[BLOC_V9]
    ecarts = [(l["branch"], l["verdict"], O.relire(l)) for l in bloc["branches"]
              if O.relire(l) != l["verdict"]]
    assert ecarts == []
    assert all("head_sha" in p and "ancre" in p
               for l in bloc["branches"] for p in l["prs"])


def test_verser_verdicts_cree_puis_remplace_et_preserve_le_reste(tmp_path):
    chemin = tmp_path / "verdicts.json"
    chemin.write_text(json.dumps({"_doc": "garde-moi"}, indent=2) + "\n", encoding="utf-8")
    assert O.verser_verdicts(chemin, "bloc", {"a": 1}) == "cree"
    assert O.verser_verdicts(chemin, "bloc", {"a": 2}) == "remplace"
    contenu = json.loads(chemin.read_text(encoding="utf-8"))
    assert contenu["_doc"] == "garde-moi" and contenu["bloc"] == {"a": 2}


def test_verser_verdicts_refuse_un_fichier_non_canonique(tmp_path):
    """Reecrire tout un fichier de preuves pour un bloc n'est pas un versement."""
    chemin = tmp_path / "verdicts.json"
    chemin.write_text(json.dumps({"_doc": "x"}, indent=1) + "\n", encoding="utf-8")
    with pytest.raises(RuntimeError, match="canonique"):
        O.verser_verdicts(chemin, "bloc", {"a": 1})


# ------------------------------------------------------ depot git jetable


def _git(depot: Path, *args: str) -> str:
    r = subprocess.run(
        ["git", "-c", "user.email=test@example.invalid", "-c", "user.name=test",
         "-c", "commit.gpgsign=false", "-C", str(depot), *args],
        capture_output=True, text=True, encoding="utf-8", errors="replace")
    assert r.returncode == 0, f"git {args} : {r.stderr}"
    return r.stdout


@pytest.fixture
def depot(tmp_path):
    d = tmp_path / "depot"
    d.mkdir()
    _git(d, "init", "-b", "main")
    (d / "f.txt").write_text("ligne un\nligne deux\n", encoding="utf-8")
    _git(d, "add", "f.txt")
    _git(d, "commit", "-m", "Base du depot de test")
    (d / "g.txt").write_text("une ligne missing dans le contenu\n", encoding="utf-8")
    _git(d, "add", "g.txt")
    _git(d, "commit", "-m", "Ajoute le fichier qui contient le mot missing")
    (d / "f.txt").write_text("ligne un\nligne deux\nligne trois ajoutee\n", encoding="utf-8")
    _git(d, "add", "f.txt")
    _git(d, "commit", "-m", "Ajoute une ligne significative sur main")
    return d


def _sha(depot: Path, ref: str) -> str:
    return _git(depot, "rev-parse", ref).strip()


def test_blobs_lit_plusieurs_fichiers_en_un_appel_et_rend_none_si_absent(depot):
    contenu = O.blobs(depot, "main", ["f.txt", "g.txt", "absent.txt"])
    assert contenu["f.txt"].endswith("ligne trois ajoutee\n")
    assert contenu["g.txt"] == "une ligne missing dans le contenu\n"
    assert contenu["absent.txt"] is None


def test_blobs_traite_un_gitlink_comme_absent_sans_casser_la_lecture(depot):
    """Cas mesure au 306e/508 de la classe C (#14238, 05/12).

    Un chemin de sous-module rend l'en-tete ``<sha> submodule`` -- sans taille ni
    contenu. La lecture le prenait pour un blob et tombait sur ``int("submodule")``,
    refusant la lecture entiere ; il doit rendre ``None`` et laisser le fichier
    suivant se lire normalement.
    """
    faux = "1" * 40
    _git(depot, "update-index", "--add", "--cacheinfo", f"160000,{faux},sub")
    _git(depot, "commit", "-m", "Ajoute une entree de sous-module")
    contenu = O.blobs(depot, "HEAD", ["sub", "f.txt"])
    assert contenu["sub"] is None
    assert contenu["f.txt"].startswith("ligne un\n"), contenu["f.txt"][:40]


def test_mesurer_sans_ancres_pr_ne_verse_pas_un_ratio_1_en_superseded(depot):
    """Le cas qui a motive le durcissement : contenu identique, ancres muettes."""
    _git(depot, "checkout", "-b", "feat/meme-contenu", "main~1")
    (depot / "f.txt").write_text("ligne un\nligne deux\nligne trois ajoutee\n", encoding="utf-8")
    _git(depot, "add", "f.txt")
    _git(depot, "commit", "-m", "Ajoute la meme ligne que main")
    sha = _sha(depot, "HEAD")
    m = O.mesurer("feat/meme-contenu", sha, depot=depot, main="main",
                  main_sha=_sha(depot, "main"), date="2026-12-04", tranche="tranche7",
                  sujets_main=[], tetes_distantes={"feat/meme-contenu"}, run=None)
    assert m["on_main_ratio"] == 1.0
    assert m["verdict"].startswith("arbitration_pending")


def test_mesurer_rend_delivered_sur_une_tete_ancetre_de_main(depot):
    _git(depot, "checkout", "-b", "feat/livree", "main")
    (depot / "h.txt").write_text("nouveau fichier livrable\n", encoding="utf-8")
    _git(depot, "add", "h.txt")
    _git(depot, "commit", "-m", "Ajoute un fichier, puis fusionne")
    sha = _sha(depot, "HEAD")
    _git(depot, "checkout", "main")
    _git(depot, "merge", "--ff-only", "feat/livree")
    m = O.mesurer("feat/livree", sha, depot=depot, main="main",
                  main_sha=_sha(depot, "main"), date="2026-12-04", tranche="tranche7",
                  sujets_main=[], tetes_distantes={"feat/livree"}, run=None)
    assert m["a1_ancetre"] is True
    assert m["verdict"].startswith("delivered")
