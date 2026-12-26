# -*- coding: utf-8 -*-
"""Tests de l'organe de recensement des lectures scindees (STOP #13410).

Contexte : #17077. L'organe `check_split_reading_cells.py` (merge #16786) est la
**base de preuve** de la campagne densite (#13410 / #16762) et du cliquet #17044 ;
il est livre sans suite de tests. Deux retouches y sont dangereuses, et pas de la
meme facon :

  - les **regexes de titre** (`is_interpretation_title` / `is_named_second` /
    `NAMED_FIRST_RE`) decident du **verdict** : les toucher change quelles paires
    sont vues, donc le type (`generic_pair` / `separated_by_code` / `named_split`)
    et le nombre de findings ;
  - les **chiffres** (Jaccard, containment sur mots rares sous `MAX_DF`) ne
    decident **rien** -- ils sont rapportes dans le finding -- mais ce sont eux
    que citent les bodies deja postes (#17040) : les toucher change des mesures
    publiees **sans** changer un verdict, donc sans qu'aucun test de verdict ne
    bronche.

Cette suite epingle les deux : les verdicts ET les chiffres.

Trois blocs :

  1. **Controles positifs** -- les 4 verdicts : le detecteur DOIT mordre.
  2. **Controles negatifs** -- prose ordinaire, paire separee par du code mais
     non nommee, carnet clean : un detecteur qui mord partout ne prouve rien.
  3. **Seuils epingles** (`MAX_DF`, Jaccard, containment, `cell_title`) et
     interface CLI (codes de retour 0 / 1 / 2).

Les bornes connues du detecteur sont epinglees en `xfail(strict=True)` : la suite
reste verte, le defaut reste visible, et le jour du fix le test passe en XPASS
(donc en echec) -- ce qui force a retirer le marqueur au lieu de le laisser
pourrir. Cf #17134.

Emplacement : `scripts/tests/` -- c'est la ou l'organe portait deja sa suite
depuis #16786 (`scripts/tests/test_check_split_reading_cells.py`, 9 tests), et
c'est le chemin que citent le registre de cablage (`fast_lane_registry.py`,
TRANCHE14) et le cliquet #17044.

La suite de #16786 est **conservation verbatim** en fin de fichier (section
« repris de #16786 ») : aucun de ses 9 tests n'est supprime, aucun n'est reecrit.
Le recoupement avec les tests ci-dessus est **assume, pas deduit** -- et il est
mesure. Deux tests de #16786 portent des assertions qu'aucun des miens ne
reproduit : `test_named_split_user_pattern` verifie `titles[0].startswith("Lecture")`,
`"chiffree" in titles[1]`, `0 <= jaccard <= 1` et `shared_rare_words >= 1` (mes
fixtures ne partagent pas tous ces mots rares) ; et
`test_cell_title_strips_markdown_noise` couvre le **gras** (`### **Lecture
chiffree — les agregats**`) et les **backticks**, absents de mon nettoyage.
Les supprimer au motif du recoupement ferait perdre ces assertions : elles sont
donc gardees. C'est le cout assume d'une fusion de deux suites, pas un doublon
involontaire.
"""
import json
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "notebook_tools"))

from check_split_reading_cells import (  # noqa: E402
    MAX_DF,
    cell_title,
    detect,
    is_interpretation_title,
    is_named_second,
    main,
    overlap_metrics,
)


def md(text):
    return {"cell_type": "markdown", "source": [text], "metadata": {}}


def code(text):
    return {"cell_type": "code", "source": [text], "outputs": [], "execution_count": 1}


def nb(*cells):
    return {"cells": list(cells), "metadata": {}, "nbformat": 4, "nbformat_minor": 5}


# --- 1. Controles positifs : le detecteur DOIT mordre -------------------------


def test_mord_sur_named_split():
    """« Lecture ... » puis « Lecture chiffree ... » : le defaut nomme par le user (#16554)."""
    findings = detect(nb(
        md("### Lecture du resultat\nConvergence nette vers l'optimum."),
        md("### Lecture chiffree du resultat\nLe score atteint 0.94 en 40 iterations."),
    ))
    assert [f["type"] for f in findings] == ["named_split"]
    assert findings[0]["cells"] == [0, 1]


def test_mord_sur_generic_pair():
    """Deux cellules de lecture consecutives, donc sur la MEME sortie amont (aucun code entre).

    En-tetes differents mais tous deux d'interpretation : c'est le cas generique,
    celui qui n'est pas nomme « chiffree ».
    """
    findings = detect(nb(
        md("### Lecture du resultat\nConvergence nette vers l'optimum."),
        md("### Analyse de la sortie\nLe score atteint 0.94 en 40 iterations."),
    ))
    assert [f["type"] for f in findings] == ["generic_pair"]
    assert findings[0]["cells"] == [0, 1]


def test_mord_sur_separated_by_code():
    """Variante secondaire : le couple est separe par UNE cellule de code."""
    findings = detect(nb(
        md("### Lecture du resultat\nConvergence nette."),
        code("print(solve())"),
        md("### Lecture chiffree du resultat\nLe score atteint 0.94."),
    ))
    assert [f["type"] for f in findings] == ["separated_by_code"]
    assert findings[0]["cells"] == [0, 2]


def test_les_findings_portent_les_metriques_de_recouvrement():
    """Chaque finding porte Jaccard + containment : le recensement mesure, il ne juge pas.

    Les deux cellules sont ici **identiques** (titre et prose) : le recouvrement est
    maximal. Le cas ou les en-tetes different -- donc ou le Jaccard est < 1 sans que
    le containment le soit -- est couvert par `test_mord_sur_generic_pair`.
    """
    (f,) = detect(nb(
        md("### Analyse de la sortie\nConvergence nette du solveur."),
        md("### Analyse de la sortie\nConvergence nette du solveur."),
    ))
    assert f["type"] == "generic_pair"
    assert f["jaccard"] == 1.0
    assert f["rare_containment"] == 1.0
    assert f["shared_rare_words"] > 0
    assert isinstance(f["shared_rare_sample"], list)


# --- 2. Controles negatifs : le detecteur ne doit PAS mordre ------------------


def test_ne_mord_pas_sur_prose_ordinaire_consecutive():
    """Controle negatif : deux paragraphes de prose consecutifs ne sont pas une paire de lectures."""
    assert detect(nb(
        md("### Introduction\nLe probleme du voyageur de commerce."),
        md("### Mise en place du modele\nOn definit les variables de decision."),
    )) == []


def test_ne_mord_pas_sur_lectures_separees_par_code_non_nommees():
    """La seconde lecture n'est pas nommee « chiffree » : rien a signaler.

    Les deux cellules interpretent des sorties DIFFERENTES (le code les separe) :
    c'est legal. Ni la regle consecutive (du code les separe) ni la regle
    `separated_by_code` (qui exige un second en-tete « Lecture chiffree ») ne
    s'appliquent.
    """
    assert detect(nb(
        md("### Lecture du premier essai\nConvergence en 40 iterations."),
        code("print(solve(seed=1))"),
        md("### Analyse du second essai\nLe bruit domine l'ecart."),
    )) == []


def test_ne_mord_pas_sur_carnet_clean():
    assert detect(nb(
        code("print(1)"),
        md("### Lecture du resultat\nUne seule lecture, rien a fusionner."),
    )) == []


def test_trois_lectures_consecutives_donnent_deux_paires_et_rien_a_deux_pas():
    """La fenetre [i, i+2] n'est PAS une paire : sans code au milieu, rien a signaler a deux pas."""
    findings = detect(nb(
        md("### Lecture premiere\nConvergence."),
        md("### Analyse seconde\nLe score atteint 0.94."),
        md("### Analyse troisieme\nLe score atteint 0.98."),
    ))
    assert [f["cells"] for f in findings] == [[0, 1], [1, 2]]


def test_ne_mord_pas_si_deux_cellules_de_code_separent():
    """`separated_by_code` exige UNE cellule de code, pas deux."""
    assert detect(nb(
        md("### Lecture du resultat\nConvergence."),
        code("print(1)"),
        code("print(2)"),
        md("### Lecture chiffree du resultat\nLe score atteint 0.94."),
    )) == []


# --- 3. Seuils epingles ------------------------------------------------------


def test_max_df_est_epingle():
    """Le seuil de rarete est une constante publique : le figer ici le rend visible au refactor."""
    assert MAX_DF == 4


def test_seuil_max_df_ecarte_un_mot_devenu_repandu():
    """Le MEME couple, mesure deux fois : seul le seuil de rarete change le verdict.

    Le seul mot partage (`zalgo`) est rare et unique quand il n'apparait que dans
    ces deux cellules : containment 0.5. En ajoutant trois cellules qui le
    reprennent, il depasse MAX_DF, cesse d'etre « rare », et le containment tombe
    a 0 -- tandis que le Jaccard, qui ne depend pas du seuil, ne bouge pas. C'est
    le seuil qui est mesure, pas la formule.
    """
    pair = [md("alpha zalgo"), md("beta zalgo")]

    rare = overlap_metrics({"cells": pair}, 0, 1)
    assert rare["shared_rare_words"] == 1
    assert rare["rare_containment"] == 0.5
    assert rare["jaccard"] == 0.333

    repandu = overlap_metrics(
        {"cells": pair + [md("zalgo gamma"), md("zalgo delta"), md("zalgo epsilon")]}, 0, 1
    )
    assert repandu["shared_rare_words"] == 0
    assert repandu["rare_containment"] == 0.0
    assert repandu["jaccard"] == 0.333


def test_index_absolus_sur_carnet_mixte_md_et_code():
    """Un carnet mixte : les index restent ABSOLUS, pas relatifs aux cellules markdown.

    Tous les autres tests de metriques mesurent des carnets **entierement
    markdown**, ou index absolu == index markdown-relatif : une regression qui
    rendrait des index relatifs y resterait invisible (le couple demeure
    auto-coherent) et ne casserait que les carnets **mixtes** -- c'est-a-dire le
    corpus reel. Ici la premiere cellule est du CODE, donc les lectures sont en
    1 et 2 et les chiffres du meme couple doivent etre identiques a ceux mesures
    en 0 et 1 sur un carnet 100 % markdown.
    """
    findings = detect(nb(
        code("print(1)"),
        md("### Lecture du resultat\nConvergence."),
        md("### Analyse des resultats\nLe score atteint 0.94."),
    ))
    assert [f["cells"] for f in findings] == [[1, 2]]

    pair = [md("alpha zalgo"), md("beta zalgo")]
    tout_markdown = overlap_metrics({"cells": pair}, 0, 1)
    assert overlap_metrics({"cells": [code("print(1)"), *pair]}, 1, 2) == tout_markdown
    assert tout_markdown["rare_containment"] == 0.5


def test_recouvrement_nul_sur_vocabulaires_disjoints():
    metrics = overlap_metrics({"cells": [md("alpha zalgo"), md("beta quux")]}, 0, 1)
    assert metrics["jaccard"] == 0.0
    assert metrics["rare_containment"] == 0.0


def test_recouvrement_vide_ne_divise_pas_par_zero():
    """Deux cellules markdown sans mot plein : 0.0, pas une ZeroDivisionError."""
    metrics = overlap_metrics({"cells": [md("### Lecture"), md("### Analyse")]}, 0, 1)
    assert metrics["jaccard"] == 0.0
    assert metrics["rare_containment"] == 0.0


def test_cell_title_nettoie_les_marques_markdown():
    assert cell_title("## Lecture du resultat\nsuite") == "Lecture du resultat"
    assert cell_title("###  Analyse des resultats") == "Analyse des resultats"
    assert cell_title("\n\n### Lecture\nsuite") == "Lecture"


@pytest.mark.parametrize("title", [
    "### Lecture du resultat",
    "### Lecture chiffree du resultat",
    "### Analyse des resultats",
    "### Analyse",
])
def test_racines_d_interpretation_reconnues(title):
    assert is_interpretation_title(cell_title(title + "\nune lecture."))


@pytest.mark.parametrize("title", [
    "### Introduction",
    "### Mise en place du modele",
    "### Resultats",
    "### Discussion",
    "### Exercice 1",
])
def test_titres_non_interpretatifs_non_reconnus(title):
    assert not is_interpretation_title(cell_title(title + "\nune lecture."))


def test_named_second_cible_la_forme_chiffree():
    assert is_named_second(cell_title("### Lecture chiffree du resultat"))
    assert not is_named_second(cell_title("### Lecture du resultat"))


# --- 3 bis. Bornes connues, epinglees en xfail strict ------------------------






# --- 4. Interface CLI : 0 = clean, 1 = fichier illisible, 2 = findings --------


def _write(path, notebook):
    path.write_text(json.dumps(notebook, ensure_ascii=False), encoding="utf-8")
    return path


def test_cli_fichier_clean_rc0_et_affiche_clean(tmp_path, capsys):
    target = _write(tmp_path / "clean.ipynb", nb(
        code("print(1)"), md("### Lecture du resultat\nUne seule lecture.")))
    assert main([str(target)]) == 0
    assert capsys.readouterr().out.strip() == "clean"


def test_cli_le_recensement_ne_bloque_pas_mais_le_cliquet_bloque(tmp_path):
    """Sans `--fail-on-findings` l'organe recense (rc 0) ; avec, il bloque (rc 2)."""
    target = _write(tmp_path / "sale.ipynb", nb(
        md("### Lecture du resultat\nConvergence."),
        md("### Analyse de la sortie\nLe score atteint 0.94."),
    ))
    assert main([str(target)]) == 0
    assert main([str(target), "--fail-on-findings"]) == 2


def test_cli_json_rend_les_findings_structures(tmp_path, capsys):
    target = _write(tmp_path / "sale.ipynb", nb(
        md("### Lecture du resultat\nConvergence."),
        md("### Analyse de la sortie\nLe score atteint 0.94."),
    ))
    assert main([str(target), "--json"]) == 0
    rows = json.loads(capsys.readouterr().out)
    assert [r["type"] for r in rows] == ["generic_pair"]
    assert rows[0]["cells"] == [0, 1]
    assert "jaccard" in rows[0] and "rare_containment" in rows[0]


def test_cli_chemin_introuvable_rc1(tmp_path, capsys):
    assert main([str(tmp_path / "absent.ipynb")]) == 1
    assert "introuvable" in capsys.readouterr().err


DIRTY_PAIR = (md("### Lecture du resultat\nConvergence."),
              md("### Analyse de la sortie\nLe score atteint 0.94."))


def test_cli_dossier_compte_les_carnets_et_ignore_les_dossiers_exclus(tmp_path, capsys):
    """Les cinq dossiers exclus sont exclus -- et les carnets qu'ils contiennent AURAIENT mordu.

    Sans l'exclusion le total serait 6 : le chiffre mesure donc bien l'exclusion, pas
    une absence de finding.
    """
    _write(tmp_path / "ok.ipynb", nb(*DIRTY_PAIR))
    for excluded in (".ipynb_checkpoints", "_output", ".lake", "node_modules", "_peters"):
        dossier = tmp_path / excluded
        dossier.mkdir()
        _write(dossier / "sale.ipynb", nb(*DIRTY_PAIR))

    assert main([str(tmp_path)]) == 0
    out = capsys.readouterr().out
    assert "Total : 1" in out
    assert "Total : 6" not in out


def test_cli_dossier_avec_fail_on_findings_rc2(tmp_path):
    _write(tmp_path / "sale.ipynb", nb(*DIRTY_PAIR))
    assert main([str(tmp_path), "--fail-on-findings"]) == 2


# --- Repris de #16786, sans equivalent ici ------------------------------------


# =============================================================================
# Suite d'origine de l'organe (#16786), reprise VERBATIM -- cf en-tete.
# =============================================================================


def write_nb(path, nb: dict) -> None:
    import json
    path.write_text(json.dumps(nb), encoding="utf-8")


def test_named_split_user_pattern():
    nb = {"cells": [
        code("print(42)"),
        md("### Lecture\nLe classifieur distingue l'age du montant."),
        md("**Lecture chiffree** — le montant.\nL'age pese 0.37 et le montant 0.35, "
           "signes opposes : effet de correlation marginal."),
    ]}
    hits = detect(nb)
    assert len(hits) == 1
    h = hits[0]
    assert h["type"] == "named_split"
    assert h["cells"] == [1, 2]
    assert h["titles"][0].startswith("Lecture")
    assert "chiffree" in h["titles"][1]
    assert 0.0 <= h["jaccard"] <= 1.0
    assert h["shared_rare_words"] >= 1


def test_generic_pair_interpretation_titles():
    nb = {"cells": [
        md("### Lecture du resultat\nLa courbe converge apres 200 episodes."),
        md("### Analyse du modele\nLa courbe converge apres 200 episodes, "
           "le modele apprend la valeur."),
    ]}
    hits = detect(nb)
    assert [h["type"] for h in hits] == ["generic_pair"]


def test_separated_by_code_is_secondary():
    nb = {"cells": [
        md("### Lecture\nPremiere lecture du terrain."),
        code("df.head()"),
        md("### Lecture chiffree — les agregats\nSeconde lecture des agregats."),
    ]}
    hits = detect(nb)
    assert len(hits) == 1
    assert hits[0]["type"] == "separated_by_code"
    assert hits[0]["cells"] == [0, 2]


def test_clean_notebook_no_hit():
    nb = {"cells": [
        md("## Introduction\nLe contexte."),
        code("print('ok')"),
        md("### Lecture\nUne seule interpretation, pas de voisine."),
        md("## Conclusion\nEt suite du parcours."),
    ]}
    assert detect(nb) == []


def test_non_interpretation_consecutive_md_not_flagged():
    nb = {"cells": [
        md("### Exercice\nA vous de jouer."),
        md("### Indice\nPensez a la programmation dynamique."),
    ]}
    assert detect(nb) == []


def test_fp_control_different_signals_low_containment():
    """Deux lectures consecutives de signaux DIFFERENTS (temoin WS-00a) :
    le signal structurel reste (a instruire a l'oeil) mais C doit etre
    faible -- c'est la metrique qui evacue le faux positif du garde."""
    nb = {"cells": [
        md("### Lecture — Doppler\nLe chirp se dilate, la densite spectrale "
           "du signal doppler s'etale vers les basses frequences."),
        md("### Lecture — HeaviSine\nLa discontinuite du signal heavisine "
           "concentre l'energie sur les sauts brusques du champ."),
    ]}
    hits = detect(nb)
    assert [h["type"] for h in hits] == ["generic_pair"]
    assert hits[0]["rare_containment"] < 0.20


def test_cell_title_strips_markdown_noise():
    assert cell_title("### **Lecture chiffree — les agregats**") == \
        "Lecture chiffree — les agregats"
    assert cell_title("- `Lecture` du resultat") == "Lecture` du resultat"
    assert cell_title("") == ""


def test_directory_mode_findings_rc2_with_fail_on_findings(tmp_path, capsys):
    """Mode dossier : --fail-on-findings doit renvoyer 2 quand le dossier
    contient au moins un finding (reserve adjoint #16786 : le flag etait
    avale par scan_root, qui retournait toujours 0)."""
    write_nb(tmp_path / "notebook_a.ipynb", {"cells": [
        code("print(42)"),
        md("### Lecture\nLe classifieur distingue l'age du montant."),
        md("**Lecture chiffree** — le montant.\nL'age pese 0.37 et le montant 0.35."),
    ]})
    rc = main([str(tmp_path), "--fail-on-findings"])
    capsys.readouterr()
    assert rc == 2


def test_directory_mode_clean_rc0(tmp_path, capsys):
    """Mode dossier sans findings : rc 0 meme avec --fail-on-findings."""
    write_nb(tmp_path / "notebook_clean.ipynb", {"cells": [
        md("## Introduction\nLe contexte."),
        code("print('ok')"),
        md("### Lecture\nUne seule interpretation, pas de voisine."),
    ]})
    rc = main([str(tmp_path), "--fail-on-findings"])
    capsys.readouterr()
    assert rc == 0


# --- #17044 : un carnet illisible ne doit pas annuler le recensement ---------


def test_scan_dossier_ne_avorte_pas_sur_carnet_illisible(tmp_path, capsys):
    """#17044 : `scan_root` faisait `return 1` sur le premier carnet illisible.

    Un seul carnet corrompu annulait TOUT le recensement (rc=1, zero finding --
    pas seulement un recensement degrade), donc l'organe etait incablable en
    cliquet : n'importe quel carnet corrompu du depot rougissait toute PR, pour
    une raison sans rapport avec elle. Il doit desormais le rapporter et
    continuer.

    Le carnet illisible est place ENTRE deux carnets sains : la preuve que le
    scan continue est que celui qui le SUIT est quand meme recense.
    """
    write_nb(tmp_path / "a_sain.ipynb", {"cells": [
        md("## Introduction\nRien a signaler ici."),
        code("print('ok')"),
    ]})
    (tmp_path / "b_corrompu.ipynb").write_text(
        "{ ceci n'est pas du JSON", encoding="utf-8")
    write_nb(tmp_path / "c_scinde.ipynb", {"cells": [
        code("print(42)"),
        md("### Lecture\nLe classifieur distingue l'age du montant."),
        md("**Lecture chiffree** -- le montant.\nL'age pese 0.37."),
    ]})

    rc = main([str(tmp_path)])
    out, err = capsys.readouterr()

    assert rc == 0, "un carnet illisible ne doit pas faire rougir le recensement"
    assert "c_scinde" in out, "le carnet sain APRES le corrompu doit etre recense"
    assert "b_corrompu" in err, "le carnet saute doit etre nomme sur stderr"
    assert "illisible" in err, "le recensement doit se declarer PARTIEL"


def test_carnet_illisible_ne_masque_pas_un_finding(tmp_path, capsys):
    """Le carnet illisible ne doit ni avorter ni masquer un finding reel :
    avec --fail-on-findings, un vrai finding reste rc=2 (et non rc=1)."""
    (tmp_path / "a_corrompu.ipynb").write_text("not json at all", encoding="utf-8")
    write_nb(tmp_path / "b_scinde.ipynb", {"cells": [
        code("print(42)"),
        md("### Lecture\nLe classifieur distingue l'age du montant."),
        md("**Lecture chiffree** -- le montant.\nL'age pese 0.37."),
    ]})

    rc = main([str(tmp_path), "--fail-on-findings"])
    capsys.readouterr()
    assert rc == 2, "le cliquet doit encore mordre malgre un carnet illisible"


def test_fichier_illisible_rc1_sans_traceback(tmp_path, capsys):
    """Contrat documente : un fichier DESIGNE illisible rend rc=1. Il etait
    rendu par une JSONDecodeError non rattrapee (traceback jusqu'a
    l'interpreteur) : meme code, rendu proprement."""
    p = tmp_path / "corrompu.ipynb"
    p.write_text("{ pas du json", encoding="utf-8")

    rc = main([str(p)])
    out, err = capsys.readouterr()
    assert rc == 1
    assert "ERREUR lecture" in err
# --- #17134 : les deux bornes qui rendaient des familles entieres invisibles --


@pytest.mark.parametrize("title", [
    "### Interpretation",              # le titre nu -- forme dominante du corpus
    "### Interpretation des resultats",
    "### Interprétation",              # accentue : deaccent() le ramene a la meme racine
    "### Interprétation : prérequis",
    "### Interpretation — les ecarts",
    "### Interpretation:",
    "### Interpretations croisees",    # pluriel, sans espace apres la racine
])
def test_interpretation_est_reconnue(title):
    """#17134 borne (a) : le `\\b` apres `interpre` faisait echouer TOUTE la
    famille `Interpretation ...`, parce que la racine est un PREFIXE et non un
    mot entier. Mesure sur le corpus : 133 `generic_pair` dans 78 carnets
    etaient invisibles (plus 3 `separated_by_code`)."""
    assert is_interpretation_title(cell_title(title + "\nconvergence nette."))


@pytest.mark.parametrize("title", [
    "### Introduction",
    "### Resultats",
    "### Discussion",
    "### Exercice 1",
    "### Mise en place du modele",
    "### Comparaison des modeles",
])
def test_retrait_du_backslash_b_n_elargit_pas(title):
    """Le correctif retire la frontiere de mot : il ne doit PAS elargir le
    vocabulaire reconnu. Ces en-tetes ne sont pas des lectures."""
    assert not is_interpretation_title(cell_title(title + "\nDu texte."))


def test_racine_en_milieu_de_titre_non_reconnue():
    """Le match reste ancre en `^` : une racine au milieu d'un titre n'en fait
    pas un en-tete de lecture."""
    for title in ["### Une analyse du resultat", "### Notre interpretation du score",
                  "### La lecture des courbes"]:
        assert not is_interpretation_title(cell_title(title + "\nDu texte."))


def test_borne_a_bout_en_bout_paire_generique():
    """Les deux cellules de #17134 : deux `### Interpretation` consecutives."""
    nb = {"cells": [
        code("print(model.score)"),
        md("### Interpretation\nConvergence nette vers l'optimum."),
        md("### Interpretation\nLe score atteint 0.94, convergence nette."),
    ]}
    hits = detect(nb)
    assert [h["type"] for h in hits] == ["generic_pair"]
    assert hits[0]["cells"] == [1, 2]


def test_cell_title_traverse_la_ligne_de_separation():
    """#17134 borne (b) : `***` est non vide et ne porte aucun titre. La
    fonction s'y arretait et rendait "", donc la cellule entiere etait invisible
    meme quand son en-tete etait une lecture."""
    assert cell_title("***\n\n## Lecture du resultat") == "Lecture du resultat"
    assert cell_title("---\n### Analyse") == "Analyse"
    assert cell_title("***\n***\n\n### Lecture") == "Lecture"
    # Un titre qui suit la ligne de separation est bien reconnu comme lecture.
    assert is_interpretation_title(cell_title("***\n\n## Interpretation des ecarts"))
    # Et une cellule qui ne porte AUCUN titre rend toujours "" (contrat existant).
    assert cell_title("") == ""
    assert cell_title("***\n\n***") == ""


def test_borne_b_bout_en_bout_paire_generique():
    """Une cellule qui ouvre sur un separateur participe a la paire."""
    nb = {"cells": [
        md("***\n\n## Lecture du resultat\nLa courbe converge apres 200 episodes."),
        md("### Interprétation des ecarts\nLa courbe converge apres 200 episodes, "
           "et le modele apprend la valeur."),
    ]}
    hits = detect(nb)
    assert [h["type"] for h in hits] == ["generic_pair"]
    assert hits[0]["titles"][0] == "Lecture du resultat"


# =============================================================================
# Mode DIFF (#17464) : cellules markdown INSEREES qui violent la regle.
# =============================================================================

from check_split_reading_cells import (  # noqa: E402
    detect_added_readings,
    is_exercise_cell,
    is_exercise_statement,
    is_reading_or_prose,
    is_section_intro,
    cell_output_text,
)


def _exec(code_text, *, execution_count=1, outputs=None):
    """Cellule de code executee (ec=None != None et outputs donnes)."""
    return {
        "cell_type": "code",
        "source": [code_text],
        "outputs": outputs if outputs is not None else [
            {"name": "stdout", "output_type": "stream", "text": ["sortie"]}
        ],
        "execution_count": execution_count,
    }


def _stub_exercise(code_text="print('Exercice a completer')"):
    """Cellule d'exercice executee une fois (C.1 -- le message officiel).
    execution_count=1 (pas None), outputs=['Exercice a completer'].
    Pedagogiquement c'est un exercice : la nouvelle heuristique le detecte
    par son token de sortie, pas par son etat d'execution.
    """
    return {
        "cell_type": "code",
        "source": [code_text],
        "outputs": [{"name": "stdout", "output_type": "stream",
                     "text": ["Exercice a completer"]}],
        "execution_count": 1,
    }


def _todo_stub_unexec(code_text="# TODO: a completer\npass"):
    """Stub TODO jamais execute (cells legacy avant C.1 execution convention)."""
    return {
        "cell_type": "code",
        "source": [code_text],
        "outputs": [],
        "execution_count": None,
    }


# --- 5. Mode DIFF : les 3 buckets (#17464) -----------------------------------


def test_diff_sans_base_est_silencieux():
    """Sans --base, le mode DIFF ne produit aucun finding : la notion de
    'cellule ajoutee' n'a pas de sens. La PR sans base doit pouvoir etre
    scanee comme avant, sans declencher EXERCISE_READING a tort et partout.
    """
    head = nb(
        code("print(1)"),
        md("### Lecture du resultat\nUne seule lecture."),
        code("print(2)"),
    )
    assert detect_added_readings(head, None) == []


def test_diff_second_reading_apres_lecture_existante():
    """SECOND_READING : une lecture ajoutee derriere une lecture deja
    presente en base (la campagne #17021 multiplexait ce cas).
    """
    base = nb(
        code("print(1)"),
        md("### Lecture du resultat\nConvergence nette."),
    )
    head = nb(
        code("print(1)"),
        md("### Lecture du resultat\nConvergence nette."),
        md("### Lecture chiffree\nLe score atteint 0.94 en 40 iterations."),
    )
    findings = detect_added_readings(head, base)
    assert len(findings) == 1
    f = findings[0]
    assert f["type"] == "SECOND_READING"
    assert f["cells"] == [2]
    assert f["prev_role"] == "md"  # lecture existante en base, conservee dans head
    # next_role = BOUNDARY (la nouvelle lecture est en queue) ; le bucket
    # SECOND_READING mord par prev_role == "md" -- voir organ docstring.


def test_diff_reading_before_code_devant_sortie():
    """READING_BEFORE_CODE : une lecture ajoutee directement devant une
    cellule de code qui a une sortie (la lecture doit suivre, pas preceder).
    """
    base = nb(
        code("print(1)"),
    )
    head = nb(
        md("### Lecture introductive\nUne lecture qui parle avant le code."),
        code("print(1)"),
    )
    findings = detect_added_readings(head, base)
    assert len(findings) == 1
    f = findings[0]
    assert f["type"] == "READING_BEFORE_CODE"
    assert f["cells"] == [0]
    assert f["prev_role"] == "BOUNDARY"
    assert f["next_role"] == "code_with_output"


def test_diff_lecture_sous_code_devant_code_sans_exces_non_flaggee():
    """Decision #17044 (c.5877090210) : une lecture ajoutee directement SOUS un
    code execute est rattachee par ``_output_key_above`` a la sortie du dessus
    -- elle releve du compte par sortie, pas de la topologie. Devant le code
    SUIVANT mais sans exces de lecture sur la sortie du dessus : rien a
    signaler. Classe mesuree : cellule 8 d'Infer-08b (#18087), faux positif.
    """
    base = nb(
        code("print(1)"),
        code("print(2)"),
    )
    head = nb(
        code("print(1)"),
        md("### Analyse du resultat\nLa convergence est nette."),
        code("print(2)"),
    )
    assert detect_added_readings(head, base) == []


def test_diff_enonce_exercice_en_gras_ne_gonfle_pas_le_compte():
    """Regression mesuree sur #23439 (Z3-16c-Meal-Planner) : l'enonce
    d'exercice en GRAS (`**Exercice 1** -- ...`) n'est pas une lecture. Il ne
    doit donc pas gonfler le compte par sortie de la sortie qu'il precede --
    sinon la PREMIERE lecture ajoutee sous cette sortie est signalee
    SECOND_READING a tort. La forme en gras est employee par 111 carnets du
    depot (mesure au 30/10/2026) ; avant le correctif, elle echappait au
    carve-out #17777 (qui exigeait un titre markdown `## Exercice N`).
    """
    base = nb(
        code("print(1)"),
        md("## 3. Exercices"),
        md("**Exercice 1** -- forcer que le critere change."),
        code("# Exercice 1 (stub) : TODO"),
    )
    head = nb(
        code("print(1)"),
        md("### Lecture du resultat\nLa reponse est stable."),
        md("## 3. Exercices"),
        md("**Exercice 1** -- forcer que le critere change."),
        code("# Exercice 1 (stub) : TODO"),
    )
    assert detect_added_readings(head, base) == []


def test_diff_vraie_seconde_lecture_reste_signalee_apres_un_enonce():
    """Controle negatif du correctif : le carve-out ne doit pas blanchir une
    VRAIE seconde lecture. Deux lectures sous le meme code, avec un enonce
    d'exercice en gras entre les deux et son stub : la seconde reste signalee.
    """
    base = nb(
        code("print(1)"),
        md("### Lecture du resultat\nLa reponse est stable."),
        md("## 3. Exercices"),
        md("**Exercice 1** -- forcer que le critere change."),
        code("# Exercice 1 (stub) : TODO"),
    )
    head = nb(
        code("print(1)"),
        md("### Lecture du resultat\nLa reponse est stable."),
        md("### Lecture du resultat\nLa reponse est stable, relue en detail."),
        md("## 3. Exercices"),
        md("**Exercice 1** -- forcer que le critere change."),
        code("# Exercice 1 (stub) : TODO"),
    )
    findings = detect_added_readings(head, base)
    assert len(findings) == 1
    assert findings[0]["type"] == "SECOND_READING"


def test_diff_lecture_sous_code_avec_exces_rest_second_reading():
    """Meme topologie (prev = code execute, next = code), mais la sortie du
    dessus portait deja une lecture : l'ajout fait monter le compte ->
    SECOND_READING par le compte par sortie. Le bucket topologique ne dit plus
    READING_BEFORE_CODE pour une cellule qu'il rattache par ailleurs a la
    sortie du dessus (incoherence mesuree sur #17044).
    """
    base = nb(
        code("print(1)"),
        md("### Lecture\nPremiere lecture legitime."),
        code("print(2)"),
    )
    head = nb(
        code("print(1)"),
        md("### Lecture\nPremiere lecture legitime."),
        md("### Lecture chiffree\nDeuxieme lecture sur la meme sortie."),
        code("print(2)"),
    )
    findings = detect_added_readings(head, base)
    assert [f["type"] for f in findings] == ["SECOND_READING"]


def test_diff_lecture_sous_md_devant_code_rest_reading_before_code():
    """Controle negatif de la decision : sans code execute directement
    au-dessus (prev_role md), la lecture ajoutee devant un code execute RESTE
    READING_BEFORE_CODE -- la place canonique d'une lecture introductive
    n'a pas change.
    """
    base = nb(
        md("## 1. Contexte du banc"),
        code("print(1)"),
    )
    head = nb(
        md("## 1. Contexte du banc"),
        md("### Lecture introductive\nOn annonce le resultat avant le code."),
        code("print(1)"),
    )
    findings = detect_added_readings(head, base)
    assert len(findings) == 1
    assert findings[0]["type"] == "READING_BEFORE_CODE"


def test_diff_section_header_devant_code_non_flagge():
    """Carve-out #17777 etendu a READING_BEFORE_CODE : un en-tete de section
    (titre d'organisation, meme suivi de prose) qui introduit le code qui
    suit n'est pas une lecture. Classe mesuree sur #18050 : 3 FPs
    ``### 8.x R0N`` devant leur ``#check`` (SL-1b, cellules 27/33/36).
    """
    base = nb(
        code("#check Foo.bar"),
    )
    head = nb(
        md(
            "### 8.2 R02 — les parallélogrammes du grokking\n\n"
            "*Liu, Michaud & Tegmark, Towards Understanding Grokking: "
            "An Effective Theory of Emergence.* La conjecture porte sur les "
            "residus de la factorisation, verifies ici par un `#check` court."
        ),
        code("#check Foo.bar"),
    )
    assert detect_added_readings(head, base) == []


def test_diff_section_header_cache_interpretation_flagge():
    """Garde-fou : l'en-tete de section qui DISSIMULE une interpretation
    dans son corps reste signale (meme controle negatif que l'enonce
    d'exercice #17777).
    """
    base = nb(
        code("print(1)"),
    )
    head = nb(
        md("### 2. Tests statistiques\n\n### Analyse : la convergence est nette."),
        code("print(1)"),
    )
    findings = detect_added_readings(head, base)
    assert len(findings) == 1
    assert findings[0]["type"] == "READING_BEFORE_CODE"


def test_diff_section_header_citant_sortie_flagge():
    """Garde-fou : l'en-tete de section dont le corps CITE une sortie
    (« on observe... ») est une interpretation deguisee -- signalee.
    """
    base = nb(
        code("print(1)"),
    )
    head = nb(
        md("### 2. Resultats du banc\n\nOn observe un ecart net entre les deux modes."),
        code("print(1)"),
    )
    findings = detect_added_readings(head, base)
    assert len(findings) == 1
    assert findings[0]["type"] == "READING_BEFORE_CODE"


def test_diff_section_header_apres_stub_devant_code_non_flagge():
    """Carve-out #17777 etendu a EXERCISE_READING : l'en-tete qui ouvre la
    section suivante apres le stub d'exercice de la precedente, et qui
    introduit son propre code, n'est pas une lecture de l'exercice. Classe
    mesuree sur #18410 (ANALYSE-04, cellules 8 et 22) : exercice place apres
    le verdict de sa primitive, puis `## 2. Primitive 2` devant son code.
    """
    base = nb(
        _stub_exercise(),
        code("print(2)"),
    )
    head = nb(
        _stub_exercise(),
        md(
            "## 2. Primitive 2 — Decomposition projection / fibres\n\n"
            "### 2.1 Enonce\n\n"
            "Soient `X` une variable aleatoire et `Y` une variable obtenue "
            "par projection deterministe de `X` sur une partition."
        ),
        code("print(2)"),
    )
    assert detect_added_readings(head, base) == []


def test_diff_section_header_apres_stub_citant_sortie_flagge():
    """Garde-fou : apres un stub, l'en-tete dont le corps CITE une sortie
    reste une lecture d'exercice deguisee -- EXERCISE_READING.
    """
    base = nb(
        _stub_exercise(),
        code("print(2)"),
    )
    head = nb(
        _stub_exercise(),
        md("## 2. Resultats\n\nLa sortie ci-dessus montre que la valeur "
           "atteint 0.94, conforme a l'attendu de l'exercice."),
        code("print(2)"),
    )
    findings = detect_added_readings(head, base)
    assert len(findings) == 1
    assert findings[0]["type"] == "EXERCISE_READING"


def test_diff_section_header_entre_deux_stubs_flagge():
    """Garde-fou : entre deux stubs, l'en-tete n'introduit aucun code a
    sortie -- le carve-out ne s'ouvre pas (next_role exercise).
    """
    base = nb(
        _stub_exercise(),
        _stub_exercise("print('Exercice a completer') # 2"),
    )
    head = nb(
        _stub_exercise(),
        md(
            "## 2. Primitive 2 — Decomposition projection / fibres\n\n"
            "Soient `X` une variable aleatoire et `Y` une variable obtenue "
            "par projection deterministe de `X` sur une partition."
        ),
        _stub_exercise("print('Exercice a completer') # 2"),
    )
    findings = detect_added_readings(head, base)
    assert len(findings) == 1
    assert findings[0]["type"] == "EXERCISE_READING"


def test_diff_prose_non_titree_devant_code_flagge():
    """La prose non titree (> 80 chars) devant une sortie reste signalee :
    le carve-out ne s'ouvre que sur le TITRE, pas sur la longueur.
    """
    base = nb(
        code("print(1)"),
    )
    head = nb(
        md("Le modele converge tres vite ici et le score final depasse "
           "largement la base de reference sur ce jeu de donnees."),
        code("print(1)"),
    )
    findings = detect_added_readings(head, base)
    assert len(findings) == 1
    assert findings[0]["type"] == "READING_BEFORE_CODE"


def test_diff_exercise_reading_apres_stub_exec():
    """EXERCISE_READING : une lecture ajoutee juste apres un exercice.
    La nouvelle heuristique accepte l'exercice execute (sortie litterale
    'Exercice a completer') en plus du stub TODO non execute.
    """
    base = nb(
        _stub_exercise(),
    )
    head = nb(
        _stub_exercise(),
        md("### Lecture du resultat\nSortie attendue : 'Exercice a completer'."),
    )
    findings = detect_added_readings(head, base)
    assert len(findings) == 1
    f = findings[0]
    assert f["type"] == "EXERCISE_READING"
    assert f["cells"] == [1]
    assert f["prev_role"] == "exercise"
    assert f["next_role"] == "BOUNDARY"


def test_diff_exercise_reading_apres_stub_non_exec():
    """EXERCISE_READING sur stub TODO non execute aussi (legacy pre-C.1)."""
    base = nb(
        _todo_stub_unexec(),
    )
    head = nb(
        _todo_stub_unexec(),
        md("### Lecture du resultat\nA implementer par l'etudiant."),
    )
    findings = detect_added_readings(head, base)
    assert len(findings) == 1
    assert findings[0]["type"] == "EXERCISE_READING"


def test_diff_mute_si_cellule_ajoutee_ne_viole_pas():
    """Une cellule ajoutee entre une cellule de code et la FIN (boundary
    apres) ne viole rien : l'organe n'a pas a la signaler.
    """
    base = nb(
        code("print(1)"),
    )
    head = nb(
        code("print(1)"),
        md("### Conclusion\nUne derniere note hors lecture."),
    )
    # prev=code_with_output, next=BOUNDARY : aucun bucket ne matche
    assert detect_added_readings(head, base) == []


def test_conclusion_longue_apres_stub_est_structurelle():
    """Une `## Conclusion` (ou `## Ressources` / `## Plan`) substantielle placee
    APRES un exercice reste structurelle : le carve-out #17777 pose le
    discriminant « titre, pas longueur du corps » sur ``is_reading_or_prose``,
    et le bucket positionnel apres exercice doit faire de meme. Sinon toute
    conclusion de fin de carnet du gabarit canon (ex. carnet 06, corps 866
    chars) tombe en EXERCISE_READING -- faux positif mesure sur #18383.
    Controle negatif : un titre NON-liste (## Analyse detaillee) long apres un
    stub reste signale.
    """
    conclusion_longue = (
        "## Conclusion\n\nCe notebook a relie les trois niveaux du probleme. "
        "Le calcul : Euler-Maclaurin complexe donne zeta a 1e-11 pres. "
        "Le comptage suit Riemann-von Mangoldt. La statistique epouse Wigner. "
        * 3
    )
    base = nb(_stub_exercise())
    head = nb(
        _stub_exercise(),
        md(conclusion_longue),
        md("## Ressources\n\n- Serre, Cours d'arithmetique\n- Edwards."),
    )
    assert detect_added_readings(head, base) == []

    # Controle negatif : titre non-liste, corps long apres un stub -> lecture.
    head_neg = nb(
        _stub_exercise(),
        md("## Analyse detaillee\n\nLa sortie confirme 0.94 sur l'echantillon, "
           "tendance attendue, marge fine. " * 4),
    )
    findings_neg = detect_added_readings(head_neg, base)
    assert len(findings_neg) == 1
    assert findings_neg[0]["type"] == "EXERCISE_READING"


def test_titres_canoniques_de_fin_de_carnet_apres_stub_sont_structurels():
    """Les deux titres canoniques de la spec « finition de serie » (#19297) --
    ``## A retenir`` et ``## Verifiez votre comprehension`` -- sont des blocs de
    CLOTURE de carnet (recapitulatif, questions de comprehension), pas des
    lectures d'une sortie : les poser apres un stub d'exercice ne doit pas etre
    signale en EXERCISE_READING.

    Faux positif mesure : PR #25720 (Search-09d) -- le carnet se termine par un
    stub d'exercice et la spec IMPOSE que le carnet se termine par les trois
    blocs canoniques, dans cet ordre. Le carve-out #17777 pose deja le
    principe (« le discriminant est le TITRE, pas la longueur du corps ») : un
    titre de section reste structurel, quelle que soit la taille de son corps.

    Controle negatif : un titre NON-liste, long, apres un stub, reste signale.
    """
    base = nb(_stub_exercise())
    head = nb(
        _stub_exercise(),
        md("## À retenir\n\n- **Le `k` du theoreme est le degre des sommets.** "
           "Sur la famille `F` des 20 triplets, la disc：`3`. "
           "Le squelette de Beck-Fiala tient un `k` constant a 4."),
        md("## Vérifiez votre compréhension\n\n1. Sur la famille des 20 triplets ?"),
    )
    assert detect_added_readings(head, base) == []

    head_neg = nb(
        _stub_exercise(),
        md("## Analyse detaillee\n\nLa sortie confirme 0.94 sur l'echantillon, "
           "tendance attendue, marge fine. " * 4),
    )
    findings_neg = detect_added_readings(head_neg, base)
    assert len(findings_neg) == 1
    assert findings_neg[0]["type"] == "EXERCISE_READING"


def test_diff_mute_si_markdown_ajoute_apres_code_sans_markdown_en_base():
    """Une premiere lecture ajoutee juste apres une cellule de code qui
    n'avait PAS de markdown derriere en base n'est PAS une violation.
    Pedagogiquement c'est l'action recommandee : ajouter une
    interpretation a un resultat qui en manquait. La regle dit 'une sortie
    = au plus une lecture', pas 'une sortie = exactement une lecture'.
    """
    base = nb(
        code("print(1)"),
        code("print(2)"),
    )
    head = nb(
        code("print(1)"),
        code("print(2)"),
        md("### Lecture chiffree\nUne nouvelle lecture pour print(2)."),
    )
    # Le code print(2) (idx 1) en base n'etait suivi de rien -> muet.
    assert detect_added_readings(head, base) == []


def test_diff_mute_si_reecriture_au_meme_endroit_avec_meme_source():
    """Une PR qui REECRIT une lecture a la meme position et avec la meme
    source n'est PAS un ajout (le contenu etait deja la) : 0 finding.
    C'est le discriminant 'REWRITE same content' qui mord.
    """
    src = "### Lecture du resultat\nMeme formulation, version v2."
    base = nb(
        code("print(1)"),
        md(src),
    )
    head = nb(
        code("print(1)"),
        md(src),
    )
    # Pas d'ajout net : multiset diff = 0
    assert detect_added_readings(head, base) == []


def test_diff_exempte_reecriture_en_place_d_une_lecture():
    """Une PR qui REECRIT une lecture au meme slot mais avec un contenu
    different : pedagiquement c'est acceptable (l'organe n'a pas vocation a
    juger la qualite du contenu), mais le delta topologique EST un ajout
    (nouvelle prose). L'organe le signale comme SECOND_READING pour
    attirer l'attention -- le merge-gate coordonnateur tranche en lecture.

    CONTRAT SUPERSEDE PAR #17044 (ce test s'appelait
    ``test_diff_signale_reecriture_avec_nouveau_contenu``). Sous un
    detecteur ADVISORY, signaler la revision attirait l'attention sans rien
    bloquer. Sous un CLIQUET BLOQUANT, la meme regle rougit le geste que le
    mandat user PRESCRIT : « si on rajoute une lecture, on modifie le
    paragraphe de lecture existant ». Mesure firsthand sur #17028 (au
    merge-base) : les 2 findings de ce type etaient exactement deux revisions
    en place -- « ### Interpretation : PyGAD sur Rastrigin » devenu
    « ### Lecture** : PyGAD minimise... », meme slot. Le gate punissait le
    remede, ce pourquoi le discriminant topologique (meme position, deux
    lectures) les eteint.
    """
    base = nb(
        code("print(1)"),
        md("### Lecture du resultat\nAncienne formulation."),
    )
    head = nb(
        code("print(1)"),
        md("### Lecture du resultat\nNouvelle formulation, mieux redactigee."),
    )
    findings = detect_added_readings(head, base)
    # Multiset diff : +1 ajout (Nouvelle formulation), -1 retrait (Ancienne)
    # net = 0. Le discriminant 0 voit la cellule de base AU MEME SLOT, elle
    # aussi lecture -> REVISION, donc pas d'ajout : c'est la carve prescrite.
    # L'empilement reel -- une lecture qui arrive a un index ou la base n'en
    # portait pas -- reste rouge (test_cliquet_mord_si_la_lecture_arrive_APRES).
    assert findings == []


def test_diff_exempte_reecriture_en_place_d_une_cellule_sans_id_non_lecture():
    """#17747 -- revision en place d'une cellule markdown SANS id et NON
    classee lecture (titre « Exercice 3 ») : ce n'est pas un ajout.

    Mesure fondatrice (OR-tools-Stiegler, tranche SymbolicAI de #17498) : un
    simple echappement de `$` (``39,66 $`` -> ``39,66 \\$``) dans cette
    cellule suffisait a la faire passer pour un ajout -- les trois signaux
    REWRITE manquaient (source modifiee, pas d'id, pas deux lectures) -- et le
    cliquet rougissait le geste que le mandat user PRESCRIT : « si on rajoute
    une lecture, on modifie le paragraphe de lecture existant ».
    """
    base = nb(
        code("solver.Solve();"),
        md("### Exercice 3 : Analyse de sensibilite du regime optimal\n"
           "La solution optimale indique 5 aliments pour un cout de 39,66 $/an."),
    )
    head = nb(
        code("solver.Solve();"),
        md("### Exercice 3 : Analyse de sensibilite du regime optimal\n"
           "La solution optimale indique 5 aliments pour un cout de 39,66 \\$/an."),
    )
    assert detect_added_readings(head, base) == []


def test_diff_mord_si_l_empilement_remplace_le_slot_voisin():
    """Controle NEGATIF de #17747 : le signal de revision ne couvre QUE le
    slot qu'il occupe. Un empilement qui pousse une lecture la ou la base
    portait du code reste rouge, meme si la cellule du dessus a ete revisee
    en place dans la meme PR -- sinon le signal serait un robinet ouvert.
    """
    base = nb(
        code("print(1)"),
        md("### Analyse du resultat\nAncienne formulation."),
        code("print(2)"),
    )
    head = nb(
        code("print(1)"),
        md("### Analyse du resultat\nNouvelle formulation."),
        md("### Lecture chiffree : le score atteint 0.94"),
        code("print(2)"),
    )
    findings = detect_added_readings(head, base)
    # La revision du slot 1 est exemptee ; la lecture empilee au slot 2 (ou la
    # base portait du code) reste signalee.
    assert len(findings) == 1
    assert findings[0]["cells"] == [2]


def test_diff_mute_si_ordre_inchange_et_contenu_identique():
    """Une PR qui ne touche PAS au notebook ne signale rien (sanity check)."""
    base = head = nb(code("print(1)"))
    assert detect_added_readings(head, base) == []


def test_diff_compte_le_doublon_de_source_comme_une_seconde_lecture():
    """La meme cellule source 1 fois en base, 2 fois en head : le compte par
    sortie monte (1 -> 2), c'est un SECOND_READING (#17044, decision ai-01
    c.5836401913).

    Ce cas etait l'angle mort declare du mode diff : le multiset de sources ne
    voyait pas le doublon (la source existait deja en base), donc la cellule de
    tete repartait comme non ajoutee et le rapport etait MUET. Le compte par
    sortie ferme ce trou -- il ne diffe plus les sources, il compare le nombre
    de lectures rattachees a la meme sortie.

    Le VERDICT du cliquet, lui, ne change pas : les deux lectures titrees
    consecutives forment une paire (`detect`), donc ``head_total > base_total``
    rougissait deja ce carnet. Ce qui change est que le rapport designe
    desormais la cellule en cause au lieu de laisser un rouge sans constat.
    """
    src = "### Lecture doublee\nMeme source, deux positions."
    base = nb(code("print(1)"), md(src))
    head = nb(code("print(1)"), md(src), md(src))
    findings = detect_added_readings(head, base)
    assert [f["type"] for f in findings] == ["SECOND_READING"]
    assert findings[0]["cells"] == [1]
    # Mesure du verdict, sur le meme couple : la paire consecutive rougissait
    # deja ce carnet avant ce changement.
    assert len(detect(base)) == 0 and len(detect(head)) == 1


def test_diff_le_compte_par_sortie_prime_sur_la_topologie_positionnelle():
    """Une lecture ajoutee sous une sortie qui en portait deja est un
    SECOND_READING, MEME si sa place la fait ressembler a une lecture
    introductive (#17044, decision ai-01 c.5836401913).

    Le compte est la definition du constat, la topologie ne fait que le nommer.
    Sans cette primaute, la cellule posee devant la cellule de code SUIVANTE
    sortait en READING_BEFORE_CODE, et le constat retombait alors sur la
    **revision en place** qui l'accompagne -- designer comme le defaut le geste
    que le mandat prescrit.
    """
    base = nb(
        code("print(1)"),
        md("### Analyse du resultat\nAncienne formulation."),
        code("print(2)"),
    )
    head = nb(
        code("print(1)"),
        md("### Analyse du resultat\nNouvelle formulation."),
        md("### Lecture chiffree : le score atteint 0.94"),
        code("print(2)"),
    )
    findings = detect_added_readings(head, base)
    assert [f["type"] for f in findings] == ["SECOND_READING"]
    assert findings[0]["cells"] == [2]


def test_diff_une_fusion_n_absout_pas_une_lecture_ajoutee_ailleurs():
    """Critere 3 de la decision #17044 : compter PAR SORTIE, c'est ne pas
    blanchir toute la PR des qu'une de ses sorties a ete fusionnee.

    Deux sorties, deux gestes opposes : la premiere fusionne ses deux lectures
    (le remede prescrit -- doit rester VERTE), la seconde en gagne une (le
    defaut -- doit rester ROUGE). Un verdict par carnet, ou un discriminant par
    recouvrement de mots, confondrait les deux.
    """
    base = nb(
        code("print(1)"),
        md("### Lecture\nA1."),
        md("### Lecture chiffree\nA2."),
        md("## 4. Suite du parcours"),
        code("print(2)"),
        md("### Lecture\nB1."),
    )
    head = nb(
        code("print(1)"),
        md("### Lecture\nA1 et A2 fusionnes."),
        md("## 4. Suite du parcours"),
        code("print(2)"),
        md("### Lecture\nB1."),
        md("### Lecture chiffree\nB2 ajoutee."),
    )
    findings = detect_added_readings(head, base)
    # Rien sur la sortie 1 (compte 2 -> 1 : c'est la fusion), un constat nomme
    # sur la sortie 2 (compte 1 -> 2).
    assert [f["type"] for f in findings] == ["SECOND_READING"]
    assert findings[0]["cells"] == [5]


def test_diff_lecture_avant_exercice_est_reading_before_code():
    """Une lecture ajoutee juste avant un EXERCISE est 'READING_BEFORE_CODE'
    (le code est la, qu'il soit execute ou non). L'EXERCISE_READING ne
    survient QUE quand la lecture est APRES l'exercice, pas devant.
    """
    base = nb(_stub_exercise())
    head = nb(md("### Lecture introductive\nAvant l'exercice."), _stub_exercise())
    findings = detect_added_readings(head, base)
    assert len(findings) == 1
    assert findings[0]["type"] == "READING_BEFORE_CODE"


def test_is_exercise_cell_reconnait_stub_non_exec():
    """is_exercise_cell : un stub TODO sans sortie ni exec est exercice."""
    cell = _todo_stub_unexec()
    assert is_exercise_cell(cell) is True


def test_is_exercise_cell_reconnait_stub_avec_sortie_litterale():
    """is_exercise_cell : un exercice execute affichant 'Exercice a completer'
    est exercice malgre son execution_count. Le contrat C.1 dit qu'on execute
    le stub pour afficher le message : la cellule reste un exercice vide.
    """
    cell = _stub_exercise()
    assert is_exercise_cell(cell) is True


def test_is_exercise_cell_rejette_code_avec_sortie_utile():
    """Une cellule de code executee avec une sortie utile (mesure, plot, etc.)
    n'est PAS un exercice. Les jetons 'Exercice' / 'TODO' dans le source
    sont insuffisants si la sortie demontre un calcul abouti -- la cellule
    a execute son contenu, donc l'etudiant n'a plus rien a completer.
    """
    cell = _exec(
        "import time\nt = time.time()\nprint(f't={t:.3f}')",
        outputs=[{"name": "stdout", "output_type": "stream",
                  "text": ["t=0.123"]}],
    )
    assert is_exercise_cell(cell) is False


def test_is_exercise_cell_rejette_markdown():
    assert is_exercise_cell(md("### Exercice\nA vous.")) is False


def test_cell_output_text_aggrege_les_sorties():
    """cell_output_text concatene stdout + data text/plain de toutes les
    sorties d'une cellule."""
    cell = {
        "outputs": [
            {"text": ["ligne1\n"]},
            {"data": {"text/plain": ["ligne2"]}},
            {"name": "stderr", "output_type": "stream", "text": ["warn"]},
        ]
    }
    text = cell_output_text(cell)
    assert "ligne1" in text and "ligne2" in text and "warn" in text


# --- 5bis. Controle positif REEL : #17021 (App-01-NQueens-Python + App-14b) -----------
#
# Le ticket #17464 exige le controle positif "les deux notebooks de #17021,
# base 6d46b9c684~1 -> tete 6d46b9c684, doivent sortir en rouge".
# Les fixtures .ipynb ne sont pas versionnees ici (le depot de test ne les
# heberge pas). Le run direct sur le depot historique est documente dans le
# body de la PR via `python scripts/ci/check_17464_positive_control.py`.


# --- 5ter. Bornes connues (xfail strict) sur le mode DIFF ---------------------


@pytest.mark.xfail(
    strict=True,
    reason=(
        "Borne connue : la classification 'next_role = code_with_output' suppose "
        "que toute cellule de code non-exercice a une sortie utile. Si une "
        "cellule ajoutee est posee devant un code dont les sorties sont vides "
        "(par exemple un `del x ; y = x` qui ne capture rien), le mode la "
        "compte mal comme READING_BEFORE_CODE au lieu de ne pas signaler."
    ),
)
def test_diff_reading_before_code_ne_mord_pas_si_code_sans_sortie():
    """Une lecture ajoutee devant un code SANS sortie ne viole pas la regle
    (il n'y a rien a interpreter de toute facon)."""
    base = nb(code("x = 1  # no output"))
    head = nb(md("### Lecture\nUne note en preface."), code("x = 1  # no output"))
    # Le code n'a pas d'output -> is_exercise_cell = False (pas de marker)
    # mais il n'a pas non plus de sortie utile -> devrait etre ignore.
    assert detect_added_readings(head, base) == []


# --- 5quater. Carve-out #17777 : enonces d'exercice et titres de section ------
#
# Decision ai-01 2026-09-25, « option a, le carve-out d'organe » : le mode diff
# signalait deux formes canoniques du depot. Trois controles sont exiges par la
# decision -- un positif (le cas #17777, 11 findings -> 0) et deux negatifs qui
# DOIVENT rester rouges (deux lectures reelles empilees ; une interpretation
# deguisee sous un titre d'exercice). Le second volet de la decision -- un
# en-tete de section n'est pas une lecture deja presente -- est epingle plus bas.


def _enonce(n):
    """Enonce d'exercice, forme canonique du depot : un titre `## Exercice N`
    suivi d'un corps qui demande quelque chose a l'etudiant."""
    return md(
        f"## Exercice {n} : implémenter la variante\n\n"
        f"Implémentez la variante {n} et vérifiez que la valeur retournée "
        f"correspond au cas de référence décrit ci-dessus."
    )


def test_carveout_enonces_17777_donnent_zero_finding():
    """CONTROLE POSITIF (decision #17777) : la forme `enonce | stub` repetee --
    celle des trois carnets Oversight-Scaling-Laws -- ne produit aucun finding.

    Avant le carve-out, la meme forme donnait 11 findings : 9 EXERCISE_READING
    (l'enonce suit le stub precedent) et 3 READING_BEFORE_CODE (il precede son
    propre stub). Mesure firsthand au head `93ac0e5cd7` de #17777.
    """
    base = nb(code("print(1)"))
    head = nb(
        code("print(1)"),
        _enonce(1), _stub_exercise(),
        _enonce(2), _stub_exercise(),
        _enonce(3), _stub_exercise(),
    )
    assert detect_added_readings(head, base) == []


def test_carveout_enonce_isole_devant_son_stub():
    """L'enonce devant son propre stub, sans stub precedent : le bucket
    topologique d'origine le classait READING_BEFORE_CODE."""
    base = nb(_stub_exercise())
    head = nb(_enonce(1), _stub_exercise())
    assert detect_added_readings(head, base) == []


def test_carveout_enonce_en_anglais_jumeau_derive_20777():
    """Jumeau derive `_en` (#20777) : l'enonce traduit « ### Exercise N »
    adjacent a son stub est la MEME forme canonique du depot que
    « ### Exercice N » -- le carve-out #17777 doit le voir.

    Mesure fondatrice : re-rendu EN de 01-2-GPT-5-Image-Generation (PR
    #20777), enonces 2 et 3 rouges EXERCISE_READING (cellules 31/33) alors
    que le FR source porte la structure identique sur main, couverte par le
    carve-out (grandfathered pour lui). Le carnet `_en` etant derive, la
    seule voie honnete est l'organe, pas une retouche du jumeau.
    """
    def enonce_en(n):
        return md(
            f"### Exercise {n} : contextual alt text\n\n"
            f"Write one prompt per publication context and check each "
            f"text stays within the character limit."
        )
    base = nb(code("print(1)"))
    head = nb(
        code("print(1)"),
        enonce_en(1), _stub_exercise(),
        enonce_en(2), _stub_exercise(),
        enonce_en(3), _stub_exercise(),
    )
    assert detect_added_readings(head, base) == []


def test_carveout_anglais_interpretation_deguisee_reste_signalee():
    """Contrepartie du miroir anglais (#20777) : une interpretation deguisee
    sous un titre « ### Exercise » qui CITE une sortie reste signalee --
    les garde-fous du carve-out suivent l'ouverture du titre (decision
    #17777 : le controle negatif est partie du contrat)."""
    base = nb(_stub_exercise())
    head = nb(
        _stub_exercise(),
        md("### Exercise 2 : reading the result\n\nThe output above shows "
           "that the value reaches 0.94, confirming the expected trend."),
    )
    findings = detect_added_readings(head, base)
    assert len(findings) == 1
    assert findings[0]["type"] == "EXERCISE_READING"


def test_carveout_ne_couvre_pas_un_titre_de_section():
    """Le carve-out ne vise QUE les titres d'exercice : un titre d'organisation
    (`## Conclusion`) ajoute devant un stub reste signale. Sans ce garde-fou,
    elargir le carve-out a « toute md avant un stub » aurait suffi -- et aurait
    ouvert la porte aux transitions deguisees."""
    base = nb(_stub_exercise())
    head = nb(md("## Conclusion\nUne phrase de cloture."), _stub_exercise())
    findings = detect_added_readings(head, base)
    assert len(findings) == 1
    assert findings[0]["type"] == "READING_BEFORE_CODE"


def test_controle_negatif_interpretation_deguisee_sous_titre_exercice():
    """CONTROLE NEGATIF (decision #17777) : une interpretation deguisee sous un
    titre d'exercice -- une prose qui CITE une sortie -- reste signalee, meme
    adjacente a un stub. C'est le garde-fou de sortie du carve-out : le
    vocabulaire de l'interpretation (« la sortie ») n'est pas celui de
    l'enonce."""
    base = nb(_stub_exercise())
    head = nb(
        _stub_exercise(),
        md("## Exercice 2 : lecture du résultat\n\nLa sortie ci-dessus montre "
           "que la valeur atteint 0.94, ce qui confirme la tendance attendue."),
    )
    findings = detect_added_readings(head, base)
    assert len(findings) == 1
    assert findings[0]["type"] == "EXERCISE_READING"


def test_controle_negatif_interpretation_deguisee_devant_du_code():
    """Meme deguisement, mais devant une cellule de code a sortie : la
    topologie suffit deja (READING_BEFORE_CODE), et le carve-out ne doit pas
    l'eteindre -- la cellule n'est adjacente a aucun stub."""
    base = nb(code("print(1)"))
    head = nb(
        md("## Exercice 1 : lecture du résultat\n\nLa sortie ci-dessus montre "
           "que le total vaut 1, mesure."),
        code("print(1)"),
    )
    findings = detect_added_readings(head, base)
    assert len(findings) == 1
    assert findings[0]["type"] == "READING_BEFORE_CODE"


def test_controle_negatif_deux_lectures_reelles_empilees():
    """CONTROLE NEGATIF (decision #17777) : deux lectures reelles empilees
    apres une meme cellule de code restent signalees -- c'est le defaut nomme
    par le mandat #13410, et le carve-out ne doit pas l'absorber."""
    base = nb(code("print(1)"), md("### Lecture\nLe total vaut 1."))
    head = nb(
        code("print(1)"),
        md("### Lecture\nLe total vaut 1."),
        md("### Lecture chiffree\nLe total vaut 1, mesure sur 100 tirages."),
    )
    findings = detect_added_readings(head, base)
    assert len(findings) == 1
    assert findings[0]["type"] == "SECOND_READING"


def test_carveout_titre_de_section_n_est_pas_une_lecture_deja_presente():
    """Seconde moitie de la decision #17777 : `## 3. Bootstrap et IC95` suivi de
    paragraphes reste un TITRE DE SECTION. Un code suivi d'un titre de section
    n'a pas encore de lecture -- en ajouter une est le geste prescrit par le
    mandat, pas un doublonnage.

    Forme mesuree : Oversight-Scaling-Laws-Statistics-Python, cellules 7 et 13 de la
    tete de #17777. Le discriminant est le TITRE, pas la longueur du corps :
    la cellule de base de la 13 porte trois paragraphes de prose, et un
    discriminant par la longueur la laissait passer pour une lecture.

    La topologie compte : la lecture ajoutee est posee a un index ou la BASE
    porte du code, sinon le discriminant de reecriture en place (#17747) la
    reconnait comme une revision et le test ne prouverait rien.
    """
    section = md(
        "## 3. Bootstrap et IC95\n\nLes estimations ponctuelles se lisent sur "
        "l'echelle du probleme, et la section suivante en tire la consequence "
        "methodologique attendue par le protocole."
    )
    section2 = md("## 4. Meta-analyse\n\nLa prediction NSO se confronte ici a "
                  "l'observation Wargames sur le meme jeu de scenarios.")
    base = nb(code("print(1)"), section, code("print(2)"), section2)
    head = nb(
        code("print(1)"),
        md("### Lecture du résultat\nLe total vaut 1."),
        section,
        code("print(2)"),
        md("### Lecture chiffree\nLe total vaut 2, mesure sur 100 tirages."),
        section2,
    )
    assert detect_added_readings(head, base) == []


def test_carveout_lecture_reelle_en_base_compte_toujours():
    """Garde-fou du controle precedent : une VRAIE lecture en base (titre
    d'interpretation) compte toujours comme « lecture deja presente ». Le
    carve-out ne doit pas ouvrir la porte au doublonnage qu'il ignore."""
    base = nb(code("print(1)"), md("### Lecture\nLe total vaut 1."))
    head = nb(
        code("print(1)"),
        md("### Lecture du résultat\nLe total vaut 1."),
        md("### Lecture chiffree\nLe total vaut 1, mesure sur 100 tirages."),
    )
    findings = detect_added_readings(head, base)
    assert len(findings) == 1
    assert findings[0]["type"] == "SECOND_READING"


def test_carveout_paragraphe_sans_titre_compte_comme_lecture():
    """Un paragraphe NON TITRE sous un code est la signature de la campagne
    #13410 (prose ajoutee sans en-tete) : il compte comme lecture deja
    presente, meme si `is_reading_cell` ne le voit pas. Le carve-out du titre
    de section ne doit pas le blanchir au passage -- c'est la borne qui separe
    « le code n'avait pas de lecture » de « le code avait une prose »."""
    prose = "Le total vaut 1, et c'est le total attendu par la specification."
    base = nb(code("print(1)"), md("## 2. Tests\n\nUne section de base."),
              code("print(2)"), md(prose))
    head = nb(
        code("print(1)"),
        md("### Lecture du résultat\nLe total vaut 1."),
        md("## 2. Tests\n\nUne section de base."),
        code("print(2)"),
        md("### Lecture chiffree\nLe total vaut 2, mesure."),
        md(prose),
    )
    findings = detect_added_readings(head, base)
    assert len(findings) == 1
    assert findings[0]["type"] == "SECOND_READING"


# --- 4. Delta #17087 (rebase post-#17135) : les trois cas non couverts --------


def test_titres_reels_accentues_sont_reconnus():
    """Les carnets reels ecrivent « Lecture chiffrée du résultat » AVEC accents :
    deaccent() fait partie du chemin de detection, et toute la suite ci-dessus
    ne fabrique que des titres desaccentues -- le chemin accentue etait mort
    s'il regressait (delta #17087, non couvert par #17135)."""
    findings = detect(nb(
        md("### Lecture du résultat\nConvergence nette vers l'optimum."),
        md("### Lecture chiffrée du résultat\nLe score atteint 0.94 en 40 itérations."),
    ))
    assert len(findings) == 1
    assert findings[0]["type"] == "named_split"


def test_source_string_sans_liste_supportee():
    """nbformat admet ``source`` comme str OU liste de str. Les carnets ecrits
    a la main (et certains exports) laissent la forme str : le detecteur doit
    digerer les deux -- la suite existante ne fabrique que des listes."""
    a = {"cell_type": "markdown", "source": "### Lecture du resultat", "metadata": {}}
    b = {"cell_type": "markdown", "source": "### Lecture chiffree du resultat",
         "metadata": {}}
    findings = detect(nb(a, b))
    assert len(findings) == 1
    assert findings[0]["type"] == "named_split"


def test_convention_le_titre_compte_dans_la_mesure():
    """Corps disjoints ; le seul mot partage est le mot-TITRE « lecture »,
    present dans les deux sources. Jaccard = 1/8 = 0.125, containment des
    rares = 1/4 = 0.25. Epingle la convention : la mesure porte le titre,
    pas seulement le corps -- les bodies cites (#17040) citent ces chiffres."""
    a = md("### Lecture\nalpha beta gamma")
    b = md("### Lecture chiffree\ndelta epsilon zeta")
    findings = detect(nb(a, b))
    assert findings[0]["jaccard"] == 0.125
    assert findings[0]["rare_containment"] == 0.25


# --- 6. Cliquet #17044 : base vs PR ------------------------------------------
#
# Le cliquet ne juge QUE le delta : la dette heritee est grandfathered, et le
# remede prescrit (fusionner) ne doit jamais rougir -- « un gate qui punit le
# remede est pire que pas de gate ». Les trois mecanismes de faux positif
# mesures sur les 11 dernieres PR notebook mergees (3/11 avant correctif,
# 0/11 apres) sont epingles ci-dessous ; chacun est DECISIF : le retirer
# rallume le rouge qu'il eteint.

from check_split_reading_cells import (  # noqa: E402
    changed_notebook_pairs,
    ratchet_rows,
)

SCRIPT = str(Path(__file__).resolve().parents[1] / "notebook_tools"
             / "check_split_reading_cells.py")


def _run(repo, *args):
    out = subprocess.run(
        ["git", *args], cwd=str(repo), capture_output=True, text=True,
        encoding="utf-8", errors="replace", check=True,
    )
    return out.stdout.strip()


def _repo(tmp_path):
    """Depot git jetable : hooks et signature desarmes, fins de ligne fixes."""
    repo = tmp_path / "cliquet"
    repo.mkdir()
    _run(repo, "init", "-q")
    for k, v in (("user.email", "tests@localhost"), ("user.name", "tests"),
                 ("commit.gpgsign", "false"), ("core.hooksPath", "no-hooks"),
                 ("core.autocrlf", "false")):
        _run(repo, "config", k, v)
    return repo


def _commit(repo, files, message):
    """Ecrit ``files`` puis commite. Une valeur ``None`` SUPPRIME le chemin.

    La suppression est ce qui distingue un renommage d'un ajout : sans elle,
    l'ancien chemin survit dans l'arbre et git rend ``A`` (le test du
    renommage serait alors vacue).
    """
    for rel, payload in files.items():
        target = repo / rel
        if payload is None:
            target.unlink()
            continue
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(json.dumps(payload), encoding="utf-8")
    _run(repo, "add", "-A")
    _run(repo, "commit", "-q", "-m", message)
    return _run(repo, "rev-parse", "HEAD")


def _with_id(cell, cid):
    return {**cell, "id": cid}


NB = "MyIA.AI.Notebooks/Probas/Demo.ipynb"
CASCADE = nb(
    code("print(1)"),
    _with_id(md("### Lecture du resultat\nA"), "c1"),
    _with_id(md("### Analyse de la sortie\nB"), "c2"),
    _with_id(md("### Commentaire final\nC"), "c3"),
)


def test_cliquet_mord_sur_une_lecture_ajoutee(tmp_path):
    """End-to-end : premiere lecture en base, seconde empilee en tete -> rc=2.

    C'est le mandat user 2026-09-20 lui-meme (« on n'en ajoute jamais une
    seconde »), et la raison d'etre du passage advisory -> bloquant.
    """
    repo = _repo(tmp_path)
    base = _commit(repo, {NB: nb(
        code("print(1)"),
        _with_id(md("### Lecture du resultat\nConvergence nette."), "c1"),
    )}, "base")
    head = _commit(repo, {NB: nb(
        code("print(1)"),
        _with_id(md("### Lecture du resultat\nConvergence nette."), "c1"),
        md("### Lecture chiffree\nLe score atteint 0.94 en 40 iterations."),
    )}, "tete")
    rows = ratchet_rows(base, head, cwd=str(repo))
    assert [r["regressed"] for r in rows] == [True]
    assert rows[0]["base_total"] == 0 and rows[0]["head_total"] == 1
    proc = subprocess.run(
        [sys.executable, str(SCRIPT), "--base-ref", base, "--head", head,
         "--json", "--fail-on-findings"],
        cwd=str(repo), capture_output=True, text=True,
        encoding="utf-8", errors="replace",
    )
    assert proc.returncode == 2, proc.stdout + proc.stderr
    assert json.loads(proc.stdout)["regressed"] == 1


def test_cliquet_ne_rougit_pas_la_dette_heritee(tmp_path):
    """Critere 3 de #17044 : un carnet qui portait DEJA sa cascade reste vert.

    La PR ne touche que la cellule de code ; les trois lectures sont intactes.
    Un plancher absolu aurait rougi ici, et c'est ce qui avait motive
    l'advisory -- le cliquet leve l'objection sans renoncer au mandat.
    """
    repo = _repo(tmp_path)
    base = _commit(repo, {NB: CASCADE}, "base")
    head = _commit(repo, {NB: nb(
        code("print(42)"),
        _with_id(md("### Lecture du resultat\nA"), "c1"),
        _with_id(md("### Analyse de la sortie\nB"), "c2"),
        _with_id(md("### Commentaire final\nC"), "c3"),
    )}, "tete")
    (row,) = ratchet_rows(base, head, cwd=str(repo))
    assert row["regressed"] is False
    # 1 paire : « Lecture ... » + « Analyse de la sortie ... ». La troisieme
    # cellule (« Commentaire final ») n'est pas un en-tete d'interpretation --
    # un encart de conclusion ne forme pas de paire.
    assert row["base_total"] == row["head_total"] == 1


def test_cliquet_ne_punit_pas_la_fusion_d_une_cascade(tmp_path):
    """Mecanisme A (decalage d'index) -- mesure sur #17564 et #17553.

    La fusion CONSERVE la cellule (son id de base) et reecrit sa source ; une
    insertion au-dessus decale les index. Sous le discriminant d'origine
    (meme index ET meme source), la rewrite etait indiscernable d'un ajout, et
    le cliquet rougissait les DEUX PR de fusion -- exactement le remede
    prescrit par le mandat.

    La topologie est choisie pour que SEUL l'id tranche : la cellule de tete
    arrive au-dela de la base (le signal topologique ne peut pas mordre), et
    le code qu'elle suit existe en base, deja suivi d'une lecture -- sans le
    signal d'id, le discriminant « code_with_output » la classe en
    SECOND_READING et le test rougit (mesure : sans ce signal, #17564 rend
    2 carnets en regression).
    """
    repo = _repo(tmp_path)
    base = _commit(repo, {NB: nb(
        _with_id(code("print(2)"), "k1"),
        _with_id(md("### Lecture du resultat\nA"), "c1"),
    )}, "base")
    head = _commit(repo, {NB: nb(
        code("print(0.5)"),
        _with_id(code("print(2)"), "k1"),
        _with_id(md("### Lecture du resultat\nA et B fusionnes"), "c1"),
    )}, "tete")
    (row,) = ratchet_rows(base, head, cwd=str(repo))
    assert row["added"] == []
    assert row["regressed"] is False


def test_cliquet_ne_punit_pas_la_fusion_sans_ids(tmp_path):
    """Mecanisme C -- la meme fusion, sur un carnet SANS id de cellule.

    Le corpus en contient (les deux carnets du controle positif #17028 ont des
    cellules sans id), et la carve du mandat y restait punie : sans id, la
    revision en place n'etait reconnue que par « meme source », condition qui
    ne peut pas mordre sur une revision -- une source identique ne traverse
    jamais le diff de multiset. Le discriminant retenu est donc topologique :
    meme position, et les DEUX cellules sont des lectures.

    Mesure sur #17028 (au merge-base) : les 2 findings que ce signal eteint
    sont exactement deux revisions en place (« ### Interpretation : PyGAD sur
    Rastrigin » -> « ### Lecture** : PyGAD minimise... »), meme slot.
    """
    repo = _repo(tmp_path)
    base = _commit(repo, {NB: nb(
        code("print(1)"),
        md("### Interpretation : hill-climber vs AG"),
    )}, "base")
    head = _commit(repo, {NB: nb(
        code("print(1)"),
        md("### Lecture : le hill-climber echoue sur le piege"),
    )}, "tete")
    (row,) = ratchet_rows(base, head, cwd=str(repo))
    assert row["added"] == []
    assert row["regressed"] is False


def test_cliquet_mord_si_la_lecture_arrive_APRES(tmp_path):
    """Controle NEGATIF du mecanisme C : l'empilement reel reste rouge.

    La lecture empilee arrive a un index ou la base ne portait PAS de lecture
    (ou rien) : le signal topologique ne l'exempte donc pas. Sans ce controle,
    le mecanisme C pourrait etre un robinet ouvert -- il ne l'est pas.
    """
    repo = _repo(tmp_path)
    base = _commit(repo, {NB: nb(
        code("print(1)"),
        md("### Interpretation : hill-climber vs AG"),
    )}, "base")
    head = _commit(repo, {NB: nb(
        code("print(1)"),
        md("### Interpretation : hill-climber vs AG"),
        md("### Lecture chiffree : le score atteint 0.94"),
    )}, "tete")
    (row,) = ratchet_rows(base, head, cwd=str(repo))
    assert [f["type"] for f in row["added"]] == ["SECOND_READING"]
    assert row["regressed"] is True


def test_cliquet_exempte_un_encart_sans_code_execute_au_dessus(tmp_path):
    """Mecanisme B (banniere) -- mesure sur #17484.

    Une md qui suit une autre md dont le code amont n'a NI execution_count NI
    sortie n'est pas une lecture : il n'y a rien a lire. Sans le filtre, toute
    PR inserant un encart sous une cellule en echec (banniere « program is not
    installed ») rougissait.
    """
    repo = _repo(tmp_path)
    code_muet = {"cell_type": "code", "source": ["print(1)"],
                 "outputs": [], "execution_count": None}
    base = _commit(repo, {NB: nb(
        code_muet,
        _with_id(md("### Lecture du resultat\nA"), "c1"),
    )}, "base")
    head = _commit(repo, {NB: nb(
        code_muet,
        _with_id(md("### Lecture du resultat\nA"), "c1"),
        md("### Analyse de la sortie\nB"),
    )}, "tete")
    assert detect_added_readings(nb(
        code_muet,
        _with_id(md("### Lecture du resultat\nA"), "c1"),
        md("### Analyse de la sortie\nB"),
    ), nb(code_muet, _with_id(md("### Lecture du resultat\nA"), "c1"))) == []


def test_cliquet_renomme_lit_le_contenu_de_base(tmp_path):
    """Mecanisme C (renommage) : ``--name-status -M`` sort l'ANCIEN chemin.

    Lire la base au nouveau chemin rendrait None : base_total tomberait a 0 et
    TOUTES les paires du carnet renomme seraient vues comme ajoutees. Le test
    est decisif : sans la paire (ancien, nouveau), ce carnet rougit.
    """
    repo = _repo(tmp_path)
    base = _commit(repo, {NB: CASCADE}, "base")
    head = _commit(repo, {"MyIA.AI.Notebooks/Probas/Renomme.ipynb": CASCADE,
                          NB: None}, "renommage")
    pairs = changed_notebook_pairs(base, head, cwd=str(repo))
    assert pairs == [(NB, "MyIA.AI.Notebooks/Probas/Renomme.ipynb")]
    (row,) = ratchet_rows(base, head, cwd=str(repo))
    # Sans la paire (ancien, nouveau), la base serait illisible au nouveau
    # chemin -> base_total = 0 et head_total = 1 : le carnet renomme rougirait.
    assert row["base_total"] == row["head_total"] == 1
    assert row["regressed"] is False


def test_cliquet_base_irresoluble_rend_rc1(tmp_path):
    """Une base qui n'existe pas ne doit pas rendre un quitus muet.

    Rendre 0 sur une base irresoluble ferait passer la garde pour un verdict
    vert alors qu'elle n'a RIEN compare -- le fail-loud est la seule sortie
    honnete (meme contrat que le rc=1 du recensement).
    """
    repo = _repo(tmp_path)
    _commit(repo, {NB: CASCADE}, "base")
    assert ratchet_rows("refs/heads/inexistante", "HEAD", cwd=str(repo)) is None
    proc = subprocess.run(
        [sys.executable, str(SCRIPT), "--base-ref", "refs/heads/inexistante",
         "--head", "HEAD", "--fail-on-findings"],
        cwd=str(repo), capture_output=True, text=True,
        encoding="utf-8", errors="replace",
    )
    assert proc.returncode == 1
    assert "irresoluble" in (proc.stdout + proc.stderr)


def test_cliquet_exempte_la_convention_archive(tmp_path):
    """Renommage vers ``_archive/`` avec banniere tombstone : pas de ligne.

    La convention `_archive/` (docs/reference/_archive-convention.md) pose une
    banniere markdown en tete de chaque carnet archive : par construction elle
    precede une cellule code, ce qui declenche READING_BEFORE_CODE. Sans
    exemption, archiver un carnet rougirait le cliquet -- vecu #17721 sur
    ``Argument_Analysis_Agentic-0-init_agent.ipynb``. Controle decisif : sans
    le skip, ce renommage produit exactement une ligne regressed.
    """
    code_out = {"cell_type": "code", "source": ["# Parameters\nBATCH_MODE = \"true\"\n"],
                "outputs": [{"output_type": "stream", "name": "stdout",
                             "text": ["ok\n"]}], "execution_count": 1}
    archive_shape = nb(
        md("> **Archive (convention `_archive/`, 2026-09)**\n"
           "> - **Date d'archivage** : 2026-09-25\n"
           "> - **Verdict enregistre dans** le body de la PR d'archivage."),
        code_out,
    )
    repo = _repo(tmp_path)
    base = _commit(repo, {NB: nb(code("print(1)"))}, "base")
    head = _commit(repo, {
        "MyIA.AI.Notebooks/Probas/_archive/Demo.ipynb": archive_shape,
        NB: None,
    }, "archivage")
    # Sans l'exemption, la banniere tombstone rouge : une ligne regressed=True.
    assert ratchet_rows(base, head, cwd=str(repo)) == []
    proc = subprocess.run(
        [sys.executable, str(SCRIPT), "--base-ref", base, "--head", head,
         "--json", "--fail-on-findings"],
        cwd=str(repo), capture_output=True, text=True,
        encoding="utf-8", errors="replace",
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr
    assert json.loads(proc.stdout)["regressed"] == 0


# =============================================================================
# Carve-out meta-notes (#18606, decision ai-01 30/09 c.5916807033, voie 2) :
# tags de la liste fermee, cellules AJOUTEES seulement, exemption rendue,
# contre-exemples. Garde 4 de la decision : ces tests sont le contrat.
# =============================================================================

from check_split_reading_cells import (  # noqa: E402
    META_NOTICE_TAGS,
    meta_notice_tag,
)


def _md_tagged(text, tag):
    """Cellule markdown portant un tag de meta-note en metadata."""
    return {
        "cell_type": "markdown",
        "source": [text],
        "metadata": {"tags": [tag]},
        "id": "meta-1",
    }


def test_meta_notice_tag_liste_fermee():
    """Garde 1 : seuls les trois tags canoniques portent l'exemption."""
    for t in META_NOTICE_TAGS:
        assert meta_notice_tag({"metadata": {"tags": [t]}}) == t
    # hors liste : aucun effet, quelle que soit la casse ou la parente
    for t in ("note", "audit_notice", "Audit-Notice", "source", "meta"):
        assert meta_notice_tag({"metadata": {"tags": [t]}}) is None
    assert meta_notice_tag({"metadata": {}}) is None
    assert meta_notice_tag({}) is None


def test_meta_notice_exempte_une_lecture_ajoutee():
    """Le cas d'usage #18497/#18502 : une meta-note « Source » AJOUTEE sous
    une sortie qui avait deja sa lecture ne declenche plus SECOND_READING --
    et l'exemption est collectee pour le resume (garde 3).
    """
    base = nb(
        code("print(1)"),
        md("### Lecture du resultat\nConvergence nette."),
    )
    head = nb(
        code("print(1)"),
        md("### Lecture du resultat\nConvergence nette."),
        _md_tagged("**Source :** donnees CNIL 2024, exemptees de la regle "
                   "une-sortie-une-lecture.", "source-notice"),
    )
    exempted = []
    findings = detect_added_readings(head, base, exempted_out=exempted)
    assert findings == []
    assert len(exempted) == 1
    e = exempted[0]
    assert e["tag"] == "source-notice"
    assert e["cell_index"] == 2
    assert e["cell_id"] == "meta-1"
    assert e["src_first_120"].startswith("**Source :**")


def test_meta_notice_sans_tag_reste_signalee():
    """Contre-exemple garde 4 : la MEME cellule « Source » sans tag reste un
    SECOND_READING -- l'exemption porte sur le tag, pas sur le contenu.
    """
    base = nb(
        code("print(1)"),
        md("### Lecture du resultat\nConvergence nette."),
    )
    head = nb(
        code("print(1)"),
        md("### Lecture du resultat\nConvergence nette."),
        md("**Source :** donnees CNIL 2024."),
    )
    exempted = []
    findings = detect_added_readings(head, base, exempted_out=exempted)
    assert [f["type"] for f in findings] == ["SECOND_READING"]
    assert exempted == []


def test_meta_notice_sur_reecriture_n_exempte_pas():
    """Contre-exemple garde 4 : un tag pose sur une cellule REECRITE (id de
    base conserve, meme slot) ne blanchit rien -- et ne reduit pas le budget :
    la vraie addition non taggee a cote reste signalee.
    """
    base = nb(
        code("print(1)"),
        {"cell_type": "markdown",
         "source": ["### Lecture du resultat\nConvergence nette."],
         "metadata": {}, "id": "r1"},
    )
    head = nb(
        code("print(1)"),
        {"cell_type": "markdown",
         "source": ["### Lecture du resultat\nConvergence nette. "
                    "Details dans la note d'audit."],
         "metadata": {"tags": ["audit-notice"]}, "id": "r1"},
        md("### Lecture chiffree\nLe score atteint 0.94."),
    )
    exempted = []
    findings = detect_added_readings(head, base, exempted_out=exempted)
    # la cellule taggee est une REECRITURE (id r1 conserve) : pas d'exemption ;
    # l'ajout franc non tagge reste un SECOND_READING.
    assert exempted == []
    assert [f["type"] for f in findings] == ["SECOND_READING"]
    assert findings[0]["cells"] == [2]


def test_meta_notice_tag_hors_liste_sans_effet():
    """Contre-exemple garde 4 : un tag hors liste fermee n'exempte rien."""
    base = nb(
        code("print(1)"),
        md("### Lecture du resultat\nConvergence nette."),
    )
    head = nb(
        code("print(1)"),
        md("### Lecture du resultat\nConvergence nette."),
        _md_tagged("Note methodologique ajoutee.", "note"),
    )
    exempted = []
    findings = detect_added_readings(head, base, exempted_out=exempted)
    assert [f["type"] for f in findings] == ["SECOND_READING"]
    assert exempted == []


def test_meta_notice_exempte_reading_before_code():
    """Couverture du bucket positionnel : une meta-note AJOUTEE devant un
    code avec sortie est exemptee par tag (elle renvoie, elle n'introduit pas).
    """
    base = nb(code("print(1)"), code("print(2)"))
    head = nb(
        code("print(1)"),
        _md_tagged("**Verdict SOTA :** INTRINSIC, note en annexe.", "sota-notice"),
        code("print(2)"),
    )
    exempted = []
    findings = detect_added_readings(head, base, exempted_out=exempted)
    assert findings == []
    assert [e["tag"] for e in exempted] == ["sota-notice"]


def test_meta_notice_ne_deplace_pas_le_blame():
    """Garde budget : avec DEUX ajouts sous la meme sortie (un tagge, un non),
    l'exemption retire exactement UNE unite -- l'ajout non tagge reste
    signale, il ne herite pas de l'exemption de sa voisine.
    """
    base = nb(
        code("print(1)"),
        md("### Lecture du resultat\nConvergence nette."),
    )
    head = nb(
        code("print(1)"),
        md("### Lecture du resultat\nConvergence nette."),
        _md_tagged("**Source :** CNIL 2024.", "source-notice"),
        md("### Lecture chiffree\nLe score atteint 0.94."),
    )
    exempted = []
    findings = detect_added_readings(head, base, exempted_out=exempted)
    assert [f["type"] for f in findings] == ["SECOND_READING"]
    assert findings[0]["cells"] == [3]
    assert [e["cell_index"] for e in exempted] == [2]


def test_cli_ratchet_rend_les_exemptions_dans_le_resume(tmp_path):
    """Garde 3, bout en bout : le resume du check-run liste chaque cellule
    exemptee (tag, index, id) -- elle sort du compte bloquant, pas du regard.
    """
    NB_CLI = "MyIA.AI.Notebooks/Demo/Meta.ipynb"
    repo = _repo(tmp_path)
    base = _commit(repo, {NB_CLI: nb(
        code("print(1)"),
        md("### Lecture du resultat\nConvergence nette."),
    )}, "base")
    head = _commit(repo, {NB_CLI: nb(
        code("print(1)"),
        md("### Lecture du resultat\nConvergence nette."),
        _md_tagged("**Source :** CNIL 2024.", "source-notice"),
    )}, "meta-note taggee")
    proc = subprocess.run(
        [sys.executable, str(SCRIPT), "--base-ref", base, "--head", head,
         "--fail-on-findings"],
        cwd=str(repo), capture_output=True, text=True,
        encoding="utf-8", errors="replace",
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr
    assert "0 en regression" in proc.stdout
    assert "EXEMPT-source-notice" in proc.stdout
    assert "id=meta-1" in proc.stdout


# --- 6. Carve-out #23378 : exemple guide credite vs exercice ---------------
#
# La digestion des travaux etudiants (#15042) convertit l'exercice d'un
# etudiant en exemple guide credite : le titre de section porte
# `### Exemple ... (credite #PR)` et le code de l'etudiant est conserve
# VERBATIM -- en-tete `# Exercice N` compris. Le jeton « Exercice » est donc
# present par construction dans un exemple, et la lecture posee apres
# l'exemple etait signalee EXERCISE_READING (faux positif mesure sur #23378,
# instance reelle PR #23368, cellule 37 de RAG-01-Hands-On-Grounding-Python.ipynb).
#
# Les tests ci-dessous sont des CONTROLES POSITIFS ET NEGATIFS : chacun
# verifie qu'un cas continue de mordre, ou qu'un cas continue de ne pas
# mordre. Un carve-out sans controle negatif est une amnese.


def _credited_example_header(credit="#23248"):
    """En-tete markdown d'exemple guide CREDITE (forme canonique)."""
    return md(f"### Exemple guide 3 - Comparer deux modeles (credite {credit})\n\n"
              + "Le choix du modele d'embeddings change la qualite du retrieval.")


def _student_solution_verbatim():
    """Code etudiant conserve VERBATIM par la digestion : l'en-tete d'origine
    porte le jeton « Exercice », la cellule est executee et a des sorties.
    """
    return {
        "cell_type": "code",
        "source": ["# Exercice 3 - Changez de modele d'embeddings et comparez les scores.\n",
                   "MODELE_B = \"BAAI/bge-small-en-v1.5\"\n",
                   "client_b = QdrantClient(\":memory:\")\n",
                   "print(client_b.get_collections())"],
        "outputs": [{"name": "stdout", "output_type": "stream",
                     "text": ["Collections: 1"]}],
        "execution_count": 12,
    }


def _stub_exercise_lean():
    """Stub d'exercice signale par son JETON de source (`-- Exercice N` /
    `# TODO`), SANS aucune sortie « a completer ».

    C'est ce qui le distingue de `_stub_exercise` : la classification ne
    court-circuite PAS par la sortie litterale, elle depend du carve-out
    d'exemple credite -- donc de `_section_header`. C'est le cas reel du
    body (Lean-13 / Lean-16c) que le test negatif doit epingler.
    """
    return {
        "cell_type": "code",
        "source": ["-- Exercice 2 - un enonce a demontrer  # TODO\n"
                   "def preuve : Prop := sorry"],
        "outputs": [{"name": "stdout", "output_type": "stream",
                     "text": ["ok"]}],
        "execution_count": 1,
    }


def test_carveout_exemple_credite_nest_pas_signale_exercise_reading():
    """POSITIF : la lecture d'un exemple guide CREDITE n'est pas signalee.

    Instance reelle (#23368) : en-tete d'exemple credite, code etudiant
    verbatim (jeton « Exercice » conserve), lecture posee apres.
    """
    base = nb(
        md("### Exercice 1 - Un premier passage\n\nUn enonce."),
        _stub_exercise(),
    )
    head = nb(
        md("### Exercice 1 - Un premier passage\n\nUn enonce."),
        _stub_exercise(),
        _credited_example_header(),
        _student_solution_verbatim(),
        md("### Lecture du resultat : egalite sur les classements\n\n"
           + "Les deux collections contiennent les memes points."),
    )
    findings = detect_added_readings(head, base)
    assert [f["type"] for f in findings] == [], findings


def test_carveout_exercice_non_credite_reste_signale():
    """NEGATIF : un exemple SANS attribution reste un exercice.

    L'ATTRIBUTION est ce qui distingue l'exemple guide digere d'un simple
    `### Exemple` : sans elle, l'organe n'a rien qui dise le role du code.
    """
    base = nb(
        md("### Exercice 1 - Un premier passage\n\nUn enonce."),
        _stub_exercise(),
    )
    head = nb(
        md("### Exercice 1 - Un premier passage\n\nUn enonce."),
        _stub_exercise(),
        md("### Exemple guide 3 - Comparer deux modeles\n\nSans attribution."),
        _student_solution_verbatim(),
        md("### Lecture du resultat : egalite sur les classements\n\n"
           + "Les deux collections contiennent les memes points."),
    )
    findings = detect_added_readings(head, base)
    assert [f["type"] for f in findings] == ["EXERCISE_READING"], findings


def test_carveout_stub_sous_exercice_nest_pas_blanchi():
    """NEGATIF : le carve-out ne dispense pas le vrai stub d'exercice.

    Le role se lit dans l'en-tete ; sous `### Exercice N`, le code reste un
    exercice, meme si sa source porte le mot « Exercice ».
    """
    base = nb(
        md("### Exercice 1 - Un premier passage\n\nUn enonce."),
        _stub_exercise(),
    )
    head = nb(
        md("### Exercice 1 - Un premier passage\n\nUn enonce."),
        _stub_exercise(),
        md("### Exercice 2 - Un second passage\n\nUn enonce."),
        _student_solution_verbatim(),
        md("### Lecture du resultat : egalite sur les classements\n\n"
           + "Les deux collections contiennent les memes points."),
    )
    findings = detect_added_readings(head, base)
    assert [f["type"] for f in findings] == ["EXERCISE_READING"], findings


def test_carveout_sortie_litterale_inachevee_reste_exercice():
    """NEGATIF : le carve-out porte sur le JETON, pas sur le role pedagogique.

    Une cellule qui affiche « Exercice a completer » signale un travail NON
    acheve : elle reste un exercice, meme sous un en-tete d'exemple credite.
    """
    cells = [_credited_example_header(), _stub_exercise()]
    assert is_exercise_cell(cells[1], cells, 1) is True


def test_carveout_en_tete_credite_par_metadata():
    """POSITIF : l'attribution par metadata vaut comme l'attribution inline.

    Les deux formes sont acceptees par `check_credited_examples` ; le carve-out
    doit suivre la meme convention, sinon il depend du gout de l'auteur.
    """
    header = md("### Exemple guide 3 - Comparer deux modeles\n\nLe role du code.")
    header["metadata"] = {"credited_from": "#23248"}
    cells = [header, _student_solution_verbatim()]
    assert is_exercise_cell(cells[1], cells, 1) is False


from check_split_reading_cells import (  # noqa: E402
    _governing_header,
    _section_header,
)


def test_carveout_code_avant_titre_ne_rattache_pas():
    """REQUALIFIE (#23397) : deux regles cohabitent, aux perimetres clairs.

    - Regle de LIEN (`_governing_header`), intacte : une cellule de code
      ROMP le lien -- une cellule placee apres la deuxieme cellule de code
      d'une section n'est rattachee a AUCUN titre qui la precede.
    - Regle de SECTION (`_section_header`), perimetre du carve-out : une
      cellule de code n'interrompt PAS la remontee -- la deuxieme cellule
      de code d'un exemple CREDITE est blanchie comme la premiere.
    """
    cells = [
        _credited_example_header(),
        _student_solution_verbatim(),
        code("print('autre section')"),
        _student_solution_verbatim(),
    ]
    # Regle de lien : intacte -- le code rompt le lien, la cellule 3
    # n'est rattachee a aucun titre.
    assert _governing_header(cells, 3) is None
    # Regle de section : la section reste ouverte jusqu'au prochain TITRE
    # -- l'en-tete credite commande les deux cellules de code de l'exemple.
    assert _section_header(cells, 3) is cells[0]
    assert is_exercise_cell(cells[3], cells, 3) is False


def test_carveout_section_multi_code_credite_nest_pas_signale():
    """POSITIF (#23397) : un exemple CREDITE multi-code, bout en bout.

    La lecture posee apres la DEUXIEME cellule de code de l'exemple n'est
    pas signalee : les deux cellules de code sont sous l'en-tete credite
    (une cellule de code intermediaire ne ferme pas la section). Echee sous
    l'ancienne regle de lien : la deuxieme cellule etait hors carve-out et
    la lecture etait signalee EXERCISE_READING (le faux positif mesure sur
    le corpus : 15 cellules suivies d'une lecture).
    """
    base = nb(
        md("### Exercice 1 - Un premier passage\n\nUn enonce."),
        _stub_exercise(),
    )
    head = nb(
        md("### Exercice 1 - Un premier passage\n\nUn enonce."),
        _stub_exercise(),
        _credited_example_header(),
        _student_solution_verbatim(),
        code("print('deuxieme code de l'exemple')"),
        _student_solution_verbatim(),
        md("### Lecture du resultat : egalite sur les classements\n\n"
           + "Les deux collections contiennent les memes points."),
    )
    findings = detect_added_readings(head, base)
    assert [f["type"] for f in findings] == [], findings


def test_carveout_section_sans_credit_reste_exercice():
    """NEGATIF (#23397) : la regle de section SANS credit n'est pas un
    carve-out.

    La meme forme multi-code sous un `### Exemple` SANS attribution : la
    remontee est elargie de la meme facon, mais l'en-tete ne dit rien du
    role du code -- la deuxieme cellule de code reste classee « exercice »
    et la lecture posee apres elle est signalee.
    """
    base = nb(
        md("### Exercice 1 - Un premier passage\n\nUn enonce."),
        _stub_exercise(),
    )
    head = nb(
        md("### Exercice 1 - Un premier passage\n\nUn enonce."),
        _stub_exercise(),
        md("### Exemple guide 3 - Comparer deux modeles\n\nSans attribution."),
        _student_solution_verbatim(),
        code("print('deuxieme code')"),
        _student_solution_verbatim(),
        md("### Lecture du resultat : egalite sur les classements\n\n"
           + "Les deux collections contiennent les memes points."),
    )
    findings = detect_added_readings(head, base)
    assert [f["type"] for f in findings] == ["EXERCISE_READING"], findings


def test_carveout_exercice_apres_separateur_reste_exercice():
    """NEGATIF (#23397) : un TITRE d'exercice pose APRES un separateur `***`
    ferme la section -- le stub qui le suit reste classe « exercice ».

    C'est le cas reel du body (Lean-13-Kochen-Specker cell 37, Lean-16c-
    Conway cell 44) : la cellule markdown qui ouvre la section d'exercice
    porte `***` + ligne vide AVANT le `### Exercice ...`. L'ancienne regle
    (premiere ligne seulement) ne le voyait pas comme un titre ; la remontee
    de `_section_header` passait au-dessus et rattachait le stub a l'en-tete
    credite deux cellules plus haut. Le stub etait blanchi, et la mesure du
    body le comptait a tort dans les « gagnees ».
    """
    cells = [
        _credited_example_header(),
        _student_solution_verbatim(),
        md("***\n\n### Exercice 2 - Un second passage\n\nUn enonce."),
        _stub_exercise_lean(),
    ]
    # Le stub (cellule 3) est sous le TITRE d'exercice de la cellule 2, pas
    # sous l'en-tete credite de la cellule 0 : la section est fermee par le
    # titre pose apres le separateur.
    assert _section_header(cells, 3) is cells[2]
    assert is_exercise_cell(cells[3], cells, 3) is True


# --- Titres de TRANSITION de fin de carnet (CLOSING_NAV_TITLE_RE) -------------
#
# Surface mesuree sur la PR #24303 : la cellule de CLOTURE d'un carnet
# (`## Prochaines etapes` + liens de navigation vers le carnet suivant) ajoutee
# juste apres le stub du dernier exercice etait signalee EXERCISE_READING.
# La regle « l'etudiant ne verra pas la lecture tant qu'il n'a pas complete »
# ne s'applique pas a une cellule de NAVIGATION : elle ne commente aucune
# sortie, et la navigation de fin de carnet doit rester visible meme si
# l'exercice n'est pas fait.
#
# Les controles sont doubles : POSITIFS (la transition n'est pas signalee) et
# NEGATIFS (une lecture reste signalee, une PHRASE qui commence par le mot-cle
# n'est pas blanchie par raccourci).


def test_titre_prochaines_etapes_apres_exercice_n_est_pas_signale():
    """POSITIF : `## Prochaines etapes` apres un exercice n'est pas une lecture."""
    base = nb(
        _stub_exercise(),
    )
    head = nb(
        _stub_exercise(),
        md("## Prochaines etapes\n\nLe notebook suivant explore les "
           "dialogues argumentatifs multi-agents avec le module `agents.dialogues`.\n\n"
           "***\n\n**Navigation** : [Index](README.md) | [Suivant >>](Tweety-08-Python.ipynb)"),
    )
    assert detect_added_readings(head, base) == []


def test_titre_next_steps_apres_exercice_n_est_pas_signale():
    """POSITIF : le jumeau `_en` (`## Next steps`) suit la meme regle."""
    base = nb(
        _stub_exercise(),
    )
    head = nb(
        _stub_exercise(),
        md("## Next steps\n\nThe next notebook explores multi-agent argumentation "
           "dialogues with the `agents.dialogues` module."),
    )
    assert detect_added_readings(head, base) == []


def test_titre_navigation_apres_exercice_n_est_pas_signale():
    """POSITIF : `## Navigation` (section de liens) apres un exercice."""
    base = nb(
        _stub_exercise(),
    )
    head = nb(
        _stub_exercise(),
        md("## Navigation\n\n- [Precedent](Notebook-03-Python.ipynb) — le coeur du moteur\n"
           "- [Index](README.md)"),
    )
    assert detect_added_readings(head, base) == []


def test_titre_liens_apres_exercice_n_est_pas_signale():
    """POSITIF : `## Liens` (liste de references vers les autres carnets)."""
    base = nb(
        _stub_exercise(),
    )
    head = nb(
        _stub_exercise(),
        md("## Liens\n\n- [MGS-1 Introduction](MGS-01-Introduction-CSharp.ipynb) — le moteur autonome\n"
           "- [MGS-2 Composition](MGS-02-Composition-CSharp.ipynb) — les primitives"),
    )
    assert detect_added_readings(head, base) == []


def test_titre_numerote_prochaines_etapes_n_est_pas_signale():
    """POSITIF : la numerotation de section (`### 7.3 Prochaines etapes`) est tolerated."""
    base = nb(
        _stub_exercise(),
    )
    head = nb(
        _stub_exercise(),
        md("### 7.3 Prochaines etapes\n\nLe chapitre suivant traite du cout des "
           "operations de mutation sur les automates."),
    )
    assert detect_added_readings(head, base) == []


def test_phrase_commencant_par_navigation_reste_signalee():
    """NEGATIF : `## Navigation dans un graphe RDF` n'est PAS une transition.

    L'exemption est fondee sur un ANCRAGE COMPLET du titre : une section qui
    commence par le mot-cle mais qui parle d'autre chose reste une lecture.
    """
    base = nb(
        _stub_exercise(),
    )
    head = nb(
        _stub_exercise(),
        md("## Navigation dans un graphe RDF\n\nLe parcours du graphe part de la "
           "source et suit les aretes ; chaque saut ajoute un fait au contexte."),
    )
    findings = detect_added_readings(head, base)
    assert len(findings) == 1
    assert findings[0]["type"] == "EXERCISE_READING"


def test_lecture_apres_exercice_reste_signalee():
    """NEGATIF (garde-fou de non-regression) : une vraie lecture reste signalee.

    L'extension des titres de transition ne doit pas affaiblir la regle
    « l'etudiant ne verra pas la lecture tant qu'il n'a pas complete ».
    """
    base = nb(
        _todo_stub_unexec(),
    )
    head = nb(
        _todo_stub_unexec(),
        md("### Lecture du resultat\nSortie attendue : le rang de chaque argument "
           "une fois le classement probabiliste applique."),
    )
    findings = detect_added_readings(head, base)
    assert len(findings) == 1
    assert findings[0]["type"] == "EXERCISE_READING"


def test_resume_apres_exercice_reste_signale():
    """NEGATIF : `## Resume` n'est PAS dans la famille des transitions.

    Un recapitulatif peut etre un contenu que l'etudiant doit lire APRES
    l'exercice : il reste signale (perimetre volontairement laisse a
    l'arbitrage du coordinateur).
    """
    base = nb(
        _stub_exercise(),
    )
    head = nb(
        _stub_exercise(),
        md("## Resume\n\nLe classement probabiliste combine la force des arguments "
           "et la coherence du debat ; les deux termes se compensent."),
    )
    findings = detect_added_readings(head, base)
    assert len(findings) == 1
    assert findings[0]["type"] == "EXERCISE_READING"


# =============================================================================
# Carve-out prose de transition (#24164)
# =============================================================================
#
# Instance mesuree : PR #23840, `App-03-NurseScheduling-Python.ipynb`, 10 SECOND_READING
# sur des cellules qui ANNONCENT le code suivant. 2 separateurs `***` devant un
# titre de section, 8 libelles d'etape en gras. L'organe punissait le geste qu'il
# prescrit (poser la lecture demandee par « une sortie = une lecture »).

from check_split_reading_cells import is_step_transition  # noqa: E402


def test_transition_separateur_devant_titre():
    """POSITIF : `***` puis `## 2. ...` decore un titre, ce n'est pas une lecture."""
    assert is_step_transition(md("***\n\n## 2. Formulation du probleme")) is True
    assert is_step_transition(md("---\n\n### 3. Resultats")) is True
    assert is_step_transition(md("***")) is True


def test_transition_libelle_etape_en_gras():
    """POSITIF : les 8 formes mesurees sur #23840."""
    for label in (
        "**Etape 2 : contrainte de couverture (C1)**",
        "**Étape 3 : contrainte d'unicite (C2)**",
        "**Step 4: objective (C3)**",
        "**Partie 2 -- distribution de la charge**",
    ):
        assert is_step_transition(md(label)) is True, label


def test_transition_negative_separateur_suivi_de_prose():
    """NEGATIF : un `***` qui separe deux paragraphes reste de la prose."""
    assert is_step_transition(
        md("***\n\nLa distribution de la charge est desormais asimmee.")
    ) is False


def test_transition_negative_lecture_titree_reste_lecture():
    """NEGATIF : une lecture titree n'est jamais une transition, gras ou pas."""
    assert is_step_transition(
        md("### Lecture du resultat\n\n**Etape 2 : contrainte (C1)**")
    ) is False


def test_transition_negative_citation_de_sortie():
    """NEGATIF : un libelle d'etape qui cite une sortie commente le precedent."""
    assert is_step_transition(
        md("**Etape 2 : contrainte (C1)**\n\nComme le montre la sortie, 4.14 min.")
    ) is False


def test_transition_negative_interpretation_dissimulee():
    """NEGATIF : un titre d'interpretation dans le corps disqualifie le carve-out."""
    assert is_step_transition(
        md("**Etape 2 : contrainte (C1)**\n\n### Lecture du resultat\n\nOn observe 2 noeuds.")
    ) is False


def test_transition_negative_prose_grassee_quelconque():
    """NEGATIF (borne) : un gras qui n'est pas un libelle d'etape reste du texte.

    Le carve-out est volontairement etroit (#24164, option 2) : etendre a tout
    gras ferait d'un `**Resultat**` arbitraire un titre.
    """
    assert is_step_transition(md("**Remarque importante sur ce modele**")) is False


def test_transition_n_inflate_pas_le_compte_de_la_sortie_precedente():
    """BOUT EN BOUT : la transition n'est pas comptee comme lecture.

    Sans le carve-out, la cellule `***`+titre gonflait le compte de la sortie
    `print(1)` de 1 a 2, et la lecture legitime ajoutee ensuite etait tiree en
    SECOND_READING -- exactement le symptome de #23840.
    """
    base = nb(
        _exec("print(1)"),
        md("### Lecture du resultat\n\nUne seule lecture."),
    )
    head = nb(
        _exec("print(1)"),
        md("***\n\n## 2. Formulation du probleme"),
        md("### Lecture du resultat\n\nUne seule lecture."),
        _exec("print(2)"),
        md("### Lecture du resultat : la contrainte C1\n\nDeux noeuds couverts."),
    )
    findings = detect_added_readings(head, base)
    assert findings == [], [f["type"] for f in findings]


# =============================================================================
# #26602 : une ANCRE HTML seule precede le titre de l'enonce
# =============================================================================
#
# Une ancre (`<a id="exercice-2"></a>`) sert la navigation : elle ne porte
# AUCUN contenu. Or le carve-out #17777 teste la premiere ligne non vide --
# donc l'ancre, et non le titre. L'enonce legitime etait alors compte comme
# une lecture de la sortie voisine, et le `Split-reading ratchet` rougissait
# sur un enonce valide. Mesure du 14/11 : PR #26245 (`GameTheory-16i`,
# jumeau Python) -- 3 findings, tous de cette forme ; PR #26238
# (`GameTheory-09b`, jumeau Python) -- 1 finding de cette forme (la lecture
# voisine, enchainee sur un enonce non reconnu comme tel).


def test_enonce_avec_ancre_html_reconnu_comme_enonce():
    """POSITIF : l'ancre ne mange pas le titre. L'enonce adjacent a son stub
    reste un enonce, meme si une ancre precede son titre.
    """
    cells = [
        md('<a id="exercice-1"></a>\n\n### Exercice 1 -- forcer le critere.'),
        code("# Exercice 1 (stub) : TODO"),
    ]
    assert is_exercise_statement(cells[0], cells, 0) is True


def test_diff_enonce_avec_ancre_html_ne_gonfle_pas_le_compte():
    """BOUT EN BOUT (ratchet) : l'enonce precede de son ancre ne compte pas
    comme une lecture de la sortie du dessus -- sinon la premiere lecture
    ajoutee sous cette sortie est signalee SECOND_READING a tort.
    """
    base = nb(
        _exec("print(1)"),
        md("## 3. Exercices"),
        md('<a id="exercice-1"></a>\n\n### Exercice 1 -- forcer le critere.'),
        code("# Exercice 1 (stub) : TODO"),
    )
    head = nb(
        _exec("print(1)"),
        md("### Lecture du resultat\nLa reponse est stable."),
        md("## 3. Exercices"),
        md('<a id="exercice-1"></a>\n\n### Exercice 1 -- forcer le critere.'),
        code("# Exercice 1 (stub) : TODO"),
    )
    findings = detect_added_readings(head, base)
    assert findings == [], [f["type"] for f in findings]


def test_diff_ancre_html_ne_blanchit_pas_une_vraie_lecture():
    """NEGATIF : l'ancre ne blanchit QUE l'enonce d'exercice. Une VRAIE
    lecture precedee de la meme ancre reste signalee -- sinon le carve-out
    ouvrirait un trou : toute lecture ancree deviendrait invisible.
    """
    base = nb(
        _exec("print(1)"),
    )
    head = nb(
        md('<a id="lecture-1"></a>\n\n### Lecture du resultat\nLa reponse est stable.'),
        _exec("print(1)"),
    )
    findings = detect_added_readings(head, base)
    assert [f["type"] for f in findings] == ["READING_BEFORE_CODE"]


def test_enonce_avec_ancre_et_interpretation_dissimulee_n_est_pas_un_enonce():
    """NEGATIF (garde-fou #3 de #17777) : le saut des ancres n'ouvre pas le
    carve-out quand le corps de l'enonce cache une interpretation.
    """
    cells = [
        md('<a id="exercice-1"></a>\n\n### Exercice 1 -- forcer le critere.'
           '\n\n### Lecture : la reponse est stable.'),
        code("# Exercice 1 (stub) : TODO"),
    ]
    assert is_exercise_statement(cells[0], cells, 0) is False


def test_enonce_avec_ancre_citant_une_sortie_n_est_pas_un_enonce():
    """NEGATIF (garde-fou #4 de #17777) : citer une sortie disqualifie
    l'enonce, ancre ou pas.
    """
    cells = [
        md('<a id="exercice-1"></a>\n\n### Exercice 1 -- forcer le critere.'
           '\n\nOn observe une convergence nette sur la sortie.'),
        code("# Exercice 1 (stub) : TODO"),
    ]
    assert is_exercise_statement(cells[0], cells, 0) is False


def test_en_tete_de_section_avec_ancre_html_reconnu():
    """POSITIF : l'en-tete de section precede de son ancre reste un en-tete de
    section (le carve-out #17777 etendu a READING_BEFORE_CODE).
    """
    cells = [
        md('<a id="sec-2"></a>\n\n## 2. Tests statistiques\n\nUn paragraphe.'),
        code("print(1)"),
    ]
    assert is_section_intro(cells[0]) is True


def test_diff_en_tete_de_section_avec_ancre_html_non_flagge():
    """BOUT EN BOUT : un en-tete de section ancre devant son code n'est pas
    signale -- c'est la meme carve-out que sans ancre.
    """
    base = nb(
        code("#check Foo.bar"),
    )
    head = nb(
        md(
            '<a id="sec-8-2"></a>\n\n'
            "### 8.2 R02 — les parallélogrammes du grokking\n\n"
            "*Liu, Michaud & Tegmark, Towards Understanding Grokking: "
            "An Effective Theory of Emergence.* La conjecture porte sur les "
            "residus de la factorisation, verifies ici par un `#check` court."
        ),
        code("#check Foo.bar"),
    )
    assert detect_added_readings(head, base) == []


def test_cellule_d_ancre_seule_n_est_pas_une_lecture():
    """Une cellule qui ne porte qu'une ancre ne commente rien : ce n'est ni
    une lecture ni une prose.
    """
    assert is_reading_or_prose(md('<a id="exercice-1"></a>')) is False
