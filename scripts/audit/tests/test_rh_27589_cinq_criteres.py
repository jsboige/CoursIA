"""Tests du script de mesure des cinq criteres de lecture (#27589).

Le script est le livrable technique distinct de la mesure (§11 du carnet
Riemann200 14) : ces tests gardent ses deux proprietes load-bearing —
les statuts sont DERIVES des marqueurs, et un incident d'entree sort en 2
plutot que de produire un rapport vide.
"""

from __future__ import annotations

import importlib.util
import itertools
import re
import tempfile
import time
from pathlib import Path

import pytest

SCRIPT = (Path(__file__).resolve().parents[1] / "rh_27589_cinq_criteres.py")


def _charger():
    spec = importlib.util.spec_from_file_location("rh_27589_cinq_criteres", SCRIPT)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


module = _charger()


def test_les_cinq_criteres_sont_declares():
    assert module.CRITERES == (
        "C1_rejeu_par_noyau",
        "C2_axiomes",
        "C3_sorry",
        "C4_enonce_publie",
        "C5_relecture",
    )
    assert set(module.LIBELLES) == set(module.CRITERES)


def test_le_statut_dune_source_vient_de_ses_marqueurs():
    assert module.statut_source([("by hand", 1, "atteste")]) == ("declare par la source", 1)
    assert module.statut_source([("consulted", 1, "consultation")]) == ("mentionne, sans relecture", 0)
    assert module.statut_source([]) == ("non etabli", 0)
    # Un marqueur incidental ne vaut pas etablissement : il se range a cote.
    assert module.statut_source([("only language model", 1, "incidental")]) == ("non etabli", 0)


def test_les_statuts_locaux_suivent_la_mesure():
    mesure_ok = {"cellules_executees": 4, "cellules_code": 4, "anomalies": 0,
                 "certificats": ["propext", "Quot.sound"], "commandes_axiomes": 3}
    lac_ok = {"sorry": 0, "axiomes": []}
    statuts = module.statuts_locaux(lac_ok, mesure_ok, hors_perimetre=True)
    assert statuts["C1_rejeu_par_noyau"] == "verifie par nous"
    assert statuts["C2_axiomes"] == "verifie par nous"
    assert statuts["C3_sorry"] == "verifie par nous"
    assert statuts["C4_enonce_publie"].startswith("hors perimetre")
    assert statuts["C5_relecture"].startswith("non etabli")

    lac_sorry = {"sorry": 2, "axiomes": []}
    mesure_partielle = dict(mesure_ok, cellules_executees=3)
    statuts = module.statuts_locaux(lac_sorry, mesure_partielle, hors_perimetre=False)
    assert statuts["C1_rejeu_par_noyau"] == "partiellement verifie"
    assert statuts["C3_sorry"] == "non verifie"
    assert statuts["C4_enonce_publie"] == "a verifier"


def test_mesure_lac_ignore_sorry_dans_un_commentaire(tmp_path):
    racine = tmp_path
    lac = racine / "MyIA.AI.Notebooks/SymbolicAI/Lean/Grothendieck/gkdim_lean"
    lac.mkdir(parents=True)
    (lac / "Commentaire.lean").write_text(
        "-- Le mot sorry dans ce commentaire ne signale pas de preuve admise.\\n"
        "theorem valide : True := by trivial\\n",
        encoding="utf-8",
    )

    mesure = module.mesure_lac(racine)

    assert mesure["sorry"] == 0


def test_un_repertoire_hors_depot_est_un_incident_entree():
    hors_depot = Path(tempfile.gettempdir()) / "zzz_hors_depot_27589"
    code = module.main(["--repo-root", str(hors_depot),
                        "--gisement", str(hors_depot / "gisement-absent")])
    assert code == 2


def test_le_motif_neperd_aucune_declaration_de_l_ancien_motif():
    """Le correctif de #31018 ne doit rien PERDRE.

    L'ancien motif (avant l'alerte CodeQL) et le nouveau sont compares sur
    une grille d'attributs, de modificateurs et de separateurs. Le nouveau
    ne perd **aucune** declaration que l'ancien reconnaissait, et il en
    reconnait une de plus : l'attribut colle au mot `axiom` sans blanc,
    que l'ancien refusait par accident de l'ambiguite du blanc partage.

    L'ancien motif est ici ecrit dans une forme SANS backtracking
    exponentiel. Ce n'est pas le motif historique qui est designe par
    l'alerte `py/redos` (alerte 166 du 07/12), c'est l'ambiguite du blanc
    PARTAGE : dans la forme historique, le `\\s*` de l'attribut precedait le
    `\\s+` du groupe dans la meme iteration, et le groupe repete rendait
    l'analyse exponentielle. Le blanc qui suit l'attribut est ici porte par
    le seul `\\s+` commun au groupe ; la langue reconnue est INCHANGEE (la
    forme historique exigeait de toute facon au moins un blanc apres
    l'attribut, son `\\s*` etant suivi d'un `\\s+` qui en reprenait au moins
    un), et la propriete qui distingue l'ancien motif du nouveau -- le
    refus de l'attribut colle -- est verifiee explicitement plus bas.
    """
    ancien = re.compile(
        r"\s*(?:(?:@\[[^\]]*\]|private|protected|noncomputable|partial|unsafe)\s+)*"
        r"axiom\s+([A-Za-z0-9_.]+)"
    )
    attributs = ("", "@[simp] ", "@[simp]", "@[simp]  ", "@[nolint foo] ", "@[a][b] ")
    modificateurs = ("", "private ", "protected ", "noncomputable ", "partial ", "unsafe ")
    separateurs = ("", "  ", "\t")
    noms = ("foo", "foo.bar", "Foo_1")
    perdus = []
    for attribut, modificateur, separateur, nom in itertools.product(
        attributs, modificateurs, separateurs, noms
    ):
        for prefixe in ("", "  ", "\t"):
            ligne = f"{prefixe}{attribut}{modificateur}{separateur}axiom {nom}"
            avant = ancien.match(ligne)
            apres = module.RE_AXIOME.match(ligne)
            nom_avant = avant.group(1) if avant else None
            nom_apres = apres.group(1) if apres else None
            assert nom_apres is not None or nom_avant is None, ligne
            if nom_avant is not None:
                assert nom_apres == nom_avant, ligne
            if nom_avant is None and nom_apres is not None:
                perdus.append(ligne)
    # La seule forme gagnee est l'attribut COLLE au token qui suit
    # (aucun blanc entre `]` et le token).
    assert all(re.search(r"\][^\s]", ligne) for ligne in perdus), perdus
    # La forme SANS backtracking reste bien l'ancien motif et pas un
    # motif plus permissif : elle refuse la forme collee, elle accepte
    # la forme espacee, et elle reconnait le nom declare.
    assert ancien.match("@[simp]axiom foo") is None
    assert ancien.match("@[simp] axiom foo").group(1) == "foo"
    assert ancien.match("  private axiom bar").group(1) == "bar"


def test_chaque_source_archivee_declare_son_empreinte():
    for nom, source in module.SOURCES_ARCHIVEES.items():
        assert len(source["sha256"]) == 64, nom
        assert source["octets"] > 0, nom
        assert set(source["marqueurs"]) == set(module.CRITERES), nom


def test_un_attribut_et_un_modificateur_ont_un_seul_axe_de_coupe():
    """Le temoin du correctif de la regex (#31018).

    L'ancien motif partageait le blanc entre l'attribut (`\\s*`) et le
    mot-cle (`\\s+` commun) : deux lectures possibles pour le meme blanc, et
    le groupe repete rendait l'analyse exponentielle. Separes, l'attribut
    et le mot-cle se coupent d'une seule facon.
    """
    assert module.axiome_de("@[simp] private axiom foo") == "foo"
    assert module.axiome_de("  @[simp] axiom bar") == "bar"
    assert module.axiome_de("private axiom baz") == "baz"
    assert module.axiome_de("@[simp] @[nolint] unsafe axiom qux") == "qux"
    assert module.axiome_de("axiom simple") == "simple"
    assert module.axiome_de("theorem t : True := by sorry") is None
    assert module.axiome_de("-- axiom dans un commentaire") is None


def test_une_ligne_pathologique_ne_declenche_pas_de_backtracking():
    """Le motif ne doit pas backtracker exponentiellement (alerte CodeQL
    « Inefficient regular expression », #31018) : 5 000 `@[] ` sur une
    seule ligne doivent etre traites en moins d'une seconde.

    Le test garde la PROPRIETE observable, il ne demontre pas un
    ralentissement mesure : l'alerte est STATIQUE (analyse du motif), et
    sur l'interpreteur de ce poste l'ancien motif etait deja rapide sur
    les formes mesurees. Le test interdit donc qu'une evolution future
    reintroduise la lenteur.
    """
    ligne = "@[] " * 5000
    depart = time.perf_counter()
    resultat = module.axiome_de(ligne)
    duree = time.perf_counter() - depart
    assert resultat is None
    assert duree < 1.0, f"{duree:.3f} s pour 5 000 attributs"


def test_l_organe_nomme_l_axiome_attribue(tmp_path):
    """Le temoin passe par le CHEMIN REEL : la mesure du lac trouve
    l'axiome d'une declaration attribuee et modifiee."""
    lac = tmp_path / "MyIA.AI.Notebooks/SymbolicAI/Lean/Grothendieck/gkdim_lean"
    lac.mkdir(parents=True)
    (lac / "Axiomes.lean").write_text(
        "@[simp] private axiom foo : True\n"
        "axiom bar : True\n",
        encoding="utf-8",
    )

    mesure = module.mesure_lac(tmp_path)

    assert mesure["axiomes"] == ["bar", "foo"]
