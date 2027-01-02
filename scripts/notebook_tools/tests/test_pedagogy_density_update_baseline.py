"""Tests for the incremental baseline update of scripts/notebook_tools/pedagogy_density.py.

#26762: rewriting the whole density baseline in one go mixes two decisions --
a VALUE change (a notebook whose prose/code ratio moved) and a SET change (a
notebook the baseline never keyed). The set change is a decision: 155 notebooks
were never under the ratchet, and admitting them "because the file was
rewritten" is not a measurement, it is an accident.

These tests pin the three behaviours the issue asks for:

* ``--only <paths>`` rewrites only the named keys; the others are carried
  over verbatim;
* keying a notebook the baseline never keyed requires an explicit
  ``--admit-unkeyed``;
* the write keeps the canonical (sorted) order, so a full run that changes no
  value produces a byte-identical file -- an EMPTY diff, not a churn of
  re-ordered lines.
"""

import json
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

import pedagogy_density as pd

import pytest

A_KEY = "MyIA.AI.Notebooks/Foo/A.ipynb"
B_KEY = "MyIA.AI.Notebooks/Foo/B.ipynb"
C_KEY = "MyIA.AI.Notebooks/Foo/C.ipynb"


def _notebook(markdown: str, code: str = "print(1)") -> str:
    """A minimal notebook whose density is ``len(markdown)`` (one code cell)."""
    return json.dumps({
        "cells": [
            {"cell_type": "markdown", "source": markdown.splitlines(keepends=True)},
            {"cell_type": "code", "source": code.splitlines(keepends=True)},
        ],
        "metadata": {},
        "nbformat": 4,
        "nbformat_minor": 5,
    })


def _write(root: Path, key: str, markdown: str, code: str = "print(1)") -> None:
    path = root / key
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(_notebook(markdown, code), encoding="utf-8")


@pytest.fixture
def baseline_file(tmp_path, monkeypatch):
    """A baseline file in a tmp_path, wired as the organ's :data:`BASELINE_FILE`.

    The CWD is moved to the tmp_path: the population keys are repo-relative
    paths, and the measurement reads them from the working directory.
    """
    monkeypatch.chdir(tmp_path)
    target = tmp_path / "pedagogy_density_baseline.json"
    monkeypatch.setattr(pd, "BASELINE_FILE", target)
    monkeypatch.setattr(pd, "BASELINE_FRAGMENTS_DIR",
                        target.with_name("pedagogy_density_baseline.d"))
    return target


@pytest.fixture
def population(monkeypatch):
    """Control the population of the organ (the tracked, density-judged set)."""

    def _set(keys):
        monkeypatch.setattr(pd, "_baseline_population", lambda: [Path(k) for k in keys])

    return _set


def _payload(baseline_file: Path) -> dict:
    return json.loads(baseline_file.read_text(encoding="utf-8"))


class TestFullRun:
    """The complete run: the keys already present are re-measured."""

    def test_fragment_unionne_sans_modifier_le_baseline_gele(
        self, baseline_file
    ):
        baseline_file.write_text(json.dumps({
            "metric": "prose_chars / code_cells",
            "count": 1,
            "notebooks": {A_KEY: 10.0, B_KEY: 20.0},
        }), encoding="utf-8")
        fragments = pd.BASELINE_FRAGMENTS_DIR
        fragments.mkdir()
        (fragments / "lane-a.json").write_text(json.dumps({
            "notebooks": {B_KEY: 22.0, "MyIA.AI.Notebooks/Foo/C.ipynb": 30.0},
        }), encoding="utf-8")
        (fragments / "lane-b.json").write_text(json.dumps({
            "notebooks": {"MyIA.AI.Notebooks/Foo/D.ipynb": 40.0},
        }), encoding="utf-8")

        merged = pd._read_baseline_payload()

        assert merged["notebooks"] == {
            A_KEY: 10.0, B_KEY: 22.0,
            "MyIA.AI.Notebooks/Foo/C.ipynb": 30.0,
            "MyIA.AI.Notebooks/Foo/D.ipynb": 40.0,
        }
        assert json.loads(baseline_file.read_text(encoding="utf-8"))["notebooks"] == {
            A_KEY: 10.0, B_KEY: 20.0}

    def test_fragment_malforme_echoue_ferme(self, baseline_file):
        # #30895 (revue du coordinateur) : un fragment mal forme est un
        # REFUS, pas une baseline vide. Rendre `{}` faisait lire l'organe
        # comme une baseline sans cle -- et l'ecriture reecrivait alors une
        # baseline amputee.
        baseline_file.write_text(json.dumps({"notebooks": {A_KEY: 10.0}}),
                                 encoding="utf-8")
        fragments = pd.BASELINE_FRAGMENTS_DIR
        fragments.mkdir()
        (fragments / "broken.json").write_text("{}", encoding="utf-8")

        with pytest.raises(pd.BaselineUnreadable):
            pd._read_baseline_payload()

    def test_le_controle_d_orphelins_refuse_un_fragment_malforme(self, baseline_file):
        baseline_file.write_text(json.dumps({"notebooks": {A_KEY: 10.0}}),
                                 encoding="utf-8")
        fragments = pd.BASELINE_FRAGMENTS_DIR
        fragments.mkdir()
        (fragments / "broken.json").write_text("{}", encoding="utf-8")

        assert pd._check_orphans() == 2

    def test_une_execution_sans_changement_de_valeur_rend_un_diff_nul(
        self, tmp_path, baseline_file, population
    ):
        _write(tmp_path, A_KEY, "# Titre\n")
        _write(tmp_path, B_KEY, "# Autre\n")
        population([A_KEY, B_KEY])

        assert pd._update_baseline(admit_unkeyed=True) == 0
        before = baseline_file.read_bytes()

        # Second run, nothing changed on disk: the file must come out
        # byte-identical (a null diff), which is the property the canonical
        # order buys.
        assert pd._update_baseline() == 0
        assert baseline_file.read_bytes() == before

    def test_le_mode_complet_n_admet_pas_les_carnets_jamais_keyes(
        self, tmp_path, baseline_file, population
    ):
        _write(tmp_path, A_KEY, "# Titre\n")
        _write(tmp_path, B_KEY, "# Autre\n")
        population([A_KEY])
        assert pd._update_baseline(admit_unkeyed=True) == 0

        # B joins the population without being keyed: it must stay out.
        population([A_KEY, B_KEY])
        assert pd._update_baseline() == 0

        payload = _payload(baseline_file)
        assert set(payload["notebooks"]) == {A_KEY}
        assert payload["count"] == 1

    def test_admit_unkeyed_admet_le_carnet_jamais_keye(
        self, tmp_path, baseline_file, population
    ):
        _write(tmp_path, A_KEY, "# Titre\n")
        _write(tmp_path, B_KEY, "# Autre\n")
        population([A_KEY])
        assert pd._update_baseline(admit_unkeyed=True) == 0
        population([A_KEY, B_KEY])

        assert pd._update_baseline(admit_unkeyed=True) == 0

        payload = _payload(baseline_file)
        assert set(payload["notebooks"]) == {A_KEY, B_KEY}
        assert payload["count"] == 2


class TestIncrementalRun:
    """``--only``: only the named keys are rewritten."""

    def test_le_mode_incremental_ne_reecrit_que_les_cles_nommees(
        self, tmp_path, baseline_file, population
    ):
        _write(tmp_path, A_KEY, "# Titre\n")
        _write(tmp_path, B_KEY, "# Autre\n")
        population([A_KEY, B_KEY])
        assert pd._update_baseline(admit_unkeyed=True) == 0
        old_b = _payload(baseline_file)["notebooks"][B_KEY]

        # B's prose grows: its density MOVES, but B was not named.
        _write(tmp_path, B_KEY, "# Autre\n\nUn paragraphe de plus.\n")
        assert pd._update_baseline(only=[A_KEY]) == 0

        payload = _payload(baseline_file)
        assert payload["notebooks"][B_KEY] == old_b

    def test_la_cle_nommee_est_bien_remesuree(
        self, tmp_path, baseline_file, population
    ):
        _write(tmp_path, A_KEY, "# Titre\n")
        population([A_KEY])
        assert pd._update_baseline(admit_unkeyed=True) == 0

        _write(tmp_path, A_KEY, "# Titre\n\nUn paragraphe de plus.\n")
        assert pd._update_baseline(only=[A_KEY]) == 0

        payload = _payload(baseline_file)
        expected = round(len("# Titre\n\nUn paragraphe de plus.\n") / 1, 3)
        assert payload["notebooks"][A_KEY] == expected

    def test_un_carnet_jamais_keye_exige_un_admit_unkeyed_explicite(
        self, tmp_path, baseline_file, population
    ):
        _write(tmp_path, A_KEY, "# Titre\n")
        _write(tmp_path, B_KEY, "# Autre\n")
        population([A_KEY])
        assert pd._update_baseline(admit_unkeyed=True) == 0
        before = baseline_file.read_bytes()
        population([A_KEY, B_KEY])

        assert pd._update_baseline(only=[B_KEY]) == 2
        assert baseline_file.read_bytes() == before

    def test_admit_unkeyed_admet_le_carnet_nomme(
        self, tmp_path, baseline_file, population
    ):
        _write(tmp_path, A_KEY, "# Titre\n")
        _write(tmp_path, B_KEY, "# Autre\n")
        population([A_KEY])
        assert pd._update_baseline(admit_unkeyed=True) == 0
        population([A_KEY, B_KEY])

        assert pd._update_baseline(only=[B_KEY], admit_unkeyed=True) == 0

        payload = _payload(baseline_file)
        assert B_KEY in payload["notebooks"]
        assert payload["notebooks"][B_KEY] == round(len("# Autre\n") / 1, 3)

    def test_un_chemin_hors_population_est_refuse(
        self, tmp_path, baseline_file, population
    ):
        _write(tmp_path, A_KEY, "# Titre\n")
        population([A_KEY])
        assert pd._update_baseline(admit_unkeyed=True) == 0
        before = baseline_file.read_bytes()

        assert pd._update_baseline(only=["MyIA.AI.Notebooks/Foo/ZZZ.ipynb"]) == 2
        assert baseline_file.read_bytes() == before

    def test_un_carnet_keye_et_devenu_ilisible_conserve_sa_valeur(
        self, tmp_path, baseline_file, population
    ):
        _write(tmp_path, A_KEY, "# Titre\n")
        population([A_KEY])
        assert pd._update_baseline(admit_unkeyed=True) == 0
        old_a = _payload(baseline_file)["notebooks"][A_KEY]

        (tmp_path / A_KEY).write_text("{ pas du json", encoding="utf-8")
        assert pd._update_baseline(only=[A_KEY]) == 0

        payload = _payload(baseline_file)
        assert payload["notebooks"][A_KEY] == old_a
        assert any(e["path"] == A_KEY for e in payload.get("unmeasured", []))


class TestFragmentWritePath:
    """#30895 (revue du coordinateur) : le chemin d'ecriture.

    Deux defauts, deux tests :

    * le fichier gele absorbait les fragments -- au premier fragment existant,
      le ``--update-baseline --only`` copiait les entrees du fragment dans le
      fichier gele, qui perdait son statut de gele ;
    * un fragment mal forme vidait la baseline au lieu de la faire refuser :
      ``--only X --admit-unkeyed`` reecrivait alors une baseline amputee des
      cles gelees.
    """

    def _fragment(self, payload: dict) -> Path:
        fragments = pd.BASELINE_FRAGMENTS_DIR
        fragments.mkdir(exist_ok=True)
        path = fragments / "lane-a.json"
        path.write_text(json.dumps(payload), encoding="utf-8")
        return path

    def test_le_fichier_gele_ne_boit_pas_les_fragments(
        self, tmp_path, baseline_file, population
    ):
        _write(tmp_path, A_KEY, "# Titre\n")
        population([A_KEY])
        assert pd._update_baseline(admit_unkeyed=True) == 0
        frozen_before = baseline_file.read_bytes()

        self._fragment({"notebooks": {C_KEY: 30.0}})

        # La valeur de A ne bouge pas : l'ecriture ne doit pas toucher le
        # fichier gele -- et surtout pas y faire entrer la cle du fragment.
        assert pd._update_baseline(only=[A_KEY]) == 0

        assert baseline_file.read_bytes() == frozen_before
        assert C_KEY not in _payload(baseline_file)["notebooks"]
        # et le fragment est toujours la, dans l'union
        assert C_KEY in pd._read_baseline_payload()["notebooks"]

    def test_la_valeur_d_une_cle_de_fragment_ecrit_dans_son_fragment(
        self, tmp_path, baseline_file, population
    ):
        _write(tmp_path, A_KEY, "# Titre\n")
        population([A_KEY])
        assert pd._update_baseline(admit_unkeyed=True) == 0

        fragment = self._fragment({"notebooks": {C_KEY: 10.0}})
        _write(tmp_path, C_KEY, "# C\n\nUn paragraphe de plus.\n")
        population([A_KEY, C_KEY])

        assert pd._update_baseline(only=[C_KEY]) == 0

        expected = round(len("# C\n\nUn paragraphe de plus.\n") / 1, 3)
        written = json.loads(fragment.read_text(encoding="utf-8"))
        assert written["notebooks"][C_KEY] == expected
        # la cle du fragment n'est pas entree dans le fichier gele
        assert C_KEY not in _payload(baseline_file)["notebooks"]

    def test_un_fragment_malforme_refuse_la_mise_a_jour(
        self, tmp_path, baseline_file, population
    ):
        _write(tmp_path, A_KEY, "# Titre\n")
        population([A_KEY])
        assert pd._update_baseline(admit_unkeyed=True) == 0
        before = baseline_file.read_bytes()

        self._fragment({})
        _write(tmp_path, A_KEY, "# Titre\n\nUn paragraphe de plus.\n")

        # Le refus vaut pour TOUS les appelants : rien n'est ecrit.
        assert pd._update_baseline(only=[A_KEY]) == 2
        assert baseline_file.read_bytes() == before


class TestCanonicalOrder:
    """The write keeps the canonical (sorted) order."""

    def test_les_cles_sont_ecrites_dans_l_ordre_canonique(
        self, tmp_path, baseline_file, population
    ):
        _write(tmp_path, A_KEY, "# Titre\n")
        _write(tmp_path, B_KEY, "# Autre\n")
        population([A_KEY, B_KEY])

        assert pd._update_baseline(admit_unkeyed=True) == 0

        keys = list(_payload(baseline_file)["notebooks"])
        assert keys == sorted(keys)

    def test_l_ecriture_trie_aussi_un_fichier_qui_ne_l_etait_pas(
        self, tmp_path, baseline_file, population
    ):
        # #29441 : le desordre n'entre pas par l'organe (il trie deja) mais par
        # les PRs de renommage, qui remplacent une cle sur place dans le JSON.
        # Une ecriture de l'organe doit remettre le fichier en ordre.
        _write(tmp_path, A_KEY, "# Titre\n")
        _write(tmp_path, B_KEY, "# Autre\n")
        population([A_KEY, B_KEY])
        unsorted_payload = {
            "_comment": "x",
            "metric": "prose_chars / code_cells",
            "count": 2,
            "notebooks": {B_KEY: 10.0, A_KEY: 20.0},
        }
        baseline_file.write_text(
            json.dumps(unsorted_payload, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8",
        )

        assert pd._update_baseline(only=[A_KEY]) == 0

        keys = list(_payload(baseline_file)["notebooks"])
        assert keys == [A_KEY, B_KEY]


def _committed_key_pairs() -> list:
    """Les paires (cle, valeur) du ``notebooks`` du baseline commite, SANS dedoublonnage.

    ``json.loads`` garde silencieusement la derniere valeur d'une cle repetee ;
    l'object_pairs_hook rend chaque occurrence, doublon compris.
    """
    text = pd.BASELINE_FILE.read_text(encoding="utf-8")
    return dict(json.loads(text, object_pairs_hook=list))["notebooks"]


class TestCommittedBaselineIsCanonical:
    """#29441 : le baseline commite est un canon -- cles triees, jamais repetees.

    L'organe trie a l'ecriture (voir ``TestCanonicalOrder``), donc un fichier
    desordonne sur ``main`` n'en vient pas : il vient d'une cle remplacee sur
    place dans le JSON par une PR de renommage, ou d'une resolution de conflit
    qui garde les deux cotes. Ce test refuse les deux, sur l'arbre que la CI
    teste (le ref de fusion de la PR), avant que le desordre n'atteigne ``main``.
    """

    def test_les_cles_du_baseline_commite_sont_triees(self):
        keys = [key for key, _value in _committed_key_pairs()]
        first = next(
            (i for i in range(len(keys) - 1) if keys[i] > keys[i + 1]), None
        )
        assert first is None, (
            "pedagogy_density_baseline.json : cles non triees "
            f"(premiere inversion a l'index {first} : {keys[first]!r} avant "
            f"{keys[first + 1]!r}). Une cle de carnet renomme ne se remplace pas "
            "sur place dans le JSON : partir du fichier de main (ancienne cle, "
            "valeur figee) et lancer python scripts/notebook_tools/pedagogy_density.py "
            "--update-baseline --move-key <ancien chemin> <nouveau chemin>, qui la "
            "deplace a sa place sans la re-mesurer ; si la cle a deja ete remplacee "
            "sur place, remettre le fichier de main d'abord. Pas --only : il "
            "re-mesure la valeur (le ratchet se re-ajuste) et, depuis le fichier "
            "de main, refuse le nouveau chemin comme jamais keye."
        )

    def test_aucune_cle_du_baseline_commite_n_est_repetee(self):
        pairs = _committed_key_pairs()
        repeated = sorted(key for key, n in Counter(k for k, _v in pairs).items() if n > 1)
        assert not repeated, (
            "pedagogy_density_baseline.json : cle(s) repetee(s) -- "
            + ", ".join(repeated)
            + ". Un lecteur JSON n'en garde qu'une : retirer la ligne en double."
        )

    def test_count_egale_le_nombre_de_cles_du_baseline_commite(self):
        pairs = _committed_key_pairs()
        text = pd.BASELINE_FILE.read_text(encoding="utf-8")
        assert json.loads(text)["count"] == len(pairs)


class TestMoveKeyRename:
    """#32047 : un renommage deplace la cle sans re-mesurer sa valeur."""

    NEW_KEY = "MyIA.AI.Notebooks/Foo/A-renamed.ipynb"

    def test_move_key_conserve_la_valeur_et_trie(self, baseline_file):
        baseline_file.write_text(json.dumps({
            "metric": "prose_chars / code_cells",
            "count": 2,
            "notebooks": {B_KEY: 20.0, A_KEY: 10.0},
        }), encoding="utf-8")

        assert pd._move_baseline_keys([(A_KEY, self.NEW_KEY)]) == 0

        payload = _payload(baseline_file)
        assert A_KEY not in payload["notebooks"]
        assert payload["notebooks"][self.NEW_KEY] == 10.0
        assert payload["notebooks"][B_KEY] == 20.0
        assert list(payload["notebooks"]) == sorted(payload["notebooks"])
        assert payload["count"] == 2

    def test_move_key_ne_remesure_pas(self, baseline_file, monkeypatch):
        baseline_file.write_text(json.dumps({"notebooks": {A_KEY: 10.0}}),
                                 encoding="utf-8")

        def _boom(_path):
            raise AssertionError("_measure ne doit pas etre appele en mode move-key")

        monkeypatch.setattr(pd, "_measure", _boom)
        assert pd._move_baseline_keys([(A_KEY, self.NEW_KEY)]) == 0
        assert _payload(baseline_file)["notebooks"] == {self.NEW_KEY: 10.0}

    def test_move_key_dans_le_fragment_proprietaire(self, baseline_file):
        baseline_file.write_text(json.dumps({
            "count": 1, "notebooks": {A_KEY: 10.0}}), encoding="utf-8")
        fragments = pd.BASELINE_FRAGMENTS_DIR
        fragments.mkdir()
        frag = fragments / "lane-a.json"
        frag.write_text(json.dumps({"notebooks": {B_KEY: 20.0}}), encoding="utf-8")

        assert pd._move_baseline_keys([(B_KEY, self.NEW_KEY)]) == 0

        assert _payload(baseline_file)["notebooks"] == {A_KEY: 10.0}
        assert json.loads(frag.read_text(encoding="utf-8"))["notebooks"] == {
            self.NEW_KEY: 20.0}

    def test_move_key_refuse_source_absente(self, baseline_file, capsys):
        baseline_file.write_text(json.dumps({"notebooks": {A_KEY: 10.0}}),
                                 encoding="utf-8")
        assert pd._move_baseline_keys([(B_KEY, self.NEW_KEY)]) == 2
        assert _payload(baseline_file)["notebooks"] == {A_KEY: 10.0}
        assert "absente" in capsys.readouterr().err

    def test_move_key_refuse_destination_deja_presente(self, baseline_file, capsys):
        baseline_file.write_text(json.dumps({
            "notebooks": {A_KEY: 10.0, B_KEY: 20.0}}), encoding="utf-8")
        assert pd._move_baseline_keys([(A_KEY, B_KEY)]) == 2
        assert _payload(baseline_file)["notebooks"] == {A_KEY: 10.0, B_KEY: 20.0}
        assert "deja presente" in capsys.readouterr().err

    def test_fins_de_ligne_crlf_preservees(self, baseline_file):
        payload = json.dumps({"notebooks": {A_KEY: 10.0, B_KEY: 20.0}},
                             indent=2, ensure_ascii=False) + "\n"
        baseline_file.write_bytes(payload.replace("\n", "\r\n").encode("utf-8"))

        assert pd._move_baseline_keys([(A_KEY, self.NEW_KEY)]) == 0

        raw = baseline_file.read_bytes()
        assert raw.count(b"\n") == raw.count(b"\r\n")
        assert b"\r\n" in raw
        assert self.NEW_KEY.encode() in raw

    def test_fins_de_ligne_lf_non_contaminees(self, baseline_file):
        payload = json.dumps({"notebooks": {A_KEY: 10.0}}, indent=2,
                             ensure_ascii=False) + "\n"
        baseline_file.write_bytes(payload.encode("utf-8"))

        assert pd._move_baseline_keys([(A_KEY, self.NEW_KEY)]) == 0

        raw = baseline_file.read_bytes()
        assert b"\r" not in raw

    def test_cli_move_key(self, baseline_file):
        baseline_file.write_text(json.dumps({"notebooks": {A_KEY: 10.0}}),
                                 encoding="utf-8")
        assert pd.main(["--update-baseline", "--move-key", A_KEY,
                        self.NEW_KEY]) == 0
        assert _payload(baseline_file)["notebooks"] == {self.NEW_KEY: 10.0}

    def test_move_key_hors_update_baseline_est_refuse(self, baseline_file):
        with pytest.raises(SystemExit):
            pd.main(["--move-key", A_KEY, self.NEW_KEY])

    def test_move_key_exclusif_de_only(self, baseline_file):
        with pytest.raises(SystemExit):
            pd.main(["--update-baseline", "--only", A_KEY,
                     "--move-key", A_KEY, self.NEW_KEY])


class TestDeleteKey:
    """#35111 : un carnet supprime perd sa cle sans re-mesure complete."""

    def test_delete_key_retire_la_cle_et_baisse_le_count(self, baseline_file):
        baseline_file.write_text(json.dumps({
            "metric": "prose_chars / code_cells",
            "count": 2,
            "notebooks": {A_KEY: 10.0, B_KEY: 20.0},
        }), encoding="utf-8")

        assert pd._delete_baseline_keys([A_KEY]) == 0

        payload = _payload(baseline_file)
        assert payload["notebooks"] == {B_KEY: 20.0}
        assert payload["count"] == 1

    def test_delete_key_ne_remesure_pas(self, baseline_file, monkeypatch):
        baseline_file.write_text(json.dumps({"notebooks": {A_KEY: 10.0}}),
                                 encoding="utf-8")

        def _boom(_path):
            raise AssertionError("_measure ne doit pas etre appele en mode delete-key")

        monkeypatch.setattr(pd, "_measure", _boom)
        assert pd._delete_baseline_keys([A_KEY]) == 0
        assert _payload(baseline_file)["notebooks"] == {}

    def test_delete_key_dans_le_fragment_proprietaire(self, baseline_file):
        baseline_file.write_text(json.dumps({
            "count": 1, "notebooks": {A_KEY: 10.0}}), encoding="utf-8")
        fragments = pd.BASELINE_FRAGMENTS_DIR
        fragments.mkdir()
        frag = fragments / "lane-a.json"
        frag.write_text(json.dumps({"notebooks": {B_KEY: 20.0}}), encoding="utf-8")

        assert pd._delete_baseline_keys([B_KEY]) == 0

        assert _payload(baseline_file)["notebooks"] == {A_KEY: 10.0}
        assert json.loads(frag.read_text(encoding="utf-8"))["notebooks"] == {}

    def test_delete_key_refuse_cle_absente(self, baseline_file, capsys):
        baseline_file.write_text(json.dumps({"notebooks": {A_KEY: 10.0}}),
                                 encoding="utf-8")
        assert pd._delete_baseline_keys([B_KEY]) == 2
        assert _payload(baseline_file)["notebooks"] == {A_KEY: 10.0}
        assert "absente" in capsys.readouterr().err

    def test_delete_key_refuse_doublon(self, baseline_file):
        baseline_file.write_text(json.dumps({"notebooks": {A_KEY: 10.0}}),
                                 encoding="utf-8")
        assert pd._delete_baseline_keys([A_KEY, A_KEY]) == 2
        assert _payload(baseline_file)["notebooks"] == {A_KEY: 10.0}

    def test_delete_key_retire_l_entree_unmeasured(self, baseline_file):
        baseline_file.write_text(json.dumps({
            "notebooks": {A_KEY: 10.0},
            "unmeasured": [{"path": A_KEY, "detail": "x"},
                           {"path": B_KEY, "detail": "y"}],
        }), encoding="utf-8")

        assert pd._delete_baseline_keys([A_KEY]) == 0

        payload = _payload(baseline_file)
        assert payload["notebooks"] == {}
        assert payload["unmeasured"] == [{"path": B_KEY, "detail": "y"}]

    def test_cli_delete_key(self, baseline_file):
        baseline_file.write_text(json.dumps({"notebooks": {A_KEY: 10.0}}),
                                 encoding="utf-8")
        assert pd.main(["--update-baseline", "--delete-key", A_KEY]) == 0
        assert _payload(baseline_file)["notebooks"] == {}

    def test_delete_key_hors_update_baseline_est_refuse(self, baseline_file):
        with pytest.raises(SystemExit):
            pd.main(["--delete-key", A_KEY])

    def test_delete_key_exclusif_de_only(self, baseline_file):
        with pytest.raises(SystemExit):
            pd.main(["--update-baseline", "--only", A_KEY, "--delete-key", A_KEY])


class TestCli:
    """The CLI surface of the two flags."""

    def test_le_cli_expose_only_et_admit_unkeyed(
        self, tmp_path, baseline_file, population, capsys
    ):
        _write(tmp_path, A_KEY, "# Titre\n")
        population([A_KEY])

        assert pd.main(["--update-baseline", "--admit-unkeyed"]) == 0
        assert A_KEY in _payload(baseline_file)["notebooks"]

    def test_only_hors_update_baseline_est_refuse(self, baseline_file):
        with pytest.raises(SystemExit):
            pd.main(["--only", A_KEY])

    def test_only_sans_chemin_est_refuse(self, baseline_file):
        with pytest.raises(SystemExit):
            pd.main(["--update-baseline", "--only"])
