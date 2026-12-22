"""Jeu de conformance JTMS/ATMS : un contrat partage entre l'organe Python et le port C# natif.

Contrat (fille de l'EPIC #31611, dans la suite du capstone ICT) :

- l'organe Python ``ict.truth_maintenance`` (importe par le carnet Python
  ``ICT-Argumentation-TruthMaintenance-Python``) et le port C# **natif** du
  carnet jumeau ``ICT-Argumentation-TruthMaintenance-CSharp`` (classes
  ``JTMS``/``ATMS``/``Argumentation`` definies dans sa cellule 3, BCL seule)
  rejouent le MEME fichier ``fixtures/truth_maintenance_conformance.json`` :
  une suite d'operations par cas et les valeurs attendues.
- Les valeurs attendues sont MESUREES par l'organe Python, dont la fidelite a
  la source EPITA 1.4.1-JTMS (tete 487210fb) est etablie par execution
  differentielle. Les gates 1-6 de ``test_truth_maintenance.py`` rejouent ces
  litteraux ; ``test_ancre_aux_gates`` verifie que le fichier reste ancre sur
  eux (aucun litteral n'est recopie a la main).
- La section 6 du carnet C# lit ce fichier et echoue si un cas diverge ; la
  section 6 du carnet Python fait de meme avec l'organe.
- ``--update`` regenere le fichier ; ``--check`` (et ``test_fixture_frais``)
  echoue des que l'organe ne reproduit plus le fichier committe.
"""

from __future__ import annotations

import importlib.util
import json
import os
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
_ROOT = os.path.dirname(_HERE)
if _ROOT not in sys.path:
    sys.path.insert(0, _ROOT)

import pytest  # noqa: E402

from ict import argumentation as arg  # noqa: E402
from ict import truth_maintenance as tms  # noqa: E402

FIXTURE_PATH = os.path.join(_HERE, "fixtures", "truth_maintenance_conformance.json")
SCHEMA = "ict-truth-maintenance-conformance/v1"
PERP = tms.ATMS.CONTRADICTION

SIMPLE_BELIEFS = [
    {"in": ["A"], "out": [], "conclusion": "B"},
    {"in": ["B"], "out": ["C"], "conclusion": "D"},
    {"in": ["A"], "out": [], "conclusion": "C"},
    {"in": [], "out": ["B"], "conclusion": "C"},
    {"in": [], "out": ["A"], "conclusion": "B"},
]


# --------------------------------------------------------------------------- #
#  Definitions : operations seules, valeurs attendues mesurees ci-dessous      #
# --------------------------------------------------------------------------- #


def definitions_jtms():
    return [
        {
            "id": "simple-premisse-puis-retrait",
            "ops": [{"op": "justify", **j} for j in SIMPLE_BELIEFS]
            + [
                {"op": "premise", "name": "A", "value": True, "mesurer": ["table", "explain:D"]},
                {"op": "premise", "name": "A", "value": None, "mesurer": ["table", "explain:B"]},
            ],
            "final": ["table", "non_monotonic"],
        },
        {
            "id": "cycle-refus-de-mesurer",
            "ops": [
                {"op": "justify", "in": ["B"], "out": [], "conclusion": "A"},
                {"op": "justify", "in": ["A"], "out": [], "conclusion": "B"},
                {"op": "belief", "name": "C"},
                {"op": "premise", "name": "C", "value": True, "mesurer": ["table"]},
            ],
            "final": ["table", "non_monotonic"],
        },
        {
            "id": "justification-vide-soutien-inconditionnel",
            "ops": [
                {"op": "justify", "in": [], "out": [], "conclusion": "A", "mesurer": ["table", "explain:A"]},
            ],
            "final": ["table", "non_monotonic"],
        },
    ]


def definitions_atms():
    return [
        {
            "id": "environnements-et-nogood",
            "ops": [
                {"op": "assume", "name": "p"},
                {"op": "assume", "name": "q"},
                {"op": "node", "name": "x"},
                {"op": "node", "name": "y"},
                {"op": "node", "name": "z"},
                {"op": "justify", "in": ["p"], "out": [], "conclusion": "x"},
                {"op": "justify", "in": ["q", "x"], "out": [], "conclusion": "y"},
                {"op": "justify", "in": ["p", "q"], "out": [], "conclusion": PERP},
                {"op": "justify", "in": ["p"], "out": ["q"], "conclusion": "z"},
            ],
            "final": ["labels", "consistent"],
            "consistent": [["p", "q"], ["p"], ["q"], []],
        },
        {
            "id": "purge-retroactive",
            "ops": [
                {"op": "assume", "name": "p"},
                {"op": "assume", "name": "q"},
                {"op": "node", "name": "y"},
                {"op": "justify", "in": ["q", "p"], "out": [], "conclusion": "y", "mesurer": ["labels"]},
                {"op": "justify", "in": ["p", "q"], "out": [], "conclusion": PERP, "mesurer": ["labels"]},
            ],
            "final": ["labels"],
        },
    ]


def definitions_bridge():
    return [{"id": "tweety-attaques-comme-justifications", "final": ["labeling", "table"]}]


# --------------------------------------------------------------------------- #
#  Mesure par l'organe Python                                                  #
# --------------------------------------------------------------------------- #


def _canon_labels(a):
    """Etiquettes ATMS canoniques : {noeud: [[noms tries] tries]}."""
    return {
        name: sorted([sorted(env) for env in node.label])
        for name, node in a.nodes.items()
    }


def _observer_jtms(t, quoi):
    out = {}
    for q in quoi:
        if q == "table":
            out["expect_table"] = dict(t.status_table())
        elif q == "non_monotonic":
            out["expect_non_monotonic"] = {
                n: bool(b.non_monotonic) for n, b in t.beliefs.items()
            }
        elif q.startswith("explain:"):
            b = q.split(":", 1)[1]
            out.setdefault("expect_explain", {})[b] = t.explain_belief(b)
    return out


def rejouer_jtms(cas):
    t = tms.JTMS(strict=False)
    ops = []
    for op in cas["ops"]:
        kind = op["op"]
        if kind == "justify":
            t.add_justification(op["in"], op["out"], op["conclusion"])
        elif kind == "belief":
            t.add_belief(op["name"])
        elif kind == "premise":
            t.set_belief_validity(op["name"], op["value"])
        else:
            raise ValueError(kind)
        ops.append({**op, **_observer_jtms(t, op.get("mesurer", []))})
    return {"id": cas["id"], "ops": ops, **_observer_jtms(t, cas["final"])}


def _observer_atms(a, quoi, consistent):
    out = {}
    for q in quoi:
        if q == "labels":
            out["expect_labels"] = _canon_labels(a)
        elif q == "consistent":
            out["expect_consistent"] = [
                {"env": list(env), "consistent": a.is_consistent(env)} for env in consistent
            ]
    return out


def rejouer_atms(cas):
    a = tms.ATMS()
    ops = []
    for op in cas["ops"]:
        kind = op["op"]
        if kind == "assume":
            a.add_assumption(op["name"])
        elif kind == "node":
            a.add_node(op["name"])
        elif kind == "justify":
            a.add_justification(op["in"], op["out"], op["conclusion"])
        else:
            raise ValueError(kind)
        ops.append({**op, **_observer_atms(a, op.get("mesurer", []), [])})
    return {
        "id": cas["id"],
        "ops": ops,
        **_observer_atms(a, cas["final"], cas.get("consistent", [])),
    }


def rejouer_bridge(cas):
    af = arg.tweety_bird()
    labeling = arg.grounded_labeling(af)
    t = tms.JTMS(strict=False)
    for u, v in af.attacks:
        t.add_justification([f"arg{u}"], [], f"non-arg{v}")
    for i, lab in labeling.items():
        if lab == "in":
            t.add_belief(f"arg{i}")
            t.set_belief_validity(f"arg{i}", True)
    soutenus = sorted(n for n, v in t.status_table().items() if v is True and n.startswith("non-"))
    attendus = sorted({f"non-arg{v}" for u, v in af.attacks if labeling[u] == "in"})
    assert soutenus == attendus == ["non-arg1"], (soutenus, attendus)
    return {
        "id": cas["id"],
        "expect_labeling": [[str(k), v] for k, v in sorted(labeling.items())],
        "expect_table": dict(t.status_table()),
    }


def construire():
    return {
        "schema": SCHEMA,
        "notice": (
            "Jeu de conformance partage entre l'organe Python ict.truth_maintenance et le "
            "port C# natif du carnet ICT-Argumentation-TruthMaintenance-CSharp. Les operations "
            "sont rejouees a l'identique par les deux implementations ; les valeurs attendues "
            "sont mesurees par l'organe Python, dont la fidelite a la source EPITA 1.4.1-JTMS "
            "(tete 487210fb) est prouvee par execution differentielle. Les tables se comparent "
            "comme des applications (l'ordre des cles n'est pas une donnee). Regeneration : "
            "python ict/tests/test_truth_maintenance_conformance.py --update."
        ),
        "jtms": [rejouer_jtms(c) for c in definitions_jtms()],
        "atms": [rejouer_atms(c) for c in definitions_atms()],
        "bridge": [rejouer_bridge(c) for c in definitions_bridge()],
    }


# --------------------------------------------------------------------------- #
#  Serialisation canonique (meme format que le fichier committe, par les deux)  #
# --------------------------------------------------------------------------- #


def _scalaire(v):
    return not isinstance(v, (dict, list))


def serialiser_doc(v, niveau=0):
    pad = "  " * niveau
    pad2 = "  " * (niveau + 1)
    if isinstance(v, dict):
        if not v:
            return "{}"
        if all(_scalaire(x) for x in v.values()):
            court = "{ " + ", ".join(f"{json.dumps(k, ensure_ascii=False)}: {serialiser_doc(x)}" for k, x in v.items()) + " }"
            if len(court) <= 110:
                return court
        lignes = [f"{pad2}{json.dumps(k, ensure_ascii=False)}: {serialiser_doc(x, niveau + 1)}" for k, x in v.items()]
        return "{\n" + ",\n".join(lignes) + f"\n{pad}}}"
    if isinstance(v, list):
        if not v:
            return "[]"
        if all(_scalaire(x) for x in v):
            return "[" + ", ".join(serialiser_doc(x) for x in v) + "]"
        if all(isinstance(x, list) and all(_scalaire(y) for y in x) for x in v):
            return "[" + ", ".join(serialiser_doc(x) for x in v) + "]"
        lignes = [f"{pad2}{serialiser_doc(x, niveau + 1)}" for x in v]
        return "[\n" + ",\n".join(lignes) + f"\n{pad}]"
    return json.dumps(v, ensure_ascii=False)


def serialiser(doc):
    return (serialiser_doc(doc) + "\n").encode("utf-8")


def charger_fixture():
    with open(FIXTURE_PATH, "rb") as fh:
        return json.loads(fh.read().decode("utf-8"))


# --------------------------------------------------------------------------- #
#  Tests                                                                        #
# --------------------------------------------------------------------------- #


def test_fixture_frais():
    """Le fichier committe est exactement ce que l'organe mesure aujourd'hui."""
    with open(FIXTURE_PATH, "rb") as fh:
        actuel = fh.read()
    attendu = serialiser(construire())
    assert actuel == attendu, (
        "fixture perimee : relancer python ict/tests/test_truth_maintenance_conformance.py --update "
        "et relire le diff (les valeurs attendues sont la mesure de l'organe)."
    )


def test_schema_ferme():
    """Vocabulaire ferme : la section 6 des deux carnets ne lit que ces cles."""
    doc = charger_fixture()
    assert doc["schema"] == SCHEMA
    ops_jtms = {"justify", "belief", "premise"}
    ops_atms = {"assume", "node", "justify"}
    cles_attente = {
        "expect_table", "expect_explain", "expect_non_monotonic",
        "expect_labels", "expect_consistent", "expect_labeling",
    }
    ids = []
    for groupe, ops_vocab in (("jtms", ops_jtms), ("atms", ops_atms), ("bridge", None)):
        for cas in doc[groupe]:
            ids.append(cas["id"])
            for op in cas.get("ops", []):
                assert op["op"] in ops_vocab, (cas["id"], op["op"])
            cles = {k for k in cas if k.startswith("expect_")}
            for op in cas.get("ops", []):
                cles |= {k for k in op if k.startswith("expect_")}
            assert cles <= cles_attente, (cas["id"], sorted(cles - cles_attente))
    assert len(ids) == len(set(ids)), ids


def _gates():
    spec = importlib.util.spec_from_file_location(
        "_gates_truth_maintenance", os.path.join(_HERE, "test_truth_maintenance.py")
    )
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def test_ancre_aux_gates():
    """Les valeurs attendues du fichier sont celles des gates 1-6 (differentiel EPITA)."""
    doc = charger_fixture()
    gates = _gates()

    simple, cycle, vide = doc["jtms"]
    assert simple["ops"][:5] == [{"op": "justify", **j} for j in gates.SIMPLE_BELIEFS]
    p1, p2 = simple["ops"][5], simple["ops"][6]
    t = gates._build_simple(["A"])
    assert p1["expect_table"] == t.status_table()
    assert p1["expect_explain"]["D"] == t.explain_belief("D")
    t.set_belief_validity("A", None)
    assert p2["expect_table"] == t.status_table()
    assert p2["expect_explain"]["B"] == t.explain_belief("B")

    tc = tms.JTMS(strict=False)
    tc.add_justification(["B"], [], "A")
    tc.add_justification(["A"], [], "B")
    tc.add_belief("C")
    tc.set_belief_validity("C", True)
    assert cycle["expect_table"] == tc.status_table()
    assert cycle["expect_non_monotonic"] == {
        "A": tc.beliefs["A"].non_monotonic,
        "B": tc.beliefs["B"].non_monotonic,
        "C": tc.beliefs["C"].non_monotonic,
    }

    tv = tms.JTMS(strict=False)
    tv.add_justification([], [], "A")
    assert vide["expect_table"] == tv.status_table() == {"A": True}

    env, purge = doc["atms"]
    a = gates._atms_instance()
    labels = gates._labels(a)
    attendu = {n: [list(e) for e in v] for n, v in labels.items()}
    assert attendu == env["expect_labels"]
    # quirk 5c (gate 5c) : apres purge, is_consistent({p, q}) repond True
    assert a.is_consistent(frozenset({"p", "q"})) is True
    assert {"env": ["p", "q"], "consistent": True} in env["expect_consistent"]

    # purge retroactive (gate 5b) : y tient sous {p, q} avant la contradiction, plus apres
    a2 = tms.ATMS()
    a2.add_assumption("p")
    a2.add_assumption("q")
    a2.add_node("y")
    a2.add_justification(["q", "p"], [], "y")
    avant = sorted([sorted(e) for e in a2.get_environments("y")])
    assert purge["ops"][3]["expect_labels"]["y"] == avant
    a2.add_justification(["p", "q"], [], PERP)
    apres = sorted([sorted(e) for e in a2.get_environments("y")])
    assert purge["ops"][4]["expect_labels"]["y"] == apres == []

    b = doc["bridge"][0]
    assert b["expect_table"]["non-arg1"] is True
    assert b["expect_table"]["non-arg0"] is None
    assert b["expect_labeling"] == [["0", "in"], ["1", "out"], ["2", "in"]]


@pytest.mark.parametrize("i", range(3))
def test_cas_jtms_conformes(i):
    doc = charger_fixture()
    defini = rejouer_jtms(definitions_jtms()[i])
    assert defini == doc["jtms"][i]


@pytest.mark.parametrize("i", range(2))
def test_cas_atms_conformes(i):
    doc = charger_fixture()
    defini = rejouer_atms(definitions_atms()[i])
    assert defini == doc["atms"][i]


def test_cas_bridge_conforme():
    doc = charger_fixture()
    assert rejouer_bridge(definitions_bridge()[0]) == doc["bridge"][0]


def main(argv):
    if "--update" in argv:
        with open(FIXTURE_PATH, "wb") as fh:
            fh.write(serialiser(construire()))
        print("fixture ecrite:", FIXTURE_PATH)
        return 0
    if "--check" in argv:
        with open(FIXTURE_PATH, "rb") as fh:
            actuel = fh.read()
        attendu = serialiser(construire())
        print("FRESH" if actuel == attendu else "STALE")
        return 0 if actuel == attendu else 1
    print("usage: python test_truth_maintenance_conformance.py --update|--check")
    return 2


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))