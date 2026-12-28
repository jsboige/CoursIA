import json, uuid

PATH = "docs/curriculum/taxonomy/iit.json"
raw = open(PATH, "rb").read().decode("utf-8")
d = json.loads(raw)

PY01 = "MyIA.AI.Notebooks/IIT/IIT-01-IntroToPyPhi-Python.ipynb"
PY02 = "MyIA.AI.Notebooks/IIT/IIT-02-AdvancedTopics-Python.ipynb"
PY03 = "MyIA.AI.Notebooks/IIT/IIT-03-CoarseGrainingMacroPhi-Python.ipynb"
PY04 = "MyIA.AI.Notebooks/IIT/IIT-04-Le-Probleme-de-Frontiere-Python.ipynb"
PY05 = "MyIA.AI.Notebooks/IIT/IIT-05-Lentilles-et-Dissociations-Python.ipynb"
CS01 = "MyIA.AI.Notebooks/IIT/IIT-01-IntroToPyPhi-CSharp.ipynb"
CS02 = "MyIA.AI.Notebooks/IIT/IIT-02-AdvancedTopics-CSharp.ipynb"
CS03 = "MyIA.AI.Notebooks/IIT/IIT-03-CoarseGrainingMacroPhi-CSharp.ipynb"
CS05 = "MyIA.AI.Notebooks/IIT/IIT-05-Lentilles-et-Dissociations-CSharp.ipynb"
RS05 = "MyIA.AI.Notebooks/IIT/IIT-05-Lentilles-et-Dissociations-Rust.ipynb"
PY10 = "MyIA.AI.Notebooks/IIT/IIT-10-ModeleBoucle-PhiSubstratVsDeroule-Python.ipynb"

by_path = {c["path"]: c for c in d["concepts"]}

def cite(path, notebook, cell_id):
    c = by_path[path]
    entry = {"notebook": notebook, "cell_id": cell_id}
    if entry not in c["citations"]:
        c["citations"].append(entry)

# --- IIT-01 C# twin ---
cite("iit/reseau-causal", CS01, "6da7e189")
cite("iit/reseau-causal/tpm", CS01, "bfe5355f")
cite("iit/phi", CS01, "24b2f626")
cite("iit/phi/etats-inaccessibles", CS01, "3e429378")
cite("iit/ces", CS01, "2f4c8cbe")
cite("iit/ces/concept", CS01, "6da602dd")
cite("iit/complexe-majeur", CS01, "cfc8d592")

# --- IIT-02 C# twin ---
cite("iit/partition-mip", CS02, "930aca1e")
cite("iit/partition-mip/repertoire-cause-effet", CS02, "a5500f72")
cite("iit/partition-mip/mice", CS02, "4713fba1")
cite("iit/partition-mip/small-phi", CS02, "d84ec1f2")

# --- IIT-03 C# twin + density on Python ---
cite("iit/coarse-graining", CS03, "382fe812")
cite("iit/coarse-graining/information-efficace", CS03, "631c867a")
cite("iit/coarse-graining/emergence-causale", CS03, "1e4e85b9")
cite("iit/coarse-graining", PY03, "grain-interp")
cite("iit/coarse-graining/information-efficace", PY03, "micro-interp")

# --- IIT-04 density (Python only) ---
cite("iit/frontiere", PY04, "fee240bc")
cite("iit/frontiere/double-dissociation", PY04, "b3092a6f")
cite("iit/complexe-majeur", PY04, "b7b101e5")

# --- IIT-05 C# and Rust twins: same cell-0xx numbering ---
LENTILLES = [
    ("iit/lentilles", "cell-002"),
    ("iit/lentilles/dissociation-acces", "cell-008"),
    ("iit/lentilles/discipline-cinq-champs", "cell-001"),
    ("iit/lentilles/verdict-satisfait", "cell-003"),
    ("iit/lentilles/substrat-jouet", "cell-006"),
    ("iit/lentilles/dissociation-intra-famille", "cell-011"),
    ("iit/lentilles/ast-vs-smt", "cell-016"),
    ("iit/lentilles/seuil-hot", "cell-017"),
    ("iit/lentilles/robustesse-seeds", "cell-021"),
]
for path, cid in LENTILLES:
    cite(path, CS05, cid)
    cite(path, RS05, cid)

# --- IIT-10: new concepts 11.x ---
new_concepts = [
    {
        "id": str(uuid.uuid4()),
        "path": "iit/looped",
        "decimal_path": "11",
        "depth": 0,
        "label_fr": "Modèle bouclé (looped)",
        "label_en": "Looped model",
        "definition_fr": "Un modèle qui réutilise une même couche pour produire T états successifs : le calcul déplié en T passes n'est pas le même objet que le substrat récurrent (IIT-10, Cadre).",
        "definition_en": "A model that reuses one layer to produce T successive states: the T-pass unrolled computation is not the same object as the recurrent substrate (IIT-10, Cadre).",
        "citations": [{"notebook": PY10, "cell_id": "5e66f1a2"}],
        "prerequisites": ["0a133327-a1cc-4c53-98b9-ed99eefea2d9"],
    },
    {
        "id": str(uuid.uuid4()),
        "path": "iit/looped/phi-substrat",
        "decimal_path": "11.1",
        "depth": 1,
        "label_fr": "Φ du substrat récurrent",
        "label_en": "Phi of the recurrent substrate",
        "definition_fr": "Le Big Φ (PyPhi, SIA) du bloc en boucle à cycle fermé, mesuré Φ > 0 sur l'anneau récurrent non-linéaire AND/OR (IIT-10, §2).",
        "definition_en": "The Big Phi (PyPhi, SIA) of the looped block with its cycle closed, measured Φ > 0 on the non-linear AND/OR recurrent ring (IIT-10, §2).",
        "citations": [{"notebook": PY10, "cell_id": "6c00bcb7"}],
        "prerequisites": [],
    },
    {
        "id": str(uuid.uuid4()),
        "path": "iit/looped/depliage",
        "decimal_path": "11.2",
        "depth": 1,
        "label_fr": "Dépliage (unfolding)",
        "label_en": "Unfolding",
        "definition_fr": "Écrire la dynamique récurrente dans le temps : T copies du bloc où chaque copie lit la précédente, sans arête remontant le temps (IIT-10, §3).",
        "definition_en": "Writing recurrent dynamics in time: T copies of the block where each copy reads the previous one, with no edge going back in time (IIT-10, §3).",
        "citations": [{"notebook": PY10, "cell_id": "63316744"}],
        "prerequisites": [],
    },
    {
        "id": str(uuid.uuid4()),
        "path": "iit/looped/phi-deplie",
        "decimal_path": "11.3",
        "depth": 1,
        "label_fr": "Φ du calcul déplié (Φ = 0)",
        "label_en": "Phi of the unrolled computation (Φ = 0)",
        "definition_fr": "Le calcul déplié est un graphe feed-forward : son Big Φ vaut 0 par propriété structurelle, pas par accident numérique (IIT-10, §4).",
        "definition_en": "The unrolled computation is a feed-forward graph: its Big Phi is 0 by structural property, not by numerical accident (IIT-10, §4).",
        "citations": [{"notebook": PY10, "cell_id": "7ebad56f"}],
        "prerequisites": [],
    },
    {
        "id": str(uuid.uuid4()),
        "path": "iit/looped/contraste",
        "decimal_path": "11.4",
        "depth": 1,
        "label_fr": "Contraste récurrent vs déplié",
        "label_en": "Recurrent vs unrolled contrast",
        "definition_fr": "Le même bloc jouet, le même organe (PyPhi.sia) : récurrent → Φ > 0, déplié → Φ = 0 ; le contraste est la leçon pour les LLM bouclés (IIT-10, §5).",
        "definition_en": "The same toy block, the same organ (PyPhi.sia): recurrent → Φ > 0, unrolled → Φ = 0; the contrast is the lesson for looped LLMs (IIT-10, §5).",
        "citations": [{"notebook": PY10, "cell_id": "94bcad7c"}],
        "prerequisites": [],
    },
]
d["concepts"].extend(new_concepts)

# --- notebooks list + tree ---
for nb in (CS01, CS02, CS03, CS05, RS05, PY10):
    if nb not in d["notebooks"]:
        d["notebooks"].append(nb)

tree_add = [
    {"level": "notebook", "path": "IIT/01/CSharp", "decimal_path": "1.1.1", "depth": 2,
     "label_fr": "Introduction à PyPhi (C#)", "repository_path": CS01},
    {"level": "notebook", "path": "IIT/02/CSharp", "decimal_path": "1.2.1", "depth": 2,
     "label_fr": "Sujets avancés (C#)", "repository_path": CS02},
    {"level": "notebook", "path": "IIT/03/CSharp", "decimal_path": "1.3.1", "depth": 2,
     "label_fr": "Coarse-graining et l'échelle du Φ (C#)", "repository_path": CS03},
    {"level": "notebook", "path": "IIT/05/CSharp", "decimal_path": "1.5.1", "depth": 2,
     "label_fr": "Les lentilles de conscience (C#)", "repository_path": CS05},
    {"level": "notebook", "path": "IIT/05/Rust", "decimal_path": "1.5.2", "depth": 2,
     "label_fr": "Les lentilles de conscience (Rust)", "repository_path": RS05},
    {"level": "notebook", "path": "IIT/10", "decimal_path": "1.11", "depth": 1,
     "label_fr": "Modèle bouclé : Φ du substrat vs du déroulement", "repository_path": PY10},
]
existing = {n["repository_path"] for n in d["notebook_tree"] if n["level"] == "notebook"}
for node in tree_add:
    if node["repository_path"] not in existing:
        d["notebook_tree"].append(node)

out = json.dumps(d, indent=2, ensure_ascii=False)
out = out.replace("\n", "\r\n") + "\r\n"
open(PATH, "wb").write(out.encode("utf-8"))
print("notebooks:", len(d["notebooks"]), "| concepts:", len(d["concepts"]))
