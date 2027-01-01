"""Controle joint du modele de classification entre QC-Py-Research-01 et main.py (#36455).

Reference  : la foret `RandomForestClassifier` du carnet
             QC-Py-Research-01-Classification-Python.ipynb, entrainee ici avec
             les memes reglages sur une serie synthetique deterministe.
Sujet      : `JsonForest` de main.py, importee depuis ce dossier.

Le controle verifie :
  1. l'export JSON de la foret (fonction `forest_to_payload`) est identique, a
     la ligne pres, a celle des deux carnets qui ecrivent la cle
     `classification_model` -- la divergence ferait diverger le producteur et
     le consommateur ;
  2. les probabilites de `JsonForest` (lecture JSON) sont egales, a la precision
     machine, a celles de `RandomForestClassifier.predict_proba` ;
  3. controles negatifs : un seuil falsifie change les probabilites (le controle
     peut donc echouer), un format de foret inconnu est refuse, et le modele
     absent ou illisible arrete l'algorithme avec un message explicite.

Usage : python projects/ML-Classification/check_model_json_parity.py
Code de sortie 0 si tous les controles passent, 1 sinon.
"""
from __future__ import annotations

import importlib.util
import inspect
import json
import sys
import types
from pathlib import Path

import numpy as np
from sklearn.ensemble import RandomForestClassifier

# Carnets qui ecrivent la cle `classification_model` : le carnet de recherche
# et le carnet local du projet. Tous deux doivent exporter la foret de la meme
# facon, sous peine de diverger du lecteur de main.py.
NOTEBOOKS = (
    Path(__file__).resolve().parents[2] / 'Python' / 'research'
    / 'QC-Py-Research-01-Classification-Python.ipynb',
    Path(__file__).resolve().parent / 'quantbook.ipynb',
)


def _load_main():
    """Importe main.py sans LEAN : AlgorithmImports est remplace par un module factice."""
    stub = types.ModuleType("AlgorithmImports")
    stub.__all__ = ["QCAlgorithm", "Resolution", "Slice", "BrokerageName", "AccountType", "RollingWindow"]
    stub.QCAlgorithm = object
    stub.Resolution = types.SimpleNamespace(Daily="Daily")
    stub.Slice = object
    stub.BrokerageName = types.SimpleNamespace(INTERACTIVE_BROKERS_BROKERAGE="IB")
    stub.AccountType = types.SimpleNamespace(MARGIN="MARGIN")
    stub.RollingWindow = list
    sys.modules["AlgorithmImports"] = stub
    path = Path(__file__).with_name("main.py")
    spec = importlib.util.spec_from_file_location("ml_classification_main", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


# --- Producteur : export JSON de la foret (identique aux deux carnets) ---

def forest_to_payload(model):
    """Serialise une foret sklearn en JSON : aucune sérialisation pickle."""
    trees = []
    for estimator in model.estimators_:
        tree = estimator.tree_
        trees.append({
            'children_left': [int(v) for v in tree.children_left],
            'children_right': [int(v) for v in tree.children_right],
            'feature': [int(v) for v in tree.feature],
            'threshold': [float(v) for v in tree.threshold],
            'value': [[float(v) for v in row] for row in tree.value[:, 0, :]],
        })
    return {
        'format': 'coursia-json-forest-v1',
        'classes': [int(c) for c in model.classes_],
        'trees': trees,
    }


# --- Outils de lecture des carnets ---

def _code_cells(path):
    """Cellules de code d'un carnet, en texte."""
    nb = json.loads(Path(path).read_text(encoding='utf-8'))
    out = []
    for cell in nb['cells']:
        if cell.get('cell_type') != 'code':
            continue
        src = cell['source']
        out.append(''.join(src) if isinstance(src, list) else src)
    return out


def _extract_function(cells, name):
    """Extrait le corps d'une fonction de premiere niveau dans une liste de cellules."""
    for cell in cells:
        lines = cell.splitlines()
        for i, line in enumerate(lines):
            if line.startswith(f'def {name}('):
                body = [line]
                for following in lines[i + 1:]:
                    if following.strip() and not following.startswith((' ', '\t')):
                        break
                    body.append(following)
                return '\n'.join(body)
    return None


def _normalize_code(text):
    """Code sans commentaires ni blancs : deux PRODUCTeurs egaux se comparent egaux."""
    out = []
    for line in text.splitlines():
        line = line.split('#')[0].rstrip()
        if not line.strip():
            continue
        out.append(line.strip())
    return out


def _synthetic_dataset(n=600, seed=20270101):
    """Quinze variables synthetiques et une cible binaire, en float32 (exigence sklearn)."""
    rng = np.random.default_rng(seed)
    X = rng.normal(size=(n, 15)).astype(np.float32)
    signal = X[:, 0] + 0.6 * X[:, 3] - 0.4 * X[:, 7] + 0.02 * rng.normal(size=n).astype(np.float32)
    y = (signal > 0).astype(int)
    return X, y


def main() -> int:
    module = _load_main()
    ok = True

    # --- 1. L'export des carnets est identique a celui du controle ---
    print("== 1. Producteur : export JSON identique dans les carnets ==")
    reference = _normalize_code(inspect.getsource(forest_to_payload))
    for path in NOTEBOOKS:
        found = _extract_function(_code_cells(path), 'forest_to_payload')
        if found is None:
            print(f"{path.name:45s} -> ECHEC (fonction forest_to_payload absente)")
            ok = False
            continue
        same = _normalize_code(found) == reference
        print(f"{path.name:45s} -> {'OK' if same else 'ECHEC (divergence du producteur)'}")
        ok = ok and same

    # --- 2. Parite des probabilites ---
    print("\n== 2. Parite JSON / predict_proba de scikit-learn ==")
    X, y = _synthetic_dataset()
    model = RandomForestClassifier(
        n_estimators=25,
        max_depth=10,
        min_samples_split=5,
        min_samples_leaf=2,
        random_state=42,
        n_jobs=-1,
    )
    model.fit(X, y)

    payload = forest_to_payload(model)
    text = json.dumps(payload)
    print(f"payload JSON : {len(text)} caracteres, {len(payload['trees'])} arbres, "
          f"classes {payload['classes']}")

    forest = module.JsonForest(json.loads(text))
    proba_json = forest.predict_proba(X[:50].astype(np.float64))
    proba_sklearn = model.predict_proba(X[:50])
    worst = float(np.max(np.abs(proba_json - proba_sklearn)))
    print(f"ecart maximal sur le jeu synthetique : {worst:.3e} -> {'OK' if worst <= 1e-12 else 'ECHEC'}")
    ok = ok and worst <= 1e-12
    print(f"probabilite moyenne (hausse) : JSON {proba_json[:, 1].mean():.6f} / "
          f"sklearn {proba_sklearn[:, 1].mean():.6f}")

    # --- 3. Controles negatifs ---
    print("\n== 3. Controles negatifs ==")

    # 3a. Un seuil falsifie change les probabilites : le controle peut echouer.
    tampered = json.loads(text)
    tampered['trees'][0]['threshold'][0] += 10.0
    proba_tampered = module.JsonForest(tampered).predict_proba(X[:50].astype(np.float64))
    gap = float(np.max(np.abs(proba_tampered - proba_sklearn)))
    detected = gap > 1e-6
    print(f"seuil falsifie -> ecart {gap:.3e} : {'detecte (attendu)' if detected else 'ECHEC (non detecte)'}")
    ok = ok and detected

    # 3b. Un format de foret inconnu est refuse.
    bad = json.loads(text)
    bad['format'] = 'pickle-v0'
    try:
        module.JsonForest(bad)
        print("format inconnu -> ECHEC (accepte)")
        ok = False
    except ValueError as exc:
        print(f"format inconnu -> refus attendu : {exc}")

    # 3c. Modele absent ou illisible : l'algorithme s'arrete avec un message clair.
    print("\n== 4. Chargement du modele dans l'algorithme ==")

    class _FakeStore:
        def __init__(self, keys=None):
            self.keys = keys or {}

        def ContainsKey(self, key):
            return key in self.keys

        def ReadBytes(self, key):
            return self.keys.get(key)

    alg = module.MLClassificationAlgorithm.__new__(module.MLClassificationAlgorithm)
    alg.Log = lambda msg: None
    for label, store in (
        ("cle absente", _FakeStore({})),
        ("octets illisibles", _FakeStore({module.MLClassificationAlgorithm.MODEL_KEY: b"pas un JSON"})),
    ):
        alg.ObjectStore = store
        try:
            alg.load_model()
            print(f"{label:20s} -> ECHEC (aucune erreur levee)")
            ok = False
        except RuntimeError as exc:
            print(f"{label:20s} -> RuntimeError: {exc}")

    # 3d. Un JSON valide passe par le meme chemin de lecture que dans l'algorithme.
    alg.ObjectStore = _FakeStore({module.MLClassificationAlgorithm.MODEL_KEY: text.encode('utf-8')})
    alg.load_model()
    same_pred = np.allclose(alg.model.predict_proba(X[:50].astype(np.float64)), proba_sklearn)
    print(f"modele JSON charge par load_model -> predictions identiques : {same_pred}")
    ok = ok and bool(same_pred)

    print("\nRESULTAT :", "OK" if ok else "ECHEC")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
