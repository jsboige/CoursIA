#!/usr/bin/env python3
"""Garde : aucun fichier Python de `scripts/` n'écrit sous un `/tmp` en dur (#34900).

Sous Windows, `/tmp/x` se résout sur le lecteur courant : lancé depuis `D:`,
un `Path("/tmp/x").write_text(...)` crée `D:\\tmp\\x`, hors du dépôt et hors du
dossier temporaire du système, dans un dossier que tous les lancements
partagent. Les remplaçants sont `tmp_path` (tests pytest) et `tempfile`.

La lecture se fait sur l'arbre syntaxique, pas par recherche de texte : une
centaine de chaînes du dépôt portent `/tmp/` sans jamais créer de fichier (jeux
d'essai, chemins comparés, commandes destinées à WSL ou à un conteneur Linux).

Ce que la garde suit
--------------------
Une expression est « sous /tmp » quand elle part d'un littéral `/tmp...` (ou
`C:/tmp...`), y compris à travers une variable, `Path(...)`, `/`, `os.path.join`,
une f-string, une valeur par défaut de paramètre, ou l'appel d'une fonction du
même fichier. Elle est signalée dans deux cas :

- elle est la **cible d'une écriture** : `write_text`, `write_bytes`, `mkdir`,
  `touch`, `open` en écriture, `os.makedirs`, `shutil.copy`, `torch.save`,
  `savefig`, `save_path=`, `dir=`... ;
- elle est la **valeur par défaut** d'une option (`add_argument(default=...)`)
  ou d'une variable d'environnement (`os.environ.get(nom, ...)`) : ce chemin
  servira sur la machine de l'appelant, quelle qu'elle soit.

Ce qu'elle ne suit pas, vérifié forme par forme :

- un `/tmp` qui passe d'un **fichier à l'autre** : constante importée, ou
  argument au nom ordinaire (`exporte(modele, "/tmp/x")`) ;
- un `/tmp` rangé puis repris : dictionnaire, liste indexée ou parcourue sous un
  nom, compréhension, `with ... as`, attribut de classe, `global`, `lambda`,
  valeur rendue par une fonction ;
- un écrivain absent des tables ci-dessous : `ZipFile`, `sqlite3.connect`,
  `FileHandler`, `extractall`, `os.replace`, `Path.replace`, `urlretrieve`,
  `to_excel`, `write_image`... ;
- le **dossier courant** : `os.chdir("/tmp")`, `cwd="/tmp"` ;
- le texte des commandes shell, et tout fichier qui n'est pas du Python de
  `scripts/`.
"""
from __future__ import annotations

import ast
import re
import subprocess
from pathlib import Path

RACINE = Path(__file__).resolve().parents[2]
SOUS_TMP = re.compile(r"^(?:[A-Za-z]:)?[\\/]tmp(?:[\\/]|$)")

# Écritures admises, `"chemin:ligne": "motif"`. Vide : aucune n'est justifiée.
EXEMPTIONS: dict[str, str] = {}

FONCTIONS = (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda)

# Appels qui rendent un chemin de même racine que leur premier argument, ou que
# l'objet sur lequel ils portent.
CONSTRUCTEURS = {"Path", "PurePath", "PosixPath", "WindowsPath", "str", "fspath",
                 "join", "abspath", "realpath", "normpath"}
DERIVES = {"joinpath", "resolve", "absolute", "with_suffix", "with_name",
           "with_stem", "as_posix", "format"}

# Méthodes qui écrivent à l'emplacement de l'objet.
METHODES = {"write_text", "write_bytes", "mkdir", "touch", "symlink_to", "hardlink_to"}
# Fonctions qui écrivent, avec le rang de l'argument qui reçoit l'écriture.
ECRIVAINS: dict[str, tuple[int, ...]] = {
    "mkdir": (0,), "makedirs": (0,), "savefig": (0,), "savetxt": (0,),
    "savez": (0,), "savez_compressed": (0,), "to_csv": (0,), "to_json": (0,),
    "to_parquet": (0,), "to_pickle": (0,), "save": (0, 1), "copy": (1,),
    "copy2": (1,), "copyfile": (1,), "copytree": (1,), "move": (1,),
    "rename": (0, 1),
}
# Arguments nommés dont la valeur est, par construction, un lieu d'écriture.
MOTS_CLES = {"save_path", "dir"}


def _nom(appel: ast.Call) -> str:
    """Dernier identifiant de la fonction appelée (`write_text`, `open`...)."""
    cible = appel.func
    return cible.attr if isinstance(cible, ast.Attribute) else getattr(cible, "id", "")


def _argument(appel: ast.Call, rang: int, *noms: str) -> ast.expr | None:
    """Argument de `appel` au rang donné, ou sous l'un de ces noms."""
    if rang < len(appel.args):
        return appel.args[rang]
    return next((k.value for k in appel.keywords if k.arg in noms), None)


def _ouvre_en_ecriture(mode: ast.expr | None) -> bool:
    """Un mode absent vaut lecture ; un mode qui n'est pas un littéral compte."""
    if mode is None:
        return False
    if isinstance(mode, ast.Constant) and isinstance(mode.value, str):
        return any(lettre in mode.value for lettre in "wax+")
    return True


class Lecture:
    """Écritures sous un `/tmp` littéral dans un fichier source."""

    def __init__(self, source: str) -> None:
        self.arbre = ast.parse(source)
        self.parent: dict[ast.AST, ast.AST | None] = {self.arbre: None}
        self.noeuds: dict[ast.AST, list[ast.AST]] = {}
        self._decoupe(self.arbre)
        self.lies = {portee: self._noms_lies(portee) for portee in self.noeuds}
        self.marques: dict[ast.AST, set[str]] = {portee: set() for portee in self.noeuds}
        self.locales = {f.name: f for f in self.noeuds
                        if isinstance(f, (ast.FunctionDef, ast.AsyncFunctionDef))}
        while self._propage():
            pass

    # -- portées ----------------------------------------------------------
    def _decoupe(self, portee: ast.AST) -> None:
        """Range chaque nœud dans la fonction qui l'exécute."""
        propres: list[ast.AST] = []
        self.noeuds[portee] = propres
        pile = list(ast.iter_child_nodes(portee))
        while pile:
            noeud = pile.pop()
            propres.append(noeud)
            if isinstance(noeud, FONCTIONS):
                self.parent[noeud] = portee
                self._decoupe(noeud)
            else:
                pile.extend(ast.iter_child_nodes(noeud))

    def _noms_lies(self, portee: ast.AST) -> set[str]:
        noms = {n.id for n in self.noeuds[portee]
                if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)}
        return noms | {a.arg for a in self._parametres(portee)}

    @staticmethod
    def _parametres(portee: ast.AST) -> list[ast.arg]:
        if not isinstance(portee, FONCTIONS):
            return []
        return [*portee.args.posonlyargs, *portee.args.args, *portee.args.kwonlyargs]

    def _marque(self, nom: str, portee: ast.AST | None) -> bool:
        while portee is not None:
            if nom in self.lies[portee]:
                return nom in self.marques[portee]
            portee = self.parent[portee]
        return False

    # -- expressions ------------------------------------------------------
    def sous_tmp(self, noeud: ast.AST | None, portee: ast.AST) -> bool:
        """L'expression désigne-t-elle un chemin sous un `/tmp` littéral ?"""
        def oui(autre: ast.AST | None) -> bool:
            return self.sous_tmp(autre, portee)

        if isinstance(noeud, ast.Constant):
            return isinstance(noeud.value, str) and bool(SOUS_TMP.match(noeud.value))
        if isinstance(noeud, ast.JoinedStr):
            return bool(noeud.values) and oui(noeud.values[0])
        if isinstance(noeud, (ast.FormattedValue, ast.NamedExpr)):
            return oui(noeud.value)
        if isinstance(noeud, ast.Name):
            return self._marque(noeud.id, portee)
        if isinstance(noeud, ast.Attribute):
            return ast.unparse(noeud) in self.marques[self.arbre] or (
                noeud.attr == "parent" and oui(noeud.value))
        if isinstance(noeud, ast.BinOp):
            return oui(noeud.left)
        if isinstance(noeud, ast.BoolOp):
            return any(oui(valeur) for valeur in noeud.values)
        if isinstance(noeud, ast.IfExp):
            return oui(noeud.body) or oui(noeud.orelse)
        if isinstance(noeud, ast.Call):
            nom = _nom(noeud)
            if nom in CONSTRUCTEURS:
                return oui(_argument(noeud, 0))
            if nom in ("get", "getenv"):
                return oui(_argument(noeud, 1, "default"))
            if nom in DERIVES and isinstance(noeud.func, ast.Attribute):
                return oui(noeud.func.value)
        return False

    # -- propagation ------------------------------------------------------
    def _ajoute(self, portee: ast.AST, nom: str) -> bool:
        if nom in self.marques[portee]:
            return False
        self.marques[portee].add(nom)
        return True

    def _affecte(self, cible: ast.AST, valeur: ast.AST | None, portee: ast.AST) -> bool:
        if isinstance(cible, ast.Tuple) and isinstance(valeur, ast.Tuple):
            return any([self._affecte(c, v, portee) for c, v in zip(cible.elts, valeur.elts)])
        if not self.sous_tmp(valeur, portee):
            return False
        if isinstance(cible, ast.Name):
            return self._ajoute(portee, cible.id)
        # `self.dossier = Path("/tmp")` : visible des autres méthodes.
        return isinstance(cible, ast.Attribute) and self._ajoute(self.arbre, ast.unparse(cible))

    def _propage(self) -> bool:
        """Une passe d'affectations, de défauts et d'appels locaux ; vrai si neuf."""
        neuf = False
        for portee, noeuds in self.noeuds.items():
            if isinstance(portee, FONCTIONS):
                args = portee.args
                positionnels = [*args.posonlyargs, *args.args]
                paires = [*zip(reversed(positionnels), reversed(args.defaults)),
                          *zip(args.kwonlyargs, args.kw_defaults)]
                for parametre, defaut in paires:
                    if self.sous_tmp(defaut, self.parent[portee]):
                        neuf |= self._ajoute(portee, parametre.arg)
            for noeud in noeuds:
                if isinstance(noeud, ast.Assign):
                    for cible in noeud.targets:
                        neuf |= self._affecte(cible, noeud.value, portee)
                elif isinstance(noeud, (ast.AnnAssign, ast.NamedExpr)):
                    neuf |= self._affecte(noeud.target, noeud.value, portee)
                elif isinstance(noeud, ast.For) and isinstance(noeud.iter, (ast.Tuple, ast.List)):
                    for element in noeud.iter.elts:
                        neuf |= self._affecte(noeud.target, element, portee)
                elif isinstance(noeud, ast.Call) and _nom(noeud) in self.locales:
                    neuf |= self._appel_local(noeud, portee)
        return neuf

    def _appel_local(self, appel: ast.Call, portee: ast.AST) -> bool:
        fonction = self.locales[_nom(appel)]
        noms = [a.arg for a in self._parametres(fonction)]
        if isinstance(appel.func, ast.Attribute) and noms[:1] in (["self"], ["cls"]):
            noms = noms[1:]
        recus = [*zip(noms, appel.args), *((k.arg, k.value) for k in appel.keywords)]
        return any([self._ajoute(fonction, nom) for nom, valeur in recus
                    if nom in noms and self.sous_tmp(valeur, portee)])

    # -- verdict ----------------------------------------------------------
    def _motif(self, appel: ast.Call, portee: ast.AST) -> str | None:
        nom = _nom(appel)
        objet = appel.func.value if isinstance(appel.func, ast.Attribute) else None
        sur_objet = self.sous_tmp(objet, portee)
        if nom in METHODES and sur_objet:
            return f"{nom}()"
        if nom == "open":
            mode = _argument(appel, 0 if sur_objet else 1, "mode")
            vise = sur_objet or self.sous_tmp(_argument(appel, 0, "file"), portee)
            return "open() en écriture" if vise and _ouvre_en_ecriture(mode) else None
        for rang in ECRIVAINS.get(nom, ()):
            if self.sous_tmp(_argument(appel, rang), portee):
                return f"{nom}()"
        for mot in appel.keywords:
            if mot.arg in MOTS_CLES and self.sous_tmp(mot.value, portee):
                return f"argument {mot.arg}="
            if nom == "add_argument" and mot.arg == "default" and self.sous_tmp(mot.value, portee):
                return "défaut d'une option"
        environnement = nom == "getenv" or (nom == "get" and objet is not None
                                            and ast.unparse(objet).endswith("environ"))
        if environnement and self.sous_tmp(_argument(appel, 1, "default"), portee):
            return "défaut d'une variable d'environnement"
        return None

    def ecritures(self) -> list[tuple[int, str]]:
        trouvees = {(noeud.lineno, motif)
                    for portee, noeuds in self.noeuds.items() for noeud in noeuds
                    if isinstance(noeud, ast.Call)
                    and (motif := self._motif(noeud, portee)) is not None}
        return sorted(trouvees)


def ecritures(source: str) -> list[tuple[int, str]]:
    """Paires (ligne, motif) des écritures sous un `/tmp` littéral."""
    return Lecture(source).ecritures()


def fichiers_python() -> list[str]:
    """Fichiers Python de `scripts/`, suivis ou nouveaux, hors fichiers ignorés."""
    sortie = subprocess.run(
        ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard",
         "--", "scripts/*.py"],
        cwd=RACINE, capture_output=True, check=True,
    ).stdout.decode("utf-8")
    return sorted({nom for nom in sortie.split("\0") if nom and (RACINE / nom).is_file()})


def test_aucune_ecriture_sous_un_tmp_litteral() -> None:
    fichiers = fichiers_python()
    assert len(fichiers) > 1000, f"périmètre anormal : {len(fichiers)} fichiers lus"
    trouvees: dict[str, str] = {}
    for nom in fichiers:
        texte = (RACINE / nom).read_text(encoding="utf-8", errors="replace")
        if "tmp" not in texte:
            continue
        for ligne, motif in ecritures(texte):
            trouvees[f"{nom}:{ligne}"] = motif
    neuves = {ou: motif for ou, motif in trouvees.items() if ou not in EXEMPTIONS}
    assert not neuves, (
        "écriture sous un `/tmp` littéral (sous Windows : `<lecteur>:\\tmp`, partagé) ; "
        "utiliser `tmp_path` ou `tempfile` :\n"
        + "\n".join(f"  {ou} : {motif}" for ou, motif in sorted(neuves.items()))
    )
    perimees = sorted(set(EXEMPTIONS) - set(trouvees))
    assert not perimees, f"exemptions sans objet, à retirer : {perimees}"


# Chaque forme est un cas que la garde doit voir ; les six premières sont celles
# que #34900 a trouvées dans le dépôt.
SIGNALEES = {
    "chemin direct": 'Path("/tmp/x").write_text("a")',
    "variable": 'p = Path("/tmp/_test.ipynb")\np.write_text("a")',
    "dossier puis nom": 'd = Path("/tmp")\np = d / f"base_{n}.ipynb"\np.write_text("a")',
    "f-string": 'Path(f"/tmp/corps_{n}.md").write_text("a")',
    "défaut d'option": 'a.add_argument("--b", type=Path, default=Path("/tmp/b.json"))',
    "point de sauvegarde": 'train(m, save_path="/tmp/best.pt")',
    "variable d'environnement": 'p = os.environ.get("CORPS", "/tmp/corps")',
    "open en écriture": 'with open("/tmp/x", "w") as f:\n    f.write("a")',
    "Path.open en ajout": 'Path("/tmp/x").open(mode="a")',
    "dossier créé": 'os.makedirs(os.path.join("/tmp", "x"))',
    "copie": 'shutil.copy(source, "/tmp/x")',
    "lecteur écrit en dur": 'Path("D:/tmp/x").write_bytes(b"")',
    "fonction du même fichier": 'def ecrit(p):\n    p.write_text("a")\necrit(Path("/tmp/x"))',
    "défaut de paramètre": 'def ecrit(p="/tmp/x"):\n    open(p, "w")',
    "attribut d'instance": (
        'class T:\n    def setUp(self):\n        self.d = Path("/tmp")\n'
        '    def test(self):\n        (self.d / "x").touch()'),
}

# Formes voisines qui ne créent rien sur la machine : aucune ne doit rougir.
ADMISES = {
    "comparaison": 'assert lire(Path("/tmp/x")) == "/tmp/x"',
    "lecture": 'Path("/tmp/x").read_text()\nopen("/tmp/x")\nopen("/tmp/x", "rb")',
    "commande pour WSL": '_wsl("cp a /tmp/b", timeout=20)',
    "texte écrit ailleurs": '(tmp_path / "x").write_text("cible : /tmp/x")',
    "remplacement de chaîne": 'run.replace("/tmp/corps.txt", "corps.txt")',
    "préfixe voisin": 'Path("/tmpfs/x").write_text("a")',
    "tmp_path": 'def test(tmp_path):\n    (tmp_path / "x").write_text("a")',
    "dossier du système": 'Path(tempfile.gettempdir(), "x").write_text("a")',
    "nom repris par une fonction": (
        'p = Path("/tmp/x")\ndef test(tmp_path):\n    p = tmp_path / "x"\n    p.write_text("a")'),
}


def test_formes_signalees() -> None:
    muettes = [nom for nom, source in SIGNALEES.items() if not ecritures(source)]
    assert not muettes, f"formes que la garde ne voit pas : {muettes}"


def test_formes_admises() -> None:
    bruyantes = {nom: vues for nom, source in ADMISES.items() if (vues := ecritures(source))}
    assert not bruyantes, f"faux positifs : {bruyantes}"
