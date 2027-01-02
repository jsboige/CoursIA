#!/usr/bin/env python3
"""Cliquet de portabilité : pas de NOUVEAU site qui casse hors de Windows.

See #10643. Usage ::

    check_portabilite.py --base origin/main [--head REF] [--json]
    check_portabilite.py FICHIER... [--json]

Avec ``--base``, seuls les fichiers du diff (renommages suivis) sont lus ; un
site est nouveau si (famille, extrait aux espaces normalisés) est plus fréquent
dans la tête que dans la merge-base. La tête par défaut est l'index git. Codes :
0 rien de bloquant ; 1 site bloquant nouveau ; 2 git illisible. Dérogation :
``portabilite: ok <raison>`` en commentaire sur la ligne ou celle du dessus.

Bloquantes, mesurées sur ``main`` au 28/12/2026 et relues : ``wsl`` lancé sans
test du système (52 signalements, 1 faux) ; ``.sh`` documenté en ``./x.sh``
sans bit exécutable (7, 0 faux) ; ``:dep path=`` ou ``#load`` d'un chemin absent
(44 ``:dep`` locales, 1 absente à raison ; 159 ``#load`` avec dossier, 2 absents
fournis par QuantConnect, exemptés). Règles réglées sur ce
corpus : avant réglage, sur 15 tirés, ``wsl`` donnait 1 faux et ``.sh`` 5.
Consultatives : ``python`` nu, commande cmd ou PowerShell.

Autres motifs essayés puis écartés pour leurs faux positifs avant réglage :
``.exe`` 60 %, chemin absolu 60 %, ``\\`` 93 %, DLL 63 %, Python.NET 67 %.

La garde ne voit pas : un ``wsl`` mal gardé ; les magies ``!wsl`` ni les ``.sh``
qui appellent wsl ; une cible déplacée quand le carnet qui la charge n'est pas
dans le diff ; un ``./x.sh`` cité dans un carnet.
"""
from __future__ import annotations

import argparse
import ast
import json
import posixpath
import re
import subprocess
import sys
import warnings
from collections import Counter
from dataclasses import asdict, dataclass
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
BLOQUANTES = frozenset({"wsl", "sh_non_executable", "chemin_dep", "chemin_load"})
SOURCES = (".ipynb", ".py", ".cs", ".rs")
DOCS = (".md", ".sh", ".txt")
# Archives, code vendoré et tests (données de test comprises).
IGNORES = re.compile(
    r"(^|/)(_?[Aa]rchives?|_peters|reference_docs|\.lake|node_modules|foundry-lib|"
    r"site-packages|ext_tools|\.venv|tests?|fixtures|testdata)(/|$)|"
    r"(^|/)test_[^/]+\.(py|sh)$|Tests?(/|\.cs$)|_test\.py$")
# Fichiers que la plateforme QuantConnect fournit à côté d'un projet C#.
FOURNIS_PAR_LA_PLATEFORME = ("Initialize.csx", "QuantConnect.csx")
DEROGATION = re.compile(r"portabilite\s*:\s*ok\s+[^\s\"'*/-]")
TEST_SYSTEME = re.compile(
    r"os\.name\b|sys\.platform|platform\.(system|uname)|OperatingSystem\.Is|"
    r"RuntimeInformation|OSPlatform|PlatformID|Environment\.OSVersion|"
    r"shutil\.which|\bwhich\(|is_native_platform|"
    r"cfg!?\(\s*(not\()?\s*(windows|unix|target_os)|"
    r"\b(is_?windows|is_?win|on_windows|IS_WINDOWS)\b|"
    r"[=!]=\s*['\"](Windows|Linux|Darwin|nt|posix|win32)['\"]")

# famille -> (pourquoi, correction)
POURQUOI = {
    "wsl": (
        "`wsl` n'existe que sous Windows : l'appel échoue sous Linux et macOS.",
        'comme Lean-43 c3 (#33582) : SHELL = ["bash", "-lc"] if os.name != "nt" '
        'else ["wsl", "-e", "bash", "-lc"].'),
    "sh_non_executable": (
        "documenté en ./x.sh mais non exécutable dans git : « Permission denied » "
        "sous Linux et macOS.",
        "git update-index --chmod=+x {chemin}  (marche aussi sous Windows)."),
    "chemin_dep": (
        "la cible de `:dep path=` n'existe pas (casse comprise).",
        "recompter les ../ depuis le dossier du carnet, puis ré-exécuter."),
    "chemin_load": (
        "la cible de `#load` n'existe pas (casse comprise).",
        "corriger le chemin relatif au dossier du carnet, puis ré-exécuter."),
    "python_nu": (
        "la commande `python` manque sur macOS et sur une Debian nue.",
        "sys.executable en Python ; en C#, essayer python3 puis python."),
    "commande_windows": (
        "commande cmd ou PowerShell, absente sous Linux et macOS.",
        "appeler le programme directement, ou choisir selon le système."),
}


@dataclass(frozen=True)
class Site:
    famille: str
    chemin: str
    cellule: int | None
    ligne: int
    extrait: str


class GitIllisible(RuntimeError):
    pass


def git(*args: str, ok: tuple[int, ...] = (0,), entree: bytes | None = None) -> bytes:
    try:
        proc = subprocess.run(["git", "-c", "core.quotePath=false", *args],
                              cwd=REPO_ROOT, input=entree,
                              capture_output=True, check=False)
    except OSError as exc:
        raise GitIllisible(str(exc)) from exc
    if proc.returncode not in ok:
        erreur = proc.stderr.decode("utf-8", "replace").strip()
        raise GitIllisible(f"git {' '.join(args[:3])} : {erreur}")
    return proc.stdout


class Arbre:
    """Fichiers d'un commit, ou de l'index si ``ref`` vaut ``None``."""

    def __init__(self, ref: str | None) -> None:
        self.ref = ref
        self.modes: dict[str, str] = {}
        self.blobs: dict[str, str] = {}
        brut = (git("ls-files", "-s", "-z") if ref is None
                else git("ls-tree", "-r", "-z", "--full-tree", ref))
        for entree in filter(None, brut.split(b"\0")):
            meta, chemin = entree.split(b"\t", 1)
            champs = meta.decode().split()
            nom = chemin.decode("utf-8", "surrogateescape")
            self.modes[nom] = champs[0]
            self.blobs[nom] = champs[1] if ref is None else champs[2]
        self.dossiers: set[str] = set()
        for nom in self.modes:
            while (nom := posixpath.dirname(nom)) and nom not in self.dossiers:
                self.dossiers.add(nom)
        self.sous_modules = tuple(n + "/" for n, m in self.modes.items()
                                  if m == "160000")

    def lire(self, chemins: list[str]) -> dict[str, str]:
        chemins = [c for c in chemins if self.modes.get(c) in ("100644", "100755")]
        if not chemins:
            return {}
        demande = "".join(self.blobs[c] + "\n" for c in chemins).encode()
        sortie = git("cat-file", "--batch", entree=demande)
        textes, position = {}, 0
        for chemin in chemins:
            fin = sortie.index(b"\n", position)
            taille = int(sortie[position:fin].split()[2])
            blob = sortie[fin + 1:fin + 1 + taille]
            textes[chemin] = blob.decode("utf-8", "replace")
            position = fin + 2 + taille
        return textes


def unites(chemin: str, texte: str) -> list[tuple[int | None, str, str]]:
    """(cellule, langage, source) : le fichier, ou chaque cellule de code."""
    if not chemin.endswith(".ipynb"):
        return [(None, posixpath.splitext(chemin)[1][1:], texte)]
    try:
        carnet = json.loads(texte)
        meta = carnet.get("metadata", {})
        noyau = meta.get("kernelspec", {})
        nom = (f"{noyau.get('name', '')} {noyau.get('language', '')} "
               f"{meta.get('language_info', {}).get('name', '')}").lower()
        langage = ("cs" if "net" in nom or "c#" in nom else
                   "rs" if "rust" in nom else "py" if "python" in nom else "")
        return [(i, langage, "".join(c.get("source", [])))
                for i, c in enumerate(carnet.get("cells", []))
                if c.get("cell_type") == "code"]
    except (ValueError, AttributeError, TypeError):
        return []


def noms_de_systeme(sources: list[str]) -> re.Pattern[str]:
    """Le test du système, plus les variables qui en portent le résultat.

    ``win = OperatingSystem.IsWindows()`` ou ``NATIF = os.name != "nt"`` dans
    une cellule, puis ``if win`` ou ``if NATIF`` plus bas.
    """
    affectation = (r"^[ \t]*(?:(?:var|bool|const\s+bool)\s+)?"
                   r"([A-Za-z_]\w*)\s*=(?!=)([^\n]*)")
    noms = {m[1] for source in sources
            for m in re.finditer(affectation, source, re.M)
            if TEST_SYSTEME.search(m[2])}
    motif = TEST_SYSTEME.pattern
    if noms:
        motif += r"|\b(" + "|".join(sorted(map(re.escape, noms))) + r")\b"
    return re.compile(motif)


# ---------------------------------------------------------------- commandes
RE_CMD = re.compile(
    r"(powershell|cmd|tasklist|taskkill|where|wmic|findstr|icacls)(\.exe)?", re.I)
PROCESSUS = {"run", "Popen", "call", "check_call", "check_output", "system",
             "popen", "create_subprocess_exec", "create_subprocess_shell",
             "getoutput", "getstatusoutput"}
SUITE_WSL = {"-e", "-d", "--exec", "--", "bash", "wslpath", "--status"}


def famille_de(programme: str) -> str | None:
    """Famille d'un nom de programme placé en tête de commande."""
    if programme in ("wsl", "wsl.exe"):
        return "wsl"
    if programme == "python":
        return "python_nu"
    return "commande_windows" if RE_CMD.fullmatch(programme) else None


# ------------------------------------------------------------------- Python
def nom_appel(noeud: ast.Call) -> str:
    cible = noeud.func
    return cible.attr if isinstance(cible, ast.Attribute) else getattr(cible, "id", "")


class AnalysePython:
    def __init__(self, source: str, systeme: re.Pattern[str]) -> None:
        # magies de cellule et de ligne neutralisées
        if re.match(r"\s*%%(?!time|capture)", source):
            source = ""
        self.source = re.sub(r"(?m)^([ \t]*)[!%].*$", r"\1pass", source)
        self.systeme = systeme
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            self.arbre = ast.parse(self.source)
        self.parents = {enfant: n for n in ast.walk(self.arbre)
                        for enfant in ast.iter_child_nodes(n)}

    def segment(self, noeud: ast.AST) -> str:
        return ast.get_source_segment(self.source, noeud) or ""

    def teste(self, noeud: ast.AST) -> bool:
        return bool(self.systeme.search(self.segment(noeud)))

    def sort(self, instructions: list[ast.stmt]) -> bool:
        return any(
            isinstance(x, (ast.Return, ast.Raise, ast.Continue, ast.Break))
            or (isinstance(x, ast.Expr) and isinstance(x.value, ast.Call)
                and nom_appel(x.value) == "exit") for x in instructions)

    def barriere(self, avant: ast.stmt) -> bool:
        """Instruction qui empêche la suite de s'exécuter hors de Windows."""
        if isinstance(avant, ast.If):
            return self.teste(avant.test) and self.sort(avant.body)
        # sonde : try: run(["wsl", ...]) / except FileNotFoundError: continue
        return (isinstance(avant, ast.Try) and "wsl" in self.segment(avant)
                and any(self.sort(h.body) for h in avant.handlers))

    def gardee(self, noeud: ast.AST) -> bool:
        absent = r"ImportError|ModuleNotFound|FileNotFound|OSError|Exception"
        while noeud in self.parents:
            parent = self.parents[noeud]
            if isinstance(parent, (ast.If, ast.IfExp, ast.While)):
                if noeud is not parent.test and self.teste(parent.test):
                    return True
            elif isinstance(parent, ast.BoolOp):
                if any(self.teste(v) for v in parent.values if v is not noeud):
                    return True
            elif isinstance(parent, ast.Try) and noeud in parent.body and any(
                    re.search(absent, self.segment(h.type) if h.type else "Exception")
                    for h in parent.handlers):
                return True
            for champ in ("body", "orelse", "finalbody"):
                bloc = getattr(parent, champ, None)
                if isinstance(bloc, list) and noeud in bloc and any(
                        map(self.barriere, bloc[:bloc.index(noeud)])):
                    return True
            if isinstance(parent, (ast.FunctionDef, ast.AsyncFunctionDef,
                                   ast.ClassDef)) and re.search(
                    r"(?i)windows|_win\b|^win_|wsl", parent.name):
                return True
            noeud = parent
        return False

    def liste(self, noeud: ast.List | ast.Tuple) -> str | None:
        """Famille d'une commande écrite en liste d'arguments."""
        tete = noeud.elts[0]
        if not (isinstance(tete, ast.Constant) and isinstance(tete.value, str)):
            return None
        famille = famille_de(tete.value)
        parent = self.parents.get(noeud)
        lancee = (isinstance(parent, ast.Call) and nom_appel(parent) in PROCESSUS) or (
            isinstance(parent, (ast.Assign, ast.keyword)) and re.search(
                r"(?i)\b\w*(cmd|command|argv|args)\w*\s*=",
                self.source.split("\n")[noeud.lineno - 1]))
        suite = (famille == "wsl" and len(noeud.elts) > 1
                 and self.segment(noeud.elts[1]).strip("'\"") in SUITE_WSL)
        return famille if lancee or suite else None

    def chaine(self, noeud: ast.Call) -> str | None:
        """Famille d'une commande passée en une seule chaîne."""
        if not (noeud.args and nom_appel(noeud) in PROCESSUS
                and isinstance(noeud.args[0], (ast.Constant, ast.JoinedStr))):
            return None
        texte = self.segment(noeud.args[0]).lstrip("rfbRFB").strip("'\"")
        for motif, famille in (
                (r"wsl(\.exe)?\s", "wsl"), (r"python\s", "python_nu"),
                (r"(powershell|cmd /c|tasklist|taskkill|where)\b", "commande_windows")):
            if re.match(motif, texte):
                return famille
        return None

    def sites(self) -> list[tuple[int, str, str]]:
        trouves = []
        for noeud in ast.walk(self.arbre):
            famille = None
            if isinstance(noeud, (ast.List, ast.Tuple)) and noeud.elts:
                famille = self.liste(noeud)
            elif isinstance(noeud, ast.Call):
                famille = self.chaine(noeud)
            if famille and not self.gardee(noeud):
                extrait = " ".join(self.segment(noeud).split())[:160]
                trouves.append((noeud.lineno, famille, extrait))
        return trouves


# ---------------------------------------------------------------- C# et Rust
# Commentaires et chaînes ; les caractères évitent qu'un '"' ouvre une chaîne.
JETON = re.compile(
    r"(?P<com>//[^\n]*|/\*.*?\*/)|\"\"\".*?\"\"\"|(?:@\$?|\$@|\br#*)"
    r"\"(?:[^\"]|\"\")*\"#*|"
    r"\"(?:\\.|[^\"\\\n])*\"|'(?:\\.[^'\n]{0,8}|[^'\\\n])'", re.S)
LANCEMENT = re.compile(r"\b(FileName\s*=|ProcessStartInfo\s*\(|Process\.Start\s*\(|"
                       r"Command::new\s*\()\s*$")


def sites_accolades(source: str,
                    systeme: re.Pattern[str]) -> list[tuple[int, str, str]]:
    """Programme passé à ``ProcessStartInfo``, ``FileName`` ou ``Command``."""
    chaines: list[tuple[int, str]] = []

    def masquer(m: re.Match[str]) -> str:
        jeton = m[0]
        if m["com"]:
            return re.sub(r"[^\n]", " ", jeton)
        if jeton[0] != "'":
            ouvre, ferme = jeton.index('"'), jeton.rindex('"')
            chaines.append((m.start(), jeton[ouvre + 1:ferme]))
            return (jeton[:ouvre + 1] + re.sub(r"[^\n]", "_", jeton[ouvre + 1:ferme])
                    + jeton[ferme:])
        return "'" + "_" * (len(jeton) - 2) + "'"

    code = JETON.sub(masquer, source)

    def garde_sortante(entete: str, corps: str) -> bool:
        return bool(re.search(r"\bif\s*\(", entete) and systeme.search(entete)
                    and re.search(r"\b(return|throw|continue)\b", corps))

    blocs: list[tuple[int, int, str]] = []  # (ouverture, fermeture, en-tête)
    sorties: list[tuple[int, int]] = []  # (bloc parent, fin de la garde)
    pile: list[tuple[int, str]] = []
    depuis = 0
    for m in re.finditer(r"[{};]", code):
        i, entete = m.start(), code[depuis:m.start()]
        depuis = i + 1
        if m[0] == "{":
            pile.append((i, entete))
            continue
        if m[0] == "}" and pile:
            ouvre, entete = pile.pop()
            blocs.append((ouvre, i, entete))
            corps = code[ouvre:i]
        else:
            corps = entete if re.match(r"\s*if\b", entete) else ""
        if garde_sortante(entete, corps):
            sorties.append((pile[-1][0] if pile else -1, i))
    blocs += [(ouvre, len(code), entete) for ouvre, entete in pile]

    def gardee(position: int) -> bool:
        englobants = [(o, e) for o, f, e in blocs if o < position < f]
        debut = max(code.rfind(c, 0, position) for c in ";{}") + 1
        fin = code.find(";", position)
        textes = [code[debut:fin if fin > 0 else len(code)]]
        textes += [entete for _, entete in englobants]
        ouvertures = {-1} | {ouvre for ouvre, _ in englobants}
        return (any(map(systeme.search, textes))
                or any(re.search(r"(?i)\b\w*(windows|wsl)\w*\s*\(", t)
                       for t in textes[1:])
                or any(bloc in ouvertures and fin < position for bloc, fin in sorties))

    trouves = []
    for position, valeur in chaines:
        famille = famille_de(valeur)
        avant = code[max(0, position - 90):position]
        if famille and LANCEMENT.search(avant) and not gardee(position):
            numero = source.count("\n", 0, position) + 1
            ligne = source.split("\n")[numero - 1].strip()[:160]
            trouves.append((numero, famille, ligne))
    return trouves


# ------------------------------------------------------------------ analyse
CHARGEMENTS = {  # langage -> (famille, directive qui charge un fichier local)
    "rs": ("chemin_dep", r'^[ \t]*:dep\b[^\n]*\bpath\s*=\s*"([^"]+)"'),
    "cs": ("chemin_load", r'^[ \t]*#load[ \t]+"(?!nuget:)([^"\n]+)"'),
}


def cible_absente(arbre: Arbre, carnet: str, cible: str) -> bool:
    cible = cible.replace("\\\\", "/").replace("\\", "/")
    if re.match(r"([A-Za-z]:|/|~|\$)", cible) or "/" not in cible:
        return False  # absolu : hors champ ; nu : detect_bare_cross_dir_load
    if posixpath.basename(cible) in FOURNIS_PAR_LA_PLATEFORME:
        return False
    chemin = posixpath.normpath(posixpath.join(posixpath.dirname(carnet), cible))
    return not (chemin.startswith("..") or chemin in arbre.modes
                or chemin in arbre.dossiers or chemin.startswith(arbre.sous_modules))


def deroge(lignes: list[str], numero: int) -> bool:
    return any(DEROGATION.search(x) for x in lignes[max(0, numero - 2):numero])


def analyser(chemin: str, texte: str, arbre: Arbre) -> list[Site]:
    """Sites d'un fichier source (hors famille des scripts ``.sh``)."""
    if IGNORES.search(chemin) or not chemin.endswith(SOURCES):
        return []
    morceaux = unites(chemin, texte)
    systeme = noms_de_systeme([source for _, _, source in morceaux])
    sites: list[Site] = []
    for cellule, langage, source in morceaux:
        trouves: list[tuple[int, str, str]] = []
        if langage == "py":
            try:
                trouves = AnalysePython(source, systeme).sites()
            except (SyntaxError, ValueError, RecursionError):
                pass  # source illisible : d'autres gardes la jugent
        elif langage in ("cs", "rs"):
            trouves = sites_accolades(source, systeme)
        lignes = source.split("\n")
        if chemin.endswith(".ipynb") and langage in CHARGEMENTS:
            famille, motif = CHARGEMENTS[langage]
            for m in re.finditer(motif, source, re.M):
                if cible_absente(arbre, chemin, m[1]):
                    numero = source.count("\n", 0, m.start(1)) + 1
                    trouves.append((numero, famille, lignes[numero - 1].strip()))
        sites += [Site(famille, chemin, cellule, numero, extrait)
                  for numero, famille, extrait in trouves
                  if not deroge(lignes, numero)]
    return sites


# ---------------------------------------------------------------------- .sh
INVOCATION = re.compile(r"(?:^|[`$ >])\./((?:[\w.\-]+/)*[\w.\-]+\.sh)\b")


def resoudre(doc: str, rel: str, arbre: Arbre) -> str:
    """``./rel`` depuis le dossier du document, sinon depuis la racine."""
    local = posixpath.normpath(posixpath.join(posixpath.dirname(doc), rel))
    return local if local in arbre.modes else posixpath.normpath(rel)


def scripts_cites(textes: dict[str, str], arbre: Arbre) -> set[str]:
    cites = {resoudre(chemin, rel, arbre)
             for chemin, texte in textes.items() if chemin.endswith(DOCS)
             for rel in INVOCATION.findall(texte)}
    return cites & arbre.modes.keys()


def sh_non_executables(arbre: Arbre, scripts: set[str]) -> dict[str, Site]:
    """Parmi ``scripts``, ceux qu'un document invoque en ./x.sh sans bit x."""
    sans_bit = {s for s in scripts
                if arbre.modes.get(s) == "100644" and not IGNORES.search(s)}
    if not sans_bit:
        return {}
    noms = "|".join(sorted({re.escape(posixpath.basename(s)) for s in sans_bit}))
    revision = ["--cached"] if arbre.ref is None else []
    sortie = git("grep", *revision, "-z", "-I", "-n", "-E",
                 rf"\./([A-Za-z0-9_.-]+/)*({noms})",
                 *([] if arbre.ref is None else [arbre.ref]), "--",
                 *(f"*{e}" for e in DOCS), ok=(0, 1)).decode("utf-8", "replace")
    citations: list[tuple[str, int, str]] = []
    for champs in (ligne.split("\0") for ligne in sortie.split("\n")):
        if len(champs) == 3:
            doc = champs[0] if arbre.ref is None else champs[0].split(":", 1)[1]
            citations.append((doc, int(champs[1]), champs[2]))
    textes = arbre.lire(sorted({d for d, _, _ in citations} | sans_bit))
    trouves: dict[str, Site] = {}
    for doc, numero, ligne in citations:
        for rel in INVOCATION.findall(ligne):
            script = resoudre(doc, rel, arbre)
            if script not in sans_bit or script in trouves or IGNORES.search(doc):
                continue
            document = textes.get(doc, "")
            entete = "\n".join(textes.get(script, "").split("\n")[:5])
            nom = re.escape(posixpath.basename(script))
            if (re.search(rf"chmod[^\n]*({nom}|\*\.sh)", document)  # bit posé
                    or deroge(document.split("\n"), numero)
                    or DEROGATION.search(entete)):
                continue
            trouves[script] = Site("sh_non_executable", script, None, 1,
                                   f"{doc}:{numero}: {ligne.strip()[:100]}")
    return trouves


# -------------------------------------------------------------------- diff
def paires_du_diff(base: str, head: str | None) -> tuple[str, list]:
    """Merge-base, et (ancien chemin ou None, nouveau) des fichiers touchés."""
    fusion = git("merge-base", base, head or "HEAD").decode().strip()
    cible = ["--cached", fusion] if head is None else [fusion, head]
    brut = git("diff", "--name-status", "-z", "-M", "-l100000", *cible, "--")
    champs = iter(brut.decode("utf-8", "surrogateescape").split("\0"))
    paires: list[tuple[str | None, str]] = []
    for statut in filter(None, champs):
        chemin = next(champs)
        if statut[0] in "RC":
            paires.append((chemin, next(champs)))
        elif statut != "D":
            paires.append((None if statut == "A" else chemin, chemin))
    return fusion, paires


def cle(site: Site) -> tuple[str, str]:
    return site.famille, " ".join(site.extrait.split())


def nouveaux_sites(base: str, head: str | None) -> list[Site]:
    fusion, paires = paires_du_diff(base, head)
    avant, apres = Arbre(fusion), Arbre(head)
    textes_avant = avant.lire([a for a, _ in paires if a])
    textes_apres = apres.lire([n for _, n in paires if n.endswith(SOURCES + DOCS)])
    nouveaux: list[Site] = []
    for ancien, neuf in paires:
        if neuf not in textes_apres:
            continue
        connus: Counter[tuple[str, str]] = Counter()
        if ancien in textes_avant:
            connus.update(map(cle, analyser(ancien, textes_avant[ancien], avant)))
        for site in analyser(neuf, textes_apres[neuf], apres):
            if connus[cle(site)]:
                connus[cle(site)] -= 1
            else:
                nouveaux.append(site)

    anciens = {n: a for a, n in paires if a}
    scripts = {n for _, n in paires if n.endswith(".sh")}
    violations = sh_non_executables(apres, scripts | scripts_cites(textes_apres, apres))
    if violations:
        dette = sh_non_executables(avant, {anciens.get(s, s) for s in violations})
        nouveaux += [site for s, site in violations.items()
                     if anciens.get(s, s) not in dette]
    return nouveaux


def sites_des_fichiers(fichiers: list[str]) -> list[Site]:
    index = Arbre(None)
    chemins = [(Path(f).resolve().relative_to(REPO_ROOT) if Path(f).is_absolute()
                else Path(f)).as_posix() for f in fichiers]
    textes = index.lire(chemins)
    sites = [s for c, t in textes.items() for s in analyser(c, t, index)]
    scripts = {c for c in chemins if c.endswith(".sh")} | scripts_cites(textes, index)
    return sites + list(sh_non_executables(index, scripts).values())


def rendre(site: Site) -> str:
    pourquoi, correction = POURQUOI[site.famille]
    cellule = "" if site.cellule is None else f", cellule {site.cellule}"
    niveau = "BLOQUANT" if site.famille in BLOQUANTES else "consultatif"
    return (f"[{niveau}] {site.famille} : {site.chemin}{cellule}, ligne {site.ligne}\n"
            f"    {site.extrait}\n    Pourquoi : {pourquoi}\n"
            f"    Correction : {correction.replace('{chemin}', site.chemin)}")


def main(argv: list[str] | None = None) -> int:
    analyseur = argparse.ArgumentParser(
        description="Refuse les nouveaux sites qui cassent hors de Windows.")
    analyseur.add_argument("fichiers", nargs="*")
    analyseur.add_argument("--base", metavar="REF")
    analyseur.add_argument("--head", metavar="REF", help="défaut : l'index git")
    analyseur.add_argument("--json", action="store_true")
    args = analyseur.parse_args(argv)
    if not args.base and not args.fichiers:
        analyseur.error("donner --base REF ou des fichiers")
    if hasattr(sys.stdout, "reconfigure"):  # console cp1252
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    try:
        sites = (nouveaux_sites(args.base, args.head) if args.base
                 else sites_des_fichiers(args.fichiers))
    except (GitIllisible, ValueError) as exc:
        print(f"portabilite : lecture impossible ({exc})", file=sys.stderr)
        return 2
    sites = sorted(dict.fromkeys(sites), key=lambda s: (
        s.famille not in BLOQUANTES, s.chemin, s.cellule or 0, s.ligne))
    bloquants = sum(s.famille in BLOQUANTES for s in sites)
    if args.json:
        lignes = [asdict(s) | {"bloquant": s.famille in BLOQUANTES} for s in sites]
        print(json.dumps({"bloquants": bloquants, "sites": lignes},
                         ensure_ascii=False, indent=1))
    else:
        for site in sites:
            print(rendre(site))
        print(f"portabilite : {bloquants} site(s) bloquant(s), "
              f"{len(sites) - bloquants} consultatif(s)")
        if bloquants:
            print("Dérogation motivée, sur la ligne ou celle du dessus : "
                  "portabilite: ok <raison>")
    return 1 if bloquants else 0


if __name__ == "__main__":
    sys.exit(main())
