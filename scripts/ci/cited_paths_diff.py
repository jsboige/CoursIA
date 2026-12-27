"""Mesurer la régression des chemins cités entre deux arbres Git (#31335)."""
from __future__ import annotations

from collections import deque
from collections.abc import Iterable, Iterator
from concurrent.futures import ThreadPoolExecutor
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

SURFACES = (".md", ".qmd", ".ipynb", ".py", ".lean", ".cs")

#: Nombre de lecteurs paralleles de la preselection (`git cat-file`, `git grep`).
#:
#: La preselection rend un ENSEMBLE de chemins : l'ordre n'a aucune valeur
#: semantique, le parallelisme ne peut donc changer que le COUT, jamais le
#: verdict. La valeur est bornee par le nombre de coeurs reels,
#: avec un plancher de 1 et un plafond de 8.
#:
#: Elle est CALCULEE a chaque appel, et non figee a l'import : le nombre de
#: coeurs est une propriete de la machine d'execution, pas du fichier lu.
def threads_grep() -> int:
    """Nombre de lecteurs paralleles de la preselection."""
    return max(1, min(8, os.cpu_count() or 1))


class ErreurGit(RuntimeError):
    """Une lecture Git incomplète ne donne pas de verdict."""


def est_surface(rel: str) -> bool:
    return Path(rel).suffix.lower() in SURFACES


def _git(root, *args, stdin=None, codes=(0,)):
    p = subprocess.run(["git", "-c", "core.quotePath=false", "-C", str(root), *args], input=stdin, capture_output=True)
    if p.returncode not in codes or (p.stderr and args[0] == "grep"):
        raise ErreurGit(f"git {args[0]} (rc={p.returncode}) : {os.fsdecode(p.stderr).strip()[:240]}")
    return p.stdout


def _chemins(donnees):
    return [os.fsdecode(s) for s in donnees.split(b"\0") if s]


class IndexNoms:
    """Dire si un contenu porte l'un des noms, sans les essayer un par un.

    Chaque nom est rangé par suffixe (« .py », « .yaml »). Une seule
    expression cherche les suffixes ; à chaque point trouvé, les tranches qui
    finissent là sont confrontées à l'ENSEMBLE des noms, une tranche par
    longueur distincte. Le coût suit donc le contenu et le nombre de
    longueurs (une soixantaine pour les 5 855 noms de #32023), pas le nombre
    de noms.

    La réponse est celle d'une recherche de sous-chaîne, à l'octet : `a.py`
    est vu dans `data.pyc`, et une espace ou un accent dans un nom ne change
    rien. Seul un nom sans suffixe (« LICENSE ») n'offre aucun point où
    s'ancrer : il reste dans `sans_suffixe`, à la charge de l'appelant.
    """

    def __init__(self, noms: Iterable[str]) -> None:
        self.noms: set[bytes] = set()
        self.sans_suffixe: list[bytes] = []
        longueurs: dict[bytes, set[int]] = {}
        for nom in sorted({os.fsencode(n) for n in noms}):
            radical, _, suffixe = nom.rpartition(b".")
            if not suffixe or len(suffixe) == len(nom):
                self.sans_suffixe.append(nom)
                continue
            self.noms.add(nom)
            longueurs.setdefault(suffixe, set()).add(len(radical))
        # Un suffixe peut en commencer un autre (`.py`, `.pyi`). L'alternative
        # rend le plus long ; les plus courts sont rejoués depuis lui.
        ordre = sorted(longueurs, key=len, reverse=True)
        self._points = re.compile(rb"\.(" + b"|".join(map(re.escape, ordre)) + rb")")
        self._tranches = {
            lu: [(len(s) + 1, sorted(longueurs[s])) for s in ordre if lu.startswith(s)]
            for lu in ordre}

    def cite(self, contenu: bytes) -> bool:
        """Le contenu porte-t-il l'un des noms à suffixe ?"""
        if not self.noms:
            return False
        for m in self._points.finditer(contenu):
            point = m.start()
            for suite, radicaux in self._tranches[m[1]]:
                fin = point + suite
                for n in radicaux:
                    if n > point:
                        break
                    if contenu[point - n:fin] in self.noms:
                        return True
        return False

    def cite_texte(self, texte: str) -> bool:
        """La même question sur un texte décodé, noms sans suffixe compris."""
        contenu = texte.encode("utf-8", "surrogatepass")
        return self.cite(contenu) or any(nom in contenu for nom in self.sans_suffixe)


def _blobs(root, demandes: Iterable[tuple[str, bytes]]) -> Iterator[tuple[str, bytes]]:
    """Lire des blobs `(rel, oid)` dans l'ordre, par un seul `git cat-file`."""
    demandes = list(demandes)
    if not demandes:
        return
    with tempfile.TemporaryFile() as oids:
        oids.write(b"".join(oid + b"\n" for _, oid in demandes))
        oids.seek(0)
        with subprocess.Popen(["git", "-C", str(root), "cat-file", "--batch", "--buffer"],
                              stdin=oids, stdout=subprocess.PIPE) as cat:
            for rel, oid in demandes:
                entete = cat.stdout.readline().split()
                if len(entete) != 3 or entete[:2] != [oid, b"blob"]:
                    raise ErreurGit(f"blob illisible : {rel}")
                contenu = cat.stdout.read(int(entete[2]))
                if len(contenu) != int(entete[2]) or cat.stdout.read(1) != b"\n":
                    raise ErreurGit(f"blob incomplet : {rel}")
                yield rel, contenu
            if cat.wait():
                raise ErreurGit("git cat-file a échoué")


class Arbre:
    """Métadonnées d'une révision ; seuls les blobs des sources utiles sont lus."""
    def __init__(self, root, rev):
        self.root = root
        self.rev = rev
        self.fichiers = {}
        self.liens = {}
        self.dossiers = set()
        for entree in _git(root, "ls-tree", "-r", "-z", rev).split(b"\0"):
            if entree:
                meta, chemin = entree.split(b"\t", 1)
                mode, _, oid = meta.split()
                rel = os.fsdecode(chemin)
                self.fichiers[rel] = (mode, oid)
                if mode == b"120000":
                    self.liens[rel] = os.fsdecode(_git(root, "cat-file", "blob", oid))
                self.dossiers.update(p.as_posix() for p in Path(rel).parents)
        self.racine = {p.split("/", 1)[0] for p in self.fichiers}
        self.prefiltre_carnets = {}

    def dereference(self, chemin):
        """Résoudre les symlinks relatifs suivis, sans sortir de l'arbre Git."""
        parts = deque(Path(chemin).parts)
        parents = []
        sauts = 0
        while parts:
            part = parts.popleft()
            if part == "..":
                if not parents:
                    return None
                parents.pop()
                continue
            parents.append(part)
            lien = self.liens.get("/".join(parents))
            if lien is not None:
                sauts += 1
                if sauts > 40 or os.path.isabs(lien):
                    return None
                parents.pop()
                parts.extendleft(reversed(Path(lien).parts))
        return "/".join(parents)

    def entree(self, rel):
        if rel in self.liens:
            rel = self.dereference(rel)
        return self.fichiers.get(rel)

    def textes(self, sources):
        demandes = []
        for rel in sorted(sources):
            entree = self.entree(rel)
            if entree is None:
                continue  # lien symbolique pendant
            mode, oid = entree
            if mode not in (b"100644", b"100755"):
                raise ErreurGit(f"source sans blob ordinaire : {rel}")
            demandes.append((rel, oid))
        for rel, contenu in _blobs(self.root, demandes):
            try:
                texte = contenu.decode("utf-8")
                filtre = self.prefiltre_carnets.get(rel)
                if filtre is not None:
                    # grep voit aussi les sorties et les métadonnées. Préserver
                    # les fragments de cellules avant de payer le scan AST.
                    carnet = json.loads(texte)
                    if not any(filtre.cite_texte("".join(c.get("source", [])))
                               for c in carnet.get("cells", [])):
                        continue
                yield rel, texte
            except (UnicodeDecodeError, json.JSONDecodeError):
                continue  # même périmètre texte que l'inventaire complet


def _renommages(root, base, head):
    brut = _git(root, "diff", "--name-status", "-z", "--diff-filter=R", "-M",
                base, head, "--")
    champs = iter(_chemins(brut))
    return {nouveau: ancien for _, ancien, nouveau in zip(champs, champs, champs, strict=True)}


def _grep(arbre: Arbre, mode: str, motifs: Iterable[str], globs: Iterable[str]) -> set[str]:
    """Une passe `git grep -l` : l'ensemble des chemins dont le contenu répond."""
    lignes = os.fsencode("\n".join(sorted(motifs)) + "\n")
    brut = _git(arbre.root, "grep", f"--threads={threads_grep()}", "--no-textconv", "-z", "-l",
                mode, "-f", "-", arbre.rev, "--", *globs, stdin=lignes, codes=(0, 1))
    prefixe = arbre.rev + ":"
    return {p.removeprefix(prefixe) for p in _chemins(brut)}


def _surfaces_citant(arbre: Arbre, noms: Iterable[str]) -> set[str]:
    """Les surfaces qui portent l'un des noms : UNE lecture du corpus.

    `git grep -F` essaie les motifs fixes l'un après l'autre : 100 noms =
    14,3 s, 1 000 = 79,9 s, 5 660 = 449,8 s (19/12/2026). Lire chaque blob
    une seule fois et confronter ses suffixes à l'ensemble des noms rend le
    même ensemble de chemins, à un coût fixé par la taille du corpus. Les
    blobs, et non les noms, sont répartis entre les lecteurs parallèles.

    Périmètre identique à celui de `git grep <rév> -- **/*.ext` : fichiers
    ordinaires, extension sans égard à la casse, liens symboliques non
    suivis. Les noms sans suffixe gardent la voie `git grep`, en une passe.
    """
    index = IndexNoms(noms)
    trouves = set()
    if index.noms:
        chemins: dict[bytes, list[str]] = {}
        for rel, (mode, oid) in arbre.fichiers.items():
            if mode.startswith(b"100") and rel.lower().endswith(SURFACES):
                chemins.setdefault(oid, []).append(rel)
        demandes = [(rels[0], oid) for oid, rels in chemins.items()]
        k = threads_grep()

        def chercher(lot):
            return [rel for rel, contenu in _blobs(arbre.root, lot) if index.cite(contenu)]

        with ThreadPoolExecutor(max_workers=k) as pool:
            for cites in pool.map(chercher, (demandes[i::k] for i in range(k))):
                for rel in cites:
                    trouves.update(chemins[arbre.fichiers[rel][1]])
    if index.sans_suffixe:
        trouves |= _grep(arbre, "-F", map(os.fsdecode, index.sans_suffixe),
                         [":(glob,icase)**/*" + ext for ext in SURFACES])
    return trouves


def _referents(arbre, noms):
    """Présélection par nom de cible ; la décision appartient au parseur de surface.

    Dans un carnet JSON, les caractères ASCII peuvent être échappés en Unicode,
    et un tableau source peut couper un nom en plein milieu : dans ce dernier
    cas, une chaîne JSON se termine par un préfixe propre du nom.
    """
    if not noms:
        return set()

    candidats = _surfaces_citant(arbre, noms)
    # Le nom apparaît après la dernière barre, un guillemet du code ou
    # l'ouverture d'une chaîne source JSON. Les alias de dossiers peuvent
    # aussi être le premier segment d'une citation en prose.
    bord = r"""(^|/|["']|\\u002[27fF])"""
    if arbre.liens:
        bord = r"(^|[^[:alnum:]_.-]|\\u[[:xdigit:]]{4})"
    taille = sum(len(nom) * (len(nom) - 1) // 2 for nom in noms)
    if taille <= 16_384:
        prefixes = sorted({nom[:i] for nom in noms for i in range(1, len(nom))})
        lexique = "|".join(re.escape(p) for p in prefixes)
    else:
        # Borne la compilation ERE lors d'un retrait massif. Le filtre de
        # texte sur les cellules utilise toujours les noms entiers ensuite.
        lexique = r"[[:alnum:]_.-]+"
    motifs = set()
    if lexique:
        motifs.add(bord + "(" + lexique + r')"[[:space:]]*(,|$)')
    for lettre in set("".join(noms)):
        hexad = f"{ord(lettre):04x}"
        hexad = re.sub("[a-f]", lambda m: "[" + m[0] + m[0].upper() + "]", hexad)
        motifs.add(r"\\u" + hexad)
    return candidats | _grep(arbre, "-E", motifs, [":(glob,icase)**/*.ipynb"])


def scan_diff(root, ref, tete, scanner, extensions):
    head = _git(root, "rev-parse", "--verify", "--end-of-options", tete + "^{commit}").decode().strip()
    ident = _git(root, "rev-parse", "--verify", "--end-of-options", ref + "^{commit}").decode().strip()
    base = _git(root, "merge-base", ident, head).decode().strip()
    avant, apres = Arbre(root, base), Arbre(root, head)
    changes = {p for p in apres.fichiers
               if est_surface(p) and avant.entree(p) != apres.entree(p)}
    perdus = ((avant.fichiers.keys() | avant.dossiers)
              - (apres.fichiers.keys() | apres.dossiers))
    retires = {Path(p).name for p in perdus if Path(p).suffix[1:] in extensions}
    noms = {nom for nom in retires if re.fullmatch(r"[a-zA-Z0-9_.-]+", nom)}
    hors_alphabet = len(retires - noms)
    if perdus or avant.liens != apres.liens:
        # Un lien de fichier peut changer de cible sous un autre basename ;
        # un lien de dossier apparaît comme composant plutôt que comme suffixe.
        noms.update(Path(p).name for p in avant.liens.keys() | apres.liens.keys()
                    if re.fullmatch(r"[a-zA-Z0-9_.-]+", Path(p).name))
    referents = _referents(apres, noms)
    index = IndexNoms(noms)
    if noms:
        # git grep ne suit pas les liens : leurs propres sources passent par
        # la lecture du blob cible dans l'arbre qui les porte.
        referents.update(p for p in apres.liens if est_surface(p))
    if noms:
        apres.prefiltre_carnets = {rel: index for rel in referents - changes
                                   if rel.lower().endswith(".ipynb")}
    sources = changes | referents
    racine = avant.racine | apres.racine  # une racine retirée reste une citation du dépôt
    resultat = scanner(apres, sources, racine)
    resultat.preselection = {"noms": len(noms), "sans_suffixe": len(index.sans_suffixe),
                             "hors_alphabet": hors_alphabet}
    chemin_baseline = "scripts/tests/baseline_cited_paths.json"
    baseline = None
    if chemin_baseline in avant.fichiers:
        baseline = _git(root, "cat-file", "blob", avant.fichiers[chemin_baseline][1])
    if not resultat.non_resolus:
        return resultat, baseline
    anciens = _renommages(root, base, head)
    origines = {anciens.get(j.source, j.source) for j in resultat.non_resolus}
    sources_avant = {p for p in origines if p in avant.fichiers and est_surface(p)}
    originaux = scanner(avant, sources_avant, avant.racine)
    connus = {j.cle for j in originaux.non_resolus}
    # Une origine absente de l'arbre de base (fichier deplace ET reecrit
    # au-dela du seuil de similarite : le renommage n'est pas detecte) ne peut
    # pas etre relue -- la baseline est indexee par (source, cible), et la
    # source de tete n'y figure pas. Sans remede, une PR qui deplace un
    # fichier cite est bloquee par une dette qu'elle n'a pas creee. On
    # cherche alors la CIBLE dans l'arbre de base : si la base portait DEJA
    # cette citation cassee, depuis une source qui n'existe plus en tete (le
    # fichier a ete deplace), la dette est anterieure a la PR.
    orphelins = {j.cle for j in resultat.non_resolus
                 if anciens.get(j.source, j.source) not in avant.fichiers}
    connus_cible: set[str] = set()
    if orphelins:
        # Meme filtre ASCII que les noms de `scan_diff` : `_referents` encode
        # les motifs en ASCII, un nom non-ASCII le ferait lever. Un nom non
        # ASCII n'est donc pas recherche : la dette reste comptee comme
        # nouvelle (le rouge par defaut), jamais masquee.
        cibles = {Path(j.target).name for j in resultat.non_resolus
                  if j.cle in orphelins and Path(j.target).name
                  and re.fullmatch(r"[a-zA-Z0-9_.-]+", Path(j.target).name)}
        if cibles:
            # Scan de la BASE, restreint aux fichiers qui ont DISPARU de la
            # tete : une citation cassee lue dans un fichier qui existe
            # encore en tete n'absorbe rien (le filtre `j.source not in
            # apres.fichiers` l'ejectait de toute facon) -- on ne paie donc
            # pas son analyse.
            referents_base = {p for p in _referents(avant, cibles)
                              if p not in apres.fichiers}
            # Meme filtre que du cote tete : `git grep` voit aussi les
            # SORTIES d'un carnet, alors qu'une citation vit dans les
            # CELLULES. Un carnet dont les cellules ne nomment aucune des
            # cibles ne peut pas porter la citation qu'on cherche.
            index_base = IndexNoms(cibles)
            avant.prefiltre_carnets = {rel: index_base for rel in referents_base
                                       if rel.lower().endswith(".ipynb")}
            base_cible = scanner(avant, referents_base, avant.racine)
            connus_cible = {j.target for j in base_cible.non_resolus
                            if j.source not in apres.fichiers}
    resultat.non_resolus = [j for j in resultat.non_resolus
                            if (anciens.get(j.source, j.source), j.target) not in connus
                            and not (j.cle in orphelins and j.target in connus_cible)]
    return resultat, baseline
