"""Mesurer la régression des chemins cités entre deux arbres Git (#31335)."""
from __future__ import annotations

from collections import deque
import json
import os
import re
import subprocess
from pathlib import Path

SURFACES = (".md", ".qmd", ".ipynb", ".py", ".lean", ".cs")

# Nombre de threads de la passe `git grep` de `_referents`.
#
# Pourquoi ce nombre n'est plus 1 : la passe `-F` (noms entiers, TOUTES les
# surfaces) est la branche couteuse de l'organe, et son cout est lineaire en
# le nombre de noms. Sur un deplacement de masse (la migration miroir de
# `twin_pairs.d`, #31742), la base perd 8 189 chemins, dont 8 159 sont des
# RENOMMAGES git -- l'organe les traite comme des suppressions, ce qui porte
# la preselection a 5 654 basenames. A `--threads=1`, la passe seule depasse
# le plafond interne de 540 s du step `cited_paths` : le job finit en ROUGE
# NOMME « mesure INCOMPLETE » (rc=124), jamais en vert muet.
#
# Mesure (hote 20 CPU, clone local, passe `-F` sur les six globs de surface) :
#   300 noms  : 89,6 s a --threads=1,  24,3 s a --threads=4, 16,1 s a --threads=8
#   (facteur 5,6 entre 1 et 8 threads)
#
# Pourquoi le parallelisme ne change pas le verdict : `git grep -l` rend un
# ENSEMBLE de chemins (`-l` : un nom par fichier qui correspond). L'ordre de
# sortie n'a aucune valeur semantique ici -- le resultat est immediately
# converti en `set` (ligne plus bas), et l'aval de l'organe ne lit que cet
# ensemble. Le nombre de threads ne peut donc changer QUE le cout, jamais
# les fichiers trouves.
#
# Pourquoi 8 et pas `os.cpu_count()` : le pas tourne sur un pool Linux
# auto-heberge, dont la capacity CPU n'est pas celle du poste de mesure, et
# un `git grep` a un cout surtout disks (lecture des blobs de surface). Un
# nombre FIXE evite que la mesure depende de la machine ou du jour, et 8 est
# deja le point mesure (le gain 8 -> 16 est marginal sur 300 noms).
_THREADS_GREP = 8


class ErreurGit(RuntimeError):
    """Une lecture Git incomplète ne donne pas de verdict."""


def est_surface(rel: str) -> bool:
    return Path(rel).suffix.lower() in SURFACES


def _git(root, *args, stdin=None, codes=(0,)):
    p = subprocess.run(["git", "-C", str(root), *args], input=stdin, capture_output=True)
    if p.returncode not in codes or (p.stderr and args[0] == "grep"):
        raise ErreurGit(f"git {args[0]} (rc={p.returncode}) : {os.fsdecode(p.stderr).strip()[:240]}")
    return p.stdout


def _chemins(donnees):
    return [os.fsdecode(s) for s in donnees.split(b"\0") if s]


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
        if not sources:
            return
        with subprocess.Popen(["git", "-C", str(self.root), "cat-file", "--batch"],
                              stdin=subprocess.PIPE, stdout=subprocess.PIPE) as cat:
            try:
                for rel in sorted(sources):
                    entree = self.entree(rel)
                    if entree is None:
                        continue  # lien symbolique pendant
                    mode, oid = entree
                    if mode not in (b"100644", b"100755"):
                        raise ErreurGit(f"source sans blob ordinaire : {rel}")
                    cat.stdin.write(oid + b"\n")
                    cat.stdin.flush()
                    entete = cat.stdout.readline().split()
                    if len(entete) != 3 or entete[:2] != [oid, b"blob"]:
                        raise ErreurGit(f"blob illisible : {rel}")
                    contenu = cat.stdout.read(int(entete[2]))
                    if len(contenu) != int(entete[2]) or cat.stdout.read(1) != b"\n":
                        raise ErreurGit(f"blob incomplet : {rel}")
                    try:
                        texte = contenu.decode("utf-8")
                        filtre = self.prefiltre_carnets.get(rel)
                        if filtre is not None:
                            # grep voit aussi les sorties et les métadonnées. Préserver
                            # les fragments de cellules avant de payer le scan AST.
                            carnet = json.loads(texte)
                            if not any(filtre.search("".join(c.get("source", [])))
                                       for c in carnet.get("cells", [])):
                                continue
                        yield rel, texte
                    except (UnicodeDecodeError, json.JSONDecodeError):
                        continue  # même périmètre texte que l'inventaire complet
            finally:
                cat.stdin.close()
            if cat.wait():
                raise ErreurGit("git cat-file a échoué")


def _renommages(root, base, head):
    brut = _git(root, "diff", "--name-status", "-z", "--diff-filter=R", "-M",
                base, head, "--")
    champs = iter(_chemins(brut))
    return {nouveau: ancien for _, ancien, nouveau in zip(champs, champs, champs, strict=True)}


def _referents(arbre, noms):
    """Présélection par nom de cible ; la décision appartient au parseur de surface.

    Dans un carnet JSON, les caractères ASCII peuvent être échappés en Unicode,
    et un tableau source peut couper un nom en plein milieu : dans ce dernier
    cas, une chaîne JSON se termine par un préfixe propre du nom.
    """
    if not noms:
        return set()

    def chercher(mode, motifs, globs):
        lignes = ("\n".join(sorted(motifs)) + "\n").encode("ascii")
        fichiers = _git(arbre.root, "grep", f"--threads={_THREADS_GREP}", "--no-textconv", "-z", "-l", mode, "-f", "-",
                        arbre.rev, "--", *globs, stdin=lignes, codes=(0, 1))
        prefixe = arbre.rev + ":"
        return {p.removeprefix(prefixe) for p in _chemins(fichiers)}

    globs = [":(glob,icase)**/*" + ext for ext in SURFACES]
    candidats = chercher("-F", noms, globs)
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
    return candidats | chercher("-E", motifs, [":(glob,icase)**/*.ipynb"])


def scan_diff(root, ref, tete, scanner, extensions):
    head = _git(root, "rev-parse", "--verify", "--end-of-options", tete + "^{commit}").decode().strip()
    ident = _git(root, "rev-parse", "--verify", "--end-of-options", ref + "^{commit}").decode().strip()
    base = _git(root, "merge-base", ident, head).decode().strip()
    avant, apres = Arbre(root, base), Arbre(root, head)
    changes = {p for p in apres.fichiers
               if est_surface(p) and avant.entree(p) != apres.entree(p)}
    perdus = ((avant.fichiers.keys() | avant.dossiers)
              - (apres.fichiers.keys() | apres.dossiers))
    noms = {Path(p).name for p in perdus if Path(p).suffix[1:] in extensions
            and re.fullmatch(r"[a-zA-Z0-9_.-]+", Path(p).name)}
    if perdus or avant.liens != apres.liens:
        # Un lien de fichier peut changer de cible sous un autre basename ;
        # un lien de dossier apparaît comme composant plutôt que comme suffixe.
        noms.update(Path(p).name for p in avant.liens.keys() | apres.liens.keys()
                    if re.fullmatch(r"[a-zA-Z0-9_.-]+", Path(p).name))
    referents = _referents(apres, noms)
    if noms:
        # git grep ne suit pas les liens : leurs propres sources passent par
        # la lecture du blob cible dans l'arbre qui les porte.
        referents.update(p for p in apres.liens if est_surface(p))
    if noms:
        motif = re.compile("|".join(re.escape(nom) for nom in sorted(noms)))
        apres.prefiltre_carnets = {rel: motif for rel in referents - changes
                                   if rel.lower().endswith(".ipynb")}
    sources = changes | referents
    racine = avant.racine | apres.racine  # une racine retirée reste une citation du dépôt
    resultat = scanner(apres, sources, racine)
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
            motif = re.compile("|".join(re.escape(nom) for nom in sorted(cibles)))
            avant.prefiltre_carnets = {rel: motif for rel in referents_base
                                       if rel.lower().endswith(".ipynb")}
            base_cible = scanner(avant, referents_base, avant.racine)
            connus_cible = {j.target for j in base_cible.non_resolus
                            if j.source not in apres.fichiers}
    resultat.non_resolus = [j for j in resultat.non_resolus
                            if (anciens.get(j.source, j.source), j.target) not in connus
                            and not (j.cle in orphelins and j.target in connus_cible)]
    return resultat, baseline
