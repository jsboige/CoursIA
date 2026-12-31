#!/usr/bin/env python3
"""Selection des tests d'integrite joues sur l'ARBRE FUSIONNE.

Le probleme (mesure du 2026-12-18, journal ``merge_ready`` du 18/12,
7 786 enregistrements, 9 passes) : l'etape 5quinquies de ``merge_ready``
joue la suite d'integrite entiere sur l'arbre fusionne de **chaque**
candidat. Mesures sur la machine du coordinateur (32 coeurs, charge 97 %) :

- suite d'integrite entiere : **102,19 s** (224 tests) ;
- une evaluation de PR qui aboutit : **4 a 10 min** (journal : 3 merges en
  29,3 min ; 9 merges en 35,5 min ; 26 merges en 160,8 min) ;
- budget de passe : **2 700 s** -> la passe laisse **219 a 376 PRs non
  evaluees** (``pass-budget-exceeded``).

Autrement dit : la suite d'integrite coute ~102 s pour **une seule PR**, et
elle est rejouee integralement pour chaque candidat alors que **le verdict
d'un test ne depend du DIFF que si le DIFF touche un chemin que ce test
LIT**.

Ce module selectionne donc les tests a jouer, a partir du DIFF de la PR et
d'un jeu de chemins lus **volontairement large** (une SUR-APPROXIMATION)
par test :

- **fail-CLOSED** : un fichier modifie qui n'appartient a AUCUN jeu declare
  (ni lecture, ni « lu par personne ») fait jouer **TOUS** les tests -- on ne
  suppose pas l'inconnu ;
- un test **sans lecture declaree** est joue : on ne suppose pas qu il ne
  lit rien ;
- la selection est une **fonction pure** des deux entrees : aucun disque,
  aucun reseau, aucune horloge -- donc testable seule.

**Ce que la selection ne peut pas faire** : les tests dont l'instrument lit
l'ARBRE ENTIER (le registre anti-entropie rejoue un instrument reel sur
l'arbre fusionne) dependent de l'ensemble du depot, pas du diff : ils sont
joues quel que soit le diff. La selection ne touche donc que le **reste**
de la suite ; le terme dominant (l'instrument anti-entropie) est traite
par ailleurs (#32853).

Les jeux de chemins sont **relus a la main** a la revue : c'est LA surface
de risque de ce module (un jeu trop etroit = un test non joue qui aurait
pu rougir). Le temoin `scripts/tests/test_integrity_selection.py` verifie
aussi que **tout** test d'integrite declare ses lectures : un test ajoute a
la suite sans declaration fait echouer la CI, au lieu de disparaitre
silencieusement de la selection.

Usage (dans ``premerge_combined_check.py``)::

    from integrity_selection import selectionner
    a_jouer = selectionner(INTEGRITY_TESTS, chemins_modifies)
"""

from __future__ import annotations

#: Motifs de chemins LUS par chaque test d'integrite. La cle est le
#: FICHIER du test (les entrees ``fichier::noeud`` retombent sur leur
#: fichier). Un motif est :
#:
#: - ``dossier/**``   -> le chemin est sous ``dossier/`` ;
#: - ``**/nom``       -> le chemin se termine par ``/nom`` ;
#: - ``*.ext``        -> le chemin se termine par ``.ext`` ;
#: - ``a/b/c.py``     -> le chemin est exactement celui-la ;
#: - ``**``           -> le test lit l'ARBRE ENTIER : il est toujours joue.
#:
#: Les jeux sont ecrits LARGES (un prefixe de dossier entier plutot qu'un
#: fichier) : la sur-approximation protege, l'etroitesse met en danger.
LECTURES: dict[str, tuple[str, ...]] = {
    # Le registre des paires jumelles et les carnets qu'il decrit.
    "scripts/notebook_tools/tests/test_twin_registry_integrity.py": (
        "MyIA.AI.Notebooks/**",
        "scripts/notebook_tools/**",
    ),
    "scripts/notebook_tools/tests/test_twin_index_collisions.py": (
        "MyIA.AI.Notebooks/**",
        "scripts/notebook_tools/**",
    ),
    # L'inventaire Lean : le lac GameTheory et les fichiers .lean du depot.
    "scripts/lean/tests/test_check_lean_inventory.py": (
        "MyIA.AI.Notebooks/GameTheory/**",
        "*.lean",
    ),
    # Les claims quantitatifs de prose : les documents.
    "scripts/notebook_tools/tests/test_check_prose_quantitative_claims.py": (
        "*.md",
    ),
    # Le registre anti-entropie : son instrument reel lit l'ARBRE FUSIONNE
    # (il inventorie le depot) -> son verdict depend de TOUT l'arbre, pas
    # du diff. Il est donc joue quel que soit le diff : la declaration est
    # `**`, pas un jeu de chemins. C'est le terme dominant du cout de la
    # suite (107,65 s mesure le 18/12), traite ailleurs (#32853).
    "scripts/tests/test_anti_entropy_register.py": (
        "**",
    ),
    # Les doublons de theoremes Lean.
    "scripts/lean/tests/test_lean_theorem_duplicates.py": (
        "*.lean",
    ),
    # Les dates de naissance des projets Lean : les lakefiles suivis (lean et
    # toml), le registre des dates et la page qui les affiche.
    "scripts/lean/tests/test_lean_material_map.py": (
        "*.lean",
        "**/lakefile.toml",
        "scripts/lean/**",
        "docs/reference/lean-material-map.md",
    ),
    # Le gauntlet des gardes : ses scripts.
    "scripts/tests/test_guard_gauntlet.py": (
        "scripts/ci/**",
        "scripts/tests/test_guard_gauntlet.py",
    ),
    # L'action heal-worktree : son action et les workflows qu'elle touche.
    "scripts/tests/test_heal_worktree_action.py": (
        ".github/**",
    ),
    # Le cliquet de taille des scripts : les scripts et leurs epingles.
    "scripts/tests/test_script_size_ratchet.py": (
        "scripts/**",
    ),
    # Le baseline de densite pedagogique : le JSON commite et ses fragments.
    "scripts/notebook_tools/tests/test_pedagogy_density_update_baseline.py": (
        "scripts/notebook_tools/**",
    ),
    # L'index de parite des paires jumelles : le registre et les carnets.
    "scripts/notebook_tools/tests/test_twin_index_collisions_ordinal_date.py": (
        "scripts/notebook_tools/**",
        "MyIA.AI.Notebooks/**",
    ),
    # Le registre d'axiomes et ses freres i18n : le manifeste des lacs, le
    # fichier de decisions, l'organ et le workflow Lean.
    "scripts/tests/test_axiom_i18n_siblings.py": (
        "scripts/lean/**",
        "*.lean",
        ".github/workflows/lean-build.yml",
    ),
    # Le garde de couverture des testpaths : son baseline, son inventaire et
    # les workflows qui declarent les jobs.
    "scripts/tests/test_check_testpaths_coverage.py": (
        "scripts/tests/**",
        ".github/**",
    ),
    # Le manifeste de curriculum : le JSON livre et les carnets qu'il decrit.
    "scripts/tests/test_curriculum_qualification.py": (
        "docs/curriculum/**",
        "MyIA.AI.Notebooks/**",
    ),
}

#: Motifs de chemins lus par AUCUN test d'integrite. Un diff qui ne touche
#: que ces chemins ne peut changer le verdict d'aucun test : c'est la
#: DECLARATION qui autorise l'absence d'un test dans la selection. Elle est
#: aussi relue a la main -- un fichier de cette liste que l'un des tests
#: lirait casserait le fail-CLOSED.
HORS_CHAMP: tuple[str, ...] = (
    "*.csv",
    "*.cs",
    "*.csproj",
    "*.sln",
    "*.rs",
    "*.txt",
    "*.toml",
    "*.png",
    "*.jpg",
    "*.svg",
    "*.gif",
    "*.html",
    "*.pptx",
    "*.pdf",
)


def fichier_de(entree: str) -> str:
    """``chemin::noeud`` -> ``chemin``."""
    return entree.split("::", 1)[0]


def matche(chemin: str, motif: str) -> bool:
    """Le chemin correspond-il au motif ? (semantique simple, explicite)."""
    if motif == "**":
        # Le motif « tout l arbre » : un test dont l instrument lit le
        # depot entier est joue quel que soit le diff.
        return True
    if motif.endswith("/**"):
        prefixe = motif[:-3].rstrip("/")
        return chemin.startswith(prefixe + "/")
    if motif.startswith("**/"):
        return chemin.endswith(motif[3:])
    if motif.startswith("*."):
        return chemin.endswith(motif[1:])
    return chemin == motif


def _tous_les_motifs() -> tuple[str, ...]:
    """Les motifs qui DECLARENT un chemin connu.

    Le motif ``**`` est exclu : il dit qu'un test lit tout l'arbre, pas que
    tout chemin du depot est connu. Le confondre ferait disparaitre le
    fail-CLOSED (tout chemin deviendrait « connu »).
    """
    motifs: list[str] = []
    for lectures in LECTURES.values():
        motifs.extend(motif for motif in lectures if motif != "**")
    motifs.extend(HORS_CHAMP)
    return tuple(motifs)


def lectures_de(entree: str) -> tuple[str, ...]:
    """Les chemins lus par l'entree (jeu large declare)."""
    return LECTURES.get(fichier_de(entree), ())


def chemin_connu(chemin: str) -> bool:
    """Le chemin est-il couvert par une declaration (lecture ou hors-champ) ?"""
    return any(matche(chemin, motif) for motif in _tous_les_motifs())


def selectionner(entrees: list[str], chemins_modifies: list[str]) -> list[str]:
    """Les tests a jouer pour un diff donne.

    ``entrees`` : les entrees d'integrite (chemin ou ``chemin::noeud``).
    ``chemins_modifies`` : les chemins RELATIFS a la racine modifies par la
    PR (base..tete).

    Renvoie la liste des entrees a jouer. **Fail-CLOSED** : un chemin
    modifie inconnu declenche la liste ENTIERE ; un diff vide aussi.
    """
    if not chemins_modifies:
        return list(entrees)
    for chemin in chemins_modifies:
        if not chemin_connu(chemin):
            return list(entrees)
    modifies = list(chemins_modifies)
    retenues: list[str] = []
    for entree in entrees:
        lectures = lectures_de(entree)
        if not lectures:
            # Pas de lecture declaree : on ne sait pas -> on joue.
            retenues.append(entree)
            continue
        if any(matche(chemin, motif)
               for chemin in modifies for motif in lectures):
            retenues.append(entree)
    return retenues
