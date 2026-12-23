"""Genere ``france_csp_ours.png`` : la coloration CSP du graphe routier France.

Volet CSP de l'exemple canonique France (issue #30640, critere C3 de la revue
de fermeture) : la carte de ``gen_france_map.py`` ne sert pas seulement au plus
court chemin — le meme graphe (20 villes, 26 routes) porte une colouration a 3
couleurs resolue par un moteur CSP du depot, avec les heuristiques « du coffre
de voiture » visibles : MRV (la variable au domaine le plus restreint d'abord),
LCV (la valeur qui restreint le moins les voisines d'abord) et la coherentie
d'arcs AC3 / forward checking (chaque affectation filtre les domaines voisins).

Le graphe et ses donnees ne sont pas dupliques : ils sont importes de
``gen_france_map.py`` (positions OSM, distances OSRM, meme jour 2026-12-05) —
une seule source verite pour la carte et sa colouration.

Le script rend :
  - la trace du solveur : ordre MRV des variables avec la taille des domaines
    au moment du choix, filtrages AC3 par affectation, backtracks ;
  - la figure : la carte coloree (deux villes voisines ne partagent jamais la
    meme couleur) avec, en surimpression, l'ordre MRV de chaque ville ;
  - les controles : 3 couleurs suffisent (solution propre verifiee arete par
    arete) et 2 couleurs ne suffisent pas (un cycle impair est trouve).

Usage : ``python slides/S3-acculturation/images/gen_france_csp.py``
"""
from __future__ import annotations

import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

import gen_france_map as gfm  # noqa: E402  (meme repertoire, see sys.path above)

import matplotlib  # noqa: E402

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402

COULEURS = ("Rouge", "Vert", "Bleu")
TEINTES = {"Rouge": "#DC2626", "Vert": "#16A34A", "Bleu": "#2563EB"}

# Badges MRV regles a la main dans le cluster sud (points depuis le centre du
# disque) : le miroir automatique des etiquettes y chevauche les voisins.
BADGES = {
    "Gap": (13.0, 2.0),
    "Aix-en-Provence": (11.0, 7.0),
    "Marseille": (-12.0, -2.0),
    "Nîmes": (9.0, -8.0),
}

# Etiquettes locales : « Nîmes » recouvrait le noeud Montpellier avec l'offset
# partage de la carte ; ici il descend sous son propre noeud.
ETIQUETTES_CSP = {"Nîmes": (0.0, -16.0)}


# ---------------------------------------------------------------------------
# Moteur CSP : MRV + LCV + AC3 (forward checking), trace a l'appui.
# ---------------------------------------------------------------------------


class SolveurCSP:
    """Coloration du graphe routier : voisin != meme couleur.

    Le domaine de chaque ville est l'ensemble des couleurs ; une contrainte
    unaire binaire (a != b) relie toute paire de villes voisines. L'AC3 filtre
    les domaines a chaque affectation : affecter une ville retire sa couleur du
    domaine de chaque voisine non affectee ; si un domaine se vide, la branche
    echoue et le solveur remonte (backtrack).
    """

    def __init__(self) -> None:
        self.graphe = gfm.construire_graphe()
        self.villes = sorted(self.graphe.nodes)
        self.domaines = {v: set(COULEURS) for v in self.villes}
        self.affectation: dict[str, str] = {}
        self.trace: list[str] = []
        self.backtracks = 0
        self.filtrages = 0

    def voisins(self, ville: str) -> list[str]:
        return sorted(self.graphe.neighbors(ville))

    def mrv(self) -> str | None:
        """Variable non affectee au domaine le plus restreint (departage : degre)."""
        candidates = [v for v in self.villes if v not in self.affectation]
        if not candidates:
            return None
        return min(candidates, key=lambda v: (len(self.domaines[v]), -self.graphe.degree(v), v))

    def lcv(self, ville: str) -> list[str]:
        """Valeurs triees par nombre de valeurs retirees aux voisines (LCV)."""
        def cout(couleur: str) -> int:
            retire = 0
            for voisin in self.voisins(ville):
                if voisin not in self.affectation:
                    # une couleur egale serait retiree du domaine du voisin
                    if couleur in self.domaines[voisin]:
                        retire += 1
            return retire
        return sorted(self.domaines[ville], key=lambda c: (cout(c), c))

    def ac3_apres(self, ville: str, couleur: str) -> list[str]:
        """Filtre les domaines voisins apres affectation (forward checking).

        Rend la liste des filtrages effectues : pour chaque voisine, la couleur
        egale est retiree de son domaine. Un domaine vide declare l'echec.
        """
        filtres: list[str] = []
        for voisin in self.voisins(ville):
            if voisin in self.affectation:
                continue
            if couleur in self.domaines[voisin]:
                self.domaines[voisin].discard(couleur)
                self.filtrages += 1
                filtres.append(f"{voisin}(-{couleur})")
                if not self.domaines[voisin]:
                    raise EchecDomaine(voisin)
        return filtres

    def resoudre(self) -> dict[str, str]:
        ville = self.mrv()
        if ville is None:
            return dict(self.affectation)
        domaine_au_choix = len(self.domaines[ville])
        for couleur in self.lcv(ville):
            sauvegarde = {v: set(d) for v, d in self.domaines.items()}
            self.affectation[ville] = couleur
            try:
                filtres = self.ac3_apres(ville, couleur)
            except EchecDomaine as echec:
                self.domaines, self.affectation = sauvegarde, {
                    k: v for k, v in self.affectation.items() if k != ville
                }
                self.backtracks += 1
                self.trace.append(
                    f"echec : {ville}={couleur} vide le domaine de {echec.ville} — backtrack"
                )
                continue
            self.trace.append(
                f"MRV : {ville} ({domaine_au_choix} couleur(s) au choix) = {couleur} "
                f"— AC3 filtre {len(filtres)} domaine(s) : {', '.join(filtres) or 'rien'}"
            )
            solution = self.resoudre()
            if solution:
                return solution
            self.domaines = sauvegarde
            del self.affectation[ville]
        self.trace.append(f"pas de couleur pour {ville} — backtrack")
        return {}


class EchecDomaine(Exception):
    """Un domaine voisin s'est vide : la branche echoue."""

    def __init__(self, ville: str) -> None:
        super().__init__(ville)
        self.ville = ville


# ---------------------------------------------------------------------------
# Controles mathematiques du graphe.
# ---------------------------------------------------------------------------


def cycle_impair(graphe) -> list[str] | None:
    """Cherche un cycle impair (temoin que 2 couleurs ne suffisent pas).

    Un graphe est 2-colorable ssi il est biparti ; BFS par niveau depuis chaque
    composante, et un arc entre deux memes niveaux signale un cycle impair.
    """
    for depart in graphe.nodes:
        if depart not in graphe:
            continue
        niveau = {depart: 0}
        pile = [depart]
        while pile:
            ville = pile.pop()
            for voisin in graphe.neighbors(ville):
                if voisin not in niveau:
                    niveau[voisin] = niveau[ville] + 1
                    pile.append(voisin)
                elif niveau[voisin] == niveau[ville]:
                    return [depart, ville, voisin]
    return None


def verifier_solution(graphe, solution: dict[str, str]) -> list[str]:
    """Rend les aretes mal colourées (vide si la colouration est propre)."""
    defauts = []
    for a, b in graphe.edges:
        if solution.get(a) == solution.get(b):
            defauts.append(f"{a}=={b}={solution[a]}")
    return defauts


# ---------------------------------------------------------------------------
# Figure : la carte coloree, ordre MRV en surimpression.
# ---------------------------------------------------------------------------


def dessiner(solution: dict[str, str], ordre: list[str], chemin: str) -> None:
    graphe = gfm.construire_graphe()
    # Figure plus grande que la vignette de la carte : le cluster sud (six
    # villes en 200 px) y respire — les polices restent en points, les ecartements
    # entre noeuds grossissent en pixels, et les badges MRV trouvent la place.
    fig, ax = plt.subplots(figsize=(4.9, 5.55), dpi=300)
    ax.set_aspect("equal")
    ax.axis("off")
    ax.set_xlim(*gfm.LIMITES_X)
    ax.set_ylim(*gfm.LIMITES_Y)
    fig.tight_layout(pad=0.1)
    for a, b, _km in gfm.ROUTES:
        ax.plot(
            [graphe.nodes[a]["x"], graphe.nodes[b]["x"]],
            [graphe.nodes[a]["y"], graphe.nodes[b]["y"]],
            color="#D1D5DB", lw=0.8, zorder=1,
        )
    for ville in graphe.nodes:
        x, y = graphe.nodes[ville]["x"], graphe.nodes[ville]["y"]
        ax.scatter(
            [x], [y], s=42,
            facecolors=TEINTES[solution[ville]],
            edgecolors="#111827", linewidths=0.6, zorder=5,
        )
        rang = ordre.index(ville) + 1
        # Badge MRV a l'oppose de l'etiquette de ville (direction miroir,
        # magnitude fixe). Le cluster sud (Gap, Aix, Marseille) est trop dense
        # pour le miroir automatique : deplacements regles a la main, comme les
        # DECALAGES de gen_france_map.py.
        if ville in BADGES:
            bx, by = BADGES[ville]
        else:
            dxl, dyl = gfm.ETIQUETTES.get(ville, (0, -12))
            norm = max((dxl ** 2 + dyl ** 2) ** 0.5, 1e-6)
            bx, by = -dxl / norm * 9.5, -dyl / norm * 9.5
        ax.annotate(
            str(rang), (x, y), textcoords="offset points", xytext=(bx, by),
            ha="center", va="center", fontsize=5.6, color="#374151", zorder=7,
            fontweight="bold",
            bbox=dict(boxstyle="circle,pad=0.12", fc="white", ec="none", alpha=0.85),
        )
    for ville in graphe.nodes:
        dx, dy = ETIQUETTES_CSP.get(ville, gfm.ETIQUETTES.get(ville, (0, -12)))
        ax.annotate(
            gfm.NOMS_AFFICHES.get(ville, ville),
            (graphe.nodes[ville]["x"], graphe.nodes[ville]["y"]),
            textcoords="offset points", xytext=(dx, dy), ha="center", va="center",
            fontsize=gfm.FS_VILLE, zorder=7, color=gfm.TEXTE,
        )
    # Legende des couleurs et de l'ordre MRV, dans le coin sud-ouest libre.
    for i, couleur in enumerate(COULEURS):
        ax.scatter([-1.05], [43.66 - i * 0.22], s=26, facecolors=TEINTES[couleur],
                   edgecolors="#111827", linewidths=0.6, clip_on=False, zorder=7)
        ax.text(-0.88, 43.66 - i * 0.22, couleur, fontsize=6.2, va="center", color=gfm.TEXTE)
    ax.text(-1.05, 43.02, "n = ordre MRV", fontsize=5.8, va="center", color="#374151", clip_on=False)
    defauts = gfm.verifier_etiquettes(fig, ax, graphe)
    out = pathlib.Path(chemin)
    fig.savefig(out, bbox_inches="tight", pad_inches=0.02, facecolor="white")
    plt.close(fig)
    print(f"ecrit {out} ({out.stat().st_size} octets)")
    if defauts:
        raise SystemExit(f"{defauts} defaut(s) de compose parmi les etiquettes")


def main() -> None:
    solveur = SolveurCSP()
    print(f"graphe : {len(solveur.villes)} villes, {solveur.graphe.number_of_edges()} routes")
    impair = cycle_impair(solveur.graphe)
    if impair:
        print(f"2 couleurs insuffisantes : cycle impair {' -> '.join(impair)}")
    else:
        print("attention : graphe biparti, 2 couleurs suffiraient")
    solution = solveur.resoudre()
    if not solution:
        raise SystemExit("aucune colouration a 3 couleurs trouvee")
    defauts = verifier_solution(solveur.graphe, solution)
    if defauts:
        raise SystemExit("colouration mal formed : " + " ; ".join(defauts))
    ordre = [ligne.split(" : ")[1].split(" (")[0] for ligne in solveur.trace if ligne.startswith("MRV")]
    print(f"solution propre : 0 arete mal coloree sur {solveur.graphe.number_of_edges()}")
    print(f"MRV : {len(ordre)} variables, ordre = {' / '.join(ordre)}")
    print(f"AC3 : {solveur.filtrages} filtrages de domaine ; backtracks : {solveur.backtracks}")
    for ligne in solveur.trace:
        print("  " + ligne)
    chemin = pathlib.Path(__file__).with_name("france_csp_ours.png")
    dessiner(solution, ordre, str(chemin))


if __name__ == "__main__":
    main()