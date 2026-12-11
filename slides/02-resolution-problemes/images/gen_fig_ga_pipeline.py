"""Genere `fig_ga_pipeline.svg` : le pipeline genetique des 8 reines.

Remplace `images/img_031.png` sur la diapositive 46 (« Algorithme genetique
pour les 8 reines »), media herite du PPTX dont la provenance et la licence
ne sont pas etablies (census #28877, issue #30396).

La figure reproduit **la structure de l'image qu'elle remplace**, relevee sur
le media d'origine : cinq colonnes — (a) population initiale, (b) fonction
d'adaptation, (c) selection, (d) recombinaison, (e) mutation — avec quatre
chromosomes par colonne, les valeurs d'adaptation « n paires / % » portees par
les fleches de selection, les boites **grisees** pour les individus selectionnes
(c) et recombines (d), les fleches qui se croisent entre (c) et (d), les
fleches rectes entre (d) et (e), et les chiffres mutes encadres en (e).

La figure est **calculee**, pas dessinee a la main : une generation complete
est simulee (graine fixe 20261204) et chaque colonne montre le resultat du
calcul. L'etape (d) applique exactement la `REPRODUCTION` ecrite sur la diapo
— prefixe de x, queue de y — et l'etape (e) la mutation. La colonne (d) montre
le produit **avant** mutation, la colonne (e) le produit **apres** : les deux
different exactement sur les positions echangees, et la mutation qui ne s'est
pas produite ne porte aucun encadre.

Usage :
    python gen_fig_ga_pipeline.py            # ecrit le SVG
    python gen_fig_ga_pipeline.py --check    # n'ecrit rien, signale les ecarts

Sortie deterministe : aucun appel a `random` sans graine, aucun horodatage.
"""

from __future__ import annotations

import argparse
import math
import random
from pathlib import Path

OUT = Path(__file__).with_name("fig_ga_pipeline.svg")

GA_W, GA_H = 960, 300

FONT = "Segoe UI, DejaVu Sans, Helvetica, Arial, sans-serif"
MONO = "Consolas, DejaVu Sans Mono, monospace"

# La regle CSS de la diapo 46 impose `height: 150px` a toutes ses images
# (`width: auto`), donc c'est le ratio du fichier qui decide de la largeur :
# 960x300 donne 480px de large, contre 486px pour img_031 (680x210).
QUEENS = 8
PAIRS = QUEENS * (QUEENS - 1) // 2  # 28 paires de reines
SEED = 20261204
POP_SIZE = 4
MUTATION_RATE = 0.5  # « petite probabilite aleatoire », portee a 1/2 pour la figure

# Couleurs : le media d'origine est en greis, le deck travaille en bleu encre.
BLEU = "#1f4e79"
BRUN = "#8a4b1e"
ENCRE = "#1b2430"
GRIS = "#5b6b82"
ROUGE = "#b5432f"


def attacks(perm: list[int]) -> int:
    """Nombre de paires de reines qui se menacent.

    Encodage par permutation : une reine par colonne (indice) et la ligne est
    la valeur, donc aucune paire ne partage de colonne. Restent les deux
    diagonales.
    """
    n = 0
    for i in range(len(perm)):
        for j in range(i + 1, len(perm)):
            if abs(perm[i] - perm[j]) == j - i:
                n += 1
    return n


def libres(perm: list[int]) -> int:
    """Paires de reines qui ne se menacent pas : c'est le numerateur du score."""
    return PAIRS - attacks(perm)


def fitness_pct(perm: list[int]) -> float:
    """Adaptation = part des paires qui ne se menacent pas (0-100 %)."""
    return 100.0 * libres(perm) / PAIRS


def roulette_index(pop: list[list[int]], fit: list[float], rng: random.Random,
                   exclude: int | None = None) -> int:
    """Tirage proportionnel a l'adaptation (roue de loterie).

    `exclude` permet de tirer un second parent different du premier : sans
    cela la recombinaison porterait sur deux individus identiques et
    n'illustrerait rien.
    """
    indices = [i for i in range(len(pop)) if i != exclude]
    poids = [fit[i] for i in indices]
    total = sum(poids)
    cible = rng.random() * total
    acc = 0.0
    for i, w in zip(indices, poids):
        acc += w
        if acc >= cible:
            return i
    return indices[-1]


def crossover(x: list[int], y: list[int], cut: int) -> list[int]:
    """Recombinaison a un point, reparee en permutation.

    Le prefixe vient de `x` ; la queue reprend les valeurs de `y` dans leur
    ordre, en sautant celles deja prises. C'est exactement la fonction
    `REPRODUCTION` ecrite sur la diapo. Sans cette reparation, le produit
    d'un croisement naif n'est plus une permutation et n'encode plus un
    echiquier valide — c'est la difference entre un exemple jouet et un
    algorithme qui fonctionne.
    """
    head = x[:cut]
    tail = [g for g in y if g not in head]
    return head + tail


def mutate(perm: list[int], rng: random.Random) -> tuple[list[int], tuple[int, int]]:
    """Echange deux positions ; rend la permutation et les indices echangees.

    Les deux valeurs echangees sont differentes : echanger deux chiffres
    egaux ne produirait aucun changement, et la mutation serait invisible.
    """
    pos = rng.randrange(len(perm))
    other = rng.randrange(len(perm))
    while other == pos or perm[other] == perm[pos]:
        other = rng.randrange(len(perm))
    out = list(perm)
    out[pos], out[other] = out[other], out[pos]
    return out, (pos, other)


def generation(seed: int = SEED, size: int = POP_SIZE) -> dict:
    """Une generation complete, telle que l'algorithme de la diapo l'ecrit.

    Population initiale de `size` individus distincts ; selection proportionnelle
    a l'adaptation (un individu tire par ligne de la colonne (c)) ;
    recombinaison par paires (prefixe de l'un, queue de l'autre) ; mutation
    eventuelle de l'enfant. Les quatre enfants sont ranges dans l'ordre des
    lignes de la figure.
    """
    rng = random.Random(seed)
    base = list(range(QUEENS))
    pop: list[list[int]] = []
    while len(pop) < size:
        p = base[:]
        rng.shuffle(p)
        if p not in pop:
            pop.append(p)
    fit = [fitness_pct(p) for p in pop]

    # (c) selection : un individu tire par ligne, proportionnellement a l'adaptation
    sel = [roulette_index(pop, fit, rng) for _ in range(size)]

    # les deux parents d'une paire doivent differer, sinon la recombinaison
    # porterait sur deux chromosomes identiques
    for a, b in ((0, 1), (2, 3)):
        if sel[a] == sel[b]:
            sel[b] = roulette_index(pop, fit, rng, exclude=sel[a])

    # (d) recombinaison : deux enfants par paire, prefixe et suffixe croises
    enfants: list[dict] = []
    for a, b in ((0, 1), (2, 3)):
        x, y = pop[sel[a]], pop[sel[b]]
        cut = rng.randrange(1, QUEENS)
        enfants.append({"x": sel[a], "y": sel[b], "cut": cut,
                        "avant": crossover(x, y, cut)})
        enfants.append({"x": sel[b], "y": sel[a], "cut": cut,
                        "avant": crossover(y, x, cut)})

    # (e) mutation : eventuelle, sur l'enfant deja recombine
    for e in enfants:
        if rng.random() < MUTATION_RATE:
            e["apres"], e["echange"] = mutate(e["avant"], rng)
        else:
            e["apres"], e["echange"] = e["avant"], ()

    return {"pop": pop, "fitness": fit, "sel": sel, "enfants": enfants}


def _digits(perm: list[int], x: float, y: float, size: float, fill: str = ENCRE) -> str:
    """Une permutation affichee chiffre par chiffre (monospace)."""
    adv = size * 0.6
    return "".join(
        f'<text x="{x + k * adv:.1f}" y="{y:.1f}" font-family="{MONO}" '
        f'font-size="{size:.0f}" fill="{fill}">{g}</text>'
        for k, g in enumerate(perm)
    )


def _plages(positions: list[int]) -> list[tuple[int, int]]:
    """Decoupe une liste de positions triees en plages contigues.

    Deux positions echangees et voisines ne doivent pas produire deux encadres
    qui se chevauchent : une plage, un encadre.
    """
    plages: list[tuple[int, int]] = []
    for pos in positions:
        if plages and pos == plages[-1][1] + 1:
            plages[-1] = (plages[-1][0], pos)
        else:
            plages.append((pos, pos))
    return plages


def _arrow(x1: float, y1: float, x2: float, y2: float, color: str = GRIS,
           width: float = 1.2) -> str:
    """Fleche droite : le media d'origine trace ses liens en segments droits."""
    ang = math.atan2(y2 - y1, x2 - x1)
    head = "".join(
        f'<line x1="{x2:.1f}" y1="{y2:.1f}" x2="{x2 - 7 * math.cos(ang + d):.1f}" '
        f'y2="{y2 - 7 * math.sin(ang + d):.1f}" stroke="{color}" stroke-width="{width}"/>'
        for d in (0.45, -0.45)
    )
    return (
        f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" '
        f'stroke="{color}" stroke-width="{width}"/>' + head
    )


def render() -> str:
    d = generation()
    pop, fit, sel, enfants = d["pop"], d["fitness"], d["sel"], d["enfants"]

    # Geometrie : cinq colonnes, quatre lignes, comme sur le media d'origine.
    COL_A, COL_C, COL_D, COL_E = 14.0, 275.0, 555.0, 768.0
    FIT_X = 140.0
    DIG, ADV = 16.0, 9.6
    BOX_W = 8 * ADV + 10
    ROWS = [56.0, 104.0, 152.0, 200.0]
    BOX_TOP, BOX_H = -24.0, 30.0  # par rapport a la ligne

    parts: list[str] = []
    add = parts.append
    add(
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{GA_W}" height="{GA_H}" '
        f'viewBox="0 0 {GA_W} {GA_H}" role="img" '
        f'aria-label="Pipeline genetique sur les 8 reines : population initiale, '
        f'fonction d adaptation, selection, recombinaison, mutation">'
    )
    add(f'<rect width="{GA_W}" height="{GA_H}" fill="#ffffff"/>')

    def box(cx: float, yy: float, fill: str, stroke: str) -> str:
        return (
            f'<rect x="{cx - 5:.0f}" y="{yy + BOX_TOP:.0f}" width="{BOX_W:.0f}" '
            f'height="{BOX_H:.0f}" rx="3" fill="{fill}" stroke="{stroke}"/>'
        )

    # --- (a) population initiale ------------------------------------------------
    for perm, yy in zip(pop, ROWS):
        add(box(COL_A, yy, "#ffffff", "#9aa5b4"))
        add(_digits(perm, COL_A + 2, yy, DIG))

    # --- (b) fonction d'adaptation : la valeur de chaque individu, sur la
    #     fleche de selection qui part de sa ligne ------------------------------
    # Les libelles sont poses plus bas, APRES les fleches : une fleche de
    # selection traverse la ligne du libelle, et le lisere blanc les garde
    # lisibles.

    # --- (c) selection : un individu tire par ligne -----------------------------
    for j, idx in enumerate(sel):
        yy = ROWS[j]
        add(box(COL_C, yy, "#e9eaec", "#9aa5b4"))
        add(_digits(pop[idx], COL_C + 2, yy, DIG))

    # --- (d) recombinaison : l'enfant AVANT mutation ----------------------------
    for k, e in enumerate(enfants):
        yy = ROWS[k]
        add(box(COL_D, yy, "#e9eaec", "#9aa5b4"))
        cut = e["cut"]
        add(_digits(e["avant"][:cut], COL_D + 2, yy, DIG, fill=BLEU))
        add(_digits(e["avant"][cut:], COL_D + 2 + cut * ADV, yy, DIG, fill=BRUN))
        cut_px = COL_D + 2 + cut * ADV - 3
        add(
            f'<line x1="{cut_px:.1f}" y1="{yy + BOX_TOP + 2:.0f}" x2="{cut_px:.1f}" '
            f'y2="{yy + BOX_TOP + BOX_H - 2:.0f}" stroke="{ROUGE}" stroke-width="1.1" '
            f'stroke-dasharray="3 2"/>'
        )
        add(
            f'<text x="{cut_px + 4:.1f}" y="{yy + BOX_TOP - 4:.0f}" font-family="{FONT}" '
            f'font-size="9" fill="{ROUGE}">c = {cut}</text>'
        )

    # --- (e) mutation : l'enfant APRES mutation, chiffres echanges encadres ------
    for k, e in enumerate(enfants):
        yy = ROWS[k]
        change = e["echange"]
        add(box(COL_E, yy, "#ffffff", "#9aa5b4"))
        add(_digits(e["apres"], COL_E + 2, yy, DIG))
        # Deux positions echangees et voisines forment une plage contigue :
        # deux encadres separes se chevaucheraient. Une plage, un encadre.
        for debut, fin in _plages(sorted(change)):
            px = COL_E + 2 + debut * ADV - 1.5
            add(
                f'<rect x="{px:.1f}" y="{yy + BOX_TOP + 4:.0f}" '
                f'width="{(fin - debut + 1) * ADV + 1:.1f}" '
                f'height="{BOX_H - 8:.0f}" rx="2" fill="none" stroke="{ROUGE}" '
                f'stroke-width="1.5"/>'
            )

    # --- les fleches -------------------------------------------------------------
    # (a) -> (c) : la selection tire un individu d'une autre ligne, les fleches
    # se croisent comme sur le media d'origine.
    for j, idx in enumerate(sel):
        add(_arrow(COL_A + BOX_W - 3, ROWS[idx], COL_C - 7, ROWS[j]))
    # (c) -> (d) : les deux parents de chaque enfant (fleches croisees)
    for k, e in enumerate(enfants):
        for parent in (e["x"], e["y"]):
            j = sel.index(parent)
            add(_arrow(COL_C + BOX_W - 3, ROWS[j], COL_D - 7, ROWS[k]))
    # (d) -> (e) : l'enfant mute
    for k in range(len(enfants)):
        add(_arrow(COL_D + BOX_W - 3, ROWS[k], COL_E - 7, ROWS[k]))

    # --- (b) les valeurs d'adaptation, posees apres les fleches ----------------
    # La fleche de selection part de la boite (a) et traverse la colonne (b) ;
    # le lisere blanc garde le nombre lisible sous le trait.
    for perm, yy in zip(pop, ROWS):
        add(
            f'<text x="{FIT_X:.0f}" y="{yy - 7:.0f}" font-family="{FONT}" font-size="14" '
            f'fill="{ENCRE}" paint-order="stroke" stroke="#ffffff" stroke-width="3.4" '
            f'stroke-linejoin="round">{libres(perm)} {fitness_pct(perm):.0f} %</text>'
        )

    # --- les intitules de colonnes, sous la figure comme sur le media d'origine --
    colonnes = [
        (60.0, "(a)", "Population initiale"),
        (200.0, "(b)", "Fonction d'adaptation"),
        (320.0, "(c)", "Sélection"),
        (600.0, "(d)", "Recombinaison"),
        (813.0, "(e)", "Mutation"),
    ]
    for cx, lettre, nom in colonnes:
        add(
            f'<text x="{cx:.0f}" y="244" text-anchor="middle" font-family="{FONT}" '
            f'font-size="12" font-weight="600" fill="{ENCRE}">{lettre}</text>'
        )
        add(
            f'<text x="{cx:.0f}" y="262" text-anchor="middle" font-family="{FONT}" '
            f'font-size="11" fill="{ENCRE}">{nom}</text>'
        )

    # --- pied : le run, pour que la figure soit reproductible -------------------
    mutes = sum(1 for e in enfants if e["echange"])
    add(
        f'<text x="8" y="288" font-family="{FONT}" font-size="10" fill="#8a94a6">'
        f"Pipeline des 8 reines : graine {SEED}, population de {POP_SIZE}, "
        f"{PAIRS} paires de reines, adaptation = paires non menacees ; "
        f"{mutes} enfant(s) mute(s) sur {len(enfants)}.</text>"
    )
    add("</svg>")
    return "\n".join(parts)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--check", action="store_true", help="n'ecrit rien, signale les ecarts")
    a = ap.parse_args(argv)

    text = render()
    if a.check:
        current = OUT.read_text(encoding="utf-8") if OUT.exists() else ""
        etat = "identique" if current == text else "DIFFERENT"
        print(f"{OUT.name} : {etat}")
        return 0 if current == text else 1
    OUT.write_text(text, encoding="utf-8", newline="\n")
    print(f"ecrit {OUT.name} ({len(text)} octets)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
