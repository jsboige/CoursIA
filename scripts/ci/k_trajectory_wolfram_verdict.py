"""La COUPE DE DECISION des verdicts de la famille Wolfram (#26364, tranche T7).

`scripts/hashlife/k_trajectory.py` mesure, pour chaque règle de l'automate
1-D de Wolfram, des valeurs brutes : la complexité LZ par fenêtre de
observation `K(t, W)`, les octets bruts de la trajectoire packée, la taille
de la fenêtre. Il les confronte ensuite -- et c'est cette CONFRONTATION qui
est publiée : le verdict de chaque trajectoire, le verdict final cross-règles,
le verdict de chaque classe et le verdict final cross-classes.

Ce module porte cette CONFRONTATION -- la DECISION de ce qui est publié --
et rien d'autre.

Ce qui est décidé ici
----------------------
* le VERDICT de chaque trajectoire (une règle, une échelle) : la fraction de
  compression `frac = K(t, W_last) / raw_packed_bytes`, les classes
  `CHAOTIC-INCOMPRESSIBLE`, `CHAOTIC-COMPRESSIBLE`,
  `TURING-STRUCTURED-COMPRESSIBLE`, `TURING-INCOMPRESSIBLE`, `WEAK` ;
* la GARDE D'ÉCHELLE : sous `MIN_N_CELLS` cellules, la fenêtre packée
  reste sous le plancher de cadrage zlib, les règles rendent la même
  constante et toute discrimination publiée est un artefact ;
* le VERDICT FINAL CROSS-RÈGLES : la direction de la discrimination entre
  Rule 30 et Rule 110, mesurée -- elle est inversée par rapport à
  l'hypothèse d'origine ;
* le VERDICT PAR CLASSE : la calibration des quatre classes canoniques de
  Wolfram (I, II, III, IV) sur le ratio `K(t, W_last) / K(t, W_first)` ;
* le VERDICT FINAL CROSS-CLASSES : l'accord ou le désaccord entre les
  classes attendues et les classes mesurées.

Ce qui n'est PAS décidé ici
---------------------------
La MESURE : la génération des trajectoires (numpy, `ict.wolfram_step`), la
compression LZ (zlib) et le packing des états restent dans
`k_trajectory.py`, qui appelle ce module pour la confrontation. Ce module
ne parle à PERSONNE : ni réseau, ni disque, ni horloge, ni journal -- et il
ne lit aucun fichier. Un test le vérifie sur l'ARBRE SYNTAXTIQUE du module.

Les LIBELLÉS sont au mot près ceux que l'organe publiait avant le
déplacement : un verdict publié est une donnée, pas une présentation. Les
seuils `0.70` et `0.98` sont donc CITÉS EN TOUTES LETTRES dans les
messages -- les constantes `FRAC_COMPRESSIBLE` et `FRAC_INCOMPRESSIBLE`
servent aux comparaisons, jamais à l'affichage.

Un module propose, il ne fait pas autorité : ce module ne rend AUCUN code
de sortie et ne mesure rien. Il rend des VERDICTS, à partir de mesures
qu'il ne produit pas.
"""
from __future__ import annotations

from typing import Any, Mapping, Sequence

#: Le plancher de mesure concluante de l'automate 1-D. Sous cette échelle,
#: la fenêtre packée reste sous le plancher de cadrage zlib (~11 octets par
#: fenêtre), toutes les règles rendent la même constante et la classification
#: ne mesure plus le contenu. Mesure du 2026-10-09 : à n_cells = 64, R30 et
#: R110 rendent un ratio identique de 0.510 (K(W=1) = 1026, K(W=64) = 523).
MIN_N_CELLS = 512

#: La fraction de compression sous laquelle une trajectoire est COMPRESSIBLE
#: (structure régulière trouvée par LZ).
FRAC_COMPRESSIBLE = 0.70

#: La fraction de compression au-dessus de laquelle une trajectoire est
#: INCOMPRESSIBLE (chaque fenêtre au plafond d'entropie).
FRAC_INCOMPRESSIBLE = 0.98

#: Le ratio `K(t, W_last) / K(t, W_first)` sous lequel les classes I et II
#: doivent s'effondrer.
FRAGILE = 0.7

#: Le ratio `K(t, W_last) / K(t, W_first)` au-dessus duquel l'entropie est
#: maximale : les classes III et IV ne doivent pas s'effondrer.
ENTRENED = 0.95

#: Les quatre classes canoniques de Wolfram : la règle, son étiquette et son
#: nom. Les deux premiers éléments sont PUBLIÉS dans le JSON de résultat ;
#: le troisième est cité dans les messages de réfutation.
CLASS_MAP: dict[int, tuple[str, str]] = {
    0: ("I", "uniforme"),
    4: ("II", "periodique"),
    30: ("III", "chaotique"),
    110: ("IV", "Turing-complet"),
}


def _group_by_trajectory(
    results: Sequence[Mapping[str, Any]],
) -> dict[str, list[Mapping[str, Any]]]:
    """Les mesures groupées par trajectoire, dans l'ordre de rencontre.

    L'ordre de rencontre est celui du paysage : deux mesures de la même
    trajectoire se suivent, et c'est le tri par `n` qui décide laquelle est
    la première (la fenêtre la plus petite).
    """
    by_name: dict[str, list[Mapping[str, Any]]] = {}
    for r in results:
        by_name.setdefault(r["trajectory"], []).append(r)
    return by_name


def _ratio(first_k: int, last_k: int) -> float:
    """Le ratio `K(t, W_last) / K(t, W_first)`.

    Un `K_first` nul (fenêtre vide) ne doit pas produire une division par
    zéro : le ratio vaut alors l'infini, comme avant le déplacement.
    """
    return last_k / first_k if first_k > 0 else float("inf")


def verdict(results: Sequence[Mapping[str, Any]]) -> dict[str, str]:
    """Le VERDICT de chaque trajectoire du corpus Wolfram.

    `results` est la liste des MESURES BRUTES que l'organe publie : une
    ligne par fenêtre `W`, portant `trajectory`, `n`, `W`,
    `k_trajectory`, `k_over_n`, `n_cells` et `raw_packed_bytes`. Le
    module ne les produit pas : il les confronte.

    Le classement s'appuie sur la FRACTION DE COMPRESSION à la fenêtre
    maximale :

        frac = K(t, W_last) / raw_packed_bytes

    où `raw_packed_bytes = n_steps * ceil(n_cells / 8)` (métadonnée posée
    par `measure_wolfram_trajectory`). Cette grandeur est insensible au
    plancher de cadrage zlib (~11 octets par fenêtre : en-tête + bloc
    stocké), contrairement au ratio brut `K(W_last)/K(W_first)` qui, pour
    un contenu incompressible, vaut mécaniquement
    `(c + 11/W_last) / (c + 11)` avec `c = ceil(n_cells/8)` -- une
    constante de cadrage, pas un signal (mesuré : Rule 30 à n=1024 rend
    ratio 0.922 = exactement cette arithmétique,
    K(W=1)/état = 139.00 = 128+11).

    Zone de saturation : à n_cells = 64, chaque état packé ne porte que 8
    octets, sous le plancher de cadrage zlib ; Rule 30 et Rule 110 y
    mesurent identiques à l'octet près (1026 -> 523 toutes les deux, cf.
    JSON n=64 historique). Tout verdict de discrimination fabriqué à cette
    taille est un artefact. Plancher documenté : n_cells >= 512 (64 octets
    d'état vs 11 de cadrage).

    Classification à n_cells >= 512 (frac à W_last) :
    - frac >= 0.98 : INCOMPRESSIBLE -- chaque fenêtre au plafond d'entropie.
    - frac <= 0.70 : COMPRESSIBLE -- structure régulière trouvée par LZ.
    - sinon : WEAK.
    """
    by_name = _group_by_trajectory(results)

    verdicts: dict[str, str] = {}
    for name, runs in by_name.items():
        runs_sorted = sorted(runs, key=lambda r: r["n"])
        if len(runs_sorted) < 2:
            verdicts[name] = "INCONCLUSIVE (insufficient data points)"
            continue
        first_k = runs_sorted[0]["k_trajectory"]
        last_k = runs_sorted[-1]["k_trajectory"]
        ratio = _ratio(first_k, last_k)
        n_cells = runs_sorted[0].get("n_cells")
        raw = runs_sorted[0].get("raw_packed_bytes")

        if not n_cells or not raw:
            verdicts[name] = (
                f"INCONCLUSIVE (metadonnees de cadrage absentes, ratio {ratio:.3f})"
            )
            continue
        content_bytes = (n_cells + 7) // 8
        if n_cells < MIN_N_CELLS:
            verdicts[name] = (
                f"WOLFRAM-SATURATED (n_cells={n_cells} : {content_bytes} octets/etat sous le "
                f"plancher de cadrage zlib ~11 octets/fenetre ; Rule 30 et Rule 110 y sont "
                f"identiques a l'octet pres, ratio {ratio:.3f} non concluant ; n_cells >= 512 requis)"
            )
            continue
        frac = last_k / raw

        if "R30" in name:
            if frac >= FRAC_INCOMPRESSIBLE:
                verdicts[name] = (
                    f"WOLFRAM-CHAOTIC-INCOMPRESSIBLE (frac {frac:.3f} >= 0.98 -- le chaos "
                    "classe III porte une entropie proche du maximum : aucune fenetre ne "
                    "compresse ; le collapse LZ observe sur la soupe 2-D ne transfere pas au 1-D)"
                )
            elif frac <= FRAC_COMPRESSIBLE:
                verdicts[name] = f"WOLFRAM-CHAOTIC-COMPRESSIBLE (frac {frac:.3f} <= 0.70 -- collapse LZ du chaos, discriminant soupe)"
            else:
                verdicts[name] = f"WOLFRAM-WEAK (frac {frac:.3f} in (0.70, 0.98))"
        elif "R110" in name:
            if frac <= FRAC_COMPRESSIBLE:
                verdicts[name] = (
                    f"WOLFRAM-TURING-STRUCTURED-COMPRESSIBLE (frac {frac:.3f} <= 0.70 -- la "
                    "structure emergente de Rule 110 (fond periodique + particules) est "
                    "reguliere, donc LZ-compressible ; l'instrument mesure la regularite, "
                    "pas la Turing-completude)"
                )
            elif frac >= FRAC_INCOMPRESSIBLE:
                verdicts[name] = f"WOLFRAM-TURING-INCOMPRESSIBLE (frac {frac:.3f} >= 0.98 -- auto-entretien LZ-confirme)"
            else:
                verdicts[name] = f"WOLFRAM-WEAK (frac {frac:.3f} in (0.70, 0.98))"
        else:
            verdicts[name] = f"INCONCLUSIVE (regle inconnue, frac {frac:.3f})"

    return verdicts


def cross_verdict(wv: Mapping[str, str]) -> str:
    """Le VERDICT FINAL cross-règles, à partir des verdicts par règle.

    Hypothèse d'origine (transfert du discriminant soupe 2-D au 1-D) :
    CONFIRMED = Rule 30 CHAOTIC-COMPRESSIBLE + Rule 110 TURING-INCOMPRESSIBLE.

    Mesure à n_cells >= 512 (seed 33) : la discrimination entre les deux
    règles est RÉELLE, mais la direction est INVERSÉE -- Rule 30 (chaos)
    incompressible, Rule 110 (Turing-complet) compressible -- d'où REFUTED.
    Une mesure en zone saturée (n_cells < 512) rend INCONCLUSIVE :
    l'instrument n'y voit que son propre cadrage.
    """
    r30_keys = [n for n in wv if "R30" in n]
    r110_keys = [n for n in wv if "R110" in n]
    r30_compressible = any("CHAOTIC-COMPRESSIBLE" in wv[k] for k in r30_keys)
    r110_incompressible = any("TURING-INCOMPRESSIBLE" in wv[k] for k in r110_keys)
    r30_incompressible = any("CHAOTIC-INCOMPRESSIBLE" in wv[k] for k in r30_keys)
    r110_compressible = any("STRUCTURED-COMPRESSIBLE" in wv[k] for k in r110_keys)
    saturated = any("SATURATED" in wv[k] for k in r30_keys + r110_keys)

    if saturated:
        return "WOLFRAM-CROSS-DIMENSION-INCONCLUSIVE"
    if r30_compressible and r110_incompressible:
        return "WOLFRAM-CROSS-DIMENSION-CONFIRMED"
    if r30_incompressible and r110_compressible:
        return "WOLFRAM-CROSS-DIMENSION-REFUTED"
    if r30_compressible or r110_incompressible:
        return "WOLFRAM-CROSS-DIMENSION-PARTIAL"
    return "WOLFRAM-CROSS-DIMENSION-INCONCLUSIVE"


def _rule_of(name: str) -> int | None:
    """La règle portée par le NOM d'une trajectoire, ou None.

    Le nom a la forme `wolfram_R<N>_n<NC>_seed<S>`. Un nom qui ne porte
    pas de règle lisible ne vaut aucune règle : l'appelant tranche.
    """
    try:
        return int(name.split("_R")[1].split("_")[0])
    except (IndexError, ValueError):
        return None


def _n_cells_of(name: str) -> int | None:
    """La taille de cellule portée par le NOM d'une trajectoire, ou None.

    Même forme que `_rule_of` : `wolfram_R<N>_n<NC>_seed<S>`. Un nom sans
    taille lisible ne vaut aucune taille : l'appelant tranche (aucune garde
    d'échelle ne s'applique alors).
    """
    try:
        return int(name.split("_n")[1].split("_")[0])
    except (IndexError, ValueError):
        return None


def class_verdict(results: Sequence[Mapping[str, Any]]) -> dict[str, str]:
    """Le VERDICT de chaque règle, calibré pour les quatre classes Wolfram.

    Pour chaque règle, calcule le ratio `K(t, W_last) / K(t, W_first)` et
    classifie en utilisant les conventions de WOLFRAM :

    - WOLFRAM-COLLAPSED : ratio < FRAGILE (LZ collapse : I/II attendu).
    - WOLFRAM-WEAK-COLLAPSE : FRAGILE <= ratio < ENTRENED
      (entropie partielle, III/IV attendu).
    - WOLFRAM-ENTRENED : ratio >= ENTRENED
      (LZ ne collapse pas, entropie maximale).

    Cas particuliers :
    - Si rule in {0, 4} et verdict WOLFRAM-ENTRENED : VERDICT-REFUTED
      (les classes I/II doivent collapse ; non-collapse contredit la
      classification Wolframe).
    - Si rule in {30, 110} et verdict WOLFRAM-COLLAPSED : VERDICT-REFUTED
      (les classes III/IV ne doivent pas collapse ; ce serait un signal
      qu'on n'instrumente pas correctement le régime attendu).

    La règle ET la taille de cellule sont lues dans le NOM de la trajectoire
    (le corpus 4 classes ne porte pas les métadonnées de cadrage) : un nom
    illisible rend INCONCLUSIVE plutôt qu'un verdict fabriqué.
    """
    by_name = _group_by_trajectory(results)

    verdicts: dict[str, str] = {}
    for name, runs in by_name.items():
        runs_sorted = sorted(runs, key=lambda r: r["n"])
        if len(runs_sorted) < 2:
            verdicts[name] = "INCONCLUSIVE (insufficient data points)"
            continue
        first_k = runs_sorted[0]["k_trajectory"]
        last_k = runs_sorted[-1]["k_trajectory"]
        ratio = _ratio(first_k, last_k)

        # Identifier la regle depuis le nom (format: wolfram_R<N>_n<NC>_seed<S>)
        rule = _rule_of(name)
        if rule is None:
            verdicts[name] = f"INCONCLUSIVE (parse fail, ratio {ratio:.3f})"
            continue

        n_cells = _n_cells_of(name)

        if n_cells is not None and n_cells < MIN_N_CELLS:
            verdicts[name] = (
                f"WOLFRAM-SATURATED (n_cells={n_cells} < {MIN_N_CELLS} : "
                f"la fenetre packee est sous le plancher de cadrage zlib, "
                f"ratio {ratio:.3f} mesure le cadrage, pas le contenu)"
            )
            continue

        klass = CLASS_MAP.get(rule)
        if klass is None:
            verdicts[name] = (
                f"INCONCLUSIVE (regle {rule} hors 4 classes, ratio {ratio:.3f})"
            )
            continue

        klass_label, klass_name = klass
        if ratio < FRAGILE:
            raw = f"WOLFRAM-COLLAPSED (ratio {ratio:.3f} < {FRAGILE})"
        elif ratio < ENTRENED:
            raw = f"WOLFRAM-WEAK-COLLAPSE (ratio {ratio:.3f} in [{FRAGILE},{ENTRENED}))"
        else:
            raw = f"WOLFRAM-ENTRENED (ratio {ratio:.3f} >= {ENTRENED})"

        # Calibrer par classe
        if klass_label in ("I", "II"):
            if ratio < ENTRENED:
                verdicts[name] = f"CLASS-{klass_label}-CONFIRMED ({raw})"
            else:
                verdicts[name] = (
                    f"CLASS-{klass_label}-REFUTED ({raw} -- "
                    f"{klass_name} doit collapse sous LZ)"
                )
        else:  # III, IV
            if ratio >= FRAGILE:
                verdicts[name] = f"CLASS-{klass_label}-CONFIRMED ({raw})"
            else:
                verdicts[name] = (
                    f"CLASS-{klass_label}-REFUTED ({raw} -- "
                    f"{klass_name} doit avoir entropie partielle)"
                )

    return verdicts


def four_classes_cross_verdict(cv: Mapping[str, str]) -> str:
    """Le VERDICT FINAL sur les quatre classes Wolfram vs K_trajectory.

    Renvoie un verdict falsifiable en fonction du pattern observé :

    - ALL-EXPECTED : I/II collapse, III/IV WEAK-COLLAPSE ou ENTREPRED.
      C'est le résultat attendu selon la classification Wolframe 2002.

    - I/II-INVERSE : I ou II reste WEAK ou ENTREPRED alors qu'il devrait
      collapse. Le discriminant détecte une entropie dans une trajectoire
      qui n'en a pas -- faux positif.

    - III/IV-INVERSE : III ou IV collapse alors qu'il devrait garder de
      l'entropie. Faux négatif -- le K_trajectory manque l'information
      structurelle.

    - PARTIAL : une ou plusieurs classes confirment, une ou plusieurs
      contredisent. Résultat mixte.

    - INDETERMINATE : données insuffisantes (données manquantes ou
      ratio bruité).
    """
    saturated = [n for n, v in cv.items() if "SATURATED" in v]
    if saturated and len(saturated) == len(cv):
        return (
            f"WOLFRAM-4CLASSES-SATURATED ({len(saturated)}/{len(cv)} classes sous "
            f"le plancher de cadrage zlib -- aucune classification n'y est concluante)"
        )

    confirmed = []
    refuted = []
    for name, verdict_str in cv.items():
        if "CONFIRMED" in verdict_str:
            confirmed.append(name)
        elif "REFUTED" in verdict_str:
            refuted.append(name)
        # INCONCLUSIVE et SATURATED ignores

    if not confirmed and not refuted:
        return "WOLFRAM-4CLASSES-INDETERMINATE (donnees insuffisantes)"
    if not refuted:
        return f"WOLFRAM-4CLASSES-ALL-EXPECTED ({len(confirmed)}/{len(cv)} classes confirment)"

    refuted_classes = set()
    for n in refuted:
        rule = _rule_of(n)
        if rule is None:
            continue
        refuted_classes.add(CLASS_MAP.get(rule, ("?",))[0])

    if refuted_classes.issubset({"I", "II"}):
        return f"WOLFRAM-4CLASSES-I/II-INVERSE ({len(refuted)}/{len(cv)} contredisent -- faux positif sur structure simple)"
    if refuted_classes.issubset({"III", "IV"}):
        return f"WOLFRAM-4CLASSES-III/IV-INVERSE ({len(refuted)}/{len(cv)} contredisent -- faux negatif sur entropie)"
    return f"WOLFRAM-4CLASSES-PARTIAL ({len(confirmed)} confirm / {len(refuted)} refute)"
