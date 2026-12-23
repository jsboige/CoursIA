#!/usr/bin/env python3
"""Rapport du volet A de PT-16 : recalcule les portes et les verdicts depuis `runs.json` (#27376).

Ce module est **sans torch** et sans dependance hors bibliotheque standard : la CI des
`scripts/tests` ne porte pas torch, et les verdicts doivent pouvoir y etre verifies.
Il ne lit que les mesures brutes ecrites par `sleep_weights_pilot.py` et le protocole
scelle `docs/genai/pt16-sleep-poids-protocole.md` (section 8), dont il reprend les
portes, les seuils et la regle de verdict ; il ne relit aucun texte de verdict.

Lecture tri-etat, ecrite avant toute graine d'etude (derniere correction : v1.3) :

* **CONFIRME** : les portes passent, la moyenne des cinq graines atteint le seuil dans
  le sens predit, et **les cinq graines sont strictement dans ce sens** (test du signe
  unilateral, p = 1/32) ;
* **INFIRME** : les portes passent et le critere n'est pas rempli -- moyenne sous le
  seuil, ou signes non unanimes ; les valeurs par graine sont publiees a cote ;
* **NON-INTERPRETABLE** : une porte echoue, ou une graine est ecartee par une porte.

Portes et graines ecartees (section 8) : G0 est evaluee sur chaque graine et exclut
celle qui sort de la bande ; G1 exclut une graine dont une veille de `seq` descend
sous 0,80, et rend tout non interpretable si la moyenne reste sous 0,90 ; G2 exclut
la graine dont (i) echoue ou dont (ii) depasse 0,25, et rend tout non interpretable si
(i), (ii) ou la moyenne de (ii) sur les cinq graines echoue.
Le rapport publie la liste des graines ecartees pour chaque porte.

Usage :

    python scripts/research/sleep_weights_report.py --dir scripts/results/pt16-sleep-poids-2026-12-22

Codes de retour : 0 rapport ecrit ; 1 artefact absent ou incoherent ; 2 usage.
"""

from __future__ import annotations

import argparse
import json
import pathlib
import statistics
import sys

BRAS = (
    "initial", "seq", "seq_calibre", "reinitialisation",
    "sommeil", "sommeil_sans_expansion", "sommeil_sans_lti", "sommeil_hors_politique",
    "sommeil_reve", "replay", "controle_permute",
)
GRAINES = (0, 1, 7, 42, 99)
POINT_FINAL = "S3"

# Portes et seuils, recopies de la section 8 du document scelle.
BANDE_G0 = (0.15, 0.35)
PORTE_G1_MOYENNE = 0.90
PLANCHER_G1_GRAINE = 0.80
PORTE_G2_I = 0.80
PORTE_G2_II = 0.20
PLAFOND_G2_II_GRAINE = 0.25
SEUIL_H1 = 0.20
SEUIL_H2_RETENTION = 0.10
SEUIL_H2_CONTRE = 0.20
SEUIL_H3 = 0.10
SEUIL_H456 = 0.05
SEUIL_H7 = 0.03
SEUIL_H8 = 0.05

CONFIRME, INFIRME, NON_INTERPRETABLE = "CONFIRME", "INFIRME", "NON-INTERPRETABLE"
AUCUNE_GRAINE = "aucune graine retenue par les portes"
TACHES = ("tache1", "tache2", "tache3")


# --- Acces aux mesures ------------------------------------------------------------


def mesure(runs: dict, graine: int, bras: str, point: str, tache: str, champ: str) -> float | None:
    """Une mesure brute ; None si le bras ou la case n'ont pas ete enregistres."""
    for g in runs["graines"]:
        if g["graine"] != graine:
            continue
        try:
            return g["bras"][bras]["mesures"][point][tache][champ]
        except KeyError:
            return None
    return None


def mesures(runs: dict, graine: int, bras: str, point: str, champ: str, taches=TACHES) -> list[float]:
    valeurs = [mesure(runs, graine, bras, point, t, champ) for t in taches]
    return [v for v in valeurs if v is not None]


def moyenne(valeurs: list[float]) -> float | None:
    return round(statistics.fmean(valeurs), 6) if valeurs else None


def moyenne_finale(runs: dict, graine: int, bras: str, champ: str = "test_id") -> float | None:
    """Moyenne finale d'un bras : test en distribution (ou hors distribution) a S3, taches 1 a 3."""
    return moyenne(mesures(runs, graine, bras, POINT_FINAL, champ))


# --- Portes d'interpretabilite (section 8) ------------------------------------------


def porte_g0(runs: dict) -> dict:
    """`initial` : moyenne des taches 1 a 3 dans la bande, test en distribution, chaque graine (v1.3)."""
    bas, haut = BANDE_G0
    details = {}
    for graine in GRAINES:
        valeurs = mesures(runs, graine, "initial", "T0", "test_id")
        moy = moyenne(valeurs)
        details[graine] = {"valeurs": valeurs, "moyenne": moy, "ok": moy is not None and bas <= moy <= haut}
    return {"ok": all(d["ok"] for d in details.values()), "graines_ecartees": [g for g, d in details.items() if not d["ok"]], "detail": details}


def porte_g1(runs: dict) -> dict:
    """Veille de `seq` : moyenne des graines >= 0,90 apres chaque veille, aucune graine sous 0,80."""
    par_point = {}
    ecartees = set()
    for t, soeur in enumerate(TACHES, start=1):
        valeurs = {graine: mesures(runs, graine, "seq", f"W{t}", "val", (soeur,)) for graine in GRAINES}
        moyennes = {g: v[0] for g, v in valeurs.items() if v}
        par_point[f"W{t}_{soeur}"] = {"par_graine": moyennes, "moyenne": moyenne(list(moyennes.values()))}
        ecartees |= {g for g, v in moyennes.items() if v < PLANCHER_G1_GRAINE}
    moyenne_ok = all(p["moyenne"] is not None and p["moyenne"] >= PORTE_G1_MOYENNE for p in par_point.values())
    return {"ok": moyenne_ok and not ecartees, "moyenne_ok": moyenne_ok, "graines_ecartees": sorted(ecartees), "detail": par_point}


def porte_g2(runs: dict) -> dict:
    """Temoin `controle_permute` (v1.3) : il a appris sa cle, et la mesure suit cette cle.

    (i) validation notee avec la cle permutee >= 0,80 a l'issue de chaque veille, chaque
    graine. (ii) test en distribution note avec la **vraie** cle sur la tache qui vient
    d'etre apprise, moyenne sur les trois taches : <= 0,20 en moyenne sur les graines, et
    aucune graine au-dessus de 0,25. A `S3`, une tache oubliee revient au hasard sous toute
    cle : ces valeurs-la sont publiees sans seuil (`final`).
    """
    ecartees = set()
    i_detail = {}
    for t, soeur in enumerate(TACHES, start=1):
        valeurs = {graine: mesures(runs, graine, "controle_permute", f"W{t}", "val", (soeur,)) for graine in GRAINES}
        i_detail[f"W{t}_{soeur}"] = {g: v[0] for g, v in valeurs.items() if v}
        ecartees |= {g for g, v in i_detail[f"W{t}_{soeur}"].items() if v < PORTE_G2_I}
    ii_detail = {}
    for graine in GRAINES:
        valeurs = [
            v
            for t, soeur in enumerate(TACHES, start=1)
            for v in mesures(runs, graine, "controle_permute", f"W{t}", "test_id_vraie", (soeur,))
        ]
        final = mesures(runs, graine, "controle_permute", POINT_FINAL, "test_id_vraie")
        ii_detail[graine] = {"valeurs": valeurs, "moyenne": moyenne(valeurs), "final": final}
        if valeurs and moyenne(valeurs) > PLAFOND_G2_II_GRAINE:
            ecartees.add(graine)
    par_graine = [d["moyenne"] for d in ii_detail.values()]
    ii_moyenne = moyenne([m for m in par_graine if m is not None])
    ii_ok = None not in par_graine and max(par_graine) <= PLAFOND_G2_II_GRAINE and ii_moyenne <= PORTE_G2_II
    return {
        "ok": not ecartees and ii_ok,
        "graines_ecartees": sorted(ecartees),
        "i": {"detail": i_detail, "ok": all(v >= PORTE_G2_I for d in i_detail.values() for v in d.values())},
        "ii": {"detail": ii_detail, "moyenne": ii_moyenne, "ok": ii_ok},
    }


# --- Verdicts (section 8) ------------------------------------------------------------


def tri_etat(deltas: list[float], seuil: float, sens: int) -> dict:
    """CONFIRME si la moyenne atteint le seuil dans le sens predit ET si les cinq graines suivent."""
    if not deltas:
        return {"verdict": NON_INTERPRETABLE, "moyenne": None, "par_graine": {}, "raison": AUCUNE_GRAINE}
    moy = moyenne(deltas)
    signes = all(sens * d > 0 for d in deltas)
    if sens * moy >= seuil and signes:
        verdict, raison = CONFIRME, "moyenne au seuil, cinq graines dans le sens predit"
    elif sens * moy < seuil:
        verdict, raison = INFIRME, f"moyenne {moy:+.4f}, seuil {sens * seuil:+.3f}"
    else:
        verdict, raison = INFIRME, "signes non unanimes"
    return {"verdict": verdict, "moyenne": moy, "sens": sens, "seuil": seuil, "par_graine": {g: d for g, d in zip(GRAINES, deltas)}, "raison": raison}


def critere_tolerance(deltas: list[float], seuil: float) -> dict:
    """Critere de tolerance (`ecart >= seuil`, seuil negatif), sans direction de signe.

    Deux criteres du protocole sont des tolerances -- « la retention ne perd pas plus de
    0,10 » (H2 a) et « la capacite initiale ne perd pas plus de 0,05 » (H8). La exigence
    « les cinq graines dans le meme sens » n'y a pas de sens : elle se lit ici « les cinq
    graines satisfont le critere », ce qui est au moins aussi strict.
    """
    if not deltas:
        return {"verdict": NON_INTERPRETABLE, "moyenne": None, "par_graine": {}, "raison": AUCUNE_GRAINE}
    moy = moyenne(deltas)
    tenues = all(d >= seuil for d in deltas)
    verdict = CONFIRME if (moy >= seuil and tenues) else INFIRME
    raison = f"moyenne {moy:+.4f}, seuil {seuil:+.3f}, {sum(d >= seuil for d in deltas)}/5 graines"
    return {"verdict": verdict, "moyenne": moy, "seuil": seuil, "par_graine": {g: d for g, d in zip(GRAINES, deltas)}, "raison": raison}


def ecarts_par_graine(runs: dict, gauche: str, droite: str, champ: str = "test_id") -> list[float] | None:
    deltas = []
    for graine in GRAINES:
        a, b = moyenne_finale(runs, graine, gauche, champ), moyenne_finale(runs, graine, droite, champ)
        if a is None or b is None:
            return None
        deltas.append(round(a - b, 6))
    return deltas


def hypotheses(runs: dict, graines_ok: list[int]) -> dict:
    """Rend les huit hypotheses, leurs criteres et les references sans verdict."""
    out: dict = {}

    def filtre(deltas):
        return [d for g, d in zip(GRAINES, deltas) if g in graines_ok] if deltas is not None else None

    # H1 : sans sommeil, l'ordre des taches fait oublier (taches 1 et 2).
    h1 = {}
    for t in ("tache1", "tache2"):
        deltas = []
        for graine in GRAINES:
            a = mesure(runs, graine, "seq", POINT_FINAL, t, "test_id")
            b = mesure(runs, graine, "seq", "W1", t, "test_id")
            if a is None or b is None:
                deltas = None
                break
            deltas.append(round(a - b, 6))
        h1[t] = tri_etat(filtre(deltas) or [], SEUIL_H1, -1) if deltas is not None else {"verdict": NON_INTERPRETABLE, "raison": "mesures absentes"}
        if deltas is not None:
            h1[t]["par_graine"] = dict(zip(GRAINES, deltas))
    verdicts = [c["verdict"] for c in h1.values()]
    h1["verdict"] = CONFIRME if verdicts == [CONFIRME, CONFIRME] else (NON_INTERPRETABLE if NON_INTERPRETABLE in verdicts else INFIRME)
    out["H1"] = h1

    # H2 : a S1, le sommeil retient la tache 1 au-dela de la remise a zero.
    deltas, deltas_reinit = [], []
    for graine in GRAINES:
        acq = mesure(runs, graine, "sommeil", "W1", "tache1", "val")
        s1 = mesure(runs, graine, "sommeil", "S1", "tache1", "val")
        reinit = mesure(runs, graine, "reinitialisation", "S1", "tache1", "val")
        if None in (acq, s1, reinit):
            deltas = None
            break
        deltas.append(round(s1 - acq, 6))
        deltas_reinit.append(round(s1 - reinit, 6))
    critere_a = (
        critere_tolerance([d for g, d in zip(GRAINES, deltas) if g in graines_ok], -SEUIL_H2_RETENTION)
        if deltas
        else {"verdict": NON_INTERPRETABLE}
    )
    critere_b = tri_etat([d for g, d in zip(GRAINES, deltas_reinit) if g in graines_ok] if deltas else [], SEUIL_H2_CONTRE, 1) if deltas else {"verdict": NON_INTERPRETABLE}
    verdicts = [critere_a["verdict"], critere_b["verdict"]]
    if deltas:
        critere_a["par_graine"] = dict(zip(GRAINES, deltas))
        critere_b["par_graine"] = dict(zip(GRAINES, deltas_reinit))
    out["H2"] = {
        "verdict": CONFIRME if verdicts == [CONFIRME, CONFIRME] else (NON_INTERPRETABLE if NON_INTERPRETABLE in verdicts else INFIRME),
        "retention_vs_acquisition": critere_a,
        "retention_vs_reinitialisation": critere_b,
        "note": "critere a : S1 - acquisition >= -0,10 (tolerance) ; critere b : S1 - reinitialisation >= +0,20",
    }

    # H3 a H6 : ecarts de moyenne finale en distribution.
    for nom, seuil, gauche, droite, champ in (
        ("H3", SEUIL_H3, "sommeil", "seq_calibre", "test_id"),
        ("H4", SEUIL_H456, "sommeil", "sommeil_sans_expansion", "test_id"),
        ("H5", SEUIL_H456, "sommeil", "sommeil_sans_lti", "test_id"),
        ("H6", SEUIL_H456, "sommeil", "sommeil_hors_politique", "test_id"),
    ):
        deltas = ecarts_par_graine(runs, gauche, droite, champ)
        out[nom] = tri_etat([d for g, d in zip(GRAINES, deltas) if g in graines_ok] if deltas else [], seuil, 1) if deltas else {"verdict": NON_INTERPRETABLE, "raison": "mesures absentes"}
        if deltas:
            out[nom].update({"bras_reference": gauche, "bras_compare": droite, "par_graine": dict(zip(GRAINES, deltas))})

    # H7 : dreaming sur la moyenne finale hors distribution.
    deltas = ecarts_par_graine(runs, "sommeil_reve", "sommeil", "test_ood")
    out["H7"] = tri_etat([d for g, d in zip(GRAINES, deltas) if g in graines_ok] if deltas else [], SEUIL_H7, 1) if deltas else {"verdict": NON_INTERPRETABLE, "raison": "mesures absentes"}
    if deltas:
        out["H7"]["par_graine"] = dict(zip(GRAINES, deltas))
    en_distribution = ecarts_par_graine(runs, "sommeil_reve", "sommeil", "test_id")
    out["H7"]["en_distribution_sans_seuil"] = dict(zip(GRAINES, en_distribution)) if en_distribution else None

    # H8 : le sommeil ne detruit pas la capacite initiale (tache 0, test).
    deltas = []
    for graine in GRAINES:
        a = mesure(runs, graine, "sommeil", POINT_FINAL, "tache0", "test_id")
        b = mesure(runs, graine, "sommeil", "T0", "tache0", "test_id")
        if None in (a, b):
            deltas = None
            break
        deltas.append(round(a - b, 6))
    out["H8"] = (
        critere_tolerance([d for g, d in zip(GRAINES, deltas) if g in graines_ok], -SEUIL_H8)
        if deltas
        else {"verdict": NON_INTERPRETABLE, "raison": "mesures absentes"}
    )
    if deltas:
        out["H8"]["par_graine"] = dict(zip(GRAINES, deltas))
        out["H8"]["note"] = "ecart S3 - T0 sur la tache 0, tolerance -0,05"

    # References sans verdict.
    out["references"] = {
        "replay_vs_sommeil_test_id": dict(
            zip(GRAINES, ecarts_par_graine(runs, "replay", "sommeil", "test_id") or [])
        ),
        "replay_vs_sommeil_test_ood": dict(
            zip(GRAINES, ecarts_par_graine(runs, "replay", "sommeil", "test_ood") or [])
        ),
        "sommeil_vs_seq_test_id": dict(
            zip(GRAINES, ecarts_par_graine(runs, "sommeil", "seq", "test_id") or [])
        ),
        "mention": "replay lit des etiquettes de toutes les taches vues ; sommeil contre seq sans egalisation de budget : descriptif seulement.",
    }
    return out


# --- Assemblage et publication -------------------------------------------------------


def construire(runs: dict, calibration: dict) -> dict:
    g0, g1, g2 = porte_g0(runs), porte_g1(runs), porte_g2(runs)
    ecartees = sorted(set(g0["graines_ecartees"]) | set(g1["graines_ecartees"]) | set(g2["graines_ecartees"]))
    graines_ok = [g for g in GRAINES if g not in ecartees]
    portes_ok = g0["ok"] and g1["moyenne_ok"] and g2["ok"]
    out = {
        "protocole_sha256": runs.get("protocole_sha256"),
        "scellements": runs.get("scellements"),
        "graines": list(GRAINES),
        "graines_ecartees": ecartees,
        "calibration": {k: calibration.get(k) for k in ("interpretable", "sommeil_porte_passee", "retenue")},
        "portes": {"G0": g0, "G1": g1, "G2": g2, "toutes_ok": portes_ok},
    }
    out["hypotheses"] = hypotheses(runs, graines_ok)
    if not portes_ok:
        for nom in ("H1", "H2", "H3", "H4", "H5", "H6", "H7", "H8"):
            out["hypotheses"][nom]["verdict"] = NON_INTERPRETABLE
            out["hypotheses"][nom]["raison"] = "porte d'interpretabilite echouee (section 8)"
    return out


def _moy(valeur: float | None) -> str:
    """Une moyenne absente (aucune graine retenue) s'ecrit en tiret, elle ne se formate pas."""
    return "—" if valeur is None else f"{valeur:+.4f}"


def table_hypotheses(rapport: dict) -> str:
    lignes = ["| # | verdict | moyenne | par graine (0, 1, 7, 42, 99) |", "|---|---|---|---|"]
    for nom in ("H1", "H2", "H3", "H4", "H5", "H6", "H7", "H8"):
        h = rapport["hypotheses"][nom]
        if nom == "H2":
            m = h["retention_vs_reinitialisation"].get("moyenne")
            pg = h["retention_vs_reinitialisation"].get("par_graine", {})
            m2 = h["retention_vs_acquisition"].get("moyenne")
            lignes.append(
                f"| {nom} | {h['verdict']} | vs acquisition {_moy(m2)} ; vs remise a zero {_moy(m)} | "
                f"{', '.join(f'{v:+.3f}' for v in pg.values())} |"
            )
            continue
        if nom == "H1":
            parties = [f"{t} {_moy(c.get('moyenne'))}" for t, c in h.items() if isinstance(c, dict)]
            lignes.append(f"| {nom} | {h['verdict']} | {' ; '.join(parties)} | seuil -0,20 par tache |")
            continue
        moy = h.get("moyenne")
        pg = h.get("par_graine", {})
        lignes.append(
            f"| {nom} | {h['verdict']} | {_moy(moy)} | {', '.join(f'{v:+.3f}' for v in pg.values()) or '—'} |"
        )
    return "\n".join(lignes)


def table_portes(rapport: dict) -> str:
    p = rapport["portes"]
    return "\n".join(
        [
            "| porte | verdict | graines ecartees |",
            "|---|---|---|",
            f"| G0 (`initial`, moyenne en [0,15 ; 0,35]) | {'ok' if p['G0']['ok'] else 'ECHEC'} | {p['G0']['graines_ecartees']} |",
            f"| G1 (`seq` >= 0,90 moyenne, 0,80 plancher) | {'ok' if p['G1']['ok'] else 'ECHEC'} | {p['G1']['graines_ecartees']} |",
            f"| G2 (temoin permute : cle apprise >= 0,80, vraie cle <= 0,20) | {'ok' if p['G2']['ok'] else 'ECHEC'} | {p['G2']['graines_ecartees']} |",
        ]
    )


def ecrire(chemin: pathlib.Path, contenu: dict) -> None:
    chemin.write_text(
        json.dumps(contenu, ensure_ascii=False, separators=(",", ":")) + "\n", encoding="utf-8"
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--dir", required=True, type=pathlib.Path)
    parser.add_argument("--quiet", action="store_true")
    args = parser.parse_args(argv)
    runs_path, cal_path = args.dir / "runs.json", args.dir / "calibration.json"
    for chemin in (runs_path, cal_path):
        if not chemin.is_file():
            print(f"artefact absent : {chemin}", file=sys.stderr)
            return 1
    runs = json.loads(runs_path.read_text(encoding="utf-8"))
    calibration = json.loads(cal_path.read_text(encoding="utf-8"))
    if sorted(g["graine"] for g in runs["graines"]) != sorted(GRAINES):
        print(f"graines presentes {sorted(g['graine'] for g in runs['graines'])}, attendues {list(GRAINES)}", file=sys.stderr)
        return 1
    absents = sorted({b for g in runs["graines"] for b in BRAS if b not in g["bras"]})
    if absents:
        print(f"bras absents d'au moins une graine : {absents}", file=sys.stderr)
        return 1
    rapport = construire(runs, calibration)
    ecrire(args.dir / "report.json", rapport)
    if not args.quiet:
        print(table_portes(rapport))
        print()
        print(table_hypotheses(rapport))
        if rapport["graines_ecartees"]:
            print(f"\ngraines ecartees : {rapport['graines_ecartees']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
