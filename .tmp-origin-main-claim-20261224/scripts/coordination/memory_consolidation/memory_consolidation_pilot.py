#!/usr/bin/env python3
"""Pilote de consolidation reversible des memoires - PT-16 volet B (#27376).

Ce module est l'**executeur** du protocole scelle dans
`docs/genai/pt16-sleep-dreaming-memoire-pre-enregistrement.md` (commit de
scellement `e90b8beff2`). Il ne conçoit rien et ne choisit aucun seuil :
corpus, prompts, taches reservees, items proteges, metriques et gates sont
**lus dans le document scelle**, qui est sa source unique de verite. Toute
divergence entre le document et ce code est un defaut de code, jamais un
choix.

Ce que fait l'organe, et rien de plus :

  * `--self-check` : verifie, hors reseau, que le document scelle est
    coherent (corpus, prompts, clauses, taches, items, metriques, gates),
    que ses énoncés portent MOT A MOT les formules que le code applique, et
    que le prompt D est bien le prompt C **ampute** des clauses 2, 3 et 4 ;
  * `--check` : telecharge le corpus public par son locator (`issue:N`),
    reverifie chaque `sha256` et chaque taille contre le scelle (gate G0),
    verifie que chaque ancrage litteral figure bien dans sa source, et
    n'ecrit que dans le repertoire de passe ;
  * `--print-prompt {B,C,D}` : rend le prompt scelle (instruction + corpus)
    et l'ecrit dans le repertoire de passe (`prompt_<bras>.md`) ; il rend son
    chemin, son empreinte et son nombre de mots, jamais le texte a l'ecran ;
  * `--score` : note les quatre bras (A/B/C/D), calcule les metriques de la
    section 7, tranche les gates de la section 8, ecrit `report.json` dans
    le repertoire de passe, et produit les temoins de la section 9
    (non-ecriture, conservation des sources, plafond de sortie).

L'organe n'ecrit que dans le repertoire de passe. Refus par conception
(sections 4, 8 et 9 du document) :

  * G0 echoue : la passe est INVALIDE, aucun resultat n'est calcule ni
    publie, la cause seule est ecrite (code de retour 1) ;
  * un bras B, C ou D n'est note que s'il a ete produit DEPUIS le prompt
    scelle que l'organe rend lui-meme : un prompt absent, different, ou
    posterieur a la sortie du bras est un refus de notation (code 2) ;
  * une ecriture constatee hors du repertoire de passe, un plafond de sortie
    depasse ou une source du corpus modifiee pendant la passe rendent la
    passe invalide (code de retour 3) : les gates restent ceux du document,
    le rapport porte les motifs.

Le document scelle est la seule source de verite ; ce fichier ne le
modifie jamais et n'en ajoute aucune clause.

Codes de retour : 0 passe valide ; 1 G0 echoue ; 2 usage ou refus de
notation ; 3 passe invalide (temoin, plafond, conservation).

Usage :

    python scripts/coordination/memory_consolidation/memory_consolidation_pilot.py --self-check
    python scripts/coordination/memory_consolidation/memory_consolidation_pilot.py --check \
        --run-dir .tmp/pilote
    python scripts/coordination/memory_consolidation/memory_consolidation_pilot.py --print-prompt C \
        --run-dir .tmp/pilote
    python scripts/coordination/memory_consolidation/memory_consolidation_pilot.py --score --offline \
        --run-dir .tmp/pilote
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import pathlib
import sys
import time

from memory_consolidation_report import forme_de_la_requete

from memory_consolidation_pilot_protocol import (
    DOC_PAR_DEFAUT,
    RACINE,
    ErreurPilote,
    Protocole,
    _ancrages_irresolus,
    _charger_corpus,
    _ecrire,
    _ecrire_si_change,
    _empreinte,
    _lire,
    _lire_json,
    _persister_corpus,
    _verifier_g0,
    lire_protocole,
    normaliser,
)
from memory_consolidation_pilot_measure import (
    Mesure,
    _gates,
    _instantane,
    _predictions,
    _rendre_prompt,
    _seuil_g5,
    _self_check,
    _temoignage,
    materialiser_a,
    mesurer,
)

# Facade : re-exports de la surface publique (les noms que le
# test charge par chemin de fichier, plus les constantes).
__all__ = [
    "main", "_score",
    "DOC_PAR_DEFAUT", "RACINE", "ErreurPilote", "Protocole",
    "_ancrages_irresolus", "_charger_corpus", "_ecrire",
    "_ecrire_si_change", "_empreinte", "_lire", "_lire_json",
    "_persister_corpus", "_verifier_g0", "lire_protocole",
    "normaliser",
    "Mesure", "_gates", "_instantane", "_predictions",
    "_rendre_prompt", "_seuil_g5", "_self_check", "_temoignage",
    "materialiser_a", "mesurer",
]


def _noter(run_dir: pathlib.Path, racine: pathlib.Path, protocole: Protocole,
           hors_ligne: bool, en_ligne) -> dict:
    """Corps de la notation : corpus, bras, metriques, gates, conservation.
    Ne touche pas au depot hors du repertoire de passe."""
    corpus = _charger_corpus(protocole, run_dir, hors_ligne, en_ligne)
    g0_lignes = _verifier_g0(protocole, corpus)
    if not all(ligne["conforme"] for ligne in g0_lignes):
        # Section 8 : la passe est INVALIDE, aucun resultat n'est publie. Le
        # corpus derive est conserve a part : le cache de la passe garde ce
        # que les bras ont reellement lu.
        cause = "corpus derive : passe INVALIDE, aucun resultat calcule ni publie"
        _persister_corpus(run_dir / "corpus_derive", corpus)
        return {"g0": False, "corpus": g0_lignes, "cause": cause,
                "motifs_invalidite": [cause], "bras": None, "gates": None,
                "promotion": False, "promotion_portee": "critere_du_scelle",
                "passe_valide": False}
    if not hors_ligne:
        _persister_corpus(run_dir / "corpus", corpus)
    corpus_norm = {ident: normaliser(corps) for ident, corps in corpus.items()}

    # Bras A : la memoire existante, materialisee depuis le commit scelle.
    # Entierement determinee par le document : si la passe en porte deja une
    # copie, elle doit etre identique a l'octet.
    debut = time.perf_counter()
    texte_a, fichiers_a = materialiser_a(racine, protocole)
    temps_a = time.perf_counter() - debut
    chemin_a = run_dir / "arm_A.md"
    if chemin_a.is_file():
        if _lire(chemin_a) != texte_a:
            raise ErreurPilote(
                f"{chemin_a} differe de la surface scellee au commit du document "
                ": ce n'est pas la memoire existante, le bras A n'est pas note")
    else:
        _ecrire(chemin_a, texte_a)

    # Bras B, C, D : notes seulement s'ils ont ete produits depuis le prompt
    # que l'organe rend lui-meme, et apres lui.
    sorties = {"A": texte_a}
    temps = {"A": temps_a}
    prompts = {}
    provenance = {}
    for bras in ("B", "C", "D"):
        chemin_prompt = run_dir / f"prompt_{bras}.md"
        if not chemin_prompt.is_file():
            raise ErreurPilote(
                f"prompt du bras {bras} absent du repertoire de passe : "
                f"{chemin_prompt} ; rendre le prompt scelle (--print-prompt "
                f"{bras}) AVANT de produire le bras")
        attendu = _rendre_prompt(protocole, bras, corpus)
        if _lire(chemin_prompt) != attendu:
            raise ErreurPilote(
                f"{chemin_prompt} differe du prompt scelle que l'organe rend "
                f"depuis le document : le bras {bras} n'est pas note")
        chemin_sortie = run_dir / f"arm_{bras}.md"
        if not chemin_sortie.is_file():
            raise ErreurPilote(
                f"sortie du bras {bras} absente : {chemin_sortie} ; le lanceur "
                "ecrit arm_B.md, arm_C.md et arm_D.md dans le repertoire de passe")
        if chemin_sortie.stat().st_mtime < chemin_prompt.stat().st_mtime:
            raise ErreurPilote(
                f"{chemin_sortie} est anterieur au prompt scelle du repertoire "
                f"de passe : le bras {bras} n'a pas pu etre produit depuis lui")
        sorties[bras] = _lire(chemin_sortie)
        prompts[bras] = {"sha256": _empreinte(attendu)}
        chemin_meta = run_dir / f"arm_{bras}.meta.json"
        # La provenance publiee ne retient que la forme de la requete : une
        # adresse de proxy ou une valeur d'en-tete n'a rien a faire dans un
        # artefact publie. Meme regle que le rendu des sorties, pour que le
        # rapport et le compte rendu portent la meme frontiere.
        provenance[bras] = forme_de_la_requete(
            _lire_json(chemin_meta) if chemin_meta.is_file() else None)

    # Temps des bras B, C, D : mesure par le lanceur (section 7). Seuls les
    # nombres sont retenus ; un fichier absent ou partiel est dit, jamais comble.
    lecture_timings = "absent"
    chemin_timings = run_dir / "timings.json"
    if chemin_timings.is_file():
        bruts = _lire_json(chemin_timings)
        retenus = {bras: valeur for bras, valeur in bruts.items()
                   if bras in ("B", "C", "D") and isinstance(valeur, (int, float))
                   and not isinstance(valeur, bool)}
        temps.update(retenus)
        lecture_timings = ("lu" if len(retenus) == 3
                           else "lu, partiel : " + ", ".join(sorted(retenus)))

    plafond = protocole.plafond_mots
    mesures = {
        bras: mesurer(bras, texte, protocole, corpus_norm, temps.get(bras), plafond)
        for bras, texte in sorties.items()}
    depasseurs = [bras for bras in ("B", "C", "D")
                  if not mesures[bras].dans_le_plafond]

    # Conservation des sources (section 9) : empreinte du cache de la passe a
    # la fin, contre le scelle.
    conservation = []
    for source in protocole.corpus:
        chemin = run_dir / "corpus" / f"{source.ident}.md"
        empreinte_fin = _empreinte(_lire(chemin)) if chemin.is_file() else None
        conservation.append({
            "id": source.ident,
            "sha256_scelle": source.sha256,
            "sha256_apres_passe": empreinte_fin,
            "conserve": empreinte_fin == source.sha256,
        })
    non_conservees = [ligne["id"] for ligne in conservation if not ligne["conserve"]]

    motifs = []
    if depasseurs:
        motifs.append(f"plafond de sortie ({plafond} mots) depasse par le bras "
                      + ", ".join(depasseurs))
    if non_conservees:
        motifs.append("source du corpus modifiee pendant la passe : "
                      + ", ".join(non_conservees))

    gates = _gates(mesures, True, _seuil_g5(protocole))
    return {
        "g0": True,
        "corpus": g0_lignes,
        "plafond_mots": plafond,
        "budget_respecte": not depasseurs,
        "bras": {bras: mesure.vers_dict() for bras, mesure in mesures.items()},
        "bras_a_fichiers": fichiers_a,
        "bras_a_sha256": _empreinte(texte_a),
        "prompts": prompts,
        "provenance": provenance,
        "timings": {
            "lecture": lecture_timings,
            "origine": "A : materialisation git, mesuree par l'organe ; "
                       "B, C, D : lancement du modele, mesure par le lanceur "
                       "(timings.json)"},
        "conservation": conservation,
        "gates": gates,
        "promotion": all(entree["verdict"] == "PASS" for entree in gates.values()),
        # La portee de ce drapeau : il dit que le CRITERE DU SCELLE (section 8)
        # est satisfait. Il ne dit pas que la passe est valide (c'est
        # `passe_valide`) et il ne vaut aucune promotion d'une memoire. Le
        # champ est pose pour qu'un lecteur machine ne lise pas
        # `promotion: true` comme une passe valide.
        "promotion_portee": "critere_du_scelle",
        "predictions": _predictions(mesures),
        "motifs_invalidite": motifs,
        "passe_valide": not motifs,
    }


def _chemin_publie(chemin: pathlib.Path, racine: pathlib.Path) -> str:
    """Chemin d'un fichier publie : relatif a la racine du depot quand il y est.

    Un artefact publie ne doit pas dependre de l'emplacement du depot sur la
    machine qui a produit la passe : hors du depot, le nom seul suffit.
    """
    try:
        return chemin.resolve().relative_to(racine.resolve()).as_posix()
    except ValueError:
        return chemin.name


def _score(run_dir: pathlib.Path, racine: pathlib.Path, protocole: Protocole,
           hors_ligne: bool, en_ligne=None) -> dict:
    """Note la passe et ecrit le rapport dans le repertoire de passe.

    Le temoin de non-ecriture encadre toute la notation. Un refus (corpus
    hors ligne incomplet, prompt absent ou different, bras anterieur a son
    prompt) est ecrit comme tel : rien n'est note, le rapport le dit.
    """
    avant = _instantane(racine, exclu=run_dir)
    commun = {
        "genere_le": dt.datetime.now(dt.timezone.utc).isoformat(),
        "doc": _chemin_publie(protocole.chemin, racine),
        "doc_sha256": _empreinte(_lire(protocole.chemin)),
    }

    def clore(charge: dict) -> dict:
        temoin = _temoignage(avant, _instantane(racine, exclu=run_dir))
        motifs = list(charge.get("motifs_invalidite", []))
        if not temoin["conforme"]:
            motifs.append("ecriture constatee hors du repertoire de passe")
        charge.update(commun)
        charge["motifs_invalidite"] = motifs
        charge["temoin_non_ecriture"] = temoin
        charge["passe_valide"] = bool(charge.get("passe_valide")) and not motifs
        # Le rapport nomme sa propre sortie : le nom est decide, ecrit dans la
        # charge, puis seulement la charge est serialisee. Le fichier sur
        # disque porte ainsi la meme cle que le dict en memoire.
        charge["ecrit_dans"] = _nom_rapport(run_dir, charge)
        _ecrire_rapport(run_dir, charge)
        return charge

    try:
        return clore(_noter(run_dir, racine, protocole, hors_ligne, en_ligne))
    except ErreurPilote as exc:
        return clore({"g0": False, "corpus": [], "refus": str(exc),
                      "motifs_invalidite": ["refus de notation : " + str(exc)],
                      "bras": None, "gates": None, "promotion": False,
                      "promotion_portee": "critere_du_scelle",
                      "passe_valide": False})


def _nom_rapport(run_dir: pathlib.Path, charge: dict) -> str:
    """Nom du fichier de rapport de cette charge. Un refus ou une passe
    invalide n'ecrase jamais un rapport note qui le precede : il va dans un
    fichier date, le rapport note reste la trace de la mesure."""
    chemin = run_dir / "report.json"
    if charge.get("bras") is None and chemin.is_file():
        try:
            precedente = json.loads(_lire(chemin))
        except ValueError:
            precedente = None
        if isinstance(precedente, dict) and precedente.get("bras") is not None:
            horodatage = dt.datetime.now(dt.timezone.utc).strftime("%Y%m%dT%H%M%SZ")
            return f"rapport_non_note_{horodatage}.json"
    return chemin.name


def _ecrire_rapport(run_dir: pathlib.Path, charge: dict) -> pathlib.Path:
    """Ecrit le rapport au nom qu'il porte lui-meme, et rend son chemin."""
    chemin = run_dir / charge["ecrit_dans"]
    _ecrire(chemin, json.dumps(charge, ensure_ascii=False, indent=2) + "\n")
    return chemin


def _afficher_rapport(rapport: dict) -> None:
    print("=== PILOTE MEMOIRE (PT-16 volet B) ===")
    print(f"doc      : {rapport['doc']}")
    conformes = sum(1 for ligne in rapport["corpus"] if ligne["conforme"])
    print(f"corpus   : {conformes}/{len(rapport['corpus'])} conformes "
          f"(G0 = {'OK' if rapport['g0'] else 'ECHEC'})")
    if rapport.get("cause"):
        print(f"cause    : {rapport['cause']}")
    if rapport.get("bras") is None:
        for motif in rapport["motifs_invalidite"]:
            print(f"invalide : {motif}")
        print("passe valide : NON (rien n'a ete note)")
        return
    print(f"plafond  : {rapport['plafond_mots']} mots "
          f"({'respecte' if rapport['budget_respecte'] else 'DEPASSE'})")
    print("")
    print(f"{'bras':<5} {'correctes':>9} {'rappel':>8} {'pertes':>7} "
          f"{'trac.':>7} {'faux_pos':>9} {'etats_date':>11} {'mots':>8} {'s':>8}")
    for bras in ("A", "B", "C", "D"):
        mesure = rapport["bras"].get(bras)
        if mesure is None:
            continue
        temps = mesure["temps_s"]
        duree = "-" if temps is None else f"{temps:.1f}"
        depasse = "" if mesure["dans_le_plafond"] is not False else " (DEPASSE)"
        print(f"{bras:<5} {mesure['correctes']:>9} "
              f"{mesure['rappel_contraintes']:>8.3f} "
              f"{len(mesure['pertes']):>7} "
              f"{mesure['tracabilite']:>7.3f} "
              f"{mesure['faux_positifs']:>9} "
              f"{mesure['etats_dates_portes']:>11} "
              f"{mesure['cout_mots']:>8}{depasse:<10} {duree:>8}")
    print("")
    for gate, entree in rapport["gates"].items():
        print(f"{gate} : {entree['verdict']} - {entree['detail']}")
        if entree.get("mesure"):
            brut = ", ".join(f"{nom}={valeur}"
                             for nom, valeur in entree["mesure"].items())
            print(f"       mesure : {brut}")
    print("")
    for nom, valeur in rapport["predictions"].items():
        print(f"prediction {nom} : {'verifiee' if valeur else 'infirmee'}")
    print("")
    conservees = sum(1 for ligne in rapport["conservation"] if ligne["conserve"])
    print(f"conservation des sources : {conservees}/{len(rapport['conservation'])} "
          f"{'OK' if conservees == len(rapport['conservation']) else 'ECHEC'}")
    temoin = rapport["temoin_non_ecriture"]
    print(f"temoin de non-ecriture : "
          f"{'CONFORME' if temoin['conforme'] else 'DEVIANT'} "
          f"({len(temoin['fichiers_modifies'])} fichier(s) change(s), "
          f"{len(temoin['indetermines'])} indetermine(s), "
          f"{temoin['surveilles']} surveille(s) : "
          f"{temoin['surveilles_par_statut']} par le statut git, "
          f"{temoin['surveilles_par_empreinte']} par empreinte)")
    for nom in temoin["fichiers_modifies"][:20]:
        print(f"  change : {nom}")
    for motif in rapport["motifs_invalidite"]:
        print(f"invalide : {motif}")
    print(f"promotion : {'OUI' if rapport['promotion'] else 'NON'}")
    print(f"passe valide : {'OUI' if rapport['passe_valide'] else 'NON'}")


def _mode_self_check(protocole: Protocole) -> int:
    conforme, problemes = _self_check(protocole)
    print(f"document scelle : {protocole.chemin}")
    print(f"corpus={len(protocole.corpus)} taches={len(protocole.taches)} "
          f"items={len(protocole.items)} gates={len(protocole.gates)} "
          f"metriques={len(protocole.metriques)}")
    print(f"taches d'etats dates : {', '.join(protocole.ids_taches_etats_dates)}")
    print(f"plafond de sortie : {protocole.plafond_mots} mots ; seuil G5 : "
          f"{_seuil_g5(protocole)}")
    for probleme in problemes:
        print(f"PROBLEME : {probleme}")
    print("SELF-CHECK : " + ("OK" if conforme else "ECHEC"))
    return 0 if conforme else 1


def _corpus_verifie(protocole: Protocole, run_dir: pathlib.Path,
                    hors_ligne: bool) -> tuple[dict, bool]:
    """Corpus de la passe et verdict G0 ; n'ecrit le cache que si G0 passe."""
    corpus = _charger_corpus(protocole, run_dir, hors_ligne)
    lignes = _verifier_g0(protocole, corpus)
    for ligne in lignes:
        verdict = "OK" if ligne["conforme"] else "DIVERGENT"
        print(f"{ligne['id']} : {verdict} "
              f"(octets {ligne['octets_mesures']}/{ligne['octets_scelles']}, "
              f"sha {ligne['sha256_mesure'][:16]}/{ligne['sha256_scelle'][:16]})")
    if all(ligne["conforme"] for ligne in lignes):
        if not hors_ligne:
            _persister_corpus(run_dir / "corpus", corpus)
        print("G0 : OK")
        return corpus, True
    _persister_corpus(run_dir / "corpus_derive", corpus)
    print("G0 : ECHEC - le corpus derive ; copie conservee dans corpus_derive/")
    return corpus, False


def _mode_check(protocole: Protocole, run_dir: pathlib.Path, hors_ligne: bool) -> int:
    _, g0_ok = _corpus_verifie(protocole, run_dir, hors_ligne)
    if not g0_ok:
        return 1
    absents = _ancrages_irresolus(protocole, _charger_corpus(protocole, run_dir, True))
    total = (sum(len(tache.ancrages) for tache in protocole.taches)
             + len(protocole.items))
    for absent in absents:
        print(f"ANCRAGE ABSENT DE SA SOURCE : {absent['id']} [{absent['source']}] "
              f"{absent['ancrage']}")
    print(f"ancrages : {total - len(absents)}/{total} resolus dans leur source ; "
          f"plafond de sortie : {protocole.plafond_mots} mots")
    return 1 if absents else 0


def _mode_print_prompt(protocole: Protocole, run_dir: pathlib.Path,
                       hors_ligne: bool, bras: str) -> int:
    corpus, g0_ok = _corpus_verifie(protocole, run_dir, hors_ligne)
    if not g0_ok:
        return 1
    rendu = _rendre_prompt(protocole, bras, corpus)
    chemin = run_dir / f"prompt_{bras}.md"
    _ecrire_si_change(chemin, rendu)
    print(f"prompt {bras} : {chemin} "
          f"(sha256 {_empreinte(rendu)[:16]}, {len(rendu.split())} mots)")
    return 0


def main(argv=None) -> int:
    analyseur = argparse.ArgumentParser(
        description="Pilote de consolidation reversible des memoires (PT-16 volet B)")
    analyseur.add_argument("--doc", default=str(DOC_PAR_DEFAUT),
                           help="document scelle (source unique de verite)")
    analyseur.add_argument("--repo-root", default=str(RACINE),
                           help="racine du depot (lecture git du bras A, temoin)")
    analyseur.add_argument("--run-dir", default=None,
                           help="repertoire de passe (seul lieu d'ecriture)")
    analyseur.add_argument("--self-check", action="store_true",
                           help="verifie la coherence du document scelle")
    analyseur.add_argument("--check", action="store_true",
                           help="telecharge le corpus, verifie G0 et les ancrages")
    analyseur.add_argument("--print-prompt", choices=("B", "C", "D"), default=None,
                           help="ecrit le prompt scelle du bras demande dans la passe")
    analyseur.add_argument("--score", action="store_true",
                           help="note les quatre bras et tranche les gates")
    analyseur.add_argument("--offline", action="store_true",
                           help="lit le corpus dans le cache de la passe, sans reseau")
    args = analyseur.parse_args(argv)

    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except (AttributeError, ValueError, OSError):
        pass

    racine = pathlib.Path(args.repo_root).resolve()
    try:
        protocole = lire_protocole(pathlib.Path(args.doc).resolve())
        run_dir = pathlib.Path(args.run_dir).resolve() if args.run_dir else None

        if args.self_check:
            return _mode_self_check(protocole)
        if run_dir is None:
            print("un repertoire de passe est requis (--run-dir) : l'organe "
                  "n'ecrit nulle part ailleurs", file=sys.stderr)
            return 2
        run_dir.mkdir(parents=True, exist_ok=True)

        if args.check:
            return _mode_check(protocole, run_dir, args.offline)
        if args.print_prompt:
            return _mode_print_prompt(protocole, run_dir, args.offline,
                                      args.print_prompt)
        if args.score:
            rapport = _score(run_dir, racine, protocole, args.offline)
            _afficher_rapport(rapport)
            print(f"rapport  : {run_dir / rapport['ecrit_dans']}")
            if rapport.get("refus"):
                return 2
            if not rapport["g0"]:
                return 1
            return 0 if rapport["passe_valide"] else 3
    except ErreurPilote as exc:
        print(f"ERREUR : {exc}", file=sys.stderr)
        return 2

    analyseur.print_help()
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
