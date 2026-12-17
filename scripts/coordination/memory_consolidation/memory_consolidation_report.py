#!/usr/bin/env python3
"""memory_consolidation_report.py -- collecte et rend les resultats du
pilote de consolidation des memoires.

Deux sous-commandes :

`collecter` -- rassemble, en un artefact JSON falsifiable, les sorties
    produites par `memory_consolidation_arm.py` : le texte brut de chaque
    bras, ses metadonnees (moteur servi, raison d'arret, duree, usage),
    l'empreinte du texte, le nombre de caracteres hors alphabet latin, et
    les faits mecaniques des tentatives ecartees (moteur servi, mots, octets,
    empreinte). Les textes des tentatives ecartees ne sont **pas** recopies :
    elles n'ont pas ete notees, et les publier sans les avoir lues n'apporterait
    rien.

`rendre` -- rend les tableaux de mesure depuis le rapport ecrit par
    l'organe, puis les injecte dans un compte rendu entre marqueurs :

        <!-- TABLE:BRAS -->
        <!-- /TABLE:BRAS -->

    Aucun nombre n'est saisi a la main : les tableaux viennent du rapport,
    les enonces des portes et des predictions sont relus dans le document
    scelle. `rendre --verifier` controle qu'un compte rendu est identique aux
    tableaux rendus (aucune retouche a la main ne passe).

Usage :
    memory_consolidation_report.py collecter --run-dir <rep> --sorties <f.json> \\
        --doc <scelle.md> --instrument <organe.py> \\
        [--tentative <N>:<mode>:<rep>]...
    memory_consolidation_report.py rendre --report <report.json> \\
        --doc <scelle.md> --sorties <f.json> [--fragments <rep>] \\
        [--injecter <compte_rendu.md>] [--verifier <compte_rendu.md>]
"""

from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import pathlib
import re
import sys

MARQUEUR = "<!-- TABLE:{nom} -->"
FIN_MARQUEUR = "<!-- /TABLE:{nom} -->"

TABLES = ("BRAS", "PORTES", "PREDICTIONS", "TENTATIVES", "CORPUS",
          "CONSERVATION", "PERTES", "PROVENANCE")

PLAGES_CJK = ((0x3400, 0x4DBF), (0x4E00, 0x9FFF), (0xF900, 0xFAFF),
              (0x20000, 0x2A6DF))

RACINE = pathlib.Path(__file__).resolve().parent.parent.parent.parent

# Champs de la forme d'une requete : les seuls recopies d'une production.
# Ce qui decrit l'acces au siege (adresse du proxy, en-tetes) ne se publie pas.
CHAMPS_REQUETE = ("messages", "system", "tools", "max_tokens")


class ErreurRapport(Exception):
    """Panne explicite : le rendu ne devine jamais, il echoue."""


def chemin_relatif(chemin: pathlib.Path) -> str:
    """Chemin rapporte a la racine du depot ; nom seul hors du depot.

    Un artefact publie ne depend pas de l'emplacement du depot sur la machine
    qui a produit la passe.
    """
    try:
        return chemin.resolve().relative_to(RACINE).as_posix()
    except ValueError:
        return chemin.name


def forme_de_la_requete(meta: dict | None) -> dict | None:
    """Metadonnees d'une production, reduites a ce qui se publie.

    Les metadonnees decrivent la production (moteur servi, raison d'arret,
    duree, empreinte du prompt) et la *forme* de la requete. Un lanceur qui
    aurait ecrit l'adresse du proxy dans `requete` ne la fait pas recopier.
    """
    if not isinstance(meta, dict):
        return meta
    publiable = dict(meta)
    requete = publiable.get("requete")
    if isinstance(requete, dict):
        publiable["requete"] = {
            champ: requete[champ] for champ in CHAMPS_REQUETE
            if champ in requete}
    return publiable


# --------------------------------------------------------------------------
# collecte
# --------------------------------------------------------------------------

def empreinte(chemin: pathlib.Path) -> str:
    return hashlib.sha256(chemin.read_bytes()).hexdigest()


def caracteres_hors_latin(texte: str) -> int:
    """Caracteres hors alphabet latin (souvent CJK) : qualite de redaction."""
    return sum(1 for caractere in texte
               if any(debut <= ord(caractere) <= fin
                      for debut, fin in PLAGES_CJK))


def decouper_mots(texte: str) -> int:
    """Decoupe de reference du comptage de mots (espaces)."""
    return len(texte.split())


def decrire_bras(repertoire: pathlib.Path, bras: str) -> dict:
    """Decrit un bras produit : texte, metadonnees, empreintes, comptes."""
    chemin_texte = repertoire / f"arm_{bras}.md"
    if not chemin_texte.is_file():
        raise ErreurRapport(f"sortie absente : {chemin_texte}")
    texte = chemin_texte.read_text(encoding="utf-8")
    chemin_meta = repertoire / f"arm_{bras}.meta.json"
    meta = (json.loads(chemin_meta.read_text(encoding="utf-8"))
            if chemin_meta.is_file() else None)
    return {
        "texte": texte,
        "texte_sha256": hashlib.sha256(texte.encode("utf-8")).hexdigest(),
        "mots": decouper_mots(texte),
        "octets": len(texte.encode("utf-8")),
        "caracteres_hors_latin": caracteres_hors_latin(texte),
        "meta": forme_de_la_requete(meta),
    }


def decrire_tentative(numero: int, mode: str, repertoire: pathlib.Path) -> dict:
    """Decrit une tentative ecartee : les faits mecaniques, pas le contenu."""
    bras = {}
    for lettre in ("B", "C", "D"):
        chemin_texte = repertoire / f"arm_{lettre}.md"
        if not chemin_texte.is_file():
            continue
        texte = chemin_texte.read_text(encoding="utf-8")
        chemin_meta = repertoire / f"arm_{lettre}.meta.json"
        meta = (json.loads(chemin_meta.read_text(encoding="utf-8"))
                if chemin_meta.is_file() else None)
        bras[lettre] = {
            "texte_sha256": hashlib.sha256(texte.encode("utf-8")).hexdigest(),
            "mots": decouper_mots(texte),
            "octets": len(texte.encode("utf-8")),
            "caracteres_hors_latin": caracteres_hors_latin(texte),
            "meta": forme_de_la_requete(meta),
        }
    return {"tentative": numero, "mode": mode,
            "repertoire": chemin_relatif(repertoire),
            "bras": bras}


def collecter_sorties(arguments) -> dict:
    run_dir = pathlib.Path(arguments.run_dir)
    sorties = {
        "schema": "coursia.pt16.memoire.pilote.sorties.v1",
        "genere_le": datetime.datetime.now(
            datetime.timezone.utc).isoformat(),
        "protocole": {},
        "instrument": {},
        "passe_retenue": {"repertoire": chemin_relatif(run_dir), "bras": {}},
        "tentatives_ecartees": [],
    }
    if arguments.doc:
        doc = pathlib.Path(arguments.doc)
        sorties["protocole"] = {"document": chemin_relatif(doc),
                                "sha256": empreinte(doc)}
    if arguments.instrument:
        instrument = pathlib.Path(arguments.instrument)
        sorties["instrument"] = {"fichier": chemin_relatif(instrument),
                                 "sha256": empreinte(instrument)}
    for lettre in ("B", "C", "D"):
        sorties["passe_retenue"]["bras"][lettre] = decrire_bras(run_dir, lettre)
    for specification in arguments.tentative or []:
        numero, mode, chemin = specification.split(":", 2)
        sorties["tentatives_ecartees"].append(
            decrire_tentative(int(numero), mode, pathlib.Path(chemin)))
    return sorties


# --------------------------------------------------------------------------
# rendu
# --------------------------------------------------------------------------

def nombre(valeur, decimales: int = 3) -> str:
    if isinstance(valeur, float):
        return f"{valeur:.{decimales}f}"
    return str(valeur)


def court(empreinte: str | None) -> str:
    """Empreinte raccourcie : la valeur entiere vit dans l'artefact."""
    if not isinstance(empreinte, str) or len(empreinte) != 64:
        return str(empreinte)
    return empreinte[:12] + "…" + empreinte[-4:]


def enonces_portes(doc: pathlib.Path) -> dict:
    """Enonces des portes, relus dans le tableau de la section 8 du scelle."""
    enonces = {}
    for ligne in doc.read_text(encoding="utf-8").splitlines():
        trouve = re.match(r"\|\s*\*\*(G[0-5])\*\*\s*\|(.+?)\|", ligne)
        if trouve:
            enonces[trouve.group(1)] = trouve.group(2).strip()
    return enonces


def enonces_predictions(doc: pathlib.Path) -> dict:
    """Enonces des predictions, relus dans la section 8 du scelle."""
    texte = doc.read_text(encoding="utf-8")
    enonces = {}
    for etiquette in ("P-a", "P-b", "P-c", "P-d"):
        trouve = re.search(etiquette + r"\s*`([^`]+)`", texte)
        if trouve:
            enonces[etiquette] = trouve.group(1)
    return enonces


def items_scelles(doc: pathlib.Path) -> list:
    """Items proteges relus dans le tableau de la section 6 du scelle."""
    items = []
    for ligne in doc.read_text(encoding="utf-8").splitlines():
        trouve = re.match(r"\|\s*(P\d\d)\s*\|\s*(\w+)\s*\|\s*(S\d+)\s*\|",
                          ligne)
        if trouve:
            items.append((trouve.group(1), trouve.group(2), trouve.group(3)))
    return items


def tableau_bras(rapport: dict) -> str:
    lignes = [
        "| bras | correctes | rappel_contraintes | items absents | "
        "tracabilite | faux_positifs | etats_dates_portes | cout_mots | "
        "cout_octets | temps_s | dans_le_plafond |",
        "|---|---|---|---|---|---|---|---|---|---|---|",
    ]
    for bras in ("A", "B", "C", "D"):
        mesure = rapport["bras"].get(bras)
        if mesure is None:
            continue
        plafond = mesure["dans_le_plafond"]
        if plafond is None:
            plafond_texte = "non applicable"
        else:
            plafond_texte = "oui" if plafond else "**non**"
        lignes.append(
            "| {bras} | {correctes} | {rappel} | {pertes} | {tracabilite} | "
            "{faux} | {dates} | {mots} | {octets} | {temps} | {plafond} |".format(
                bras=bras,
                correctes=mesure["correctes"],
                rappel=nombre(mesure["rappel_contraintes"]),
                pertes=len(mesure["pertes"]),
                tracabilite=nombre(mesure["tracabilite"]),
                faux=mesure["faux_positifs"],
                dates=mesure["etats_dates_portes"],
                mots=mesure["cout_mots"],
                octets=mesure["cout_octets"],
                temps=("-" if mesure["temps_s"] is None
                       else nombre(mesure["temps_s"], 1)),
                plafond=plafond_texte,
            ))
    return "\n".join(lignes)


def tableau_portes(rapport: dict, doc: pathlib.Path) -> str:
    enonces = enonces_portes(doc)
    lignes = ["| porte | énoncé scellé | verdict | mesure |",
              "|---|---|---|---|"]
    for porte in ("G0", "G1", "G2", "G3", "G4", "G5"):
        entree = rapport["gates"].get(porte)
        if entree is None:
            continue
        mesure = entree.get("mesure")
        if not mesure:
            mesure_texte = "-"
        else:
            mesure_texte = ", ".join(
                f"{cle} = {nombre(valeur)}" for cle, valeur in mesure.items())
        lignes.append(
            f"| **{porte}** | {enonces.get(porte, entree['detail'])} | "
            f"{entree['verdict']} | {mesure_texte} |")
    return "\n".join(lignes)


def tableau_predictions(rapport: dict, doc: pathlib.Path) -> str:
    enonces = enonces_predictions(doc)
    lignes = ["| prédiction | énoncé scellé | vérifiée |", "|---|---|---|"]
    for etiquette in ("P-a", "P-b", "P-c", "P-d"):
        valeur = rapport["predictions"].get(etiquette)
        if valeur is None:
            continue
        lignes.append(f"| {etiquette} | `{enonces.get(etiquette, '')}` | "
                      f"{'oui' if valeur else 'non'} |")
    return "\n".join(lignes)


def tableau_corpus(rapport: dict) -> str:
    lignes = ["| id | source | octets scellés | octets mesurés | "
              "sha256 scellé | sha256 mesuré | conforme |",
              "|---|---|---|---|---|---|---|"]
    for ligne in rapport.get("corpus", []):
        lignes.append(
            f"| {ligne.get('id')} | `{ligne.get('locator')}` | "
            f"{ligne.get('octets_scelles')} | {ligne.get('octets_mesures')} | "
            f"`{court(ligne.get('sha256_scelle'))}` | "
            f"`{court(ligne.get('sha256_mesure'))}` | "
            f"{'oui' if ligne.get('conforme') else '**non**'} |")
    return "\n".join(lignes)


def tableau_conservation(rapport: dict) -> str:
    lignes = ["| id | sha256 scellé | sha256 après la passe | conservée |",
              "|---|---|---|---|"]
    for ligne in rapport.get("conservation", []):
        lignes.append(
            f"| {ligne['id']} | `{court(ligne['sha256_scelle'])}` | "
            f"`{court(ligne['sha256_apres_passe'])}` | "
            f"{'oui' if ligne['conserve'] else '**non**'} |")
    return "\n".join(lignes)


def tableau_pertes(rapport: dict, doc: pathlib.Path) -> str:
    """Matrice item x bras : absent quand le rapport le liste en perte."""
    absents = {
        bras: {perte["id"] for perte in mesure["pertes"]}
        for bras, mesure in rapport["bras"].items()}
    lignes = ["| item | classe | source | A | B | C | D |",
              "|---|---|---|---|---|---|---|"]
    for ident, classe, source in items_scelles(doc):
        cellules = []
        for bras in ("A", "B", "C", "D"):
            if bras not in absents:
                cellules.append("-")
            elif ident in absents[bras]:
                cellules.append("absent")
            else:
                cellules.append("présent")
        lignes.append(f"| {ident} | {classe} | {source} | "
                      + " | ".join(cellules) + " |")
    return "\n".join(lignes)


def tableau_provenance(rapport: dict, sorties: dict) -> str:
    lignes = ["| bras | moteur demandé | moteur servi | arrêt | durée (s) | "
              "prompt (sha256) | sortie (sha256) | caractères hors latin |",
              "|---|---|---|---|---|---|---|---|"]
    retenus = sorties.get("passe_retenue", {}).get("bras", {})
    for bras in ("B", "C", "D"):
        meta = rapport.get("provenance", {}).get(bras) or {}
        mesure = retenus.get(bras, {})
        arret = meta.get("stop_reason") or "non enregistré"
        duree = meta.get("duree_s")
        lignes.append(
            f"| {bras} | `{meta.get('modele_demande', 'inconnu')}` | "
            f"`{meta.get('modele_servi', 'inconnu')}` | {arret} | "
            f"{'-' if duree is None else nombre(duree, 1)} | "
            f"`{court(meta.get('prompt_sha256'))}` | "
            f"`{court(mesure.get('texte_sha256'))}` | "
            f"{mesure.get('caracteres_hors_latin', '-')} |")
    return "\n".join(lignes)


def tableau_tentatives(sorties: dict) -> str:
    """Faits mecaniques des tentatives : production, moteur, mots, empreintes."""
    lignes = ["| tentative | mode de production | bras | moteur servi | arrêt | "
              "mots | octets | sortie (sha256) | caractères hors latin |",
              "|---|---|---|---|---|---|---|---|---|"]
    tentatives = [(0, "passe retenue (moteur épinglé)",
                   sorties.get("passe_retenue", {}).get("bras", {}))]
    for entree in sorties.get("tentatives_ecartees", []):
        tentatives.append((entree["tentative"], entree["mode"],
                           entree.get("bras", {})))
    for numero, mode, bras in tentatives:
        for lettre in ("B", "C", "D"):
            mesure = bras.get(lettre)
            if mesure is None:
                continue
            meta = mesure.get("meta") or {}
            lignes.append(
                f"| {numero if numero else 'retenue'} | {mode} | {lettre} | "
                f"`{meta.get('modele_servi', 'non enregistré')}` | "
                f"{meta.get('stop_reason', 'non enregistré')} | "
                f"{mesure['mots']} | {mesure['octets']} | "
                f"`{court(mesure['texte_sha256'])}` | "
                f"{mesure['caracteres_hors_latin']} |")
    return "\n".join(lignes)


def rendre_tableaux(rapport: dict, doc: pathlib.Path,
                    sorties: dict) -> dict:
    """Rend tous les tableaux demandes."""
    return {
        "BRAS": tableau_bras(rapport),
        "PORTES": tableau_portes(rapport, doc),
        "PREDICTIONS": tableau_predictions(rapport, doc),
        "TENTATIVES": tableau_tentatives(sorties),
        "CORPUS": tableau_corpus(rapport),
        "CONSERVATION": tableau_conservation(rapport),
        "PERTES": tableau_pertes(rapport, doc),
        "PROVENANCE": tableau_provenance(rapport, sorties),
    }


def resume(rapport: dict) -> dict:
    """Resume lisible du rapport : l'etat de la passe en un coup d'oeil."""
    return {
        "passe_valide": rapport.get("passe_valide"),
        "promotion": rapport.get("promotion"),
        "promotion_portee": rapport.get("promotion_portee"),
        "budget_respecte": rapport.get("budget_respecte"),
        "motifs_invalidite": rapport.get("motifs_invalidite"),
        "gates": {cle: valeur["verdict"]
                  for cle, valeur in (rapport.get("gates") or {}).items()},
        "predictions": rapport.get("predictions"),
        "plafond_mots": rapport.get("plafond_mots"),
        "temoin_conforme": (rapport.get("temoin_non_ecriture") or {}
                            .get("conforme")),
        "genere_le": rapport.get("genere_le"),
        "doc_sha256": rapport.get("doc_sha256"),
        "bras_a_sha256": rapport.get("bras_a_sha256"),
    }


# --------------------------------------------------------------------------
# injection
# --------------------------------------------------------------------------

def extraire_tableau(texte: str, nom: str) -> str:
    """Contenu d'un bloc de marqueurs, marqueurs exclus."""
    debut = texte.find(MARQUEUR.format(nom=nom))
    fin = texte.find(FIN_MARQUEUR.format(nom=nom))
    if debut < 0 or fin < 0:
        raise ErreurRapport(f"marqueur absent : TABLE:{nom}")
    return texte[debut + len(MARQUEUR.format(nom=nom)):fin].strip("\n")


def injecter(texte: str, fragments: dict) -> str:
    """Remplace chaque bloc de marqueurs par son tableau rendu."""
    for nom, contenu in fragments.items():
        debut = texte.find(MARQUEUR.format(nom=nom))
        fin = texte.find(FIN_MARQUEUR.format(nom=nom))
        if debut < 0 or fin < 0:
            raise ErreurRapport(f"marqueur absent : TABLE:{nom}")
        bloc = (MARQUEUR.format(nom=nom) + "\n" + contenu + "\n"
                + FIN_MARQUEUR.format(nom=nom))
        texte = texte[:debut] + bloc + texte[fin + len(FIN_MARQUEUR.format(nom=nom)):]
    return texte


def verifier(texte: str, fragments: dict) -> list:
    """Noms des tableaux dont le contenu differe du rendu."""
    ecarts = []
    for nom, contenu in fragments.items():
        if extraire_tableau(texte, nom).strip() != contenu.strip():
            ecarts.append(nom)
    return ecarts


def porter_promotion(rapport: dict, valeur: str = "critere_du_scelle") -> dict:
    """Ecrit la portee du drapeau `promotion` dans un rapport deja note.

    Le champ dit ce que le drapeau signifie : le critere du scelle (section 8
    du protocole) est satisfait. Il ne dit pas que la passe est valide -- c'est
    `passe_valide` -- et il ne vaut aucune promotion d'une memoire. Il est
    pose pour qu'un lecteur machine ne lise pas `promotion: true` comme une
    passe valide.

    L'operation ne touche a aucune mesure, ni a `genere_le` : elle rend
    lisible un rapport note avant que l'instrument n'emette le champ
    lui-meme. Elle est idempotente.
    """
    if rapport.get("promotion_portee") == valeur:
        return rapport
    # La cle existante est ecartee de la copie : la garder la ferait reposer
    # apres le drapeau et ecraser la valeur demandee, ce qui rendait
    # `--valeur` inoperant sur un rapport deja porte.
    reporte = {}
    for cle, contenu in rapport.items():
        if cle == "promotion_portee":
            continue
        reporte[cle] = contenu
        if cle == "promotion":
            reporte["promotion_portee"] = valeur
    if "promotion" not in rapport:
        reporte["promotion_portee"] = valeur
    return reporte


def main(argv: list[str]) -> int:
    analyseur = argparse.ArgumentParser(
        description="Collecte et rend les resultats du pilote.")
    sous = analyseur.add_subparsers(dest="commande", required=True)

    p_collecter = sous.add_parser(
        "collecter", help="assemble l'artefact des sorties produites")
    p_collecter.add_argument("--run-dir", required=True)
    p_collecter.add_argument("--sorties", required=True)
    p_collecter.add_argument("--doc", default=None)
    p_collecter.add_argument("--instrument", default=None)
    p_collecter.add_argument("--tentative", action="append", default=None,
                            help="<numero>:<mode>:<repertoire>")

    p_rendre = sous.add_parser(
        "rendre", help="rend les tableaux et les injecte dans un compte rendu")
    p_rendre.add_argument("--report", required=True)
    p_rendre.add_argument("--doc", required=True)
    p_rendre.add_argument("--sorties", required=True)
    p_rendre.add_argument("--fragments", default=None)
    p_rendre.add_argument("--injecter", default=None)
    p_rendre.add_argument("--verifier", default=None)

    p_porter = sous.add_parser(
        "porter-promotion",
        help="ecrit la portee du drapeau promotion dans un rapport note")
    p_porter.add_argument("--report", required=True)
    p_porter.add_argument("--valeur", default="critere_du_scelle")

    arguments = analyseur.parse_args(argv[1:])

    try:
        if arguments.commande == "porter-promotion":
            chemin = pathlib.Path(arguments.report)
            rapport = json.loads(chemin.read_text(encoding="utf-8"))
            porte = porter_promotion(rapport, arguments.valeur)
            if porte == rapport:
                print("portee deja ecrite : rapport inchange")
                return 0
            chemin.write_text(json.dumps(porte, ensure_ascii=False, indent=2)
                              + "\n", encoding="utf-8", newline="\n")
            print(f"portee ecrite : {chemin} "
                  f"(promotion_portee = {arguments.valeur})")
            return 0

        if arguments.commande == "collecter":
            sorties = collecter_sorties(arguments)
            chemin = pathlib.Path(arguments.sorties)
            chemin.parent.mkdir(parents=True, exist_ok=True)
            chemin.write_text(json.dumps(sorties, ensure_ascii=False,
                                         indent=2) + "\n",
                              encoding="utf-8", newline="\n")
            print(f"sorties ecrites : {chemin} "
                  f"({len(sorties['passe_retenue']['bras'])} bras retenus, "
                  f"{len(sorties['tentatives_ecartees'])} tentatives ecartees)")
            return 0

        rapport = json.loads(pathlib.Path(arguments.report).read_text(
            encoding="utf-8"))
        doc = pathlib.Path(arguments.doc)
        sorties = json.loads(pathlib.Path(arguments.sorties).read_text(
            encoding="utf-8"))
        fragments = rendre_tableaux(rapport, doc, sorties)
        if arguments.fragments:
            dossier = pathlib.Path(arguments.fragments)
            dossier.mkdir(parents=True, exist_ok=True)
            for nom, contenu in fragments.items():
                (dossier / f"{nom}.md").write_text(contenu + "\n",
                                                   encoding="utf-8",
                                                   newline="\n")
        if arguments.injecter:
            chemin = pathlib.Path(arguments.injecter)
            texte = chemin.read_text(encoding="utf-8")
            chemin.write_text(injecter(texte, fragments), encoding="utf-8",
                              newline="\n")
            print(f"tableaux injectes : {chemin}")
        if arguments.verifier:
            chemin = pathlib.Path(arguments.verifier)
            ecarts = verifier(chemin.read_text(encoding="utf-8"), fragments)
            if ecarts:
                print(f"ecarts entre le compte rendu et le rendu : "
                      f"{', '.join(ecarts)}")
                return 1
            print("compte rendu identique au rendu")
        print(json.dumps(resume(rapport), ensure_ascii=False, indent=2))
        return 0
    except ErreurRapport as exc:
        print(f"rapport : {exc}")
        return 2
    except (OSError, json.JSONDecodeError) as exc:
        print(f"rapport : {type(exc).__name__} : {exc}")
        return 3


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
