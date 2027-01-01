#!/usr/bin/env python3
"""L'arbre du lot, et la recherche du coupable quand il est rouge (#25510).

Un lot est une suite de commits poses sur `main` : un commit par PR, chacun a
UN seul parent. C'est la forme exacte de ce qui atterrit (le depot fusionne en
squash), donc un test qui lit l'historique y voit ce qu'il verra sur `main`.

Tout se fait par `git merge-tree` et `git commit-tree` : aucun worktree, aucun
fichier touche. Vingt-cinq PRs se posent en quelques secondes. La recherche du
coupable demande git 2.40 (`merge-tree --merge-base=`) : elle le verifie avant de
commencer, et un git plus ancien est le motif ecrit au rapport.

Deux usages :

- le poste qui lance le lot (`lot_reel.py`) appelle `construire_lot` ;
- le job de recherche du coupable, dans la CI, appelle `main` : il rejoue les
  seuls tests rouges sur `main`, puis sur `main` + chaque PR, et ecrit un
  verdict par PR.

Usage (dans la CI ; `echecs` en fin de jambe, `attribuer` apres un lot rouge) :
    python scripts/ci/lot_arbre.py echecs --jambe 1 --etat failure --sortie echecs/1.json
    python scripts/ci/lot_arbre.py attribuer --echecs echecs --jambes 3 --sortie attribution.json
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from collections.abc import Callable, Iterable
from pathlib import Path

#: Sujet et en-tete du commit d'une PR dans le lot. Le numero et la tete testee
#: y sont ecrits : le lot se relit depuis git, sans fichier a cote.
SUJET = "lot: PR #{numero}"
EN_TETE = "Lot-Head"

IDENTITE = {
    "GIT_AUTHOR_NAME": "lot-coursia",
    "GIT_AUTHOR_EMAIL": "lot@localhost",
    "GIT_COMMITTER_NAME": "lot-coursia",
    "GIT_COMMITTER_EMAIL": "lot@localhost",
}

#: `merge-tree --merge-base=` n'existe pas avant.
GIT_MINIMUM = (2, 40)

#: Au-dela, l'echec n'est pas celui d'une PR : l'environnement est casse, et
#: rejouer des centaines de tests par PR ne nommerait personne.
PLAFOND_TESTS_ROUGES = 200

#: Une verification rejouee qui depasse ce delai est illisible, pas rouge.
DELAI_REJEU_S = 900

#: Les controles de la jambe qui ne sont pas des tests. La commande est celle
#: du workflow, mot pour mot (un test le verifie).
CONTROLES: dict[str, str] = {
    "guard_test_root": "python scripts/ci/guard_test_root.py",
    "absorbed_path_parity": "python scripts/ci/check_absorbed_path_parity.py --base origin/main",
    "jvm_census": "python scripts/ci/check_jvm_test_census.py --declared 8",
    "census_lectures": (
        "python scripts/ci/census_test_reads_outside_filter.py --repo-root . --ref HEAD "
        "--baseline scripts/tests/baseline_census_reads_outside_filter.json"
    ),
    # Le manifeste du curriculum decrit l'arbre ; sur l'arbre de fusion, une
    # PR qui ajoute un carnet sans le declarer le rompt. Le controle est une
    # MESURE sur l'arbre de fusion, pas une exclusion par chemin : c'est
    # l'attribution qui nomme la PR coupable (#34919, revue du 31/12).
    "curriculum_manifeste": (
        "python scripts/notebook_tools/curriculum/curriculum_qualification.py --check"
    ),
}
PREFIXE_CONTROLE = "controle:"
SCHEMA_ATTRIBUTION = "lot-attribution/v2"


class Illisible(RuntimeError):
    """La verification n'a pas rendu de verdict : ni vert, ni rouge."""


# --- git -----------------------------------------------------------------------


def git(depot: Path, *args: str, ok: tuple[int, ...] = (0,),
        env: dict[str, str] | None = None) -> tuple[int, str]:
    """Lance git et rend (code, sortie). Tout code hors de `ok` leve."""
    res = subprocess.run(
        ["git", "-C", str(depot), *args],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
        env={**os.environ, **IDENTITE, **(env or {})},
    )
    if res.returncode not in ok:
        raise RuntimeError(
            f"git {args[0]} rc={res.returncode} : {(res.stderr or res.stdout).strip()[:300]}"
        )
    return res.returncode, res.stdout


def exiger_git(depot: Path) -> None:
    """Leve si git est trop ancien pour `composer`."""
    version = git(depot, "--version")[1].strip()
    lue = re.search(r"(\d+)\.(\d+)", version)
    if not lue or (int(lue[1]), int(lue[2])) < GIT_MINIMUM:
        raise Illisible(f"{version} : il faut git {GIT_MINIMUM[0]}.{GIT_MINIMUM[1]} ou plus")


def fusionner(depot: Path, nous: str, eux: str, base: str | None = None) -> str | None:
    """L'arbre de la fusion, ou None si elle est en conflit."""
    args = ["merge-tree", "--write-tree", "--name-only"]
    if base:
        args.append(f"--merge-base={base}")
    code, sortie = git(depot, *args, nous, eux, ok=(0, 1))
    return sortie.split("\n", 1)[0].strip() if code == 0 else None


def poser(depot: Path, arbre: str, parent: str, numero: int, tete: str) -> str:
    """Un commit a un seul parent : la forme d'un squash sur `main`."""
    message = f"{SUJET.format(numero=numero)}\n\n{EN_TETE}: {tete}\n"
    return git(depot, "commit-tree", arbre, "-p", parent, "-m", message)[1].strip()


def construire_lot(depot: Path, base: str, prs: Iterable[tuple[int, str]]) -> dict:
    """Pose chaque PR sur `base`, dans l'ordre. Une PR en conflit reste dehors."""
    bout = base
    posees: list[dict] = []
    conflits: list[int] = []
    for numero, tete in prs:
        arbre = fusionner(depot, bout, tete)
        if arbre is None:
            conflits.append(numero)
            continue
        bout = poser(depot, arbre, bout, numero, tete)
        posees.append({"pr": numero, "tete": tete, "commit": bout})
    return {"base": base, "bout": bout, "prs": posees, "conflits": conflits}


def lire_lot(depot: Path, base: str = "origin/main", bout: str = "HEAD") -> dict:
    """Relit un lot depuis ses commits."""
    fmt = f"%H%x1f%P%x1f%s%x1f%(trailers:key={EN_TETE},valueonly,separator=%x20)%x1e"
    _, sortie = git(
        depot, "log", "--reverse", "--first-parent", f"--format={fmt}", f"{base}..{bout}"
    )
    prs: list[dict] = []
    racine = None
    prefixe = SUJET.format(numero="")
    # `strip()` nu retirerait aussi le separateur \x1f, qui est un blanc.
    for bloc in filter(None, (b.strip("\n") for b in sortie.split("\x1e"))):
        commit, parent, sujet, tete = (champ.strip() for champ in bloc.split("\x1f"))
        if not sujet.startswith(prefixe):
            raise Illisible(f"commit hors lot dans l'historique : {commit[:12]} {sujet!r}")
        racine = racine or parent
        prs.append({"pr": int(sujet[len(prefixe):]), "tete": tete, "commit": commit})
    if not prs:
        raise Illisible("aucun commit de lot entre la base et le bout")
    return {"base": racine, "prs": prs}


def composer(depot: Path, lot: dict, numeros: Iterable[int]) -> str | None:
    """`main` + les seules PRs demandees. None si l'une depend d'une autre."""
    voulues = set(numeros)
    bout = lot["base"]
    for pr in lot["prs"]:
        if pr["pr"] not in voulues:
            continue
        arbre = fusionner(depot, bout, pr["commit"], base=f"{pr['commit']}^")
        if arbre is None:
            return None
        bout = poser(depot, arbre, bout, pr["pr"], pr["tete"])
    return bout


# --- rejeu des verifications rouges ----------------------------------------------


def lire_lastfailed(cache: Path) -> set[str]:
    """Les tests en echec notes par pytest. Fichier absent = aucun echec."""
    fichier = cache / "v" / "cache" / "lastfailed"
    if not fichier.exists():
        return set()
    return set(json.loads(fichier.read_text(encoding="utf-8")))


def _pytest(depot: Path, cibles: list[str]) -> tuple[int, set[str]]:
    with tempfile.TemporaryDirectory(prefix="lot-cache-") as cache:
        res = subprocess.run(
            [sys.executable, "-m", "pytest", *cibles, "-q", "--tb=line",
             "--continue-on-collection-errors", "-o", f"cache_dir={cache}"],
            cwd=depot, timeout=DELAI_REJEU_S,
        )
        return res.returncode, lire_lastfailed(Path(cache))


def rejouer(depot: Path, verifs: set[str]) -> set[str]:
    """Rejoue les verifications dans l'arbre courant, rend celles qui sont rouges.

    Un test absent de l'arbre (la PR qui l'apporte n'y est pas) n'est pas rouge.
    """
    rouges: set[str] = set()
    tests = {v for v in verifs if not v.startswith(PREFIXE_CONTROLE)}
    for nom in verifs - tests:
        commande = CONTROLES[nom.removeprefix(PREFIXE_CONTROLE)].split()
        res = subprocess.run([sys.executable, *commande[1:]], cwd=depot, timeout=DELAI_REJEU_S)
        if res.returncode != 0:
            rouges.add(nom)
    presents = sorted(t for t in tests if (depot / t.split("::")[0]).exists())
    if not presents:
        return rouges
    code, echecs = _pytest(depot, presents)
    if code == 4:  # un test nomme n'existe pas dans cet arbre : rejouer les fichiers
        code, echecs = _pytest(depot, sorted({t.split("::")[0] for t in presents}))
    if code not in (0, 1, 2, 5) or (code in (1, 2) and not echecs):
        raise Illisible(f"pytest rc={code} sans test nomme")
    # Une erreur de collecte est notee au nom du FICHIER : elle vaut pour tous
    # les tests du fichier.
    return rouges | {t for t in presents if t in echecs or t.split("::")[0] in echecs}


# --- le coupable -----------------------------------------------------------------


def attribuer(
    numeros: list[int],
    verifs: set[str],
    jouer: Callable[[list[int], set[str]], set[str] | None],
    *,
    checkpoint: Callable[[dict], None] | None = None,
    mesures_initiales: list[dict] | None = None,
    lot: dict | None = None,
    run_id: str | None = None,
) -> dict:
    """Cherche les PR fautives par groupes et publie chaque mesure acquise.

    `jouer(prs, verifs)` rejoue les verifications sur `main` + ces PRs. `None`
    signifie que l'arbre ne se construit pas et n'est jamais assimile a un vert.
    Les résultats de groupe sont enregistrés dans `mesures`; un checkpoint peut
    donc être lu après interruption et réutilisé avec les mêmes têtes et tests.

    L'arbre complet et `main` sont d'abord mesurés. Les groupes sont ensuite
    séparés récursivement. Une vérification rouge dans les deux côtés peut avoir
    plusieurs causes; rouge dans aucun côté mais dans le parent indique une
    interaction, qui reste non attribuée. Le lot composé des PR restantes est
    enfin rejoué avant de déclarer les PR innocentes.
    """
    numeros = list(dict.fromkeys(numeros))
    verifs = set(verifs)
    mesures = list(mesures_initiales or [])
    cache: dict[tuple[tuple[int, ...], tuple[str, ...]], set[str] | None] = {}
    for mesure in mesures:
        groupe = mesure.get("prs")
        tests = mesure.get("verifications")
        if (not isinstance(groupe, list) or not isinstance(tests, list)
                or not set(groupe) <= set(numeros) or not set(tests) <= verifs
                or not isinstance(mesure.get("constructible"), bool)):
            raise ValueError("mesure de reprise invalide ou hors du lot")
        rouges = mesure.get("rouges", [])
        if not isinstance(rouges, list) or not set(rouges) <= set(tests):
            raise ValueError("rouges de reprise invalides ou hors des verifications")
        cle = (tuple(sorted(groupe)), tuple(sorted(tests)))
        cache[cle] = set(rouges) if mesure["constructible"] else None

    coupables: dict[int, set[str]] = {}
    dependantes: set[int] = set()
    inexpliques: set[str] = set()

    def publier(etape: str) -> None:
        if checkpoint is None:
            return
        checkpoint({
            "schema": SCHEMA_ATTRIBUTION,
            "status": "partial",
            "etape": etape,
            "run_id": run_id,
            "lot": lot,
            "prs": numeros,
            "verifications": sorted(verifs),
            "mesures": mesures,
            "coupables": {str(n): sorted(t) for n, t in sorted(coupables.items())},
            "inexpliques": sorted(inexpliques),
            "dependantes": sorted(dependantes),
        })

    def sonder(groupe: list[int], tests: set[str]) -> set[str] | None:
        cle = (tuple(sorted(groupe)), tuple(sorted(tests)))
        if cle in cache:
            return cache[cle]
        resultat = jouer(list(groupe), set(tests))
        rouges = None if resultat is None else set(resultat) & tests
        cache[cle] = rouges
        mesures.append({
            "prs": list(groupe),
            "verifications": sorted(tests),
            "constructible": resultat is not None,
            "rouges": sorted(rouges or set()),
        })
        publier("mesure")
        return rouges

    tout = sonder(numeros, verifs)
    if tout is None:
        inexpliques.update(verifs)
        return _rapport_attribution(
            "non-attribue", numeros, verifs, mesures, coupables, inexpliques,
            dependantes, lot, run_id, checkpoint,
        )

    sur_main = sonder([], tout) if tout else set()
    if sur_main is None:
        inexpliques.update(tout)
        return _rapport_attribution(
            "non-attribue", numeros, verifs, mesures, coupables, inexpliques,
            dependantes, lot, run_id, checkpoint,
        )
    restants = tout - sur_main

    def chercher(groupe: list[int], tests: set[str]) -> None:
        if not groupe or not tests:
            return
        if len(groupe) == 1:
            numero = groupe[0]
            rouges = sonder(groupe, tests)
            if rouges is None:
                # Une feuille non constructible n'identifie rien à elle seule.
                # Le résidu restants - expliquees décidera si le lot reste ouvert.
                dependantes.add(numero)
            elif rouges:
                coupables.setdefault(numero, set()).update(rouges)
            publier("verdict partiel")
            return

        resultat_groupe = sonder(groupe, tests)
        if resultat_groupe == set():
            return
        if resultat_groupe is None:
            # Un groupe non constructible est découpé en jusqu'à trois blocs :
            # une subdivision plus large réduit les rejeux quand la dépendance
            # est localisée, sans déclarer aucun bloc innocent sans mesure.
            nombre = min(3, len(groupe))
            taille, reste = divmod(len(groupe), nombre)
            sous_groupes: list[list[int]] = []
            debut = 0
            for index in range(nombre):
                fin = debut + taille + (index < reste)
                sous_groupes.append(groupe[debut:fin])
                debut = fin
            for sous_groupe in sous_groupes:
                chercher(sous_groupe, tests)
            publier("recherche par groupes non constructibles")
            return

        milieu = len(groupe) // 2
        gauche, droite = groupe[:milieu], groupe[milieu:]
        rouges_gauche = sonder(gauche, tests)
        rouges_droite = sonder(droite, tests)
        gauche_connus = rouges_gauche or set()
        droite_connus = rouges_droite or set()
        # Rouge dans le parent mais absent des deux sous-arbres constructibles :
        # interaction, qui reste non attribuée.
        if rouges_gauche is not None and rouges_droite is not None:
            inexpliques.update(tests - gauche_connus - droite_connus)
        # Un sous-arbre non constructible est subdivisé avec les mêmes tests;
        # les autres ne poursuivent que les rouges observés.
        chercher(gauche, tests if rouges_gauche is None else gauche_connus)
        chercher(droite, tests if rouges_droite is None else droite_connus)
        publier("recherche par groupes")

    if restants:
        chercher(numeros, restants)

    expliquees = set().union(*coupables.values()) if coupables else set()
    inexpliques.update(restants - expliquees)
    if coupables and not inexpliques:
        innocentes = [n for n in numeros if n not in coupables and n not in dependantes]
        residu = sonder(innocentes, restants) if innocentes else set()
        if residu is None:
            inexpliques.update(restants)
        else:
            inexpliques.update(residu)

    # Une PR non constructible n'a pas reçu de verdict, même si les autres
    # tests rouges ont une cause connue. Le consommateur n'accorde des verts
    # qu'au rapport `attribue`; garder ce rapport non attribué évite de blanchir
    # les dépendantes sans rejeu valide.
    verdict = "non-attribue" if inexpliques or dependantes else "attribue"
    rapport = {
        "schema": SCHEMA_ATTRIBUTION,
        "status": "complete",
        "verdict": verdict,
        "run_id": run_id,
        "lot": lot,
        "prs": numeros,
        "verifications": sorted(verifs),
        "mesures": mesures,
        "coupables": {str(n): sorted(t) for n, t in sorted(coupables.items())},
        "instables": sorted(verifs - tout),
        "rouges_sur_main": sorted(sur_main),
        "inexpliques": sorted(inexpliques),
        "dependantes": sorted(dependantes),
    }
    if checkpoint is not None:
        checkpoint({**rapport, "etape": "termine"})
    return rapport


def _rapport_attribution(
    verdict: str,
    numeros: list[int],
    verifs: set[str],
    mesures: list[dict],
    coupables: dict[int, set[str]],
    inexpliques: set[str],
    dependantes: set[int],
    lot: dict | None,
    run_id: str | None,
    checkpoint: Callable[[dict], None] | None,
) -> dict:
    rapport = {
        "schema": SCHEMA_ATTRIBUTION,
        "status": "complete",
        "verdict": verdict,
        "run_id": run_id,
        "lot": lot,
        "prs": numeros,
        "verifications": sorted(verifs),
        "mesures": mesures,
        "coupables": {str(n): sorted(t) for n, t in sorted(coupables.items())},
        "instables": [],
        "rouges_sur_main": [],
        "inexpliques": sorted(inexpliques),
        "dependantes": sorted(dependantes),
    }
    if checkpoint is not None:
        checkpoint({**rapport, "etape": "termine"})
    return rapport


def ecrire_json_atomique(chemin: Path, contenu: dict) -> None:
    """Remplace un JSON complet sans exposer de fichier tronqué."""
    chemin.parent.mkdir(parents=True, exist_ok=True)
    fd, temporaire = tempfile.mkstemp(prefix=f"{chemin.stem}-", suffix=".tmp",
                                      dir=str(chemin.parent))
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as flux:
            json.dump(contenu, flux, ensure_ascii=False, indent=1)
            flux.write("\n")
            flux.flush()
            os.fsync(flux.fileno())
        os.replace(temporaire, chemin)
    except BaseException:
        Path(temporaire).unlink(missing_ok=True)
        raise


def lire_echecs(dossier: Path, jambes: int) -> set[str]:
    """Reunit les echecs des jambes. Toutes doivent avoir rendu leur etat.

    Une jambe morte (delai, machine perdue) ne publie rien : juger le lot sur
    les autres declarerait vertes des PRs que personne n'a testees.
    """
    verifs: set[str] = set()
    vues: set[int] = set()
    for fichier in sorted(dossier.rglob("*.json")):
        jambe = json.loads(fichier.read_text(encoding="utf-8"))
        if jambe["etat"] != "success" and not jambe["rouges"]:
            raise Illisible(f"jambe {jambe['jambe']} {jambe['etat']} sans verification nommee")
        vues.add(jambe["jambe"])
        verifs |= set(jambe["rouges"])
    if len(vues) != jambes:
        raise Illisible(f"{len(vues)} jambe(s) sur {jambes} ont rendu leur etat")
    if not verifs:
        raise Illisible("aucune verification rouge dans les jambes")
    if len(verifs) > PLAFOND_TESTS_ROUGES:
        raise Illisible(f"{len(verifs)} verifications rouges : environnement casse")
    return verifs


def cmd_echecs(args: argparse.Namespace) -> int:
    """Derniere etape d'une jambe de lot : son etat, et ce qui a echoue."""
    rouges = lire_lastfailed(Path(".pytest_cache"))
    etapes = json.loads(os.environ.get("ETAPES", "{}"))
    for nom in CONTROLES:
        if (etapes.get(nom) or {}).get("outcome") == "failure":
            rouges.add(PREFIXE_CONTROLE + nom)
    sortie = Path(args.sortie)
    sortie.parent.mkdir(parents=True, exist_ok=True)
    sortie.write_text(
        json.dumps({"jambe": args.jambe, "etat": args.etat, "rouges": sorted(rouges)},
                   ensure_ascii=False, indent=1),
        encoding="utf-8",
    )
    print(f"jambe {args.jambe} : {len(rouges)} verification(s) rouge(s)")
    return 0


def cmd_attribuer(args: argparse.Namespace) -> int:
    depot = Path.cwd()
    sortie = Path(args.sortie)
    rapport: dict = {
        "schema": SCHEMA_ATTRIBUTION, "status": "partial",
        "verdict": "non-attribue", "etape": "initialisation",
        "coupables": {}, "inexpliques": [], "mesures": [],
    }

    def publier(nouveau: dict) -> None:
        nonlocal rapport
        rapport = nouveau
        ecrire_json_atomique(sortie, rapport)
        resume = os.environ.get("GITHUB_STEP_SUMMARY")
        if resume:
            etape = str(rapport.get("etape", "mesure")).replace("\\n", " ")
            mesures = rapport.get("mesures", [])
            derniere = mesures[-1] if mesures else None
            coupables = rapport.get("coupables", {})
            # Le CHEMIN du checkpoint fait partie du resume : sans lui, un
            # lecteur du job sait COMBIEN de verdicts sont acquis, mais pas
            # ou les lire (#34944, item 2 de la tranche du 28/12).
            ligne = (f"- {etape} : {len(mesures)} mesure(s) conservee(s); "
                     f"checkpoint={sortie}; "
                     f"statut={rapport.get('status')}; verdict={rapport.get('verdict')}; "
                     f"candidats={coupables}")
            if derniere:
                ligne += (f"; PRs={derniere['prs']}; verifications="
                          f"{len(derniere['verifications'])}; rouges={len(derniere['rouges'])}; "
                          f"constructible={derniere['constructible']}")
            with Path(resume).open("a", encoding="utf-8") as flux:
                flux.write(ligne + "\n")

    checkpoint_existant = args.reprendre and sortie.exists()
    checkpoint_compatible = False
    if not checkpoint_existant:
        publier(rapport)
    try:
        exiger_git(depot)
        lot = lire_lot(depot)
        verifs = lire_echecs(Path(args.echecs), args.jambes)
        mortes = [s for s in args.autre_suite if not s.endswith("=success")]
        if mortes:
            raise Illisible(f"suite hors jambes en echec : {', '.join(mortes)}")

        numeros = [p["pr"] for p in lot["prs"]]
        run_id = os.environ.get("GITHUB_RUN_ID")
        identite = {"base": lot["base"], "tetes": lot["prs"]}
        mesures_initiales: list[dict] = []
        if checkpoint_existant:
            precedent = json.loads(sortie.read_text(encoding="utf-8"))
            if not isinstance(precedent, dict):
                raise Illisible("checkpoint incompatible : objet JSON attendu")
            rapport = precedent
            if (precedent.get("schema") != SCHEMA_ATTRIBUTION
                    or precedent.get("lot") != identite
                    or precedent.get("prs") != numeros
                    or precedent.get("verifications") != sorted(verifs)
                    or not isinstance(precedent.get("mesures"), list)):
                raise Illisible("checkpoint incompatible avec les tetes ou verifications du lot")
            mesures_initiales = precedent["mesures"]
            checkpoint_compatible = True

        def jouer(numeros_probe: list[int], a_rejouer: set[str]) -> set[str] | None:
            commit = composer(depot, lot, numeros_probe)
            if commit is None:
                return None
            git(depot, "checkout", "--quiet", "--force", "--detach", commit)
            print(f"::group::main + {numeros_probe or 'rien'}", flush=True)
            rouges = rejouer(depot, a_rejouer)
            print(f"::endgroup::\nmain + {numeros_probe or 'rien'} : {len(rouges)} rouge(s)", flush=True)
            return rouges

        rapport = attribuer(
            numeros, verifs, jouer, checkpoint=publier,
            mesures_initiales=mesures_initiales, lot=identite, run_id=run_id,
        )
    except (Illisible, RuntimeError, subprocess.TimeoutExpired, ValueError, OSError) as exc:
        rapport = {
            **rapport, "schema": SCHEMA_ATTRIBUTION, "status": "incomplete",
            "verdict": "non-attribue", "motif": str(exc)[:300],
            "etape": "interrompu",
        }
        if checkpoint_existant and not checkpoint_compatible:
            # Un fichier illisible ou hors lot n'est pas remplace par un rapport
            # vide : garder la preuve d'origine pour inspection manuelle.
            rapport["checkpoint_preserved"] = True
            rapport["checkpoint_path"] = str(sortie)
            print(f"checkpoint existant conserve : {sortie}", file=sys.stderr, flush=True)
            resume = os.environ.get("GITHUB_STEP_SUMMARY")
            if resume:
                with Path(resume).open("a", encoding="utf-8") as flux:
                    flux.write(f"- Reprise interrompue; checkpoint conserve: `{sortie}`\n")
        else:
            publier(rapport)
    texte = json.dumps(rapport, ensure_ascii=False, indent=1)
    print(texte)
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = parser.add_subparsers(dest="commande", required=True)
    p = sub.add_parser("echecs", help="ecrire les verifications rouges d'une jambe")
    p.add_argument("--jambe", type=int, required=True)
    p.add_argument("--etat", required=True, help="job.status de la jambe")
    p.add_argument("--sortie", required=True)
    p.set_defaults(func=cmd_echecs)
    p = sub.add_parser("attribuer", help="nommer la PR responsable d'un lot rouge")
    p.add_argument("--echecs", required=True)
    p.add_argument("--jambes", type=int, required=True, help="nombre de jambes de la suite")
    p.add_argument("--autre-suite", action="append", default=[], metavar="NOM=RESULTAT",
                   help="suite sans detail par test : rouge, elle rend le lot illisible")
    p.add_argument("--sortie", required=True)
    p.add_argument("--reprendre", action="store_true",
                   help="reprendre les mesures d'un checkpoint compatible")
    p.set_defaults(func=cmd_attribuer)
    args = parser.parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    raise SystemExit(main())
