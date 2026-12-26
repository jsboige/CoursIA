#!/usr/bin/env python3
"""Base du squash et orphelin A VENIR (#28122) -- module frere de check_twin_parity.

`check_twin_parity.py` est epingle (plafond de lignes) : la decision de no-op
d'`--update` vit ici, dans un module frere, comme la scission T7 de #26364 l'a
fait pour les modes d'ecriture (cf `twin_parity_attest.py`). L'organe est
injecte en parametre (`organ`) : ce module ne l'importe pas, donc aucun cycle.

Deux notions distinctes, souvent confondues :

- **orphelin DEJA constate** (#11919) : le blob enregistre n'est plus joignable
  depuis HEAD -- le squash a re-hashe, l'ancien blob a disparu du depot. Le
  rebaseline doit le corriger ;
- **orphelin A VENIR** (#28122) : le blob enregistre est encore joignable
  depuis HEAD (c'est un commit de la BRANCHE qui le porte) mais il n'est pas
  dans `main`, la destination du squash. Apres la fusion, l'arbre portera le
  blob courant : l'attestation decrirait un blob que `main` n'a jamais eu.

Le no-op d'`--update` compare les `content_*_sha` (metadata-immunes) : un
tampon de metadata seul ne justifie pas de re-attester (design-gate #9399
critere 2, cas Sudoku-08/14 BDD). Mais cette comparaison voit les DEUX cas
ci-dessus de la meme facon -- la discrimination se fait sur les git blob SHA,
et c'est elle qui doit interroger la BASE du squash, pas la tete de la branche.

Les cotes DECLARES d'une entree du registre (`cotes_declarees`, #27098) y
vivent aussi : la regle vaut pour l'organe, l'attestation et le recensement.
"""
from __future__ import annotations

from pathlib import Path

from jumeaux.twin_pairs_layout import (
    PairPaths,
    audit_dirs_for as _audit_dirs_for,
    descriptor_map as _descriptor_map,
    discover_fiches as _discover_fiches,
    invalidate_descriptor_cache as _invalidate_descriptor_cache,
    resolve_pair_paths as _resolve_pair_paths,
)


def cotes_declarees(pair: dict) -> tuple:
    """Les cotes DECLARES d'une entree du registre : ``(python, csharp, rust)``.

    Une entree declare toujours `python` et AU MOINS UN second cote :
    `csharp` (paire binaire Python / C#), `rust` (paire Python / Rust,
    #27098), ou les deux (triplet, `rust` restant le troisieme cote
    facultatif). Un cote non declare vaut `None` : les organes ne l'evaluent
    pas -- empreintes, drift, `no_baseline` et numerotation portent sur les
    seuls cotes declares.

    Une entree sans second cote n'est pas une paire de jumeaux : `ValueError`,
    jamais un verdict silencieux (fail-closed). Meme regle pour un `python`
    absent, qui levait avant un `KeyError` sans explication.
    """
    py = pair.get("python")
    cs = pair.get("csharp") or None
    ru = pair.get("rust") or None
    nom = repr(pair.get("name", "?"))
    if not py:
        raise ValueError(f"entree {nom} sans cote python declare")
    if cs is None and ru is None:
        raise ValueError(
            f"entree {nom} sans second cote : declarer `csharp:` ou `rust:` "
            "(un carnet seul n'est pas une paire de jumeaux)")
    return py, cs, ru


def erreurs_cotes(pair: dict) -> list:
    """Messages de schema d'une entree dont les cotes declares sont invalides.

    Rend `[]` quand `cotes_declarees(pair)` accepte l'entree, `[message]`
    sinon. Le CLI de l'organe l'appelle AVANT `check_pair` : une entree sans
    second cote est dite en « SCHEMA ERROR » (rc 2), pas par une exception.
    Un message pour les deux voies : celle-ci et le `ValueError`.
    """
    try:
        cotes_declarees(pair)
    except ValueError as exc:
        return [str(exc)]
    return []


#: Les trois valeurs de `implementation_independence:` (#34219), et aucune autre.
INDEPENDANCES = ("same-engine", "distinct-engines", "independent-rewrite")
_CHAMPS_MOTEURS = ("engines", "implementation_independence")


def erreurs_moteurs(pair: dict) -> list:
    """Messages de schema de `engines:` / `implementation_independence:` (#34219).

    Une entree ancienne peut n'en porter aucun. Des qu'un des deux est present,
    les deux doivent etre valides : `engines:` nomme, pour CHAQUE cote declare,
    le moteur (`engine`) et le point d'entree (`entry`), et la valeur declaree
    est controlee contre ces noms. `independent-rewrite` ne les contraint pas.
    """
    moteurs = pair.get("engines")
    valeur = pair.get("implementation_independence")
    if moteurs is None and valeur is None:
        return []
    nom = pair.get("name", "?")
    errs = []
    if valeur not in INDEPENDANCES:
        errs.append(f"{nom}: implementation_independence={valeur!r} hors enum "
                    f"{list(INDEPENDANCES)}")
    if not isinstance(moteurs, dict):
        return errs + [f"{nom}: engines doit associer a chaque cote declare "
                       "un `engine` et un `entry`"]

    declares = [cote for cote in ("python", "csharp", "rust") if pair.get(cote)]
    errs += [f"{nom}: engines.{cote} nomme un cote que l'entree ne declare pas"
             for cote in sorted(set(moteurs) - set(declares), key=str)]
    noms = []
    for cote in declares:
        fiche = moteurs.get(cote)
        textes = [fiche.get(cle) if isinstance(fiche, dict) else None
                  for cle in ("engine", "entry")]
        if all(isinstance(t, str) and t.strip() for t in textes):
            noms.append(textes[0].strip().casefold())
        else:
            errs.append(f"{nom}: engines.{cote} requiert `engine` et `entry` "
                        "non vides")

    if len(noms) == len(declares):
        if valeur == "same-engine" and len(set(noms)) > 1:
            errs.append(f"{nom}: same-engine, mais les moteurs declares "
                        f"different ({', '.join(noms)})")
        elif valeur == "distinct-engines" and len(set(noms)) == 1:
            errs.append(f"{nom}: distinct-engines, mais tous les cotes "
                        f"declarent le meme moteur ({noms[0]})")
    return errs


def erreurs_entree_nouvelle(pair: dict) -> list:
    """Une entree AJOUTEE au registre porte les deux champs (#34219).

    Leur validite est l'affaire de `erreurs_moteurs` ; ici seule leur presence.
    """
    manquants = [f"`{cle}:`" for cle in _CHAMPS_MOTEURS if pair.get(cle) is None]
    if not manquants:
        return []
    return [f"{pair.get('name', '?')}: entree nouvelle sans "
            f"{' ni '.join(manquants)} (cf _schema.yaml, #34219)"]


def est_documentation_registre(nom: str) -> bool:
    """Une entree `_`-prefixee du registre est de la DOCUMENTATION.

    Regle du lecteur canonique (`check_twin_parity.load_registry`) : dans
    `twin_pairs.d/`, chaque `*.yaml` ne commencant pas par `_` est le
    descripteur d'UNE paire ; les `_`-prefixes (`_schema.yaml`) sont ignores.

    La regle vit ici parce que `check_twin_parity.py` est epingle (plafond de
    lignes) : les modules freres partagent la decision sans la dupliquer.
    """
    return nom.startswith("_")


def resolve_pair_paths(
    registry_dir: Path,
    slug: str,
    family: str | None,
    notebooks=None,
    myia_root=None,
) -> PairPaths:
    """Resout la paire et ses emplacements d'audits pendant la migration.

    Le detail des chemins est centralise dans ``twin_pairs_layout`` afin que
    l'organe de parite et ses lecteurs partagent le meme contrat. La regle de
    placement (#31742) a deux etages : `family` s'il designe un repertoire
    reel, sinon le repertoire parent du carnet -- d'ou les `notebooks` et le
    `myia_root` en parametres optionnels.
    """
    return _resolve_pair_paths(registry_dir, slug, family, notebooks, myia_root)


def discover_fiches(registry_dir: Path):
    """Decouverte recursive des fiches du registre, plate ou miroir (#31742)."""
    return _discover_fiches(registry_dir)


def audit_dirs_for(registry_dir: Path, slug: str):
    """Emplacements d'audits d'une paire (adjacent au descripteur + plat)."""
    return _audit_dirs_for(registry_dir, slug)


def descriptor_map(registry_dir: Path):
    """Table ``{slug: descripteur}`` memorisee par registre."""
    return _descriptor_map(registry_dir)


def invalidate_descriptor_cache(registry_dir: Path | None = None) -> None:
    """Vide la table memorisee (la migration deplace les descripteurs)."""
    return _invalidate_descriptor_cache(registry_dir)


def squash_base_ref(organ, repo_root) -> str:
    """Base du squash : `origin/main` si elle se resout, sinon `HEAD`.

    Repli sur `HEAD` quand `origin/main` n'est pas resolvable (depot de test,
    clone sans remote) : le comportement d'avant est conserve.
    """
    r = organ._run_git(
        ["git", "rev-parse", "--verify", "--quiet", "origin/main^{commit}"],
        cwd=str(repo_root),
    )
    return "origin/main" if r.returncode == 0 else "HEAD"


def orphan_a_venir(organ, repo_root, latest: dict, cur_py, cur_cs,
                   cur_ru=None, chemins=None) -> bool:
    """Vrai ssi l'attestation decrit un blob que la base du squash ne porte pas.

    `latest` est la derniere attestation de la paire (`_latest_audit`), et
    `cur_py` / `cur_cs` les git blob SHA courants. Un blob enregistre qui
    differe du blob courant ET qui n'est pas joignable depuis la base sera
    ecrase par le squash : l'attestation doit etre rafraichie.

    `cur_cs` comme `cur_ru` peuvent valoir `None` (cote facultatif non
    declare, #27098) : la cle correspondante n'est alors jamais interrogee.

    `chemins` (`{"python": ..., "csharp": ..., "rust": ...}`) restreint la
    sonde de joignabilite au chemin du carnet (#32699) : la question porte
    sur UN chemin, et le parcours de tout l'historique coutait 144 s la ou le
    chemin coutait 5 s. Sans `chemins`, la sonde porte sur tout l'historique
    -- le resultat ne change pas, seul le cout change.

    Le no-op metadata-only reste preserve quand le blob enregistre est DEJA sur
    la base (Sudoku-08/14 BDD) : c'est le meme contenu, et `main` porte deja
    ce blob -- il n'y a rien a re-attester.
    """
    base = squash_base_ref(organ, repo_root)
    cotes = [("python_sha", cur_py), ("csharp_sha", cur_cs)]
    if cur_ru is not None:
        cotes.append(("rust_sha", cur_ru))
    for cle, courant in cotes:
        rec = latest.get(cle)
        if rec is None or rec == courant:
            continue
        chemin = (chemins or {}).get(cle.replace("_sha", ""))
        if not organ._blob_ancestor_in(repo_root, rec, base, rel_path=chemin):
            return True
    return False
