"""Tapis -- la pose : ecrire une decision, dans le Project des decisions ou en marqueur [TAMPON].

Le tapis a deux moities. ``tapis_simple`` **lit** et ordonne : issues
ouvertes, historique des PR fusionnees, decisions retenues, tete de file.
Ce module-ci **pose** : il ecrit une decision dans le Project des decisions
(``planifier`` sans ``--tampon``, ``creer-projet``) ou en marqueur public
``[TAMPON]``, que seuls les trois sieges de coordination peuvent poser
(``planifier --tampon``, ``migrer`` ; la grammaire du marqueur vit dans
``tapis_tampon.py``). ``migrer`` fait passer une date du Project dans le
marqueur, et ``--vider-projet`` efface ensuite la date : le Project cesse
d'etre un etat.

La frontiere suit la responsabilite : l'ecriture touche un etat partage et rend
son propre code de sortie, la lecture ne touche rien. Le lecteur appelle donc
l'ecrivain, et ``tapis_simple.py`` reste sous le plafond de 800 lignes du
cliquet de taille des scripts de coordination (#26364).

**Le module lecteur est recu en parametre (``base``), jamais importe ici.**
``tapis_simple`` porte plusieurs identites selon qui l'importe : ``__main__``
quand le fichier s'execute, ``tapis_simple`` ou ``coordination.tapis_simple``
dans les tests. Un import en tete fabriquerait une seconde copie du module, et
un remplacement pose sur ``tapis_simple._graphql`` ou ``tapis_simple.lire_decisions_gh``
ne vaudrait plus pour l'appel. Chaque fonction publique prend donc ``base`` en
premier parametre, et ``tapis_simple.main`` passe ``sys.modules[__name__]`` --
l'identite que l'appelant tient deja.

Usage (la ligne de commande reste ``tapis_simple.py``, qui delegue ici) ::

    python scripts/coordination/tapis_simple.py planifier <N>... --dans 14
    python scripts/coordination/tapis_simple.py planifier <N> --tampon --lane <siege> \
        --dans 14 --motif "<phrase>" [--poser]
    python scripts/coordination/tapis_simple.py creer-projet
    python scripts/coordination/tapis_simple.py migrer --lane <siege> [N ...] [--poser \
        --vider-projet]                                        # Project -> [TAMPON]
"""
from __future__ import annotations

import argparse
import subprocess
import sys
from types import ModuleType

try:
    import tapis_tampon
except ImportError:  # importe en paquet : coordination.tapis_pose
    from coordination import tapis_tampon

#: Le module lecteur, tel que l'appelant le tient (voir la docstring du module).
Base = ModuleType

# --- le Project des decisions : les mutations --------------------------------
#
# L'ecriture d'un champ passe par ``updateProjectV2ItemFieldValue`` ; l'effacement
# par ``clearProjectV2ItemFieldValue``. Les identifiants (Project, item, champ)
# se lisent avant, par ``_projet_et_champs`` et la requete d'item.

_M_CLEAR = """mutation($p:ID!,$i:ID!,$f:ID!){ clearProjectV2ItemFieldValue(
 input:{projectId:$p,itemId:$i,fieldId:$f}){ projectV2Item{ id } } }"""
_M_DATE = """mutation($p:ID!,$i:ID!,$f:ID!,$v:Date!){ updateProjectV2ItemFieldValue(
 input:{projectId:$p,itemId:$i,fieldId:$f,value:{date:$v}}){ projectV2Item{ id } } }"""
_M_NOMBRE = """mutation($p:ID!,$i:ID!,$f:ID!,$v:Float!){ updateProjectV2ItemFieldValue(
 input:{projectId:$p,itemId:$i,fieldId:$f,value:{number:$v}}){ projectV2Item{ id } } }"""


def _projet_et_champs(base: Base, proprio: str, numero: int) -> tuple[str, dict]:
    """L'identifiant du Project et, par nom, l'identifiant de ses champs.

    Refuse AVANT toute mutation si l'un des trois champs du tapis manque : une
    ecriture partielle vaut moins qu'un refus dit.
    """
    meta = base._graphql("""query($o:String!,$n:Int!){ user(login:$o){ projectV2(number:$n){ id
      fields(first:50){ nodes{ ... on ProjectV2Field{ id name } } } } } }""",
                         {"o": proprio, "n": numero})
    projet = (meta.get("user") or {}).get("projectV2") or {}
    champs = {f.get("name"): f.get("id")
              for f in (projet.get("fields") or {}).get("nodes") or [] if f}
    manquants = [c for c in (base.CHAMP_PROCHAIN, base.CHAMP_CADENCE, base.CHAMP_RESTANTS)
                 if c not in champs]
    if manquants:
        raise ValueError(f"champs absents du Project : {manquants}")
    return projet["id"], champs


def planifier_gh(base: Base, proprio: str, numero: int, issues: list[int], prochain: str | None,
                 effacer_prochain: bool, cadence: int | None, restants: int | None) -> None:
    """Pose les champs de decision du Project pour chaque issue (voie historique)."""
    pid, champs = _projet_et_champs(base, proprio, numero)
    depot_proprio, depot_nom = base.DEPOT.split("/")
    for num in issues:
        iid = base._graphql("""query($o:String!,$r:String!,$n:Int!){ repository(owner:$o,name:$r){
          issue(number:$n){ id } } }""", {"o": depot_proprio, "r": depot_nom, "n": num})
        contenu = iid["repository"]["issue"]["id"]
        item = base._graphql("""mutation($p:ID!,$c:ID!){ addProjectV2ItemById(
          input:{projectId:$p, contentId:$c}){ item{ id } } }""",
                             {"p": pid, "c": contenu})["addProjectV2ItemById"]["item"]["id"]
        champs_item = {"p": pid, "i": item}
        if effacer_prochain:
            base._graphql(_M_CLEAR, {**champs_item, "f": champs[base.CHAMP_PROCHAIN]})
        elif prochain:
            base._graphql(_M_DATE, {**champs_item, "f": champs[base.CHAMP_PROCHAIN],
                                    "v": prochain})
        if cadence == 0:
            base._graphql(_M_CLEAR, {**champs_item, "f": champs[base.CHAMP_CADENCE]})
        elif cadence is not None:
            base._graphql(_M_NOMBRE, {**champs_item, "f": champs[base.CHAMP_CADENCE],
                                      "v": int(cadence)})
        if restants is not None:
            base._graphql(_M_NOMBRE, {**champs_item, "f": champs[base.CHAMP_RESTANTS],
                                      "v": int(restants)})


def creer_projet_gh(base: Base, proprio: str, titre: str) -> int:
    """Cree le Project et ses trois champs ; rend son numero."""
    oid = base._graphql("query($o:String!){ user(login:$o){ id } }", {"o": proprio})["user"]["id"]
    p = base._graphql("""mutation($o:ID!,$t:String!){ createProjectV2(input:{ownerId:$o,title:$t}){
      projectV2{ id number } } }""", {"o": oid, "t": titre})["createProjectV2"]["projectV2"]
    for nom, genre in ((base.CHAMP_PROCHAIN, "DATE"), (base.CHAMP_CADENCE, "NUMBER"),
                       (base.CHAMP_RESTANTS, "NUMBER")):
        base._graphql("mutation($p:ID!,$n:String!){ createProjectV2Field(input:{projectId:$p,"
                      f"dataType:{genre},name:$n}}){{ projectV2Field{{ ... on ProjectV2Field{{ id }} }} }} }}",
                      {"p": p["id"], "n": nom})
    return int(p["number"])


_Q_ITEM = """query($o:String!,$r:String!,$n:Int!){ repository(owner:$o,name:$r){
  issue(number:$n){ projectItems(first:20){ nodes{ id project{ number } } } } } }"""


def effacer_decision_gh(base: Base, pid: str, champs: dict, numero: int, num: int,
                        decision: dict) -> bool:
    """Efface du Project ``numero`` les champs poses de ``decision`` sur l'issue ``num``.

    Rend Faux si l'issue n'est pas dans ce Project (rien a effacer). N'efface que
    les champs qui portent une valeur : « Grains restants » est une prevision,
    pas une decision du tapis, et reste au Project.
    """
    depot_proprio, depot_nom = base.DEPOT.split("/")
    d = base._graphql(_Q_ITEM, {"o": depot_proprio, "r": depot_nom, "n": num})
    noeuds = (((d.get("repository") or {}).get("issue") or {}).get("projectItems") or {})
    item = next((n["id"] for n in noeuds.get("nodes") or []
                 if n and (n.get("project") or {}).get("number") == numero), None)
    if item is None:
        return False
    for cle, nom in (("prochain", base.CHAMP_PROCHAIN), ("cadence", base.CHAMP_CADENCE)):
        if decision.get(cle):
            # R2 de la revue Hermes (#30601) : l'effacement n'est pas cru, il est
            # exige. La mutation rend l'item qu'elle vise ; une reponse vide dit
            # que rien n'a ete efface et laisse la date au Project -- le marqueur
            # pose en garde une copie, mais le Project ferait foi au tirage suivant.
            reponse = base._graphql(_M_CLEAR, {"p": pid, "i": item, "f": champs[nom]})
            vise = ((reponse or {}).get("clearProjectV2ItemFieldValue") or {}).get(
                "projectV2Item") or {}
            if vise.get("id") != item:
                raise ValueError(f"le champ {nom} n'est pas confirme efface "
                                 f"(reponse de mutation sans l'item {item})")
    return True


# --- planifier : la date demandee, traduite en valeur de champ ---------------

def _date_decision(base: Base, args: argparse.Namespace) -> tuple[str | None, bool]:
    """La date de prochain tirage demandee, et si elle s'EFFACE (``--queue``)."""
    if args.jamais:
        return base.JAMAIS, False
    if args.queue:
        return None, True
    if args.le:
        return args.le, False
    if args.dans is not None:
        return base.plus_jours(base.maintenant_iso(), args.dans)[:10], False
    return None, False


def planifier_tampon(args: argparse.Namespace, base: Base) -> int:
    """``planifier --tampon`` : la decision devient un marqueur public par issue.

    Sechage par defaut : sans ``--poser``, la ligne est imprimee et le reseau
    n'est pas touche. Aucune decision partielle : les lignes de toutes les issues
    sont ecrites (et relues par le parseur) avant que la premiere soit postee.
    """
    if args.restants is not None:
        print("refuse : --restants est un champ du Project, absent du marqueur [TAMPON]",
              file=sys.stderr)
        return 2
    prochain, effacer = _date_decision(base, args)
    motif = base.verifier_decision(prochain, args.cadence, args.consolidation,
                                   base.maintenant_iso())
    if motif:
        print(f"refuse : {motif}", file=sys.stderr)
        return 2
    lignes: dict[int, str] = {}
    for num in args.numeros:
        try:
            lignes[num] = tapis_tampon.forme_tampon(
                args.lane or "", prochain=prochain, cadence=args.cadence,
                attend=args.attend, motif=args.motif, retire=effacer)
        except ValueError as exc:
            print(f"refuse : {exc}", file=sys.stderr)
            return 2
    if not args.poser:
        for num, ligne in lignes.items():
            print(f"#{num} : {ligne}")
        print(f"sechage : {len(lignes)} marqueur(s) a poser ; ajouter --poser pour poster.",
              file=sys.stderr)
        return 0
    for num, ligne in lignes.items():
        try:
            pose = tapis_tampon.poser_tampon(num, ligne)
        except (RuntimeError, subprocess.SubprocessError, OSError, ValueError) as exc:
            print(f"#{num} : tampon NON pose, ou pose et non relu : {exc}", file=sys.stderr)
            return 1
        print(f"#{num} : tampon pose (commentaire {pose['id']}) -- {ligne}")
    print(f"{len(lignes)} tampon(s) pose(s) ; l'index de recherche de GitHub les rend au "
          "tirage suivant, rarement a celui en cours.", file=sys.stderr)
    return 0


def planifier_projet(args: argparse.Namespace, base: Base) -> int:
    """``planifier`` sans ``--tampon`` : la decision va dans le Project (voie historique)."""
    cible = base.projet_cible()
    if cible is None:
        print("aucun Project configure : `creer-projet` d'abord (scope `project`)",
              file=sys.stderr)
        return 1
    prochain, effacer = _date_decision(base, args)
    motif = base.verifier_decision(prochain, args.cadence, args.consolidation,
                                   base.maintenant_iso())
    if motif:
        print(f"refuse : {motif}", file=sys.stderr)
        return 2
    try:
        planifier_gh(base, cible[0], cible[1], args.numeros, prochain, effacer,
                     args.cadence, args.restants)
    except (subprocess.SubprocessError, OSError, ValueError, KeyError) as exc:
        print(f"ecriture impossible : {exc}", file=sys.stderr)
        return 1
    print(f"{len(args.numeros)} decision(s) posee(s) dans {cible[0]}/{cible[1]}.")
    return 0


def creer_projet(args: argparse.Namespace, base: Base) -> int:
    """``creer-projet`` : cree le Project, ses champs, et retient son numero."""
    try:
        num = creer_projet_gh(base, args.owner, args.titre)
    except (subprocess.SubprocessError, OSError, ValueError, KeyError) as exc:
        print(f"creation impossible (scope `project` requis) : {exc}", file=sys.stderr)
        return 1
    base.store_dir().mkdir(parents=True, exist_ok=True)
    (base.store_dir() / "projet.txt").write_text(f"{args.owner}/{num}\n", encoding="utf-8")
    print(f"Project {args.owner}/{num} cree avec ses trois champs.")
    return 0


def migrer(args: argparse.Namespace, base: Base) -> int:
    """``migrer`` : chaque decision du Project devient un marqueur public.

    La lecture vient du Project, l'ecriture passe par ``forme_tampon`` puis
    ``poser_tampon`` : memes gardes que ``planifier --tampon``. Une issue dont le
    fil porte deja un tampon est passee -- le marqueur fait foi sur le Project,
    et un tampon migre laisserait la date ancienne l'emporter sur la decision
    d'un siege. Aucune decision partielle : toutes les lignes sont ecrites (et
    relues par le parseur) avant que la premiere soit postee.
    """
    if args.vider_projet and not args.poser:
        print("refuse : --vider-projet s'emploie avec --poser", file=sys.stderr)
        return 2
    try:
        tapis_tampon.siege(args.lane)
    except ValueError as exc:
        print(f"refuse : {exc}", file=sys.stderr)
        return 2
    cible = base.projet_cible()
    if args.projet:
        proprio, _, num = args.projet.partition("/")
        try:
            cible = (proprio, int(num)) if proprio else None
        except ValueError:
            cible = None
        if cible is None:
            print(f"refuse : --projet illisible ({args.projet}) : attendu <proprietaire/numero>",
                  file=sys.stderr)
            return 2
    if cible is None:
        print("aucun Project configure : --projet <proprietaire/numero> (ou `creer-projet` "
              "la premiere fois)", file=sys.stderr)
        return 1
    decisions_projet = base.lire_decisions_gh(*cible)
    if decisions_projet is None:
        print(f"Project {cible[0]}/{cible[1]} illisible (portee `read:project` requise) : "
              "rien n'est migre", file=sys.stderr)
        return 1
    try:
        issues = base.lister_issues()
    except (subprocess.SubprocessError, OSError, ValueError) as exc:
        print(f"liste des issues ouvertes impossible : {exc}", file=sys.stderr)
        return 1
    ouverts = {it["number"] for it in issues}
    demandes = set(args.numeros)
    visees = {n for n in decisions_projet if not demandes or n in demandes}
    candidats = {n: d for n, d in decisions_projet.items()
                 if n in visees and n in ouverts and (d.get("prochain") or d.get("cadence"))}
    fermees = sum(1 for n in visees if n not in ouverts)
    porteurs: set[int] = set()
    if candidats:
        # Un tampon deja en fil -- lu, ecarte ou retire -- fait foi sur le Project.
        tampons, journal = tapis_tampon.decisions_gh(issues, base.store_dir() / "tampons.json")
        porteurs = set(tampons) | {j["numero"] for j in journal if j["numero"]}
    aujourdhui = base.maintenant_iso()
    lignes: dict[int, str] = {}
    passes: list[int] = []
    refus: dict[int, str] = {}
    for num in sorted(candidats):
        if num in porteurs:
            passes.append(num)
            continue
        d = candidats[num]
        motif = base.verifier_decision(d.get("prochain"), d.get("cadence"), args.consolidation,
                                       aujourdhui)
        if not motif:
            try:
                lignes[num] = tapis_tampon.forme_tampon(
                    args.lane, prochain=d.get("prochain"), cadence=d.get("cadence"),
                    motif=args.motif or tapis_tampon.MOTIF_MIGRATION)
            except ValueError as exc:
                motif = str(exc)
        if motif:
            refus[num] = motif
    for num in sorted(demandes - set(decisions_projet)):
        print(f"#{num} : aucune decision dans le Project -- rien a migrer")
    if refus:
        for num, motif in sorted(refus.items()):
            print(f"#{num} : refuse -- {motif}", file=sys.stderr)
        print(f"refuse : {len(refus)} decision(s) non migree(s) (motifs ci-dessus) ; rien "
              "n'est poste -- "
              + ("une date a moins de 7 j exige --consolidation, sinon limiter aux numeros"
                 if any("moins de" in m for m in refus.values()) else
                 "corriger la cause ci-dessus"), file=sys.stderr)
        return 2
    for num in passes:
        print(f"#{num} : le fil porte deja un tampon -- passe")
    if not lignes:
        print(f"rien a migrer : {len(passes)} issue(s) portent deja un tampon, "
              f"{fermees} fermee(s).", file=sys.stderr)
        return 0
    if not args.poser:
        for num, ligne in lignes.items():
            print(f"#{num} : {ligne}")
        print(f"sechage : {len(lignes)} marqueur(s) a poser, {len(passes)} deja tamponnee(s), "
              f"{fermees} fermee(s) ; ajouter --poser pour poster"
              + (", --vider-projet pour retirer ensuite les dates du Project"
                 if args.vider_projet else "."), file=sys.stderr)
        return 0
    pid_champs: tuple[str, dict] | None = None
    if args.vider_projet:
        try:
            pid_champs = _projet_et_champs(base, *cible)
        except (subprocess.SubprocessError, OSError, ValueError, KeyError) as exc:
            print(f"Project {cible[0]}/{cible[1]} : champs illisibles ({exc}) ; les marqueurs "
                  "seront poses et le Project restera porte de ses dates", file=sys.stderr)
    poses = non_vides = 0
    for num, ligne in lignes.items():
        try:
            pose = tapis_tampon.poser_tampon(num, ligne)
        except (RuntimeError, subprocess.SubprocessError, OSError, ValueError) as exc:
            print(f"#{num} : tampon NON pose, ou pose et non relu : {exc}", file=sys.stderr)
            print(f"{poses} tampon(s) pose(s) avant l'arret ; la commande se relance : une "
                  "issue deja tamponnee est passee.", file=sys.stderr)
            return 1
        poses += 1
        print(f"#{num} : tampon pose (commentaire {pose['id']}) -- {ligne}")
        if args.vider_projet and pid_champs is not None:
            # Le Project ne se vide qu'apres le marqueur pose ET relu : la date a
            # alors une copie publique, relue mot pour mot.
            try:
                vide = effacer_decision_gh(base, pid_champs[0], pid_champs[1], cible[1], num,
                                           candidats[num])
            except (subprocess.SubprocessError, OSError, ValueError, KeyError) as exc:
                non_vides += 1
                print(f"#{num} : Project NON vide (portee `project` requise) : {exc}",
                      file=sys.stderr)
            else:
                print(f"#{num} : Project vide (Prochain tirage, Cadence)" if vide else
                      f"#{num} : absente du Project, rien a vider")
    if args.vider_projet and pid_champs is None:
        non_vides += poses
    print(f"{poses} tampon(s) pose(s), {len(passes)} passe(s), {fermees} fermee(s)"
          + (f", {non_vides} au Project NON vide(s)" if non_vides else "")
          + (" ; une issue passee garde sa date au Project (le tampon du fil fait foi)"
             if args.vider_projet and passes else "")
          + " ; l'index de recherche de GitHub les rend au tirage suivant, rarement a celui "
          "en cours.", file=sys.stderr)
    return 1 if non_vides else 0


def ajouter_sous_commandes(sous, base: Base) -> None:
    """Enregistre les sous-commandes qui ecrivent, hors ``planifier`` (reste au lecteur)."""
    cp = sous.add_parser("creer-projet", help="creer le Project des decisions et ses champs")
    cp.add_argument("--owner", default=base.DEPOT.split("/")[0])
    cp.add_argument("--titre", default="CoursIA -- Tapis")
    mi = sous.add_parser("migrer",
                         help="les decisions du Project deviennent des marqueurs [TAMPON]")
    mi.add_argument("numeros", nargs="*", type=int, help="limiter la migration a ces issues")
    mi.add_argument("--lane", help="la lane du siege qui pose les marqueurs")
    mi.add_argument("--projet", help="proprietaire/numero du Project (sinon celui configure)")
    mi.add_argument("--motif", help="la raison du decalage (sinon : date migree du Project)")
    mi.add_argument("--consolidation", action="store_true",
                    help="autorise moins de 7 j (issues de consolidation seulement)")
    mi.add_argument("--poser", action="store_true",
                    help="poster ; sans lui, les lignes sont imprimees")
    mi.add_argument("--vider-projet", action="store_true",
                    help="avec --poser : effacer ensuite la date (et la cadence) du Project, "
                         "une fois le marqueur pose et relu -- seulement quand le tirage de "
                         "main lit les tampons, sinon la retenue disparait")
