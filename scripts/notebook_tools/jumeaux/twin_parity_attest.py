#!/usr/bin/env python3
"""Modes d'ecriture/attestation de check_twin_parity -- tranche T7 de #26364.

Corps des modes --update / --migrate-audits / --verify-recorded-sha,
extraits verbatim de `_main`. L'organe est injecte en parametre
(`organ`) : ce module ne l'importe pas, donc aucun cycle.
"""

from __future__ import annotations

import json
import sys


def _refusal_block(name: str, label: str, rel_path, repo_root, kind: str) -> str:
    """Bloc de refus du piege du cwd (#27724).

    `kind` = "absent" (le chemin n'existe pas sous la racine resolue) ou
    "null" (le fichier existe mais git n'a pas de blob a HEAD : non commis).
    Le message nomme la paire, le fichier, la racine resolue -- et donne la
    commande correcte, sinon le worker reessaie la meme commande a l'identique.
    """
    if rel_path is None:
        detail = f"chemin {label} non declare dans le fichier de paire"
        rel_path = "<absent du yaml>"
    elif kind == "absent":
        detail = "absent de la racine resolue"
    else:
        detail = ("present sur disque mais sans blob a HEAD dans la racine "
                  "resolue (non commis ?)")
    lignes = [
        f"[REFUS] paire '{name}' : {label} '{rel_path}' {detail}.",
        f"  Racine resolue : {repo_root}",
        "  L'attestation enregistre les blobs de HEAD de CETTE racine -- "
        "elle attestait les blobs d'un autre arbre (piege du cwd, #27724).",
    ]
    if kind == "absent":
        lignes.append(
            "  Commande correcte : lancer depuis le worktree de la PR, p. ex. :"
        )
        lignes.append(
            f"    git -C <worktree> rev-parse --show-toplevel   "
            f"# doit nommer le worktree, pas cette racine")
        lignes.append(
            "    puis : python scripts/notebook_tools/check_twin_parity.py "
            "--pair '<nom>' --update --by <machine:workspace>")
        lignes.append(
            "  ou conserver le cwd et passer --repo-root <worktree>.")
    else:
        lignes.append(
            "  Commande correcte : committer le carnet d'abord (l'attestation "
            "lit HEAD, pas le disque), puis relancer --update.")
    return "\n".join(lignes)


def _refus_drift(name: str, classification: dict) -> str:
    """Bloc de refus d'une variation dont la parite ne se presume pas.

    Trois classes sont refusees (#22267) :
    - `asymetrique` : au moins un cote a bouge sans que les autres suivent --
      c'est la forme d'une rupture de parite, QUEL QUE SOIT le delta du cote
      qui a bouge : l'empreinte structurelle ne voit ni la valeur d'une sortie
      ni le texte d'une cellule ;
    - `divergent` : tous les cotes ont bouge, mais differemment -- deux
      editions distinctes, la parite ne se presume pas ;
    - `indetermine` : le MOUVEMENT lui-meme est impossible a mesurer (carnet
      illisible a HEAD, ou aucune reference enregistree pour ce cote) --
      l'asymetrie peut se cacher derriere, l'ecriture aussi.

    `non-comparable` n'est PAS refusee : c'est le cas ou le mouvement de
    chaque cote EST mesure (les deux ont bouge) mais la comparaison
    structurelle est impossible (empreinte d'avant illisible). L'asymetrie
    y est ecartee par le mouvement lui-meme ; l'ecriture porte une raison
    qui le dit et un genre d'attestation `indeterminate`.

    L'echappement est explicite et nomme : `--reason "<ce qui a ete relu>"`
    avec `--audit-kind manual` (lecture humaine) ou `--audit-kind
    indeterminate` (comparaison impossible).
    """
    cls = classification.get("classification", "?")
    cotes = classification.get("sides", [])
    etat = ", ".join(
        f"{s.get('side', '?')}={s.get('status') or '?'}"
        for s in cotes)
    lignes = [
        f"[REFUS] paire '{name}' : variation {cls.upper()} depuis l'audit du "
        f"{classification.get('last_audit_date') or '?'} "
        f"({classification.get('last_audit_by') or '?'}) -- {etat}.",
    ]
    if cls == "asymetrique":
        lignes.append(
            "  Un cote qui bouge sans que les autres suivent est la forme "
            "d'une rupture de parite -- meme quand son delta structurel est "
            "nul : l'empreinte ne voit ni la valeur des sorties ni le texte "
            "des cellules. Relire TOUS les carnets, puis rejouer avec "
            "--reason \"<ce qui a ete relu>\" --audit-kind manual.")
    elif cls == "divergent":
        lignes.append(
            "  Les cotes ont bouge differemment : la parite ne se presume pas "
            "sur deux editions distinctes. Relire TOUS les carnets, puis "
            "rejouer avec --reason \"<ce qui a ete relu>\" "
            "--audit-kind manual.")
    else:  # indetermine
        raisons = []
        for s in cotes:
            if s.get("unreadable"):
                raisons.append(f"{s.get('side', '?')} : {s['unreadable']}")
        detail = " ; ".join(raisons) if raisons else "empreinte d'avant indisponible"
        lignes.append(
            f"  Mouvement non mesure ({detail}) : on ignore si ce cote a bouge "
            "depuis le dernier audit, donc l'asymetrie peut se cacher "
            "derriere. Rejouer depuis le bon arbre (l'attestation lit HEAD, "
            "pas le disque) ; a defaut, relire les carnets et nommer ce qui "
            "a ete relu : --reason \"<ce qui a ete relu>\" "
            "--audit-kind manual.")
    return "\n".join(lignes)


def run_update(args, organ, reg_path, repo_root):
    """Mode --update, extrait verbatim (T7, #26364)."""
    _audit_dir = organ._audit_dir
    _audit_floor = organ._audit_floor
    _inline_audits_of = organ._inline_audits_of
    _next_audit_index = organ._next_audit_index
    _open_claim_floors = organ._open_claim_floors
    _pair_file = organ._pair_file
    _refresh_allocate_ref = organ._refresh_allocate_ref
    _slug = organ._slug
    _strip_audits_from_yaml = organ._strip_audits_from_yaml
    _write_audit_file = organ._write_audit_file
    load_registry = organ.load_registry
    surgical_rebaseline = organ.surgical_rebaseline
    update_pair = organ.update_pair
    classify_pair_drift = organ.classify_pair_drift
    twin_parity_fingerprint = organ.twin_parity_fingerprint
    write_registry_text = organ.write_registry_text
    # Les cotes DECLARES d'une entree (#27098) : python + csharp, ou python +
    # rust quand `csharp:` est absent. Meme regle que l'organe -- une entree
    # sans second cote est refusee, jamais attestaee a moitie.
    cotes_declarees = organ.twin_parity_base.cotes_declarees
    # Selecteur obligatoire depuis c.909 (#8508) : --family OU --pair OU
    # --yes-all-pairs. Sans lui, --update rebaselinerait les 116 paires et
    # masquerait des DRIFTs legitimes.
    all_pairs = load_registry(reg_path)
    if args.pair:
        target = [pp for pp in all_pairs if pp.get("name") == args.pair]
        if not target:
            names = sorted({pp.get("name", "?") for pp in all_pairs})
            print(
                f"Aucune paire nommee '{args.pair}'. "
                f"Noms connus : {', '.join(names[:10])}{'...' if len(names) > 10 else ''}",
                file=sys.stderr,
            )
            return 1
    elif args.family:
        target = [pp for pp in all_pairs if pp.get("family") == args.family]
        if not target:
            print(f"Aucune paire pour la famille '{args.family}'.", file=sys.stderr)
    else:
        # --yes-all-pairs (filet anti-corruption silencieuse, cf #8508)
        target = all_pairs
    updates: dict[str, dict] = {}
    skipped: list[str] = []
    # Piege du cwd (#27724) : lance depuis le clone principal alors que la
    # PR vit dans un worktree, --update attestait les blobs de main -- sha
    # null (carnet absent) ou fantome (carnet a un autre etat), sans erreur.
    # Une paire refusee n'est JAMAIS ecrite ; l'exit non nul en rend compte.
    refusals: list[str] = []
    # Deux causes distinctes partagent cette liste depuis #22267 : la garde du
    # cwd (#27724 : cote absent, sha null, paire illisible) et le refus d'une
    # variation mesuree (asymetrique / divergent / indetermine). Le bilan final
    # les compte separement -- un worker qui lit « piege du cwd » alors que le
    # remede est de relire les carnets est mal dirige (review NanoClaw du
    # 2026-12-04 sur #30340, R1).
    refusals_drift = 0
    # No-op detection (#9399 critere 2) : un rebaseline qui n'apporte
    # aucune information nouvelle (SHAs de comparaison identiques au
    # `_latest_audit`) est un "faux audit" -- dater une attestation
    # identique. On les distingue pour les compter separement et (sans
    # --force) refuser de les ecrire.
    no_op: list[str] = []
    forced_no_op: list[str] = []
    for pp in target:
        # Garde #27724, membre 1 : chaque cote de la paire doit exister sous
        # la racine resolue AVANT toute ecriture. C'est le detecteur du
        # lancement depuis le mauvais arbre (le carnet neuf de la PR n'y
        # existe pas).
        name = pp.get("name", "?")
        try:
            cotes = cotes_declarees(pp)
        except ValueError as exc:
            refusals.append(f"[REFUS] {exc} -- attestation impossible.")
            continue
        pair_refused = False
        for label, rel in zip(("python", "csharp", "rust"), cotes):
            if rel is None:
                continue  # cote facultatif non declare (#27098)
            if (repo_root / rel).exists():
                continue
            refusals.append(_refusal_block(name, label, rel, repo_root, "absent"))
            pair_refused = True
        if pair_refused:
            continue
        audit, cur_py, is_noop = update_pair(repo_root, pp, by=args.by)
        # Garde #27724, membre 2 : un sha attendu null = moitie de paire
        # invisible a HEAD (fichier present mais non commis, ou chemin non
        # declare). Ecrire l'attestation produirait un sha null/fantome.
        # Les cles attendues sont celles des cotes DECLARES (#27098) : un cote
        # declare sans empreinte est un refus, un cote absent n'en est pas un.
        cles = {"python": ("python_sha", "content_python_sha"),
                "csharp": ("csharp_sha", "content_csharp_sha"),
                "rust": ("rust_sha", "content_rust_sha")}
        nulls = [(label, f) for label, rel in zip(("python", "csharp", "rust"), cotes)
                 if rel is not None for f in cles[label] if audit.get(f) is None]
        if nulls:
            cote = next(label for label, _ in nulls)
            refusals.append(_refusal_block(
                name, cote, pp.get(cote), repo_root, "null"))
            continue
        # Les deux sorties SANS ecriture passent avant la mesure (review
        # NanoClaw du 2026-12-04 sur #30340, R4) : `classify_pair_drift` coute
        # jusqu'a trois `git` par cote, et sur un `--update` de flotte son
        # verdict pour une paire no-op (`ok`, rien n'a bouge) ne peut rien
        # changer -- ces paires ne sont pas ecrites.
        if cur_py is None:
            skipped.append(pp.get("name", "?"))
            continue
        if is_noop and not args.force:
            # Refuse par defaut : message comprehensible + n'ecrit rien.
            # Le worker peut relancer avec --force s'il a une raison
            # explicite de re-attester (rare, mais legitime).
            no_op.append(pp.get("name", "?"))
            continue
        # #22267 : ce qui a bouge depuis le dernier audit, cote par cote. Le
        # registre atteste « lu a parite » ; sans cette mesure, un re-stamp
        # aveugle daterait une attestation qui n'affirme rien. La mesure sert
        # a DEUX choses : ecrire une raison dans l'attestation, et REFUSER
        # d'ecrire une attestation mesuree quand la parite ne se presume pas.
        classification = classify_pair_drift(repo_root, pp)
        cls = classification["classification"]
        premiere_attestation = bool(classification.get("first_audit"))
        if args.reason:
            audit["reason"] = args.reason
            audit["audit_kind"] = args.audit_kind or "manual"
        elif premiere_attestation:
            # Premiere attestation de la paire : il n'y a rien a comparer ni
            # a mesurer. Ce n'est pas un re-stamp, et l'organe n'ecrit donc
            # aucune raison mesuree (elle n'aurait rien dit).
            pass
        elif cls in twin_parity_fingerprint.REFUSED_CLASSES:
            # `asymetrique` (un cote a bouge sans que les autres suivent),
            # `divergent` (tous ont bouge, differemment) et `indetermine`
            # (la mesure est impossible) : dans les trois cas, la parite ne se
            # presume pas -- la lecture humaine des cotes est requise, et sa
            # raison se nomme.
            refusals.append(_refus_drift(name, classification))
            refusals_drift += 1
            continue
        else:
            # Une raison MESUREE dans l'attestation : elle dit ce qui a bouge
            # cote par cote, et ce qu'elle n'etablit pas. L'organe n'ecrit
            # seul que les variations ou la parite est PLAUSIBLE :
            # `symetrique` (tous les cotes ont bouge de facon equivalente) et
            # `non-structurel` (tous les cotes ont bouge sans changement de
            # structure). `ok` (rien n'a bouge) est un re-stamp sans apport.
            audit["reason"] = twin_parity_fingerprint.describe(
                cls, classification.get("sides", []))
            # `non-comparable` : le MOUVEMENT est mesure (chaque cote a bouge,
            # donc l'asymetrie est ecartee par le mouvement lui-meme), mais la
            # COMPARAISON structurelle est impossible -- l'empreinte d'avant
            # n'a pas pu etre relue. L'ecriture est honnee : la raison le dit,
            # et le genre de l'attestation le dit aussi.
            audit["audit_kind"] = ("indeterminate" if cls == "non-comparable"
                                   else "measured")
        if is_noop and args.force:
            forced_no_op.append(pp.get("name", "?"))
        updates[pp["name"]] = audit
    # Rebaseline CHIRURGICAL (#8570) : seules les lignes d'audit des paires
    # ciblees changent. En mode file-per-entry (#8542) + file-per-audit
    # (#14911), on ecrit CHAQUE audit dans son propre fichier
    # `<pair>/<idx>-<date>-<lane>.yaml` (un ajout, pas un remplacement
    # d'historique) et on retire la liste `audits:` du fichier d'intention.
    # Pour le mono-fichier legacy, on conserve `surgical_rebaseline`
    # (append chirurgical au bloc d'audit inline).
    if reg_path.is_dir():
        written = 0
        # Plancher d'allocation (#22299) : resolu une fois, lu par paire.
        allocate_ref = None if args.no_allocate_against else args.allocate_against
        # #22547 : la ref d'integration vaut ce que vaut son dernier
        # fetch. Un seul fetch borne avant la boucle (pas un par paire),
        # repli silencieux sur la ref locale si le remote ne repond pas.
        if updates:
            _refresh_allocate_ref(repo_root, allocate_ref)
        # Plancher des PRs OUVERTES (#22299) : une PR ouverte peut deja
        # tenir l'ordinal propose. Lue UNE fois avant la boucle, via
        # l'organe natif `twin_open_claims.py`. Un `--no-allocate-against`
        # (comportement historique) le desactive aussi.
        open_claims = ({} if (not updates
                               or args.no_allocate_against
                               or args.no_open_claims_floor)
                       else _open_claim_floors(repo_root))
        for name, audit in updates.items():
            pfile = _pair_file(reg_path, name)
            if not pfile.exists():
                print(f"Aucun fichier pour la paire '{name}' "
                      f"(attendu : {pfile.name}).", file=sys.stderr)
                continue
            # Nouvelle forme file-per-audit (#14911) : on ecrit chaque audit
            # dans un fichier separe `<pair>/<idx>-<date>-<lane>.yaml`, puis
            # on retire la liste `audits:`/`last_audit:` du fichier
            # d'intention `<pair>.yaml` (le lecteur reconstitue `audits:`
            # depuis les fichiers separes -- voir `load_registry`).
            #
            # Anti-regression (paire non encore migree) : si le fichier
            # d'intention porte ENCORE des audits inline, on les migre
            # d'abord vers des fichiers (indices 1..N) AVANT d'appender le
            # nouvel audit (sinon `_strip_audits_from_yaml` les perdrait :
            # seuls les fichiers restants seraient relus). Sur une paire deja
            # migree (intention sans audits), `_write_audit_file` appende au
            # prochain slot (index=None -> count+1).
            raw = pfile.read_text(encoding="utf-8")
            inline = _inline_audits_of(raw)
            if inline:
                used: set[str] = set()
                # Migre les audits inline existants (1..len(inline)).
                for idx, a in enumerate(inline, start=1):
                    _write_audit_file(reg_path, name, a,
                                      used_names=used, index=idx)
                _write_audit_file(reg_path, name, audit,
                                  used_names=used, index=len(inline) + 1)
            else:
                floor = _audit_floor(repo_root, reg_path, name, allocate_ref)
                # Plancher des PRs OUVERTES (#22299) : une PR ouverte peut
                # deja tenir l'ordinal que l'on s'apprete a proposer.
                open_floor = open_claims.get(_slug(name), 0)
                if open_floor > floor:
                    floor = open_floor
                    print(f"  '{name}' : prefixe alloue au-dessus des PRs "
                          f"ouvertes (ordinal revendique le plus haut = "
                          f"{open_floor})")
                if floor >= _next_audit_index(_audit_dir(reg_path, _slug(name))):
                    # Observabilite : l'index retenu n'est pas le max local,
                    # c'est le plancher publie. Sans cette ligne, le worker
                    # lirait la numerotation comme un trou inexplique.
                    print(f"  '{name}' : prefixe alloue au-dessus de "
                          f"{allocate_ref} (max publie = {floor})")
                _write_audit_file(reg_path, name, audit, floor=floor)
            new_raw = _strip_audits_from_yaml(raw)
            if new_raw != raw:
                write_registry_text(pfile, new_raw)
            written += 1
        updated = written
    else:
        # mono-fichier legacy (--registry <file.yaml>)
        raw = reg_path.read_text(encoding="utf-8")
        new_raw, updated = surgical_rebaseline(raw, updates, force=args.force)
        write_registry_text(reg_path, new_raw)
        if updated < len(updates):
            print(
                f"AVERTISSEMENT : {len(updates) - updated} paire(s) a "
                f"rebaseliner sans bloc d'audit reconnu dans {reg_path.name} "
                f"-- rebaseline IGNORE pour elles (header introuvable).",
                file=sys.stderr,
            )
    if skipped:
        print(
            f"Ignorees (notebook absent de git) : {', '.join(skipped)}",
            file=sys.stderr,
        )
    if refusals:
        # #27724 : les blocs de refus ont deja nomme paire/fichier/racine et
        # donne la commande correcte. On les rejoue en un seul bloc pour que
        # le bilan final les contienne.
        for bloc in refusals:
            print(bloc, file=sys.stderr)
        # Deux causes, deux remèdes (review NanoClaw du 2026-12-04 sur #30340,
        # R1) : le total seul envoyait un worker relire son cwd alors que le
        # refus portait sur une variation mesuree. Chaque ligne ne s'imprime
        # que si sa cause a effectivement refusé une paire.
        refus_cwd = len(refusals) - refusals_drift
        print(
            f"[REFUS] {len(refusals)} attestation(s) refusee(s) -- aucune "
            f"ecriture pour ces paires.",
            file=sys.stderr,
        )
        if refus_cwd:
            print(
                f"        {refus_cwd} par la garde du cwd (#27724) : cote "
                f"absent, sha null ou paire illisible -- relancer depuis la "
                f"racine ou le carnet existe (cf. la commande de chaque bloc).",
                file=sys.stderr,
            )
        if refusals_drift:
            print(
                f"        {refusals_drift} par une variation mesuree "
                f"non presumable (#22267) : relire les cotes, puis re-attester "
                f"avec --reason \"<ce qui a ete relu>\" --audit-kind manual.",
                file=sys.stderr,
            )
    # Bilan no-op vs reelles (#9399 critere 2) -- informe le worker de
    # la portee reelle de sa commande. Sans --force, les paires no-op ne
    # sont PAS ecrites ; le worker voit la liste et peut relancer --force
    # s'il a une raison explicite de re-attester.
    if no_op:
        print(
            f"Refusees (no-op, --update facultatif post-volet-b : les SHAs "
            f"enregistres sont deja ceux du carnet a HEAD) : "
            f"{', '.join(no_op)}",
            file=sys.stderr,
        )
    if forced_no_op:
        print(
            f"ATTENTION --force : {len(forced_no_op)} paire(s) no-op "
            f"ecrite(s) avec une nouvelle entree d'audit identique au "
            f"_latest_audit precedent : {', '.join(forced_no_op)}. "
            f"Cela produit un faux audit au sens du design-gate #9399 "
            f"critere 2 (dater une attestation sans information nouvelle). "
            f"Verifiez que c'est bien votre intention.",
            file=sys.stderr,
        )
    msg = f"Registre rebaseline : {updated} paire(s) mise(s) a jour -> {reg_path}"
    print(msg)
    # Rappel d'ordre (#8957) : ce rebaseline est l'attestation des SHAs courants.
    # Il va EN DERNIER -- si un strip outille (environnement/strip_probe_banner.py --apply,
    # environnement/strip_machine_paths.py, environnement/scrub_papermill_paths.py) edite le notebook APRES
    # ce point, le blob SHA deplace et le gate --per-pair sortira DRIFT-INTRO
    # sur la prochaine PR (la parite est vraie, c'est son empreinte qui a bouge).
    print(
        "Rappel : cette attestation est celle du notebook TEL QU'IL EST MAINTENANT. "
        "Tout strip outille ulterieur deplace le blob SHA -- si vous devez "
        "normaliser (strip_probe_banner / strip_machine_paths / scrub_papermill), "
        "refaites --update en dernier, apres (cf #8957)."
    )
    # Exit code (#10430 acceptance) :
    #   0 = ecrit OK (peut inclure des no_op informes sur stderr)
    #   1 = au moins une paire DEMANDEE n'a pas pu etre ecrite parce que
    #       son bloc d'audit etait introuvable / indentation non reconnue,
    #       OU a ete REFUSEE par la garde du cwd (#27724 : chemin absent de
    #       la racine resolue / sha null). Les blocs de refus ont deja
    #       nomme paire/fichier/racine et donne la commande correcte ;
    #       l'exit non-zero est le signal que le worker doit corriger la
    #       commande, pas la re-lancer a l'identique.
    #   2 = aucun nom de paire trouve (path `Aucune paire nommee` plus haut).
    # Le commentaire historique qui disait « 0 meme si toutes les cibles
    # etaient no-op » est REVOQUE ici : un worker qui voit exit=0 et 0
    # ligne ecrite conclut legitimement « rien a faire ». Si le probleme
    # reel est que le scanner est aveugle (entrees manquees), c'est
    # INVISIBLE. L'exit 1 ferme la boucle.
    # #27724 : les paires skippees (`notebook absent de git`, cur_py None)
    # sont desormais couvertes par la garde du cwd -- le skip silencieux
    # ETAIT le piege. La branche `skipped` reste en filet defensif.
    # #10430 exit 1 : un rebaseline IGNORE (header d'audit introuvable /
    # indentation non reconnue) ne doit pas laisser le worker conclure
    # « rien a faire ». Ce mode d'echec est propre au mono-fichier legacy :
    # en mode file-per-audit (#14911) il n'existe plus de header inline a
    # manquer -- les audits sont des fichiers (glob, jamais aveugles).
    if refusals:
        return 1
    if not reg_path.is_dir() and updated < len(updates):
        return 1
    return 0


def run_migrate_audits(args, p, organ, reg_path):
    """Mode --migrate-audits, extrait verbatim (T7, #26364)."""
    load_registry = organ.load_registry
    migrate_registry_files_per_audit = organ.migrate_registry_files_per_audit
    # Selecteur obligatoire (replique la politique --update, cf #8508) :
    # une invocation nue reecrirait les 157 paires du registre. L'invocation
    # --pair / --family / --yes-all-pairs borne la migration (migrer une
    # tranche est utile pour tester la forme sur une seule famille avant
    # de committer l'ensemble).
    if not (args.family or args.pair or args.yes_all_pairs):
        p.error("--migrate-audits exige un selecteur explicite : --family <f>, "
                "--pair <name>, OU --yes-all-pairs. Une invocation nue "
                "reecrirait les 157 paires (cf #8508).")
    if reg_path is None or not reg_path.is_dir():
        p.error("--migrate-audits ne s'applique qu'au registre en forme "
                "file-per-entry (--registry <dir> avec twin_pairs.d/) ; "
                "le mono-fichier legacy n'a pas de sous-repertoires.")
    all_pairs = load_registry(reg_path)
    if args.pair:
        target = [pp for pp in all_pairs if pp.get("name") == args.pair]
        if not target:
            names = sorted({pp.get("name", "?") for pp in all_pairs})
            print(
                f"Aucune paire nommee '{args.pair}'. "
                f"Noms connus : {', '.join(names[:10])}{'...' if len(names) > 10 else ''}",
                file=sys.stderr,
            )
            return 1
        sel_names = {args.pair}
    elif args.family:
        target = [pp for pp in all_pairs if pp.get("family") == args.family]
        if not target:
            print(f"Aucune paire pour la famille '{args.family}'.", file=sys.stderr)
            return 1
        sel_names = {pp.get("name") for pp in target}
    else:
        target = all_pairs
        sel_names = None
    result = migrate_registry_files_per_audit(reg_path, names=sel_names)
    print(
        f"Registre migre vers file-per-audit (#14911) : "
        f"{result['migrated']} paire(s) traitee(s), "
        f"{result['audits_moved']} audit(s) deplace(s) vers "
        f"{reg_path}/<pair>/<date>-<lane>.yaml."
    )
    return 0


def run_verify_recorded_sha(args, organ, reg_path, repo_root, pairs):
    """Mode --verify-recorded-sha, extrait verbatim (T7, #26364)."""
    _paire_inconnue = organ._paire_inconnue
    verify_recorded_sha = organ.verify_recorded_sha
    # Accepte --family comme selecteur (replique la politique --update) :
    # en CI on cible generalement tout le registre, mais un audit local peut
    # vouloir borner a une famille.
    target_pairs = pairs
    if args.pair is not None:
        # #20197 : --pair etait accepte puis ignore ici aussi. Nom inconnu = rc 2.
        selection = [pp for pp in target_pairs if pp.get("name") == args.pair]
        if not selection:
            _paire_inconnue(args.pair, target_pairs)
            return 2
        target_pairs = selection
    if args.family:
        target_pairs = [pp for pp in target_pairs if pp.get("family") == args.family]
        if not target_pairs:
            print(
                f"Aucune paire pour la famille '{args.family}'.",
                file=sys.stderr,
            )
            # En --check ce serait un gate casse ; ici on retourne 2
            # (distinct de 1=MISMATCH, 0=clean) pour discriminer le cas.
            return 2

    results = [verify_recorded_sha(repo_root, pp) for pp in target_pairs]
    n_ok = sum(1 for r in results if r["status"] == "OK")
    n_mismatch = sum(1 for r in results if r["status"] == "MISMATCH")
    n_no_audit = sum(1 for r in results if r["status"] == "NO_AUDIT")

    if args.json:
        out = {
            "mode": "verify_recorded_sha",
            "registry": str(reg_path),
            "total": len(results),
            "ok": n_ok,
            "mismatch": n_mismatch,
            "no_audit": n_no_audit,
            "pairs": results,
        }
        print(json.dumps(out, ensure_ascii=False, indent=2))
    else:
        tag_map = {"OK": "OK", "MISMATCH": "MISMATCH", "NO_AUDIT": "NO_AUDIT"}
        for r in results:
            if r["status"] == "OK":
                continue  # ne pas bruiter les OK en sortie humaine
            tag = tag_map[r["status"]]
            print(f"[{tag}] {r['name']} ({r.get('family','?')})")
            for m in r.get("mismatches", []):
                print(f"       - {m}")
        print(
            f"\nTotal : {len(results)} paire(s) | "
            f"OK={n_ok} MISMATCH={n_mismatch} NO_AUDIT={n_no_audit}"
        )

    if args.check and n_mismatch > 0:
        # Gate CI : un seul mismatch = RED. Message d'erreur oriente
        # l'auteur vers --update (le seul moyen legitime de resoudre :
        # l'audit firsthand + rebaseline, cf #8508 selector policy).
        print(
            f"::error title=Twin parity SHA mismatch (#9399 volet b)::"
            f"{n_mismatch} paire(s) ont un SHA enregistre dans le YAML qui ne "
            f"correspond pas au SHA reel du carnet a HEAD. L'integrite du "
            f"registre est corrompue (sha invente / stale / modifie a la "
            f"main). Remediation : lancer "
            f"`python scripts/notebook_tools/check_twin_parity.py --update "
            f"--pair \"<nom>\" --by \"<machine:workspace>\"` APRES audit "
            f"firsthand de la parite. Le selecteur --pair est obligatoire "
            f"(cf #8508).",
            file=sys.stderr,
        )
        return 1
    return 0
