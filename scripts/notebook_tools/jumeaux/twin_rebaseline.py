#!/usr/bin/env python3
"""Rebaseline CONTENT-FREE des attestations META-ONLY (#32027, tranche 2 de #31988).

Apres un squash-merge qui re-hashe un blob sans changer le contenu didactique,
l'attestation la plus recente d'une paire cite un git blob SHA qui n'est PLUS
celui de main -- et qui n'est ancre d'aucun commit accessible (orphelin par
squash) -- alors que l'empreinte de contenu `content_<side>_sha` est identique
au contenu courant : c'est le verdict META-ONLY de
`check_twin_attestation_squash.py`. Tant que cette divergence dure,
`--verify-recorded-sha` compte la paire en MISMATCH (advisory en passe
fleet-wide quotidienne, bloquant sur les paires touchees par une PR depuis
#32027) jusqu'au prochain `--update --pair` d'une lane.

Ce module reecrit UNIQUEMENT la ligne `<side>_sha` de l'audit le plus recent,
vers le blob SHA courant de main. Aucune re-execution de notebook (l'identite
du contenu est prouvee par l'empreinte), aucun commit de lane, aucune nouvelle
attestation : `date`/`by` restent ceux de l'attestation d'origine -- le
rebaseline est une correction mecanique, pas un audit. Le geste est donc
lane-less : pas de valeur `--by` (le champ `by` n'est pas reecrit).

Criteres par cote (fail-CLOSED) :
  - `recorded_sha == blob courant`            -> OK (rien a faire) ;
  - `recorded_sha` absent                     -> REFUS (pas d'attestation a
                                                reecrire) ;
  - carnet absent de HEAD                     -> REFUS ;
  - `content_<side>_sha` absent (legacy)      -> REFUS (identite du contenu
                                                non prouvee) ;
  - `content_<side>_sha` != contenu courant   -> REFUS (vrai drift : audit
                                                humain requis, jamais de
                                                rebaseline aveugle) ;
  - blob recorded ancre dans HEAD             -> TOLERE (metadata-only drift
                                                deja tolere par
                                                verify_recorded_sha #20228 ;
                                                le rebaseline effacerait la
                                                tracabilite de cette
                                                tolerance) ;
  - sinon (orphelin par squash, contenu identique)
                                              -> REBASELINE (candidat).

Forme du registre : file-per-audit (#14911) uniquement. Une paire encore en
forme legacy (`last_audit:` inline) est rapportee LEGACY-INLINE sans ecriture
(1 paire sur 604 au 2026-12-14) -- le remede est la migration `--migrate-audits`.

Modes :
  - defaut : dry-run (rapport, aucune ecriture) ;
  - --apply : reecrit la ligne `<side>_sha` dans le fichier d'audit le plus
    recent (remplacement de ligne, pas de re-dump : l'ordre des cles et le
    texte d'origine sont preserves).
  - Selecteur OBLIGATOIRE (politique #8508 -- une invocation nue ne doit
    jamais re-ecrire la flotte) : --pair <nom> | --family <famille> | --all.

Fournées (#32027, critere I) :
  - F1 : module + tests + rapport advisory (dry-run) -- mergee (#32091) ;
  - F2 : cron quotidien de rebaseline (`twin-rebaseline-cron.yml`, mergee
    #33944 ; quatre PRs de rebaseline mergees depuis) ;
  - F3 : promotion de `--verify-recorded-sha` de advisory a gate (B -> A)
    bornee aux paires touchees par la PR -- step bloquant de
    `twin-parity.yml` via `jumeaux/verify_touched_pairs.py` (#32027).
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

import check_twin_parity as ctp  # noqa: E402
from jumeaux import twin_parity_base  # noqa: E402

SIDES = ("python", "csharp", "rust")
REGISTRY_DEFAULT = Path(__file__).resolve().parent.parent / "twin_pairs.d"


def _latest_audit_file(registry_dir: Path, name: str) -> Path | None:
    """Fichier d'audit le plus recent d'une paire (forme file-per-audit).

    Le tri par nom == ordre d'append (prefixe NNNN zero-padded, #14911), donc
    le dernier fichier trie est `audits[-1]` -- le meme que `_latest_audit`.
    """
    d = ctp._audit_dir(registry_dir, ctp._slug(name))
    if not d.is_dir():
        return None
    files = sorted(d.glob("*.yaml"))
    return files[-1] if files else None


def _rewrite_sha_line(path: Path, side: str, new_sha: str) -> bool:
    """Reecrit la ligne `<side>_sha:` d'un fichier d'audit, en place.

    Remplacement de LIGNE (pas de re-dump YAML) : l'ordre des cles, les
    guillemets de `date` et un eventual `reason` sont preserves a l'identique.
    Retourne False si la cle est absente du fichier (ne rien ecrire alors).
    """
    text = path.read_text(encoding="utf-8")
    pattern = re.compile(rf"^{side}_sha:[ \t]*\S+[ \t]*$", re.MULTILINE)
    if not pattern.search(text):
        return False
    path.write_text(pattern.sub(f"{side}_sha: {new_sha}", text, count=1),
                    encoding="utf-8", newline="")
    return True


def _verdict_cote(repo_root: Path, rel: str, side: str, audit: dict) -> dict:
    """Verdict META-ONLY d'un cote (fonction pure de ses mesures)."""
    recorded = audit.get(f"{side}_sha")
    recorded_content = audit.get(f"content_{side}_sha")
    cur_blob = ctp._git_blob_sha(repo_root, rel)
    if recorded is None:
        return {"side": side, "statut": "REFUS",
                "raison": "sha enregistre absent -- rien a reecrire"}
    if cur_blob is None:
        return {"side": side, "statut": "REFUS",
                "raison": "carnet absent de HEAD -- attestation non reecrivable"}
    if recorded == cur_blob:
        return {"side": side, "statut": "OK"}
    if recorded_content is None:
        return {"side": side, "statut": "REFUS",
                "raison": "empreinte de contenu absente (legacy) -- identite "
                          "du contenu non prouvee (fail-closed)"}
    cur_content = ctp._content_sha(repo_root, rel)
    if cur_content is None or recorded_content != cur_content:
        return {"side": side, "statut": "REFUS",
                "raison": "contenu different de l'empreinte attestee -- vrai "
                          "drift, audit humain requis (jamais de rebaseline "
                          "aveugle)"}
    if ctp._blob_ancestor_in(repo_root, recorded):
        return {"side": side, "statut": "TOLERE",
                "raison": "metadata-only drift : blob ancre dans HEAD, deja "
                          "tolere par verify_recorded_sha (#20228) -- pas de "
                          "rebaseline (la tracabilite de la tolerance serait "
                          "effacee)"}
    return {"side": side, "statut": "REBASELINE", "nouveau_sha": cur_blob}


def _traiter_paire(repo_root: Path, registry_dir: Path, pp: dict) -> dict:
    """Verdict d'une paire : un statut global + le detail cote par cote."""
    name = pp.get("name", "?")
    audit = ctp._latest_audit(pp)
    if not audit:
        return {"name": name, "statut": "NO_AUDIT"}
    audits = pp.get("audits")
    if not (isinstance(audits, list) and audits):
        # Forme legacy `last_audit:` inline : hors perimetre v1 (1 paire sur
        # 604 au 2026-12-14) -- rapporter, ne jamais ecrire a l'aveugle.
        return {"name": name, "statut": "LEGACY-INLINE",
                "raison": "forme legacy `last_audit:` inline -- migrer via "
                          "--migrate-audits (forme file-per-audit attendue)"}
    pfile = _latest_audit_file(registry_dir, name)
    if pfile is None:
        return {"name": name, "statut": "NO_AUDIT",
                "raison": "audits: reconstruit mais fichier introuvable"}
    try:
        py, cs, ru = twin_parity_base.cotes_declarees(pp)
    except ValueError as exc:
        return {"name": name, "statut": "REFUS", "raison": str(exc)}
    chemins = {"python": py, "csharp": cs, "rust": ru}
    cotes = []
    for side in SIDES:
        rel = chemins[side]
        if rel is None:
            continue  # cote declare facultatif absent (#27098)
        cotes.append(_verdict_cote(repo_root, rel, side, audit))
    statuts = {c["statut"] for c in cotes}
    if "REBASELINE" in statuts:
        statut = "REBASELINE"
    elif "REFUS" in statuts:
        statut = "REFUS"
    elif "TOLERE" in statuts:
        statut = "TOLERE"
    else:
        statut = "OK"
    return {"name": name, "statut": statut, "cotes": cotes,
            "fichier_audit": str(pfile.relative_to(repo_root))}


def _appliquer(repo_root: Path, registry_dir: Path, resultat: dict) -> int:
    """Ecrit les `<side>_sha` d'une paire REBASELINE. Retourne les ecritures."""
    if resultat.get("statut") != "REBASELINE":
        return 0
    pfile = repo_root / resultat["fichier_audit"]
    n = 0
    for cote in resultat.get("cotes", []):
        if cote.get("statut") != "REBASELINE":
            continue
        if _rewrite_sha_line(pfile, cote["side"], cote["nouveau_sha"]):
            n += 1
    return n


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(
        description="Rebaseline content-free des attestations META-ONLY "
                    "(#32027) : reecrit uniquement <side>_sha vers le blob "
                    "courant de main quand l'empreinte de contenu prouve "
                    "l'identite. Defaut : dry-run.")
    p.add_argument("--repo-root", type=Path, default=None,
                   help="racine du depot (defaut : up from ce fichier)")
    p.add_argument("--registry", type=Path, default=REGISTRY_DEFAULT,
                   help="registre file-per-entry (defaut : twin_pairs.d/)")
    p.add_argument("--pair", help="nom d'une paire (selecteur)")
    p.add_argument("--family", help="famille de paires (selecteur)")
    p.add_argument("--all", action="store_true",
                   help="toutes les paires (selecteur explicite, politique #8508)")
    p.add_argument("--apply", action="store_true",
                   help="reecrit les lignes <side>_sha (defaut : dry-run)")
    p.add_argument("--json", action="store_true", help="sortie machine")
    args = p.parse_args(argv)

    if not (args.pair or args.family or args.all):
        p.error("selecteur obligatoire : --pair <nom>, --family <famille> ou "
                "--all (une invocation nue ne doit jamais re-ecrire la flotte, "
                "cf #8508)")

    repo_root = args.repo_root or Path(__file__).resolve().parent.parent.parent.parent
    registry_dir = args.registry
    if not registry_dir.is_dir():
        print(f"Erreur : registre introuvable : {registry_dir}", file=sys.stderr)
        return 1

    pairs = ctp.load_registry(registry_dir)
    if args.pair:
        selection = [pp for pp in pairs if pp.get("name") == args.pair]
        if not selection:
            print(f"Paire inconnue : {args.pair}", file=sys.stderr)
            return 2
        pairs = selection
    if args.family:
        pairs = [pp for pp in pairs if pp.get("family") == args.family]
        if not pairs:
            print(f"Aucune paire pour la famille '{args.family}'.", file=sys.stderr)
            return 2

    resultats = [_traiter_paire(repo_root, registry_dir, pp) for pp in pairs]
    if args.apply:
        for r in resultats:
            r["ecritures"] = _appliquer(repo_root, registry_dir, r)

    comptages: dict[str, int] = {}
    for r in resultats:
        comptages[r["statut"]] = comptages.get(r["statut"], 0) + 1

    if args.json:
        print(json.dumps({"mode": "rebaseline",
                          "apply": bool(args.apply),
                          "total": len(resultats),
                          "comptages": comptages,
                          "resultats": resultats},
                         ensure_ascii=False, indent=2))
    else:
        for r in resultats:
            if r["statut"] == "OK":
                continue  # ne pas bruiser les OK en sortie humaine
            ligne = f"[{r['statut']}] {r['name']}"
            if r.get("raison"):
                ligne += f" -- {r['raison']}"
            print(ligne)
            for cote in r.get("cotes", []):
                if cote["statut"] == "OK":
                    continue
                detail = cote.get("raison") or f"nouveau sha : {cote['nouveau_sha']}"
                print(f"    - {cote['side']}: {cote['statut']} -- {detail}")
            if args.apply and r.get("ecritures"):
                print(f"    -> {r['ecritures']} ligne(s) <side>_sha reecrite(s) "
                      f"dans {r['fichier_audit']}")
        mode = "APPLY" if args.apply else "DRY-RUN"
        resume = " ".join(f"{k}={v}" for k, v in sorted(comptages.items()))
        print(f"\n{mode} : {len(resultats)} paire(s) | {resume}")
        if not args.apply and comptages.get("REBASELINE"):
            print("Relancer avec --apply pour reecrire les lignes <side>_sha.")
    return 0


if __name__ == "__main__":
    sys.exit(main())