#!/usr/bin/env python3
"""Sonde de famine de session Windows -- ou le 0xC0000142 se lit vraiment.

Contexte mesure (siege po-2025, 03/12/2026, 10 sessions Claude simultanees) :
l'echec n'etait ni un gel ni un manque de RAM, mais un **echec de demarrage de
processus** -- le code `0xC0000142` (echec d'initialisation de DLL), signe par
le provider « Application Popup ».

CE QUE CETTE SONDE CORRIGE. Le code `0xC0000142` est journalise dans le
journal **`System`, Id 26**, provider « Application Popup ». Il n'apparait
**jamais** dans le journal `Application`, Id 1000 : mesure sur po-2025 le
04/12/2026, `Application`/Id 1000 comptait 10 evenements sur 30 jours, **aucun**
portant `c0000142` (signatures `0x68d67c21`, `0x6aa8f1e8`), tandis que
`System`/Id 26 en comptait **21 sur la seule fenetre de 24 h**. Lire le mauvais
journal rend un **faux zero silencieux** -- aucune erreur, aucun code retour.
C'est ce qui a laisse un faux « aucun 0xC0000142 depuis 24 h » gagner une
entree de registre user-facing.

CE QUE CETTE SONNE FAIT, et rien de plus :

1. lit `System`/Id 26 (le bon journal) **et** `Application`/Id 1000, et publie
   les DEUX comptes de `c0000142` -- la divergence est rendue visible par
   `journal_trap`, parce qu'un zero du mauvais journal doit etre detectable
   par la machine, pas seulement par l'oeil ;
2. **classe** chaque evenement selon sa distance a l'ordre d'arret le plus
   proche (`System`/Id 1074) : <= 120 s = artefact de demontage (le processus
   meurt parce que le systeme s'arrete), > 600 s = episode reel, entre les deux
   = indetermine. Mesure po-2025 le 03/12 : 21 evenements = **7 reels**
   (18:13:35,670Z-18:13:42,549Z) + **14 artefacts de demontage** (1,7 a 5,9 s
   apres l'ordre d'arret de 18:44:30,909Z) ;
3. compte la cascade SCM (`7000`/`7009`/`7031`) de la fenetre, qui accompagne
   un episode reel ;
4. sort 1 **quand la mesure est impossible** (journal illisible, PowerShell
   absent). Jamais de zero fabrique : un zero involuntaryement indistinguable
   d'une machine saine est exactement ce qui transforme une sonde en decor.

Lecture seule : aucun evenement n'est ecrit, aucune configuration n'est
touchee, aucun demarrage de processus. Seule la lecture du journal System et
Application.

Usage :

    python scripts/coordination/session_famine_probe.py --hours 24
    python scripts/coordination/session_famine_probe.py --hours 24 --json
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from datetime import datetime, timezone

# Fenetres de triage, mesurees (voir en-tete du module).
FENETRE_ARTEFACT_S = 120.0
FENETRE_EPISODE_S = 600.0

PROVIDER_POPUP = "Application Popup"
ID_POPUP = 26
ID_ARRET = 1074
IDS_SCM = (7000, 7009, 7031)
ID_ERREUR_APP = 1000
CODE_CIBLE = "c0000142"

CLASSE_ARTEFACT = "ARTEFACT_DEMONTAGE"
CLASSE_REEL = "EPISODE_REEL"
CLASSE_INDETERMINE = "INDETERMINE"


class MesureImpossible(Exception):
    """La mesure n'a pas pu etre faite -- jamais un zero substitue."""


# --------------------------------------------------------------------------
# Logique pure (testable hors Windows)
# --------------------------------------------------------------------------

def parse_horodatage(texte: str) -> datetime:
    """Lit un horodatage ISO 8601 en UTC (accepte 'Z' et les fractions > 6)."""
    if not texte:
        raise MesureImpossible("horodatage vide")
    t = texte.strip()
    if t.endswith("Z"):
        t = t[:-1] + "+00:00"
    # PowerShell rend 7 decimales de seconde ; fromisoformat n'en accepte que 6.
    t = re.sub(r"(\.\d{6})\d+", r"\1", t)
    dt = datetime.fromisoformat(t)
    if dt.tzinfo is None:
        dt = dt.replace(tzinfo=timezone.utc)
    return dt.astimezone(timezone.utc)


def distance_arret_plus_proche(t: datetime, arrets) -> float | None:
    """Delta signe (secondes) entre `t` et l'ordre d'arret 1074 le plus proche.

    Positif = l'evenement est survenu APRES l'ordre d'arret. Aucun ordre connu
    -> None (indetermine) plutot qu'un zero, qui ferait classer a tort.
    """
    meilleur = None
    for arret in arrets:
        delta = (t - arret).total_seconds()
        if meilleur is None or abs(delta) < abs(meilleur):
            meilleur = delta
    return meilleur


def classer(delta_s: float | None) -> str:
    """Classe un evenement selon sa distance a l'ordre d'arret le plus proche."""
    if delta_s is None:
        return CLASSE_INDETERMINE
    valeur = abs(delta_s)
    if valeur <= FENETRE_ARTEFACT_S:
        return CLASSE_ARTEFACT
    if valeur > FENETRE_EPISODE_S:
        return CLASSE_REEL
    return CLASSE_INDETERMINE


def extraire_application(message: str) -> str:
    """Nom de l'application fautive dans le message localise de l'Id 26.

    Motif aligne sur celui mesure sur po-2025 : `Application : <nom>.exe`.
    Le message emploie l'apostrophe typographique U+2019 (« l'application ») :
    un motif a apostrophe droite echoue silencieusement et rendrait `?` pour
    tous les evenements.
    """
    if not message:
        return "?"
    trouve = re.search(r"(?i)application\s*:\s*([A-Za-z0-9_.-]+\.exe)", message)
    return trouve.group(1) if trouve else "?"


def extraire_code(message: str) -> str | None:
    """Premier code hexadécimal d'erreur d'un message (ex. `c0000142`).

    Le préfixe `0x` est retiré : la constante `CODE_CIBLE` s'écrit sans lui.
    """
    if not message:
        return None
    trouve = re.search(r"0x([0-9a-fA-F]{8})", message)
    return trouve.group(1).lower() if trouve else None


def resumer(popups, arrets, erreurs_app, scm) -> dict:
    """Construit le verdict de la fenetre.

    `popups`   : evenements System/26 (dict `t` datetime, `msg` texte)
    `arrets`   : evenements System/1074 (dict `t` datetime)
    `erreurs_app`: evenements Application/1000 (dict `msg` texte)
    `scm`      : evenements System/7000|7009|7031 (dict `t` datetime)
    """
    classes = {"ARTEFACT_DEMONTAGE": 0, "EPISODE_REEL": 0, "INDETERMINE": 0}
    episodes = []
    premier = None
    dernier = None
    autres = {}
    cible = []
    for ev in sorted(popups, key=lambda e: e["t"]):
        message = ev.get("msg", "") or ""
        code = extraire_code(message)
        if code == CODE_CIBLE:
            cible.append(ev)
        else:
            # System/26 porte aussi d'autres codes (mesure po-2025 :
            # `0xc000012d`, et « memoire virtuelle minimale insuffisante »).
            # Les compter separement evite de lire 52 comme 55.
            autres[code or "sans-code"] = autres.get(code or "sans-code", 0) + 1
            continue
        delta = distance_arret_plus_proche(ev["t"], [a["t"] for a in arrets])
        classe = classer(delta)
        classes[classe] += 1
        if premier is None:
            premier = ev["t"]
        dernier = ev["t"]
        if classe == CLASSE_REEL:
            episodes.append({
                "t": ev["t"].isoformat(),
                "app": extraire_application(message),
                "delta_arret_s": round(delta, 1) if delta is not None else None,
            })

    sys_count = len(cible)
    app_count = sum(1 for e in erreurs_app
                    if CODE_CIBLE in (e.get("msg") or "").lower())
    # Le piege : le journal Application ne voit JAMAIS ces echecs. Un zero la
    # bas et un compte non nul la-haut = la lecture a prendre n'est pas la
    # bonne, et le zero est faux.
    piege = sys_count > app_count

    return {
        "fenetre_heures": None,  # renseigne par l'appelant
        "popup_system_26": sys_count,
        "popup_system_26_total": len(popups),
        "popup_system_26_autres_codes": autres,
        "popup_application_1000": app_count,
        "journal_trap": piege,
        "journal_trap_explication": (
            "le journal Application/Id 1000 ne voit pas les echecs 0xC0000142 : "
            "lire System/Id 26. Un zero cote Application est un faux zero."
            if piege else
            "aucune divergence entre System/Id 26 et Application/Id 1000 sur la fenetre."
        ),
        "classes": classes,
        "episodes_reels": episodes,
        "premier_popup": premier.isoformat() if premier else None,
        "dernier_popup": dernier.isoformat() if dernier else None,
        "cascade_scm": len(scm),
        "ids_scm": sorted({int(e.get("id", 0)) for e in scm}),
    }


# --------------------------------------------------------------------------
# Acces au journal Windows
# --------------------------------------------------------------------------

_SCRIPT_PS = r"""
$ErrorActionPreference = 'Stop'
$h = {HOURS}
$since = (Get-Date).AddHours(-$h)

# Lisibilite : un journal qu'on ne peut pas lire doit etre DIT, pas rendu vide.
# Un journal vide et un journal inaccessible produisent tous deux zero ; le
# confondre transformerait la sonde en decor.
$illisibles = @()
foreach ($log in @('System', 'Application')) {
    try {
        $null = Get-WinEvent -LogName $log -MaxEvents 1 -ErrorAction Stop
    } catch {
        $illisibles += $log
    }
}

function Get-Ev([string]$log, [int[]]$ids, [string]$prov) {
    $fh = @{ LogName = $log; Id = $ids; StartTime = $since }
    if ($prov) { $fh['ProviderName'] = $prov }
    # `-ErrorAction SilentlyContinue` : une fenetre VIDE ne doit pas lever
    # (Get-WinEvent leve "no events found"). L'illisibilite, elle, est
    # traitee plus haut et remonte separement.
    $ev = @(Get-WinEvent -FilterHashtable $fh -ErrorAction SilentlyContinue)
    $out = @()
    foreach ($e in $ev) {
        $msg = ''
        try { $msg = [string]$e.Message } catch { $msg = '' }
        $out += [pscustomobject]@{
            t   = $e.TimeCreated.ToUniversalTime().ToString('o')
            id  = [int]$e.Id
            rid = [int]$e.RecordId
            msg = $msg
        }
    }
    return $out
}

$out = [pscustomobject]@{
    popups       = @(Get-Ev 'System'     @(26)            $null)
    arrets       = @(Get-Ev 'System'     @(1074)          $null)
    scm          = @(Get-Ev 'System'     @(7000, 7009, 7031) $null)
    erreurs      = @(Get-Ev 'Application' @(1000)          $null)
    journaux_illisibles = @($illisibles)
}
$out | ConvertTo-Json -Depth 5 -Compress
"""


def _executer_powershell(heures: int) -> dict:
    """Interroge le journal Windows et rend le JSON brut de PowerShell."""
    script = _SCRIPT_PS.replace("{HOURS}", str(int(heures)))
    for shell in ("powershell", "pwsh"):
        try:
            proc = subprocess.run(
                [shell, "-NoProfile", "-NonInteractive", "-Command", script],
                capture_output=True, text=True, encoding="utf-8", errors="replace",
                timeout=180,
            )
        except (FileNotFoundError, subprocess.TimeoutExpired) as exc:
            continue
        if proc.returncode != 0:
            raise MesureImpossible(
                f"{shell} a echoue (rc={proc.returncode}) : "
                f"{(proc.stderr or '').strip()[:300]}"
            )
        brut = (proc.stdout or "").strip()
        if not brut:
            raise MesureImpossible(f"{shell} n'a rien renvoye")
        try:
            return json.loads(brut)
        except json.JSONDecodeError as exc:
            raise MesureImpossible(f"sortie JSON illisible : {exc}") from exc
    raise MesureImpossible("aucun interpreteur PowerShell trouve")


def _liste(brut, cle: str):
    """PowerShell deroule un tableau a un element : on re-emballe toujours."""
    valeur = brut.get(cle) if isinstance(brut, dict) else None
    if valeur is None:
        return []
    if isinstance(valeur, dict):
        return [valeur]
    if isinstance(valeur, list):
        return valeur
    if isinstance(valeur, str):
        # Un tableau d'une seule chaine est rendu comme la chaine elle-meme.
        return [valeur]
    return []


def evenements_de(brut: dict, cle: str, avec_message: bool = True) -> list:
    """Transforme la sortie brute de PowerShell en evenements dedoublonnes.

    Deduplication par `RecordId` : deux requetes qui se recouvrent
    rendraient deux fois le meme evenement, et le compte des artefacts
    gonflerait sans qu'aucun evenement reel existe.
    """
    out = []
    vus = set()
    for ev in _liste(brut, cle):
        if not isinstance(ev, dict):
            continue
        try:
            t = parse_horodatage(str(ev.get("t", "")))
        except (MesureImpossible, ValueError):
            continue
        rid = ev.get("rid")
        if rid is not None:
            try:
                rid = int(rid)
            except (TypeError, ValueError):
                rid = None
            if rid is not None:
                if rid in vus:
                    continue
                vus.add(rid)
        item = {"t": t, "id": int(ev.get("id", 0) or 0)}
        if rid is not None:
            item["rid"] = rid
        if avec_message:
            item["msg"] = str(ev.get("msg", "") or "")
        out.append(item)
    return out


def mesurer(heures: int = 24) -> dict:
    """Mesure la fenetre et rend le verdict. Leve `MesureImpossible` sinon."""
    brut = _executer_powershell(heures)

    # Un journal illisible doit etre dit. Rendu vide, il produirait un zero
    # indiscernable d'une machine saine -- exactement le defaut que la sonde
    # combat sur le journal Application.
    illisibles = _liste(brut, "journaux_illisibles")
    if illisibles:
        raise MesureImpossible(
            "journal(s) illisible(s) : {0} -- la mesure ne peut pas etre "
            "faite (un zero ici serait un faux zero)".format(
                ", ".join(str(j) for j in illisibles)))

    # Tous les System/26 sont passes a `resumer` : c'est lui qui separe la
    # signature cible des autres codes (mesure po-2025 : 52 en `0xc0000142`
    # + 3 autres sur 55). Filtrer ici les effacerait.
    popups = evenements_de(brut, "popups")
    arrets = evenements_de(brut, "arrets", avec_message=False)
    scm = evenements_de(brut, "scm", avec_message=False)
    erreurs_app = evenements_de(brut, "erreurs")

    verdict = resumer(popups, arrets, erreurs_app, scm)
    verdict["fenetre_heures"] = heures
    return verdict


# --------------------------------------------------------------------------
# Rendu
# --------------------------------------------------------------------------

def rendre_texte(verdict: dict) -> str:
    classes = verdict["classes"]
    lignes = [
        "Famine de session -- mesure sur {h} h".format(h=verdict["fenetre_heures"]),
        "  0xC0000142  System/Id 26 (le bon journal) : {n}".format(
            n=verdict["popup_system_26"]),
        "  System/Id 26 total (autres codes inclus) : {n}{autres}".format(
            n=verdict.get("popup_system_26_total", verdict["popup_system_26"]),
            autres=("  {0}".format(verdict["popup_system_26_autres_codes"])
                    if verdict.get("popup_system_26_autres_codes") else "")),
        "  0xC0000142  Application/Id 1000          : {n}".format(
            n=verdict["popup_application_1000"]),
        "  piege de journal : {etat}".format(
            etat="OUI -- " + verdict["journal_trap_explication"]
            if verdict["journal_trap"] else "non"),
        "  classes : {a} artefact(s) de demontage, {r} episode(s) reel(s), {i} indetermine(s)".format(
            a=classes[CLASSE_ARTEFACT], r=classes[CLASSE_REEL], i=classes[CLASSE_INDETERMINE]),
        "  cascade SCM sur la fenetre : {n} evenement(s) {ids}".format(
            n=verdict["cascade_scm"], ids=verdict["ids_scm"]),
        "  dernier evenement : {t}".format(t=verdict["dernier_popup"] or "aucun"),
    ]
    for ep in verdict["episodes_reels"]:
        lignes.append("    episode reel {t} app={app} delta_arret={d}s".format(
            t=ep["t"], app=ep["app"], d=ep["delta_arret_s"]))
    return "\n".join(lignes)


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(
        description="Mesure la famine de session Windows (0xC0000142) dans le bon journal.")
    parser.add_argument("--hours", type=int, default=24,
                        help="largeur de la fenetre en heures (defaut : 24)")
    parser.add_argument("--json", action="store_true",
                        help="sortie JSON au lieu du rendu texte")
    args = parser.parse_args(argv)

    try:
        verdict = mesurer(args.hours)
    except MesureImpossible as exc:
        # Jamais de zero substitue : une mesure impossible se dit.
        sys.stderr.write("MESURE IMPOSSIBLE : {0}\n".format(exc))
        return 1

    if args.json:
        sys.stdout.write(json.dumps(verdict, indent=2, ensure_ascii=False) + "\n")
    else:
        sys.stdout.write(rendre_texte(verdict) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
