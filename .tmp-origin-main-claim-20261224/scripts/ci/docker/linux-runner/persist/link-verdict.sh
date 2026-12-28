#!/usr/bin/env bash
# Lecteur du verdict de lien facture -- cote WSL (le runner Linux vit dans la
# distro, le contrat publie est un script PowerShell cote hote Windows).
#
# Issue #28916, mesure po-2027 du 27/11 18:02Z : sur un lien facture (partage
# USB du telephone), les runners CI ont tourne ~45 min et consomme 3,6 Go.
# Trois defauts mesures :
#   1. le verdict n'etait rendu qu'AU DEMARRAGE -- jamais reconsulte pendant
#      que le runner tournait ;
#   2. le holder contournait `systemctl disable` en lanconant lui-meme
#      `systemctl start coursia-runner` (hold-runner.ps1:33 et :40) ;
#   3. un verdict BILLED n'arretait rien : un SKIP empeche un lancement, il ne
#      stoppe pas un runner deja en marche.
#
# CE FICHIER EST LE LECTEUR, PAS LE JUGE. Il rend le PREMIER MOT de la ligne
# imprimee par le contrat publie, et un code de sortie qui l'encode :
#
#     UNBILLED   exit 0   le lien n'est pas facture -- travail lourd licite
#     BILLED     exit 3   le lien est facture -- ne pas lancer de travail lourd
#     UNKNOWN    exit 4   la sonde n'a pas repondu -- l'appelant tranche
#
# Contrat roo-extensions : lire le PREMIER MOT et le code, puis garder le
# verdict le plus strict selon BILLED > UNKNOWN > UNBILLED. Une contradiction
# ne doit jamais affaiblir BILLED ; un appel sans mot lisible vaut UNKNOWN.
# Le lecteur jumeau Windows `link-verdict.ps1` applique la meme regle.
#
# Le contrat est APPELE, jamais modifie : rien n'est ecrit cote roo-extensions.
#
# Variables d'environnement :
#   ROO_EXTENSIONS_ROOT        racine Windows du depot roo-extensions
#   ROO_EXTENSIONS_PATH        repli compatible RSM si ROOT absent
#   COURSIA_LINK_BILLED_SCRIPT surcharge directe du chemin vers la sonde
#   COURSIA_LINK_VERDICT_CMD   commande de sonde (surcharge reservee aux tests)
#   WSL_INTEROP               socket d'interoperabilite, FACULTATIF : voir
#                               « PowerShell et interop » ci-dessous
#
# Aucune racine connue ou sonde absente = UNKNOWN (fail-closed). Aucun chemin
# de siege n'est embarque en valeur par defaut.
#
# POWERSHELL ET INTEROP -- trouves par le lecteur, pas declares par le siege
# (mesure po-2027 du 2026-12-20 19:41Z, en unite systemd). Une unite systemd
# n'herite ni du PATH d'un shell ni de WSL_INTEROP ; sous le lecteur d'avant,
# deux de ses preconditions refusaient alors TOUT demarrage, pour une raison
# qui ne disait pas son remede :
#   - powershell.exe absent du PATH de l'unite -> powershell-5.1-missing,
#     alors que l'executable est a son emplacement standard
#     (<disque>:\Windows\System32\WindowsPowerShell\v1.0\) et que l'appel par
#     chemin complet fonctionne ;
#   - WSL_INTEROP absent -> no-interop, alors que WSL retrouve seul son socket
#     quand la variable est absente ou designe un chemin mort (mesure : PSOK
#     rc=0 sans la variable, rc=0 avec un chemin inexistant). Un DOSSIER ne
#     marche pas : WSL_INTEROP=/run/WSL echoue (UtilConnectUnix 535, connect
#     failed 111).
# Le lecteur trouve donc PowerShell lui-meme (PATH, puis emplacement
# standard) et ne refuse plus sur une variable absente : il garde le socket
# herite s'il en est un, prend /run/WSL/1_interop sinon (nom stable, recree
# au boot de la distro), et tente l'appel meme sans socket. Un echec
# d'interop SANS ligne de verdict vaut UNKNOWN reason=no-interop : l'inconnu
# refuse toujours.
set -uo pipefail

# Nom stable du socket d'interop d'une distro WSL (vide hors WSL : les tests
# en sont alors independants).
INTEROP_STABLE="/run/WSL/1_interop"

# La commande injectable n'existe que pour les temoins secs. En production,
# construire le chemin de sonde depuis une racine explicitement fournie.
if [ -n "${COURSIA_LINK_VERDICT_CMD:-}" ]; then
  commande="$COURSIA_LINK_VERDICT_CMD"
  contrat_affiche="test-stub"
else
  if [ -n "${COURSIA_LINK_BILLED_SCRIPT:-}" ]; then
    CONTRAT_WIN="$COURSIA_LINK_BILLED_SCRIPT"
  else
    ROO_ROOT="${ROO_EXTENSIONS_ROOT:-${ROO_EXTENSIONS_PATH:-}}"
    if [ -z "$ROO_ROOT" ]; then
      echo "UNKNOWN reason=probe-dir-missing variable=ROO_EXTENSIONS_ROOT" >&2
      exit 4
    fi
    # Convertir /mnt/<drive>/... en chemin Windows DOS, forme acceptée par -File.
    case "$ROO_ROOT" in
      /mnt/[a-zA-Z]/*)
        drive="$(printf '%s' "$ROO_ROOT" | cut -c6 | tr '[:lower:]' '[:upper:]')"
        rest="$(printf '%s' "$ROO_ROOT" | cut -c8- | tr '/' '\\\\')"
        ROO_ROOT_WIN="${drive}:\\\\${rest}"
        ;;
      *) ROO_ROOT_WIN="$ROO_ROOT" ;;
    esac
    CONTRAT_WIN="${ROO_ROOT_WIN%\\\\}\\\\scripts\\\\monitoring\\\\test-link-billed.ps1"
  fi
  contrat_affiche="$CONTRAT_WIN"
  # PowerShell 5.1 : le PATH d'abord, puis l'emplacement standard de Windows
  # (la casse du dossier varie : /mnt/c/WINDOWS sur ce siege). Un glob sans
  # correspondance reste une chaine litterale, que [ -f ] rejette.
  POWERSHELL_BIN="$(command -v powershell.exe 2>/dev/null || true)"
  if [ -z "$POWERSHELL_BIN" ]; then
    for candidat in /mnt/[a-zA-Z]/[Ww][Ii][Nn][Dd][Oo][Ww][Ss]/[Ss]ystem32/WindowsPowerShell/v1.0/powershell.exe; do
      if [ -f "$candidat" ]; then POWERSHELL_BIN="$candidat"; break; fi
    done
  fi
  if [ -z "$POWERSHELL_BIN" ]; then
    echo "UNKNOWN reason=powershell-5.1-missing contract=$CONTRAT_WIN" >&2
    exit 4
  fi
  commande="$POWERSHELL_BIN -NoProfile -ExecutionPolicy Bypass -File '$CONTRAT_WIN'"

  # Socket d'interop : l'herite s'il EN EST UN (un fichier qui n'est pas un
  # socket, comme le dossier /run/WSL, fait echouer l'appel), sinon le nom
  # stable, sinon aucun -- et l'appel est tente quand meme.
  if [ -n "${WSL_INTEROP:-}" ] && [ -S "$WSL_INTEROP" ]; then
    :
  elif [ -S "$INTEROP_STABLE" ]; then
    WSL_INTEROP="$INTEROP_STABLE"
    export WSL_INTEROP
  else
    unset WSL_INTEROP
  fi
fi

appeler() {
  sortie="$(bash -c "$commande" 2>&1)"
  code=$?
}
pas_de_verdict() {
  ! printf '%s\n' "$sortie" | grep -qiE '^(UNBILLED|BILLED|UNKNOWN)([[:space:]]|$)'
}
echec_interop() {
  pas_de_verdict && printf '%s\n' "$sortie" | grep -iEq 'UtilConnectUnix|connect failed|WSL_INTEROP'
}

appeler
# Un socket herite peut etre MORT (celui d'une session wsl.exe termee) : le
# fichier existe, la connexion echoue. UN seul changement de socket, puis
# UNKNOWN -- jamais une boucle de relance.
if echec_interop; then
  if [ -n "${WSL_INTEROP:-}" ]; then
    unset WSL_INTEROP
    appeler
  elif [ -S "$INTEROP_STABLE" ]; then
    WSL_INTEROP="$INTEROP_STABLE"
    export WSL_INTEROP
    appeler
  fi
fi
if echec_interop; then
  echo "UNKNOWN reason=no-interop contract=$contrat_affiche" >&2
  exit 4
fi

# stdout ET stderr sont conserves pour détecter l'erreur de -File absent. Le
# contrat affiche alors une erreur localisée avant sa bannière ; certaines
# versions rendent rc=0 malgré cet échec, donc l'appel reste UNKNOWN.
# PowerShell localise le diagnostic d'un fichier -File absent. Rejeter les
# messages d'invocation avant de chercher le premier mot ; rc peut être 0.
if printf '%s' "$sortie" | grep -Eiq '(-File.*(n.existe|does not exist|not exist)|argument.*(-File|paramètre)|cannot find.*(path|file))'; then
  echo "UNKNOWN reason=contract-script-missing contract=$contrat_affiche" >&2
  exit 4
fi
case "$code" in 0|3|4) ;; *) code=4 ;; esac

# Lire la PREMIERE LIGNE dont le premier mot est un VERDICT reconnu.
#
# Les lignes qui la precedent ne sont PAS des verdicts : banniere de demarrage
# de powershell.exe, avertissement CIM sur stderr, trace de module. Le
# contrat publie fait `. $helper` (link-qualification.ps1) sous
# `$ErrorActionPreference='Continue'` puis appelle Get-NetAdapter : toute
# ligne non bloquante emise par l'helper precede le verdict sur la sortie
# fusionnee.
#
# Le lecteur jumeau Windows (link-verdict.ps1, ligne 77) filtre deja ces
# lignes par le MEME motif. Les deux lecteurs doivent appliquer la MEME regle :
# sinon un avertissement fait tomber un BILLED en UNKNOWN -- et sur la veille
# UNKNOWN signifie « le runner continue », soit un chemin SILENCIEUX vers la
# fuite que ce dispositif ferme (defaut mesure #28916).
ligne="$(printf '%s\n' "$sortie" | grep -iE '^(UNBILLED|BILLED|UNKNOWN)([[:space:]]|$)' | head -1)"

if [ -z "$ligne" ]; then
  echo "UNKNOWN reason=no-verdict-line contract=$contrat_affiche" >&2
  exit 4
fi

mot="$(printf '%s' "$ligne" | awk '{print toupper($1)}')"
reste="$(printf '%s' "$ligne" | awk '{$1=""; sub(/^[[:space:]]+/, ""); print}')"
case "$mot" in
  UNBILLED|BILLED|UNKNOWN) ;;
  *) echo "UNKNOWN reason=unexpected-verdict word=$mot contract=$contrat_affiche" >&2; exit 4 ;;
esac

# Fold the two channels conservatively: the strictest evidence wins. A higher
# return code can never downgrade BILLED; a recognized word can never be
# overridden by an apparently more permissive code.
case "$mot:$code" in
  BILLED:0|BILLED:3|BILLED:4) verdict=BILLED ;;
  UNKNOWN:0|UNKNOWN:3|UNKNOWN:4) verdict=UNKNOWN ;;
  UNBILLED:0) verdict=UNBILLED ;;
  UNBILLED:3) verdict=BILLED ;;
  UNBILLED:4) verdict=UNKNOWN ;;
  *) verdict=UNKNOWN ;;
esac
[ -n "$reste" ] || reste="reason=contract-output"
echo "$verdict $reste"
case "$verdict" in
  UNBILLED) exit 0 ;;
  BILLED) exit 3 ;;
  *) exit 4 ;;
esac
