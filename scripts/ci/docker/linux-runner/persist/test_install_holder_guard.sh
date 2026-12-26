#!/usr/bin/env bash
# Harnais de l'INSTALLATEUR du garde de lien facture (issue #28916).
#
# LE DEFAULT QUE CE HARNAIS EMPECHE (mesure du 04/12 sur l'issue #28916) :
# les holders VIVANTS des sieges (po-2027, po-2028, po-2023) ne consultent
# pas le verdict du lien ; le lecteur link-verdict.ps1 n'est pas depose a
# cote d'eux, et la racine de la sonde publiee n'est posee nulle part. Un
# holder corrige depose SANS racine de sonde rend UNKNOWN a la lecture, et
# UNKNOWN refuse le demarrage : le runner resterait arrete pour une raison
# invisible (deja observe en service sur po-2023).
#
# CE QUE CET INSTALLATEUR DOIT PROUVER :
#   cas 1 -- DRY-RUN : rien n'est ecrit (le plan est affiche) ;
#   cas 2 -- APPLY : le holder, le lecteur, le lecteur de lieu, la table de
#            sites et la racine de sonde sont poses, et l'existant est
#            sauvegarde ;
#   cas 3 -- REFUS : un holder source qui ne consulte PAS le verdict est
#            refuse (rc 2) et rien n'est ecrit -- une pose sans garde est un
#            echec, pas un succes muet ;
#   cas 4 -- le holder pose consulte bien le verdict de lien ET le verdict
#            de lieu ;
#   cas 5 -- la chaine complete : avec la racine posee et un contrat STUB,
#            le lecteur pose rend un verdict exploitable ;
#   cas 6 -- sans racine posee, le lecteur pose rend UNKNOWN (fail-closed) :
#            la racine est bien la piece qui manquait.
#
# Aucun service reel n'est arrete, aucune unite n'est demarree : le contrat
# publie est un STUB local. L'installateur ne touche ni WSL, ni systemd,
# ni aucune machine autre que celle sur laquelle il est execute.
#
# Usage : bash scripts/ci/docker/linux-runner/persist/test_install_holder_guard.sh
# Sortie : "N PASS / M FAIL / K SKIP", rc=0 si M==0.
set -uo pipefail

ICI="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

vers_windows() {
  local p="$1"
  if command -v wslpath >/dev/null 2>&1 && [ -n "${WSL_DISTRO_NAME:-}" ]; then
    wslpath -w "$p"
  elif command -v cygpath >/dev/null 2>&1; then
    cygpath -w "$p"
  else
    echo "$p"
  fi
}
ICI_W="$(vers_windows "$ICI")"
TMP_W="$(vers_windows "$TMP")"

export WSLENV="${WSLENV:-}"
if command -v wslpath >/dev/null 2>&1 && [ -n "${WSL_DISTRO_NAME:-}" ]; then
  WSLENV="${WSLENV:+$WSLENV:COURSIA_LINK_PROBE_ROOT/w}"
fi

: >"$TMP/pass"; : >"$TMP/fail"; : >"$TMP/skip"
ok() { echo "$1" >>"$TMP/pass"; echo "  PASS $1"; }
ko() { echo "$1" >>"$TMP/fail"; echo "  FAIL $1"; }
skip() { echo "$1" >>"$TMP/skip"; echo "  SKIP $1"; }

POWERSHELL=""
for candidat in powershell.exe pwsh; do
  if command -v "$candidat" >/dev/null 2>&1; then POWERSHELL="$candidat"; break; fi
done

if [ -z "$POWERSHELL" ]; then
  skip "installateur du garde : aucun PowerShell sur cette machine"
else
  echo "installateur du garde -- le chemin de deploiement est complet et refuse les poses sans garde"

  # Contrat publie STUB : imite la premiere ligne et le code de sortie.
  mkdir -p "$TMP/roo-root/scripts/monitoring"
  cat >"$TMP/roo-root/scripts/monitoring/test-link-billed.ps1" <<'EOF'
Write-Output "UNBILLED reason=adapter=test cost=Unrestricted"
exit 0
EOF

  # --- CAS 1 : DRY-RUN, RIEN N'EST ECRIT ----------------------------------
  mkdir -p "$TMP/cible-dry"
  sortie="$("$POWERSHELL" -NoProfile -ExecutionPolicy Bypass -File "$ICI_W/install-holder-guard.ps1" \
    -Seat po-2027 -TargetDir "$TMP_W/cible-dry" -HolderName hold-myia-po-2027.ps1 \
    -ProbeRoot "$TMP_W/roo-root" 2>&1)"
  code=$?
  if [ "$code" -ne 0 ]; then
    ko "cas 1 DRY-RUN -> rc 0 (obtenu $code ; sortie : $sortie)"
  elif [ -n "$(ls -A "$TMP/cible-dry" 2>/dev/null)" ]; then
    ko "cas 1 DRY-RUN -> rien n'est ecrit (contenu : $(ls -A "$TMP/cible-dry"))"
  elif ! printf '%s' "$sortie" | grep -q 'DRY-RUN'; then
    ko "cas 1 DRY-RUN -> le plan est affiche (sortie : $sortie)"
  else
    ok "cas 1 DRY-RUN -> rien n'est ecrit, le plan est affiche"
  fi

  # --- CAS 2 : APPLY, POSE COMPLETE ET SAUVEGARDE -------------------------
  # Un holder ancien est deja en place : il doit etre sauvegarde.
  mkdir -p "$TMP/cible"
  printf 'holder ancien sans garde\n' >"$TMP/cible/hold-myia-po-2027.ps1"
  sortie="$("$POWERSHELL" -NoProfile -ExecutionPolicy Bypass -File "$ICI_W/install-holder-guard.ps1" \
    -Seat po-2027 -TargetDir "$TMP_W/cible" -HolderName hold-myia-po-2027.ps1 \
    -ProbeRoot "$TMP_W/roo-root" -Apply 2>&1)"
  code=$?
  manque=""
  for f in hold-myia-po-2027.ps1 link-verdict.ps1 link-site.ps1 link-site-policy.json link-probe-root.txt; do
    [ -f "$TMP/cible/$f" ] || manque="$manque $f"
  done
  if [ "$code" -ne 0 ]; then
    ko "cas 2 APPLY -> rc 0 (obtenu $code ; sortie : $sortie)"
  elif [ -n "$manque" ]; then
    ko "cas 2 APPLY -> fichiers non poses :$manque"
  elif [ -z "$(ls "$TMP"/cible/*.bak-* 2>/dev/null)" ]; then
    ko "cas 2 APPLY -> l'existant n'a pas ete sauvegarde (sortie : $sortie)"
  else
    ok "cas 2 APPLY -> holder, lecteurs, table et racine poses ; existant sauvegarde"
  fi

  # --- CAS 3 : REFUS SUR UN HOLDER SANS GARDE ------------------------------
  # Les sources sont resolues par le script lui-meme (dossier ou il se trouve)
  # : pour obtenir un holder SANS garde, on recopie le dossier dans un
  # repertoire temporaire et on y remplace le holder par un holder nu.
  mkdir -p "$TMP/persist-sans-garde"
  for f in install-holder-guard.ps1 link-verdict.ps1 link-site.ps1 link-site-policy.json; do
    cp "$ICI/$f" "$TMP/persist-sans-garde/$f"
  done
  printf '# holder ancien : il lance systemctl sans consulter le verdict\nWrite-Output "holder ancien"\n' \
    >"$TMP/persist-sans-garde/hold-runner.ps1"
  mkdir -p "$TMP/cible-refus"
  sortie="$("$POWERSHELL" -NoProfile -ExecutionPolicy Bypass -File "$TMP_W/persist-sans-garde/install-holder-guard.ps1" \
    -Seat po-2027 -TargetDir "$TMP_W/cible-refus" -HolderName hold-myia-po-2027.ps1 \
    -ProbeRoot "$TMP_W/roo-root" -Apply 2>&1)"
  code=$?
  if [ "$code" -ne 2 ]; then
    ko "cas 3 holder sans garde -> refus (rc attendu 2, obtenu $code ; sortie : $sortie)"
  elif [ -n "$(ls -A "$TMP/cible-refus" 2>/dev/null)" ]; then
    ko "cas 3 holder sans garde -> rien n'est ecrit (contenu : $(ls -A "$TMP/cible-refus"))"
  elif ! printf '%s' "$sortie" | grep -q 'REFUS'; then
    ko "cas 3 holder sans garde -> le motif REFUS est affiche (sortie : $sortie)"
  else
    ok "cas 3 holder sans garde -> refus (rc 2), rien n'est ecrit"
  fi

  # --- CAS 4 : LE HOLDER POSE CONSULTE LES DEUX VERDICTS ------------------
  pose="$(cat "$TMP/cible/hold-myia-po-2027.ps1" 2>/dev/null)"
  if ! printf '%s' "$pose" | grep -q 'Get-LinkVerdict'; then
    ko "cas 4 le holder pose consulte le verdict de lien"
  elif ! printf '%s' "$pose" | grep -q 'Get-SiteVerdict'; then
    ko "cas 4 le holder pose consulte le verdict de lieu"
  else
    ok "cas 4 le holder pose consulte le verdict de lien ET le verdict de lieu"
  fi

  # --- CAS 5 : LA CHAINE COMPLETE (racine posee + contrat STUB) ------------
  sortie="$("$POWERSHELL" -NoProfile -ExecutionPolicy Bypass -File "$TMP_W/cible/link-verdict.ps1" 2>&1)"
  code=$?
  if [ "$code" -ne 0 ] || ! printf '%s' "$sortie" | grep -q '^UNBILLED'; then
    ko "cas 5 racine posee + contrat STUB -> UNBILLED (code attendu 0, obtenu $code ; sortie : $sortie)"
  else
    ok "cas 5 racine posee + contrat STUB -> UNBILLED (la chaine est complete)"
  fi

  # --- CAS 6 : SANS RACINE POSEE, LE LECTEUR REFUSE (fail-closed) ---------
  mkdir -p "$TMP/cible-sans-racine"
  "$POWERSHELL" -NoProfile -ExecutionPolicy Bypass -File "$ICI_W/install-holder-guard.ps1" \
    -Seat po-2027 -TargetDir "$TMP_W/cible-sans-racine" -HolderName hold-myia-po-2027.ps1 \
    -Apply >"$TMP/instal-sans-racine.out" 2>&1
  sortie="$("$POWERSHELL" -NoProfile -ExecutionPolicy Bypass -File "$TMP_W/cible-sans-racine/link-verdict.ps1" 2>&1)"
  code=$?
  if [ "$code" -ne 4 ] || ! printf '%s' "$sortie" | grep -q 'UNKNOWN'; then
    ko "cas 6 sans racine posee -> UNKNOWN fail-closed (code attendu 4, obtenu $code ; sortie : $sortie)"
  else
    ok "cas 6 sans racine posee -> UNKNOWN fail-closed (la racine est la piece qui manquait)"
  fi
fi

passes=$(wc -l <"$TMP/pass" | tr -d ' ')
echecs=$(wc -l <"$TMP/fail" | tr -d ' ')
skips=$(wc -l <"$TMP/skip" | tr -d ' ')
echo "$passes PASS / $echecs FAIL / $skips SKIP"
[ "$echecs" -eq 0 ] || exit 1
exit 0
