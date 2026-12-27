#!/usr/bin/env bash
# Harnais du GARDE DE LIEU (site courant) -- issue #28916, tranche « detection
# du lieu ».
#
# LA DEMANDE (owner, 06/12 22:28Z, relayee par po-2027) : « On est sur le wifi
# de Paris, l'IP doit pouvoir etre detectee. C'est quand on est a Cachan qu'il
# faut limiter le traffic. » Le garde de lien facture repond a une question
# de COUT ; ce harnais verifie la question de LIEU.
#
# CE QUE CE HARNAIS EMPECHE : un holder qui demarre le service sur un site
# limite. Le signal de lieu ne peut QUE DURCIR la decision -- un site
# `limit` fait refuser le demarrage. L'inverse est aussi vrai, et il est
# verifie : un site inconnu (aucun signal exploitable) n'interdit rien,
# parce qu'une panne d'un service externe de geolocalisation ne doit pas
# arreter la CI d'un siege qui n'est pas sur un site limite. Le verdict du
# LIEN, lui, reste fail-closed : il protege un budget.
#
# LES CAS COUVERTS ICI, tous en dry-run :
#   cas 1 -- le lecteur de lieu : table absente -> UNKNOWN ;
#   cas 2 -- IP publique d'un site limite -> LIMITED ;
#   cas 3 -- profil reseau d'un site limite -> LIMITED ;
#   cas 4 -- CONTROLE : site autorise -> UNLIMITED ;
#   cas 5 -- signaux presents, aucun site -> UNLIMITED (site non liste = autorise) ;
#   cas 6 -- aucun signal -> UNKNOWN ;
#   cas 7 -- le holder REFUSE de demarrer sur un site LIMITED ;
#   cas 8 -- CONTROLE : sur un site UNLIMITED, le holder demarre ;
#   cas 9 -- un lecteur de site absent n'arrete pas le holder (site inconnu) ;
#   cas 10 -- TEMOIN NEGATIF : le holder d'avant ce correctif demarre sur un
#             site LIMITED -- sans ce cas, le cas 7 ne prouverait rien.
#
# Aucun service reel n'est arrete, aucune unite n'est demarree : le wsl.exe
# est un STUB local qui note son appel, le contrat publie est un STUB local.
#
# Usage : bash scripts/ci/docker/linux-runner/persist/test_link_site_guard.sh
# Sortie : "N PASS / M FAIL / K SKIP", rc=0 si M==0.
set -uo pipefail

ICI="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

# --- CHEMINS WINDOWS ------------------------------------------------------
# Sous WSL, powershell.exe ne resout pas les chemins Linux : les chemins
# transmis (-File, et les variables d'environnement posees) sont convertis
# par wslpath/cygpath. Sous Git Bash, ces chemins sont deja des chemins
# Windows : la conversion est un no-op.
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

# WSL ne transmet une variable a un processus Windows que si elle est nommee
# dans WSLENV (mesure po-2023 du 03/12). Les valeurs ci-dessous sont deja des
# chemins Windows : le mode /w les transmet sans les retraduire.
export WSLENV="${WSLENV:-}"
if command -v wslpath >/dev/null 2>&1 && [ -n "${WSL_DISTRO_NAME:-}" ]; then
  stub_vars="COURSIA_LINK_VERDICT_PS1/w:COURSIA_LINK_SITE_PS1/w:COURSIA_LINK_SITE_POLICY/w:COURSIA_LINK_PUBLIC_IP/w:COURSIA_LINK_NETWORK_PROFILES/w:COURSIA_WSL_EXE/w:COURSIA_HOLDER_LOG/w:COURSIA_FAKE_WSL_LOG/w"
  WSLENV="${WSLENV:+$WSLENV:}$stub_vars"
fi

: >"$TMP/pass"; : >"$TMP/fail"; : >"$TMP/skip"
ok() { echo "$1" >>"$TMP/pass"; echo "  PASS $1"; }
ko() { echo "$1" >>"$TMP/fail"; echo "  FAIL $1"; }
skip() { echo "$1" >>"$TMP/skip"; echo "  SKIP $1"; }

POWERSHELL=""
for candidat in powershell.exe pwsh; do
  if command -v "$candidat" >/dev/null 2>&1; then POWERSHELL="$candidat"; break; fi
done

# --- TABLE DE SITES DE TEST ----------------------------------------------
cat >"$TMP/policy.json" <<'EOF'
{
  "version": 1,
  "sites": [
    {
      "id": "site-limite",
      "action": "limit",
      "public_ip_prefixes": ["203.0.113."],
      "network_profiles": ["*test-partage*"]
    },
    {
      "id": "site-autorise",
      "action": "allow",
      "public_ip_prefixes": ["198.51.100."],
      "network_profiles": ["*test-maison*"]
    }
  ]
}
EOF

# --- CAS 1 A 6 : LE LECTEUR DE LIEU ---------------------------------------
if [ -z "$POWERSHELL" ]; then
  skip "cas 1-6 -- aucun PowerShell sur cette machine"
else
  echo "cas 1-6 -- le lecteur de lieu rend le bon mot et le bon code"

  # cas 1 : table absente -> UNKNOWN
  sortie="$(COURSIA_LINK_SITE_POLICY="$TMP_W/absent.json" \
    "$POWERSHELL" -NoProfile -ExecutionPolicy Bypass -File "$ICI_W/link-site.ps1" -NoNetworkProbe 2>&1)"
  code=$?
  if [ "$code" -ne 4 ] || ! printf '%s' "$sortie" | grep -q '^UNKNOWN'; then
    ko "cas 1 table absente -> UNKNOWN (code attendu 4, obtenu $code ; sortie : $sortie)"
  else
    ok "cas 1 table absente -> UNKNOWN"
  fi

  # cas 2 : IP publique d'un site limite -> LIMITED
  sortie="$(COURSIA_LINK_SITE_POLICY="$TMP_W/policy.json" COURSIA_LINK_PUBLIC_IP="203.0.113.7" \
    "$POWERSHELL" -NoProfile -ExecutionPolicy Bypass -File "$ICI_W/link-site.ps1" -NoNetworkProbe 2>&1)"
  code=$?
  if [ "$code" -ne 3 ] || ! printf '%s' "$sortie" | grep -q '^LIMITED'; then
    ko "cas 2 IP publique d'un site limite -> LIMITED (code attendu 3, obtenu $code ; sortie : $sortie)"
  else
    ok "cas 2 IP publique d'un site limite -> LIMITED"
  fi

  # cas 3 : profil reseau d'un site limite -> LIMITED
  sortie="$(COURSIA_LINK_SITE_POLICY="$TMP_W/policy.json" COURSIA_LINK_NETWORK_PROFILES="test-partage-4G" \
    "$POWERSHELL" -NoProfile -ExecutionPolicy Bypass -File "$ICI_W/link-site.ps1" -NoNetworkProbe 2>&1)"
  code=$?
  if [ "$code" -ne 3 ] || ! printf '%s' "$sortie" | grep -q '^LIMITED'; then
    ko "cas 3 profil reseau d'un site limite -> LIMITED (code attendu 3, obtenu $code ; sortie : $sortie)"
  else
    ok "cas 3 profil reseau d'un site limite -> LIMITED"
  fi

  # cas 4 : CONTROLE -- site autorise -> UNLIMITED
  sortie="$(COURSIA_LINK_SITE_POLICY="$TMP_W/policy.json" COURSIA_LINK_PUBLIC_IP="198.51.100.9" \
    "$POWERSHELL" -NoProfile -ExecutionPolicy Bypass -File "$ICI_W/link-site.ps1" -NoNetworkProbe 2>&1)"
  code=$?
  if [ "$code" -ne 0 ] || ! printf '%s' "$sortie" | grep -q '^UNLIMITED'; then
    ko "cas 4 CONTROLE site autorise -> UNLIMITED (code attendu 0, obtenu $code ; sortie : $sortie)"
  else
    ok "cas 4 CONTROLE site autorise -> UNLIMITED"
  fi

  # cas 5 : signaux presents, aucun site liste -> UNLIMITED
  sortie="$(COURSIA_LINK_SITE_POLICY="$TMP_W/policy.json" COURSIA_LINK_PUBLIC_IP="192.0.2.44" \
    "$POWERSHELL" -NoProfile -ExecutionPolicy Bypass -File "$ICI_W/link-site.ps1" -NoNetworkProbe 2>&1)"
  code=$?
  if [ "$code" -ne 0 ] || ! printf '%s' "$sortie" | grep -q '^UNLIMITED'; then
    ko "cas 5 site non liste -> UNLIMITED (code attendu 0, obtenu $code ; sortie : $sortie)"
  else
    ok "cas 5 site non liste -> UNLIMITED"
  fi

  # cas 6 : aucun signal exploitable -> UNKNOWN
  sortie="$(COURSIA_LINK_SITE_POLICY="$TMP_W/policy.json" \
    env -u COURSIA_LINK_PUBLIC_IP -u COURSIA_LINK_NETWORK_PROFILES \
    "$POWERSHELL" -NoProfile -ExecutionPolicy Bypass -File "$ICI_W/link-site.ps1" -NoNetworkProbe 2>&1)"
  code=$?
  if [ "$code" -ne 4 ] || ! printf '%s' "$sortie" | grep -q '^UNKNOWN'; then
    ko "cas 6 aucun signal -> UNKNOWN (code attendu 4, obtenu $code ; sortie : $sortie)"
  else
    ok "cas 6 aucun signal -> UNKNOWN"
  fi
fi

# --- CAS 7 A 10 : LE HOLDER ----------------------------------------------
if [ -z "$POWERSHELL" ]; then
  skip "cas 7-10 -- aucun PowerShell sur cette machine"
else
  echo "cas 7-10 -- le holder respecte le verdict de lieu"

  # Contrat de lien STUB : UNBILLED (le garde de lien laisse passer).
  cat >"$TMP/contrat-unbilled.ps1" <<'EOF'
Write-Output "UNBILLED reason=adapter=test cost=Unrestricted"
exit 0
EOF

  # wsl.exe STUB : il note qu'on l'a appele, sans lancer de distro.
  printf '@echo off\r\necho START CALLED %%*>> "%%COURSIA_FAKE_WSL_LOG%%"\r\nexit /b 0\r\n' >"$TMP/wsl-stub.cmd"

  : >"$TMP/wsl.log"
  COURSIA_LINK_VERDICT_PS1="$TMP_W/contrat-unbilled.ps1" \
  COURSIA_LINK_SITE_PS1="$ICI_W/link-site.ps1" \
  COURSIA_LINK_SITE_POLICY="$TMP_W/policy.json" \
  COURSIA_LINK_PUBLIC_IP="203.0.113.7" \
  COURSIA_WSL_EXE="$TMP_W/wsl-stub.cmd" \
  COURSIA_HOLDER_LOG="$TMP_W/holder.log" \
  COURSIA_FAKE_WSL_LOG="$TMP_W/wsl.log" \
    "$POWERSHELL" -NoProfile -ExecutionPolicy Bypass -File "$ICI_W/hold-runner.ps1" \
    -Distro coursia-link-site-test >"$TMP/holder-limited.out" 2>&1
  code=$?
  if [ -s "$TMP/wsl.log" ]; then
    ko "cas 7 site LIMITED -> le holder ne lance PAS le service (wsl stub appele : $(cat "$TMP/wsl.log"))"
  elif [ "$code" -ne 3 ]; then
    ko "cas 7 site LIMITED -> refus avec code 3 (code obtenu $code ; sortie : $(cat "$TMP/holder-limited.out"))"
  else
    ok "cas 7 site LIMITED -> le holder ne lance pas le service (code 3, wsl stub jamais appele)"
  fi

  # cas 8 : CONTROLE -- site autorise, le holder demarre.
  : >"$TMP/wsl.log"
  COURSIA_LINK_VERDICT_PS1="$TMP_W/contrat-unbilled.ps1" \
  COURSIA_LINK_SITE_PS1="$ICI_W/link-site.ps1" \
  COURSIA_LINK_SITE_POLICY="$TMP_W/policy.json" \
  COURSIA_LINK_PUBLIC_IP="198.51.100.9" \
  COURSIA_WSL_EXE="$TMP_W/wsl-stub.cmd" \
  COURSIA_HOLDER_LOG="$TMP_W/holder.log" \
  COURSIA_FAKE_WSL_LOG="$TMP_W/wsl.log" \
    "$POWERSHELL" -NoProfile -ExecutionPolicy Bypass -File "$ICI_W/hold-runner.ps1" \
    -Distro coursia-link-site-test >"$TMP/holder-allowed.out" 2>&1
  if [ ! -s "$TMP/wsl.log" ]; then
    ko "cas 8 CONTROLE site UNLIMITED -> le holder lance le service (rien dans le stub wsl ; sortie : $(cat "$TMP/holder-allowed.out"))"
  else
    ok "cas 8 CONTROLE site UNLIMITED -> le holder lance le service (stub wsl appele)"
  fi

  # cas 9 : lecteur de site ABSENT -> site inconnu -> le holder demarre quand
  # meme (l'inconnu ne bloque pas : le verdict de lien reste le juge).
  : >"$TMP/wsl.log"
  COURSIA_LINK_VERDICT_PS1="$TMP_W/contrat-unbilled.ps1" \
  COURSIA_LINK_SITE_PS1="$TMP_W/lecteur-absent.ps1" \
  COURSIA_LINK_SITE_POLICY="$TMP_W/policy.json" \
  COURSIA_LINK_PUBLIC_IP="203.0.113.7" \
  COURSIA_WSL_EXE="$TMP_W/wsl-stub.cmd" \
  COURSIA_HOLDER_LOG="$TMP_W/holder.log" \
  COURSIA_FAKE_WSL_LOG="$TMP_W/wsl.log" \
    "$POWERSHELL" -NoProfile -ExecutionPolicy Bypass -File "$ICI_W/hold-runner.ps1" \
    -Distro coursia-link-site-test >"$TMP/holder-unknown.out" 2>&1
  if [ ! -s "$TMP/wsl.log" ]; then
    ko "cas 9 lecteur de site absent -> le holder demarre quand meme (rien dans le stub wsl ; sortie : $(cat "$TMP/holder-unknown.out"))"
  else
    ok "cas 9 lecteur de site absent -> le holder demarre quand meme (site inconnu)"
  fi

  # cas 10 : TEMOIN NEGATIF -- le holder D'AVANT ce correctif demarre sur un
  # site LIMITED. Sans ce cas, le cas 7 pourrait etre vert pour une mauvaise
  # raison (un holder qui ne consulte rien).
  # La source est EPINGLEE au commit de base de la branche (le holder qui
  # portait le garde de lien mais pas encore le garde de lieu) : si l'objet
  # n'est pas la, le cas est SKIP, jamais un faux vert.
  ref_avant='87edf19ef96a89b496ed870cebea27e688abc127'
  if git -C "$ICI" cat-file -e "$ref_avant:scripts/ci/docker/linux-runner/persist/hold-runner.ps1" 2>/dev/null; then
    git -C "$ICI" show "$ref_avant:scripts/ci/docker/linux-runner/persist/hold-runner.ps1" >"$TMP/holder-avant.ps1"
    : >"$TMP/wsl.log"
    COURSIA_LINK_VERDICT_PS1="$TMP_W/contrat-unbilled.ps1" \
    COURSIA_LINK_SITE_PS1="$ICI_W/link-site.ps1" \
    COURSIA_LINK_SITE_POLICY="$TMP_W/policy.json" \
    COURSIA_LINK_PUBLIC_IP="203.0.113.7" \
    COURSIA_WSL_EXE="$TMP_W/wsl-stub.cmd" \
    COURSIA_HOLDER_LOG="$TMP_W/holder.log" \
    COURSIA_FAKE_WSL_LOG="$TMP_W/wsl.log" \
      "$POWERSHELL" -NoProfile -ExecutionPolicy Bypass -File "$TMP_W/holder-avant.ps1" \
      -Distro coursia-link-site-test >"$TMP/holder-avant.out" 2>&1
    if [ ! -s "$TMP/wsl.log" ]; then
      ko "cas 10 TEMOIN NEGATIF -> le holder d'avant le correctif lance bien le service sur un site LIMITED (le cas 7 ne prouve rien)"
    else
      ok "cas 10 TEMOIN NEGATIF -> le holder d'avant le correctif lance le service sur un site LIMITED (le cas 7 discrimine)"
    fi
  else
    skip "cas 10 temoin negatif : version d'avant le correctif introuvable ($ref_avant absent)"
  fi
fi

# --- BILAN ----------------------------------------------------------------
passes=$(wc -l <"$TMP/pass" | tr -d ' ')
echecs=$(wc -l <"$TMP/fail" | tr -d ' ')
skips=$(wc -l <"$TMP/skip" | tr -d ' ')
echo "$passes PASS / $echecs FAIL / $skips SKIP"
[ "$echecs" -eq 0 ] || exit 1
exit 0
