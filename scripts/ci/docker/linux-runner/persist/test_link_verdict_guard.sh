#!/usr/bin/env bash
# Harnais du GARDE DE LIEN FACTURE (#28916).
#
# LE DEFAULT QUE CE HARNAIS EMPECHE (mesure po-2027, 27/11 18:02Z) : sur un
# lien facture (partage USB du telephone), les runners CI ont tourne environ
# 45 min et consomme 3,6 Go -- debit hote 52,23 MiB/min, RX 2 859,4 MiB a
# 17:50:16Z puis 3 589,2 MiB a 17:56:31Z. Trois defauts distincts :
#   1. le verdict n'etait rendu qu'AU DEMARRAGE (branche LAUNCH prise deux
#      fois a 17:06:53Z, 86 s apres le boot) ; le test rendait BILLED a 17:46Z
#      puis 17:59Z sans que personne le relise ;
#   2. le holder contournait `systemctl disable` : hold-runner.ps1 lance
#      lui-meme `systemctl start coursia-runner` (lignes 33 et 40) ;
#   3. un verdict BILLED n'arretait rien : un SKIP empeche un lancement, il
#      ne stoppe pas un runner deja en marche.
#
# LES CAS COUVERTS ICI, tous en dry-run :
#   cas 1 -- le lancement est REFUSE sur un verdict BILLED (et sur UNKNOWN) ;
#   cas 2 -- la veille, deja en route, ARRETE l'unite et sa slice quand le
#            verdict bascule en BILLED ;
#   cas 3 -- le holder respecte le verdict : sur BILLED, il ne lance pas le
#            service (le stub wsl n'est pas appele) ;
#   cas 4 -- le lanceur (link-guard-boot.sh) est fail-closed : sans les
#            organes il refuse (exit 4) ; avec eux il laisse passer ;
#   cas 5 -- le bloc de la porte est present dans les SIX copies de wrapper
#            de la flotte, et sa condition est INDEPENDANTE de l'argument :
#            avec un nombre de slots (14, comme sur ai-01) le lanceur est
#            appele, avec `stop` il ne l'est pas.
#   cas 1k-1n -- PowerShell et socket d'interop TROUVES par le lecteur (PATH
#            sans PowerShell, WSL_INTEROP absent / mort / dossier) : la porte
#            ne refuse plus un demarrage pour une variable absente ;
#   cas 6 -- le PATH restreint du wrapper po-2027 garde le dossier de
#            Windows PowerShell 5.1 (#33203) : sans lui, porte et veille
#            rendent powershell-5.1-missing et aucun runner ne redemarre,
#            meme sur lien UNBILLED.
#
# Chaque cas a un CONTROLE : une variante qui doit passer. Un garde qui
# refuse tout ne prouverait rien -- c'est ce que le harnais reproche aux
# autres (le cas « aucun superviseur vivant » du harnais de sentinelle).
#
# Aucun service reel n'est arrete, aucune unite n'est demarree, aucun contrat
# publie n'est appele : la sonde est un STUB local, le wsl.exe est un STUB
# local, et le systeme n'est jamais sollicite.
#
# Usage : bash scripts/ci/docker/linux-runner/persist/test_link_verdict_guard.sh
# Sortie : "N PASS / M FAIL / K SKIP", rc=0 si M==0.
set -uo pipefail

ICI="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

# --- CHEMINS WINDOWS POUR LE CAS 3 (holder, powershell.exe) ------------------
# Sous WSL, le cas 3 appelle powershell.exe (Windows PowerShell 5.1), qui ne
# resout PAS les chemins Linux : -File /mnt/d/.../link-verdict.ps1 echoue avec
# « L'argument ... du parametre -File n'existe pas » (rejeu du siege WSL,
# 30/11 : 25 PASS / 7 FAIL). Les chemins transmis a powershell.exe (-File, et
# les variables COURSIA_LINK_BILLED_SCRIPT / COURSIA_WSL_EXE /
# COURSIA_HOLDER_LOG / COURSIA_FAKE_WSL_LOG) sont donc convertis par
# wslpath -w. Un /tmp de WSL devient ainsi un chemin UNC (\\wsl.localhost\...),
# que PowerShell 5.1 lit et execute avec -File (verifie : les .ps1 UNC
# s'executent) -- MAIS PAS avec Start-Process -PassThru sur un .cmd : voir le
# bloc STUB_DIR ci-dessous.
# Convertir les chemins ne suffit PAS : WSL ne transmet une variable a un
# processus Windows que si elle est nommee dans WSLENV. Mesure po-2023 du
# 2026-12-03 sur ce siege (trois appels a powershell.exe) :
#   VAR=x powershell.exe ... -> $env:VAR vide (prefixe de commande inerte)
#   export VAR=x ; powershell.exe ... -> $env:VAR vide (export inerte)
#   VAR=x WSLENV=VAR powershell.exe ... -> $env:VAR = x
# Sans WSLENV, le lecteur PowerShell recevait donc COURSIA_LINK_BILLED_SCRIPT
# vide et retombait sur sa recherche de racine (probe-dir-missing), alors que
# la surcharge etait bel et bien posee par le harnais. Les valeurs etant DEJA
# des chemins Windows, le mode /w les transmet sans les retraduire.
# Sous Git Bash (MSYS), WSL_DISTRO_NAME est vide : ces chemins sont deja des
# chemins Windows, la conversion est un no-op et le $TMP courant convient.
ICI_W="$ICI"
TMP_W="$TMP"
# Un export, pas un prefixe de commande : une WSLENV vide est inerte sous Git
# Bash, et un tableau d'assignations vide place devant la commande ferait de la
# premiere assignation une COMMANDE a executer (mesure : rc=127, « No such file
# or directory »).
export WSLENV="${WSLENV:-}"
if command -v wslpath >/dev/null 2>&1 && [ -n "${WSL_DISTRO_NAME:-}" ]; then
  ICI_W="$(wslpath -w "$ICI")"
  TMP_W="$(wslpath -w "$TMP")"
  stub_vars="COURSIA_LINK_BILLED_SCRIPT/w:COURSIA_WSL_EXE/w:COURSIA_HOLDER_LOG/w:COURSIA_FAKE_WSL_LOG/w"
  WSLENV="${WSLENV:+$WSLENV:}$stub_vars"
  # Start-Process -PassThru (hold-runner.ps1) ne rend JAMAIS la main sur un
  # .cmd pose sur un chemin UNC : mesure du 2026-12-03, rc=124 apres 45 s sur
  # \\wsl.localhost\Ubuntu\tmp\... alors que le meme appel sur C:\...\Temp\...
  # rend rc=0 en 3 s et ecrit son journal. Le stub wsl et son journal vivent
  # donc sous /mnt/c (Temp de l'hote) ; les .ps1 restent sur $TMP_W, qu'ils
  # executent bien par UNC. Sans /mnt/c, le cas 3 est SKIP, jamais un faux vert.
  STUB_DIR=""
  if [ -d /mnt/c/Windows/Temp ] && [ -w /mnt/c/Windows/Temp ]; then
    STUB_DIR="$(mktemp -d /mnt/c/Windows/Temp/coursia-harnais-28916.XXXXXX)"
    STUB_DIR_W="$(wslpath -w "$STUB_DIR")"
  fi
fi
# Le repertoire de stub est hors $TMP : ses fichiers sont nommes, puis le
# repertoire est retire par rmdir (rien d'autre n'y a ete ecrit).
nettoie_stub() {
  if [ -n "${STUB_DIR:-}" ] && [ -d "$STUB_DIR" ]; then
    rm -f "$STUB_DIR/wsl-stub.cmd" "$STUB_DIR/wsl.log"
    rmdir "$STUB_DIR" 2>/dev/null
  fi
}
trap 'nettoie_stub; rm -rf "$TMP"' EXIT

: >"$TMP/pass"; : >"$TMP/fail"; : >"$TMP/skip"
ok() { echo "$1" >>"$TMP/pass"; echo "  PASS $1"; }
ko() { echo "$1" >>"$TMP/fail"; echo "  FAIL $1"; }
skip() { echo "$1" >>"$TMP/skip"; echo "  SKIP $1"; }

# --- STUBS DE SONDE -------------------------------------------------------
# Un stub imite le contrat publie : il imprime UNE ligne dont le premier mot
# est le verdict, et rend le code de sortie correspondant.
fabrique_verdict() {  # <fichier> <mot> <code> [detail]
  cat >"$1" <<EOF
#!/usr/bin/env bash
echo "$2 ${4:-reason=stub}"
exit $3
EOF
  chmod +x "$1"
}

fabrique_verdict "$TMP/v-unbilled.sh" UNBILLED 0 "reason=adapter=test cost=Unrestricted"
fabrique_verdict "$TMP/v-billed.sh" BILLED 3 "reason=adapter=test-hotshot cost=Metered"
fabrique_verdict "$TMP/v-unknown.sh" UNKNOWN 4 "reason=probe-failed"
# Le mot/code sont contradictoires : le verdict le plus strict doit gagner.
fabrique_verdict "$TMP/v-incoherent.sh" BILLED 0 "reason=adapter=test"
fabrique_verdict "$TMP/v-unbilled-3.sh" UNBILLED 3 "reason=adapter=test"
fabrique_verdict "$TMP/v-unbilled-4.sh" UNBILLED 4 "reason=adapter=test"
# Contrat absent : PowerShell peut imprimer un diagnostic français et rendre rc=0.
cat >"$TMP/v-missing.sh" <<'EOF'
#!/usr/bin/env bash
printf 'L\x27argument « D:\\absent.ps1 » du paramètre -File n\x27existe pas.\\n'
printf 'Windows PowerShell 5.1\\n'
exit 0
EOF
chmod +x "$TMP/v-missing.sh"
# Racine explicite et sonde absente : fail-closed, sans chemin siège par défaut.
mkdir -p "$TMP/roo-root/scripts/monitoring"
# La sonde d'essai ne touche pas aux API Windows : elle ne rend que UNKNOWN.
cat >"$TMP/roo-root/scripts/monitoring/test-link-billed.ps1" <<'EOF'
Write-Output 'UNKNOWN reason=probe-failed'
exit 4
EOF
sortie="$(COURSIA_LINK_VERDICT_CMD="bash $TMP/roo-root/scripts/monitoring/test-link-billed.ps1" \
  env -u COURSIA_LINK_BILLED_SCRIPT ROO_EXTENSIONS_ROOT="$TMP/roo-root" \
  bash "$ICI/link-verdict.sh" 2>&1)"
code=$?
if [ "$code" -ne 4 ] || ! printf '%s' "$sortie" | grep -q '^UNKNOWN'; then
  ko "cas 1h racine déclarée + sonde UNKNOWN -> UNKNOWN (sortie : $sortie, rc=$code)"
else
  ok "cas 1h racine déclarée + sonde UNKNOWN -> UNKNOWN"
fi

# La sonde qui bascule : UNBILLED au premier tour, BILLED ensuite.
cat >"$TMP/v-bascule.sh" <<EOF
#!/usr/bin/env bash
c=\$(cat "$TMP/compteur" 2>/dev/null || echo 0)
c=\$((c + 1)); echo "\$c" > "$TMP/compteur"
if [ "\$c" -ge 2 ]; then echo "BILLED reason=bascule"; exit 3; fi
echo "UNBILLED reason=encore"; exit 0
EOF
chmod +x "$TMP/v-bascule.sh"

# --- CAS 1 : LANCEMENT REFUSE --------------------------------------------
echo "cas 1 -- la porte refuse un lancement sur lien facture"

sortie="$(LINK_GUARD_VERDICT_CMD="bash $TMP/v-billed.sh" bash "$ICI/link-guard.sh" 2>&1)"
code=$?
if [ "$code" -ne 4 ]; then
  ko "cas 1a BILLED -> refus (code attendu 4, obtenu $code)"
elif ! printf '%s' "$sortie" | grep -q 'REFUSE'; then
  ko "cas 1a BILLED -> refus (mot REFUSE absent : $sortie)"
else
  ok "cas 1a BILLED -> refus (code 4, motif REFUSE)"
fi

sortie="$(LINK_GUARD_VERDICT_CMD="bash $TMP/v-unknown.sh" bash "$ICI/link-guard.sh" 2>&1)"
code=$?
if [ "$code" -ne 4 ]; then
  ko "cas 1b UNKNOWN -> refus fail-closed (code attendu 4, obtenu $code)"
else
  ok "cas 1b UNKNOWN -> refus fail-closed (code 4)"
fi

sortie="$(LINK_GUARD_VERDICT_CMD="bash $TMP/v-unbilled.sh" bash "$ICI/link-guard.sh" 2>&1)"
code=$?
if [ "$code" -ne 0 ]; then
  ko "cas 1c CONTROLE UNBILLED -> passage (code attendu 0, obtenu $code)"
else
  ok "cas 1c CONTROLE UNBILLED -> passage (code 0)"
fi

# Verdicts contradictoires : « le plus strict l'emporte ».
sortie="$(COURSIA_LINK_VERDICT_CMD="bash $TMP/v-incoherent.sh" bash "$ICI/link-verdict.sh" 2>&1)"
code=$?
if [ "$code" -ne 3 ] || ! printf '%s' "$sortie" | grep -q '^BILLED'; then
  ko "cas 1d BILLED/0 -> BILLED (rc=3, sortie : $sortie, rc=$code)"
else
  ok "cas 1d BILLED/0 -> BILLED (le code permissif ne l'affaiblit pas)"
fi

for pair in "v-unbilled-3.sh:3:BILLED" "v-unbilled-4.sh:4:UNKNOWN"; do
  f=${pair%%:*}; tail=${pair#*:}; rc=${tail%%:*}; attendu=${tail#*:}
  sortie="$(COURSIA_LINK_VERDICT_CMD="bash $TMP/$f" bash "$ICI/link-verdict.sh" 2>&1)"
  code=$?
  if [ "$code" -ne "$rc" ] || ! printf '%s' "$sortie" | grep -q "^$attendu"; then
    ko "cas 1e $f -> $attendu (rc=$rc, sortie : $sortie, rc obtenu=$code)"
  else
    ok "cas 1e $f -> $attendu (le plus strict l'emporte)"
  fi
done

# Contrat absent / bannière de démarrage powershell.exe : jamais UNBILLED.
sortie="$(COURSIA_LINK_VERDICT_CMD="bash $TMP/v-missing.sh" bash "$ICI/link-verdict.sh" 2>&1)"
code=$?
if [ "$code" -ne 4 ] || ! printf '%s' "$sortie" | grep -q 'contract-script-missing'; then
  ko "cas 1f diagnostic français + rc=0 -> UNKNOWN (sortie : $sortie, rc=$code)"
else
  ok "cas 1f diagnostic français + rc=0 -> UNKNOWN"
fi

sortie="$(env -u ROO_EXTENSIONS_ROOT -u ROO_EXTENSIONS_PATH -u COURSIA_LINK_BILLED_SCRIPT \
  bash "$ICI/link-verdict.sh" 2>&1)"
code=$?
if [ "$code" -ne 4 ] || ! printf '%s' "$sortie" | grep -q 'probe-dir-missing'; then
  ko "cas 1g racine absente -> UNKNOWN fail-closed (sortie : $sortie, rc=$code)"
else
  ok "cas 1g racine absente -> UNKNOWN fail-closed"
fi

# CAS 1i -- une banniere ou un avertissement AVANT le verdict ne doit pas
# faire tomber le verdict en UNKNOWN. C'est le contrat publie lui-meme qui
# produit ces lignes : il fait `. $helper` sous $ErrorActionPreference=
# 'Continue' puis appelle Get-NetAdapter (avertissement CIM, banniere de
# profil PowerShell). Le lecteur bash et le lecteur PowerShell doivent
# appliquer le MEME filtre -- sinon un BILLED devient un UNKNOWN, et sur la
# veille UNKNOWN signifie « le runner continue ».
cat >"$TMP/v-banniere.sh" <<'EOF'
#!/usr/bin/env bash
echo "Windows PowerShell 5.1"
echo "BILLED reason=adapter=test-hotshot cost=Metered"
exit 3
EOF
chmod +x "$TMP/v-banniere.sh"
sortie="$(COURSIA_LINK_VERDICT_CMD="bash $TMP/v-banniere.sh" bash "$ICI/link-verdict.sh" 2>&1)"
code=$?
if [ "$code" -ne 3 ] || ! printf '%s' "$sortie" | grep -q '^BILLED'; then
  ko "cas 1i banniere avant le verdict -> le verdict est lu (sortie : $sortie, rc=$code)"
else
  ok "cas 1i banniere avant le verdict -> le verdict est lu (BILLED, rc 3)"
fi

cat >"$TMP/v-avertissement.sh" <<'EOF'
#!/usr/bin/env bash
echo "Avertissement : le profil PowerShell n'a pas ete charge." >&2
echo "BILLED reason=adapter=test-hotshot"
exit 3
EOF
chmod +x "$TMP/v-avertissement.sh"
sortie="$(COURSIA_LINK_VERDICT_CMD="bash $TMP/v-avertissement.sh" bash "$ICI/link-verdict.sh" 2>&1)"
code=$?
if [ "$code" -ne 3 ] || ! printf '%s' "$sortie" | grep -q '^BILLED'; then
  ko "cas 1i avertissement stderr avant le verdict -> le verdict est lu (sortie : $sortie, rc=$code)"
else
  ok "cas 1i avertissement stderr avant le verdict -> le verdict est lu (BILLED, rc 3)"
fi

# CAS 1j -- la PORTE applique la meme regle que la veille : le mot fait foi,
# le code ne peut pas l'affaiblir. Un lecteur qui rend BILLED avec un code
# permissif (0) doit etre REFUSE, pas laisse passer.
cat >"$TMP/v-billed-0.sh" <<'EOF'
#!/usr/bin/env bash
echo "BILLED reason=adapter=test-hotshot"
exit 0
EOF
chmod +x "$TMP/v-billed-0.sh"
sortie="$(LINK_GUARD_VERDICT_CMD="bash $TMP/v-billed-0.sh" bash "$ICI/link-guard.sh" 2>&1)"
code=$?
if [ "$code" -ne 4 ]; then
  ko "cas 1j la porte refuse un BILLED/0 (code attendu 4, obtenu $code)"
elif ! printf '%s' "$sortie" | grep -q 'REFUSE'; then
  ko "cas 1j la porte refuse un BILLED/0 (mot REFUSE absent : $sortie)"
else
  ok "cas 1j la porte refuse un BILLED/0 (le mot fait foi, code 4)"
fi

# CAS 1k a 1n -- POWERSHELL ET INTEROP TROUVES PAR LE LECTEUR (mesure po-2027
# du 2026-12-20 19:41Z, en unite systemd) : une unite systemd n'herite ni du
# PATH d'un shell ni de WSL_INTEROP. Sous le lecteur d'avant, les cas 1k/1l/1n
# rendaient UNKNOWN (powershell-5.1-missing, no-interop, no-verdict-line) et
# la porte refusait tout demarrage du runner, pour une raison qui ne disait
# pas son remede. Le contrat est ici un .ps1 STUB (le chemin non-stub appelle
# powershell.exe -File) qui rend UNBILLED sans toucher aux API Windows.
cat >"$TMP/contrat-unbilled-1k.ps1" <<'EOF'
Write-Output 'UNBILLED reason=stub'
exit 0
EOF

if [ -z "${WSL_DISTRO_NAME:-}" ] || ! ls -d /mnt/[a-zA-Z] >/dev/null 2>&1; then
  skip "cas 1k PATH sans PowerShell : hors WSL, pas de /mnt/<disque> (l'emplacement standard n'existe pas)"
else
  sortie="$(env PATH="/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin" \
    COURSIA_LINK_BILLED_SCRIPT="$TMP_W/contrat-unbilled-1k.ps1" \
    bash "$ICI/link-verdict.sh" 2>&1)"
  code=$?
  if [ "$code" -ne 0 ] || ! printf '%s' "$sortie" | grep -q '^UNBILLED'; then
    ko "cas 1k PATH sans PowerShell -> PowerShell trouve a son emplacement standard (sortie : $sortie, rc=$code)"
  else
    ok "cas 1k PATH sans PowerShell -> PowerShell trouve a son emplacement standard (UNBILLED, rc 0)"
  fi
fi

sortie="$(env -u WSL_INTEROP COURSIA_LINK_BILLED_SCRIPT="$TMP_W/contrat-unbilled-1k.ps1" \
  bash "$ICI/link-verdict.sh" 2>&1)"
code=$?
if [ "$code" -ne 0 ] || ! printf '%s' "$sortie" | grep -q '^UNBILLED'; then
  ko "cas 1l WSL_INTEROP absent -> appel tente, verdict lu (sortie : $sortie, rc=$code)"
else
  ok "cas 1l WSL_INTEROP absent -> appel tente, verdict lu (UNBILLED, rc 0)"
fi

# CONTROLE : un socket MORT (chemin inexistant) passait deja sous l'ancien
# lecteur (WSL retombe sur son socket) -- il doit continuer de passer.
sortie="$(WSL_INTEROP=/run/WSL/999999_interop COURSIA_LINK_BILLED_SCRIPT="$TMP_W/contrat-unbilled-1k.ps1" \
  bash "$ICI/link-verdict.sh" 2>&1)"
code=$?
if [ "$code" -ne 0 ] || ! printf '%s' "$sortie" | grep -q '^UNBILLED'; then
  ko "cas 1m CONTROLE socket mort -> appel tente, verdict lu (sortie : $sortie, rc=$code)"
else
  ok "cas 1m CONTROLE socket mort -> appel tente, verdict lu (UNBILLED, rc 0)"
fi

# Un DOSSIER n'est pas un socket : WSL_INTEROP=/run/WSL echoue (UtilConnectUnix
# 535, connect failed 111, mesure 19:41Z). Le lecteur ne s'y fie pas.
sortie="$(WSL_INTEROP=/run/WSL COURSIA_LINK_BILLED_SCRIPT="$TMP_W/contrat-unbilled-1k.ps1" \
  bash "$ICI/link-verdict.sh" 2>&1)"
code=$?
if [ "$code" -ne 0 ] || ! printf '%s' "$sortie" | grep -q '^UNBILLED'; then
  ko "cas 1n WSL_INTEROP = dossier -> socket non-socket ignore, verdict lu (sortie : $sortie, rc=$code)"
else
  ok "cas 1n WSL_INTEROP = dossier -> socket non-socket ignore, verdict lu (UNBILLED, rc 0)"
fi

# --- CAS 2 : ARRET SUR BASCULE -------------------------------------------
echo "cas 2 -- la veille arrete l'unite et sa slice quand le verdict bascule"

sortie="$(LINK_WATCH_VERDICT_CMD="bash $TMP/v-bascule.sh" \
  LINK_WATCH_INTERVAL=1 LINK_WATCH_MAX=2 LINK_WATCH_DRYRUN=1 \
  bash "$ICI/link-watch.sh" 2>&1)"
if ! printf '%s' "$sortie" | grep -q 'stop coursia-runner.service'; then
  ko "cas 2a bascule BILLED -> arret de l'unite (sortie : $sortie)"
elif ! printf '%s' "$sortie" | grep -q 'stop coursia-ci.slice'; then
  ko "cas 2b bascule BILLED -> arret de la slice (sortie : $sortie)"
elif ! printf '%s' "$sortie" | grep -q 'UNBILLED'; then
  ko "cas 2c le premier tour est bien UNBILLED (sortie : $sortie)"
else
  ok "cas 2a/b/c bascule BILLED -> unite et slice arretees, le premier tour etait UNBILLED"
fi

# CONTROLE : un verdict qui reste UNBILLED ne doit declencher aucun arret.
sortie="$(LINK_WATCH_VERDICT_CMD="bash $TMP/v-unbilled.sh" \
  LINK_WATCH_INTERVAL=1 LINK_WATCH_MAX=2 LINK_WATCH_DRYRUN=1 \
  bash "$ICI/link-watch.sh" 2>&1)"
if printf '%s' "$sortie" | grep -q 'DRYRUN systemctl'; then
  ko "cas 2d CONTROLE UNBILLED -> aucun arret (sortie : $sortie)"
else
  ok "cas 2d CONTROLE UNBILLED -> aucun arret"
fi

# CAS 2e -- la veille applique la MEME regle que la porte : le mot fait foi.
# Un BILLED accompagne d'un code permissif (0) doit arreter le runner ; sous
# l'ancienne lecture « code seul », ce verdict laissait tourner le runner.
sortie="$(LINK_WATCH_VERDICT_CMD="bash $TMP/v-billed-0.sh" \
  LINK_WATCH_INTERVAL=1 LINK_WATCH_MAX=2 LINK_WATCH_DRYRUN=1 \
  bash "$ICI/link-watch.sh" 2>&1)"
if ! printf '%s' "$sortie" | grep -q 'stop coursia-runner.service'; then
  ko "cas 2e veille BILLED/0 -> arret (le mot fait foi ; sortie : $sortie)"
else
  ok "cas 2e veille BILLED/0 -> arret (le mot fait foi)"
fi

# CAS 2f -- CONTROLE : un lecteur muet (aucun mot de verdict) laisse le
# runner tourner. La veille ne doit pas arreter sur n'importe quoi.
cat >"$TMP/v-muet.sh" <<'EOF'
#!/usr/bin/env bash
echo "un diagnostic sans verdict"
exit 0
EOF
chmod +x "$TMP/v-muet.sh"
sortie="$(LINK_WATCH_VERDICT_CMD="bash $TMP/v-muet.sh" \
  LINK_WATCH_INTERVAL=1 LINK_WATCH_MAX=2 LINK_WATCH_DRYRUN=1 \
  bash "$ICI/link-watch.sh" 2>&1)"
if printf '%s' "$sortie" | grep -q 'DRYRUN systemctl'; then
  ko "cas 2f CONTROLE lecteur muet -> aucun arret (sortie : $sortie)"
else
  ok "cas 2f CONTROLE lecteur muet -> aucun arret"
fi

# --- CAS 3 : LE HOLDER RESPECTE LE VERDICT ------------------------------
echo "cas 3 -- le holder respecte le verdict"

POWERSHELL=""
for candidat in powershell.exe pwsh; do
  if command -v "$candidat" >/dev/null 2>&1; then POWERSHELL="$candidat"; break; fi
done

if [ -z "$POWERSHELL" ]; then
  skip "cas 3 -- holder : aucun PowerShell sur cette machine (le cas est rejoue sur le siege WSL)"
else
  # Contrat publie STUB : il imite la premiere ligne et le code de sortie.
  cat >"$TMP/contrat-billed.ps1" <<'EOF'
Write-Output "BILLED reason=adapter=test-hotshot cost=Metered"
exit 3
EOF
  cat >"$TMP/contrat-unbilled.ps1" <<'EOF'
Write-Output "UNBILLED reason=adapter=test cost=Unrestricted"
exit 0
EOF

  # CAS 3d -- le lecteur PowerShell plie le « reste » comme le lecteur bash :
  # la ligne SANS le mot. L'ancienne forme ($ligne.Substring($ligne.IndexOf(
  # $mot))) gardait le mot et imprimait « BILLED BILLED reason=... » : deux
  # lecteurs d'un meme contrat ne peuvent pas plier differemment.
  # Ce cas ne depend pas du stub wsl : il est joue meme si celui-ci ne peut
  # pas etre pose.
  : >"$TMP/reader-ps.out"
  COURSIA_LINK_BILLED_SCRIPT="$TMP_W/contrat-billed.ps1" \
    "$POWERSHELL" -NoProfile -ExecutionPolicy Bypass -File "$ICI_W/link-verdict.ps1" \
    >"$TMP/reader-ps.out" 2>&1
  code=$?
  if [ "$code" -ne 3 ]; then
    ko "cas 3d lecteur PowerShell -> BILLED (code attendu 3, obtenu $code ; sortie : $(cat "$TMP/reader-ps.out"))"
  elif grep -qE '^BILLED[[:space:]]+BILLED' "$TMP/reader-ps.out"; then
    ko "cas 3d lecteur PowerShell -> le mot n'est pas duplique (sortie : $(cat "$TMP/reader-ps.out"))"
  elif ! grep -q '^BILLED reason=' "$TMP/reader-ps.out"; then
    ko "cas 3d lecteur PowerShell -> le reste suit le mot (sortie : $(cat "$TMP/reader-ps.out"))"
  else
    ok "cas 3d lecteur PowerShell -> BILLED reason=... (mot non duplique)"
  fi

  # Depuis WSL, le stub wsl et son journal sont poses sur un chemin Windows
  # local (STUB_DIR, sous /mnt/c/Windows/Temp) : Start-Process -PassThru ne
  # rend pas la main sur un .cmd UNC. Sous Git Bash, le $TMP courant convient.
  STUB="${STUB_DIR:-$TMP}"
  STUB_W="${STUB_DIR_W:-$TMP}"
  if [ -n "${WSL_DISTRO_NAME:-}" ] && [ -z "$STUB_DIR" ]; then
    skip "cas 3a/3b/3c -- stub wsl : aucun Temp Windows accessible sous /mnt/c (Start-Process gelerait sur un .cmd UNC)"
  else
  # wsl.exe STUB : il note qu'on l'a appele, sans lancer de distro.
  printf '@echo off\r\necho START CALLED %%*>> "%%COURSIA_FAKE_WSL_LOG%%"\r\nexit /b 0\r\n' >"$STUB/wsl-stub.cmd"

  : >"$STUB/wsl.log"
  COURSIA_LINK_BILLED_SCRIPT="$TMP_W/contrat-billed.ps1" \
  COURSIA_WSL_EXE="$STUB_W/wsl-stub.cmd" \
  COURSIA_HOLDER_LOG="$TMP_W/holder.log" \
  COURSIA_FAKE_WSL_LOG="$STUB_W/wsl.log" \
    "$POWERSHELL" -NoProfile -ExecutionPolicy Bypass -File "$ICI_W/hold-runner.ps1" \
    -Distro coursia-link-guard-test >"$TMP/holder-billed.out" 2>&1
  code=$?
  if [ -s "$STUB/wsl.log" ]; then
    ko "cas 3a BILLED -> le holder ne lance PAS le service (wsl stub appele : $(cat "$STUB/wsl.log"))"
  elif [ "$code" -ne 3 ]; then
    ko "cas 3a BILLED -> refus avec code 3 (code obtenu $code)"
  else
    ok "cas 3a BILLED -> le holder ne lance pas le service (code 3, wsl stub jamais appele)"
  fi

  : >"$STUB/wsl.log"
  COURSIA_LINK_BILLED_SCRIPT="$TMP_W/contrat-unbilled.ps1" \
  COURSIA_WSL_EXE="$STUB_W/wsl-stub.cmd" \
  COURSIA_HOLDER_LOG="$TMP_W/holder.log" \
  COURSIA_FAKE_WSL_LOG="$STUB_W/wsl.log" \
    "$POWERSHELL" -NoProfile -ExecutionPolicy Bypass -File "$ICI_W/hold-runner.ps1" \
    -Distro coursia-link-guard-test >"$TMP/holder-unbilled.out" 2>&1
  if [ ! -s "$STUB/wsl.log" ]; then
    ko "cas 3b CONTROLE UNBILLED -> le holder lance le service (rien dans le stub wsl)"
  else
    ok "cas 3b CONTROLE UNBILLED -> le holder lance le service (stub wsl appele)"
  fi

  # CAS 3c -- TEMOIN NEGATIF : le holder D'AVANT le correctif lance le
  # service meme sur un verdict BILLED. Sans ce cas, un harnais vert pourrait
  # travailler sur un holder qui ne protege rien : c'est le controle qui
  # prouve que le cas 3a discrimine.
  #
  # La source est EPINGLEE au parent du commit de fusion de la PR #28960
  # (a29a990fe42^ = 79ac58a345ca), pas relue sur origin/main : depuis la
  # fusion, origin/main porte le holder corrige, et le temoin ne discriminait
  # plus (mesure du 2026-12-03 sur main : 28 PASS / 1 FAIL, le FAIL etant ce
  # cas 3c). Un clone superficiel sans cet objet rend SKIP, jamais un faux vert.
  #
  # La lecture se fait depuis le depot courant quand il repond, sinon depuis un
  # depot TEMPORAIRE qui recupere le commit par SHA. Cette voie est la seule qui
  # marche depuis WSL dans un worktree cree sous Windows : le fichier .git y
  # contient un chemin Windows absolu, que le git Linux resout comme un chemin
  # relatif (« fatal: not a git repository: /mnt/d/Dev/CoursIA-28916h/
  # D:/Dev/CoursIA/.git/worktrees/Coursia-28916h », mesure 2026-12-03). Le
  # .git partage n'est JAMAIS reecrit : le depot temporaire est detruit avec
  # $TMP. Le parent est EPINGLE par SHA complet, verifie contre le commit de
  # fusion : « git rev-parse a29a990fe42^ » =
  # 79ac58a345caa230b461bab97c0c37c719617ba2. Le SHA complet est necessaire a
  # la voie distante : git fetch ne resout PAS un SHA abrege (mesure du
  # 2026-12-03 : « couldn't find remote ref a29a990fe42 », rc=128, contre
  # fetch rc=0 sur le SHA complet).
  ref_avant='79ac58a345caa230b461bab97c0c37c719617ba2'
  git_src="$ICI"
  if ! git -C "$git_src" cat-file -e "$ref_avant:scripts/ci/docker/linux-runner/persist/hold-runner.ps1" 2>/dev/null; then
    git_src="$TMP/depot-temoin"
    mkdir -p "$git_src"
    if git -C "$git_src" init -q 2>/dev/null \
      && git -C "$git_src" fetch -q --depth=1 --filter=blob:none \
        https://github.com/jsboige/CoursIA.git "$ref_avant" 2>/dev/null \
      && git -C "$git_src" cat-file -e "$ref_avant:scripts/ci/docker/linux-runner/persist/hold-runner.ps1" 2>/dev/null; then
      :
    else
      git_src=""
    fi
  fi
  if [ -n "$git_src" ]; then
    git -C "$git_src" show "$ref_avant:scripts/ci/docker/linux-runner/persist/hold-runner.ps1" >"$TMP/hold-runner-avant.ps1"
    # La copie d'avant n'a pas les deux knobs de testabilite (chemin wsl et
    # chemin du journal) : on les lui ajoute par sed. Le point demontrable
    # reste intact -- elle n'a AUCUNE porte de verdict.
    sed -i 's|\$wsl = "\$env:WINDIR\\System32\\wsl.exe"|$wsl = $env:COURSIA_WSL_EXE|' "$TMP/hold-runner-avant.ps1"
    sed -i 's|\$log = "\$env:USERPROFILE\\\.coursia-runner\\holder.log"|$log = $env:COURSIA_HOLDER_LOG|' "$TMP/hold-runner-avant.ps1"
    : >"$STUB/wsl.log"
    COURSIA_LINK_BILLED_SCRIPT="$TMP_W/contrat-billed.ps1" \
    COURSIA_WSL_EXE="$STUB_W/wsl-stub.cmd" \
    COURSIA_HOLDER_LOG="$TMP_W/holder-avant.log" \
    COURSIA_FAKE_WSL_LOG="$STUB_W/wsl.log" \
      "$POWERSHELL" -NoProfile -ExecutionPolicy Bypass -File "$TMP_W/hold-runner-avant.ps1" \
      -Distro coursia-link-guard-test >"$TMP/holder-avant.out" 2>&1
    if [ -s "$STUB/wsl.log" ]; then
      ok "cas 3c TEMOIN NEGATIF -> le holder d'avant le correctif lance bien le service sur BILLED (le cas 3a discrimine)"
    else
      ko "cas 3c TEMOIN NEGATIF -> le holder d'avant le correctif n'a pas lance le service : le cas 3a ne prouve rien"
    fi
  else
    skip "cas 3c temoin negatif : version d'avant le correctif introuvable ($ref_avant absent -- clone superficiel, git WSL sans acces au .git Windows du worktree, ou reseau indisponible)"
  fi

  fi  # fin du garde STUB_DIR (stub wsl sur un chemin Windows local)
fi

# --- CAS 4 : LE LANCEUR EST FAIL-CLOSED ----------------------------------
echo "cas 4 -- le lanceur refuse un demarrage dont les organes sont absents"

mkdir -p "$TMP/lanceur-seul"
cp "$ICI/link-guard-boot.sh" "$TMP/lanceur-seul/link-guard-boot.sh"
sortie="$(COURSIA_RUNNER_STATE_DIR="$TMP/etat" bash "$TMP/lanceur-seul/link-guard-boot.sh" 2>&1)"
code=$?
if [ "$code" -ne 4 ] || ! printf '%s' "$sortie" | grep -q 'FATAL'; then
  ko "cas 4a organes absents -> refus fail-closed (code attendu 4, obtenu $code ; sortie : $sortie)"
else
  ok "cas 4a organes absents -> refus fail-closed (code 4)"
fi

# CONTROLE : avec les organes en place et une porte qui laisse passer, le
# lanceur passe et demarre la veille.
mkdir -p "$TMP/lanceur-complet"
cp "$ICI/link-guard-boot.sh" "$TMP/lanceur-complet/link-guard-boot.sh"
printf '#!/usr/bin/env bash\necho "GO link-unbilled reason=stub"\nexit 0\n' >"$TMP/lanceur-complet/link-guard.sh"
printf '#!/usr/bin/env bash\nexit 0\n' >"$TMP/lanceur-complet/link-watch.sh"
chmod +x "$TMP/lanceur-complet/link-guard.sh" "$TMP/lanceur-complet/link-watch.sh"
sortie="$(COURSIA_RUNNER_STATE_DIR="$TMP/etat" bash "$TMP/lanceur-complet/link-guard-boot.sh" 2>&1)"
code=$?
if [ "$code" -ne 0 ]; then
  ko "cas 4b organes presents et porte d'accord -> passage (code attendu 0, obtenu $code ; sortie : $sortie)"
else
  ok "cas 4b organes presents et porte d'accord -> passage (code 0)"
fi

# TEMOIN NEGATIF : une porte qui refuse doit etre relayee par le lanceur --
# sinon le lanceur laisserait passer un refus.
printf '#!/usr/bin/env bash\necho "REFUSE link-billed reason=stub" >&2\nexit 4\n' >"$TMP/lanceur-complet/link-guard.sh"
chmod +x "$TMP/lanceur-complet/link-guard.sh"
sortie="$(COURSIA_RUNNER_STATE_DIR="$TMP/etat" bash "$TMP/lanceur-complet/link-guard-boot.sh" 2>&1)"
code=$?
if [ "$code" -ne 4 ]; then
  ko "cas 4c porte qui refuse -> le lanceur refuse aussi (code attendu 4, obtenu $code)"
else
  ok "cas 4c porte qui refuse -> le lanceur refuse aussi (code 4)"
fi

# --- CAS 5 : LE BLOC EST DANS LES COPIES DE WRAPPER ----------------------
echo "cas 5 -- le bloc de la porte est present dans les copies de wrapper"

# Le bloc est extrait TEL QU'IL EST ECRIT dans le wrapper, puis execute avec
# un argument de siege reel. On ne teste pas une recopie : on teste le
# fichier livre.
for siege in racine po-2027 po-2028 po-2023 po-2025 ai-01; do
  if [ "$siege" = "racine" ]; then
    f="$ICI/coursia-runner-start.sh"
  else
    f="$ICI/$siege/coursia-runner-start.sh"
  fi
  if [ ! -r "$f" ]; then
    skip "cas 5 $siege : copie de wrapper absente ($f)"
    continue
  fi
  bloc="$(awk '/^# --- PORTE DE LIEN FACTURE ET VEILLE \(#28916\) -- DEBUT ---$/,/^# --- PORTE DE LIEN FACTURE ET VEILLE \(#28916\) -- FIN ---$/' "$f" 2>/dev/null)"
  if [ -z "$bloc" ]; then
    ko "cas 5 $siege : le bloc de la porte est absent de $f"
    continue
  fi
  # Un lanceur STUB : la question posee est « le bloc appelle-t-il la porte »,
  # pas « la porte laisse-t-elle passer ».
  mkdir -p "$TMP/repo-$siege/scripts/ci/docker/linux-runner/persist"
  printf '#!/usr/bin/env bash\necho "LANCEUR APPELE" >>"$COURSIA_LANCEUR_MARKER"\nexit 0\n' \
    >"$TMP/repo-$siege/scripts/ci/docker/linux-runner/persist/link-guard-boot.sh"
  chmod +x "$TMP/repo-$siege/scripts/ci/docker/linux-runner/persist/link-guard-boot.sh"

  # 14 = un nombre de slots (ai-01 : ExecStart=... 14). La condition
  # historique `= "start"` y etait FAUSSE : la porte etait court-circuitee.
  : >"$TMP/marqueur-$siege"
  COURSIA_LANCEUR_MARKER="$TMP/marqueur-$siege" REPO_DIR="$TMP/repo-$siege" \
    bash -c "$bloc" _ 14 >/dev/null 2>&1
  if [ ! -s "$TMP/marqueur-$siege" ]; then
    ko "cas 5 $siege : avec 14 slots la porte n'est pas declenchee"
    continue
  fi

  # `stop` : la porte ne doit PAS se declencher (un arret n'est pas un
  # demarrage).
  : >"$TMP/marqueur-$siege"
  COURSIA_LANCEUR_MARKER="$TMP/marqueur-$siege" REPO_DIR="$TMP/repo-$siege" \
    bash -c "$bloc" _ stop >/dev/null 2>&1
  if [ -s "$TMP/marqueur-$siege" ]; then
    ko "cas 5 $siege : la porte se declenche sur stop"
    continue
  fi
  ok "cas 5 $siege : bloc present, declenche avec 14 slots, muet sur stop"
done

# --- CAS 6 : LE WRAPPER po-2027 LAISSE POWERSHELL TROUVABLE (#33203) --------
echo "cas 6 -- le PATH restreint du wrapper po-2027 garde le dossier de PowerShell"

# LE DÉFAUT QUE CE CAS EMPÊCHE (mesure po-2027, 2026-12-21 : 33 refus de
# 01:06Z à 03:46Z) : le wrapper pose
# un PATH explicite SANS le dossier de Windows PowerShell 5.1. La porte et la
# veille qu'elle lance appellent la sonde par `command -v powershell.exe` et
# rendent UNKNOWN reason=powershell-5.1-missing -- refus fermé, donc aucune
# fuite, mais aucun runner ne redémarre, même sur lien UNBILLED (une tentative
# refusée toutes les 5 minutes). Le bloc est extrait TEL QU'IL EST ÉCRIT dans
# le wrapper livré, puis exécuté avec un PATH initial sans PowerShell.
f="$ICI/po-2027/coursia-runner-start.sh"
bloc="$(awk '/^# --- POWERSHELL 5\.1 POUR LA PORTE ET LA VEILLE \(#33203\) -- DEBUT ---$/,/^# --- POWERSHELL 5\.1 POUR LA PORTE ET LA VEILLE \(#33203\) -- FIN ---$/' "$f" 2>/dev/null)"
if [ -z "$bloc" ]; then
  ko "cas 6 : le bloc PowerShell est absent du wrapper po-2027 ($f)"
else
  avant="/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin"
  # Un saut de ligne separe le bloc du printf : le bloc extrait se termine par
  # une ligne de commentaire (sans fin de ligne), qui avalerait la suite.
  apres="$(PATH="$avant" bash -c "$bloc"$'\n'"printf '%s' \"\$PATH\"" 2>"$TMP/cas6.err")"
  code=$?
  ajout=""
  if [ "$apres" != "$avant" ] && [ "${apres#"$avant":}" != "$apres" ]; then
    ajout="${apres#"$avant":}"
  fi
  # INVARIANT, toutes plateformes : le bloc n'enlève rien au PATH de départ et
  # n'ajoute qu'une entrée, en fin.
  if [ "$code" -ne 0 ]; then
    ko "cas 6a : le bloc PowerShell échoue (code $code ; $(head -c 200 "$TMP/cas6.err"))"
  elif [ -z "$ajout" ] && [ "$apres" != "$avant" ]; then
    ko "cas 6a : le bloc PowerShell modifie le PATH autrement que par un ajout final ($apres)"
  else
    ok "cas 6a : le PATH de départ est conservé, un seul ajout possible en fin"
    # CONTRÔLE positif : sur un siège où PowerShell est à son emplacement
    # standard, l'entrée ajoutée EST son dossier et la sonde devient trouvable.
    # Ailleurs (runner Linux sans PowerShell), l'efficacité n'est pas
    # mesurable : SKIP, jamais un faux vert.
    attendu="$(ls /mnt/[a-zA-Z]/[Ww][Ii][Nn][Dd][Oo][Ww][Ss]/[Ss]ystem32/WindowsPowerShell/v1.0/powershell.exe 2>/dev/null | head -n 1)"
    if [ -z "$attendu" ]; then
      if [ -n "$ajout" ]; then
        ko "cas 6b : aucun PowerShell standard sur ce siège, et pourtant une entrée ajoutée ($ajout)"
      else
        skip "cas 6b : pas de PowerShell 5.1 sur ce siège, efficacité non mesurable ici"
      fi
    elif [ "$ajout" != "$(dirname "$attendu")" ]; then
      ko "cas 6b : PowerShell est présent ($(dirname "$attendu")) et le bloc ne l'ajoute pas (ajout : ${ajout:-aucun})"
    elif ! PATH="$apres" command -v powershell.exe >/dev/null 2>&1; then
      ko "cas 6b : le dossier est ajouté mais powershell.exe reste introuvable"
    else
      ok "cas 6b : PowerShell 5.1 présent, son dossier ajouté au PATH du wrapper"
    fi
  fi
fi

# --- BILAN ----------------------------------------------------------------
p=$(wc -l <"$TMP/pass"); f=$(wc -l <"$TMP/fail"); s=$(wc -l <"$TMP/skip")
echo
echo "$p PASS / $f FAIL / $s SKIP"
[ "$f" -eq 0 ] || exit 1
exit 0
