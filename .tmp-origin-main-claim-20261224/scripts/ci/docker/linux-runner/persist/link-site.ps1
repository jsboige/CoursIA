# Lecteur du VERDICT DE LIEU (site courant) -- cote hote Windows.
#
# POURQUOI CE FICHIER EXISTE (issue #28916, demande de l'owner relayee par
# po-2027 le 06/12 22:28Z) : « On est sur le wifi de Paris, l'IP doit pouvoir
# etre detectee. C'est quand on est a Cachan qu'il faut limiter le traffic. »
# Le garde de lien facture repond a une question de COUT (le lien est-il
# facture ?) ; ce lecteur repond a une question de LIEU (sur quel site tourne
# le runner ?). Les deux sont necessaires : un site peut etre limite alors que
# le lien n'est pas facture par le systeme de l'OS.
#
# LE MOT RENDU ET SON CODE DE SORTIE :
#
#     UNLIMITED  exit 0   le site courant autorise le travail lourd
#     LIMITED    exit 3   le site courant est un site limite : refuser
#     UNKNOWN    exit 4   aucun signal exploitable -- l'appelant tranche
#
# DEUX SIGNAUX, DANS CET ORDRE :
#   1. l'adresse IP PUBLIQUE du poste : c'est le signal demande par l'owner.
#      Elle n'est pas obtenue par un appel a un service tiers fait par ce
#      script : la commande de lecture est INJECTEE (COURSIA_LINK_PUBLIC_IP_CMD,
#      ou COURSIA_LINK_PUBLIC_IP pour une valeur deja connue). Sans commande
#      configuree, ce signal est simplement absent.
#   2. le nom du profil reseau du poste (Get-NetConnectionProfile) : nom de
#      reseau (SSID) ou libelle du profil, compare a la table de sites.
#
# LA TABLE DE SITES : link-site-policy.json, a cote de ce script, ou surcharge
# par COURSIA_LINK_SITE_POLICY. Chaque site porte une action (`allow` ou
# `limit`), des prefixes d'IP publique et des motifs de profil reseau. Un site
# QUI N'EST PAS LISTE est traite comme autorise : la table se remplit des
# sites a limiter, elle n'est pas une liste blanche.
#
# LE SIGNAIL DE LIEU NE PEUT QUE DURCIR LA DECISION. Un site `limit` fait
# refuser le demarrage ; un site inconnu n'interdit rien. Cette asymetrie est
# volontaire et elle est mesuree : le verdict du LIEN reste fail-closed
# (UNKNOWN -> refus), parce qu'il protege un budget ; une panne d'un service
# externe de geolocalisation, elle, ne doit pas arreter la CI d'un siege qui
# n'est pas, lui, sur un site limite.
#
# Utilisation :
#     powershell -NoProfile -ExecutionPolicy Bypass -File link-site.ps1
#     powershell -NoProfile -ExecutionPolicy Bypass -File link-site.ps1 -Policy <chemin>
#     powershell -NoProfile -ExecutionPolicy Bypass -File link-site.ps1 -NoNetworkProbe
#
# Variables d'environnement reconnues :
#     COURSIA_LINK_SITE_POLICY       table de sites (surcharge du fichier voisin)
#     COURSIA_LINK_PUBLIC_IP          adresse IP publique deja connue
#     COURSIA_LINK_PUBLIC_IP_CMD      commande de lecture de l'IP publique
#     COURSIA_LINK_NETWORK_PROFILES   profils reseau, separes par ';'
param(
    [string]$Policy = $env:COURSIA_LINK_SITE_POLICY,
    [string]$PublicIp = $env:COURSIA_LINK_PUBLIC_IP,
    [string]$Profiles = $env:COURSIA_LINK_NETWORK_PROFILES,
    [switch]$NoNetworkProbe,
    [switch]$Quiet
)

$ErrorActionPreference = 'Continue'

function Verdict([string]$word, [string]$detail) {
    if (-not $Quiet) { Write-Output ("{0} {1}" -f $word, $detail) }
    switch ($word) {
        'UNLIMITED' { exit 0 }
        'LIMITED'   { exit 3 }
        default     { exit 4 }
    }
}

# --- TABLE DE SITES --------------------------------------------------------
if (-not $Policy) { $Policy = Join-Path $PSScriptRoot 'link-site-policy.json' }
if (-not (Test-Path -LiteralPath $Policy)) {
    Verdict 'UNKNOWN' ("reason=policy-missing path=" + $Policy)
}
try {
    $cfg = Get-Content -LiteralPath $Policy -Raw | ConvertFrom-Json
} catch {
    Verdict 'UNKNOWN' ("reason=policy-unreadable path=" + $Policy)
}
$sites = @()
if ($cfg -and $cfg.sites) { $sites = @($cfg.sites) }
if ($sites.Count -eq 0) {
    Verdict 'UNKNOWN' ("reason=policy-empty path=" + $Policy)
}

# --- SIGNAL 1 : ADRESSE IP PUBLIQUE ---------------------------------------
$ip = $PublicIp
if (-not $ip) {
    $cmd = $env:COURSIA_LINK_PUBLIC_IP_CMD
    if ($cmd) {
        try {
            $sortie = & cmd.exe /c $cmd 2>$null | Out-String
            if ($sortie -match '(\d{1,3}(?:\.\d{1,3}){3})') { $ip = $Matches[1] }
        } catch {
            $ip = ''
        }
    }
}

# --- SIGNAL 2 : PROFILS RESEAU DU POSTE -----------------------------------
$profils = @()
if ($Profiles) {
    $profils = @($Profiles -split ';' | ForEach-Object { $_.Trim() } | Where-Object { $_ })
} elseif (-not $NoNetworkProbe) {
    try {
        $profils = @(Get-NetConnectionProfile -ErrorAction Stop |
            ForEach-Object { $_.Name } | Where-Object { $_ })
    } catch {
        $profils = @()
    }
}

if (-not $ip -and $profils.Count -eq 0) {
    Verdict 'UNKNOWN' 'reason=no-signal ip=absent profiles=absent'
}

# --- APPARIEMENT ----------------------------------------------------------
# Le plus strict gagne : un site `limit` l'emporte sur un site `allow`.
$siteAllow = ''
foreach ($site in $sites) {
    $id = [string]$site.id
    $action = ([string]$site.action).ToLowerInvariant()
    if ($action -notin @('allow', 'limit')) { continue }

    $why = ''
    if ($ip) {
        foreach ($prefixe in @($site.public_ip_prefixes)) {
            if (-not $prefixe) { continue }
            if ($ip.StartsWith([string]$prefixe, [System.StringComparison]::OrdinalIgnoreCase)) {
                $why = "signal=public_ip prefix=$prefixe ip=$ip"
                break
            }
        }
    }
    if (-not $why) {
        foreach ($motif in @($site.network_profiles)) {
            if (-not $motif) { continue }
            foreach ($profil in $profils) {
                if ($profil -like [string]$motif) {
                    $why = "signal=network_profile pattern=$motif profile=$profil"
                    break
                }
            }
            if ($why) { break }
        }
    }
    if (-not $why) { continue }

    if ($action -eq 'limit') {
        Verdict 'LIMITED' ("site=$id $why")
    }
    if (-not $siteAllow) { $siteAllow = $id }
}

if ($siteAllow) {
    Verdict 'UNLIMITED' "site=$siteAllow reason=site-allowed"
}

$detail = 'reason=no-site-matched'
if ($ip) { $detail += " ip=$ip" }
if ($profils.Count -gt 0) { $detail += " profiles=" + ($profils -join ',') }
Verdict 'UNLIMITED' $detail
