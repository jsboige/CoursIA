# Installateur du GARDE DE LIEN FACTURE sur un siege (issue #28916).
#
# LE DEFAULT QUE CET INSTALLATEUR EMPECHE (mesure du 04/12, commentaires de
# l'issue #28916) : le holder corrige existe dans le depot -- persist/
# hold-runner.ps1, PR #28960 -- mais les holders VIVANTS mesures sur les
# sieges ne consultent pas le verdict :
#     po-2027 : 2 315 o, 03/09 -- 0 occurrence de Get-LinkVerdict
#     po-2028 : 2 028 o, 20/10 -- 0 occurrence de Get-LinkVerdict
#     po-2023 : 2 315 o, 21/09 -- 0 occurrence de Get-LinkVerdict
# De plus, le lecteur link-verdict.ps1 n'est pas depose a cote d'eux, et
# ROO_EXTENSIONS_ROOT / ROO_METERED_PROFILES sont vides sur ces sieges.
#
# LE PIEGE QUE CET INSTALLATEUR FERME : deposer le holder corrige SANS la
# racine de la sonde publiee rend UNKNOWN a la lecture -- et UNKNOWN refuse le
# demarrage (fail-closed). Le runner resterait donc arrete, pour une raison
# invisible : c'est deja ce qui a ete observe en service sur po-2023. Une
# pose qui n'installe pas la racine de sonde n'est pas une pose reussie.
#
# CE QUE CET INSTALLATEUR NE FAIT PAS : il ne touche ni WSL, ni systemd, ni
# aucune machine autre que celle sur laquelle il est execute. Il ecrit dans
# un repertoire cible et verifie ce qu'il a ecrit. C'est le proprietaire du
# siege qui l'execute (rien n'est pose sur po-2027 depuis cette lane).
#
# DRY-RUN PAR DEFAUT : sans -Apply, rien n'est ecrit -- le plan est affiche.
#
# Utilisation :
#     powershell -NoProfile -ExecutionPolicy Bypass -File install-holder-guard.ps1 `
#         -Seat po-2027 -HolderName hold-myia-po-2027.ps1 -ProbeRoot D:\roo-extensions
#     powershell -NoProfile -ExecutionPolicy Bypass -File install-holder-guard.ps1 `
#         -Seat po-2027 -HolderName hold-myia-po-2027.ps1 -ProbeRoot D:\roo-extensions -Apply
param(
    [string]$Seat = 'siege',
    [string]$TargetDir = '',
    [string]$HolderName = 'hold-runner.ps1',
    [string]$ProbeRoot = '',
    [switch]$Apply,
    [switch]$SkipProbe
)

$ErrorActionPreference = 'Stop'

if (-not $TargetDir) { $TargetDir = Join-Path $env:USERPROFILE '.coursia-runner' }

# --- SOURCES (depuis le depot) ---------------------------------------------
$holderSource = Join-Path $PSScriptRoot 'hold-runner.ps1'
$readerSource = Join-Path $PSScriptRoot 'link-verdict.ps1'
$siteSource = Join-Path $PSScriptRoot 'link-site.ps1'
$policySource = Join-Path $PSScriptRoot 'link-site-policy.json'

foreach ($s in @($holderSource, $readerSource, $siteSource, $policySource)) {
    if (-not (Test-Path -LiteralPath $s)) {
        Write-Output "ERREUR: source absente : $s"
        exit 1
    }
}

# --- VERIFICATION DE LA SOURCE DU HOLDER -----------------------------------
# Une pose qui installe un holder SANS garde de lien est un echec, pas un
# succes muet : on refuse avant d'ecrire quoi que ce soit.
$sourceText = Get-Content -LiteralPath $holderSource -Raw
if ($sourceText -notmatch 'Get-LinkVerdict') {
    Write-Output "REFUS: le holder source ne consulte pas le verdict (Get-LinkVerdict absent) -- installation refusee"
    exit 2
}

# --- RACINE DE LA SONDE PUBLIEE -------------------------------------------
if (-not $ProbeRoot) { $ProbeRoot = $env:COURSIA_LINK_PROBE_ROOT }
if (-not $ProbeRoot) { $ProbeRoot = $env:ROO_EXTENSIONS_ROOT }
if (-not $ProbeRoot) { $ProbeRoot = $env:ROO_EXTENSIONS_PATH }
if ($ProbeRoot) { $ProbeRoot = $ProbeRoot.Trim() }

$probeScript = ''
if ($ProbeRoot) { $probeScript = Join-Path $ProbeRoot 'scripts/monitoring/test-link-billed.ps1' }

# --- PLAN ------------------------------------------------------------------
$cibleHolder = Join-Path $TargetDir $HolderName
$cibleReader = Join-Path $TargetDir 'link-verdict.ps1'
$cibleSite = Join-Path $TargetDir 'link-site.ps1'
$ciblePolicy = Join-Path $TargetDir 'link-site-policy.json'
$cibleRacine = Join-Path $TargetDir 'link-probe-root.txt'

Write-Output "siege        : $Seat"
Write-Output "cible        : $TargetDir"
Write-Output "holder       : $cibleHolder"
Write-Output "lecteur      : $cibleReader"
Write-Output "lecteur lieu : $cibleSite"
Write-Output "table sites  : $ciblePolicy"
if ($ProbeRoot) {
    Write-Output "racine sonde : $ProbeRoot"
    Write-Output "contrat      : $probeScript"
    if (-not (Test-Path -LiteralPath $probeScript)) {
        Write-Output "AVERTISSEMENT: le contrat publie n'existe pas a cet emplacement -- le garde rendra UNKNOWN et refusera de demarrer"
    }
} else {
    Write-Output "racine sonde : NON POSEE -- le garde refusera de demarrer (fail-closed) tant qu'elle est absente"
}

if (-not $Apply) {
    Write-Output 'mode         : DRY-RUN (rien n est ecrit) -- relancez avec -Apply pour poser'
    exit 0
}

# --- POSE ------------------------------------------------------------------
if (-not (Test-Path -LiteralPath $TargetDir)) {
    New-Item -ItemType Directory -Path $TargetDir -Force | Out-Null
}

# Sauvegarde de l'existant : la pose est reversible.
if (Test-Path -LiteralPath $cibleHolder) {
    $stamp = Get-Date -Format 'yyyyMMdd-HHmmss'
    $backup = "$cibleHolder.bak-$stamp"
    Copy-Item -LiteralPath $cibleHolder -Destination $backup -Force
    Write-Output "sauvegarde   : $backup"
}

Copy-Item -LiteralPath $holderSource -Destination $cibleHolder -Force
Copy-Item -LiteralPath $readerSource -Destination $cibleReader -Force
Copy-Item -LiteralPath $siteSource -Destination $cibleSite -Force
Copy-Item -LiteralPath $policySource -Destination $ciblePolicy -Force

if ($ProbeRoot) {
    # UTF-8 sans BOM : le lecteur fait Trim() sur la premiere ligne.
    [System.IO.File]::WriteAllText($cibleRacine, $ProbeRoot, [System.Text.UTF8Encoding]::new($false))
    Write-Output "racine posee : $cibleRacine"
}

# --- VERIFICATION APRES POSE ----------------------------------------------
$erreurs = @()
$pose = Get-Content -LiteralPath $cibleHolder -Raw
if ($pose -notmatch 'Get-LinkVerdict') { $erreurs += 'le holder pose ne consulte pas le verdict' }
if ($pose -notmatch 'Get-SiteVerdict') { $erreurs += 'le holder pose ne consulte pas le verdict de lieu' }
foreach ($f in @($cibleReader, $cibleSite, $ciblePolicy)) {
    if (-not (Test-Path -LiteralPath $f)) { $erreurs += "fichier non pose : $f" }
}

$verdict = 'non mesure'
if (-not $SkipProbe) {
    try {
        $sortie = & $cibleReader 2>&1 | Out-String
        $verdict = (($sortie -split "`r?`n") | Where-Object { $_.Trim() } | Select-Object -First 1)
        if (-not $verdict) { $verdict = 'UNKNOWN reason=no-output' }
    } catch {
        $verdict = "UNKNOWN reason=reader-threw"
    }
}
Write-Output "verdict lu   : $verdict"

if ($erreurs.Count -gt 0) {
    foreach ($e in $erreurs) { Write-Output "ERREUR: $e" }
    Write-Output 'pose INCOMPLETE'
    exit 1
}

Write-Output 'pose COMPLETE -- le holder consulte le verdict de lien et le verdict de lieu'
exit 0
