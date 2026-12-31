# Z3.Linq Fork Build Script for CoursIA SymbolicAI Notebooks
#
# Builds the Z3.Linq wrapper fork (which adds int[][] / ExtractCollection /
# CollectionHandling support) and gathers all DLLs the SMT/Z3 notebooks need
# into the submodule's .deploy/ directory.
#
# Why this script exists:
#   The fork (github.com/MyIntelligenceAgency/Z3.Linq) carries int[][] array
#   support that is NOT on the public endjin NuGet package (Z3.Linq 2.0.1).
#   Publishing a forked NuGet is not an option (we are not the package-id
#   owner), so we build the thin wrapper locally. The native solver Microsoft.Z3
#   IS on public NuGet — only the thin LINQ wrapper is missing. This script
#   compiles ONLY the wrapper csproj (~1.5s), then copies Microsoft.Z3.dll +
#   ExpressionUtils.dll from the NuGet cache alongside it.
#
# Result: a fresh checkout with --recurse-submodules + .NET SDK can run every
# SolveursSMT/Z3-Linq2Z3 notebook self-contained (no publish account, offline-friendly).
#
# Dual-TFM (CoursIA #32168): .deploy/ root = net10.0 wrapper (the .NET 10
# notebooks) + .deploy/net8.0/ = net8.0 wrapper variant consumed by the
# net9.0 family (MyIA.AI.Shared csproj HintPath and its dependents).
#
# Decision: ai-01 [DECISION COORD] 2026-06-13, option (b) refined.
# See: MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3-Linq2Z3/Linq2Z3-05-Nested-Arrays-2D-CSharp.ipynb (cell 1)

param(
    # Path to the Z3.Linq submodule (auto-detected relative to this script).
    [string]$SubmoduleDir = (Resolve-Path (Join-Path $PSScriptRoot "..\..\MyIA.AI.Notebooks\SymbolicAI\SolveursSMT\Z3.Linq")),

    # Build configuration.
    [string]$Configuration = "Release",

    # Force rebuild even if .deploy/ already looks complete.
    [switch]$Force = $false
)

$ErrorActionPreference = "Stop"

Write-Host "=== Z3.Linq Fork Build for CoursIA SymbolicAI ===" -ForegroundColor Cyan
Write-Host ""

# --- locate submodule + wrapper csproj -------------------------------------------------
$submodule = (Resolve-Path $SubmoduleDir).Path
$csproj = Join-Path $submodule "solutions\Z3.Linq\Z3.Linq.csproj"
$deployDir = Join-Path $submodule ".deploy"

if (-not (Test-Path $csproj)) {
    Write-Host "ERROR: Z3.Linq.csproj not found at: $csproj" -ForegroundColor Red
    Write-Host "Did you clone with --recurse-submodules? Run:" -ForegroundColor Yellow
    Write-Host "  git submodule update --init --recursive" -ForegroundColor Gray
    exit 1
}

Write-Host "Submodule : $submodule" -ForegroundColor Gray
Write-Host "Wrapper   : $csproj" -ForegroundColor Gray
Write-Host "Output    : $deployDir" -ForegroundColor Gray
Write-Host ""

# --- dotnet SDK precondition (installable everywhere, rule F) -------------------------
$dotnet = Get-Command dotnet -ErrorAction SilentlyContinue
if (-not $dotnet) {
    Write-Host "ERROR: dotnet SDK not found on PATH." -ForegroundColor Red
    Write-Host "Install .NET 8.0+ SDK from https://dotnet.microsoft.com/download" -ForegroundColor Yellow
    exit 1
}

# --- pins + deployed-version check -----------------------------------------------------
# The presence of the DLLs does NOT prove that the delivered tree is current: a
# workstation still carrying the degraded dependencies from before this fix
# passes an existence-only check and is never repaired, so the announced
# invariant ("the wrapper and its dependencies cannot diverge") does not hold
# for an existing tree. The delivered versions are therefore compared to the
# pins (CoursIA #31971, P3 of the 2026-12-14 structural review).
function Get-PinnedDependencyVersions {
    param([string]$SubmodulePath)
    $pins = @{}
    $props = Join-Path $SubmodulePath "solutions\Directory.Packages.props"
    if (-not (Test-Path $props)) { return $pins }
    # Read as XML: an element may span several lines, attributes may be reordered.
    $xml = [xml](Get-Content $props -Raw)
    foreach ($node in $xml.SelectNodes("//*[local-name()='PackageVersion']")) {
        $include = $node.GetAttribute("Include")
        $version = $node.GetAttribute("Version")
        if ($include -and $version) { $pins[$include.ToLowerInvariant()] = $version }
    }
    return $pins
}

# Expected submodule commit: the gitlink recorded in the parent repository's
# index, i.e. what `git submodule update` restores. $null outside a submodule.
function Get-SubmoduleCommitState {
    param([string]$SubmodulePath)
    # Windows PowerShell turns redirected native stderr into a terminating error
    # under "Stop"; git answering "not a repository" is not one here.
    $ErrorActionPreference = "SilentlyContinue"
    if (-not (Get-Command git -ErrorAction SilentlyContinue)) { return $null }
    $super = git -C $SubmodulePath rev-parse --show-superproject-working-tree 2>$null
    if (-not $super) { return $null }
    $top = git -C $SubmodulePath rev-parse --show-toplevel
    $relative = $top.Substring($super.Length).TrimStart('/')
    $entry = git -C $super ls-files -s -- $relative
    if ("$entry" -notmatch '^160000 ([0-9a-f]+)') { return $null }
    $expected = $Matches[1]
    return [pscustomobject]@{
        Expected = $expected
        Actual   = (git -C $SubmodulePath rev-parse HEAD)
        Super    = $super
        Path     = $relative
    }
}

# The native solver ships without a version resource. The delivered libz3.dll is
# the one of the pinned NuGet package, byte for byte: compare it to that.
function Get-DeployedNativeState {
    param([string]$DeployPath, [string]$NugetRoot, [string]$Z3Pin)
    if (-not $Z3Pin) { return "unverified" }
    $pattern = Join-Path $NugetRoot "microsoft.z3\$Z3Pin\runtimes\win-*\native\libz3.dll"
    $packaged = @(Get-ChildItem -Path $pattern -ErrorAction SilentlyContinue)
    if ($packaged.Count -eq 0) { return "unverified" }
    $delivered = (Get-FileHash (Join-Path $DeployPath "libz3.dll") -Algorithm SHA256).Hash
    foreach ($candidate in $packaged) {
        if ((Get-FileHash $candidate.FullName -Algorithm SHA256).Hash -eq $delivered) { return "ok" }
    }
    return "stale"
}

function Test-DependencyVersionMatches {
    param([string]$Pinned, [string]$Deployed)
    # The pin is a NuGet version ("5.3.2"), the delivered version an assembly
    # version ("5.3.2.0"): the pin is a prefix of the delivered one. Comparison
    # is done on the numeric parts (Major.Minor.Build), the assembly revision
    # being irrelevant. A pin or a delivered version that cannot be parsed
    # numerically (prerelease tag, ...) never matches: the tree is then rebuilt
    # rather than trusted.
    $pinVersion = $null
    $deployedVersion = $null
    if (-not [System.Version]::TryParse($Pinned, [ref]$pinVersion)) { return $false }
    if (-not [System.Version]::TryParse($Deployed, [ref]$deployedVersion)) { return $false }
    if ($pinVersion.Major -ne $deployedVersion.Major) { return $false }
    if ($pinVersion.Minor -ne $deployedVersion.Minor) { return $false }
    $pinBuild = $pinVersion.Build
    $deployedBuild = $deployedVersion.Build
    if ($pinBuild -lt 0) { return $false }
    if ($deployedBuild -lt 0) { return $false }
    return ($pinBuild -eq $deployedBuild)
}

function Get-DeployedDependencyDrift {
    param([string]$DeployPath, [hashtable]$Pins)
    $drift = @()
    $map = @(
        @{ Name = "Microsoft.Z3.dll"; Pin = "microsoft.z3" },
        @{ Name = "ExpressionUtils.dll"; Pin = "miaplaza.expressionutils" }
    )
    foreach ($entry in $map) {
        $pin = $Pins[$entry.Pin]
        if (-not $pin) {
            $drift += "$($entry.Name): pin '$($entry.Pin)' not found"
            continue
        }
        $path = Join-Path $DeployPath $entry.Name
        $version = $null
        try { $version = [System.Reflection.AssemblyName]::GetAssemblyName($path).Version.ToString() } catch { $version = $null }
        if (-not $version) {
            $drift += "$($entry.Name): assembly version unreadable"
            continue
        }
        if (-not (Test-DependencyVersionMatches -Pinned $pin -Deployed $version)) {
            $drift += "$($entry.Name): delivered $version, pinned $pin"
        }
    }
    return $drift
}

# --- idempotency check -----------------------------------------------------------------
# .deploy/ is complete when all 4 required root DLLs AND the nested net8.0
# wrapper variant are present (dual-TFM, CoursIA #32168: root = net10.0 for the
# .NET 10 notebooks, net8.0/ = net8.0 variant for the net9.0 MyIA.AI.Shared
# family -- a root net10.0 DLL raises CS1705 on a net9.0 consumer) AND the
# delivered dependency versions match the pins.
$requiredDlls = @("Z3.Linq.dll", "Microsoft.Z3.dll", "libz3.dll", "ExpressionUtils.dll")
$requiredNested = @("net8.0\Z3.Linq.dll")
$nugetRoot = if ($env:NUGET_PACKAGES) { $env:NUGET_PACKAGES } else { Join-Path $env:USERPROFILE ".nuget\packages" }
$commit = Get-SubmoduleCommitState -SubmodulePath $submodule
$commitDiffers = $commit -and ($commit.Actual -ne $commit.Expected)
$complete = $false
$unverified = @()
if ((Test-Path $deployDir) -and -not $Force) {
    # Building from another commit would not repair anything: refuse.
    if ($commitDiffers) {
        Write-Host "ERROR: the submodule is at commit $($commit.Actual), the repository expects $($commit.Expected)." -ForegroundColor Red
        Write-Host "  Run: git -C `"$($commit.Super)`" submodule update --init -- `"$($commit.Path)`"" -ForegroundColor Yellow
        Write-Host "  or use -Force to build from the commit that is checked out." -ForegroundColor Yellow
        exit 1
    }
    $missing = $requiredDlls | Where-Object { -not (Test-Path (Join-Path $deployDir $_)) }
    $missingNested = $requiredNested | Where-Object { -not (Test-Path (Join-Path $deployDir $_)) }
    if (-not $missing -and -not $missingNested) {
        if (-not $commit) { $unverified += "submodule commit (no parent repository)" }
        $pins = Get-PinnedDependencyVersions -SubmodulePath $submodule
        $drift = @(Get-DeployedDependencyDrift -DeployPath $deployDir -Pins $pins)
        $native = Get-DeployedNativeState -DeployPath $deployDir -NugetRoot $nugetRoot -Z3Pin $pins["microsoft.z3"]
        if ($native -eq "stale") { $drift += "libz3.dll: not the binary of Microsoft.Z3 $($pins['microsoft.z3'])" }
        if ($native -eq "unverified") { $unverified += "libz3.dll (pinned package not in the NuGet cache)" }
        if ($drift.Count -eq 0) {
            $complete = $true
        } else {
            Write-Host ".deploy/ is present but stale: $($drift -join '; ')" -ForegroundColor Yellow
            Write-Host "  -> rebuilding so the delivered dependencies match the pins." -ForegroundColor Yellow
        }
    }
}
if ($complete) {
    if ($unverified.Count -eq 0) {
        Write-Host ".deploy/ already complete (versions match the pins, submodule at the expected commit). Use -Force to rebuild." -ForegroundColor Green
    } else {
        Write-Host ".deploy/ already complete, verification incomplete. Not verified: $($unverified -join '; '). Use -Force to rebuild." -ForegroundColor Yellow
    }
    exit 0
}
if ($commitDiffers) {
    Write-Host "WARNING: building from commit $($commit.Actual), the repository expects $($commit.Expected)." -ForegroundColor Yellow
}

# --- build the wrapper csproj ----------------------------------------------------------
Write-Host "Building Z3.Linq wrapper ($Configuration)..." -ForegroundColor Cyan
& dotnet build $csproj -c $Configuration --nologo 2>&1 | ForEach-Object {
    if ($_ -match "error|Erreur") { Write-Host $_ -ForegroundColor Red }
    elseif ($_ -match "succeeded|réussi|->") { Write-Host $_ -ForegroundColor Gray }
}
if ($LASTEXITCODE -ne 0) {
    Write-Host "ERROR: dotnet build failed (exit $LASTEXITCODE)." -ForegroundColor Red
    exit $LASTEXITCODE
}

# Dual-TFM (#32168) : le csproj du fork est multi-cible (net8.0;net10.0) ;
# les DEUX sorties sont consommees -- root = net10.0, net8.0/ = net8.0.
$buildOutNet10 = Join-Path $submodule "solutions\Z3.Linq\bin\$Configuration\net10.0"
$buildOutNet8 = Join-Path $submodule "solutions\Z3.Linq\bin\$Configuration\net8.0"
$builtWrapper = Join-Path $buildOutNet10 "Z3.Linq.dll"
if (-not (Test-Path $builtWrapper)) {
    Write-Host "ERROR: build succeeded but Z3.Linq.dll (net10.0) not found at $buildOutNet10" -ForegroundColor Red
    exit 1
}
if (-not (Test-Path (Join-Path $buildOutNet8 "Z3.Linq.dll"))) {
    Write-Host "ERROR: build succeeded but Z3.Linq.dll (net8.0) not found at $buildOutNet8" -ForegroundColor Red
    exit 1
}

# Sanity: confirm the fork feature (CollectionHandling) is in the built DLL.
$bytes = [System.IO.File]::ReadAllText($builtWrapper, [System.Text.Encoding]::GetEncoding(28591))
if ($bytes -notmatch "CollectionHandling") {
    Write-Host "WARNING: built Z3.Linq.dll lacks CollectionHandling — is the submodule at the fork commit?" -ForegroundColor Yellow
    Write-Host "  Expected commit 096a6383 (MyIntelligenceAgency/Z3.Linq int[][] fork)." -ForegroundColor Gray
} else {
    Write-Host "  CollectionHandling present (fork feature OK)." -ForegroundColor Green
}

# --- prepare .deploy/ ------------------------------------------------------------------
if (Test-Path $deployDir) { Remove-Item -Recurse -Force $deployDir }
New-Item -ItemType Directory -Path $deployDir -Force | Out-Null

# 1. wrapper + native solver from the local build output.
#    Dual-TFM (#32168) : root = net10.0 (famille notebooks .NET 10),
#    net8.0/ = variante net8.0 (famille net9.0 : MyIA.AI.Shared et ses
#    consommateurs -- la racine net10.0 levere CS1705 sur ces consommateurs).
New-Item -ItemType Directory -Path (Join-Path $deployDir "net8.0") -Force | Out-Null
Copy-Item (Join-Path $buildOutNet10 "Z3.Linq.dll") $deployDir -Force
Copy-Item (Join-Path $buildOutNet8 "Z3.Linq.dll") (Join-Path $deployDir "net8.0") -Force
Copy-Item (Join-Path $buildOutNet8 "libz3.dll") $deployDir -Force

# 2. managed dependencies from the NuGet package cache.
#    Microsoft.Z3 + MiaPlaza.ExpressionUtils are netstandard2.0; dotnet build of a
#    library does not copy managed deps into bin/ (resolved at runtime via deps.json),
#    but #r path-loads in a notebook need them on disk. Pin via the package cache.
if (-not (Test-Path $nugetRoot)) {
    Write-Host "ERROR: NuGet package cache not found at $nugetRoot" -ForegroundColor Red
    Write-Host "  (run the build once to restore packages, or set NUGET_PACKAGES)" -ForegroundColor Yellow
    exit 1
}

# The managed dependencies are resolved from the versions the SOLUTION PINS, not from
# hardcoded ones: solutions/Directory.Packages.props pins Microsoft.Z3 5.3.2 (the
# GitHub-release package installed by scripts/Install-Z3Package.ps1, which nuget.org
# does not carry beyond 4.12.2) and MiaPlaza.ExpressionUtils 1.3.1. Copying 4.12.2 /
# 1.2.0 from the cache -- which is what this script used to do -- silently DOWNGRADED
# the .deploy artifacts: the wrapper was built against 5.3.2/1.3.1 while the managed
# siblings came from an older cache entry, and the mismatch only showed up as a
# byte-size drop in .deploy/ (ExpressionUtils 94208 -> 53760, Microsoft.Z3 266752 ->
# 256944). The pins are read from the props file so the two cannot drift apart.
$propsFile = Join-Path $submodule "solutions\Directory.Packages.props"
if (-not (Test-Path $propsFile)) {
    Write-Host "ERROR: Directory.Packages.props not found at: $propsFile" -ForegroundColor Red
    exit 1
}

$pins = Get-PinnedDependencyVersions -SubmodulePath $submodule
foreach ($required in @("microsoft.z3", "miaplaza.expressionutils")) {
    if (-not $pins.ContainsKey($required)) {
        Write-Host "ERROR: no PackageVersion pin for '$required' in $propsFile" -ForegroundColor Red
        exit 1
    }
}

$z3Managed = Join-Path $nugetRoot ("microsoft.z3\{0}\lib\netstandard2.0\Microsoft.Z3.dll" -f $pins["microsoft.z3"])
$exprUtils = Join-Path $nugetRoot ("miaplaza.expressionutils\{0}\lib\netstandard2.0\ExpressionUtils.dll" -f $pins["miaplaza.expressionutils"])
Write-Host "  Pinned deps: Microsoft.Z3 $($pins['microsoft.z3']), MiaPlaza.ExpressionUtils $($pins['miaplaza.expressionutils'])" -ForegroundColor Gray

foreach ($dep in @(@{Path=$z3Managed; Name="Microsoft.Z3.dll"}, @{Path=$exprUtils; Name="ExpressionUtils.dll"})) {
    if (Test-Path $dep.Path) {
        Copy-Item $dep.Path (Join-Path $deployDir $dep.Name) -Force
    } else {
        Write-Host "ERROR: dependency not found in NuGet cache: $($dep.Path)" -ForegroundColor Red
        Write-Host "  Run: dotnet restore $csproj  (then re-run this script)" -ForegroundColor Yellow
        exit 1
    }
}

# --- verify ----------------------------------------------------------------------------
Write-Host ""
Write-Host "=== .deploy/ contents ===" -ForegroundColor Cyan
Get-ChildItem $deployDir -Filter "*.dll" | ForEach-Object {
    Write-Host ("  {0,-22} {1,8} KB" -f $_.Name, [int]($_.Length/1KB)) -ForegroundColor Gray
}

$missing = $requiredDlls | Where-Object { -not (Test-Path (Join-Path $deployDir $_)) }
$missingNested = $requiredNested | Where-Object { -not (Test-Path (Join-Path $deployDir $_)) }
if ($missing -or $missingNested) {
    Write-Host ""
    Write-Host "FAILED: missing DLLs: $(@($missing) + @($missingNested) -join ', ')" -ForegroundColor Red
    exit 1
}

Write-Host ""
Write-Host "=== Z3.Linq fork build complete ===" -ForegroundColor Green
Write-Host ".deploy/ ready at: $deployDir" -ForegroundColor Cyan
Write-Host ""
Write-Host "Notebook cell 1 should now resolve:" -ForegroundColor White
Write-Host '  #r "../Z3.Linq/.deploy/Microsoft.Z3.dll"' -ForegroundColor Gray
Write-Host '  #r "../Z3.Linq/.deploy/Z3.Linq.dll"' -ForegroundColor Gray
Write-Host '  #r "../Z3.Linq/.deploy/ExpressionUtils.dll"' -ForegroundColor Gray
exit 0
