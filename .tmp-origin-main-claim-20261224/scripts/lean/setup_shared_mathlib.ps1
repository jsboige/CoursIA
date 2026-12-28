<#
.SYNOPSIS
    Mutualise les checkouts Mathlib des projets Lean du depot via NTFS junctions.

.DESCRIPTION
    Issue #2611 : ~12 projets Lake embarquent chacun leur checkout Mathlib
    (~61 GB cumules). Ce script detecte les projets partageant EXACTEMENT le
    meme lake-manifest.json (toutes deps transitives, pas seulement mathlib)
    et le meme lean-toolchain, puis remplace leurs checkouts mathlib par des
    junctions NTFS vers un cache central `.mathlib-cache/<toolchain>-<rev8>/`.

    Precondition validee empiriquement (test 2026-06-10, social_choice_lean ->
    cooperative_games_lean) : les traces Lake sont stables au deplacement
    physique du checkout — build a travers la junction = pur replay
    (3327 jobs, 0 recompilation), A CONDITION que lake-manifest.json soit
    identique sur TOUS les packages transitifs et que le lean-toolchain soit
    identique. Le script refuse de grouper sinon.

    Les junctions NTFS ne requierent PAS d'elevation admin. La suppression
    d'une junction (`cmd /c rmdir`) ne supprime que le lien, jamais la cible.

    Validation du cache (#18584) : un cache pre-existant n'est reutilise que
    s'il est peuple (sources Mathlib presentes), porte son .git et pointe sur
    la revision du groupe. Un reste vide ou avorte est purge et repeuple
    depuis un donneur ; sans donneur, le groupe est skip AVANT toute jonction
    (incident #13962 : jonctions vers un cache vide, puis `lake build` tentant
    un checkout sur le repo parent). Avant tout `lake build`, la presence de
    .git dans le checkout mathlib jonctionne est verifiee -- sans elle, lake
    refusé (isolation git du repo parent). Le Rollback purge les restes de
    cache invalides au lieu de les laisser empoisonner le Apply suivant.

    Conformite au disque de share-state.json (#21454) : l'etat est persiste apres
    CHAQUE membre (un run interrompu laisse un etat conforme aux membres traites,
    et les membres non traites conservent leur entree anterieure), et seuls les
    membres dont la jonction pointe vers le cache du groupe y survivent -- un
    membre rollbacke par -Build n'est plus reintroduit par la fusion avec l'etat
    anterieur. Il est consigne dans `rolledBack`, marque needsProvision quand le
    rollback a laissé .lake/packages/mathlib ABSENT (a re-approvisionner par le
    prochain lake build).

    Reversibilite du rollback (#13962) : un membre SANS backup physique peut
    avoir detenu une JONCTION (cache etranger, cible perimee) avant l'Apply.
    L'Apply a.repointe cette jonction vers le cache du groupe ; le rollback la
    rebranche sur sa cible d'origine au lieu de laisser
    .lake/packages/mathlib ABSENT (incident mesure le 15/12 sur ai-01 : rollback
    de knot_lean SANS backup, mathlib absent apres le geste). La cible
    d'origine est consignes dans `previousTarget` -- une jonction qui visait DEJA
    le cache du groupe n'est pas restituable : ce membre etait mutualise avant
    l'Apply, et un membre rollbacke ne doit pas rester declare mutualise
    (#21454).

    Desambiguation de groupId (#13962) : deux groupes de manifests distincts
    (graphs de dependances differents) peuvent partager le MEME couple
    (toolchain, revision mathlib). Chacun recoit alors un suffixe derive du
    SHA-256 de sa cle de groupe -- cache et share-state.json ne se melangent
    plus ; sans collision, l'ID historique toolchain-rev8 est preserve.

    Libelles du Scan pour une jonction qui ne vise pas le cache de son groupe
    (#13962, arbitrage c) : JONCTION AUTRE GROUPE (nom different, cache peuple,
    oleans servis, revision comparee a celle du manifest) ; JONCTION CACHE VIDE
    (reste de tentative echouee : le membre est casse) ; JONCTION PENDANTE
    (cible disparue). Un ecart de nom de groupe sur un cache peuple ne demande
    aucune reparation.

.PARAMETER Mode
    Scan     : inventaire des projets, groupes mutualisables, economies estimees. Aucune modification.
    Apply    : cree le cache partage + junctions pour les groupes eligibles. Reversible (backups .bak-2611 + share-state.json, conforme au disque #21454).
    Verify   : compare distinct_code_sorry avant/apres sur les lacs jonctionnes (via count_code_sorry.py --json). Echoue si regression.
    Rollback : restaure les checkouts physiques depuis les backups (lit share-state.json) ; signale les membres absents a re-approvisionner (#21454).

.PARAMETER Group
    (Apply/Rollback) Restreint aux groupes dont la cle contient cette chaine
    (ex: '1c1dadbc' = prefixe rev mathlib). Sans filtre, Apply traite TOUS les groupes eligibles.

.PARAMETER Build
    (Apply) Apres junction, lance `lake build` dans chaque projet membre.
    Si un build echoue, rollback automatique de CE membre (junction retiree, checkout physique restaure).

.PARAMETER RemoveBackups
    (Apply) Apres un build verifie SUCCESS pour un membre, supprime son backup
    `mathlib.bak-2611` (c'est la qu'on recupere l'espace disque). Sans ce flag,
    les backups restent en place et AUCUN espace n'est libere — c'est le mode sur.
    Requiert -Build.

.EXAMPLE
    pwsh scripts/lean/setup_shared_mathlib.ps1 -Mode Scan
    pwsh scripts/lean/setup_shared_mathlib.ps1 -Mode Apply -Group 1c1dadbc -Build
    pwsh scripts/lean/setup_shared_mathlib.ps1 -Mode Rollback -Group 1c1dadbc

.NOTES
    - Ne PAS lancer `lake update` dans un projet junctionne : cela muterait le
      checkout partage pour tous les membres du groupe. Mettre a jour =
      Rollback d'abord, update, puis re-Scan/Apply.
    - `.mathlib-cache/` est gitignore (artefact local, jamais committe).
    - Voir #2611 pour l'inventaire des groupes et le plan d'alignement des
      manifests (etape 2) qui elargira les groupes mutualisables.
#>
#Requires -Version 7.0
[CmdletBinding()]
param(
    [Parameter(Mandatory)]
    [ValidateSet('Scan', 'Apply', 'Verify', 'Rollback')]
    [string]$Mode,

    [string]$Group = '',

    [switch]$Build,

    [switch]$RemoveBackups,

    [switch]$RecordBaseline
)

$ErrorActionPreference = 'Stop'

$RepoRoot = (& git rev-parse --show-toplevel 2>$null)
if (-not $RepoRoot) { throw "Pas dans un depot git." }
$RepoRoot = $RepoRoot -replace '/', '\'
$CacheRoot = Join-Path $RepoRoot '.mathlib-cache'
$BackupSuffix = '.bak-2611'

if ($RemoveBackups -and -not $Build) {
    throw "-RemoveBackups requiert -Build : on ne supprime un backup qu'apres un build verifie SUCCESS."
}

if ($RecordBaseline -and $Mode -ne 'Apply') {
    throw "-RecordBaseline requiert -Mode Apply : la baseline est posee juste avant la premiere jonction."
}

# Record baseline : echantillonne distinct_code_sorry AVANT toute jonction pour Verify ulterieur.
if ($RecordBaseline) {
    Write-Host "RecordBaseline : echantillonnage distinct_code_sorry avant Apply..."
    $currentJson = & python scripts/lean/count_code_sorry.py --json 2>&1
    if ($LASTEXITCODE -ne 0) {
        throw "count_code_sorry.py a echoue (exit $LASTEXITCODE) -- baseline non posable. Annule."
    }
    $current = $currentJson | ConvertFrom-Json
    $baselinePath = Join-Path $CacheRoot 'verify-baseline.json'
    New-Item -ItemType Directory -Force -Path $CacheRoot | Out-Null
    [ordered]@{
        capturedAt = (Get-Date -Format 'o')
        capturedFrom = "Apply -Group '$Group' -RecordBaseline (machine=$($env:COMPUTERNAME))"
        lakes = @($current.lakes | ForEach-Object {
            [ordered]@{
                lake = $_.lake
                distinct_code_sorry = [int]$_.distinct_code_sorry
            }
        })
    } | ConvertTo-Json -Depth 4 | Set-Variable baselineJson
    # utf8NoBOM n'existe pas sous PowerShell 5.1 (abort mesure, incident 2026-06-11) :
    # forme canonique UTF8Encoding($false), valide 5.1 et 7.x (#21896)
    [System.IO.File]::WriteAllText($baselinePath, $baselineJson, (New-Object System.Text.UTF8Encoding($false)))
    Write-Host "Baseline posee : $baselinePath ($((($current.lakes | Measure-Object).Count)) lacs)"
}

function Get-DirSizeGB([string]$Path) {
    if (-not (Test-Path $Path)) { return 0.0 }
    $sum = (Get-ChildItem -LiteralPath $Path -Recurse -File -Force -ErrorAction SilentlyContinue |
        Measure-Object Length -Sum).Sum
    if (-not $sum) { return 0.0 }
    return [Math]::Round($sum / 1GB, 2)
}

function Test-IsJunction([string]$Path) {
    if (-not (Test-Path -LiteralPath $Path)) { return $false }
    $item = Get-Item -LiteralPath $Path -Force
    return [bool]($item.Attributes -band [IO.FileAttributes]::ReparsePoint)
}

# --- Cible d'une jonction (#13962) ---
# `Test-IsJunction` repond a « un lien existe-t-il ? », jamais a « vers quoi pointe-t-il ? ».
# Un membre dont la jonction vise un cache ETRANGER ou PERIME (autre groupe, cible disparue)
# reste casse alors que les deux modes le declarent sain : `Scan` affichait `JUNCTIONED` et
# `Apply` « junction existante », sans jamais relire la cible -- le geste cense reparer ne
# repointait rien. Mesure po-2025 (2026-10-09) : apres un `Apply` rc=0 qui a repeuple le cache
# du groupe et restaure 21 lakes, `percolation_lean` et `argumentation_lean` pointaient encore
# sur `leanprover_lean4_v4.32.1-520045ab\mathlib`, cache vide d'un groupe etranger, alors que
# les deux sont membres `db584cd6` (toolchain `leanprover/lean4:v4.33.0`).
# La casse vient du cache VIDE, pas du nom de groupe : sur un cache peuple d'un
# autre groupe, la jonction sert les oleans deja compiles (mesure po-2023 du
# 29/11, arbitrage c). Le Scan nomme donc JONCTION AUTRE GROUPE et JONCTION
# CACHE VIDE separement (Get-CacheTargetState).
# Symetrique cote mesure : `scripts/lean/check_mathlib_cache.py` (meme angle mort, corrige le
# 2026-10-08, jonctions pendantes 14 -> 0).

function Get-JunctionTarget([string]$Path) {
    if (-not (Test-IsJunction $Path)) { return $null }
    $item = Get-Item -LiteralPath $Path -Force
    $t = @($item.Target) | Where-Object { $_ } | Select-Object -First 1
    if (-not $t) { return $null }
    return ([string]$t) -replace '^\\\\\?\\', ''
}

function Test-JunctionPointsTo([string]$Path, [string]$Expected) {
    $t = Get-JunctionTarget $Path
    if (-not $t) { return $false }
    $a = $t.TrimEnd('\')
    $b = ([string]$Expected).TrimEnd('\')
    return [string]::Equals($a, $b, [StringComparison]::OrdinalIgnoreCase)
}

# --- Discovery : tous les projets Lake traques par git (lake-manifest.json) ---

function Get-LeanProjects {
    $manifests = & git -C $RepoRoot ls-files --cached --others --exclude-standard -- '*lake-manifest.json' |
        Where-Object { $_ -notmatch '\.lake/' }
    $projects = @()
    foreach ($rel in $manifests) {
        $manifestPath = Join-Path $RepoRoot ($rel -replace '/', '\')
        if (-not (Test-Path -LiteralPath $manifestPath)) { continue }
        $projDir = Split-Path $manifestPath -Parent
        try {
            $manifest = Get-Content -LiteralPath $manifestPath -Raw | ConvertFrom-Json
        } catch {
            Write-Warning "Manifest illisible, ignore : $rel"
            continue
        }
        $packages = @($manifest.packages)
        $pkgDetails = @($packages | Sort-Object name | ForEach-Object {
            [pscustomobject]@{
                Name = $_.name
                Rev  = $_.rev
                Url  = $_.url
                Type = $_.type
            }
        })
        $mathlibPkg = $packages | Where-Object { $_.name -eq 'mathlib' }
        if (-not $mathlibPkg) { continue }  # projet core-only ou sans mathlib : rien a mutualiser

        $toolchainFile = Join-Path $projDir 'lean-toolchain'
        $toolchain = if (Test-Path -LiteralPath $toolchainFile) {
            (Get-Content -LiteralPath $toolchainFile -Raw).Trim()
        } else { '<missing>' }

        # Cle de groupe : toolchain + (name,rev) TRIES de TOUTES les deps transitives.
        # Precondition durcie du test 2026-06-10 : mathlib seul ne suffit pas,
        # le replay Lake exige l'identite de tout le graphe de packages.
        $pairs = $packages | Sort-Object name | ForEach-Object { "$($_.name)=$($_.rev)" }
        $groupKey = "$toolchain|$($pairs -join ';')"

        $mathlibDir = Join-Path $projDir '.lake\packages\mathlib'
        $projects += [pscustomobject]@{
            RelPath     = $rel -replace '/lake-manifest\.json$', ''
            ProjDir     = $projDir
            Toolchain   = $toolchain
            MathlibRev  = $mathlibPkg.rev
            GroupKey    = $groupKey
            # Paires "name=rev" du graphe de dependances : sert au diagnostic de
            # fragmentation (deux groupes distincts qui partagent la MEME revision
            # mathlib). Sans elles, le rapport ne dit pas POURQUOI un groupe est
            # isole, et l'operateur ne peut pas trancher "drift alignable" vs
            # "dependances reelles" -- c'est exactement la decision de #2611 etape 2.
            PackagePairs = @($pairs)
            PackageDetails = @($pkgDetails)
            MathlibDir  = $mathlibDir
            HasCheckout = (Test-Path -LiteralPath $mathlibDir)
            IsJunction  = (Test-IsJunction $mathlibDir)
        }
    }
    return $projects
}

# --- Desambiguation de groupId (#13962) ---
# La cle de groupe (GroupKey) porte TOUT le graphe de dependances ; le groupId
# historique, lui, n'encodait que (toolchain, rev8 mathlib). Deux groupes de
# manifests distincts partageant ce couple recevaient le MEME groupId : meme
# cache, meme share-state.json, et l'Apply jonctionnait le second groupe dans
# le cache du premier (Test-CacheValid ne compare que la revision mathlib) --
# les traces .lake/build du cache, compilees contre les deps du premier groupe,
# etaient rejouees par le second. Quand le bucket (toolchain, rev mathlib)
# porte plusieurs groupes de manifests, chaque groupe recoit un suffixe = 8
# premiers hex du SHA-256 de SON GroupKey : deterministe, independent de
# l'ordre de decouverte, et l'ID encode desormais la divergence reelle.

function Get-GroupKeyHash([string]$GroupKey) {
    $sha = [System.Security.Cryptography.SHA256]::Create()
    try {
        $bytes = $sha.ComputeHash([System.Text.Encoding]::UTF8.GetBytes($GroupKey))
        return (($bytes[0..3] | ForEach-Object { $_.ToString('x2') }) -join '')
    } finally { $sha.Dispose() }
}

function Get-BucketGroupCounts([object[]]$Groups) {
    # Multiplicite du bucket (toolchain, revision mathlib) en nombre de GROUPES
    # DE MANIFESTS distincts -- pas de projets. C'est elle qui decide si l'ID
    # historique suffit ou entre en collision. Se calcule sur TOUS les groupes
    # (y compris isoles) : Scan et Apply doivent rendre le meme verdict.
    $counts = @{}
    foreach ($g in $Groups) {
        $m = @($g.Group)[0]
        $revKey = "$($m.Toolchain)|$($m.MathlibRev)"
        if ($counts.ContainsKey($revKey)) { $counts[$revKey]++ } else { $counts[$revKey] = 1 }
    }
    return $counts
}

function Get-GroupId([object]$Members, [hashtable]$BucketGroupCounts = $null) {
    $toolchainSafe = ($Members[0].Toolchain -replace '[^A-Za-z0-9.\-]', '_') -replace '^.*[:/]', ''
    $rev8 = $Members[0].MathlibRev.Substring(0, 8)
    if ($BucketGroupCounts) {
        $revKey = "$($Members[0].Toolchain)|$($Members[0].MathlibRev)"
        if ($BucketGroupCounts[$revKey] -gt 1) {
            return "$toolchainSafe-$rev8-$(Get-GroupKeyHash $Members[0].GroupKey)"
        }
    }
    return "$toolchainSafe-$rev8"
}

function Get-ShareStatePath([string]$GroupId) {
    return Join-Path (Join-Path $CacheRoot $GroupId) 'share-state.json'
}

# --- Validation du cache (#18584) ---
# Un cache pre-existant n'est reutilisable QUE s'il est peuple, porte son .git
# (sinon `git` des commandes lake remonte au repo parent CoursIA) et pointe sur
# la revision attendue du groupe. Incident fondateur 30/09 (#13962) : un reste
# VIDE d'une tentative echouee etait jonctionne tel quel vers tous les membres.

function Test-CacheValid([string]$CacheMathlib, [string]$ExpectedRev) {
    if (-not (Test-Path -LiteralPath $CacheMathlib)) {
        return @{ Valid = $false; Reason = 'introuvable' }
    }
    $gitDir = Join-Path $CacheMathlib '.git'
    if (-not (Test-Path -LiteralPath $gitDir)) {
        return @{ Valid = $false; Reason = "pas de .git ($gitDir) -- git opererait sur le repo parent" }
    }
    # Non-vide : au-dela du .git, un checkout Mathlib a des sources (Mathlib.lean, Mathlib/).
    $hasSources = (Test-Path -LiteralPath (Join-Path $CacheMathlib 'Mathlib.lean')) -or
                  (Test-Path -LiteralPath (Join-Path $CacheMathlib 'Mathlib'))
    if (-not $hasSources) {
        return @{ Valid = $false; Reason = 'aucune source Mathlib (Mathlib.lean / Mathlib/) -- reste de tentative echouee' }
    }
    $headRev = (& git -C $CacheMathlib rev-parse HEAD 2>$null)
    if ($LASTEXITCODE -ne 0 -or -not $headRev) {
        return @{ Valid = $false; Reason = 'rev-parse HEAD illisible dans le cache' }
    }
    if ($headRev -ne $ExpectedRev) {
        return @{ Valid = $false; Reason = "revision $headRev != attendue $ExpectedRev" }
    }
    return @{ Valid = $true; Reason = "rev $headRev" }
}

# --- Etat d'une CIBLE de jonction (#13962, arbitrage c du 29/11) ---
# « JONCTION PERIMEE » confondait deux situations sans rapport :
#   - un cache d'un AUTRE groupe de manifests : nom different, cache PEUPLE,
#     oleans deja compiles -- la jonction les sert tels quels (mesure po-2023
#     du 29/11 : build de galois_lean RC=0 en 34 min a travers la jonction,
#     aucun olean du cache reecrit) ;
#   - un cache VIDE : reste de tentative echouee -- le membre est casse
#     (incident fondateur #13962).
# Seule la seconde demande une reparation : le rapport doit les separer.
# L'etat est memorise par chemin : plusieurs membres visent le meme cache, il
# n'est parcouru qu'une fois.

$script:CacheTargetStates = @{}

function Get-CacheTargetState([string]$Target, [string]$ExpectedRev) {
    $key = "$($Target.TrimEnd('\'))|$ExpectedRev"
    if ($script:CacheTargetStates.ContainsKey($key)) { return $script:CacheTargetStates[$key] }
    $state = @{
        Populated      = $false
        HasGit         = $false
        OleanCount     = 0
        GroupName      = $null
        UnderCacheRoot = $false
        RevNote        = ''
    }
    if (Test-Path -LiteralPath $Target) {
        # Meme critere de peuplement que Test-CacheValid : un checkout Mathlib
        # porte ses sources (Mathlib.lean, Mathlib/) ; sans elles, reste vide.
        $state.Populated = (Test-Path -LiteralPath (Join-Path $Target 'Mathlib.lean')) -or
                           (Test-Path -LiteralPath (Join-Path $Target 'Mathlib'))
        $state.HasGit = (Test-Path -LiteralPath (Join-Path $Target '.git'))
        # Les oleans servis par la jonction sont ceux du cache compile.
        $oleanRoot = Join-Path $Target '.lake\build\lib\lean'
        if (-not (Test-Path -LiteralPath $oleanRoot)) { $oleanRoot = $Target }
        # Attention : `@(... | Measure-Object).Count` compterait les objets
        # MeasureInfo (donc 1) et non les fichiers -- on materialise la liste.
        $state.OleanCount = @(Get-ChildItem -LiteralPath $oleanRoot -Recurse -Filter '*.olean' -File -Force -ErrorAction SilentlyContinue).Count
        # Nom de groupe du cache vise : un cache vit dans <CacheRoot>/<groupId>/mathlib.
        $cacheDir = Split-Path $Target -Parent
        $state.GroupName = Split-Path $cacheDir -Leaf
        $state.UnderCacheRoot = [string]::Equals((Split-Path $cacheDir -Parent), $CacheRoot.TrimEnd('\'),
            [StringComparison]::OrdinalIgnoreCase)
        if ($state.Populated) {
            $headRev = $null
            if ($state.HasGit) { $headRev = (& git -C $Target rev-parse HEAD 2>$null) }
            if (-not $state.HasGit) { $state.RevNote = 'sans .git' }
            elseif (-not $headRev) { $state.RevNote = 'revision illisible' }
            elseif ($headRev -ne $ExpectedRev) { $state.RevNote = "REVISION DIFFERENTE ($(Get-ShortRev $headRev))" }
            else { $state.RevNote = 'meme revision' }
        }
    }
    $script:CacheTargetStates[$key] = $state
    return $state
}

# --- Diagnostic de fragmentation par revision (#4363) ---
#
# La cle de groupe est stricte (TOUTES les dependances transitives). Un groupe
# "isole" peut l'etre pour deux raisons TRES differentes :
#   - DRIFT : meme jeu de dependances, une revision diverge -> alignable par
#     l'etape 2 de #2611 ;
#   - DEPENDANCES REELLES : les jeux de dependances diffèrent -> l'alignement
#     exigerait de changer les imports du lac (hors perimetre de l'outillage).
# Sans cette distinction, le rapport disait "isole" et rien d'autre : l'economie
# perdue etait invisible, et la decision "faut-il aligner ?" ne se prenait pas.

function Get-ShortRev([string]$Rev) {
    if (-not $Rev) { return '<vide>' }
    if ($Rev.Length -le 8) { return $Rev }
    return $Rev.Substring(0, 8)
}

function Get-PairMap([object[]]$Details) {
    $map = @{}
    foreach ($p in @($Details)) {
        $map[$p.Name] = $p
    }
    return $map
}

function Format-Package([object]$Pkg) {
    if (-not $Pkg) { return '<inconnu>' }
    # Une dependance LOCALE (type "path") n'a ni revision ni URL dans le
    # manifest : les afficher en "<vide>" / "<url absente>" produisait un
    # leurre (revue Hermes sur #21790). On ne nomme que ce qui existe.
    if ($Pkg.Type -eq 'path') { return "$($Pkg.Name) (path)" }
    $url = if ($Pkg.Url) { $Pkg.Url } else { '<url absente>' }
    return "$($Pkg.Name) [$(Get-ShortRev $Pkg.Rev)] ($($Pkg.Type), $url)"
}

function Compare-ManifestGroups([object]$A, [object]$B) {
    $mapA = Get-PairMap $A.PackageDetails
    $mapB = Get-PairMap $B.PackageDetails
    $namesA = @($mapA.Keys)
    $namesB = @($mapB.Keys)
    $onlyA = @($namesA | Where-Object { -not $mapB.ContainsKey($_) } | Sort-Object)
    $onlyB = @($namesB | Where-Object { -not $mapA.ContainsKey($_) } | Sort-Object)
    $shared = @($namesA | Where-Object { $mapB.ContainsKey($_) } | Sort-Object)
    $drift = @()
    foreach ($n in $shared) {
        if ($mapA[$n].Rev -ne $mapB[$n].Rev) {
            $drift += "$n ($(Get-ShortRev $mapA[$n].Rev) -> $(Get-ShortRev $mapB[$n].Rev))"
        }
    }
    $kind =
        if ($drift.Count -gt 0 -and $onlyA.Count -eq 0 -and $onlyB.Count -eq 0) { 'DRIFT' }
        elseif ($drift.Count -eq 0 -and ($onlyA.Count + $onlyB.Count) -gt 0) { 'DEPENDANCES REELLES' }
        else { 'ECART MIXTE' }
    return [pscustomobject]@{
        Kind    = $kind
        Drift   = $drift
        OnlyA   = @($onlyA | ForEach-Object { $mapA[$_] })
        OnlyB   = @($onlyB | ForEach-Object { $mapB[$_] })
    }
}

# Une dependance de type "path" pointe dans le depot : elle ne touche pas le
# contenu du checkout Mathlib partage. Une dependance "git" est externe et peut
# appartenir au graphe de build de Mathlib (aesop, batteries, proofwidgets...)
# -- la qualite de la fusion ne se tranche donc pas sur le type seul.
function Split-PackageKinds([object[]]$Pkgs) {
    return [pscustomobject]@{
        Local    = @($Pkgs | Where-Object { $_.Type -eq 'path' })
        External = @($Pkgs | Where-Object { $_.Type -ne 'path' })
    }
}

# --- Scan ---

function Invoke-Scan {
    $projects = Get-LeanProjects
    if (-not $projects) { Write-Host "Aucun projet Lake avec mathlib trouve."; return }

    Write-Host "=== Projets Lake avec dependance mathlib ($($projects.Count)) ===`n"
    $groups = $projects | Group-Object GroupKey | Sort-Object Count -Descending
    $totalSavings = 0.0

    # Regroupement secondaire par (toolchain, revision mathlib) : c'est l'artefact
    # reellement partage. Deux groupes de manifests distincts qui portent la MEME
    # revision sont des fragments d'un meme cluster -- le rapport doit le dire.
    $revBuckets = @{}
    foreach ($g in $groups) {
        $m = @($g.Group)
        $revKey = "$($m[0].Toolchain)|$($m[0].MathlibRev)"
        if (-not $revBuckets.ContainsKey($revKey)) { $revBuckets[$revKey] = @() }
        $revBuckets[$revKey] = @($revBuckets[$revKey]) + @($g)
    }
    $bucketCounts = Get-BucketGroupCounts $groups

    foreach ($g in $groups) {
        $members = @($g.Group)
        $groupId = Get-GroupId $members $bucketCounts
        $cacheMathlib = Join-Path (Join-Path $CacheRoot $groupId) 'mathlib'
        $shareable = $members.Count -ge 2
        $revKey = "$($members[0].Toolchain)|$($members[0].MathlibRev)"
        $fragmentCount = @($revBuckets[$revKey]).Count
        $tag = if ($shareable) { 'MUTUALISABLE' } else { 'isole' }
        $fragmentNote = if ($fragmentCount -gt 1) { " -- revision partagee par $fragmentCount groupes" } else { '' }
        Write-Host "--- Groupe $groupId [$tag$fragmentNote] : toolchain=$($members[0].Toolchain) mathlib=$($members[0].MathlibRev.Substring(0,8)) ---"

        $sizes = @{}
        foreach ($m in $members) {
            $status =
                if ($m.IsJunction) {
                    # (#13962) « un lien existe » n'est pas « le lien est bon » : la cible se lit.
                    # Un ecart de nom de groupe sur un cache peuple n'est pas un cache vide
                    # (arbitrage c) : seul le second laisse le membre casse.
                    $tgt = Get-JunctionTarget $m.MathlibDir
                    if (Test-JunctionPointsTo $m.MathlibDir $cacheMathlib) { 'JUNCTIONED' }
                    elseif (-not $tgt -or -not (Test-Path -LiteralPath $tgt)) { 'JONCTION PENDANTE (cible disparue)' }
                    else {
                        $tstate = Get-CacheTargetState $tgt $m.MathlibRev
                        if (-not $tstate.Populated) { "JONCTION CACHE VIDE (reste de tentative echouee) -> $tgt" }
                        elseif (-not $tstate.UnderCacheRoot) {
                            "JONCTION HORS CACHE (cible peuplee, $($tstate.OleanCount) olean, $($tstate.RevNote)) -> $tgt"
                        }
                        else {
                            "JONCTION AUTRE GROUPE ($($tstate.GroupName), $($tstate.RevNote)) : cache peuple, $($tstate.OleanCount) olean -> $tgt"
                        }
                    }
                }
                elseif ($m.HasCheckout) {
                    $sz = Get-DirSizeGB $m.MathlibDir
                    $sizes[$m.RelPath] = $sz
                    "checkout physique ($sz GB)"
                }
                else { 'pas de checkout local' }
            Write-Host ("  {0,-70} {1}" -f $m.RelPath, $status)
        }
        if ($shareable -and $sizes.Count -ge 2) {
            $vals = @($sizes.Values | Sort-Object -Descending)
            $savings = [Math]::Round(($vals | Select-Object -Skip 1 | Measure-Object -Sum).Sum, 2)
            $totalSavings += $savings
            Write-Host "  => economie potentielle : $savings GB (garder le plus gros comme donneur)"
        }
        Write-Host ''
    }
    Write-Host "=== Economie totale potentielle (groupes en l'etat) : $([Math]::Round($totalSavings,2)) GB ==="

    # --- Diagnostic : une MEME revision mathlib portee par plusieurs groupes ---
    $fragmented = @($revBuckets.GetEnumerator() | Where-Object { @($_.Value).Count -gt 1 })
    if ($fragmented.Count -gt 0) {
        Write-Host ''
        Write-Host '=== Diagnostic : revision mathlib partagee par plusieurs groupes de manifests ==='
        foreach ($bucket in $fragmented) {
            $bucketGroups = @($bucket.Value)
            $first = @($bucketGroups[0].Group)[0]
            $totalMembers = 0
            foreach ($bg in $bucketGroups) { $totalMembers += @($bg.Group).Count }
            Write-Host "  toolchain=$($first.Toolchain) mathlib=$($first.MathlibRev.Substring(0,8)) : $($bucketGroups.Count) groupes de manifests distincts ($totalMembers projets)"
            for ($i = 0; $i -lt $bucketGroups.Count; $i++) {
                $gm = @($bucketGroups[$i].Group)
                $names = ($gm | ForEach-Object { $_.RelPath }) -join ', '
                Write-Host "    [groupe $i] $names ($($gm.Count) membre(s))"
            }
            for ($i = 0; $i -lt $bucketGroups.Count; $i++) {
                for ($j = $i + 1; $j -lt $bucketGroups.Count; $j++) {
                    $a0 = (@($bucketGroups[$i].Group))[0]
                    $b0 = (@($bucketGroups[$j].Group))[0]
                    $cmp = Compare-ManifestGroups $a0 $b0
                    Write-Host "    ecart groupe $i <-> groupe $j : $($cmp.Kind)"
                    foreach ($d in $cmp.Drift) { Write-Host "      revision divergente : $d" }
                    $splitA = Split-PackageKinds $cmp.OnlyA
                    $splitB = Split-PackageKinds $cmp.OnlyB
                    if ($splitA.External.Count -gt 0) {
                        Write-Host "      dependances EXTERNES absentes du groupe $j : $(($splitA.External | ForEach-Object { Format-Package $_ }) -join ', ')"
                    }
                    if ($splitA.Local.Count -gt 0) {
                        Write-Host "      dependances LOCALES (path) absentes du groupe $j : $(($splitA.Local | ForEach-Object { Format-Package $_ }) -join ', ')"
                    }
                    if ($splitB.External.Count -gt 0) {
                        Write-Host "      dependances EXTERNES absentes du groupe $i : $(($splitB.External | ForEach-Object { Format-Package $_ }) -join ', ')"
                    }
                    if ($splitB.Local.Count -gt 0) {
                        Write-Host "      dependances LOCALES (path) absentes du groupe $i : $(($splitB.Local | ForEach-Object { Format-Package $_ }) -join ', ')"
                    }
                }
            }
            Write-Host "    => 1 checkout Mathlib conserve au lieu de $totalMembers si les manifests sont alignes (#2611 etape 2)"
            # (#13962) Ces groupes de manifests distincts partageaient le MEME
            # groupId historique (toolchain + rev8) : meme cache, meme
            # share-state.json. Le groupId encode desormais la divergence
            # (suffixe SHA-256 du GroupKey) -- la collision ne se produit plus,
            # le rapport nomme les IDs effectivement attribues.
            $ids = @($bucketGroups | ForEach-Object { Get-GroupId @($_.Group) $bucketCounts } | Select-Object -Unique)
            if ($ids.Count -gt 1) {
                Write-Host "    => groupId desambiguises (un cache par groupe de manifests) : $($ids -join ' | ')"
            }
        }
    }
    Write-Host "Note : l'alignement des manifests (#2611 etape 2) peut elargir les groupes."
}

# --- Apply ---

function Remove-DirRobust([string]$Path) {
    # Remove-Item echoue sur les artefacts Mathlib (chemins > 260 chars) meme avec
    # le prefixe \\?\ (incident 2026-06-11, purge mathlib.bak-2611 de calibration_lean).
    # Fallback : robocopy /MIR depuis un dossier vide (gere les long paths nativement).
    if (-not (Test-Path -LiteralPath $Path)) { return }
    try { Remove-Item -LiteralPath $Path -Recurse -Force -ErrorAction Stop } catch {}
    if (Test-Path -LiteralPath $Path) {
        $empty = New-Item -ItemType Directory -Force -Path (Join-Path $env:TEMP "empty-2611")
        robocopy $empty.FullName $Path /MIR /NFL /NDL /NJH /NJS /NP /R:2 /W:1 | Out-Null
        cmd /c "rd /s /q `"$Path`"" 2>$null
        Remove-Item $empty.FullName -Force -ErrorAction SilentlyContinue
    }
    if (Test-Path -LiteralPath $Path) {
        throw "Suppression impossible : $Path"
    }
}

function Restore-Member([object]$Member, [string]$PreviousTarget = '') {
    # Retire la junction (lien seul) et restaure le backup physique si present.
    if (Test-IsJunction $Member.MathlibDir) {
        & cmd /c rmdir "$($Member.MathlibDir)"
    }
    $bak = "$($Member.MathlibDir)$BackupSuffix"
    if (Test-Path -LiteralPath $bak) {
        Move-Item -LiteralPath $bak -Destination $Member.MathlibDir
        return $true
    }
    # (#13962) Un membre sans backup physique n'est pas un membre sans etat
    # anterieur : il pouvait detenir une JONCTION vers une autre cible (cache
    # etranger, cible perimee) que l'Apply a repointee vers le cache du groupe.
    # Sans ce cas, le rollback enlevait la jonction et laissait
    # .lake/packages/mathlib ABSENT : le membre casse, a re-approvisionner.
    # Incident mesure le 15/12 sur ai-01 -- rollback de knot_lean SANS backup,
    # `.lake/packages/mathlib` absent apres le geste.
    if ($PreviousTarget -and (Test-Path -LiteralPath $PreviousTarget)) {
        New-Item -ItemType Junction -Path $Member.MathlibDir -Target $PreviousTarget | Out-Null
        Write-Host "  jonction d'origine restauree : $PreviousTarget"
        return $true
    }
    return $false
}

function Register-RollbackMember {
    # (#21454) Consigne un membre rollbacke dans $rolledBack et le retire de
    # $stateMembers (passes par reference). Le rollback n'est PAS un retour a
    # l'etat anterieur pour un membre sans backup : Restore-Member n'a rien a
    # restaurer et laisse .lake/packages/mathlib ABSENT -- le membre est marque
    # needsProvision (a re-approvisionner par le prochain lake build).
    param(
        [object]$Member,
        [string]$Reason,
        [ref]$StateMembers,
        [ref]$RolledBack,
        [bool]$Restored = $false
    )
    $entry = @($StateMembers.Value | Where-Object { $_.relPath -eq $Member.RelPath })
    $hadBackup = [bool]($entry.Count -and $entry[-1].hadBackup)
    $RolledBack.Value += [ordered]@{
        relPath        = $Member.RelPath
        mathlibDir     = $Member.MathlibDir
        reason         = $Reason
        at             = (Get-Date -Format 'o')
        needsProvision = (-not $hadBackup -and -not $Restored)
    }
    if (-not $hadBackup -and -not $Restored) {
        Write-Warning "$($Member.RelPath) : rollback SANS backup -- .lake/packages/mathlib ABSENT, membre a re-approvisionner (le prochain lake build re-telechargera Mathlib)."
    }
    $StateMembers.Value = @($StateMembers.Value | Where-Object { $_.relPath -ne $Member.RelPath })
}

# --- Persistance de l'etat (#21454) ---
# Ecrit share-state.json CONFORME AU DISQUE : la fusion existing + stateMembers
# (l'entree du run courant gagne, Group[-1]) est ensuite FILTREE -- ne survit
# qu'un membre dont la jonction pointe vers le cache de CE groupe. Correctif du
# defaut #21454 : un membre rollbacke par -Build etait retire de $stateMembers
# mais restait present dans $existing charge avant la boucle, et la fusion le
# reintroduisait -- l'etat declarait 24 membres pour 18 jonctions reelles
# (mesure po-2027, 2026-10-19). Le filtre disque tranche sans dependre de la
# tenue des listes : ce qui n'est pas jonctionne vers ce groupe n'est pas un
# membre mutuelise.

function Save-ShareState {
    param(
        [string]$StatePath,
        [string]$GroupId,
        [object]$GroupFirst,
        [array]$Existing,
        [array]$StateMembers,
        [array]$RolledBack,
        [string]$CacheMathlib,
        [string]$CreatedAt
    )
    $combined = @($Existing) + @($StateMembers)
    $merged = @($combined |
        Group-Object { $_.relPath } | ForEach-Object { $_.Group[-1] } |
        Where-Object { Test-JunctionPointsTo ([string]$_.mathlibDir) $CacheMathlib })
    # (#21462 review) Elagage de rolledBack : un membre re-junctionne par un
    # Apply ulterieur est RE-APPROVISIONNE -- son entree rollback survit sinon
    # indefiniment et le rappel du Rollback affiche un needsProvision=true
    # perime apres re-provisionnement effectif. Ne survit qu'un rollback dont
    # le membre n'est pas dans l'etat final conforme au disque.
    $mergedRel = @($merged | ForEach-Object { $_.relPath })
    $rolledPruned = @($RolledBack | Where-Object { $mergedRel -notcontains $_.relPath })
    [ordered]@{
        groupId    = $GroupId
        toolchain  = $GroupFirst.Toolchain
        mathlibRev = $GroupFirst.MathlibRev
        createdAt  = $CreatedAt
        members    = @($merged)
        rolledBack = $rolledPruned
    } | ConvertTo-Json -Depth 4 | Set-Variable shareStateJson
    # utf8NoBOM n'existe pas sous PowerShell 5.1 (abort mesure, incident 2026-06-11) :
    # forme canonique UTF8Encoding($false), valide 5.1 et 7.x (#21896)
    [System.IO.File]::WriteAllText($StatePath, $shareStateJson, (New-Object System.Text.UTF8Encoding($false)))
}

function Invoke-Apply {
    $projects = Get-LeanProjects
    # (#13962) La multiplicite de bucket se calcule sur TOUS les groupes de
    # manifests, y compris isoles : sinon Scan afficherait un ID suffixe que
    # Apply ne reproduirait pas (le groupe isole ne passe pas le filtre Count
    # -ge 2, mais sa presence fragmente quand meme le bucket).
    $allGroups = $projects | Group-Object GroupKey
    $bucketCounts = Get-BucketGroupCounts $allGroups
    $groups = $allGroups | Where-Object { $_.Count -ge 2 }
    if ($Group) {
        $groups = $groups | Where-Object {
            $gid = Get-GroupId @($_.Group) $bucketCounts
            $gid -like "*$Group*" -or $_.Group[0].MathlibRev -like "$Group*"
        }
    }
    if (-not $groups) { Write-Host "Aucun groupe mutualisable ne correspond au filtre '$Group'."; return }

    foreach ($g in $groups) {
        $members = @($g.Group | Where-Object { -not $_.IsJunction })
        $alreadyDone = @($g.Group | Where-Object IsJunction)
        $groupId = Get-GroupId @($g.Group) $bucketCounts
        $cacheDir = Join-Path $CacheRoot $groupId
        $cacheMathlib = Join-Path $cacheDir 'mathlib'

        Write-Host "`n=== Apply groupe $groupId ($($members.Count) a traiter, $($alreadyDone.Count) deja junctionne(s)) ==="

        # 1. Donneur : cache existant VALIDE (#18584), sinon membre au plus gros
        # .lake/build (traces les plus completes). Un cache invalide (vide, sans
        # .git, mauvaise revision) est purge puis repeuple depuis un donneur ;
        # sans donneur disponible, le groupe est skip AVANT toute jonction.
        $expectedRev = $g.Group[0].MathlibRev
        $cacheCheck = Test-CacheValid $cacheMathlib $expectedRev
        $donorRelPath = $null
        if ($cacheCheck.Valid) {
            Write-Host "Cache existant valide reutilise ($($cacheCheck.Reason)) : $cacheMathlib"
        } else {
            if ($cacheCheck.Reason -ne 'introuvable') {
                Write-Warning "Cache pre-existant INVALIDE ($($cacheCheck.Reason)) : $cacheMathlib"
            }
            $candidates = $members | Where-Object HasCheckout |
                Sort-Object { Get-DirSizeGB (Join-Path $_.MathlibDir '.lake\build') } -Descending
            if (-not $candidates) {
                # Pas de purge ici : des jonctions existantes pourraient viser ce
                # chemin -- purger sans pouvoir repeupler les laisserait dangling.
                Write-Warning "Groupe $groupId : cache invalide et aucun checkout physique a promouvoir en donneur -- skip AVANT toute jonction."
                continue
            }
            if ($cacheCheck.Reason -ne 'introuvable') {
                Write-Warning "Purge du cache invalide puis repopulation depuis le donneur."
                Remove-DirRobust $cacheMathlib
            }
            $donor = $candidates[0]
            $donorRelPath = $donor.RelPath
            Write-Host "Donneur : $($donor.RelPath) -> $cacheMathlib"
            New-Item -ItemType Directory -Force -Path $cacheDir | Out-Null
            Move-Item -LiteralPath $donor.MathlibDir -Destination $cacheMathlib
        }

        # 2. Junctions pour tous les membres (donneur inclus, son dossier vient d'etre deplace).
        # Les membres deja junctionnes sont re-traites aussi (re-enregistrement dans
        # share-state.json + re-verification -Build + liberation -RemoveBackups) : un
        # Apply interrompu entre la junction et la persistance de l'etat se repare en
        # relancant le meme Apply (incident 2026-06-11, abort PS5.1 sur utf8NoBOM).
        $statePath = Get-ShareStatePath $groupId
        # (#21462 review) L'etat brut est garde : son createdAt est PRESERVE sur
        # les saves ulterieurs (l'heure de creation du groupe ne glisse pas a
        # chaque run) ; horodatage courant seulement a la creation du groupe.
        # Piège PS7 : ConvertFrom-Json COERCE les dates ISO en [datetime] (la
        # chaine ecrite est perdue, re-rendue au format locale) -- le champ est
        # donc extrait du TEXTE BRUT par regex, puis canonise en UTC 'o' :
        # byte-identique de save en save, lisible quelle que soit la zone.
        $stateRawText = if (Test-Path -LiteralPath $statePath) {
            Get-Content -LiteralPath $statePath -Raw
        } else { $null }
        $stateRaw = if ($stateRawText) { $stateRawText | ConvertFrom-Json } else { $null }
        $existing = if ($stateRaw) { @($stateRaw.members) } else { @() }
        $createdRaw = if ($stateRawText -and $stateRawText -match '"createdAt"\s*:\s*"([^"]+)"') { $Matches[1] }
        $createdAt = if ($createdRaw) {
            [DateTimeOffset]::Parse($createdRaw,
                [System.Globalization.CultureInfo]::InvariantCulture).ToUniversalTime().ToString('o')
        } else { ([DateTimeOffset]::UtcNow).ToString('o') }
        $stateMembers = @()
        $rolledBack = @()
        foreach ($m in @($g.Group)) {
            if ($m.IsJunction) {
                $hadBackup = Test-Path -LiteralPath "$($m.MathlibDir)$BackupSuffix"
                $prev = $existing | Where-Object { $_.relPath -eq $m.RelPath }
                $isDonor = [bool]($prev -and $prev.isDonor)
                # (#13962) Cible d'origine du membre : c'est l'etat anterieur
                # REEL (une jonction), pas le backup physique. Le rollback la
                # restitue quand le membre n'a pas de backup -- sinon il laissait
                # .lake/packages/mathlib ABSENT (incident 15/12, ai-01).
                #
                # ATTENTION : une jonction qui visait DEJA le cache de ce groupe
                # n'est PAS restituable. Le membre etait mutualise avant l'Apply ;
                # si son build echoue, il doit sortir de l'etat (#21454 : un membre
                # rollbacke ne doit pas rester declare mutualise). Seul le cas
                # "jonction vers un cache ETRANGER" est restitue.
                $previousTarget = ''
                if (Test-JunctionPointsTo $m.MathlibDir $cacheMathlib) {
                    Write-Host "  junction existante : $($m.RelPath) $(if ($hadBackup) { '(backup conserve)' })"
                } else {
                    # (#13962) Une jonction perimee n'est pas une jonction faite : elle vise un
                    # cache etranger (autre groupe) ou disparu, et le membre restait casse a
                    # travers l'Apply. `rmdir` ne retire QUE le lien -- la cible n'est jamais
                    # touchee, meme absente (cf en-tete du script, mode Rollback).
                    $previousTarget = Get-JunctionTarget $m.MathlibDir
                    $staleTarget = $previousTarget
                    & cmd /c rmdir "$($m.MathlibDir)"
                    New-Item -ItemType Junction -Path $m.MathlibDir -Target $cacheMathlib | Out-Null
                    Write-Host "  junction REPOINTEE : $($m.RelPath)"
                    Write-Host "     ancienne cible : $staleTarget"
                    Write-Host "     nouvelle cible : $cacheMathlib"
                }
            } else {
                # Checkout physique : l'etat anterieur est le backup, pas une jonction.
                $previousTarget = ''
                if (Test-Path -LiteralPath $m.MathlibDir) {
                    $bak = "$($m.MathlibDir)$BackupSuffix"
                    if (Test-Path -LiteralPath $bak) {
                        Write-Warning "$($m.RelPath) : backup deja present ($bak), skip ce membre."
                        continue
                    }
                    Move-Item -LiteralPath $m.MathlibDir -Destination $bak
                    $hadBackup = $true
                } else {
                    $hadBackup = $false
                }
                $parent = Split-Path $m.MathlibDir -Parent
                New-Item -ItemType Directory -Force -Path $parent | Out-Null
                New-Item -ItemType Junction -Path $m.MathlibDir -Target $cacheMathlib | Out-Null
                $isDonor = ($null -ne $donorRelPath -and $m.RelPath -eq $donorRelPath)
                Write-Host "  junction : $($m.RelPath) -> $groupId $(if ($hadBackup) { '(backup conserve)' })"
            }
            $stateMembers += [ordered]@{
                relPath       = $m.RelPath
                mathlibDir    = $m.MathlibDir
                hadBackup     = $hadBackup
                isDonor       = $isDonor
                previousTarget = $previousTarget
            }

            # 3. Verification optionnelle : lake build a travers la junction.
            if ($Build) {
                # Isolation git (#18584) : sans .git dans le checkout mathlib jonctionne,
                # le clone/checkout que tente `lake build` remonte au repo parent CoursIA
                # et mute l'arbre du depot. On refuse de lancer lake dans ce cas.
                if (-not (Test-Path -LiteralPath (Join-Path $m.MathlibDir '.git'))) {
                    Write-Host " FAILED — pas de .git dans $($m.MathlibDir) : lake build refuse (isolation git, #18584), rollback de ce membre"
                    $restored = Restore-Member $m -PreviousTarget $previousTarget
                    Register-RollbackMember -Member $m -Reason 'pas de .git dans le checkout partage (isolation #18584)' `
                        -StateMembers ([ref]$stateMembers) -RolledBack ([ref]$rolledBack) -Restored $restored
                    # Persistance immediate (#21454) : le `continue` court-circuite
                    # la sauvegarde de fin d'iteration.
                    Save-ShareState -StatePath $statePath -GroupId $groupId -GroupFirst $g.Group[0] `
                        -Existing $existing -StateMembers $stateMembers -RolledBack $rolledBack -CacheMathlib $cacheMathlib -CreatedAt $createdAt
                    continue
                }
                Write-Host "  lake build $($m.RelPath) ..." -NoNewline
                Push-Location $m.ProjDir
                try {
                    $out = & lake build 2>&1
                    $ok = ($LASTEXITCODE -eq 0)
                } finally { Pop-Location }
                if ($ok) {
                    Write-Host " SUCCESS"
                    if ($RemoveBackups -and $hadBackup) {
                        Remove-DirRobust "$($m.MathlibDir)$BackupSuffix"
                        Write-Host "  backup supprime (espace recupere)."
                        ($stateMembers[-1]).hadBackup = $false
                    }
                } else {
                    Write-Host " FAILED — rollback de ce membre"
                    ($out | Select-Object -Last 15) | ForEach-Object { Write-Host "    $_" }
                    $restored = Restore-Member $m -PreviousTarget $previousTarget
                    Register-RollbackMember -Member $m -Reason 'lake build FAILED a travers la jonction' `
                        -StateMembers ([ref]$stateMembers) -RolledBack ([ref]$rolledBack) -Restored $restored
                    # @(...) obligatoire (applique dans Register-RollbackMember) : un pipeline
                    # a 0/1 element degraderait $stateMembers en $null/scalaire.
                }
            }

            # 4. Persistance IMMEDIATE apres chaque membre (#21454) : un run
            # interrompu (exit != 0 au milieu) laisse un etat conforme au disque
            # pour les membres traites, et les membres non traites conservent leur
            # entree d'etat anterieur -- la trace n'est pas effacee. Les membres
            # rollbackes tombent ici aussi (le filtre disque de Save-ShareState
            # les retire, ils ne peuvent plus y etre reintroduits par $existing).
            Save-ShareState -StatePath $statePath -GroupId $groupId -GroupFirst $g.Group[0] `
                -Existing $existing -StateMembers $stateMembers -RolledBack $rolledBack -CacheMathlib $cacheMathlib -CreatedAt $createdAt
        }
        Write-Host "Etat persiste (apres chaque membre) : $statePath"
    }
}

# --- Verify : anti-regression distinct_code_sorry ---

function Invoke-Verify {
    $projects = Get-LeanProjects
    if (-not $projects) { Write-Host "Aucun projet Lake avec mathlib trouve."; return }

    # Filter to junctioned lakes only -- Verify porte sur l'operation effective, pas l'inventaire.
    $junctioned = @($projects | Where-Object IsJunction)
    if (-not $junctioned) {
        Write-Host "Aucun projet jonctionne (.mathlib-cache/) -- Verify presuppose un Apply anterieur. Rien a verifier."
        return
    }

    $baselinePath = Join-Path $CacheRoot 'verify-baseline.json'
    if (-not (Test-Path -LiteralPath $baselinePath)) {
        Write-Host "Pas de baseline ($baselinePath). Execute un Apply avec -RecordBaseline d'abord, OU pose manuellement le baseline."
        return
    }
    $baseline = Get-Content -LiteralPath $baselinePath -Raw | ConvertFrom-Json
    $baselineMap = @{}
    foreach ($l in $baseline.lakes) {
        $baselineMap[$l.lake] = [int]$l.distinct_code_sorry
    }

    # Refresh measurement from current state (instrument canonique : count_code_sorry.py --json).
    $currentJson = & python scripts/lean/count_code_sorry.py --json 2>&1
    if ($LASTEXITCODE -ne 0) {
        throw "count_code_sorry.py a echoue (exit $LASTEXITCODE) -- baseline non comparable. Annule."
    }
    $current = $currentJson | ConvertFrom-Json
    $currentMap = @{}
    foreach ($l in $current.lakes) {
        $currentMap[$l.lake] = [int]$l.distinct_code_sorry
    }

    Write-Host "=== Verify : anti-regression distinct_code_sorry (jonctionnes) ==="
    $baselineMtime = (Get-Item -LiteralPath $baselinePath).LastWriteTime.ToString('o')
    Write-Host "Baseline : $baselinePath  ($baselineMtime)"
    Write-Host "Lacs jonctionnes sur cette machine : $($junctioned.Count)"
    Write-Host ''

    $deltas = @()
    $regressions = @()
    foreach ($m in $junctioned) {
        $base = $baselineMap[$m.RelPath]
        $cur  = $currentMap[$m.RelPath]
        if ($null -eq $base) {
            Write-Host ("  {0,-70} {1} -> {2}  (lac absent de la baseline, skip)" -f $m.RelPath, '?', ($cur ?? '?'))
            continue
        }
        if ($null -eq $cur) {
            Write-Host ("  {0,-70} {1} -> {2}  (lac absent de l'inventaire courant, skip)" -f $m.RelPath, $base, '?')
            continue
        }
        $delta = $cur - $base
        $marker = if ($delta -gt 0) { ' REGRESSION' } elseif ($delta -lt 0) { ' (amelioration)' } else { '' }
        Write-Host ("  {0,-70} {1} -> {2}  delta={3:+#;-#;0}{4}" -f $m.RelPath, $base, $cur, $delta, $marker)
        if ($delta -gt 0) { $regressions += [pscustomobject]@{ lake = $m.RelPath; base = $base; cur = $cur; delta = $delta } }
        $deltas += [pscustomobject]@{ lake = $m.RelPath; base = $base; cur = $cur; delta = $delta }
    }

    Write-Host ''
    if ($regressions.Count -gt 0) {
        Write-Host "=== Verify ECHEC : $($regressions.Count) regression(s) detectee(s) ===" -ForegroundColor Red
        foreach ($r in $regressions) {
            Write-Host ("  REGRESSION {0} : {1} -> {2} (+{3} distinct_code_sorry)" -f $r.lake, $r.base, $r.cur, $r.delta) -ForegroundColor Red
        }
        throw "Regression distinct_code_sorry sur $($regressions.Count) lac(s) -- Rollback recommande (mode Rollback -Group <rev8>)."
    }

    # Total sanity (flotte entiere, pas seulement jonctionnes) -- un delta global peut signaler un changement exterieur.
    $baselineTotal = ($baselineMap.Values | Measure-Object -Sum).Sum
    $currentTotal  = ($currentMap.Values | Measure-Object -Sum).Sum
    Write-Host "Total flotte : $baselineTotal -> $currentTotal (delta global $(([int]$currentTotal - [int]$baselineTotal)))"
    Write-Host "=== Verify OK : aucune regression sur les lacs jonctionnes ==="
}

# --- Rollback ---

function Invoke-Rollback {
    if (-not (Test-Path -LiteralPath $CacheRoot)) { Write-Host "Pas de cache ($CacheRoot), rien a faire."; return }
    $stateFiles = Get-ChildItem -LiteralPath $CacheRoot -Recurse -Filter 'share-state.json'
    if ($Group) { $stateFiles = $stateFiles | Where-Object { $_.Directory.Name -like "*$Group*" } }
    if (-not $stateFiles) { Write-Host "Aucun share-state.json ne correspond au filtre '$Group'."; return }

    foreach ($sf in $stateFiles) {
        $state = Get-Content -LiteralPath $sf.FullName -Raw | ConvertFrom-Json
        Write-Host "`n=== Rollback groupe $($state.groupId) ==="
        $cacheMathlib = Join-Path $sf.Directory.FullName 'mathlib'
        $remaining = @()
        # (#21454) Les membres rollbackes par un Apply anterieur ne sont plus dans
        # members : ils sont rappeles ici sans etre "restaures" (il n'y a rien a
        # restaurer -- leur mathlib est deja absent ou physique). Garde obligatoire :
        # @($null) compte 1 element quand la cle manque (etats pre-#21454).
        $rolledBackPrior = @()
        if ($state.rolledBack) { $rolledBackPrior = @($state.rolledBack) }
        foreach ($rb in $rolledBackPrior) {
            Write-Host "  rollback anterieur : $($rb.relPath) -- $($rb.reason) (needsProvision=$($rb.needsProvision))"
        }
        # Non-donneurs d'abord : le cache doit rester en place tant qu'un membre
        # sans backup pourrait devoir copier depuis lui. Le donneur en dernier :
        # son rollback DEPLACE le cache (qui est son checkout d'origine).
        $ordered = @($state.members | Where-Object { -not $_.isDonor }) + @($state.members | Where-Object isDonor)
        foreach ($m in $ordered) {
            $bak = "$($m.mathlibDir)$BackupSuffix"
            if (Test-IsJunction $m.mathlibDir) {
                & cmd /c rmdir "$($m.mathlibDir)"
                if ($m.isDonor) {
                    if (Test-Path -LiteralPath $cacheMathlib) {
                        Move-Item -LiteralPath $cacheMathlib -Destination $m.mathlibDir
                        Write-Host "  restaure (donneur, cache deplace) : $($m.relPath)"
                    } else {
                        Write-Warning "$($m.relPath) : donneur mais cache introuvable ($cacheMathlib)."
                        $remaining += $m
                    }
                } elseif ($m.hadBackup -and (Test-Path -LiteralPath $bak)) {
                    Move-Item -LiteralPath $bak -Destination $m.mathlibDir
                    Write-Host "  restaure (backup) : $($m.relPath)"
                } elseif (-not $m.hadBackup) {
                    # (#13962) Membre sans backup physique mais AVEC une jonction
                    # d'origine : le rollback la rebranche sur sa cible
                    # precedente, au lieu de laisser .lake/packages/mathlib
                    # ABSENT (incident 15/12 sur ai-01 : rollback de knot_lean
                    # SANS backup, mathlib absent apres le geste).
                    $prevTarget = ''
                    if ($m.PSObject.Properties.Name -contains 'previousTarget') {
                        $prevTarget = [string]$m.previousTarget
                    }
                    if ($prevTarget -and (Test-Path -LiteralPath $prevTarget)) {
                        New-Item -ItemType Junction -Path $m.mathlibDir -Target $prevTarget | Out-Null
                        Write-Host "  jonction d'origine restauree : $($m.relPath) -> $prevTarget"
                    } else {
                        Write-Host "  junction retiree (pas de checkout initial) : $($m.relPath)"
                    }
                } else {
                    Write-Warning "$($m.relPath) : backup attendu mais introuvable ($bak). Copier depuis le cache : Copy-Item '$cacheMathlib' '$($m.mathlibDir)' -Recurse"
                    $remaining += $m
                }
            } else {
                # (#21454) Verite disque : un membre de l'etat SANS jonction n'est
                # pas forcement physique -- un rollback sans backup l'a laisse
                # ABSENT. Le signaler plutot que de declarer "deja physique", et
                # garder le fichier d'etat ($remaining) tant qu'il n'est pas
                # reconcile (re-Apply qui re-jonctionne, ou lake build qui
                # re-approvisionne).
                if (Test-Path -LiteralPath $m.mathlibDir) {
                    Write-Host "  deja physique : $($m.relPath)"
                } else {
                    Write-Warning "$($m.relPath) : mathlib ABSENT (rollback sans backup ?) -- a re-approvisionner : le prochain lake build re-telechargera Mathlib."
                    $remaining += $m
                }
            }
        }
        if (-not $remaining) {
            Remove-Item -LiteralPath $sf.FullName
            if ((Test-Path -LiteralPath $cacheMathlib)) {
                # #18584 : un reste VIDE ou sans .git est un poison pour le Apply
                # suivant (jonction vers rien) -- purge systematique. Un cache
                # peuple (groupe applique sur cache pre-existant) reste sur disque.
                $leftoverCheck = Test-CacheValid $cacheMathlib $state.mathlibRev
                if ($leftoverCheck.Valid) {
                    Write-Host "Etat efface. Le cache mathlib reste sur disque (popule, rev $($leftoverCheck.Reason)) : verifier avant suppression manuelle."
                } else {
                    Write-Warning "Reste de cache invalide purge ($($leftoverCheck.Reason)) : $cacheMathlib"
                    Remove-DirRobust $cacheMathlib
                    Remove-Item -LiteralPath $sf.Directory.FullName -Force -ErrorAction SilentlyContinue
                    Write-Host "Etat efface, reste invalide purge."
                }
            } else {
                Remove-Item -LiteralPath $sf.Directory.FullName -Force -ErrorAction SilentlyContinue
                Write-Host "Etat efface, cache $($state.groupId) restitue au donneur."
            }
        }
    }
}

switch ($Mode) {
    'Scan'     { Invoke-Scan }
    'Apply'    { Invoke-Apply }
    'Verify'   { Invoke-Verify }
    'Rollback' { Invoke-Rollback }
}