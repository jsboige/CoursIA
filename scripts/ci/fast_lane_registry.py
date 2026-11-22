"""Registre des gardes de la VOIE RAPIDE (#11835).

Motivation mesuree (2026-08-19) : dans les workflows de garde de ce depot,
`actions/checkout` represente **89 a 99 %** du temps d'execution, et l'analyse
elle-meme 1 a 5 secondes -- parce que le depot pese 2,1 Go et que 46 workflows
le clonent avec `fetch-depth: 0`. Chaque garde qui lit trois lignes de diff
paie donc un clone integral.

    Cell-order gate        checkout 225,5 s   travail  ~1 s   99,1 %
    Notebook Navlink       checkout 172,0 s   travail   3 s   98,0 %
    prose-counts-guard     checkout 122,0 s   travail   1 s   98,4 %
    banner-guard           checkout 121,5 s   travail   2 s   97,2 %
    perimeter-review       checkout  64,0 s   travail   2 s   94,8 %
    solution-leak          checkout  63,5 s   travail 5,5 s   89,4 %

La voie rapide paie **un** checkout puis enchaine les analyses dans le meme
job, en emettant **un check-run nomme par garde** via l'API Checks : la
granularite visible sur la PR est preservee (protection de branche, surfaces
de review B.0), seule l'infrastructure est mutualisee.

Ce module ne contient QUE des donnees : la mecanique est dans `fast_lane.py`,
ce qui rend le registre lisible et testable sans executer quoi que ce soit.

Exception documentee (#22001) : les `paths` du garde Live-read (TRANCHE20)
sont DERIVES du registre `live_read_registry.json` -- les sources lues par
les cellules sont des DONNEES, pas des motifs recopies a la main. La
derivation est une lecture de donnees, pas de la mecanique : elle reste ici
parce que c'est le registre lui-meme qui porte les `paths`.
"""

from __future__ import annotations

import json
import sys
from dataclasses import dataclass, field
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
LIVE_READ_REGISTRY = REPO_ROOT / "scripts" / "notebook_tools" / "live_read_registry.json"
# Repli du garde Live-read quand le registre est illisible : tous les carnets,
# c'est-a-dire un SUPERSET de ce que le registre declarerait aujourd'hui.
LIVE_READ_WILDCARD = "MyIA.AI.Notebooks/**/*.ipynb"


def live_read_source_paths(registry_path: Path | None = None) -> list[str]:
    """Chemins des fichiers LUS par les cellules live-read, d'apres le registre.

    Une cellule live-read lit un fichier du depot et en committent la sortie
    (compte de lignes, citations ``L<n>``). Si la source change, la sortie
    committée devient un temoignage du passe -- et le garde qui le verifie
    doit etre SELECTIONNE par la revision qui touche la source. Jusque-là
    (avant #22001), les `paths` du garde ne portaient que ``**.ipynb`` et ses
    propres fichiers : une PR qui ne touchait que la source ne declenchait
    rien, et la revision #21899 (`Pillars.lean` 364 -> 414 lignes) a ete
    mergee verte.

    Les sources sont donc lues dans le registre, jamais recopiees : ajouter
    une entree au registre suffit a elargir le declencheur.

    Fail-closed : un registre illisible ou une entree sans `source` leve
    plutot que de rendre un garde muet (un garde eteint en silence est le
    defaut que ce correctif vient corriger). Les `paths` du garde passent par
    `live_read_guard_paths()`, qui LOCALISE cette panne (cf sa docstring).
    """
    path = Path(registry_path) if registry_path is not None else LIVE_READ_REGISTRY
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        raise RuntimeError(f"registre live-read illisible : {path} ({exc})") from exc
    sources: list[str] = []
    for cell in data.get("cells", []):
        source = cell.get("source")
        if not source:
            raise RuntimeError(
                f"registre live-read : entree sans champ 'source' : {cell}")
        if cell.get("source_kind", "repo") == "external":
            # La source d'une lecture EXTERNE (clone Lake amont epingle par un
            # tag) n'est PAS un fichier du depot : la revision qui peut
            # invalider la declaration est celle qui touche le CARNET -- la
            # sortie commitee y vit -- et non celle du fichier amont, que
            # personne ne peut modifier ici. Declarer le chemin amont comme
            # declencheur rendrait le garde eteint en silence sur ce carnet.
            notebook = cell.get("notebook")
            if not notebook:
                raise RuntimeError(
                    f"registre live-read : entree externe sans champ "
                    f"'notebook' : {cell}")
            sources.append(notebook)
            continue
        sources.append(source)
    return sources


def live_read_guard_paths() -> list[str]:
    """`paths` du garde Live-read, sans emporter le registre entier en cas de panne.

    `TRANCHE20` porte ces chemins au CHARGEMENT du module : une exception
    laissee filer rendrait `fast_lane_registry` inimportable, donc les 30+
    gardes avec lui (mesure #22041 : registre absent -> `python scripts/ci/
    fast_lane.py` meurt sur `RuntimeError` a l'import, aucun check-run n'est
    emis). La panne est donc LOCALISEE au garde concerne : on retombe sur un
    motif large -- tous les carnets -- qui reste un SUPERSET des sources
    declarees. Le garde reste ainsi SELECTIONNE, et son propre argv
    (`check_live_read_freshness.py`) rend le rouge en lisant le registre
    manquant : bruyamment, jamais en silence.
    """
    try:
        return live_read_source_paths()
    except RuntimeError as exc:
        print(
            f"[fast-lane] registre live-read illisible : {exc} -- le garde "
            f"Live-read reste selectionne sur {LIVE_READ_WILDCARD} au lieu de "
            "rendre tout le registre inimportable (#22041).",
            file=sys.stderr,
        )
        return [LIVE_READ_WILDCARD]


@dataclass(frozen=True)
class Guard:
    """Un garde de la voie rapide.

    name        Nom EXACT du check-run emis. En phase pilote il est prefixe
                par `shadow_prefix` (cf fast_lane.py) pour cohabiter avec le
                workflow d'origine sans lui voler son nom.
    paths       Globs (syntaxe fnmatch, evaluee sur des chemins POSIX
                relatifs a la racine). Vide = le garde tourne toujours.
                Reproduit le bloc `paths:` du workflow d'origine -- la
                difference est qu'ici c'est du code, donc testable.
                Si `iterates_paths=True`, le garde recoit la liste des
                fichiers qui matchent ces globs et est execute UNE FOIS PAR
                fichier (le placeholder `{changed_paths}` dans `argv` est
                alors substitue par un chemin a la fois).
    argv        Commande a executer, deja decoupee (pas de shell : un shell
                introduirait une seconde couche de quoting sur des chemins
                qui viennent du diff).
    blocking    True  -> un echec doit rougir la PR (conclusion `failure`).
                False -> advisory : le verdict est publie, jamais bloquant
                (conclusion `neutral`), conformement au caractere annonce du
                workflow d'origine. Neutraliser un advisory en `success`
                effacerait le signal ; le rendre `failure` mentirait sur son
                statut.
    needs_base  Le garde compare HEAD a la base : le runner lui garantit que
                `origin/<base_ref>` est joignable.
    diff_bounded  Le verdict du garde est un DELTA (comparaison base/head, ou
                lignes ajoutees par la PR) : un rouge corrobore ne peut pas
                heriter de `main`. Lu par le picker (`_diff_bounded_check_names`,
                #19645) -- la declaration est EXPLICITE et distincte de
                `needs_base`, parce que l'information de bornage peut manquer
                a l'argv absorbe (cas `check-nav-chain`/`check-navlinks`,
                suite c.1503 du 2026-10-09 : leur workflow d'origine scopait
                au diff via `git diff $BASE...HEAD`, l'argv absorbe dit
                seulement `--check`) et que les ~20 gardes `needs_base` ne
                sont PAS un delta borne au diff par defaut.
    delta_argv  Present => le garde est un DELTA en trois temps : `argv` est
                execute sur HEAD (sa sortie standard est capturee comme
                `head.json`), puis sur l'arbre bascule a la base
                (`base.json`), puis `delta_argv` compare les deux. Le
                placeholder `{base_json}` / `{head_json}` y est substitue.
    swap_paths  Sous-arbres a basculer a la base pour la phase 2. Le
                basculement est MUTANT : c'est le seul danger propre a la
                mutualisation d'un job, puisqu'un garde pourrait lire l'arbre
                d'un autre. Le runner y repond par trois mesures -- les
                gardes non-mutants passent tous AVANT, la bascule est faite
                UNE fois pour tous les gardes delta (au lieu d'une par garde
                aujourd'hui), et la restauration est **verifiee** avant de
                rendre le moindre verdict.
    source      Workflow d'origine, pour que la correspondance reste tracable
                quand on retirera le workflow unitaire.
    """

    name: str
    argv: list[str]
    source: str
    paths: list[str] = field(default_factory=list)
    blocking: bool = True
    needs_base: bool = False
    # #19645 suite c.1503 : verdict DELTA lu par le picker (voir la docstring
    # du champ). Declare sur les gardes dont l'argv absorbe a perdu
    # l'information de bornage -- une heuristique d'argv ne peut pas la voir.
    diff_bounded: bool = False
    delta_argv: list[str] = field(default_factory=list)
    swap_paths: list[str] = field(default_factory=list)
    iterates_paths: bool = False  # voir `run_iter` dans fast_lane.py
    absorbed: bool = False  # tranche d'absorption #12567 : nom canonique + conclusion reelle, meme en lane ombre
    # Motif d'ombre DECLARE (#19168). Un garde `blocking=True` qui n'est pas
    # absorbe n'est pas compte par `blocking_failed` et emet sous
    # `fast-lane (ombre): ` avec une conclusion neutre : son `blocking=True`
    # est alors une declaration sans effet. Deux etats sont legitimes --
    # absorbe (il bloque vraiment), ou volontairement en ombre, et dans ce
    # second cas le motif ET le critere de bascule s'ecrivent ICI. Sans cette
    # declaration, la classe entiere est invisible : `test_fast_lane.py`
    # rougit des qu'un garde bloquant n'est ni absorbe ni declare.
    shadow_reason: str = ""
    # Codes de retour traites comme SUCCES au-dela de 0. Les detecteurs de
    # la serie figure/texte rendent rc=1 sur defaut et rc=2 sur fichier
    # INTROUVABLE (mesure firsthand : un JSON corrompu rend rc=0 avec une
    # NOTE "unreadable"). Leur workflow d'origine ne voit jamais ce cas --
    # il saute les fichiers supprimes (`[ -f "$nb" ] || continue`) -- et le
    # moteur reproduit ce skip ; `warn_rc` est la seconde defense si un
    # chemin echappe au filtre (checkout partiel). Sans lui, la lane serait
    # PLUS stricte que le workflow qu'elle absorbe.
    warn_rc: tuple[int, ...] = ()
    # Anti-auto-desarmement AGREGE (clause #8655/#8656) : si CHAQUE fichier
    # examine rend un rc de `warn_rc`, le garde n'a RIEN analyse et ne peut
    # pas certifier -- on fail loud (rc=1) au lieu de produire un quitus
    # aveugle. Sans ce flag, `warn_rc` lisserait la panne en succes. Reserved
    # a `iterates_paths` ; par defaut desarme (un garde sans clause d'origine
    # ne devient jamais plus strict).
    fail_on_all_warn: bool = False
    # Globs EXCLUSIFS d'iteration quand `iterates_paths=True` : seuls les
    # fichiers qui matchent sont passes au detecteur. Distinct de `paths` (le
    # declencheur via `guard_applies`), parce que le workflow d'origine SEPARE
    # les deux : `on.pull_request.paths` inclut le detecteur + le workflow
    # (pour que la garde reparte quand ils changent), mais sa boucle interne
    # itere UNIQUEMENT le glob d'actifs (`MyIA.AI.Notebooks/**/*.ipynb`).
    # Mettre le detecteur/workflow dans le meme sac que l'iter-set ferait
    # passer un `.yml`/`.py` au detecteur de notebooks -> rc=2 -> faux echec
    # (incident #13220 : la PR qui ajoute la garde echouait dessus). Vide =
    # fallback sur `paths` (comportement pre-change pour les gardes sans
    # distinction trigger/iter).
    iterate_paths: list[str] = field(default_factory=list)
    # Commande de PRE-CONTROLE executee avant `argv` (phase 1). Un rc non
    # nul devient le verdict du garde et `argv` n'est PAS execute. Cas
    # d'usage : le self-test du ratchet output-failure, qui dans son
    # workflow d'origine etait un step distinct AVANT le scan -- un
    # detecteur qui ne peut pas prouver qu'il tire est indiscernable d'un
    # detecteur debranche (lecon #11685/#12817). Pas de `bash -c ... &&` :
    # le shell n'est pas resolu pareil selon l'hote (127 mesuré en local
    # Windows) et le registre interdit la seconde couche de quoting.
    pre_argv: list[str] = field(default_factory=list)
    # Effets de bord PR du garde (#22209 tranche 1b). Vide = le garde n'ecrit
    # que son check-run, comme les tranches precedentes. Non vide = le job
    # `Always-on commenters` execute le garde et pose ses commentaires
    # stickies + ses artefacts ; le job `Always-on guards` l'EXCLUT
    # (`--no-effects`), sinon les deux emettraient le meme verdict ET le meme
    # commentaire. Le type `Commenter` est declare apres cette dataclass.
    commenters: tuple = ()


# Valeur de `source` pour un garde NE dedoublant aucun workflow unitaire : il
# est ne dans la voie rapide. La distinction compte parce que `source` sert a
# tracer quel workflow pourra etre retire quand la voie rapide sortira de
# l'ombre -- un garde natif n'a pas de jumeau a retirer. Le test qui verifie
# la tracabilite reste STRICT pour les autres : une faute de frappe dans un
# nom de workflow doit continuer d'echouer, seule cette valeur exacte est
# admise comme "pas de workflow d'origine".
FAST_LANE_NATIVE = "(garde natif de la voie rapide : aucun workflow d'origine)"

# Le lot pilote (#11835) est exempte par declaration du controle d'identité
# byte-a-byte (#19193). Raison mesuree le 2026-10-05 : les noms dans le
# registre (ex `banner-guard`) n'etaient pas alignes avec les noms des jobs
# dans les workflows d'origine (ex `probeAddresses banner guard`), car le
# renommage byte-identique n'avait pas ete fait a l'absorption (le workflow
# d'origine portait encore le declencheur `pull_request`, c'est lui qui
# bloquait, la voie rapide observait).
#
# L'etape 3 de #12856 (programme #12567, cycle c.360 du 2026-10-09) a aligne
# les NEUF gardes qui declenchaient encore sur `pull_request` : leur job est
# renomme byte-identique et leur declencheur retire, donc ils sont desormais
# VERIFIES et non plus exemptes. L'exemption declared ne couvre plus que le
# residu : `perimeter-review-guard`, `self-hosted-runner-policy` -- dont le
# workflow d'origine ne declenche pas sur `pull_request` (cf
# PILOT_SHADOW_SANS_EMETTEUR). Le dixieme garde du lot (`solution-leak-guard`)
# a ete aligne par la tranche T-A/2 de #25510 (2026-11-12) : declencheur
# `pull_request` retire, `guard.name` byte-identique au nom de check-run
# RENDU par le workflow -- le mot `advisory` de ce nom est portant pour
# `pr_gate.py` (#12389), donc c'est le garde qui a ete renomme sur le nom
# rendu, et non l'inverse.
PILOT_LOT_NAME = "PILOT"

# Gardes absorbes apres #19168 dont le byte-a-byte-identique n'est pas encore
# aligne. Mesuree le 2026-10-05 : la voie rapide les a absorbes par
# declaration (absorbed=True, source=workflow.yml) mais le `name:` du job
# dans le workflow source n'a pas ete renomme byte-identique au `guard.name`.
# Programme #12567 est le geste de bascule ; en attendant, le filet
# d'identite les signale sans les exiger.
#
# VIDE depuis le 2026-11-12 : le dernier membre (TRANCHE10 --
# `notebook-outputs-required`) a ete ALIGNE dans le meme commit que
# l'absorption de la tranche T-A de #25510 -- le job `validate` du workflow
# source a ete renomme byte-identique au `guard.name` ET son declencheur
# `pull_request` retire. Le filet d'identite VERIFIE donc ce garde au lieu
# de l'exempter (cf check_absorbed_check_run_identity.py).
TRANCHE_ALIGNMENT_EN_COURS = frozenset()

NOTEBOOK_GLOBS = ["**/*.ipynb"]

# ---------------------------------------------------------------------------
# Motifs d'ombre declares du lot pilote (#19168). Deux situations distinctes,
# mesurees le 2026-10-05, et non des variantes de redaction :
#   - 2 gardes ont un workflow d'origine qui ne declenche PAS sur `pull_request`
#     (`perimeter-review-guard`, `self-hosted-runner-policy`) : aucun autre
#     emetteur de leur nom de check-run ;
#   - 4 gardes sont natives de la voie rapide : meme situation, sans workflow.
# Ces deux categories sont donc inertes aujourd'hui -- c'est declare ici, pas
# repare, parce que leur bascule n'apporte rien tant qu'aucun workflow ne porte
# leur declencheur.
#
# La TROISIEME situation mesuree le 2026-10-05 -- « 9 gardes dont le workflow
# d'origine declenche encore sur `pull_request` : le blocage est porte par lui,
# la voie rapide ne fait qu'observer » -- a ete TRAITEE a l'etape 3 de #12856
# (programme #12567, cycle c.360 du 2026-10-09). Pour ces neuf gardes, le
# declencheur `pull_request` a ete retire du workflow source ET le `name:` du
# job renomme byte-identique au `guard.name`, dans le meme commit. Le blocage
# est desormais porte par la voie rapide, et le filet d'identite les VERIFIE
# au lieu de les exempter (cf check_absorbed_check_run_identity.py).
#
# ATTENTION a la migration d'un garde absorbe : retirer le declencheur du
# workflow source ne suffit pas, il faut aussi que les `paths` du registre
# COUVRENT les `paths` du declencheur retire -- sinon le garde cesse d'etre
# selectionne pour les fichiers qu'il surveillait (mesure c.360 :
# `pip-leak-guard` ne portait que `**/*.ipynb`, ses trois autres motifs ont
# ete ajoutes dans le meme commit).
PILOT_SHADOW_SANS_EMETTEUR = (
    "phase pilote #11835, aucun autre emetteur : le workflow d'origine ne "
    "declenche pas sur `pull_request`. Critere de bascule : absorber, ou retirer "
    "la garde.")
PILOT_SHADOW_NATIF = (
    "phase pilote #11835, garde natif : aucun workflow d'origine, donc aucun autre "
    "emetteur du nom de check-run. Critere de bascule : absorber (convention des "
    "tranches depuis TRANCHE8).")


# Lot pilote (#11835). Dix gardes choisis pour couvrir les formes que le
# moteur doit savoir traiter, et non pour leur nombre :
#
#   - banner-guard        : bloquant, scan global, sans base
#   - pip-leak-guard      : bloquant, delta HEAD-vs-base
#   - solution-leak-guard : ADVISORY, delta HEAD-vs-base (verifie qu'un
#                           advisory ne peut pas rougir par accident)
#   - prose-counts-guard  : bloquant (#17636), diff-range direct, lignes
#                           AJOUTEES seules (le stock #9377 ne rougit pas)
#   - perimeter-review    : bloquant, appelle l'API GitHub (a besoin de
#                           GH_TOKEN, pas seulement de l'arbre)
#   - bare-cross-dir-load-gate : bloquant, EXECUTION PAR FICHIER (Pattern 1)
#   - notebook-navlink-check   : bloquant, scan global
#   - notebook-interp-positioning-guard : bloquant, scan global baselined
#   - readme-notebook-coverage : bloquant, delta base-vs-head sur les carnets
#                           AJOUTES (critere 3 de #13504 ; le stock mesure ne
#                           rougit personne)
#   - markdown-rendering-guard : bloquant, scan global baselined
#   - self-hosted-runner-policy : bloquant, scan statique des workflows
#   - duplicate-notebook-index-guard : bloquant, delta base-vs-head sur
#                           les fichiers AJOUTES (#12753)
#   - kernel-suffix-canon-guard : bloquant, delta base-vs-head sur les fichiers
#                           AJOUTES, avec une CONFIG d'adoption lue a l'execution
#                           (seul garde de la voie rapide dont le verdict depend
#                           d'un fichier de donnees, #15489)
#
# Un lot homogene aurait valide le moteur sur un seul cas de figure -- et un
# lot entierement vert serait indiscernable d'un moteur debranche.
# ---------------------------------------------------------------------------
PILOT: list[Guard] = [
    Guard(
        name="probeAddresses banner guard (main-repo notebooks)",
        source="banner-guard.yml",
        paths=NOTEBOOK_GLOBS + [
            "scripts/notebook_tools/strip_probe_banner.py",
            ".github/workflows/banner-guard.yml",
        ],
        argv=[
            "python", "scripts/notebook_tools/strip_probe_banner.py",
            "--scan-all", "--check", "--exclude-submodules",
        ],
        blocking=True,
        absorbed=True,
    ),
    Guard(
        name="!pip install HIGH delta guard (#6314)",
        source="pip-leak-guard.yml",
        # Les trois motifs non-ipynb viennent du declencheur `pull_request`
        # retire a l'absorption (#12856 etape 3). Sans eux, une PR qui ne
        # touche que le detecteur ne declencherait plus ce garde -- et le
        # workflow source n'a AUCUN declencheur `push` pour rattraper, donc
        # la couverture serait perdue et non deplacee.
        paths=NOTEBOOK_GLOBS + [
            ".github/workflows/pip-leak-guard.yml",
            "scripts/notebook_tools/audit_pip_install_cells.py",
            "scripts/notebook_tools/pip_leak_delta.py",
        ],
        argv=["python", "scripts/notebook_tools/audit_pip_install_cells.py",
              "--scan-all", "--json"],
        delta_argv=["python", "scripts/notebook_tools/pip_leak_delta.py",
                    "{base_json}", "{head_json}"],
        swap_paths=["MyIA.AI.Notebooks"],
        blocking=True,
        needs_base=True,
        absorbed=True,
    ),
    Guard(
        # Nom byte-identique au nom de check-run RENDU par le workflow source
        # (`jobs.solution-leak-delta.name`) -- le filet d'identite
        # (check_absorbed_check_run_identity.py) l'exige pour un garde
        # absorbes, et le caractere `advisory` de ce nom est
        # PORTANT (pr_gate.py::is_advisory reconnait un check non bloquant
        # par ce seul mot, cf l'en-tete du workflow et #12389). Renommer le
        # job source aurait retire le marqueur ; renommer le garde l'echange
        # contre le nom que le workflow rendait DEJA, donc le nom de
        # check-run visible par les relecteurs ne change pas.
        name="Solution-leak HIGH delta (advisory, WARN phase, #8053)",
        source="solution-leak-guard.yml",
        paths=NOTEBOOK_GLOBS + [
            # Les motifs du declencheur retire doivent etre COUVERTS par le
            # registre (check_absorbed_path_parity.py) : sans eux, une PR qui
            # ne touche que le detecteur ou le delta n'allumerait plus le
            # garde (mesure fondatrice #20166).
            "scripts/notebook_tools/audit_solution_leaks.py",
            "scripts/notebook_tools/solution_leak_delta.py",
            ".github/workflows/solution-leak-guard.yml",
        ],
        argv=["python", "scripts/notebook_tools/audit_solution_leaks.py", "--json"],
        delta_argv=["python", "scripts/notebook_tools/solution_leak_delta.py",
                    "{base_json}", "{head_json}"],
        swap_paths=["MyIA.AI.Notebooks"],
        blocking=False,          # WARN phase (#8053) -- ne rougit jamais
        needs_base=True,
        # ABSORBE (#25510, tranche T-A/2 du 2026-11-12) : le workflow source
        # perd son declencheur `pull_request` dans le meme commit, donc la
        # voie rapide devient l'unique emetteur de ce nom de check-run --
        # le filet d'identite VERIFIE ce garde au lieu de l'exempter.
        absorbed=True,
    ),
    Guard(
        name="prose-counts",
        source="prose-counts-guard.yml",
        paths=["**/*.ipynb", "**/*.md"],
        argv=["python", "scripts/notebook_tools/check_prose_quantitative_claims.py",
              "--diff", "{base_ref}...HEAD", "--strict"],
        blocking=True,           # BLOQUANT #17636 : critere de sortie #9377 ;
                                 # le stock ne rougit personne (lignes AJOUTEES
                                 # seules), une PR qui rouvre la veine rougit
        needs_base=True,
        absorbed=True,
    ),
    Guard(
        name="perimeter-review-guard",
        source="perimeter-review-guard.yml",
        paths=[],                # sans filtre : porte sur le corps de la PR
        argv=["python", "scripts/check_pr_perimeter.py", "{pr_number}",
              "--scan-thread"],
        blocking=True,
        shadow_reason=PILOT_SHADOW_SANS_EMETTEUR,
    ),
    # Issue #14683 : garde substitution hr silencieuse. L'organe
    # `scripts/ci/check_hr_substitution.py` detecte les 4 notations CommonMark
    # (`---`, `***`, `* * *`, `___`) en `+`/`-` sur les `.ipynb` et exige une
    # declaration explicite dans le body. Aucun workflow d'origine -> source
    # FAST_LANE_NATIVE. Le script sort rc=0/1 sur son verdict ET rc=2 sur
    # incident d'entree (`gh pr diff`/`gh pr view`/`git diff` en echec,
    # l.59-60/74-75/85) -- l'ancien commentaire ici affirmait l'inverse.
    # #17941 (option a, recommandation ai-01) : l'incident est un verdict
    # INCONNU, pas une faute de la PR ni un quitus -- warn_rc=(2,) le rend
    # neutre au check-run, titre distinct, non bloquant. Un depot sans verdict
    # reste un depot sans garde : le neutral est LEISIBLE dans le check-run,
    # pas silencieux.
    Guard(
        name="hr-substitution-guard",
        source=FAST_LANE_NATIVE,
        paths=["**/*.ipynb"],
        argv=["python", "scripts/ci/check_hr_substitution.py", "{pr_number}"],
        blocking=True,
        warn_rc=(2,),
        shadow_reason=PILOT_SHADOW_NATIF,
    ),
    # -- extension pilote (5 -> 9) ------------------------------------------
    # Pattern 1 : execute une fois par chemin matchant (boucle bash d'origine
    # absorbee). Le placeholder `{changed_paths}` est substitue par un chemin
    # a la fois ; le verdict agrege est failure si l'une des iterations
    # echoue avec un code `failure` (rc=1 pour les detecteurs deterministes).
    Guard(
        name="No bare cross-dir #load in changed notebooks",
        source="bare-cross-dir-load-gate.yml",
        paths=NOTEBOOK_GLOBS + [
            "scripts/notebook_tools/detect_bare_cross_dir_load.py",
            ".github/workflows/bare-cross-dir-load-gate.yml",
        ],
        argv=[
            "python", "scripts/notebook_tools/detect_bare_cross_dir_load.py",
            "{changed_paths}", "--check",
        ],
        blocking=True,
        iterates_paths=True,
        absorbed=True,
    ),
    Guard(
        name="check-navlinks",
        source="notebook-navlink-check.yml",
        paths=NOTEBOOK_GLOBS + [
            "scripts/notebook_tools/check_notebook_navlinks.py",
            "scripts/tests/baseline_nb_navlinks.json",
            ".github/workflows/notebook-navlink-check.yml",
        ],
        # Portee du workflow d'origine rendue (#21016, symetrique de #20582
        # pour nav-chain) : `--diff-base {base_ref}` fait calculer au checker
        # `git diff base...HEAD`, le meme diff que `pr_files.txt`. Sans ce
        # jeton, tout NEW du graphe global (entree deja presente sur main)
        # rougissait toute PR touchant un carnet ; avec lui, seul un NEW
        # imputable au diff bloque. Decision c.5854935546 transposable.
        argv=["python", "scripts/notebook_tools/check_notebook_navlinks.py",
              "--check", "--diff-base", "{base_ref}"],
        # Verdict DELTA (NEW vs baseline), borne au diff par `--diff-base`.
        # Declaration explicite (#19645 suite c.1503) : elle ne se devine pas
        # dans l'argv.
        needs_base=True,
        diff_bounded=True,
        blocking=True,
        absorbed=True,
    ),
    Guard(
        name="check-nav-chain",
        source="notebook-nav-chain-guard.yml",
        paths=NOTEBOOK_GLOBS + [
            "MyIA.AI.Notebooks/**/README.md",
            "scripts/notebook_tools/check_notebook_nav_chain.py",
            "scripts/tests/baseline_nb_nav_chain.json",
            ".github/workflows/notebook-nav-chain-guard.yml",
        ],
        # Portee du workflow d'origine rendue (#20303) : `--diff-base {base_ref}`
        # fait calculer au checker `git diff base...HEAD`, le meme diff que
        # `pr_files.txt`. Sans ce jeton, tout NEW du graphe global (entree deja
        # presente sur main) rougissait toute PR touchant un carnet ou un README
        # de serie ; avec lui, seul un NEW imputable au diff bloque.
        argv=["python", "scripts/notebook_tools/check_notebook_nav_chain.py",
              "--check", "--diff-base", "{base_ref}"],
        # Verdict DELTA (NEW vs baseline), borne au diff par `--diff-base`.
        # Declaration explicite (#19645 suite c.1503) : elle ne se devine pas
        # dans l'argv.
        needs_base=True,
        diff_bounded=True,
        blocking=True,
        absorbed=True,
    ),
    # F2 #18970, classe inversee par #18911 (geste 2, 2026-10-09) --
    # garde delta-only sur les violations HTML_404 / BROKEN. L'audit BRUT
    # de `regen_quarto_render.py --check-readme-links` rend 618 violations
    # au 2026-10-09 : un argv qui enverrait cette commande en blocking=True
    # rougirait systematiquement toute PR touchant un README de serie ou un
    # notebook rendu. Le delta argv (3-temps : HEAD capture -> base capture
    # -> comparateur) ne rougit QUE sur les violations NOUVELLES introduites
    # par la PR, laissant le backlog historique au sweep par famille en aval
    # (#18911 acceptation #2). Temoin verifie localement : une HTML_404
    # injectee dans HEAD fait `NOUVELLES=1` (=exit 1), un PR sans nouvelle
    # violation passe (exit 0) sur le meme depot.
    #
    # `scripts/ci/regen_quarto_render.py` n'est VOLONTAIREMENT pas dans
    # `swap_paths` : la phase base doit mesurer le MEME predicat que la
    # phase head sur le contenu de base. Restaurer le script de la base
    # ferait mesurer la classe retiree (STALE_LINK) et le comparator
    # verrait tout le backlog comme nouveau.
    Guard(
        name="Audit README -> .ipynb links",
        source="readme-ipynb-links-guard.yml",
        # Parite de couverture avec le declencheur `pull_request` retire a
        # l'absorption (#12856 etape 3) : les cinq derniers motifs viennent de
        # ce declencheur et ne sont pas couverts par son `push` residuel --
        # sans eux, une PR qui ne touche que le fixeur ou ses tests ne
        # declencherait plus ce garde. Les deux tests supplementaires
        # (test_readme_link_violations, test_regen_quarto_render) viennent de
        # la reecriture #18911 arrivee sur main apres l'absorption -- le
        # rebase sur main les a fait entrer dans le perimetre du declencheur
        # retire.
        paths=[
            "MyIA.AI.Notebooks/**/README.md",
            "MyIA.AI.Notebooks/**/*.ipynb",
            "_quarto.yml",
            "scripts/ci/regen_quarto_render.py",
            "scripts/notebook_tools/dump_readme_link_violations.py",
            "scripts/notebook_tools/diff_readme_link_violations.py",
            "scripts/notebook_tools/fix_ipynb_links.py",
            "scripts/notebook_tools/tests/test_fix_ipynb_links.py",
            "scripts/notebook_tools/tests/test_readme_link_violations.py",
            "scripts/notebook_tools/tests/test_readme_links_guard_workflow.py",
            "scripts/tests/test_regen_quarto_render.py",
            ".github/workflows/readme-ipynb-links-guard.yml",
        ],
        # Le dump imprime le JSON sur stdout ; le moteur fast-lane le
        # capture via payload_of() et l'ecrit dans {name}.head.json (puis
        # base.json apres bascule phase 2). Le comparator recoit les deux,
        # plus les SHA base/head : l'appariement MOVED exige la preuve de
        # renommage git (fail-closed sans elle, #20274).
        argv=["python",
              "scripts/notebook_tools/dump_readme_link_violations.py"],
        delta_argv=["python",
                    "scripts/notebook_tools/diff_readme_link_violations.py",
                    "{base_json}", "{head_json}",
                    "--base-sha", "{base_sha}", "--head-sha", "{head_sha}"],
        swap_paths=[
            "MyIA.AI.Notebooks",
            "_quarto.yml",
        ],
        blocking=True,
        needs_base=True,
        absorbed=True,
    ),
    Guard(
        name="check_interp_positioning.py",
        source="notebook-interp-positioning.yml",
        paths=NOTEBOOK_GLOBS + [
            "scripts/notebook_tools/check_interp_positioning.py",
            "scripts/notebook_tools/interp_positioning_baseline.json",
            ".github/workflows/notebook-interp-positioning.yml",
        ],
        argv=["python", "scripts/notebook_tools/check_interp_positioning.py",
              "--check",
              "--baseline", "scripts/notebook_tools/interp_positioning_baseline.json"],
        blocking=True,
        absorbed=True,
    ),
    Guard(
        name="markdown-rendering guard (main-repo notebooks)",
        source="markdown-rendering-guard.yml",
        paths=[
            "**/*.ipynb",
            "_quarto.yml",
            "scripts/notebook_tools/detect_markdown_rendering.py",
            "scripts/notebook_tools/scan_md_hierarchy.py",
            "scripts/notebook_tools/markdown_rendering_baseline.json",
            ".github/workflows/markdown-rendering-guard.yml",
        ],
        argv=["python", "scripts/notebook_tools/detect_markdown_rendering.py",
              "--check",
              "--baseline",
              "scripts/notebook_tools/markdown_rendering_baseline.json"],
        blocking=True,
        absorbed=True,
    ),
    Guard(
        name="self-hosted-runner-policy",
        source="fast-lane-shadow.yml",
        paths=[
            ".github/workflows/*.yml",
            ".github/workflows/*.yaml",
            "scripts/ci/check_self_hosted_runner_policy.py",
            "scripts/tests/test_check_self_hosted_runner_policy.py",
            "scripts/ci/fast_lane_registry.py",
        ],
        # #22954 : le cliquet refuse un job auto-heberge sans `timeout-minutes`
        # (defaut d'Actions : 6 h, et un job fige tient son slot tout ce temps).
        # #23349 (tranche finale, 2026-11-11) : la dette historique est eteinte,
        # le fichier `self_hosted_timeout_baseline.txt` est supprime, et le
        # cliquet est le DEFAUT du CLI -- l'argv ne porte plus le drapeau, et
        # `--no-check-timeouts` serait la seule sortie (visible dans ce diff).
        argv=["python", "scripts/ci/check_self_hosted_runner_policy.py",
              "--check"],
        blocking=True,
        shadow_reason=PILOT_SHADOW_SANS_EMETTEUR,
    ),
    # -- extension c.1339 (10 -> 11) ----------------------------------------
    # Ferme un angle mort du merge-gate mesure le 2026-08-24 (#12753) : aucun
    # garde ne demandait si le contenu AJOUTE existe deja sur la base sous un
    # AUTRE nom de fichier. Deux notebooks `3.1-*` de la meme lane, cites par
    # la meme issue, ont ete merges a 29 minutes d'intervalle sans qu'aucune
    # des cinq portes (nits, perimetre, H.4, tag de grain, cap de variation)
    # n'ait de quoi le voir : chacune juge la PR en elle-meme, aucune ne la
    # confronte a ce que la base porte deja.
    #
    # Porte aux fichiers AJOUTES seulement. C'est ce qui le rend vert sur le
    # `main` d'aujourd'hui -- qui porte deja deux collisions (index 3.1 et
    # index 22, cf #12753) -- tout en empechant la recurrence. Un garde qui
    # accuserait la dette pre-existante serait rouge des sa naissance et
    # ferait echouer toutes les PR sans qu'aucune ne l'ait causee.
    Guard(
        name="duplicate-notebook-index-guard",
        source=FAST_LANE_NATIVE,
        paths=NOTEBOOK_GLOBS + [
            "scripts/notebook_tools/check_duplicate_notebook_index.py",
            # Grammaire partagee (#15489) : une modification du canon change le
            # verdict des DEUX gardes de nommage. Sans ce path, le canon pourrait
            # deriver sans qu'aucun des deux ne soit rejoue -- l'angle mort
            # inverse de celui que cette tranche ferme.
            "scripts/notebook_tools/naming_canon.py",
        ],
        argv=["python", "scripts/notebook_tools/check_duplicate_notebook_index.py",
              "--base", "{base_ref}", "--head", "HEAD"],
        blocking=True,
        needs_base=True,
        shadow_reason=PILOT_SHADOW_NATIF,
    ),

    # Defaut 3 de #15489 : "aucun garde dedie n'impose la casse canonique
    # `Python` / `CSharp` / `Lean` apres adoption d'une serie". La tranche
    # #15503 avait livre le parseur partage en declarant ce point hors de sa
    # portee (un module qui normalise la casse ne peut pas la juger).
    #
    # Porte aux fichiers AJOUTES, et c'est ce qui rend le garde possible : la
    # mesure de l'arbre donne 114 `-Csharp` contre 16 `-CSharp`. Un garde qui
    # imposerait la casse canonique a tout le corpus condamnerait la majorite
    # de ses propres notebooks et serait desactive ; un garde qui ne l'impose
    # nulle part ne ferme rien. D'ou la CONFIG d'adoption explicite
    # (`kernel_suffix_canon.json`), lue a l'execution : les series qui ont
    # tranche (mesure : `Search/Applications` 15 canoniques contre 5 herites)
    # sont tenues, les autres gardent leur convention -- et leurs 114 fichiers
    # herites ne rougissent jamais, puisqu'ils ne sont pas des ajouts.
    #
    # C'est le seul garde de la voie rapide dont le verdict depend d'un fichier
    # de donnees : `kernel_suffix_canon.json` figure donc dans `paths`, sinon
    # une revision qui declare une nouvelle serie adoptee -- ou en revoque une --
    # ne rejouerait pas le garde dont elle change la portee.
    Guard(
        name="kernel-suffix-canon-guard",
        source=FAST_LANE_NATIVE,
        paths=NOTEBOOK_GLOBS + [
            "scripts/notebook_tools/check_kernel_suffix_canon.py",
            "scripts/notebook_tools/kernel_suffix_canon.json",
            # Liste partagee des suffixes de noyau : l'en retirer un rend le
            # garde muet sur cette famille. Depuis l'arbitrage 25/09
            # (#17784/#16231) elle porte -lean et -lean-python comme noyaux.
            "scripts/notebook_tools/naming_canon.py",
        ],
        argv=["python", "scripts/notebook_tools/check_kernel_suffix_canon.py",
              "--base", "{base_ref}", "--head", "HEAD"],
        blocking=True,
        needs_base=True,
        shadow_reason=PILOT_SHADOW_NATIF,
    ),
    # Cliquet #17784, phase ADVISORY : le meme organe liste en advisory les
    # notebooks AJOUTES sans suffixe de noyau (grammaire #16231 : le suffixe
    # est desormais cense etre toujours present). Le passage bloquant se fait
    # en ajoutant --require-suffix a l'argv ci-dessus, APRES mesure des faux
    # positifs -- pas en durcissant le garde par defaut.
    # Defaut 4 de #15489 (suite du meme claim de lane) : un slot peut etre libre
    # sur `main` et deja tenu ailleurs. Deux trous mesures ont fonde ce garde --
    # deux notebooks neufs au MEME index dans une MEME revision (l'organe frere
    # compare les ajouts a la base, jamais entre eux : 0 hit la ou 1 etait
    # attendu), et deux PRs qui visent le meme slot sous des noms DIFFERENTS
    # (une collision de chemins n'est pas une collision de slot, donc
    # `check_pr_path_collisions.py` est muet par construction sur ce cas).
    #
    # `--offline` est le point delicat : la source « PRs ouvertes » demande `gh`
    # et le reseau, dont la voie rapide ne dispose pas. Le garde n'invente pas un
    # vert pour autant -- il ECRIT la source indisponible dans sa sortie, et
    # juge ce que la CI peut juger : arbre + cibles de la revision + table
    # declaree. Rendre un garde silencieux sur une source qu'il n'a pas lue
    # serait le meme mensonge que de confondre « rien trouve » et « rien
    # regarde ».
    #
    # Neutrallite mesuree avant ce cablage, sur les trois PRs ouvertes qui
    # renumerotent le plus (10, 17 et 8 cibles) : exit 0, zero conflit sur les
    # trois. C'est la lecture des SUPPRESSIONS qui produit ce resultat -- sans
    # elle, ces 35 cibles auraient rougi sur le slot qu'elles venaient de
    # liberer, et ce garde aurait ete desactive des sa premiere heure.
    #
    # Second garde de la voie rapide dont le verdict depend d'un fichier de
    # donnees : `slot_reservations.json` figure donc dans `paths`, sinon une
    # revision qui declare -- ou revoque -- une reservation ne rejouerait pas le
    # garde dont elle change la portee.
    Guard(
        name="slot-reservation-guard",
        source=FAST_LANE_NATIVE,
        paths=NOTEBOOK_GLOBS + [
            "scripts/notebook_tools/check_slot_reservation.py",
            "scripts/notebook_tools/slot_reservations.json",
            # Le canon fournit la lecture du nom (index normalise, appariement
            # des rendus alternatifs) : le modifier change qui occupe quoi.
            "scripts/notebook_tools/naming_canon.py",
        ],
        argv=["python", "scripts/notebook_tools/check_slot_reservation.py",
              "--base", "{base_ref}", "--head", "HEAD", "--offline"],
        blocking=True,
        needs_base=True,
        shadow_reason=PILOT_SHADOW_NATIF,
    ),
    # Advisory d'accretion (#19144) : le MEME organe, lu par son autre bout. Le
    # garde ci-dessus repond « ce nom est-il libre ? » et rougit ; celui-ci repond
    # « ce nom respecte-t-il la regle d'accretion ? » et ne rougit jamais. Le
    # corpus de la regle avait un trou mesure -- #19109 et #19112 ajoutaient `03g`
    # puis `03h` a une branche plafonnee a `f`, tous checks verts et un dossier
    # READY -- parce que les organes existants lisaient la GRAMMAIRE du nom
    # (#17784) ou sa COLLISION (#15489), jamais sa PROFONDEUR.
    #
    # `--accretion-only` : sans lui, ce second check-run redirait le verdict de
    # slot du premier, et deux check-runs rougiraient ensemble pour une seule
    # cause. Ici la conclusion `neutral` porte le SEUL signal d'accretion, et le
    # code retour reste 0 quel que soit le nombre de constats.
    #
    # Les trois constats d'accretion se lisent tous sur des sources git (base,
    # revision, table `slot_reservations.json`) : aucun ne depend du corps de la
    # PR, donc l'argv de la voie rapide suffit.
    Guard(
        name="accretion-advisory",
        source=FAST_LANE_NATIVE,
        paths=NOTEBOOK_GLOBS + [
            "scripts/notebook_tools/check_slot_reservation.py",
            "scripts/notebook_tools/slot_reservations.json",
            "scripts/notebook_tools/naming_canon.py",
        ],
        argv=["python", "scripts/notebook_tools/check_slot_reservation.py",
              "--base", "{base_ref}", "--head", "HEAD", "--offline", "--accretion-only"],
        blocking=False,
        needs_base=True,
    ),
    # Integrite du ledger des renommages (#27015) : `docs/reference/
    # rename-ledger.tsv` est un TSV append-only ecrit par N lanes (chaque
    # renommage ajoute une ligne en fin de fichier -- deux PRs convergentes
    # conflictent sur la fin, frein signale a ai-01 le 2026-11-16). Le
    # `.gitattributes` declare `merge=union` dessus : le merge LOCAL concatene
    # sans juger, donc la garde est la moitie porteuse (GO ai-01). Elle echoue
    # sur les deux signatures d'un artefact d'union -- cle `ancien` dupliquee
    # (deux lanes ayant renomme le meme carnet), cycle a dates repetees
    # (aller-retour colle). Un cycle a dates toutes distinctes est une HISTOIRE
    # legitime (iterations de structure de dossier : 4 cycles ICT a dates
    # croissantes vivent sur main, dd06ce25ffe -- mesurees avant d'ecrire la
    # regle) et passe en NOTE. Invariant de fichier entier, pas un delta :
    # needs_base=False.
    Guard(
        name="rename-ledger integrity (union merge guard)",
        source=FAST_LANE_NATIVE,
        paths=[
            "docs/reference/rename-ledger.tsv",
            "scripts/notebook_tools/check_rename_ledger.py",
            "scripts/notebook_tools/tests/test_check_rename_ledger.py",
            # L'ecrivain du ledger : changer son format change la grammaire
            # que la garde valide.
            "scripts/notebook_tools/rename_notebooks.py",
            ".gitattributes",
        ],
        argv=["python", "scripts/notebook_tools/check_rename_ledger.py"],
        blocking=True,
        needs_base=False,
        shadow_reason=PILOT_SHADOW_NATIF,
    ),
]


# ---------------------------------------------------------------------------
# TRANCHE 1 d'absorption (#12567) -- le basculement, second geste announce
# par la phase pilote : ces gardes passent DIRECTEMENT en mode canonique
# (nom exact du check-run d'origine, conclusion reelle qui peut rougir), et
# leurs workflows dedis perdent le declenchement `pull_request` dans la meme
# PR -- le fichier source reste pour push/dispatch.
#
# `absorbed=True` est ce qui distingue la tranche du pilote : le moteur
# emet le nom SANS prefixe ombre et la conclusion NON neutralisee, meme quand
# le reste de la lane tourne en ombre. Le check-run portant le nom original,
# le rollup de la PR est identique a ce que produisait le workflow dedie.
#
# Contrainte de design tranchee par ai-01 (DM 2026-08-26T05:04Z) : chaque
# garde absorbe CONSERVE son nom de check-run, et `PR gate` -- seul check
# requis -- reste non filtre.
#
# Choix de la tranche : trois formes moteur distinctes (scan global simple,
# scan globs serie, delta base-vs-head), aucun besoin d'ecriture PR, aucune
# dependance au-dela de python stdlib -- le pip install pyyaml/Pillow du job
# couvre deja tout ce que ces trois gardes demandent.
# ---------------------------------------------------------------------------
TRANCHE1: list[Guard] = [
    # Forme 1 : scan global. Source : docs-link-check.yml (job `check-links`).
    # Le nom du garde est le nom du JOB, pas celui du workflow -- c'est lui que
    # le rollup affichait.
    #
    # `--base {base_ref}` (#15766) : le baseline fige est a `broken_links: []`
    # et rien ne le regenere, donc un seul lien casse sur `main` rendait ce
    # garde rouge sur TOUTE PR ouverte (`check-links` + `Always-on guards` +
    # `PR gate`), quel que soit le contenu de la PR. Comparer a la base rend
    # l'excuse exacte : un lien deja casse avant la branche n'est pas la
    # regression de la branche. Le baseline fige reste la voie des executions
    # hors PR (dispatch, scan complet), ou aucune base n'est disponible.
    Guard(
        name="check-links",
        source="docs-link-check.yml",
        paths=[
            "CLAUDE.md", "index.md", "PARCOURS.md",
            # Quarto root entry points (#26457): scanned as single files, so the
            # gate must fire when they change. Mirror of SCAN_SCOPES; pinned by
            # `test_every_declared_scope_is_reachable_from_the_gate`.
            "index.qmd", "parcours.qmd",
            # `.claude/agents/**` and `.claude/skills/**` were scanned by the
            # organ since #7422 but watched by no gate path: editing a sub-agent
            # or skill definition never ran check-links (#15867, found by the
            # `test_every_declared_scope_is_reachable_from_the_gate` parity test
            # that pins this list against SCAN_SCOPES).
            ".claude/rules/**", ".claude/agents/**", ".claude/skills/**",
            "docs/**", "**/README.md",
            # Decks (#15867): the organ scans `slides/**/slides.md`, so the gate
            # must fire when a deck changes -- otherwise a deck-only PR like
            # #15865 (17 dead links) never runs it. Mirror of DECK_DIR in
            # `scripts/check_docs_links.py`; pinned by
            # `test_deck_scope_is_wired_into_the_fast_lane`.
            "slides/**",
            # Book inventory (#18899): scanned as a single file, so the gate
            # must fire when it changes. Mirror of SCAN_SCOPES.
            "MyIA.AI.Notebooks/QuantConnect/BOOK_MAPPING.md",
            # Series landing pages (#26457): the notebook-tree index.qmd (portal)
            # and the five series that ship one, scanned as single files outside
            # docs/ -- the gate must fire when any of them changes. Mirror of
            # SCAN_SCOPES; pinned by the parity test above.
            "MyIA.AI.Notebooks/index.qmd",
            "MyIA.AI.Notebooks/GameTheory/index.qmd",
            "MyIA.AI.Notebooks/Physique/index.qmd",
            "MyIA.AI.Notebooks/Probas/index.qmd",
            "MyIA.AI.Notebooks/Search/index.qmd",
            "MyIA.AI.Notebooks/Sudoku/index.qmd",
            "scripts/check_docs_links.py",
        ],
        argv=["python", "scripts/check_docs_links.py", "--check",
              "--base", "{base_ref}"],
        blocking=True,
        absorbed=True,
        needs_base=True,
    ),
    # Forme 2 : scan globs, bloque sur la convention zero-pad des series
    # DECLAREES (#11840/#12586, portee explicite #15489 defaut 5). Source :
    # series-naming-gate.yml (job affiche `zero-pad guard (series declarees)`).
    # Les globs ci-dessous MIROITENT `scripts/notebook_tools/zero_pad_series.json`
    # -- le garde est lance sans argument et lit le registre, mais la voie
    # rapide doit savoir quand le declencher sans lire le JSON au chargement
    # (ce module ne fait AUCUNE E/S, cf son docstring). Un test de parite
    # rougit si le miroir et le registre divergent.
    Guard(
        name="zero-pad guard (series declarees)",
        source="series-naming-gate.yml",
        paths=[
            "MyIA.AI.Notebooks/GameTheory/**",
            "MyIA.AI.Notebooks/GenAI/FineTuning/**",
            "MyIA.AI.Notebooks/IIT/**",
            "MyIA.AI.Notebooks/Probas/DecisionTheory/DecInfer/**",
            "MyIA.AI.Notebooks/Probas/DecisionTheory/DecPyMC/**",
            "MyIA.AI.Notebooks/Probas/Infer/**",
            "MyIA.AI.Notebooks/Probas/PyMC/**",
            "MyIA.AI.Notebooks/Search/Part1-Foundations/**",
            "MyIA.AI.Notebooks/Search/Part4-Metaheuristics/**",
            "MyIA.AI.Notebooks/Sudoku/**",
            "scripts/notebook_tools/zero_pad_series.json",
            "scripts/notebook_tools/check_series_zero_pad.py",
            "scripts/notebook_tools/naming_canon.py",
            ".github/workflows/series-naming-gate.yml",
        ],
        argv=["python", "scripts/notebook_tools/check_series_zero_pad.py"],
        blocking=True,
        absorbed=True,
    ),
    # Forme 3 : delta base-vs-head -- meme motif que pip-leak-guard pilote :
    # scan HEAD capture, bascule MyIA.AI.Notebooks vers la base, scan BASE,
    # restauration verifyee, puis delta. Source : exercise-leak-ci.yml (job
    # `Exercice-solution HIGH delta guard (#8053)`). Rouge seulement sur les
    # NOUVEAUX leaks HIGH -- les herites sont tolere's (#8053).
    Guard(
        name="Exercice-solution HIGH delta guard (#8053)",
        source="exercise-leak-ci.yml",
        paths=[
            "MyIA.AI.Notebooks/**/*.ipynb",
            "scripts/notebook_tools/detect_solution_leaks.py",
            "scripts/notebook_tools/exercise_leak_delta.py",
            ".github/workflows/exercise-leak-ci.yml",
        ],
        argv=["python", "scripts/notebook_tools/detect_solution_leaks.py",
              "--scan-all"],
        delta_argv=["python",
                    "scripts/notebook_tools/exercise_leak_delta.py",
                    "{base_json}", "{head_json}"],
        swap_paths=["MyIA.AI.Notebooks"],
        blocking=True,
        needs_base=True,
        absorbed=True,
    ),
]


# ---------------------------------------------------------------------------
# TRANCHE 2 d'absorption (#12567) -- meme contrat que la tranche 1 (nom
# canonique, conclusion reelle, workflow d'origine retire de pull_request),
# trois formes moteur nouvelles par rapport a la tranche 1, portees par
# CINQ gardes (trois instances du ratchet autonome : failure-text,
# output-flood puis output-collapse advisory, #14959/#15327) :
#
#   - ratchet AUTONOME : le script fait lui-meme son diff base...HEAD, la lane
#     ne fournit que {base_ref}. Son self-test est un PRE-CONTROLE (`pre_argv`)
#     qui gate le garde comme le step distinct du workflow d'origine -- sans
#     shell, resolu identiquement sur tout hote.
#   - iter_paths + warn_rc : boucle par notebook change, rc=1 defaut / rc=2
#     introuvable (skip dans l'original, donc warn_rc=(2,) en defense
#     seconde, cf docstring du champ).
#   - iter_paths + dependance Pillow : deja installee par le job lane.
#
# Fidelite aux boucles d'origine : les fichiers SUPPRIMES par la PR sont
# sautes (`[ -f "$nb" ] || continue` dans l'original) -- le moteur filtre
# les arg_paths inexistants.
# ---------------------------------------------------------------------------
TRANCHE2: list[Guard] = [
    # Forme 1 : ratchet autonome binaire (exit 0/1), PRE-CONTROLE self-test
    # (les deux steps du workflow d'origine, sans shell).
    # Source : notebook-output-failure-ratchet.yml (job `ratchet`).
    Guard(
        name="Output-failure ratchet (base vs PR)",
        source="notebook-output-failure-ratchet.yml",
        paths=[
            "**.ipynb",
            "scripts/notebook_tools/check_output_failure_text.py",
            ".github/workflows/notebook-output-failure-ratchet.yml",
        ],
        pre_argv=[
            "python", "scripts/notebook_tools/check_output_failure_text.py",
            "--self-test",
        ],
        argv=[
            "python", "scripts/notebook_tools/check_output_failure_text.py",
            "{base_ref}",
        ],
        blocking=True,
        needs_base=True,
        absorbed=True,
    ),
    # Output-object flood ratchet: the sibling above watches text banners and
    # machine paths; nothing counted output OBJECTS per cell, so a notebook
    # could grow to 45k lines of dot-output objects while every other gate
    # stayed green (Sudoku-15, user report 2026-09-06).
    # Source : notebook-output-flood-ratchet.yml (job `ratchet`).
    Guard(
        name="Output-flood ratchet (base vs PR)",
        source="notebook-output-flood-ratchet.yml",
        paths=[
            "**.ipynb",
            "scripts/notebook_tools/check_output_flood.py",
            ".github/workflows/notebook-output-flood-ratchet.yml",
        ],
        pre_argv=[
            "python", "scripts/notebook_tools/check_output_flood.py",
            "--self-test",
        ],
        argv=[
            "python", "scripts/notebook_tools/check_output_flood.py",
            "{base_ref}",
        ],
        blocking=True,
        needs_base=True,
        absorbed=True,
    ),
    # Output-volume COLLAPSE ratchet, blocking since #21424 T2 (2026-10-19):
    # the two siblings above watch output GROWTH (flood) and failure
    # banners; nothing watched contraction -- #15209 lost 72 % of its output
    # chars (11 code cells executed "successfully", graceful-degradation
    # guards if api_ok:) while every gate stayed green. The ratchet
    # discriminates by CAUSE: signature of degradation gracieuse and
    # order-of-magnitude loss per cell, exempting the two mechanically
    # detectable legitimate causes (content moved to a notebook created
    # by the same diff, and diagnostic-text purge CS####/warning).
    #
    # The gate is BLOCKING since T2 -- a flagged cell is a hard failure
    # UNLESS the PR body carries a `## Output-collapse justification`
    # section naming the cell and the reason (NAMING c.2193 family, the
    # kernel-drift guard exemption). T1 brought the `--history` mode
    # (H.6 audit-history organ) so a contributor can locate the cell's
    # restore point and the responsible PR before justifying.
    Guard(
        name="Output-collapse ratchet (base vs PR)",
        source="notebook-output-collapse-ratchet.yml",
        paths=[
            "**.ipynb",
            "scripts/notebook_tools/check_output_collapse.py",
            ".github/workflows/notebook-output-collapse-ratchet.yml",
        ],
        pre_argv=[
            "python", "scripts/notebook_tools/check_output_collapse.py",
            "--self-test",
        ],
        argv=[
            "python", "scripts/notebook_tools/check_output_collapse.py",
            "{base_ref}",
        ],
        blocking=True,
        needs_base=True,
        absorbed=True,
    ),
    # Forme 2 : iter par notebook change, rc=1 defaut / rc=2 illisible.
    # Source : fabricated-output-gate.yml (job `fabricated-output`).
    Guard(
        name="No fabricated text output in changed notebooks",
        source="fabricated-output-gate.yml",
        paths=[
            "MyIA.AI.Notebooks/**/*.ipynb",
            "scripts/notebook_tools/detect_fabricated_outputs.py",
            ".github/workflows/fabricated-output-gate.yml",
        ],
        argv=[
            "python", "scripts/notebook_tools/detect_fabricated_outputs.py",
            "--check", "{changed_paths}",
        ],
        blocking=True,
        iterates_paths=True,
        absorbed=True,
        warn_rc=(2,),
    ),
    # Forme 3 : iter par notebook change + Pillow (deja dans le job lane).
    # Source : degenerate-figure-gate.yml (job `degenerate-figure`).
    Guard(
        name="No degenerate figure in changed notebooks",
        source="degenerate-figure-gate.yml",
        paths=[
            "MyIA.AI.Notebooks/**/*.ipynb",
            "scripts/notebook_tools/detect_blank_figures.py",
            ".github/workflows/degenerate-figure-gate.yml",
        ],
        argv=[
            "python", "scripts/notebook_tools/detect_blank_figures.py",
            "--check", "{changed_paths}",
        ],
        blocking=True,
        iterates_paths=True,
        absorbed=True,
        warn_rc=(2,),
    ),
    # Translation hot-drift ATTRIBUTION, advisory (#15322): a prose-realignment
    # PR that edits the source of a cell carrying a deposited translation
    # without resyncing its CSV row turns the repo-wide hot-subset ratchet
    # (#13551) red on MAIN -- and every open PR inherits the red (36 PRs at
    # once; incidents #15253 / #15136 / #15216). The ratchet must stay
    # repo-wide; what was missing is the per-PR question: which cells does
    # THIS diff put into the hot subset? The predicate is reused verbatim from
    # scripts/translation/check_translation_sync.py (issue constraint: no
    # second predicate that could diverge from the ratchet it protects); the
    # delta (source cells changed between merge-base and head) isolates the
    # PR's own contribution, so inherited main-side drift never flags. Advisory
    # per the issue: neutral conclusion naming the cells; blocking only after
    # the trigger rate is measured (calibration on 98 landed notebook PRs:
    # 6 flagged, 6/6 true positives -- the 3 documented incidents plus 3
    # repaired-after-the-fact landings the issue table did not list).
    # Source : translation-hot-drift-advisory.yml (stub dispatch-only).
    Guard(
        name="Translation hot-drift (base vs PR, advisory)",
        source="translation-hot-drift-advisory.yml",
        paths=[
            "MyIA.AI.Notebooks/**/*.ipynb",
            "translations/**/*.csv",
            "scripts/translation/check_pr_translation_drift.py",
            "scripts/translation/tests/test_check_pr_translation_drift.py",
            ".github/workflows/translation-hot-drift-advisory.yml",
        ],
        pre_argv=[
            "python", "scripts/translation/check_pr_translation_drift.py",
            "--self-test",
        ],
        argv=[
            "python", "scripts/translation/check_pr_translation_drift.py",
            "{base_ref}",
        ],
        blocking=False,
        needs_base=True,
        absorbed=True,
    ),
]


# ---------------------------------------------------------------------------
# TRANCHE 3 d'absorption (#13097, remede A) -- premier garde de la vague
# « metadata guards » pointee par la mesure de famine CI : sur les 9 gardes
# sans filtre `paths:` qui pesent ~50 % du volume `pull_request`, celui-ci
# est le seul dont le verdict est UNE invocation python a sortie de processus
# proche, sans ecriture PR (label/commentaire) ni bypass verdict-relevant :
#
#   - regression_scan.py sort 0 (propre) / 1 (sain->degrade) / 2 (import
#     casse) ; le workflow d'origine capture le rc, publie une annotation
#     ::warning ou ::notice, puis SORT TOUJOURS 0 -- le check-run d'origine
#     est donc vert en toute circonstance (ADVISORY, user 2026-06-20). Ici :
#     blocking=False rend neutral sur rc=1 -- le signal devient visible dans
#     le titre du check-run (« signale (advisory) ») au lieu d'etre enterre
#     dans les logs d'un check vert, et `pr_gate` compte neutral comme OK
#     (CONCLUSION_OK), donc le caractere jamais-bloquant est preserve.
#     rc=2 (import casse) est mappe succes par warn_rc, comme l'original
#     qui ne le distinguait pas non plus d'un passage.
#   - Les bypass d'origine (auteur bot, label `regression-accepted`) ne
#     changent PAS le verdict (le workflow sortait deja 0 apres bypass) :
#     les omettre ne durcit rien. Les PR du bot catalogue ne touchent pas
#     de notebooks, donc le filtre paths les laisse dehors de toute facon.
#   - Les autres 8 gardes de la liste #13097 restent hors lane pour
#     l'instant : les label-writers (stale-base, base-not-main,
#     variation-light-genre, variation-tag) exigeraient `pull-requests:
#     write` sur le job partage (escalade de permissions = decision
#     design coordinateur), et les multi-steps (translation-guard avec
#     override dual-key #10332, lane-claim-guard avec bypass
#     verdict-relevant bot/fork, secret-scan avec positive-controls)
#     exigent une extension du moteur (ctx PR author/body, pre-steps) --
#     tranches suivantes, une par vague, apres arbitrage.
# ---------------------------------------------------------------------------
TRANCHE3: list[Guard] = [
    # ADVISORY report-only (axe-2 output-health) : neutral sur
    # sain->degrade, jamais bloquant. Source : regression-guard.yml
    # (job `guard`, check-run « No notebook health regression »).
    Guard(
        name="No notebook health regression",
        source="regression-guard.yml",
        paths=[
            "MyIA.AI.Notebooks/**/*.ipynb",
            "scripts/notebook_tools/regression_scan.py",
            "scripts/notebook_tools/regression_allowlist.json",
            "scripts/notebook_tools/diagnose_broken.py",
            "scripts/notebook_tools/forensic_scan.py",
            ".github/workflows/regression-guard.yml",
        ],
        argv=[
            "python", "scripts/notebook_tools/regression_scan.py",
            "--guard", "--base", "{base_ref}", "--head", "HEAD",
            "--paths", "{changed_paths}",
        ],
        blocking=False,
        needs_base=True,
        iterates_paths=True,
        absorbed=True,
        warn_rc=(2,),
    ),
]

# TRANCHE 4 d'absorption (#12396) -- meme contrat que les tranches 1/2 (nom
# canonique, conclusion reelle, workflow source retire de pull_request),
# avec la nouveaute demandee par l'issue : un CONTROLE POSITIF d'identite
# byte-a-byte (scripts/ci/check_absorbed_check_run_identity.py + tests) qui
# cimente `guard.name` == nom de check-run rendu par le workflow source --
# la contrainte #12175 que les tranches 1/2/3 n'ont jamais verifiee.
#
# Forme moteur : iter_paths + warn_rc, IDENTIQUE a la forme 3 de la tranche 2
# (degenerate-figure) -- pour le gate markdown en plus : `needs_base` (son
# argv porte `--base {base_ref}`) et le nouveau flag `fail_on_all_warn`.
#
# Contenu de la tranche :
#   - le NOYAU du grain #12396 : md-content-loss-gate.yml (le gate markdown
#     "petite taille" a verdict check-run qui tournait encore dedie). Sa
#     clause anti-auto-desarmement AGREGEE (#8655/#8656 : "tous les
#     notebooks lus sont illisibles -> exit 1") est portee par le flag
#     `fail_on_all_warn` -- sans lui, `warn_rc` lisserait la panne en succes
#     et absorber muterait la propriete.
#   - les 4 gates SVG de la serie #6959/#6971/#7008 (#12384) : derniers
#     petits gates d'ABSENCE a verdict check-run en workflow dedie, meme
#     squelette (boucle par notebook change, rc=1 defaut / rc=2 illisible,
#     aucun besoin d'ecriture PR).
#
# Exclusion documentee (cf #13097 pour la tranche 3) :
#   - markdown-claims-output-advisory.yml / scan-md-hierarchy-drift.yml :
#     verdict = COMMENTAIRE PR, pas check-run -> exigent `pull-requests:
#     write`, refuse par le registre.
# ---------------------------------------------------------------------------
TRANCHE4: list[Guard] = [
    Guard(
        name="No SVG broken-geometry (negative-dim) defect in changed notebooks",
        source="svg-broken-geometry-gate.yml",
        paths=[
            "MyIA.AI.Notebooks/**/*.ipynb",
            "scripts/notebook_tools/detect_svg_broken_geometry.py",
            ".github/workflows/svg-broken-geometry-gate.yml",
        ],
        iterate_paths=["MyIA.AI.Notebooks/**/*.ipynb"],
        argv=[
            "python", "scripts/notebook_tools/detect_svg_broken_geometry.py",
            "{changed_paths}", "--check",
        ],
        blocking=True,
        iterates_paths=True,
        absorbed=True,
        warn_rc=(2,),
    ),
    Guard(
        name="No SVG decimal-comma defect in changed notebooks",
        source="svg-decimal-comma-gate.yml",
        paths=[
            "MyIA.AI.Notebooks/**/*.ipynb",
            "scripts/notebook_tools/detect_svg_decimal_commas.py",
            ".github/workflows/svg-decimal-comma-gate.yml",
        ],
        iterate_paths=["MyIA.AI.Notebooks/**/*.ipynb"],
        argv=[
            "python", "scripts/notebook_tools/detect_svg_decimal_commas.py",
            "{changed_paths}", "--check",
        ],
        blocking=True,
        iterates_paths=True,
        absorbed=True,
        warn_rc=(2,),
    ),
    Guard(
        name="No SVG empty-display defect in changed notebooks",
        source="svg-empty-display-gate.yml",
        paths=[
            "MyIA.AI.Notebooks/**/*.ipynb",
            "scripts/notebook_tools/detect_svg_empty_display.py",
            ".github/workflows/svg-empty-display-gate.yml",
        ],
        iterate_paths=["MyIA.AI.Notebooks/**/*.ipynb"],
        argv=[
            "python", "scripts/notebook_tools/detect_svg_empty_display.py",
            "{changed_paths}", "--check",
        ],
        blocking=True,
        iterates_paths=True,
        absorbed=True,
        warn_rc=(2,),
    ),
    Guard(
        name="No offscreen-flat SVG in changed notebooks",
        source="svg-offscreen-flat-gate.yml",
        paths=[
            "MyIA.AI.Notebooks/**/*.ipynb",
            "scripts/notebook_tools/detect_svg_offscreen_flat.py",
            ".github/workflows/svg-offscreen-flat-gate.yml",
        ],
        iterate_paths=["MyIA.AI.Notebooks/**/*.ipynb"],
        argv=[
            "python", "scripts/notebook_tools/detect_svg_offscreen_flat.py",
            "--check", "{changed_paths}",
        ],
        blocking=True,
        iterates_paths=True,
        absorbed=True,
        warn_rc=(2,),
    ),
    # Noyau du grain #12396 : le gate MARKDOWN a verdict check-run. Compare
    # chaque notebook change a sa base git (--base {base_ref}) ; rc=1 perte de
    # contenu, rc=2 illisible. Anti-auto-desarmement AGREGE portee par
    # `fail_on_all_warn` (cf commentaire du champ et clause #8655/#8656 du
    # workflow d'origine) : un detecteur casse ou une ref git manquante ne
    # doit pas produire un quitus vert par silence.
    Guard(
        name="No markdown content loss in changed notebooks",
        source="md-content-loss-gate.yml",
        paths=[
            "MyIA.AI.Notebooks/**/*.ipynb",
            "scripts/notebook_tools/detect_md_content_loss.py",
            ".github/workflows/md-content-loss-gate.yml",
        ],
        iterate_paths=["MyIA.AI.Notebooks/**/*.ipynb"],
        argv=[
            "python", "scripts/notebook_tools/detect_md_content_loss.py",
            "--base", "{base_ref}", "--check", "{changed_paths}",
        ],
        blocking=True,
        needs_base=True,
        iterates_paths=True,
        absorbed=True,
        warn_rc=(2,),
        fail_on_all_warn=True,
    ),
]


# ---------------------------------------------------------------------------
# TRANCHE 5 d'absorption (#12567) -- garde de derive pytest testpaths vs CI.
# Forme moteur : scan global simple, sans base (le script lit pytest.ini +
# tous les workflows et fait la difference -- pas de notion de delta base
# vs head pour cette garde). Meme contrat que la tranche 1 forme 1.
#
# Selection rationale : apres les 4 premieres tranches, le scan systematique
# (script ci-dessus) des 96 workflows pull_request ne trouve que 2 mono-script
# restants : (1) base-not-main-advisory.yml -- ecrit un label + commentaire
# PR, donc exige `pull-requests: write` exclus par le registre (#13097 /
# tranche 3 documente l'exclusion) ; (2) testpaths-coverage-guard.yml --
# mono-script, `contents: read` only, scan global sans base. La tranche 5
# absorbe ce dernier.
#
# Forme : scan global, pas de `paths:` restrictif (la garde porte sur pytest.ini
# + workflows declares comme sources de verite -- tout PR touchant un test
# config peut deriver la garde). Le filtre `paths:` du workflow d'origine
# est reporte tel quel dans `Guard.paths` pour preserver le comportement
# de declenchement actuel : une PR qui ne touche aucun de ces chemins ne
# declenche PAS la garde absorbee (coherence avec les tranches 1-4).
# ---------------------------------------------------------------------------
TRANCHE5: list[Guard] = [
    Guard(
        name="testpaths vs CI coverage",
        source="testpaths-coverage-guard.yml",
        paths=[
            "pytest.ini",
            "scripts/check_testpaths_coverage.py",
            # T4 (#25366) : le ratchet d'inventaire doit voir toute PR
            # touchant un dossier de tests ou un module de test, où
            # qu'il vive — scripts-tests.yml ne regarde que scripts/**
            # et tests/**, or la dette mesurée vit surtout sous
            # MyIA.AI.Notebooks/ (16 des 30 doublons : ICT-Series).
            "scripts/tests/baseline_testpaths_inventory.json",
            "**/tests/**",
            "**/test_*.py",
            ".github/workflows/scripts-tests.yml",
            ".github/workflows/ml-tests.yml",
            ".github/workflows/secret-scan.yml",
            # secret-scan-controls.yml porte depuis #25510 les cibles gitleaks
            # de WORKFLOW_COVERAGE : l'editer peut desynchroniser le dict.
            ".github/workflows/secret-scan-controls.yml",
            ".github/workflows/ict-tests.yml",
            # sudoku-tests.yml declare une cible de couverture (cible-fichier
            # `test_dlx_certificates.py`, cablage de #22375) : l'editer peut
            # desynchroniser WORKFLOW_COVERAGE, donc il declenche la garde.
            ".github/workflows/sudoku-tests.yml",
            ".github/workflows/testpaths-coverage-guard.yml",
        ],
        argv=[
            "python", "scripts/check_testpaths_coverage.py",
            "--verbose", "--inventory",
            "--baseline", "scripts/tests/baseline_testpaths_inventory.json",
        ],
        blocking=True,
        absorbed=True,
    ),
]


# ---------------------------------------------------------------------------
# TRANCHE 6 d'absorption (#14325) -- garde markdown deaccent (advisory).
# Forme moteur : iterate_paths (boucle par notebook change), meme contrat
# que TRANCHE4 md-content-loss. Le detecteur est la VERSION DURCIE
# `detect_markdown_deaccent.py` (PR #14248 MERGED), pas l'ancien
# `detect_accent_stripping.py` que #14325 mentionne -- le body de l'issue
# dit explicitement « cabler la version durcie une fois mergee ».
#
# Pourquoi advisory, pas bloquant : la dette markdown repo-wide (#14064)
# est de 37 286 candidats, dont 16 % de FP certains sur les homographes
# `des`/`sur`/`mesure` ; passer la garde en blocking sur une premiere
# introduction ferait rougir des PRs sur de la dette heritee, et
# l'instrument perdrait son sens (cf c.938-L1 : « resultat VERT peut etre
# integralement DETRUIT »). Le choix -- assumption explicite : advisory
# signale SANS bloquer, et un futur passage en blocking (separe, post
# acceptance 0 finding repo-wide) sera tranche par le coordinateur quand
# la dette aura ete traitee par serie.
#
# Forme exit : le detecteur rend rc=0 clean / rc=2 findings (sur
# `--fail-on-findings`). Avec `warn_rc=(2,)` et `blocking=False` :
#   - rc=2 est agrege en succes par fast-lane (`run_iter`) -- la lane ne
#     rougit JAMAIS sur cette garde.
#   - rc=1 (vacuous scan / fichier introuvable) reste succes -- un chemin
#     detruit ou un notebook absent ne fait pas echouer la garde.
#   - rc != 0/1/2 reste un detecteur casse : fast-lane le publie comme
#     failure pour eviter un quitus vert silencieux (anti-auto-desarmement,
#     #8655/#8656 transpose de TRANCHE4).
#
# Selection rationale : aucun workflow dedie per-PR ne cable ce detecteur
# au moment de #14325 (mesure le 2026-09-03, cf body issue : « rien ne les
# fait tourner sur les PRs »). Le scan systematique des 96 workflows
# pull_request ne trouve rien d'autre -- c'est exactement la forme de
# TRANCHE4 md-content-loss (meme cabine, meme issue), et c'est la voie
# canonique pour ne pas multiplier les workflows.
# ---------------------------------------------------------------------------
TRANCHE6: list[Guard] = [
    Guard(
        name="Markdown deaccent advisory (per-notebook, label, non-blocking)",
        source="markdown-deaccent-advisory.yml",
        paths=[
            "MyIA.AI.Notebooks/**/*.ipynb",
            "scripts/notebook_tools/detect_markdown_deaccent.py",
            "scripts/notebook_tools/tests/test_detect_markdown_deaccent.py",
            ".github/workflows/markdown-deaccent-advisory.yml",
        ],
        iterate_paths=["MyIA.AI.Notebooks/**/*.ipynb"],
        argv=[
            "python", "scripts/notebook_tools/detect_markdown_deaccent.py",
            "--json", "--fail-on-findings", "{changed_paths}",
        ],
        blocking=False,  # advisory : TRANCHE6 ne rougit JAMAIS une PR (cf #14325)
        iterates_paths=True,
        absorbed=True,
        warn_rc=(1, 2),  # rc=2 = findings (signale sans bloquer) ; rc=1 = vacuous
    ),
]


# ---------------------------------------------------------------------------
# TRANCHE 7 -- detecteur de prose repetee intra-notebook (« radotage »).
# Origine : demande user 2026-09-05 (« est-ce qu'on est en mesure de se doter
# d'un organe qui repèrera les notebooks qui radotent, sans exploser le temps
# de CI ? »), incident fondateur = les puces « ponts » de la section 5 de
# Search-09c paraphrasaient la table « ponts » de la section 7 (fix PR #14794).
#
# Forme moteur : iterate_paths per-notebook, MEME CABINE que TRANCHE6 (le
# detecteur rend rc=2 sur --fail-on-findings, rc=1 sur illisible/vacuue).
# Le pre-controle --self-test epingle le temoin fondateur en fixture : un
# detecteur qu'on ne peut pas montrer en train de tirer est indiscernable
# d'un detecteur debranche (lecon #11685/#12817, cf pre_argv TRANCHE2).
#
# Pourquoi advisory, pas bloquant : la dette corpus mesuree au cablage est
# de 999 findings / 1228 notebooks (sweep 4,5 s), dominée par le miroir
# intro-plan / conclusion-recap -- du radotage structurel réel mais a
# trancher par l'humain notebook par notebook. Bloquer rougirait toute PR
# touchant un notebook porteur de dette heritee. Cout CI negligeable :
# quelques millisecondes par notebook touche (scan texte pur, jamais un
# sweep repo-wide dans le slot per-PR).
#
# INCIDENT DE CABLAGE corrige dans la meme PR : TRANCHE6 (#14469) avait ete
# enregistre ici SANS etre importe/agrege par fast_lane.py -- le garde
# deaccent etait donc muet sur toutes les PRs malgre son `absorbed=True`.
# Cette tranche ajoute le test de parite registre->moteur
# (test_every_tranche_in_the_registry_is_run_by_the_engine) qui rend
# l'oubli impossible pour les tranches futures.
# ---------------------------------------------------------------------------
TRANCHE7: list[Guard] = [
    Guard(
        name="Repeated-prose advisory (per-notebook, non-blocking)",
        source="repeated-prose-advisory.yml",
        paths=[
            "MyIA.AI.Notebooks/**/*.ipynb",
            "scripts/notebook_tools/detect_repeated_prose.py",
            "scripts/notebook_tools/tests/test_detect_repeated_prose.py",
            ".github/workflows/repeated-prose-advisory.yml",
        ],
        iterate_paths=["MyIA.AI.Notebooks/**/*.ipynb"],
        pre_argv=[
            "python", "scripts/notebook_tools/detect_repeated_prose.py",
            "--self-test",
        ],
        argv=[
            "python", "scripts/notebook_tools/detect_repeated_prose.py",
            "--json", "--fail-on-findings", "{changed_paths}",
        ],
        blocking=False,  # advisory : signale le radotage, ne rougit jamais
        iterates_paths=True,
        absorbed=True,
        warn_rc=(1, 2),  # rc=2 = findings ; rc=1 = illisible/vacuue
    ),
]


# ---------------------------------------------------------------------------
# TRANCHE 8 -- Smart Contracts claim/invocation/proof and bounded drift.
# Both guards scan the complete series on HEAD and on the merge base, then
# compare JSON snapshots. Existing debt stays visible without blocking; only a
# new or worsened notebook/rule verdict fails the PR. Papermill state remains
# owned by its existing canonical detectors rather than duplicated here.
# ---------------------------------------------------------------------------
TRANCHE8: list[Guard] = [
    Guard(
        name="Smart-contract engine proof ratchet",
        source=FAST_LANE_NATIVE,
        paths=[
            "MyIA.AI.Notebooks/SymbolicAI/SmartContracts/**/*.ipynb",
            "scripts/notebook_tools/audit_engine_named_not_invoked.py",
            "scripts/notebook_tools/tests/test_audit_engine_named_not_invoked.py",
            "scripts/ci/fast_lane.py",
            "scripts/ci/fast_lane_registry.py",
        ],
        argv=[
            "python", "scripts/notebook_tools/audit_engine_named_not_invoked.py",
            "--scan-all", "MyIA.AI.Notebooks/SymbolicAI/SmartContracts",
            "--json",
        ],
        delta_argv=[
            "python", "scripts/notebook_tools/audit_engine_named_not_invoked.py",
            "--compare-base", "{base_json}",
            "--compare-head", "{head_json}", "--json",
        ],
        swap_paths=["MyIA.AI.Notebooks/SymbolicAI/SmartContracts"],
        needs_base=True,
        absorbed=True,
    ),
    Guard(
        name="Smart-contract standards and execution ratchet",
        source=FAST_LANE_NATIVE,
        paths=[
            "MyIA.AI.Notebooks/SymbolicAI/SmartContracts/**/*.ipynb",
            "scripts/notebook_tools/detect_smartcontract_drift.py",
            "scripts/notebook_tools/tests/test_detect_smartcontract_drift.py",
            "scripts/ci/fast_lane.py",
            "scripts/ci/fast_lane_registry.py",
        ],
        argv=[
            "python", "scripts/notebook_tools/detect_smartcontract_drift.py",
            "--scan-all", "MyIA.AI.Notebooks/SymbolicAI/SmartContracts",
            "--json",
        ],
        delta_argv=[
            "python", "scripts/notebook_tools/detect_smartcontract_drift.py",
            "--compare-base", "{base_json}",
            "--compare-head", "{head_json}", "--json",
        ],
        swap_paths=["MyIA.AI.Notebooks/SymbolicAI/SmartContracts"],
        needs_base=True,
        absorbed=True,
    ),
]


# ---------------------------------------------------------------------------
# TRANCHE 9 -- intervalle de credibilite DECLARE vs AFFICHE (#15592).
#
# Garde NATIF : il n'absorbe aucun workflow d'origine, il ferme une classe de
# defaut. C'est pour cela qu'il a sa propre tranche plutot qu'une place dans
# `PILOT` (qui absorbe des workflows existants) ou dans `TRANCHE8` (scopee
# Smart Contracts -- y ranger un garde arviz rendrait son en-tete faux).
#
# Le defaut fondeur est #15156 : `hdi_prob=` remplace par `ci_prob=` sans
# `ci_kind`, donc sans re-execution. En arviz 1.1, `ci_kind` vaut `None` par
# defaut et la bibliotheque le resout en `"eti"` -- la migration s'executait,
# la sortie restait en `hdi`, et plus rien ne comparait les deux.
#
# PORTEE : arbre ENTIER, et le garde est BLOQUANT. Ce n'est legitime que si la
# baseline est verte -- mesuree, pas supposee : 18 cellules a colonne
# d'intervalle sur 1254 notebooks, 0 desaccord, avant enregistrement.
# ---------------------------------------------------------------------------
TRANCHE9: list[Guard] = [
    Guard(
        name="interval-kind-consistency-guard",
        source=FAST_LANE_NATIVE,
        paths=[
            "MyIA.AI.Notebooks/**/*.ipynb",
            "scripts/notebook_tools/check_interval_kind_consistency.py",
            "scripts/ci/fast_lane.py",
            "scripts/ci/fast_lane_registry.py",
        ],
        argv=[
            "python",
            "scripts/notebook_tools/check_interval_kind_consistency.py",
        ],
        blocking=True,
        absorbed=True,
    ),
]


# ---------------------------------------------------------------------------
# TRANCHE 10 (c.1090) -- ferme l'angle mort remonte par Hermes Concern sur la
# PR #15631 (2026-09-11T19:06:00Z) :
#
#   'Invalid Notebook / outputs is a required property /
#    Using nbformat v5.10.4 and nbconvert v7.17.0'
#
# Le c.1082 fabrication de Dynamics-05-Agents-Bornes-Lean.ipynb a omis
# la cle `outputs` de 9/9 cellules code. Papermill (validator permissif) a
# accepte, le kernel lean4-wsl n'a rien produit (hang faute de `.lake/`), la
# cle n'a jamais ete injectee -- resultat : un notebook structurellement
# invalide contre le schema nbformat 5.10.4.
#
# Renomme TRANCHE9 -> TRANCHE10 pour eviter la collision avec l'interval-kind
# mergé sur main via PR #15624 (3342d97342, 2026-09-12T02:57:59+02:00 -- anterieur
# a ce rebase). Collision signalee par le rebase c.1090.
#
# Ce garde verifie la PRESENCE + le TYPE de `outputs` sur chaque cellule
# code. `outputs: []` est PASS (la forme canonique d'une cellule non executee
# / stub), `outputs: <non-list>` est FAIL. Il complement sans dupliquer les
# gardes H.1/H.3/C.1 du `notebook-execution-required.yml` -- trois invariants
# distincts, trois organes distincts.
#
# Dette repo-wide (c.1084 sweep initial sur main d14b1ac098) : 0 defective
# code-cell / 0 notebook. Le corpus est deja conforme au moment du cablage.
# On peut donc demarrer en `blocking=True` -- un garde qui protege un
# invariant deja tenu est ce qu'il y a de plus sain : il empeche la
# recurrence sans pourrir le merge-gate. Si la dette etait >0, on aurait
# demarre ADVISORY + migration par lots avant de basculer en bloquant.
# ---------------------------------------------------------------------------
TRANCHE10: list[Guard] = [
    Guard(
        name="Notebook outputs required (H.4 schema)",
        source="notebook-outputs-required.yml",
        paths=[
            "MyIA.AI.Notebooks/**/*.ipynb",
            "scripts/notebook_tools/check_notebook_outputs_required.py",
            ".github/workflows/notebook-outputs-required.yml",
            "scripts/ci/fast_lane_registry.py",
        ],
        argv=[
            "python", "scripts/notebook_tools/check_notebook_outputs_required.py",
            "--pr-diff", "{base_ref}", "HEAD", "--json",
        ],
        blocking=True,
        needs_base=True,
        absorbed=True,
        # #23068 : un perimetre PR non evaluable (sonde git en echec, rc 2)
        # emet en NEUTRAL "incident du garde" -- pas un rouge bloquant qui
        # accuserait la PR, pas un vert silencieux non plus.
        warn_rc=(2,),
    ),
]


# ---------------------------------------------------------------------------
# TRANCHE 11 (c.1092) -- SOURCE-volume COLLAPSE (#15901).
#
# Garde NATIF : comme TRANCHE9, il n'absorbe aucun workflow d'origine -- il
# ferme une classe de defaut. Sa tranche est propre pour la meme raison : le
# ranger dans TRANCHE2 (a cote de son frere `check_output_collapse.py`)
# rendrait l'en-tete de TRANCHE2 faux, puisqu'il n'existe pas de workflow
# `notebook-source-collapse-ratchet.yml` a absorber.
#
# Le defaut fondeur est #15862 : la cellule `c989_independent_v2` de
# Dynamics-04-Open-Source-Game-Theory-Python.ipynb a perdu 3116 caracteres de
# source (8425 -> 5309, -37.0 %) -- une table declarative et un `assert` ont
# disparu -- et AUCUN des ~30 ratchets n'a bronche, parce que tous mesurent
# des SORTIES, des sequences ou de la structure. Aucun ne mesurait la
# SUBSTANCE de la source : la perte etait invisible par CONSTRUCTION (une
# table supprimee et un `assert` reduit ne produisent aucune sortie).
#
# CONTRAINTE DE CALIBRATION -- c'est elle qui interdit de copier le frere :
# la contraction reelle vaut un facteur 1.59, donc une regle
# << ordre de grandeur >> (MAGNITUDE_FACTOR=10 cote sortie) resterait
# SILENCIEUSE sur l'incident meme qui a motive l'organe. Le discriminant est
# donc un seuil ABSOLU (perte >= 1000 caracteres sur une base >= 500) ET un
# ratio modeste (>= 25 %). Les deux causes legitimes mecaniquement
# detectables exemptent le signal : contenu deplace vers une AUTRE cellule du
# MEME notebook, et purge de texte de diagnostic (warnings CS####).
#
# ADVISORY jusqu'a calibration plus poussee sur l'historique (point 3 de
# l'issue) : la mesure de FP sur le corpus n'est pas encore faite.
#
# SECOND MECANISME, meme famille, ajoute par #16110 : la source survit en
# VOLUME et perd sa STRUCTURE (tous les `\n` retires a l'ecriture, la cellule
# se replie en un seul commentaire). Le discriminant de volume y est aveugle
# par construction -- le cas fondateur #16097 (Lean-18 cellule 40cb37d5)
# GROSSIT (1132 -> 1728 caracteres) et le gate s'arrete avant tout plancher --
# et `notebook-cell-source-parses` aussi, puisqu'une cellule entierement
# commentee se parse proprement. Le discriminant est le NOMBRE D'INSTRUCTIONS :
# `emptied` (> 0 -> 0) et `orphan-output` (sortie non vide sur une cellule a
# 0 instruction, sans magic IPython). Calibration : 0 finding structurel sur
# les 11 970 cellules des 953 notebooks Python de `main`, et 0 sur 18
# notebooks changes par 12 PR mergees. Le critere 1 de l'issue (compte des
# items sans `\n` final) est REFUTE par mesure et n'est PAS implemente : ce
# compte mesure la granularite de serialisation (source caractere par
# caractere sur `21_LoRA_FineTuning.ipynb`, 802 items non termines, cellule
# saine), pas une corruption.
# ---------------------------------------------------------------------------
TRANCHE11: list[Guard] = [
    Guard(
        name="Source-collapse ratchet (base vs PR, advisory)",
        source=FAST_LANE_NATIVE,
        paths=[
            "**.ipynb",
            "scripts/notebook_tools/check_source_collapse.py",
            "scripts/notebook_tools/tests/test_check_source_collapse.py",
            ".claude/rules/pr-review-discipline.md",
            "scripts/ci/fast_lane.py",
            "scripts/ci/fast_lane_registry.py",
        ],
        pre_argv=[
            "python", "scripts/notebook_tools/check_source_collapse.py",
            "--self-test",
        ],
        argv=[
            "python", "scripts/notebook_tools/check_source_collapse.py",
            "{base_ref}",
        ],
        blocking=False,
        needs_base=True,
        absorbed=True,
    ),
]

# ---------------------------------------------------------------------------
# TRANCHE 13 -- reading-anchor advisory (#16695).
#
# Garde NATIF absorbant le workflow d'origine (needs_base=True, delta vs base,
# self-test pre-control #11685). Advisory non bloquant a zero FP mesure.
# ---------------------------------------------------------------------------
TRANCHE13: list[Guard] = [
    Guard(
        name="Reading-anchor advisory (lecture sans output, #16695)",
        source=FAST_LANE_NATIVE,
        paths=[
            "**.ipynb",
            "scripts/notebook_tools/check_reading_anchor.py",
            "scripts/notebook_tools/tests/test_check_reading_anchor.py",
            "scripts/ci/fast_lane.py",
            "scripts/ci/fast_lane_registry.py",
        ],
        pre_argv=[
            "python", "scripts/notebook_tools/check_reading_anchor.py",
            "--self-test",
        ],
        argv=[
            "python", "scripts/notebook_tools/check_reading_anchor.py",
            "--base", "{base_ref}",
            "--head", "HEAD",
            "--fail", "--json",
        ],
        blocking=False,
        needs_base=True,
        absorbed=True,
    ),
]

# ---------------------------------------------------------------------------
# TRANCHE 12 -- link-label agreement advisory (#16645).
#
# Garde NATIF : comme TRANCHE6/9/11, il n'absorbe aucun workflow d'origine --
# il ferme une classe de defaut (le predicat "le LIBELLE nomme un notebook
# different de la CIBLE", cf incident fondateur #13645 et la discussion
# #15867 sur le scope decks). Aucune absorption possible parce qu'aucun
# workflow dedie n'existait pour ce script au moment de l'issue #16645.
#
# Pourquoi advisory, pas bloquant : la dette repo-wide mesuree au cablage
# est de 0 finding sur main (scan 2198 fichiers, cf body #16645 "0 desaccord
# / 2182 fichiers"). Demarrer en blocking serait strict sur du vide ; un
# garde qui protege un invariant deja tenu demarre ADVISORY pour calibration
# avant promotion (cf TRANCHE11 source-collapse qui suivait la meme voie).
# Cout CI : ~5 s par scan global (`scripts/notebook_tools/check_link_label_agreement.py
# --fail` rend 0 en 4-5 s sur 2198 fichiers mesures le 2026-09-20) -- dans
# le budget de la voie rapide.
#
# Forme moteur : scan global simple, sans base (le script compare libelle a
# cible dans chaque document, ne confronte pas a une base). Meme contrat
# que TRANCHE1 forme 1 (check-links), en advisory.
#
# Le nom porte `advisory` pour que le filtre pr_gate (`is_advisory` matche
# le mot-cle dans le nom de check-run) le traite comme tel et ne le compte
# jamais comme defaut bloquant. Le check-run apparait en `neutral` sur la
# PR -- signal visible, jamais rougissant.
# ---------------------------------------------------------------------------
TRANCHE12: list[Guard] = [
    Guard(
        name="Link-label agreement (per-notebook, advisory)",
        source=FAST_LANE_NATIVE,
        paths=[
            "MyIA.AI.Notebooks/**/*.ipynb",
            "MyIA.AI.Notebooks/**/README.md",
            "docs/**/*.md",
            "slides/**/slides.md",
            "scripts/notebook_tools/check_link_label_agreement.py",
            "scripts/notebook_tools/tests/test_check_link_label_agreement.py",
            "scripts/ci/fast_lane_registry.py",
        ],
        argv=[
            "python", "scripts/notebook_tools/check_link_label_agreement.py",
            "--fail",
        ],
        blocking=False,  # advisory : signale le desaccord label/cible, ne rougit jamais
        absorbed=True,
    ),
]


# TRANCHE 13 -- cellules de lecture scindees « Lecture » + « Lecture
# chiffree » (#16762, parapluie user). Forme moteur : iterate_paths
# per-notebook, MEME CABINE que TRANCHE6/7 (rc=2 findings sur
# --fail-on-findings, rc=1 illisible/vacuue).
#
# Origine : nit user sur #16554 (2026-09-17) -- « Pourquoi Lecture puis
# Lecture chiffree. Il aurait fallu fusionner les 2, pas rajouter une
# interpretation derriere une autre avec recouvrement partiel ». L'organe a
# ete livre par le recensement #16786 ; cette tranche le cable. Mandat user
# 2026-09-20 (body #13410 section STOP) : « Une sortie de cellule a UNE
# cellule de lecture. Si elle en a deja une, on la REECRIT. On n'en ajoute
# jamais une seconde. »
#
# Pourquoi advisory, pas bloquant : la dette corpus heritee mesuree au
# cablage est de 109 findings sur origin/main @545d9ec639 (98 generic_pair,
# 8 separated_by_code, 3 named_split -- ces derniers fusionnes par la PR
# soeur #17025). Un garde bloquant rougirait chaque PR touchant un notebook
# porteur de dette heritee. Passage en blocking a trancher par le
# coordinateur apres resorption de la dette par serie (precedent TRANCHE6
# #14325, TRANCHE7).
# ---------------------------------------------------------------------------
#
# Renomme TRANCHE12 -> TRANCHE14 au merge de #17031 : la PR soeur #16645
# (link-label agreement) a pris TRANCHE12 sur main entre-temps, et TRANCHE13
# etait deja pris par reading-anchor (#16695) -- la premiere version de ce
# renommage reutilisait TRANCHE13 et le second binding ecrasait le premier :
# reading-anchor disparaissait du registre et Scripts Tests rougissait sur
# toute PR (test_tranche13_reading_anchor_advisory_guard_is_wired). Meme
# classe de collision que le renommage TRANCHE9 -> TRANCHE10 plus haut -- le
# POSTERIEUR cede l'index, jamais l'inverse (deux affectations du meme nom se
# remplaceraient silencieusement et un garde disparaitrait du registre).
#
# PROMOTION EN CLIQUET (#17044, 2026-09-24). Le garde naissait advisory : la
# dette corpus heritee au cablage (109 findings) aurait rougi toute PR
# touchant un carnet porteur, ce qui punit le voisin, pas l'auteur. Le
# cliquet leve exactement cette objection sans renoncer au mandat user
# 2026-09-20 (« une sortie de cellule a UNE cellule de lecture ; si elle en a
# deja une, on la REECRIT, on n'en ajoute jamais une seconde ») : il ne
# regarde QUE ce que la PR change -- lectures AJOUTEES (detect_added_readings)
# ou compte de paires qui MONTE sur un carnet touche. Les 91 findings herites
# restent donc grandfathered, et le cliquet ne rougit que l'augmentation.
# Mesure avant cablage : 0/11 faux positifs sur les 11 dernieres PR notebook
# mergees, controle positif fondateur 26+16 intact (organe
# scripts/ci/check_17464_positive_control.py), self-test 5/5.
TRANCHE14: list[Guard] = [
    Guard(
        name="Split-reading ratchet (base vs PR)",
        source="split-reading-advisory.yml",
        paths=[
            "MyIA.AI.Notebooks/**/*.ipynb",
            "scripts/notebook_tools/check_split_reading_cells.py",
            "scripts/tests/test_check_split_reading_cells.py",
            ".github/workflows/split-reading-advisory.yml",
        ],
        pre_argv=[
            "python", "scripts/notebook_tools/check_split_reading_cells.py",
            "--self-test",
        ],
        argv=[
            "python", "scripts/notebook_tools/check_split_reading_cells.py",
            "--base-ref", "{base_ref}", "--head", "HEAD",
            "--json", "--fail-on-findings",
        ],
        blocking=True,  # cliquet : rougit l'AJOUT de lecture scindee, jamais la dette heritee
        needs_base=True,
        absorbed=True,
    ),
]

# ---------------------------------------------------------------------------
# TRANCHE 15 -- garde natif anti-invocation-directe lake (#15666, T4).
#
# L'epic #15666 impose un organe canonique d'exécution Lean
# (``scripts/lean/lean_exec.py`` : admission machine-wide fail-closed, budget
# min-des-sources, backend epingle par lake) et exige pour sa tranche T4 :
# « un garde CI qui refuse toute nouvelle invocation directe de
# ``lake build``/``lake env lean`` dans du code d'orchestration hors
# allowlist documentée ». Le défaut fondateur (2026-09-12 : ~30 processus
# ``lean.exe`` à 95 % du CPU, DriveFS et Claudish étouffés) est réintroduit
# par CHAQUE voie directe qui échappe au budget commun -- ce garde ferme la
# porte d'entrée, l'allowlist documente la dette de migration (ratchet
# descendant : une entrée devenue stérile est signalée, jamais ignorée).
#
# Détection AST (pas grep) : docstrings, sondes ``which``, tests
# d'appartenance et prose d'erreur ne comptent pas. Calibration mesurée sur
# le corpus : 6 fichiers en dette, 0 faux positif -- chaque classe de FP
# rencontrée a son négatif dans test_check_lake_direct_invocation.py.
# ---------------------------------------------------------------------------
# Renomme TRANCHE12 -> TRANCHE15 au merge : les PR #16645 (link-label),
# #17031 (split-reading) puis #17485 (dedupe TRANCHE13) ont pris
# TRANCHE12/TRANCHE13/TRANCHE14 sur main entre-temps.
# Regle registry : le POSTERIEUR cede l'index (cf renommage TRANCHE9 -> TRANCHE10).
TRANCHE15: list[Guard] = [
    Guard(
        name="lake-direct-invocation-guard",
        source=FAST_LANE_NATIVE,
        paths=[
            "**/*.py",
            "scripts/lean/check_lake_direct_invocation.py",
            "scripts/lean/lake_direct_allowlist.json",
            "scripts/lean/tests/test_check_lake_direct_invocation.py",
            "scripts/ci/fast_lane.py",
            "scripts/ci/fast_lane_registry.py",
        ],
        argv=[
            "python", "scripts/lean/check_lake_direct_invocation.py",
            "--all", "--check",
        ],
        blocking=True,
        # `absorbed=True` (#19168) : sans lui le garde emettait
        # `fast-lane (ombre): lake-direct-invocation-guard` avec une
        # conclusion neutre et n'entrait pas dans `blocking_failed` -- son
        # `blocking=True` ne bloquait rien. Verifie vert sur `main` avant
        # absorption (`--all --check` -> rc=0, 6 fichiers en dette tous
        # allowlistes), donc l'absorption ne rougit aucune PR existante.
        absorbed=True,
    ),
]


# ---------------------------------------------------------------------------
# TRANCHE 16 (#18048) -- garde caracteres de controle dans les sources de
# cellules. Un outil d'ecriture qui interprete les echappements Python
# transforme ``\a``, ``\b``, ``\f`` ou ``\v`` d'une source en caractere de
# controle : le JSON reste valide (controles echappes \u0007/\b/\f), le
# notebook s'execute, aucun organe ne rougissait -- mais le rendu est casse
# (LaTeX illisible, regex affichee fausse).
#
# Temoins fondateurs (body #18048, tous deux en test dans
# scripts/tests/test_check_control_chars_in_cells.py) :
#   - POSITIF : tete f19ca6ff91 de la PR #17919 (MGS-01-Introduction
#     cellule 10) -- 3x U+0007 dans ``$\sigma\<BEL>pprox 12$`` (intention
#     : ``\approx``) ;
#   - NEGATIF : main post-fix -- la cellule 18 markdown de
#     auditer-la-conformite-visuelle.ipynb porte le texte LITERAL ``\b``
#     (frontiere de regex, backslash + b en clair), qui ne doit JAMAIS
#     rougir ; son U+0008 herite est repare dans la meme PR.
#
# Forme : delta base-vs-head sur les cellules AJOUTEES ou MODIFIEES (le
# stock herite ne rougit pas -- une source identique a l'identique dans la
# base est exempee), bloquant. rc=2 = incident d'entree (git/JSON), pas
# une faute de la PR : warn_rc=(2,) le rend neutre au check-run, titre
# distinct, non silencieux (forme hr-substitution-guard, #17941).
# ---------------------------------------------------------------------------
TRANCHE16: list[Guard] = [
    Guard(
        name="control-chars-in-cells-guard",
        source=FAST_LANE_NATIVE,
        paths=[
            "**/*.ipynb",
            "scripts/ci/check_control_chars_in_cells.py",
            "scripts/tests/test_check_control_chars_in_cells.py",
            "scripts/ci/fast_lane.py",
            "scripts/ci/fast_lane_registry.py",
        ],
        argv=[
            "python", "scripts/ci/check_control_chars_in_cells.py",
            "--diff", "{base_ref}...HEAD",
        ],
        blocking=True,
        # `absorbed=True` (#19168) : mesure de l'issue sur la tete
        # `34e045d3` de #19098 -- le check-run sortait sous
        # `fast-lane (ombre): control-chars-in-cells-guard`, conclusion
        # neutre, hors `blocking_failed`. Verifie vert sur `main` avant
        # absorption (`--diff origin/main...HEAD` -> rc=0), donc l'absorption
        # ne rougit aucune PR par dette heritee.
        absorbed=True,
        needs_base=True,
        warn_rc=(2,),
    ),
]


# ---------------------------------------------------------------------------
# TRANCHE 17 (#19116) -- garde de parite jumeau FR/<lang> scopee au diff.
# Une PR notebook-only qui casse la parite d'un jumeau ``xxx_<lang>.ipynb``
# (re-execution native au lieu du re-rendu T4, #18844) n'etait vue par
# AUCUNE jambe : Scripts Tests (CPU) filtre sur ``scripts/**``,
# ``translation-parity.yml`` ne tourne que sur schedule/dispatch. Le défaut
# atterrissait sur ``main`` vert puis rougissait la PR de scripts suivante.
#
# Temoins fondateurs (rejoues en developpement du garde) :
#   - POSITIF : diff complet de #18844 (``origin/main...c4c53386af``) --
#     4 notebooks modifies, 1 paire touchee (medical_chatbot en), rouge
#     CODE_DRIFT cellule ``d0d7a23d`` (48 sorties FR vs 41 EN), exit 1 ;
#   - NEGATIF : tete de #19115 (``f43225aeef``, re-rendu T4 du meme
#     jumeau) -- meme paire touchee, 0 bloquant, exit 0.
#
# Forme : le garde calcule lui-meme son diff (``{base_ref}...HEAD``),
# evalue uniquement les paires dont UN membre change (re-executer seulement
# le FR casse aussi la parite), bloquant. rc=2 = incident d'entree
# (git/JSON), neutre au check-run (forme control-chars-in-cells-guard).
# ---------------------------------------------------------------------------
TRANCHE17: list[Guard] = [
    Guard(
        name="twin-parity-guard",
        source=FAST_LANE_NATIVE,
        paths=[
            "**/*.ipynb",
            "scripts/translation/check_translation_parity.py",
            "scripts/translation/check_twin_parity_changed.py",
            "scripts/translation/tests/test_check_twin_parity_changed.py",
            "scripts/ci/fast_lane.py",
            "scripts/ci/fast_lane_registry.py",
        ],
        argv=[
            "python", "scripts/translation/check_twin_parity_changed.py",
            "--diff", "{base_ref}...HEAD",
        ],
        blocking=True,
        # `absorbed=True` (#19118, reserve de revue) : le job always-on lance
        # `fast_lane.py --shadow`, et `effective_shadow = args.shadow and not
        # guard.absorbed`. Sans absorption, ce garde emettait
        # `fast-lane (ombre): twin-parity-guard` avec une conclusion neutre et
        # n'entrait pas dans `blocking_failed` : `blocking=True` etait une
        # declaration sans effet, et une PR de la forme #18844 (CODE_DRIFT
        # d0d7a23d) serait passee. Meme convention que les autres gardes natifs
        # absorbes (TRANCHE8/9/10/14) : un garde sans workflow d'origine n'a
        # aucun autre emetteur de son nom de check-run.
        absorbed=True,
        needs_base=True,
        warn_rc=(2,),
    ),
]


# ---------------------------------------------------------------------------
# TRANCHE 19 (#19374) -- garde CI contre les blobs CRLF ou mixtes sous
# attribut ``eol=lf`` (classe de #19287). Un blob CRLF ou mixte sous un
# attribut ``text eol=lf`` fait paraitre le fichier modifie apres chaque
# checkout, sur toutes les machines : git renormalise a la lecture mais
# ne reecrit jamais le blob. ``merge_ready`` et ``check_clean_cycle_exit``
# voient alors sale le clone principal de chaque lane. Le correctif
# ponctuel est ``git add --renormalize <fichier>`` (cf #19373) ; ce garde
# empeche la prochaine de la classe.
#
# Renomme TRANCHE18 -> TRANCHE19 au suivi d'integration : cette tranche
# (2026-10-08) avait pris le nom ``TRANCHE18`` deja porte plus bas dans le
# module par la tranche docs-index (#19260, 2026-10-06) -- Python execute
# le module de haut en bas, la seconde affectation ecrasait la premiere,
# et ``eol-blob-guard`` etait enregistree mais muette (ni dans l'agregat
# du moteur, ni dans ``absorbed_guards`` : ``vars()`` ne voit que la
# valeur finale). Regle registry : le POSTERIEUR cede l'index (cf
# renommages TRANCHE9 -> TRANCHE10 puis TRANCHE12 -> TRANCHE15). Le test
# qui ferme la classe :
# ``test_fast_lane.py::test_no_module_level_name_is_assigned_twice_in_the_registry``.
#
# Detection : ``git diff --name-only --diff-filter=AM origin/main...HEAD``
# puis ``git ls-files --eol -- <path>`` par chemin, awk-equivalent en
# Python. Un blob CRLF voulu (.bat, fixture) se declare par ``eol=crlf``
# ou ``-text`` dans ``.gitattributes``, jamais par exemption.
#
# `absorbed=True` (#19374, suivi d'integration) : ce garde n'a pas de
# workflow d'origine -- le job always-on lance `fast_lane.py --shadow`,
# et `effective_shadow = args.shadow and not guard.absorbed`. Sans
# absorption, le garde sortait sous `fast-lane (ombre): eol-blob-guard`
# avec une conclusion NEUTRE et n'entrait pas dans `blocking_failed` :
# `blocking=True` etait une declaration sans effet. C'est la classe de
# defaut que `test_aucun_garde_bloquant_n_est_inert_sans_declaration`
# ferme dans `test_fast_lane.py`. Verifie vert sur `main` avant
# absorption (`--diff origin/main...HEAD` -> rc=0) ; l'absorption ne
# rougit aucune PR par dette heritee.
# ---------------------------------------------------------------------------
TRANCHE19: list[Guard] = [
    Guard(
        name="eol-blob-guard",
        source=FAST_LANE_NATIVE,
        paths=[],
        argv=["python", "scripts/ci/check_eol_blobs.py"],
        blocking=True,
        absorbed=True,
        needs_base=True,
        warn_rc=(2,),
    ),
]


# ---------------------------------------------------------------------------
# TRANCHE 18 -- couverture de l'index `docs/` (organe #13748).
#
# Origine : reserve de revue Hermes sur #19260 -- « l'organe n'est cable nulle
# part ». Le README de `docs/` reecrit par cette PR remplace le compte ecrit
# (146) par l'invariant lui-meme, en citant `python scripts/ci/check_docs_index.py`
# et son `exit 1`. Or `grep -rln check_docs_index .github/workflows/
# scripts/ci/` rendait vide des deux cotes : l'invariant n'existait que quand un
# humain pensait a l'executer. Si une revision supprimait une ligne d'index,
# rien ne rougissait. Meme classe de defaut que TRANCHE17 (#19118).
#
# Forme moteur : garde ABSOLU, non-delta, et c'est delibere. Il mesure l'arbre
# de HEAD, pas une difference base/PR : « tout doc vivant est-il atteignable
# depuis l'index ? » n'a pas de sens en delta, et un `--expect-unreachable N`
# (controle in-band positif, qui rend rc=2 si le chemin de detection est mort)
# n'a pas sa place sur un arbre de PR -- il mesure une propriete de la
# DETECTION, pas de la PR. D'ou l'absence de `needs_base` et de `swap_paths` :
# aucun sous-arbre n'est bascule, lire l'arbre courant est exactement le geste
# voulu.
#
# `absorbed=True` : sans absorption, le job always-on lance `fast_lane.py
# --shadow`, donc `effective_shadow = args.shadow and not guard.absorbed` reste
# vrai, et le garde emet une conclusion NEUTRE sous `fast-lane (ombre): ` -- un
# `blocking=True` sans effet, soit exactement le defaut que la reserve
# signalait. Un garde sans workflow d'origine n'a aucun autre emetteur de son
# nom de check-run (meme convention que TRANCHE8/9/10/14/17).
#
# Chemin de retour : rc=1 sur doc inatteignable, 0 si tout est atteignable,
# 2 sur echec du controle -- pas de `warn_rc` ici, l'organe est net.
# ---------------------------------------------------------------------------
TRANCHE18: list[Guard] = [
    Guard(
        name="docs-index-guard",
        source=FAST_LANE_NATIVE,
        paths=[
            "docs/**",
            "scripts/ci/check_docs_index.py",
            "scripts/tests/test_check_docs_index.py",
            "scripts/ci/fast_lane.py",
            "scripts/ci/fast_lane_registry.py",
        ],
        argv=["python", "scripts/ci/check_docs_index.py"],
        blocking=True,
        absorbed=True,
    ),
    # Issue #17444 / Q35 : ratchet de migration "python nu sans setup-python".
    # Mesure firsthand c.199 : 14 jobs GitHub Actions matchent la classe
    # (`python` nu sans `actions/setup-python` sur runners self-hosted, y
    # compris configures `ubuntu-latest` mais routables). Mode `advisory
    # --baseline 14` : exit 0 sur main, exit 1 si le compte depasse 14
    # (regression). Le sweep #17470 a nettoie 9 jobs Linux ; l'organe ferme
    # la boucle (cf. c.199 PR #19497). `blocking=False` parce que l'etat
    # actuel (14) est une migration en cours, pas un defaut -- une PR qui
    # AUGMENTE le compte (>14) sort en `failure` (rc=1), une PR qui le
    # REDUIT reste en `neutral` (rc=0, mais le ratchet protege). Une fois
    # le compte a 0, basculer en `blocking=True` (PR dediee future). Meme
    # convention FAST_LANE_NATIVE + absorbed=True que hr-substitution-guard
    # (l'organe n'a pas de workflow d'origine, c'est la tranche pilote).
    Guard(
        name="detect-python-nu-jobs",
        source=FAST_LANE_NATIVE,
        paths=[
            ".github/workflows/**",
            "scripts/ci/detect_python_nu_jobs.py",
            "scripts/tests/test_detect_python_nu_jobs.py",
        ],
        argv=[
            "python", "scripts/ci/detect_python_nu_jobs.py",
            "--mode", "advisory", "--baseline", "14", "--json",
        ],
        blocking=False,
        warn_rc=(2,),
        absorbed=True,
    ),
]


# ---------------------------------------------------------------------------
# TRANCHE 20 -- fraicheur des cellules LIVE-READ (#20049).
#
# Garde NATIF, tranche propre pour la meme raison que TRANCHE11 : il n'absorbe
# aucun workflow d'origine (le stub `live-read-freshness.yml` est cree par
# cette PR, dispatch-only, aucun trigger `pull_request` a retirer) et il ferme
# une CLASSE de defaut. Le ranger dans TRANCHE2 (a cote de ses freres
# `check_output_collapse.py` / `check_source_collapse.py`) rendrait l'en-tete
# de TRANCHE2 faux.
#
# Defaut ferme : une cellule code peut LIRE un fichier du depot et en
# committer la sortie (compte de lignes du fichier, declarations, numeros de
# ligne). Rien ne la relie ensuite a ce fichier. Le jour ou une tranche le
# reecrit, la sortie committee devient un temoignage du PASSE -- et aucun
# organe ne le voit. Les ratchets d'absorption comparent une BASE a une TETE ;
# ceux de structure mesurent un carnet. Aucun ne compare la sortie COMMITTEE
# d'une cellule a l'etat COURANT du fichier qu'elle lit : c'est un troisieme
# axe, invisible par construction.
#
# Donnee de declaration : `scripts/notebook_tools/live_read_registry.json`.
# Le carnet declare ses cellules live-read et le fichier lu ; l'organe derive
# de la sortie elle-meme ses invariants (compte de lignes accole au fichier,
# citations ``L<n>: <texte>``) et les confronte a la source. Une re-execution
# fraiche du carnet les satisfait -- c'est le geste de reparation attendu
# (Stop & Repair), jamais une edition a la main de la sortie.
#
# Forme moteur : garde ABSOLU, non-delta (meme raison que TRANCHE18) -- il
# mesure l'arbre de HEAD, pas une difference base/PR. Le pre-controle
# `--self-test` epingle le discriminant en fixture (5 cas verts, 4 rouges, dont
# le reflow nom/compte de la reserve 2 de #20076) et gate le garde comme le
# ferait un step distinct du workflow d'origine.
#
# Controle positif MESURE a la pose : `feature/otca-real-grid` (#20019,
# ouverte) porte Pillars.lean a 348 lignes quand la cellule `50dcfe8c` de
# Lean-16b atteste « 246 lignes » et cite L88/L126 ; cette branche ne touche
# PAS Lean-16b, donc le rouge est authentique, pas fabrique. Sur `main` au
# meme instant, l'organe est vert (controle negatif). Un organe resterait vert
# sur le controle positif ne prouverait rien -- c'est la seule chose qui
# separe un invariant d'un blanc-seing.
#
# `absorbed=True` : sans absorption, le job always-on lance `fast_lane.py
# --shadow`, donc `effective_shadow = args.shadow and not guard.absorbed` reste
# vrai et le garde emet une conclusion NEUTRE sous `fast-lane (ombre): ` -- un
# `blocking=True` sans effet. Un garde sans workflow d'origine n'a aucun autre
# emetteur de son nom de check-run (meme convention que TRANCHE8/9/10/11/14/17/
# 18/19).
# ---------------------------------------------------------------------------
TRANCHE20: list[Guard] = [
    Guard(
        name="Live-read freshness (committed output vs current source)",
        source=FAST_LANE_NATIVE,
        paths=[
            "**.ipynb",
            "scripts/notebook_tools/check_live_read_freshness.py",
            "scripts/notebook_tools/live_read_registry.json",
            "scripts/notebook_tools/tests/test_live_read_freshness.py",
            "scripts/ci/fast_lane.py",
            "scripts/ci/fast_lane_registry.py",
            "scripts/tests/test_fast_lane.py",
            # Les SOURCES lues par les cellules live-read : derivees du
            # registre (#22001). Sans elles, le garde ne se selectionne que
            # sur une revision qui touche le CARNET -- la revision qui
            # reecrit la SOURCE passe sans controle, et la sortie committée
            # de la cellule devient un temoignage du passe (#21899). La
            # derivation est LOCALISEE : un registre illisible ne rend pas le
            # module inimportable, il elargit ce seul garde (#22041).
            *live_read_guard_paths(),
        ],
        pre_argv=[
            "python", "scripts/notebook_tools/check_live_read_freshness.py",
            "--self-test",
        ],
        argv=[
            "python", "scripts/notebook_tools/check_live_read_freshness.py",
        ],
        blocking=True,
        absorbed=True,
    ),
]

# TRANCHE 21 -- fuite du recit d'activite dans la prose des carnets (Epic
# #20250, phase 0).
#
# Le recit de coordination (corrigenda, identifiants de cycle `c.NNNN`, noms
# de machine ou de lane, verdicts de review, annonces de tranche) vit dans
# git et les PR : il n'a rien a faire dans le carnet servi a l'apprenant.
# Le critere n'est PAS la presence d'un mot -- une mention isolee de
# provenance reste admise -- mais la PART de prose markdown occupee par des
# passages a densite de marqueurs elevee, mesuree par carnet.
#
# Le mode `--diff` ne juge que les passages AJOUTES : le stock mesure
# (11 carnets au-dessus de 15 % de part, SC-09 a 48,1 %) reste visible en
# audit sans rougir aucune PR, et une PR qui ajoute un passage dense rougit.
#
# Aucun workflow d'origine -> source FAST_LANE_NATIVE, convention
# absorbed=True (cf TRANCHE19 et hr-substitution-guard) : sans absorption,
# `effective_shadow = args.shadow and not guard.absorbed` laisserait le
# garde sortir en conclusion NEUTRE et `blocking=True` serait une
# declaration sans effet.
#
# `warn_rc=(2,)` : rc=2 est l'incident de mesure (plage de diff illisible,
# blob de base absent d'un clone partiel), pas une faute de la PR. L'organe
# distingue une base ABSENTE (fichier ajoute : tous ses paragraphes sont
# legitimement neufs) d'une base ILLISIBLE (incident) -- les confondre
# fabriquait un refus fantome sur du contenu preexistant.
# ---------------------------------------------------------------------------
TRANCHE21: list[Guard] = [
    Guard(
        name="activity-leak",
        source=FAST_LANE_NATIVE,
        paths=[
            "**/*.ipynb",
            "scripts/notebook_tools/check_activity_leak.py",
            "scripts/tests/test_check_activity_leak.py",
        ],
        argv=["python", "scripts/notebook_tools/check_activity_leak.py",
              "--diff", "{base_ref}...HEAD", "--strict"],
        blocking=True,           # BLOQUANT sur les AJOUTS seuls
        needs_base=True,
        warn_rc=(2,),
        absorbed=True,
    ),
]


# ---------------------------------------------------------------------------
# TRANCHE 22 -- schema des cellules markdown des carnets (#20167, advisory).
#
# Garde NATIF : aucun workflow d'origine. Il ferme la classe « une cellule
# markdown porte execution_count / outputs », cles que le schema nbformat
# reserve aux cellules de code. Mesure du 2026-10-09 : 37 carnets et 384
# cellules fautives dans MyIA.AI.Notebooks. Le defaut bloque le MCP
# jupyter-papermill, qui valide le carnet entier avant d'ecrire et refuse
# toute edition, meme d'une cellule saine.
#
# Forme : iter par carnet modifie (`--check {changed_paths}`). Un carnet
# modifie qui porte encore la cle fait remonter le defaut sur la PR.
#
# Ratchet bloquant (#24090) : pour chaque carnet modifie, comparer le nombre
# de cellules markdown portant execution_count/outputs au blob de la base PR.
# Les residus preexistants ailleurs dans le corpus (ou dans le meme carnet)
# restent toleres tant que leur compte n'augmente pas.
#
# `absorbed=True` : sans absorption, le job always-on lancerait `fast_lane.py
# --shadow` et la conclusion serait neutre sous le prefixe d'ombre. Meme
# convention que TRANCHE13 (advisory natif).
# ---------------------------------------------------------------------------
TRANCHE22: list[Guard] = [
    Guard(
        name="Markdown-cell schema ratchet (base vs PR, #24090)",
        source=FAST_LANE_NATIVE,
        paths=[
            "MyIA.AI.Notebooks/**/*.ipynb",
            "scripts/notebook_tools/fix_markdown_cell_schema.py",
            "scripts/notebook_tools/check_markdown_cell_schema_ratchet.py",
            "scripts/notebook_tools/tests/test_fix_markdown_cell_schema.py",
            "scripts/notebook_tools/tests/test_check_markdown_cell_schema_ratchet.py",
            "scripts/ci/fast_lane.py",
            "scripts/ci/fast_lane_registry.py",
        ],
        iterate_paths=["MyIA.AI.Notebooks/**/*.ipynb"],
        argv=[
            "python", "scripts/notebook_tools/check_markdown_cell_schema_ratchet.py",
            "--base-ref", "{base_ref}", "{changed_paths}",
        ],
        blocking=True,
        iterates_paths=True,
        absorbed=True,
    ),
]


# ---------------------------------------------------------------------------
# TRANCHE 23 -- cles (notebook, cell_id) dupliquees dans les CSV translations
# (#21489).
#
# Garde NATIF : aucun workflow d'origine (nee dans la PR #21547, qui porte le
# detecteur et son correcteur). La resync T1 ne rafraichit que la PREMIERE
# occurrence d'une cle ; les suivantes conservent un pivot perime (et une
# traduction d'une autre version de la cellule). Le garde refuse toute PR qui
# ajoute une cle dupliquee -- les occurrences deja presentes sur la base
# restent couvertes par le correcteur, pas par ce filtre de diff.
#
# Forme : `check_duplicate_keys.py` rend 0 (propre) / 1 (cle dupliquee) / 2
# (instrument casse). Le correcteur est
# `scripts/translation/dedup_cells_csv.py --resolve <csv>` : il garde la
# derniere occurrence (pivot le plus recent) et retire les autres.
#
# `absorbed=True` : meme convention que TRANCHE22 et TRANCHE13 (le job
# always-on emet la conclusion reelle sous le nom canonique au lieu du
# prefixe d'ombre).
# ---------------------------------------------------------------------------
TRANCHE23: list[Guard] = [
    Guard(
        name="Translation duplicate keys (#21489)",
        source=FAST_LANE_NATIVE,
        paths=[
            "translations/**/*.csv",
            "scripts/translation/check_duplicate_keys.py",
            "scripts/translation/dedup_cells_csv.py",
        ],
        pre_argv=[
            "python", "scripts/translation/check_duplicate_keys.py",
            "--self-test",
        ],
        argv=[
            "python", "scripts/translation/check_duplicate_keys.py",
        ],
        blocking=True,
        absorbed=True,
    ),
]

# ---------------------------------------------------------------------------
# TRANCHE 24 -- verdict de mesure tire sur une reponse vide ou en erreur HTTP
# (#21750).
#
# Garde NATIF : aucun workflow d'origine. L'organe
# `scripts/notebook_tools/check_empty_verdict.py` detecte un bloc de sortie
# qui porte un VERDICT de mesure (`=> Coherence verifiee`, `=> Difference
# detectee`, ...) alors que la mesure qu'il resume est invalide : reponse vide
# ou statut HTTP non-2xx.
#
# Pourquoi ADVISORY et non bloquant : le verdict est **absolu**, pas un
# ratchet base/head -- le defaut est PRE-EXISTANT (il est deja sur `main`),
# donc une PR qui re-execute un carnet sans corriger la cause verrait un
# rouge HERITE de la base. Le correctif de source appartient a la lane qui
# porte le carnet (#21162 / #21750) ; ce garde publie le signal, il ne
# confisque pas le merge. C'est la meme separation que le ratchet
# `check_source_collapse` (TRANCHE11), lui aussi absolu et advisory.
#
# `needs_base=True` : l'argv recoit `{base_ref}` et l'organe ne rapporte
# que les carnets touches par la PR (`--diff-base`). Un diff illisible est
# FAIL-CLOSED cote organe (rc=2), donc pas de sweep integral silencieux.
#
# `diff_bounded=False` (defaut) : le verdict n'est pas un delta, il est
# absolu sur les carnets touches -- declare explicitement pour que le picker
# sache qu'un rouge peut heriter de la base.
# ---------------------------------------------------------------------------
TRANCHE24: list[Guard] = [
    Guard(
        name="Verdict on invalid measurement (empty or HTTP-error response)",
        source=FAST_LANE_NATIVE,
        paths=[
            "**.ipynb",
            "scripts/notebook_tools/check_empty_verdict.py",
            "scripts/tests/test_check_empty_verdict.py",
        ],
        pre_argv=[
            "python", "scripts/notebook_tools/check_empty_verdict.py",
            "--self-test",
        ],
        argv=[
            "python", "scripts/notebook_tools/check_empty_verdict.py",
            "--diff-base", "{base_ref}", ".",
        ],
        blocking=False,
        needs_base=True,
        absorbed=True,
    ),
]

# ---------------------------------------------------------------------------
# TRANCHE 25 (#21390) -- cliquet sur les ANCHES `native_decide` / `sorry` /
# `admit` ajoutees dans un diff `*.lean`.
#
# Garde NATIF : aucun workflow d'origine. L'organe
# `scripts/lean/check_added_axioms_cliquet.py` lit le DIFF base/head et
# signale les lignes ajoutees qui introduisent un de ces tokens -- dans une
# declaration nommee (`theorem`/`lemma`/`def`), dans un `example` ou en
# top-level (#21387 : les ancres en `example` rougissent AUSSI sans
# declaration ; elles etaient auparavant exemptees, ce qui laissait le
# cliquet muet sur une classe d'ancres reellement ajoutees).
#
# Codes de retour : 0 = propre, 1 = ancre ajoutee non declaree
# (BLOQUANT), 2 = la base ou la tete ne resout pas (incident d'entree).
# Le rc=2 n'est PAS lu comme un vert : `warn_rc` est vide, donc tout rc non
# nul produit une conclusion `failure` et `blocking_failed` (cf
# `conclusion_for` et la ligne `guard.blocking and rc != 0`). C'est
# fail-closed : une base absente fait rougir la PR plutot que de la laisser
# passer sans controle.
#
# ECHAPPEMENT DECLARATIF (#21390, reserve ai-01 du 2026-10-21) : l'organe
# lit le CORPS de la PR (env `LEAN_CLIQUET_PR_BODY`, canal in-memory comme
# `MD_CONTENT_LOSS_PR_BODY`) et y cherche les lignes
# `[LEAN-ANCHOR-DECLARED] <fichier>:<decl> -- <motif>`. Une ancre passe si
# **SA** declaration est nommee (ni joker par fichier ni global) ; le motif
# reste juge par le reviewer. Une ligne malformee est ignoree (fail-closed :
# l'ancre reste rouge). Sans cet echappement, une ancre legitime (squelette
# `sorry`, `native_decide` documente) ne pouvait etre rendue mergeable que
# par un admin.
#
# BASE : `{base_ref}` vaut `origin/${{ github.base_ref }}` (env
# `FAST_LANE_BASE` du job `Always-on guards`), c'est-a-dire `origin/main`
# pour une PR sur `main`. Le workflow fait `git fetch origin
# "${{ github.base_ref }}"` avant `fast_lane.py`, et le checkout est en
# `fetch-depth: 0` : la base est donc presente dans le checkout du job.
#
# `absorbed=True` : sans lui le garde emettrait sous le prefixe d'ombre avec
# une conclusion neutre, et son `blocking=True` ne bloquerait rien
# (incident #19168, cf TRANCHE15).
# ---------------------------------------------------------------------------
TRANCHE25: list[Guard] = [
    Guard(
        name="lean-added-axioms-cliquet",
        source=FAST_LANE_NATIVE,
        paths=[
            "**/*.lean",
            "scripts/lean/check_added_axioms_cliquet.py",
            "scripts/lean/tests/test_check_added_axioms_cliquet.py",
            "scripts/ci/fast_lane.py",
            "scripts/ci/fast_lane_registry.py",
        ],
        argv=[
            "python", "scripts/lean/check_added_axioms_cliquet.py",
            "--base", "{base_ref}", "--head", "HEAD",
        ],
        needs_base=True,
        blocking=True,
        absorbed=True,
    ),
]

# ---------------------------------------------------------------------------
# TRANCHE 26 (#22009) -- le golden set de traduction ne derive plus en silence.
#
# `scripts/translation/build_golden_set.py --check` compare le JSON commite
# (`translations/translation_golden_set.json`) a ce que l'arbre produit. Le
# mode existait depuis l'origine et **aucun workflow ne l'appelait** : mesure
# du 2026-10-22 sur un worktree detache de `origin/main`, `--check` rendait
# deja rc=1 (57 paires du JSON absentes de l'arbre, 79 de l'arbre absentes du
# JSON). Chaque merge qui ajoute ou retire une paire FR/EN laissait donc
# deriver le fichier, et la derive ne se voyait qu'au moment ou une PR le
# regenerait -- en l'absorbant dans un diff sans rapport (#22008, 22 paires).
#
# Garde NATIF : aucun workflow d'origine, c'est precisement le defaut.
#
# ARBITRAGE #22216, forme FINALE (review myia-ai-01 du 2026-10-26, demandes
# 1 + 2) : la garde est ADVISORY pure, et la REGENERATION du JSON vit dans
# le cron du catalogue (`catalog-cron.yml`, branche chore/catalog-refresh-
# pending) -- meme modele que COURSE_CATALOG.generated.* et `_quarto.yml`
# (#19901, regle catalog-pr-hygiene) : un fichier genere appartient au cron,
# une branche de contenu ne le regenere pas. Le `--check` integral en
# BLOQUANT rougissait toute PR qui edite l'un des ~966 fichiers apparies
# sans regenerer le JSON -- chaque preuve Lean d'un lake bilingue et chaque
# retouche de README pair aurait paye un rouge, une regeneration et un
# re-push, sans aucun gain de traduction (la regeneration prend acte de
# l'ecart, elle ne traduit pas), et des PRs paralleles regenerant le meme
# fichier genere seraient entrees en conflit.
#
# Une forme intermediaire « structure-seule bloquante » (`--check-structure`,
# deux jambes) a ete implantee sur cette branche (45d95416da0) puis RETIREE :
# meme limitee aux paires (kind, fr, en), elle exigeait la regeneration SUR
# BRANCHE du fichier genere a chaque paire ajoutee ou retiree -- exactement
# le geste que catalog-pr-hygiene interdit pour le catalogue, et la source
# des conflits entre PRs paralleles que la review ecarte. Aucun autre organe
# ne couvre la fraicheur de cet INDEX (lean-i18n-drift.yml = parite de
# CONTENU Lean au diff ; twin-parity-guard = parite de CONTENU des jumeaux
# au diff ; translation-parity.yml = schedule seul) -- mais la derive de
# structure reste SIGNALEE ici (advisory, `--check` integral) et RESORBEE
# par le cron (< 24 h) : rien ne redevient silencieux.
#
# Codes de retour : 0 = a jour, 1 = derive (empreintes, orphelins et
# structure compris).
#
# Cout mesure : **~1,0 s** sur l'arbre complet (483 paires, 3 familles), donc
# la voie rapide -- qui paie deja son checkout -- le porte sans surcout
# appreciable. C'est ce qui tranche la question laissee ouverte par l'issue
# (« registre si le cout le permet, sinon job dedie »).
#
# `paths` : ce sont les fichiers dont la presence ou le contenu deplace une
# paire ou derive une empreinte. Les trois extensions appariables sont la
# (un `Foo.ipynb` ajoute a cote d'un `Foo_en.ipynb` existant CREE une paire),
# plus le JSON lui-meme, le script et son registre.
#
# Pas de `needs_base` : le verdict compare l'arbre au JSON **commite**, pas
# HEAD a la base. `diff_bounded` reste False -- une derive peut entrer par
# n'importe quel merge et heriter d'un rouge, donc un rouge ne s'attribue
# pas d'office a la PR qui le porte (c'est l'issue #22009 elle-meme : la
# derive etait anterieure a la PR qui l'a constatee). Advisory + cron : le
# rouge herite ne bloque personne, le cron le resorbe.
# ---------------------------------------------------------------------------
TRANCHE26: list[Guard] = [
    Guard(
        name="translation-golden-set-drift (advisory, non-blocking)",
        source=FAST_LANE_NATIVE,
        paths=[
            "**/*.ipynb",
            "**/*.lean",
            "**/*.md",
            "translations/translation_golden_set.json",
            "scripts/translation/build_golden_set.py",
            "scripts/ci/fast_lane.py",
            "scripts/ci/fast_lane_registry.py",
        ],
        argv=["python", "scripts/translation/build_golden_set.py", "--check"],
        blocking=False,
        absorbed=True,
    ),
]

# ---------------------------------------------------------------------------
# TRANCHE 27 -- absorption des advisories label-posers de la tranche 1 #22209
# (volet 1a : les TROIS gardes dont la payload PR-time est un LABEL).
#
# Contexte : la file CI ne se vide plus (1 060 runs en file, 24 slots
# ephemereraires occupes, mesure au dispatch du 2026-10-23). Chacun de ces
# trois workflows paie un checkout `fetch-depth: 0` du depot (2,1 Go) pour
# ~1 s de scan reel : 1 023 runs sur 24 h mesures au cablage
# (consecutive-code-cells 339, mermaid-fill-color 384, markdown-table-guard
# 300, dont la jambe nocturne SURVIT -- seul le trigger `pull_request` est
# retire pour ce dernier).
#
# Précédent : TRANCHE6/TRANCHE7 (deaccent, repeated-prose) ont deja absorbe
# des label-posers advisory -- la payload demenage du label vers le CORPS du
# check-run (le JSON du detecteur), le workflow d'origine garde
# `workflow_dispatch` pour la re-mesure manuelle, et son trigger
# `pull_request` est retire. Le contrat d'identite
# (`check_absorbed_check_run_identity.py`) exige que chaque `guard.name`
# soit byte-identique au `job.name` du workflow source : les trois noms
# ci-dessous sont copies tels quels.
#
# Les labels eux-memes disparaissent des PRs (comme pour deaccent) : aucun
# consommateur aval ne les lit (verifie par grep au cablage -- uniquement
# des docstrings et l'allowlist par NOM DE FICHIER de
# check_self_hosted_runner_policy.py, qui reste valide car les fichiers
# restent). La mesure non-mesuree (#8819) reste distinguee DANS le JSON
# (champ unmeasured / error_count), la ou le workflow la distinguait par un
# second label.
#
# Les TROIS autres workflows de la tranche 1 #22209 (markdown-claims-output,
# organ-duplication, scan-md-hierarchy-drift) portent une payload
# COMMENTAIRE sticky + artefact sans precedent d'absorption : leur sort
# attend l'arbitrage A/B/C pose sur l'issue (c.6369056672) et ils ne sont
# PAS touches ici.
#
# Forme : iter par fichier change (`--json {changed_paths}`), MEME INVOCATION
# que le workflow d'origine (pas de --check/--fail-on-findings : le verdict
# advisory demerne vert, la payload est le JSON). `warn_rc=(2,)` sur mermaid
# et table : leurs detecteurs rendent rc=2 sur cible introuvable / rien a
# scanner -- l'agreger en echec rendrait la lane plus stricte que ce
# qu'elle absorbe (cf run_iter).
# ---------------------------------------------------------------------------
TRANCHE27: list[Guard] = [
    Guard(
        name="Consecutive code cells >= 2 advisory (label, non-blocking)",
        source="consecutive-code-cells-advisory.yml",
        paths=[
            "**/*.ipynb",
            ".github/workflows/consecutive-code-cells-advisory.yml",
        ],
        iterate_paths=["**/*.ipynb"],
        argv=[
            "python", "scripts/notebook_tools/detect_consecutive_code_cells.py",
            "--json", "{changed_paths}",
        ],
        blocking=False,
        iterates_paths=True,
        absorbed=True,
    ),
    Guard(
        name="Mermaid fill-without-color advisory (label, non-blocking)",
        source="mermaid-fill-color-advisory.yml",
        paths=[
            "**/*.md",
            "**/*.ipynb",
            "scripts/notebook_tools/detect_mermaid_fill_without_color.py",
            "scripts/notebook_tools/tests/test_detect_mermaid_fill_without_color.py",
            "scripts/notebook_tools/tests/fixtures/mermaid_fill_no_color.md",
            ".github/workflows/mermaid-fill-color-advisory.yml",
        ],
        iterate_paths=["**/*.md", "**/*.ipynb"],
        pre_argv=[
            "python", "scripts/notebook_tools/detect_mermaid_fill_without_color.py",
            "--self-test",
        ],
        argv=[
            "python", "scripts/notebook_tools/detect_mermaid_fill_without_color.py",
            "--json", "--root", ".", "{changed_paths}",
        ],
        blocking=False,
        iterates_paths=True,
        absorbed=True,
        warn_rc=(2,),
    ),
    Guard(
        name="Markdown table syntax advisory (label, non-blocking)",
        source="markdown-table-guard.yml",
        paths=[
            "**/*.ipynb",
            "**/*.md",
            "**/*README*",
            ".github/workflows/markdown-table-guard.yml",
            "scripts/notebook_tools/scan_md_table_syntax.py",
            "scripts/notebook_tools/md_table_sweep_comment.py",
        ],
        iterate_paths=["**/*.ipynb", "**/*.md", "**/*README*"],
        argv=[
            "python", "scripts/notebook_tools/scan_md_table_syntax.py",
            "--json", "{changed_paths}",
        ],
        blocking=False,
        iterates_paths=True,
        absorbed=True,
        warn_rc=(2,),
    ),
]


# ---------------------------------------------------------------------------
# TRANCHE 29 -- absorption des advisories a payload COMMENTAIRE (#22209 tranche
# 1b, voie A arbitree par ai-01 le 2026-10-23, c.6372829627).
#
# Les trois workflows de la tranche 1 qui n'ecrivent pas un LABEL mais un
# COMMENTAIRE (et, pour l'un d'eux, trois artefacts) :
#
#   markdown-claims-output-advisory.yml  -> 3 stickies + 3 artefacts
#   organ-duplication-advisory.yml       -> 1 sticky
#   scan-md-hierarchy-drift.yml          -> 1 commentaire
#
# La voie rapide n'emettait que des check-runs ; ces trois-la exigent en plus
# d'ecrire sur la PR. D'ou l'emetteur d'effets de bord de `fast_lane.py`
# (`publish_advisory_section`, `write_artifact`) et un job DISTINCT
# `Always-on commenters` dans `always-on-guards.yml`, qui porte seul le droit
# d'ecriture pour ces gardes -- un defaut dans l'un des organes du job
# principal ne peut pas ecrire sur une PR.
#
# Contrats (identiques au volet 1a) :
#   - `name` byte-identique au `job.name` du workflow source, verifie par
#     `check_absorbed_check_run_identity.py` ;
#   - blocs `paths:` du workflow source reproduits dans `Guard.paths`, avec un
#     test qui les compare au YAML ;
#   - workflow source reduit a `workflow_dispatch`, fichier conserve (sa
#     re-mesure manuelle et la source du nom canonique).
#
# Depuis #24514 (famille #15511), les commentaires passent par l'organe
# partage `advisory_sticky.py` (meme branchement que #24441) : UNE section par
# en-tete dans le commentaire consultatif unique, retiree quand le signal
# redevient vert, et RIEN d'ecrit quand le succes n'a rien a signaler -- les
# marqueurs marocchino d'origine etaient la premiere source de phrases de
# succes (101 sur les 60 PRs ouvertes a la mesure). Les stickies marocchino
# deja poses sont perimes en place (renvoi `forwarded`, reconnu par le parseur
# du dossier de prevalidation au meme titre que le marqueur d'origine) -- un
# commentaire n'est jamais supprime (#15372).
#
# `scan-md-hierarchy-drift.yml` postait un commentaire NEUF a chaque push sans
# marqueur. Reproduire cet accident (une PR de carnet recevait un commentaire
# par push) n'apporterait rien : le garde ecrit desormais la section
# `md-hierarchy-drift-advisory` dans le commentaire unique, ce qui applique la
# meme regle « mis a jour, pas double » aux quatre surfaces. L'en-tete reste
# declare dans `_BOT_STICKY_ADVISORY_HEADERS`
# (`check_adjoint_prevalidation.py`) pour que le dossier de prevalidation
# continue de lire ces reecritures comme des commentaires de bot consultatifs.
# ---------------------------------------------------------------------------


@dataclass
class Commenter:
    """Un effet de bord PR d'un garde absorbe.

    header      En-tete de la section dans le commentaire consultatif unique
                (organe `advisory_sticky`, #24514). Il DOIT rester un nom
                d'organe valide (`[A-Za-z0-9._-]+`) : les six en-tetes
                historiques marocchino le sont deja, et le dossier de
                prevalidation les lit dans `_BOT_STICKY_ADVISORY_HEADERS`.
    argv        Detecteur. Sa sortie standard est le rapport : elle part dans
                l'artefact quand `artifact_name` est renseigne, et dans le
                corps du commentaire quand `body` la consomme.
    body        (rc, payload, ctx) -> corps de la section. Rend une chaine
                vide quand le verdict est VERT : la section est alors RETIREE
                (et rien n'est ecrit sur une PR qui n'en portait pas) -- le
                succes ne parle pas (#24514).
    artifact_name / artifact_file
                Nom d'artefact et nom de fichier, copies tels quels du
                workflow source (`actions/upload-artifact` garde son nom
                public). Vide = pas d'artefact.
    paths       Globs des fichiers passes au detecteur via `{changed_paths}`,
                en UNE invocation (les trois detecteurs de prose rendent un
                document JSON unique pour N carnets ; un appel par fichier
                casserait le JSON). Vide = le detecteur ne recoit aucun
                chemin (`{changed_paths}` n'est pas substitue).
    max_paths   Borne du nombre de chemins passes (0 = pas de borne). Les
                detecteurs de prose bornent a 50 dans leur workflow d'origine
                et DISENT la couverture partielle -- on reproduit les deux.
    needs_pr_body
                Le detecteur lit le corps de la PR (`--body-file`) : la valeur
                vient de `FAST_LANE_PR_BODY` et est ecrite dans un temporaire.
                Un corps absent fait ABSTENIR le commentaire plutot que de
                juger sur un corps vide.
    fatal_rc    rc qui sont une PANNE du detecteur et non un constat. Le
                workflow d'origine rougit sur ces codes (scan_md_hierarchy :
                rc=1 = baseline illisible ou scan vide) ; l'emetteur les
                propage au job, sans quoi un detecteur casse rendrait un
                commentaire vert. Les rc de constat (rc=1 des detecteurs de
                prose, rc=2 du drift) ne sont PAS fatals.
    """

    header: str
    argv: list[str]
    body: "Callable[[int, str, dict], str]"
    artifact_name: str = ""
    artifact_file: str = ""
    paths: list[str] = field(default_factory=list)
    max_paths: int = 0
    needs_pr_body: bool = False
    fatal_rc: tuple[int, ...] = ()


# --- Corps des commentaires -------------------------------------------------
#
# Les phrases sont copiees MOT POUR MOT des workflows sources : ce sont les
# textes que des reviewers et des bots lisent depuis des mois, et une
# reformulation silencieuse changerait le signal d'une PR a l'autre pour la
# meme mesure. Seul l'emballage change (le heredoc shell disparait).
#
# #24514 (famille #15511) : le succes ne parle plus. Il n'y a plus de phrase
# OK -- un corps vide rendu par un builder fait RETIRER la section advisory
# (ou n'ecrit rien sur une PR saine) ; le vert vit dans le check-run nomme.
# Les phrases qui restent portent toutes un SIGNAL : abstention, panne
# d'usage, constat, exemption ou vert PARTIEL (carnets non lus).

_CLAIMS_ABSTAIN = (
    "⚠️ Detector abstained (merge-base introuvable, shallow fetch or "
    "unanchored branch)."
)
_CLAIMS_WARN = (
    "⚠️ Prose/output review needed in the notebooks this PR changed: a "
    "numeric value is not anchored, an explicit relation is contradicted, "
    "or its evidence is missing. These cases remain distinct in the JSON "
    "report; the signal is advisory, NOT a merge gate."
)
_CLAIMS_TRAILER = (
    "Scope = notebooks CHANGED in this PR, not the whole corpus. Explicit "
    "`claim-check` relations resolve only against named `CLAIM_METRICS` from "
    "the local output window and are classified `SUPPORTED`, "
    "`CONTRADICTED`, or `UNPROVEN`.\n"
    "The `markdown-claims-output-report` run artifact contains the "
    "structured JSON report. See `python "
    "scripts/check_markdown_claims_output.py --help` for re-running "
    "locally.\n"
    "Detector rationale: c.290 / c.331 / PR #11435 numeric pathology, "
    "extended with low-noise relational evidence."
)

_STALE_ABSTAIN = (
    "⚠️ Stale-claim detector abstained (merge-base introuvable, shallow "
    "fetch or unanchored branch)."
)
_STALE_WARN = (
    "⚠️ Stale-claim review needed: a markdown cell claims a measurement "
    "value that appears in NO committed output of the notebook. Advisory, "
    "NOT a merge gate — triage against the JSON artifact."
)
_STALE_TRAILER = (
    "Scope = notebooks CHANGED in this PR, not the whole corpus. The "
    "`stale-claim-report` run artifact holds the structured JSON.\n"
    "Rationale: the sibling detector above only compares a claim to the "
    "outputs of the cells that PRECEDE it; a claim written in a cell that "
    "precedes its code (App-05-Timetabling-Python c.2/c.4) is invisible to it, and a "
    "value imported from a twin notebook is never produced locally. See "
    "`python scripts/check_stale_claims.py --help`."
)

_MISLABEL_ABSTAIN = (
    "⚠️ Factual-mislabel detector abstained (merge-base introuvable, "
    "shallow fetch or unanchored branch)."
)
_MISLABEL_WARN = (
    "⚠️ Factual-mislabel review needed: a markdown cell states an entity "
    "count or tuple formula that CONTRADICTS the committed stream of the "
    "code cell it describes (typically copied from a twin notebook with "
    "different data). Advisory, NOT a merge gate — triage against the JSON "
    "artifact."
)
_MISLABEL_TRAILER = (
    "Scope = notebooks CHANGED in this PR, not the whole corpus. The "
    "`factual-mislabel-report` run artifact holds the structured JSON.\n"
    "Rationale: pure ABSENCE of a claimed value is the sibling stale-claim "
    "detector's job; this one only reports CONTRADICTIONS between an "
    "adjacent code cell's stream and the markdown that describes it. See "
    "`python scripts/check_factual_mislabel.py --help`."
)

_LISTING_ABSTAIN = (
    "⚠️ Listing-coherence detector abstained (merge-base introuvable, "
    "shallow fetch or unanchored branch)."
)
_LISTING_WARN = (
    "⚠️ Listing-coherence review needed: a markdown table announces a total "
    "but lists only a CONTIGUOUS PREFIX of the identifiers a nearby code "
    "cell's stream prints — the signature of a table left behind when the "
    "series grew. Advisory, NOT a merge gate — triage against the JSON "
    "artifact."
)
_LISTING_FATAL = (
    "⚠️ Listing-coherence n'a PAS conclu : le detecteur a rendu un code "
    "d'erreur d'usage (entree illisible ou chemin absent), pas un constat sur "
    "cette PR. Ne lire ni comme un vert ni comme une troncature — voir le log "
    "du job."
)
_LISTING_UNREAD = (
    "{n} carnet(s) n'ont pas pu etre lus (JSON corrompu ou encodage non "
    "UTF-8) : les findings ne portent que sur les carnets lus."
)
_LISTING_OK_UNREAD = (
    "⚠️ Listing-coherence PARTIEL : aucun tableau tronque sur les carnets "
    "lus, mais {n} carnet(s) n'ont pas pu etre lus (JSON corrompu ou encodage "
    "non UTF-8) — le vert n'est pas rendu."
)
_LISTING_TRAILER = (
    "Scope = notebooks CHANGED in this PR, not the whole corpus. The "
    "`listing-coherence-report` run artifact holds the structured JSON.\n"
    "Rationale: this compares identifier SETS, not counts — a count "
    "comparison cannot see a table truncated from `08` while the stream "
    "lists up to `15`. The contiguous-prefix discriminant is what keeps an "
    "arbitrary subset (« the 3 longest ») out of the report. See "
    "`python scripts/check_listing_coherence.py --help`."
)

# Echec d'usage (rc=2) des trois detecteurs de prose freres : ni un constat,
# ni un quitus. Voir `_exit_state` (#23394, reserve 3).
_CLAIMS_FATAL = (
    "⚠️ Markdown-claims n'a PAS conclu : le detecteur a rendu un code "
    "d'erreur d'usage, pas un constat sur cette PR. Voir le log du job."
)
_STALE_FATAL = (
    "⚠️ Stale-claim n'a PAS conclu : le detecteur a rendu un code d'erreur "
    "d'usage, pas un constat sur cette PR. Voir le log du job."
)
_MISLABEL_FATAL = (
    "⚠️ Factual-mislabel n'a PAS conclu : le detecteur a rendu un code "
    "d'erreur d'usage, pas un constat sur cette PR. Voir le log du job."
)

_ORGAN_EXEMPTED = (
    "Organ duplication DETECTED but EXEMPTED: the PR body declares a "
    "pedagogical copy. The organ-first rule (5 questions) is satisfied by "
    "construction. If this copy grows (several consumer notebooks), ask the "
    "source series for an extraction instead."
)
_ORGAN_ABSTAIN = (
    "Organ-duplication detector ABSTAINS: merge-base unresolved or "
    "structural error -- no verdict. See workflow log."
)
_ORGAN_WARN = (
    "WARNING: added symbol(s) collide with another series organ API "
    "(organ-first rule, .claude/rules/organ-first-implementation.md). "
    "Answer the 5 questions in the PR body, or declare the pedagogical copy "
    "(« copie pedagogique declaree, motif : ... ») which whitens it. See "
    "the workflow log for the full collision list (demanding series -> "
    "bypassed organ -> symbol). Advisory, NOT a merge gate."
)
_ORGAN_TRAILER = (
    "Detector: `python scripts/audit/detect_organ_duplication.py --base "
    "<merge-base> --body-file <pr body>`\n"
    "Rationale: `#16776` / `#13564` (rule merged in `#16778`)."
)


def _with_note(sentence: str, ctx: dict) -> str:
    """Phrase d'etat + note de couverture partielle quand elle existe.

    Le workflow d'origine ecrit cette note sur sa propre ligne, vide quand la
    PR tient sous la borne (`steps.run.outputs.trunc_note`) : la ligne vide
    disparait a l'affichage markdown, donc la coller en fin de phrase rend le
    meme commentaire.
    """
    note = (ctx.get("trunc_note") or "").strip()
    return f"{sentence} {note}".strip() if note else sentence


def _exit_state(rc: int, ctx: dict, fatal_rc: tuple[int, ...] = (2,)) -> str:
    # L'abstention des trois detecteurs de prose porte sur le MERGE-BASE, pas
    # sur `base_sha` : c'est lui qui manque sur une branche non ancree, et
    # c'est lui que les workflows sources testent avant de lancer le
    # detecteur (#11754 : « rien regarde » et « rien trouve » doivent rester
    # distinguables).
    if not ctx.get("merge_base"):
        return "abstain"
    # `rc=2` est l'erreur d'USAGE des quatre detecteurs de cette famille
    # (entree illisible, chemin absent) : la rendre « warn » postait une
    # accusation de troncature sur un lot que l'organe n'avait pas pu lire,
    # et un `rc=2` suffisait a la provoquer (#23394, reserve 3 -- defaut
    # herite des trois freres, corrige ici sur les quatre).
    if rc in fatal_rc:
        return "fatal"
    return "ok" if rc == 0 else "warn"


def _body_claims_output(rc: int, payload: str, ctx: dict) -> str:
    state = _exit_state(rc, ctx)
    if state == "ok":
        # #24514 : le succes ne parle pas -- le vert vit dans le check-run.
        # Vert TRONQUE : ce n'est pas un vert integral (borne 50 carnets),
        # la note de couverture se conserve seule, sinon un lot > borne
        # passe pour un vert complet (WARN adjoint 2026-11-10 sur #25286).
        return _with_note("", ctx)
    sentence = {"abstain": _CLAIMS_ABSTAIN,
                "fatal": _CLAIMS_FATAL}.get(state, _CLAIMS_WARN)
    return f"{_with_note(sentence, ctx)}\n\n{_CLAIMS_TRAILER}"


def _body_stale_claim(rc: int, payload: str, ctx: dict) -> str:
    state = _exit_state(rc, ctx)
    if state == "ok":
        # Vert tronque : meme regle que claims (note seule, cf. #24514).
        return _with_note("", ctx)
    sentence = {"abstain": _STALE_ABSTAIN,
                "fatal": _STALE_FATAL}.get(state, _STALE_WARN)
    return f"{_with_note(sentence, ctx)}\n\n{_STALE_TRAILER}"


def _body_factual_mislabel(rc: int, payload: str, ctx: dict) -> str:
    state = _exit_state(rc, ctx)
    if state == "ok":
        # Vert tronque : meme regle que claims (note seule, cf. #24514).
        return _with_note("", ctx)
    sentence = {"abstain": _MISLABEL_ABSTAIN,
                "fatal": _MISLABEL_FATAL}.get(state, _MISLABEL_WARN)
    return f"{_with_note(sentence, ctx)}\n\n{_MISLABEL_TRAILER}"


def _payload_count(payload: str, key: str) -> int:
    """Compte entier d'un rapport JSON, 0 si le rapport est illisible.

    Un rapport qu'on ne sait pas lire ne doit pas se lire comme un zero :
    l'appelant ne s'en sert que pour AJOUTER une phrase d'incompletude.
    """
    try:
        data = json.loads(payload)
    except (ValueError, TypeError):
        return 0
    valeur = data.get(key) if isinstance(data, dict) else None
    return valeur if isinstance(valeur, int) else 0


def _body_listing_coherence(rc: int, payload: str, ctx: dict) -> str:
    state = _exit_state(rc, ctx)
    non_lus = _payload_count(payload, "non_lus")
    if state == "ok" and not non_lus:
        # #24514 : le succes ne parle pas -- SAUF le vert PARTIEL, qui n'est
        # pas un vert (carnets jamais lus, #23394 reserve 1) et parle. Le
        # vert TRONQUE garde, lui, la note de couverture seule (borne 50).
        return _with_note("", ctx)
    sentence = {"ok": _LISTING_OK_UNREAD.format(n=non_lus),
                "abstain": _LISTING_ABSTAIN,
                "fatal": _LISTING_FATAL}.get(state, _LISTING_WARN)
    # `non_lus` porte les carnets que le detecteur n'a pas pu ouvrir : sans
    # cette phrase, un carnet illisible sortait en vert « aucun tableau
    # tronque » alors qu'il n'avait jamais ete lu (#23394, reserve 1).
    if non_lus and state not in ("ok", "abstain"):
        sentence = f"{sentence} {_LISTING_UNREAD.format(n=non_lus)}"
    return f"{_with_note(sentence, ctx)}\n\n{_LISTING_TRAILER}"


def _organ_status(payload: str) -> str:
    """Ordre du workflow source : BLOCKED, puis EXEMPTED, puis CLEAN."""
    for line in payload.splitlines():
        head = line.strip()
        if head.startswith("BLOCKED"):
            return "collision"
        if head.startswith("EXEMPTED"):
            return "exempted"
        if head.startswith("CLEAN"):
            return "clean"
    return "abstain"


def _body_organ_duplication(rc: int, payload: str, ctx: dict) -> str:
    state = _organ_status(payload)
    if state == "clean":
        # #24514 : le succes ne parle pas.
        return ""
    sentence = {
        "exempted": _ORGAN_EXEMPTED,
        "abstain": _ORGAN_ABSTAIN,
    }.get(state, _ORGAN_WARN)
    return f"{sentence}\n\n{_ORGAN_TRAILER}"


def _body_md_hierarchy(rc: int, payload: str, ctx: dict) -> str:
    """Commentaire du drift markdown, assemble comme dans le workflow source.

    Le workflow ne commente QUE sur rc=2 (derive) : rc=1 est une panne du
    scanner, pas un constat sur la PR, et rc=0 n'a rien a dire. La reference
    « avant » est la base de fusion re-scannee quand elle est connue ; sans
    elle le texte est ATTENUE (mode « derive du corpus »), exactement comme
    dans la source -- c'est la difference entre « cette PR a ajoute un
    defaut » et « le corpus en porte ».
    """
    if rc != 2:
        return ""
    base_short = (ctx.get("base_sha") or "")[:9]
    head_short = (ctx.get("head_sha") or "")[:9]
    lines = [f"## MD hierarchy drift -- {head_short}", ""]
    if base_short:
        lines += [
            "Cette PR augmente le compte de defauts de rendu markdown",
            f"par rapport a la base de fusion {base_short} re-scannee.",
            "Nouveaux defauts imputables au diff :",
        ]
    else:
        lines += [
            "Drift vs la baseline stockee (mode dispatch, sans base de",
            "fusion) -- derive du corpus, pas d'imputation stricte a ce",
            "diff. Details :",
        ]
    lines += ["", "```", payload.strip(), "```", ""]
    if base_short:
        lines.append(
            "Corriger (ex. `- # Indice : ...` -> `- **Indice :** ...`). "
            "See #11831.")
    else:
        lines.append(
            "Si la regle scanner change dans CETTE PR, re-seeder la baseline")
        lines.append("dans le meme commit : `--update-baseline`. See #11831.")
    return "\n".join(lines)


def _body_outputs_required(rc: int, payload: str, ctx: dict) -> str:
    """Recapitulatif du garde `outputs-required` (#25510, tranche T-A).

    Le corps est celui du workflow source, mot pour mot : c'est la section
    que les reviewers lisent depuis le 2026-09-11 (`## Notebook
    outputs-required (H.4 schema): ...`), et le dossier de prevalidation en
    reconnait le prefixe (`_BOT_ONLY_PREFIX_MARKERS`). Le workflow source
    ecrivait cette section dans le resume de job PUIS la collait (ou la
    retirait) ; ici elle n'est plus ecrite que dans le commentaire.

    Le SUCCES RETIRE la section (#15511 : le succes ne parle plus) -- c'est
    exactement ce que faisait le workflow (`--clear` sur un run vert).
    """
    data: dict = {}
    if payload.strip():
        try:
            data = json.loads(payload)
        except (json.JSONDecodeError, ValueError):
            data = {}
    if not isinstance(data, dict):
        data = {}
    total = data.get("occurrences") or 0
    notebooks = data.get("notebooks") or []
    errors = data.get("errors") or []
    if total > 0:
        lines = [
            f"## Notebook outputs-required (H.4 schema): **FAIL** ({total} "
            f"defective cell(s) in {len(notebooks)} notebook(s))",
            "",
        ]
        for entry in notebooks:
            lines.append(f"### {entry.get('notebook', '')}")
            lines.append("")
            for defect in entry.get("defects") or []:
                lines.append(
                    f"- cell#{defect.get('cell_index')} "
                    f"id={defect.get('cell_id')}: {defect.get('reason', '')}"
                )
            lines.append("")
        lines += [
            "### How to fix",
            "",
            "A code cell without an `outputs` key violates the nbformat 5.10.4 "
            "strict schema:",
            "",
            "```python",
            "# Option 1: re-execute the notebook so Papermill fills outputs",
            "python scripts/notebook_tools/notebook_tools.py execute <path>",
            "",
            "# Option 2: add an empty outputs list explicitly (stub cells)",
            "# Find cells missing the key in the .ipynb JSON and add:",
            '#   "outputs": [],',
            '# immediately after the "source" entry.',
            "```",
            "",
            "See Hermes Concern on PR #15631 (2026-09-11T19:06:00Z) for the "
            "founding incident.",
            "",
        ]
        return "\n".join(lines)
    if errors:
        lines = [
            f"## Notebook outputs-required (H.4 schema): **ERROR** "
            f"({len(errors)} unreadable notebook(s))",
            "",
        ]
        for entry in errors:
            lines.append(
                f"- {entry.get('notebook', '')}: {entry.get('error', '')}"
            )
        lines.append("")
        return "\n".join(lines)
    # PASS : la section est RETIREE ; le verdict vit dans le check-run du
    # garde bloquant (TRANCHE10), qui porte le detail.
    return ""


_COMMENTS_OUT_GLOB = "**/*.ipynb"

# ---------------------------------------------------------------------------
# TRANCHE 33 (#22209, tranche 1b) -- emetteur d'effets de bord de la voie
# rapide (trois stickies + trois artefacts).
#
# Renumerote TRANCHE30 -> TRANCHE33 au merge de `main` du 2026-10-31 : `main`
# porte deja une TRANCHE30 (modele de chat obsolete, #22783) et une TRANCHE32
# (collision d'index jumeau, #23627). Deux blocs ne peuvent pas porter le meme
# nom -- precedent : TRANCHE9 -> TRANCHE10, TRANCHE29 -> TRANCHE30. Sans
# renumerotation, Python ecrase la premiere affectation par la seconde : les
# trois gardes de cette tranche ne s'executent plus, silencieusement
# (incident #19374 ; garde `test_no_module_level_name_is_assigned_twice_in_the_registry`).
TRANCHE33: list[Guard] = [
    # Un seul job dans le workflow source -> un seul nom de check-run, trois
    # stickies et trois artefacts a l'interieur. Les trois detecteurs
    # partagent le meme trigger et le meme join markdown/output (#18354) :
    # c'est deja un job unique cote GitHub, on ne fait que lui rendre son
    # cout d'un checkout au lieu de trois.
    Guard(
        name="Markdown claims anchored to previous output (#11435 advisory)",
        source="markdown-claims-output-advisory.yml",
        paths=[
            "MyIA.AI.Notebooks/**/*.ipynb",
            "scripts/check_markdown_claims_output.py",
            "scripts/tests/test_check_markdown_claims_output.py",
            "scripts/check_stale_claims.py",
            "scripts/tests/test_check_stale_claims.py",
            "scripts/check_factual_mislabel.py",
            "scripts/tests/test_check_factual_mislabel.py",
            "scripts/check_listing_coherence.py",
            "scripts/tests/test_check_listing_coherence.py",
            ".github/workflows/markdown-claims-output-advisory.yml",
        ],
        # Le verdict de ces gardes est leur commentaire : `argv` reste vide et
        # le moteur execute `commenters` a sa place (cf fast_lane.main).
        argv=[],
        blocking=False,
        absorbed=True,
        commenters=(
            Commenter(
                header="markdown-claims-output-advisory",
                argv=[
                    "python", "scripts/check_markdown_claims_output.py",
                    "--json", "{changed_paths}",
                ],
                body=_body_claims_output,
                artifact_name="markdown-claims-output-report",
                artifact_file="claims-output.json",
                paths=["MyIA.AI.Notebooks/**/*.ipynb"],
                max_paths=50,
            ),
            Commenter(
                header="stale-claim-advisory",
                argv=[
                    "python", "scripts/check_stale_claims.py",
                    "--json", "{changed_paths}",
                ],
                body=_body_stale_claim,
                artifact_name="stale-claim-report",
                artifact_file="stale-claim.json",
                paths=["MyIA.AI.Notebooks/**/*.ipynb"],
                max_paths=50,
            ),
            Commenter(
                header="factual-mislabel-advisory",
                argv=[
                    "python", "scripts/check_factual_mislabel.py",
                    "--json", "{changed_paths}",
                ],
                body=_body_factual_mislabel,
                artifact_name="factual-mislabel-report",
                artifact_file="factual-mislabel.json",
                paths=["MyIA.AI.Notebooks/**/*.ipynb"],
                max_paths=50,
            ),
            Commenter(
                header="listing-coherence-advisory",
                argv=[
                    "python", "scripts/check_listing_coherence.py",
                    "--json", "{changed_paths}",
                ],
                body=_body_listing_coherence,
                artifact_name="listing-coherence-report",
                artifact_file="listing-coherence.json",
                paths=["MyIA.AI.Notebooks/**/*.ipynb"],
                max_paths=50,
            ),
        ),
    ),
    Guard(
        name="Organ-duplication advisory (non-blocking)",
        source="organ-duplication-advisory.yml",
        paths=[
            "**/*.py",
            "**/*.ipynb",
            "**/*.lean",
            "scripts/audit/detect_organ_duplication.py",
            "scripts/audit/organ_api_index.yaml",
            ".github/workflows/organ-duplication-advisory.yml",
        ],
        # Le verdict de ces gardes est leur commentaire : `argv` reste vide et
        # le moteur execute `commenters` a sa place (cf fast_lane.main).
        argv=[],
        blocking=False,
        absorbed=True,
        commenters=(
            Commenter(
                header="organ-duplication-advisory",
                argv=[
                    "python", "scripts/audit/detect_organ_duplication.py",
                    "--base", "{merge_base}",
                    "--head", "HEAD",
                    "--body-file", "{pr_body_file}",
                ],
                body=_body_organ_duplication,
                needs_pr_body=True,
            ),
        ),
    ),
    Guard(
        name="scan_md_hierarchy drift (advisory)",
        source="scan-md-hierarchy-drift.yml",
        paths=[
            "MyIA.AI.Notebooks/**/*.ipynb",
            "scripts/notebook_tools/scan_md_hierarchy.py",
            "scripts/notebook_tools/md_hierarchy_baseline.json",
        ],
        # Le verdict de ces gardes est leur commentaire : `argv` reste vide et
        # le moteur execute `commenters` a sa place (cf fast_lane.main).
        argv=[],
        blocking=False,
        absorbed=True,
        commenters=(
            Commenter(
                header="md-hierarchy-drift-advisory",
                argv=[
                    "python", "scripts/notebook_tools/scan_md_hierarchy.py",
                    "MyIA.AI.Notebooks/",
                    "--baseline", "--diff",
                    "--name-status", "{name_status_file}",
                    "--reference-base", "{base_sha}",
                ],
                body=_body_md_hierarchy,
                fatal_rc=(1,),
            ),
        ),
    ),
]

# ---------------------------------------------------------------------------
# TRANCHE 28 -- epingle DWELL regle <-> doc de detail (#22279).
#
# Defaut ferme : #21808 (f2833def99) a deporte le recit DWELL (conditions
# conjonctives, historique #15859/#16149) de la regle vers
# ``docs/reference/git-workflow-detail.md`` §4 -- le contenu etait preserve,
# mais ``test_dwell_rule_matches_organ.py`` lisait encore l'ancien
# emplacement : 2 failed / 8 passed sur ``main`` e81111a1d7. Personne ne l'a
# vu au merge parce qu'AUCUN workflow n'appelait ce test (mesure de l'issue :
# ``git grep test_dwell_rule_matches_organ -- .github scripts/ci`` rend
# vide). Deux defauts, un seul remede : reancrer le test sur le doc de
# detail, puis le cable pour que le prochain deport rougisse au merge.
#
# Forme : garde ABSOLU, non-delta (le test lit l'arbre de HEAD -- la regle,
# le doc de detail et l'organe -- pas une difference base/PR ; meme raison
# que TRANCHE18 docs-index). L'argv est un pytest : le job umbrella
# ``always-on-guards.yml`` installe desormais ``pytest`` avec les
# dependances detecteurs. Verifie vert sur ``main`` avant cablage (10
# passed) et temoin rouge mesure : retirer ``#15859`` du §4 fait echouer
# ``test_15859_kept_as_corrected_history``.
#
# `absorbed=True` : sans absorption, le job always-on lance
# ``fast_lane.py --shadow`` et ``effective_shadow = args.shadow and not
# guard.absorbed`` laisserait le garde en conclusion NEUTRE sous le prefixe
# d'ombre -- un ``blocking=True`` sans effet (convention TRANCHE8/9/10/17).
# ---------------------------------------------------------------------------
TRANCHE28: list[Guard] = [
    Guard(
        name="dwell-narrative-pin",
        source=FAST_LANE_NATIVE,
        paths=[
            ".claude/rules/git-workflow.md",
            "docs/reference/git-workflow-detail.md",
            "scripts/tests/test_dwell_rule_matches_organ.py",
            "scripts/ci/fast_lane.py",
            "scripts/ci/fast_lane_registry.py",
        ],
        argv=[
            "python", "-m", "pytest", "-q",
            "scripts/tests/test_dwell_rule_matches_organ.py",
        ],
        blocking=True,
        absorbed=True,
    ),
]


# ---------------------------------------------------------------------------
# TRANCHE 31 (#23073) -- garde des versions de bibliotheques chargees par les
# carnets.
#
# Renumerote TRANCHE29 -> TRANCHE30 au merge de `main` du 2026-10-30. Le nom
# TRANCHE31 est celui que ce bloc porte depuis son introduction (#23079) : il
# reste le sien, et le conflit de nom est traite chez le bloc qui l avait pris
# (collision d'index jumeau, #23627, renumerote TRANCHE31 -> TRANCHE32).
#
# Historique du conflit : le 2026-10-31, `main` affectait TRANCHE31 deux fois
# (le present bloc, puis celui de #23627). Python ecrase la premiere
# affectation par la seconde -- le present bloc (garde des versions de
# bibliotheques) n'etait donc plus execute, et silencieusement : le garde
# existe, il ne tourne pas (incident #19374). C'est exactement ce que mesure
# la garde `test_no_module_level_name_is_assigned_twice_in_the_registry`, et
# c'est ce que verifiait `test_check_lib_versions.py`, rouge sur `main` avec
# un `KeyError: 'Library versions guard (advisory, #23073)'` (nom de
# l'epoque ; renomme sans `advisory` par la promotion en bloquante, #27762).
#
# Mandat user du 2026-10-28, a propos de #23047 : « Ca meritera un organe
# pour stabiliser les versions d'API et de libs, car ce genre de regressions
# sont parmis les plus terribles et incidieuses. C'est toute une serie de
# notebook qui peut exploser ».
#
# Le cas declencheur : l'archive `SymbolicAI/_archive/Tweety.ipynb` reecrit
# `TWEETY_VERSION = "1.28"` dans une cellule et part sur
# `tweetyproject.org/builds/1.28/` -- chemin mort depuis #12789 (404), et
# version en desaccord avec l'organe de serie (`TWEETY_VERSION = "1.30"`).
# Deux des series du depot sont exposees : la Tweety (IKVM 8.14.0 sur six
# carnets apres #19673) et la SemanticWeb (dotNetRDF en 3.2.1 et 3.4.x).
#
# L'organe compare l'epinglage porte par les cellules code des carnets
# modifies a la version canonique du manifeste
# (`scripts/notebook_tools/lib_versions_manifest.json`). Quand un organe de
# serie fixe deja la version, le manifeste POINTE vers lui et ne recopie pas
# la valeur : deux surfaces qui recopient la meme valeur finissent par
# diverger -- c'est la regression que l'organe doit empecher.
#
# Semantique : DELTA base -> tete sur les epinglages (un epinglage deja
# present et non touche par la PR ne rougit pas -- c'est une derive
# historique, que le recensement (`--census`, rc 0) rapporte et que la
# convergence traite), et ETAT pour le provisionnement etranger (son dommage
# se produit a l'execution, pas a l'edition).
#
# Pourquoi BLOQUANTE depuis #27762 : la garde compare un DELTA base -> tete,
# donc un epinglage deja present et non touche par la PR ne rougit pas -- le
# stock de derives historiques est invisible a la jambe. Le taux de faux
# positifs de la ligne delta est mesure a 0 sur 32 PRs de carnets
# (docs/reference/lib-versions.md §« Taux de faux positifs ») : le risque qui
# fondait l'advisory (rougir une PR qui ne fait que retoucher un carnet
# legacy) ne se realise pas sous cette semantique. Le stock est par ailleurs
# arbitre -- plus aucun `a_classer` au recensement du 2026-11-21, les 42
# carnets a epinglage non canonique portent `decision: to_converge` au
# manifeste et sont suivis par #27787. L'ecart IKVM 8.14.0 des carnets Tweety
# reste justifie : leur artefact ombre est compile en 8.14.0, allowlist +
# motif au manifeste.
#
# `absorbed=True` : garde natif (aucun workflow d'origine), convention des
# tranches depuis TRANCHE8. Depuis #27762 le nom NE porte PLUS `advisory` :
# `pr_gate` range dans le seau advisory tout job dont le nom contient ce mot,
# et un `failure` publie tient desormais le merge.
# ---------------------------------------------------------------------------
TRANCHE31: list[Guard] = [
    Guard(
        name="Library versions guard (#23073)",
        source=FAST_LANE_NATIVE,
        paths=[
            "**/*.ipynb",
            "scripts/notebook_tools/check_lib_versions.py",
            "scripts/notebook_tools/lib_versions_manifest.json",
            "scripts/notebook_tools/tests/test_check_lib_versions.py",
            "scripts/ci/fast_lane.py",
            "scripts/ci/fast_lane_registry.py",
        ],
        argv=[
            "python", "scripts/notebook_tools/check_lib_versions.py",
            "--changed", "{base_ref}...HEAD",
        ],
        blocking=True,   # delta base -> tete : ne rougit que ce que la PR introduit
        needs_base=True,  # delta base -> tete sur les epinglages
        # rc=2 = incident d'entree (manifeste illisible, git en echec), pas une
        # faute de la PR : il rend le check-run neutre, avec un titre distinct
        # (forme hr-substitution-guard, #17941). Sans lui, une panne de l'org
        # se lirait comme un verdict.
        warn_rc=(2,),
        absorbed=True,
    ),
]

# TRANCHE 29 -- confrontation doc <-> quantification reellement chargee (#23252).
#
# Defaut ferme : la table « Quantization Settings per Service » de
# ``docs/genai/genai-services.md`` annoncait ``tts-fishaudio`` en « BnB 4-bit
# NF4 ~5 GB » alors que le service tourne en ``--half`` (fp16, 20,3 Go
# mesures). Rien ne confrontait la table a ce que les services chargent : la
# doc pouvait annoncer une quantification que personne n'applique, sans qu'un
# seul garde ne rougisse -- et un lecteur y lit un budget VRAM qui n'existe pas.
#
# L'organe est ADVISORY d'abord (``blocking=False``) : il rend des verdicts
# ``ORPHAN-SERVICE`` sur six services GPU absents de la table, et ces trous de
# doc se corrigent service par service, pas en bloquant les PRs qui n'y
# touchent pas. Le passage en bloquant se fera quand le stock de ``failing``
# sera vide sur ``main`` -- c'est le critere de bascule, ecrit ici, pas un
# « plus tard ».
#
# Forme : garde NON-delta. Il lit l'arbre entier (la table d'un cote, tous les
# composes de l'autre) et son verdict est absolu, donc heritable de ``main`` :
# ``diff_bounded`` reste faux, et un rouge corrobore sur ``main`` ne doit pas
# etre impute a la PR. ``paths`` borne en revanche le DECLENCHEMENT -- la doc,
# les composes et l'organe lui-meme, sinon le garde tournerait a vide sur
# chaque PR de notebook.
# ---------------------------------------------------------------------------
TRANCHE29: list[Guard] = [
    Guard(
        name="quant-doc-divergence advisory (non-blocking)",
        source=FAST_LANE_NATIVE,
        paths=[
            "docs/genai/genai-services.md",
            "docker-configurations/services/**/docker-compose*.yml",
            "docker-configurations/services/**/docker-compose*.yaml",
            "scripts/genai-stack/check_quant_doc_divergence.py",
            "scripts/tests/test_check_quant_doc_divergence.py",
            "scripts/ci/fast_lane_registry.py",
        ],
        argv=[
            "python", "scripts/genai-stack/check_quant_doc_divergence.py",
        ],
        blocking=False,
        absorbed=True,
    ),
]


# ---------------------------------------------------------------------------
# TRANCHE 30 -- garde "appel chat vers un modele obsolete" (#22783).
#
# Regle durable : `.claude/rules/genai-config.md` (#22797) -- la cible par
# defaut des appels de chat d'un carnet est le vLLM local (Swift) ; le repli
# est le modele courant du mapping `docs/genai/model-mapping-openai.md`. La
# detection statique est portee par
# `scripts/notebook_tools/check_obsolete_chat_model.py` (#22800) : l'organe
# ROUGIT (rc=1) quand un site d'appel chat resout vers un identifiant de la
# liste obsolete chat.
#
# `blocking=False` VOLONTAIREMENT, et c'est un arbitrage de sequencement :
# au moment du cablage, l'organe accuse 10 sites dans 5 carnets de la
# famille Audio (cible `gpt-4o-mini`), qui attendent leur migration (#22783).
# Un garde BLOQUANT sur ces carnets rougirait des PRs sans rapport avec le
# sujet -- le depot perdrait son debit pour une dette deja identifiee et
# routee. Meme voie que `solution-leak-guard` en phase WARN (#8053) :
# demarrer en advisory, durcir quand la migration est mergee.
#
# Forme moteur : `iterates_paths=True` avec `iterate_paths` restreint aux
# carnets -- le placeholder `{changed_paths}` n'est substitue que dans la
# branche iterative (`run_iter`), le registre ne le substitue pas dans la
# branche simple (`run_argv` ne connait que le contexte : `base_ref`,
# `pr_number`, ...). `iterate_paths` separe le declencheur de l'iteration
# pour qu'un `.py` du depot ne soit jamais passe au detecteur de carnets
# (incident #13220).
#
# `diff_bounded` reste au defaut (False) : `{changed_paths}` borne le PERIMETRE
# (quels carnets sont analyses), pas le VERDICT. L'argv analyse chaque carnet
# entier, sans comparaison base/tete et sans `delta_argv` : une modification de
# prose dans un carnet qui porte deja la cible retrouve une dette heritee de
# `main`. Declarer un delta ici ferait exclure a tort la classe base par le
# picker (`_diff_bounded_check_names` -> `split_base_corroboration`). La
# declaration deviendra vraie le jour ou un `delta_argv` comparera base et tete.
#
# `pre_argv` = la suite de tests du detecteur : un detecteur qui ne prouve
# pas qu'il tire est indiscernable d'un detecteur debranche (lecon #11685).
# La suite est hermetique et compatible migration (aucun temoin sur la dette
# vivante du corpus).
# ---------------------------------------------------------------------------
TRANCHE30: list[Guard] = [
    Guard(
        name="Obsolete chat model advisory (#22783)",
        source=FAST_LANE_NATIVE,
        paths=[
            "**.ipynb",
            "scripts/notebook_tools/check_obsolete_chat_model.py",
            "scripts/notebook_tools/tests/test_check_obsolete_chat_model.py",
            "scripts/ci/fast_lane.py",
            "scripts/ci/fast_lane_registry.py",
        ],
        iterate_paths=["**.ipynb"],
        iterates_paths=True,
        pre_argv=[
            "python", "-m", "pytest", "-q",
            "scripts/notebook_tools/tests/test_check_obsolete_chat_model.py",
        ],
        argv=[
            "python", "scripts/notebook_tools/check_obsolete_chat_model.py",
            "{changed_paths}",
        ],
        blocking=False,
        absorbed=True,
    ),
]


# ---------------------------------------------------------------------------
# TRANCHE 31 (#5081, critere 5) -- garde de collision d'index twin-pairs
# entre revisions. Organe livre par #20620 (mesure c.76 du 2026-09-25,
# adjoint myia-po-2025:CoursIA-2) mais JAMAIS cable : 0 workflow, 0 entree
# de registre, 0 pre-commit (mesure du 2026-10-31, grep des trois surfaces
# sur main @ 8ff1fb8e5). Le critere 5 du plan #5081 exige des gardes qui
# EMPECHENT la collision -- l'organe existait, la prevention non.
#
# Ce que le confront ferme : deux lanes qui prennent le meme index NNNN
# d'audit produisent deux NOMS de fichiers distincts (le `by` de lane fait
# partie du nom), donc aucun conflit git, MERGEABLE voire CLEAN des deux
# cotes -- et main rougit apres la premiere mergee. Cas mesure #17795 :
# collision contre main seul, PR BLOCKED, donc invisible aux balayages qui
# n'enumere que les candidates CLEAN.
#
# `--gate` (#23208) est le mode PORTE de l'organe : bloque une collision
# inter-revisions et un doublon intra-revision que la base ne porte PAS.
# `--in-tree` (affectation initiale #23627) bloquait aussi les doublons
# herites de la base, donc la PR qui les repare ne pouvait jamais passer
# (mesure c2740 : 4 doublons deja sur main, rouge sur la PR d'union qui les
# renumerote). L'unicite de l'arbre reste portee par le controle positif
# `test_le_registre_de_la_revision_testee_ne_porte_aucun_doublon_intra_revision`.
#
# Portee : l'organe ne lit QUE scripts/notebook_tools/twin_pairs.d (ls-tree
# de ce chemin, glob *.yaml par paire) -- pas de NOTEBOOK_GLOBS : renommer
# un notebook ne change aucun index d'audit, ajouter un record d'audit si.
# rc=2 = incident d'entree (git/parse), neutre au check-run (forme
# TRANCHE17). Verifie vert sur main @ 8ff1fb8e5 : 168 paires, 5118
# fichiers, aucun doublon ; controle positif rejoue en developpement
# (record syncretique meme paire meme index, lane differente -> exit 1).
# ---------------------------------------------------------------------------
# Renumerote TRANCHE31 -> TRANCHE32 le 2026-10-31 (c2740) : `main` affectait
# TRANCHE31 deux fois (versions de bibliotheques #23079, puis ce bloc #23627) ;
# la seconde affectation ecrasait la premiere et le garde des versions ne
# s'executait plus (incident #19374, meme classe).
TRANCHE32: list[Guard] = [
    Guard(
        name="twin-index-collision-guard",
        source=FAST_LANE_NATIVE,
        paths=[
            "scripts/notebook_tools/twin_pairs.d/**",
            "scripts/notebook_tools/check_twin_index_collisions.py",
            "scripts/notebook_tools/twin_open_claims.py",
            "scripts/ci/fast_lane.py",
            "scripts/ci/fast_lane_registry.py",
        ],
        argv=[
            "python", "scripts/notebook_tools/check_twin_index_collisions.py",
            "--base", "{base_ref}", "--head", "HEAD", "--gate",
        ],
        blocking=True,
        absorbed=True,
        needs_base=True,
        warn_rc=(2,),
    ),
]

# ---------------------------------------------------------------------------
# TRANCHE 35 -- denominateur de serie dans l'en-tete d'un carnet (#23678/#23738).
#
# Le champ `**Notebook** : 6f/13` porte l'effectif de la serie, une donnee
# DERIVEE dont la source de verite est le catalogue genere : il est perime par
# construction des qu'un carnet est ajoute a la racine. Mesure du 2026-10-31 sur
# la serie RL : 18 carnets le declaraient, tous faux, et l'accretion de `RL-06f`
# en a perime 14 d'un coup sans qu'aucun signal ne tire. L'organe existe depuis
# le corpus de #23739 mais rien ne l'executait -- un organe que rien n'execute
# ne garde rien.
#
# ADVISORY (`blocking=False`) : c'est la forme qui n'exige aucun sign-off
# (`CLAUDE.md` section A reserve le sign-off aux ajouts normatifs et aux
# changements de registre de gates ; un advisory publie un verdict sans jamais
# tenir le merge). La bascule en bloquant reste un geste trace a part, qui
# appartient au coordinateur.
#
# Mesure prerable au cablage (demande NanoClaw 2 de la revue de #23739) :
# `check_series_denominator.py MyIA.AI.Notebooks --json` rend **0 constat** sur
# l'arbre entier a la tete de `main` du 2026-11-01, controle independamment par
# `grep -E '\*\*Notebook(\*\*)? *: *[0-9]+[a-z]? */ *[0-9]+'` -> 0 fichier.
# Le garde nait donc vert : aucun rouge heritee ne tombe sur une PR innocente.
#
# Forme : iter par carnet modifie (`--check` n'existe pas dans l'organe, il
# prend des chemins positionnels -- `{changed_paths}` substitue un fichier a la
# fois). Un carnet modifie qui declare encore un denominateur remonte sur la PR.
#
# `pre_argv` : le detecteur prouve qu'il tire avant de rendre un vert (#11685).
# `absorbed=True` : meme convention que TRANCHE11/13/22/32.
#
# Numero : `TRANCHE37`, pas `TRANCHE35`. Deux tranches se sont disputé le nom
# `TRANCHE35` -- celle-ci (advisory de denominateur, #23678, #23951) et la
# garde d'encodage (#23021, #24037). La seconde affectation ecrase la premiere
# en Python : le registre portait une garde **muette**, celle de #23678 ne
# tournait pas (incident #19374). `TRANCHE35` reste a la garde d'encodage, qui
# avait deja ete evacuee en amont ; `TRANCHE36` est reserve a la PR #24063
# (garde des chemins machine), en vol sur une autre lane -- d'ou `TRANCHE37`.
# ---------------------------------------------------------------------------
TRANCHE37: list[Guard] = [
    Guard(
        name="Series-denominator advisory (denominateur d'en-tete, #23678)",
        source=FAST_LANE_NATIVE,
        paths=[
            "MyIA.AI.Notebooks/**/*.ipynb",
            "scripts/notebook_tools/check_series_denominator.py",
            "scripts/tests/test_check_series_denominator.py",
            "scripts/ci/fast_lane.py",
            "scripts/ci/fast_lane_registry.py",
        ],
        iterate_paths=["MyIA.AI.Notebooks/**/*.ipynb"],
        pre_argv=[
            "python", "scripts/tests/test_check_series_denominator.py",
        ],
        argv=[
            "python", "scripts/notebook_tools/check_series_denominator.py",
            "{changed_paths}",
        ],
        blocking=False,
        iterates_paths=True,
        absorbed=True,
    ),
]

# ---------------------------------------------------------------------------
# Critere 3 de l'EPIC #13504, en organe (tranche du 2026-11-01).
#
# `scripts/ci/check_site_links.py` couvre la direction README -> carnet (un
# lien qui pointe vers un fichier absent). La direction INVERSE -- un carnet
# qu'aucune ligne du README de son dossier ne nomme -- n'etait couverte par
# aucun organe. C'est pourtant elle qui laisse un carnet invisible pour un
# lecteur qui n'ouvre que le README du dossier, et c'est exactement ce que le
# critere 3 demandait de tenir a jour « une fois par trimestre, a la main » ;
# le bloc de fraicheur du 2026-10-28 recommandait d'en faire un organe.
#
# Garde de DELTA, sur le modele de `prose-counts` (#17636) : le stock mesure
# sur `main` au 2026-11-01 (1722 carnets suivis, 1593 couverts, 22 manquants
# dans un dossier a convention en force) est RAPPORTE et ne rougit personne.
# Seule une PR qui AJOUTE un carnet sans lui donner sa ligne rougit. Les
# jumeaux `_en` (12), les dossiers sans README (87 carnets) et les README ne
# listant aucun carnet (8) sont advisory : la convention mesuree est
# precisement de ne pas lister les jumeaux (FineTuning, 5/5).
#
# L'organe lit les fichiers SUIVIS par git, pas le disque : un carnet ignore
# (`MyIA.AI.Notebooks/GradeBook.ipynb` l'est) existe sur un poste et pas dans
# un checkout CI, ce qui ferait diverger les deux mesures sans que l'une soit
# fausse.
#
# rc=2 = incident d'entree (git diff en echec), donc `warn_rc` : un incident
# n'est ni une faute de la PR ni un quitus (precedent #17941).
# ---------------------------------------------------------------------------
TRANCHE34: list[Guard] = [
    Guard(
        name="readme-notebook-coverage",
        source=FAST_LANE_NATIVE,
        paths=["**/*.ipynb"],
        argv=["python", "scripts/ci/check_readme_notebook_coverage.py",
              "--diff-base", "{base_ref}"],
        blocking=True,           # BLOQUANT : critere 3 de #13504, en delta
        needs_base=True,
        absorbed=True,
        warn_rc=(2,),
    ),
]

# ---------------------------------------------------------------------------
# Garde d'encodage, critere 3 de #23021 (tranche du 2026-11-01).
#
# L'organe `scripts/notebook_tools/check_encoding_corruption.py` a ete livre par
# #23024/#23036 avec DEUX formes : une verification pleine (`<chemins>`, cablee
# en hook pre-commit sur les carnets stages) et une garde de DELTA
# (`--base <ref>`, artefacts sur les LIGNES AJOUTEES des carnets changes). Sa
# docstring annoncait la seconde comme « garde CI bloquante » -- mais mesure du
# 2026-11-01 : aucun workflow, aucun job, aucune entree de ce registre ne
# l'invoquait. Une capacite annoncee que rien n'invoque est une garde
# debranchee, et le hook pre-commit est contournable (`--no-verify`, poste sans
# `pre-commit install`) : la classe n'etait donc tenue que sur les postes
# equipes. Cette tranche branche la forme de delta qui manquait.
#
# Pourquoi un delta et pas un scan global : le stock de `main` au 2026-11-01
# mesure **0 artefact** sur les deux carnets repares (controle positif passe :
# la prose francaise correcte est bien presente, la mesure ne rend pas 0 pour
# cause de fichier absent). Le stock est donc propre et ne rougit personne ;
# seule une PR qui REINTRODUIT la corruption sur une ligne ajoutee rougit. Un
# scan global aurait le meme verdict aujourd'hui mais ferait payer a chaque PR
# notebook le cout du corpus entier.
#
# L'organe apparait dans `paths` : une PR qui change le detecteur doit voir le
# garde se declencher, sinon un detecteur casse passerait sans temoin (lecon
# #11685/#12817, meme motif que `pip-leak-guard`).
#
# rc=2 = incident d'entree (git diff en echec), donc `warn_rc` : un incident
# n'est ni une faute de la PR ni un quitus (precedent #17941 / TRANCHE34).
# ---------------------------------------------------------------------------
TRANCHE35: list[Guard] = [
    Guard(
        name="encoding-corruption-guard",
        source=FAST_LANE_NATIVE,
        paths=[
            "**/*.ipynb",
            "scripts/notebook_tools/check_encoding_corruption.py",
        ],
        argv=["python", "scripts/notebook_tools/check_encoding_corruption.py",
              "--base", "{base_ref}"],
        blocking=True,           # BLOQUANT : critere 3 de #23021, en delta
        needs_base=True,
        diff_bounded=True,       # lignes ajoutees seulement : main ne peut pas heriter
        absorbed=True,
        warn_rc=(2,),
    ),
]

# Renumerote TRANCHE35 -> TRANCHE36 le 2026-11-01 (#3436) : `main` avait affecte
# TRANCHE35 a la garde d'encodage (#23021) pendant que cette branche lui
# affectait le garde des chemins machine ; meme precedent que TRANCHE31 ->
# TRANCHE32 (c2740, 2026-10-31).

# TRANCHE36 -- chemins machine dans metadata.papermill (#3436, delta borne)
#
# Le hook `scrub-papermill-paths` de `.pre-commit-config.yaml` est la premiere
# ligne, et il fonctionne : mesure du 2026-11-01 sur une sonde Windows, `--scan`
# detecte 2 chemins absolus, `--apply` les ramene aux basenames. Mais un hook
# client se contourne par construction (`--no-verify`, `SKIP`, tout commit hors
# hooks git), et QUATRE fuites ont atterri le meme jour (#23914, #23917,
# #23943, #23958) avant d'etre reparees apres coup. Aucun organe CI ne les
# voyait : les checks lisent les sorties, pas `metadata.papermill`.
#
# DELTA et pas absolu : `main` porte 22 carnets / 42 chemins absolus
# (`scrub_papermill_paths.py --scan-all`, meme jour). Un gate absolu rougirait
# toute PR touchant un de ces carnets pour une raison sans rapport -- le piege
# que `pip_leak_delta.py` documente (#6314). Le stock herite ne rougit
# personne ; une introduction, si.
#
# Durci post-review NanoClaw (2026-11-01) : le delta porte sur les VALEURS
# (une substitution C:\old -> D:\new rougit a compte constant), le predicat
# est insensible a la casse et couvre racines POSIX, UNC et lecteur minuscule,
# et un renommage pur d'un carnet du stock fuyard reste vert (git diff -M).
#
# Controles du detecteur, rejoues : positif sur la fuite reelle de #23958 avant
# scrub (`--base-ref 3b199d3d8d --head-ref 8e54b1335` : 0 -> 2 chemins, rc=1),
# negatif sur `main` (rc=0) et negatif apres le scrub de la meme PR
# (`2639f9214de`, rc=0). Bout en bout par `fast_lane.py --only` : success sur
# une branche propre, failure sur un commit jetable portant les deux chemins.
# ---------------------------------------------------------------------------
TRANCHE36: list[Guard] = [
    Guard(
        name="papermill machine paths (delta vs base)",
        source=FAST_LANE_NATIVE,
        paths=NOTEBOOK_GLOBS + [
            "scripts/ci/check_papermill_machine_paths.py",
            "scripts/notebook_tools/scrub_papermill_paths.py",
            "scripts/ci/fast_lane.py",
            "scripts/ci/fast_lane_registry.py",
        ],
        argv=[
            "python", "scripts/ci/check_papermill_machine_paths.py",
            "--base-ref", "{base_ref}",
        ],
        blocking=True,
        needs_base=True,
        diff_bounded=True,
        absorbed=True,
        warn_rc=(2,),            # 2 = base injoignable : UNKNOWN, pas un rouge
    ),
]




# ---------------------------------------------------------------------------
# TRANCHE 38 (#22012, bascule graduelle option 4, sign-off user 2026-11-02) --
# premiere bascule ADVISORY -> BLOQUANT du scanner md-hierarchy : la classe
# HINT-AS-HEADING seule devient verrou, les autres classes (H1-DEEP,
# MULTI-H1, HEADING-IN-LIST, COLLAPSED-MARKDOWN) restent advisory via le
# commenter absorbe (always-on-guards.yml). Le scanner porte le routage de
# sortie (--fail-kinds -> rc=4 ; rc=2 reste advisory) et le sucre --base-ref
# qui compose --name-status + --reference-base (#12735 / #13315) : le drift
# mesure est imputable au diff de la PR, jamais a la derive heritee de main.
# La classe etait a zero corpus au re-seed (PR #22222, Supermodularite absent
# de la baseline) ; ce garde l y maintient.
#
# Le nom du garde ET le `name:` du workflow source ne portent PAS le marqueur
# "advisory" : pr_gate.py rule 6 lit les deux et jugerait sinon le rouge
# non-bloquant, lui oterait ses dents.
#
# `pre_argv` : la suite 8 tests (test_scan_md_hierarchy_fail_kinds.py) est le
# controle par faux negatif du critere d'acceptance 3 de #22012 -- injecter
# un indice-en-titre -> rouge (rc=4) ; le corriger en gras -> vert.
#
# Numero : TRANCHE38. TRANCHE36 est reserve a la PR #24063 (garde des chemins
# machine), en vol sur une autre lane (cf note numero TRANCHE37).
# ---------------------------------------------------------------------------
TRANCHE38: list[Guard] = [
    Guard(
        name="MD hierarchy HINT-AS-HEADING (base vs PR, bloquant)",
        source="scan-md-hierarchy-drift.yml",
        paths=[
            "MyIA.AI.Notebooks/**/*.ipynb",
            "scripts/notebook_tools/scan_md_hierarchy.py",
            "scripts/notebook_tools/md_hierarchy_baseline.json",
        ],
        pre_argv=[
            "python", "-m", "pytest", "-q",
            "scripts/tests/test_scan_md_hierarchy_fail_kinds.py",
        ],
        argv=[
            "python", "scripts/notebook_tools/scan_md_hierarchy.py",
            "MyIA.AI.Notebooks/", "--baseline", "--diff",
            "--fail-kinds", "HINT-AS-HEADING",
            "--base-ref", "{base_ref}",
        ],
        blocking=True,
        needs_base=True,

        absorbed=True,
    ),
]



# ---------------------------------------------------------------------------
# Garde de source unique du PCM par poches (#20188, critere 2).
#
# Le modele de construction de portefeuille par poches a existe en neuf copies
# sous `MyIA.AI.Notebooks/QuantConnect/`, en six variantes, et le correctif
# `additive` (#19740) n'etait present que dans trois d'entre elles : un
# correctif pose sur une copie ne se propageait pas, et rien ne le signalait.
#
# L'extraction a ete livree (#21134) : `projects/SharedPCM/pouches_pcm.py` est
# la source canonique, importee par les composites. Deux copies subsistent, et
# chacune a une raison qui ne se corrige pas par un copier-coller : le kit
# pedagogique `03-Framework-Composite` est autonome (le code est copie par
# l'apprenant, sans bibliotheque QC attachee), et `TrendWeatherPointInTime`
# est une candidate gelee du registre de l'ombre (entree `tw-pit`, code rejoue
# au SHA gele) que #20188 interdit de toucher.
#
# La garde ne pretend donc pas supprimer ces copies : elle refuse qu'une
# **nouvelle** copie apparaisse sans declaration, et qu'une copie **declaree**
# soit modifiee sans re-declaration. Les declarations vivent dans
# `scripts/quantconnect/pcm_single_source.json` (le manifeste), qui porte la
# source canonique, les copies declarees et la raison de chacune.
#
# Pourquoi la voie rapide et pas un workflow dedie : un workflow
# `pull_request` auto-heberge doit etre enregistre dans l'allowlist de
# `check_self_hosted_runner_policy.py`, et le cliquet refuse `ubuntu-latest`
# sur une PR. La voie rapide emet le check-run sous son nom canonique
# (`absorbed=True`), donc avec une conclusion REELLE, sans payer un second
# clone du depot.
#
# Le manifeste figure dans `paths` : une revision qui change les declarations
# doit rejouer la garde, sinon une declaration perimee passerait sans temoin
# (lecon #11685/#12817). Idem pour le corps de tests, qui porte le controle
# positif exige par #20188 : une copie volontairement modifiee fait rougir.
# Les deux fichiers de l'organe lui-meme figurent aussi dans `paths` (le
# registre et le moteur) : une revision qui etend ou retrecit la portee de la
# garde doit la rejouer — les gardes natifs voisins font de meme.
#
# rc=2 = manifeste illisible ou organe absent : c'est un **defaut du depot**,
# pas un incident d'entree comme le base injoignable d'un garde de delta. La
# garde le declare donc en rouge : un manifeste casse est une garde debranchee.
#
# Numero : TRANCHE41. TRANCHE38 est pris par le md-hierarchy HINT-AS-HEADING
# (bascule #22012, sur main), TRANCHE39 par la garde cell-ordering (sur main),
# et TRANCHE40 par une autre garde tombee sur main apres le coupe de cette
# branche ; collision d'index levee en re-allocant cette garde au premier slot
# libre (41) -- main garde le 40 (convention de collision TRANCHE, c.852/c.854).
# ---------------------------------------------------------------------------
TRANCHE41: list[Guard] = [
    Guard(
        name="pcm-single-source-guard",
        source=FAST_LANE_NATIVE,
        paths=[
            # Toute definition nouvelle de la famille du PCM par poches est
            # declencheuse : le motif `/**/` couvre ici la racine comme les
            # sous-repertoires (semantique GitHub, cf path_matches).
            "MyIA.AI.Notebooks/QuantConnect/**/*.py",
            "scripts/quantconnect/check_pcm_single_source.py",
            "scripts/quantconnect/pcm_single_source.json",
            "scripts/quantconnect/tests/test_check_pcm_single_source.py",
            # L'organe lui-meme : une revision qui change sa portee doit la
            # rejouer (les 21 gardes natifs voisins declarent la meme paire).
            "scripts/ci/fast_lane.py",
            "scripts/ci/fast_lane_registry.py",
        ],
        argv=[
            "python", "scripts/quantconnect/check_pcm_single_source.py",
        ],
        blocking=True,

        absorbed=True,
    ),
]


# TRANCHE 39 (#22209, garde bloquant) -- absorption du Cell-order gate (Epic
# #3240, workflow cell-order-gate.yml). Mesure du 2026-11-06 : >= 800 runs /
# 7 jours (plafond de pagination atteint, borne inferieure), chacun un
# checkout `fetch-depth: 0` du depot 2,1 Go pour quelques secondes de scan
# par carnet -- le SLOT de runner, pas la minute-CPU, est la ressource rare
# (constat fondateur #14057). Semantique conservée EXACTE :
#   - REGRESSION seule : HIGH findings presents dans la tete et absents de
#     la base ; le residu #3240 des carnets legacy ne bloque pas (Epic ouverte) ;
#   - nouveau carnet (blob absent de la base) = base vide = chaque HIGH compte
#     (semantique NONE de la boucle d'origine, portee par --base-ref) ;
#   - fichiers supprimes par la PR : le moteur filtre les chemins inexistants
#     avant l'iteration, meme skip que `[ -f "$nb" ] || continue`.
# Le detecteur gagne `--base-ref <ref>` (la voie rapide fournit
# `{base_ref}` = origin/<branche>, la boucle d'origine faisait
# `git show "$BASE:$nb"`) ; `--base/--head` (chemins) reste pour la
# re-mesure manuelle `workflow_dispatch` et les tests unitaires.
# `pre_argv` : la suite pytest du scanner est le controle par faux negatif
# (lecon #11685/#12817 -- un detecteur qui ne prouve pas qu'il tire est
# indiscernable d'un detecteur debranche).
TRANCHE39: list[Guard] = [
    Guard(
        name="No cell-ordering regression in changed notebooks",
        source="cell-order-gate.yml",
        paths=[
            "MyIA.AI.Notebooks/**/*.ipynb",
            "scripts/notebook_tools/scan_cell_ordering.py",
            "scripts/notebook_tools/cell_order_ci.py",
        ],
        pre_argv=[
            "python", "-m", "pytest", "-q",
            "scripts/notebook_tools/tests/test_scan_cell_ordering.py",
        ],
        argv=[
            "python", "scripts/notebook_tools/cell_order_ci.py",
            "--base-ref", "{base_ref}",
            "--head", "{changed_paths}",
        ],
        blocking=True,
        needs_base=True,
        iterates_paths=True,
        iterate_paths=["MyIA.AI.Notebooks/**/*.ipynb"],
        absorbed=True,
    ),
]


# ---------------------------------------------------------------------------
# TRANCHE 40 -- cliquet de non-regression du POIDS AUTO-CHARGE du harnais
# (#15204).
#
# Le mandat user porte sur la surface **auto-chargee** (regles sans
# frontmatter `paths:` + `CLAUDE.md` du depot), pas sur le poids total du
# depot. L'instrument canonique qui la mesure existe depuis #11554
# (`scripts/audit/measure_autoloaded_harness.py`) et sait deja produire une
# mesure en octets ET en tokens derives -- mais il n'etait cable par AUCUN
# workflow : la cible du mandat (157 500 o / 70k tokens) n'a donc jamais rien
# interdit, et la surface a oscille au-dessus d'elle sur toute la fenetre
# mesuree (185 454 o le 2026-09-06, 203 903 o le 2026-10-18, 181 722 o le
# 2026-11-06, pour une cible a 157 500 o).
#
# Le cliquet porte sur le DELTA base -> tete, jamais sur un seuil absolu :
# la surface actuelle est deja au-dessus de la cible, un garde qui accuse la
# dette pre-existante serait rouge des sa naissance et ferait echouer toutes
# les PR sans qu'aucune ne l'ait causee (precedent : le garde de collision
# d'index de notebook, natif lui aussi). Une PR qui fait BAISSER la surface
# est donc toujours verte -- c'est le levier A du mandat qui sera mesure
# ainsi, une regle path-gatee a la fois.
#
# La mesure n'est pas reimplementee : `argv` appelle l'organe canonique (sa
# sortie JSON sur stdout EST l'instantane), `delta_argv` compare les deux
# instantanes. Un second compte de la surface serait un second chiffre qui
# derive -- c'est exactement ce que l'instrument canonique a ete cree pour
# corriger.
#
# `pre_argv` : la suite pytest du comparateur, qui contient le controle
# positif END-TO-END (mesure reelle de l'organe sur un arbre, puis
# comparaison). Un detecteur qui ne prouve pas qu'il tire ne rend pas vert
# (precedent #11685 / #12817).
#
# `swap_paths` : ce que la voie rapide rebascule a la base entre les deux
# passes -- `CLAUDE.md` et le repertoire des regles, soit exactement les
# surfaces que l'organe mesure.
# ---------------------------------------------------------------------------
TRANCHE40: list[Guard] = [
    Guard(
        name="Harness autoloaded weight ratchet (base vs PR, bloquant)",
        source=FAST_LANE_NATIVE,
        paths=[
            "CLAUDE.md",
            ".claude/rules/**",
            "scripts/audit/measure_autoloaded_harness.py",
            "scripts/ci/check_harness_weight_delta.py",
            "scripts/tests/test_check_harness_weight_delta.py",
            # Le moteur et le registre sont dans le perimetre : une PR qui les
            # touche peut casser la bascule base/tete dont ce garde depend, et
            # doit donc le rejouer (meme convention que TRANCHE8).
            "scripts/ci/fast_lane.py",
            "scripts/ci/fast_lane_registry.py",
        ],
        pre_argv=[
            "python", "-m", "pytest", "-q",
            "scripts/tests/test_check_harness_weight_delta.py",
        ],
        argv=["python", "scripts/audit/measure_autoloaded_harness.py", "--json"],
        delta_argv=[
            "python", "scripts/ci/check_harness_weight_delta.py",
            "{base_json}", "{head_json}",
        ],
        swap_paths=["CLAUDE.md", ".claude/rules"],
        blocking=True,
        needs_base=True,
        diff_bounded=True,
        absorbed=True,
    ),
]


# ---------------------------------------------------------------------------
# TRANCHE 42 (#25510, tranche T-A du 2026-11-12) -- VOIE RAPIDE / VOIE LENTE.
#
# Le programme "tri de la CI" : un carnet pousse sur une PR declenche ~33
# workflows, chacun avec son `actions/checkout` (82 % du temps d'execution
# d'un garde, mesure du coordinateur dans docs/transients/2026-11-10-ci-two-tier.md).
# Ces gardes AUTONOMES ne regardent que la PR -- ils n'ont besoin ni du
# corps de la PR, ni d'un artefact, ni d'une etiquette. La voie rapide les
# execute dans UN checkout partage : c'est ce que cette tranche absorbe.
#
# GESTE (procedure de l'etape 3 de #12856) : dans le meme commit, on retire
# le declencheur `pull_request` du workflow source ET on renomme le job
# byte-identique au `guard.name`. `check_absorbed_check_run_identity.py`
# VERIFIE alors au lieu d'exempter, et `check_absorbed_path_parity.py`
# exige que les `paths` du registre COUVRENT ceux du declencheur retire
# (sinon le garde cesse d'etre selectionne pour les fichiers qu'il
# surveillait).
#
# PERIMETRE DE CETTE TRANCHE (5 gardes, 5 workflows) :
#   - `notebook-outputs-required` : le job `validate` est renomme
#     byte-identique a "Notebook outputs required (H.4 schema)" (le garde
#     bloquant est TRANCHE10) ; son recapitulatif collant est repris par une
#     entree de registre a commentaires (le workflow d'origine ecrivait ce
#     texte dans le resume de job PUIS le collait).
#   - `notebook-cell-source-parses`, `notebook-papermill-ratchet`,
#     `notebook-cell-id-ratchet`, `bios-companion-coverage` : un job, un
#     detecteur, aucun effet de bord PR (ni etiquette, ni artefact, ni
#     commentaire).
#
# HORS PERIMETRE MALGRE SON RANG (mesure, pas intuition) :
#   - `notebook-exec-sequence-ratchet` : son declencheur porte le type
#     `labeled`, qui porte le MECANISME D'ACK (`exec-sequence-ack` +
#     marker `[EXEC-SEQ-ACK] head=<sha40>`). La voie rapide ne rejoue que
#     [opened, synchronize, reopened] : absorber ce workflow supprimerait le
#     seul evenement qui fait relire l'ack a l'organe, et le garde resterait
#     rouge malgre un ack pose. Il part en tranche 2, avec la question du
#     declencheur `labeled` traitee explicitement.
#
# DEVIATIONS CONNUES, ETABLIES ET NON CACHEES :
#   1. `notebook-outputs-required` : le `rc=2` de l'organe (perimetre PR non
#      evaluable, sonde git en echec) reste en NEUTRAL -- decision #23068 deja
#      inscrite dans TRANCHE10. Le workflow d'origine rougeait sur TOUT
#      non-zero ; apres absorption, le cas « sonde git en echec » ne peut plus
#      accuser la PR, il la signale comme non concluant.
#   2. `notebook-cell-source-parses` : le workflow utilisait `BASE` = SHA de
#      base de l'evenement ; la voie rapide travaille en `origin/<base_ref>`.
#      Les deux sont equivalentes pour `git diff A...B` (trois points =
#      merge-base), convention deja celle de la voie rapide.
# ---------------------------------------------------------------------------
TRANCHE42: list[Guard] = [
    # --- notebook-outputs-required -----------------------------------------
    # Recapitulatif collant de l'organe. Le VERDICT bloquant est porte par
    # TRANCHE10 (meme workflow, nom canonique) ; ce garde ne publie que la
    # section consultative, comme le faisait le workflow d'origine.
    Guard(
        name="Detect notebook changes (outputs-required)",
        source="notebook-outputs-required.yml",
        paths=[
            "MyIA.AI.Notebooks/**/*.ipynb",
            "scripts/notebook_tools/check_notebook_outputs_required.py",
            ".github/workflows/notebook-outputs-required.yml",
            "scripts/ci/fast_lane_registry.py",
        ],
        blocking=False,
        absorbed=True,
        # Le verdict de ce garde est son commentaire : `argv` reste vide et
        # le moteur execute `commenters` a sa place (cf fast_lane.main).
        argv=[],
        commenters=(
            Commenter(
                header="notebook-outputs-required",
                argv=[
                    "python",
                    "scripts/notebook_tools/check_notebook_outputs_required.py",
                    "--pr-diff", "{base_ref}", "HEAD", "--json",
                ],
                body=_body_outputs_required,
                paths=["MyIA.AI.Notebooks/**/*.ipynb"],
            ),
        ),
    ),
    # --- notebook-cell-source-parses ---------------------------------------
    Guard(
        name="cell-source-parses",
        source="notebook-cell-source-parses.yml",
        paths=[
            "**/*.ipynb",
            "scripts/notebook_tools/check_cell_source_parses.py",
            ".github/workflows/notebook-cell-source-parses.yml",
            "scripts/ci/fast_lane_registry.py",
        ],
        pre_argv=[
            "python", "-m", "unittest",
            "scripts.tests.test_notebook_tools_check_cell_source_parses", "-v",
        ],
        argv=[
            "python", "scripts/notebook_tools/check_cell_source_parses.py",
            "--target-py", "3.12", "--pr-diff", "{base_ref}", "HEAD",
        ],
        blocking=True,
        needs_base=True,
        absorbed=True,
    ),
    # --- notebook-papermill-ratchet ----------------------------------------
    Guard(
        name="Papermill ratchet (base vs PR)",
        source="notebook-papermill-ratchet.yml",
        paths=[
            "**/*.ipynb",
            "scripts/notebook_tools/check_papermill_ratchet.py",
            ".github/workflows/notebook-papermill-ratchet.yml",
            "scripts/ci/fast_lane_registry.py",
        ],
        pre_argv=[
            "python", "-m", "pytest", "-q",
            "scripts/notebook_tools/tests/test_check_papermill_ratchet.py",
        ],
        argv=[
            "python", "scripts/notebook_tools/check_papermill_ratchet.py",
            "{base_ref}",
        ],
        blocking=True,
        needs_base=True,
        absorbed=True,
    ),
    # --- notebook-cell-id-ratchet ------------------------------------------
    Guard(
        name="Cell ID ratchet (base vs PR)",
        source="notebook-cell-id-ratchet.yml",
        paths=[
            "**/*.ipynb",
            "scripts/notebook_tools/check_cell_id_invalid_ratchet.py",
            "scripts/notebook_tools/fix_cell_ids.py",
            "scripts/notebook_tools/tests/test_cell_id_schema.py",
            ".github/workflows/notebook-cell-id-ratchet.yml",
            "scripts/ci/fast_lane_registry.py",
        ],
        pre_argv=[
            "python", "-m", "pytest", "-q",
            "scripts/notebook_tools/tests/test_cell_id_schema.py",
        ],
        argv=[
            "python", "scripts/notebook_tools/check_cell_id_invalid_ratchet.py",
            "{base_ref}",
        ],
        blocking=True,
        needs_base=True,
        absorbed=True,
    ),
    # --- bios-companion-coverage -------------------------------------------
    Guard(
        name="Companion coverage (ps1/sh + Setup bi-OS)",
        source="bios-companion-coverage.yml",
        paths=[
            "**/*.ps1",
            "**/*.sh",
            "**/README*.md",
            "**/*[Ss]etup*.ipynb",
            "scripts/ci/check_companion_coverage.py",
            ".github/workflows/bios-companion-coverage.yml",
            "scripts/ci/fast_lane_registry.py",
        ],
        argv=["python", "scripts/ci/check_companion_coverage.py"],
        blocking=True,
        absorbed=True,
    ),
]


# ---------------------------------------------------------------------------
# TRANCHE 43 (#25510, tranche T-A/2 du 2026-11-12) -- absorption du garde des
# caracteres de controle LaTeX (`notebook-latex-control-chars.yml`).
#
# POURQUOI CE GESTE (#25510, plan de tri de la CI) : une PR de carnet
# declenchait 31 workflows, chacun avec son runner, son checkout et son
# `setup-python` ; un garde de carnet median coute 1,2 min, dont 82 % de
# checkout (`docs/transients/2026-11-10-ci-two-tier.md` §3.4). La voie rapide fait
# tourner les gardes dans le checkout DEJA materialise de `always-on-guards`.
#
# SEMANTIQUE CONSERVEE, point par point :
#   - portee : le workflow balayait les carnets touches par la PR
#     (`--pr-diff BASE HEAD`) ; la voie rapide passe `{base_ref}` = la
#     branche de base de la PR, et `--pr-diff` a la MEME semantique
#     trois-points (merge-base) des deux cotes -> les memes carnets ;
#   - verdict : le workflow sortait 0 sur occurrence (ADVISORY : un
#     `::warning::`, la PR n'est pas rouge) et 1 sur erreur du detecteur
#     (rc=2). Ici : `blocking=False` (rc=1 -> check-run neutre, titre
#     « signale (advisory) ») et `warn_rc=(2,)` (rc=2 -> « verdict inconnu »,
#     non bloquant) -- la doctrine du depot pour un incident d'instrument
#     (cf TRANCHE10, `hr-substitution-guard`) ;
#   - controle par faux negatif : la suite unitaire du detecteur est rejouee
#     en `pre_argv` (le workflow le faisait aussi, dans une etape dediee).
#
# ECART ASSUME : le workflow d'origine ECHOUAIT (exit 1) sur un rc=2 du
# detecteur ; ici ce rc est NEUTRE (« verdict inconnu »), donc la PR n'est
# pas rougie par une panne de l'instrument. C'est la meme doctrine que les
# autres gardes absorbes du programme (#12567), et le check-run reste
# VISIBLE et nomme « verdict inconnu » -- jamais un vert muet.
#
# Le job source garde son nom rendu `latex-control-chars`, byte-identique au
# `guard.name` ci-dessous : le filet d'identite
# (check_absorbed_check_run_identity.py) VERIFIE donc ce garde au lieu de
# l'exempter.
# ---------------------------------------------------------------------------
TRANCHE43: list[Guard] = [
    Guard(
        name="latex-control-chars",
        source="notebook-latex-control-chars.yml",
        paths=[
            # Meme perimetre que le declencheur retire du workflow (le motif
            # `**.ipynb` couvre les carnets a la racine comme les autres),
            # plus le detecteur, son test et les deux fichiers du moteur
            # (convention des gardes natifs voisins : une revision qui
            # change l.engineur ou le registre doit rejouer le garde).
            "**.ipynb",
            "scripts/notebook_tools/check_latex_control_chars.py",
            "scripts/tests/test_check_latex_control_chars.py",
            ".github/workflows/notebook-latex-control-chars.yml",
            "scripts/ci/fast_lane.py",
            "scripts/ci/fast_lane_registry.py",
        ],
        pre_argv=[
            "python", "-m", "unittest",
            "scripts.tests.test_check_latex_control_chars", "-v",
        ],
        argv=[
            "python", "scripts/notebook_tools/check_latex_control_chars.py",
            "--pr-diff", "{base_ref}", "HEAD",
        ],
        blocking=False,          # ADVISORY (#14859) : signale sans rougir
        warn_rc=(2,),            # incident du detecteur -> verdict inconnu
        needs_base=True,
        absorbed=True,
    ),
]

# TRANCHE 44 (#25510, tranche T-A/3 du 2026-11-12) -- absorption du garde de
# derive de traduction (`translation-drift.yml`).
#
# POURQUOI CE GESTE : un garde de carnet median coute 1,2 min, dont 82 % de
# checkout (docs/transients/2026-11-10-ci-two-tier.md §3.4). Ce garde balayait les
# carnets touches par la PR dans son propre checkout ; la voie rapide le
# rend dans le checkout DEJA materialise de `always-on-guards`.
#
# LE NOM EST CELUI DU CHECK-RUN RENDU, PAS L'INVERSE. Le job source porte
# `name: "Translation drift (read-only, advisory)"` et le marqueur
# `advisory` de ce nom est PORTANT : `scripts/pr_gate.py` classe un check
# non bloquant par ce seul mot dans le nom rendu (`ADVISORY_MARKER`, regle 6
# de son module) -- il ne lit ni l'en-tete du workflow, ni le registre
# (cf #15998 et l'en-tete du workflow, qui l'ecrit noir sur blanc). Renommer
# le job en `translation-drift` effacerait le marqueur et ferait compter un
# echec d'INFRASTRUCTURE de ce job comme un check REQUIS : c'est exactement
# l'incident mesure sur #22216 le 2026-10-26 ("PR gate: FAIL -- failing
# checks: Translation drift (read-only) (failure)", job mort au checkout).
# C'est donc le garde qui adopte le nom rendu.
#
# SEMANTIQUE CONSERVEE, point par point :
#   - portee : le workflow balayait les carnets touches par la PR
#     (`paths:` du declencheur) ; le registre reprend les memes motifs ;
#   - verdict : le workflow sortait 0 TOUJOURS (le drift est une annotation
#     `::notice`, jamais un echec) et `--check` fait de meme dans l'outil
#     (`return 0 if args.check else 1`) : le garde est `blocking=False`, donc
#     un rc non nul rend un check-run NEUTRE, jamais rouge ;
#   - rapport : le detail du drift (stderr + JSON) reste lisible -- le
#     check-run de la voie rapide publie le log du garde dans son corps.
#
# ECART ASSUME, declare : sur une panne du detecteur (rc=2, entree absente),
# le workflow emettait un `::warning` et restait VERT ; ici le check-run est
# NEUTRE (« incident »), donc visible et non bloquant. La doctrine du depot
# pour un instrument casse : jamais un vert muet.
#
# Le `workflow_dispatch` reste : le check manuel (relance apres un
# re-translation) continue de fonctionner hors PR.
# ---------------------------------------------------------------------------
TRANCHE44: list[Guard] = [
    Guard(
        name="Translation drift (read-only, advisory)",
        source="translation-drift.yml",
        paths=[
            # Meme perimetre que le declencheur retire, plus le workflow
            # lui-meme (une revision qui touche le filtre doit rejouer le
            # garde, convention des gardes voisins).
            "MyIA.AI.Notebooks/**/*.ipynb",
            "translations/**",
            "scripts/translation/**",
            ".github/workflows/translation-drift.yml",
        ],
        argv=[
            "python", "scripts/translation/check_translation_sync.py",
            "translations", "--check", "--repo-root", ".",
            # `--no-json` : le rapport JSON pese environ 857 Ko pour 2537
            # anomalies, et le resume du check-run est coupe vers 60 Ko. Le
            # JSON occupe la place entiere du resume et ecrase les lignes de
            # signal (REMPLISSAGE, DRIFT DETECTE) : le garde affichait « OK »
            # sans jamais nommer le drift. Le signal stderr reste integral.
            "--no-json",
        ],
        blocking=False,          # ADVISORY : le drift est signale, jamais bloque
        absorbed=True,
    ),
]


# TRANCHE 45 (#22209, garde bloquant) -- renumérotée à la fusion de main : 42, 43 et 44 sont pris par #25510 (voie rapide/lente).
# Absorption du Notebook plan-loss gate (#14532).
# gate (#14532, workflow notebook-plan-loss-gate.yml). Complement
# structurel de TRANCHE4 md-content-loss : axe PLAN (disparition de
# sections) vs axe VOLUME (perte de prose intra-cellulaire). Semantique
# conservee EXACTE (boucle d'origine du workflow) :
#   - rc=1 par carnet (LOST_SECTION / STRUCTURE_DRIFT non arbitres) =
#     finding bloquant, le moteur rend 1 ;
#   - rc=2 par carnet (illisible) = WARNING (warn_rc), pas un rouge -- la
#     boucle d'origine les comptait sans echouer ;
#   - anti-auto-desarmement AGREGE (reserve ai-01 c.28 sur #8656,
#     transposee #14532) : si CHAQUE carnet tente etait illisible, le gate
#     n'a rien analyse et ne peut pas certifier l'integrite du plan ->
#     `fail_on_all_warn` rend 1, exactement comme le `exit 1` du workflow ;
#   - carnet supprime par la PR : le moteur filtre les chemins inexistants
#     avant l'iteration, meme skip que `[ -f "$nb" ] || continue` ;
#   - marqueur d'arbitrage `plan-loss: section assumee -- ...` : le body
#     vivant de la PR est promu dans l'env PLAN_LOSS_PR_BODY par l'etape
#     « Body live » d'always-on-guards.yml (meme canal que
#     MD_CONTENT_LOSS_PR_BODY, cf. la promotion X="${PR_BODY:-$X}") ; le
#     detecteur le lit nativement (priorite --pr-body > env).
# `--base {base_ref}` = origin/<branche>, comme BASE="origin/$base_ref"
# de la boucle d'origine (le workflow faisait git diff --name-only
# "$BASE"...HEAD puis appelait le detecteur par carnet avec --base "$BASE").
# `pre_argv` : la suite pytest du detecteur (28 tests) est le controle par
# faux negatif (lecon #11685/#12817, meme convention que TRANCHE39) -- un
# detecteur qui ne prouve pas qu'il tire est indiscernable d'un detecteur
# debranche.
# Limite documentee (meme limite que TRANCHE4, #22331/#22333) : `edited`
# est deliberement absent des types pull_request d'always-on-guards.yml.
# Le declencheur d'origine n'etait pas decoratif -- #20260
# (`e43677ef895`) l'avait ajoute expres pour #20256, ou l'auteur qui
# posait son marqueur apres le dernier push laissait le check rouge
# jusqu'a un push sans rapport. La voie de levee SANS push reste le REJEU
# du job : l'etape « Body live » relit le corps par API a l'execution, et
# ce PR_BODY-la alimente PLAN_LOSS_PR_BODY a l'export. Un marqueur ajoute
# apres le dernier push est donc pris en compte des le rejeu, sans commit
# ni push ; seule la reevaluation AUTOMATIQUE sur edition seule est
# perdue.
# ---------------------------------------------------------------------------
TRANCHE45: list[Guard] = [
    Guard(
        name="No notebook plan loss in changed notebooks",
        source="notebook-plan-loss-gate.yml",
        # Sans filtre, comme le declencheur d'origine (contrat
        # check_absorbed_path_parity : un `pull_request` sans filtre exige un
        # registre sans filtre). C'est aussi le choix de conception du
        # workflow absorbe : « PAS de paths: ici : un seul evenement manquant
        # = la garde ne protege rien » (auto-couverture #14391/#14429 -- une
        # PR qui ne touche que le workflow ou le detecteur re-evalue la
        # garde). La PORTEE de l'analyse reste le perimetre notebooks via
        # `iterate_paths` ; une PR sans carnet change rend le no-op rc=0 du
        # moteur (« iterates_paths vide »), equivalent exact du « No
        # notebooks changed -- clean. » de la boucle d'origine.
        paths=[],
        pre_argv=[
            "python", "-m", "pytest", "-q",
            "scripts/notebook_tools/tests/test_detect_notebook_plan_loss.py",
        ],
        argv=[
            "python", "scripts/notebook_tools/detect_notebook_plan_loss.py",
            "--base", "{base_ref}", "--check", "{changed_paths}",
        ],
        blocking=True,
        needs_base=True,
        iterates_paths=True,
        iterate_paths=["MyIA.AI.Notebooks/**/*.ipynb"],
        absorbed=True,
        warn_rc=(2,),
        fail_on_all_warn=True,
    ),
]


# ---------------------------------------------------------------------------
# TRANCHE 46 d'absorption (#25510, T-A/3) -- perte de volume de RENDU d'un
# carnet (#11656).
#
# LE NOM EST CELUI DU CHECK-RUN RENDU. Le job source porte
# `name: "Render volume delta (#11656 advisory)"` : le registre adopte ce
# nom mot pour mot, comme l'exige le controle positif d'identite
# (`check_absorbed_check_run_identity.py`).
#
# LE SOURCE N'A PLUS DE DECLENCHEUR `pull_request`. Le workflow
# `render-volume-delta-advisory.yml` ne Declenche plus que sur `schedule`
# (18 03 * * *, balayage nocturne) et `workflow_dispatch` (#12817 a retire
# le declencheur PR, trop lourd : un clone par PR). L'absorption n'ajoute
# donc rien au couverture de la source -- elle porte la MESURE a l'instant
# ou la PR est ouverte, la ou le balayage nocturne ne verrait la perte
# qu'apres le merge. Il n'y a donc RIEN a comparer pour l'organe de parite
# de couverture (`check_absorbed_path_parity.py`) : la source n'a plus de
# `pull_request` a retirer.
#
# SEMANTIQUE CONSERVEE, point par point :
#   - base : le MERGE-BASE (`git merge-base origin/main HEAD`), jamais
#     `origin/main` deux-points -- sur une branche en retard, le
#     deux-points inclut les evolutions de main hors PR et fait signaler
#     des pertes que la PR n'a pas causees (c.357-L1) ;
#   - abstention : merge-base introuvable -> on s'abstient EN LE DISAIT,
#     jamais de repli silencieux ;
#   - perimetre : les carnets modifies ou renommes entre la base et la
#     tete (`--diff-filter=MR -M50%`), plafond 50.
#
# CE QUE CETTE TRANCHE AJOUTE (ecarts assumes, declares) :
#   - le VERDICT CIBLE est un finding `LOST_MIME` de famille `image` (le
#     cas #26032 : une PNG de 40 Ko disparue de la cellule 10, PR gate
#     vert). Les autres kinds sont rapportes sans faire echouer la garde ;
#   - l'abstention et l'erreur structurelle rendent rc=2, classe en
#     `warn_rc` : le check-run est NEUTRE (« incident »), donc visible et
#     non bloquant. La source sortait en 0 avec un simple `::warning` --
#     un abstention lu « OK » dans un check-run est un vert muet ;
#   - le cas multi-carnets : la source passait la liste des carnets a un
#     outil dont l'argument positionnel est UNIQUE -- argparse echouait
#     des le second carnet, le JSON restait illisible, et le commentaire
#     affichait « rien de perdu » sur une PR qui en avait change
#     plusieurs. L'adaptateur mesure chaque carnet dans le meme
#     processus.
#
# `blocking=False` : la source est un ADVISORY (elle ecrit un commentaire
# PR et ne gate rien). L'etape 3 du plan (#25510) fera passer ce finding
# en bloquant, sur la mesure de l'etape 2 (census des PRs de carnet
# ouvertes qui portent un `LOST_MIME` image).
# ---------------------------------------------------------------------------
TRANCHE46: list[Guard] = [
    Guard(
        name="Render volume delta (#11656 advisory)",
        source="render-volume-delta-advisory.yml",
        paths=[
            # Les actifs d'abord : la mesure porte sur les carnets.
            "MyIA.AI.Notebooks/**/*.ipynb",
            # L'organe de la mesure (appele, jamais reecrit) et
            # l'adaptateur qui l'appelle.
            "scripts/notebook_tools/check_render_volume_delta.py",
            "scripts/ci/run_render_volume_guard.py",
            # Le workflow source : une revision qui le touche rejoue le
            # garde (convention des gardes voisins).
            ".github/workflows/render-volume-delta-advisory.yml",
        ],
        argv=[
            # `--base-ref {base_ref}` porte le BORNAGE : l'organe de
            # bornage des gardes absorbées (`check_absorbed_argv_scope.py`)
            # voit le jeton explicite et la valeur `{base_ref}` -- la base
            # vient de la lane, elle n'est pas en dur.
            "python", "scripts/ci/run_render_volume_guard.py",
            "--base-ref", "{base_ref}",
        ],
        blocking=False,          # ADVISORY (etape 1) : signale, jamais bloque
        needs_base=True,         # le runner garantit origin/<base_ref>
        diff_bounded=True,       # verdict base vs tete : bornage par la PR
        absorbed=True,
        # rc=2 : abstention (merge-base introuvable) ou erreur
        # structurelle. Classe NEUTRE (« incident »), jamais un vert.
        warn_rc=(2,),
    ),
]

# ---------------------------------------------------------------------------
# TRANCHE 47 (#26690) -- code de notebook non commente
#
# Demande user, verbatim, en commentaire de PR le 2026-11-15 :
#   #26607 « le code est non commente et tres difficile a lire. Le CI devrait
#            le rejeter sur ces deux bases. »
#   #26616 « code non commente et tres dur a lire. Il nous faut un organe
#            contre ca. »
#
# BLOQUANT, et non advisory : le user demande le rejet, pas un signalement.
# Un garde qui n'a jamais bloque est decoratif, et c'est exactement ce qu'il
# denonce.
#
# Le stock de `main` ne rougit personne : le garde est borne au diff (l'argv
# porte `--diff {base_ref}`, vu par l'heuristique du picker, donc pas de
# `diff_bounded` a declarer en plus) et ne juge que les cellules AJOUTEES ou
# MODIFIEES par la PR. Mesure du 2026-11-15 sur `main` a `ffdfd724e3f` :
# 1988 cellules signalees dans 723 carnets sur 23531 cellules de code (8,4 %),
# mediane 1 a 2 cellules par carnet -- jamais imputees a une PR qui ne les
# touche pas.
#
# LA LANGUE DU NOYAU PORTE LA MESURE. Une premiere version comptait `#`
# partout : 4490 cellules, dont 2703 C# sur 4092 -- or le C# ne commente pas
# avec `#`. Ce n'etaient pas des defauts de lisibilite. Le compteur suit
# desormais le kernelspec : `//` et `/* */` en C#, `--` et `/- -/` en Lean,
# chaines masquees dans les deux cas. Resultat mesure : 1988 cellules, dont
# 331 C# (8,1 % du C# au lieu de 66 %) et 3 Lean.
#
# Controles sur les deux PRs fondatrices, `--diff origin/main` a leur tete :
#   #26607 -> 3 cellules, toutes dans le jumeau C# NEUF ; les 5 cellules
#             Python deja fautives sur `main` ne sont pas imputees ;
#   #26616 -> 3 cellules, dont la cellule Python de 75 lignes a 0 commentaire
#             que le user citait nominativement.
# ---------------------------------------------------------------------------
TRANCHE47: list[Guard] = [
    Guard(
        name="Uncommented code (#26690)",
        source=FAST_LANE_NATIVE,
        paths=[
            "**.ipynb",
            "scripts/notebook_tools/check_uncommented_code.py",
            "scripts/notebook_tools/tests/test_check_uncommented_code.py",
            "scripts/ci/fast_lane.py",
            "scripts/ci/fast_lane_registry.py",
        ],
        # Le detecteur prouve qu'il tire avant de rendre un vert (#11685).
        pre_argv=[
            "python", "-m", "pytest", "-q",
            "scripts/notebook_tools/tests/test_check_uncommented_code.py",
        ],
        argv=[
            "python", "scripts/notebook_tools/check_uncommented_code.py",
            "--diff", "{base_ref}",
        ],
        blocking=True,
        needs_base=True,
        absorbed=True,
        # rc=2 : erreur d'invocation (carnet illisible). Incident, jamais un
        # vert silencieux.
        warn_rc=(2,),
    ),
]

# TRANCHE 48 (#26782) : densite de commentaires du code des carnets.
# Concerns user #26607/#26616 (via #26613) : « le code est non commente et
# tres difficile a lire. Le CI devrait le rejeter ». Deux axes :
#  - axe 1 BLOQUANT : ratchet base-vs-PR. Un carnet AJOUTE >= 40 lignes de
#    code sous 5 % de densite rougit ; un carnet MODIFIE qui passe sous 5 %
#    rougit ; le stock de main n'est jamais juge (un carnet deja sous le
#    seuil a la base reste ALREADY_BELOW, dette §I, jamais rouge).
#  - axe 2 ADVISORY : lisibilite (lignes > 120 caracteres, blocs > 60
#    lignes sans commentaire, identifiants d'une lettre hors indices de
#    boucle). Rapporte, jamais bloquant.
# Garde natif ne dans la voie rapide : aucun workflow unitaire a retirer.
# Numerotation : TRANCHE47 etait le numero de branche ; main l'a pris pour
# l'organe #26690 (PR #26694) -- renumerote 48 au conflit, organes distincts.
TRANCHE48: list[Guard] = [
    Guard(
        name="Comment-density ratchet (base vs PR)",
        source=FAST_LANE_NATIVE,
        paths=[
            "**.ipynb",
            "scripts/notebook_tools/check_code_comment_density.py",
            "scripts/notebook_tools/tests/test_check_code_comment_density.py",
            "scripts/notebook_tools/tests/fixtures/z3_20_csharp_26613_sources_only.nb.json",
        ],
        pre_argv=[
            # Pre-controle (lecon #11685/#12817) : un detecteur qui ne peut
            # pas prouver qu'il tire est indiscernable d'un detecteur
            # debranche.
            "python", "scripts/notebook_tools/check_code_comment_density.py",
            "--self-test",
        ],
        argv=[
            "python", "scripts/notebook_tools/check_code_comment_density.py",
            "{base_ref}",
        ],
        blocking=True,          # axe 1 : le gate exige par le Concern user
        needs_base=True,        # le runner garantit origin/<base_ref>
        diff_bounded=True,      # verdict base vs tete : le stock n'est pas juge
        absorbed=True,
    ),
    Guard(
        name="Comment-density readability (advisory)",
        source=FAST_LANE_NATIVE,
        paths=[
            "**.ipynb",
            "scripts/notebook_tools/check_code_comment_density.py",
            "scripts/notebook_tools/tests/test_check_code_comment_density.py",
            "scripts/notebook_tools/tests/fixtures/z3_20_csharp_26613_sources_only.nb.json",
        ],
        pre_argv=[
            "python", "scripts/notebook_tools/check_code_comment_density.py",
            "--self-test",
        ],
        argv=[
            "python", "scripts/notebook_tools/check_code_comment_density.py",
            "--readability", "{base_ref}",
        ],
        blocking=False,         # axe 2 : advisory, signale jamais bloque
        needs_base=True,
        diff_bounded=True,
        absorbed=True,
    ),
]

# ---------------------------------------------------------------------------
# TRANCHE 53 -- contrat des carnets Rust (#27098, pli 3 de l'Epic Origami
# #26510, point 5).
#
# Un carnet Rust s'execute sous `evcxr`, un kernel Jupyter qui COMPILE chaque
# cellule. Trois contraintes en decoulent, chacune avec un cout deja mesure
# (`docs/reference/kernels-runtime.md` § Rust) :
#
#  1. le `:dep` se declare dans la PREMIERE cellule de code -- un `:dep` plus
#     bas recompile tout et efface les variables typees des cellules
#     precedentes ;
#  2. C.1 : `panic!`, `unimplemented!()`, `todo!()`, `unreachable!()` sont les
#     equivalents Rust de `raise NotImplementedError` -- `audit_c1_c3.py` ne
#     connait que les motifs Python, la classe Rust passait donc sans
#     temoin ;
#  3. C.2 : chaque cellule de code porte un `execution_count`. L'absence
#     d'`outputs` n'est PAS un finding (une cellule de declarations
#     n'affiche rien sous evcxr).
#
# L'organe ne juge que les carnets Rust (suffixe canonique `-Rust` ou
# kernelspec `rust`) et ne se prononce pas sur les autres : la garde ne peut
# pas rougir un carnet Python qui n'a rien a voir avec la classe.
#
# `diff_bounded=True` : le verdict porte sur les carnets TOUCHES par la PR
# (delta base-vs-head), jamais sur le stock de `main` -- un carnet Rust
# ancien reste visible sans bloquer la PR qui ne le touche pas.
# `warn_rc=(2,)` : rc=2 de l'organe, c'est l'instrument en panne (carnet
# illisible, diff illisible) -- jamais un vert muet, jamais un rouge forge.
# `absorbed=True` : mesure sur la tete `b82151be9cd58` de `main` -- le diff
# ne touche aucun carnet Rust, donc le garde ne rougit aucune PR par dette
# heritee.
#
# Cette tranche est ecrite AVANT la 51 (et non a la fin du fichier) : les
# tranches ajoutees recemment se suivent au meme endroit, et deux PRs qui
# ajoutent chacune une tranche se marchent dessus. Ici les hunks sont
# eloignes, donc les deux PRs fusionnent sans conflit.
# ---------------------------------------------------------------------------
TRANCHE53: list[Guard] = [
    Guard(
        name="Rust notebook contract (:dep head, C.1, C.2)",
        source=FAST_LANE_NATIVE,
        paths=[
            "MyIA.AI.Notebooks/**/*-Rust.ipynb",
            "scripts/notebook_tools/check_rust_notebook_contract.py",
            "scripts/notebook_tools/tests/test_check_rust_notebook_contract.py",
            "scripts/ci/fast_lane.py",
            "scripts/ci/fast_lane_registry.py",
        ],
        argv=[
            "python", "scripts/notebook_tools/check_rust_notebook_contract.py",
            "--diff", "{base_ref}...HEAD",
        ],
        blocking=True,
        needs_base=True,
        diff_bounded=True,
        warn_rc=(2,),
        absorbed=True,
    ),
]

# ---------------------------------------------------------------------------
# TRANCHE 51 -- banniere NuGet Interactive dans les sorties des carnets
# (#26932).
#
# Garde NATIF : aucun workflow d'origine. L'organe
# `scripts/notebook_tools/strip_machine_paths.py` reconnait la banniere
# .NET Interactive `Loading extensions from `<chemin absolu>/...`` que le
# kernel REINJECTE a chaque execution -- une fuite de type A (le chemin du
# cache NuGet de la machine). Tant que seul le hook pre-commit
# `strip-dotnet-nuget-ext` la voyait, une lane sans hook laissait la classe
# entrer sur `main` sans temoin : aucune jambe CI ne la regardait.
#
# Le garde est BLOQUANT et porte sur les carnets TOUCHES par la PR
# (`iterate_paths` = les `.ipynb` modifies) : l'organe sort rc=1 des qu'un
# carnet touche porte la banniere. Un carnet qui la porte deja sur la base
# et la garde apres le PR est donc rouge : c'est voulu -- la classe ne se
# propage plus, et le remede est une commande deterministe
# (`strip_machine_paths.py --apply`).
#
# `warn_rc=(2,)` : rc=2 de l'organe, c'est le chemin absent ou illisible (le
# carnet supprime par la PR) -- il ne doit pas rougir une PR pour un fichier
# que la PR elle-meme a retire.
#
# La jambe repo-wide (`--scan-all --check`) n'est pas encore cablee : elle
# exige que `main` soit propre, donc que tous les carnets de la classe
# aient ete traites -- deux sont encore occupes par des PR ouvertes d'autres
# lanes (#26635, #26349, #25262).
#
# Cette tranche est ecrite AVANT la 49 (et non a la fin du fichier) : les
# tranches ajoutees recemment se suivent au meme endroit, et deux PRs qui
# ajoutent chacune une tranche se marchent dessus. Ici les hunks sont
# eloignes, donc les deux PRs fusionnent sans conflit.
# ---------------------------------------------------------------------------
TRANCHE51: list[Guard] = [
    Guard(
        name="No machine-path leak (NuGet banner) in changed notebooks",
        source=FAST_LANE_NATIVE,
        paths=[
            "MyIA.AI.Notebooks/**/*.ipynb",
            "scripts/notebook_tools/strip_machine_paths.py",
        ],
        iterate_paths=["MyIA.AI.Notebooks/**/*.ipynb"],
        argv=[
            "python", "scripts/notebook_tools/strip_machine_paths.py",
            "--scan", "{changed_paths}", "--check",
        ],
        blocking=True,
        iterates_paths=True,
        absorbed=True,
        warn_rc=(2,),
    ),
]

# ---------------------------------------------------------------------------
# TRANCHE 49 -- SVG emis seulement en text/html (#26783).
#
# Garde NATIF : aucun workflow d'origine. L'organe
# `scripts/notebook_tools/detect_svg_html_only.py` flagge toute sortie
# `display_data`/`execute_result` dont le mime bundle contient un `<svg>` en
# `text/html` mais NI `image/svg+xml` NI `image/png` : le SVG n'a alors aucune
# representation que toute surface de rendu affiche (viewer GitHub, rich diff
# de PR, nbviewer, VS Code, exports HTML ne sanitizent pas `text/html`
# pareil). Les quatre detecteurs SVG existants jugent la GEOMETRIE du SVG
# emis, pas son type MIME : cette classe leur est invisible par construction.
#
# Calibration census sur main (mesure firsthand, worktree b8bc690d) :
# 198 sorties html-only dans 87 carnets -- exactement les chiffres de
# l'issue. Controle positif reel : la tete de #26613 rend 4/4 (cellules
# 13/20/25/28 de Z3-20 C#). Controle negatif : tout bundle doubled
# `image/svg+xml` ou `image/png` est exempte (15 tests pytest + self-test
# embarque en pre-controle).
#
# Pourquoi ADVISORY et non bloquant (ecart ASSUMI avec le body de l'issue,
# qui demandait bloquant) : l'etape 0 de #26783 -- capture du rendu GitHub
# par un agent qui voit, DOM cross-checke -- a REFUTE l'invisibilite sur la
# surface blob/viewer pour les DEUX carnets tests (4 SVG rendus a 776x349
# sur la tete de #26613, 6 sur Infer-07 main) ; la surface Files changed est
# restee inobservable en sonde anonyme (diffs .ipynb bloques a « Loading »).
# Brancher un gate BLOQUANT sur un defaut dont la manifestation visuelle
# n'est pas demontree est interdit (gate-fp). Une capture AUTHENTIFIEE de
# Files changed montrant le SVG absent fait basculer le garde en bloquant :
# `blocking=True` sur ce garde, un commit d'une ligne. Clause de l'issue :
# « Si l'un des deux s'affiche, le critere se raffine avant tout code » --
# les deux s'affichent.
#
# `needs_base=True` + ratchet autonome : l'organe fait lui-meme son diff
# merge-base...HEAD et ne juge que les AJOUTS (cle (cell_id, sha1 du
# payload)) -- le stock de main n'est pas juge, contrat de l'issue. Un
# carnet NOUVEAU compte toutes ses occurrences comme ajouts. Meme forme
# moteur que TRANCHE11 (source-collapse) : self-test en pre-controle, argv
# positionnel `{base_ref}`.
# ---------------------------------------------------------------------------
TRANCHE49: list[Guard] = [
    Guard(
        name="SVG html-only ratchet (base vs PR, advisory)",
        source=FAST_LANE_NATIVE,
        paths=[
            "**.ipynb",
            "scripts/notebook_tools/detect_svg_html_only.py",
            "scripts/notebook_tools/tests/test_detect_svg_html_only.py",
            "scripts/ci/fast_lane.py",
            "scripts/ci/fast_lane_registry.py",
        ],
        pre_argv=[
            "python", "scripts/notebook_tools/detect_svg_html_only.py",
            "--self-test",
        ],
        argv=[
            "python", "scripts/notebook_tools/detect_svg_html_only.py",
            "{base_ref}",
        ],
        blocking=False,
        needs_base=True,
        diff_bounded=True,
        absorbed=True,
    ),
    # #26979 : le SVG IMPRIME EN TEXTE (sortie `stream`) au lieu d'etre
    # rendu. Meme famille que le garde du dessus -- un ratchet base-vs-PR
    # natif de la voie rapide, advisory d'abord, self-test en pre-argv.
    # On ajoute le garde AU TRANCHE 49 plutot que dans une tranche 52
    # neuve : les tranches s'ajoutent toutes au meme endroit du registre et
    # de l'agregat du moteur, et deux PRs qui en ajoutent chacune une se
    # marchent dessus au merge (lecon mesuree le 16/11/2026). Ici, l'ajout
    # est a plus de vingt lignes du point d'insertion des autres tranches :
    # les fusions sortiront propres.
    Guard(
        name="Rich output as text ratchet (base vs PR, advisory)",
        source=FAST_LANE_NATIVE,
        paths=[
            "**.ipynb",
            "scripts/notebook_tools/check_rich_output_as_text.py",
            "scripts/notebook_tools/tests/test_check_rich_output_as_text.py",
            "scripts/ci/fast_lane.py",
            "scripts/ci/fast_lane_registry.py",
        ],
        pre_argv=[
            "python", "scripts/notebook_tools/check_rich_output_as_text.py",
            "--self-test",
        ],
        argv=[
            "python", "scripts/notebook_tools/check_rich_output_as_text.py",
            "{base_ref}",
        ],
        blocking=False,
        needs_base=True,
        diff_bounded=True,
        absorbed=True,
    ),
]


# ---------------------------------------------------------------------------
# TRANCHE50 -- enrich-quality base-vs-PR : le geste d'AVANT-PUSH (#26973).
#
# Mesure #25692 : trois liens relatifs casses par une profondeur de chemin de
# trop, decouverts SEULEMENT par la CI -- la logique du gate
# `enrich-quality-gate.yml` vivait dans le YAML du workflow, donc aucun
# auteur ne pouvait la rejouer avant de pousser. L'organe
# `scripts/notebook_tools/enrich_quality_delta.py` sort cette logique du YAML
# (en REUSANT `enrich_quality_ci.py` et `filter_pr_introduced_notebooks.py`),
# et ce garde la fait tourner dans la voie rapide comme en local.
#
# Caractere ADVISORY, et c'est un choix mesure :
#   - le workflow d'origine reste l'autorite BLOQUANTE du gate -- ce garde
#     observe, il ne double pas un blocage ;
#   - la voie rapide, dans le job « Always-on guards », ne passe pas le body
#     de la PR a ses gardes (`ctx["pr_body_file"]` n'est peuple que par le
#     job `--effects`) : sans le canal `ENRICH_QUALITY_PR_BODY`, les marqueurs
#     `enrich-quality: reecriture assumee` (#17744) seraient ignores, et une
#     reecriture ANNONCEE serait comptee comme une regression -- un faux
#     positif. Un garde bloquant qui peut rougir a tort n'est pas un garde ;
#   - l'absorption (le workflow d'origine cesse de declencher, ce garde
#     devient l'unique emetteur bloquant) est une tranche ulterieure : elle
#     exige de prouver l'egalite des deux canaux de body, pas seulement
#     l'egalite des verdicts.
#
# En LOCAL, le meme organe est le geste d'avant-push : il rend 1 sur une
# regression, ce que la voie rapide en ombre ne fait pas (un garde advisory
# ne peut pas rougir le job).
# ---------------------------------------------------------------------------
TRANCHE50: list[Guard] = [
    Guard(
        name="Enrich-quality regression (base vs PR, advisory)",
        source=FAST_LANE_NATIVE,
        paths=[
            "**.ipynb",
            "scripts/notebook_tools/enrich_quality_delta.py",
            "scripts/notebook_tools/enrich_quality_ci.py",
            "scripts/notebook_tools/scan_enrich_quality.py",
            "scripts/ci/filter_pr_introduced_notebooks.py",
        ],
        pre_argv=[
            "python", "scripts/notebook_tools/enrich_quality_delta.py",
            "--self-test",
        ],
        argv=[
            "python", "scripts/notebook_tools/enrich_quality_delta.py",
            "--base-ref", "{base_ref}",
        ],
        blocking=False,
        needs_base=True,
        diff_bounded=True,
        absorbed=False,
    ),
]

# ---------------------------------------------------------------------------
# TOPLEVEL_SERIES_GUARDS -- garde des dossiers de premier niveau sous
# `MyIA.AI.Notebooks/` (#27141, decision du mainteneur #27092 du 17/11).
#
# Le critere d'eparpillement est le PREMIER NIVEAU : une serie soeur se range
# dans un rayon ou sous un hub, elle ne s'ajoute pas a la racine. Le gel
# diffuse sur les dashboards n'a pas suffi : la regle avait besoin d'un
# controle qui la porte. Ce garde est ce controle.
#
# L'organe compare les dossiers de premier niveau TOUCHES par le diff
# (`--diff-filter=AR` : ajouts et renommages) a la liste d'autorisation
# versionnee (`scripts/ci/toplevel_series_allowlist.txt`).
#
# Forme : delta base-vs-head, bloquant. rc=1 = un dossier de premier niveau
# nouveau et non autorise (le dossier est nomme, avec le renvoi vers #27092) ;
# rc=2 = l'instrument est en panne (diff illisible, liste introuvable) --
# `warn_rc=(2,)` le rend neutre au check-run, titre distinct, NON silencieux
# (forme hr-substitution-guard, #17941) : une panne ne vaut jamais un quitus.
#
# `absorbed=True` : mesure sur la tete `b82151be9cd58` de `main` --
# `--diff origin/main...HEAD` rend rc=0 (aucun dossier de premier niveau
# ajoute), donc l'absorption ne rougit aucune PR par dette heritee. Les deux
# controles sont mesures dans le body de la PR #27181 :
#   - POSITIF : `origin/main...b3578f9b018e2` (l'etat `CodingTheory/` de la
#     branche de #27128) -> rc=1, `MyIA.AI.Notebooks/CodingTheory/` nomme ;
#   - NEGATIF : `b82151be9cd58^..b82151be9cd58` (#27140, deplacement de
#     `Symmetry/` vers `GenAI/Image/05-History/`) -> rc=0.
#
# NOM : la liste est NOMMEE, pas numerotee. Pendant que cette branche etait
# ouverte, `#27233` a fusionne sur `main` une AUTRE garde sous le nom
# `TRANCHE52` (prose<->sorties). Deux gardes distinctes ne peuvent pas porter
# le meme numero : l'import homonyme aurait masque l'une des deux SANS
# erreur visible (la seconde import ecrase la premiere, et la concatenation
# des listes n'en garderait qu'une). Le nom porte l'issue (#27141) au lieu
# d'un compteur de file -- meme forme que `RISK_KERNEL_GUARDS` (#24698).
# ---------------------------------------------------------------------------
TOPLEVEL_SERIES_GUARDS: list[Guard] = [
    Guard(
        name="toplevel-series-guard",
        source=FAST_LANE_NATIVE,
        paths=[
            "MyIA.AI.Notebooks/**",
            "scripts/ci/check_toplevel_series.py",
            "scripts/ci/toplevel_series_allowlist.txt",
            "scripts/ci/tests/test_check_toplevel_series.py",
            "scripts/ci/fast_lane.py",
            "scripts/ci/fast_lane_registry.py",
        ],
        argv=[
            "python", "scripts/ci/check_toplevel_series.py",
            "--diff", "{base_ref}...HEAD",
        ],
        blocking=True,
        needs_base=True,
        diff_bounded=True,
        warn_rc=(2,),
        absorbed=True,
    ),
]


# ---------------------------------------------------------------------------
# RISK_KERNEL_GUARDS (#24698, garde bloquant) -- copies du noyau de risque. Le noyau
# (plafond, stop ATR, coupe-circuit) vit dans projects/RiskKernel/risk_kernel.py ;
# QuantConnect n'important que les fichiers du projet, chaque strategie qui
# l'utilise en porte une copie identique. La garde rougit sur une copie qui
# derive (COPY_DRIFT) ou un projet qui importe le noyau sans copie (COPY_MISSING,
# sinon echec a Initialize() sur QC Cloud). Meme forme que TRANCHE41.
# ---------------------------------------------------------------------------
RISK_KERNEL_GUARDS: list[Guard] = [
    Guard(
        name="risk-kernel-copies-guard",
        source=FAST_LANE_NATIVE,
        paths=[
            "MyIA.AI.Notebooks/QuantConnect/projects/**/*.py",
            "scripts/quantconnect/check_risk_kernel_copies.py",
            "scripts/quantconnect/tests/test_check_risk_kernel_copies.py",
            "scripts/ci/fast_lane.py",
            "scripts/ci/fast_lane_registry.py",
        ],
        argv=[
            "python", "scripts/quantconnect/check_risk_kernel_copies.py",
        ],
        blocking=True,
        absorbed=True,
    ),
]


# ---------------------------------------------------------------------------
# TRANCHE52 -- prose<->sorties : nombres de mesure cites vs sorties commitees
# (#27231, reserve 1 de la review NanoClaw sur PR #27206).
#
# Cas fondateur mesure : la prose de lecture d'ICT-38 citait les valeurs d'un
# run antérieur NON COMMITE (0.0742 / 0.1953) pendant que la sortie commitee
# rendait d'autres mesures (0.0859 / 0.2109) -- invisible a toutes les gardes
# existantes : le contenu existe, la sortie existe, seule la CORRESPONDANCE
# entre les deux manque (check_prose_quantitative_claims vise les COMPTEURS
# d'artefacts, check_output_collapse la PERTE de volume).
#
# Caractere ADVISORY, voie WARN tracee par #8053/#15901 : un detecteur neuf
# commence advisory, la promotion suit la fournee de remediation (plan Q162 d
# dans le body de la PR porteuse). Calibration mesuree :
#   - 0 finding sur ICT-35 (reference FP-zero, 25 citations verifiees) ;
#   - 0 finding sur ICT-38 au head de #27206 (post-fix, 19 citations) ;
#   - 8 findings sur ICT-38 pre-fix (origin/main) : le defaut fondateur tire.
# Ratchet ligne : seules les lignes de prose NOUVELLES (absentes de la base)
# sont re-litigees -- le stock pre-existant releve du sweep --all, jamais du
# rouge d'une PR.
# ---------------------------------------------------------------------------
TRANCHE52: list[Guard] = [
    Guard(
        name="Prose-numbers vs outputs ratchet (base vs PR, advisory)",
        source=FAST_LANE_NATIVE,
        paths=[
            "MyIA.AI.Notebooks/**/*.ipynb",
            "scripts/notebook_tools/check_prose_output_numbers.py",
            "scripts/notebook_tools/tests/test_check_prose_output_numbers.py",
        ],
        pre_argv=[
            "python", "scripts/notebook_tools/check_prose_output_numbers.py",
            "--self-test",
        ],
        argv=[
            "python", "scripts/notebook_tools/check_prose_output_numbers.py",
            "{base_ref}",
        ],
        blocking=False,
        needs_base=True,
        diff_bounded=True,
        absorbed=False,
    ),
]

# ---------------------------------------------------------------------------
# TRANCHE 54 -- bloc « Verifiez votre comprehension » sans reponse (#27611).
#
# Garde NATIF, tranche propre : il n'absorbe aucun workflow d'origine, et il
# ferme une CLASSE de defaut (le bloc pedagogique qui porte les questions doit
# porter les reponses).
#
# Defaut ferme : le mainteneur a pose sur la PR #27049 (commentaire
# 6943057003) la constatation que le bloc « Verifiez votre comprehension »
# porte la meilleure valeur pedagogique d'un carnet -- mais seulement si les
# reponses sont la. Les exercices, eux, restent volontairement sans reponse.
# Le premier recensement etait trop large : il comptait les blocs « Exercices »
# et surestimait la dette.
#
# Forme moteur : scan global ABSOLU (aucune base, aucun delta) -- l'organe
# liste, par serie, les carnets dont le bloc canonique ne porte pas de
# reponse repliee. Meme contrat que le garde « Link-label agreement »
# (TRANCHE 12) : le verdict est absolu, il ne peut donc pas heriter de la
# base, et le carve-out advisory s'impose.
#
# Caractere ADVISORY : la dette mesuree sur main est de 150 carnets (panel
# par serie dans le body de #27611) ; demarrer en bloquant rougirait des PRs
# sans rapport. L'organe publie le signal, il ne confisque pas le merge ; la
# promotion suit la fournee de remediation, plan Q162 d dans le body de la PR
# porteuse.
# ---------------------------------------------------------------------------
TRANCHE54: list[Guard] = [
    Guard(
        name="End-block answers (per-notebook, advisory)",
        source=FAST_LANE_NATIVE,
        paths=[
            "MyIA.AI.Notebooks/**/*.ipynb",
            "scripts/notebook_tools/check_end_block_answers.py",
            "scripts/notebook_tools/tests/test_check_end_block_answers.py",
            "scripts/ci/fast_lane.py",
            "scripts/ci/fast_lane_registry.py",
        ],
        pre_argv=[
            "python", "scripts/notebook_tools/check_end_block_answers.py",
            "--self-test",
        ],
        argv=[
            "python", "scripts/notebook_tools/check_end_block_answers.py",
            "--fail",
        ],
        blocking=False,  # advisory : signale le bloc sans reponse, ne rougit jamais
        absorbed=True,
    ),
]

# ---------------------------------------------------------------------------
# TRANCHE 55 -- garde extraction-orphelins (#13902).
#
# Garde NATIF, tranche propre. Elle ferme la feuille demandee par le dispatch
# c0023 sur le contrat de maintenance des sous-modules : « le controle qui
# empeche l'extraction d'orphaniser un carnet consommateur ». Une PR qui
# supprime ou deplace un fichier ne doit laisser AUCUN consommateur pendouillant
# (lien de navigation mort, cle de baseline dans le vide, reference quarto).
#
# Incident fondateur mesure : #27119 -- le deplacement 17b-17f a laisse
# pendre la baseline de densite pedagogique, le README Actuariat, un doc
# curriculum et un deck de slides, repares a la main dans un commit de
# rattrapage ; le controle positif de l'organe sur la tete pre-fix retrouve
# ces quatre-la PLUS les orphelins que le rattrapage manuel avait manques
# (README de serie, liens croises 16j/22, _quarto.yml, actuariat.json).
#
# Forme moteur : DELTA strictement borne au diff (base...head). Une PR qui ne
# supprime rien sort immediatement (rc=0, ~0,5 s) ; une PR qui supprime
# pres electionne les candidats par `git grep -F` sur les basenames (suffixe
# commun de toutes les formes d'aiguille), puis resout les formes par
# consommateur. Le verdict ne peut pas heriter d'un rouge de la base.
#
# Exclusions mesurees : artefacts regeneres par l'automatisation au merge
# (COURSE_CATALOG.generated.*, CURRICULUM.generated.ttl -- cron catalogue ;
# translations/ -- flux de regeneration #27538).
#
# Pre-controle pre_argv : self-test du moteur sans depot (lecon #11685/#12817,
# pattern TRANCHE54) -- un detecteur qui ne prouve pas qu'il tire est
# indiscernable d'un detecteur debranche.
# ---------------------------------------------------------------------------
TRANCHE55: list[Guard] = [
    Guard(
        name="Extraction orphans (base vs PR)",
        source=FAST_LANE_NATIVE,
        # paths vide : la garde tourne TOUJOURS -- une suppression ou un
        # deplacement compte quel que soit le dossier touche, et le declencheur
        # ne peut pas se reduire a des globs d'actifs. Le cout est borne par
        # la sortie immediate quand le diff ne supprime rien (~0,5 s).
        pre_argv=[
            "python", "scripts/ci/check_extraction_orphans.py",
            "--self-test",
        ],
        argv=[
            "python", "scripts/ci/check_extraction_orphans.py",
            "--base", "{base_ref}", "--head", "HEAD",
        ],
        blocking=True,
        needs_base=True,
        diff_bounded=True,
        absorbed=True,
    ),
]
