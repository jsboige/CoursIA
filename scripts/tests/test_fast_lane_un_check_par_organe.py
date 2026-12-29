"""Un organe, un check : le registre de la voie rapide ne porte pas deux fois le meme travail.

Le defaut, mesure (#33796). Trois organes absorbaient DEUX fois le meme
travail, sous deux noms de check-run differents -- six check-runs pour trois
verdicts :

| organe | nom natif (tranches 32 et 50) | nom absorbe (tranche 61) |
|---|---|---|
| `scripts/ci/check_twin_attestation_orphans.py` | `twin-attestation-orphan-guard` | `Twin attestation orphan gate (#27969)` |
| `scripts/notebook_tools/check_twin_index_collisions.py` | `twin-index-collision-guard` | `Twin index collision gate (#23208)` |
| `scripts/notebook_tools/enrich_quality_delta.py` | `Enrich-quality regression (base vs PR, advisory)` | `No enrich-quality regression in changed notebooks` |

Les deux lectures n'etaient pas interchangeables, et c'est ce qui rend la
suppression d'un nom justifiable :

- **la porte d'index** : la garde absorbee interroge les revendications des PR
  ouvertes (`--pr {pr_number}` -> `twin_open_claims.py`), c'est-a-dire la course
  entre deux PRs paralleles qui prennent le meme ordinal -- une classe de
  defaut que l'invocation native ne voyait pas du tout ;
- **les attestations orphelines** : la porte absorbee lit le rapport JSON AVANT
  le code de sortie ; un rapport illisible (rc 2 sur une attestation malformee)
  est un ROUGE, alors que l'invocation native (`--gate` seul, `warn_rc: [2]`)
  repliait ce meme cas en neutre ;
- **l'enrichissement** : la garde absorbee lit le corps de la PR
  (`--pr-body-file {pr_body_file}`) et excuse les reecritures ANNONCEES
  (`enrich-quality: reecriture assumee -- <notebook> : <raison>`) ; l'invocation
  native, sans corps, les comptait comme des regressions.

Le NOM compte autant que le verdict : la garde absorbee porte le nom du job
d'origine, a l'octet pres -- c'est la cle du portail (`scripts/pr_gate.py`) et
des organes qui lisent les noms de checks. Les noms natifs etaient des noms que
personne n'attendait.

Ce fichier met le contrat sous test :

1. un organe porte UNE garde, sauf mode declare (table `MODES_DECLARES` : deux
   portes qui jugent deux directions du meme detecteur -- bloquante et avis,
   `--all` et `--delta`... chaque entree nomme le mode qui distingue les portes) ;
2. les trois noms retires ne sont plus des noms de check-run ;
3. rien dans la CI (les organes de `scripts/`, les workflows) n'attend encore ces
   noms-la : une porte qui les reclamerait rendrait un check fantome.

Controle positif : la fonction de detection est mise sous test sur une source
SYNTHETIQUE qui porte le defaut -- un detecteur qui n'a jamais vu son defaut ne
prouve rien.
"""
from __future__ import annotations

import sys
from collections import defaultdict
from pathlib import Path

CI_DIR = Path(__file__).resolve().parents[1] / "ci"
REPO_ROOT = Path(__file__).resolve().parents[2]
REGISTRE = CI_DIR / "fast_lane_registry.py"

sys.path.insert(0, str(CI_DIR))
import fast_lane_registry as reg  # noqa: E402
from fast_lane_registry import Guard  # noqa: E402

# Les sept portes de `scripts/ci/run_absorbed_gate.py` sont des portes dont la
# logique vivait dans le shell du workflow d'origine : l'organe reellement
# interroge n'est pas le script, c'est la sous-commande. La table les resout ;
# une sous-commande inconnue est NOTEE telle quelle (elle reste un organe a part
# entiere plutot que d'etre silencieusement absorbee par une autre).
ORGANES_PAR_SOUS_COMMANDE = {
    "twin-attestation-orphan": "scripts/ci/check_twin_attestation_orphans.py",
    "twin-index-collision": "scripts/notebook_tools/check_twin_index_collisions.py",
    "new-notebook-ids": "scripts/ci/check_new_notebook_ids.py",
    "kernel-drift": "scripts/notebook_tools/check_kernel_drift.py",
    "math-render": "scripts/notebook_tools/check_math_render.py",
    # Ces deux-la sont portees par le script lui-meme (le plafond de 150
    # caracteres et le balayage C.2 y sont ecrits) : l'organe EST le script.
    "twin-attestation-name": "scripts/ci/run_absorbed_gate.py:twin-attestation-name",
    "notebook-structure": "scripts/ci/run_absorbed_gate.py:notebook-structure",
}

# Les noms retires le 23/12/2026 (#33796). Un nom qui revient dans le registre
# ferait renaître un check fantome ; un script qui les cite ferait dependre une
# porte d'un check qui n'existe plus.
NOMS_RETIRES = (
    "twin-index-collision-guard",
    "twin-attestation-orphan-guard",
    "Enrich-quality regression (base vs PR, advisory)",
)

# Les portes legitimement multiples d'un meme organe : chacune est distinguee
# par un mode (une option qui change le VERDICT, pas la cible). L'entree vide
# designe la porte qui joue le mode par defaut de l'organe.
MODES_DECLARES = {
    "scripts/check_arxiv_attributions.py": (("--strict",), ("--detect",)),
    "scripts/lean/check_lean_derived_pages.py": (("--generateur-casse",), ("--advisory",)),
    "scripts/notebook_tools/cell_order_ci.py": ((), ("--severity",)),
    "scripts/notebook_tools/check_code_comment_density.py": ((), ("--readability",)),
    "scripts/notebook_tools/check_prose_walls.py": (("--all",), ("--delta",)),
    "scripts/notebook_tools/check_slot_reservation.py": ((), ("--accretion-only",)),
}


def organe_de(garde: Guard) -> str | None:
    """L'organe reellement interroge par une garde, ou None si elle n'en interroge aucun.

    Une garde dont l'`argv` ne nomme pas de script Python n'a pas d'organe
    identifie : elle est ignoree (elle ne peut pas doubler une autre garde).
    """
    argv = garde.argv
    if len(argv) < 2 or not argv[1].endswith(".py"):
        return None
    if argv[1].endswith("run_absorbed_gate.py"):
        if len(argv) < 3:
            return None
        return ORGANES_PAR_SOUS_COMMANDE.get(
            argv[2], "scripts/ci/run_absorbed_gate.py:%s" % argv[2])
    return argv[1]


def gardes_du_registre() -> list[Guard]:
    """Toutes les gardes du registre, quelle que soit leur tranche.

    Le meme parcours que `check_absorbed_check_run_identity.py` : on enumere
    `vars(registry)` et on garde chaque liste dont chaque item est un `Guard`.
    Une tranche ajoutee plus tard est automatiquement couverte.
    """
    gardes: list[Guard] = []
    for valeur in vars(reg).values():
        if (isinstance(valeur, list) and valeur
                and all(isinstance(item, Guard) for item in valeur)):
            gardes.extend(valeur)
    return gardes


def violations(gardes: list[Guard],
               modes: dict[str, tuple[tuple[str, ...], ...]]) -> list[str]:
    """Les organnes portes par plus d'une garde sans mode qui les distingue.

    Fonction pure (source en entree, violations en sortie) : elle est mise sous
    test sur une source synthetique qui porte le defaut.
    """
    par_organe: dict[str, list[Guard]] = defaultdict(list)
    for garde in gardes:
        organe = organe_de(garde)
        if organe:
            par_organe[organe].append(garde)
    trouvees: list[str] = []
    for organe, portes in sorted(par_organe.items()):
        if len(portes) == 1:
            continue
        if organe not in modes:
            trouvees.append(
                "%s est porte par %d gardes sans mode declare : %s"
                % (organe, len(portes), ", ".join(sorted(p.name for p in portes))))
            continue
        signatures = sorted(
            tuple(sorted(flag for mode in modes[organe] for flag in mode
                         if flag in p.argv))
            for p in portes)
        attendu = sorted(tuple(sorted(mode)) for mode in modes[organe])
        if signatures != attendu:
            trouvees.append(
                "%s : signatures de mode %s, attendu %s"
                % (organe, signatures, attendu))
    return trouvees


def _garde(nom: str, argv: list[str]) -> Guard:
    return Guard(name=nom, argv=argv, source=reg.FAST_LANE_NATIVE)


# --- controle positif : la detection voit le defaut qu'elle doit voir -------

def test_le_controle_positif_detecte_un_organe_double():
    """Le defaut reel, rejoue : un organe atteint par deux routes.

    C'est exactement la forme du defaut #33796 : l'organe_appele en direct et
    l'organe_appele par la sous-commande d'une porte absorbee.
    """
    gardes = [
        _garde("twin-index-collision-guard",
               ["python", "scripts/notebook_tools/check_twin_index_collisions.py",
                "--base", "{base_ref}", "--head", "HEAD", "--gate"]),
        _garde("Twin index collision gate (#23208)",
               ["python", "scripts/ci/run_absorbed_gate.py", "twin-index-collision",
                "--base", "{base_sha}", "--head", "{head_sha}"]),
    ]
    trouvees = violations(gardes, {})
    assert trouvees, "une source synthetique qui double l'organe doit etre signalee"
    assert "check_twin_index_collisions.py" in trouvees[0], trouvees


def test_le_controle_positive_ne_signale_pas_une_porte_unique():
    gardes = [_garde("seule", ["python", "scripts/notebook_tools/check_x.py"])]
    assert violations(gardes, {}) == []


# --- le contrat, sur le registre reel --------------------------------------

def test_un_organe_ne_porte_qu_un_seul_check():
    trouvees = violations(gardes_du_registre(), MODES_DECLARES)
    assert trouvees == [], "\n".join(trouvees)


def test_les_organes_ponduels_ne_portent_qu_une_seule_porte():
    for organe in ("scripts/ci/check_twin_attestation_orphans.py",
                   "scripts/notebook_tools/check_twin_index_collisions.py",
                   "scripts/notebook_tools/enrich_quality_delta.py"):
        portes = [g for g in gardes_du_registre() if organe_de(g) == organe]
        assert len(portes) == 1, (organe, [p.name for p in portes])


def test_les_noms_retires_ne_sont_plus_des_noms_de_check():
    noms = {g.name for g in gardes_du_registre()}
    for nom in NOMS_RETIRES:
        assert nom not in noms, nom


def test_nothing_dans_la_ci_nattend_encore_les_noms_retires():
    """La porte ne doit plus attendre un check qui n'existe plus.

    Portee : les organes de la CI (`scripts/`) et les workflows -- les deux
    endroits ou un nom de check peut etre attendu. Le fichier de test lui-meme
    est exclu (il cite les noms par necessite).
    """
    cibles: list[Path] = sorted(REPO_ROOT.glob("scripts/*.py"))
    cibles += sorted((REPO_ROOT / "scripts" / "ci").rglob("*.py"))
    cibles += sorted((REPO_ROOT / "scripts" / "ci" / "fast_lane_registry.d").glob("*.yaml"))
    cibles += sorted((REPO_ROOT / ".github" / "workflows").glob("*.yml"))
    moi = Path(__file__).resolve()
    for cible in cibles:
        if cible.resolve() == moi:
            continue
        texte = cible.read_text(encoding="utf-8", errors="replace")
        if cible.suffix in (".yaml", ".yml"):
            # Un COMMENTAIRE peut citer le nom retire : c'est la trace du
            # retrait. Seule une ligne executable ou declarative compte.
            texte = "\n".join(ligne for ligne in texte.splitlines()
                              if not ligne.lstrip().startswith("#"))
        for nom in NOMS_RETIRES:
            assert nom not in texte, "%s cite encore le nom retire %r" % (cible, nom)
