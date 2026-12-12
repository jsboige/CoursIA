"""Le manifeste des lacs : la cle `axiom-declarations` reste vraie (#29362).

La porte CI ne peut pas verifier qu'une pin correspond a quelque chose : une
pin est un nom de declaration, et un nom perime fait echouer la seule jambe du
lac -- sur un lac en `suspended-until-cached` (#29465), ce rouge n'est lu par
personne. Le manifeste doit donc rester vrai par construction, et c'est ce
fichier qui le tient :

  - une pin DOIT etre une commande `#print axioms` vivante dans la source du
    lac (nom qualifie tel que la source l'ecrit) -- une pin sans commande est
    une configuration morte ;
  - une cle de pin sans `axiom-target-modules` n'a aucun module cible : elle
    est inerte, donc interdite ;
  - les lacs epingles couvrent TOUTES leurs commandes : c'est la propriete
    qui rend le lac temoin reellement audite. Un lac epingle parce qu'il
    portait deja des commandes vivantes peut les ecrire en forme courte sous
    un `open` : la couverture se lit donc par la relation de nommage du step
    (`pin == commande`, ou `pin` finit par `.` + commande), avec une
    resolution unique cote manifeste ;
  - les lacs sans pin sont recenses (une ligne par lac, nombre de commandes
    non couvertes) et compares a un instantane : une hausse est une commande
    nouvelle qu'il faut epingler, ou un instantane a mettre a jour en
    connaissance de cause (voir l'issue de suivi #29546).

Le recensement lit les sources, jamais Lean : `_enumerate_module_declarations`
et `print_axioms_commands` sont de purs analyseurs. Il marche la flotte
entiere (~7 s), ce qui est le prix de la seule mesure qui vieillit bien.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(REPO_ROOT / "MyIA.AI.Notebooks" / "SymbolicAI" / "Lean" / "agent_tests"))
sys.path.insert(0, str(REPO_ROOT / "scripts" / "lean"))

import lean_server  # noqa: E402
from check_target_coverage import discover_modules, filter_i18n_siblings  # noqa: E402

MANIFEST = REPO_ROOT / "scripts" / "lean" / "ci_lakes.json"

# Lacs dont la couverture des commandes temoins est complete et verifiee ici.
# Les deux premiers viennent de #29362 ; les cinq suivants sont le reliquat
# declare de cette issue, epingle par #29546 (2026-12-09).
_COMPLETE_COVERAGE_LAKES = {
    "busybeaver",
    "compression",
    "covering",
    "differential",
    "differential_poincare",
    "kls",
    "sensitivity",
}

# Instantane du residu : commandes `#print axioms` vivantes qui nomment une
# declaration que leur module ne declare pas, dans les lacs gates SANS cle
# `axiom-declarations`. Vide depuis #29546 : les cinq lacs qui portaient le
# residu mesure le 2026-12-03 (busybeaver 4, compression 54, covering 2,
# kls 5, sensitivity 7) sont epingles, et leur couverture est verifiee par
# `test_les_lacs_epingles_couvrent_toutes_leurs_commandes`. Une entree qui
# reapparait est une commande nouvelle a epingler, ou un instantane a mettre
# a jour dans le meme commit que l'issue de suivi.
_UNPINNED_CENSUS: dict[str, int] = {}


def _manifest() -> dict:
    return json.loads(MANIFEST.read_text(encoding="utf-8"))


def _lakes() -> list:
    return _manifest()["lakes"]


def _gated_modules(lake: dict) -> list[str]:
    """Les modules que le step inspecte pour ce lac.

    Meme derivation que `axiom_check_step.py` : `'*'` = `discover_modules`,
    filtre i18n selon le drapeau ; une liste explicite est autoritaire. Une
    entree SANS `axiom-target-modules` n'a aucun module cible -- c'est ce qui
    rend une cle de pin inerte.
    """
    targets = lake.get("axiom-target-modules")
    if not targets:
        return []
    project = REPO_ROOT / lake["project-path"]
    if targets.strip() == "*":
        discovered = set(discover_modules(project, None))
        include = (str(lake.get("axiom-include-i18n-siblings", "")).strip().lower()
                   == "true")
        return sorted(discovered) if include else sorted(filter_i18n_siblings(discovered))
    return [m.strip() for m in targets.split(",") if m.strip()]


def _commands(project: Path, module: str) -> list[str]:
    return lean_server.print_axioms_commands(project, module)


def _pins(lake: dict) -> list[str]:
    return [d.strip() for d in lake.get("axiom-declarations", "").split(",")
            if d.strip()]


def test_aucune_pin_sans_modules_cibles() -> None:
    """`axiom-declarations` sans `axiom-target-modules` = cle morte : le step
    n'a aucun module a qui passer la pin, et le manifeste affirmerait une
    couverture qui n'existe pas."""
    pinned = [lake["lake"] for lake in _lakes() if _pins(lake)]
    assert pinned, "controle positif : au moins un lac porte la cle"
    for lake in _lakes():
        if _pins(lake):
            assert lake.get("axiom-target-modules"), (
                f"le lac '{lake['lake']}' epingle des declarations mais "
                "n'a aucun module cible : la cle est inerte")
            assert _gated_modules(lake), lake["lake"]


def test_chaque_pin_est_une_commande_vivante_du_lac() -> None:
    """Une pin qui ne correspond a aucune commande `#print axioms` de la
    source du lac est une configuration morte : le step la refuserait comme
    'portee par aucun module', et la jambe du lac rougirait sans que
    personne n'ait touche au Lean."""
    for lake in _lakes():
        pins = _pins(lake)
        if not pins:
            continue
        project = REPO_ROOT / lake["project-path"]
        commands: list[str] = []
        for module in _gated_modules(lake):
            commands.extend(_commands(project, module))
        carried = set(lean_server.declarations_named_by_commands(commands, pins))
        assert carried == set(pins), (
            f"lac '{lake['lake']}' : pin(s) sans commande vivante "
            f"{sorted(set(pins) - carried)}")


def _naming_pins(command: str, pins: list[str]) -> list[str]:
    """Les pins qui nomment `command` -- la relation du step, rejouee ici."""
    return [p for p in pins if p == command or p.endswith("." + command)]


def test_les_lacs_epingles_couvrent_toutes_leurs_commandes() -> None:
    """Chaque commande temoin de chaque source est couverte, sans pin morte.

    La couverture se lit par la relation de nommage du step (`pin ==
    commande`, ou `pin` finit par `.` + commande) : `differential` ecrit ses
    commandes qualifiees, `compression` les ecrit courtes sous un `open`, et
    exiger l'egalite litterale des deux ensembles ne mesurerait que la forme
    d'ecriture.

    Trois proprietes : (1) chaque commande est nommee par exactement une pin
    -- deux pins pour une commande seraient une ambiguite, zero une commande
    non auditee ; (2) une pin qui n'est pas la commande elle-meme resout a UNE
    declaration du lac (une pin qualifiee qui viserait la mauvaise
    declaration echouerait a l'execution) ; (3) aucune pin morte.
    """
    by_lake = {lake["lake"]: lake for lake in _lakes()}
    for name in sorted(_COMPLETE_COVERAGE_LAKES):
        lake = by_lake[name]
        project = REPO_ROOT / lake["project-path"]
        commands: list[str] = []
        declared: set[str] = set()
        for module in _gated_modules(lake):
            commands.extend(_commands(project, module))
            declared.update(
                lean_server._enumerate_module_declarations(project, module))
        pins = _pins(lake)
        assert commands, f"lac '{name}' : aucune commande (temoin perdu)"
        assert len(pins) == len(set(pins)), (
            f"lac '{name}' : pin repetee dans le manifeste")
        uncovered = [c for c in set(commands) if not _naming_pins(c, pins)]
        assert not uncovered, (
            f"lac '{name}' : commandes non epinglees {sorted(uncovered)}")
        dead = [p for p in pins
                if not any(p == c or p.endswith("." + c) for c in commands)]
        assert not dead, f"lac '{name}' : pins mortes {sorted(dead)}"
        for command in set(commands):
            matches = _naming_pins(command, pins)
            assert len(matches) == 1, (
                f"lac '{name}' : commande '{command}' nommee par "
                f"{sorted(matches)}")
            pin = matches[0]
            if pin == command:
                continue
            holders = sorted(d for d in declared
                             if d == pin or pin.endswith("." + d))
            assert len(holders) == 1, (
                f"lac '{name}' : pin '{pin}' (commande '{command}') ne "
                f"resout pas a une declaration unique du lac : {holders}")


def test_census_des_commandes_non_couvertes() -> None:
    """Recensement des lacs sans pin. Chaque nombre est une commande `#print
    axioms` vivante qui ne tournera jamais dans la porte -- l'angle mort de
    #29362, mesure et non suppose.

    Un ecart se traite dans cet ordre : (1) la commande est nouvelle ou le
    temoin vient d'apparaitre -> l'epingler (`axiom-declarations`) si son
    verdict d'axiome est connu ; (2) sinon, mettre a jour l'instantane **et**
    l'issue de suivi dans le meme commit, pour que la hausse reste un choix
    ecrit. Ne jamais faire taire le test sans l'un des deux : c'est le seul
    endroit ou le residu est compte.
    """
    census: dict[str, int] = {}
    for lake in _lakes():
        if not lake.get("axiom-target-modules") or _pins(lake):
            continue
        project = REPO_ROOT / lake["project-path"]
        assert project.is_dir(), f"lac '{lake['lake']}' : chemin absent {project}"
        count = 0
        for module in _gated_modules(lake):
            declared = set(lean_server._enumerate_module_declarations(project, module))
            count += len([c for c in _commands(project, module) if c not in declared])
        if count:
            census[lake["lake"]] = count
    assert census == _UNPINNED_CENSUS, (
        "residu des commandes temoins non couvertes :\n"
        f"  mesure  : {json.dumps(census, sort_keys=True)}\n"
        f"  attendu : {json.dumps(_UNPINNED_CENSUS, sort_keys=True)}\n"
        "Epingler les lacs nouveaux (cle `axiom-declarations`) ou mettre a "
        "jour l'instantane ET l'issue de suivi de #29546 dans le meme commit.")


@pytest.mark.parametrize("name", sorted(_COMPLETE_COVERAGE_LAKES))
def test_les_pins_de_la_pr_sont_portees_par_au_moins_un_module(name: str) -> None:
    """Le controle que le step fera a l'execution, refait ici sans Lean : une
    pin ecrite sur le manifeste doit etre portee par un module cible (sinon la
    jambe rougit sur une configuration morte)."""
    lake = {l["lake"]: l for l in _lakes()}[name]
    project = REPO_ROOT / lake["project-path"]
    pins = _pins(lake)
    carried: set[str] = set()
    for module in _gated_modules(lake):
        carried.update(lean_server.declarations_named_by_commands(
            _commands(project, module), pins))
    assert carried == set(pins), (
        f"lac '{name}' : pin(s) portee(s) par aucun module "
        f"{sorted(set(pins) - carried)}")
