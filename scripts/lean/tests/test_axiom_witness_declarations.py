"""Commandes temoins `#print axioms` : l'organe qui les trouve, le moteur qui
les sonde (#29362).

L'enumeration de `check_axioms` ne voit que ce qu'un module DECLARE. Une
commande `#print axioms` n'est ni une declaration ni un `sorry`, donc elle
n'a jamais tourne dans la porte CI : mesure fondatrice sur `differential_lean`
(3 commandes par frere, 0 declaration) et `differential_poincare_lean` (1),
puis la meme forme mesuree sur `sensitivity`/`kls` (`Check`, 7 et 5),
`busybeaver` (4), `covering` (2) et `compression` (27 par frere) -- la ou la
commande nomme une declaration que le module n'a pas lui-meme declaree.

Ce fichier fixe les deux primitives pures et le contrat de `check_axioms` :

  - les pins portees par la source du module s'AJOUTENT a l'enumeration, et
    une pin que le module ne porte pas n'est PAS sondee sur lui (elle ne
    resoudrait rien : chaque sonde est `import <module>`) ;
  - un module temoin (0 declaration, N commandes) sonde ses N commandes, et
    ne tombe donc plus dans `empty_reason` ;
  - une commande ecrite courte sous `open` est reconnue par sa forme
    qualifiee (seule forme qui resout apres un `import` nu) ;
  - `witness_declarations` + `declarations` est refuse : `declarations` est
    une liste fermee (#21298), un supplement n'y a pas de sens.

Lean n'est pas dans la boucle : `_organ_run` est remplace et le snippet stdin
RELLEMENT construit est relu -- c'est lui qui prouve que la commande part.
"""

from __future__ import annotations

import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[3]
AGENT_TESTS = (
    REPO_ROOT / "MyIA.AI.Notebooks" / "SymbolicAI" / "Lean" / "agent_tests"
)
sys.path.insert(0, str(AGENT_TESTS))

import lean_server  # noqa: E402


def _lake(root: Path, files: dict[str, str],
          source_only: tuple[str, ...] = ()) -> Path:
    """Un lac jouet. Les fichiers compiles recoivent leur olean, ceux de
    ``source_only`` n'en ont aucun (le cas ``Check.lean`` : hors globs de la
    lib, donc jamais construit -- #29546)."""
    lake = root / "fake_lake"
    lake.mkdir(parents=True)
    (lake / "lakefile.lean").write_text(
        "import Lake\nopen Lake DSL\n", encoding="utf-8")
    for name, body in files.items():
        path = lake / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(body, encoding="utf-8")
        if not name.endswith(".lean") or name in source_only:
            continue
        olean = (lake / ".lake" / "build" / "lib" / "lean"
                 / (name[:-len(".lean")] + ".olean"))
        olean.parent.mkdir(parents=True, exist_ok=True)
        olean.write_bytes(b"")
    return lake


def _verifier(monkeypatch, lake: Path, snippet_sink: dict) -> "lean_server.LeanVerifier":
    """Un verificateur dont l'organe Lean est remplace par une capture du
    snippet stdin. Le snippet est la seule chose qui prouve qu'une commande
    a ete envoyee a Lean."""

    def fake_organ_run(project, cmd_args, timeout, stdin_file=None):
        snippet_sink["cmd_args"] = list(cmd_args)
        snippet_sink["stdin_file"] = stdin_file
        if stdin_file is not None:
            snippet_sink["snippet"] = Path(stdin_file).read_text(encoding="utf-8")
        snippet_sink["project"] = project
        # La sonde reelle imprime son marqueur de debut (T2, #29828) ; une
        # sortie qui ne le porte pas est refusee fail-closed. Le faux organe
        # rend donc ce que le vrai rend, verdict COMPRIS : depuis la garde P3
        # (revue Hermes #32060), un run stdin rc 0 dont la fenetre ne porte
        # AUCUNE ligne de verdict est refuse (`axiom_probe_no_verdict_line`)
        # au lieu de ressembler a une preuve sans axiome. Ce faux declenche
        # donc un verdict par commande demandee, sinon il mesure l'angle mort
        # au lieu du chemin nominal qu'il pretend tester.
        verdicts = []
        for line in (snippet_sink.get("snippet") or "").splitlines():
            if not line.startswith("#print axioms "):
                continue
            name = line[len("#print axioms "):]
            verdicts.append(f"'{name}' does not depend on any axioms")
        return 0, f"{lean_server.AXIOM_PROBE_BEGIN}\n" + "\n".join(verdicts), ""

    monkeypatch.setattr(lean_server, "_organ_run", fake_organ_run)
    verifier = lean_server.LeanVerifier()
    verifier.project_dir = str(lake)
    return verifier


def _file_verifier(monkeypatch, lake: Path, sink: dict,
                   output: str) -> "lean_server.LeanVerifier":
    """Un verificateur dont l'organe Lean est remplace par la SORTIE que Lean
    rendrait sur le fichier temoin.

    C'est la seule chose qui prouve qu'une pin a ete MESUREE : le fichier
    s'execute tel quel, donc la capture dit ce que Lean a reellement imprime
    -- pas ce que l'analyseur textuel du source compte (#29546, garde R1).
    """

    def fake_organ_run(project, cmd_args, timeout, stdin_file=None):
        sink["cmd_args"] = list(cmd_args)
        sink["stdin_file"] = stdin_file
        sink["project"] = project
        return 0, output, ""

    monkeypatch.setattr(lean_server, "_organ_run", fake_organ_run)
    verifier = lean_server.LeanVerifier()
    verifier.project_dir = str(lake)
    return verifier


# ---------------------------------------------------------------------------
# Primitives pures
# ---------------------------------------------------------------------------

def test_les_noms_de_verdict_supportent_la_liste_repliee() -> None:
    """Une liste d'axiomes plus longue que la colonne d'impression de Lean se
    replie sur des lignes de suite QUI NE REPETENT PAS le prefixe
    ``'name' depends on axioms:`` (mesure #8738 sur knot_lean, noms
    ``native_decide``) -- la forme que le verrou de longueur dit explicitement.
    Le nom doit quand meme etre reconnu : le confondre avec « non mesure »
    serait un FAUX ROUGE sur un module sain, l'unique chose qu'une garde ne
    doit jamais faire."""
    wrapped = (
        "'Foo.long_decl' depends on axioms: [propext, Classical.choice,\n"
        "Quot.sound, Foo._native.native_decide.ax_1_1,\n"
        "Foo._native.native_decide.ax_2_2]\n"
        "'Foo.short_decl' does not depend on any axioms\n"
    )
    assert lean_server.axiom_verdict_names(wrapped) == [
        "Foo.long_decl", "Foo.short_decl"]
    # Un warning positionne entre les deux verdicts n'est pas un nom.
    noisy = (
        "Check.lean:2:0: warning: using 'exit' to interrupt Lean\n"
        "'KLS.thick_mono' does not depend on any axioms\n"
    )
    assert lean_server.axiom_verdict_names(noisy) == ["KLS.thick_mono"]


def test_la_relation_de_nom_mesuree_est_symetrique() -> None:
    """La relation de nom doit reconnaitre la pin dans les DEUX formes : la
    pin qualifiee quand Lean imprime resolu (egalite), la pin ecrite courte
    quand Lean imprime qualifie (suffixe pointe dans l'autre sens). Les deux
    cas sont sains ; un seul sens lirait une pin MESUREE comme non mesuree."""
    assert lean_server.declaration_named_by("KLS.thick_Icc", ["KLS.thick_Icc"])
    assert lean_server.declaration_named_by(
        "thick_Icc", ["KLS.thick_Icc"]), (
        "pin ecrite courte, verdict qualifie : meme declaration")
    assert lean_server.declaration_named_by(
        "KLS.thick_Icc", ["thick_Icc"]), (
        "pin qualifiee, verdict resolu court : meme declaration")
    assert not lean_server.declaration_named_by(
        "KLS.thick_Icc", ["KLS.thick_Icc_2"])
    assert not lean_server.declaration_named_by(
        "KLS.thick_Icc", ["Other.thick_Icc"])


def test_le_texte_ignore_la_prose_et_deduplique() -> None:
    """Une commande citee en commentaire n'est pas une commande, et un nom
    repete n'est sonde qu'une fois."""
    text = (
        "-- prose : la commande `#print axioms Foo.bar` est citee\n"
        "/-- Exemple de docstring :\n"
        "#print axioms Foo.bar\n"
        "-/\n"
        "#print axioms Real.one\n"
        "#print axioms Real.one\n"
        "#print axioms Foo.bar\n"
    )
    assert lean_server.print_axioms_commands_in_text(text) == [
        "Real.one", "Foo.bar"]


def test_le_texte_garde_la_forme_ecrite() -> None:
    """Un nom court sous `open` reste court : l'organe ne devine pas le
    namespace, c'est l'appelant qui tient la forme qualifiee."""
    text = "open DifferentialGeometry\n#print axioms Topology.poincare_conjecture\n"
    assert lean_server.print_axioms_commands_in_text(text) == [
        "Topology.poincare_conjecture"]


def test_une_source_absente_ne_porte_aucune_commande(tmp_path: Path) -> None:
    lake = _lake(tmp_path, {"Alpha.lean": "-- vide\n"})
    assert lean_server.print_axioms_commands(lake, "Absent") == []


def test_les_pins_sont_reconnues_exactement_ou_par_suffixe() -> None:
    """Forme exacte ou forme qualifiee d'un nom ecrit court ; l'ordre des
    declarations est preserve et une commande non nommee ne ramene rien."""
    commands = ["open_short", "Topology.poincare_conjecture"]
    declarations = [
        "DifferentialGeometry.Topology.poincare_conjecture",
        "Other.x",
        "open_short",
    ]
    assert lean_server.declarations_named_by_commands(
        commands, declarations) == [
        "DifferentialGeometry.Topology.poincare_conjecture",
        "open_short",
    ]
    assert lean_server.declarations_named_by_commands(
        ["not_in_the_list"], declarations) == []


# ---------------------------------------------------------------------------
# Contrat de check_axioms
# ---------------------------------------------------------------------------

def test_les_pins_s_ajoutent_a_l_enumeration(
        tmp_path: Path, monkeypatch) -> None:
    """Un module qui declare garde son audit COMPLET, et gagne la commande
    temoin qu'il porte. Une pin qu'il ne porte pas n'est pas sondee sur lui."""
    lake = _lake(tmp_path, {
        "Alpha.lean": (
            "theorem alpha : True := trivial\n"
            "#print axioms Witness.theorem\n"
        ),
        "Beta.lean": "-- sans commande\n",
    })
    sink: dict = {}
    verifier = _verifier(monkeypatch, lake, sink)

    result = verifier.check_axioms(
        "Alpha",
        whitelist=["propext"],
        fail_on_sorry=False,
        witness_declarations=["Witness.theorem", "NotCarried.other"],
    )

    assert "alpha" in result["declarations"], result["declarations"]
    assert "Witness.theorem" in result["declarations"], result["declarations"]
    assert "NotCarried.other" not in result["declarations"], (
        "une pin absente de la source du module ne doit pas y etre sondee : "
        "elle ne resoudrait rien (chaque sonde est `import <module>`)")
    assert result["witness_declarations"] == ["Witness.theorem"]
    assert "#print axioms Witness.theorem" in sink["snippet"]
    assert "#print axioms NotCarried.other" not in sink["snippet"]

    # Le module qui ne porte rien n'est pas touche : ni soude, ni prive de
    # son enumeration.
    result_beta = verifier.check_axioms(
        "Beta", whitelist=["propext"], fail_on_sorry=False,
        witness_declarations=["Witness.theorem"],
    )
    assert result_beta["witness_declarations"] == []
    assert result_beta["declarations"] == []


def test_un_module_temoin_sonde_ses_commandes(
        tmp_path: Path, monkeypatch) -> None:
    """Le cas mesure (#29362) : 0 declaration, N commandes. Avant le correctif
    le module tombait dans `declaration_free_module` et ses commandes ne
    partaient jamais. Elles partent maintenant, sous leur forme qualifiee --
    le snippet porte `import <module>` + la commande, comme la porte."""
    lake = _lake(tmp_path, {
        "Poincare.lean": (
            "import Mathlib\n"
            "open DifferentialGeometry\n"
            "#print axioms Topology.poincare_conjecture\n"
        ),
    })
    sink: dict = {}
    verifier = _verifier(monkeypatch, lake, sink)
    pin = "DifferentialGeometry.Topology.poincare_conjecture"

    result = verifier.check_axioms(
        "Poincare", whitelist=["propext"], fail_on_sorry=False,
        witness_declarations=[pin],
    )

    assert result["declarations"] == [pin], result
    assert result["witness_declarations"] == [pin]
    assert "empty_reason" not in result, result
    assert result["success"] is True
    assert sink["snippet"].splitlines() == [
        "import Poincare",
        f'#eval IO.println "{lean_server.AXIOM_PROBE_BEGIN}"',
        f"#print axioms {pin}"], sink["snippet"]


def test_un_fichier_temoin_hors_globs_est_execute_comme_fichier(
        tmp_path: Path, monkeypatch) -> None:
    """#29546 : `Check.lean` des lacs `kls` et `sensitivity` est HORS des globs
    de la lib -- `lake build` ne le compile pas, donc il n'a pas d'olean et
    `import Check` ne resout rien (mesure CI : `<stdin>:1:0: error: unknown
    module prefix 'Check'`, `build_failed_returncode_1`). La sonde doit alors
    executer LE FICHIER, exactement comme le carnet (`lake env lean
    Check.lean`) : ses commandes `#print axioms` sont la surface a gater."""
    lake = _lake(tmp_path, {
        "Check.lean": (
            "import KLS.Defs\n"
            "#print axioms KLS.thick_Icc\n"
        ),
        "KLS/Defs.lean": "theorem thick_Icc : True := trivial\n",
    }, source_only=("Check.lean",))
    sink: dict = {}
    verifier = _file_verifier(
        monkeypatch, lake, sink,
        output="'KLS.thick_Icc' does not depend on any axioms\n")

    result = verifier.check_axioms(
        "Check", whitelist=["propext"], fail_on_sorry=True,
        witness_declarations=["KLS.thick_Icc"],
    )

    assert result["declarations"] == ["KLS.thick_Icc"], result
    assert result["witness_declarations"] == ["KLS.thick_Icc"], result
    assert result["witness_measured"] == ["KLS.thick_Icc"], result
    # La PREUVE est la commande envoyee a Lean : le fichier, pas un snippet.
    assert sink["cmd_args"] == ["lake", "env", "lean", "Check.lean"], sink
    assert result["witness_probe_file"], result
    assert sink["stdin_file"] is None, (
        "le fichier temoin s'execute tel quel : aucun snippet `import "
        "<module>` ne part, c'est lui qui ne resout pas")
    assert "snippet" not in sink, sink
    assert result["success"] is True, result
    assert "error" not in result, result


def test_une_pin_portee_mais_non_mesuree_est_rouge(
        tmp_path: Path, monkeypatch) -> None:
    """Garde R1 (#29546, reserve P3 de la revue NanoClaw) : en mode fichier,
    une pin portee n'est pas une pin mesuree. Le trou est reel et mesure
    firsthand sur Lean 4.32.1 : un `#exit` au-dessus de la commande laisse le
    process sortir en 0 avec le warning `using 'exit' to interrupt Lean` et
    AUCUNE ligne de verdict -- la commande que l'analyseur textuel compte
    n'est jamais arrivee a Lean. Sans la garde, ce fichier serait « portee,
    rc 0, jamais mesuree, VERTE ». Elle doit etre rouge, et le champ `error`
    doit nommer la pin."""
    lake = _lake(tmp_path, {
        "Check.lean": (
            "import KLS.Defs\n"
            "#exit\n"
            "#print axioms KLS.thick_Icc\n"
            "#print axioms KLS.thick_mono\n"
        ),
        "KLS/Defs.lean": "theorem thick_Icc : True := trivial\n",
    }, source_only=("Check.lean",))
    sink: dict = {}
    # La capture que Lean rend VRAIMENT sur ce fichier : le warning de
    # l'exit, un verdict pour LA SECONDE commande, rien pour la premiere.
    verifier = _file_verifier(
        monkeypatch, lake, sink,
        output=(
            "Check.lean:2:0: warning: using 'exit' to interrupt Lean\n"
            "'KLS.thick_mono' does not depend on any axioms\n"))

    result = verifier.check_axioms(
        "Check", whitelist=["propext"], fail_on_sorry=True,
        witness_declarations=["KLS.thick_Icc", "KLS.thick_mono"],
    )

    assert result["success"] is False, result
    assert result["error"], result
    assert "witness_pin_unmeasured" in result["error"], result["error"]
    assert "KLS.thick_Icc" in result["error"], result["error"]
    assert result["witness_unmeasured"] == ["KLS.thick_Icc"], result
    assert result["witness_measured"] == ["KLS.thick_mono"], result
    # Ce qui a tourne reste dit : la partie mesuree ne disparait pas derriere
    # le FAIL, c'est le trou qui est nomme.
    assert result["axioms"] == [], result
    # Controle negatif de la garde elle-meme : la sortie COMPLETE (deux
    # verdicts) doit rester verte -- la garde ne rouspite pas sur un fichier
    # sain.
    verifier_sain = _file_verifier(
        monkeypatch, lake, sink,
        output=(
            "'KLS.thick_Icc' does not depend on any axioms\n"
            "'KLS.thick_mono' does not depend on any axioms\n"))
    result_sain = verifier_sain.check_axioms(
        "Check", whitelist=["propext"], fail_on_sorry=True,
        witness_declarations=["KLS.thick_Icc", "KLS.thick_mono"],
    )
    assert result_sain["success"] is True, result_sain
    assert "error" not in result_sain, result_sain


def test_un_verdict_avec_position_ou_axiomes_mesure_sa_pin(
        tmp_path: Path, monkeypatch) -> None:
    """La garde reconnait les DEUX formes du verdict sain (`does not depend on
    any axioms` aussi bien que `depends on axioms: [...]` -- une declaration
    sans axiome n'est pas une pin non mesuree), et tolere un eventuel prefixe
    de position devant le nom : la capture reellement mesuree sur Lean 4.32.1
    n'en porte pas, mais un futur format ne doit pas rouvrir le trou en
    comptant une pin mesuree comme non mesuree."""
    lake = _lake(tmp_path, {
        "Check.lean": (
            "import KLS.Defs\n"
            "#print axioms KLS.thick_Icc\n"
            "#print axioms KLS.thick_mono\n"
        ),
        "KLS/Defs.lean": "theorem thick_Icc : True := trivial\n",
    }, source_only=("Check.lean",))
    sink: dict = {}
    verifier = _file_verifier(
        monkeypatch, lake, sink,
        output=(
            "Check.lean:2:0: info: 'KLS.thick_Icc' depends on axioms: "
            "[propext, Classical.choice, Quot.sound]\n"
            "Check.lean:3:0: info: 'KLS.thick_mono' does not depend on "
            "any axioms\n"))

    result = verifier.check_axioms(
        "Check", whitelist=["propext", "Classical.choice", "Quot.sound"],
        fail_on_sorry=True,
        witness_declarations=["KLS.thick_Icc", "KLS.thick_mono"],
    )

    assert result["success"] is True, result
    assert result["witness_measured"] == [
        "KLS.thick_Icc", "KLS.thick_mono"], result
    assert "error" not in result, result


def test_un_module_qui_declare_refuse_le_mode_fichier(
        tmp_path: Path, monkeypatch) -> None:
    """Garde R2 (#29546, reserve P3 de la revue NanoClaw) : l'absence
    d'olean est une INFERENCE, pas une preuve d'absence du graphe de build --
    un lac partiellement construit ou un `buildDir` personnalise donneraient
    la meme absence, et la sonde changerait alors de forme SANS FAIL pendant
    que les declarations enumerees du module ne seraient plus sondees du tout.
    Un module qui DECLARE garde donc la sonde `import <module>` : elle echoue
    bruyamment (`unknown module prefix`) si le module n'est pas construit,
    elle ne change pas la forme de la porte en silence."""
    lake = _lake(tmp_path, {
        "Mixed.lean": (
            "namespace Mixed\n"
            "theorem mixed_decl : True := trivial\n"
            "end Mixed\n"
            "#print axioms Mixed.mixed_decl\n"
        ),
    }, source_only=("Mixed.lean",))
    sink: dict = {}
    verifier = _verifier(monkeypatch, lake, sink)

    result = verifier.check_axioms(
        "Mixed", whitelist=["propext"], fail_on_sorry=True,
        witness_declarations=["Mixed.mixed_decl"],
    )

    # Le module declare : la sonde reste la sonde historique `import`, meme
    # sans olean -- la preuve est la commande envoyee a Lean.
    assert sink["cmd_args"] == ["lake", "env", "lean", "--stdin"], sink
    assert result["witness_probe_file"] is None, result
    assert result["declarations"] == ["Mixed.mixed_decl"], result
    assert sink["snippet"].splitlines() == [
        "import Mixed",
        f'#eval IO.println "{lean_server.AXIOM_PROBE_BEGIN}"',
        "#print axioms Mixed.mixed_decl"], sink["snippet"]


def test_un_module_compile_garde_la_sonde_stdin(
        tmp_path: Path, monkeypatch) -> None:
    """La bascule ne vaut que pour un module SANS olean : un module construit
    garde la sonde historique (`import <module>` + commandes), sinon la porte
    changerait de forme sur tous les lacs deja verts."""
    lake = _lake(tmp_path, {
        "Poincare.lean": (
            "import Mathlib\n"
            "#print axioms Topology.poincare_conjecture\n"
        ),
    })
    sink: dict = {}
    verifier = _verifier(monkeypatch, lake, sink)

    result = verifier.check_axioms(
        "Poincare", whitelist=["propext"], fail_on_sorry=False,
        witness_declarations=["Topology.poincare_conjecture"],
    )

    assert sink["cmd_args"] == ["lake", "env", "lean", "--stdin"], sink
    assert sink["snippet"].startswith("import Poincare\n"), sink["snippet"]
    assert result["witness_probe_file"] is None, result


def test_sans_pin_le_comportement_historique_est_inchange(
        tmp_path: Path, monkeypatch) -> None:
    lake = _lake(tmp_path, {
        "Alpha.lean": "theorem alpha : True := trivial\n",
    })
    sink: dict = {}
    verifier = _verifier(monkeypatch, lake, sink)

    result = verifier.check_axioms("Alpha", whitelist=["propext"])

    assert result["declarations"] == ["alpha"], result
    assert result["witness_declarations"] == []
    assert sink["snippet"].splitlines() == [
        "import Alpha",
        f'#eval IO.println "{lean_server.AXIOM_PROBE_BEGIN}"',
        "#print axioms alpha"], sink["snippet"]


def test_witness_declarations_refuse_une_liste_fermee(tmp_path: Path) -> None:
    lake = _lake(tmp_path, {"Alpha.lean": "theorem alpha : True := trivial\n"})
    verifier = lean_server.LeanVerifier()
    verifier.project_dir = str(lake)
    with pytest.raises(ValueError, match="liste FERMEE|declarations"):
        verifier.check_axioms(
            "Alpha", declarations=["alpha"],
            witness_declarations=["Witness.theorem"])
