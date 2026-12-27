#!/usr/bin/env python3
"""
Demo Manager for Lean-9 Multi-Agent Notebook.

Centralized tool for managing DEMO definitions and notebook cells.
Replaces: reorder_demos.py, reorganize_demos.py, update_demos_*.py, fix_demos_config.py

Commands:
    show        - Display current demo configuration
    update      - Rewrite the notebook cells whose text differs from the definitions
    reorder     - Preview a swap of two demos (nothing is written)

Usage (from MyIA.AI.Notebooks/SymbolicAI/Lean/):
    python scripts/demo_manager.py show
    python scripts/demo_manager.py update --dry-run
    python scripts/demo_manager.py update
    python scripts/demo_manager.py reorder 2 3
"""

import json
import sys
import argparse
from pathlib import Path
from typing import List, Dict, Any
from dataclasses import dataclass, field, asdict

from notebook_utils import MarkdownFormatter


# =============================================================================
# Configuration
# =============================================================================

NOTEBOOK_PATH = Path(__file__).parent.parent / "Lean-09-SK-Multi-Agents-Lean-Python.ipynb"

# Cells managed by this script, designated by their notebook cell id
CELL_IDS = {
    'intro': 'b57b2667',           # "## 4. Demonstrations Progressives"
    'demo1_md': 'c7418f4b',
    'demo1_code': 'c2cc114d',
    'demo2_md': 'aefd01c8',
    'demo2_code': '3c96ae2f',
    'demo3_md': 'ab8078b4',
    'demo3_code': '9462e65e',
    'demo4_md': 'e1fc5df4',
    'demo4_code': '2a68fd15',
    'comparison': '0d28276e',
}


# =============================================================================
# Demo Definitions
# =============================================================================

@dataclass
class DemoDefinition:
    """Definition of a single demo theorem."""
    num: int
    name: str
    theorem: str
    expected_iterations: int
    expected_lemmas: int
    complexity: str
    strategy: str
    md_title: str
    md_objective: str
    md_behavior: str
    short_theorem: str      # as written in the tables
    technique: str          # "Technique" column of the intro table
    progression: str        # line of "Progression pedagogique"
    label: str              # name in the final recap
    recap: str              # summary in the final recap
    md_reading: str = ""    # optional "Lecture de la sortie" paragraph

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


# Default demo definitions - edit these to change demos
# Texts are those of the notebook: `update --dry-run` must report 0 change.
DEFAULT_DEMOS = [
    DemoDefinition(
        num=1,
        name="DEMO_1_REFLEXIVITY",
        theorem="theorem demo_rfl (n : Nat) : n = n",
        expected_iterations=2,
        expected_lemmas=0,
        complexity="Triviale - rfl suffit",
        strategy="rfl",
        md_title="### 4.1. DEMO_1 : Reflexivite Pure",
        md_objective="Valider le pipeline complet avec un théorème trivial",
        md_behavior="1-2 itérations : `rfl` suffit immediatement",
        short_theorem="n = n",
        technique="`rfl` direct",
        progression="Validation du pipeline (cas trivial)",
        label="Reflexivite",
        recap="Pipeline validation (rfl)",
        md_reading=(
            "**Lecture de la sortie** : deux tours. `SearchAgent` confirme `Eq.refl` par "
            "`check_lemma_type` puis délègue ; `TacticAgent` applique `rfl` et rapporte "
            "la vérification par `verify_tactic_step`. Aucun tour `VerifierAgent` : la "
            "boucle s'arrête dès qu'un agent appelle `set_proof_complete()`, quel que "
            "soit son rôle. `Success: True` recopie `state.proof_complete` ; ce drapeau "
            "ne vient pas du compilateur, et le §4.5 détaille ce qu'il mesure exactement.\n\n"
            "Un tour d'agent peut durer près d'une minute : il enchaîne plusieurs appels "
            "d'outils avant de rédiger sa réponse. La durée affichée est celle du tour "
            "entier, pas d'un seul appel au modèle."
        ),
    ),
    DemoDefinition(
        num=2,
        name="DEMO_2_DISTRIBUTIVITY",
        theorem="theorem add_mul_distrib (a b c : Nat) : a * c + b * c = (a + b) * c",
        expected_iterations=5,
        expected_lemmas=1,
        complexity="Simple - forme inversee du lemme standard",
        strategy="rw [<- Nat.add_mul]",
        md_title="### 4.2. DEMO_2 : Distributivite Inversee",
        md_objective="Montrer la recherche de lemme avec reecriture inversee",
        md_behavior="4-6 itérations : recherche `Nat.add_mul`, reecriture inversee",
        short_theorem="a*c + b*c = (a+b)*c",
        technique="Recherche + reecriture inversee",
        progression="Introduction de la recherche de lemmes",
        label="Distributivite",
        recap="Recherche + reecriture inversee",
        md_reading=(
            "**Lecture de la sortie** : trois tours. `SearchAgent` ne trouve pas "
            "`add_mul` sous ce nom et retient `Nat.right_distrib`, dont l'énoncé est "
            "le but lu à l'envers. `TacticAgent` rapporte l'échec de `rfl` et consigne "
            "`simp` sans le vérifier, « car le tour d'outils est clos » : un tour "
            "n'accorde qu'un nombre borné d'appels d'outils, après quoi l'agent doit "
            "répondre avec ce qu'il a. `VerifierAgent` reprend au tour suivant et "
            "conclut avec `exact (Nat.right_distrib a b c).symm`. `Success: True` "
            "vient, comme pour DEMO_1, de `state.proof_complete` et non d'un verdict "
            "de Lean."
        ),
    ),
    DemoDefinition(
        num=3,
        name="DEMO_3_MUL_COMM",
        theorem="theorem mul_comm_manual (m n : Nat) : m * n = n * m",
        expected_iterations=8,
        expected_lemmas=2,
        complexity="Intermediaire - necessite lemme de commutativite",
        strategy="exact Nat.mul_comm m n",
        md_title="### 4.3. DEMO_3 : Commutativite Multiplication",
        md_objective="Tester une propriété fondamentale avec recherche",
        md_behavior="6-10 itérations : decouverte de `Nat.mul_comm`",
        short_theorem="m * n = n * m",
        technique="Lemme `Nat.mul_comm`",
        progression="Propriété fondamentale avec `exact`",
        label="Commutativite",
        recap="Propriete fondamentale (exact)",
    ),
    DemoDefinition(
        num=4,
        name="DEMO_4_POWER_ADD",
        theorem="theorem pow_add_manual (a m n : Nat) : a ^ (m + n) = a ^ m * a ^ n",
        expected_iterations=15,
        expected_lemmas=4,
        complexity="Avancee - induction et lemmes auxiliaires multiples",
        strategy="induction n avec Nat.pow_succ, Nat.mul_assoc",
        md_title="### 4.4. DEMO_4 : Addition des Puissances",
        md_objective="Stresser le système avec induction et lemmes multiples",
        md_behavior="12-18 itérations : induction sur n, decouverte de pow_succ, mul_assoc",
        short_theorem="a^(m+n) = a^m * a^n",
        technique="Induction + lemmes multiples",
        progression="Stress-test avec induction complexe",
        label="Puissances",
        recap="Induction + lemmes multiples",
    ),
]


# =============================================================================
# Cell Generation
# =============================================================================

def generate_markdown_cell(demo: DemoDefinition) -> str:
    """Generate markdown cell content for a demo."""
    text = f"""{demo.md_title}

**Objectif** : {demo.md_objective}

**Théorème** : `{demo.theorem}`

**Comportement attendu** : {demo.md_behavior}
"""
    if demo.md_reading:
        # Une seule ligne vide separe les deux paragraphes : c'est aussi ce que
        # `notebook_utils format` laisse. Avec deux, `format` en retirerait une
        # et `update` la remettrait.
        text = text.rstrip("\n") + "\n\n" + demo.md_reading
    return text


def generate_code_cell(demo: DemoDefinition) -> str:
    """Generate code cell content for a demo."""
    short_name = demo.name.replace(f"DEMO_{demo.num}_", "")
    return f'''# =============================================================================
# DEMO_{demo.num} : {short_name}
# =============================================================================

# Définition inline pour iteration independante
demo_{demo.num} = {{
    "name": "{demo.name}",
    "theorem": "{demo.theorem}",
    "expected_iterations": {demo.expected_iterations},
    "expected_lemmas": {demo.expected_lemmas},
    "complexity": "{demo.complexity}",
    "strategy": "{demo.strategy}"
}}

print("\\n" + "=" * 70)
print(f"DEMO {demo.num}/4: {{demo_{demo.num}['name']}}")
print("=" * 70)
print(f"Theoreme: {{demo_{demo.num}['theorem']}}")
print(f"Complexite: {{demo_{demo.num}['complexity']}}")
print(f"Iterations attendues: {{demo_{demo.num}['expected_iterations']}}")
print("=" * 70)

result_{demo.num} = prove_with_multi_agents(
    theorem=demo_{demo.num}["theorem"],
    max_iterations=20,
    verbose=True,
    use_simulation=not USE_LLM_MODE
)

print(f"\\nResultat DEMO_{demo.num}:")
print(f"  - Success: {{result_{demo.num}['success']}}")
print(f"  - Iterations: {{result_{demo.num}['iterations']}} (attendu: {{demo_{demo.num}['expected_iterations']}})")
print(f"  - Proof: {{result_{demo.num}['final_proof']}}")'''


def generate_intro_cell(demos: List[DemoDefinition]) -> str:
    """Generate the intro markdown cell with table."""
    table = '\n'.join(
        f"| DEMO_{d.num} | `{d.short_theorem}` | {d.complexity.split(' - ')[0]} "
        f"| {d.expected_iterations} | {d.technique} |"
        for d in demos
    )
    progression = '\n'.join(f"- DEMO_{d.num} : {d.progression}" for d in demos)

    return f'''## 4. Demonstrations Progressives

> **C'est ici que le système prouve** — la section à lire en premier (cf. « Lecture recommandée » dans la description en tête du carnet).

Les 4 demonstrations suivantes illustrent le fonctionnement du système multi-agents avec une progression de complexite croissante :

| Demo | Théorème | Complexite | Itérations | Technique |
|------|----------|------------|------------|-----------|
{table}

**Progression pedagogique** :
{progression}'''


def generate_comparison_cell(demos: List[DemoDefinition]) -> str:
    """Generate the comparison cell."""
    demos_info = '\n'.join(
        f'    {{"name": "{d.name}", "theorem": "{d.short_theorem}", '
        f'"expected_iter": {d.expected_iterations}, "expected_lemmas": {d.expected_lemmas}}},'
        for d in demos
    )
    progression = '\n'.join(
        f'print("DEMO_{d.num}: {d.label:<15} -> {d.recap}")' for d in demos
    )

    return f'''# =============================================================================
# Comparaison des Résultats
# =============================================================================

print("\\n" + "=" * 70)
print("COMPARAISON DES RESULTATS")
print("=" * 70)

# Définitions inline pour iteration independante
demos_info = [
{demos_info}
]

results = [result_1, result_2, result_3, result_4]

print(f"{{'Demo':<25}} {{'Success':<10}} {{'Iter':<12}} {{'Lemmas':<10}} {{'Status':<15}}")
print("-" * 72)

for i, (demo, result) in enumerate(zip(demos_info, results), 1):
    success_str = "OK" if result["success"] else "FAILED"
    iter_str = f"{{result['iterations']}}/{{demo['expected_iter']}}"
    lemmas_str = f"{{result.get('lemmas_discovered', 0)}}/{{demo['expected_lemmas']}}"

    if result["success"]:
        if result["iterations"] <= demo["expected_iter"]:
            status = "Optimal"
        else:
            status = "Slow"
    else:
        status = "Failed"

    print(f"{{demo['name']:<25}} {{success_str:<10}} {{iter_str:<12}} {{lemmas_str:<10}} {{status:<15}}")

print("-" * 72)
total_success = sum(1 for r in results if r["success"])
print(f"Total: {{total_success}}/4 reussies")

# Resume de la progression
print("\\n" + "=" * 70)
print("PROGRESSION DE COMPLEXITE")
print("=" * 70)
{progression}'''


# =============================================================================
# Notebook Operations
# =============================================================================

def source_to_lines(source: str) -> List[str]:
    """Convert source string to Jupyter source list format."""
    lines = source.split('\n')
    return [line + '\n' if i < len(lines) - 1 else line for i, line in enumerate(lines)]


def find_cells(cells: List[Dict]) -> Dict[str, int]:
    """Index of each managed cell; stops before any write if one is missing."""
    by_id = {cell.get('id'): i for i, cell in enumerate(cells)}
    found = {}
    for key, cell_id in CELL_IDS.items():
        expected = 'code' if key.endswith('_code') or key == 'comparison' else 'markdown'
        index = by_id.get(cell_id)
        if index is None or cells[index]['cell_type'] != expected:
            sys.exit(f"Error: {expected} cell '{cell_id}' ({key}) not found in "
                     f"{NOTEBOOK_PATH.name}; nothing written.")
        found[key] = index
    return found


def load_notebook() -> Dict:
    """Load the notebook."""
    with open(NOTEBOOK_PATH, 'r', encoding='utf-8') as f:
        return json.load(f)


def save_notebook(notebook: Dict):
    """Save the notebook."""
    with open(NOTEBOOK_PATH, 'w', encoding='utf-8') as f:
        json.dump(notebook, f, indent=1, ensure_ascii=False)
        f.write('\n')


# =============================================================================
# Commands
# =============================================================================

def cmd_show(demos: List[DemoDefinition]):
    """Display current demo configuration."""
    print(f"\n{'='*70}")
    print("CURRENT DEMO CONFIGURATION")
    print(f"{'='*70}\n")

    for d in demos:
        print(f"DEMO_{d.num}: {d.name}")
        print(f"  Theorem:    {d.theorem}")
        print(f"  Iterations: {d.expected_iterations}")
        print(f"  Lemmas:     {d.expected_lemmas}")
        print(f"  Complexity: {d.complexity}")
        print(f"  Strategy:   {d.strategy}")
        print()

    print(f"{'='*70}")
    print(f"Notebook: {NOTEBOOK_PATH}")
    print(f"{'='*70}\n")


def generate_sources(demos: List[DemoDefinition]) -> Dict[str, str]:
    """Expected text of every managed cell."""
    sources = {
        'intro': generate_intro_cell(demos),
        'comparison': generate_comparison_cell(demos),
    }
    for i, demo in enumerate(demos, 1):
        sources[f'demo{i}_md'] = generate_markdown_cell(demo)
        sources[f'demo{i}_code'] = generate_code_cell(demo)
    return sources


def _as_formatted(text: str) -> str:
    """Texte d'une cellule markdown tel que `notebook_utils format` le laisse."""
    return "".join(MarkdownFormatter().format_source(text.splitlines(keepends=True)))


def cmd_update(demos: List[DemoDefinition], dry_run: bool = False):
    """Rewrite the notebook cells whose text differs from the definitions."""
    print(f"\n{'='*70}")
    print(f"UPDATING NOTEBOOK{'  (dry-run)' if dry_run else ''}")
    print(f"{'='*70}\n")

    notebook = load_notebook()
    cells = notebook['cells']
    indices = find_cells(cells)

    changes = 0
    code_changes = 0
    for key, source in generate_sources(demos).items():
        index = indices[key]
        current = ''.join(cells[index]['source'])
        if current == source:
            continue
        # Les lignes vides relevent de `format` : une cellule markdown qu'il
        # ramene au texte attendu est a jour, sinon les deux outils se
        # renverraient la balle.
        if cells[index]['cell_type'] == 'markdown' and _as_formatted(current) == source:
            continue
        print(f"  {'Would update' if dry_run else 'Updated'} cell {index}: {key}")
        cells[index]['source'] = source_to_lines(source)
        changes += 1
        code_changes += key.endswith('_code') or key == 'comparison'

    if changes and not dry_run:
        save_notebook(notebook)
        print(f"\nNotebook saved: {NOTEBOOK_PATH}")

    print(f"\nTotal: {changes} cells {'to update' if dry_run else 'updated'}")
    if code_changes:
        print("Code cells changed: re-execute the notebook, its outputs are stale.")


def cmd_reorder(demos: List[DemoDefinition], pos1: int, pos2: int) -> List[DemoDefinition]:
    """Swap two demos by position (1-4)."""
    if not (1 <= pos1 <= 4 and 1 <= pos2 <= 4):
        print("Error: Positions must be 1-4")
        return demos

    # Swap in list
    demos[pos1-1], demos[pos2-1] = demos[pos2-1], demos[pos1-1]

    # Update numbers
    for i, d in enumerate(demos, 1):
        d.num = i
        d.md_title = f"### 4.{i}. DEMO_{i} : {d.md_title.split(':')[-1].strip()}"

    print(f"Swapped DEMO_{pos1} and DEMO_{pos2}")
    return demos


# =============================================================================
# Main
# =============================================================================

def main():
    parser = argparse.ArgumentParser(
        description='Demo Manager for Lean-9 notebook',
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog=__doc__
    )
    subparsers = parser.add_subparsers(dest='command', help='Command to run')

    # show command
    subparsers.add_parser('show', help='Display current demo configuration')

    # update command
    update_parser = subparsers.add_parser('update', help='Update notebook cells')
    update_parser.add_argument('--dry-run', action='store_true', help='Show changes without applying')

    # reorder command
    reorder_parser = subparsers.add_parser('reorder', help='Preview a swap of two demos')
    reorder_parser.add_argument('pos1', type=int, help='First position (1-4)')
    reorder_parser.add_argument('pos2', type=int, help='Second position (1-4)')

    args = parser.parse_args()

    # Use default demos (edit DEFAULT_DEMOS to change)
    demos = list(DEFAULT_DEMOS)

    if args.command == 'show':
        cmd_show(demos)
    elif args.command == 'update':
        cmd_update(demos, args.dry_run)
    elif args.command == 'reorder':
        demos = cmd_reorder(demos, args.pos1, args.pos2)
        cmd_show(demos)
        print("\nPreview only: to keep this order, edit DEFAULT_DEMOS, then run 'update'.")
    else:
        parser.print_help()


if __name__ == '__main__':
    main()
