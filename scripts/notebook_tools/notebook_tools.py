#!/usr/bin/env python3
"""
Consolidated Notebook Tools for CoursIA

A comprehensive utility module for working with Jupyter notebooks across the repository.
Provides tools for validation, execution, skeleton extraction, and content analysis.

This module extends notebook_helpers.py with:
- Notebook family configuration (Sudoku, Lean, Tweety, etc.)
- High-level validation and skeleton extraction
- Environment checking per family
- CLI commands: validate, skeleton, analyze, check-env, execute

Usage as module:
    from notebook_tools import NotebookAnalyzer, NotebookValidator, discover_notebooks
    from notebook_helpers import NotebookHelper, NotebookExecutor  # Low-level

Usage as CLI:
    python notebook_tools.py validate [target] [--quick] [--verbose]
    python notebook_tools.py skeleton [path] [--output json|markdown|summary]
    python notebook_tools.py analyze [path] [--verbose]
    python notebook_tools.py check-env [family]
    python notebook_tools.py execute [target] [--cell-by-cell] [--timeout N]

Examples:
    python notebook_tools.py validate GameTheory --quick
    python notebook_tools.py skeleton MyIA.AI.Notebooks/Sudoku --output markdown
    python notebook_tools.py analyze MyIA.AI.Notebooks/SymbolicAI/Tweety
    python notebook_tools.py check-env Lean
    python notebook_tools.py execute GameTheory --timeout 120 --verbose
"""

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import time
from dataclasses import dataclass, field, asdict
from datetime import datetime
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple, Union

# Register Papermill translators for non-Python kernels so parameter
# translation doesn't crash even when we skip injection for lean4.
try:
    from papermill.translators import PapermillTranslators, PythonTranslator
    _pm_translators = PapermillTranslators()
    for _k in ('lean4', 'lean4-wsl', 'lean'):
        if _k not in _pm_translators._translators:
            _pm_translators.register(_k, PythonTranslator)
except ImportError:
    pass

try:
    from _lean_messages import lean_error_messages, lean_errors_suffix
except ImportError:  # module chargé comme membre du paquet scripts.notebook_tools
    from ._lean_messages import lean_error_messages, lean_errors_suffix

# Import base classes from notebook_helpers
try:
    from notebook_helpers import (
        NotebookHelper,
        NotebookExecutor as BaseExecutor,
        NotebookExecutionResult as BaseExecutionResult,
        ExecutionResult,
        CellInfo as BaseCellInfo,
    )
    HELPERS_AVAILABLE = True
except ImportError:
    HELPERS_AVAILABLE = False


# =============================================================================
# CONFIGURATION
# =============================================================================

# Notebook families configuration
NOTEBOOK_FAMILIES = {
    "Sudoku": {
        "path": "MyIA.AI.Notebooks/Sudoku",
        "kernel": "dotnet",
        "notes": "Uses #!import ; Papermill (.net-csharp) executes those cells (measured 2026-12-22)",
        "expected_notebooks": ["Sudoku-{}-*.ipynb".format(i) for i in range(10)]
    },
    "Search": {
        "path": "MyIA.AI.Notebooks/Search",
        "kernel": "mixed",
        "python": ["CSPs_Intro.ipynb", "Exploration_non_informee*.ipynb", "PyGad-*.ipynb"],
        "dotnet": ["GeneticSharp-*.ipynb", "Portfolio_*.ipynb"]
    },
    "SymbolicAI": {
        "path": "MyIA.AI.Notebooks/SymbolicAI",
        "kernel": "mixed",
        "exclude_subdirs": ["ArgumentAnalysis", "Lean", "Tweety"]
    },
    "Tweety": {
        "path": "MyIA.AI.Notebooks/SymbolicAI/Tweety",
        "kernel": "python",
        "notes": "Requires JDK 17+ (auto-download), JPype",
        "expected_notebooks": [f"Tweety-{i}-*.ipynb" for i in range(1, 10)]
    },
    "Lean": {
        "path": "MyIA.AI.Notebooks/SymbolicAI/Lean",
        "kernel": "lean4",
        "notes": "Requires lean4_jupyter kernel and elan",
        "expected_notebooks": [f"Lean-{i}-*.ipynb" for i in range(1, 10)]
    },
    "ArgumentAnalysis": {
        "path": "MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis",
        "kernel": "python",
        "requires_env": True,
        "batch_mode": True
    },
    "GenAI": {
        "path": "MyIA.AI.Notebooks/GenAI",
        "kernel": "python",
        "requires_env": True,
        "notes": "Some notebooks require GPU"
    },
    "ML": {
        "path": "MyIA.AI.Notebooks/ML",
        "kernel": "dotnet"
    },
    "Probas": {
        "path": "MyIA.AI.Notebooks/Probas",
        "kernel": "dotnet",
        "subdir": "Infer"
    },
    "Infer": {
        "path": "MyIA.AI.Notebooks/Probas/Infer",
        "kernel": "dotnet",
        "expected_notebooks": [f"Infer-{i}-*.ipynb" for i in range(1, 21)]
    },
    "IIT": {
        "path": "MyIA.AI.Notebooks/IIT",
        "kernel": "python"
    },
    "EPF": {
        "path": "MyIA.AI.Notebooks/EPF",
        "kernel": "mixed"
    },
    "GameTheory": {
        "path": "MyIA.AI.Notebooks/GameTheory",
        "kernel": "python",
        "notes": "Uses nashpy, some notebooks have Lean proofs",
        "expected_notebooks": [f"GameTheory-{i}-*.ipynb" for i in range(1, 20)]
    },
    "SmartContracts": {
        "path": "MyIA.AI.Notebooks/SymbolicAI/SmartContracts",
        "kernel": "python",
        "notes": "Blockchain series: SC-0 to SC-26. SC-2 to SC-10 require anvil running (local Ethereum). SC-12 to SC-14 require Foundry (forge). SC-24 requires Alchemy API key. SC-25 requires mainnet ETH.",
        "expected_notebooks": [f"SC-{i}-*.ipynb" for i in range(27)],
        "dependencies": {
            "python": ["web3>=7.0", "py-solc-x>=1.1", "pycryptodome>=3.20", "py_ecc>=7.0",
                        "phe>=1.5", "xrpl-py>=3.0", "python-bitcoinlib>=0.12", "vyper>=0.4"]
        },
        "validation_script": "scripts/smartcontracts/validate_sc_notebooks.py",
    },
    "QuantConnect": {
        "path": "MyIA.AI.Notebooks/QuantConnect",
        "kernel": "mixed",
        "python": ["Python/QC-Py-*.ipynb"],
        "csharp": ["CSharp/QC-CS-*.ipynb"],
        "requires_env": True,
        "cloud_first": True,
        "notes": "Cloud-first design (QuantConnect.com). Local Docker optional. Python + C# dual notebooks.",
        "expected_notebooks": [f"QC-Py-{i:02d}-*.ipynb" for i in range(1, 28)] + [f"QC-CS-{i:02d}-*.ipynb" for i in range(1, 28)],
        "dependencies": {
            "python": ["quantconnect-stubs>=14.0.0", "xgboost", "tensorflow", "stable-baselines3"],
            "csharp": [".NET 9.0", "QuantConnect.Lean", "Accord.NET"]
        },
        "validation_script": "scripts/validate_qc_notebooks.py",
        "test_script": "scripts/test_algorithms.py"
    }
}

# Notebooks to skip (interactive, broken, etc.)
SKIP_PATTERNS = [
    "UI_configuration.ipynb",
    "*_output.ipynb",
    "*_verified.ipynb",
    ".ipynb_checkpoints",
]


# =============================================================================
# ANSI COLORS
# =============================================================================

class Colors:
    """ANSI color codes for terminal output"""
    GREEN = '\033[92m'
    RED = '\033[91m'
    YELLOW = '\033[93m'
    BLUE = '\033[94m'
    CYAN = '\033[96m'
    MAGENTA = '\033[95m'
    BOLD = '\033[1m'
    END = '\033[0m'

    @classmethod
    def disable(cls):
        """Disable colors for non-terminal output"""
        cls.GREEN = cls.RED = cls.YELLOW = cls.BLUE = ''
        cls.CYAN = cls.MAGENTA = cls.BOLD = cls.END = ''


def print_ok(msg: str) -> None:
    print(f"{Colors.GREEN}[OK]{Colors.END} {msg}")


def print_error(msg: str) -> None:
    print(f"{Colors.RED}[X]{Colors.END} {msg}")


def print_warning(msg: str) -> None:
    print(f"{Colors.YELLOW}[!]{Colors.END} {msg}")


def print_info(msg: str) -> None:
    print(f"{Colors.CYAN}[i]{Colors.END} {msg}")


def print_section(title: str) -> None:
    print(f"\n{Colors.BOLD}{Colors.BLUE}{'='*60}{Colors.END}")
    print(f"{Colors.BOLD}{Colors.BLUE}{title:^60}{Colors.END}")
    print(f"{Colors.BOLD}{Colors.BLUE}{'='*60}{Colors.END}\n")


# =============================================================================
# DATA CLASSES
# =============================================================================

@dataclass
class CellInfo:
    """Information about a notebook cell"""
    index: int
    cell_type: str
    preview: str = ""
    line_count: int = 0
    has_output: bool = False
    output_type: Optional[str] = None
    cell_id: Optional[str] = None


@dataclass
class SectionInfo:
    """Information about a markdown section"""
    level: int
    title: str
    cell_index: int


@dataclass
class ValidationIssue:
    """Issue found during validation"""
    issue_type: str  # 'error', 'warning', 'info'
    category: str    # 'structure', 'markdown', 'code', 'latex', etc.
    cell_index: int
    message: str


@dataclass
class NotebookSkeleton:
    """Complete skeleton of a notebook"""
    path: str
    name: str
    title: Optional[str] = None
    kernel: str = "unknown"
    total_cells: int = 0
    markdown_cells: int = 0
    code_cells: int = 0
    cells_with_output: int = 0
    sections: List[SectionInfo] = field(default_factory=list)
    code_previews: List[CellInfo] = field(default_factory=list)
    estimated_duration: Optional[int] = None

    def to_dict(self) -> Dict:
        return {
            'path': self.path,
            'name': self.name,
            'title': self.title,
            'kernel': self.kernel,
            'total_cells': self.total_cells,
            'markdown_cells': self.markdown_cells,
            'code_cells': self.code_cells,
            'cells_with_output': self.cells_with_output,
            'sections': [{'level': s.level, 'title': s.title, 'cell_index': s.cell_index}
                        for s in self.sections],
            'code_previews': [asdict(c) for c in self.code_previews],
            'estimated_duration': self.estimated_duration
        }


@dataclass
class NotebookValidation:
    """Result of notebook validation"""
    path: str
    name: str
    exists: bool = False
    valid_json: bool = False
    has_cells: bool = False
    has_metadata: bool = False
    kernel: str = "unknown"
    kernel_correct: bool = False
    markdown_cells: int = 0
    code_cells: int = 0
    total_cells: int = 0
    cells_with_output: int = 0
    cells_with_errors: int = 0
    issues: List[ValidationIssue] = field(default_factory=list)
    execution_time: float = 0.0

    @property
    def status(self) -> str:
        errors = [i for i in self.issues if i.issue_type == 'error']
        if not self.exists:
            return "MISSING"
        if not self.valid_json:
            return "INVALID"
        if errors:
            return "ERROR"
        if [i for i in self.issues if i.issue_type == 'warning']:
            return "WARNING"
        return "OK"

    @property
    def error_count(self) -> int:
        return len([i for i in self.issues if i.issue_type == 'error'])

    @property
    def warning_count(self) -> int:
        return len([i for i in self.issues if i.issue_type == 'warning'])


@dataclass
class EnvironmentCheck:
    """Result of environment check"""
    family: str
    ready: bool = False
    components: Dict[str, bool] = field(default_factory=dict)
    versions: Dict[str, str] = field(default_factory=dict)
    errors: List[str] = field(default_factory=list)


# =============================================================================
# UTILITY FUNCTIONS
# =============================================================================

def get_repo_root() -> Path:
    """Get the repository root directory"""
    # Try to find by looking for known markers
    current = Path(__file__).parent
    for _ in range(5):
        if (current / "CLAUDE.md").exists() or (current / "MyIA.AI.Notebooks").exists():
            return current
        current = current.parent
    return Path(__file__).parent.parent


def should_skip(path: Path) -> bool:
    """Check if a path should be skipped"""
    path_str = str(path)
    for pattern in SKIP_PATTERNS:
        if '*' in pattern:
            if pattern.replace('*', '') in path_str:
                return True
        else:
            if pattern in path_str:
                return True
    return False


def detect_kernel(nb_data: Dict) -> str:
    """Detect the kernel type from notebook metadata"""
    kernel_spec = nb_data.get('metadata', {}).get('kernelspec', {})
    kernel_name = kernel_spec.get('name', '').lower()
    language = kernel_spec.get('language', '').lower()
    display_name = kernel_spec.get('display_name', '')

    if 'python' in kernel_name or language == 'python':
        if 'wsl' in display_name.lower():
            return 'Python (WSL)'
        if 'gametheory' in display_name.lower():
            return 'Python (GameTheory WSL)'
        return 'Python'
    elif '.net' in kernel_name or language in ['c#', 'csharp']:
        return '.NET C#'
    elif 'fsharp' in kernel_name or language == 'f#':
        return '.NET F#'
    elif 'lean' in kernel_name or language == 'lean4':
        if 'wsl' in display_name.lower():
            return 'Lean 4 (WSL)'
        return 'Lean 4'

    # Check cell contents for .NET magic commands
    for cell in nb_data.get('cells', []):
        if cell.get('cell_type') == 'code':
            source = ''.join(cell.get('source', []))
            if '#!import' in source or '#!csharp' in source:
                return '.NET C#'

    return display_name or 'Unknown'


def extract_cell_preview(source: str, max_lines: int = 3, max_chars: int = 150) -> str:
    """Extract a preview from cell source"""
    lines = source.split('\n')

    preview_lines = []
    for line in lines:
        line_stripped = line.strip()
        if line_stripped and not line_stripped.startswith('#!') and not line_stripped.startswith('%'):
            preview_lines.append(line_stripped)
        if len(preview_lines) >= max_lines:
            break

    preview = ' '.join(preview_lines)[:max_chars]
    if len(preview) == max_chars:
        preview = preview.rsplit(' ', 1)[0] + '...'
    return preview


# =============================================================================
# NOTEBOOK ANALYZER
# =============================================================================

class NotebookAnalyzer:
    """Analyze notebook structure and content"""

    def __init__(self, notebook_path: Union[str, Path]):
        self.path = Path(notebook_path)
        self.nb_data: Optional[Dict] = None
        self._load()

    def _load(self):
        """Load notebook JSON"""
        if not self.path.exists():
            return

        try:
            with open(self.path, 'r', encoding='utf-8') as f:
                self.nb_data = json.load(f)
        except (json.JSONDecodeError, Exception):
            self.nb_data = None

    @property
    def is_valid(self) -> bool:
        return self.nb_data is not None

    @property
    def cells(self) -> List[Dict]:
        return self.nb_data.get('cells', []) if self.nb_data else []

    @property
    def kernel(self) -> str:
        return detect_kernel(self.nb_data) if self.nb_data else 'unknown'

    def get_skeleton(self, include_code_preview: bool = True, max_depth: int = 3) -> NotebookSkeleton:
        """Extract complete skeleton of the notebook"""
        if not self.nb_data:
            return NotebookSkeleton(
                path=str(self.path),
                name=self.path.stem,
                title="[Error: Could not load notebook]"
            )

        cells = self.cells

        # Extract title
        title = None
        for cell in cells:
            if cell.get('cell_type') == 'markdown':
                source = ''.join(cell.get('source', []))
                match = re.search(r'^#\s+(.+)$', source, re.MULTILINE)
                if match:
                    title = match.group(1).strip()
                    break

        # Count cells
        markdown_cells = sum(1 for c in cells if c.get('cell_type') == 'markdown')
        code_cells = sum(1 for c in cells if c.get('cell_type') == 'code')
        cells_with_output = sum(1 for c in cells
                               if c.get('cell_type') == 'code' and c.get('outputs'))

        # Extract sections
        sections = self._extract_sections(max_depth)

        # Extract code previews
        code_previews = []
        if include_code_preview:
            for i, cell in enumerate(cells):
                if cell.get('cell_type') != 'code':
                    continue

                source = ''.join(cell.get('source', []))
                if not source.strip():
                    continue

                outputs = cell.get('outputs', [])
                output_type = None
                if outputs:
                    output_type = outputs[0].get('output_type')

                code_previews.append(CellInfo(
                    index=i,
                    cell_type='code',
                    preview=extract_cell_preview(source),
                    line_count=len(source.split('\n')),
                    has_output=bool(outputs),
                    output_type=output_type,
                    cell_id=cell.get('id')
                ))

        # Estimate duration
        estimated_duration = (markdown_cells * 0.5 + code_cells * 1.0).__ceil__()

        return NotebookSkeleton(
            path=str(self.path),
            name=self.path.stem,
            title=title,
            kernel=self.kernel,
            total_cells=len(cells),
            markdown_cells=markdown_cells,
            code_cells=code_cells,
            cells_with_output=cells_with_output,
            sections=sections,
            code_previews=code_previews[:20],
            estimated_duration=estimated_duration
        )

    def _extract_sections(self, max_depth: int = 3) -> List[SectionInfo]:
        """Extract section headers from markdown cells"""
        sections = []

        for i, cell in enumerate(self.cells):
            if cell.get('cell_type') != 'markdown':
                continue

            source = ''.join(cell.get('source', []))

            for line in source.split('\n'):
                match = re.match(r'^(#{1,6})\s+(.+)$', line.strip())
                if match:
                    level = len(match.group(1))
                    if level <= max_depth:
                        title = match.group(2).strip()
                        title = re.sub(r'\*\*([^*]+)\*\*', r'\1', title)
                        title = re.sub(r'\[([^\]]+)\]\([^)]+\)', r'\1', title)
                        sections.append(SectionInfo(level=level, title=title, cell_index=i))

        return sections

    def get_cell_outputs_analysis(self) -> Dict[str, Any]:
        """Analyze outputs of all cells"""
        results = {
            'total_cells': len(self.cells),
            'code_cells': 0,
            'cells_with_output': 0,
            'cells_with_errors': 0,
            'cells_without_output': 0,
            'errors': [],
            'cells': []
        }

        for i, cell in enumerate(self.cells):
            if cell.get('cell_type') != 'code':
                continue

            results['code_cells'] += 1
            source = ''.join(cell.get('source', []))
            outputs = cell.get('outputs', [])

            cell_info = {
                'index': i,
                'has_output': bool(outputs),
                'status': 'OK',
                'first_line': source.split('\n')[0][:60] if source else '(empty)',
            }

            if not outputs:
                results['cells_without_output'] += 1
                cell_info['status'] = 'NOT_EXECUTED' if source.strip() else 'EMPTY'
            else:
                results['cells_with_output'] += 1
                for output in outputs:
                    if output.get('output_type') == 'error':
                        results['cells_with_errors'] += 1
                        cell_info['status'] = 'ERROR'
                        results['errors'].append({
                            'cell_index': i,
                            'ename': output.get('ename', 'Error'),
                            'evalue': output.get('evalue', ''),
                        })
                        break

            results['cells'].append(cell_info)

        return results


# =============================================================================
# NOTEBOOK VALIDATOR
# =============================================================================

class NotebookValidator:
    """Validate notebook structure and content"""

    def __init__(self, notebook_path: Union[str, Path]):
        self.path = Path(notebook_path)
        self.analyzer = NotebookAnalyzer(notebook_path)

    def validate_structure(self) -> NotebookValidation:
        """Validate basic notebook structure"""
        validation = NotebookValidation(
            path=str(self.path),
            name=self.path.name
        )

        if not self.path.exists():
            return validation

        validation.exists = True

        if not self.analyzer.is_valid:
            validation.issues.append(ValidationIssue(
                issue_type='error',
                category='structure',
                cell_index=0,
                message='Invalid JSON format'
            ))
            return validation

        validation.valid_json = True
        nb = self.analyzer.nb_data

        # Check cells
        cells = nb.get('cells', [])
        if cells:
            validation.has_cells = True
            validation.total_cells = len(cells)

            for i, cell in enumerate(cells):
                cell_type = cell.get('cell_type', '')
                if cell_type == 'markdown':
                    validation.markdown_cells += 1
                elif cell_type == 'code':
                    validation.code_cells += 1
                    if cell.get('outputs'):
                        validation.cells_with_output += 1
                    for output in cell.get('outputs', []):
                        if output.get('output_type') == 'error':
                            validation.cells_with_errors += 1
                            break
        else:
            validation.issues.append(ValidationIssue(
                issue_type='error',
                category='structure',
                cell_index=0,
                message='No cells found in notebook'
            ))

        # Check metadata
        metadata = nb.get('metadata', {})
        if metadata:
            validation.has_metadata = True
            validation.kernel = self.analyzer.kernel
        else:
            validation.issues.append(ValidationIssue(
                issue_type='warning',
                category='structure',
                cell_index=0,
                message='No metadata found'
            ))

        return validation

    def validate_content(self, strict: bool = False) -> List[ValidationIssue]:
        """Validate markdown and code content quality"""
        issues = []

        if not self.analyzer.is_valid:
            return issues

        for i, cell in enumerate(self.analyzer.cells):
            cell_type = cell.get('cell_type', '')

            if cell_type == 'markdown':
                issues.extend(self._validate_markdown_cell(cell, i))
            elif cell_type == 'code':
                issues.extend(self._validate_code_cell(cell, i))

        # Check pedagogical flow
        issues.extend(self._validate_pedagogical_flow())

        return issues

    def _validate_markdown_cell(self, cell: Dict, index: int) -> List[ValidationIssue]:
        """Validate a markdown cell"""
        issues = []
        source = ''.join(cell.get('source', []))

        if not source.strip():
            issues.append(ValidationIssue(
                issue_type='warning',
                category='markdown',
                cell_index=index,
                message='Empty markdown cell'
            ))
            return issues

        # Check heading structure
        # First, remove fenced code blocks to avoid detecting Python comments (#) as headings
        source_for_headings = re.sub(r'```.*?```', '', source, flags=re.DOTALL)
        headings = re.findall(r'^(#{1,6})\s+(.+)$', source_for_headings, re.MULTILINE)
        if headings:
            levels = [len(h[0]) for h in headings]
            for i in range(1, len(levels)):
                if levels[i] > levels[i-1] + 1:
                    issues.append(ValidationIssue(
                        issue_type='warning',
                        category='structure',
                        cell_index=index,
                        message=f'Heading level jump: {levels[i-1]} to {levels[i]}'
                    ))

        # Check LaTeX - improved detection to avoid false positives
        # Exclude $ signs used for:
        # - Currency (like $15, $30) within tables or regular text
        # - Semantic Kernel placeholders ({{$variable}})
        # - JavaScript/template literals ($var, ${expr})
        # - JSON Schema keywords ($defs, $id, $schema)
        # - Code inline with $ (like `$defs`)
        # Only validate $ that are likely LaTeX math delimiters

        # Remove various non-LaTeX $ patterns before checking
        source_for_latex = source
        # Remove fenced code blocks (```...```) which may contain $ in shell/env vars
        source_for_latex = re.sub(r'```.*?```', '', source_for_latex, flags=re.DOTALL)
        # Remove markdown table rows
        source_for_latex = re.sub(r'^\|.*?\|$', '', source_for_latex, flags=re.MULTILINE)
        # Remove inline code with $ (like `$defs`, `$id`, `$schema`)
        source_for_latex = re.sub(r'`\$[^`]+`', '', source_for_latex)
        # Remove JSON Schema keywords
        source_for_latex = re.sub(r'\$defs\b', '', source_for_latex)
        source_for_latex = re.sub(r'\$id\b', '', source_for_latex)
        source_for_latex = re.sub(r'\$schema\b', '', source_for_latex)
        # Remove Semantic Kernel placeholders {{$variable}}
        source_for_latex = re.sub(r'\{\{\$[^}]+\}\}', '', source_for_latex)
        # Remove template literal patterns ${expr}
        source_for_latex = re.sub(r'\$\{[^}]+\}', '', source_for_latex)
        # Remove currency patterns like $15, $30, $15-30, $1M
        source_for_latex = re.sub(r'\$\d+[MmKkBb]?(?:-\d+[MmKkBb]?)?', '', source_for_latex)
        # Remove standalone $ followed by space or digit (currency symbol)
        source_for_latex = re.sub(r'\$\s', ' ', source_for_latex)
        source_for_latex = re.sub(r'\$\d', '0', source_for_latex)
        # Remove $ at end of sentence (currency)
        source_for_latex = re.sub(r'\$\.', '.', source_for_latex)

        single_dollars = len(re.findall(r'(?<!\$)\$(?!\$)', source_for_latex))
        if single_dollars % 2 != 0:
            issues.append(ValidationIssue(
                issue_type='warning',
                category='latex',
                cell_index=index,
                message='Possibly unbalanced $ signs in LaTeX (may be false positive)'
            ))

        double_dollars = len(re.findall(r'\$\$', source_for_latex))
        if double_dollars % 2 != 0:
            issues.append(ValidationIssue(
                issue_type='warning',
                category='latex',
                cell_index=index,
                message='Possibly unbalanced $$ signs in LaTeX (may be false positive)'
            ))

        # Check links
        links = re.findall(r'\[([^\]]*)\]\(([^)]*)\)', source)
        for text, url in links:
            if not url or url.isspace():
                issues.append(ValidationIssue(
                    issue_type='warning',
                    category='links',
                    cell_index=index,
                    message=f'Empty URL for link: [{text}]'
                ))

        return issues

    def _validate_code_cell(self, cell: Dict, index: int) -> List[ValidationIssue]:
        """Validate a code cell"""
        issues = []
        source = ''.join(cell.get('source', []))
        outputs = cell.get('outputs', [])

        if not source.strip():
            return issues

        # Check for errors in outputs
        for output in outputs:
            if output.get('output_type') == 'error':
                ename = output.get('ename', 'Unknown')
                evalue = output.get('evalue', '')
                issues.append(ValidationIssue(
                    issue_type='error',
                    category='execution',
                    cell_index=index,
                    message=f'{ename}: {evalue[:100]}'
                ))

        return issues

    def _validate_pedagogical_flow(self) -> List[ValidationIssue]:
        """Validate pedagogical flow"""
        issues = []
        cells = self.analyzer.cells

        markdown_cells = [c for c in cells if c.get('cell_type') == 'markdown']
        code_cells = [c for c in cells if c.get('cell_type') == 'code']

        if not markdown_cells:
            issues.append(ValidationIssue(
                issue_type='warning',
                category='pedagogy',
                cell_index=0,
                message='Notebook has no markdown explanations'
            ))
            return issues

        # Check for title
        first_md = ''.join(markdown_cells[0].get('source', []))
        if not first_md.strip().startswith('#'):
            issues.append(ValidationIssue(
                issue_type='info',
                category='pedagogy',
                cell_index=0,
                message='Notebook should start with a title (# heading)'
            ))

        # Check code-to-markdown ratio
        if code_cells and markdown_cells:
            ratio = len(markdown_cells) / len(code_cells)
            if ratio < 0.3:
                issues.append(ValidationIssue(
                    issue_type='warning',
                    category='pedagogy',
                    cell_index=0,
                    message=f'Low explanation ratio ({ratio:.2f}). Consider adding more explanatory text.'
                ))

        # Check for consecutive code cells without markdown
        prev_was_code = False
        consecutive_count = 0
        for i, cell in enumerate(cells):
            if cell.get('cell_type') == 'code':
                if prev_was_code:
                    consecutive_count += 1
                    if consecutive_count >= 3:
                        issues.append(ValidationIssue(
                            issue_type='info',
                            category='pedagogy',
                            cell_index=i,
                            message=f'{consecutive_count + 1} consecutive code cells without explanation'
                        ))
                prev_was_code = True
            else:
                prev_was_code = False
                consecutive_count = 0

        return issues


# =============================================================================
# ENVIRONMENT CHECKER
# =============================================================================

class EnvironmentChecker:
    """Check environment for specific notebook families"""

    def __init__(self, family: str):
        self.family = family
        self.config = NOTEBOOK_FAMILIES.get(family, {})

    def check_command(self, cmd: str, name: str, version_flag: str = "--version") -> Tuple[bool, str]:
        """Check if a command is available"""
        import platform

        # On Linux/WSL, source .elan/env for Lean tools
        if platform.system() == "Linux" and cmd in ["elan", "lean", "lake", "repl"]:
            try:
                bash_cmd = f"source ~/.elan/env 2>/dev/null && {cmd} {version_flag}"
                result = subprocess.run(
                    ["bash", "-c", bash_cmd],
                    capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=10
                )
                if result.returncode == 0:
                    version = result.stdout.strip().split('\n')[0]
                    return True, version
            except Exception:
                pass

        path = shutil.which(cmd)
        if path:
            try:
                result = subprocess.run(
                    [cmd, version_flag],
                    capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=5
                )
                version = result.stdout.strip().split('\n')[0]
                return True, version
            except Exception:
                return True, "unknown"
        return False, ""

    def check_python_package(self, pkg_name: str, import_name: Optional[str] = None) -> Tuple[bool, str]:
        """Check if a Python package is installed"""
        if import_name is None:
            import_name = pkg_name.replace("-", "_")

        try:
            mod = __import__(import_name)
            version = getattr(mod, "__version__", "unknown")
            return True, version
        except ImportError:
            return False, ""

    def check_jupyter_kernel(self, kernel_name: str) -> bool:
        """Check if a Jupyter kernel is registered"""
        try:
            result = subprocess.run(
                ["jupyter", "kernelspec", "list"],
                capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=10
            )
            return kernel_name.lower() in result.stdout.lower()
        except Exception:
            return False

    def check(self) -> EnvironmentCheck:
        """Run environment check for the family"""
        env = EnvironmentCheck(family=self.family)

        kernel_type = self.config.get('kernel', 'python')

        # Common checks
        python_ok, python_ver = self.check_command("python", "Python")
        env.components['python'] = python_ok
        if python_ok:
            env.versions['python'] = python_ver

        if kernel_type == 'python':
            env.components['python3_kernel'] = self.check_jupyter_kernel('python3')

        elif kernel_type == 'dotnet':
            dotnet_ok, dotnet_ver = self.check_command("dotnet", ".NET")
            env.components['dotnet'] = dotnet_ok
            if dotnet_ok:
                env.versions['dotnet'] = dotnet_ver
            env.components['dotnet_kernel'] = self.check_jupyter_kernel('.net-csharp')

        elif kernel_type == 'lean4':
            elan_ok, elan_ver = self.check_command("elan", "elan")
            lean_ok, lean_ver = self.check_command("lean", "Lean")
            env.components['elan'] = elan_ok
            env.components['lean'] = lean_ok
            if elan_ok:
                env.versions['elan'] = elan_ver
            if lean_ok:
                env.versions['lean'] = lean_ver
            env.components['lean4_kernel'] = self.check_jupyter_kernel('lean4')

            # Check lean4_jupyter package
            pkg_ok, pkg_ver = self.check_python_package("lean4-jupyter", "lean4_jupyter")
            env.components['lean4_jupyter'] = pkg_ok

        # Family-specific checks
        if self.family == 'Tweety':
            jpype_ok, jpype_ver = self.check_python_package("jpype1", "jpype")
            env.components['jpype'] = jpype_ok
            if jpype_ok:
                env.versions['jpype'] = jpype_ver

            # Check for JDK
            java_home = os.environ.get("JAVA_HOME", "")
            if java_home and Path(java_home).exists():
                env.components['jdk'] = True
                env.versions['jdk'] = "system"
            else:
                env.components['jdk'] = False
                env.errors.append("JAVA_HOME not set or JDK not found")

        elif self.family == 'GameTheory':
            nashpy_ok, nashpy_ver = self.check_python_package("nashpy")
            numpy_ok, numpy_ver = self.check_python_package("numpy")
            env.components['nashpy'] = nashpy_ok
            env.components['numpy'] = numpy_ok
            if nashpy_ok:
                env.versions['nashpy'] = nashpy_ver

        elif self.family in ['GenAI', 'ArgumentAnalysis']:
            openai_ok, _ = self.check_python_package("openai")
            env.components['openai'] = openai_ok

        # Determine overall readiness
        required = [v for k, v in env.components.items() if not k.endswith('_optional')]
        env.ready = all(required) if required else True

        return env


# =============================================================================
# NOTEBOOK EXECUTOR (uses notebook_helpers if available, fallback otherwise)
# =============================================================================

@dataclass
class CellExecutionResult:
    """Result of executing a single cell"""
    index: int
    cell_type: str
    success: bool
    execution_time: float = 0.0
    output: str = ""
    error: Optional[str] = None


@dataclass
class NotebookExecutionResult:
    """Result of notebook execution"""
    path: str
    success: bool
    kernel: str
    total_cells: int = 0
    executed_cells: int = 0
    success_cells: int = 0
    error_cells: int = 0
    execution_time: float = 0.0
    message: str = ""
    cell_results: List[CellExecutionResult] = field(default_factory=list)


class NotebookExecutor:
    """
    Execute notebooks using Papermill or cell-by-cell.

    Note: For more advanced execution features (persistent kernels, iterative
    correction), use notebook_helpers.NotebookExecutor directly.
    """

    def __init__(self, notebook_path: Union[str, Path]):
        self.path = Path(notebook_path)
        self.analyzer = NotebookAnalyzer(notebook_path)

        # Use notebook_helpers executor if available
        if HELPERS_AVAILABLE:
            self._base_executor = BaseExecutor(timeout=300, verbose=False)
        else:
            self._base_executor = None

    def detect_kernel_name(self) -> str:
        """Detect the appropriate kernel name for execution"""
        if self._base_executor:
            return self._base_executor.detect_kernel(str(self.path))

        kernel = self.analyzer.kernel.lower()
        if kernel == 'smartcontracts':
            return 'smartcontracts'
        elif 'python' in kernel:
            return 'python3'
        elif '.net' in kernel or 'csharp' in kernel:
            return '.net-csharp'
        elif 'fsharp' in kernel:
            return '.net-fsharp'
        elif 'lean' in kernel:
            return 'lean4'
        elif 'rust' in kernel:
            return 'rust'
        return 'python3'

    # Keys scrubbed by --scrub-keys to prevent live API calls during validation
    SCRUB_KEYS = [
        "OPENAI_API_KEY", "ANTHROPIC_API_KEY", "GOOGLE_API_KEY",
        "MISTRAL_API_KEY", "DEEPSEEK_API_KEY", "HUGGINGFACE_API_KEY",
        "HUGGINGFACEHUB_API_TOKEN", "OPENROUTER_API_KEY",
    ]

    @staticmethod
    def _cell_errors_and_copy_back(abs_output: Path,
                                   abs_input: Path) -> Tuple[List[str], str]:
        """Relève les erreurs du carnet exécuté et le recopie sur la source.

        Rend les erreurs de cellule et le suffixe qui signale les erreurs Lean.
        """
        cell_errors, lean_suffix = [], ""
        if not abs_output.exists():
            return cell_errors, lean_suffix
        try:
            with open(abs_output, encoding="utf-8") as _f:
                _nb = json.load(_f)
            for _i, _c in enumerate(_nb.get("cells", [])):
                for _o in _c.get("outputs", []):
                    if _o.get("output_type") == "error":
                        cell_errors.append(f"Cell {_i}: {_o.get('ename')}: {_o.get('evalue', '')[:100]}")
            lean_suffix = lean_errors_suffix(lean_error_messages(_nb))
        except Exception:
            pass
        if abs_output != abs_input:
            import shutil
            shutil.copy2(str(abs_output), str(abs_input))
        return cell_errors, lean_suffix

    def execute_with_papermill(self, timeout: int = 300,
                                output_path: Optional[Path] = None,
                                batch_mode: bool = False,
                                kernel_override: Optional[str] = None,
                                cwd_override: Optional[Path] = None,
                                env_extra: Optional[dict] = None,
                                scrub_keys: bool = False) -> NotebookExecutionResult:
        """Execute notebook using Papermill.

        Args:
            timeout: Maximum execution time in seconds.
            output_path: Path for the output notebook (default: <name>_output.ipynb).
            batch_mode: If True, set BATCH_MODE=true in the notebook environment.
            kernel_override: Force a specific kernel name instead of auto-detection.
            cwd_override: Execute from this directory instead of the notebook's parent.
            env_extra: Additional environment variables to inject into the subprocess.
            scrub_keys: If True, remove LLM API keys from the subprocess environment
                        to force deterministic mock paths.

        Noyaux dont le nom contient « lean » : Papermill tourne dans le
        processus courant ; aucun paramètre n'est injecté (``batch_mode``
        passe par la variable d'environnement BATCH_MODE) et ``timeout``
        n'est pas appliqué.
        """
        # Use base executor if available
        if self._base_executor:
            params = {"BATCH_MODE": "true"} if batch_mode else None
            result = self._base_executor.execute_with_papermill(
                str(self.path),
                output_path=str(output_path) if output_path else None,
                parameters=params,
                kernel_name=kernel_override,
                timeout=timeout,
                cwd_override=str(cwd_override) if cwd_override else None,
                env_extra=env_extra,
                scrub_keys=scrub_keys,
            )
            return NotebookExecutionResult(
                path=str(self.path),
                success=result.success,
                kernel=result.kernel,
                execution_time=result.duration,
                message=("SUCCESS" if result.success else "; ".join(result.errors))
                        + lean_errors_suffix(result.lean_errors)
            )

        # Fallback implementation
        kernel = kernel_override or self.detect_kernel_name()
        start_time = time.time()

        if output_path is None:
            output_path = self.path.parent / f"{self.path.stem}_output.ipynb"

        # Resolve to absolute paths before passing to papermill.
        # Papermill changes cwd via --cwd, so relative input/output paths
        # would break after the directory change.
        abs_input = self.path.resolve()
        abs_output = output_path.resolve()
        abs_cwd = (cwd_override or self.path.parent).resolve()

        # WSL-based kernels need longer startup
        start_timeout = 120 if 'wsl' in kernel or kernel == 'smartcontracts' else 60

        # lean4 kernels need in-process Papermill (subprocess can't register translators)
        is_lean_kernel = 'lean' in kernel.lower()
        if is_lean_kernel:
            try:
                import papermill as pm
                from papermill.translators import PapermillTranslators, PythonTranslator
                _t = PapermillTranslators()
                for _k in ('lean4', 'lean4-wsl', 'lean'):
                    _t.register(_k, PythonTranslator)

                # Apply env changes for in-process execution (temporary)
                new_env = {"BATCH_MODE": "true"} if batch_mode else {}
                new_env.update(env_extra or {})
                _old_env = {}
                if scrub_keys:
                    for key in self.SCRUB_KEYS:
                        if key in os.environ:
                            _old_env[key] = os.environ.pop(key)
                for key, val in new_env.items():
                    _old_env.setdefault(key, os.environ.get(key))
                    os.environ[key] = val
                try:
                    pm.execute_notebook(
                        str(abs_input), str(abs_output),
                        kernel_name=kernel,
                        start_timeout=start_timeout,
                        cwd=str(abs_cwd)
                    )
                finally:
                    # Restore original env
                    for key, val in _old_env.items():
                        if val is None:
                            os.environ.pop(key, None)
                        else:
                            os.environ[key] = val

                execution_time = time.time() - start_time
                cell_errors, lean_suffix = self._cell_errors_and_copy_back(abs_output, abs_input)
                return NotebookExecutionResult(
                    path=str(self.path), success=not cell_errors, kernel=kernel,
                    execution_time=execution_time,
                    message=(f"CELL ERRORS: {'; '.join(cell_errors[:5])}" if cell_errors
                             else f"SUCCESS (kernel={kernel}, in-process)") + lean_suffix
                )
            except Exception as e:
                execution_time = time.time() - start_time
                return NotebookExecutionResult(
                    path=str(self.path), success=False, kernel=kernel,
                    execution_time=execution_time, message=f"FAILED: {e}"
                )

        cmd = [
            sys.executable, "-m", "papermill",
            str(abs_input), str(abs_output),
            "--kernel", kernel, "--cwd", str(abs_cwd),
            "--start-timeout", str(start_timeout),
        ]
        # Build subprocess environment with BATCH_MODE propagated as env var
        # (notebooks read os.getenv("BATCH_MODE"), not Papermill -p params)
        sub_env = None
        if batch_mode or env_extra or scrub_keys:
            sub_env = dict(os.environ)
            if batch_mode:
                cmd.extend(["-p", "BATCH_MODE", "true"])
                sub_env["BATCH_MODE"] = "true"
            if scrub_keys:
                for key in self.SCRUB_KEYS:
                    sub_env.pop(key, None)
            if env_extra:
                sub_env.update(env_extra)

        try:
            result = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=timeout, env=sub_env)
            execution_time = time.time() - start_time

            # Papermill returns 0 even when cells fail — check output notebook.
            # Copy back even then, so the user can see which cells failed.
            if result.returncode == 0:
                cell_errors, lean_suffix = self._cell_errors_and_copy_back(abs_output, abs_input)
                return NotebookExecutionResult(
                    path=str(self.path), success=not cell_errors, kernel=kernel,
                    execution_time=execution_time,
                    message=(f"CELL ERRORS: {'; '.join(cell_errors[:5])}" if cell_errors
                             else f"SUCCESS (kernel={kernel})") + lean_suffix
                )
            else:
                return NotebookExecutionResult(
                    path=str(self.path), success=False, kernel=kernel,
                    execution_time=execution_time,
                    message=f"FAILED: {result.stderr[-500:] if result.stderr else 'Unknown error'}"
                )
        except subprocess.TimeoutExpired:
            return NotebookExecutionResult(
                path=str(self.path), success=False, kernel=kernel,
                execution_time=timeout, message=f"TIMEOUT ({timeout}s)"
            )
        except Exception as e:
            return NotebookExecutionResult(
                path=str(self.path), success=False, kernel=kernel,
                execution_time=time.time() - start_time, message=f"ERROR: {e}"
            )

    def execute_cell_by_cell(self, timeout: int = 60,
                              verbose: bool = False,
                              kernel_override: Optional[str] = None) -> NotebookExecutionResult:
        """Execute notebook cell by cell using jupyter_client."""
        # Use base executor if available
        if self._base_executor:
            self._base_executor.verbose = verbose
            result = self._base_executor.execute_notebook_cell_by_cell(
                str(self.path), timeout_per_cell=timeout,
                kernel_name=kernel_override,
            )
            msg = (
                f"Executed {result.executed_cells} cells: "
                f"{result.executed_cells - result.failed_cells} OK, "
                f"{result.failed_cells} errors"
            )
            if result.errors:
                msg += f" | Details: {'; '.join(result.errors[:3])}"

            return NotebookExecutionResult(
                path=str(self.path),
                success=result.success,
                kernel=result.kernel,
                total_cells=result.total_cells,
                executed_cells=result.executed_cells,
                success_cells=result.executed_cells - result.failed_cells,
                error_cells=result.failed_cells,
                execution_time=result.duration,
                message=msg,
            )

        # Fallback: minimal implementation
        try:
            import jupyter_client
        except ImportError:
            return NotebookExecutionResult(
                path=str(self.path), success=False, kernel="unknown",
                message="jupyter_client not installed: pip install jupyter_client"
            )

        if not self.analyzer.is_valid:
            return NotebookExecutionResult(
                path=str(self.path), success=False, kernel="unknown",
                message="Could not load notebook"
            )

        kernel_name = self.detect_kernel_name()
        return NotebookExecutionResult(
            path=str(self.path), success=False, kernel=kernel_name,
            message="Cell-by-cell execution requires notebook_helpers. Install with: from notebook_helpers import NotebookExecutor"
        )


# =============================================================================
# NOTEBOOK DISCOVERER
# =============================================================================

def discover_notebooks(target: str, repo_root: Optional[Path] = None,
                       python_only: bool = False, dotnet_only: bool = False,
                       recursive: bool = True) -> List[Path]:
    """Discover notebooks based on target specification"""
    if repo_root is None:
        repo_root = get_repo_root()

    notebooks = []

    if target.endswith('.ipynb'):
        path = Path(target) if Path(target).is_absolute() else repo_root / target
        if path.exists():
            notebooks.append(path)
    elif target.lower() == 'all':
        for family_name, config in NOTEBOOK_FAMILIES.items():
            family_path = repo_root / config['path']
            if family_path.exists():
                for nb in family_path.rglob('*.ipynb') if recursive else family_path.glob('*.ipynb'):
                    if not should_skip(nb):
                        notebooks.append(nb)
    elif target in NOTEBOOK_FAMILIES:
        config = NOTEBOOK_FAMILIES[target]
        family_path = repo_root / config['path']
        if family_path.exists():
            for nb in family_path.rglob('*.ipynb') if recursive else family_path.glob('*.ipynb'):
                if not should_skip(nb):
                    exclude = config.get('exclude_subdirs', [])
                    if not any(ex in str(nb) for ex in exclude):
                        notebooks.append(nb)
    else:
        # Try as a path
        path = Path(target) if Path(target).is_absolute() else repo_root / target
        if path.exists():
            if path.is_file():
                notebooks.append(path)
            else:
                for nb in path.rglob('*.ipynb') if recursive else path.glob('*.ipynb'):
                    if not should_skip(nb):
                        notebooks.append(nb)

    # Filter by kernel type
    if python_only or dotnet_only:
        filtered = []
        for nb in notebooks:
            analyzer = NotebookAnalyzer(nb)
            kernel = analyzer.kernel.lower()
            if python_only and 'python' in kernel:
                filtered.append(nb)
            elif dotnet_only and ('.net' in kernel or 'dotnet' in kernel):
                filtered.append(nb)
        notebooks = filtered

    return sorted(set(notebooks))


# =============================================================================
# CLI COMMANDS
# =============================================================================

def cmd_validate(args):
    """Validate notebooks"""
    repo_root = get_repo_root()
    notebooks = discover_notebooks(
        args.target, repo_root,
        python_only=args.python_only,
        dotnet_only=args.dotnet_only
    )

    if not notebooks:
        print_error(f"No notebooks found for target: {args.target}")
        return 1

    print_info(f"Found {len(notebooks)} notebook(s) to validate")

    results = []
    for nb_path in notebooks:
        validator = NotebookValidator(nb_path)
        validation = validator.validate_structure()

        if not args.quick:
            content_issues = validator.validate_content()
            validation.issues.extend(content_issues)

        results.append(validation)

        status_icon = {'OK': '+', 'WARNING': '~', 'ERROR': '!', 'MISSING': 'x', 'INVALID': 'x'}
        icon = status_icon.get(validation.status, '?')

        if args.verbose or validation.status in ['ERROR', 'MISSING']:
            print(f"  [{icon}] {nb_path.name}: {validation.status} "
                  f"({validation.total_cells} cells, {validation.error_count} errors)")

            if args.verbose:
                for issue in validation.issues[:5]:
                    print(f"      [{issue.issue_type}] Cell {issue.cell_index}: {issue.message[:60]}")

    # Summary
    print_section("SUMMARY")
    ok_count = len([r for r in results if r.status == 'OK'])
    error_count = len([r for r in results if r.status == 'ERROR'])
    warning_count = len([r for r in results if r.status == 'WARNING'])

    print(f"  OK: {ok_count}")
    print(f"  Warnings: {warning_count}")
    print(f"  Errors: {error_count}")

    if args.json:
        print(json.dumps([{
            'path': r.path,
            'status': r.status,
            'issues': [asdict(i) for i in r.issues]
        } for r in results], indent=2))

    return 1 if error_count > 0 else 0


def cmd_skeleton(args):
    """Extract notebook skeletons"""
    repo_root = get_repo_root()
    notebooks = discover_notebooks(args.path, repo_root, recursive=args.recursive)

    if not notebooks:
        print_error(f"No notebooks found at: {args.path}")
        return 1

    skeletons = []
    for nb_path in notebooks:
        analyzer = NotebookAnalyzer(nb_path)
        skeleton = analyzer.get_skeleton(include_code_preview=args.code_preview)
        skeletons.append(skeleton)

    # Format output
    if args.output == 'json':
        print(json.dumps([s.to_dict() for s in skeletons], indent=2, ensure_ascii=False))
    elif args.output == 'markdown':
        print(_format_markdown_table(skeletons, Path(args.path)))
    else:
        print(_format_summary(skeletons))

    return 0


def _format_markdown_table(skeletons: List[NotebookSkeleton], base_path: Path) -> str:
    """Format skeletons as markdown table"""
    lines = ["| # | Notebook | Kernel | Cells | Duration | Main Sections |",
             "|---|----------|--------|-------|----------|---------------|"]

    for i, nb in enumerate(skeletons, 1):
        num_match = re.search(r'-(\d+)-', nb.name)
        num = num_match.group(1) if num_match else str(i)

        main_sections = [s.title for s in nb.sections if s.level == 2][:3]
        sections_str = ', '.join(main_sections) if main_sections else '-'
        if len(sections_str) > 40:
            sections_str = sections_str[:37] + '...'

        duration = f"~{nb.estimated_duration} min" if nb.estimated_duration else '-'

        lines.append(f"| {num} | [{nb.name}]({nb.name}.ipynb) | {nb.kernel} | "
                    f"{nb.total_cells} | {duration} | {sections_str} |")

    return '\n'.join(lines)


def _format_summary(skeletons: List[NotebookSkeleton]) -> str:
    """Format brief summary"""
    total_cells = sum(s.total_cells for s in skeletons)
    total_duration = sum(s.estimated_duration or 0 for s in skeletons)

    lines = [
        f"Notebooks: {len(skeletons)}",
        f"Total cells: {total_cells}",
        f"Estimated duration: ~{total_duration} min ({total_duration//60}h{total_duration%60:02d})",
        "",
        "Notebooks:"
    ]

    for skel in skeletons:
        sections_count = len([s for s in skel.sections if s.level == 2])
        lines.append(f"  - {skel.name}: {skel.total_cells} cells, {sections_count} sections")

    return '\n'.join(lines)


def cmd_analyze(args):
    """Analyze notebook outputs"""
    repo_root = get_repo_root()
    notebooks = discover_notebooks(args.path, repo_root)

    if not notebooks:
        print_error(f"No notebooks found at: {args.path}")
        return 1

    all_analyses = []
    for nb_path in notebooks:
        analyzer = NotebookAnalyzer(nb_path)
        analysis = analyzer.get_cell_outputs_analysis()
        analysis['notebook'] = nb_path.name
        all_analyses.append(analysis)

        status = "!" if analysis['cells_with_errors'] > 0 else (
            "~" if analysis['cells_without_output'] > 0 else "+"
        )
        print(f"  [{status}] {nb_path.name}: "
              f"{analysis['code_cells']} code, "
              f"{analysis['cells_with_output']} output, "
              f"{analysis['cells_with_errors']} errors")

        if args.verbose and analysis['errors']:
            for err in analysis['errors'][:3]:
                print(f"      [ERROR] Cell {err['cell_index']}: {err['ename']}: {err['evalue'][:50]}")

    if args.json:
        print(json.dumps(all_analyses, indent=2))

    return 0


def cmd_count_by_subdir(args):
    """Count notebooks per sub-folder under one or all series (#4959 tooling).

    Wrapper around scripts/notebook_tools/count_notebooks_by_series.py pure
    functions so the count is reachable as a sub-command of the unified CLI
    (rule: never spawn an isolated scripts/quantconnect/<count>.py — see #4959
    dispatcher ai-01 msg-20260806T182709).
    """
    # Local import so the heavy module is not pulled in by other subcommands.
    _tools_dir = Path(__file__).resolve().parent
    if str(_tools_dir) not in sys.path:
        sys.path.insert(0, str(_tools_dir))
    try:
        from count_notebooks_by_series import (
            count_notebooks_in_dir,
            extract_readme_count,
            SERIES_ORDER,
            NOTEBOOKS_DIR,
            EXCLUDE_ALWAYS,
        )
    except ImportError as exc:
        print_error(f"count_notebooks_by_series module unavailable: {exc}")
        return 1

    pedagogical = not args.all
    results: Dict[str, Any] = {}

    if args.series:
        series_dirs = [NOTEBOOKS_DIR / args.series]
    else:
        if not NOTEBOOKS_DIR.is_dir():
            print_error(f"MyIA.AI.Notebooks directory not found: {NOTEBOOKS_DIR}")
            return 1
        series_dirs = sorted(NOTEBOOKS_DIR.iterdir())

    for series_dir in series_dirs:
        if not series_dir.is_dir():
            continue
        if series_dir.name in EXCLUDE_ALWAYS or series_dir.name.startswith("."):
            continue
        counts = count_notebooks_in_dir(series_dir, pedagogical=pedagogical)
        if counts["total"] > 0 or args.series:
            results[series_dir.name] = counts

    if args.check_readme:
        print()
        print(f"{'Series':<18} {'Actual':>7} {'README':>7} {'Status':<12}")
        print("-" * 50)
        for name in SERIES_ORDER:
            if name not in results:
                continue
            actual = results[name]["total"]
            readme_path = NOTEBOOKS_DIR / name / "README.md"
            declared = extract_readme_count(readme_path)
            if declared is None:
                status = "no count"
                declared_str = "?"
            elif actual == declared:
                status = "OK"
                declared_str = str(declared)
            else:
                status = "MISMATCH"
                declared_str = str(declared)
            print(f"{name:<18} {actual:>7} {declared_str:>7} {status:<12}")
        total_all = sum(r["total"] for r in results.values())
        print(f"\nTotal: {total_all} notebooks in {len(results)} series")
        if not args.json:
            return 0

    if args.json:
        # Emit JSON only when explicitly requested (also when --check-readme + --json).
        if args.check_readme:
            enriched: Dict[str, Any] = {}
            for name, counts in results.items():
                readme_path = NOTEBOOKS_DIR / name / "README.md"
                declared = extract_readme_count(readme_path)
                entry = dict(counts)
                entry["readme_declared"] = declared
                if declared is not None:
                    entry["status"] = "OK" if declared == counts["total"] else "MISMATCH"
                else:
                    entry["status"] = "no count"
                enriched[name] = entry
            print(json.dumps(enriched, indent=2, ensure_ascii=False))
        else:
            print(json.dumps(results, indent=2, ensure_ascii=False))
        return 0

    # Human-readable mode (default).
    mode = "pedagogical" if pedagogical else "all"
    print()
    print(f"Notebook counts by series ({mode})")
    print("=" * 50)

    total_all = 0
    for name in SERIES_ORDER:
        if name not in results:
            continue
        total = results[name]["total"]
        subs = results[name]["by_subfolder"]
        total_all += total

        sub_detail = ""
        if subs:
            top_subs = sorted(subs.items(), key=lambda x: -x[1])[:3]
            sub_detail = " (" + ", ".join(f"{k}: {v}" for k, v in top_subs) + ")"
        print(f"  {name:<18} {total:>4} notebooks{sub_detail}")

    remaining = sum(
        r["total"] for name, r in results.items()
        if name not in SERIES_ORDER
    )
    if remaining:
        print(f"  {'(other)':<18} {remaining:>4} notebooks")

    print("=" * 50)
    print(f"  {'TOTAL':<18} {total_all + remaining:>4} notebooks in {len(results)} series")

    return 0


def cmd_check_env(args):
    """Check environment for a notebook family"""
    family = args.family

    if family not in NOTEBOOK_FAMILIES:
        print_error(f"Unknown family: {family}")
        print(f"Available families: {', '.join(NOTEBOOK_FAMILIES.keys())}")
        return 1

    print_section(f"ENVIRONMENT CHECK: {family}")

    checker = EnvironmentChecker(family)
    result = checker.check()

    for component, status in result.components.items():
        version = result.versions.get(component, '')
        version_str = f" ({version})" if version else ""
        if status:
            print_ok(f"{component}{version_str}")
        else:
            print_error(f"{component}")

    for error in result.errors:
        print_warning(error)

    print()
    if result.ready:
        print_ok("Environment ready")
        return 0
    else:
        print_error("Environment not ready")
        return 1


def cmd_execute(args):
    """Execute notebooks"""
    repo_root = get_repo_root()
    notebooks = discover_notebooks(
        args.target, repo_root,
        python_only=args.python_only,
        dotnet_only=args.dotnet_only
    )

    if not notebooks:
        print_error(f"No notebooks found for target: {args.target}")
        return 1

    # Parse --env KEY=VAL pairs into a dict
    env_extra = {}
    for pair in getattr(args, 'env', []) or []:
        if '=' not in pair:
            print_error(f"Invalid --env format: {pair!r} (expected KEY=VAL)")
            return 1
        key, val = pair.split('=', 1)
        env_extra[key] = val

    # Parse --cwd
    cwd_override = Path(args.cwd).resolve() if args.cwd else None

    # Resolve kernel override
    kernel_override = args.kernel or None

    print_info(f"Found {len(notebooks)} notebook(s) to execute")
    if kernel_override:
        print_info(f"  Kernel override: {kernel_override}")
    if cwd_override:
        print_info(f"  CWD override: {cwd_override}")
    if env_extra:
        print_info(f"  Extra env: {list(env_extra.keys())}")
    if args.scrub_keys:
        print_info(f"  Scrub keys: ON ({len(NotebookExecutor.SCRUB_KEYS)} keys)")

    results = []
    for nb_path in notebooks:
        executor = NotebookExecutor(nb_path)
        kernel = kernel_override or executor.detect_kernel_name()

        print(f"\n[{nb_path.name}] (kernel: {kernel})")

        if args.cell_by_cell:
            result = executor.execute_cell_by_cell(
                timeout=args.timeout,
                verbose=args.verbose,
                kernel_override=kernel_override,
            )
        else:
            # -v doit aussi faire parler l'executeur (parametres non injectes)
            if args.verbose and executor._base_executor:
                executor._base_executor.verbose = True
            result = executor.execute_with_papermill(
                timeout=args.timeout,
                batch_mode=args.batch_mode,
                kernel_override=kernel_override,
                cwd_override=cwd_override,
                env_extra=env_extra or None,
                scrub_keys=args.scrub_keys,
            )

        results.append(result)

        status_icon = '+' if result.success else '!'
        print(f"  [{status_icon}] {result.message}")

        if args.verbose and result.cell_results:
            errors = [r for r in result.cell_results if not r.success and r.error]
            if errors:
                for err in errors[:3]:
                    print(f"      Cell {err.index}: {err.error[:80]}")

    # Summary
    print_section("EXECUTION SUMMARY")
    success_count = len([r for r in results if r.success])
    error_count = len(results) - success_count
    total_time = sum(r.execution_time for r in results)

    print(f"  Success: {success_count}")
    print(f"  Failed: {error_count}")
    print(f"  Total time: {total_time:.1f}s")

    if args.json:
        print(json.dumps([{
            'path': r.path,
            'success': r.success,
            'kernel': r.kernel,
            'execution_time': r.execution_time,
            'message': r.message
        } for r in results], indent=2))

    return 1 if error_count > 0 else 0


def _load_golden_set_manifest(manifest_path):
    """Load and validate the golden-set manifest (golden_set.yml).

    Returns the parsed dict. Raises SystemExit(2) on malformed manifest so CI
    fails loudly (setup error) rather than silently executing nothing.
    """
    try:
        import yaml  # part of the golden-set lockfile (PyYAML)
    except ImportError:
        print_error(
            "golden-set needs PyYAML. Install the lockfile:\n"
            "  python -m pip install -r scripts/notebook_tools/golden_set.lock.txt"
        )
        raise SystemExit(2)

    if not manifest_path.exists():
        print_error(f"Golden-set manifest not found: {manifest_path}")
        raise SystemExit(2)

    with manifest_path.open(encoding="utf-8") as fh:
        manifest = yaml.safe_load(fh)

    if not isinstance(manifest, dict) or "notebooks" not in manifest:
        print_error(f"Malformed manifest (missing 'notebooks' key): {manifest_path}")
        raise SystemExit(2)

    return manifest


def cmd_golden_set(args):
    """Execute the certified-reproducible golden-set (H.7 P3, axe A #4208 / #4209).

    Reads scripts/notebook_tools/golden_set.yml, executes each pinned notebook
    end-to-end via Papermill, and reports PASS/FAIL. The CI job (PR 2 #4209)
    consumes this command's exit code + --json output.

    With --json, human progress output goes to STDERR and a single clean JSON
    object goes to STDOUT (so CI can `cmd ... > result.json` reliably).
    """
    repo_root = get_repo_root()
    default_manifest = Path(__file__).resolve().parent / "golden_set.yml"
    manifest_path = Path(args.manifest).resolve() if args.manifest else default_manifest

    # When --json is set, route all human-readable progress to stderr so stdout
    # carries ONLY the JSON object (CI parsing contract).
    def _log(msg):
        (sys.stderr if args.json else sys.stdout).write(str(msg) + "\n")

    manifest = _load_golden_set_manifest(manifest_path)
    meta = manifest.get("meta", {})
    entries = manifest["notebooks"]
    default_timeout = meta.get("timeout_per_notebook_s", 600)
    timeout = args.timeout if args.timeout is not None else default_timeout

    _log("=" * 60)
    _log("GOLDEN-SET EXECUTION")
    _log("=" * 60)
    _log(f"Manifest: {manifest_path}")
    _log(f"Notebooks declared: {len(entries)}")
    _log(f"Timeout per notebook: {timeout}s")
    if meta.get("lockfile"):
        _log(f"Pinned lockfile: {meta['lockfile']} (install: pip install -r {meta['lockfile']})")

    results = []
    for entry in entries:
        nb_rel = entry["path"]
        nb_path = (repo_root / nb_rel).resolve()
        title = entry.get("title", nb_rel)
        series = entry.get("series", "?")

        if not nb_path.exists():
            _log(f"\n[{nb_rel}]")
            _log(f"  [!] MISSING on disk (skip)")
            results.append({
                "path": nb_rel, "series": series, "title": title,
                "success": False, "kernel": None, "execution_time": 0.0,
                "message": "notebook missing on disk",
            })
            continue

        executor = NotebookExecutor(nb_path)
        kernel = executor.detect_kernel_name()
        _log(f"\n[{nb_rel}] (kernel: {kernel}) -- {title}")

        result = executor.execute_with_papermill(
            timeout=timeout,
            batch_mode=False,
            kernel_override=None,
            cwd_override=None,
            env_extra=None,
            scrub_keys=args.scrub_keys,
        )

        status_icon = "+" if result.success else "!"
        _log(f"  [{status_icon}] {result.message} ({result.execution_time:.1f}s)")

        results.append({
            "path": nb_rel, "series": series, "title": title,
            "success": result.success, "kernel": result.kernel,
            "execution_time": result.execution_time, "message": result.message,
        })

    # Summary
    success_count = sum(1 for r in results if r["success"])
    fail_count = len(results) - success_count
    total_time = sum(r["execution_time"] for r in results)
    _log("=" * 60)
    _log("GOLDEN-SET SUMMARY")
    _log("=" * 60)
    _log(f"  Passed: {success_count}/{len(results)}")
    _log(f"  Failed: {fail_count}")
    _log(f"  Total time: {total_time:.1f}s")
    if fail_count:
        _log("  Failures:")
        for r in results:
            if not r["success"]:
                _log(f"    - {r['path']}: {r['message']}")

    summary = {
        "passed": fail_count == 0,
        "success_count": success_count,
        "total": len(results),
        "notebooks": results,
    }
    if args.json:
        # Single clean JSON object to STDOUT (CI contract).
        print(json.dumps(summary, indent=2))

    return 1 if fail_count > 0 else 0


def _fix_source_newlines(src):
    """Surgically fix a nbformat ``source`` list at GENUINELY-glued boundaries only.

    A boundary between ``src[k]`` and ``src[k+1]`` is genuinely corrupt when
    ``''.join`` glues two tokens with no separator at all: ``src[k]`` is non-empty and
    does not end in ``'\\n'`` or whitespace AND ``src[k+1]`` does not start in ``'\\n'``
    or whitespace. Trailing/leading spaces (mid-paragraph chunks) or an existing
    ``'\\n'`` on either side already render correctly and are cosmetic false positives
    -- left untouched.

    ``src[k]`` must also be non-empty: a break materialises as the terminator of the
    line to its LEFT, so an empty element is never a terminator. Promoting ``''`` to
    ``'\\n'`` manufactures a blank line that the render did not have (measured on 4
    cells of the repo, +7 blank lines, one of them a 76-element code cell going from
    0 to 7 blanks between code lines). See #17550.

    Returns ``(new_src, changed)``: ``new_src`` is the (possibly fixed) source list,
    ``changed`` is True iff at least one boundary was fixed. When unchanged, ``new_src``
    is the input list object itself (callers may rely on identity to skip re-serialization).
    """
    if not isinstance(src, list) or len(src) <= 1:
        return src, False
    _WS = (' ', '\t')
    genuine = [
        k for k in range(len(src) - 1)
        if src[k] and not src[k].endswith('\n') and not src[k].endswith(_WS)
        and not src[k + 1].startswith('\n') and not src[k + 1].startswith(_WS)
    ]
    if not genuine:
        return src, False
    new_src = list(src)
    for k in genuine:
        if not new_src[k].endswith('\n'):
            new_src[k] = new_src[k] + '\n'
    return new_src, True


def cmd_normalize_source_newlines(args):
    """Normalize nbformat `source` arrays where a GENUINE line-merge corrupts the cell.

    Fixes a silent corruption (#5005): some notebooks store `source` as a JSON list
    whose elements lack the trailing newline mandated by the nbformat spec. When
    `''.join(source)` glues two non-whitespace tokens with no separator at all, a
    leading line-comment (`#` in Python, `//` in C#) can swallow the entire cell, or
    two markdown lines merge into one. Adding '\\n' at the genuinely-glued boundary
    restores the intended line structure without touching source content, execution
    counts, or outputs.

    A boundary src[k]/src[k+1] is treated as genuine ONLY when neither side carries a
    separator -- src[k] is non-empty and does not end in '\\n' or whitespace AND
    src[k+1] does not start in '\\n' or whitespace. Boundaries with a trailing/leading
    space (mid-paragraph chunks) or an existing '\\n' on either side render correctly
    already and are left untouched (cosmetic false positives). The earlier blanket form
    added '\\n' to every non-last element unconditionally, which doubled existing
    newlines ('\\n\\n' -> '\\n\\n\\n\\n') and broke flowing markdown prose; this surgical
    form touches only the genuinely-glued boundaries and preserves everything else
    byte-identical. See #5005 (root cause), #5094 (tool fix), #5093 (closed, the
    corruption the blanket form caused), #4956 (.NET/Python parity marathon), #17550
    (the non-empty condition: an empty element is not a line terminator).
    """
    repo_root = get_repo_root()
    notebooks = discover_notebooks(
        args.target, repo_root,
        python_only=args.python_only,
        dotnet_only=args.dotnet_only
    )

    if not notebooks:
        print_error(f"No notebooks found for target: {args.target}")
        return 1

    print_info(f"Scanning {len(notebooks)} notebook(s) for source-newline corruption")

    total_fixed_cells = 0
    total_fixed_files = 0
    per_file = []

    for nb_path in notebooks:
        try:
            with open(nb_path, 'r', encoding='utf-8') as f:
                nb = json.load(f)
        except (json.JSONDecodeError, OSError) as exc:
            print_error(f"Could not read {nb_path}: {exc}")
            continue

        fixed_cells = 0
        for cell in nb.get('cells', []):
            if cell.get('cell_type') not in ('code', 'markdown'):
                continue
            src = cell.get('source')
            # source may be a list (split form) or a string (already-joined form).
            # Only the list form can carry this corruption; a string is nbformat-valid as-is.
            if not isinstance(src, list) or len(src) <= 1:
                continue
            # Surgical fix at GENUINELY-glued boundaries only (see _fix_source_newlines).
            # The earlier blanket form doubled existing newlines and broke flowing prose;
            # this touches only boundaries where ''.join glues two non-whitespace tokens.
            new_src, changed = _fix_source_newlines(src)
            if changed:
                cell['source'] = new_src
                fixed_cells += 1

        if fixed_cells > 0:
            total_fixed_cells += fixed_cells
            total_fixed_files += 1
            per_file.append({'path': str(nb_path), 'fixed_cells': fixed_cells})
            if args.apply:
                # Write back: UTF-8 without BOM, preserve list-form source, stable indent.
                with open(nb_path, 'w', encoding='utf-8') as f:
                    json.dump(nb, f, ensure_ascii=False, indent=1)
                    f.write('\n')
            status = "FIXED" if args.apply else "DRY-RUN (would fix)"
            if args.verbose:
                print(f"  [{status}] {nb_path.name}: {fixed_cells} cell(s)")

    print_section("SUMMARY")
    mode = "APPLIED" if args.apply else "DRY-RUN (--apply to write)"
    print(f"  Mode: {mode}")
    print(f"  Files with corruption: {total_fixed_files}")
    print(f"  Total cells fixed: {total_fixed_cells}")

    if args.json:
        print(json.dumps({
            'mode': mode,
            'files_with_corruption': total_fixed_files,
            'total_cells_fixed': total_fixed_cells,
            'per_file': per_file,
        }, indent=2, ensure_ascii=False))

    # Exit 0 in dry-run regardless (it's a report); exit 0 after apply too.
    # A non-zero exit is reserved for unreadable notebooks (handled above per-file).
    return 0


def cmd_normalize_source_charsplit(args):
    """Re-join source lists where every character was split into its own element.

    Fixes a second corruption pattern detected during the #5005 blast-radius sweep:
    some code cells store `source` as a list of ~700-1400 single-character strings
    (no newline anywhere), where the canonical nbformat form is ~20-60 line strings
    each ending in `\\n`. `''.join(source)` reconstructs the intended text verbatim,
    so this transform is semantics-preserving: `execution_count`, `outputs`, and the
    rendered cell content are all unchanged -- only the on-disk `source` shape moves
    from per-char list to per-line list.

    Detection heuristic: a source list is "char-split" when most of its elements
    have length <= 2 (typical for ASCII code split per character) AND the joined
    text contains the newlines that the list form is missing. Threshold = at least
    50 short elements AND short/total ratio >= 0.5. False positives are prevented by
    the post-join invariant: the new list equals `text.splitlines(keepends=True)` of
    the joined source, so `''.join(new) == ''.join(old)` always holds when applied.

    Complements `normalize-source-newlines` (#5028, newline-missing-trailing):
    - newline-miss: elements present and correctly sized but lack trailing `\\n`.
    - char-split: elements are per-character, no line structure at all.

    Same mergeable-without-re-exec invariant: outputs are preserved because the
    rendered text is byte-identical to the original (verified by `''.join(new) ==
    ''.join(old)`). See #5005 (root-cause firsthand), #5028 (sister fix).
    """
    repo_root = get_repo_root()
    notebooks = discover_notebooks(
        args.target, repo_root,
        python_only=args.python_only,
        dotnet_only=args.dotnet_only
    )

    if not notebooks:
        print_error(f"No notebooks found for target: {args.target}")
        return 1

    print_info(f"Scanning {len(notebooks)} notebook(s) for char-split source corruption")

    total_fixed_cells = 0
    total_fixed_files = 0
    per_file = []

    for nb_path in notebooks:
        try:
            with open(nb_path, 'r', encoding='utf-8') as f:
                nb = json.load(f)
        except (json.JSONDecodeError, OSError) as exc:
            print_error(f"Could not read {nb_path}: {exc}")
            continue

        fixed_cells = 0
        for cell in nb.get('cells', []):
            if cell.get('cell_type') not in ('code', 'markdown'):
                continue
            src = cell.get('source')
            # source may be a list (split form) or a string (already-joined form).
            # Only the list form can carry this corruption; a string is nbformat-valid as-is.
            if not isinstance(src, list) or len(src) <= 1:
                continue
            # Char-split heuristic: many short elements (typically 1 char each).
            n_short = sum(1 for el in src if isinstance(el, str) and len(el) <= 2)
            if n_short < max(50, len(src) * 0.5):
                continue
            # Invariant-preserving rebuild: join then splitlines with keepends.
            # `''.join(new) == ''.join(src)` is a structural property of splitlines(keepends=True),
            # so semantics (execution_count, outputs, rendered text) are preserved exactly.
            joined = ''.join(src)
            new_src = joined.splitlines(keepends=True)
            # Edge case: splitlines returns [] for an empty string; preserve that as empty list.
            # If joined is non-empty, splitlines returns at least one element; no collapse needed.
            cell['source'] = new_src
            fixed_cells += 1

        if fixed_cells > 0:
            total_fixed_cells += fixed_cells
            total_fixed_files += 1
            per_file.append({'path': str(nb_path), 'fixed_cells': fixed_cells})
            if args.apply:
                # Write back: UTF-8 without BOM, preserve list-form source, stable indent.
                with open(nb_path, 'w', encoding='utf-8') as f:
                    json.dump(nb, f, ensure_ascii=False, indent=1)
                    f.write('\n')
            status = "FIXED" if args.apply else "DRY-RUN (would fix)"
            if args.verbose:
                print(f"  [{status}] {nb_path.name}: {fixed_cells} cell(s)")

    print_section("SUMMARY")
    mode = "APPLIED" if args.apply else "DRY-RUN (--apply to write)"
    print(f"  Mode: {mode}")
    print(f"  Files with corruption: {total_fixed_files}")
    print(f"  Total cells fixed: {total_fixed_cells}")

    if args.json:
        print(json.dumps({
            'mode': mode,
            'files_with_corruption': total_fixed_files,
            'total_cells_fixed': total_fixed_cells,
            'per_file': per_file,
        }, indent=2, ensure_ascii=False))

    # Exit 0 in dry-run regardless (it's a report); exit 0 after apply too.
    # A non-zero exit is reserved for unreadable notebooks (handled above per-file).
    return 0


# --------------------------------------------------------------------------- #
#  figures-list / figures-extract (EPIC #5654 P0 — illustration des READMEs)   #
# --------------------------------------------------------------------------- #
def cmd_figures_list(args):
    """Inventorie les figures PNG des outputs de notebooks d'une serie.

    Source 1 de la doctrine #5654 : figures DEJA commitees comme preuve
    d'execution. Aucune image n'est extraite ; on produit le gisement pour
    choisir les illustrations en P1/P2.
    """
    from extract_readme_figures import list_figures, MAX_BYTES_DEFAULT
    repo_root = get_repo_root()
    serie_path = Path(args.serie)
    if not serie_path.is_absolute():
        # accepte un nom de serie (ex. "RL") resolu depuis la racine notebooks
        candidate = repo_root / "MyIA.AI.Notebooks" / args.serie
        if candidate.is_dir():
            serie_path = candidate
    try:
        inv = list_figures(serie_path, relative_to=repo_root)
    except FileNotFoundError as exc:
        print_error(str(exc))
        return 1
    if args.json:
        print(json.dumps(inv, indent=2, ensure_ascii=False))
        return 0
    print_section(f"FIGURES - {inv['serie']} ({inv['root']})")
    print(f"  {inv['n_figures']} figures PNG dans "
          f"{inv['n_notebooks_with_figures']} notebooks "
          f"({inv['total_bytes'] / 1024.0:.1f} KB total)")
    over = 0
    for r in inv["figures"]:
        dims = f"{r['width']}x{r['height']}" if r["width"] else "?x?"
        flag = " [>200KB]" if r["over_weight"] else ""
        if r["over_weight"]:
            over += 1
        nb_name = Path(r["notebook"]).name
        print(f"    {nb_name} cell {r['cell_index']} out {r['output_index']} "
              f"- {dims} - {r['bytes'] / 1024.0:.1f} KB{flag}")
    if over:
        print_warning(
            f"{over} figure(s) au-dessus du plafond {MAX_BYTES_DEFAULT // 1024} KB "
            f"(seront optimisees a l'extraction si PIL present)")
    return 0


def cmd_figures_extract(args):
    """Extrait une figure PNG d'une cellule vers assets/readme/ + MANIFEST.md.

    Le path ``notebook`` et l'option ``--serie-root`` acceptent un path absolu,
    un repo-relatif complet (``MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/notebook.ipynb``) ou un serie-relatif
    (``RL/x.ipynb``), via :func:`resolve_repo_path` (robuste quel que soit le cwd).
    """
    from extract_readme_figures import extract_figure, resolve_repo_path
    repo_root = get_repo_root()
    nb_path = resolve_repo_path(args.notebook, repo_root)
    serie_root = (resolve_repo_path(args.serie_root, repo_root)
                  if args.serie_root else None)
    out_path = Path(args.output)
    try:
        entry = extract_figure(
            nb_path, args.cell, args.output_index, out_path, args.alt,
            description_visuelle=args.description_visuelle,
            max_dim=args.max_dim, max_bytes=args.max_bytes,
            serie_root=serie_root,
            write_manifest=not args.no_manifest)
    except (ValueError, FileNotFoundError) as exc:
        print_error(str(exc))
        return 1
    opt_tag = "PIL optimise" if entry["used_pil"] else "raw (PIL absent)"
    print_ok(
        f"Extrait : {entry['output']} "
        f"({entry['bytes'] / 1024.0:.1f} KB, {opt_tag})")
    print(f"  source : {Path(entry['notebook']).name} "
          f"cellule {entry['cell_index']} output {entry['output_index']}")
    if entry["over_weight"]:
        print_warning(
            "Figure au-dessus du plafond poids - revoir le downscale "
            "ou selectionner une autre figure")
    return 0


# =============================================================================
# MAIN
# =============================================================================

def main():
    parser = argparse.ArgumentParser(
        description='Consolidated Notebook Tools for CoursIA',
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog=__doc__
    )

    subparsers = parser.add_subparsers(dest='command', help='Commands')

    # validate command
    p_validate = subparsers.add_parser('validate', help='Validate notebooks')
    p_validate.add_argument('target', nargs='?', default='all',
                           help='Notebook path, family name, or "all"')
    p_validate.add_argument('--quick', action='store_true',
                           help='Structure validation only')
    p_validate.add_argument('--python-only', action='store_true')
    p_validate.add_argument('--dotnet-only', action='store_true')
    p_validate.add_argument('--verbose', '-v', action='store_true')
    p_validate.add_argument('--json', action='store_true')

    # skeleton command
    p_skeleton = subparsers.add_parser('skeleton', help='Extract notebook skeletons')
    p_skeleton.add_argument('path', nargs='?', default='.',
                           help='Directory or notebook to analyze')
    p_skeleton.add_argument('--output', '-o', choices=['json', 'markdown', 'summary'],
                           default='summary')
    p_skeleton.add_argument('--recursive', '-r', action='store_true')
    p_skeleton.add_argument('--code-preview', action='store_true')

    # analyze command
    p_analyze = subparsers.add_parser('analyze', help='Analyze notebook outputs')
    p_analyze.add_argument('path', help='Directory or notebook to analyze')
    p_analyze.add_argument('--verbose', '-v', action='store_true')
    p_analyze.add_argument('--json', action='store_true')

    # count-by-subdir command (See #4959, ai-01 msg-20260806T182709: tooling d'abord)
    p_count = subparsers.add_parser(
        'count-by-subdir',
        help='Count notebooks per sub-folder under a series (or all series). '
             'Wrapper around count_notebooks_by_series.py — adds --check-readme '
             'comparison + JSON mode (See #4959).'
    )
    p_count.add_argument('--series', type=str, default=None,
                        help='Count only a specific series (e.g. Search). Default: all.')
    p_count.add_argument('--all', action='store_true',
                        help='Include research, examples, and archive notebooks '
                             '(default: pedagogical only).')
    p_count.add_argument('--check-readme', action='store_true',
                        help='Compare actual counts with README declarations.')
    p_count.add_argument('--json', action='store_true',
                        help='Machine-readable JSON output.')

    # check-env command
    p_env = subparsers.add_parser('check-env', help='Check environment for a family')
    p_env.add_argument('family', help='Notebook family name')

    # execute command
    p_execute = subparsers.add_parser('execute', help='Execute notebooks')
    p_execute.add_argument('target', nargs='?', default='all',
                          help='Notebook path, family name, or "all"')
    p_execute.add_argument('--cell-by-cell', action='store_true',
                          help='Execute cell by cell (for .NET/Lean notebooks)')
    p_execute.add_argument('--batch-mode', action='store_true',
                          help='Enable batch mode for interactive notebooks')
    p_execute.add_argument('--timeout', type=int, default=300,
                          help='Timeout per notebook/cell in seconds (default: 300)')
    p_execute.add_argument('--python-only', action='store_true')
    p_execute.add_argument('--dotnet-only', action='store_true')
    p_execute.add_argument('--kernel', type=str, default=None,
                          help='Force a specific kernel name (e.g. python3, .net-csharp)')
    p_execute.add_argument('--cwd', type=str, default=None,
                          help='Execute from this directory instead of notebook parent')
    p_execute.add_argument('--env', action='append', default=[], metavar='KEY=VAL',
                          help='Inject environment variable (repeatable, e.g. --env BATCH_MODE=true)')
    p_execute.add_argument('--scrub-keys', action='store_true',
                          help='Remove LLM API keys from subprocess env (force mock/deterministic path)')
    p_execute.add_argument('--verbose', '-v', action='store_true')
    p_execute.add_argument('--json', action='store_true')

    # golden-set command (H.7 P3, axe A #4208 / #4209)
    p_golden = subparsers.add_parser('golden-set',
                          help='Execute the certified-reproducible golden-set (H.7 P3)')
    p_golden.add_argument('--manifest', type=str, default=None,
                          help='Path to golden_set.yml (default: scripts/notebook_tools/golden_set.yml)')
    p_golden.add_argument('--timeout', type=int, default=None,
                          help=f'Override per-notebook timeout (manifest default applies)')
    p_golden.add_argument('--scrub-keys', action='store_true',
                          help='Remove LLM API keys from subprocess env')
    p_golden.add_argument('--json', action='store_true',
                          help='Emit machine-readable JSON (CI consumption)')

    # normalize-source-newlines command (#5005 fix)
    p_norm = subparsers.add_parser('normalize-source-newlines',
                         help='Fix code/markdown cells whose source list lacks trailing newlines (#5005)')
    p_norm.add_argument('target', nargs='?', default='all',
                        help='Notebook path, family name, or "all" (default: all)')
    p_norm.add_argument('--apply', action='store_true',
                        help='Write the fix back to disk (default: dry-run, report only)')
    p_norm.add_argument('--python-only', action='store_true')
    p_norm.add_argument('--dotnet-only', action='store_true')
    p_norm.add_argument('--verbose', '-v', action='store_true')
    p_norm.add_argument('--json', action='store_true')

    # normalize-source-charsplit command (#5005 fix, char-split pattern)
    p_cs = subparsers.add_parser('normalize-source-charsplit',
                       help='Re-join per-character source lists into per-line lists (See #5005)')
    p_cs.add_argument('target', nargs='?', default='all',
                      help='Notebook path, family name, or "all" (default: all)')
    p_cs.add_argument('--apply', action='store_true',
                      help='Write the fix back to disk (default: dry-run, report only)')
    p_cs.add_argument('--python-only', action='store_true')
    p_cs.add_argument('--dotnet-only', action='store_true')
    p_cs.add_argument('--verbose', '-v', action='store_true')
    p_cs.add_argument('--json', action='store_true')

    # figures-list command (EPIC #5654 P0 — inventaire des figures de notebooks)
    p_fl = subparsers.add_parser(
        'figures-list',
        help='Inventory PNG figures committed in notebook outputs (EPIC #5654)')
    p_fl.add_argument('serie',
                      help='Serie name (e.g. RL) or path under MyIA.AI.Notebooks/')
    p_fl.add_argument('--json', action='store_true',
                      help='Machine-readable JSON inventory')

    # figures-extract command (EPIC #5654 P0 — extraction + MANIFEST provenance)
    p_fe = subparsers.add_parser(
        'figures-extract',
        help='Extract a PNG figure from a notebook cell to assets/readme/ + MANIFEST (#5654)')
    p_fe.add_argument('notebook',
                      help='Notebook path or path under MyIA.AI.Notebooks/')
    p_fe.add_argument('--cell', type=int, required=True,
                      help='Cell index holding the figure output')
    p_fe.add_argument('--output-index', type=int, default=0,
                      help='Output index within the cell (default: 0)')
    p_fe.add_argument('--output', '-o', required=True,
                      help='Output PNG path (convention: <Serie>/assets/readme/<name>.png)')
    p_fe.add_argument('--alt', required=True,
                      help='French alt-text (accessibility, mandatory, EPIC #5654 HARD)')
    p_fe.add_argument('--description-visuelle', required=True,
                      help='Description visuelle de la figure (doctrine #5780 '
                           'amendee : ce que la figure MONTRE reellement, '
                           'distinct du sujet du notebook. Mandatory.)')
    p_fe.add_argument('--max-dim', type=int, default=1200,
                      help='Max dimension in px for PIL downscale (default: 1200)')
    p_fe.add_argument('--max-bytes', type=int, default=204800,
                      help='Weight cap in bytes (default: 200 KB, EPIC #5654 HARD)')
    p_fe.add_argument('--serie-root',
                      help='Serie root for relative path in MANIFEST (default: absolute)')
    p_fe.add_argument('--no-manifest', action='store_true',
                      help='Write the PNG but leave MANIFEST.md untouched. '
                           'For series with a CURATED MANIFEST (measured fields '
                           '+ dated audit blocks): the default append replaces '
                           'the same-named block and would drop them (#16275).')

    args = parser.parse_args()

    if not args.command:
        parser.print_help()
        return 0

    commands = {
        'validate': cmd_validate,
        'skeleton': cmd_skeleton,
        'analyze': cmd_analyze,
        'count-by-subdir': cmd_count_by_subdir,
        'check-env': cmd_check_env,
        'execute': cmd_execute,
        'golden-set': cmd_golden_set,
        'normalize-source-newlines': cmd_normalize_source_newlines,
        'normalize-source-charsplit': cmd_normalize_source_charsplit,
        'figures-list': cmd_figures_list,
        'figures-extract': cmd_figures_extract,
    }

    return commands[args.command](args)


if __name__ == '__main__':
    sys.exit(main())
