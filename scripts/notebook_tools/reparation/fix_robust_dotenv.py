"""Apply robust .env loading pattern to all GenAI notebooks

Pattern robuste avec env_loaded:
- Recherche .env dans TOUS les parents (pas juste GenAI_ROOT)
- Vérifie existence AVANT de charger
- Variable env_loaded pour confirmation
- WARNING si pas trouvé
"""
import json
from pathlib import Path

# Vrai pattern robuste (comme dans Audio notebooks)
ROBUST_PATTERN = '''# Chargement robuste de la configuration .env
from dotenv import load_dotenv
import os

# Recherche du .env dans tous les parents (pour Papermill qui change le cwd)
current_path = Path.cwd()
env_loaded = False
while current_path.name != "GenAI" and len(current_path.parts) > 1:
    env_path = current_path / ".env"
    if env_path.exists():
        load_dotenv(env_path)
        print(f".env charge depuis: {env_path}")
        env_loaded = True
        break
    current_path = current_path.parent

if not env_loaded:
    print("WARNING: .env non trouve, utilisation variables environnement")'''

def has_env_loading(source):
    """Check if cell contains .env loading code"""
    return any(keyword in source for keyword in ['load_dotenv', '.env', 'GENAI_ROOT'])

def needs_fix(source):
    """Check if cell has old pattern that needs fixing"""
    # Needs fix if has .env code but NOT robust pattern
    if not has_env_loading(source):
        return False
    return 'env_loaded' not in source

def fix_notebook(nb_path):
    """Apply robust pattern to a single notebook"""
    print(f"Processing {nb_path}...")

    with open(nb_path, 'r', encoding='utf-8') as f:
        nb = json.load(f)

    modified = False
    for i, cell in enumerate(nb['cells']):
        if cell['cell_type'] != 'code':
            continue

        source = ''.join(cell.get('source', []))

        if needs_fix(source):
            # Remove old .env loading code and insert robust pattern
            lines = cell.get('source', [])
            new_lines = []
            skipped_env_code = False

            for line in lines:
                # Skip old .env loading lines
                if any(keyword in line for keyword in [
                    'GENAI_ROOT = Path.cwd()',
                    'while GENAI_ROOT.name',
                    'while current_path.name',
                    'load_dotenv(',
                    'env_path =',
                    '.env"'
                ]):
                    if not skipped_env_code:
                        # Insert robust pattern at first removal
                        for pat_line in ROBUST_PATTERN.splitlines(keepends=True):
                            new_lines.append(pat_line if pat_line.endswith('\n') else pat_line + '\n')
                        skipped_env_code = True
                    # Skip this line
                else:
                    new_lines.append(line)

            if skipped_env_code:
                cell['source'] = new_lines
                modified = True
                print(f"  Fixed cell {i}")

    if modified:
        with open(nb_path, 'w', encoding='utf-8', newline='\n') as f:
            json.dump(nb, f, indent=1, ensure_ascii=False)
            f.write('\n')
        print(f"  -> Saved")
        return True
    else:
        print(f"  -> No changes (already robust or no .env code)")
        return False

def main():
    base = Path('MyIA.AI.Notebooks/GenAI')

    # Notebooks to fix (those with .env loading but not robust)
    categories = {
        'Image': [
            'Image/01-Foundation/Image-01-1-Generation-Image-Texte-API-Python.ipynb',
            'Image/01-Foundation/Image-01-2-Generation-Image-API-Python.ipynb',
            'Image/01-Foundation/Image-01-3-Basic-Image-Operations-Python.ipynb',
            'Image/01-Foundation/Image-01-4-Generation-Image-Locale-Forge-Python.ipynb',
            'Image/01-Foundation/Image-01-5-Edition-Image-Prompt-Python.ipynb',
            'Image/01-Foundation/Image-01-5b-Edition-Image-Prompt-Iterations-Python.ipynb',
            'Image/02-Advanced/Image-02-2-Generation-Image-Haute-Qualite-Python.ipynb',
            'Image/02-Advanced/Image-02-3-Generation-Image-MMDiT-Python.ipynb',
            'Image/02-Advanced/Image-02-4-Z-Image-Lumina2-Python.ipynb',
            'Image/03-Orchestration/Image-03-1-Multi-Model-Comparison-Python.ipynb',
            'Image/03-Orchestration/Image-03-2-Workflow-Orchestration-Python.ipynb',
            'Image/03-Orchestration/Image-03-3-Performance-Optimization-Python.ipynb',
            'Image/04-Applications/Image-04-1-Educational-Content-Generation-Python.ipynb',
            'Image/04-Applications/Image-04-2-Creative-Workflows-Python.ipynb',
            'Image/04-Applications/Image-04-3-Production-Integration-Python.ipynb',
            'Image/04-Applications/Image-04-4-Cross-Stitch-Pattern-Maker-Legacy-Python.ipynb',
            'Image/examples/Image-history-geography-Python.ipynb',
            'Image/examples/Image-literature-visual-Python.ipynb',
            'Image/examples/Image-science-diagrams-Python.ipynb',
        ],
        'Video': [
            'Video/01-Foundation/Video-01-1-Video-Operations-Basics-Python.ipynb',
            'Video/01-Foundation/Video-01-2-Comprehension-Video-API-Python.ipynb',
            'Video/01-Foundation/Video-01-3-Comprehension-Video-Locale-Python.ipynb',
            'Video/01-Foundation/Video-01-4-Video-Enhancement-Python.ipynb',
            'Video/01-Foundation/Video-01-5-Generation-Text-to-Video-Intro-Python.ipynb',
            'Video/02-Advanced/Video-02-1-Generation-Video-Locale-Python.ipynb',
            'Video/02-Advanced/Video-02-2-Generation-Video-Legere-Python.ipynb',
            'Video/02-Advanced/Video-02-3-Generation-Video-Multilingue-Python.ipynb',
            'Video/02-Advanced/Video-02-4-Image-to-Video-Diffusion-Python.ipynb',
            'Video/03-Orchestration/Video-03-1-Multi-Model-Video-Comparison-Python.ipynb',
            'Video/03-Orchestration/Video-03-2-Video-Workflow-Orchestration-Python.ipynb',
            'Video/03-Orchestration/Video-03-3-ComfyUI-Video-Workflows-Python.ipynb',
            'Video/04-Applications/Video-04-1-Educational-Video-Generation-Python.ipynb',
            'Video/04-Applications/Video-04-2-Creative-Video-Workflows-Python.ipynb',
            'Video/04-Applications/Video-04-3-Generation-Video-Cloud-API-Python.ipynb',
            'Video/04-Applications/Video-04-4-Production-Video-Pipeline-Python.ipynb',
        ],
        'Texte': [
            'Texte/Texte-01-OpenAI_Intro-Python.ipynb',
            'Texte/Texte-02-PromptEngineering-Python.ipynb',
            'Texte/Texte-03-Structured_Outputs-Python.ipynb',
            'Texte/Texte-04-Function_Calling-Python.ipynb',
            'Texte/Texte-05-RAG_Modern-Python.ipynb',
            'Texte/Texte-06-PDF_Web_Search-Python.ipynb',
            'Texte/Texte-07-Code_Interpreter-Python.ipynb',
            'Texte/Texte-08-Reasoning_Models-Python.ipynb',
            'Texte/Texte-09-Production_Patterns-Python.ipynb',
            'Texte/Texte-10-LocalLlama-Python.ipynb',
            'Texte/Texte-11-Quantization-Python.ipynb',
        ]
    }

    results = {'Image': [], 'Video': [], 'Texte': []}

    for category, notebooks in categories.items():
        print(f"\n{'='*60}")
        print(f"Processing {category} ({len(notebooks)} notebooks)")
        print('='*60)

        for nb_rel in notebooks:
            nb_path = base / nb_rel
            if not nb_path.exists():
                print(f"  NOT FOUND: {nb_rel}")
                continue

            if fix_notebook(nb_path):
                results[category].append(nb_rel)

    print(f"\n{'='*60}")
    print("SUMMARY")
    print('='*60)
    for cat, fixed in results.items():
        print(f"{cat}: {len(fixed)} fixed")
    print(f"Total: {sum(len(v) for v in results.values())} notebooks fixed")

if __name__ == '__main__':
    main()
