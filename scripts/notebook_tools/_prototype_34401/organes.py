"""Lance les organes a portee de depot, 4 a la fois, sortie JSON dans c0415/g."""
import subprocess,time,sys
from concurrent.futures import ThreadPoolExecutor
G='D:/CoursIA/.tmp/c0415/g/'; N='scripts/notebook_tools/'
J={
'exercices':['count_exercises.py','--json'],
'fuites':['detect_solution_leaks.py','--scan-all','--verbose'],
'ordre':['scan_cell_ordering.py','--all','--json'],
'liens':['check_notebook_navlinks.py','--json'],
'libelles':['check_link_label_agreement.py','--json'],
'rendu':['detect_markdown_rendering.py','--json','--max-findings','100000'],
'interp':['check_interp_positioning.py','--json'],
'figures_vides':['detect_blank_figures.py','--json'],
'figures_rendu':['check_figure_rendering.py','--json','MyIA.AI.Notebooks'],
'prose_nombres':['check_prose_output_numbers.py','--all','--json'],
'fin':['check_end_block_answers.py','--json'],
'densite':['pedagogy_density.py','--json'],
'nav':['check_notebook_nav_coverage.py','--json'],
'chaine':['check_notebook_nav_chain.py','--json'],
'consecutifs':['detect_consecutive_code_cells.py','--json'],
'taxonomie':['curriculum_taxonomy.py','--all','--coverage','--json'],
'sante':['catalog_health.py','--survey','--json'],
'murs':['check_prose_walls.py','--json'],
'maths':['check_math_render.py','--json'],
'coupees':['check_split_reading_cells.py','--json'],
}
def f(k):
    t=time.time()
    try:
        p=subprocess.run([sys.executable,N+J[k][0],*J[k][1:]],capture_output=True,timeout=560)
        open(G+k+'.out','wb').write(p.stdout); open(G+k+'.err','wb').write(p.stderr)
        return k,p.returncode,len(p.stdout),round(time.time()-t)
    except subprocess.TimeoutExpired: return k,'timeout',0,560
with ThreadPoolExecutor(4) as ex:
    for r in ex.map(f,J): print(*r,flush=True)
