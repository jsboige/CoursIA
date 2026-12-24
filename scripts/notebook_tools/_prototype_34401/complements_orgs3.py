import subprocess,time,sys
from concurrent.futures import ThreadPoolExecutor
G='D:/CoursIA/.tmp/c0416/g/'; N='scripts/notebook_tools/'; A='MyIA.AI.Notebooks'
J={
'taille':['notebook_size_census.py','--json'],
'sections_doubles':['check_duplicate_sections.py','--json'],
'radotage':['detect_repeated_prose.py','--json','--scan-all'],
'recit_fabrication':['check_production_narrative.py','--json','--dir',A],
'numerotation_exos':['check_exercise_numbering.py','--json',A],
'reponses_fin':['check_end_block_answers.py','--json'],
'libelles_liens':['check_link_label_agreement.py','--json'],
'h1_ordinal':['check_h1_ordinal_agreement.py','--json'],
'accents_md':['detect_markdown_deaccent.py','--json',A],
'hierarchie_md':['scan_md_hierarchy.py'],
'tables_md':['scan_md_table_syntax.py','--json',A],
'code_dans_md':['detect_code_in_markdown_cells.py','--json',A],
'moteur_non_invoque':['audit_engine_named_not_invoked.py','--json','--scan-all'],
'chemins_machine':['scan_machine_path_outputs.py','--json',A],
'svg_texte':['check_rich_output_as_text.py','--json'],
'schema_ascii':['detect_ascii_flowchart.py','--json',A],
'graphe_ascii':['detect_ascii_workaround.py','--json'],
'sorties_fabriquees':['detect_fabricated_outputs.py','--json'],
'lectures_scindees':['check_split_reading_cells.py','--json'],
'lecture_direct':['check_live_read_freshness.py','--json'],
'modele_obsolete':['check_obsolete_chat_model.py','--json',A],
'pip':['audit_pip_install_cells.py','--scan-all','--json'],
'cjk':['detect_cjk_residue.py','--json'],
'temps_machine':['check_machine_dep_timing.py','--all','--json','--category','wallclock'],
'auto_eval':['check_auto_evaluation_presence.py','--json'],
'inondation':['check_output_flood.py','--all','--json'],
'commentaires':['check_code_comment_density.py','--all','--readability','--json'],
'enrich':['scan_enrich_quality.py','--all','--json'],
'math':['check_math_render.py','--json','--no-katex'],
'signature':['check_execution_signature.py','--all'],
'echec_outil':['check_output_failure_text.py','--all','--json'],
'versions':['check_lib_versions.py','--census','--json'],
'progression':['census_series_progression.py','--json'],
'variantes':['check_variant_navigation.py','--all-families'],
}
def f(k):
    t=time.time()
    try:
        p=subprocess.run([sys.executable,N+J[k][0],*J[k][1:]],capture_output=True,timeout=500)
        open(G+k+'.out','wb').write(p.stdout); open(G+k+'.err','wb').write(p.stderr)
        return k,p.returncode,len(p.stdout),round(time.time()-t),p.stderr[-120:] if p.returncode not in(0,1) else ''
    except subprocess.TimeoutExpired: return k,'timeout',0,500,''
with ThreadPoolExecutor(5) as ex:
    for r in ex.map(f,J): print(*r,flush=True)
