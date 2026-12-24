"""Grille de criteres mecaniques sur les carnets de main. Lecture seule. Sortie : g/grille.json"""
import sys,json,re,glob,os,unicodedata
from pathlib import Path
from multiprocessing import Pool
sys.path.insert(0,'scripts/notebook_tools')
sys.stdout.reconfigure(encoding='utf-8')
def plat(s): return unicodedata.normalize('NFKD',s).encode('ascii','ignore').decode().lower()
H=re.compile(r'^\s{0,3}(#{1,6})\s+(.*)$')
def titres(src):
    out=[];f=False
    for l in src.splitlines():
        if l.lstrip().startswith(('```','~~~')): f=not f; continue
        m=H.match(l)
        if m and not f: out.append((len(m[1]),plat(re.sub(r'<[^>]+>','',m[2])).strip()))
    return out
LIEN=re.compile(r'\]\(([^)\s]+?\.ipynb)(?:#[^)]*)?\)')
IDREF=re.compile(r'(10\.\d{4,9}/[^\s)\]>"]+|arxiv[:./ ]+(?:abs/|pdf/)?\d{4}\.\d{4,5}|arxiv\.org/abs/[\w./-]+|isbn[ :-]*[\d-]{9,})',re.I)
ANNEE=re.compile(r'\(?\b(19[3-9]\d|20[0-2]\d)\b\)?')
AUTAN=re.compile(r'[A-Z][\w\'’\-]+(?:\s+(?:et al\.?|&|et|and)\s*[A-Z]?[\w\'’\-]*)?,?\s*\(?(?:19[3-9]\d|20[0-2]\d)\)?')
def one(p):
    import traceback
    try: return one_(p)
    except Exception: return {'nb':p,'err':traceback.format_exc()[-400:]}
def one_(p):
    import count_exercises as ce, check_series_finish as sf, solution_leaks_detect as sl, check_notebook_introduction as ni, scan_cell_ordering as so, check_figure_rendering as fr, check_uncommented_code as uc
    from check_credited_examples import is_credited_example_header
    P=Path(p); kind,seuil=ce.classify_notebook(P.resolve())
    try: nb=json.loads(P.read_text(encoding='utf-8-sig'))
    except Exception as e: return {'nb':p,'err':str(e)}
    cells=nb.get('cells',[]); src=[''.join(c.get('source','')) for c in cells]
    typ=[c.get('cell_type') for c in cells]
    k=(nb.get('metadata',{}).get('kernelspec') or {}).get('name','')
    r={'nb':p,'kind':kind,'seuil':seuil,'kernel':k,'n':len(cells),'nc':typ.count('code')}
    first=next((i for i,t in enumerate(typ) if t=='code' ),len(cells))
    tete='\n'.join(s for i,s in enumerate(src[:max(first,1)]) if typ[i]=='markdown'); t=plat(tete)
    md=[(i,s) for i,s in enumerate(src) if typ[i]=='markdown']; allmd='\n'.join(s for _,s in md)
    # A debut
    r['deb_nav']=bool(LIEN.search('\n'.join(src[:3])) or re.search(r'\]\([^)]*README\.md',  '\n'.join(src[:3])))
    r['deb_but']=not ni.analyze(cells)
    r['deb_obj']=bool(re.search(r'objectif|competence|ce que vous (?:allez|saurez)|a la fin de ce|vous apprendrez|vous saurez',t))
    r['deb_pre']=bool(re.search(r'prerequis|pre-requis|connaissances (?:requises|attendues)|avant de commencer',t))
    r['deb_dur']=bool(re.search(r'duree|temps estime|\b\d+\s*(?:min|h)\b',t))
    # B fin
    b=sf.check_notebook_blocks(p); c,v=b['canonique'],b['variante']; ks=list(c)
    for key in ks: r['fin_'+plat(key).replace(' ','_')[:12]]=2 if c[key] else (1 if v.get(key) else 0)
    # C exercices
    n=ce.count_exercises_in_notebook(P.resolve()); r['nex']=len(n.exercises)
    try: lk=sl.scan_cells(cells,p); r['fuite']=sum(1 for f in lk if f.get('severity') in('HIGH','MEDIUM','MED'))
    except Exception as e: r['fuite']=-1
    # exemples guides : titre Exemple avant le premier exercice
    ex=[];exo=[]
    for i,s in md:
        for lv,ti in titres(s):
            if re.search(r'exemple (?:guide|resolu|corrige|travaille|detaille)|\bexemple\b',ti) and 'exercice' not in ti.split('exemple')[0]: ex.append(i)
            elif re.search(r'\bexercices?\b|a vous de jouer',ti): exo.append(i)
        if is_credited_example_header(cells[i]): ex.append(i)
        elif re.search(r'\*\*exemple (?:guide|resolu|corrige)',plat(s)): ex.append(i)
    for i,s in enumerate(src):
        if typ[i]=='code' and re.search(r'^\s*(?:#|//|--)\s*exemple (?:guide|resolu|corrige)',plat(s),re.M): ex.append(i)
    exo_num=[i for i in exo]
    r['nexemple']=len(set(ex)); r['pos_ex']=min(ex) if ex else None; r['pos_exo']=min(exo) if exo else None
    r['ex_avant']=bool(ex and exo and min(ex)<max(exo))
    # D figures
    fig=0
    for ce_ in cells:
        f=False
        for o in ce_.get('outputs',[]) or []:
            d=o.get('data') or {}
            if any(m in d for m in('image/png','image/svg+xml','image/jpeg','image/gif','application/vnd.plotly.v1+json')): f=True
            h=d.get('text/html'); h=''.join(h) if h else ''
            if '<svg' in h or '<img' in h or 'plotly' in h.lower() or '<canvas' in h: f=True
        fig+=f
    r['fig']=fig; r['mermaid']=len(re.findall(r'```mermaid|!\[[^\]]*\]\(|<img ',allmd))
    try: r['figdef']=len(fr.analyze(nb))
    except Exception: r['figdef']=-1
    # E references
    secref=[i for i,s in md for lv,ti in titres(s) if re.search(r'\breferences?\b|bibliographie|sources|lectures?\b.*(?:complement|recommand)|pour aller plus loin',ti)]
    r['ref_sec']=any(re.search(r'\breferences?\b|bibliographie|\bsources\b',ti) for _,s in md for _,ti in titres(s))
    ids=set(x.lower() for x in IDREF.findall(allmd)); r['ref_id']=len(ids)
    r['ref_url']=len(re.findall(r'https?://(?!github\.com/jsboige|colab)[^\s)\]>"]+',allmd))
    r['ref_aut']=len(set(AUTAN.findall(allmd)))
    # F liens
    L=set(LIEN.findall(allmd)); L={x for x in L if not x.startswith('http')}
    here=P.parent; ok=[];ko=[]
    from urllib.parse import unquote
    for x in L:
        q=os.path.normpath(here/unquote(x)); (ok if os.path.exists(q) else ko).append(q.replace('\\','/'))
    r['liens']=len(L); r['liens_ko']=len(ko)
    ser=lambda q:'/'.join(q.split('/')[1:3])
    r['liens_autres']=len({q for q in ok if ser(q)!=ser(p)})
    # prerequis avec un carnet nomme
    mp=re.search(r'(?:pr[ée]-?requis)(.{0,900})',allmd,re.I|re.S); r['pre_lien']=bool(mp and re.search(r'\]\([^)]+\)',mp[1])); 
    r['pre_txt']=bool(mp and len(re.findall(r'\w+',mp[1].split('\n#')[0]))>=4)
    # I stratification
    f=so.scan_notebook(P)['findings']; r['ordre']=sorted({x['kind'] if 'kind' in x else x.get('type','?') for x in f if x['severity'] in('HIGH','MED')}); r['consec']=sum(1 for x in f if 'CONSEC' in str(x.get('kind',x.get('type',''))))
    r['h2']=sum(1 for _,s in md for lv,_ in titres(s) if lv==2)
    r['prose']=sum(len(s) for _,s in md); r['mur']=max([max((len(q) for q in re.split(r'\n\s*\n',s)),default=0) for _,s in md] or [0])
    # lecture apres sortie : part des cellules de code avec sortie suivies d'un markdown
    cc=[i for i,t_ in enumerate(typ) if t_=='code' and cells[i].get('outputs')]
    r['lus']=round(sum(1 for i in cc if i+1<len(cells) and typ[i+1]=='markdown')/len(cc),2) if cc else None
    try: r['noncom']=len(uc.analyse_notebook(nb))
    except Exception: r['noncom']=-1
    r['err_out']=sum(1 for c_ in cells for o in (c_.get('outputs') or []) if o.get('output_type')=='error')
    return r
if __name__=='__main__':
    import count_exercises as ce, subprocess
    tr=subprocess.run(['git','-c','core.quotePath=false','ls-files','MyIA.AI.Notebooks/*.ipynb'],capture_output=True,text=True,encoding='utf-8').stdout.split('\n')
    tr=[x for x in tr if x]
    print(len(tr))
    with Pool(8) as po: R=po.map(one,tr,chunksize=20)
    json.dump(R,open('D:/CoursIA/.tmp/c0415/g/grille.json','w',encoding='utf-8'),ensure_ascii=False)
    from collections import Counter
    print(Counter(r.get('kind') for r in R)); E=[r for r in R if 'err' in r]; print(len(E),E[:3]); print(json.dumps(R[1500],ensure_ascii=False))
