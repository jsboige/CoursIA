import json,re,collections,statistics as st,random,os,subprocess
from urllib.parse import unquote
G='D:/CoursIA/.tmp/c0416/g/'; G0='D:/CoursIA/.tmp/c0415/g/'
X=json.load(open(G+'X.json',encoding='utf-8')); B={k:set(v) for k,v in json.load(open(G+'bad.json',encoding='utf-8')).items()}
C={r['nb']:r for r in json.load(open(G0+'cours.json',encoding='utf-8')) if r['nb'] in X}
T=list(X); N=len(T)
tr=[x for x in subprocess.run(['git','-c','core.quotePath=false','ls-files'],capture_output=True,text=True,encoding='utf-8').stdout.split('\n') if x]
L=re.compile(r'\]\(<?([^)\s>#]+?\.ipynb)')
back=collections.defaultdict(set); rd=collections.defaultdict(set); par=collections.defaultdict(set); sli=collections.defaultdict(set)
for f in tr:
    if not f.endswith(('.ipynb','.md')): continue
    try: t=open(f,encoding='utf-8-sig').read()
    except Exception: continue
    if f.endswith('.ipynb'):
        try: t='\n'.join(''.join(c.get('source','')) for c in json.loads(t).get('cells',[]) if c.get('cell_type')=='markdown')
        except Exception: continue
    for q in set(L.findall(t)):
        q=unquote(q)
        m=re.search(r'MyIA\.AI\.Notebooks/.*',q) if q.startswith('http') else None
        if q.startswith('http') and not m: continue
        q=m[0] if m else os.path.normpath(os.path.join(os.path.dirname(f),q)).replace('\\','/')
        if q==f: continue
        if f.endswith('.ipynb'): back[q].add(f)
        elif f.startswith('docs/curriculum'): par[q].add(f)
        elif f.startswith('slides'): sli[q].add(f)
        elif f.lower().endswith('readme.md'): rd[q].add(f)
ser=lambda q:'/'.join(q.split('/')[1:3])
P=collections.OrderedDict()
def p(k,s): P[k]=set(s)
z=6091
p('format dans la bande (charge, cellules)',[n for n in T if n not in B['trop long'] and n not in B['trop court']])
p('aucune cellule de code > 120 lignes',[n for n in T if n not in B['cellule > 120 lignes']])
p('durée annoncée',[n for n in T if X[n]['duree']])
p('durée annoncée ET plausible (60-300 mots-éq./min)',[n for n in T if X[n]['duree'] and 60<=X[n]['charge']/X[n]['duree']<=300])
p('réponses aux questions de fin',[n for n in T if C[n]['fin_verifiez']==2 and n not in B['questions de fin sans réponse']])
p('résultats lus (>=60 % des sorties commentées)',[n for n in T if (C[n]['lus'] or 0)>=.6])
p('contrôle dans le code (assert)',[n for n in T if X[n]['assert']])
p('piège ou erreur classique nommé',[n for n in T if X[n]['piege']])
p('limites dites',[n for n in T if X[n]['limites']])
p('prédiction demandée au lecteur',[n for n in T if X[n]['prediction']])
p('cité par un README',[n for n in T if rd[n]])
p('cité par un carnet de sa série',[n for n in T if any(ser(x)==ser(n) for x in back[n])])
p('cité par une AUTRE série',[n for n in T if any(ser(x)!=ser(n) for x in back[n])])
p('dans un parcours publié (docs/curriculum)',[n for n in T if par[n]])
p('cité par des slides',[n for n in T if sli[n]])
p('hasard maîtrisé',[n for n in T if n not in B['hasard sans graine']])
p('s’exécute en < 10 min (durée connue)',[n for n in T if X[n]['pm'] and X[n]['pm']<=600])
p('fonctions documentées (>=50 %)',[n for n in T if X[n]['defs']==0 or X[n]['docs']*2>=X[n]['defs']])
D=['sections en double','lectures scindées','libellé de lien faux','titre ≠ nom','tableaux cassés','formules cassées','inondation','échec d’outil en sortie','graphe ASCII','avertissements en sortie','chemin machine','hasard sans graine','sortie > 100 lignes','numérotation exos','peu commenté','défauts enrich','questions de fin sans réponse','lectures scindées']
D2=[d for d in D if d!='sections en double']
def nd(n,Q): return sum(n in B[d] for d in Q)
p('aucun défaut connu (17 contrôles)',[n for n in T if nd(n,set(D))==0]); p('aucun défaut connu hors doublons',[n for n in T if nd(n,set(D2))==0])
note={}
nj=json.load(open(G0+'note.json',encoding='utf-8'))['E']
E=nj if isinstance(nj,dict) else {r['nb']:r for r in nj}
def score(e):
    e=e.get('e',e) if isinstance(e,dict) else e
    v=[x for k,x in e.items() if isinstance(x,bool) and not k.startswith('13')]; return sum(v)/max(1,len(v))
S={n:score(E[n]) for n in T if n in E}
print('N',N,'avec note',len(S))
for k,s in P.items():
    a=[S[n] for n in T if n in s and n in S]; b=[S[n] for n in T if n not in s and n in S]
    print(f'{k:52s} {100*len(s)/N:5.1f} %   note moyenne avec {st.mean(a) if a else 0:.2f} / sans {st.mean(b) if b else 0:.2f}')
print('defauts par carnet',collections.Counter(nd(n,set(D)) for n in T))
gr=lambda x:'Complet' if x>=10/12-1e-9 else 'Étayé' if x>=7/12-1e-9 else 'Structuré' if x>=1/3-1e-9 else 'Déposé'
for g in('Déposé','Structuré','Étayé','Complet'):
    q=[n for n in S if gr(S[n])==g]; print(g,len(q),'avec >=1 defaut hors doublons',sum(nd(n,set(D2))>0 for n in q),'trop long',sum(n in B['trop long'] for n in q),'trop court',sum(n in B['trop court'] for n in q))
random.seed(7)
def top(k,n=8): return random.sample(sorted(B[k]),min(n,len(B[k])))
s=json.load(open(G+'sections_doubles.out',encoding='utf-8'))['records']; s=[r for r in s if r['findings'] and 'MyIA.AI.Notebooks/'+r['notebook'].replace('\\','/').split('MyIA.AI.Notebooks/')[-1] in X]
print('--- doublons'); 
for r in random.sample(s,8): print(r['notebook'][-70:],json.dumps(r['findings'][0],ensure_ascii=False)[:330])
print('--- trop courts',sorted(((X[n]['charge'],X[n]['n'],n[18:]) for n in B['trop court']))[:14])
print('--- trop longs',sorted(((X[n]['charge'],X[n]['n'],n[18:]) for n in B['trop long']),reverse=True)[:14])
print('--- pieges')
for n in random.sample(sorted(P['piège ou erreur classique nommé']),12):
    t='\n'.join(''.join(c['source']) for c in json.load(open(n,encoding='utf-8-sig'))['cells'] if c['cell_type']=='markdown')
    m=re.search(r'pi[èe]ge|erreur (?:fréquente|classique|courante)|attention\s*:|contre-exemple|idée reçue|confusion',t,re.I); print(n.split('/')[-1][:44],'|',t[max(0,m.start()-70):m.end()+80].replace('\n',' ') if m else '?')
print('--- assert')
for n in random.sample(sorted(P['contrôle dans le code (assert)']),8):
    t='\n'.join(''.join(c['source']) for c in json.load(open(n,encoding='utf-8-sig'))['cells'] if c['cell_type']=='code')
    m=re.search(r'^\s*assert .*|.*Assert\..*|.*assert_eq!.*|.*Debug\.Assert.*|.*np\.testing.*',t,re.M); print(n.split('/')[-1][:44],'|',m[0].strip()[:130] if m else '?')
json.dump({k:sorted(v) for k,v in P.items()},open(G+'P.json','w',encoding='utf-8'),ensure_ascii=False)
