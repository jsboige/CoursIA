import json,re,collections,statistics as st,random
G='D:/CoursIA/.tmp/c0416/g/'; G0='D:/CoursIA/.tmp/c0415/g/'
X=json.load(open(G+'X.json',encoding='utf-8')); B={k:set(v) for k,v in json.load(open(G+'bad.json',encoding='utf-8')).items()}; P={k:set(v) for k,v in json.load(open(G+'P.json',encoding='utf-8')).items()}
E=json.load(open(G0+'note.json',encoding='utf-8'))['E']; T=list(X); N=len(T)
base=lambda n:[v for k,v in E[n].items() if v is not None and not k.startswith('13')]
S={n:sum(base(n))/len(base(n)) for n in T}
def rk(v):
    o=sorted(range(len(v)),key=lambda i:v[i]); r=[0]*len(v)
    for i,j in enumerate(o): r[j]=i
    return r
a=rk([X[n]['charge'] for n in T]); b=rk([S[n] for n in T]); print('Spearman charge/note',round(st.correlation(a,b),2))
q=sorted(T,key=lambda n:X[n]['charge']); 
for i in range(5): s=q[i*N//5:(i+1)*N//5]; print('quintile charge',i+1,X[s[0]]['charge'],'-',X[s[-1]]['charge'],'note moyenne',round(st.mean(S[n] for n in s),2))
D=['tableaux cassés','formules cassées','libellé de lien faux','titre ≠ nom','échec d’outil en sortie','inondation','avertissements en sortie','sortie > 100 lignes','chemin machine','hasard sans graine','graphe ASCII','lectures scindées']
df={n:[d for d in D if n in B[d]] for n in T}; print('>=1 defaut visible',sum(map(bool,df.values())),'un seul',sum(len(v)==1 for v in df.values()))
new={'format':P['format dans la bande (charge, cellules)']&P['aucune cellule de code > 120 lignes'],
'duree':P['durée annoncée ET plausible (60-300 mots-éq./min)'],
'reponses':P['réponses aux questions de fin'],
'ancrage':P['cité par un README']&P['cité par un carnet de sa série']&P['dans un parcours publié (docs/curriculum)'],
'repris':P['cité par une AUTRE série']}
for k,v in new.items(): print(k,len(v),f'{100*len(v)/N:.0f} %')
gr=lambda x:3 if x>=10/12-1e-9 else 2 if x>=7/12-1e-9 else 1 if x>=1/3-1e-9 else 0
g0={n:gr(S[n]) for n in T}
S2={n:(sum(base(n))+sum(n in v for v in new.values()))/(len(base(n))+len(new)) for n in T}
g1={n:gr(S2[n]) for n in T}
g2={n:min(g1[n],1) if df[n] else g1[n] for n in T}
g2={n:(2 if g2[n]==3 and n not in new['format'] else g2[n]) for n in T}
nm=['Déposé','Structuré','Étayé','Complet']
for l,g in(('12 familles',g0),('17 familles',g1),('17 + plafond',g2)): c=collections.Counter(g.values()); print(l,{nm[i]:(c[i],round(100*c[i]/N)) for i in range(4)})
print('retenus par le plafond',sum(g2[n]<g1[n] for n in T),'dont un seul defaut',sum(g2[n]<g1[n] and len(df[n])==1 for n in T))
b2=rk([S2[n] for n in T]); print('Spearman charge/17',round(st.correlation(a,b2),2))
h=collections.Counter(sum(base(n))+sum(n in v for v in new.values()) for n in T); print(sorted(h.items()))
lang=lambda n:'C#' if 'CSharp' in n else 'Rust' if 'Rust' in n else 'Lean' if X[n].get('k')=='lean4' else 'Python'
for l in('Python','C#','Rust'):
    s=[n for n in T if lang(n)==l]; print(l,len(s),'mediane',st.median(X[n]['charge'] for n in s),'p95',round(st.quantiles([X[n]['charge'] for n in s],n=20)[-1]),'trop long',sum(n in B['trop long'] for n in s),'cellule>120',sum(n in B['cellule > 120 lignes'] for n in s))
r=json.load(open(G+'sections_doubles.out',encoding='utf-8'))['records']; print('doublons par type',collections.Counter(f['kind'] for x in r for f in x['findings']))
for n in ('MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-03c-Regression-Grande-Dimension-Rust.ipynb',): print(n[-40:],X[n]['mots'],X[n]['loc'],X[n]['loc_max'])
random.seed(11)
nx={r['path'].replace('\\','/'):r for r in json.load(open(G+'numerotation_exos.out',encoding='utf-8'))['notebooks']}
print('-- numerotation'); [print(n.split('/')[-1][:50],json.dumps(nx[n]['findings'][0],ensure_ascii=False)[:230]) for n in random.sample(sorted(B['numérotation exos']),7)]
ho=json.load(open(G+'h1_ordinal.out',encoding='utf-8'))['drift']; print('-- h1'); [print(r['file'][-55:],'|',r['h1'][:70],'|',r['says'],r['file_says']) for r in random.sample(ho,7)]
ll=json.load(open(G+'libelles_liens.out',encoding='utf-8'))['findings']; print('-- liens'); [print(r['label'][:50],'->',r['target'][-60:]) for r in random.sample(ll,7)]
print('-- alertes')
A=re.compile(r'.*(?:Deprecation|Future|User|Runtime|Convergence)Warning.*|.*warning CS\d+.*|.*warning: unused.*',re.I)
for n in random.sample(sorted(B['avertissements en sortie']),8):
    t='\n'.join(''.join(o.get('text') or (o.get('data') or {}).get('text/plain') or '') for c in json.load(open(n,encoding='utf-8-sig'))['cells'] for o in c.get('outputs') or [])
    print(n.split('/')[-1][:44],'|',A.search(t)[0].strip()[:130])
print('-- tables'); tm={r['path'].replace('\\','/'):r for r in json.load(open(G+'tables_md.out',encoding='utf-8'))['files']}
for n in random.sample(sorted(B['tableaux cassés']),5): print(n.split('/')[-1][:44],json.dumps(next(v for k,v in tm.items() if k.endswith(n))['findings'][0],ensure_ascii=False)[:220])
print('=== par defaut'); [print(d,len(B[d])) for d in D]
print('Complets actuels',sum(g==3 for g in g0.values()),'trop longs',sum(g0[n]==3 and n in B['trop long'] for n in T),'avec defaut',sum(g0[n]==3 and bool(df[n]) for n in T),'cellule>120',sum(g0[n]==3 and n in B['cellule > 120 lignes'] for n in T))
print('mediane 17',st.median(sum(base(n))+sum(n in v for v in new.values()) for n in T))
seul=[n for n in T if X[n]['duree'] and not 60<=X[n]['charge']/X[n]['duree']<=300]; print('duree annoncee mais hors bande',len(seul),'trop optimiste',sum(X[n]['charge']/X[n]['duree']>300 for n in seul),'trop large',sum(X[n]['charge']/X[n]['duree']<60 for n in seul))
import subprocess
print('un seul commit: note',round(st.mean(S[n] for n in T),2))
