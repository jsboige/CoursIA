import json,re,collections,statistics as st,random,os,sys
G='D:/CoursIA/.tmp/c0416/g/'; G0='D:/CoursIA/.tmp/c0415/g/'
J=lambda k:json.load(open(G+k+'.out',encoding='utf-8'))
def rel(p):
    p=p.replace('\\','/'); i=p.find('MyIA.AI.Notebooks/'); return p[i:] if i>=0 else 'MyIA.AI.Notebooks/'+p
X={r['nb']:r for r in json.load(open(G+'extra.json',encoding='utf-8')) if 'err' not in r}
C={r['nb']:r for r in json.load(open(G0+'cours.json',encoding='utf-8')) if r['nb'] in X}
T=list(X)
std=[n for n in T if C[n]['kind']=='standard']
bad=collections.OrderedDict()
S=J('sections_doubles'); bad['sections en double']={rel(r['notebook']) for r in S['records'] if r['findings']}
bad['radotage']={rel(m) for m in re.findall(r'^(\S.*?\.ipynb): \d+ finding',open(G+'radotage.out',encoding='utf-8').read(),re.M)}
bad['lectures scindées']={rel(r['file']) for r in J('lectures_scindees')}
bad['récit de fabrication']={rel(r['fichier']) for r in J('recit_fabrication')['fichiers'] if r['total']}
nx={rel(r['path']):r for r in J('numerotation_exos')['notebooks']}
print(json.dumps(next(iter(nx.values())),ensure_ascii=False)[:500])
bad['numérotation exos']={k for k,r in nx.items() if r['findings']}
bad['questions de fin sans réponse']={rel(r['path']) for r in J('reponses_fin')['findings']}
bad['libellé de lien faux']={rel(r['file']) for r in J('libelles_liens')['findings']}
h=J('h1_ordinal'); bad['titre ≠ nom']={rel(r['file']) for k in('drift','missing_h1') for r in h[k]}
bad['accents perdus']={rel(k) for k,v in J('accents_md').items() if v['language']=='fr' and (sum(v['auto'].values()) if v['auto'] and all(isinstance(q,int) for q in v['auto'].values()) else len(v['auto']))+len(v['lexicon'])>=3}
bad['tableaux cassés']={rel(r['path']) for r in J('tables_md')['files'] if r['findings']}
bad['formules cassées']={rel(r['notebook']) for r in J('math')['notebooks']}
bad['inondation']={rel(r['notebook']) for r in J('inondation')['rows']}
bad['échec d’outil en sortie']={rel(r['notebook']) for r in J('echec_outil')['rows'] if r['TOOL_FAILURE'] or r['MACHINE_PATH'] or r['DEGRADED_HINT']}
bad['repli déclaré']={rel(r['notebook']) for r in J('echec_outil')['rows'] if r['DECLARED_FALLBACK']}
bad['graphe ASCII']={rel(r['path']) for r in J('graphe_ascii')['results'] if r['hits']}
bad['temps machine en prose']={rel(k) for k,v in J('temps_machine')['findings'].items() if v}
bad['peu commenté']={rel(r['notebook']) for r in J('commentaires')['rows']}
bad['défauts enrich']={rel(r['path']) for r in J('enrich')['reports'] if r['findings']}
bad['avertissements en sortie']={n for n in T if X[n]['alertes']}
bad['chemin machine']={n for n in T if X[n]['chemin_sortie'] or X[n]['chemin_code']}
bad['hasard sans graine']={n for n in T if X[n]['alea'] and not X[n]['graine']}
bad['cellule > 120 lignes']={n for n in T if X[n]['loc_max']>120}
bad['sortie > 100 lignes']={n for n in T if X[n]['sortie_max']>100}
z=J('taille'); med=z['median_source_load']; P95=z['p95_source_load']
sm=lambda n:X[n]['charge']<=med/3 or X[n]['n']<=12
lg=lambda n:X[n]['charge']>P95 or X[n]['n']>=75
bad['trop court']={n for n in T if sm(n)}; bad['trop long']={n for n in T if lg(n)}
print('organe taille:',{k:(len(v) if isinstance(v,list) else {a:(len(b) if isinstance(b,list) else b) for a,b in v.items()}) for k,v in z['classes'].items()})
print('N',len(T),'std',len(std))
for k,v in bad.items(): print(f'{k:32s} {len(v&set(T)):5d}  {100*len(v&set(T))/len(T):5.1f} %')
json.dump({k:sorted(v&set(T)) for k,v in bad.items()},open(G+'bad.json','w',encoding='utf-8'),ensure_ascii=False)
# historique
cur=None; H=collections.defaultdict(list)
for l in open(G+'histo.txt',encoding='utf-8'):
    l=l.rstrip('\n')
    if l.startswith('@'): cur=l[1:].split('|',2)
    elif l: H[l.strip('"')].append(cur)
d=[len(H[n]) for n in T]; print('commits par carnet',st.quantiles(d,n=10))
print('derniere modif avant 01/10',sum(1 for n in T if H[n] and H[n][0][1]<'2026-10-01'), 'un seul commit',sum(1 for n in T if len(H[n])==1))
# duree reelle papermill vs annoncee
import datetime
a=[];b=0
for n in T:
    m=json.load(open(n,encoding='utf-8-sig')).get('metadata',{}).get('papermill') or {}
    X[n]['pm']=m.get('duration')
dur=[X[n]['pm'] for n in T if X[n]['pm']]; print('duree papermill connue',len(dur),st.quantiles(dur,n=20)); print('>10 min',sum(x>600 for x in dur))
an=[X[n]['duree'] for n in T if X[n]['duree']]; print('duree annoncee',len(an),st.quantiles(an,n=10))
r=[X[n]['charge']/X[n]['duree'] for n in T if X[n]['duree']]; print('charge/min',[round(x) for x in st.quantiles(r,n=20)])
json.dump(X,open(G+'X.json','w',encoding='utf-8'),ensure_ascii=False)
