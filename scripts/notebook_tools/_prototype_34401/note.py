import json,collections,re,subprocess,sys,random
sys.stdout.reconfigure(encoding='utf-8')
G='D:/CoursIA/.tmp/c0415/g/'
C=json.load(open(G+'cours.json',encoding='utf-8'))
C=[r for r in C if 'err' not in r]
def rel(p):
    p=p.replace('\\','/'); i=p.find('MyIA.AI.Notebooks/'); return p[i:] if i>=0 else 'MyIA.AI.Notebooks/'+p
num={rel(f['file']) for f in json.load(open(G+'prose_nombres.out',encoding='utf-8'))['findings']}
ren={rel(f['file']) for f in json.load(open(G+'rendu.out',encoding='utf-8'))['findings']}
con={rel(f['path']) for f in json.load(open(G+'consecutifs.out',encoding='utf-8'))['consecutive']}
den={rel(f['path']) for f in json.load(open(G+'densite.out',encoding='utf-8'))['below_threshold']}
sys.path.insert(0,'D:/CoursIA/.tmp/c0414')
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()):
    src=open('D:/CoursIA/.tmp/c0414/evid.py',encoding='utf-8').read(); ns={}; exec(src,ns)
al=dict(zip(ns['src'],ns['al']))
rec=al['jumeaux attestes']|al['conformite Rust']; hum=al['registre editorial']|al['registre scientifique']|al['qualification D/R']
F=collections.OrderedDict()
def fam(n,f,so=lambda r:False): F[n]=(f,so)
lean=lambda r:r['kind'] in('lean','setup','declared') or r.get('kind')!='standard'
fam('1 début',lambda r:r['deb_nav'] and (r['deb_obj'] or r['deb_but']) and r['deb_pre'] and r['deb_dur'])
fam('2 fin',lambda r:r['fin_a_retenir']==2 and r['fin_verifiez']==2 and r['fin_aller_plus_l']==2)
fam('3 exercices',lambda r:r['nex']>=(r['seuil'] or 3) and not r['fuite'],lambda r:r['kind']!='standard')
fam('4 exemple guidé',lambda r:r['nexemple'] and r['ex_avant'],lambda r:r['kind']!='standard')
fam('5 figures',lambda r:(r['fig']+r['mermaid'])>=1 and not r['figdef'],lambda r:r['kind']!='standard')
fam('6 références',lambda r:r['ref_sec'] and r['ref_id'])
fam('7 prérequis',lambda r:r['pre_txt'] and r['pre_lien'])
CR=json.load(open(G+'crois.json',encoding='utf-8'))
fam('8 liens croisés',lambda r:CR[r['nb']] and not r['liens_ko'])
fam('9 taxonomie',lambda r:r['tax']>0)
M=json.load(open(G+'mur.json'))
fam('10 lisibilité',lambda r:not r['ordre'] and M[r['nb']]<=1200 and not r['noncom'] and r['nb'] not in ren and r['nb'] not in den)
fam('11 chiffres ancrés',lambda r:r['nb'] not in num)
fam('12 recoupement',lambda r:r['nb'] in rec)
fam('13 relecture',lambda r:r['nb'] in hum)
def et(r): return {k:(None if so(r) else bool(f(r))) for k,(f,so) in F.items()}
E={r['nb']:et(r) for r in C}
print('carnets',len(C))
for k in F:
    v=[e[k] for e in E.values() if e[k] is not None]; print(f'{k:24s} {100*sum(v)/len(v):5.1f} %  ({sum(v)}/{len(v)})')
def score(e,exc=('13 relecture',)):
    v=[x for k,x in e.items() if x is not None and k not in exc]; return sum(v),len(v)
S={n:score(e) for n,e in E.items()}
h=collections.Counter(a for a,b in S.values()); t=len(S)
print('familles acquises hors relecture (sur 12, moins les sans objet)'); 
for k in sorted(h): print(k,h[k],f'{100*h[k]/t:.1f} %')
import statistics
print('mediane',statistics.median(a for a,_ in S.values()))
# par serie
ser=collections.defaultdict(list)
for n,(a,b) in S.items(): ser[n.split('/')[1]].append(a/b)
for k,v in sorted(ser.items(),key=lambda x:-statistics.mean(x[1])): print(f'{k:20s} {len(v):4d} moyenne {100*statistics.mean(v):.0f} %')
# echelle stricte
o=['3 exercices','11 chiffres ancrés','10 lisibilité','1 début','2 fin','5 figures','6 références']
def ech(e):
    k=0
    for x in o:
        if e[x] is False: break
        k+=1
    return k
print('echelle stricte',sorted(collections.Counter(ech(e) for e in E.values()).items()))
json.dump({'E':E,'S':S},open(G+'note.json','w',encoding='utf-8'),ensure_ascii=False)
# paires correlees: familles manquantes les plus frequentes
print('une seule famille manquante:',collections.Counter(next(k for k,x in e.items() if x is False and k!='13 relecture') for n,e in E.items() if S[n][1]-S[n][0]==1).most_common(6))

c1=[r for r in C if sum(map(bool,(r['deb_nav'],r['deb_obj'] or r['deb_but'],r['deb_pre'],r['deb_dur'])))==3]
print('début: un seul élément manque',len(c1),collections.Counter('duree' if not r['deb_dur'] else 'prerequis' if not r['deb_pre'] else 'navigation' if not r['deb_nav'] else 'objectifs' for r in c1))
c2=[r for r in C if sum(r[k]==2 for k in('fin_a_retenir','fin_verifiez','fin_aller_plus_l'))==2]; print('fin: un bloc manque',len(c2))
c0=[r for r in C if not any(r[k]==2 for k in('fin_a_retenir','fin_verifiez','fin_aller_plus_l'))]; print('fin: aucun des trois',len(c0))
print('réf: cite auteurs-années sans identifiant',sum(1 for r in C if r['ref_aut']>=2 and not r['ref_id']),'aucune trace',sum(1 for r in C if not r['ref_sec'] and not r['ref_id'] and not r['ref_url'] and not r['ref_aut']))
print('lisibilité détail: ordre',sum(bool(r['ordre']) for r in C),'mur',sum(M[r['nb']]>1200 for r in C),'code non commenté',sum(bool(r['noncom']) for r in C),'rendu',sum(r['nb'] in ren for r in C),'densité',sum(r['nb'] in den for r in C))
print('standard sans figure',sum(1 for r in C if r['kind']=='standard' and not r['fig'] and not r['mermaid']))
top=sorted(S.items(),key=lambda x:-x[1][0])[:12]; print(*[(a,n.split('/',1)[1]) for n,a in top],sep='\n')

def gr(a,b):
    x=a/b; return 'Depose' if x<1/3 else 'Structure' if x<7/12 else 'Etaye' if x<10/12 else 'Complet'
c=collections.Counter(gr(*s) for s in S.values()); print({k:(v,round(100*v/len(S),1)) for k,v in c.items()})
ser=collections.defaultdict(collections.Counter)
for n,s_ in S.items(): ser[n.split('/')[1]][gr(*s_)]+=1
for k,v in sorted(ser.items()): print('|',k,'|',sum(v.values()),'|',' | '.join(str(v[g]) for g in('Depose','Structure','Etaye','Complet')),'|')
dd=[n for n,s_ in S.items() if gr(*s_)=='Depose']; print('exemples bas',random.sample(dd,6))
