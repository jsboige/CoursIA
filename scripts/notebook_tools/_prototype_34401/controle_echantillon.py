import json,re,random,sys,collections
sys.stdout.reconfigure(encoding='utf-8'); sys.path.insert(0,'D:/CoursIA/.tmp/c0415')
from grille import plat,titres,H
random.seed(415)
C=[r for r in json.load(open('D:/CoursIA/.tmp/c0415/g/cours.json',encoding='utf-8'))]
def md(p):
    nb=json.load(open(p,encoding='utf-8-sig')); return [''.join(c['source']) for c in nb['cells'] if c['cell_type']=='markdown'],nb
def mur(ss):
    m=0;q0=''
    for s in ss:
        s=re.sub(r'(?s)```.*?```|\$\$.*?\$\$|<svg.*?</svg>|<table.*?</table>','',s)
        for q in re.split(r'\n\s*\n',s):
            L=[l for l in q.splitlines() if l.strip() and not re.match(r'\s*(\||[-*+] |\d+[.)] |>|#|<|!\[)',l)]
            t=' '.join(L)
            t=re.sub(r'\]\([^)]*\)',']',t)
            if len(t)>m: m=len(t);q0=t
    return m,q0
X={};n=0
for r in C:
    ss,_=md(r['nb']); X[r['nb']]=mur(ss)[0]
json.dump(X,open('D:/CoursIA/.tmp/c0415/g/mur.json','w'))
for s in(700,900,1000,1200,1500): print('mur >',s,sum(v>s for v in X.values()),f'{100*sum(v>s for v in X.values())/len(X):.1f} %')
def ech(cle,vals,ex,k=10):
    print('=====',cle)
    for v in vals:
        p=[r for r in C if bool(r[cle])==v and r['kind']=='standard']; print('--',v,len(p))
        for r in random.sample(p,min(k,len(p))): print('  ',r['nb'].split('/')[-1][:60],'|',ex(r)[:170].replace('\n',' '))
def tete(r):
    nb=json.load(open(r['nb'],encoding='utf-8-sig')); o=[]
    for c in nb['cells']:
        if c['cell_type']=='code' and o: break
        if c['cell_type']=='markdown': o.append(''.join(c['source']))
    return '\n'.join(o)
def ctx(rx):
    def f(r):
        t=tete(r); m=re.search(rx,plat(t)); 
        return plat(t)[max(0,m.start()-40):m.end()+60] if m else '(tete %d c.) '%len(t)+plat(t)[-120:]
    return f
ech('deb_dur',[True,False],ctx(r'duree|temps estime|\b\d+\s*(?:min|h)\b'),8)
ech('deb_pre',[True,False],ctx(r'prerequis|pre-requis|connaissances (?:requises|attendues)|avant de commencer'),8)
def exe(r):
    ss,_=md(r['nb']); t=[ti for s in ss for _,ti in titres(s)]
    e=[x for x in t if 'exemple' in x]; 
    w=plat('\n'.join(ss)); 
    return 'titres:'+str(e[:3])+' mentions exemple=%d'%w.count('exemple')
ech('nexemple',[True,False],exe,10)
