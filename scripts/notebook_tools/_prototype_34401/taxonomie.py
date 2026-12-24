import json,glob,sys,re,collections,subprocess
sys.stdout.reconfigure(encoding='utf-8')
G='D:/CoursIA/.tmp/c0415/g/'
R=json.load(open(G+'grille.json',encoding='utf-8'))
C=[r for r in R if r['kind'] not in('artifact','archive','template','tooling','student','legacy')]
tax=collections.defaultdict(int); pre=collections.defaultdict(int); arbre=set(); racines=set()
for f in glob.glob('docs/curriculum/taxonomy/*.json'):
    if f.endswith('schema.json'): continue
    d=json.load(open(f,encoding='utf-8'))
    for c in d.get('concepts',[]):
        for k in c.get('citations',[]):
            tax[k['notebook']]+=1; pre[k['notebook']]+=bool(c.get('prerequisites'))
    for n in d.get('notebooks') or []:
        n=n if isinstance(n,str) else n.get('path') or n.get('notebook') or ''
        arbre.add(n)
print('taxonomie: carnets cites',len(tax),'dans les listes',len(arbre))
for r in C: r['tax']=tax.get(r['nb'],0); r['tax_pre']=pre.get(r['nb'],0)
print('cours cites par une taxonomie',sum(r['tax']>0 for r in C),'avec prerequis de concept',sum(r['tax_pre']>0 for r in C))
json.dump(C,open(G+'cours.json','w',encoding='utf-8'),ensure_ascii=False)
