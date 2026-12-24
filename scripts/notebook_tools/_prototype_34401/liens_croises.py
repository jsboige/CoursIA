import json,re,os,sys
from urllib.parse import unquote
C=json.load(open('D:/CoursIA/.tmp/c0415/g/cours.json',encoding='utf-8'))
L=re.compile(r'\]\(([^)\s]+?\.ipynb)(?:#[^)]*)?\)')
ser=lambda q:'/'.join(os.path.dirname(q).split('/')[1:3])
X={}
for r in C:
    nb=json.load(open(r['nb'],encoding='utf-8-sig')); t='\n'.join(''.join(c['source']) for c in nb['cells'] if c['cell_type']=='markdown')
    q={os.path.normpath(os.path.join(os.path.dirname(r['nb']),unquote(x))).replace('\\','/') for x in L.findall(t) if not x.startswith('http')}
    X[r['nb']]=sorted(x for x in q if ser(x)!=ser(r['nb']))
back={(b,a) for a,v in X.items() for b in v}
n=sum(len(v) for v in X.values()); m=sum((a,b) in back for a,v in X.items() for b in v)
print('carnets avec lien croise',sum(bool(v) for v in X.values()),'liens',n,'rendus en retour',m)
json.dump(X,open('D:/CoursIA/.tmp/c0415/g/crois.json','w',encoding='utf-8'),ensure_ascii=False)
