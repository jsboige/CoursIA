"""Criteres supplementaires lus directement sur le contenu. Lecture seule. Sortie : g/extra.json"""
import json, re, sys, unicodedata
from multiprocessing import Pool
sys.stdout.reconfigure(encoding='utf-8')


def plat(s):
    return unicodedata.normalize('NFKD', s).encode('ascii', 'ignore').decode().lower()


ALEA = re.compile(r'np\.random\.|numpy\.random|random\.(?:random|randint|choice|sample|shuffle|gauss|uniform)|torch\.(?:rand|randn|randint)|new Random\(\s*\)|thread_rng|rand::rng\(\)|tf\.random')
GRAINE = re.compile(r'seed|random_state|default_rng\(\s*\d|RandomState\(\s*\w|new Random\(\s*\w|from_seed|manual_seed|StdRng|ChaCha', re.I)
ALERTE = re.compile(r'(?:Deprecation|Future|User|Runtime|Convergence)Warning|warning CS\d+|warning: unused', re.I)
CHEMIN = re.compile(r'[A-Z]:\\\\?(?:Users|dev|CoursIA)|/home/\w+/|/mnt/[a-z]/|/Users/\w+/', re.I)
SECRET_ABS = re.compile(r'''["'](?:[A-Z]:[\\/]|/home/|/mnt/)[^"']*["']''')
IMG_MD = re.compile(r'!\[([^\]]*)\]\(')
IMG_HTML = re.compile(r'<img\b[^>]*>', re.I)


def one(p):
    try:
        nb = json.load(open(p, encoding='utf-8-sig'))
    except Exception as e:
        return {'nb': p, 'err': str(e)}
    cells = nb.get('cells', [])
    src = [''.join(c.get('source', '')) for c in cells]
    typ = [c.get('cell_type') for c in cells]
    code = [s for s, t in zip(src, typ) if t == 'code' and s.strip()]
    md = [s for s, t in zip(src, typ) if t == 'markdown']
    allcode, allmd = '\n'.join(code), '\n'.join(md)
    lignes = [sum(1 for l in s.splitlines() if l.strip()) for s in code]
    r = {'nb': p, 'n': len(cells), 'nc': len(code), 'loc': sum(lignes), 'loc_max': max(lignes, default=0),
         'mots': len(re.findall(r'\w+', allmd))}
    r['charge'] = r['mots'] + 8 * r['loc']
    r['alea'] = bool(ALEA.search(allcode)); r['graine'] = bool(GRAINE.search(allcode))
    txt = []
    lg = 0
    for c in cells:
        for o in c.get('outputs') or []:
            t = o.get('text') or (o.get('data') or {}).get('text/plain') or ''
            t = ''.join(t); txt.append(t)
            lg = max(lg, t.count('\n'))
    allout = '\n'.join(txt)
    r['alertes'] = len(ALERTE.findall(allout)); r['chemin_sortie'] = bool(CHEMIN.search(allout))
    r['chemin_code'] = bool(SECRET_ABS.search(allcode)); r['sortie_max'] = lg
    # sequence d'execution : 1..n sans trou
    ec = [c.get('execution_count') for c in cells if c.get('cell_type') == 'code' and ''.join(c.get('source', '')).strip()]
    ec = [e for e in ec if e is not None]
    r['seq'] = bool(ec) and ec == sorted(ec) and len(set(ec)) == len(ec); r['seq1'] = bool(ec) and ec == list(range(1, len(ec) + 1))
    # texte alternatif des images du texte
    alts = [m for m in IMG_MD.findall(allmd)]
    h = IMG_HTML.findall(allmd)
    r['img'] = len(alts) + len(h)
    r['img_alt'] = sum(1 for a in alts if len(a.strip()) >= 8) + sum(1 for x in h if re.search(r'alt="[^"]{8,}"', x))
    # code : fonctions documentees
    defs = len(re.findall(r'^\s*def \w+', allcode, re.M)); docs = len(re.findall(r'^\s*def [^\n]*(?:\n[^\n]*?)??:\s*(?:->[^\n]*)?\n\s+(?:r|f)?(?:"""|\'\'\')', allcode, re.M))
    r['defs'], r['docs'] = defs, docs
    # questions posees au lecteur, prediction avant execution
    t = plat(allmd)
    r['prediction'] = bool(re.search(r'avant (?:de lancer|d.executer|de lire la suite|de regarder)|pariez|a votre avis|quel resultat attendez|predi(?:sez|re) |devinez|essayez d.anticiper', t))
    r['piege'] = bool(re.search(r'piege|erreur (?:frequente|classique|courante)|attention\s*:|contre-exemple|idee recue|confusion', t))
    r['limites'] = bool(re.search(r'\blimites?\b|ne (?:prouve|montre|dit) pas|hypothese|hors de portee', t))
    r['formule'] = bool(re.search(r'\$\$|\$[^$\n]+\$', allmd))
    r['notation'] = bool(re.search(r'\bnotations?\b|\bou \$|glossaire|vocabulaire', t))
    r['tableau'] = bool(re.search(r'^\|.*\|\s*\n\|[\s:|-]+\|', allmd, re.M))
    r['assert'] = bool(re.search(r'^\s*assert |Assert\.|assert_eq!|Debug\.Assert|np\.testing|assert_allclose', allcode, re.M))
    r['dette'] = len(re.findall(r'\bFIXME\b|\bHACK\b|\bXXX\b', allcode + allmd))
    r['pip'] = bool(re.search(r'^\s*[!%]pip install', allcode, re.M))
    r['id'] = bool((nb.get('metadata', {}).get('coursia') or {}).get('id') or nb.get('metadata', {}).get('coursia_id'))
    r['meta'] = sorted(nb.get('metadata', {}).keys())
    r['lance'] = bool(re.search(r'colab\.research|mybinder|lightning|codespaces', allmd, re.I))
    d = re.search(r'(?:duree|temps estime)[^\n]{0,40}?(\d+)\s*(h|min)', t)
    r['duree'] = (int(d[1]) * (60 if d[2] == 'h' else 1)) if d else None
    return r


if __name__ == '__main__':
    C = json.load(open('D:/CoursIA/.tmp/c0415/g/cours.json', encoding='utf-8'))
    import os
    L = [r['nb'] for r in C if os.path.exists(r['nb'])]
    with Pool(6) as po:
        R = po.map(one, L, chunksize=20)
    json.dump(R, open('D:/CoursIA/.tmp/c0416/g/extra.json', 'w', encoding='utf-8'), ensure_ascii=False)
    ok = [r for r in R if 'err' not in r]
    print(len(C), len(L), len(ok))
    import statistics as st
    q = lambda k: [round(x) for x in st.quantiles([r[k] for r in ok], n=20)]
    for k in ('n', 'nc', 'loc', 'loc_max', 'mots', 'charge', 'sortie_max'):
        print(k, 'p5..p95', q(k))
    pc = lambda f, s=ok: f'{100*sum(map(bool, map(f, s)))/max(1, len(s)):.0f} % de {len(s)}'
    print('graine quand alea', pc(lambda r: r['graine'], [r for r in ok if r['alea']]))
    for k in ('alertes', 'chemin_sortie', 'chemin_code', 'seq', 'seq1', 'prediction', 'piege', 'limites', 'tableau', 'assert', 'dette', 'pip', 'id', 'lance', 'duree', 'formule'):
        print(k, pc(lambda r: r[k]))
    im = [r for r in ok if r['img']]
    print('alt complet', pc(lambda r: r['img_alt'] == r['img'], im))
    df = [r for r in ok if r['defs'] >= 3]
    print('docstrings >= moitie', pc(lambda r: r['docs'] * 2 >= r['defs'], df))
    from collections import Counter
    print(Counter(k for r in ok for k in r['meta']).most_common(12))
