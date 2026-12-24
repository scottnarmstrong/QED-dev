import re,json
src='m3/densities.txt'
def parse(s,L):
    r={}
    for t in s.replace(' ','').strip().split('+'):
        e=[0]*len(L)
        for q in t.split('*'):
            if q.isdigit(): continue
            m=re.fullmatch(r'(a\d)(?:\^(\d+))?',q); assert m,(q,s); e[L.index(m[1])]+=int(m[2] or 1)
        r[tuple(e)]=1
    return r
cur=None; S={}
for l in open(src):
    if l.startswith('## '): cur=l[3:].strip().replace(' ',''); L=['a0','a1','a3','a4']+(['a5'] if 'f2a' in cur else []); S[cur]=(L,set()); continue
    if cur is None: continue
    if l.startswith('  U: '): [S[cur][1].add(tuple(sorted(parse(u,L)))) for u in l[5:].split(' ; ')]
    if l.startswith('  E: '):
        for part in re.findall(r'\(([^()]*)\)(?:/\(([^()]*)\))?',l[5:]):
            a=parse(part[0],L); b=parse(part[1],L) if part[1] else {(0,)*len(L):1}
            for q in (a,b,{**a,**b}): S[cur][1].add(tuple(sorted(q)))
    if l.startswith('  vars:'):
        for d in re.findall(r"/\(([^()]*)\)'",l): S[cur][1].add(tuple(sorted(parse(d,L))))
nm={'j2f2a':'m3_j22a','j2f2b':'m3_j22b','y2f2a':'m3_y22a','y2f2b':'m3_y22b'}
for k,(L,q) in S.items():
    q=sorted((x for x in q if len(x)>1),key=len); open(f'polys/{nm[k]}.txt','w').write(f'{len(L)} {len(q)}\n'+''.join(f"{len(p)} {' '.join(str(x) for e in p for x in e)}\n" for p in q)); print(k,len(q),list(map(len,q)))
