# Independent comparison: d = 4 against the Lean data, and the mirror pairs b/e, d/f for all d.
import os,re,json,glob,itertools
from pathlib import Path
src=''.join(open(f).read() for f in glob.glob(os.environ.get('QED_ROOT',str(Path(__file__).resolve().parents[3]))+'/QED/ThreeLoopE/SetETraceRemainder*.lean'))
C={}
HERE=Path(__file__).resolve().parent
for x in 'abcdefghij':
    m=re.search(r'def f3%sScalelessRemainder : LinComb :=(.*?)(?=\n\n|/--|\nend|\nnamespace)'%x,src,re.S)
    K={}
    for a,b in re.findall(r'\(\[([-\d, \n]+)\],\s*\[(-?\d+)\]\)',m.group(1)) if m else []:
        k=tuple(int(t) for t in a.split(',')); assert k not in K; K[k]=int(b)
    j=json.load(open(HERE/f'data/f3{x}_completion.json'))
    c={tuple(n):v for n,v in j['completion']}; assert len(c)==len(j['completion'])
    C[x]=c
    at4={n:sum(v*4**i for i,v in enumerate(p)) for n,p in c.items()}; at4={n:v for n,v in at4.items() if v}
    print('f3'+x,'labels',len(c),'deg',max([len(p)-1 for p in c.values()] or [0]),'d=4: repo',len(K),'ours',len(at4),'EQUAL' if K==at4 else 'DIFFERENT', 'found def' if m else 'no def', 'not integer' if any(not isinstance(q,int) for p in c.values() for q in p) else 'integer')
def perm(a,b):
    if len(C[a])!=len(C[b]): return 'sizes differ'
    B={k:tuple(v) for k,v in C[b].items()}
    r=[s for s in itertools.permutations(range(9)) if all(B.get(tuple(k[s[i]] for i in range(9)))==tuple(v) for k,v in C[a].items())]
    return r[:3]
print('mirror b->e',perm('b','e')); print('mirror d->f',perm('d','f'))
