"""The 36 masters: label at rest, merged label and certificate; used by genmast.py and still.py."""
import json,re,subprocess,itertools,sys; sys.dont_write_bytecode=True
from fractions import Fraction as F
W='@W@/repo'; N='QED/FourLoop/SetOneD/Num/'
import os; show=lambda f:open(W+'/'+N+f).read()
KEY=[int(x) for x in re.search(r'def masterKey \(a : ℕ\) : ℕ := \[(.*?)\]',show('StartMastersExist.lean'),re.S).group(1).replace('\n',' ').split(',')]; assert len(KEY)==36
R=json.load(open('@W@/id/dec/rest/restall.json')); A=json.load(open('@W@/id/dec/pilot/all.json')); SEC={s['k']:s for s in A['sectors']}
det=lambda M:M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])-M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])+M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0])
MATS=[M for M in itertools.product(itertools.product((0,1,-1),repeat=3),repeat=3) if abs(det(M))==1]
def merge(k,e,k2,e2):
    """join g and M with row_i(k) = +- row_{g i}(k2) M"""
    a=SEC[k]['lines'];b=SEC[k2]['lines']
    for M in MATS:
        im=[(m,tuple(sum(v[x]*M[x][y] for x in range(3)) for y in range(3))) for m,v in b]; g=[]
        for m,v in a:
            j=[j for j,(m2,w) in enumerate(im) if m2==m and (w==tuple(v[:3]) or tuple(-x for x in w)==tuple(v[:3]))]
            if len(j)!=1: break
            g.append(j[0])
        else:
            if [sum(e[i] for i in range(len(a)) if g[i]==j) for j in range(len(b))]==list(e2[:len(b)]): return g,[list(r) for r in M]
    raise Exception((k,e,k2,e2))
C={(c['name'][1],tuple(c['name'][2])):(n,c) for n,c in enumerate(R['certs']) if c['name'][0]=='label'}
key=lambda k,e: sum((x+6)<<(4*j) for j,x in enumerate(e))+(k<<36)
OUT=[]
for a,K in enumerate(KEY):
    k=K>>36; e=[((K>>(4*i))&15)-6 for i in range(9)]; n,c=C[k,tuple(e)]; (k2,e2,p),=c['target']; assert p==[[0,0,1]] and c['h']==[[0,0,1]]
    g,M=merge(k,e,k2,e2); OUT.append(dict(a=a,key=K,k=k,e=e,cert=n,k2=k2,e2=e2,key2=key(k2,e2),join=g,M=M,q=c['q'],mast={k_:pp for k_,_,pp in c['mast']},rel=len(c['mult'])))
if __name__=='__main__':
    t=show('StartMastersRows.lean'); lst=lambda s:eval(s)
    den=eval(re.search(r'def masterDen : List \(List ℤ\) := (\[.*?\]\])',t,re.S).group(1).replace('\n',' '))[0]
    fs=sorted(os.listdir(W+'/'+N)); src=''.join(show(f.split('/')[-1]) for f in fs if 'StartMastersData' in f)
    ev=lambda l,x:sum(c*x**i for i,c in enumerate(l)); evq=lambda q,d:sum(c*d**a for a,b,c in q); ok=0
    for o in OUT:
        s=[]
        for v,kv in enumerate((0,2,7)):
            m=re.search(r'def mT%dv%d : List \(List ℤ\) :=\s*(\[.*?)\n\n'%(o['a'],v),src,re.S); T=eval(m.group(1).replace('\n',' ')); h=T[0] if T else []
            for x in range(-40,41):
                e_=F(x,7); d=4-2*e_; l=evq(o['mast'].get(kv,[]),d)*ev(den,e_); r=evq(o['q'],d)*ev(h,e_)
                if l!=r: s.append(v); break
        ok+=not s; print(o['a'],o['k'],o['e'],'->',o['k2'],o['e2'],'join',o['join'],'M',o['M'],'rel',o['rel'],'table', 'equal' if not s else ('DIFFERENT',s))
    print('equal for',ok,'of 36')
