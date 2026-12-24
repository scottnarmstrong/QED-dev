"""Exact label tables over Z[d] of open-line objects on a 9-line parent geometry. numer(kind,tokens,V,m2) ; tokens: 'a0','a1',.. photon ends (photon line = index), int electron lines, 'm' mass insertion."""
import os,subprocess,itertools,functools
import sympy as sp
H=os.path.dirname(os.path.abspath(__file__))
row=lambda u,v:[(u[a]*v[b]+u[b]*v[a]) if a!=b else u[a]*v[a] for a in range(4) for b in range(a,4) if (a,b)!=(3,3)]
def geom9(keep,used):
    """keep: {line: (vector,m2)}; used: loop indices present. Returns V,m2 with a tadpole on each absent loop and fillers, invertible, sub-loops closed"""
    absent=[i for i in range(3) if i not in used]; V=[None]*9; m=[0]*9
    for l,(v,q) in keep.items(): V[l]=list(v); m[l]=q
    for i in absent: V[i]=[int(i==j) for j in range(4)]; m[i]=1
    def rk(S): return sp.Matrix([row(v,v) for v in S]).rank()
    S=[v for v in V if v]; assert rk(S)==len(S)
    U=[v for v in itertools.product((0,1),repeat=4) if any(v[:3])]; U.sort(key=lambda v:(any(v[i] for i in absent),sum(v)))
    for l in range(9):
        if V[l] is None:
            for u in U:
                if rk(S+[list(u)])==len(S)+1: V[l]=list(u); S.append(list(u)); break
    assert all(V); return V,m
@functools.lru_cache(None)
def _num(kind,toks,V,m2):
    V=[list(v) for v in V]; V=[[-z for z in v] if v[3]==-1 else v for v in V]; Mi=sp.Matrix([row(v,v) for v in V]).inv(); c0=[v[3]**2-m for v,m in zip(V,m2)]
    ph=[]; t=[]
    for x in toks:
        if x=='m': t.append(99)
        elif isinstance(x,str):
            i=int(x[1:]); 
            if i not in ph: ph.append(i)
            t.append(100+ph.index(i))
        else: t.append(x)
    s=f"{dict(p=0,t=1,S=2)[kind]} {len(t)} "+' '.join(map(str,t))+'\n'+' '.join(map(str,ph))+'\n'; ls=sorted({x for x in t if x<99}); vec={l:V[l] for l in ls}; vec[9]=[0,0,0,1]; L=ls+[9]
    for i,a in enumerate(L):
        for b in L[i:]:
            r=sp.Matrix([row(vec[a],vec[b])])*Mi; k=vec[a][3]*vec[b][3]-sum(r[i]*c0[i] for i in range(9)); co=[2*z for z in r]+[2*k]; assert all(z.is_integer for z in co); s+=f'{a} {b} '+' '.join(map(str,co))+'\n'
    o=subprocess.run([H+'/sym2'],input=s,capture_output=True,text=True); assert o.returncode==0,o.stderr
    R=[]
    for q in o.stdout.splitlines():
        v=list(map(int,q.split())); c=v[9:]
        while c and c[-1]==0: c.pop()
        R.append((tuple(v[:9]),tuple(c)))
    return tuple(R)
def numer(kind,toks,V,m2): return list(_num(kind,tuple(toks),tuple(map(tuple,V)),tuple(m2)))
def tokens(x):      # token chain of family f3x or 2a,2b,1
    from data import SEG,PH
    if x=='1': return ['a0',3,'a0']
    if x=='2a': return ['a0',3,'a1',4,'a0',5,'a1']
    if x=='2b': return ['a0',3,'a1',4,'a1',3,'a0']
    fi='abcdefghij'.index(x); s,p=SEG[fi],PH[fi]; r=[]
    for i in range(6):
        r.append(f'a{p[i]}')
        if i<5: r.append(s[i])
    return r
GEO={'1':({0:([1,0,0,0],0),3:([1,0,0,1],1)},(0,)),'2b':({0:([1,0,0,0],0),1:([0,1,0,0],0),3:([1,0,0,1],1),4:([1,1,0,1],1)},(0,1)),
     '2a':({0:([1,0,0,0],0),1:([0,1,0,0],0),3:([1,0,0,1],1),4:([1,1,0,1],1),5:([0,1,0,1],1)},(0,1))}
def geo(x):
    if x in GEO: return geom9(*GEO[x])
    from data import setE; from fan import geom
    V,m2=geom(setE(x)); return V,m2
def contract(tk,A):   # remove photon A=(g,e) with single electron e inside -> 'm' insertion ; or plain graph with that line joined
    g,e=A; i=tk.index(f'a{g}'); assert tk[i+1]==e and tk[i+2]==f'a{g}' and tk[i-1]==tk[i+3]; return tk[:i]+['m']+tk[i+3:], tk[:i]+tk[i+4:]
if __name__=='__main__':
    # controls: f3j from tokens = completion tables ; one/two-loop tables = Lean labels + known scaleless
    from completion import full
    for x in 'jhb':
        V,m2=geo(x); N=numer('p',tokens(x),V,m2); print(x,{l:list(c) for l,c in N}=={l:c for l,c in full(x).items()})
    V,m2=geo('1'); print('F1aV0p',[(l[0],l[3],c) for l,c in numer('p',tokens('1'),V,m2)]); print('F1aV0t',[(l[0],l[3],c) for l,c in numer('t',tokens('1'),V,m2)]); print('S',[(l[0],l[3],c) for l,c in numer('S',tokens('1'),V,m2)])
    print('F1aV1p',[(l[0],l[3],c) for l,c in numer('p',['a0',3,'m',3,'a0'],V,m2)])
    import tr
    for n in ('F1aV0p','F1aV0t','F1aS0','F1aV1p'): print(n,tr.tgt(n))
