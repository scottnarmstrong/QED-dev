"""Traces of the words with one photon as polynomials."""
import re,sys
T='@W@/repo/QED/FourLoop/SetOneD/'
def padd(p,q,c=1):
    r=[0]*max(len(p),len(q))
    for i,v in enumerate(p): r[i]+=v
    for i,v in enumerate(q): r[i]+=c*v
    while r and r[-1]==0: r.pop()
    return r
def contract(w):
    """trace of a word of indices (each twice), divided by 4: dict pairing -> polynomial. Slashes are different lines v_i"""
    w=tuple(w); best=min(((j-i,i,j) for i in range(len(w)) for j in range(i+1,len(w)) if w[i][0]=='g' and w[i]==w[j]),default=None)
    def lin(L):
        o={}
        for c,x in L:
            for k,v in contract(x).items(): o[k]=padd(o.get(k,[]),v,c)
        return o
    if best:
        _,i,j=best
        if j==i+1: return {k:[0]+v for k,v in contract(w[:i]+w[j+1:]).items()}
        c=w[i+1]; r=w[i+2:j]
        return lin([(2,w[:i]+r+(c,)+w[j+1:]),(-1,w[:i]+(c,w[i])+r+(w[j],)+w[j+1:])])
    if not w: return {():[1]}
    if len(w)%2: return {}
    o={}
    for j in range(1,len(w)):
        for k,v in contract(w[1:j]+w[j+1:]).items():
            q=tuple(sorted(k+(tuple(sorted((w[0][1],w[j][1]))),))); o[q]=padd(o.get(q,[]),v,(-1)**(j-1))
    return o
src=open(T+'ElectronTable.lean').read(); s=src[src.index('def matchings '):]; s=s[s.index(':= [')+3:s.index(']]')+2]
MA=[tuple(p) for p in eval(s)]
def below(m): return [P for P in MA if all(a<m and b<m for a,b in P)]
def word(w):
    """w: codes 0 leg, 1 photon, 3 insertion, after the first external vertex"""
    V=(0,)+tuple(w); n=len(V); out={}
    for mask in range(2**n):
        it=[]
        for k,v in enumerate(V):
            if v!=3: it.append(('g',v))
            if mask>>k&1: it.append(('v',k))
        c=bin(mask).count('1')
        if c%2: continue
        for P,v in contract(it).items(): out[tuple(sorted(P))]=padd(out.get(tuple(sorted(P)),[]),v,(-1)**(c//2))
    return [out.get(tuple(sorted(P)),[]) for P in below(n)]
def data(f,n):
    s=open(T+f).read(); s=s[s.index(f'def {n} '):]; s=s[s.index(':= [')+3:]; d=0
    for i,c in enumerate(s):
        d+=(c=='[')-(c==']')
        if d==0: return eval(s[:i+1])
at=lambda p,d:sum(c*d**i for i,c in enumerate(p))
if __name__=='__main__':
    import textwrap; ok=True; out=[]
    for w,L in data('InnerWords.lean','plainData')+data('TraceMassTable.lean','massData'):
        t=word(w); r={(at(p,4),c) for p,c in zip(t,L)}; q={c/a for a,c in r if a}; z=all((a==0)==(c==0) for a,c in r)
        assert len(q)==1 and z and len(t)==len(L),(w,q,z); f=q.pop(); assert f==int(f) or (2*f)==int(2*f); f2=int(2*f)
        L2=[[int(c*f2)//2 for c in p] for p in t]; assert all(at(p,4)==c for p,c in zip(L2,L))
        out.append((w,f,L2))
    print([(w,f) for w,f,_ in out],file=sys.stderr)
    b=[f'({w}, {l})' for w,_,l in out]
    print(',\n'.join('\n'.join(textwrap.wrap(x,98,initial_indent='  ',subsequent_indent='    ')) for x in b))
