"""Dirac traces of the words with a mass insertion as scalar products."""
def pairings(L):
    if not L: yield 1,[]; return
    a=L[0]
    for k in range(1,len(L)):
        r=L[1:k]+L[k+1:]
        for s,p in pairings(r): yield (s if k%2 else -s),[(a,L[k])]+p
def tracepoly(W,P):
    """W: letters of the vertices (0,1 contracted pairs, 3 mass insertion), line i after vertex i; P: matching of lines"""
    n=len(W); seq=[]; inP={i for p in P for i in p}
    for i in range(n):
        if W[i]!=3: seq.append(('v',i))
        if i in inP: seq.append(('l',i))
    con={}
    for c in set(W)-{3}:
        a,b=[i for i in range(n) if W[i]==c]; con[('v',a)]=('v',b); con[('v',b)]=('v',a)
    want={frozenset(p) for p in P}; out=[0]*6
    for s,p in pairings(seq):
        nb={}
        for a,b in p: nb[a]=b; nb[b]=a
        seen=set(); got=set()
        for i in inP:
            x=('l',i); y=nb[x]; seen.add(x); seen.add(y)
            while y[0]=='v': z=con[y]; seen.add(z); y=nb[z]; seen.add(y)
            got.add(frozenset((i,y[1])))
        if got!=want: continue
        cyc=0
        for x in seq:
            if x in seen: continue
            cyc+=1; y=x
            while y not in seen: seen.add(y); z=con[y]; seen.add(z); y=nb[z]
        out[cyc]+=s
    return [(-1)**len(P)*c for c in out]
