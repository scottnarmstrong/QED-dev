"""Forests of divergent subdiagrams."""
import itertools
def blocks(w):
    n=6; res=[]
    for i in range(n):
        for l in range(2,n):
            A=[(i+t)%n for t in range(l)]; lab=[w[a] for a in A]; q=lab.count(0); ins=[c for c in (1,2) if lab.count(c)==2]; out=[c for c in (1,2) if lab.count(c)==1]
            if not ins or q==2 or q+len(out)>1: continue
            sp={c:(lab.index(c),l-1-lab[::-1].index(c)) for c in ins}
            if not all(any(a<=t<b for a,b in sp.values()) for t in range(l-1)): continue
            lines=[A[t] for t in range(l-1)]
            ar={c:{A[t] for t in range(a,b)} for c,(a,b) in sp.items()}
            res.append(('SV'[q+len(out)],set(ins),set(lines),ar,(A[0]-1)%n))
    return res
def forests(w):
    B=blocks(w); F=[]
    for r in range(len(B)+1):
        for S in itertools.combinations(range(len(B)),r):
            if all(B[a][2]<B[b][2] or B[b][2]<B[a][2] or not (B[a][2]&B[b][2]) for a,b in itertools.combinations(S,2)):
                if all(not(B[a][1]&B[b][1]) or B[a][2]<B[b][2] or B[b][2]<B[a][2] for a,b in itertools.combinations(S,2)):
                    F.append((' '.join('%s%s'%(B[a][0],''.join(map(str,sorted(B[a][2])))) for a in S) or '1',[B[a] for a in sorted(S,key=lambda a:len(B[a][2]))]))
    return F
if __name__=='__main__':
    for w in ('001122','001212','001221','010122','010212','011022','012012','012021'): print(w,[f[0] for f in forests(tuple(map(int,w)))])
