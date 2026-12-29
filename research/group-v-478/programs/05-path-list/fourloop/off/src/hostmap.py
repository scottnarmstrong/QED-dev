"""hostmap.py MAP: sectors of a host map with 17 hosts against the zero sectors of QED/FourLoop/GroupV/Hosts.lean, and every change of momenta checked for general z (each line of the sector goes to one line of the target sector with the same mass and the same coefficient of p^2; X integer with determinant 1 or -1)"""
import sys,re,collections; from fractions import Fraction as Fr
LEAN=open(((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/wt/fl-v3-table/QED/FourLoop/GroupV/Hosts.lean')).read(); Z={h:[(int(a),int(b)) for a,b in re.findall(r'\((\d+), (\d+)\)',re.search(r'def zeros%d : List[^\n]*\[(.*?)\]'%h,LEAN,re.S)[1])] for h in range(17)}
t=open(sys.argv[1]).read().split(); NF,L,N,n0=map(int,t[:4]); i=4; ix={}; k=0
for a in range(L):
    for b in range(a,L): ix[a,b]=k; k+=1
for a in range(L): ix[a,L]=k; k+=1
F=[]
for f in range(NF): D=[[int(x) for x in t[i+N*a:i+N*a+N]] for a in range(N)]; i+=N*N; c=[tuple(x.split(':')) for x in t[i:i+n0]]; i+=n0; F.append((D,c))
LIVE={}; bad=collections.Counter(); nm=0; ex=[]
form=lambda D:{(a,b):D[ix[a,b]] for a in range(L) for b in range(a,L+1) if D[ix[a,b]]}
def sub(q,X):
    o=collections.defaultdict(int)
    for (a,b),c in q.items():
        A=X[a]; B=X[b] if b<L else [0]*L+[1]
        for r in range(L+1):
            if A[r]:
                for s in range(L+1):
                    if B[s]: o[min(r,s),max(r,s)]+=c*A[r]*B[s]
    pp=o.pop((L,L),0); return {k:v for k,v in o.items() if v},pp
while i<len(t):
    h,m,h2,m2,k=map(int,t[i:i+5]); i+=5; LIVE[h,m]=(h2,m2)
    for g in range(k+1):
        y=[Fr(x) for x in t[i:i+20]]; i+=20; X=[y[4*r:4*r+4]+[y[16+r]] for r in range(4)]; nm+=1
        if any(v.denominator!=1 for r in X for v in r): bad['fraction']+=1; continue
        X=[[int(v) for v in r] for r in X]; tg={}
        for b in range(n0):
            if m2>>b&1: tg[tuple(sorted(form(F[h2][0][b]).items()))]=b
        seen=set(); ok=True
        for a in range(n0):
            if m>>a&1:
                q,pp=sub(form(F[h][0][a]),X); b=tg.get(tuple(sorted(q.items())))
                # line = q + pp p^2 + mass ; stored constant 'mass:coefficient of p^2' of the line, all with p^2 = -z
                if b is None or F[h][1][a][0]!=F[h2][1][b][0] or int(F[h][1][a][1])+pp!=int(F[h2][1][b][1]): ok=False; break
                seen.add(b)
        ok=ok and len(seen)==bin(m).count('1')==bin(m2).count('1')
        if not ok: bad['wrong']+=1; ex.append((h,m,h2,m2,g))
d=[(h,m) for h in range(17) for m in range(1<<n0) if ((h,m) in LIVE)==any(m&~M==0 for M,_ in Z[h])]; tr=[s for s in LIVE.values() if LIVE.get(s)!=s]
print(sys.argv[1],'sectors',len(LIVE),'representatives',len(set(LIVE.values())),'maps',nm,'errors',dict(bad),ex[:5],'; targets that are not representatives',len(tr),'; masks (17 hosts x 2048) that differ from the zeros in Lean',len(d),collections.Counter(h for h,_ in d).most_common(3))
