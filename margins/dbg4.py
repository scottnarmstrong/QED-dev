exec("def solve"+open("dbg2.py").read().split("def solve")[1].split("rng=random.Random(3)\nfor")[0])
exec(open('chk2.py').read().split("def one(")[0])
rng=random.Random(5);rows=[];rt=[]
pl=[0]*4
for t in range(8):
    q=[rng.randrange(p) for _ in range(4)]; P_=[1,0,0,0]
    D1=(dot(q,q)-1)%p; km=[(a-b)%p for a,b in zip(P_,q)]; D0=dot(km,km)
    S=(sl(q)+E4)*inv(D1)%p; H=(E4+g[0])%p
    con=lambda X:sum(met[a]*mm(g[a],X,g[a]) for a in range(4))*inv(D0)%p
    V0=[con(mm(S,g[m],S)) for m in range(4)]; y=[0]*4
    for a in (1,2,3):
        for m in range(4):
            B=(gl[m]@g[a]-g[a]@gl[m])%p
            W=con((mm(S,g[a],S,g[m],S)-mm(S,g[m],S,g[a],S))%p)
            y[0]+=tr(mm(H,B,H,W)); y[1]+=tr(mm(mm(H,B,g[a]),V0[m])); y[2]+=tr(mm(mm(g[a],B,H),V0[m]))
    y[3]=sum(tr(mm(H,gl[m],H,V0[m])) for m in range(4))
    L=lambda a,b:pow(D0 if a<=0 else inv(D0),abs(a),p)*pow(D1 if b<=0 else inv(D1),abs(b),p)%p
    t1=(16*L(0,1)+16*L(1,1)-8*L(-1,2)+32*L(1,2))%p
    rt.append([v%p for v in y]+[L(1,0),t1]); 
    from data import *
    T=defs([R+'ThreeLoopE/SetECertF1aV0p.lean'],r'f1aV0pTarget_\d+')['f1aV0pTarget_0']
    rows.append([v%p for v in y]+[L(1,0),sum(ev(c,4)*L(*l) for l,c in T)%p])
for r in (rt,rows):
    a,b,c=solve(r,5); print(a,[(v+p//2)%p-p//2 for v in b],c)
print(T)
