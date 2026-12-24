import sys; seed=int(sys.argv[1]); LIM=float(sys.argv[2]); sys.argv=['x','2','0','0']
exec(open('hmar.py').read().split("t0=time.time()")[0])
LIM=70; import itertools; rg2=random.Random(seed); t0=time.time(); n=0; mn=99; bad=[]; hist={}
while time.time()-t0<LIM:
    v=[rg2.randrange(-6,4) for _ in range(6)]
    if rg2.random()<.7:   # bias to eikonal-like corners
        v[0]=2*rg2.randrange(-3,2)+rg2.choice((0,0,1)); v[1]=2*rg2.randrange(-3,2); v[2]=2*rg2.randrange(-3,2); 
        for a,b in ((3,0),(4,1),(5,2)): v[a]=v[b]//2+rg2.choice((-1,0,0,0,1))
    w=dict(enumerate(v)); o=phis(T if False else [t for t in T],w,al,2); m_=min(o)
    if not any(x>=0 for x in o): continue
    shift=max(x for x in o if True); 
    if not (0 in o): w={l:x-min(o) if min(o)>0 else x for l,x in w.items()}
    if not any(w.values()): continue
    if 0 not in phis(T,w,al,2): continue
    b,rw=ser.order(T,w,al,2,nu); n+=1; mn=min(mn,b); hist[min(b,99)]=hist.get(min(b,99),0)+1
    if b<=0: bad.append((v,b,rw))
print('random directions',n,'min margin',mn,dict(sorted(hist.items())),'nonpositive',len(bad),bad[:8])
