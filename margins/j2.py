from forest import *
f=Fam('j')
A=UVel(f,(2,5));B=UVel(f,(1,2,4,5));C=IRel(f,(0,),(3,));D=IRel(f,(0,1),(3,4))
fo=[(),(B,),(A,),(B,A),(C,),(B,C),(A,C),(B,A,C)]
t=time.time(); rs=fanrays(f,fo); print(len(rs),time.time()-t,flush=True)
tv=testvecs(f,fo,rs); print(len(tv))
for w in tv[:12]:
    for i,e in enumerate(fo):
        if ordphi(f,e,w)<0: continue
        t=time.time(); 
        try: r=term(f,e,w,1); print([w[q] for q in f.L],i,r and r[0],round(time.time()-t,2),flush=True)
        except AssertionError as x: print('ASSERT',w,i,str(x)[:60],flush=True)
