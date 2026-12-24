import forest; from run2 import *; from final_fo import FO
rg=random.Random(int(sys.argv[2])); x=sys.argv[1]; f,e=setup(x,False); fo=named(e,FO[x]); T=[0,0];n=0
t00=time.time()
while time.time()-t00<48:
    w=[rg.randrange(rg.choice((3,5,8))) for _ in f.L]; q=rg.choice(fo); w=full(f.L,w); o=ordphi(f,q,w); w=[a-o if i in f.L else 0 for i,a in enumerate(w)]; r=[]
    for k,a in enumerate((1,2)):
        forest.ADAPT=a; f.cache={}; t=time.time(); z=term(f,q,w,5); T[k]+=time.time()-t; r.append(None if z is None or z[0]>2 else (z[0],z[1][0]))
    n+=1; assert r[0]==r[1],(w,nm(q),r)
print(x,'agree on',n,'random terms; times',[round(z,1) for z in T])
