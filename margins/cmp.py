import forest; from run2 import *
rg=random.Random(2)
for x,s in (('j','PA AC PAC AD CD ACD'),('b','PA BA AD ABD DE'),('i','PA PB AC PAC'),('g','QA AD'),('a','AB PA QB')):
    f,e=setup(x,False); t1=t2=0
    for fo in named(e,s):
        for _ in range(3):
            w=[rg.randrange(3) if i in f.L else 0 for i in range(9)]; o=ordphi(f,fo,w); w=[a-o if i in f.L else 0 for i,a in enumerate(w)]
            forest.MULTI=True; f.cache={}; t=time.time(); A_=term(f,fo,w,3); t1+=time.time()-t
            forest.MULTI=False; f.cache={}; t=time.time(); B_=term(f,fo,w,3); t2+=time.time()-t
            ok=(A_ is None or A_[0]>2) and (B_ is None or B_[0]>2) or (A_ and B_ and A_[0]==B_[0] and A_[1][:2]==B_[1][:2])
            if not ok: print(x,nm(fo),w,A_ and A_[:2],B_ and B_[:2])
    print(x,'compared',s,round(t1,1),round(t2,1),flush=True)
