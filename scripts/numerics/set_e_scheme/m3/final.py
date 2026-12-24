from compl import *
out={}
for nf,k in (('f2b','t'),('f2a','t'),('f2b','S'),('f2a','S')):
    LL=AN[:4] if nf=='f2b' else AN[:5]; TS=globals()[nf](k); n=len(LL); ps,P,rays,F=fan(TS,LL); RY=sorted(rays); V=np.array(RY,dtype=np.int64); c=(P@V.T).min(0)
    cones=[]
    for p in P:
        I=[i for i in range(len(RY)) if V[i]@p==c[i]]
        r=0; M=[list(map(Fr,map(int,V[i]))) for i in I]      # exact rank
        for col in range(n):
            q=next((i for i in range(r,len(M)) if M[i][col]),None)
            if q is None: continue
            M[r],M[q]=M[q],M[r]
            for i in range(r+1,len(M)):
                if M[i][col]: f_=M[i][col]/M[r][col]; M[i]=[x-f_*y for x,y in zip(M[i],M[r])]
            r+=1
        if r==n: cones.append(I)
    bad=0
    for I in cones:
        for p in ps:
            A=np.array(p)@V[I].T; bad+=not (A==A.min(0)).all(1).any()
    crit={}; naive=set()
    for i,v in enumerate(RY):
        for z in TS:
            b,info=ray([z],v)
            if isinstance(info[0][1],int) and info[0][1]<=0: naive.add(i)
            if b: crit.setdefault(i,[]).append((z['name'],min(o for _,o,_ in b)))
        assert not ray(TS,v)[0]
    nc=[sum(i in crit for i in I) for I in cones]; mix=sum(any(RY[i][0]*RY[j][1]<0 for i in I for j in I) for I in cones)
    mc=[max((sum(1 for i in I if i in crit) ) for I in cones)]
    print(nf,k,'terms',len(TS),'rays',len(RY),'maximal cones',len(cones),'linearity failures',bad,'non-simplicial',sum(len(I)>n for I in cones),'mixed',mix,'truly critical rays',len(crit),'naive only',[RY[i] for i in sorted(naive-set(crit))],'critical per cone',{j:nc.count(j) for j in sorted(set(nc))},flush=True)
    for i in crit: print('     ',RY[i],crit[i])
    out[nf+'_'+k]=dict(lines=LL,rays=RY,critical=[RY[i] for i in crit],cones=cones)
json.dump(out,open('../rays.json','w'))
