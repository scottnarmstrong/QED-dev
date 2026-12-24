from forest import *
x=sys.argv[1]; mx=int(sys.argv[2]); f=Fam(x); n=len(f.L)
t=time.time(); a=enumrays(fanpolys(f,[()]),n,mx); print(x,'bare enum',len(a),round(time.time()-t,1),'qhull',len(rays(fanpolys(f,[()]),n)[0]),flush=True)
if x=='j':
    A=UVel(f,(2,5));B=UVel(f,(1,2,4,5)); fo=[(),(B,),(A,),(B,A)]
    q=fanrays(f,fo); e=enumrays(fanpolys(f,fo),n,mx); print('UV',len(q),len(e),max(map(max,q)),set(e)<=set(q))
if x=='c':
    G1=UVel(f,(1,2,4,5,6,7)); G2=UVel(f,(0,1,3,4,5,6)); fo=[(),(G1,),(G2,)]
    ps=fanpolys(f,fo); print([len(p) for p in ps],flush=True); t=time.time(); e=enumrays(ps,n,mx); print('UV',len(e),max(map(max,e)),round(time.time()-t,1),flush=True)
