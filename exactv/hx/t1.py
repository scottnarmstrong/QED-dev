import sys; exec(open('../hx/hray.py').read().split("if __name__=='__main__':")[0])
T=load(); import time
LCM=fmpq_poly([1])
for k,v in T.items():
    for o,s in v:
        for p in o.values():
            for c in p.values(): LCM=LCM*c.m//LCM.gcd(c.m)
for n in range(8):
    for j in range(8-n):
        for c in outer(n,j).values(): LCM=LCM*c.m//LCM.gcd(c.m)
print('LCM',LCM)
tot=combine(T['all']); t0=time.time()
for w in [tuple(map(int,x.split(","))) for x in sys.argv[1:]]:
    r,l=ray(tot,w,LCM); print(w,l,[(q["margin"],q["kappa"],len(q["modes"])) for q in r],round(time.time()-t0,1),flush=True)
