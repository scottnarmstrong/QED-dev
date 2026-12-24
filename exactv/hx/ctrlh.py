import sys,os,json,time
sel,ins=sys.argv[1],sys.argv[2]; os.environ['INS']=ins
exec(open('../hx/hray.py').read().split("if __name__=='__main__':")[0])
T=load(ins); RY=[tuple(map(int,l.split())) for l in open(H+'/../../fans/rays/h.txt')]
crit=json.load(open(H+'/crit_h.json')); RY=[w for w in RY if str(w) in crit]+[w for w in RY if str(w) not in crit]
LCM=fmpq_poly([1])
for k,v in T.items():
    for o,s_ in v:
        for p in o.values():
            for c in p.values(): LCM=LCM*c.m//LCM.gcd(c.m)
for n_ in range(8):
    for j_ in range(8-n_):
        for c in outer(n_,j_).values(): LCM=LCM*c.m//LCM.gcd(c.m)
tot=combine(T[sel]); t0=time.time(); n=0
for w in RY:
    r,low=ray(tot,w,LCM); n+=1
    bad=[q for q in r if q['margin'] is not None and q['margin']<=0]
    if bad: print('control',sel,'INS',ins,'FAILS at',w,'margins',[q['margin'] for q in bad],'after',n,'rays',round(time.time()-t0),'s',flush=True); break
else: print('control',sel,'INS',ins,'PASSES on all',n,'rays',flush=True)
