"""Lean data for f3h: on each ray with a piece of order <= 0, each class, each order n < margin: polynomials Y_m (one per mode m), Y_m = cleared numerator
of the mode's coefficient of t^n with a COMMON clearing exponent E (iL -> 1/L_k, times prod L_k^E_k); identity: sum_m Y_m = 0 in Q[a0..a5,d]."""
import sys,json,gzip,time
exec(open('../hx/hray.py').read().split("if __name__=='__main__':")[0])
T=load('true'); crit=json.load(open(H+'/crit_h.json')); tot=combine(T['all']); LCM=fmpq_poly([1]); out=[]; t0=time.time()
for ws in crit:
    w=eval(ws); r,low=ray(tot,w,LCM)
    for ci,q in enumerate(r):
        m=q['margin'] if q['margin'] is not None else q['top']+1
        for n in range(q['o']+q['mw'],m):
            k=n-q['mw']; cs=[(md,v.c[k-v.o] if v.o<=k<v.o+K else ZR) for md,v in q['parts']]
            dcts=[c.to_dict() for _,c in cs if c!=0]
            if not dcts: continue
            E=[max(int(e[7+j]) for dd in dcts for e in dd) for j in range(6)]; L=list(LEAD.values()); Ys=[]
            for md,c in cs:
                if c==0: continue
                dd=c.to_dict(); Y=R.from_dict({tuple(int(z) for z in e[:7])+tuple(E[j]-int(e[7+j]) for j in range(6)):cc for e,cc in dd.items()}).compose(*G[:7],*L); Ys.append((md,Y))
            S_=sum((Y for _,Y in Ys),ZR); assert S_==0,(ws,ci,n)
            out.append(dict(ray=w,cls=ci,kappa=q['kappa'],order=n,margin=m,lead_polys={k_:str(v_) for k_,v_ in LEAD.items()},E=E,modes=[md for md,_ in Ys],sizes=[len(Y) for _,Y in Ys],degree=[int(Y.total_degree()) for _,Y in Ys],Y=[str(Y) for _,Y in Ys]))
    print(ws,'identities so far',len(out),round(time.time()-t0),'s',flush=True)
json.dump(out,gzip.open(H+'/lean_h.json.gz','wt'))
print('identities',len(out),'total terms',sum(sum(z['sizes']) for z in out),'max terms of one Y',max(max(z['sizes']) for z in out),'max degree',max(max(z['degree']) for z in out))
