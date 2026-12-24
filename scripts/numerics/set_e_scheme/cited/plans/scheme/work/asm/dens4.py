"""Merged d=4 densities (with completions) of the lower-loop objects from the certificate labels: F2, dF2, F1, dF1, self-energy S (+ insertion). Cached."""
import os as _o; [_o.environ.setdefault(k,'1') for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS')]
import sys,os,pickle
W='QED-he6/plans/scheme/work/asm/'
S='QED-he6/plans/scheme/study/residual'; sys.path.insert(0,S); os.chdir(S); os.environ.setdefault('QED_ROOT','QED-he6/wt/e6glue')
import sympy as sp
NAME={'p0':('p',0,'V0p'),'t0':('t',0,'V0t'),'p1':('p',1,'V1p'),'t1':('t',1,'V1t'),'S0':('S',0,'S0'),'S1':('S',1,'S1'),'p2':('p',2,'V2p')}
def den(g,k):
    fn=W+f'd4_{g}_{k}.pkl'
    if os.path.exists(fn): return pickle.load(open(fn,'rb'))
    from tr import fit,p
    from dens import Den,merged
    kind,ins,suf=NAME[k]; name=f'F{g}{suf}'; ok=False
    for pad in (0,1,2):
        for fac in ((pow(2,-1,p),1) if kind=='S' else (1,)):
            ok,Sc,N,r=fit(g,kind,ins,4,name,pad=pad,fac=fac)
            if ok: break
        if ok: break
    assert ok,name
    x=Den(g,merged(g,name,{l:sp.Integer(v) for l,v in Sc.items()}))
    def at4(P):
        r={}
        for e,co in P.items(): r[e[1:]]=r.get(e[1:],0)+co*4**e[0]
        return {e:float(co) for e,co in r.items() if co}
    d=dict(N=at4(x.N),U=at4(x.U),F=at4(x.F),mm=x.mm,g=x.g,nu=x.nu,L=x.L,fit=(pad,fac if fac==1 else 'half',len(Sc))); pickle.dump(d,open(fn,'wb')); return d
if __name__=='__main__':
    for a in sys.argv[1:]:
        g,k=a.split(':')
        try: d=den(g,k); print(a,'nu',d['nu'],'L',d['L'],'mm',d['mm'],'g',d['g'],'terms',len(d['N']),'fit',d['fit'],flush=True)
        except Exception as e: print(a,'FAILED',repr(e)[:200],flush=True)
