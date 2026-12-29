"""nopole.py SUB 0+|0- : at z = 0 the adjoint solutions without a pole, and the solutions F which are annihilated by all of them (they contain the regular ones). x = |z|. -> row/np_SUB_SIGN.pkl (heads of the annihilated F, heads of the adjoint class)"""
from cfg import *
import sys,pickle,time; sys.path.insert(0,'src'); from blk import *; t0=time.time(); sub,sg_=sys.argv[1:3]; ix=pickle.load(open('row/clo.pkl','rb'))[0 if sub==NB else 1]; n=len(ix); E=sub_(ix); Y=fmpq_poly([0,-1])
if sg_=='0-': E={k:(a(Y),b(Y)) for k,(a,b) in E.items()}
LIM=3; F=Local(E,n,0); F.exact(LIM); print('F: exponents',F.ex,'sum',F.total,'%.0f s'%(time.time()-t0),flush=True); A=Local({(j,i):(-a,b) for (i,j),(a,b) in E.items()},n,0); A.exact(LIM); print('adjoint: exponents',A.ex,'sum',A.total,'%.0f s'%(time.time()-t0),flush=True)
def heads(O,kmax):
    """for each class of exponents {(k,l): {(i,column): value}} of the kept solutions in the original functions"""
    out={}
    for sg,g,w,KS in O.keep:
        H={}
        for (i,j),r in O.Tinv.items():
            o=order(r); lo=low(r[0]); c=[r[0][t] for t in range(lo,r[0].degree()+1)]
            for m,xs in g.items():
                for t,y in enumerate(c):
                    k=m+o+t
                    if k>kmax or y==0: continue
                    for l,x in enumerate(xs):
                        for a in range(w):
                            if x[j,a]!=0: M=H.setdefault((k,l),{}); M[i,a]=M.get((i,a),0)+y*x[j,a]
        out[sg]=({q:{k:v for k,v in M.items() if v!=0} for q,M in H.items()},w)
    return out
F.select(lambda i,k,l:False,0); HF=heads(F,LIM); print('orders of F',{str(s):(min(k for (k,l),M in H.items() if M),max(l for (k,l),M in H.items() if M)) for s,(H,w) in HF.items()},flush=True)
for p in (0,1,2): print('adjoint with pole up to',p,A.select(lambda i,k,l:k<-p,0),flush=True)
w=A.select(lambda i,k,l:k<0,0); HA=heads(A,LIM); keep=[]; S=lambda M:(M.nrows(),M.ncols(),{(i,j):(int(M[i,j].p),int(M[i,j].q)) for i in range(M.nrows()) for j in range(M.ncols()) if M[i,j]!=0})
for sg,g,wf,KS in F.keep:
    ha,wa=HA.get(sg,({},0)); hf=HF[sg][0]; sh=-int(2*sg); P=fmpq_mat(wa,wf) # x^(k+k'+2 sg) = 1
    for (k,l),M in ha.items():
        if l: continue
        N=hf.get((sh-k,0),{}); byi={}
        for (i,b),v in N.items(): byi.setdefault(i,[]).append((b,v))
        for (i,a),u in M.items():
            for b,v in byi.get(i,[]): P[a,b]+=u*v
    R,rk=P.rref(); piv=[next(j for j in range(wf) if R[i,j]!=0) for i in range(rk)]; fr=[j for j in range(wf) if j not in set(piv)]; K=fmpq_mat(wf,len(fr))
    for a,j in enumerate(fr):
        K[j,a]=1
        for i,p in enumerate(piv): K[p,a]=-R[i,j]
    g2={m:[x*K for x in xs] for m,xs in g.items()}; keep.append(((int(sg.p),int(sg.q)),{m:[S(x) for x in xs] for m,xs in g2.items()},len(fr),KS)); print('class',sg,'F',wf,'adjoint without pole',wa,'annihilated',len(fr),flush=True)
pickle.dump(dict(ix=ix,F=dict(keep=keep),A=dict(keep=[((int(sg.p),int(sg.q)),{m:[S(x) for x in xs] for m,xs in g.items()},c,KS) for sg,g,c,KS in A.keep])),open('row/np_%s_%s.pkl'%(sub,sg_),'wb')); print('%.0f s'%(time.time()-t0))
