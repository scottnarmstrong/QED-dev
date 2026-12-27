"""Exact multipliers of the relations listed in relations.json, checked over Q. Writes certs.pkl."""
import sys; sys.dont_write_bytecode=True
import reduction as red1, angular_coefficients as coefs, random, pickle, json
from reduction import *
from angular_coefficients import ratrec1, rr
from relation_search import MASTERS
from flint import nmod_poly,nmod_mat
import relation_search as mincert, sympy as sp
S,U=sp.symbols('s t')
chosen={g:[(o,tuple(n)) for o,n in l] for g,l in json.load(open('relations.json')).items()}
sets={'ladder':chosen['ladder'],'self':chosen['self'],
 'corner':[("R2'", (2, 1, 1)), ("R1'", (2, 1, 0)), ("R3'", (2, 1, 1)), ('R2', (1, 1, 1)), ('R2', (1, 1, 0)), ('R1', (1, 1, 0)), ('R2', (1, 0, 1)), ('R2', (1, 0, 0)), ('R2', (1, -1, 1)), ("R2'", (1, 1, 1)), ("R2'", (1, 1, 0)), ("R1'", (1, 1, 1)), ("R1'", (1, 0, 1)), ("R2'", (1, 0, 1)), ("R3'", (1, 0, 1)), ("R1'", (2, 0, 1)), ('R1', (1, 0, 1)), ("R2'", (0, 1, 1)), ('R2', (0, 1, 1)), ('R2', (0, 0, 1)), ('R3', (0, 1, 1)), ('R1', (0, 1, 1)), ("R2'", (0, 0, 1)), ('R1', (0, 0, 1)), ('R3', (0, 0, 1))],
 'cross':chosen['cross']}
cand={'s':S,'t':U,'s+4':S+4,'t+4':U+4,'s+t+4':S+U+4,'s-t':S-U,'s+t':S+U,'quad':(S-U)**2+8*(S+U)+16,'s-t+4':S-U+4,'s-t-4':S-U-4,'s-t+2':S-U+2,'s-t-2':S-U-2,'s+2':S+2,'t+2':U+2,'s+3':S+3,'t+3':U+3,'s+t+2':S+U+2}
def pol(e,a,b): # evaluate sympy poly mod p
    return sum(int(c.p)*pow(int(c.q),-1,p)*pow(a,i,p)*pow(b,j,p) for (i,j),c in sp.Poly(e,S,U).terms())%p
def solve_at(rels,tg,sv,tv):
    cols=[{k:v for k,v in ((m,ev(d,sv,tv)) for m,d in rel(o,*n).items()) if v} for o,n in rels]
    r=mincert.solve(cols,{m:ev(d,sv,tv) for m,d in tg.items()}); assert r is not None; return [r.get(i,0) for i in range(len(rels))]
full={}
for g,rels in sets.items():
    if rels is None: continue
    tg=target(g); random.seed(3); s0,t0,s1,t1=[random.randrange(p) for _ in range(4)]
    n=60; xs=list(range(5,5+n)); L=[solve_at(rels,tg,(s0+x*s1)%p,(t0+x*t1)%p) for x in xs]; info=[]
    for j in range(len(rels)):
        nu,de=ratrec1(xs,[l[j] for l in L]); den={}
        for nm,e in cand.items():
            P=sp.Poly(e.subs({S:s0+S*s1,U:t0+S*t1},simultaneous=True),S); f=nmod_poly([int(c)%p for c in reversed(P.all_coeffs())],p)
            while de.degree()>=f.degree() and f.degree()>0 and (de%f).degree()<0: de=de//f; den[nm]=den.get(nm,0)+1
        info.append((nu.degree(),den,de.degree()))
    D=max(i[0] for i in info); N=(D+1)*(D+2)//2; pts=[(random.randrange(p),random.randrange(p)) for _ in range(N+5)]
    V=[solve_at(rels,tg,*q) for q in pts]; qs=[]; bad=[i for i in info if i[2]>0]
    print(g,'relations',len(rels),'max num degree',D,'unknown denominators',bad[:3],flush=True)
    if bad: continue
    for j,(dg,den,_) in enumerate(info):
        if dg<0: qs.append(sp.Integer(0)); continue
        mons=[(a,b) for a in range(dg+1) for b in range(dg+1-a)]; m=len(mons)
        dv=lambda a,b:__import__('functools').reduce(lambda x,y:x*y%p,[pow(pol(cand[k],a,b),e,p) for k,e in den.items()],1)
        M=nmod_mat(m,m,[pow(a,i,p)*pow(b,k,p)%p for a,b in pts[:m] for i,k in mons],p)
        sol=M.solve(nmod_mat(m,1,[V[i][j]*dv(*pts[i])%p for i in range(m)],p)); co=[rr(int(sol[i,0])) for i in range(m)]
        qs.append(sum(sp.Rational(c.numerator,c.denominator)*S**a*U**b for c,(a,b) in zip(co,mons) if c)/sp.prod([cand[k]**e for k,e in den.items()]))
    # exact verification
    new={}
    def acc(n,e): new.setdefault(n,[]).append(e)
    P=lambda d:sum(sp.Rational(int(v.p),int(v.q))*S**e[0]*U**e[1] if hasattr(v,'p') else sp.Rational(v.numerator,v.denominator)*S**e[0]*U**e[1] for e,v in d.items())
    for n_,d in tg.items(): acc(n_,P(d))
    for (o,n_),q in zip(rels,qs):
        for m_,d in rel(o,*n_).items(): acc(m_,-q*P(d))
    res={k:sp.factor(sp.together(sum(v))) for k,v in new.items()}; res={k:v for k,v in res.items() if v!=0}
    ok=set(res)<=set(MASTERS); print('  EXACT over Q: residual only on masters:',ok,'  size of multipliers (characters)',sum(len(str(sp.factor(q))) for q in qs),flush=True)
    out=pickle.load(open('angcoef.pkl','rb')); lin={'s':S,'t':U,'s+4':S+4,'t+4':U+4,'s+t+4':S+U+4,'s-t':S-U,'s+t':S+U}
    same=all(sp.simplify(res.get(m_,0)-(sum(sp.Rational(v.numerator,v.denominator)*S**i*U**j for (i,j),v in out[g,m_][0].items())/sp.prod([lin[k]**v for k,v in out[g,m_][1].items()]) if (g,m_) in out else 0))==0 for m_ in MASTERS)
    print('  coefficients equal angcoef.pkl:',same,flush=True)
    full[g]=(rels,[sp.factor(q) for q in qs],res); pickle.dump(full,open('certs.pkl','wb'))
with open('CERTS.txt','w') as f:
    f.write('Angular certificates. N_g/(A^i B^j C^k) = sum_m c_m(s,t) m + sum_j q_j(s,t) R_{op_j}[A^-i_j B^-j_j C^-k_j]  exactly, A=s+X,B=t+Y,C=s+t+c+X+Y (operators: ang.py)\n')
    for g,(rels,qs,res) in full.items():
        f.write('\n==== %s ====\n'%g); [f.write('c%s = %s\n'%(m,e)) for m,e in res.items()]; [f.write('%-3s [A^%d B^%d C^%d] * %s\n'%(o,-n[0],-n[1],-n[2],q)) for (o,n),q in zip(rels,qs)]
