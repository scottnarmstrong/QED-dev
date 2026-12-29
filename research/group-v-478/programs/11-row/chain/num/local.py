"""local.py points | local.py SUB (threads): the singular solutions at the inner points, for the search of the row.
points: for both systems the real singular points of the matrix that are not 0, 1, with the residue there -> row/points.json. A point counts if its residue is not zero; the residue must have rank 1 (otherwise the program stops: this case is not written).
SUB: for each condition of row/points.json: the solution w = (z-s)^e (u + ...) at the point s (u the direction of the residue, e its trace), carried along the upper side of the real axis to the starting point of the row, after 0, 1, ..., `loops` turns around the end -> row/sing_SUB_NAME.pkl (cols[k] = after k turns).
Conditions: `inner`: s on the interval of the row, no turn. `turned`: s beside an end leg; the turns are around the end. The set file gives for each row `turned` = [[point, end, loops]...] or the word "auto": for each end 0 (and 1 for the row below) the singular points up to `reach`, on both sides."""
from cfg import *
import sys,pickle,json,time,subprocess,math; sys.path.insert(0,'src'); from blk import *; from flint import arb,arb_mat,arb_poly,acb,ctx,fmpz_poly; ctx.prec=330; t0=time.time(); Q=CF['numbers']['search']; C2=pickle.load(open('row/clo.pkl','rb')); HERE=os.path.dirname(os.path.abspath(__file__))
def system(sub): ix=C2[0 if sub==NB else 1]; return ix,sub_(ix)
def denominator(E):
    D=P1
    for a,b in E.values():
        if a!=0: D=D*b//D.gcd(b)
    return D
def factors(D): return [f for f,_ in fmpz_poly([int(c) for c in (D*D.denom()).coeffs()]).factor()[1] if f.degree()>0]
def roots(f): return [acb(r) for r,_ in f.complex_roots()]
def allroots(E): return [(f,r) for f in factors(denominator(E)) for r in roots(f)]
num=lambda r:float(r.real.mid()); real=lambda r:abs(float(r.imag.mid()))<1e-25
def refine(pol,ap):
    p=arb_poly([int(c) for c in pol]); s=arb(ap)
    for _ in range(9): s=(s-p(s)/p.derivative()(s)).mid()
    return s
def expand(sub,pol,ap,rho,K=None):
    """residue and series at the root of pol near ap; K None: only (rank defect, largest entry, trace)"""
    ix,E=system(sub); n=len(ix); pol=fmpq_poly([int(c) for c in pol]); s=refine([int(c) for c in pol.coeffs()],ap); rho=arb(rho); D=denominator(E); D1,r=divmod(D,pol); assert r==0; X=arb_poly([s,rho]); sh=lambda p:arb_poly(p)(X)
    if D1.gcd(pol).degree()>0: raise SystemExit('pole of higher order in the matrix at %s'%ap)
    p1=sh(pol); pt1=arb_poly([p1[k] for k in range(1,p1.degree()+1)]); q=sh(D1)*pt1*X; N=[]; ent={}
    for (i,j),(a,b) in E.items():
        if a!=0: ent[i,j]=sh(a*(D//b)*fmpq_poly([1]))
    dg=0 if K is None else max(c.degree() for c in ent.values()); N=[[arb(0)]*(n*n) for _ in range(dg+1)]
    for (i,j),c in ent.items():
        for k in range(min(c.degree(),dg)+1): N[k][i*n+j]=c[k]*rho
    N=[arb_mat(n,n,x).mid() for x in N]; q=[q[k].mid() for k in range(q.degree()+1)]; R=N[0]*(1/q[0]); m,i0,j0=max((abs(float(R[i,j])),i,j) for i in range(n) for j in range(n))
    if m<1e-40: return 0,m,0
    u=[R[i,j0] for i in range(n)]; v=[R[i0,j]/R[i0,j0] for j in range(n)]; er=max(abs(float(R[i,j]-u[i]*v[j])) for i in range(n) for j in range(n)); tr=sum((a*b for a,b in zip(u,v)),arb(0))
    if K is None: return er/m,m,float(tr)
    e=arb(round(2*float(tr)))/2; assert er/m<1e-60 and abs(float(tr-e))<1e-50,(er,float(tr)); mx=arb(max(abs(float(x)) for x in u)); w=[arb_mat(n,1,[x/mx for x in u]).mid()]; F=w[0]; U=arb_mat(n,1,u); Vm=arb_mat(1,n,v)
    for m in range(1,K):
        r=arb_mat(n,1)
        for k in range(1,min(m,max(len(N),len(q))-1)+1):
            if k<len(N): r+=N[k]*w[m-k]
            if k<len(q): r-=w[m-k]*(q[k]*(m-k+e))
        r=r*(1/q[0]); c=m+e
        if abs(float(c))<1e-9 or abs(float(c-tr))<1e-9: raise SystemExit('resonance at %s: a logarithm with this solution, not written'%ap)
        w.append(((r+U*((Vm*r)[0,0]/(c-tr)))*(1/c)).mid()); F=F+w[-1]
    last=max(abs(float(x)) for x in w[-1].entries()); assert last<1e-60,('series too short',last); return s+rho,[x.str(80,radius=False) for x in F.entries()],float(s)
def text(z): return '%.12g%+.12g'%(z.real,z.imag) if z.imag else '%.12g'%z.real
if sys.argv[1]=='points':
    out={}
    for sub in (NB,NA):
        A=allroots(system(sub)[1]); S=sorted(set(round(num(r),9) for f,r in A if real(r))|{0.,1.}); L=[]
        for f,r in sorted(A,key=lambda x:num(x[1])):
            s=num(r)
            if not real(r) or abs(s)<1e-12 or abs(s-1)<1e-12 or s>1+Q['reach'] or (sub==NB and s<-Q['reach']) or (sub==NA and s>Q['reach']): continue          # not on the interval of the row and not beside one of its ends
            d=min(abs(s-x) for x in S if abs(s-x)>1e-9); er,m,tr=expand(sub,f.coeffs(),s,'0.01'); print(sub,'point %.4f'%s,f,'residue %s'%('zero' if m<1e-40 else 'rank 1, trace %.3f'%tr if er<1e-60 else 'HIGHER RANK %.1e'%er),'next real point at %.4f'%d,flush=True)
            if m>1e-40:
                if er>1e-60: raise SystemExit('residue of higher rank: not written')
                L.append(dict(name='%.4f'%s,s=repr(s),polynomial=[int(c) for c in f.coeffs()],trace=tr,distance=min([abs(complex(s)-complex(num(x),float(x.imag.mid()))) for _,x in A if abs(complex(s)-complex(num(x),float(x.imag.mid())))>1e-9]+[abs(s),abs(1-s)])))
        out[sub]=dict(points=L,height=min([float(r.imag.mid()) for f,r in A if float(r.imag.mid())>1e-12]+[1e9]))
    json.dump(out,open('row/points.json','w'),indent=1); sys.exit()
sub,nt=sys.argv[1:3]; below=sub==NB; J=json.load(open('row/points.json'))[sub]; P={p['name']:p for p in J['points']}; end=1-float(Q['X']) if below else -1/float(Q['XI']); endt="%.12g"%end; W=Q['turned']['below' if below else 'above']
if W=='auto': W=[[n,e,Q['loops']] for n,p in P.items() for e in ((0,1) if below else (0,)) if abs(float(p['s'])-e)<=Q['reach'] and (float(p['s'])>0 or not below) and (below is False or abs(float(p['s'])-e)<=abs(float(p['s'])-(1-e)))]
jobs={n:(None,0) for n,p in P.items() if (0<float(p['s'])<1 if below else float(p['s'])<0)}
for n,e,l in W: jobs[n]=(e,l)
print(sub,'conditions',jobs,'smallest height of a point off the axis %.3f'%J['height'],flush=True); done=[]
for n,(e,l) in jobs.items():
    of='row/sing_%s_%s.pkl'%(sub,n); p=P[n]; s=float(p['s']); done.append([n,l])
    if os.path.exists(of): continue
    g=1 if end>s else -1; rho=.4*p['distance']*g; z,F,s=expand(sub,p['polynomial'],p['s'],'%.6g'%rho,330); pickle.dump(dict(z=z.str(85,radius=False),F=F,s=s),open('row/w_%s_%s.pkl'%(sub,n),'wb')); z=float(z); path=[]
    others=[x for x in [float(q['s']) for q in P.values()]+[0.,1.]]; H=min(.5*J['height'],1.)
    if e is not None:
        r=.45*min(abs(x-e) for x in others if abs(x-e)>1e-9); t=1 if s>e else -1; q0=complex(e+t*r,r); h=min(H,.7*abs(z-e)); path=[text(complex(z,h)),text(complex(e+t*r,h)),text(q0)+'!']     # to the end along the upper side, then the turns, against the clock
        q=[complex(e+x*r,y*r) for x,y in ((-1,1),(-1,-1),(1,-1),(1,1))]; q=q if t>0 else q[1:]+q[:1]; assert abs(q[-1]-q0)<1e-12
        for _ in range(l): path+=[text(x) for x in q[:-1]]+[text(q0)+'!']
        subprocess.run([sys.executable,HERE+'/loops.py',nt,sub,'row/w_%s_%s.pkl'%(sub,n),'row/turn_%s_%s.pkl'%(sub,n)]+path,check=True); st='row/turn_%s_%s.pkl'%(sub,n); z=q0.real
    else: st='row/w_%s_%s.pkl'%(sub,n)
    # to the starting point of the row, along the upper side; the height grows with the way
    way=abs(end-z); h=min(H,.35*way) if below else min(.8*abs(end),.5*J['height'] if J['height']<1e8 else 1e9,way*.4); subprocess.run([sys.executable,HERE+'/loops.py',nt,sub,st,of]+[text(complex(z,min(h,.17 if below else h))),text(complex(end if below else (z+end)/2,min(h,.17 if below else h))),endt+'!'],check=True); print('POINT',sub,n,'%.0f s'%(time.time()-t0),flush=True)
json.dump(done,open('row/sing_%s.json'%sub,'w'))
