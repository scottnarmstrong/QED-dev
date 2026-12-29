"""ode.py: linear systems z F' = A(z) F over Q with ball arithmetic. Entries: (numerator list, denominator list) over Q (fmpq_poly).
regular0: solutions regular at 0; carry: analytic continuation along a path of complex points by Taylor series; local(point): basis of the allowed solutions at 1 or infinity, evaluated near it.
Counting: rank of the conditions on the constants, pivots printed."""
import flint,math,numpy as np
from flint import fmpq,fmpq_poly,fmpq_mat,acb,acb_mat,arb
flint.ctx.prec=280
def mid(a): return acb_mat(a.nrows(),a.ncols(),[acb(x.real.mid(),x.imag.mid()) for x in a.entries()])
class System:
    def __init__(s,ent,n):
        """ent: {(i,j):(fmpq_poly num, fmpq_poly den)}"""
        s.n=n; s.ent=ent; d=fmpq_poly([1])
        for a,b in ent.values(): d=d*b/d.gcd(b)
        s.den=d/d.coeffs()[-1] if d.degree()>0 else fmpq_poly([1]); s.num={k:a*(s.den/b) for k,(a,b) in ent.items()}
        s.roots=[r for r,m in s.den.complex_roots()] if s.den.degree()>0 else []
    def shifted(s,c,inf=False):
        """polynomial matrices: z = c + x (c rational) or z = 1/x: x Q(x) F' = N(x) F ; returns Q list, N list of fmpq_mat"""
        if inf:
            m=max([s.den.degree()]+[a.degree() for a in s.num.values()]); rev=lambda p:[p[m-k] for k in range(m+1)]; Q=rev(s.den); N={k:[-x for x in rev(a)] for k,a in s.num.items()}
        elif c==0: Q=[s.den[k] for k in range(s.den.degree()+1)]; N={k:[a[i] for i in range(a.degree()+1)] for k,a in s.num.items()}
        else:
            X=fmpq_poly([c,1]); q=s.den(X)*X; Q=[q[k] for k in range(q.degree()+1)]; N={}
            for k,a in s.num.items(): p=a(X)*fmpq_poly([0,1]); N[k]=[p[i] for i in range(p.degree()+1)]
        while True:   # remove common powers of x
            if Q[0]!=0 or any(v and v[0]!=0 for v in N.values()): break
            Q=Q[1:]; N={k:v[1:] for k,v in N.items()}
        return Q,N
    def carry(s,U,a,b,rho=0.45):
        """U: acb_mat of values at a; straight line from a to b with steps at most rho times the distance to the singular points"""
        z=acb(a); b=acb(b); P=flint.ctx.prec; sing=[acb(0)]+s.roots; steps=0
        while True:
            left=b-z; L=float(abs(left).mid());
            if L==0: return U
            R=min(float(abs(z-r).mid()) for r in sing); h=left if L<=rho*R else left*acb(rho*R/L); h=acb(h.real.mid(),h.imag.mid()); U=s.taylor(U,z,h,float(abs(h).mid())/R); z=z+h; steps+=1
            if L<=rho*R: return U
    def taylor(s,U,z,h,rat):
        """z F' = N/den F at z+x: (z+x) den(z+x) F' = N(z+x) F, x=h t"""
        n=s.n; m=U.ncols(); X=flint.acb_poly([z,h]); q=flint.acb_poly(s.den)(X)*X; Q=[q[k] for k in range(q.degree()+1)]; dg=max([a.degree() for a in s.num.values()] or [0]); M=[acb_mat(n,n) for _ in range(dg+1)]
        for (i,j),a in s.num.items():
            p=flint.acb_poly(a)(X)*h
            for k in range(p.degree()+1): M[k][i,j]=p[k]
        K=int(flint.ctx.prec*math.log(2)/-math.log(rat))+12; f=[U]; S=U; iq=1/Q[0]
        for k in range(K):  # coefficient of t^k: sum_j Q_j (k+1-j) f_{k+1-j} = sum_j M_j f_{k-j}
            r=acb_mat(n,m)
            for j in range(min(k,dg)+1): r=r+M[j]*f[k-j]
            for j in range(1,min(k,len(Q)-1)+1): r=r-f[k+1-j]*(Q[j]*(k+1-j))
            f.append(mid(r*(iq/(k+1)))); S=S+f[-1]
        return mid(S)
def formal(sysm,point,verbose=False):
    """all formal solutions at 0, 1 or 'inf' over Q; x F' = B(x) F after lattice saturation. returns object with terms"""
    raise NotImplementedError
import subprocess,os,tempfile
class Fast:
    """transport with trans.cpp (33 digits); row-wise denominators"""
    def __init__(s,ent,n,name):
        import mpmath as mp
        s.n=n; s.fn='w/tr_'+name; rows={}; 
        for (i,j),(a,b) in ent.items():
            if a!=0: rows.setdefault(i,[]).append((j,a,b))
        st=lambda x:mp.nstr(mp.mpf(int(x.p))/int(x.q),38)
        o=[]; sing=[(0.,0.)]; seen=set()
        with mp.workdps(45):
            for i in range(n):
                D=fmpq_poly([1])
                for j,a,b in rows.get(i,[]): D=D*b/D.gcd(b)
                D=D/D[D.degree()]; o.append('%d %s %d'%(D.degree(),' '.join(st(D[k]) for k in range(D.degree()+1)),len(rows.get(i,[]))))
                for j,a,b in rows.get(i,[]): p=a*(D//b); o.append('%d %d %s'%(j,p.degree(),' '.join(st(p[k]) for k in range(p.degree()+1))))
                key=tuple((int(D[k].p),int(D[k].q)) for k in range(D.degree()+1))
                if key not in seen and D.degree()>0:
                    seen.add(key)
                    for r,m in D.complex_roots():
                        c=(float(r.real.mid()),float(r.imag.mid()))
                        if all(abs(c[0]-x[0])+abs(c[1]-x[1])>1e-9 for x in sing): sing.append(c)
        s.sing=sing; s.roots=[acb(*c) for c in sing[1:]]; open(s.fn+'.sys','w').write('%d %d %s\n'%(n,len(sing),' '.join('%.17g %.17g'%c for c in sing))+'\n'.join(o)+'\n')
    def carry(s,U,pts,threads=int(os.environ.get("TR","6"))):
        """U: acb_mat at pts[0]; values at the last point"""
        S=lambda x:x.mid().str(38,radius=False) if x!=0 else '0'
        open(s.fn+'.st','w').write('%d %d\n%s\n'%(U.ncols(),len(pts),' '.join(S(p.real)+' '+S(p.imag) for p in pts))+'\n'.join(S(x.real)+' '+S(x.imag) for x in U.entries())+'\n')
        r=subprocess.run(['./trans',s.fn+'.sys',s.fn+'.st',s.fn+'.out',str(threads)],capture_output=True,text=True); assert r.returncode==0,r.stderr; s.info=r.stdout.strip(); W=[l.split() for l in open(s.fn+'.out')]; m=s.n*U.ncols(); W=W[-m:]
        return acb_mat(s.n,U.ncols(),[acb(arb(a),arb(b)) for a,b in W])
