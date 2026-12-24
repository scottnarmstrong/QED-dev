"""2b soft letters as polynomials in d (rational coefficients), from integer d; one spare point"""
import subprocess,sys,json
from fractions import Fraction as Q
P=(1<<61)-1
if len(sys.argv)>1:
    from j2_letters import *; print(json.dumps({n:[[m[0],list(k),v.v] for m,p in o.items() for k,v in p.items()] for n,o in (('C',C_b),('DC',DC_b))})); sys.exit()
ds=[5,7,8,9,10,11,12,13]; R=[json.loads(subprocess.run(['python3','j2_poly.py',str(d)],capture_output=True,text=True,cwd='.').stdout.splitlines()[-1]) for d in ds]
def rat(z):
    for b in range(1,5000):
        a=(z*b+P//2)%P-P//2
        if abs(a)<10**10: return Q(a,b)
out={}
for n in ('C','DC'):
    keys={(m,tuple(k)) for r in R for m,k,_ in r[n]}; out[n]=[]
    for m,k in sorted(keys):
        y=[next((v for a,b,v in r[n] if (a,tuple(b))==(m,k)),0) for r in R]
        import sympy as sp; x=sp.Symbol('x'); pl=sp.Poly(sp.interpolate([(d,sp.Rational(rat(v).numerator,rat(v).denominator)) for d,v in zip(ds,y)],x),x); assert pl.degree()<=5,(n,m,k,pl)
        co=pl.all_coeffs()[::-1]; out[n].append([m,list(k),[[int(c.p),int(c.q)] for c in co]])
json.dump(out,open('j2_poly.json','w')); print('max degree in d',{n:max(len(c[2])-1 for c in o) for n,o in out.items()})
