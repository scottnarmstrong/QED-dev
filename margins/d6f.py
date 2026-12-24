"""subtracted merged integrand with the exact n=6 numerator (dimension only in E[N] and target coefficients)."""
import json,sys; import forest; from uv import *; from compl_util import isz
x,s=sys.argv[1:3]; n=6; F=setE(x); S=json.load(open(f'S_{x}_{n}.json')); d=6
F=dict(F); F['T']=[(l,[ev(c,n)]) for l,c in F['T'] if not isz(F,l)]; F['S']=[(l,[v]) for l,v in S]
forest.setE=lambda y:F
f=Fam(x,6); e=els(f); fo=[tuple(e[c] for c in t) if t!='1' else () for t in s.split()]
study(f,None,fo,'n=6 '+s)
