"""Numerators of the four graphs as polynomials in the Feynman-parameter variables. Writes graphs2.pkl."""
import sys; sys.dont_write_bytecode=True
from projector import project2,TR
import pickle
from fractions import Fraction as F
from flint import fmpq_mpoly_ctx, Ordering, fmpq
from graphs import G
c5=fmpq_mpoly_ctx.get(('s','t','c','X','Y'),Ordering.lex); s,t,c,X,Y=c5.gens()
A=s+X;B=t+Y;C=s+t+c+X+Y; out={}
for g,(ch,sl) in G.items():
    o={}
    for dn,p in project2(ch,sl).items():
        q=p.compose(*[c5.constant(4),c5.constant(0),c5.constant(0),-s,-t,-A,-B,-C],ctx=c5)*(-1)**sum(dn)*fmpq(1,48)
        if q!=0: o[dn[2:]]={e:F(int(v.p),int(v.q)) for e,v in q.terms()}
    out[g]=o; print(g,{k:len(v) for k,v in o.items()},flush=True)
pickle.dump(out,open('graphs2.pkl','wb'))
import gauss_moments as gauss
for n,x in out.items(): print(n,{w:(len(N),e,N.total_degree()) for w,(N,e) in gauss.param(x).items()},flush=True)
