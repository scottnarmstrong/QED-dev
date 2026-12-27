"""Sum of the four graphs with their weights. Writes tot.pkl."""
import sys; sys.dont_write_bytecode=True
import pickle, re, sympy as sp
S,U_,T_,Us=sp.symbols('s t T U')
s,t=S,U_
out=pickle.load(open('angcoef.pkl','rb'))
lin={'s':s,'t':t,'s+4':s+4,'t+4':t+4,'s+t+4':s+t+4,'s-t':s-t,'s+t':s+t,'s-t+4':s-t+4,'s-t-4':s-t-4,'s+t+2':s+t+2}
co={}
for (g,m),(c,den) in out.items(): co[g,m]=sum(sp.Rational(v.numerator,v.denominator)*s**i*t**j for (i,j),v in c.items())/sp.prod([lin[k]**v for k,v in den.items()])
sw=lambda e:e.subs({s:t,t:s},simultaneous=True)
ms=sorted({m for _,m in co}); 
# full H (six graphs, both photon orders)/2 : cross + (corner+swap)  + (ladder+2 self)/... per ordering: rain(s,t)+rain(t,s)
# weights: K_Lean = [L+L'] +2[C+C'+F+F'] +2 X  with L(s outer) etc ; L' = photons exchanged
tot={}
def add(m,e): tot[m]=tot.get(m,0)+e
for m in ms:
    m2=(m[1],m[0],m[2])
    if ('cross',m) in co: add(m,2*co['cross',m])
    for g,w in (('corner',2),('ladder',1),('self',2)):
        if (g,m) in co: add(m,w*co[g,m]); add(m2,w*sw(co[g,m]))
tot={m:sp.factor(sp.together(e)) for m,e in tot.items()}
pickle.dump(tot,open('tot.pkl','wb'))
