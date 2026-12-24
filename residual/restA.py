"""A-face of f2b: rest functionals integrated = fixed combinations of F2_1 and F2_1m (mass insertion), at every regulator."""
from inner import *
q_=fb['A'].N
def restcols(ev,dv):
    g={}
    for e,c in q_.items():
        k=(e[2],e[4]); t=mp.mpf(int(c.numerator))/int(c.denominator)*dv**e[0]
        g[k]=g.get(k,0)+t*ev(e[1]+b.nu[0]-1,[e[3]+b.nu[2]-1],0,b.mm,False)/b.g
    return g
def solve(evs,dv,tag):
    rows=[]
    for ev in evs: rows.append((restcols(ev,dv),onel('',P1,ev,dv),-onel('',P1m,ev,dv)))
    keys=sorted(rows[0][0]); out={}
    for k in keys:
        A=mp.matrix([[r[1],r[2]] for r in rows[:2]]); s=mp.lu_solve(A,mp.matrix([r[0][k] for r in rows[:2]])); out[k]=(s[0],s[1])
        chk=max(abs(r[0][k]-s[0]*r[1]-s[1]*r[2]) for r in rows[2:]); assert chk<1e-15,(k,chk)
    print(tag,{k:(mp.nstr(v[0],10),mp.nstr(v[1],10)) for k,v in out.items()}); return out
regs=[(mp.mpf('.09'),mp.mpf(49)),(mp.mpf('1e-4'),mp.mpf(10)**6),(mp.mpf('.5'),mp.mpf(30)),(mp.mpf('.01'),mp.mpf(1000))]
o=solve([EV_md(r) for r in regs],4,'model, d=4: coefficient of (F2_1, F2_1m) per monomial (a1^i a3^j):')
# block constants: CF = sum_k I_block(k) * o[k]
for r in regs[:2]+[(mp.mpf('1e-10'),mp.mpf(10)**10)]:
    ev=EV_md(r); cF=sum(v[0]*ev(k[0]+b.nu[1]-1,[k[1]+b.nu[3]-1],0,b.mm,False) for k,v in o.items()); cM=sum(v[1]*ev(k[0]+b.nu[1]-1,[k[1]+b.nu[3]-1],0,b.mm,False) for k,v in o.items())
    q=oneloop(ev,4); print('reg',[mp.nstr(x,4) for x in r],'A = cF F2_1 + cM F2_1m: cF',mp.nstr(cF,12),'cM',mp.nstr(cM,12),'| m1+cM',mp.nstr(q['m1']+cM,12),'| 3lnL2',mp.nstr(3*mp.log(r[1]),8),'F1',mp.nstr(q['F1'],10))
