"""rows.py: the final rows: row i = den_i * function i, then the slope 2 z d/dz of the functions of FUNCTIONS.txt -> ROWS.txt, w/n8.poly, w/n8.mu, w/up8.items, w/fnmoves.pkl. From mkrows.py.
Change: the labels of a function with numerator v.w are computed here from the lines of the host (den = 2 for v.w, 4 for (v.w)^2), not read from a Lean file; so the step can run before the Lean files of the set are there. Sizes are counted."""
from pconf import *; import pickle; from rawrows import *; from rawrows import _rat; from fractions import Fraction as Fr
F1,F2=data('FUNCTIONS.txt'),data('FUNCTIONS-REST.txt'); FN=F1+F2; NF_,NS=len(FN),len(F1); assert [int(a[0]) for a in FN]==list(range(NF_))
def norm(o): return {k:q for k,q in ((k,{x:c for x,c in q.items() if c}) for k,q in o.items()) if q}
def times(S,v,w):
    "S times 2 v.w ; coefficients {(power of e, power of z): number}"
    o={}
    for (h,nu),q0 in S.items():
        D,c=F[h]; I=INV.setdefault(h,inv(D))
        for (i,j),s in ix.items():
            if j==L or i>j: continue
            x=2*(v[i]*w[j]+v[j]*w[i])//(2 if i==j else 1)     # 2 v.w = sum x (k_i.k_j)
            if not x: continue
            for l in range(N):     # k_i.k_j = sum_l I[s][l] (D_l - m_l - pp_l p^2), p^2 = -z
                y=I[s][l]*x
                if not y: continue
                q=o.setdefault((h,nu[:l]+(nu[l]-1,)+nu[l+1:]),{}); r=o.setdefault((h,nu),{})
                for (a,b),u in q0.items(): q[a,b]=q.get((a,b),0)+u*y; r[a,b]=r.get((a,b),0)-u*y*c[l][0]; r[a,b+1]=r.get((a,b+1),0)+u*y*c[l][1]
    return norm(o)
def side(a):
    h=int(a[3]); nu=tuple(map(int,a[4].split()))+(0,0,0)
    if a[5]=='-': return {(h,nu):{(0,0):Fr(1)}}
    q=[list(map(int,x.split())) for x in a[5].split(';')]; assert len(q)%2==0; S={(h,nu):{(0,0):Fr(1)}}
    for n in range(0,len(q),2): S=times(S,q[n],q[n+1])
    return norm(S)
def slope(S):
    o={}
    def add(n,x,c): q=o.setdefault(n,{}); q[x]=q.get(x,0)+c
    for (h,nu),q in S.items():
        for (a,b),c in q.items():
            add((h,nu),(a,b),(2*b+4*L-2*sum(nu))*c); add((h,nu),(a+1,b),L*c)
            for v in range(n0):
                if F[h][1][v][0]==1: add((h,nu[:v]+(nu[v]+1,)+nu[v+1:]),(a,b),2*nu[v]*c)
    return norm(o)
mov=set()
def rep(S):
    o={}
    for (h,nu),q in S.items():
        im=canon(h,nu)
        if im!={(h,nu):{0:Fr(1)}}: mov.add((h,nu))
        for y,p in im.items():
            for k,d in p.items():
                for (a,b),c in q.items(): w=o.setdefault(y,{}); w[a,b+k]=w.get((a,b+k),0)+c*d
    return norm(o)
raws=[side(a) for a in FN]; raws+=[slope(raws[i]) for i in range(NS)]; rows=[rep(r) for r in raws]; assert all(Fr(c).denominator==1 for r in rows for q in r.values() for c in q.values()),'not whole numbers: another den is needed'
num={}
for l in open('w/n7.lab'): a=l.split(); num[int(a[2].split(':')[0]),tuple(map(int,a[-14:]))]=int(a[0])
miss={k for r in rows for k in r if k not in num}; print('functions',NF_,'slopes',NS,'labels',len({k for r in rows for k in r}),'without number',len(miss),'moved',len(mov)); assert not miss,'the list of relations is incomplete'
tx=lambda k:'%d %s'%(k[0],' '.join(map(str,k[1]))); o=out('ROWS.txt'); o.write('# final rows of %s; mass 1, p^2 = -z, e = d-4; host 14 powers | e-power:z-power:integer\n'%C['name'])
for n,r in enumerate(rows): o.write('ROW %d %s %d\n'%(n,'FUNCTION' if n<NF_ else 'SLOPE',n if n<NF_ else n-NF_)+''.join('  %s | %s\n'%(tx(k),' '.join('%d:%d:%d'%(a,b,c) for (a,b),c in sorted(q.items()))) for k,q in sorted(r.items())))
o.close(); f=open('w/n7.poly'); nl,ne,nr=map(int,f.readline().split()); g=out('w/n8.poly'); g.write('%d %d %d\n'%(nl,ne,len(rows)))
for _ in range(ne): g.write(f.readline())
mu=[]
for r in rows:
    m=min(sum(k[1])-b for k,q in r.items() for a,b in q); mu.append(m); g.write('%d '%len(r)+' '.join('%d %d %s'%(num[k],len(q),' '.join('%d %d %d 1'%(a,sum(k[1])-b-m,c*2**a) for (a,b),c in sorted(q.items()))) for k,q in sorted(r.items(),key=lambda t:num[t[0]]))+'\n')
g.close(); out('w/n8.mu').write('\n'.join(map(str,mu))); out('w/up8.items').write(''.join('R %d\n'%i for i in range(len(rows)))); pickle.dump((raws,rows,sorted(mov)),out('w/fnmoves.pkl','wb'))
