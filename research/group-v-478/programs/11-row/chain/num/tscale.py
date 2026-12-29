"""tscale.py: chain 1: the functions without a value at t = 0 are stored as t H_i. sys_354_v1.json -> sys_354.json (entry scale: positions), changes_v1.json -> changes.json; exact test S' + S A_F = A_H S"""
from cfg import *
import sys,json; from math import lcm,gcd; from fractions import Fraction as Fr; sys.path[:0]=['src','row']; from locq import *
B=[l.split() for l in open('w/B1.ix')]; S=json.load(open('row/trial/sys_%s_v1.json'%NB)); N=S['N']; ix=S['ix']; sc=[a for a,i in enumerate(ix) if B[i][8]!='1']; ss=set(sc); T=fmpq_poly([0,1]); pol=lambda l:fmpq_poly([int(x) for x in l]); e=[pol(q['e'][0]) for q in S['cols']]; rows=[{} for _ in range(N)]
for j,q in enumerate(S['cols']):
    for i,p in q['ent']:
        a,b=pol(p[0]),e[i]
        if i in ss: a=a*T
        if j in ss: b=b*T
        rows[i][j]=red(a,b)
for i in sc: rows[i][i]=add(rows[i].get(i,(P0,P1)),(P1,T))
cols=[dict(e=None,ent=[]) for _ in range(N)]; bits=0; cnt=0
for i in range(N):
    D=P1; rw={j:r for j,r in rows[i].items() if r[0]!=0}
    for r in rw.values(): D=D*r[1]//D.gcd(r[1])
    ps={j:r[0]*(D//r[1]) for j,r in rw.items()}; m=1
    for p in [D]+list(ps.values()): m=lcm(m,int(p.denom()))
    I=lambda p:[int((p[k]*m).p) for k in range(p.degree()+1)]; g=0
    for p in [D]+list(ps.values()):
        for x in I(p): g=gcd(g,x)
    cols[i]['e']=[[str(x//g) for x in I(D)]]
    for j,p in ps.items(): cols[j]['ent'].append([i,[[str(x//g) for x in I(p)]]]); cnt+=1; bits=max(bits,max(abs(x//g).bit_length() for x in I(p)))
for q in cols: q['ent'].sort()
json.dump(dict(N=N,K=1,o=[0]*N,cols=cols,ix=ix,hist=S['hist'],scale=sc),open('row/trial/sys_%s.json'%NB,'w')); print('scaled',len(sc),'entries',cnt,'bits',bits,'degree e',max(len(q['e'][0]) for q in cols)-1,'coefficients',sum(len(p[0]) for q in cols for _,p in q['ent']))
ch=json.load(open('row/trial/changes_v1.json'))
for a in sc: ch[NB]['S'][a]={j:['0']+l for j,l in ch[NB]['S'][a].items()}
json.dump(ch,open('row/trial/changes.json','w'))
# exact test from the two files
SF=json.load(open('row/trial/sys_F.json')); eF=[pol(q['e'][0]) for q in SF['cols']]; rF=[{} for _ in range(SF['N'])]
for j,q in enumerate(SF['cols']):
    for i,p in q['ent']: rF[i][j]=pol(p[0])
for nm in (NB,NA):
    H=json.load(open('row/trial/sys_%s.json'%nm)); n=H['N']; M=[{int(j):fmpq_poly([fmpq(Fr(x).numerator,Fr(x).denominator) for x in l]) for j,l in r.items()} for r in ch[nm]['S']]; eH=[pol(q['e'][0]) for q in H['cols']]; L_=[{} for _ in range(n)]; bad=0
    for j,q in enumerate(H['cols']):
        for i,p in q['ent']:
            for k,s in M[j].items(): L_[i][k]=add(L_[i].get(k,(P0,P1)),red(pol(p[0])*s,eH[i]))
    for i in range(n):
        R={k:red(q.derivative(),P1) for k,q in M[i].items() if q.derivative()!=0}
        for j,q in M[i].items():
            for k,p in rF[j].items(): R[k]=add(R.get(k,(P0,P1)),red(q*p,eF[j]))
        for k in set(R)|set(L_[i]):
            x=L_[i].get(k,(P0,P1)); bad+=add(R.get(k,(P0,P1)),(-x[0],x[1]))[0]!=0
    print(nm,"entries of S' + S A_F - A_H S that are not 0:",bad)
