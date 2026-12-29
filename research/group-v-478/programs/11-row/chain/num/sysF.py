"""sysF.py: the system of the 358 functions F (numbers 0..357 of FUNCTIONS.txt) in t = 1 - z in the format of sys_354.json -> row/trial/sys_F.json; the changes of functions H = S(t) F for both chains -> row/trial/changes.json; test: S' + S A_F = A_H S exactly"""
from cfg import *
import sys,pickle,json,time; from math import lcm,gcd; from fractions import Fraction as Fr; sys.path[:0]=['src','row']; from blk import *; t0=time.time(); c=pickle.load(open('row/clo.pkl','rb')); U=sorted(set(c[0])|set(c[1])); new={i:a for a,i in enumerate(U)}; n=len(U); E=sub_(U); Y=fmpq_poly([1,-1]); Tm=Y; A={}
for (i,j),(a,b) in E.items():
    if a!=0: A[i,j]=red(-a(Y),b(Y)*Y)              # dF/dt = -A(z)/z F
cols=[dict(e=None,ent=[]) for _ in range(n)]; rows=[{} for _ in range(n)]
for (i,j),r in A.items(): rows[i][j]=r
bits=0
for i in range(n):
    D=P1
    for r in rows[i].values(): D=D*r[1]//D.gcd(r[1])
    ps={j:r[0]*(D//r[1]) for j,r in rows[i].items()}; m=1
    for p in [D]+list(ps.values()): m=lcm(m,int(p.denom()))
    I=lambda p:[int((p[k]*m).p) for k in range(p.degree()+1)]; g=0
    for p in [D]+list(ps.values()):
        for x in I(p): g=gcd(g,x)
    cols[i]['e']=[[str(x//g) for x in I(D)]]
    for j,p in ps.items(): cols[j]['ent'].append([i,[[str(x//g) for x in I(p)]]]); bits=max(bits,max(abs(x//g).bit_length() for x in I(p)))
for q in cols: q['ent'].sort()
json.dump(dict(N=n,K=1,o=[0]*n,cols=cols,ix=U),open('row/trial/sys_F.json','w')); print('entries',len(A),'bits',bits,'degree e',max(len(q['e'][0]) for q in cols)-1,'%.0f s'%(time.time()-t0),flush=True)
ch={}
for nm in (NB,NA):
    S=json.load(open('row/trial/sys_%s.json'%nm)); ix=S['ix']; N=S['N']; M=[{i:P1} for i in range(N)]
    for p,al in S['hist']:
        for i,a in al.items():
            a=fmpq_poly([fmpq(Fr(x).numerator,Fr(x).denominator) for x in a])
            for j,q in M[p].items(): M[int(i)][j]=M[int(i)].get(j,P0)-a*q
    M=[{j:q for j,q in r.items() if q!=0} for r in M]; ch[nm]=dict(functions=[new[i] for i in ix],S=[{str(new[ix[j]]):[str(x) for x in q.coeffs()] for j,q in r.items()} for r in M])
    # exact test
    EH=[fmpq_poly([int(x) for x in q['e'][0]]) for q in S['cols']]; L_=[{} for _ in range(N)]
    for j,q in enumerate(S['cols']):
        for i,p in q['ent']:
            p=fmpq_poly([int(x) for x in p[0]])
            for k,s_ in M[j].items(): L_[i][k]=add(L_[i].get(k,(P0,P1)),red(p*s_,EH[i]))
    bad=0
    for i in range(N):
        R_={k:red(q.derivative(),P1) for k,q in M[i].items() if q.derivative()!=0}
        for j,q in M[i].items():
            for k,r in rows[new[ix[j]]].items(): k=ix.index(U[k]); R_[k]=add(R_.get(k,(P0,P1)),red(q*r[0],r[1]))
        for k in set(R_)|set(L_[i]):
            x=add(R_.get(k,(P0,P1)),(-L_[i].get(k,(P0,P1))[0],L_[i].get(k,(P0,P1))[1])); bad+=x[0]!=0
    print(nm,'rows of S with more than one entry',sum(len(r)>1 for r in M),'largest degree',max(q.degree() for r in M for q in r.values()),'entries of S\' + S A_F - A_H S that are not 0:',bad,'%.0f s'%(time.time()-t0),flush=True)
json.dump(ch,open('row/trial/changes.json','w'))
