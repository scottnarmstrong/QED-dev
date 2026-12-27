"""Labels with the same value: classes under the changes of the loop momenta. Writes equal.pkl.

The labels are the masters of the system (AssemblyKeys.lean), the masters of the 19 pairs (Cut*/Data*.lean) and the rows."""
import re,os,glob,pickle,itertools,collections,sys
from fractions import Fraction as Q
from place import *
s=open(W+'Sectors.lean').read(); s=s[s.index('def prob : Prob'):]; s=s[s.index('⟨'):]
import ast
def bal(s):
    c=0
    for i,x in enumerate(s):
        c+=(x=='⟨')-(x=='⟩')
        if c==0 and x=='⟩': return s[:i+1]
pr=ast.literal_eval(bal(s).replace('⟨','(').replace('⟩',')').replace('\n',' '))
SEC=[(N,M,[(a,b,tuple(u),tuple(v)) for a,b,u,v in vs]) for N,M,vs in pr[3]]; print(len(SEC),{len(x[2]) for x in SEC})
def pack(k,n): return k*16**9+sum((x+6)<<4*i for i,x in enumerate(n))
def unpack(q): return q//16**9,tuple((q>>4*i&15)-6 for i in range(9))
def lines(q):
    k,n=unpack(q); N=SEC[k][0]
    if any(n[i]<0 for i in range(9)) or any(n[i]>0 for i in range(N,9)): return None
    return [(i,)+SEC[k][2][i][:3]+(n[i],) for i in range(9) if n[i]>0]
def det3(M): return M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])-M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])+M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0])
def inv3(M):
    d=det3(M); c=lambda i,j:(M[(j+1)%3][(i+1)%3]*M[(j+2)%3][(i+2)%3]-M[(j+1)%3][(i+2)%3]*M[(j+2)%3][(i+1)%3])
    return [[Q(c(i,j),d) for j in range(3)] for i in range(3)]
def perm(q,q2):
    """u_i = +- u'_j A, loop block invertible over Z"""
    a,b=lines(q),lines(q2)
    if sorted(x[1:3]+x[4:] for x in a)!=sorted(x[1:3]+x[4:] for x in b): return None
    bs=next((c for c in itertools.combinations(b,3) if det3([x[3][:3] for x in c])),None)
    if bs is None: return None
    I=inv3([x[3][:3] for x in bs])
    for im in itertools.permutations(a,3):
        if any(x[1:3]+x[4:]!=y[1:3]+y[4:] for x,y in zip(im,bs)): continue
        for sg in itertools.product((1,-1),repeat=3):
            r=[[g*x-(y[3][3] if j==3 else 0) for j,x in enumerate(z[3])] for g,z,y in zip(sg,im,bs)]
            A=[[sum(I[i][l]*r[l][j] for l in range(3)) for j in range(4)] for i in range(3)]
            if any(x.denominator!=1 for v in A for x in v): continue
            A=[[int(x) for x in v] for v in A]+[[0,0,0,1]]
            if abs(det3(A))!=1: continue
            ls=[];used=set()
            for x in a:
                for y in b:
                    if y[0] in used or x[1:3]+x[4:]!=y[1:3]+y[4:]: continue
                    u=tuple(sum(y[3][i]*A[i][j] for i in range(4)) for j in range(4))
                    if u==x[3] or tuple(-t for t in u)==x[3]: ls.append((x[0],y[0])); used.add(y[0]); break
                else: break
            if len(ls)==len(a): return ls,A,[[int(x) for x in v] for v in inv3(A)]
    return None
BASE=dict(a=0,b=3,c=6,d=9,g=12,h=15,i=18,j=21)
def sols():
    P={}
    for p in 'a0 a1 b0 b1 b2 c0 c1 d0 d1 d2 g0 g2 h0 h1 i0 i1 j0 j1 j2'.split():
        for f in glob.glob(W+'Cut'+p.upper()+'/Data*.lean'):
            t=open(f).read()
            if 'def masters' in t:
                t=t[t.index('def masters'):]; t=t[t.index(':='):]; P[p]=[tuple(map(int,x.split(','))) for x in re.findall(r'\(\[([-\d,\s]*)\],\s*mc\d+\)',t)]
        if p not in P: print('no masters',p)
    return P
# the rows of the families a and c: the pair and the powers of the nine lines (m1 for -1), in the order of the list of rows
ROWS=(
    'a1:001210100 a1:001220200 a1:010120120 a1:011120200 a1:011120300 a1:012110100 a1:020120120 a1:021120200 '
    'a1:021120300 a1:111020200 a1:111020300 a1:121020200 a1:121020300 a1:131020200 a1:010121120 a1:020121120 '
    'a1:101110210 a1:111110200 a1:121110200 a1:131110110 a1:211110110 a0:000120220 a0:10-1010110 a0:100020110 '
    'a0:100020220 a0:100020230 a0:102010100 a0:120010100 a0:200010220 a0:200020110 a0:200020220 a0:200020230 '
    'a0:300010220 a0:000121120 a0:100110220 a0:100110230 a0:101120200 a0:111020200 a0:111030200 a0:112010100 '
    'a0:200110220 a0:200110230 a0:201120200 a0:211010200 a0:211020200 a0:211030200 a0:311010200 a0:100111120 '
    'a0:100111130 a0:100111220 a0:100112120 a0:101110210 a0:101110310 a0:111010120 a0:111020210 a0:111110200 '
    'a0:111110300 a0:111120200 a0:111210200 a0:200111120 a0:200111130 a0:200111220 a0:200112120 a0:201110210 '
    'a0:201110310 a0:211020110 a0:211020210 a0:211110200 a0:211110300 a0:211120200 a0:211210200 a0:311010110 '
    'c1:010111120 c1:010112110 c1:020111120 c1:020112110 c1:111011200 c1:111012100 c1:111012200 c1:111102010 '
    'c1:121011200 c1:121012100 c1:121012200 c1:121102010 c1:130111020 c1:131011100 c1:131101010 c1:111111210 '
    'c1:121111210 c1:131111110 c0:210011020 c0:210011030 c0:310011020 c0:310011030 c0:011102110 c0:011102210 '
    'c0:011103110 c0:011111200 c0:011112100 c0:110011120 c0:110011210 c0:110111020 c0:111011200 c0:111012100 '
    'c0:111021100 c0:111102010 c0:210011120 c0:210011210 c0:210021110 c0:210111020 c0:211011200 c0:211012100 '
    'c0:211021100 c0:211102010 c0:111101210 c0:111102110 c0:111111200 c0:111112100 c0:111121100 c0:111211100 '
    'c0:211101210 c0:211102110 c0:211111200 c0:211112100 c0:211121100 c0:211211100 c0:311101110 c0:311101210 '
    'c0:311111100 c0:111111210 c0:111112110 c0:211111210 c0:211112110 c0:311111110 ').split()
LICENSE='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

'''
def masters(f): return f
t=open(W+'AssemblyKeys.lean').read(); KL=[int(x) for x in re.findall(r'some\s+(\d+)',t[t.index('def keyLab'):t.index('/-- A master from')])]
if __name__=='__main__':
    assert len(SEC)==31,len(SEC)
    P=sols(); need={}; 
    for r in ('a0','a1','c0','c1')+tuple(sorted(P)):
        k=BASE[r[0]]+int(r[1])
        for n in masters(P[r]): need.setdefault(pack(k,n),[]).append(r)
    rows=[tuple(x.split(':'))+('','') for x in ROWS]
    slope=[]
    for q in KL:
        k=q//16**9; i=1 if k in(1,7,26) else 0
        if unpack(q)[1][i]: slope.append(q+16**i)
    rl=[pack(BASE[f[0]]+int(f[1]),tuple(map(int,re.findall(r'-?\d',l.replace('m','-'))))) for f,l,_,_ in rows]
    rep=[]; res={}; o=collections.Counter()
    def add(q,why):
        if q in res: return
        if lines(q) is None: res[q]=('num',); print('numerator',unpack(q),why); return
        for r in rep:
            if (w:=perm(q,r)): res[q]=(r,w); return
        rep.append(q); res[q]=(q,None); o[why]+=1
    for q in KL: add(q,'key')
    for q in need: add(q,'solver')
    for q in rl: add(q,'row')
    for q in slope: add(q,'slope')
    print(len(P),'pairs',len(need),'different labels of masters',len(rows),'rows;',len(rep),'classes',dict(o),'perms',sum(1 for v in res.values() if v[0]!='num' and v[1]))
    pickle.dump((rep,res,need,rl,rows,slope),open(STORE/'equal.pkl','wb'))
    # new labels
    for q in rep:
        if q in res and q not in KL and q not in need: print('extra',unpack(q),'row' if q in rl else 'slope')
    sm={q for q in need if need[q][0] in('a0','a1','c0','c1')}; cl={res[q][0] for q in sm}|{res[q][0] for q in rl}
    for q,v in need.items():
        if res[q][0] not in cl and res[q][0]!='num': print('no row and no reference master:',unpack(q),v)
