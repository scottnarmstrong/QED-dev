"""Writes QED/FourLoop/SetOneD/Num/RedIndepData.lean: the rows of the derivatives of the first
component of the limit system, modulo 251, and the inverse of the matrix of their values at s = 1.
The system is read from Num/RedSystem.lean."""
import re
from math import lcm
from paths import SRC,OUT

src=open(SRC+'Num/RedSystem.lean').read()
defs={}
for m in re.finditer(r'def (\w+)[^:]*:[^=]*:=(.*?)(?=\n\n|\ndef |\n/--|\nend)',src,re.S): defs[m.group(1)]=m.group(2)
def val(name):
    return eval(re.sub(r'[A-Za-z_]\w*',lambda m:'val("%s")'%m.group(0) if m.group(0) in defs else m.group(0),defs[name].replace('++','+').replace('\n',' ')))
aNum=val('aNum');aCon=val('aCon');aExp=val('aExp')
n=29
from math import lcm
K=1
for c in aCon:K=lcm(K,c)
mx=[max(e[i] for e in aExp) for i in range(5)]
def mul(a,b,N,p):
    r=[0]*N
    for i,x in enumerate(a[:N]):
        if x:
            for j,y in enumerate(b[:N-i]): r[i+j]=(r[i+j]+x*y)%p
    return r
def shift(l,N,p):
    r=[0]*N
    for c in reversed(l):
        r=[(r[i]+(r[i-1] if i else 0))%p for i in range(N)]; r[0]=(r[0]+c)%p
    return r
F=[0,1,2,4,16]
def cof(k,e,N,p):
    r=[k%p]+[0]*(N-1)
    for f,m in zip(F,e):
        for _ in range(m): r=mul(r,[f+1,1],N,p)
    return r
p=251; N=29
def trim(l):
    l=list(l)
    while l and l[-1]==0: l.pop()
    return l
E=cof(K,mx,N+1,p); LE=len(trim(E))
A=[[None]*n for _ in range(n)]
for i in range(n):
    g=cof(K//aCon[i],[a-b for a,b in zip(mx,aExp[i])],N+6,p)
    for j,q in enumerate(aNum[i]):
        if q: A[i][j]=trim(mul(shift(q,N+6,p),g,N+6,p))
mt=max(len(x) for r in A for x in r if x)
pk=lambda l:sum(x<<(8*i) for i,x in enumerate(l))
c=[[0]*N for _ in range(n)]; c[0][0]=1; St=[]; M=[]
dE=[(i+1)*E[i+1]%p for i in range(N)]
for k in range(n):
    St.append([pk(q) for q in c]); M.append([c[j][0] for j in range(n)]); N1=N-k-1
    if N1<=0: break
    new=[]
    for j in range(n):
        d=[(i+1)*c[j][i+1]%p for i in range(N1)]
        r=mul(E,d,N1,p); u=mul(dE,c[j],N1,p); r=[(x-k*y)%p for x,y in zip(r,u)]
        for i in range(n):
            if A[i][j]: r=[(x+y)%p for x,y in zip(r,mul(c[i],A[i][j],N1,p))]
        new.append(r)
    c=new
# inverse
def inv(M):
    m=[r[:]+[int(i==j) for j in range(n)] for i,r in enumerate(M)]
    for i in range(n):
        q=next(r for r in range(i,n) if m[r][i]%p); m[i],m[q]=m[q],m[i]; iv=pow(m[i][i],-1,p); m[i]=[x*iv%p for x in m[i]]
        for r in range(n):
            if r!=i and m[r][i]: f=m[r][i]; m[r]=[(x-f*y)%p for x,y in zip(m[r],m[i])]
    return [r[n:] for r in m]
X=inv(M); assert all(sum(M[i][l]*X[l][j] for l in range(n))%p==int(i==j) for i in range(n) for j in range(n))
hx=lambda x: hex(x) if x>9 else str(x)
def lst(l,ind):
    o=[];cur=' '*ind+'['
    for t,x in enumerate(l):
        w=hx(x)+(', ' if t+1<len(l) else ']')
        if len((cur+w).rstrip())>99: o.append(cur.rstrip()); cur=' '*ind+' '
        cur+=w
    o.append(cur); return '\n'.join(o)
def mat(m): return '[\n'+',\n'.join(lst(r,4) for r in m)+']'
T=[[pk(A[i][j]) if A[i][j] else 0 for i in range(n)] for j in range(n)]
f='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Data.Nat.Notation

/-!
# The rows of the derivatives of the first component: data modulo 251

The numbers are polynomials in `x = s - 1` with one coefficient modulo 251 in each byte, the lowest
coefficient first. `tab` is the matrix of the limit system times the common denominator `eNum`,
`rows` are the rows of the derivatives times powers of `eNum`, and `inv` is the inverse of the
matrix of their values at `s = 1`. The numbers are written by a script; `RedIndepTests` checks them.
-/

@[expose] public section
namespace QED.FourLoop.QuenchedLoop.Num.Red.Indep
noncomputable section

/-- The common denominator. -/
def eNum : ℕ := %s

/-- The matrix times the common denominator, one list for each column. -/
def tab : List (List ℕ) := %s

'''%(hx(pk(trim(E))),mat(T))
for k in range(n):
    f+='/-- The row of the derivative of order %d. -/\ndef row%d : List ℕ :=\n%s\n\n'%(k,k,lst(St[k],2))
f+='/-- The rows of the derivatives. -/\ndef rows : List (List ℕ) :=\n'
import textwrap
f+='\n'.join(textwrap.wrap('['+', '.join('row%d'%k for k in range(n))+']',96,initial_indent='  ',subsequent_indent='    '))
f+='''

/-- The columns of the inverse matrix of the values at `s = 1`. -/
def inv : List (List ℕ) := %s

end
end QED.FourLoop.QuenchedLoop.Num.Red.Indep
end
'''%mat([[X[i][j] for i in range(n)] for j in range(n)])
open(OUT+'Num/RedIndepData.lean','w').write(f)
