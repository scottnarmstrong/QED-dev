#!/usr/bin/env python3
"""Reads the 17 host words from AtlasData.lean (read only) and writes one family file per host.
Lines 0..6: electron, momentum p + sum of the photons that cross the slot, mass 1.  Lines 7..10: photon j, mass 0.
Checks the convention for `crosses` against all 74 routes of the file."""
import re,sys,os
SRC=((os.getenv('QED_WORK') or os.getcwd()) + '/QED-four-loop-study/IV-to-V/Atlas/AtlasData.lean')
OUT=os.path.join(os.path.dirname(os.path.abspath(__file__)),'fam')
t=open(SRC).read()
blk=t[t.index('def host'):t.index('/-- A permutation')]
hosts=[[int(c) for c in m.split(',')] for m in re.findall(r'\[((?:\d,){7}\d)\]',blk)]
assert len(hosts)==17
def crosses(w,i,j):
    a=w.index(j); b=len(w)-1-w[::-1].index(j)
    return a<=i<b
rt=t[t.index('def routes'):t.index('theorem exact_parents')]
R=re.findall(r'⟨\[([\d,]+)\], (\d+), !\[([\d,]+)\], !\[([\d,]+)\], !\[([\d,]+)\]⟩',rt)
assert len(R)==74
for s,f,ph,ba,li in R:
    s,ph,li=[[int(c) for c in x.split(',')] for x in (s,ph,li)]
    for i in range(7):
        for j in range(4):
            assert crosses(s,i,j)==crosses(hosts[int(f)],li[i],ph[j])
print('74 routes agree with crosses(i,j): first(j) <= i < last(j)')
def write(name,L,lines):
    with open(os.path.join(OUT,name),'w') as g:
        g.write(f'{L} {len(lines)}\n')
        for A,B,m in lines: g.write(' '.join(map(str,A))+f' {B} {m}\n')
for h,w in enumerate(hosts):
    L=4
    ls=[([int(crosses(w,i,j)) for j in range(L)],1,1) for i in range(7)]
    ls+=[([int(k==j) for k in range(L)],0,0) for j in range(L)]
    write(f'h{h:02d}.txt',L,ls)
# tests: open lines with 1, 2, 3 photons (all proper words), and closed-loop graphs at two and three loops
def words(L):
    out=[]
    def rec(w,cnt,nx):
        if len(w)==2*L: out.append(w); return
        for c in range(nx+1):
            if c<L and cnt[c]<2:
                k=cnt[:]; k[c]+=1; rec(w+[c],k,max(nx,c+1))
    rec([],[0]*L,0); return out
def proper(w,L): return all(any(crosses(w,i,j) for j in range(L)) for i in range(2*L-1))
for L in (1,2,3):
    k=0
    for w in words(L):
        if not proper(w,L): continue
        ls=[]
        for i in range(2*L-1):
            v=([int(crosses(w,i,j)) for j in range(L)],1,1)
            if v not in ls: ls.append(v)
        ls+=[([int(q==j) for q in range(L)],0,0) for j in range(L)]
        write(f't{L}_'+''.join(map(str,w))+'.txt',L,ls); k+=1
    print('open line',L,'loops:',k,'proper words')
