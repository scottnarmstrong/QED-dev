"""Writes Num/{Word,WordCheck,WordNum,WordSlope,WordTree}001212* from num.txt and slope.txt; argument: the word."""
import re,os
D=os.path.dirname(os.path.abspath(__file__))+'/'
WT='@W@/repo/QED/FourLoop/SetOneD/Num/'
w=os.environ.get('QEDWORD','001212')
def load(k):
    o=[];a=0;t='.'
    for l in open(D+k+'.txt'):
        ns,tr=l.rstrip('\n').split(' | '); n=eval(ns); o.append((a,ns,t,tr)); a+=sum(n); t=tr
    return o
ORD=['001122','001212','001221','010122','010212','011022','012012','012021']
def tree(t):
    s=re.sub(r' (-\d+)',r' (\1)',t.replace('(','(n ').replace('.','o')).strip(); return s[1:-1]
def parse(t):
    K=t.replace('(',' ( ').replace(')',' ) ').split(); pos=0
    def go():
        nonlocal pos
        if K[pos]=='.': pos+=1; return None
        k,c=K[pos+1],K[pos+2]; pos+=3; l=go(); r=go(); assert K[pos]==')'; pos+=1; return k,c,l,r
    x=go(); assert pos==len(K); return x
def cut(name,doc,t,size=250):
    """the tree as definitions of about `size` nodes; the last one has the name"""
    ds=[]
    def go(x,top=False):
        if x is None: return 'o',0
        k,c,l,r=x; (a,i),(b,j)=go(l),go(r); s='n %s %s %s %s'%(k,c if c[0]!='-' else '(%s)'%c,a,b)
        if top: ds.append((name,doc,s)); return
        if i+j+1>=size:
            m='%s_%d'%(name,len(ds)); ds.append((m,'Part of `%s`.'%name,s)); return m,0
        return '(%s)'%s,i+j+1
    go(parse(t),True)
    return '\n\n'.join('/-- %s -/\ndef %s : Sparse.Tree :=\n%s'%(d,m,wrap(s)) for m,d,s in ds)
def wrap(s,ind='  '):
    out=[];cur=ind
    for x in s.split(' '):
        if len(cur)+len(x)>99: out.append(cur.rstrip()); cur=ind
        cur+=x+' '
    out.append(cur.rstrip()); return '\n'.join(out)
def file(name,imps,doc,body,op=''):
    s='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

'''+'\n'.join('public import QED.FourLoop.SetOneD.Num.'+i for i in imps)+'\n\n/-!\n'+doc+'\n-/\n\n@[expose] public section\n\nnamespace QED.FourLoop.QuenchedLoop.Num.W'+w+'\n\n'+op+body.strip('\n')+'\n\nend QED.FourLoop.QuenchedLoop.Num.W'+w+'\nend\n'
    L=s.split('\n'); assert max(map(len,L))<=100,max(L,key=len); assert len(L)<1500,(name,len(L))
    open(WT+name+'.lean','w').write(s); print(name,len(L))
N,S=load('num'),load('slope')
defn=[cut('numTree%d'%i,'The sum of the first %d polynomials of the check of the numerator.'%p[0],p[2]) for i,p in enumerate(N) if i]
defs=[cut('slopeTree%d'%i,'The sum of the first %d polynomials of the check of the derivative at rest.'%p[0],p[2]) for i,p in enumerate(S) if i]
op='open Sparse.Tree renaming node → n, leaf → o\n\n'
doc='''# The word `%s`: partial sums, part %s

The search trees from which the parts of the checks `%s` start. They are data: each
part computes the next tree and compares.'''
file('WordTree%sA'%w,['WordSplit'],doc%(w,'A','numOK'),'\n\n'.join(defn[:2]),op)
file('WordTree%sB'%w,['WordSplit'],doc%(w,'B','numOK'),'\n\n'.join(defn[2:]),op)
def parts(P,k,S):
    o=[]
    for i,(a,ns,t,u) in enumerate(P):
        t0='%sTree%d'%(k,i) if i else '.leaf'
        x='theorem %s%d : wordData.%s%s%s %d %s %s%s = true := by decide +kernel'%(k,i,k,'Last' if u=='end' else 'Part',S,a,ns,t0,'' if u=='end' else ' %sTree%d'%(k,i+1))
        o.append(wrap(x,'    ').strip())
    return '\n\n'.join(o)
def chain(P,k):
    o='WordData.%sFrom_last %s%d'%(k,k,len(P)-1)
    for i in range(len(P)-2,-1,-1): o='WordData.%sFrom_part %s%d'%(k,k,i)+(' <| ' if 1 else '')+o
    return o
file('WordNum'+w,['WordData'+w,'WordTree%sA'%w,'WordTree%sB'%w],'''# The word `%s`: the numerator

The parts of the check `numOK` of the data `W%s.wordData`, computed in the kernel.'''%(w,w),parts(N,'num',' W%s.data'%w),'open Electron\n\n')
file('WordSlope'+w,['WordData'+w,'WordSplit'],'''# The word `%s`: the derivative at rest

The parts of the check `slopeOK` of the data `W%s.wordData`, computed in the kernel.'''%(w,w),'\n\n'.join(defs)+'\n\n'+parts(S,'slope',''),op)
file('WordCheck'+w,['WordNum'+w,'WordSlope'+w],'''# The word %s: the checks of its data

The identities between polynomials that connect the data `W%s.wordData` with term 0 of the
table `W%s.data`, computed in the kernel. The two long ones are put together from their parts.'''%(w,w,w),
'''theorem shapeOK : wordData.shapeOK = true := by decide +kernel

theorem expOK : wordData.expOK W%s.data = true := by decide +kernel

theorem atomsOK : wordData.atomsOK W%s.data = true := by decide +kernel

theorem restOK : wordData.restOK = true := by decide +kernel

theorem zeroOK : wordData.zeroOK = true := WordData.zeroOK_of_fast (by decide +kernel)

theorem numOK : wordData.numOK W%s.data = true :=
'''%(w,w,w)+wrap('WordData.numOK_of_parts atomsOK <| '+chain(N,'num'))+'''

theorem slopeOK : wordData.slopeOK = true :=
'''+wrap('WordData.slopeOK_of_parts <| '+chain(S,'slope')),'open Electron\n\n')

import json
J=json.load(open('@W@/id/dec/word/E_%s.json'%w)); a,b=J['sector'],J['sector_at_rest']; i=ORD.index(w)
t=open(WT+'Word011022.lean').read().replace('011022',w)
for x,y in [('WordTwo 5','WordTwo %d'%i),('.1 5 0','.1 %d 0'%i),('sector 23','sector %d'%a),('j := 23','j := %d'%a),('fams23','fams%d'%a),('sector 11','sector %d'%b),('k := 11','k := %d'%b),('fams11','fams%d'%b)]:
    assert x in t,x; t=t.replace(x,y)
open(WT+'Word%s.lean'%w,'w').write(t)
