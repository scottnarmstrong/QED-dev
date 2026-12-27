"""Writes Num/WordData*, WordRows*, Word* and WordCheck* of one word (QEDWORD)."""
import re,itertools
import importlib.util
P='@W@/id/dec/word/'
sp=importlib.util.spec_from_file_location('em',P+'emitE.py'); em=importlib.util.module_from_spec(sp); sp.loader.exec_module(em)
WT='@W@/repo/QED/FourLoop/SetOneD/'
word=em.WORD; L=3
LINES,DEN,VAC,F=em.LINES,em.DEN,em.VAC,em.F
sgn=lambda v:list(v) if next(c for c in v if c)>0 else [-c for c in v]
vec=em.chk.vec
idx=[LINES.index([m,sgn(v)]) for v,m in zip(vec,[1]*6+[0]*2)]
line=idx[6:]+idx[:6]
sL=lambda x:'['+', '.join(map(str,x))+']'
sP=lambda p:'['+', '.join('(%d, %s)'%(c,sL(v)) for c,v in p)+']'
ix={(0,0):0,(0,1):1,(0,2):2,(1,1):3,(1,2):4,(2,2):5}
link=open(WT+'ElectronLink%s.lean'%word).read()
nums=lambda t:[tuple(map(int,x)) for x in re.findall(r'\((-?\d+), (\d+)\)',t)]
cov=nums(re.search(r'cov := \[(.*?)\]\]',link,re.S).group(1)+']'); mean=nums(re.search(r'mean := \[(.*?)\]',link,re.S).group(1))
y=int(re.search(r'y := (\d+)',link).group(1)); rate=int(re.search(r'rate := (\d+)',link).group(1))
atoms={}
def put(a,poly):
    poly=sorted((c,v) for v,c in poly.items() if c)
    if a in atoms: assert atoms[a]==poly,(a,atoms[a],poly)
    atoms[a]=poly
for i in range(6):
    for j in range(6):
        s,a=cov[6*i+j]
        if i!=j and s:
            o={}
            for p,q in itertools.product(range(L),repeat=2):
                k=(ix[min(p,q),max(p,q)],); o[k]=o.get(k,0)+s*vec[i][p]*vec[j][q]
            put(a,o)
    s,a=mean[i]
    o={(6+p,):s*vec[i][p] for p in range(L)}; o[()]=s*vec[i][3]; put(a,o)
put(rate,{(11,):1})
at=[atoms.get(a,[]) for a in range(max(atoms)+1)]
det={}
import itertools as it
def d3(r):
    a,b,c=r; return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
for t in it.combinations(range(len(LINES)),L):
    x=d3([LINES[i][1][:L] for i in t])**2
    if x: det[t]=x
co=lambda c:[(x,[10]*a+[9]*b) for a,b,x in c]
H=[(h[2],co(h[3])) for h in em.Es]
cd=lambda c:[(int(x),[10]*a) for a,x in sorted(c.items())]
Z=lambda z:[(list(r),em.cnt(m,em.DS[:6]),cd(c)) for (r,m),c in sorted(z.items())]
def wrap(items,ind='    '):
    out=[];cur=ind
    for k,x in enumerate(items):
        x=x+(',' if k<len(items)-1 else ']')
        for w in x.split(' '):
            if len(cur)+len(w)+1>98: out.append(cur.rstrip()); cur=ind
            cur+=w+' '
    out.append(cur.rstrip()); return '\n'.join(out)
sec=lambda ln,ds:'⟨%d, [%s], [%s]⟩'%(L,', '.join('(%d, %s)'%(m,sL(v)) for m,v in ln),', '.join('(%d, %d)'%d for d in ds))
def ftxt(name,val,ind='  '):
    toks=val.split(' '); out=[]; cur=ind+name+' :='
    for w in toks:
        if len(cur)+1+len(w)>98: out.append(cur); cur=ind+'  '+w
        else: cur+=' '+w
    out.append(cur); return '\n'.join(out)
parts=[]
def part(nm,ty,items,k=8):
    ns=[]
    for q in range(0,len(items),k):
        n='%s%d'%(nm,q//k); ns.append(n)
        parts.append('/-- Part of the data. -/\ndef %s : List (%s) :=\n  ['%(n,ty)+wrap(items[q:q+k],'  ').lstrip())
    return ' ++ '.join(ns)
OLD=word in ('011022','001122','001221','001212')
def grouped(nm,big,rows):
    """rows grouped by their scalar products; each group is a definition"""
    g={}
    for r,a,c in rows: g.setdefault(tuple(a),[]).append((r,c))
    ns=[]
    for q,(a,l) in enumerate(sorted(g.items())):
        ns.append('(%s, %s)'%(sL(a),part('%s%d_'%(nm,q),'List ℕ × Sparse',['(%s, %s)'%(sL(r),sP(c)) for r,c in l],24)))
    parts.append('/-- The terms at rest, sorted by their scalar products. -/\ndef %s : List (List ℕ × List (List ℕ × Sparse)) :=\n  ['%big+wrap(ns,'  ').lstrip())
    return 'WordData.ungroup %s'%big
body='\n'.join([ftxt('loop',sec(LINES,em.DS)),ftxt('rest',sec(VAC,em.DS[:6])),ftxt('den',sL(DEN)),ftxt('line',sL(line)),ftxt('join',sL(F)),
  ftxt('H',part('h','List ℕ × Sparse',['(%s, %s)'%(sL(a),sP(c)) for a,c in H])),
  *([ftxt('H₀',part('r','List ℕ × List ℕ × Sparse',['(%s, %s, %s)'%(sL(r),sL(a),sP(c)) for r,a,c in Z(em.Z0)])),
  ftxt('H₁',part('t','List ℕ × List ℕ × Sparse',['(%s, %s, %s)'%(sL(r),sL(a),sP(c)) for r,a,c in Z(em.Z1)]))] if OLD else
   [ftxt('H₀',grouped('r','rows₀',Z(em.Z0))),(parts.append(None),ftxt('H₁',grouped('t','rows₁',Z(em.Z1))))[1]]),
  ftxt('det',sP([(x,list(t)) for t,x in sorted(det.items())])),
  ftxt('atom','['+', '.join(sP([(c,list(v)) for c,v in a]) for a in at)+']'),'  y := %d'%y])
HEAD="""/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.%s

/-!
# The word `%s` as a combination of values: %s
%s-/

@[expose] public section

namespace QED.FourLoop.QuenchedLoop.Num.W%s

%s

end QED.FourLoop.QuenchedLoop.Num.W%s
end
"""
extra={}
if None in parts:
    k=parts.index(None); mine,rows=parts[:k],parts[k+1:]
    chunks=[[]]; n=0
    for p in rows:
        if n+p.count('\n')+2>1300: chunks.append([]); n=0
        chunks[-1].append(p); n+=p.count('\n')+2
    prev='WordPack'
    for j,c in enumerate(chunks):
        nm='WordRows%s%s'%(word,'' if j==len(chunks)-1 else 'AB'[j])
        extra[nm]=HEAD%(prev,word,'terms at rest','\nThe terms of the derivative at rest, in groups with the same scalar products.\n',word,'\n\n'.join(c),word)
        prev=nm
    parts=mine
data=('''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.%s
public import QED.FourLoop.SetOneD.ElectronTable%s

/-!
# The word `%s` as a combination of values: data

`wordData`: the labels and coefficients of the word `%s`. The checks are in `WordCheck%s`.
-/

@[expose] public section

namespace QED.FourLoop.QuenchedLoop.Num.W%s

%s

/-- The data of the word `%s`. -/
def wordData : WordData where
%s

end QED.FourLoop.QuenchedLoop.Num.W%s
end'''%('WordData' if OLD else 'WordRows'+word,word,word,word,word,word,'\n\n'.join(parts),word,body,word))

for nm,t in extra.items(): open(WT+'Num/%s.lean'%nm,'w').write(t)
order=['001122','001212','001221','010122','010212','011022','012012','012021']
N=WT+'Num/'
def tmpl(name):
    t=open(N+name+('011022' if OLD else '010122')+'.lean').read()
    t=t.replace('011022' if OLD else '010122',word)
    if name=='Word':
        o,sj,sk=(5,23,11) if OLD else (3,34,11)
        for a,b in [('WordTwo %d'%o,'WordTwo %d'%order.index(word)),('.1 %d 0'%o,'.1 %d 0'%order.index(word)),('sector %d'%sj,'sector %d'%em.chk.W['sector']),('j := %d'%sj,'j := %d'%em.chk.W['sector']),('fams%d'%sj,'fams%d'%em.chk.W['sector']),('sector %d'%sk,'sector %d'%em.RK),('k := %d'%sk,'k := %d'%em.RK),('fams%d'%sk,'fams%d'%em.RK)]:
            assert a in t,a; t=t.replace(a,b)
    open(N+name+word+'.lean','w').write(t)
open(N+'WordData%s.lean'%word,'w').write(data+'\n')
if word not in ('011022','001212','010122'): tmpl('WordCheck'); tmpl('Word')
