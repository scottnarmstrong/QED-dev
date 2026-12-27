"""Text helpers for the generated Lean files (integer codes, headers)."""
from poly_tools import residual
def trim(l):
    l=list(l)
    while l and l[-1]==0: l.pop()
    return l
def hexs(X,ind=4,bits=352):
    if X<1<<320: return hex(X)
    o=[]
    while X: o.append(hex(X&((1<<bits)-1))); X>>=bits
    return '(join %d [\n%s])'%(bits,',\n'.join(' '*ind+q for q in o))
def code(l,b,cut=True):
    l=trim(l) if cut else list(l)
    if not l: return 'nil'
    h=1<<(b-1); assert all(-h<=x<h for x in l); return '⟨%d, %s⟩'%(len(l),hexs(sum((x+h)<<(b*i) for i,x in enumerate(l))))
def head(imp,title,text,ns): return f'''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

{imp}
/-!
# {title}

{text}
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.FourLoop.DressedLoop.Num.{ns}
'''
end=lambda ns:f'\nend QED.FourLoop.DressedLoop.Num.{ns}\n\nend\n'
def wrap(L,per=10):
    return '[' + ',\n    '.join(', '.join(L[i:i+per]) for i in range(0,len(L),per))+']'
def terms(l): return '['+',\n    '.join(l).replace('nil,\n    nil','nil, nil').replace('nil,\n    nil','nil, nil')+']'
