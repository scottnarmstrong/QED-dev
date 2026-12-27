"""Writes ElectronTable<word>.lean and ElectronLink<word>.lean; arguments: words."""
import re,sys
sys.argv=[sys.argv[0]]+sys.argv[1:]
from link import find
from sym import CL,K
O='@W@/repo/QED/FourLoop/SetOneD/'
for w in sys.argv[1:]:
    t=open(K%w).read(); i=t.index('def polys_0'); j=t.index('def crit :'); body=t[i:j]
    C,m,sv,R,T0,ok=find(w); C=[[x or (0,0) for x in r] for r in C]; assert ok and R[0]==1
    f=lambda s:s
    body=re.sub(r'\n(?=def )','\n\n',body.strip())
    body=body.replace('def polys :','/-- The polynomials. -/\ndef polys :').replace('def ats :','/-- The atoms: numerators and numbers of the denominators. -/\ndef ats :')
    body=body.replace('def data :','/-- **The table of the word `%s`.** -/\ndef data :'%w)
    def wrap(line):
        if len(line)<=100: return line
        out=[]; cur=line
        while len(cur)>100:
            k=cur.rfind(' ',0,100); out.append(cur[:k]); cur='  '+cur[k+1:]
        return '\n'.join(out+[cur])
    s=lambda x:'(%d, %d)'%x
    link='\n/-- The atoms of the covariances, the means, `y` and the rate of the word. -/\ndef link : LinkData where\n  cov := ['+',\n    '.join('['+', '.join(map(s,r))+']' for r in C)+']\n  mean := ['+', '.join(map(s,m))+']\n  y := %d\n  rate := %d\n'%(sv,R[1])
    head='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEThmRDefs

/-!
# The table of the word `%s`

`data` is 8 times the second derivative in the squared external momentum `s = y ^ 2` of the density
of the word `%s` (term 0) and of the subtraction terms of its inner loops (the other terms). The
variables are the two photon parameters, the six electron parameters and `y`. In the name of the
word, `0` is an external vertex and `1`, `2` are the photons; the first external vertex is not in
the list of letters. The table is data: that term 0 is the word is proved in `ElectronLink%s`.
-/

@[expose] public section

open QED.ThreeLoopE.ThmR

namespace QED.FourLoop.QuenchedLoop.Electron.W%s

'''%(w,w,w,w)
    body='\n'.join(wrap(x) for x in body.split('\n'))
    open(O+'ElectronTable%s.lean'%w,'w').write(head+body+'\n'+'\nend QED.FourLoop.QuenchedLoop.Electron.W%s\nend\n'%w)
    l=', '.join({'0':'.leg','1':'.light 0','2':'.light 1'}[c] for c in w[1:])
    open(O+'ElectronLink%s.lean'%w,'w').write("""/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronLinkProof
public import QED.FourLoop.SetOneD.ElectronTable%s

/-!
# Term 0 of the table `%s` is the word
-/

@[expose] public section

open QED.WickModel QED.OrderNine

namespace QED.FourLoop.QuenchedLoop.Electron.W%s

/-- The word, without its first external vertex. -/
def word : List (Letter 2) := [%s]
"""%(w,w,w,l)+link+"""
/-- **Term 0 of the table is the word.** -/
theorem linkA : LinkA data word :=
  linkA_of_check (D := link) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end QED.FourLoop.QuenchedLoop.Electron.W%s
end
"""%w)
