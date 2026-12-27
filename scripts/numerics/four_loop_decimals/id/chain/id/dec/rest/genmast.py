"""Writes Num/RestMasters.lean; argument: the directory Num/."""
import sys; sys.dont_write_bytecode=True
from mdata import OUT,key
N=sys.argv[1]; HD='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

'''
KV={0:0,2:1,7:2}; rows=[]; n=0; src={}
for f in range(3):
    s=open(N+'Rel/StillCerts%d.lean'%f).read()
    for i in range(40):
        if 'def stillE%d :'%i in s: src[i]=s
W=lambda L:'['+', '.join('['+', '.join(map(str,r))+']' for r in L)+']'
th=[]
for o in OUT:
    lab='%d %s'%(o['k'],[x for x in o['e'] if x])
    if o['rel']: q='of_check (E := stillE%d)\n      (still_relation_of_check (by decide +kernel) stillC%d) (by decide +kernel)'%(n,n); E='coefOf stillE%d %d'%(n,o['key2']); c='fun v => coefOf stillE%d (vacKey v)'%n; n+=1
    else:
        w=KV[o['k2']]; assert key(o['k2'],o['e2'])==key(o['k2'],[1]*(3 if o['k2']==0 else 4)+[0]*(6 if o['k2']==0 else 5)); q='of_vacuum %d'%w; E='[1]'; c='fun v => if v = %d then [-1] else []'%w
    th.append((o,E,c,q))
o=[HD,open('@W@/id/dec/rest/lean/RestMasters.head').read()]
o.append('/-- The first coefficient: the factor of the master. -/\ndef restQ (a : ℕ) : List ℤ := [\n  '+',\n  '.join(t[1] for t in th)+'].getD a []\n\n')
o.append('/-- The coefficients of the three vacuum integrals. -/\ndef restC (a : ℕ) : Fin 3 → List ℤ := [\n  '+',\n  '.join(t[2] for t in th)+'].getD a fun _ => []\n\n')
o.append('/-- The packed labels of the 36 masters. -/\ndef restKey (a : ℕ) : ℕ := [\n  '+',\n  '.join(', '.join(str(t[0]['key']) for t in th[i:i+6]) for i in range(0,36,6))+'].getD a 0\n\n')
for i,(r,E,c,q) in enumerate(th):
    o.append('theorem reduced%d : Reduced (restKey %d) (restQ %d) (restC %d) :=\n  Reduced.join (κ\' := %d) (g := %s)\n    (M := %s) (by decide +kernel) (by decide +kernel) <|\n    %s\n\n'%(i,i,i,i,r['key2'],r['join'],W(r['M']),q))
o.append('/-- **The 36 masters at rest** are combinations of the three vacuum integrals. -/\ntheorem reduced : ∀ a < 36, Reduced (restKey a) (restQ a) (restC a) := by\n  intro a ha\n  interval_cases a\n'+'\n'.join('  · exact reduced%d'%i for i in range(36))+'\n\nend QED.FourLoop.QuenchedLoop.Num\n')
open(N+'RestMasters.lean','w').write(''.join(o))
