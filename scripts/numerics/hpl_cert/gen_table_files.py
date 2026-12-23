"""Write the generated tables QED/Polylog/HPLCert{TabZ,TabM,Table}.lean.

Run with a Python that has sympy:
  python3 scripts/numerics/hpl_cert/gen_table_files.py           # write the three files
  python3 scripts/numerics/hpl_cert/gen_table_files.py --check   # compare, write nothing

The data are read from the proved theorems `hpl_*_at_one` in QED/Polylog/; Lean checks each entry
against its theorem, so this script is not trusted.
"""
import sys
from gen_table import build,D
CHECK='--check' in sys.argv[1:]
stale=[]
vals,out=build()
hdr='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

'''
IMP5=['HPLValues5','HPLValuesTrailing','HPLValuesAlt5A','HPLValuesAlt5B','HPLValuesAlt5C','HPLValuesAlt5D']
def doc(title,body): return f"/-!\n# {title}\n\n{body}\n-/\n\n@[expose] public section\n\nopen Real\n\nnamespace QED.Polylog.HPL\n\nopen Letter\n\n"
def w(name,imps,title,body,ents,pre='',post=''):
    s=hdr+'\n'.join(imps)+'\n\n'+doc(title,body)+pre+'\n'.join('/-- A table entry. -/\n'+e for e in ents)+post+'\nend QED.Polylog.HPL\n'
    if not CHECK: open(D+name+'.lean','w').write(s)
    elif open(D+name+'.lean').read()!=s: stale.append(name)
z5='''theorem hplCert_zero5 : hpl [zero, zero, zero, zero, zero] 1 = 0 := by
  rw [hpl_of_allZero (by decide)]; simp

'''
gen='Generated from the theorems `hpl_*_at_one`; each entry is checked against its theorem.'
for nm,l,s in (('HPLCertTabZ','zero','0'),('HPLCertTabM','negOne','-1')):
    w(nm,['public import QED.Polylog.HPLCertTab']+['import QED.Polylog.'+i for i in IMP5],
      f'Reflective HPL integrals: values of weight five, first letter `{s}`',gen,[x[2] for x in out if x[0]==5 and x[1]==l],pre=z5 if l=='zero' else '')
post='''
/-- The table of the values at `1` of all words of weight at most five not starting with `1`. -/
def hplCertTable : HplCertTab [] :=
  .node [(1, ⟨1, 0⟩)] (by hpl_cert_val hpl_nil) hplCertT_0 .empty hplCertT_m

theorem hplCertTable_sound {w : List Letter} {v : HplCertK} (h : hplCertTable.get w = some v) :
    hpl w 1 = v.val := hplCertTable.sound h
'''
w('HPLCertTable',['public import QED.Polylog.HPLCertTabZ','public import QED.Polylog.HPLCertTabM']+['import QED.Polylog.'+i for i in ['HPLValues','HPLValues3','HPLValues4','HPLAlt4Rel','HPLValuesAlt4','HPLValuesTrailing','LiHalf']],
  'Reflective HPL integrals: the table of values at `1`',gen,[x[2] for x in out if x[0]<5],post=post)
if stale: sys.exit('stale: '+', '.join(stale))
if CHECK: print('HPLCert tables agree with the proved values')
