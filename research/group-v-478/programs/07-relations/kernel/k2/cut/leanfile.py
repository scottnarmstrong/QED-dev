"""leanfile.py NAME TEXT OUT NAMESPACE MODULES DENOMINATOR TITLE : a complete file of relations for the library with 22 orders (NextTableLoader): head, `row_table` with the text, theorem at the end. MODULES: prefix of the modules of the hosts; DENOMINATOR: module with `commonDenominator` in NAMESPACE"""
import sys
NAME,TEXT,OUT,NS,HM,DM,TI=sys.argv[1:8]; t=open(TEXT).read(); assert '"' not in t and t.endswith('\n')
rel=mov=0; H=set(); PH=set()
for l in t.splitlines():
    w=l.split(' ',8)
    if w[0]=='R': r=int(w[1]); rel+=int(w[4]); H.add(r//20)
    elif w[0]=='M': mov+=int(w[4])
    elif w[0]=='P': PH|={int(w[1]),int(w[2])}
H=sorted(H); R='QED.FourLoop.GroupV.'; other=PH-{0,1,2,3,4,6,7,8,10,12}   # hosts that are only in changes of momenta need the packed hosts
head=['module','']+[f'public import {HM}{h:02d}' for h in H]+[f'public import {R}SetThree.'+('OtherRelationHosts' if other else 'RelationHosts')]+[f'public import {R}Relations.NextFiles',f'public import {R}Relations.NextCompactRecords',f'public import {DM}',f'public meta import {R}Relations.NextTableLoader']+[f'import all {R}Relations.NextTableFunctions{x}' for x in ('','One','Two','Three','Four','Five','Six','Seven','Eight')]+[f'import all {R}Relations.NextCompactRecords']
doc=f"""/-!
# {TI}

{rel} relations of integration by parts and {mov} changes of the loop momenta, each with its
multiplier, a Laurent polynomial in `d - 4`. For each label the sum of the multipliers times the
coefficients is zero, after closing rows are added for the labels that other files share. Closing
rows of vanishing sectors stay in this file. Closing tables add up the other closing rows of all
files.

The numbers are written in the form that `NextTableLoader.lean` explains. Its command `row_table`
reads them and gives the table with the proof of each step to the kernel.
-/"""
low=NAME[0].lower()+NAME[1:]
o=f"""/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
"""+'\n'.join(head)+'\n\n'+doc+f"""

public section

set_option linter.style.longLine false

namespace {NS}

open Relations Relations.Next

row_table {NAME} r"
{t}"

/-- The rows of this file and its closing rows are a valid certificate. -/
theorem {low} : Next.File.Good {NAME}.FI := {NAME}.EN.good

end {NS}
"""
assert all(ord(c)<128 for c in o); open(OUT,'w').write(o); print(OUT.split('/')[-1],'relations',rel,'moves',mov,'hosts',H,'bytes',len(o))
