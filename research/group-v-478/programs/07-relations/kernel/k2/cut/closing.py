"""closing.py CUTDIR OUT NAMESPACE PREFIX DENOMINATOR : the files Closing<x>.lean (one for each closing table, only with the files that have rows there, J.txt.files) and Joined.lean. PREFIX: prefix of the modules of all these files; DENOMINATOR: module of `commonDenominator`"""
import sys,array
D,OUT,NS,MP,DM=sys.argv[1:6]; R='QED.FourLoop.GroupV.'
J=[int(l) for l in open(D+'/J.txt') if l.strip()]; T=[list(map(int,l.split())) for l in open(D+'/J.txt.files')]; assert len(T)==len(J)+1 and all(t==sorted(set(t)) and t for t in T)
b=array.array('I'); b.frombytes(open(D+'/file.bin','rb').read()); n=max(b)+1; wf=len(str(n-1)); wt=len(str(len(T))); row=lambda i:f'Rows{i:0{wf}d}'; tab=lambda x:f'Closing{x+1:0{wt}d}'
LIC="/-\nCopyright (c) 2026 Scott Armstrong. All rights reserved.\nReleased under Apache 2.0 license as described in the file LICENSE.\nAuthors: Scott Armstrong\n-/\nmodule\n\n"
FN=''.join(f'import all {R}Relations.NextTableFunctions{x}\n' for x in ('','One','Two','Three','Four','Five','Six','Seven','Eight'))+f'import all {R}Relations.NextCompactRecords\n'
def names(l):
    o=['  [']
    for i,x in enumerate(l):
        s=x+(', ' if i<len(l)-1 else ']')
        if len(o[-1])+len(s.rstrip())>100: o[-1]=o[-1].rstrip(); o.append('   ')
        o[-1]+=s
    return '\n'.join(o)
for x,t in enumerate(T):
    N=tab(x); l=names([row(i) for i in t])
    open(f'{OUT}/{N}.lean','w').write(LIC+''.join(f'public import {MP}{row(i)}\n' for i in t)+f"public import {R}Relations.NextFiles\npublic import {DM}\npublic meta import {R}Relations.NextTableLoader\n{FN}\n"+f"""/-!
# Closing rows, part {x+1} of {len(T)}

The closing rows of the files below whose labels lie in part {x+1} of the range of labels, added up.
What is left at a label is again a closing row: the target or a final integral. The theorems
`{N}.SR.{row(t[0])}` and so on say that this table repeats the closing rows of the files.

The commands are explained in `NextTableLoader.lean`; they take the numbers from the files.
-/

public section

namespace {NS}

open Relations Relations.Next

closing_table {N} {x+1}
{l}

closing_ties {N} {x+1}
{l}

/-- The sums of the closing rows in this part of the labels are a valid certificate. -/
theorem {N[0].lower()+N[1:]} : Next.File.Good {N}.FI := {N}.EN.good

end {NS}
""")
open(f'{OUT}/Joined.lean','w').write(LIC+''.join(f'public import {MP}{tab(x)}\n' for x in range(len(T)))+f"public import {R}Relations.NextJoinedLists\npublic import {DM}\npublic meta import {R}Relations.NextTableLoader\n"+f"""
/-!
# The table as one certificate

The files `{row(0)}` to `{row(n-1)}` with the tables `{tab(0)}` to `{tab(len(T)-1)}` of their
closing rows are one certificate. The theorem `Joined.joined` says that only the records of the
tables from the numbers `Joined.totals` on remain: the target and the final integrals.
-/

public section

namespace {NS}

open Relations Relations.Next

joined_tables Joined
{names([row(i) for i in range(n)])}
{names([tab(x) for x in range(len(T))])}

end {NS}
""")
s=set().union(*T); print('files',n,'closing tables',len(T),'files without closing rows',sorted(set(range(n))-s)[:10])
