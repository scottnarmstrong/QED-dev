"""The list of all rows with a certificate: OUT/RowTable/{A0,A1,C0,C1}.lean and OUT/RowTable.lean.

usage: row_table.py     reads the theorems `row` of the files Rows*/G*/L*.lean of the repository
"""
import re,os,sys,glob
import paths
N=str(paths.SRC)+'/'; O=str(paths.OUT)+'/'
HEAD=open(N+'RowTable/Basic.lean').read().split('public import')[0]; K={'A0':0,'A1':1,'C0':6,'C1':7}
name=lambda n:''.join(str(x) if x>=0 else f'm{-x}' for x in n); plain=lambda n:''.join(map(str,n)); have={}
RE=re.compile(r'theorem row : BigO (\{[^}]*\}|∅|\(∅[^)]*\)) (\d+) fun d T =>\s*labelVal prob d T \(packLab (\d+)\s*\[([-\d,\s]+)\]\) -\s*\(rightComb box q \(powSign\s*\[([-\d,\s]+)\]\)\s*(\d+)\s*masters\)\.val prob d T :=')
def rows(P):
    o=[]
    for f in sorted(glob.glob(N+f'Rows{P}/G*/L[0-9m]*.lean')):
        t=open(f).read(); m=RE.search(t); assert m and t.count('theorem row :')==1,f
        z,w,k,n,n2,k2=m.groups(); v=[int(x) for x in n.split(',')]; assert v==[int(x) for x in n2.split(',')] and k==k2 and int(k)==K[P] and len(v)==9 and all(-6<=x<=9 for x in v)
        g,l=f.split('/')[-2],os.path.basename(f)[1:-5]; assert l==name(v),(f,name(v)); o.append((g,l,v,int(w),z))
    o.sort(key=lambda r:r[2]); assert len({r[1] for r in o})==len(o),'a label occurs twice'; return o
mods=[]
for P in K:
    R=rows(P); p=P.lower(); have[p]=[plain(r[2]) for r in R]
    if not R: continue
    mods.append(P); k=K[P]; fam='c' if P[0]=='C' else 'a'
    t=HEAD+''.join(f'public import QED.FourLoop.SetThree.Num.Rows{P}.{g}.L{l}\n' for g,l,*_ in sorted(R))+f'''public import QED.FourLoop.SetThree.Num.RowTable.Basic

/-!
# The rows of `f3{fam}` with the massive photon {P[1]}

Generated file. Each label with a certificate gives a `Row`: the label minus its combination of
masters has the stated order in `d - 4`, outside the points of `badSet`.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num
'''
    for g,l,v,w,z in R:
        L=f'Rows{P}.{g}.L{l}'; ka=k*16**9+sum((x+6)*16**i for i,x in enumerate(v)); vs='['+', '.join(map(str,v))+']'
        t+=f'''
/-- The row of the label `{vs}`. -/
noncomputable def rowOf_{p}_{l} : Row :=
  .ofLabel {ka} (rightComb {L}.box {L}.q
    (powSign {vs}) {k} {L}.masters) {w}

theorem row_{p}_{l} : rowOf_{p}_{l}.Holds prob badSet :=
  Row.holds_packLab (by decide +kernel) (by simp [badSet{', Finset.insert_subset_iff' if ',' in z else ''}])
    {L}.row
'''
    t+=f'\n/-- The rows of this pair. -/\nnoncomputable def rows{P} : List Row := [\n  '+',\n  '.join(f'rowOf_{p}_{l}' for _,l,*_ in R)+f''']

theorem rows{P}_holds : ∀ r ∈ rows{P}, r.Holds prob badSet :=
  List.forall_iff_forall_mem.1 ⟨
    '''+',\n    '.join(f'row_{p}_{l}' for _,l,*_ in R)+'⟩\n\nend QED.FourLoop.SetThree.Num\n'
    os.makedirs(O+'RowTable',exist_ok=True); open(O+f'RowTable/{P}.lean','w').write(t); L=t.split('\n'); print(P,len(R),'rows',len(L),'lines, long',[i+1 for i,x in enumerate(L) if len(x)>100])
t=HEAD+''.join(f'public import QED.FourLoop.SetThree.Num.RowTable.{P}\n' for P in mods)+'''
/-!
# All rows with a certificate

`rowTable` is the list of the rows that the assembly uses. Each of them holds outside the points of
`badSet`.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num

/-- **The rows.** -/
noncomputable def rowTable : List Row := '''+' ++ '.join(f'rows{P}' for P in mods)+'''

/-- **Every row of the table holds.** -/
theorem rowTable_holds : ∀ r ∈ rowTable, r.Holds prob badSet :='''+('\n  rows%s_holds\n'%mods[0] if len(mods)==1 else ''' by
  intro r hr
  simp only [rowTable, List.mem_append] at hr
  rcases hr with '''+'('*(len(mods)-2)+'hr | hr'+''.join(') | hr' for _ in mods[2:])+'\n'+''.join(f'  · exact rows{P}_holds r hr\n' for P in mods))+'\nend QED.FourLoop.SetThree.Num\n'
open(O+'RowTable.lean','w').write(t)
