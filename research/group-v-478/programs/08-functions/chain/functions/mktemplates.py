"""mktemplates.py WORKTREE: the templates (templates/*.lean) from the files of set 3. Needed once, or when a text of set 3 changes. Every replacement has its exact number of places; data go out as @@name@@."""
import sys,re,os
G=sys.argv[1]+'/QED/FourLoop/GroupV/'; O=os.path.dirname(os.path.abspath(__file__))+'/templates/'; os.makedirs(O,exist_ok=True)
def data(t,start,end,name):
    """the text between start and end (both stay)"""
    assert t.count(start)==1,(start,t.count(start)); i=t.index(start)+len(start); j=t.index(end,i); return t[:i]+'@@'+name+'@@'+t[j:]
def sub(t,*rs):
    for a,b,n in rs:
        c=t.count(a); assert c==n,(a,c,n); t=t.replace(a,b)
    return t
NUM=[(r'\b434\b','@@NF@@'),(r'\b37\b','@@NFAM@@'),(r'thirty-seven','@@WFAM@@'),(r'thirty-four','@@WNUM@@'),(r'\bset 3\b','@@NAME@@'),(r'QED\.FourLoop\.GroupV\.(End\w+|Functions)\b',r'@@NS@@.\1'),(r'(namespace|end) QED\.FourLoop\.GroupV$',r'\1 @@NS@@')]
def make(f,out=None,cut=(),more=()):
    t=open(G+f+'.lean',encoding='utf8').read()
    for c in cut: t=data(t,*c)
    t=sub(t,*more)
    for a,b in NUM: t=re.sub(a,b,t,flags=re.M)
    left=[l for l in t.split('\n') if re.search(r'\b(305|387|388|389|409|427|433|386|342|431|417|400|34|20|10)\b|\bseven\b|\btwo\b|\btwenty\b|SetThree\b(?!\.Num)',l)]
    open(O+(out or os.path.basename(f))+'.lean','w',encoding='utf8').write(t); print(out or f,len(t),*['\n      ? '+l[:150] for l in left])
make('EndHosts',cut=[('def endHosts : List Sec := [\n',']\n\n/-- All families, with','hosts')],more=[('''/-- The further families satisfy the conditions on the mass shell. -/
theorem shellEnd (j : Fin 20) : probAllShell.Shell (17 + j) 0 1 := by
  fin_cases j <;> exact Prob.shell_of_check (b := [0, 1, 2, 3]) (by decide +kernel)
''','''@@if many@@
/-- The further families satisfy the conditions on the mass shell: they have the lines of hosts. -/
theorem shellEnd (j : Fin @@NEW@@) : probAllShell.Shell (17 + j) 0 1 :=
  shell_further (hosts := hosts) (nums := endForms) (fun k hk => shell ⟨k, hk⟩) (by decide)
    (by decide) j.isLt
@@else@@
/-- The further families satisfy the conditions on the mass shell. -/
theorem shellEnd (j : Fin @@NEW@@) : probAllShell.Shell (17 + j) 0 1 := by
  fin_cases j <;> exact Prob.shell_of_check (b := [0, 1, 2, 3]) (by decide +kernel)
@@fi@@
''',1)])
q=O+'EndHosts.lean'; t=open(q,encoding='utf8').read()
t=sub(t,("""/-- Further families: the lines of a host, and as the first numerator one product `2 v ⬝ w`. -/
def endHosts : List Sec := [
@@hosts@@]
""","""@@if many@@
/-- The host and the two forms `2 v` and `w` of each further family. -/
def endForms : List (ℕ × List ℤ × List ℤ) := [
@@forms@@]

/-- Further families: the lines of a host, and as the first numerator one product `2 v ⬝ w`. -/
def endHosts : List Sec := furtherFams hosts endForms
@@else@@
/-- Further families: the lines of a host, and as the first numerator one product `2 v ⬝ w`. -/
def endHosts : List Sec := [
@@hosts@@]
@@fi@@
""",1),("public import QED.FourLoop.GroupV.Below\n","public import QED.FourLoop.GroupV.Below\n@@if many@@\npublic import QED.FourLoop.Ends.Replace\n@@fi@@\n",1),("""    ((probAll.sec k).var h).b = 0 := by
  decide
""","""    ((probAll.sec k).var h).b = 0 := by
@@if many@@
  decide +kernel
@@else@@
  decide
@@fi@@
""",1),("open QED.DimReg.TwoLoopSESector (Irr)\n","open QED.DimReg.TwoLoopSESector (Irr)\n@@if many@@\nopen QED.FourLoop.Ends (furtherFams shell_further)\n@@fi@@\n",1)); open(q,'w',encoding='utf8').write(t)
make('EndIdent',cut=[('def endChg (s : ℤ) : List Chg := [\n',']\n\n/-- **The id','changes'),('def endRows : List (ℕ × ℕ × List (ℕ × ℕ × ℤ)) := [\n',']\n\n/-- The change for','rows')],more=[('.length = 20 from','.length = @@NEW@@ from',1)])
make('EndRanks',cut=[('def hostOf (k : ℕ) : ℕ :=\n  [','].getD k 0','hosts'),('/-- The numbers of the bits of all','/-- The ranks of the sets of lines of a host. -/','tables'),('def rankTable (h : ℕ) : ℕ :=\n  [','].getD h 0','names'),('  exacts [',']\n\n/-- **The tables','proofs')])
t=open(O+'EndRanks.lean',encoding='utf8').read(); t=sub(t,('/-- The numbers of the bits of all@@tables@@','@@tables@@',1)); open(O+'EndRanks.lean','w',encoding='utf8').write(t)
make('EndLimits',cut=[('def numLabels : List ((ℕ × Lab) × Flat) := [\n',']\n\n/-- The check of one label','labels')])
make('EndFunctions',cut=[('def fnTab : List (ℕ × Bool × ℤ) := [\n',']\n\n/-- The key','table'),('def fnCst (i : ℕ) : Bool := [','].contains','constants')],more=[('The marks of the seven functions that do not depend','The marks of the @@WMARK@@ that do not depend',1)])
make('Functions',cut=[('def functions : List (ℕ × ℕ × List (ℕ × ℕ)) := [\n',']\n\n/-- The check of one','table')],more=[('400','@@NPLAIN@@',3)])
make('EndChecks'); make('EndExplicit'); make('EndTadpole')
make('EndExt',more=[('four hundred','@@WPLAIN@@',1),('Nat.blt u.2 400','Nat.blt u.2 @@NPLAIN@@',1),('Nat.blt j 34','Nat.blt j @@NNUM@@',1)])
make('EndBounds',more=[('the seven constant functions, and the value of the last one','the @@WCONST@@, and the value of the last one',1),('**The seven constant functions.**','**The @@WCONST@@.**',1),('433','@@tadpole@@',3)])
make('EndShifts',cut=[('def shiftSecs : List Sec := [\n',']\n\n/-- The checks of','families')],more=[('Fin 10','Fin @@NSHIFT@@',2)])
make('EndBound1','EndBoundPart',cut=[('/-!\n','-/\n\n@[expose]','head'),('namespace QED.FourLoop.GroupV\n\n','/-- The bounds of this file. -/','theorems'),('def bndTab1 : List (ℕ × ℕ) := [\n',']\n\n/-- **The bounds of this','table'),('  exact ⟨\n','⟩\n\nend QED.Four','proofs')],more=[('bndTab1','bndTab@@part@@',4)])
make('EndBoundShift',cut=[('theorem bnd417','end QED.FourLoop.GroupV','theorems')],more=[('/-- The bound of the function 417. -/\ntheorem bnd417@@theorems@@','@@theorems@@',1),('# Explicit bounds of two functions with','# Explicit bounds of @@WSHIFT@@ with',1),('* `bnd417`, `bnd431`: the bounds of the two functions.','* @@list@@: the bounds of the @@WSHIFT@@.',1)])
make('EndBoundTable',cut=[('module\n\n','public import QED.FourLoop.GroupV.EndBoundShift','imports'),('def bndTabS : List (ℕ × ℕ) := [',']\n','shifted'),('def bndRows : List (List (ℕ × ℕ)) := [\n',', bndTabS]\n','lists'),('List.forall_mem_cons]\n  exact ⟨bnd4','⟩\n\n/-- Every row','shiftedproofs'),('List.forall_mem_cons]\n  exact ⟨\n','⟩\n\n/-- **The bound','proofs'),('def fnBnd (i : ℕ) : ℕ := [\n','].getD i 0','table')],more=[('exact ⟨bnd4@@','exact ⟨@@',1),('/-- The bounds of the two functions with shifted families. -/','/-- The bounds of @@WSHIFT@@ with shifted families. -/',1)])
make('EndTableShell1','EndTableShellPart',cut=[('/-!\n','-/\n\n@[expose]','head'),('namespace QED.FourLoop.GroupV\n\n','end QED.FourLoop.GroupV\n','tables')])
make('EndTableShell',cut=[('module\n\n','\n/-!','imports'),('/-!\n','-/\n\n@[expose]','head'),('namespace QED.FourLoop.GroupV\n\n','/-- Each function that is marked','tables'),('!(fnConv i) ||\n',') = true := by','tests'),('  rcases h with ','\n\nend QED.FourLoop.GroupV\n','cases')],more=[('Bool.false_or, Bool.or_eq_true, List','Bool.false_or, @@orlemma@@List',1)])
make('EndTableEdge',cut=[('def edgeRows : List (ℕ × ℕ × List (ℕ × ℕ) × Flat) := [\n',']\n\n/-- All rows','rows')])
make('EndTableFar1','EndTableFarPart',cut=[('/-!\n','-/\n\n@[expose]','head'),('namespace QED.FourLoop.GroupV\n\n','end QED.FourLoop.GroupV\n','tables')])
make('EndTableFar',cut=[('module\n\n','\n/-!','imports'),('/-!\n','-/\n\n@[expose]','head'),('namespace QED.FourLoop.GroupV\n\n','/-- The rows of the constant functions','tables'),('def constRows : List (List ℤ × ℕ × Lab × Flat) := [\n',']\n\n/-- All rows','constants'),('(fun i => fnCst i ||\n',' = true := by','tests'),('  rcases h with ','\n\nend QED.FourLoop.GroupV\n','cases')],more=[('**The seven constant functions.**','**The @@WCONST@@.**',1)])
make('SetThree/FunctionLabels',more=[('QED.FourLoop.GroupV.SetThree','QED.FourLoop.GroupV.@@PART@@',2)])
import squares_templates      # the branches for squared numerators
