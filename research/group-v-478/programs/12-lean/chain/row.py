"""genrow.py columns|joints|row  below|above : the packed columns, the joints and the row, in repository form (after genlegs.py; same input; plans/ivm/joint for the values at the joints)."""
import sys,json,pickle,textwrap
from legs import *; import joint as jt
r=ROWS[sys.argv[2]]; n=len(r['legs']); far=sys.argv[2]=='above'; D='QED.FourLoop.GroupV.%s.%s.'%(NS,r['dir'])
para=lambda *s:'\n\n'.join('\n'.join(textwrap.wrap(x,99,break_long_words=False,break_on_hyphens=False)) for x in s)
short=lambda t:t.replace('set_option linter.style.longLine false\n\n','')
def loads():
    S=system(r['sub']); return S,[pickle.load(open(V+'leg_%s.pkl'%x,'rb')) for x in r['legs']]
nblocks=lambda L:[len(x['blocks']) for x in L]
def fill(xs,ind='  ',w=99):
    o=[]; l=ind
    for i,x in enumerate(xs):
        x+=', ' if i<len(xs)-1 else ''
        if len(l)+len(x.rstrip())>w: o.append(l.rstrip()); l=ind
        l+=x
    return '\n'.join(o+[l])
def columns():
    S,L=loads(); cs=rl.pack_cols(S); w=[]
    for v in cs:
        l=[]
        while v: l.append(str(v&((1<<W)-1))); v>>=W
        w.append(','.join(l))
    t=top(['QED.FourLoop.Passage.RowStoredEnds','QED.FourLoop.GroupV.Rows.ColumnsEq',D+'System'],'# The packed columns of %s\n\n'%r['name']+para('A stored row, `QED.FourLoop.Passage.Leg.Stored`, contains each column of its system as one number. These numbers are written here by a program, as a text in the form that `QED.FourLoop.GroupV.Rows.StoredText` describes: pieces of %d binary digits in decimal digits, the lowest first. The kernel unpacks them and compares them with the columns of `%sSystem`.'%(W,D)),r)
    t+='/-! `packedColumns`: the columns of the system, each packed in one number. -/\n\nstored_numbers packedColumns width %d "\n'%W+'\n'.join(w)+'"\n\n'
    P=r['column_tests']; sz=[len(l) for l in w]; tot=sum(sz); cut=[0]; a=0
    for i,s in enumerate(sz):
        a+=s
        if a>=tot*len(cut)/P and len(cut)<P: cut.append(i+1)
    head='/-- **The packed columns are the columns of the system.** -/\ntheorem cols_packedColumns : cols 1 packedColumns = system.all :='
    if P==1: t+=head+'\n  Rows.cols_eq_of_columnsTest (by decide +kernel)\n\n'
    else:
        t+='/-! The comparison is cut into short tests, because the time of one test grows faster than its\nnumber of columns. -/\n\n'
        for i in range(P):
            k='.take %d'%(cut[i+1]-cut[i]) if i<P-1 else ''; pr=lambda n:('((%s.drop %d)%s)'%(n,cut[i],k)) if k else '(%s.drop %d)'%(n,cut[i])
            t+='/-- The columns from %d to %d. -/\ntheorem columnsTest%d : Rows.columnsTest 1 %s\n    %s = true := by\n  decide +kernel\n\n'%(cut[i],(cut[i+1] if i<P-1 else len(sz))-1,i,pr('packedColumns'),pr('system.all'))
        t+=head+' by\n  rw [← List.drop_zero (l := packedColumns), ← List.drop_zero (l := system.all)]\n'+''.join('  refine Rows.cols_drop columnsTest%d ?_\n'%i for i in range(P-1))+'  exact Rows.cols_eq_of_columnsTest columnsTest%d\n\n'%(P-1)
    write(r,'Columns',t+end(r))
def joints():
    S,L=loads(); m=nblocks(L); PP=L[0]['blocks'][0]['P']; t=top([D+'Columns','QED.FourLoop.Passage.RowJoint']+[D+('Polynomials%02d'%k if os.path.exists(T+r['dir']+'/Polynomials%02d.lean'%k) else 'Leg%02d'%k) for k in range(n)],'# The joints of %s\n\n'%r['name']+para('At the common point of two legs the rows of both legs must agree up to a small error. `differences1` belongs to the point between the legs 0 and 1, and so on: for each function a bound of the difference, times `2 ^ %d`. The numbers are written by a program; the kernel computes the values of both legs exactly and compares them with these bounds.'%PP),r)
    for k in range(n-1):
        e=jt.ends(S,L[k],L[k+1]); hs=e['hs']; f=L[k+1]['kind']=='far'; assert all(a==0 for a,_ in hs); assert e['P']==PP
        b=lambda j:['block%d_%d'%(j,i) for i in range(m[j])]
        l='[%s]'%', '.join(b(k)); g='[%s]'%', '.join('(%s, %d)'%(x,B.get('A',0)) if f else x for x,B in zip(b(k+1),L[k+1]['blocks']))
        t+='/-- The bounds of the differences at `t = %s`. -/\ndef differences%d : List (ℕ × ℕ) := [\n%s]\n\n'%(r['pts'][k+1],k+1,fill(['(%d, %d)'%h for h in hs]))
        t+='/-- The legs %d and %d agree at `t = %s` up to `differences%d`. -/\ntheorem joint%d : jointTest 1 packedColumns %d %d %d %d %d\n    (%s %s %s) differences%d = true := by\n  decide +kernel\n\n'%(k,k+1,r['pts'][k+1],k+1,k+1,e['D'],e['P'],e['X'],e['Y'],e['m'],'farEnds' if f else 'finEnds',l,g,k+1)
        info=dict(D=e['D'],P=e['P'],X=e['X'],Y=e['Y'],m=e['m']); print(k+1,info,flush=True)
    write(r,'Joints',short(t)+end(r))
def rowfile():
    S,L=loads(); m=nblocks(L); f=n-1 if far else n; N=S['N']; bl=lambda k:'[%s]'%', '.join('block%d_%d'%(k,i) for i in range(m[k])); As=[B.get('A',0) for B in L[-1]['blocks']]; J=n-1
    mem=lambda k,q:('    intro B hB\n    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB\n'+('    subst hB\n    exact %s\n'%q(0) if m[k]==1 else '    rcases hB with %s\n%s'%(' | '.join(['rfl']*m[k]),''.join('    · exact %s\n'%q(i) for i in range(m[k])))))[:-1]
    t=top([D+'Joints',D+'Numbers',D+'FunctionMatrix','QED.FourLoop.GroupV.Rows.StoredMatrix']+[D+'Leg%02d'%k for k in range(n)]+(['QED.FourLoop.Passage.RowSingularPoints'] if far else [])+['QED.FourLoop.Passage.PathRowChange','QED.FourLoop.Passage.RowUpTo'],'# %s\n\n'%(r['name'][0].upper()+r['name'][1:])+para('`row` puts the legs together with the points between them and with the bounds of the errors, and `functions` adds the matrix that expresses its functions by the functions of the path. '+('`checkedOffFinite` says that the row satisfies all conditions on its legs and at its joints.' if far else '`checkedUpTo` says that the row satisfies all conditions on its legs and at the joints before `t = 1`.')),r,' QED.FourLoop.GroupV.Rows')
    t+='/-- The stored row. -/\ndef row : Stored where\n  cs := packedColumns\n  legs := [%s]\n  far := [%s]\n  offs := List.replicate %d 1\n  pts := points\n  bs := functionBounds\n  as := farExponents\n  eps := residualBounds\n  del := pointErrors\n  E := errorExponent\n  Z := boundExponent\n\n'%(', '.join(bl(k) for k in range(f)),', '.join('((block%d_%d, %d), 0)'%(n-1,i,a) for i,a in enumerate(As)) if far else '',n if far else n+1)
    t+='/-- The functions of the row, as combinations of the functions of the path. -/\ndef functions : RowFunctions (n := %d) := ⟨size, row, storedMatrix size %d functionMatrix⟩\n\n'%(NF,NF)
    t+='/-- **The system of the row.** -/\ntheorem row_sys : row.sys = system.all := cols_packedColumns\n\n/-! ### The tests of the legs\n\nOne statement for each leg, with its number in the name: `finChecks0`, `finChecks1` and so on for\nthe residuals, `legTest0`, `legTest1` and so on for the place and the errors. -/\n\n'
    for k in range(f): t+='/-- The residual of the row on the leg %d. -/\ntheorem finChecks%d : Stored.FinChecks size row.cs (row.leg %d) :=\n  finChecks_of_cols (Bs := %s) cols_packedColumns sumTest_system (by\n%s)\n\n'%(k,k,k,bl(k),mem(k,lambda i:'check%d_%d'%(k,i)))
    if far: t+='/-- The residual of the row on the last leg. -/\ntheorem farChecks : Stored.FarChecks size row.cs row.far :=\n  farChecks_of_cols (Bs := [%s]) cols_packedColumns sumTest_system (by\n%s)\n\n'%(', '.join('((block%d_%d, %d), 0)'%(n-1,i,a) for i,a in enumerate(As)),mem(n-1,lambda i:'check%d_%d'%(n-1,i)))
    bad='['+', '.join('(%d, %d)'%tuple(x) for x in r['singular'])+']'; js=[jt.ends(S,L[k],L[k+1]) for k in range(J)]; Dg=js[0]['D']; PP=js[0]['P']; assert all(x['D']==Dg and x['P']==PP for x in js)
    t+=('/-- The points of the row increase, the last leg begins at `1` or later, the point `1` is not inside\na leg, and all legs have the offset that the tests use. -/' if far else '/-- The points of the row increase, the last one is not less than `1`, and all legs have the offset\nthat the tests use. The list of points to be avoided is empty here, so the test says nothing about\nsingular points. -/')+'\ntheorem endsTest_row : row.endsTest %s = true := by decide +kernel\n\n/-- The entries of each column stand in increasing order. -/\ntheorem incrs_system : incrs system.all = true := by decide +kernel\n\n'%bad
    for k in range(f): t+='/-- The place and the errors of the leg %d. -/\ntheorem legTest%d : row.legTest %d = true := by decide +kernel\n\n'%(k,k,k)
    if far: t+='/-- The place and the errors of the last leg. -/\ntheorem farTests : row.farTests size = true := by decide +kernel\n\n'
    t+='/-! ### The joints\n\nOne statement for each joint: `jointTests1` belongs to the point between the legs 0 and 1. -/\n\n'
    for k in range(J): t+='/-- The errors at the point between the legs %d and %d. -/\ntheorem jointTests%d : row.jointTests size %d %d differences%d = true := by decide +kernel\n\n'%(k,k+1,k+1,k+1,PP,k+1)
    def J1(k):
        last=far and k==J-1; return '(joint%d : jointTest 1 row.cs %d %d (row.pt (%d + 1)).1 (row.pt (%d + 1)).2 %d\n        (%s (row.leg %d) %s) differences%d = true) jointTests%d'%(k+1,Dg,PP,k,k,js[k]['m'],'farEnds' if last else 'finEnds',k,'(row.far.map Prod.fst)' if last else '(row.leg (%d + 1))'%k,k+1,k+1)
    lead='/-- Every leading coefficient is a polynomial that is not zero. -/\ntheorem lead_ne_zero : ((List.range size).map fun j => eqLead system.all j).all\n    (fun p => p.any fun c => decide (c ≠ 0)) = true := by\n  decide +kernel\n\n'
    ob='  obtain ⟨bad, hb⟩ := exists_finite_zeros ((List.range size).map fun j => eqLead system.all j)\n    fun p hp => by\n      obtain ⟨c, h1, h2⟩ := List.any_eq_true.1 (List.all_eq_true.1 lead_ne_zero p hp)\n      exact ⟨c, h1, of_decide_eq_true h2⟩\n'
    legs='  · rw [row_sys]\n    exact hb _ (List.mem_map.2 ⟨i, List.mem_range.2 i.2, rfl⟩) y hy\n  · have hk : k < %d := hk\n    interval_cases k\n    exacts [%s]\n  · have hk : k < %d := hk\n    interval_cases k\n    exacts [%s]\n'%(f,', '.join('finChecks%d'%k for k in range(f)),f,', '.join('legTest%d'%k for k in range(f)))
    if far:
        t+='/-- **All joints of the row.** -/\ntheorem jointOk : ∀ k < row.K, (row.row size).JointOk (eqE row.sys) (eqM row.sys) k := by\n  have hm := Stored.ends_mono (N := size) endsTest_row\n  intro k hk\n  have hk : k < %d := hk\n  interval_cases k\n'%J
        t+=''.join('  · exact Stored.joint_fin hm (by decide)\n      %s\n'%J1(k) for k in range(J-1))+'  · exact Stored.joint_far rfl\n      %s\n\n'%J1(J-1)
        t+=lead+'/-- **The row on its legs and at its joints.** -/\ntheorem checkedOffFinite : CheckedOffFinite (row.row size) (eqE row.sys) (eqM row.sys) := by\n'+ob+'  refine checkedOffFinite_of_stored endsTest_row (row_sys ▸ incrs_system) (bad := bad)\n    (fun i y _ hy => ?_) (fun k hk => ?_) (fun k hk => ?_) farChecks farTests jointOk\n'+legs+'\n'
    else:
        t+=lead+'/-- The row on its legs. -/\ntheorem legsUpTo : LegsUpTo (row.row size) (eqE row.sys) (eqM row.sys) %d := by\n'%(n-1)+ob+'  refine legsUpTo_of_stored rfl endsTest_row (row_sys ▸ incrs_system) (bad := bad)\n    (fun i y _ hy => ?_) (fun k hk => ?_) (fun k hk => ?_)\n'+legs+'\n'
        t+='/-- **The row on its legs and at its joints** before `t = 1`. -/\ntheorem checkedUpTo : CheckedUpTo (row.row size) (eqE row.sys) (eqM row.sys) %d := by\n  refine legsUpTo.checked fun k hk => ?_\n  have hk : k < %d := hk\n  interval_cases k\n'%(n-1,n-1)+''.join('  · exact jointUpTo_of_continuous legsUpTo (by decide)\n      %s\n'%J1(k) for k in range(J))+'\n'
    write(r,'Row',short(t)+end(r))
if __name__=='__main__': dict(columns=columns,joints=joints,row=rowfile)[sys.argv[1]]()
