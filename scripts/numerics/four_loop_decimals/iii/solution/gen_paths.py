"""Lean files of the joins, the points with conditions and the two paths, from disc<disc>.pkl, errors.pkl, points.pkl (gen_discs.py, errors.py,
points.py). Writes QED/FourLoop/SetThree/Num/Disc/: Errors, Point<p>Data, Point<p>, Join<b>, Up, Down."""
from gen_discs import *
C=pickle.load(open(STORE+'errors.pkl','rb')); P=pickle.load(open(STORE+'points.pkl','rb')); up,dn=C['up'],C['down']; G=lambda d: pickle.load(open(OUT+d+'.pkl','rb')); tot={}
L_=lambda l,ind="  ": wrap([num(int(x)) if int(x)>=0 else f'-{num(-int(x))}' for x in l],ind)
LL=lambda ls,ind="    ": ind+"["+(",\n"+ind+" ").join(L_(l,ind+" ").strip() if len(l) else "[]" for l in ls)+"]"
def write(n,imp,doc,body): tot[n]=lean(n,imp,doc,body)
# --- the errors
ER=[('errUp0',up['4']['E0'],'at the start of the path upwards'),('errUp4',up['4']['E1'],'at `T = 23 / 4`'),('errUp59',up['59']['E0'],'at `T = 23 / 4` in the disc around `59 / 8`'),('errUp9',up['59']['E1'],'at `T = 9`'),
 ('errUp16',up['16']['E0'],'at `T = 9` in the disc around `16`'),('errUp23',up['16']['E1'],'at `T = 23`'),('errUp63',up['63']['E0'],'at `T = 23` in the disc around `63 / 2`'),('errUp',up['63']['E1'],'at `T = 40`'),
 ('errDown0',dn['4down']['E0'],'at the start of the path downwards'),('errDown4',dn['4down']['E1'],'at `T = 9 / 4`'),('errDown31',dn['31']['E0'],'at `T = 9 / 4` in the disc around `31 / 16`'),('errDown13',dn['31']['E1'],'at `T = 13 / 8`'),
 ('errDown1',dn['1']['E0'],'at `T = 13 / 8` in the disc around `1`'),('errDown',dn['1']['E1'],'at `T = 3 / 8`')]
write('Errors',['QED.Quadrature.ColumnTest'],"# The errors of the columns on the two paths\n\nGenerated file.",'\n\n'.join(f"/-- The errors {t}. -/\ndef {n} : List ℕ :=\n{L_(l)}" for n,l,t in ER)+"\n")
# --- points with conditions
def point(p,T,cols,ncol,base,E,z,Q,rows,imp):
    b=f"/-- The values of the columns, the known vectors, the weights and the sizes at `T = {T}`. -/\ndef end{p} : EndD where\n  v :=\n{LL(Q['v'])}\n  V :=\n{LL(Q['V']) if any(map(len,Q['V'])) else '    []'}\n  u :=\n{L_(Q['u'],'    ')}\n  s :=\n{L_(Q['s'],'    ')}\n"
    for n,R,t in rows: b+=f"\n/-- {t} -/\ndef {n} : CondD where\n  m :=\n{L_(R['m'],'    ')}\n  r := {R['r']}\n  ε := {num(R['eps'])}\n  h := {R['h']}\n  M :=\n{L_(R['M'],'    ')}\n  δ :=\n{L_(R['d'],'    ')}\n"
    write(f'Point{p}Data',['QED.Quadrature.ColumnEnd'],f"# The conditions at `T = {T}`\n\nGenerated file: the numbers of the point and of its conditions.",b)
    f=lambda n: f"allN 26 (fun c => {n}) = true"; N=G(cols)['N'] if cols!='4' else 51; d=f'disc{ncol}'
    s=f"""theorem end{p}_len : allN 26 (fun c => Nat.beq ({d}.getD c .zero).sol.length {N}) = true := by
  decide +kernel

theorem end{p}_vals : allN 26 (fun c => valTest ({z}) ({d}.getD c .zero).sol
    (end{p}.v.getD c [])) = true := by decide +kernel

/-- **The values at `T = {T}`.** -/
theorem end{p}_passed : end{p}.Passed {N} {base}.wt {d} ({z}) {E} where
  len c hc := allN_get end{p}_len c hc
  vals c hc := allN_get end{p}_vals c hc
  size := by decide +kernel
"""
    for n,R,t in rows: s+=f"\ntheorem {n}_test : {n}.test end{p} {N} 26 {base}.wt {E} = true := by decide +kernel\n"
    write(f'Point{p}',[MOD+f'Point{p}Data',MOD+'Errors']+imp,f"# The tests of the conditions at `T = {T}`",s)
D_=lambda n: [MOD+f'D{n}.Data',MOD+f'D{n}.Path']
rw=P['4']['rows']; point('4','23 / 4','4','4','base4','errUp4',1,P['4']['P'],[('row1',rw['row1'],'The function `1`.'),('row3',rw['row3'],'The function `3`.'),('row6',rw['row6'],'The function `6`.'),('rowFar',rw['rowFar'],'The row at infinity: `F 7 + 54 * F 4 - 48 * F 5`.')],D_('4'))
point('9','9','59','59','base59','errUp9',1,up['end'],[('row16',up['rel'][0],'The relation of the point `16`.')],D_('59'))
point('13','13 / 8','31','31','base31','errDown13',-1,dn['end'],[('row1a',dn['rel'][0],'The first relation of the point `1`.'),('row1b',dn['rel'][1],'The second relation of the point `1`.')],D_('31'))
for p,T,d,base,E,z,nm,th in (('40','40','63','base63','errUp',1,'Inf','infinity'),('38','3 / 8','1','base1','errDown',-1,'Zero','zero')):
    q=P[p]; rows=[(f'row{nm}{c}_{j}',R,f'The row at {th} of the chain `{c}` with the power `{j}` of the logarithm.') for c,j,R in q['rows']]
    if q['last']: rows.append(('rowLast',q['last'][1],f"The row at infinity of the chain `{q['last'][0]}` that contains the limit of the integral."))
    point(p,T,d,d,base,E,z,q['P'],rows,D_(d))
# --- joins
def join(a,b,J,Ea,Eb,T,rel=(),pt=None):
    x,y=G(a),G(b); n=tag(a); da='disc4' if a=='4down' else 'disc'+a; N=x['N']; R='['+', '.join(f'({r}.M, {r}.δ)' for r in rel)+']'
    u,w=x['c1'][0],y['c0'][0]; g=lambda i: f"({i})" if i<0 else str(i)
    body=f"/-- The relations at `T = {T}`. -/\ndef rel{b} : List (List ℤ × List ℕ) := {R}\n\n/-- The numbers of the change of the columns at `T = {T}`. -/\ndef joinD{b} : JoinD :=\n  JoinD.ofRows rel{b} 26 {J['t']}\n{LL(J['Q'],'    ') if J['Q'] else '    []'}\n    [{', '.join(num(k) for k in J['q'])}]\n{L_(J['eps'],'    ')}\n    {J['X']} {J['Y']}\n"
    body+=f"""
theorem meet{b} : meetAt base{n} base{b} {g(u)} {g(w)} = true := by decide +kernel

theorem side{b} : joinD{b}.sideTest {N} base{n}.wt base{b}.wt = true := by decide +kernel

theorem jumps{b} : allN 26 (fun c => allN {N} (joinD{b}.jumpTest base{b}.wt {g(u)} {g(w)}
    ({da}.getD c .zero) (disc{b}.getD c .zero) (rel{b}.map fun R => R.1.getD c 0)
    (joinD{b}.ε.getD c 0))) = true := by decide +kernel

theorem errs{b} : allN 26 (fun c => joinD{b}.errTest ({Ea}.getD c 0) ({Eb}.getD c 0) c) =
    true := by decide +kernel

/-- **The change to the columns of the disc around `T = {CEN[int(b)][1]}`.** -/
theorem join{b} {{Z : ℕ → ℂ → ℂ}} {{x : ℕ → ℝ}}
    (h : NearCols base{n} {N} {da} Z x (pnt ⟨{u}, 0⟩ 1) {Ea})
    (hR : ∀ R ∈ rel{b}, |∑ c ∈ Finset.range 26, x c * (R.1.getD c 0 : ℤ)| ≤
      ∑ c ∈ Finset.range 26, |x c| * (R.2.getD c 0 : ℕ)) :
    NearCols base{b} {N} disc{b} Z x (pnt ⟨{w}, 0⟩ 1) {Eb} :=
  h.join_rows disc{b} {g(w)} {Eb} hR meet{b} rfl side{b}
    (fun c hc => allN_get jumps{b} c hc) errs{b}
"""
    write(f'Join{b}',D_('4')[:1]*(a=='4down')+([MOD+'D4Down.Path'] if a=='4down' else D_(n))+D_(b)+[MOD+'Errors','QED.Quadrature.ColumnEnd']+([MOD+pt] if pt else []),f"# The change of the columns at `T = {T}`",body)
join('4','59',up['join','59'],'errUp4','errUp59','23 / 4'); join('59','16',up['join','16'],'errUp9','errUp16','9',['row16'],'Point9Data'); join('16','63',up['join','63'],'errUp23','errUp63','23')
join('4down','31',dn['join','31'],'errDown4','errDown31','9 / 4'); join('31','1',dn['join','1'],'errDown13','errDown1','13 / 8',['row1a','row1b'],'Point13Data')
# --- the two paths
REL="""    ({h} : ∀ M : ℝ, (∀ i < {N}, ‖Z i {T}‖ ≤ ({e}.u.getD i 0 : ℝ) * M) →
      ‖∑ i ∈ range {N}, ((({r}.m.getD i 0 : ℤ) / 2 ^ {r}.r : ℝ) : ℂ) * Z i {T}‖ ≤
        {r}.ε / 2 ^ {r}.r * M)"""
EQ="""|∑ c ∈ range 26, x c * ({r}.M.getD c 0 : ℤ) - 2 ^ {r}.r / 2 ^ {r}.h * 0| ≤
      2 ^ {r}.r / 2 ^ {r}.h * 0 + ∑ c ∈ range 26, |x c| * ({r}.δ.getD c 0 : ℕ)"""
def sE(n,Ea,Eb,d):
    f=R_(d); return f"theorem errs{n} : stepErrs {f['len']} {f['fn']} {f['fd']} 26 {'dn4Down' if d=='4down' else f'(disc{n}.map ComplexPanel.Column.dn)'}\n    {Ea} {Eb} = true := by decide +kernel\n\n"
R_=G
def path(nm,W,N,ds,Es,joins,rel,pt,T,doc):
    first=tag(ds[0]); (c0,q0),(c1,q1)=[(G(ds[0])[k],G(ds[0])[l]) for k,l in (('c0','q0'),('c1','q1'))]; last=ds[-1]; cl=G(last)['c1']; ce=G(ds[1])['c1'][0]
    s="open Finset\n\n"+''.join(sE(tag(d)+'Step' if False else tag(d),Ea,Eb,d).replace('theorem errs','theorem stepErrs') for d,(Ea,Eb) in zip(ds,Es))
    s+=f"theorem at{nm} : base{ds[1]}.ptC (pnt ⟨{ce}, 0⟩ 1) = {T} := by\n  rw [pnt_int, base{ds[1]}, Panel.ptC]\n  push_cast\n  norm_num\n\n"
    s+=f"/-- **{doc}** -/\ntheorem {nm.lower()} {{Z : ℕ → ℂ → ℂ}} {{x : ℕ → ℝ}}\n    (h : NearCols base{first} {N} disc4 Z x (pnt {g2(c0)} {q0}) {Es[0][0]})\n"
    s+=''.join(f"    (h{tag(d)} : SolvesOn base{tag(d)} sysRows {N} path{tag(d)} Z)\n" for d in ds)+'\n'.join(REL.format(h='r'+str(i),N=N,T=T,e=f'end{pt}',r=r) for i,r in enumerate(rel))+" :\n"
    out=([f"NearCols base{first} {N} disc4 Z x (pnt {g2(c1)} {q1}) {Es[0][1]}"] if nm=='Up' else [])+[EQ.format(r=r) for r in rel]+[f"NearCols base{last} {N} disc{last} Z x (pnt {g2(cl)} 1) {Es[-1][1]}"]
    s+='    '+' ∧\n    '.join(out)+" := by\n"
    s+=f"  have a0 := discStep{first} {Es[0][1]} h h{first} stepErrs{first}\n  have a1 := discStep{ds[1]} {Es[1][1]} (join{ds[1]} a0 (by simp [rel{ds[1]}])) h{ds[1]} stepErrs{ds[1]}\n"
    for i,r in enumerate(rel): s+=f"  have e{i} : {EQ.format(r=r)} :=\n    a1.relation end{pt}_passed rfl {r}_test at{nm} r{i}\n"
    j=ds[2]; s+=f"  have b2 := join{j} a1 (fun R hR => by\n    simp only [rel{j}, List.mem_cons, List.not_mem_nil, or_false] at hR\n    rcases hR with {' | '.join(['rfl']*len(rel))}\n"+''.join(f"    · simpa only [mul_zero, sub_zero, zero_add] using e{i}\n" for i in range(len(rel)))+"    )\n" if len(rel)>1 else f"  have b2 := join{j} a1 (fun R hR => by\n    simp only [rel{j}, List.mem_cons, List.not_mem_nil, or_false] at hR\n    subst hR\n    simpa only [mul_zero, sub_zero, zero_add] using e0)\n"
    s+=f"  have a2 := discStep{j} {Es[2][1]} b2 h{j} stepErrs{j}\n"
    if len(ds)>3: s+=f"  have a3 := discStep{ds[3]} {Es[3][1]} (join{ds[3]} a2 (by simp [rel{ds[3]}])) h{ds[3]} stepErrs{ds[3]}\n"
    s+="  exact ⟨"+', '.join((['a0'] if nm=='Up' else [])+[f'e{i}' for i in range(len(rel))]+[f'a{len(ds)-1}'])+"⟩\n"
    write(nm,[MOD+f'D{tag(d)}.Step' for d in ds]+[MOD+f'Join{b}' for b in ds[1:]]+[MOD+f'Point{pt}'],f"# The path {'upwards' if nm=='Up' else 'downwards'}",s)
path('Up','wtUp',51,['4','59','16','63'],[('errUp0','errUp4'),('errUp59','errUp9'),('errUp16','errUp23'),('errUp63','errUp')],None,['row16'],'9','9',"The columns on the path from `T = 4 + 7 / 16` to `T = 40`.")
path('Down','wtDown',50,['4down','31','1'],[('errDown0','errDown4'),('errDown31','errDown13'),('errDown1','errDown')],None,['row1a','row1b'],'13','(13 / 8)',"The columns on the path from `T = 4 - 7 / 16` to `T = 3 / 8`.")
print('MB %.3f'%(sum(tot.values())/1e6),{k:round(v/1000,1) for k,v in tot.items()})
