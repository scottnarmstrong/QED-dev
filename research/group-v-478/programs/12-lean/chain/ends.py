"""ends.py below|above : the numbers and the tests of the end and of the bounds of one row (from genend.py and genrepo_end.py). Reads end_*.pkl, leg_*.pkl, sys_*.json, work/rows_A.txt or rows_B.txt."""
import sys,re,textwrap
from conf import *; from legs import system; import rownum
KEY=sys.argv[1]; far=KEY=='above'; RW=ROWS[KEY]; END=RW['end_name']
e=pickle.load(open(V+'end_%s.pkl'%END,'rb')); L=pickle.load(open(V+'leg_%s.pkl'%END,'rb')); T0=read_system(RW['sub']); S0=system(RW['sub']); N=T0['N']; con=e['con']; M,d=e['M'],e['d']
us=[l.split(';')[0].split() for l in open(WORK+'rows_%s.txt'%('B' if far else 'A'))]; assert [tuple(map(int,x)) for x in us]==e['use'],'the rows of the two files differ'
ej=[[int(x) for x in q['e'][0]] for q in T0['cols']]; D=rl.leg_data(S0,L['blocks'][0],far)['D']; m1=rl.col_sums(S0)[0]; PARTS=RW['end_parts']
XX=[]; NC=[]; CF=[]
for n,(b,B) in enumerate(zip(e['blocks'],L['blocks'])):
    s,a,Q,R=B['s0'],B['a0'],B['Q'],B['R']; cf=[]
    if s%2==0:
        for j in range(N):
            if not con[j]: continue
            q=B['q'][j] if far else 0; up=B['u'][j][0][0]; r=Fr(0); o0=a-s//2
            for k,ck in enumerate(ej[j]):
                x=(q-k,Fr(ck)*Fr(Q,R)**(k-q)) if far else (k,Fr(ck)*Fr(R,Q)**k); i=o0-x[0]
                if 0<=i<len(up): r+=x[1]*up[i]
            aj=B['a'][j] if far else 0; r=r*Fr(Q**(D+aj),R**aj); assert r.denominator==1; cf.append((j,int(r)))
    m=M+(d if far else 0); nn=max([0]+[(32*(a+m)-16*s-2*p)//32+1 for p in e['P']+e['T']]+([a+m-s//2+1] if s%2==0 else [])); NC.append(nn)
    xx=[]; d0=d if far else min(d,nn-1)
    for j in range(N):
        y=b['wt'].get(j); aj=B['a'][j] if far else 0
        v=0 if y is None else Fr(int(y.p),int(y.q))*b['den']*2**b['PP']*Q**(D+aj)*(R if far else Q)**d0; assert v==int(v); xx.append(int(v)); assert y is None or con[j]
    XX.append((xx,b['den'],b['PP'])); CF.append(cf)

Q,R=L['blocks'][0]['Q'],L['blocks'][0]['R']; assert len(PARTS)==len(CF)
sub=RW['dir']; rng='t > 1' if far else '0 < t < 1'; SP=NS; NS='QED.FourLoop.GroupV.'+SP+'.'+sub; I='QED.FourLoop.GroupV.'
end='AtInfinity' if far else 'AtZero'; place='the infinite end' if far else '`t = 0`'; e0='atInfinity' if far else 'atZero'; leg=RW['legs'].index(END)
def head(imp,doc,op=''): return '/-\nCopyright (c) 2026 Scott Armstrong. All rights reserved.\nReleased under Apache 2.0 license as described in the file LICENSE.\nAuthors: Scott Armstrong\n-/\nmodule\n\n'+'\n'.join(imp)+'\n\n/-!\n'+doc+'\n-/\n\n@[expose] public section\n\n'+op
def words(l,w=98): return '\n'.join(textwrap.wrap(' '.join(map(str,l)),width=w,break_long_words=False,break_on_hyphens=False))
def para(s): return '\n\n'.join('\n'.join(textwrap.wrap(p,98,break_long_words=False,break_on_hyphens=False)) for p in s.split('\n\n'))
def fold(l):
    if len(l)<=100: return l
    i=l.rfind(' ',0,100); ind=' '*(4 if l[0]!=' ' else len(l)-len(l.lstrip()))
    return l[:i]+'\n'+fold(ind+l[i+1:])
def put(f,s):
    if f not in ('EndNumbers.lean','PathBounds.lean'): s='\n'.join(map(fold,s.split('\n')))
    open(T+sub+'/'+f,'w').write(s); print(f,len(s))
nx=len(e['T'])
# bounds of the path functions
pr=[(rownum.B[i][0],rownum.B[i][2 if far else 1]) for i in range(NF)]
put('PathBounds.lean',head(['public import QED.FourLoop.Passage.RowEndLeg','meta import QED.FourLoop.GroupV.Rows.EndText'],'# Bounds of the functions of the path for `%s`: numbers\n\n'%rng+para('The word `a,b` number `i` of the text says that the function `G i` of the path is bounded by `a * t ^ b` for `%s`. The tree `pathBounds` contains these pairs (`stored_pairs`, in `QED.FourLoop.GroupV.Rows.EndText`). The bounds of the functions of the row follow from them (`%s.%s.Bounds`).'%(rng,I+SP,sub)),'namespace %s\n\n'%NS)+'stored_pairs pathBounds count %d "\n%s"\n\nend %s\n'%(NF,words(['%s,%s'%x for x in pr]),NS))
# end numbers
o=head(['public import QED.FourLoop.Passage.RowEndLeg','meta import QED.FourLoop.GroupV.Rows.EndText'],'# The row for `%s` at %s: numbers\n\n'%(rng,place)+para('At this end the row is a combination of %d further rows, the derivatives `theta^k G i` of functions of the path (`further.used`), and of the limits of some of its functions. The numbers are written in the form that `QED.FourLoop.GroupV.Rows.EndText` describes.'%nx)+'\n\n'+
 para('* `functionExponents`, `furtherExponents`: the function `j` of the row and the further row `a` are bounded by `t ^ (P j / 16)` and `t ^ (T a / 16)`, up to logarithms.')+'\n'+
 '* `limits`: the functions of the row that enter with their limits; `limitWeights`: their weights,\n  times a common denominator%s.\n'%(' that depends on the function' if far else '')+
 ('* `%s`: the weights of the further rows.\n'%e0 if len(CF)==1 else '* `%s0`, `%s1`: the weights of the further rows in the two blocks of the first leg.\n'%(e0,e0))+'\n'+
 para('The kernel tests the numbers; `%s.%s.%s.%s` states the result.'%(I[:-1],SP,sub,end)),'set_option linter.style.longLine false\n\nnamespace %s\n\n'%NS)
o+='stored_integers functionExponents count %d "%s"\n\nstored_integers furtherExponents count %d "%s"\n\nstored_marks limits count %d "%s"\n\n'%(N,words(e['P']),nx,words(e['T']),N,words([j for j in range(N) if con[j]]))
o+='stored_integers limitWeights count %d "%s"\n\n'%(N,words(XX[0][0]))
for x in XX[1:]: assert not any(x[0])
names=[e0] if len(CF)==1 else [e0+str(n) for n in range(len(CF))]
for n,b in enumerate(e['blocks']):
    ws=[';'.join([str(k)]+[','.join(map(str,t)) for t in l]) if l and any(l) else '0' for k,l in b['w']]
    assert all(len(l)!=1 or l[0] for k,l in b['w'] if l and any(l))
    assert len(ws)==nx
    o+='end_weights %s denominator %d count %d "%s"%s\n\n'%(names[n],b['den'],nx,'\n'.join(ws),' values "%s"'%words(['%d,%d'%x for x in CF[n]]) if CF[n] else '')
put('EndNumbers.lean',o+'end %s\n'%NS)
# tests
opn='open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows\n\n'
S=I+SP+'.'+sub+'.'; K='Far' if far else 'Fin'; k_='far' if far else 'fin'
blk=lambda n:'block%d_%d'%(leg,n)
legimp=['public import %sLeg%02d'%(S,leg)]
ext='further.used'; sg='(fun j => .bd (functionExponents.get j) 16)'; ta='(fun a => .bd (furtherExponents.get a) 16)'
xn=lambda n:'limitWeights.get' if n==0 else '(fun _ => 0)'
num=0; files={}; parts={}
for n in range(len(CF)):
    a=0; parts[n]=[]; files[n]=[]
    for ks in PARTS[n]:
        c=head(['public import %sEndTest'%(I+'Rows.')]+legimp+['public import %sEndNumbers'%S,'public import %sDerivativeData'%S],'# The test of the row for `%s` at %s, part %d\n\n'%(rng,place,num)+para('The kernel tests the first coefficients of the polynomials of the block %d of the leg %d, for some of the functions in each theorem (`%s`). `%s%s` uses the tests.'%(n,leg,'endPart'and k_+'EndPart',S,end)),'namespace %s\n\n'%NS+opn)
        for k in ks:
            c+='/-- The test of the block %d for the functions from %d to %d. -/\ntheorem %sPart%d_%d : %sEndPart %s system.all leadSum %s %s\n    functionExponents.get 16 limits.get %s %d %d %d %d %d = true := by decide +kernel\n\n'%(n,a,a+k-1,e0,n,a,k_,blk(n),names[n],ext,xn(n),M,d,NC[n],a,k)
            parts[n].append(('%sPart%d_%d'%(e0,n,a),k)); a+=k
        put('EndTest%02d.lean'%num,c+'end %s\n'%NS); files[n].append('EndTest%02d'%num); num+=1
    assert a==N
allf=[f for n in files for f in files[n]]
c=head(['public import '+S+f for f in allf],'# The row for `%s` at %s\n\n'%(rng,place)+para('`%sCon_%s` states all conditions for the limit of the row at %s, and `%sCon_eq` gives the weights of the limits of the functions of the row.'%(k_,e0,place,k_)),'namespace %s\n\n'%NS+opn)
c+='/-- The degrees of the further rows. -/\ntheorem furtherDeg_used : furtherDeg %s %d = true := by decide +kernel\n\n'%(ext,d)
for n in range(len(CF)):
    ks='['+', '.join(str(k) for _,k in parts[n])+']'
    c+='/-- The functions with a limit in the block %d. -/\ntheorem conTest_%s : (%s.%sEnd %s.den %s.w %s.coef).conTest\n    %s limits.get (%d + %d) size = true := by\n  decide +kernel\n\n'%(n,names[n],blk(n),k_,names[n],names[n],names[n],sg,M,d if far else 0)
    c+='/-- The test of the block %d without the functions of the row. -/\ntheorem endHead_%s : %sEndHead %s system.all %s %s\n    %s size %d %d %d = true := by\n  decide +kernel\n\n'%(n,names[n],k_,blk(n),names[n],ext,ta,M,d,NC[n])
    c+='/-- **The test of the block %d.** -/\ntheorem endOk_%s : %sEndOk %s system.all leadSum %s %s\n    functionExponents.get 16 %s limits.get\n    %s size %d %d %d %s :=\n  ⟨endHead_%s, by decide +kernel, List.ne_nil_of_length_pos (by decide +kernel),\n    %s, trivial⟩\n\n'%(n,names[n],K,blk(n),names[n],ext,ta,xn(n),M,d,NC[n],ks,names[n],',\n    '.join(p for p,_ in parts[n]))
if far:
    Bs='[((%s, 0), %s)]'%(blk(0),e0)
    c+='/-- **The conditions of the row at the infinite end.** -/\ntheorem farCon_%s : FarCon %s system.all size %d %d %d %d %s\n    %s %s limits.get :=\n  farCon_of (by simpa using ⟨small%d_0.1, rfl, rfl⟩) sumTest_system furtherDeg_used\n    (by simpa using conTest_%s) (by simpa using ⟨limitWeights.get, _, _, endOk_%s⟩)\n\n'%(e0,Bs,R,Q,M,d,ext,sg,ta,leg,e0,e0)
    c+='/-- **The weights of the limits of the functions at the infinite end.** -/\ntheorem farCon_eq (j : ℕ) (hj : j < size) : farCon %s %d %d %d %d %s\n    %s limits.get j =\n      limitWeights.get j / (%s.den * 2 ^ %s.P *\n        %d ^ (%s.L.D + (%s.L.U.get j).a) * %d ^ %d) := by\n  have h := (farEndTest_sound (R := %d) (Q := %d) rfl rfl furtherDeg_used endOk_%s).2.2 j hj\n  simp only [farCon, endCon, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]\n  exact h\n\n'%(Bs,R,Q,M,d,ext,sg,e0,blk(0),Q,blk(0),blk(0),R,d,R,Q,e0)
else:
    Bs='[(%s, %s), (%s, %s)]'%(blk(0),names[0],blk(1),names[1])
    den=e['blocks'][0]['den']; P2=e['blocks'][0]['PP']; ex=D+min(d,NC[0]-1)
    c+='/-- **The conditions of the row at `t = 0`.** -/\ntheorem finCon_%s : FinCon %s system.all size 0 %d %d %d %d\n    %s %s\n    %s limits.get :=\n  finCon_of (by simpa using ⟨⟨small0_0.1, rfl, rfl, rfl⟩, small0_1.1, rfl, rfl, rfl⟩) (by norm_num)\n    sumTest_system furtherDeg_used (by simpa using ⟨conTest_%s, conTest_%s⟩)\n    (by simpa using ⟨⟨limitWeights.get, _, _, endOk_%s⟩, fun _ => 0, _, _, endOk_%s⟩)\n\n'%(e0,Bs,R,Q,M,d,ext,sg,ta,names[0],names[1],names[0],names[1])
    c+='/-- The common denominator of the weights of the limits. -/\ndef limitDenominator : ℕ := %d * 2 ^ %d * %d ^ %d\n\n'%(den,P2,Q,ex)
    c+='/-- **The weights of the limits of the functions at `t = 0`.** -/\ntheorem finCon_eq (j : ℕ) (hj : j < size) : finCon %s 0 %d %d %d %d\n    %s %s limits.get j =\n      limitWeights.get j / limitDenominator := by\n'%(Bs,R,Q,M,d,ext,sg)
    c+='  have h0 := (finEndTest_sound (R := %d) (Q := %d) rfl rfl (by decide) furtherDeg_used\n    endOk_%s).2.2 j hj\n  have h1 := (finEndTest_sound (R := %d) (Q := %d) rfl rfl (by decide) furtherDeg_used\n    endOk_%s).2.2 j hj\n  rw [Int.cast_zero, zero_div] at h1\n  have h2 : %s.den * 2 ^ %s.P * %d ^ %s.L.D * %d ^ min %d (%d - 1) =\n      limitDenominator := by decide +kernel\n  simp only [finCon, endCon, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]\n  refine (congrArg₂ (· + ·) h0 h1).trans ?_\n  rw [add_zero, ← h2]\n  push_cast\n  rfl\n\n'%(R,Q,names[0],R,Q,names[1],names[0],blk(0),Q,blk(0),Q,d,NC[0])
put(end+'.lean',c+'end %s\n'%NS)
# bounds
num=rownum.row(KEY); eps=(str(rownum.up(num['tot']*10**rownum.DIG)),str(rownum.DIG)); lg=[(str(k),str(u),str(v)) for k,(u,v) in enumerate(num['ends'])]; pn=len(num['bs'])
b=head(['public import %sRows.BoundTest'%I]+['public import %s%s'%(S,x) for x in ['FunctionMatrix','Numbers','PathBounds','System']],'# The bounds and the errors of the row for `%s`\n\n'%rng+para('The functions of the row are the combinations of the functions of the path with the matrix `functionMatrix`. The theorems `legBounds0`, `legBounds1`, … test the bounds of the functions of the row on each leg, which follow from the bounds of the functions of the path (`legBoundTest_sound`%s, in `%sRows.BoundTest`), with the larger end `u / v` of the leg%s. `errorBound` is a bound of the sum of all errors of the row.'%(', `farBoundTest_sound`' if far else '',I,', and `t = 1` on the last leg, where the bounds are multiplied by powers of `t`' if far else '')),'namespace %s\n\n'%NS+opn)
mat='functionMatrix'; pb='pathBounds'
if not far:
    b+='/-- The bounds of the functions of the path without the powers of `t`. -/\nnoncomputable def pathBoundsZero : ITree (ℕ × ℕ) := pathBounds.map fun p => (p.1, 0)\n\n/-- The matrix has a factor `t` in the columns of the functions with a bound `a * t`. -/\ntheorem dropFactorTest_pathBounds : dropFactorTest pathBounds functionMatrix = true := by\n  decide +kernel\n\n'
    mat='(dropFactor pathBounds functionMatrix)'; pb='pathBoundsZero'
for i,u,v in lg: b+='/-- The bounds of the functions of the row on the leg %s. -/\ntheorem legBounds%s : legBoundTest %s %s %s (2 ^ boundExponent)\n    %s functionBounds%s = true := by\n  decide +kernel\n\n'%(i,i,pb,u,v,mat,i)
if far: b+='/-- The matrix does not depend on `t`. -/\ntheorem isConstant_functionMatrix : isConstant functionMatrix = true := by decide +kernel\n\n/-- The powers of `t` in the bounds of the functions of the row on the last leg. -/\ntheorem farExponents_ok : farExponentTest pathBounds functionMatrix farExponents = true := by\n  decide +kernel\n\n'
b+='/-- A bound of the sum of the errors of the row%s. -/\ndef errorBound : ℚ := %s / 10 ^ %s\n\n'%('' if far else ', up to the end of its last leg',*eps)
nm='numbersRow %d points functionBounds farExponents\n    residualBounds pointErrors errorExponent boundExponent'%(pn-1 if far else pn)
b+='/-- **The sum of the errors of the row.** -/\n'+('theorem totalQ_le_errorBound : (%s).totalQ size ≤ errorBound :=\n  totalQ_le (by decide +kernel) (by decide +kernel)\n\n'%nm if far else 'theorem errorUpToRat_le_errorBound : errorUpToRat (%s) size %d ≤ errorBound :=\n  errorUpToRat_le (by decide +kernel) (by decide +kernel)\n\n'%(nm,pn-1))
put('Bounds.lean',b+'end %s\n'%NS)
