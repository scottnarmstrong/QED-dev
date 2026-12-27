"""Writes the Lean modules TwinStart{Far,Near}End*.lean.  usage: t_write.py AT PREFIX NAMESPACE TITLE --start   (environment OUT_ROOT)"""
import sys,pickle,os
fr=lambda t:(lambda p:num(int(p[0]))+' / '+('2 ^ %d'%(int(p[1]).bit_length()-1) if int(p[1]).bit_count()==1 else num(int(p[1]))) if len(p)>1 else p[0])(t.split('/'))
at,PX,NS,TITLE=int(sys.argv[1]),sys.argv[2],sys.argv[3],sys.argv[4];DIR='QED/FourLoop/SetTwoB';MOD=DIR.replace('/','.')
O=os.environ['OUT_ROOT']+'/'+DIR
d=pickle.load(open('data16_%d.pkl'%at,'rb'));r=d['row'];n=d['n']
num=lambda x:str(x) if x<10**6 else hex(x)
import random;random.seed(4*at+1)
salt=lambda x:num(x) if x<10**6 else '(Nat.shiftRight %s 64)'%hex(x<<64|random.getrandbits(64))       # distinct lowest 64 bits: the kernel hashes a number by them
ls=lambda x:'['+', '.join(x)+']'
def wrap(s,ind='  '):
    o=[];cur=''
    for tk in s.split(' '):
        if cur and len(cur)+1+len(tk)>100:o.append(cur);cur=ind+tk
        else:cur=(cur+' '+tk) if cur else tk
    return '\n'.join(o+[cur])
def widths(P):
    cs=[c for q in P for c in q if any(c)];return [max([abs(c[k]).bit_length() for c in cs if len(c)>k]+[1])+1 for k in range(max(map(len,cs)))]
def pk(c,ws):
    x=s=0
    for v,w in zip(c,ws):assert -(1<<(w-1))<=v<(1<<(w-1));x|=(v+(1<<(w-1)))<<s;s+=w
    return x
uni=lambda c,w:'⟨%d, %s⟩'%(len(c),salt(pk(c,[w]*len(c)))) if any(c) else 'nil'
HEAD='/-\nCopyright (c) 2026 Scott Armstrong. All rights reserved.\nReleased under Apache 2.0 license as described in the file LICENSE.\nAuthors: Scott Armstrong\n-/\nmodule\n\n%s\n\n/-!\n# %s\n\n%s\n-/\n\n@[expose] public section\nnamespace %s\nopen QED.Quadrature.Residual QED.Quadrature.RegularEnd.Check\n\n'
files={}
def mod(nm,imp,title,doc,body,nc=True):
    files[PX+nm]=HEAD%('\n'.join('public import '+i for i in imp),title,doc,NS)+('noncomputable section\n\n' if nc else '')+'\n'.join(body)+('\nend' if nc else '')+'\nend '+NS+'\nend\n'
def matrix(x,P,a,what,row):
    ws=widths(P);b=['/-- The widths of the stored coefficients of %s. -/\ndef width%s : List ℕ := %s\n'%(what,x,wrap(ls(map(str,ws))))]
    t=['/-- %s %d of %s. -/\ndef part%s%d : List Code := [\n  %s]\n'%(row,i,what,x,i,',\n  '.join('nil' if not any(c) else 'startUnpack %d width%s %d\n    %s'%(a,x,len(c),salt(pk(c,ws))) for c in q)) for i,q in enumerate(P)]
    h=next(i for i in range(len(t)) if sum(map(len,t[:i+1]))>sum(map(len,t))/2);doc='Integer data, read by the tests only. Each number is stored with 64 additional low bits, which are\nremoved by the shift; they only make the numbers easier to tell apart for the kernel.'
    mod(x+'0',['QED.Quadrature.RegularEndWiden'],TITLE+': '+what+', first part',doc,b+t[:h])
    mod(x+'1',['%s.%s%s0'%(MOD,PX,x)],TITLE+': '+what+', second part',doc,t[h:]+['/-- %s, by %ss. -/\ndef mat%s : List (List Code) := %s\n'%(what[0].upper()+what[1:],row.lower(),x,wrap(ls('part%s%d'%(x,i) for i in range(len(P)))))])
matrix('S',d['S'],d['a'],'the matrix S','Row');matrix('U',d['U'],d['u'],'the matrix U','Column')
tbl=lambda T:'[\n    '+',\n    '.join(wrap(ls(map(str,x)),'      ') for x in T)+']'
b=['/-- Column %d of the numerators of the system. -/\ndef partN%d : List Code := %s\n'%(j,j,wrap(ls(uni(c,d['b']) for c in q))) for j,q in enumerate(d['N'])]+['/-- The numerators of the system, by columns. -/\ndef matN : List (List Code) :=\n  %s\n'%wrap(ls('partN%d'%j for j in range(n)))]
F=[(k,num(d[k])) for k in ('n','w','a','b','u','p','r','k','g')]+[('S','matS'),('N','matN'),('U','matU'),('D',uni(d['D'],d['b'])),('kap',wrap(ls(map(num,d['kap'])),'    ')),('res','[\n    '+',\n    '.join(wrap(ls('⟨%d, %s, %s⟩'%(q[0],num(q[1]),num(q[2])) for q in x),'      ') for x in d['res'])+']'),('f',ls(map(str,d['f']))),('h',str(d['h'])),('tau',wrap(ls(map(num,d['tau'])),'    ')),('wt',wrap(ls(map(num,d['wt'])),'    '))]
for a_,e_ in (('nW','eW'),('nG','eG'),('nU','eU')):F+=[(a_,str(d[a_])),(e_,tbl(d[e_]))]
F+=[(k,num(d[k])) for k in ('tW','tG','tL','d','nD','eD','M','sq')]
b.append('/-- **The data of the end point.** -/\ndef data : Data where\n'+'\n'.join('  %s := %s'%x for x in F)+'\n')
mod('Data',['%s.%sS1'%(MOD,PX),'%s.%sU1'%(MOD,PX),'QED.Quadrature.RegularEndData'],TITLE+': the system and all tables','The order of the functions is the one of `Tele.comp`.',b)
us=sorted(r['num']);sc=r['sig'];b=[]
for m in us:
    b.append('/-- The weight with the number %d, multiplied by the common denominator. -/\ndef weight%d : Code :=\n  %s\n'%(m,m,uni([x*sc for x in r['num'][m]],r['a'])));ws=widths([[r['ser'][m]]])
    b.append('/-- The series of this weight. -/\ndef series%d : Code := startUnpack %d\n  %s %d\n  %s\n'%(m,r['bE'],wrap(ls(map(str,ws))),len(r['ser'][m]),salt(pk(r['ser'][m],ws))))
sh=r['shape']
b.append('/-- The rows of the forty integrands, multiplied by the common denominator. -/\ndef rows : List (List Code) := [\n  '+',\n  '.join('single %d %d weight%d'%(n,c,m) for c,m in sh)+']\n')
b.append('/-- The leading parts of the rows in the coordinates. -/\ndef leads : List (List Code) := [\n  '+',\n  '.join('products %d %d %d %d %d %d matU series%d'%(d['u'],r['bE'],r['b'],r['T'],n,c,m) for c,m in sh)+']\n')
b.append('/-- The bounds of the leading parts. -/\ndef leadBound : List (List ℕ) := %s\n'%tbl(r['eQ']));b.append('/-- The bounds of the remainders. -/\ndef restBound : List (List ℕ) := %s\n'%tbl(r['eE']))
assert min(r['tE'])>=0,r['tE']
b.append('/-- The norms of the leading parts. -/\ndef leadNorm : List ℕ := %s\n'%wrap(ls(map(str,r['tQ']))));b.append('/-- The norms of the remainders. -/\ndef restNorm : List ℕ := %s\n'%wrap(ls(map(str,r['tE']))))
G=[('rho',r['rho']),('pole',r['pole']),('K',1),('C',1),('T',r['T']),('g',r['g']),('a',r['a']),('b',r['b']),('R','[nth [] rows k]'),('D',uni(r['D'],r['a'])),('d',r['d']),('nD',r['nD']),('eD',r['eD']),('sig',num(sc)),('q','[nth [] leads k]'),('eQ','[nth [] leadBound k]'),('nE',r['nE']),('eE','[nth [] restBound k]'),('tQ','nth 0 leadNorm k'),('tE','nth 0 restNorm k')]
b.append('/-- **The row of the integrand with the number `k`.** -/\ndef rowData (k : ℕ) : RowData where\n'+'\n'.join('  %s := %s'%x for x in G)+'\n')
mod('Row',['%s.%sData'%(MOD,PX),'QED.Quadrature.RegularEndProduct','QED.Quadrature.RegularEndResult'],TITLE+': the rows of the integrands','Each row has one entry: one of the sixteen functions with one of the weights of the forms.',b)
PROF='set_option profiler true\nset_option profiler.threshold 5\n' if os.environ.get('PROF') else ''
def test(nm,imp,th):mod(nm,['%s.%s%s'%(MOD,PX,imp)],TITLE+': tests','Evaluated by the kernel.',([PROF] if PROF else [])+['/-- %s -/\ntheorem %s : %s = true := by\n  decide +kernel\n'%x for x in th],False)
test('One','Data',[('The system.','one','Data.block data.testOne 0 %d 0 %d'%(n,n))]);test('Two','Data',[('The inverse.','two','Data.block data.testTwo 0 %d 0 %d'%(n,n)),('The size of U.','three','Data.block data.testThree 0 %d 0 %d'%(n,n)),('The weights and the normal form.','matrix_rows','all data.testRow 0 %d'%n),('The denominator.','den','data.testD'),('The nilpotent matrix.','nil_','data.testNil')])
test('Four','Row',[('The rows of the integrands.','four','all (fun k => Data.block (data.testFour (rowData k)) 0 1 0 %d) 0 40'%n),('The constants of the rows.','norm','all (fun k => data.testNorm (rowData k)) 0 40')])
sp='start16_%d.pkl'%at
if os.path.exists(sp) and '--start' in sys.argv:
    q=pickle.load(open(sp,'rb'));files={};nm=lambda x:'⟨%s, 0, 0⟩'%num(x) if x>=0 else '⟨0, %s, 0⟩'%num(-x);iz=lambda x:num(x) if x>=0 else '-'+num(-x);L=q['lead'];col=lambda v,g:'[\n  '+',\n  '.join(map(g,v))+']'
    b=['/-- The start vector at `x = 1`, multiplied by `2 ^ %d`. -/\ndef startVector : List Num := %s\n'%(q['P'],col(q['z'],nm)),'/-- The bounds of its errors, multiplied by `2 ^ %d`. -/\ndef startError : List ℕ := %s\n'%(q['P'],col(q['delta'],num)),'/-- The forty integrals, multiplied by `2 ^ %d`. -/\ndef results : List Num := %s\n'%(q['Q'],col(q['A'],nm)),
     '/-- **The start vector.** -/\ndef startData : StartData where\n  P := %d\n  z := startVector\n  del := startError\n  tS := %d\n  tB := %d\n  Tt := %s\n  Lc := %s\n  Q := %d\n  A := []\n  lo := %d\n  top := %d\n'%(q['P'],q['tS'],q['tB'],num(q['Tt']),num(q['Lc']),q['Q'],q['lo'],q['top']),
     '/-- The integral with the number `k`. -/\ndef result (k : Fin 40) : List Num := [nth zero results k]\n','/-- The errors of the integrals are at most `2 ^ (-n)` for these numbers `n`. -/\ndef digits : List ℕ :=\n  %s\n'%wrap(ls(map(str,q['phi']))),'/-- The influence of the errors of the start vector is at most `2 ^ (-t)` for these numbers `t`. -/\ndef inputs : List ℕ :=\n  %s\n'%wrap(ls(map(str,q['tk']))),'/-- The number `t` for the integral with the number `k`. -/\ndef input (k : Fin 40) : ℕ := nth 0 inputs k\n','/-- The error of the integral with the number `k`. -/\ndef error (k : Fin 40) : ℚ := 1 / 2 ^ nth 0 digits k\n','/-- The row of the integrand with the number `k`. -/\ndef row (k : Fin 40) : RowData := rowData k\n',
     '/-- **The data of the leading terms.** -/\ndef leadData : LeadData where\n  T := %d\n  N := %s\n  pow := [\n    %s]\n  eqs := %s\n  K := %s\n  den := %s\n'%(L['T'],num(L['N']),',\n    '.join('['+',\n      '.join(wrap(ls(map(iz,x)),'        ') for x in m)+']' for m in L['pow']),ls('(%d, %d, %d)'%tuple(x) for x in (L['eqs'] if L['K'] else [])),'['+',\n    '.join(wrap(ls(map(iz,x)),'      ') for x in L['K'])+']',num(L['den']))]
    far=at==0
    if far:b+=['/-- The bound of the coordinates, relative to the weights. -/\ndef size : ℚ := %s\n'%fr(q['far']['B']),'/-- The error of the approximate coordinates, relative to the weights. -/\ndef coordError : ℚ := %s\n'%fr(q['far']['eps'])]
    mod('Start',['%s.%sRow'%(MOD,PX),'QED.FourLoop.SetTwoB.TwinSpaceStartAll']+(['QED.FourLoop.SetTwoB.TwinSpaceStartLog'] if far else []),TITLE+': the start vector, the integrals and the leading terms','The numbers `z` and `results` are approximate; the tests use only the stated errors.',b)
    FQ='forall k : Fin 40'.replace('forall','∀');S_='∀ i : Fin data.n'
    test('Value0','Start',[('The start vector.','start','all (fun k => data.testStart (rowData k)\n    { startData with A := [nth zero results k] }) 0 40'),('The integrals with the numbers 0 to 19.','value0','all (fun k => data.testValue (rowData k)\n    { startData with A := [nth zero results k] }) 0 20')]);test('Value1','Start',[('The integrals with the numbers 20 to 39.','value1','all (fun k => data.testValue (rowData k)\n    { startData with A := [nth zero results k] }) 20 20')])
    for h_ in (0,1):test('Error%d'%h_,'Start',[('The influence of the errors of the start vector, numbers %d to %d.'%(20*h_,20*h_+19),'error%d'%h_,'all (fun k => data.testError (rowData k)\n    { startData with A := [nth zero results k] } (nth 0 inputs k)) %d 20'%(20*h_))])
    D_,R_=('farDen','farRowNum k') if far else ('nearDen','fun j => nearNum (16 + k) j')
    test('System','Start',[('The system.','system','data.testSystem %s %s'%(D_,'farNum' if far else 'nearNum')),('The rows.','list','(List.finRange 40).all fun k : Fin 40 =>\n    data.testList (row k) %s (%s)'%(D_,R_))])
    test('Lead','Start',[('The powers of the nilpotent matrix.','pow','data.testPow leadData')]+([('The equations.','equations','all (fun t => data.testEq\n    (QED.Quadrature.RegularEnd.Check.Data.eqn leadData t)) 0 %d'%n),('The left inverse.','inverse','all (fun i => data.testInv leadData i) 0 %d'%n)] if far else [('The equations of the leading terms.','equations','all (fun k => data.testEq (nth 0 [0, 5, 6, 7, 8, 9] k, data.h, 0)) 0 6'),('The equation of the coefficient of the square.','square','data.testEq (4, data.h + 4, 0)'),('The equation of the coefficient with the logarithm.','logarithm','data.testEq (4, data.h + 4, 1)')]))
    P_=(['theorem data_n : data.n = 16 := rfl','','/-- All tests of the matrices. -/','theorem passed : Passed data where','  width := by decide +kernel','  one := fun _ hi _ hj => all_sound (all_sound one (Nat.zero_le _) (by simpa [data_n] using hi)) (Nat.zero_le _) (by simpa [data_n] using hj)','  two := fun _ hi _ hj => all_sound (all_sound two (Nat.zero_le _) (by simpa [data_n] using hi)) (Nat.zero_le _) (by simpa [data_n] using hj)','  three := fun _ hi _ hj => all_sound (all_sound three (Nat.zero_le _) (by simpa [data_n] using hi)) (Nat.zero_le _) (by simpa [data_n] using hj)','  row := fun _ hi => all_sound matrix_rows (Nat.zero_le _) (by simpa [data_n] using hi)','  den := den','  nil := nil_','',
     '/-- All tests of the row with the number `k`. -/','theorem passed_row (k : Fin 40) : PassedRow data (row k) where','  four := fun _ hi _ hj => all_sound (all_sound (all_sound four (Nat.zero_le _) (by simp)) (Nat.zero_le _) hi) (Nat.zero_le _) (by simpa [data_n] using hj)','  norm := all_sound norm (Nat.zero_le _) (by simp)','',
     'theorem value (k : Fin 40) : data.testValue (row k) (withResult startData (result k)) = true := by','  rcases lt_or_ge k.1 20 with h | h','  · exact all_sound value0 (Nat.zero_le _) (by simpa using h)','  · exact all_sound value1 h (by simp)','',
     'theorem error_input (k : Fin 40) :','    data.testError (row k) (withResult startData (result k)) (input k) = true := by','  rcases lt_or_ge k.1 20 with h | h','  · exact all_sound error0 (Nat.zero_le _) (by simpa using h)','  · exact all_sound error1 h (by simp)','',
     '/-- The inequalities of the rows. -/','theorem bound :','    ∀ k, RowTest data (row k) (withResult startData (result k)) (input k) (error k) := by','  decide +kernel',''])
    com=['  passed := passed','  system := system','  order := by decide +kernel','  exp_mu := by decide +kernel','  exp_T := by decide +kernel','  row := passed_row','  list := fun k => List.all_eq_true.mp list k (List.mem_finRange k)','  rho := fun _ => rfl','  start := fun k => all_sound start (Nat.zero_le _) (by simp)','  value := value','  error := error_input','  bound := bound']
    if far:P_+=['/-- All tests of the leading terms. -/','theorem passed_lead : PassedLead data leadData where','  pow := pow','  eq := fun _ hi => all_sound equations (Nat.zero_le _) (by simpa [data_n] using hi)','  inv := fun _ hi => all_sound inverse (Nat.zero_le _) (by simpa [data_n] using hi)','  den := by decide +kernel','','/-- **The end at infinity**: all finite tests and inequalities. -/','theorem far : FarEnd Log.sharp data startData leadData row result size coordError input error where','  number := rfl','  one := rfl']+com+['  lead := passed_lead','  range := by decide +kernel','  exp_eq := by decide +kernel','  size := by decide +kernel','  size_nonneg := by decide +kernel','  small := by decide +kernel','  near := by decide +kernel','  vector := by decide +kernel','']
    else:P_+=['/-- **The end `t = s`**: all finite tests and inequalities. -/','theorem near : NearEnd data startData leadData row result input error where','  number := rfl','  zero := rfl']+com+['  pow := pow','  eqs := by decide +kernel','  eq₀ := square','  eq₁ := logarithm','']
    P_=[x if len(x)<=100 else x.replace(' := fun',' := by\n    exact fun',1).replace(' => all_sound (all_sound (all_sound',' =>\n      all_sound (all_sound (all_sound',1).replace(' => all_sound (all_sound',' =>\n      all_sound (all_sound',1) for x in P_]
    P_=[x.replace(' := by\n    exact fun',' :=\n    fun') for x in P_]
    P_=['\n'.join(l if len(l)<=100 else l.replace(' (Nat.zero_le _) (by simpa [data_n] using hj)','\n        (Nat.zero_le _) (by simpa [data_n] using hj)') for l in x.split('\n')) for x in P_]
    P_=['open QED.Quadrature.RegularEnd.Check.Data (Passed PassedRow PassedLead)','']+P_
    mod('End',['%s.%s%s'%(MOD,PX,x) for x in ('One','Two','Four','Value0','Value1','Error0','Error1','System','Lead')],TITLE+': all tests','The finite tests in the form which `start_values` uses.',P_,False)
os.makedirs(O,exist_ok=True)
for f,s in files.items():open(O+'/'+f+'.lean','w').write(s)
print({f:round(len(s.encode())/1e6,3) for f,s in files.items()},'total %.2f MB'%sum(len(s.encode())/1e6 for s in files.values()))
