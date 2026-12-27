"""Reductions of single labels of one pair: one matrix and one certificate for each label.

usage: rows.py TAG GROUP     for example a0 G1; writes OUT/RowsTAG/GROUP
Which relations are used is read from the files of the group in the repository. (They come from
searches with lap3.cpp for each group.) The exact solution, the poles and the checks are computed
from them again.
"""
import json,os,pickle,re,shutil,subprocess,sys,textwrap
import paths
if ' '.join(sys.argv[1:3]) in ('c0 G8','c1 G5'):os.environ.update(PAY='200',THREE='1')     # the two largest
import cut,group
from cut import HEAD
from sympy import symbols,factor_list,Poly,discriminant,Rational,real_roots
tag,gname=sys.argv[1:3]; f,ph=tag[0],int(tag[1]); k=3*'abcdghij'.index(f)+ph; P=3
base=f'QED.FourLoop.SetThree.Num.Rows{tag.upper()}'; ns=f'{base}.{gname}'; out=str(paths.OUT/f'Rows{tag.upper()}'/gname)
# ---- which labels, to which order, by which relations: read from the files of the group
src=paths.SRC/f'Rows{tag.upper()}'/gname
data=''.join((src/x).read_text() for x in sorted(os.listdir(src)) if re.fullmatch(r'Data\d*\.lean',x))
name=lambda n:''.join(str(x) if x>=0 else f'm{-x}' for x in n)
part=lambda a:' '.join(re.search(r'def '+a+r' : List [^\n]*? := (\[.*?\])\n\n',data+'\n\n',re.S)[1].split())
labels=eval(part('labels'))
w=[int(re.search(r'theorem row : BigO (?:\{.*?\}|∅) (\d+) fun',(src/f'L{name(n)}.lean').read_text())[1]) for n in labels]
shift={o:s for o,s,_ in eval(part('rels').replace('⟨','(').replace('⟩',')')) if any(s)}
eq=[];sy=[];low36=16**9
for d in re.findall(r'^def k_\d+ : Tree := (.*)$',data,re.M):
    for x in (int(x,0) for t in re.findall(r'\((?:t8|leaf) ([\dx a-f]+)\)',d) for x in t.split()):
        n=[(x>>4*i&15)-6 for i in range(9)];o=x//low36
        if o>=14:sy.append(n+[a+b for a,b in zip(n,shift[o])])       # two equal integrals
        elif o>=2:eq.append(n+[o-2])                                  # an integration by parts
def seed(l):                                                         # the order of the elimination in lap3.cpp
    n=l[:9];s=[i for i in range(9) if n[i]>0]
    return len(s),sum(1<<i for i in s),sum(abs(x) for x in n)-len(s),-sum(min(x,0) for x in n),[-x for x in n],l[9:]
eq.sort(key=seed);sy.sort(key=seed)
rel=paths.IBP/f'{tag}_{gname}';sol=paths.SOL/f'{tag}_{gname}';sol.mkdir(exist_ok=True)
for e,L in (('.eq',eq),('.sym',sy)):open(f'{rel}{e}','w').write(''.join(' '.join(map(str,l))+'\n' for l in L))
json.dump(labels,open(f'{rel}.json','w'))
if not (paths.IBP/(tag+'.in')).exists():subprocess.run([sys.executable,str(paths.HERE/'relations.py'),f,str(ph)],check=True)
shutil.copyfile(paths.IBP/(tag+'.in'),f'{rel}.in')
env={**os.environ,'MASTERS':{'a1':'121110110','c1':'121111110,120111020,110111020'}.get(tag,'')}
subprocess.run([sys.executable,str(paths.HERE/'reduce_labels.py'),str(rel),'14',str(sol),f'{rel}.json'],check=True,env=env)
D=[pickle.load(open(sol/(''.join(map(str,n))+'.pkl'),'rb')) for n in labels]
# the sign of a solution is free: it is chosen as in the repository
for d,n in zip(D,labels):
    i,j,_,c=map(lambda x:int(x,0),re.search(r'def q0? : Poly3 := \[\((\d+), (\d+), (\d+), (-?\w+)\)',(src/f'L{name(n)}.lean').read_text()).groups())
    if (d['q'][i,j]<0)!=(c<0):
        neg=lambda p:{m:-x for m,x in p.items()}
        d['q']=neg(d['q'])
        for v in ('M','Y'):d[v]={k:(neg(y),(e,-g,b)) for k,(y,(e,g,b)) in d[v].items()}
Es=[d['r']+P+x for d,x in zip(D,w)]
G=group.Group(D,str(paths.IBP/(tag+'.in')),Es)
os.makedirs(out,exist_ok=True)
for x in os.listdir(out): os.remove(out+'/'+x)
wrap=lambda t,i,j=2:'\n'.join(textwrap.wrap(t.replace('by decide +kernel','by~decide~+kernel'),98,initial_indent=' '*i,subsequent_indent=' '*(i+j),break_long_words=False,break_on_hyphens=False)).replace('~',' ')
OP='QED.Algebra.CompactCert QED.Algebra.CompactCert.Tree'
total=0
def module(fn,imps,title,text,body,opens,nc=False,sub=''):
    global total
    n1=ns+sub
    t=HEAD+'module\n\n'+'\n'.join('public import '+i for i in imps)+f'\n\n/-!\n# {title}\n\n{textwrap.fill(text,100)}\n-/\n\n@[expose] public section\n\n'
    if nc: t+=f'namespace {n1}\n\nnoncomputable section\n\nopen {opens}\n\n{body}\n\nend\n\nend {n1}\n'
    else: t+=f'open {opens}\n\nnamespace {n1}\n\n{body}\n\nend {n1}\n'
    open(f'{out}/{fn}.lean','w').write(t); n=t.count('\n'); assert n<=1500,(fn,n)
    lg=[i+1 for i,l in enumerate(t.split('\n')) if len(l)>100 and not l.startswith(('def ','  ⟨')) and 'Poly3' not in l]
    b=len(t.encode()); total+=b; print(fn,round(b/1e6,3),'MB lines',n,('long lines',lg[:5]) if lg else '')
join=lambda b:'\n'.join(b).replace('\n/-- ','\n\n/-- ')
# ---- moves, symmetries, zeros
ld=str(paths.RAW/f'{tag}_{gname}.link'); L0=[x for x in G.matrix() if re.match(r'def (rels|zeros|k_\d+) ',x)]
open(ld,'w').write('\n\n'.join(L0)+'\n\n')
r=subprocess.run([sys.executable,str(paths.HERE/'link_emit.py'),ld,f,str(ph),out,ns],check=True,capture_output=True,text=True)
print(r.stdout.strip()[-400:])
G.zs=list(map(int,open(ld+'.zeros').read().split())); total+=os.path.getsize(out+'/Link.lean')
# ---- the matrix
nT,nM,R=G.nT,G.nM,G.R; fam=f'the sector `{k}` (`f3{f}` with the photon `{ph}` massive)'
L=[l if l.startswith('def k_') else cut.hexa(l) for l in G.matrix()]
lst=lambda n:'['+', '.join(map(str,n))+']'
L=[f'/-- The labels which are reduced. -/\n'+cut.short('def labels : List (List Int) := ',[lst(n) for n in G.labels])]+L
gs=[[]];n=0;SIZE=10**6
for l in L:
    if n and n+len(l)>SIZE and not gs[-1][-1].startswith('/--'):gs.append([]);n=0
    gs[-1].append(l);n+=len(l.encode())+1
prev='QED.Algebra.CompactCert.'+('Unpack' if group.THREE else 'Core')
for i,g in enumerate(gs):
    fn='Data' if i==len(gs)-1 else f'Data{i+1}'
    module(fn,[prev],'Relations for labels of '+(fam if tag=='c1' and not group.THREE else f'the sector `{k}`')+': the matrix'+(f', part {i+1} of {len(gs)}' if len(gs)>1 else ''),
      'Generated file. Relations between the values of labels, for the reductions of the labels in the list `labels`. The data are read by the functions of `QED.Algebra.CompactCert.Core`.',join(g),OP,nc=True); prev=f'{ns}.{fn}'
module('Matrix',[ns+'.Data'],f'Relations for labels of {fam}: checks of the matrix','Generated file. The theorems are proved by evaluation in the kernel.',
f'''theorem small : smallCut ⟨64, 48, 2, 1, 1⟩ {G.m} 9 rels codes rows [] 0 {nT} {nM} {R} = true := by
  decide +kernel

theorem link : (colsOf layers rest).all (linkCol 9 (units 9 ++ rels) zeros (rows.get fun k => k)
    (codes.get fun a => a) {R}) = true := by
  decide +kernel

theorem count_cols : (colsOf layers rest).sum cLen = {G.n} := by
  decide +kernel

theorem count_rows : rows.sum (kept 9 (units 9 ++ rels) zeros) = {G.n} := by
  decide +kernel

theorem labels_ok : sortedL (CompactCert.labels (colsOf layers rest)) 0 = true := by
  decide +kernel''','QED.Algebra QED.Algebra.CompactCert QED.Algebra.CompactCert.Tree')
PC=' by\n  decide +kernel'
if group.THREE:                                     # the affine forms with d, as a bit mask; also all bits behind the end of the table
    Y=sum(1<<i for i,c in enumerate(G.codes) if (c>>32&65535)!=32768)     # the codes of the form; c1 G5 also has the bits after the last code
    Y=f'{Y})' if tag=='c0' else f'{Y|(1<<256)-(1<<len(G.codes)):#x})\n   ';PC=f'\n  poleCols_of_mask (m := {Y} (by decide +kernel) (by decide +kernel)'
module('Checks',['QED.DimReg.GaussCert.CutPoleMask']*group.THREE+[ns+'.Data',ns+'.Link','QED.FourLoop.SetThree.Num.CutRow','QED.FourLoop.SetThree.Num.Exist',f'QED.FourLoop.SetThree.Num.PoleAll.Sector{k}'],'The rows of the matrix are relations between the values of the sector',
f'Generated file. Finite checks, by evaluation in the kernel: the templates are moves of the loop momenta or symmetries, the rows lie in the sector {k}, the listed zeros are vanishing sectors, and the labels of the columns have poles of order at most {P} at `d = 4`.',
f'''theorem small_shift : smallOk ⟨64, 48, 2, 1, 1⟩ {G.m} 9 (rels.map shiftTerm) codes rows [] 0 255 0 {nT}
    {nM} {R} = true := by
  decide +kernel

theorem moves_ok : moves.all (relOk prob {k} (rels.map shiftTerm)) = true := by
  decide +kernel

theorem syms_ok : syms.all (symOk prob {k} (rels.map shiftTerm)) = true := by
  decide +kernel

theorem rows_ok : rows.all (rowOk (prob.sec {k}).N moves syms) = true := by
  decide +kernel

theorem zeros_ok : zeroOk prob {k} zers zeros = true := by
  decide +kernel

/-- The values of the sector satisfy the relations of the rows. -/
theorem solves (d t : ℝ) (hd : 0 < d) (hd' : Irr d) (ht : 0 < t) :
    Solves rels zeros rows {nT+nM} {R} (secVal prob d t {k}) (t : ℂ) ((d : ℂ) - 4) 1 :=
  solves_sector_cut (T := {nT}) (M := {nM}) hd hd' ht.le ((fams {k} (by norm_num)).fine hd' ht) rfl
    (by norm_num) small_shift moves_ok syms_ok rows_ok zeros_ok 1

/-- The check that a label is in the table of poles, with an order at most {P}. -/
noncomputable def pole (κ : ℕ) : Bool := faces{k}.bound {k} κ {P}

theorem pole_sound (T₀ : ℝ) (h0 : 0 < T₀) (κ : ℕ) (h : pole κ = true) :
    prob.PoleAt (toFour ×ˢ 𝓝 T₀) {P} κ :=
  isBigO{k} h nhdsWithin_le_nhds (toFour_dims.mono fun _ => irr_of_dims) h0

theorem cols_pole : poleCols codes pole {k} (colsOf layers rest) = true :={PC}

theorem labels_pole : poleTgt pole {k} (labels.map fun u => (u, []))
    (labels.map (packLab {k})) = true := by
  decide +kernel''','Filter Topology\nopen QED.Algebra.CompactCert QED.DimReg.GaussCert QED.FourLoop.SetThree.Num.PoleAll\nopen QED.DimReg.TwoLoopSESector (Irr)')
# ---- the labels
x=symbols('x')
def txt(g,v):
    t=''
    for (i,),c in Poly(g,x).terms():
        m='' if i==0 else v if i==1 else f'{v} ^ {i}';a=abs(int(c));b=str(a) if not m else m if a==1 else f'{a} * {m}'
        t+=(('-' if c<0 else '') if not t else (' - ' if c<0 else ' + '))+b
    return t
pw=lambda g,n,v:(f'({txt(g,v)})' if txt(g,v)!=v else v)+(f' ^ {n}' if n>1 else '')
def lowest(t):
    """the lowest coefficient of q, factored; its positive zeros; the proof that it does not vanish elsewhere"""
    lead=sorted((i,c) for (i,j),c in t.q.items() if j==t.r)
    c0,fs=factor_list(sum(c*x**i for i,c in lead));fs.sort(key=lambda u:(Poly(u[0],x).degree(),str(u[0])))
    prod=lambda v:' * '.join([f'({c0})' if c0<0 else str(c0)]+[pw(g,n,v) for g,n in fs])
    bad=[];pre=[];prf=[]
    for i,(g,n) in enumerate(fs):
        a=[int(c) for c in Poly(g,x).all_coeffs()];pos=[z for z in real_roots(Poly(g,x)) if z>0]
        if len(a)==2 and pos:
            z=Rational(-a[1],a[0]);bad.append((z,str(z.p) if z.q==1 else f'{z.p} / {z.q}'))
            pre.append(f'have h{i} : {txt(g,"T₀")} ≠ 0 := fun h => hb (by\n    rw [show T₀ = {bad[-1][1]} by linarith]; simp)')
        elif not pos and all(c>=0 for c in a):pre.append(f'have h{i} : {txt(g,"T₀")} ≠ 0 := by positivity')
        elif not pos:pre.append(f'have h{i} : {txt(g,"T₀")} ≠ 0 := by\n    nlinarith [sq_nonneg (T₀ - 1), sq_nonneg (T₀ - 2)]')
        elif len(a)==3 and len(pos)==1:
            # irrational zero (-b + sqrt D)/(2a), a > 0, the other zero is negative
            A,B,CC=a;Dd=B*B-4*A*CC;assert A>0 and CC<0;z=f'(√{Dd} - {B}) / {2*A}' if B>0 else f'(√{Dd} + {-B}) / {2*A}';bad.append((pos[0],z))
            pre.append(f'have h{i} : {txt(g,"T₀")} ≠ 0 := fun h => hb (by\n    have hs : √{Dd} ^ 2 = {Dd} := Real.sq_sqrt (by norm_num)\n    have hs0 := Real.sqrt_nonneg {Dd}\n    have h2 : ({2*A} * T₀ + {B} - √{Dd}) * ({2*A} * T₀ + {B} + √{Dd}) = 0 := by linear_combination {4*A} * h - hs\n    rw [show T₀ = {z} by\n      rcases mul_eq_zero.1 h2 with h3 | h3 <;> nlinarith]; simp)')
        else:raise Exception(f'zeros of {g}')
        prf.append(f'pow_ne_zero {n} h{i}' if n>1 else f'h{i}')
    bad=[t for _,t in sorted(dict((b,a) for a,b in bad).items() and [(a,b) for a,b in bad],key=lambda u:float(u[0]))]
    e='hc'
    for p in prf:e=f'mul_ne_zero ({e}) ({p})' if ' ' in e and ' ' in p else f'mul_ne_zero ({e}) {p}' if ' ' in e else f'mul_ne_zero {e} ({p})' if ' ' in p else f'mul_ne_zero {e} {p}'
    return lead,c0,prod,bad,pre,e
def DOC(kn,wt):
    s=f'/-- **The value of the label `{kn}` for `d → 4`**, as a combination of the values of the masters: the difference is at most a constant times `(d - 4) ^ {wt}`, locally uniformly for `T > 0` outside the listed points. -/'
    if tag=='c1' and not group.THREE:                                # other line breaks in the first files
        for a in (' as a comb',' masters:',' outside'):s=s.replace(a,'\n'+a[1:])
        return s
    return textwrap.fill(s.replace(', ','~'),91).replace('~',', ')
for t,wt in zip(G.t,w):
    L=t.data(G);lead,c0,prod,bad,pre,e=lowest(t);kn=lst(t.label);sg=1 if sum(t.label)%2==0 else -1
    BS='{'+', '.join(bad)+'}' if bad else '∅';split=t.gb>0.13 and G.halves>1 and (tag,gname)!=('c0','G8')     # c0 G8: one theorem was enough
    side1=f'''sideCut box 9 1 (rows.get fun k => k) v
        (q.at2 box.W (str1 box.W box.D) (str2 box.W box.D box.E)) q.norm {t.da} target 0'''
    side2='packOk 9 0 (rows.get fun k => k) v masters target.length'
    if split and G.halves==3:ar=f'''theorem arith₁ : arithOkC box.cut codes first anch layers rest₁ {R} (fun v =>
      {side1}) = true := by
  decide +kernel

theorem arith₂ : arithOkC box.cut codes first anch layers rest₂ {R} (fun _ => true) = true := by
  decide +kernel

theorem arith₃ : arithOkC box.cut codes first anch layers rest₃ {R} (fun v =>
      {side2}) = true := by
  decide +kernel

theorem arith₂₃ : arithOkC box.cut codes first anch layers (.node {G.mid} rest₂ rest₃) {R} (fun v =>
      {side2}) = true := by
  have h := arithOkC_join (m := {G.mid}) arith₂ arith₃
  simpa only [Bool.true_and] using h

theorem arith : arithOkC box.cut codes first anch layers rest {R} (fun v =>
      {side1} &&
      {side2}) = true :=
  arithOkC_join arith₁ arith₂₃'''
    elif split:ar=f'''theorem arith₁ : arithOkC box.cut codes first anch layers rest₁ {R} (fun v =>
      {side1}) = true := by
  decide +kernel

theorem arith₂ : arithOkC box.cut codes first anch layers rest₂ {R} (fun v =>
      {side2}) = true := by
  decide +kernel

theorem arith : arithOkC box.cut codes first anch layers rest {R} (fun v =>
      {side1} &&
      {side2}) = true :=
  arithOkC_join arith₁ arith₂'''
    else:ar=f'''theorem arith : arithOkC box.cut codes first anch layers rest {R} (fun v =>
      {side1} &&
      {side2}) = true := by
  decide +kernel'''
    b0='hb' if any('hb' in p for p in pre) else '_'
    body=join(L)+f'''

{ar}

/-- The checks of the certificate. -/
theorem checks : CutChecks box {G.m} 9 rels zeros codes rows first anch layers rest q {t.da} target
    masters.length {R} {G.n} fun v => {side2} :=
  ⟨smallCut_box small (by decide +kernel), arith, link, count_cols, count_rows, labels_ok⟩

theorem q_low : q.low {t.r} = [] := by
  decide +kernel

/-- The terms of `q` of lowest order in `d - 4`. -/
theorem q_lead (T : ℝ) : (q.high {t.r}).eval T 0 1 =
{wrap(prod("T")+" := by",4)}
{wrap('rw [eval_lead (l := ['+', '.join(f'({i}, 0, 0, {c})' for i,c in lead)+']) (by decide +kernel)]',2)}
  simp only [Poly3.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem q_ne (T₀ : ℝ) ({'h0' if any('positivity' in p for p in pre) or prod('x').count('x') else '_'} : 0 < T₀) ({b0} : T₀ ∉ ({BS} : Finset ℝ)) :
    (q.high {t.r}).eval T₀ 0 1 ≠ 0 := by
  have hc : ({c0} : ℝ) ≠ 0 := by norm_num
{chr(10).join('  '+p for p in pre)}
  rw [q_lead]
{wrap('exact '+e,2,2)}

{DOC(kn,wt)}
theorem row : BigO {BS} {wt} fun d T =>
    labelVal prob d T (packLab {k} {kn}) -
      (rightComb box q (powSign {kn}) {k} masters).val prob d T :=
  bigO_row (ns := labels) (j := {t.j}) (r := {t.r}) (p := {P}) (m := {wt}) rfl checks rfl rfl solves
    (by decide +kernel) pole_sound cols_pole labels_pole q_low q_ne rfl'''
    module('L'+t.name,[ns+'.Matrix',ns+'.Checks'],f'The value of a label of {fam}',
      f'Generated file. The label `{kn}` in terms of master integrals, modulo `(d - 4) ^ {t.E}` for the numerators. The common denominator `q` has a zero of order {t.r} at `d = 4`. The variables of all polynomials are the squared mass `T` and `d - 4`.',
      body,'QED.Algebra.CompactCert QED.Algebra.CompactCert.Tree\nopen QED.DimReg.GaussCert QED.FourLoop.SetThree.Num',nc=True,sub='.L'+t.name)
print(tag,gname,'labels',nT,'entries',G.n,'MB',total/1e6)
