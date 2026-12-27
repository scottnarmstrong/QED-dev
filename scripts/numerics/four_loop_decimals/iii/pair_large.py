"""The Lean files of a large pair, from its exact solution, split into several files.

usage: pair_large.py TAG     reads sol/TAG.sol and ibp/TAG.in, writes OUT/CutTAG
  Data1.lean .. Data.lean    data, at most SIZE bytes each
  Link.lean                  moves, symmetries, vanishing sectors
  Arith1.lean, Arith2.lean   checks of the arithmetic; for c0, c1, d2 also Arith3.lean
  Matrix.lean, Checks.lean, Reduction.lean
"""
import os, pickle, re, subprocess, sys
import paths
if sys.argv[1] in ('c0','c1','d2'):os.environ.update(PAY='200',THREE='1')     # the three largest
import cut
THREE=cut.THREE
tag=sys.argv[1]; f,q=tag[0],int(tag[1]); k=3*'abcdghij'.index(f)+q; name='Cut'+tag.upper()
SIZE=10**6
sol=str(paths.SOL/(tag+'.sol'))
out=str(paths.OUT/name); os.makedirs(out,exist_ok=True)
D=pickle.load(open(sol,'rb')); r=min(m[1] for m in D['q']); del D
E=r+4                                 # order of q in d - 4, poles of order 3, and one
C=cut.CutCert(sol,str(paths.IBP/(tag+'.in')),E)
ns='QED.FourLoop.SetThree.Num.'+name
pickle.dump(dict(E=E,r=r,codes=C.codes,layers=C.layers,rest=C.rest,q=C.q,tg=C.tg,n=C.n,kept=C.kept,nT=C.nT,nM=C.nM,rows=len(C.rows)),open(paths.RAW/(tag+'.cut.pkl'),'wb'))
# ---- link data: decimal file with templates, zeros and rows only
ld=str(paths.RAW/(tag+'.link'))
L0=cut.emit(C,'packed',plain=True)[0]
open(ld,'w').write('\n\n'.join(l for l in L0 if re.match(r'def (rels|zeros|k_\d+) ',l))+'\n\n')
subprocess.run([sys.executable,str(paths.HERE/'link_emit.py'),ld,f,str(q),out,ns],check=True)
C.zs=list(map(int,open(ld+'.zeros').read().split()))
# ---- data
cut.RNG=__import__('random').Random(1)
L,A,B,args,R=cut.emit(C,'packed',plain=False)
OLD=[x for x in os.listdir(out) if re.fullmatch(r'(Data\d*|Arith\d*|Matrix|Checks|Reduction)\.lean',x)]
for x in OLD: os.remove(out+'/'+x)
def brk(l):
    if len(l)<=100: return l
    if l.startswith('# '): return l.replace(' with the photon `',', photon `').replace(' massive,',',')
    if l.endswith(' = true := by'): return l[:-13]+' =\n    true := by'
    i=l.rfind(' ',0,99); return l[:i]+'\n    '+l[i+1:].lstrip()
def module(fn,imps,title,text,body,opens,nc=True):
    t=cut.HEAD+'module\n\n'+'\n'.join('public import '+i for i in imps)+f'\n\n/-!\n# {title}\n\n{text}\n-/\n\n@[expose] public section\n\n'
    if nc: t+=f'namespace {ns}\n\nnoncomputable section\n\nopen {opens}\n\n{body}\n\nend\n\nend {ns}\n'
    else: t+=f'open {opens}\n\nnamespace {ns}\n\n{body}\n\nend {ns}\n'
    if THREE and fn[:5] in ('Arith','Matri'):
        t='\n'.join(brk(l) for l in t.split('\n'))
        assert max(map(len,t.split('\n')))<=100,fn
    open(f'{out}/{fn}.lean','w').write(t)
    n=t.count('\n'); assert n<=1500,(fn,n)
    print(fn,round(len(t.encode())/1e6,3),'MB lines',n)
join=lambda b:'\n'.join(b).replace('\n/-- ','\n\n/-- ')
OP='QED.Algebra.CompactCert QED.Algebra.CompactCert.Tree'
gs=[[]];n=0
for l in L:
    if n and n+len(l)>SIZE and not gs[-1][-1].startswith('/--'):gs.append([]);n=0
    gs[-1].append(l);n+=len(l.encode())+1
fam=f'`f3{f}` with the photon `{q}` massive, modulo `(d - 4) ^ {E}`'
prev='QED.Algebra.CompactCert.'+('Unpack' if THREE else 'Core')
for i,g in enumerate(gs):
    fn='Data' if i==len(gs)-1 else f'Data{i+1}'
    module(fn,[prev],f'The certificate of {fam}: data, part {i+1} of {len(gs)}',
        'Generated file. The data are read by the functions of `QED.Algebra.CompactCert.Core`.',join(g),OP); prev=ns+'.'+fn
GEN='Generated file. The theorem is proved by evaluation in the kernel.'
GENS='Generated file. The theorems are proved by evaluation in the kernel.'
module('Arith1',[ns+'.Data'],f'The certificate of {fam}: arithmetic, '+('the target' if THREE else 'first part'),GEN,A[1],OP)
module('Arith2',[ns+'.Data'],f'The certificate of {fam}: arithmetic, second part',GEN,A[2],OP)
if THREE:module('Arith3',[ns+'.Data'],f'The certificate of {fam}: arithmetic, third part',GEN,A[3],OP)
module('Matrix',[ns+'.Data'],f'The certificate of {fam}: the matrix',GENS,'\n\n'.join(A[:1]+B),OP)
MID=THREE and re.search(r'def rest : Tree := node \d+ rest₁ \(node (\d+) ','\n'.join(L))[1]
JOIN=f'''/-- The second and the third part of the arithmetic check together. -/
theorem arith : arithOkC box.cut codes first anch layers (.node {MID} rest₂ rest₃) {R} (fun v =>
    packOk 9 0 (rows.get fun k => k) v masters target.length) = true := by
  have h := arithOkC_join (m := {MID}) arith₂ arith₃
  simpa only [Bool.true_and] using h

''' if THREE else ''
m,da=re.search(r'smallCut box (\d+) 9 rels codes rows q (\d+) ',A[0]).groups()
module('Checks',[ns+'.Data',ns+'.Link'],'The rows of the certificate are relations between the values of the sector',
'''Finite checks, by evaluation in the kernel: the templates are moves of the loop momenta or
symmetries, the rows lie in the sector, and the listed zeros are vanishing sectors.''',f'''theorem small_shift : smallOk box {m} 9 (rels.map shiftTerm) codes rows q {da} 255 0 target.length
    masters.length {R} = true := by
  decide +kernel

theorem moves_ok : moves.all (relOk prob {k} (rels.map shiftTerm)) = true := by
  decide +kernel

theorem syms_ok : syms.all (symOk prob {k} (rels.map shiftTerm)) = true := by
  decide +kernel

theorem rows_ok : rows.all (rowOk (prob.sec {k}).N moves syms) = true := by
  decide +kernel

theorem zeros_ok : zeroOk prob {k} zers zeros = true := by
  decide +kernel''','QED.Algebra.CompactCert QED.DimReg.GaussCert',nc=False)
module('Reduction',[ns+'.'+x for x in (['Arith1','Arith2']+['Arith3']*THREE+['Matrix','Checks'])]+['QED.FourLoop.SetThree.Num.Exist','QED.Algebra.CompactCert.Cut'],
f'The reduction of the family {fam}',f'''`reduction`: a combination of values of labels of the sector `{k}`, times the polynomial `q`, is a
combination of the values of the masters, up to `(d - 4) ^ {E}` times an explicit combination of
values. It holds for all irrational `d > 0` and all `t > 0`. The variables of all polynomials are
the squared mass `t` and `d - 4`. The values carry the sign `(-1) ^ (sum of the powers)`
(`secVal`).''',f'''{JOIN}/-- The checks of the certificate. -/
theorem checks : CutChecks {args} :=
  ⟨small, arithOkC_join arith₁ {'arith' if THREE else 'arith₂'}, link, count_cols, count_rows, labels_ok⟩

/-- The values of the sector satisfy the relations of the rows. -/
theorem solves {{d t : ℝ}} (hd : 0 < d) (hd' : Irr d) (ht : 0 < t) (z : ℂ) :
    Solves rels zeros rows (target.length + masters.length) {R} (secVal prob d t {k}) (t : ℂ)
      ((d : ℂ) - 4) z :=
  solves_sector_cut hd hd' ht.le ((fams {k} (by norm_num)).fine hd' ht) rfl (by norm_num) small_shift
    moves_ok syms_ok rows_ok zeros_ok z

/-- **The reduction modulo `(d - 4) ^ {E}`.** The multipliers `v` do not depend on `d` and `t`. -/
theorem reduction : ∃ v : ℕ → ℕ, ∀ d t : ℝ, 0 < d → Irr d → 0 < t →
    q.eval (t : ℂ) (d - 4) 1 * (target.map fun u => u.2.eval (t : ℂ) (d - 4) 1 *
        secVal prob d t {k} (vec 9 u.1)).sum -
      (masters.map fun u => box.val u.2 (t : ℂ) (d - 4) 1 *
        secVal prob d t {k} (vec 9 u.1)).sum =
      ((d : ℂ) - 4) ^ {E} * cutRem box 9 codes (colsOf layers rest).toList q target v
        (secVal prob d t {k}) (t : ℂ) (d - 4) 1 := by
  obtain ⟨v, h⟩ := checks.reduction_packed
  exact ⟨v, fun d t hd hd' ht => h _ _ _ _ (solves hd hd' ht 1)⟩''',
'QED.Algebra.CompactCert QED.DimReg.GaussCert\nopen QED.DimReg.TwoLoopSESector (Irr)',nc=False)
tot=sum(os.path.getsize(out+'/'+x) for x in os.listdir(out))
print('order of q',r,'E',E,'entries',C.n,'MB',tot/1e6)
