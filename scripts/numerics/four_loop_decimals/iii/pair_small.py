"""The Lean files Data, Link, Checks, Reduction of a small pair, from its exact solution.

usage: pair_small.py TAG     reads sol/TAG.sol and ibp/TAG.in, writes OUT/CutTAG
"""
import os, pickle, re, subprocess, sys, textwrap
import paths
tag=sys.argv[1]; f,q=tag[0],int(tag[1]); k=3*'abcdghij'.index(f)+q; name='Cut'+tag.upper()
sol=paths.SOL/(tag+'.sol')
r=min(m[1] for m in pickle.load(open(sol,'rb'))['q'])
E=r+4                                                    # order of q in d - 4, poles of order 3, and one
out=str(paths.OUT/name); os.makedirs(out,exist_ok=True)
ns='QED.FourLoop.SetThree.Num.'+name; tmp=str(paths.RAW/tag)
run=lambda s,*a:subprocess.run([sys.executable,str(paths.HERE/s),*map(str,a)],check=True)
OLD=tag=='h1'                                            # made with the first version of the writer, see the end
if OLD:os.environ['SALT']='0'
run('cut.py',sol,paths.IBP/(tag+'.in'),E,tmp,ns,ns,'A certificate modulo a power of `d - 4`','packed','decimal')
run('link_emit.py',tmp+'/Data.lean',f,q,out,ns)
wrap=lambda s:'\n'.join(textwrap.wrap(s,98,initial_indent='  ',subsequent_indent='    ',break_long_words=False,break_on_hyphens=False))
zeros=', '.join(open(tmp+'/Data.lean.zeros').read().split())
txt=re.sub(r'def zeros : List Nat := \[.*?\]',lambda m:'def zeros : List Nat := [\n'+wrap(zeros)+']',open(tmp+'/Data.lean').read(),flags=re.S)
open(out+'/Data.lean','w').write(txt)
red=open(tmp+'/Reduction.lean').read()
small=re.search(r'theorem small : smallCut box (\d+) 9 rels codes rows q (\d+) target.length masters.length (\d+)',txt); m,da,R=small.groups()
args=re.search(r'theorem checks : (CutChecks .*?) :=\n',red,re.S).group(1)
HEAD=open(out+'/Link.lean').read().split('public import')[0]
open(out+'/Checks.lean','w').write(HEAD+f'''public import {ns}.Data
public import {ns}.Link

/-!
# The rows of the certificate are relations between the values of the sector

Finite checks, by evaluation in the kernel: the templates are moves of the loop momenta or
symmetries, the rows lie in the sector, and the listed zeros are vanishing sectors.
-/

@[expose] public section

open QED.Algebra.CompactCert QED.DimReg.GaussCert

namespace {ns}

theorem small_shift : smallOk box {m} 9 (rels.map shiftTerm) codes rows q {da} 255 0 target.length
    masters.length {R} = true := by
  decide +kernel

theorem moves_ok : moves.all (relOk prob {k} (rels.map shiftTerm)) = true := by
  decide +kernel

theorem syms_ok : syms.all (symOk prob {k} (rels.map shiftTerm)) = true := by
  decide +kernel

theorem rows_ok : rows.all (rowOk (prob.sec {k}).N moves syms) = true := by
  decide +kernel

theorem zeros_ok : zeroOk prob {k} zers zeros = true := by
  decide +kernel

end {ns}
''')
open(out+'/Reduction.lean','w').write(HEAD+f'''public import {ns}.Checks
public import QED.FourLoop.SetThree.Num.Exist
public import QED.Algebra.CompactCert.Cut

/-!
# The reduction of the family `f3{f}` with the photon `{q}` massive, modulo `(d - 4) ^ {E}`

`reduction`: a combination of values of labels of the sector `{k}`, times the polynomial `q`, is a
combination of the values of the masters, up to `(d - 4) ^ {E}` times an explicit combination of
values. It holds for all irrational `d > 0` and all `t > 0`. The variables of all polynomials are
the squared mass `t` and `d - 4`. The values carry the sign `(-1) ^ (sum of the powers)`
(`secVal`).
-/

@[expose] public section

open QED.Algebra.CompactCert QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace {ns}

/-- The checks of the certificate. -/
theorem checks : {args} :=
  ⟨small, arithOkC_join arith₁ arith₂, link, count_cols, count_rows, labels_ok⟩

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
  exact ⟨v, fun d t hd hd' ht => h _ _ _ _ (solves hd hd' ht 1)⟩

end {ns}
''')
if OLD:
    def edit(fn,*rs):
        s=open(out+'/'+fn).read()
        for a,b in rs:
            s,n=re.subn(a,b,s,flags=re.S);assert n==1,(fn,a)
        open(out+'/'+fn,'w').write(s)
    rest=dict(re.findall(r'^def (rest[₁₂]) : Tree := (.*)$',txt,re.M));n=re.search(r'def rest : Tree := node (\d+)',txt)[1]
    edit('Data.lean',(r'def first : Nat → Nat := fun w =>',r'def first : Nat → Nat :='),(r'primes e\) box\.cut\.M\) w\n',r'primes e) box.cut.M)\n'),
        (r'/-- The other columns, in two halves\. -/.*?\n(?=theorem small)',lambda m:f"/-- The other columns. -/\ndef rest : Tree := (node {n} {rest['rest₁']} {rest['rest₂']})\n"),
        (r'theorem arith₁ (.*?) rest₁ ',r'theorem arith \1 rest '),
        (r'(q\.norm \d+ target 0)\) = true := by\n  decide \+kernel\ntheorem arith₂ .*?\(fun v =>\n',r'\1 &&\n'))
    edit('Reduction.lean',('arithOkC_join arith₁ arith₂','arith'),(r'rfl \(by norm_num\) small_shift','rfl le_rfl small_shift'))
print('order of q',r,'E',E,'MB',sum(os.path.getsize(out+'/'+x) for x in os.listdir(out))/1e6)
