"""The files FamilyX.lean for the families a, b, c, d, g, i, j (FamilyH.lean was written by hand).

usage: families.py
"""
import paths
NB='[1, 1, 1, 2, 2, 2, 2, 2, 0]'
# name: q, c, symbol, nu, list of the powers as Lean text, the powers, product of the Gammas, density, index in bareRho, name of the pad
I=dict(a=(5,4,'a','aNu',NB,1,'aTerm .one d',0,'aPad'),b=(4,3,'b','bNu','bNuL',2,'bBare d',1,'bPad'),
 c=(5,4,'c','cNu',NB,1,'cBare d',2,'cExtend'),d=(5,4,'d','dNu','dNuL',1,'dTerm .one d',3,'dPad'),
 g=(4,3,'fg','fgNu','fgNuL',2,'fgTerm .one d',6,'fgPad'),i=(4,4,'i','iNu','iNuL',2,'iTerm .one false d',8,'iPad'),
 j=(3,2,'j','jNu','[1, 1, 1, 3, 3, 2, 0, 0, 0]',4,'jBare d',9,'jExtend'))
NUL=dict(a=(1,1,1,2,2,2,2,2,0),b=(1,1,1,2,2,3,2,0,0),c=(1,1,1,2,2,2,2,2,0),d=(1,1,1,2,2,2,2,2,0),g=(1,1,1,2,3,2,2,0,0),i=(1,1,1,3,2,2,2,0,0),j=(1,1,1,3,3,2,0,0,0))
BASE=dict(zip('abcdghij',range(0,24,3)))
def file(f):
    q,c,s,nu,nl,G,den,ix,pad=I[f];X=f.upper();b=BASE[f];S=f'f3{f}Split9';hx=hex(sum((x+6)<<4*k for k,x in enumerate(NUL[f])))[2:].upper()
    L,E=(f'{s}Line',f'{s}Ext') if f!='j' else ('jLineZ','jExtZ')
    lab,sg=(f'{s}Labels',f'{s}LiftSign') if f!='j' else ('SetECert.f3jTarget','jLiftSign')
    ext=f'''      have hp : mellinZeroExtend {S}.g α = {pad} α := by
        rw [extend_castLE {S} rfl]; funext b; fin_cases b <;> rfl
'''
    gp=lambda t:f'''      have hk (t : List ℤ) : gPow {nl} t = {t} t := by
        funext i; fin_cases i <;> rfl
'''
    hf={'a':ext+gp('aLiftPow')+'      simp only [hp, hk]; exact aTerm_one d hα','b':ext+'      rw [hp]; rfl',
     'c':ext+'      rw [hp]; exact cBare_eq d hα','d':ext+'      rw [hp]; exact dTerm_one d hα',
     'g':ext+'      rw [hp]; exact fgTerm_one d hα','i':ext+'      rw [hp]; exact iTerm_one d hα',
     'j':ext+gp('jLiftPow')+'''      have hu : jExtend α ∈ jDom := (jU_pos hα).trans_eq (jU9_extend α).symm
      rw [hp, gGauss_eq_jGauss, jBare, ← jLiftNum_eq_jMean _ hα, jLiftNum]
      simp only [hk, jInsPow_eq _ _ hu]
      rw [mul_assoc (∏ i, _), show jGauss d (jExtend α) = (jU α : ℂ) ^ (-(d : ℂ) / 2) *
        (Real.exp (-(jF α / jU α)) : ℂ) by rw [jGauss, jU9_extend, jF9_extend]]'''}[f]
    ha='_' if f=='b' else 'hα'
    ns={'g':'SetEF3g'}.get(f,'SetEF3'+f)
    if f=='j':
        gu,gf='f3j_gU','f3j_gF'
        extra='''/-- The coefficients of the loop momenta in the lines of `f3j`. -/
@[expose] def jLineZ : Fin 9 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![1, 1, 0], ![1, 1, 1],
    ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]]

/-- The coefficients of the external momentum in the lines of `f3j`. -/
@[expose] def jExtZ : Fin 9 → ℤ := ![0, 0, 0, 1, 1, 1, 0, 0, 0]

'''
    else:gu,gf,extra=f'f3{f}_gU',f'f3{f}_gF',''
    if G==1:
        fin=f'''  rw [show ∏ i, Complex.Gamma ({nu} i) = 1 by simp [Fin.prod_univ_succ, {nu}], one_mul] at h1
  exact h1'''
    else:
        gam=f'simp [Fin.prod_univ_succ, {nu}, Nat.factorial]'+('; norm_num' if G==4 else '')
        inner=f'''  change _ = _ * (1 / {G} * ∫ y in orth (Fin {q}), {den} (Fin.append a y))
  ring''' if f!='b' else f'''  have h3 : ∫ y in orth (Fin 4), bTerm .one false d (Fin.append a y) =
      ∫ y in orth (Fin 4), bBare d (Fin.append a y) :=
    setIntegral_congr_fun measurableSet_orth fun y hy => bTerm_one _ (append_pos ha hy)
  change _ = _ * (1 / 2 * ∫ y in orth (Fin 4), bTerm .one false d (Fin.append a y))
  rw [h3]
  ring'''
        fin=f'''  have h2 : ∏ i, Complex.Gamma ({nu} i) = {G} := by
    {gam}
  have h3 := h1.const_mul (1 / {G})
  rw [h2, ← mul_assoc, show (1 / {G} : ℂ) * {G} = 1 by norm_num, one_mul] at h3
  refine h3.congr fun a {'ha' if f=='b' else '_'} => ?_
'''+inner.replace('have h3 :','have h4 :').replace('rw [h3]','rw [h4]')
    sub='\n'.join(f'''  · refine ⟨h2, fun ls => (h3 ls).trans ?_⟩
    have h4 : idx 9 (top{X} {p}) = toVec 9 {nl} := by decide +kernel
    rw [← h4]
    rfl''' for p in range(3))
    extrab='''private theorem append_pos {m n : ℕ} {a : Fin m → ℝ} {y : Fin n → ℝ} (ha : a ∈ orth (Fin m))
    (hy : y ∈ orth (Fin n)) (i : Fin (m + n)) : 0 < Fin.append a y i := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left]; exact mem_orth.1 ha i
  · rw [Fin.append_right]; exact mem_orth.1 hy i

''' if f=='b' else ''
    add={'b':'\nThe bare density number 4 of `bareRho` is the same function.','d':'\nThe bare density number 5 of `bareRho` is the same function.'}.get(f,'')
    call=f'''(P := prob) (q := {q}) {S} {gu}
    {gf} (c := {c}) (by decide) (by decide +kernel) (ν := {nu}) (by decide)
    (νL := {nl}) (pow_castLE {S} rfl (by decide))
    (labels := {lab}) (by decide +kernel) {sg} (f := {den})
    (fun α {ha} => by
{hf}) h0 p hv hS''' if f!='c' else '''(P := prob) (q := 5) f3cSplit9 f3c_gU
    f3c_gF (by decide) fix_ok (ν := cNu) (by decide) pow_ok labels_ok cLiftSign (f := cBare d)
    (fun α hα => (extend_eq α).symm ▸ cBare_eq d hα) h0 p hv hS'''
    t=f'''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECrossDom
public import QED.FourLoop.SetThree.Num.MassLabels
public import QED.FourLoop.SetThree.Num.Sectors
public import QED.ThreeLoopE.SetEF3{f}BareVal
import all QED.ThreeLoopE.SetEF3{f}BareVal

/-!
# The family `f3{f}` with a massive photon

`hasVal_bare{X}`: the bare density of `f3{f}`, multiplied by `exp (-T a_p)` for the photon `p`, has as
value the combination `massTgt` of the labels of `f3{f}`, in the sector `{b} + p`.{add}
-/

public section

open MeasureTheory QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont QED.DimReg.DilVal
open QED.DimReg.ThreeLoop QED.DimReg.F3cJet QED.Algebra.IBPCert QED.ThreeLoopE.SetEGauss
open QED.ThreeLoopE QED.DimReg.GaussCert QED.ThreeLoopE.{ns} Matrix
open QED.ChainProof.SetECrossDom QED.Algebra.CompactCert

namespace QED.FourLoop.SetThree.Num

{extra}{extrab}theorem fits_{f} : ∀ p : Fin 3,
    Fits (prob.sec ({b} + p)).vars {L} {E} ({S}.g (Fin.castAdd {q} p)) := by
  unfold Fits
  decide +kernel

/-- The label of the powers of `f3{f}` in the sector `{b} + p`. -/
@[expose] def top{X} (p : Fin 3) : ℕ := ({b} + p) * 16 ^ 9 + 0x{hx}

theorem top{X}_sec : ∀ p : Fin 3, top{X} p / 16 ^ 9 = {b} + p := by decide +kernel

/-- The sector of the label `top{X} p` is the form of `f3{f}` with the massive photon `p`. -/
theorem sector_{f} {{d T : ℝ}} (p : Fin 3) (hF : prob.Fine d T ({b} + p)) :
    (massForm {L} {E} ({S}.g (Fin.castAdd {q} p)) T).Valued {S}.g d (-1) ∧
      ∀ ls, prodVal prob d T ls (top{X} p) =
        (massForm {L} {E} ({S}.g (Fin.castAdd {q} p)) T).polyVal {S}.g d (-1)
          (toVec 9 {nl}) (ls.map fun ℓ => ℓ.poly prob T 9).prod := by
  have h1 := (fits_{f} p).form_eq T
  have h2 := hF.2
  rw [prob_sq] at h2
  rw [← h1]
  have h3 (ls : List Lin) := prodVal_eq (P := prob) (d := d) (t := T) (κ := top{X} p)
    (k := {b} + p) (top{X}_sec p) ls
  simp only [prob_sq] at h3
  fin_cases p
{sub}

/-- The labels of `f3{f}` with the massive photon `p`. -/
@[expose] noncomputable def tgt{X} (p : Fin 3) : List Tgt :=
  massTgt ({S}.g (Fin.castAdd {q} p)) {nl} {sg} {lab}

/-- **The bare density of `f3{f}` with one massive photon.** -/
theorem hasVal_bare{X} {{d T : ℝ}} (h0 : 0 < d) (p : Fin 3) (hF : prob.Fine d T ({b} + p)) :
    HasVal (fun a : Fin 3 → ℝ => (Real.exp (-(T * a p)) : ℂ) * bareRho d {ix} a)
      ((tgt{X} p).map fun u => evL u.1 (d : ℂ) (T : ℂ) * prodVal prob d T u.2 (top{X} p)).sum := by
  obtain ⟨hv, hS⟩ := sector_{f} p hF
  have h1 := hasVal_massLabels {call}
{fin}

end QED.FourLoop.SetThree.Num

end
'''
    open(paths.OUT/f'Family{X}.lean','w').write(t);print(f,[k+1 for k,l in enumerate(t.split('\n')) if len(l)>100])
if __name__=='__main__':
    for f in 'abcdgij':file(f)
