/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.StartLabels
public import QED.ThreeLoopE.SetEMastersUnitShared
import QED.DimReg.F3cJetPoly

/-!
# The masters on the mass shell as values of `shell`

The sectors 1 to 11 of `shell` contain the lines of one master each. Its value at unit powers is
the master in the normalization `setDMasterI`, times `Γ(1 + ε) ^ 3`, where `d = 4 - 2 ε`. It is
stated for `ε ≠ 0` close to `0`, on both sides of `4`, if `d` is not rational.
-/

@[expose] public section

open Filter Topology QED.DimReg QED.DimReg.Sector QED.DimReg.GaussCert QED.DimReg.LineCont
open QED.DimReg.ThreeLoop QED.ThreeLoopD QED.ThreeLoopE QED.ThreeLoopE.SetECert QED.DimReg.F3cJet
open QED.Algebra.IBPCert QED.Algebra.CompactCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num

/-! ### Values that do not depend on the photon mass -/

/-- The check that a sector does not contain the parameter. -/
def still (P : Prob) (k : ℕ) : Bool :=
  decide (P.s₁ = 0) && (List.range ((P.sec k).N + (P.sec k).M)).all fun h =>
    decide (((P.sec k).var h).b = 0)

/-- **The value does not depend on the parameter.** -/
theorem value_still {P : Prob} {κ : ℕ} (h : still P (κ / 16 ^ 9) = true) (d t t' : ℝ) :
    P.value d t κ = P.value d t' κ := by
  simp only [still, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  have h1 : P.sq t = P.sq t' := by simp [Prob.sq, h.1]
  have h2 : (P.sec (κ / 16 ^ 9)).form P.L t = (P.sec (κ / 16 ^ 9)).form P.L t' := by
    simp only [Sec.form]
    congr 1
    funext i
    rw [h.2 i i.2]
    simp
  rw [Prob.value, Prob.value, Prob.val, Prob.val, h1, h2]

/-! ### The identification -/

/-- **A master is the value at unit powers of its sector.** -/
theorem shell_master {k κ : ℕ} {τ : Tab} {U : List (List ℤ)} (H : CheckedOn shell k τ U)
    (hκ : κ / 16 ^ 9 = k) (hb : ∀ p ∈ τ.Φ, p.2.2 = 0) (hs : still shell (κ / 16 ^ 9) = true)
    (h1 : ∀ i : Fin ((shell.sec k).N + (shell.sec k).M), idx _ κ i = 1) (hM : (shell.sec k).M = 0)
    {F : (Fin (shell.sec k).N → ℝ) → ℝ} (hF : ∀ x, ZPoly.eval (tabPoly τ) x = F x)
    {m : ℂ → ℂ} (n : List ℤ)
    (hm : ∀ I : (Fin f3c.nProp → ℤ) → ℂ → ℂ, ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
      F3cIsUnitValue F I n ε → m ε = f3cNormalized I n ε) :
    ∀ᶠ ε : ℂ in 𝓝[≠] 0, ∀ d t : ℝ, 4 - 2 * ε = (d : ℂ) → Irr d → 0 < d →
      shell.value d t κ = Complex.Gamma (1 + ε) ^ 3 * m ε := by
  filter_upwards [hm fun _ z => (-1) ^ n.sum * shell.value z.re 1 κ] with ε h d t hε hd h0
  have h2 := H.unit rfl hb hF hd h0 one_pos (n := idx _ κ) (fun i => h1 _)
    (fun b hb => absurd (mem_range_lines.2 (by have := b.2; omega)) hb) n hε
  have h3 : F3cIsUnitValue F (fun _ z => (-1) ^ n.sum * shell.value z.re 1 κ) n ε := by
    obtain ⟨w, h, v, a, b, c, e⟩ := h2
    refine ⟨w, h, v, a, b, c, ?_⟩
    rw [← e]
    simp only
    rw [hε, Complex.ofReal_re, shell.value_eq hκ]
  have h4 := h (hε ▸ hd) h3
  have hΓ : Complex.Gamma (1 + ε) ≠ 0 := Complex.Gamma_ne_zero fun j hj => hd (4 + 2 * (1 + j)) <| by
    rw [← hε]
    push_cast
    linear_combination -2 * hj
  have h5 : ((-1 : ℂ) ^ n.sum) * (-1) ^ n.sum = 1 := by
    rw [← mul_zpow]
    norm_num
  rw [h4, f3cNormalized, hε, Complex.ofReal_re, ← mul_assoc, h5, one_mul,
    mul_div_cancel₀ _ (pow_ne_zero 3 hΓ)]
  exact value_still hs d t 1

/-! ### The masters -/

private theorem poly18 (x : Fin 3 → ℝ) :
    ZPoly.eval (tabPoly shellTab1) x = tadpoleCubePoly x := by
  rw [ZPoly.eval_eq_of_isZeroB (Q := [([1, 1, 1], 1), ([1, 1, 2], 1), ([1, 2, 1], 1), ([2, 1, 1], 1)]) (by decide +kernel)]
  simp only [ZPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [tadpoleCubePoly]
  ring

/-- **The master `I18`.** -/
theorem shell_I18 : ∀ᶠ ε : ℂ in 𝓝[≠] 0, ∀ d t : ℝ, 4 - 2 * ε = (d : ℂ) → Irr d → 0 < d →
    shell.value d t 68719478647 = Complex.Gamma (1 + ε) ^ 3 * setDMasterI18 ε :=
  shell_master (κ := 68719478647) shellOk1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (F := tadpoleCubePoly) poly18 f3cLRI18
    fun _ => setDMasterI18_eq_f3cNormalized_of_irr

private theorem poly14 (x : Fin 4 → ℝ) :
    ZPoly.eval (tabPoly shellTab2) x = i14ActivePoly x := by
  rw [ZPoly.eval_eq_of_isZeroB (Q := [
    ([0, 1, 1, 1], 1), ([0, 2, 1, 1], 1), ([1, 0, 1, 1], 1), ([1, 1, 0, 1], 1), ([1, 1, 1, 0], 1),
    ([1, 1, 1, 1], 2), ([1, 2, 0, 1], 1), ([1, 2, 1, 0], 1), ([2, 0, 1, 1], 1), ([2, 1, 0, 1], 1),
    ([2, 1, 1, 0], 1)]) (by decide +kernel)]
  simp only [ZPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [i14ActivePoly]
  ring

/-- **The master `I14`.** -/
theorem shell_I14 : ∀ᶠ ε : ℂ in 𝓝[≠] 0, ∀ d t : ℝ, 4 - 2 * ε = (d : ℂ) → Irr d → 0 < d →
    shell.value d t 137438984055 = Complex.Gamma (1 + ε) ^ 3 * setDMasterI14 ε :=
  shell_master (κ := 137438984055) shellOk2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (F := i14ActivePoly) poly14 f3cLRI14
    fun _ => setDMasterI14_eq_f3cNormalized_of_irr

private theorem poly13 (x : Fin 4 → ℝ) :
    ZPoly.eval (tabPoly shellTab3) x = setDFacePoly setEI13Emb x := by
  rw [setDFacePoly, ← ZPoly.eval_ofN, jetFacePoly_eval]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

/-- **The master `I13`.** -/
theorem shell_I13 : ∀ᶠ ε : ℂ in 𝓝[≠] 0, ∀ d t : ℝ, 4 - 2 * ε = (d : ℂ) → Irr d → 0 < d →
    shell.value d t 206158460791 = Complex.Gamma (1 + ε) ^ 3 * setDMasterI13 ε :=
  shell_master (κ := 206158460791) shellOk3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (F := setDFacePoly setEI13Emb) poly13 f3cLRI13
    fun _ => setDMasterI13_eq_f3cNormalized_of_irr

private theorem poly15 (x : Fin 4 → ℝ) :
    ZPoly.eval (tabPoly shellTab4) x = setDFacePoly setEI15Emb x := by
  rw [setDFacePoly, ← ZPoly.eval_ofN, jetFacePoly_eval]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

/-- **The master `I15`.** -/
theorem shell_I15 : ∀ᶠ ε : ℂ in 𝓝[≠] 0, ∀ d t : ℝ, 4 - 2 * ε = (d : ℂ) → Irr d → 0 < d →
    shell.value d t 274877937527 = Complex.Gamma (1 + ε) ^ 3 * setDMasterI15 ε :=
  shell_master (κ := 274877937527) shellOk4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (F := setDFacePoly setEI15Emb) poly15 f3cLRI15
    fun _ => setDMasterI15_eq_f3cNormalized_of_irr

private theorem poly16 (x : Fin 4 → ℝ) :
    ZPoly.eval (tabPoly shellTab5) x = d8I16Poly x := by
  rw [ZPoly.eval_eq_of_isZeroB (Q := [
    ([1, 0, 1, 1], 1), ([1, 1, 0, 1], 1), ([1, 1, 1, 0], 1), ([1, 2, 0, 1], 1), ([1, 2, 1, 0], 1),
    ([2, 0, 1, 1], 1), ([2, 1, 0, 1], 1), ([2, 1, 1, 0], 1)]) (by decide +kernel)]
  simp only [ZPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [d8I16Poly]
  ring

/-- **The master `I16`.** -/
theorem shell_I16 : ∀ᶠ ε : ℂ in 𝓝[≠] 0, ∀ d t : ℝ, 4 - 2 * ε = (d : ℂ) → Irr d → 0 < d →
    shell.value d t 343597414263 = Complex.Gamma (1 + ε) ^ 3 * setDMasterI16 ε :=
  shell_master (κ := 343597414263) shellOk5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (F := d8I16Poly) poly16 f3cLRI16
    fun _ => setDMasterI16_eq_f3cNormalized_of_irr

private theorem poly12 (x : Fin 4 → ℝ) :
    ZPoly.eval (tabPoly shellTab6) x = (bananaPoly false).eval x := by
  rw [← ZPoly.eval_ofN]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

/-- **The master `I12`.** -/
theorem shell_I12 : ∀ᶠ ε : ℂ in 𝓝[≠] 0, ∀ d t : ℝ, 4 - 2 * ε = (d : ℂ) → Irr d → 0 < d →
    shell.value d t 412316890999 = Complex.Gamma (1 + ε) ^ 3 * setDMasterI12 ε :=
  shell_master (κ := 412316890999) shellOk6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (F := fun x => (bananaPoly false).eval x) poly12 f3cLRI12
    fun _ => setDMasterI12_eq_f3cNormalized_of_irr

private theorem poly9 (x : Fin 5 → ℝ) :
    ZPoly.eval (tabPoly shellTab7) x = setDFacePoly setEI9Emb x := by
  rw [setDFacePoly, ← ZPoly.eval_ofN, jetFacePoly_eval]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

/-- **The master `I9`.** -/
theorem shell_I9 : ∀ᶠ ε : ℂ in 𝓝[≠] 0, ∀ d t : ℝ, 4 - 2 * ε = (d : ℂ) → Irr d → 0 < d →
    shell.value d t 481036826487 = Complex.Gamma (1 + ε) ^ 3 * setDMasterI9 ε :=
  shell_master (κ := 481036826487) shellOk7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (F := setDFacePoly setEI9Emb) poly9 f3cLRI9
    fun _ => setDMasterI9_eq_f3cNormalized_of_irr

private theorem poly5 (x : Fin 6 → ℝ) :
    ZPoly.eval (tabPoly shellTab8) x = setDFacePoly setEI5Emb x := by
  rw [setDFacePoly, ← ZPoly.eval_ofN, jetFacePoly_eval]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

/-- **The master `I5`.** -/
theorem shell_I5 : ∀ᶠ ε : ℂ in 𝓝[≠] 0, ∀ d t : ℝ, 4 - 2 * ε = (d : ℂ) → Irr d → 0 < d →
    shell.value d t 549763643255 = Complex.Gamma (1 + ε) ^ 3 * setDMasterI5 ε :=
  shell_master (κ := 549763643255) shellOk8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (F := setDFacePoly setEI5Emb) poly5 f3cLRI5
    fun _ => setDMasterI5_eq_f3cNormalized_of_irr

private theorem poly2 (x : Fin 6 → ℝ) :
    ZPoly.eval (tabPoly shellTab9) x = setDFacePoly setEI2Emb x := by
  rw [setDFacePoly, ← ZPoly.eval_ofN, jetFacePoly_eval]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

/-- **The master `I2`.** -/
theorem shell_I2 : ∀ᶠ ε : ℂ in 𝓝[≠] 0, ∀ d t : ℝ, 4 - 2 * ε = (d : ℂ) → Irr d → 0 < d →
    shell.value d t 618483119991 = Complex.Gamma (1 + ε) ^ 3 * setDMasterI2 ε :=
  shell_master (κ := 618483119991) shellOk9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (F := setDFacePoly setEI2Emb) poly2 f3cLRI2
    fun _ => setDMasterI2_eq_f3cNormalized_of_irr

private theorem poly3 (x : Fin 6 → ℝ) :
    ZPoly.eval (tabPoly shellTab10) x = setDFacePoly setEI3Emb x := by
  rw [setDFacePoly, ← ZPoly.eval_ofN, jetFacePoly_eval]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

/-- **The master `I3`.** -/
theorem shell_I3 : ∀ᶠ ε : ℂ in 𝓝[≠] 0, ∀ d t : ℝ, 4 - 2 * ε = (d : ℂ) → Irr d → 0 < d →
    shell.value d t 687202596727 = Complex.Gamma (1 + ε) ^ 3 * setDMasterI3 ε :=
  shell_master (κ := 687202596727) shellOk10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (F := setDFacePoly setEI3Emb) poly3 f3cLRI3
    fun _ => setDMasterI3_eq_f3cNormalized_of_irr

private theorem poly8 (x : Fin 5 → ℝ) :
    ZPoly.eval (tabPoly shellTab11) x = setDFacePoly setEI8Emb x := by
  rw [setDFacePoly, ← ZPoly.eval_ofN, jetFacePoly_eval]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

/-- **The master `I8`.** -/
theorem shell_I8 : ∀ᶠ ε : ℂ in 𝓝[≠] 0, ∀ d t : ℝ, 4 - 2 * ε = (d : ℂ) → Irr d → 0 < d →
    shell.value d t 755914733431 = Complex.Gamma (1 + ε) ^ 3 * setDMasterI8 ε :=
  shell_master (κ := 755914733431) shellOk11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (F := setDFacePoly setEI8Emb) poly8 f3cLRI8
    fun _ => setDMasterI8_eq_f3cNormalized_of_irr

end QED.FourLoop.SetThree.Num

end
