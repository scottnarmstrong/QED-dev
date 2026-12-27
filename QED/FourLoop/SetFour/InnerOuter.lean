/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerEnergy
public import QED.FourLoop.SetFour.InnerRingEps
public import QED.FourLoop.SetFour.RingEnergy
public import QED.FourLoop.SetFour.RingIterate
import QED.TwoLoop.NestedVP
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Group IV(d): the closed loop can be integrated first

`amplitudeIVd_outer`: at a positive prescription the amplitude is the constant `front X` times the
energy-first integral of `outerKer` over the momenta of the three lines. The closed loop is already
integrated in it. Its value `boxAt` comes from `integral_ringSumAt`.

At fixed spatial photon momenta the four photon propagators decay as `∏ⱼ (1 + |kⱼ⁰|)⁻⁴`, and the
energy integral of the loop, integrated over its spatial momentum, grows at most as the sixth power
of the energies. The energies have the sum zero, so the largest of them is at most the sum of the
other three (`count`). This gives the integrability which the exchange needs.
-/

@[expose] public section

open Complex MeasureTheory Matrix Set
open QED.TotalProof.Lbl (gammaE numE)
open QED.WickModel (Params)
open QED.OrderNine QED.OrderNine.Campaign
open QED.TwoLoop (jointEnergyFirstIntegral jointEnergyFirstIntegrable)
open QED.OneLoop (energyFirstIntegral)
open QED.TwoLoop.JointIntegralInvariance (matrixAct)
open QED.ChainPilot.KS (Physical)
open QED.FourLoop.Ring (Still joined integrate_last)

namespace QED.FourLoop.InnerLight

/-! ### The factors outside the loop -/

/-- The photon propagators and the open line, at the photon indices `ν` and the photon momenta
`ℓ₀, ℓ₁, ℓ₂, -(ℓ₀ + ℓ₁ + ℓ₂)`. -/
noncomputable def outerPart (X : Params) (ε : ℝ) (p' p : Fin 4 → ℝ) (μ α β : Fin 4)
    (ν : Fin 4 → Fin 4) (ℓ : Fin 3 → Fin 4 → ℝ) : ℂ :=
  let z := fun j => realE (partialSums ℓ j)
  (∏ j, photonAt X.mγ X.Λ ε (sqC (photon z j))) *
    lineAt X.m ((X.m ^ 2 : ℝ) - ε * I) (realE p') (realE p) z ν μ α β

section Decay

variable {X : Params} {ε : ℝ} (p' p : Fin 4 → ℝ) (μ α β : Fin 4) (ν : Fin 4 → Fin 4)

private theorem still_loop (v : Fin 3 → Fin 3 → ℝ) (e : Fin 3) :
    Still fun t : Fin 3 → ℝ => joined t v e :=
  ⟨Continuous.finCons (A := fun _ : Fin 4 => ℝ) (continuous_apply e) continuous_const,
    v e, fun _ _ => rfl⟩

private theorem still_photon (v : Fin 3 → Fin 3 → ℝ) (j : Fin 4) :
    Still fun t : Fin 3 → ℝ => flowR (joined t v) j := by
  fin_cases j
  · exact still_loop v 0
  · exact still_loop v 1
  · exact still_loop v 2
  · exact (((still_loop v 0).add (still_loop v 1)).add (still_loop v 2)).neg

private theorem still_sum (v : Fin 3 → Fin 3 → ℝ) (j : Fin 3) :
    Still fun t : Fin 3 → ℝ => partialSums (joined t v) j := by
  fin_cases j
  · exact still_loop v 0
  · exact (still_loop v 0).add (still_loop v 1)
  · exact ((still_loop v 0).add (still_loop v 1)).add (still_loop v 2)

/-- The entries of a matrix are bounded and continuous. -/
private def Calm (A : (Fin 3 → ℝ) → Spin) : Prop :=
  ∀ a b, Ring.Tame (fun t => A t a b) fun _ => 1

private theorem Calm.const (A : Spin) : Calm fun _ => A := fun a b => Ring.Tame.const (A a b)

private theorem Calm.mul {A B : (Fin 3 → ℝ) → Spin} (hA : Calm A) (hB : Calm B) :
    Calm fun t => A t * B t := fun a b => by
  simp only [Matrix.mul_apply]
  refine Ring.Tame.sum _ fun c _ => ?_
  simpa only [one_mul] using (hA a c).mul (hB c b)

private theorem Calm.sum {ι : Type*} (s : Finset ι) {A : ι → (Fin 3 → ℝ) → Spin}
    (hA : ∀ i, Calm (A i)) : Calm fun t => ∑ i ∈ s, A i t := fun a b => by
  simp only [Matrix.sum_apply]
  exact Ring.Tame.sum _ fun i _ => hA i a b

private theorem calm_prop (hε : 0 < ε) (M : ℝ) {q : (Fin 3 → ℝ) → Fin 4 → ℝ} (hq : Still q) :
    Calm fun t => propAt M (((M ^ 2 : ℝ) : ℂ) - ε * I) (realE (q t)) := fun a b => by
  have h := Ring.Tame.electron hq M hε a b
  have e (t) : propAt M (((M ^ 2 : ℝ) : ℂ) - ε * I) (realE (q t)) a b =
      QED.OneLoop.electronPropagator M ε (q t) a b := by
    have h1 := propMat_eq M ε (q t)
    rw [Ring.propMat] at h1
    exact congrFun (congrFun (smul_right_injective _ (one_div_ne_zero I_ne_zero) h1.symm) a) b
  simp only [e]
  refine h.weaken 1 (fun t => by positivity) fun t => ?_
  rw [one_mul]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (norm_nonneg _))

private theorem calm_line (hε : 0 < ε) (M : ℝ) (v : Fin 3 → Fin 3 → ℝ) :
    Calm fun t => lineAt M ((M ^ 2 : ℝ) - ε * I) (realE p') (realE p)
      (fun j => realE (partialSums (joined t v) j)) ν μ := by
  have hp (P : Fin 4 → ℝ) (i : Fin 3) : Calm fun t => propAt M ((M ^ 2 : ℝ) - ε * I)
      (realE P - realE (partialSums (joined t v) i)) := by
    have h := calm_prop hε M ((Still.const (X := Fin 3 → ℝ) P).sub (still_sum v i))
    have e (t) : realE (P - partialSums (joined t v) i) =
      realE P - realE (partialSums (joined t v) i) := map_sub realHom _ _
    simpa only [e] using h
  unfold lineAt lineWord
  refine Calm.sum _ fun j => ?_
  have hi (i : Fin 3) : Calm fun t => if i < j then
        propAt M ((M ^ 2 : ℝ) - ε * I) (realE p' - realE (partialSums (joined t v) i))
      else if j < i then
        propAt M ((M ^ 2 : ℝ) - ε * I) (realE p - realE (partialSums (joined t v) i))
      else propAt M ((M ^ 2 : ℝ) - ε * I) (realE p' - realE (partialSums (joined t v) j)) *
        Dirac.gamma μ *
          propAt M ((M ^ 2 : ℝ) - ε * I) (realE p - realE (partialSums (joined t v) j)) := by
    split_ifs
    · exact hp p' i
    · exact hp p i
    · exact ((hp p' j).mul (Calm.const _)).mul (hp p j)
  exact ((((((Calm.const _).mul (hi 0)).mul (Calm.const _)).mul (hi 1)).mul
    (Calm.const _)).mul (hi 2)).mul (Calm.const _)

private theorem photonAt_real (q : Fin 4 → ℝ) : photonAt X.mγ X.Λ ε (sqC (realE q)) =
    I * QED.ChainPilot.Mixed.light { X with ε := ε } q 1 1 := by
  rw [light_eq]
  simp [Minkowski.metric, ← mul_assoc]

/-- The factors outside the loop at fixed spatial momenta. -/
theorem outside_tame (hε : 0 < ε) (v : Fin 3 → Fin 3 → ℝ) :
    Ring.Tame (fun t => outerPart X ε p' p μ α β ν (joined t v)) fun t =>
      ∏ j, ((1 + ‖flowR (joined t v) j‖) ^ 4)⁻¹ := by
  have h1 := Ring.Tame.prod Finset.univ fun j _ =>
    (Ring.Tame.photon (still_photon v j) { X with ε := ε } hε 1 1).const_mul I
  have h := h1.mul (calm_line p' p μ ν hε X.m v α β)
  simp only [mul_one] at h
  unfold outerPart
  simp only [photon_real, photonAt_real]
  exact h

end Decay

/-! ### The powers of the energies -/

private theorem count_aux {x y z w : ℝ} (hy : 1 ≤ y) (hz : 1 ≤ z) (hw : 1 ≤ w) (yx : y ≤ x)
    (zx : z ≤ x) (wx : w ≤ x) (h : x ≤ y + z + w) :
    (x + y + z + w) ^ 6 * (x ^ 4 * y ^ 4 * z ^ 4 * w ^ 4)⁻¹ ≤
      36864 * (y ^ 2 * z ^ 2 * w ^ 2)⁻¹ := by
  have hx : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hz0 : 0 < z := by linarith
  have hw0 : 0 < w := by linarith
  have yz := one_le_mul_of_one_le_of_one_le hy hz
  have yw := one_le_mul_of_one_le_of_one_le hy hw
  have zw := one_le_mul_of_one_le_of_one_le hz hw
  have h3 : x ≤ 3 * (y * z * w) := by
    nlinarith [mul_le_mul_of_nonneg_left zw hy0.le, mul_le_mul_of_nonneg_left yw hz0.le,
      mul_le_mul_of_nonneg_left yz hw0.le]
  calc (x + y + z + w) ^ 6 * (x ^ 4 * y ^ 4 * z ^ 4 * w ^ 4)⁻¹
      ≤ (4 * x) ^ 6 * (x ^ 4 * y ^ 4 * z ^ 4 * w ^ 4)⁻¹ := by
        gcongr
        linarith
    _ = 4096 * x ^ 2 * (y ^ 4 * z ^ 4 * w ^ 4)⁻¹ := by field_simp; norm_num
    _ ≤ 4096 * (3 * (y * z * w)) ^ 2 * (y ^ 4 * z ^ 4 * w ^ 4)⁻¹ := by gcongr
    _ = _ := by field_simp; norm_num

/-- Four numbers of which none is larger than the sum of the others. -/
theorem count {x y z w : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hw : 1 ≤ w)
    (h1 : x ≤ y + z + w) (h2 : y ≤ x + z + w) (h3 : z ≤ x + y + w) (h4 : w ≤ x + y + z) :
    (x + y + z + w) ^ 6 * (x ^ 4 * y ^ 4 * z ^ 4 * w ^ 4)⁻¹ ≤
      36864 * ((y ^ 2 * z ^ 2 * w ^ 2)⁻¹ + (x ^ 2 * z ^ 2 * w ^ 2)⁻¹ + (x ^ 2 * y ^ 2 * w ^ 2)⁻¹ +
        (x ^ 2 * y ^ 2 * z ^ 2)⁻¹) := by
  have a1 : 0 ≤ (y ^ 2 * z ^ 2 * w ^ 2)⁻¹ := by positivity
  have a2 : 0 ≤ (x ^ 2 * z ^ 2 * w ^ 2)⁻¹ := by positivity
  have a3 : 0 ≤ (x ^ 2 * y ^ 2 * w ^ 2)⁻¹ := by positivity
  have a4 : 0 ≤ (x ^ 2 * y ^ 2 * z ^ 2)⁻¹ := by positivity
  have hm : (y ≤ x ∧ z ≤ x ∧ w ≤ x) ∨ (x ≤ y ∧ z ≤ y ∧ w ≤ y) ∨ (x ≤ z ∧ y ≤ z ∧ w ≤ z) ∨
      (x ≤ w ∧ y ≤ w ∧ z ≤ w) := by
    rcases le_total x y with a | a <;> rcases le_total z w with b | b
    · rcases le_total y w with c | c
      · exact Or.inr (Or.inr (Or.inr ⟨a.trans c, c, b⟩))
      · exact Or.inr (Or.inl ⟨a, b.trans c, c⟩)
    · rcases le_total y z with c | c
      · exact Or.inr (Or.inr (Or.inl ⟨a.trans c, c, b⟩))
      · exact Or.inr (Or.inl ⟨a, c, b.trans c⟩)
    · rcases le_total x w with c | c
      · exact Or.inr (Or.inr (Or.inr ⟨c, a.trans c, b⟩))
      · exact Or.inl ⟨a, b.trans c, c⟩
    · rcases le_total x z with c | c
      · exact Or.inr (Or.inr (Or.inl ⟨c, a.trans c, b⟩))
      · exact Or.inl ⟨a, c, b.trans c⟩
  rcases hm with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact (count_aux hy hz hw a b c h1).trans (by linarith)
  · have h := count_aux hx hz hw a b c h2
    rw [show y + x + z + w = x + y + z + w by ring,
      show y ^ 4 * x ^ 4 * z ^ 4 * w ^ 4 = x ^ 4 * y ^ 4 * z ^ 4 * w ^ 4 by ring] at h
    exact h.trans (by linarith)
  · have h := count_aux hx hy hw a b c h3
    rw [show z + x + y + w = x + y + z + w by ring,
      show z ^ 4 * x ^ 4 * y ^ 4 * w ^ 4 = x ^ 4 * y ^ 4 * z ^ 4 * w ^ 4 by ring] at h
    exact h.trans (by linarith)
  · have h := count_aux hx hy hz a b c h4
    rw [show w + x + y + z = x + y + z + w by ring,
      show w ^ 4 * x ^ 4 * y ^ 4 * z ^ 4 = x ^ 4 * y ^ 4 * z ^ 4 * w ^ 4 by ring] at h
    exact h.trans (by linarith)

/-- `1 + |s|`. -/
private noncomputable abbrev up (s : ℝ) : ℝ := 1 + |s|

private theorem triple_integrable :
    Integrable fun t : Fin 3 → ℝ => (up (t 0) ^ 2 * up (t 1) ^ 2 * up (t 2) ^ 2)⁻¹ := by
  have h1 : Integrable fun s : ℝ => (up s ^ 2)⁻¹ := by
    refine integrable_inv_one_add_sq.mono' ?_ (ae_of_all _ fun s => ?_)
    · exact (Continuous.inv₀ (by fun_prop) fun s => by positivity).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      refine inv_anti₀ (by positivity) ?_
      nlinarith [sq_abs s, abs_nonneg s]
  refine (Integrable.fintype_prod (f := fun (_ : Fin 3) (s : ℝ) => (up s ^ 2)⁻¹)
    fun _ => h1).congr (.of_forall fun t => ?_)
  simp only [Fin.prod_univ_three, mul_inv]

private theorem triple_moved (M : Matrix (Fin 3) (Fin 3) ℤ) (hM : M.det = 1) :
    Integrable fun t : Fin 3 → ℝ => (up (matrixAct ℝ M t 0) ^ 2 * up (matrixAct ℝ M t 1) ^ 2 *
      up (matrixAct ℝ M t 2) ^ 2)⁻¹ := by
  obtain ⟨h1, h2⟩ := QED.TwoLoop.NestedVP.measurePreserving_linear_add volume (matrixAct ℝ M)
    (by rw [QED.TwoLoop.JointIntegralInvariance.det_matrixAct_real, hM]; simp) 0
  have h := (h1.integrable_comp_emb h2).mpr triple_integrable
  simpa only [Function.comp_def, add_zero] using h

/-- The majorant of the energies. -/
private noncomputable def majorant (t : Fin 3 → ℝ) : ℝ :=
    (up (t 1) ^ 2 * up (t 2) ^ 2 * up (t 0 + t 1 + t 2) ^ 2)⁻¹ +
    (up (t 0) ^ 2 * up (t 2) ^ 2 * up (t 0 + t 1 + t 2) ^ 2)⁻¹ +
    (up (t 0) ^ 2 * up (t 1) ^ 2 * up (t 0 + t 1 + t 2) ^ 2)⁻¹ +
    (up (t 0) ^ 2 * up (t 1) ^ 2 * up (t 2) ^ 2)⁻¹

private theorem majorant_integrable : Integrable majorant := by
  have a0 := triple_moved !![1, 1, 1; 0, 1, 0; 0, 0, 1] (by decide)
  have a1 := triple_moved !![1, 0, 0; 1, 1, 1; 0, 0, 1] (by decide)
  have a2 := triple_moved !![1, 0, 0; 0, 1, 0; 1, 1, 1] (by decide)
  simp [QED.TwoLoop.JointIntegralInvariance.matrixAct_apply, Fin.sum_univ_three] at a0 a1 a2
  refine (((a0.add a1).add a2).add triple_integrable).congr (.of_forall fun t => ?_)
  simp only [majorant, Pi.add_apply, up, mul_inv]
  ring

/-- The decay of the photon propagators and the growth of the loop together. -/
private theorem energies_le (t : Fin 3 → ℝ) (v : Fin 3 → Fin 3 → ℝ) :
    (∏ j, ((1 + ‖flowR (joined t v) j‖) ^ 4)⁻¹) * (1 + ‖joined t v‖) ^ 6 ≤
      (1 + ‖v‖) ^ 6 * (36864 * majorant t) := by
  -- the four energies
  set e : Fin 4 → ℝ := ![up (t 0), up (t 1), up (t 2), up (t 0 + t 1 + t 2)]
  have he (j) : 1 ≤ e j := by
    fin_cases j <;> exact le_add_of_nonneg_right (abs_nonneg _)
  have hej (j) : e j ≤ 1 + ‖flowR (joined t v) j‖ := by
    have hn := norm_le_pi_norm (flowR (joined t v) j) 0
    rw [Real.norm_eq_abs] at hn
    refine le_trans (le_of_eq ?_) (add_le_add_right hn 1)
    fin_cases j
    · rfl
    · rfl
    · rfl
    · exact congrArg _ (abs_neg _).symm
  have h1 : ∏ j, ((1 + ‖flowR (joined t v) j‖) ^ 4)⁻¹ ≤ ∏ j, (e j ^ 4)⁻¹ := by
    refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
    have := he j
    have := hej j
    gcongr
  have h2 : 1 + ‖joined t v‖ ≤ (1 + ‖v‖) * ∑ j, e j := by
    have h3 : ‖joined t v‖ ≤ ‖v‖ + ‖t‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
        (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun κ => ?_
      refine Fin.cases ?_ (fun l => ?_) κ
      · exact (norm_le_pi_norm t i).trans (le_add_of_nonneg_left (norm_nonneg _))
      · exact ((norm_le_pi_norm (v i) l).trans (norm_le_pi_norm v i)).trans
          (le_add_of_nonneg_right (norm_nonneg _))
    have h4 : 1 + ‖t‖ ≤ ∑ j, e j := by
      have h5 : ‖t‖ ≤ |t 0| + |t 1| + |t 2| := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
        have := abs_nonneg (t 0)
        have := abs_nonneg (t 1)
        have := abs_nonneg (t 2)
        fin_cases i <;> simp only [Real.norm_eq_abs] <;> simp <;> linarith
      rw [Fin.sum_univ_four]
      change _ ≤ (1 + |t 0|) + (1 + |t 1|) + (1 + |t 2|) + (1 + |t 0 + t 1 + t 2|)
      linarith [abs_nonneg (t 0 + t 1 + t 2)]
    nlinarith [norm_nonneg v, norm_nonneg t]
  have hS : 0 ≤ ∑ j, e j := Finset.sum_nonneg fun j _ => zero_le_one.trans (he j)
  have hP : 0 ≤ ∏ j, (e j ^ 4)⁻¹ :=
    Finset.prod_nonneg fun j _ => inv_nonneg.mpr (pow_nonneg (zero_le_one.trans (he j)) 4)
  have key : (∑ j, e j) ^ 6 * ∏ j, (e j ^ 4)⁻¹ ≤ 36864 * majorant t := by
    have k := count (he 0) (he 1) (he 2) (he 3)
      (by
        have := abs_sub (t 0 + t 1 + t 2) (t 1 + t 2)
        have := abs_add_le (t 1) (t 2)
        rw [show t 0 + t 1 + t 2 - (t 1 + t 2) = t 0 by ring] at *
        change 1 + |t 0| ≤ (1 + |t 1|) + (1 + |t 2|) + (1 + |t 0 + t 1 + t 2|)
        linarith)
      (by
        have := abs_sub (t 0 + t 1 + t 2) (t 0 + t 2)
        have := abs_add_le (t 0) (t 2)
        rw [show t 0 + t 1 + t 2 - (t 0 + t 2) = t 1 by ring] at *
        change 1 + |t 1| ≤ (1 + |t 0|) + (1 + |t 2|) + (1 + |t 0 + t 1 + t 2|)
        linarith)
      (by
        have := abs_sub (t 0 + t 1 + t 2) (t 0 + t 1)
        have := abs_add_le (t 0) (t 1)
        rw [show t 0 + t 1 + t 2 - (t 0 + t 1) = t 2 by ring] at *
        change 1 + |t 2| ≤ (1 + |t 0|) + (1 + |t 1|) + (1 + |t 0 + t 1 + t 2|)
        linarith)
      (by
        have := abs_add_le (t 0 + t 1) (t 2)
        have := abs_add_le (t 0) (t 1)
        change 1 + |t 0 + t 1 + t 2| ≤ (1 + |t 0|) + (1 + |t 1|) + (1 + |t 2|)
        linarith)
    rw [Fin.sum_univ_four, Fin.prod_univ_four, ← mul_inv, ← mul_inv, ← mul_inv]
    exact k
  calc _ ≤ (∏ j, (e j ^ 4)⁻¹) * ((1 + ‖v‖) * ∑ j, e j) ^ 6 :=
        mul_le_mul h1 (pow_le_pow_left₀ (by positivity) h2 6) (by positivity) hP
    _ = (1 + ‖v‖) ^ 6 * ((∑ j, e j) ^ 6 * ∏ j, (e j ^ 4)⁻¹) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left key (by positivity)

/-! ### The exchange -/

/-- A product whose second factor has a bounded integral. -/
private theorem product_integrable {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    [BorelSpace A] {g : (Fin 3 → ℝ) → ℂ} {k : (Fin 3 → ℝ) → A} {f : A → (Fin 3 → ℝ) → ℂ}
    (hg : Continuous g) (hk : Continuous k)
    (hf : StronglyMeasurable fun p : A × (Fin 3 → ℝ) => f p.1 p.2) (hi : ∀ a, Integrable (f a))
    {m : (Fin 3 → ℝ) → ℝ} (hm : Integrable m) (hb : ∀ t, ‖g t‖ * ∫ w, ‖f (k t) w‖ ≤ m t) :
    Integrable fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) => g x.1 * f (k x.1) x.2 := by
  have hs : StronglyMeasurable fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) => g x.1 * f (k x.1) x.2 :=
    (hg.stronglyMeasurable.comp_measurable measurable_fst).mul
      (hf.comp_measurable ((hk.measurable.comp measurable_fst).prodMk measurable_snd))
  refine (integrable_prod_iff hs.aestronglyMeasurable).mpr
    ⟨.of_forall fun t => (hi (k t)).const_mul (g t), ?_⟩
  refine hm.mono' hs.norm.integral_prod_right'.aestronglyMeasurable (.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun w => norm_nonneg _)]
  simp only [norm_mul]
  rw [integral_const_mul]
  exact hb t

section Exchange

variable {X : Params} {ε : ℝ} (p' p : Fin 4 → ℝ) (μ α β : Fin 4) (ν : Fin 4 → Fin 4)

/-- **The energies of the photons and the spatial loop momentum together**, at fixed spatial photon
momenta. -/
theorem outside_ring_integrable (h : Physical X) (hε : 0 < ε) (v : Fin 3 → Fin 3 → ℝ) :
    Integrable fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      outerPart X ε p' p μ α β ν (joined x.1 v) * ringEnergy X ε ν (joined x.1 v) x.2 := by
  have ht := outside_tame (X := X) p' p μ α β ν hε v
  obtain ⟨A, hA⟩ := Asymptotics.isBigO_top.mp ht.bound
  obtain ⟨hi, K, hK, hb⟩ := ringEnergy_bound ν h hε
  have hj : Continuous fun t : Fin 3 → ℝ => joined t v :=
    continuous_pi fun e => (still_loop v e).continuous
  refine product_integrable ht.continuous hj (ringEnergy_measurable ν hε) hi
    (majorant_integrable.const_mul (|A| * (K * (1 + ‖v‖) ^ 6) * 36864)) fun t => ?_
  have h1 := hA t
  rw [Real.norm_of_nonneg (by positivity)] at h1
  calc _ ≤ (|A| * ∏ j, ((1 + ‖flowR (joined t v) j‖) ^ 4)⁻¹) * (K * (1 + ‖joined t v‖) ^ 6) :=
        mul_le_mul (h1.trans (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity))) (hb _)
          (integral_nonneg fun w => norm_nonneg _) (by positivity)
    _ = |A| * K * ((∏ j, ((1 + ‖flowR (joined t v) j‖) ^ 4)⁻¹) * (1 + ‖joined t v‖) ^ 6) := by
        ring
    _ ≤ |A| * K * ((1 + ‖v‖) ^ 6 * (36864 * majorant t)) :=
        mul_le_mul_of_nonneg_left (energies_le t v) (by positivity)
    _ = _ := by ring

/-- The constant of the vertices and of the four loop integrals. -/
private noncomputable abbrev start (X : Params) : ℂ :=
  -(I * (X.e : ℂ) ^ 9 / (2 * Real.pi) ^ 16)

private theorem sum_raw_snoc (D : Ct) (k : Fin 3 → Momentum) (q : Momentum) :
    ∑ i, ∑ a, Ring.raw { X with ε := ε } D (Ring.graphD i a) p' p (α, β, μ)
      (Fin.snoc k q : Fin 4 → Momentum) = start X * ∑ ν, outerPart X ε p' p μ α β ν k *
        ringSumAt X ε (photon fun j => realE (partialSums k j)) ν (realE q) := by
  have h := sum_raw X D ε p' p μ α β (Fin.snoc k q : Fin 4 → Momentum)
  have e1 : (fun s : Fin 3 => (Fin.snoc k q : Fin 4 → Momentum) s.castSucc) = k :=
    funext fun s => Fin.snoc_castSucc (α := fun _ => Momentum) q k s
  have e2 : (Fin.snoc k q : Fin 4 → Momentum) 3 = q :=
    Fin.snoc_last (α := fun _ => Momentum) q k
  simp only [e1, e2] at h
  exact h

/-- **The amplitude of IV(d) as an integral over the momenta of the three lines.** The hypothesis
`hbox` is the value of the energy-first integral over the momentum of the closed loop. -/
theorem amplitudeIVd_outer_of {D : Ct} (h : Physical X) (hd : lower X D) (hε : 0 < ε)
    (hbox : ∀ (a : Fin 3 → Fin 4 → ℝ) (ν : Fin 4 → Fin 4),
      energyFirstIntegral (fun q => ringSumAt X ε (photon fun j => realE (a j)) ν (realE q)) =
        I * (Real.pi : ℂ) ^ 2 * boxAt X ε (photon fun j => realE (a j)) ν) :
    jointEnergyFirstIntegrable 3
        (fun a => front X * outerKer X ε (fun j μ => (a j μ : ℂ)) p' p μ α β) ∧
      Ring.amplitudeIVd X D p' p ε μ α β = front X * jointEnergyFirstIntegral 3 fun a =>
        outerKer X ε (fun j μ => (a j μ : ℂ)) p' p μ α β := by
  obtain ⟨hF, hA⟩ := amplitudeIVd_eq h hd hε p' p μ α β
  -- the energy integral of the loop
  have e1 (k : Fin 3 → Momentum) (w : Fin 3 → ℝ) : ∫ s : ℝ, (∑ i, ∑ a, Ring.raw
      { X with ε := ε } D (Ring.graphD i a) p' p (α, β, μ)
        (Fin.snoc k (Fin.cons s w : Fin 4 → ℝ) : Fin 4 → Momentum)) =
      start X * ∑ ν, outerPart X ε p' p μ α β ν k * ringEnergy X ε ν k w := by
    simp only [sum_raw_snoc]
    rw [integral_const_mul, integral_finsetSum _ fun ν _ =>
      (ringSumAt_energy ν hε k w).const_mul _]
    simp only [integral_const_mul, ringEnergy]
  obtain ⟨i1, i2⟩ := integrate_last hF fun v => by
    simp only [e1]
    exact (integrable_finsetSum _ fun ν _ =>
      outside_ring_integrable p' p μ α β ν h hε v).const_mul _
  -- the spatial integral of the loop
  have e2 : (fun k : Fin 3 → Momentum => energyFirstIntegral fun q => ∑ i, ∑ a, Ring.raw
      { X with ε := ε } D (Ring.graphD i a) p' p (α, β, μ) (Fin.snoc k q : Fin 4 → Momentum)) =
      fun k => I * (front X * outerKer X ε (fun j μ => (partialSums k j μ : ℂ)) p' p μ α β) := by
    funext k
    unfold energyFirstIntegral
    simp only [e1]
    rw [integral_const_mul, integral_finsetSum _ fun ν _ =>
      ((ringEnergy_bound ν h hε).1 k).const_mul _]
    have e3 (ν) : ∫ w, ringEnergy X ε ν k w = I * (Real.pi : ℂ) ^ 2 *
      boxAt X ε (photon fun j => realE (partialSums k j)) ν := hbox (partialSums k) ν
    simp only [integral_const_mul, e3]
    have e4 : outerKer X ε (fun j μ => (partialSums k j μ : ℂ)) p' p μ α β =
        ∑ ν, outerPart X ε p' p μ α β ν k *
          boxAt X ε (photon fun j => realE (partialSums k j)) ν := by
      simp only [outerKer, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun ν _ => ?_
      simp only [outerPart, realE]
      ring
    rw [e4, front, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp only [start]
    ring
  -- the momenta of the lines
  set M : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; -1, 1, 0; 0, -1, 1] with hM
  have hdet : IsUnit M.det := by
    have : M.det = 1 := by decide
    rw [this]
    exact isUnit_one
  have e5 (a : Fin 3 → Fin 4 → ℝ) : partialSums (fun s => ∑ r, M s r • a r) = a := by
    funext j κ
    fin_cases j <;> simp [partialSums, hM, Fin.sum_univ_three]
  rw [e2] at i1 i2
  have j1 := QED.TwoLoop.NestedVP.jointEnergyFirstIntegrable_comp_matrix_add 3 _ M hdet 0 i1
  have j2 := QED.TwoLoop.JointIntegralInvariance.jointEnergyFirstIntegral_comp_matrix 3
    (fun k => I * (front X * outerKer X ε (fun j μ => (partialSums k j μ : ℂ)) p' p μ α β)) M hdet
  simp only [add_zero, e5] at j1 j2
  have pull (c : ℂ) (G : (Fin 3 → Fin 4 → ℝ) → ℂ) :
      jointEnergyFirstIntegral 3 (fun a => c * G a) = c * jointEnergyFirstIntegral 3 G := by
    simp only [jointEnergyFirstIntegral, integral_const_mul]
  constructor
  · refine ⟨fun v => ((j1.1 v).const_mul (-I)).congr (.of_forall fun t => ?_),
      (j1.2.const_mul (-I)).congr (.of_forall fun v => ?_)⟩
    · simp only
      rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
    · simp only [integral_const_mul]
      rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  · rw [hA, i2, ← j2, pull, pull, ← mul_assoc, one_div, inv_mul_cancel₀ I_ne_zero, one_mul]

end Exchange

/-- The integrand of the three outer momenta is integrable in the energy-first sense. -/
theorem outerKer_integrable {X : Params} {D : Ct} (h : Physical X) (hd : lower X D) {ε : ℝ}
    (hε : 0 < ε) (p' p : Momentum) (μ α β : Fin 4) : jointEnergyFirstIntegrable 3 fun a =>
      front X * outerKer X ε (fun j μ => (a j μ : ℂ)) p' p μ α β :=
  (amplitudeIVd_outer_of p' p μ α β h hd hε fun a ν => integral_ringSumAt h hε a ν).1

/-- **The amplitude of IV(d) as an integral over the momenta of the three lines.** The closed loop
is integrated first, energy before spatial momentum, and the outer momenta are changed to the
partial sums of the photon momenta. -/
theorem amplitudeIVd_outer {X : Params} {D : Ct} (h : Physical X) (hd : lower X D) {ε : ℝ}
    (hε : 0 < ε) (p' p : Momentum) (μ α β : Fin 4) :
    Ring.amplitudeIVd X D p' p ε μ α β = front X * jointEnergyFirstIntegral 3 fun a =>
      outerKer X ε (fun j μ => (a j μ : ℂ)) p' p μ α β :=
  (amplitudeIVd_outer_of p' p μ α β h hd hε fun a ν => integral_ringSumAt h hε a ν).2

end QED.FourLoop.InnerLight

end
