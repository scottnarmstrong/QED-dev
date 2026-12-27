/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.TraceMassRows
public import QED.FourLoop.SetOneD.TraceMassScale
public import QED.FourLoop.SetOneD.TraceMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The loops with one or two mass insertions and no photon

`noPhotonIntegral` proves `NoPhotonIntegral`: for a word without photons, after the sum over the
flavours, the integral over the loop momentum is an integral over the parameters of the electron
lines, and both converge absolutely. `noPhotonExpansion` proves `NoPhotonExpansion`: the loops with
one or two mass insertions and no photon as integrals over the parameters of the electron lines, in
the form of `Expansion`.
-/

@[expose] public section

open MeasureTheory Set QED.WickModel QED.OrderNine QED.PowerCounting QED.Numerical.Level
open QED.ThreeLoopE.SetEGauss
open QED.ChainProof.SetEThree (posT measurableSet_posT)

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

variable {X : Params} {r : ℕ} (l : List (Letter 0))

/-! ### The densities as curves in the squared external momentum -/

theorem expCurve_sum {n : ℕ} (l : List (Letter n)) (R : ℝ)
    (Q : List (Fin 9 × Fin 9) → Fin 4 → ℝ) (z : ℝ) :
    expCurve R (fun k => massSum l fun P => Q P k) z = massSum l fun P => expCurve R (Q P) z := by
  simp only [expCurve]
  rw [← massSum_mul]
  congr 1
  simp only [mul_comm _ (z ^ _)]
  exact massSum_sum Finset.univ l (fun k : Fin 4 => z ^ (k : ℕ)) fun k P => Q P k

theorem massDensity_curve {n m : ℕ} (l : List (Letter n)) (t : Fin n → ℝ) (κ : ℝ)
    (α : Fin m → ℝ) :
    massDensity l t κ α = expCurve (massRate l t α) (massCoeff l t α) (κ ^ 2) := by
  unfold massCoeff
  simp only [massSum_mul]
  rw [expCurve_sum]
  simp only [massDensity, massSum_mul]
  refine massSum_congr fun q _ => ?_
  rw [pairMean_coeff, expCurve, sub_eq_add_neg, Real.exp_add, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [massRate]; ring

/-- The sum over the flavours in the parameters of the electron lines, by the rows of the
table. -/
theorem flavour_density (hX : Regulated X) (hr : r = 1 ∨ r = 2) (hl : l ∈ loopWords 0 r) (κ : ℝ)
    (α : Fin (r + 2) → ℝ) :
    ∑ f, (flavors X).coeff f * relMass X f ^ (2 * (r + 3)) *
      massDensity l ![] (κ / relMass X f) (fun i => relMass X f ^ 2 * α i) =
      expCurve (massRate l ![] α) (fun k => massSum l fun P => rowCoeff X l r P k α) (κ ^ 2) := by
  have hm : r + 2 ≤ 6 := by omega
  have h (k : Fin 4) : ∑ f, (flavors X).coeff f * relMass X f ^ (2 * (r + 3)) *
      (massCoeff l ![] (fun i => relMass X f ^ 2 * α i) k / (relMass X f ^ 2) ^ (k : ℕ)) =
        massSum l fun P => rowCoeff X l r P k α := by
    have h1 := noneCoeff_rows l hX hr hl k α
    rw [noneCoeff] at h1
    refine mul_left_cancel₀ (div_ne_zero (pow_ne_zero r ?_) three_ne_zero) h1
    norm_num
  simp only [← h]
  have e (f : Fields) : (flavors X).coeff f * relMass X f ^ (2 * (r + 3)) *
      massDensity l ![] (κ / relMass X f) (fun i => relMass X f ^ 2 * α i) =
      expCurve (massRate l ![] α) (fun k => (flavors X).coeff f * relMass X f ^ (2 * (r + 3)) *
        (massCoeff l ![] (fun i => relMass X f ^ 2 * α i) k / (relMass X f ^ 2) ^ (k : ℕ)))
          (κ ^ 2) := by
    have hM : relMass X f ≠ 0 := (lt_of_lt_of_le one_pos (relMass_ge hX f)).ne'
    rw [massDensity_curve, ← (curve_units hM _ _ _ κ).1, massRate_smul l hm (pow_ne_zero 2 hM),
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hM)]
  simp only [e, expCurve, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

/-! ### The integral over the loop momentum -/

theorem bareMom_units {M : ℝ} (κ : ℝ) (x : Vec) {i : Fin 9} (hi : (i : ℕ) < 6) :
    bareMom l (κ / M) (M⁻¹ • x) i = M⁻¹ • bareMom l κ x i := by
  funext μ
  rw [Pi.smul_apply, bareMom_apply l _ _ hi, bareMom_apply l _ _ hi, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul]
  ring

theorem dotE_units (c : ℝ) (v w : Vec) : dotE (c • v) (c • w) = c ^ 2 * dotE v w := by
  simp only [dotE, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem pairs_units {M : ℝ} (κ : ℝ) (x : Vec) {P : List (Fin 9 × Fin 9)}
    (hP : ∀ p ∈ P, (p.1 : ℕ) < 6 ∧ (p.2 : ℕ) < 6) :
    pairProduct (bareMom l (κ / M) (M⁻¹ • x)) P =
      (M⁻¹ ^ 2) ^ P.length * pairProduct (bareMom l κ x) P := by
  induction P with
  | nil => simp [pairProduct]
  | cons p P ih =>
    have h1 := ih fun q hq => hP q (List.mem_cons_of_mem _ hq)
    obtain ⟨a, b⟩ := hP p List.mem_cons_self
    unfold pairProduct at h1 ⊢
    rw [List.map_cons, List.prod_cons, h1, List.map_cons, List.prod_cons,
      bareMom_units l κ x a, bareMom_units l κ x b, dotE_units, List.length_cons, pow_succ]
    ring

/-- The product over the lines of a word as a product over their numbers. -/
theorem prod_lines {m : ℕ} (hm : m ≤ 9) (g : Fin 9 → ℝ) :
    ∏ i ∈ Finset.univ.filter fun i : Fin 9 => (i : ℕ) < m, g i =
      ∏ i : Fin m, g (Fin.castLE hm i) := by
  refine (Finset.prod_bij (fun (i : Fin m) _ => Fin.castLE hm i) (fun i _ => ?_)
    (fun i _ j _ h => Fin.castLE_injective hm h) (fun j hj => ?_) fun i _ => rfl).symm
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩
  · exact ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩

/-- **The integral over the loop momentum of a word without photons**, after the sum over the
flavours, in the parameters of the electron lines. -/
theorem noPhotonIntegral : NoPhotonIntegral := by
  intro X hX r hr l hl κ v F G
  have hm : r + 2 ≤ 6 := by omega
  have hrow := bare_rows hr hl
  have hF : F = fun x => massSum l fun P =>
      pairProduct (bareMom l κ x) P * flavourLines X l κ (r + 1 - P.length) hm x := by
    funext x
    have e (f : Fields) : (flavors X).coeff f * (relMass X f)⁻¹ ^ 2 *
        (massSum l (pairProduct (v f x)) *
          ∏ i ∈ Finset.univ.filter fun i : Fin 9 => (i : ℕ) < r + 2,
            (dotE (v f x i) (v f x i) + 1)⁻¹) =
        (flavors X).coeff f * massSum l fun P => relMass X f ^ (2 * (r + 1 - P.length)) *
          (∏ i : Fin (r + 2),
            (dotE (bareMom l κ x (Fin.castLE (hm.trans (by norm_num)) i))
              (bareMom l κ x (Fin.castLE (hm.trans (by norm_num)) i)) + relMass X f ^ 2)⁻¹) *
            pairProduct (bareMom l κ x) P := by
      set M := relMass X f
      have hM : M ≠ 0 := (lt_of_lt_of_le one_pos (relMass_ge hX f)).ne'
      have h1 : ∏ i ∈ Finset.univ.filter fun i : Fin 9 => (i : ℕ) < r + 2,
          (dotE (v f x i) (v f x i) + 1)⁻¹ = (M ^ 2) ^ (r + 2) * ∏ i : Fin (r + 2),
            (dotE (bareMom l κ x (Fin.castLE (hm.trans (by norm_num)) i))
              (bareMom l κ x (Fin.castLE (hm.trans (by norm_num)) i)) + M ^ 2)⁻¹ := by
        rw [prod_lines (hm.trans (by norm_num))]
        have h2 : (M ^ 2) ^ (r + 2) = ∏ _i : Fin (r + 2), M ^ 2 := by simp
        rw [h2, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        have h3 : v f x (Fin.castLE (hm.trans (by norm_num)) i) =
            M⁻¹ • bareMom l κ x (Fin.castLE (hm.trans (by norm_num)) i) :=
          bareMom_units l κ x (i.2.trans_le hm)
        have h4 := dotE_nonneg (bareMom l κ x (Fin.castLE (hm.trans (by norm_num)) i))
        have h5 : 0 < M ^ 2 := by positivity
        rw [h3, dotE_units]
        have h6 : dotE (bareMom l κ x (Fin.castLE (hm.trans (by norm_num)) i))
          (bareMom l κ x (Fin.castLE (hm.trans (by norm_num)) i)) + M ^ 2 ≠ 0 := by positivity
        have h7 : M⁻¹ ^ 2 * dotE (bareMom l κ x (Fin.castLE (hm.trans (by norm_num)) i))
          (bareMom l κ x (Fin.castLE (hm.trans (by norm_num)) i)) + 1 ≠ 0 := by positivity
        field_simp
      rw [h1, mul_assoc, mul_comm (massSum _ _), ← mul_assoc (M⁻¹ ^ 2), massSum_mul]
      congr 1
      refine massSum_congr fun q hq => ?_
      have h8 : pairProduct (v f x) q.2 = (M⁻¹ ^ 2) ^ q.2.length *
          pairProduct (bareMom l κ x) q.2 := pairs_units l κ x (hrow q hq).2.2
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hrow q hq).2.1
      have h9 : r + 1 - q.2.length = d + 1 := by omega
      have h10 : (M ^ 2) ^ (r + 2) = M ^ (2 * (d + 1)) * (M ^ 2) ^ q.2.length * M ^ 2 := by
        rw [show r + 2 = d + 1 + q.2.length + 1 by omega, pow_succ, pow_add, ← pow_mul M 2 (d + 1)]
      rw [h8, h9, h10, inv_pow M 2, inv_pow (M ^ 2) q.2.length]
      field_simp
    simp only [F, e]
    rw [massSum_sum]
    refine massSum_congr fun q _ => ?_
    rw [flavourLines, Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => by ring
  have hG : G = fun α => massSum l fun P => flavourSum X (r + 1 - P.length) (total α) *
      ((total α)⁻¹ ^ 2 * Real.exp (-(κ ^ 2 * massRate l ![] α)) *
        pairMean (cov (massRow l) (massParam ![] α))
          (mean (massRow l) (massExt l) (massParam ![] α)) (κ ^ 2) P) := by
    funext α
    refine (flavour_density l hX hr hl κ α).trans ?_
    rw [expCurve_sum]
    refine massSum_congr fun q _ => ?_
    rw [pairMean_coeff, expCurve, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [rowCoeff]; ring
  have h (q) (hq : q ∈ massTable l) :=
    bare_product (X := X) l hX κ hm (hrow q hq).1 (hrow q hq).2.1 (hrow q hq).2.2
  obtain ⟨f1, f2⟩ := massSum_integral (μ := volume) l (F := fun P x =>
    pairProduct (bareMom l κ x) P * flavourLines X l κ (r + 1 - P.length) hm x)
    fun q hq => (h q hq).1
  obtain ⟨g1, g2⟩ := massSum_integral (μ := volume.restrict (posT (r + 2))) l
    (F := fun P α => flavourSum X (r + 1 - P.length) (total α) *
      ((total α)⁻¹ ^ 2 * Real.exp (-(κ ^ 2 * massRate l ![] α)) *
        pairMean (cov (massRow l) (massParam ![] α))
          (mean (massRow l) (massExt l) (massParam ![] α)) (κ ^ 2) P)) fun q hq => (h q hq).2.1
  refine ⟨?_, ?_, ?_⟩
  · rw [hF]
    exact f1
  · rw [hG]
    exact g1
  · rw [hF, hG, f2, g2, massSum_mul]
    exact massSum_congr fun q hq => (h q hq).2.2

/-! ### Integrability of the coefficients -/

theorem bareRate_bounds (hm : r + 2 ≤ 6) {α : Fin (r + 2) → ℝ} (hα : α ∈ posT (r + 2)) :
    0 ≤ massRate l ![] α ∧ massRate l ![] α ≤ total α := by
  have hs := total_pos hα
  obtain ⟨h0, h1⟩ := share_bounds l hm hα hs
  set σ := carried l α hm / total α with hσ
  have e : massRate l ![] α = total α * (σ * (1 - σ)) := by
    rw [rate_bare l α hm, hσ]
    field_simp
  rw [e]
  have h2 : 0 ≤ σ * (1 - σ) := mul_nonneg h0 (sub_nonneg.mpr h1)
  exact ⟨mul_nonneg hs.le h2, mul_le_of_le_one_right hs.le (by nlinarith)⟩

theorem total_meas {m : ℕ} : Measurable (total : (Fin m → ℝ) → ℝ) := by
  unfold total
  fun_prop

theorem carried_meas {m : ℕ} (hm : m ≤ 6) : Measurable fun α : Fin m → ℝ => carried l α hm := by
  unfold carried
  fun_prop

theorem bareRate_meas (hm : r + 2 ≤ 6) : Measurable fun α : Fin (r + 2) → ℝ =>
    massRate l ![] α := by
  have h1 := carried_meas l hm
  have h2 := total_meas (m := r + 2)
  simp only [rate_bare l _ hm]
  fun_prop

/-- **The coefficients of a row are integrable**, also with the rate in front. -/
theorem rowCoeff_integrable (hX : Regulated X) (hm : r + 2 ≤ 6) {P : List (Fin 9 × Fin 9)}
    (hP : BareRow r P) {j : ℕ} (hj : j ≤ 1) (k : Fin 4) :
    IntegrableOn (fun α => massRate l ![] α ^ j * rowCoeff X l r P k α) (posT (r + 2)) := by
  obtain ⟨C, hC, hw⟩ := weight_le hX hP.2.1
  have e (α : Fin (r + 2) → ℝ) : rowCoeff X l r P k α = flavourSum X (r + 1 - P.length) (total α) *
      ((total α)⁻¹ ^ 2 * pairCoeff (fun _ _ => (total α)⁻¹ * (1 / 2)) (bareMean l hm α) P k) := by
    rw [rowCoeff, coeff_bare l hm α hP]
  have ht := total_meas (m := r + 2)
  have hmeas : Measurable fun α => massRate l ![] α ^ j * rowCoeff X l r P k α := by
    simp only [e]
    refine ((bareRate_meas l hm).pow_const j).mul (Measurable.mul ?_ (Measurable.mul ?_ ?_))
    · unfold flavourSum
      fun_prop
    · fun_prop
    · refine pairCoeff_meas hP.1 (fun _ _ => by fun_prop) (fun i => ?_) k
      have := carried_meas l hm
      unfold bareMean
      fun_prop
  refine ((total_majorant r).const_mul (48 * C)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_posT _)] with α hα
  have hs := total_pos hα
  have hi : 0 < (total α)⁻¹ := inv_pos.mpr hs
  obtain ⟨r0, r1⟩ := bareRate_bounds l hm hα
  obtain ⟨σ0, σ1⟩ := share_bounds l hm hα hs
  have hmu (i : Fin 9) : |bareMean l hm α i| ≤ 1 := by
    rw [bareMean, abs_le]
    rcases carry_cases l i with h | h <;> rw [h] <;> constructor <;> linarith
  obtain ⟨b1, b2⟩ := pairCoeff_le (c := fun _ _ => 1 / 2) (m := bareMean l hm α) hP.1
    (fun _ _ => by norm_num [abs_le]) (fun i i' => by
      rw [abs_mul]
      exact (mul_le_mul (hmu i) (hmu i') (abs_nonneg _) zero_le_one).trans (one_mul 1).le) k
  set s := total α with hsdef
  have h1 : |pairCoeff (fun _ _ => s⁻¹ * (1 / 2)) (bareMean l hm α) P k| ≤
      24 * (1 + s⁻¹) ^ P.length := by
    rw [pairCoeff_smul (c := fun _ _ => 1 / 2) hP.1 hs.ne' k]
    rcases lt_or_ge P.length (k : ℕ) with h | h
    · rw [b2 h, mul_zero, abs_zero]
      positivity
    · have h2 : s⁻¹ ^ P.length * s ^ (k : ℕ) = s⁻¹ ^ (P.length - k) := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
        rw [hd, Nat.add_sub_cancel_left, pow_add, inv_pow, inv_pow]
        field_simp
      have h3 : s⁻¹ ^ (P.length - k) ≤ (1 + s⁻¹) ^ P.length :=
        (pow_le_pow_left₀ hi.le (by linarith) _).trans
          (pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _))
      rw [h2, abs_mul, abs_of_pos (by positivity), mul_comm 24]
      exact mul_le_mul h3 b1 (abs_nonneg _) (by positivity)
  have h4 : massRate l ![] α ^ j ≤ 2 * Real.exp (s / 2) := by
    have h5 : 1 + s ≤ 2 * Real.exp (s / 2) := by linarith [Real.add_one_le_exp (s / 2)]
    refine le_trans ?_ h5
    interval_cases j
    · rw [pow_zero]; linarith
    · rw [pow_one]; linarith
  have h6 : |rowCoeff X l r P k α| ≤ 24 * (C * ((1 + s⁻¹) ^ (r + 1) * Real.exp (-s))) := by
    rw [e, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < s⁻¹ ^ 2)]
    calc _ ≤ |flavourSum X (r + 1 - P.length) s| * (s⁻¹ ^ 2 * (24 * (1 + s⁻¹) ^ P.length)) := by
          gcongr
      _ = 24 * (|flavourSum X (r + 1 - P.length) s| * (s⁻¹ ^ 2 * (1 + s⁻¹) ^ P.length)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hw s hs) (by norm_num)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg r0 j)]
  refine (mul_le_mul h4 h6 (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
  have h7 : Real.exp (-(s / 2)) = Real.exp (s / 2) * Real.exp (-s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h7]
  ring

theorem noneCoeff_integrable (hX : Regulated X) (hr : r = 1 ∨ r = 2) (hl : l ∈ loopWords 0 r)
    {j : ℕ} (hj : j ≤ 1) (k : Fin 4) :
    IntegrableOn (fun α => massRate l ![] α ^ j * noneCoeff X r l k α) (posT (r + 2)) := by
  have h := (massSum_integral (μ := volume.restrict (posT (r + 2))) l
    (F := fun P α => massRate l ![] α ^ j * rowCoeff X l r P k α) fun q hq =>
      rowCoeff_integrable l hX (by omega) (bare_rows hr hl q hq) hj k).1
  refine (h.const_mul ((-1) ^ r / 3)).congr (ae_of_all _ fun α => ?_)
  simp only
  rw [noneCoeff_rows l hX hr hl, ← massSum_mul]
  ring

/-! ### The loops -/

/-- The loops without photons as integrals over the loop momentum of the single words. -/
theorem loopTensor_none (hX : Regulated X) (hr : r = 1 ∨ r = 2) {κ : ℝ} (hκ : κ ≠ 0) :
    loopTensor X 0 r ![] κ = ∑ l ∈ loopWords 0 r, (-1) ^ r / 3 *
      ∫ α in posT (r + 2), ∑ f, (flavors X).coeff f * relMass X f ^ (2 * (r + 3)) *
        massDensity l ![] (κ / relMass X f) fun i => relMass X f ^ 2 * α i := by
  have hmem : (0, r) ∈ [(2, 0), (1, 1), (0, 1), (0, 2)] := by rcases hr with rfl | rfl <;> simp
  have hmem' : (0, r) ∈ [(1, 1), (0, 1), (0, 2)] := by rcases hr with rfl | rfl <;> simp
  have ht : ∀ i : Fin 0, 0 < (![] : Fin 0 → ℝ) i := fun i => i.elim0
  rw [← loopTensorAt_two, Trace.component_third X ![] κ (leg_vanishes hX hmem ht hκ)]
  let F : List (Letter 0) → Vec → ℝ := fun l x => ∑ f, (flavors X).coeff f *
    (relMass X f)⁻¹ ^ 2 * (massSum l (pairProduct
      (massMom l (κ / relMass X f) ((relMass X f)⁻¹ • x, ![]))) *
        ∏ i ∈ Finset.univ.filter fun i : Fin 9 => (i : ℕ) < r + 2,
          (dotE (massMom l (κ / relMass X f) ((relMass X f)⁻¹ • x, ![]) i)
            (massMom l (κ / relMass X f) ((relMass X f)⁻¹ • x, ![]) i) + 1)⁻¹)
  have hF (l) (hl : l ∈ loopWords 0 r) := noPhotonIntegral X hX r hr l hl κ
  have hp (z : Vec × (Fin 0 → Vec)) :
      ∑ a, (Minkowski.metric a a : ℂ) * loopIntegrandAt a X 0 r ![] κ z =
        ((-4 * (-1) ^ r * ∑ l ∈ loopWords 0 r, F l z.1 : ℝ) : ℂ) := by
    have h1 (a : Fin 4) : (Minkowski.metric a a : ℂ) * loopIntegrandAt a X 0 r ![] κ z =
        ∑ l ∈ loopWords 0 r, ∑ f, ((flavors X).coeff f : ℂ) * (-(relMass X f : ℂ)) ^ r *
          ((Minkowski.metric a a : ℂ) *
            wordTraceAt a (relMass X f) z.1 ![0, κ, 0, 0] z.2 l) := by
      rw [loopIntegrandAt, Finset.sum_comm]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, neg_zero, Real.exp_zero,
        Complex.ofReal_one, one_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun l _ => by ring
    simp only [h1]
    rw [Finset.sum_comm, Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.sum_comm, Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.mul_sum]
    have hM : relMass X f ≠ 0 := (lt_of_lt_of_le one_pos (relMass_ge hX f)).ne'
    have hc : (relMass X f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM
    have h2 (a : Fin 4) : wordTraceAt a (relMass X f) z.1 ![0, κ, 0, 0] z.2 l =
        ((relMass X f : ℂ)⁻¹) ^ (r + 2) *
          wordTraceAt a 1 ((relMass X f)⁻¹ • z.1) ![0, κ / relMass X f, 0, 0] ![] l := by
      have h3 := trace_one a hM l ((relMass X f)⁻¹ • z.1) ![] κ
      rw [smul_smul, mul_inv_cancel₀ hM, one_smul, Euclid.length_word hl] at h3
      rw [Subsingleton.elim z.2 (relMass X f • ![]), h3]
      congr 2
      omega
    have h4 := Trace.massTraceStatement 0 r hmem' l hl ((relMass X f)⁻¹ • z.1, ![])
      (κ / relMass X f)
    simp only [h2]
    have h5 (a : Fin 4) (w : ℂ) (T : ℂ) : (Minkowski.metric a a : ℂ) * (w * T) =
        w * ((Minkowski.metric a a : ℂ) * T) := by ring
    simp only [h5, ← Finset.mul_sum]
    simp only at h4
    rw [h4, show 2 * 0 + 2 + r = r + 2 by omega]
    push_cast
    rw [neg_pow, pow_add, inv_pow _ r]
    field_simp
  have hS : ∑ a, (Minkowski.metric a a : ℂ) * ∫ z, loopIntegrandAt a X 0 r ![] κ z =
      ((-4 * (-1) ^ r * ∑ l ∈ loopWords 0 r, ∫ x, F l x : ℝ) : ℂ) := by
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun a _ => (loop_integrable hX a hmem ht κ).const_mul _]
    simp only [hp]
    rw [integral_complex_ofReal, integral_const_mul]
    have h6 : ∫ z : Vec × (Fin 0 → Vec), ∑ l ∈ loopWords 0 r, F l z.1 =
        ∫ x, ∑ l ∈ loopWords 0 r, F l x := by
      have := integral_fun_fst (μ := (volume : Measure Vec))
        (ν := (volume : Measure (Fin 0 → Vec))) fun x => ∑ l ∈ loopWords 0 r, F l x
      rw [Measure.volume_eq_prod, this]
      simp [Measure.real, volume_pi]
    rw [h6, integral_finsetSum _ fun l hl => (hF l hl).1]
  have hR : ∑ a, Minkowski.metric a a * loopTensorAt a X 0 r ![] κ = -(4 * Real.pi ^ 2)⁻¹ *
      (∑ a, (Minkowski.metric a a : ℂ) * ∫ z, loopIntegrandAt a X 0 r ![] κ z).re := by
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.re_ofReal_mul, loopTensorAt]
    norm_num [Nat.factorial]
    ring
  rw [hR, hS, Complex.ofReal_re, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hpi := Real.pi_ne_zero
  have h7 : ∫ x, F l x = _ := (hF l hl).2.2
  rw [h7]
  field_simp

/-- **The loops with one or two mass insertions and no photon in the parameters of the electron
lines.** -/
theorem noPhotonExpansion : NoPhotonExpansion := by
  intro X hX r hr
  have hm : r + 2 ≤ 6 := by omega
  have hmem : (0, r) ∈ [(2, 0), (1, 1), (0, 1), (0, 2)] := by rcases hr with rfl | rfl <;> simp
  refine ⟨fun l => ?_, fun l => ?_, fun l k => ?_, fun l k => ?_, fun κ hκ => ?_, ?_⟩
  · exact (bareRate_meas l.1 hm).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (measurableSet_posT _)] with α hα
    exact (bareRate_bounds l.1 hm hα).1
  · have h := noneCoeff_integrable l.1 hX hr l.2 (j := 0) (by norm_num) k
    simp only [pow_zero, one_mul] at h
    exact h
  · have h := noneCoeff_integrable l.1 hX hr l.2 (j := 1) le_rfl k
    simp only [pow_one] at h
    exact h
  · rw [loopTensor_none hX hr hκ, ← Finset.sum_coe_sort (loopWords 0 r)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun α => ?_)
    simp only
    rw [flavour_density l.1 hX hr l.2 κ α]
    simp only [noneCoeff_rows l.1 hX hr l.2, expCurve, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  · have h := tensor_cont hX 2 hmem (t := ![]) fun i => i.elim0
    have e : loopTensorAt 2 X 0 r ![] = loopTensor X 0 r ![] :=
      funext fun κ => loopTensorAt_two _ _ _ _ _
    rwa [e] at h

end

end QED.FourLoop.QuenchedLoop.Electron
end
