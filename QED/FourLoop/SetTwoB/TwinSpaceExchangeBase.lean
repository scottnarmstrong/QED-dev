/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceMomentum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Integration over the parameters at fixed momenta

The parameter integral of a monomial is a product of one-dimensional integrals: powers of the
electron lines and resolvent differences of the photons. Five parameters and the four parameters
of a graph without second line are treated together.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space.Swap
noncomputable section
variable {a b x y s t : ℝ} {A B C d : ℂ} {n : ℕ} {T : Term}

/-! ### One parameter -/

theorem power_int (k : ℕ) (hd : 0 < d.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ k * Complex.exp (-(t * d))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := k) (b := d.re)
    (by have := k.cast_nonneg (α := ℝ); linarith) one_pos hd
  refine Integrable.mono' h (by fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
  have ht' : (0 : ℝ) < t := ht
  simp [Complex.norm_exp, abs_of_pos ht', mul_comm]

theorem power_tends (k : ℕ) (hd : 0 < d.re) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ k * Complex.exp (-(t * d))) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) d.re hd)
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp [Complex.norm_exp, abs_of_pos ht, mul_comm]

theorem power_value (hd : 0 < d.re) : ∀ k : ℕ,
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ k * Complex.exp (-(t * d)) = k.factorial * (d ^ (k + 1))⁻¹
  | 0 => by
    have h := integral_exp_mul_complex_Ioi (a := -d) (by simpa using hd) 0
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
    rw [← neg_neg d⁻¹, ← inv_neg]
    simpa [mul_comm, neg_div] using h
  | k + 1 => by
    have hd0 : d ≠ 0 := fun h => by simp [h] at hd
    have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ) ^ (k + 1) * Complex.exp (-(t * d)))
        ((k + 1 : ℕ) * ((t : ℂ) ^ k * Complex.exp (-(t * d))) -
          d * ((t : ℂ) ^ (k + 1) * Complex.exp (-(t * d)))) t := fun t => by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      exact ((h1.pow (k + 1)).mul (h1.mul_const d).neg.cexp).congr_deriv (by
        simp only [Pi.pow_apply, Pi.neg_apply, Nat.add_sub_cancel]; ring)
    have h1 := (power_int k hd).const_mul ((k + 1 : ℕ) : ℂ)
    have h2 := (power_int (k + 1) hd).const_mul d
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hder t) (h1.sub h2)
      (power_tends (k + 1) hd)
    rw [integral_sub h1 h2, integral_const_mul, integral_const_mul, power_value hd k] at h
    simp only [Complex.ofReal_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, zero_mul, sub_zero] at h
    refine mul_left_cancel₀ hd0 ((sub_eq_zero.1 h).symm.trans ?_)
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- The factor of an electron line. -/
def fermion (n : ℕ) (d : ℂ) (t : ℝ) : ℂ := (slot n t : ℂ) * Complex.exp (-(t * d))
/-- The factor of a photon. -/
def photon (a x s t : ℝ) : ℂ := (drop a x t : ℂ) * Complex.exp (-(t * (s : ℂ)))

theorem fermion_int (hn : 1 ≤ n) (hd : 0 < d.re) : IntegrableOn (fermion n d) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), fermion n d t = (d ^ n)⁻¹ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have he : fermion (k + 1) d = fun t : ℝ => ((k.factorial : ℂ))⁻¹ *
      ((t : ℂ) ^ k * Complex.exp (-(t * d))) := by
    funext t
    simp only [fermion, slot, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
      Nat.add_sub_cancel]
    push_cast
    ring
  rw [he]
  refine ⟨(power_int k hd).const_mul _, ?_⟩
  rw [integral_const_mul, power_value hd,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)]

theorem photon_int (ha : 0 < s + a) (hx : 0 < s + x) : IntegrableOn (photon a x s) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), photon a x s t = (gap a x s : ℂ) := by
  have h₁ : 0 < ((s + a : ℝ) : ℂ).re := by simpa using ha
  have h₂ : 0 < ((s + x : ℝ) : ℂ).re := by simpa using hx
  have he : photon a x s = fun t : ℝ =>
      (t : ℂ) ^ 0 * Complex.exp (-(t * ((s + a : ℝ) : ℂ))) -
        (t : ℂ) ^ 0 * Complex.exp (-(t * ((s + x : ℝ) : ℂ))) := by
    funext t
    simp only [photon, drop, pow_zero, one_mul]
    push_cast
    rw [sub_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 2 <;> ring
  rw [he]
  refine ⟨(power_int 0 h₁).sub (power_int 0 h₂), ?_⟩
  rw [integral_sub (power_int 0 h₁) (power_int 0 h₂), power_value h₁, power_value h₂, gap]
  push_cast
  simp

/-! ### All parameters -/

theorem orthant_restrict (n : ℕ) : (volume : Measure (Fin n → ℝ)).restrict (orthant n) =
    Measure.pi fun _ => volume.restrict (Ioi 0) := by
  rw [show orthant n = univ.pi fun _ => Ioi 0 by ext; simp [orthant], volume_pi,
    Measure.restrict_pi_pi]

theorem orthant_meas (n : ℕ) : MeasurableSet (orthant n) := by
  rw [show orthant n = univ.pi fun _ => Ioi 0 by ext; simp [orthant]]
  exact .univ_pi fun _ => measurableSet_Ioi

/-- The exponential at given values of the lines and of the photon squares. -/
def pull (A B C : ℂ) (s t : ℝ) (p : Fin 5 → ℝ) : ℂ :=
  Complex.exp (-(p 0 * A + p 1 * C + p 2 * B + p 3 * (s : ℂ) + p 4 * (t : ℂ)))

/-- The parameter integrand at given values of the lines and of the photon squares. -/
def kernel (T : Term) (a x b y : ℝ) (A B C : ℂ) (s t : ℝ) (p : Fin 5 → ℝ) : ℂ :=
  (load T p : ℂ) * (pairDrop a x b y p : ℂ) * pull A B C s t p

/-- The properties of the parameters of a graph which are used in the exchange. -/
structure Chart (n : ℕ) (ι : (Fin n → ℝ) → Fin 5 → ℝ) (T : Term) : Prop where
  meas : Measurable ι
  pos : ∀ w ∈ orthant n, 0 ≤ ι w 0 ∧ 0 ≤ ι w 1 ∧ 0 ≤ ι w 2 ∧ 0 < ι w 3 ∧ 0 < ι w 4
  value : ∀ {A B C : ℂ} {a x b y s t : ℝ}, 0 < A.re → 0 < B.re → 0 < C.re → 0 < s + a →
    0 < s + x → 0 < t + b → 0 < t + y →
      IntegrableOn (fun w => kernel T a x b y A B C s t (ι w)) (orthant n) ∧
        ∫ w in orthant n, kernel T a x b y A B C s t (ι w) =
          (A ^ T.i * B ^ T.j * C ^ T.k)⁻¹ * ((gap a x s * gap b y t : ℝ) : ℂ)

/-- Products of functions of one parameter each. -/
theorem split {n : ℕ} (f : Fin n → ℝ → ℂ) (v : Fin n → ℂ)
    (h : ∀ i, IntegrableOn (f i) (Ioi 0) ∧ ∫ t in Ioi (0 : ℝ), f i t = v i) :
    IntegrableOn (fun w : Fin n → ℝ => ∏ i, f i (w i)) (orthant n) ∧
      ∫ w in orthant n, ∏ i, f i (w i) = ∏ i, v i := by
  rw [IntegrableOn, orthant_restrict]
  refine ⟨Integrable.fintype_prod fun i => (h i).1, ?_⟩
  rw [integral_fintype_prod_eq_prod]
  exact Finset.prod_congr rfl fun i _ => (h i).2

theorem chart_five (hi : 1 ≤ T.i) (hj : 1 ≤ T.j) (hk : 1 ≤ T.k) : Chart 5 id T where
  meas := measurable_id
  pos w h := ⟨(h 0).le, (h 1).le, (h 2).le, h 3, h 4⟩
  value {A B C a x b y s t} hA hB hC ha hx hb hy := by
    have h := split ![fermion T.i A, fermion T.k C, fermion T.j B, photon a x s, photon b y t]
      ![(A ^ T.i)⁻¹, (C ^ T.k)⁻¹, (B ^ T.j)⁻¹, (gap a x s : ℂ), (gap b y t : ℂ)] (by
        intro i
        fin_cases i
        exacts [fermion_int hi hA, fermion_int hk hC, fermion_int hj hB, photon_int ha hx,
          photon_int hb hy])
    have he : (fun w : Fin 5 → ℝ => kernel T a x b y A B C s t (id w)) = fun w =>
        ∏ i, (![fermion T.i A, fermion T.k C, fermion T.j B, photon a x s, photon b y t] :
          Fin 5 → ℝ → ℂ) i (w i) := by
      funext w
      simp only [Fin.prod_univ_five, Matrix.cons_val, kernel, load, pairDrop, pull, fermion,
        photon, id, Fin.isValue]
      rw [show -((w 0 : ℂ) * A + w 1 * C + w 2 * B + w 3 * (s : ℂ) + w 4 * (t : ℂ)) =
        -(w 0 * A) + -(w 1 * C) + -(w 2 * B) + -(w 3 * (s : ℂ)) + -(w 4 * (t : ℂ)) by ring,
        Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_add]
      push_cast
      ring
    rw [he]
    refine ⟨h.1, h.2.trans ?_⟩
    simp only [Fin.prod_univ_five, Matrix.cons_val, Fin.isValue, mul_inv]
    push_cast
    ring

theorem chart_four (hi : 1 ≤ T.i) (hj : T.j = 0) (hk : 1 ≤ T.k) : Chart 4 wide T where
  meas := measurable_pi_iff.mpr fun i => by
    fin_cases i <;> simp only [wide, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val] <;> fun_prop
  pos w h := ⟨(h 0).le, (h 1).le, le_rfl, h 2, h 3⟩
  value {A B C a x b y s t} hA _ hC ha hx hb hy := by
    have h := split ![fermion T.i A, fermion T.k C, photon a x s, photon b y t]
      ![(A ^ T.i)⁻¹, (C ^ T.k)⁻¹, (gap a x s : ℂ), (gap b y t : ℂ)] (by
        intro i
        fin_cases i
        exacts [fermion_int hi hA, fermion_int hk hC, photon_int ha hx, photon_int hb hy])
    have he : (fun w : Fin 4 → ℝ => kernel T a x b y A B C s t (wide w)) = fun w =>
        ∏ i, (![fermion T.i A, fermion T.k C, photon a x s, photon b y t] :
          Fin 4 → ℝ → ℂ) i (w i) := by
      funext w
      simp only [Fin.prod_univ_four, Matrix.cons_val, kernel, load, pairDrop, pull, fermion,
        photon, wide, Fin.isValue, hj]
      rw [show -((w 0 : ℂ) * A + w 1 * C + ((0 : ℝ) : ℂ) * B + w 2 * (s : ℂ) + w 3 * (t : ℂ)) =
        -(w 0 * A) + -(w 1 * C) + -(w 2 * (s : ℂ)) + -(w 3 * (t : ℂ)) by push_cast; ring,
        Complex.exp_add, Complex.exp_add, Complex.exp_add]
      simp only [slot, ite_true]
      push_cast
      ring
    rw [he]
    refine ⟨h.1, h.2.trans ?_⟩
    simp only [Fin.prod_univ_four, Matrix.cons_val, Fin.isValue, mul_inv, hj, pow_zero,
      mul_one]
    push_cast
    ring

/-! ### Norms -/

theorem load_nn (T : Term) {p : Fin 5 → ℝ} (h₀ : 0 ≤ p 0) (h₁ : 0 ≤ p 1) (h₂ : 0 ≤ p 2) :
    0 ≤ load T p := by
  have h (n : ℕ) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ slot n v := by unfold slot; split_ifs <;> positivity
  exact mul_nonneg (mul_nonneg (h _ h₀) (h _ h₁)) (h _ h₂)

theorem drop_nn (hx : a ≤ x) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ drop a x u :=
  sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hx hu)))

theorem pairDrop_nn (hx : a ≤ x) (hy : b ≤ y) {p : Fin 5 → ℝ} (h₃ : 0 < p 3) (h₄ : 0 < p 4) :
    0 ≤ pairDrop a x b y p := mul_nonneg (drop_nn hx h₃.le) (drop_nn hy h₄.le)

/-- The norm of the integrand is the integrand at the real parts of the lines. -/
theorem kernel_norm (hx : a ≤ x) (hy : b ≤ y) {p : Fin 5 → ℝ}
    (h : 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 ∧ 0 < p 3 ∧ 0 < p 4) :
    ((‖kernel T a x b y A B C s t p‖ : ℝ) : ℂ) = kernel T a x b y A.re B.re C.re s t p := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := h
  rw [kernel, kernel, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (load_nn T h₀ h₁ h₂), Real.norm_of_nonneg (pairDrop_nn hx hy h₃ h₄),
    pull, pull, Complex.norm_exp]
  push_cast
  congr 3
  simp

/-- The integral of the norm. -/
theorem Chart.norm_value {ι : (Fin n → ℝ) → Fin 5 → ℝ} (c : Chart n ι T) (hA : 0 < A.re)
    (hB : 0 < B.re) (hC : 0 < C.re) (hx : a ≤ x) (hy : b ≤ y) (ha : 0 < s + a) (hb : 0 < t + b) :
    ∫ w in orthant n, ‖kernel T a x b y A B C s t (ι w)‖ =
      (A.re ^ T.i * B.re ^ T.j * C.re ^ T.k)⁻¹ * (gap a x s * gap b y t) := by
  have h := (c.value (A := (A.re : ℂ)) (B := (B.re : ℂ)) (C := (C.re : ℂ)) (by simpa using hA)
    (by simpa using hB) (by simpa using hC) ha (by linarith : 0 < s + x) hb
    (by linarith : 0 < t + y)).2
  have h' := (integral_complex_ofReal (μ := volume.restrict (orthant n))
    (f := fun w => ‖kernel T a x b y A B C s t (ι w)‖)).symm.trans
      ((setIntegral_congr_fun (orthant_meas n) fun w hw => kernel_norm hx hy (c.pos w hw)).trans h)
  exact_mod_cast h'
end
end QED.ChainPilot.Twin.Space.Swap
end
