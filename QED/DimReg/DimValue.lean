/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.DimGauss
public import QED.DimReg.GaussCoord
public import QED.DimReg.GaussLines
import QED.DimReg.GaussSplitZero
import QED.DimReg.GaussSub
import QED.DimReg.GramOfGauss
import QED.DimReg.GramSmooth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Values of labels as integrals over four loop momenta in `d` dimensions

The external momentum is on the mass shell, `p² = -1`. The energies of the loop momenta may be moved
to complex values by a bounded function of the spatial parts.

* `isOpen_posDef`: the parameters for which the form of the loop momenta is positive definite;
* `lineAt_square`: the value of a line by its energy, its shift and a part that is not negative;
* `ae_lineAt_ne_zero`: a line does not vanish almost everywhere;
* `integral_eq_polyVal`: **a combination of values of labels is an integral over the momenta**. The
  integral converges absolutely where the real parts of the lines are not negative, and
  there is another shift of the energies, for which it converges absolutely with the real parts of
  the lines in the denominator;
* `integral_eq_polyVal_of_signs`: the same, with the condition on the signs of the coefficients of
  the lines in place of the existence of the values.
-/

@[expose] public section

open MeasureTheory Matrix Set Filter Topology
open QED.DimReg.DilVal (orth mem_orth measurableSet_orth HasVal)
open QED.DimReg.ThreeLoop (mellinZeroExtend mellinZeroExtend_apply mellinZeroExtend_off)
open QED.DimReg.GaussForm (Off Lift densOf)
open QED.DimReg.LineCone
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg

variable {K N : ℕ} {E : GaussForm 4 K} {g : Fin N ↪ Fin K} {d : ℝ} {j : Fin 4}
  {σ : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ}

/-! ### The parameters -/

/-- **The parameters with a positive definite form** of the loop momenta are an open set. -/
theorem isOpen_posDef (hs : ∀ h, (E.B h).IsSymm) :
    IsOpen {y : Fin K → ℝ | (loopBlock (E.Q y)).PosDef} := by
  refine isOpen_iff_eventually.2 fun y hy => ?_
  obtain ⟨T, hT, -, -, h0⟩ := exists_factor hy 0
  set C := 1 + ∑ a, ∑ c, T⁻¹ a c ^ 2 with hC
  have hC0 : 0 < C := by positivity
  have h1 (v : Fin 4 → ℝ) : ∑ a, v a ^ 2 ≤ C * (v ⬝ᵥ loopBlock (E.Q y) *ᵥ v) := by
    have h2 : v ⬝ᵥ loopBlock (E.Q y) *ᵥ v = ∑ c, (T *ᵥ v) c ^ 2 := by
      rw [hT, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      exact Finset.sum_congr rfl fun c _ => (sq _).symm
    have h3 (a : Fin 4) : v a = ∑ c, T⁻¹ a c * (T *ᵥ v) c := by
      change v a = (T⁻¹ *ᵥ (T *ᵥ v)) a
      rw [mulVec_mulVec, nonsing_inv_mul T (isUnit_iff_ne_zero.2 h0), one_mulVec]
    have h4 : 0 ≤ ∑ c, (T *ᵥ v) c ^ 2 := by positivity
    rw [h2, hC, add_mul, one_mul]
    refine le_add_of_nonneg_of_le h4 ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    conv_lhs => rw [h3 a]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hc : Continuous fun z : Fin K → ℝ =>
      ∑ a, ∑ b, |loopBlock (E.Q z) a b - loopBlock (E.Q y) a b| :=
    continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      (((E.contDiff_Q a.castSucc b.castSucc).continuous).sub continuous_const).abs
  have h2 := hc.tendsto y
  simp only [sub_self, abs_zero, Finset.sum_const_zero] at h2
  filter_upwards [h2.eventually (gt_mem_nhds (inv_pos.2 hC0))] with z hz
  refine posDef_iff_dotProduct_mulVec.2 ⟨?_, fun {v} hv => ?_⟩
  · ext a b
    exact (GaussForm.isSymm_Q hs z).apply a.castSucc b.castSucc
  · rw [star_trivial]
    have h3 : 0 < ∑ a, v a ^ 2 := by
      obtain ⟨a, ha⟩ := Function.ne_iff.1 hv
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨a, Finset.mem_univ _, sq_pos_iff.2 ha⟩
    have h4 : v ⬝ᵥ loopBlock (E.Q y) *ᵥ v - v ⬝ᵥ loopBlock (E.Q z) *ᵥ v ≤
        (∑ a, ∑ b, |loopBlock (E.Q z) a b - loopBlock (E.Q y) a b|) * ∑ a, v a ^ 2 := by
      have e : v ⬝ᵥ loopBlock (E.Q y) *ᵥ v - v ⬝ᵥ loopBlock (E.Q z) *ᵥ v =
          ∑ a, ∑ b, (loopBlock (E.Q y) a b - loopBlock (E.Q z) a b) * (v a * v b) := by
        simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [e, Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun b _ => (le_abs_self _).trans ?_
      rw [abs_mul, abs_sub_comm]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h5 : v a ^ 2 ≤ ∑ a, v a ^ 2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
      have h6 : v b ^ 2 ≤ ∑ a, v a ^ 2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
      rw [abs_mul]
      nlinarith [sq_nonneg (|v a| - |v b|), sq_abs (v a), sq_abs (v b)]
    have h5 := (inv_mul_le_iff₀ hC0).2 (h1 v)
    have h6 := mul_lt_mul_of_pos_right hz h3
    linarith

/-- At the parameters of the lines the form of the loop momenta is positive definite. -/
theorem posDef_extend {s : ℝ} (hl : E.Lines g s) {x : Fin N → ℝ} (hx : x ∈ orth (Fin N)) :
    (loopBlock (E.Q (mellinZeroExtend g x))).PosDef := by
  have h := (GramForm.lines_ofGauss hl).posDef (mem_orth.1 hx)
  rwa [GramForm.ofGauss_Q, GramForm.toBlocks₁₁_lastExt] at h

theorem clap_extend {X : Type*} (g : Fin N ↪ Fin K) (D : Fin K → X → ℂ) (s : Fin N → ℝ) (x : X) :
    clap D (mellinZeroExtend g s) x = clap (fun i => D (g i)) s x := by
  classical
  rw [clap, clap]
  congr 2
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map g)) (fun h _ hh => by
    rw [mellinZeroExtend_off _ _ (by simpa using hh), Complex.ofReal_zero, zero_mul]),
    Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ => by rw [mellinZeroExtend_apply]

theorem prod_pow_lines {R : Type*} [CommMonoid R] {n : Fin K → ℕ} (h0 : ∀ b ∉ range g, n b = 0)
    (b : Fin K → R) : ∏ h, b h ^ n h = ∏ i, b (g i) ^ n (g i) := by
  classical
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map g)) (fun h _ hh => by
    rw [h0 h (by simpa using hh), pow_zero]), Finset.prod_map]

/-! ### The lines -/

/-- The energy of a line. -/
def lineEnergy (v : Fin 5 → ℝ) (x : Point) : ℝ := ∑ a : Fin 4, v a.castSucc * x.1 a 0

/-- The shift of the energy of a line. The external momentum has the energy `-i`. -/
def lineShift (σ : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ) (v : Fin 5 → ℝ) (x : Point) : ℝ :=
  ∑ a : Fin 4, v a.castSucc * σ (spatial x.1) a + v (Fin.last 4)

/-- The part of a line without the energy. -/
def lineRest (j : Fin 4) (v : Fin 5 → ℝ) (m : ℝ) (x : Point) : ℝ :=
  ∑ b : Fin 3, (∑ a : Fin 4, v a.castSucc * x.1 a b.succ) ^ 2 + (v j.castSucc * x.2) ^ 2 + m

theorem lineRest_nonneg (j : Fin 4) (v : Fin 5 → ℝ) {m : ℝ} (hm : 0 ≤ m) (x : Point) :
    0 ≤ lineRest j v m x := by
  unfold lineRest
  positivity

/-- **The value of a line** by its energy, its shift and the rest. -/
theorem lineAt_square {h : Fin K} {v : Fin 5 → ℝ} (hB : E.B h = vecMulVec v v) (x : Point) :
    E.lineAt (gramAt σ j x) h =
      ((lineEnergy v x : ℂ) - Complex.I * lineShift σ v x) ^ 2 + lineRest j v (E.m h) x := by
  have h1 : ∑ a, ∑ b, (E.B h a b : ℂ) * gramAt σ j x a b =
      ∑ μ, (∑ a, (v a : ℂ) * momAt σ j x a μ) ^ 2 := by
    simp only [gramAt, Finset.mul_sum]
    rw [sum_rotate]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hB, vecMulVec_apply]
    push_cast
    ring
  have h2 (μ : Fin 5) : ∑ a, (v a : ℂ) * momAt σ j x a μ =
      ∑ a : Fin 4, (v a.castSucc : ℂ) * momAt σ j x a.castSucc μ +
        v (Fin.last 4) * momAt σ j x (Fin.last 4) μ := Fin.sum_univ_castSucc _
  have e0 : ∑ a, (v a : ℂ) * momAt σ j x a (Fin.castSucc 0) =
      (lineEnergy v x : ℂ) - Complex.I * lineShift σ v x := by
    rw [h2, momAt_ext, show Fin.castSucc (0 : Fin 4) = 0 from rfl]
    simp only [momAt_zero, energy, lineEnergy, lineShift, mul_sub, Finset.sum_sub_distrib,
      cons_val_zero]
    push_cast
    rw [mul_add, Finset.mul_sum]
    have : ∑ a : Fin 4, (v a.castSucc : ℂ) * (Complex.I * σ (spatial x.1) a) =
        ∑ a : Fin 4, Complex.I * ((v a.castSucc : ℂ) * σ (spatial x.1) a) :=
      Finset.sum_congr rfl fun a _ => by ring
    rw [this]
    ring
  have e1 (b : Fin 3) : ∑ a, (v a : ℂ) * momAt σ j x a b.succ.castSucc =
      ((∑ a : Fin 4, v a.castSucc * x.1 a b.succ : ℝ) : ℂ) := by
    have h3 : momAt σ j x (Fin.last 4) b.succ.castSucc = 0 := by
      rw [momAt_ext]
      fin_cases b <;> rfl
    rw [h2, h3, mul_zero, add_zero]
    simp only [momAt_succ]
    push_cast
    rfl
  have e2 : ∑ a, (v a : ℂ) * momAt σ j x a (Fin.last 4) = ((v j.castSucc * x.2 : ℝ) : ℂ) := by
    have h3 : momAt σ j x (Fin.last 4) (Fin.last 4) = 0 := by
      rw [momAt_ext]
      rfl
    rw [h2, h3]
    simp only [momAt_last]
    simp
  rw [GaussForm.lineAt, h1, Fin.sum_univ_castSucc, Fin.sum_univ_succ, e0, e2]
  simp only [e1, lineRest]
  push_cast
  ring

theorem re_lineAt {h : Fin K} {v : Fin 5 → ℝ} (hB : E.B h = vecMulVec v v) (x : Point) :
    (E.lineAt (gramAt σ j x) h).re =
      lineEnergy v x ^ 2 - lineShift σ v x ^ 2 + lineRest j v (E.m h) x := by
  rw [lineAt_square hB]
  simp [sq]

theorem im_lineAt {h : Fin K} {v : Fin 5 → ℝ} (hB : E.B h = vecMulVec v v) (x : Point) :
    (E.lineAt (gramAt σ j x) h).im = -2 * lineEnergy v x * lineShift σ v x := by
  rw [lineAt_square hB]
  simp [sq]
  ring

/-- With a bounded shift the value of a line is bounded by its real part. -/
theorem exists_norm_lineAt_le_re (hσ : ∃ C, ∀ q i, |σ q i| ≤ C) {h : Fin K} {v : Fin 5 → ℝ}
    (hB : E.B h = vecMulVec v v) (hm : 0 ≤ E.m h) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C, 0 < C ∧ ∀ x, 0 ≤ (E.lineAt (gramAt σ j x) h).re →
      ‖E.lineAt (gramAt σ j x) h‖ ≤ C * ((E.lineAt (gramAt σ j x) h).re + κ) := by
  obtain ⟨C, hC⟩ := hσ
  set S := ∑ a : Fin 4, |v a.castSucc| * C + |v (Fin.last 4)|
  have hS (x : Point) : |lineShift σ v x| ≤ S := by
    refine (abs_add_le _ _).trans (add_le_add_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun a _ => ?_)) _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC _ _) (abs_nonneg _)
  refine ⟨2 + 2 * S ^ 2 / κ, by positivity, fun x hx => ?_⟩
  have h1 := Complex.norm_le_abs_re_add_abs_im (E.lineAt (gramAt σ j x) h)
  have h2 := lineRest_nonneg j v hm x
  have h3 : lineShift σ v x ^ 2 ≤ S ^ 2 :=
    sq_le_sq' (abs_le.1 (hS x)).1 (abs_le.1 (hS x)).2
  have h4 : |(E.lineAt (gramAt σ j x) h).im| ≤ lineEnergy v x ^ 2 + lineShift σ v x ^ 2 := by
    rw [im_lineAt hB, abs_le]
    constructor <;> nlinarith [sq_nonneg (lineEnergy v x - lineShift σ v x),
      sq_nonneg (lineEnergy v x + lineShift σ v x)]
  have h5 := re_lineAt (σ := σ) (j := j) hB x
  rw [abs_of_nonneg hx] at h1
  set r := (E.lineAt (gramAt σ j x) h).re
  have h6 : (2 + 2 * S ^ 2 / κ) * (r + κ) = 2 * r + 2 * S ^ 2 + 2 * κ + 2 * S ^ 2 / κ * r := by
    field_simp
    ring
  have h7 : 0 ≤ 2 * S ^ 2 / κ * r := by positivity
  rw [h6]
  linarith

theorem ae_halfSpace_energy {v : Fin 5 → ℝ} (hv : ∃ a : Fin 4, v a.castSucc ≠ 0) :
    ∀ᵐ x ∂halfSpace, lineEnergy v x ≠ 0 := by
  let f : (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
    ∑ a : Fin 4, v a.castSucc • (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).comp
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Fin 4 → ℝ) a)
  have hf (k : Fin 4 → Fin 4 → ℝ) : f k = ∑ a : Fin 4, v a.castSucc * k a 0 := by
    simp [f]
  have hf0 : f ≠ 0 := fun h => by
    obtain ⟨a, ha⟩ := hv
    refine ha ?_
    have h1 := hf (Pi.single a (Pi.single 0 1))
    rw [h, LinearMap.zero_apply, Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
      at h1
    simpa using h1.symm
  have h1 := Measure.addHaar_submodule (volume : Measure (Fin 4 → Fin 4 → ℝ)) (LinearMap.ker f)
    fun h => hf0 (LinearMap.ker_eq_top.1 h)
  have h2 : ∀ᵐ k : Fin 4 → Fin 4 → ℝ, f k ≠ 0 := by
    rw [ae_iff]
    refine (congrArg _ ?_).trans h1
    ext k
    simp
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h2] with x hx
  exact fun h => hx ((hf x.1).trans h)

/-- **A line does not vanish** almost everywhere. -/
theorem ae_lineAt_ne_zero (d : ℝ) (j : Fin 4) {h : Fin K} {v : Fin 5 → ℝ}
    (hB : E.B h = vecMulVec v v) (hv : ∃ a : Fin 4, v a.castSucc ≠ 0) (hm : 0 ≤ E.m h) :
    ∀ᵐ x ∂dimMeasure d j, E.lineAt (gramAt σ j x) h ≠ 0 := by
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [ae_halfSpace_energy hv] with x hx h0
  have h1 := re_lineAt (σ := σ) (j := j) hB x
  have h2 := im_lineAt (σ := σ) (j := j) hB x
  rw [h0, Complex.zero_im, eq_comm, mul_eq_zero, or_iff_right (by simpa using hx)] at h2
  rw [h0, h2, Complex.zero_re] at h1
  have h3 := lineRest_nonneg j v hm x
  have h4 : 0 < lineEnergy v x ^ 2 := by positivity
  linarith

/-! ### The parameter integral -/

variable {n : Fin K → ℕ}

/-- The density of a label with a polynomial in front, for lines with positive powers, by the
integral over the momenta. -/
theorem densOf_eq (hd : 4 < d) (hl : E.Lines g (-1)) (j : Fin 4) (hσ : Measurable σ)
    (hσ' : ∃ C, ∀ q i, |σ q i| ≤ C) (h1 : ∀ i, 1 ≤ n (g i)) (q : MvPolynomial (Fin K) ℝ)
    {s : Fin N → ℝ} (hs : s ∈ orth (Fin N)) :
    densOf g (fun h => (n h : ℤ)) 0
      (fun y => F3cJet.insPoly (fun y => (E.gauss d (-1) y : ℂ)) y q) s =
      (wtAll (fun i => n (g i)) s : ℂ) * ∫ x, q.aeval (E.lineAt (gramAt σ j x)) *
        clap (fun i x => E.lineAt (gramAt σ j x) (g i)) s x ∂dimMeasure d j := by
  obtain ⟨C, hC, hb⟩ := exists_norm_lineAt_le E j hσ'
  have hP := isOpen_posDef hl.symm
  have hy := posDef_extend hl hs
  have h5 := clap_insPoly (μ := dimMeasure d j) (D := fun h x => E.lineAt (gramAt σ j x) h) hP
    (fun h => (measurable_lineAt E j hσ h).aestronglyMeasurable) hb
    (fun y hy m => integrable_clap_lineAt hd j hσ hσ' (GaussForm.isSymm_Q hl.symm y) hy C m) q hy
  have h6 : F3cJet.insPoly (fun y => (E.gauss d (-1) y : ℂ)) (mellinZeroExtend g s) q =
      F3cJet.insPoly (fun y => ∫ x, clap (fun h x => E.lineAt (gramAt σ j x) h) y x
        ∂dimMeasure d j) (mellinZeroExtend g s) q := by
    rw [F3cJet.insPoly_apply, F3cJet.insPoly_apply]
    exact Finset.sum_congr rfl fun α _ => congrArg _ (GaussForm.insPow_congr hP
      (fun z hz => (integral_clap_lineAt hd j hσ hσ' (GaussForm.isSymm_Q hl.symm z) hz).symm) _ hy)
  have h7 (i : Fin N) : (s i : ℂ) ^ (((n (g i) : ℕ) : ℤ) + ((0 : Fin K → ℕ) (g i) : ℤ) - 1) *
      (Complex.Gamma ((((n (g i) : ℕ) : ℤ) : ℂ) + ((0 : Fin K → ℕ) (g i) : ℂ)))⁻¹ =
        ((((n (g i) - 1).factorial : ℝ)⁻¹ * s i ^ (n (g i) - 1) : ℝ) : ℂ) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (h1 i)
    rw [hm]
    simp [Complex.Gamma_nat_eq_factorial, mul_comm]
  simp only [clap_extend] at h5
  rw [densOf, F3cJet.insPow_zero, h6, h5, wtAll, Finset.prod_congr rfl fun i _ => h7 i,
    Complex.ofReal_prod]

/-- With the number `κ` added to the lines the exponential function gets a decreasing factor. -/
theorem clap_add {X : Type*} (D : Fin N → X → ℂ) (κ : ℝ) (s : Fin N → ℝ) (x : X) :
    clap (fun i x => D i x + κ) s x = Complex.exp (-(κ * ∑ i, s i : ℝ)) * clap D s x := by
  rw [clap, clap, ← Complex.exp_add]
  congr 1
  simp only [mul_add, Finset.sum_add_distrib]
  push_cast
  rw [Finset.mul_sum]
  simp only [mul_comm (κ : ℂ)]
  ring

/-- The statement for lines with positive powers. -/
theorem integral_eq_polyVal_of_pos {u : Fin N → Fin 5 → ℝ} (hd : 4 < d)
    (hB : ∀ i, E.B (g i) = vecMulVec (u i) (u i)) (hu : ∀ i, ∃ a : Fin 4, u i a.castSucc ≠ 0)
    (hl : E.Lines g (-1)) (hv : E.Valued g d (-1)) (j : Fin 4) (hn : ∀ h ∉ range g, n h = 0)
    (h1 : ∀ i, 1 ≤ n (g i)) (q : MvPolynomial (Fin K) ℝ)
    {σ₀ σ : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ}
    (hσ₀ : Measurable σ₀) (hσ₀' : ∃ C, ∀ x i, |σ₀ x i| ≤ C)
    (hσ : Measurable σ) (hσ' : ∃ C, ∀ x i, |σ x i| ≤ C)
    (hnonneg : ∀ᵐ x ∂dimMeasure d j, ∀ i, 0 ≤ (E.lineAt (gramAt σ₀ j x) (g i)).re)
    (hint : Integrable (fun x => q.aeval (E.lineAt (gramAt σ₀ j x)) /
      ∏ i, E.lineAt (gramAt σ₀ j x) (g i) ^ n (g i)) (dimMeasure d j))
    (hpos : ∀ᵐ x ∂dimMeasure d j, ∀ i, 0 < (E.lineAt (gramAt σ j x) (g i)).re)
    (hpath : Integrable (fun x => ‖q.aeval (E.lineAt (gramAt σ j x))‖ /
      ∏ i, (E.lineAt (gramAt σ j x) (g i)).re ^ n (g i)) (dimMeasure d j)) :
    E.polyVal g d (-1) (fun h => (n h : ℤ)) q = ∫ x, q.aeval (E.lineAt (gramAt σ₀ j x)) /
      ∏ i, E.lineAt (gramAt σ₀ j x) (g i) ^ n (g i) ∂dimMeasure d j := by
  have : SFinite (dimMeasure d j) := by
    unfold dimMeasure halfSpace
    infer_instance
  set p : Fin N → ℕ := fun i => n (g i) with hp
  set F : (Fin N → ℝ) → ℂ := densOf g (fun h => (n h : ℤ)) 0
    fun y => F3cJet.insPoly (fun y => (E.gauss d (-1) y : ℂ)) y q with hF
  have hq {σ : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ} (hσ : Measurable σ) :
      Measurable fun x => q.aeval (E.lineAt (gramAt σ j x)) := by
    simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    exact Finset.measurable_fun_sum _ fun α _ => (Finset.measurable_fun_prod _ fun h _ =>
      (measurable_lineAt E j hσ h).pow_const _).const_mul _
  -- on the path the parameter integral converges absolutely, so it is the combination of values
  have hFint : IntegrableOn F (orth (Fin N)) :=
    (clap_fubini (D := fun i x => E.lineAt (gramAt σ j x) (g i))
      (fun i => measurable_lineAt E j hσ (g i)) (hq hσ).aestronglyMeasurable hpos h1
        hpath).1.congr_fun (fun s hs => (densOf_eq hd hl j hσ hσ' h1 q hs).symm)
          measurableSet_orth
  have hval : E.polyVal g d (-1) (fun h => (n h : ℤ)) q = ∫ s in orth (Fin N), F s :=
    (GaussForm.hasVal_insPoly hl hv (n := fun h => (n h : ℤ)) (k := 0)
      (fun b hb => by simp [hn b hb]) ⟨fun i => by simpa using h1 i,
        fun b hb => by simp [hn b hb]⟩ q).unique (HasVal.of_integrableOn hFint)
  -- with a number `κ > 0` added to the lines
  have hκ (κ : ℝ) (h0 : 0 < κ) :
      ∫ s in orth (Fin N), Complex.exp (-(κ * ∑ i, s i : ℝ)) * F s =
        ∫ x, q.aeval (E.lineAt (gramAt σ₀ j x)) /
          ∏ i, (E.lineAt (gramAt σ₀ j x) (g i) + κ) ^ p i ∂dimMeasure d j := by
    choose C hC hb using fun i => exists_norm_lineAt_le_re (j := j) hσ₀' (hB i) (hl.mass i) h0
    have hi : Integrable (fun x => ‖q.aeval (E.lineAt (gramAt σ₀ j x))‖ /
        ∏ i, (E.lineAt (gramAt σ₀ j x) (g i) + κ).re ^ p i) (dimMeasure d j) := by
      refine (hint.norm.const_mul (∏ i, C i ^ p i)).mono' (Measurable.aestronglyMeasurable
        ((hq hσ₀).norm.div (Finset.measurable_fun_prod _ fun i _ => (Complex.measurable_re.comp
          ((measurable_lineAt E j hσ₀ (g i)).add_const _)).pow_const _))) ?_
      filter_upwards [hnonneg, ae_all_iff.2 fun i =>
        ae_lineAt_ne_zero (σ := σ₀) d j (hB i) (hu i) (hl.mass i)] with x hx hx0
      have h2 (i : Fin N) : 0 < (E.lineAt (gramAt σ₀ j x) (g i) + κ).re := by
        rw [Complex.add_re, Complex.ofReal_re]
        exact add_pos_of_nonneg_of_pos (hx i) h0
      have h3 : 0 < ∏ i, (E.lineAt (gramAt σ₀ j x) (g i) + κ).re ^ p i :=
        Finset.prod_pos fun i _ => pow_pos (h2 i) _
      have h4 : 0 < ∏ i, ‖E.lineAt (gramAt σ₀ j x) (g i)‖ ^ p i :=
        Finset.prod_pos fun i _ => pow_pos (norm_pos_iff.2 (hx0 i)) _
      have h5 : ∏ i, ‖E.lineAt (gramAt σ₀ j x) (g i)‖ ^ p i ≤
          (∏ i, C i ^ p i) * ∏ i, (E.lineAt (gramAt σ₀ j x) (g i) + κ).re ^ p i := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
        rw [← mul_pow]
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
        rw [Complex.add_re, Complex.ofReal_re]
        exact hb i x (hx i)
      rw [Real.norm_of_nonneg (by positivity), norm_div, norm_prod]
      simp only [norm_pow]
      rw [← mul_div_assoc, div_le_div_iff₀ h3 h4]
      calc _ ≤ ‖q.aeval (E.lineAt (gramAt σ₀ j x))‖ *
            ((∏ i, C i ^ p i) * ∏ i, (E.lineAt (gramAt σ₀ j x) (g i) + κ).re ^ p i) := by gcongr
        _ = _ := by ring
    rw [← (clap_fubini (D := fun i x => E.lineAt (gramAt σ₀ j x) (g i) + κ)
      (fun i => (measurable_lineAt E j hσ₀ (g i)).add_const _) (hq hσ₀).aestronglyMeasurable
        (hnonneg.mono fun x hx i => by
          rw [Complex.add_re, Complex.ofReal_re]
          exact add_pos_of_nonneg_of_pos (hx i) h0) h1 hi).2]
    refine setIntegral_congr_fun measurableSet_orth fun s hs => ?_
    simp only [hF]
    rw [densOf_eq hd hl j hσ₀ hσ₀' h1 q hs, mul_left_comm, ← integral_const_mul]
    refine congrArg _ (integral_congr_ae (.of_forall fun x => ?_))
    simp only [clap_add]
    ring
  -- the limit `κ → 0`
  have hlim : Tendsto (fun m : ℕ => (1 / ((m : ℝ) + 1))) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have t1 : Tendsto (fun m : ℕ => ∫ s in orth (Fin N),
      Complex.exp (-(1 / ((m : ℝ) + 1) * ∑ i, s i : ℝ)) * F s) atTop
        (𝓝 (∫ s in orth (Fin N), F s)) := by
    refine tendsto_integral_of_dominated_convergence (fun s => ‖F s‖) (fun m => ?_) hFint.norm
      (fun m => (ae_restrict_mem measurableSet_orth).mono fun s hs => ?_) (.of_forall fun s => ?_)
    · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hFint.aestronglyMeasurable
    · rw [norm_mul, Complex.norm_exp]
      refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
      have : 0 ≤ ∑ i, s i := Finset.sum_nonneg fun i _ => (mem_orth.1 hs i).le
      rw [Complex.neg_re, Complex.ofReal_re, neg_nonpos]
      positivity
    · have h2 : Tendsto (fun m : ℕ => Complex.exp (-(1 / ((m : ℝ) + 1) * ∑ i, s i : ℝ))) atTop
          (𝓝 (Complex.exp (-((0 : ℝ) * ∑ i, s i : ℝ)))) :=
        (Complex.continuous_exp.tendsto _).comp ((Complex.continuous_ofReal.tendsto _).comp
          (hlim.mul_const _)).neg
      simpa using h2.mul_const (F s)
  have t2 : Tendsto (fun m : ℕ => ∫ x, q.aeval (E.lineAt (gramAt σ₀ j x)) /
      ∏ i, (E.lineAt (gramAt σ₀ j x) (g i) + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ)) ^ p i
        ∂dimMeasure d j) atTop (𝓝 (∫ x, q.aeval (E.lineAt (gramAt σ₀ j x)) /
          ∏ i, E.lineAt (gramAt σ₀ j x) (g i) ^ p i ∂dimMeasure d j)) := by
    refine tendsto_integral_of_dominated_convergence (fun x =>
      ‖q.aeval (E.lineAt (gramAt σ₀ j x)) / ∏ i, E.lineAt (gramAt σ₀ j x) (g i) ^ p i‖)
        (fun m => Measurable.aestronglyMeasurable ((hq hσ₀).div
          (Finset.measurable_fun_prod _ fun i _ =>
            ((measurable_lineAt E j hσ₀ (g i)).add_const _).pow_const _))) hint.norm
              (fun m => ?_) ?_
    · filter_upwards [hnonneg, ae_all_iff.2 fun i =>
        ae_lineAt_ne_zero (σ := σ₀) d j (hB i) (hu i) (hl.mass i)] with x hx hx0
      have h0 : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
      rw [norm_div, norm_div, norm_prod, norm_prod]
      refine div_le_div_of_nonneg_left (norm_nonneg _) (Finset.prod_pos fun i _ =>
        norm_pos_iff.2 (pow_ne_zero _ (hx0 i))) (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          fun i _ => ?_)
      rw [norm_pow, norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2 _
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
      nlinarith [hx i, mul_nonneg (hx i) h0]
    · filter_upwards [ae_all_iff.2 fun i =>
        ae_lineAt_ne_zero (σ := σ₀) d j (hB i) (hu i) (hl.mass i)] with x hx0
      refine tendsto_const_nhds.div (tendsto_finsetProd _ fun i _ => ?_)
        (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hx0 i))
      have h2 := (Complex.continuous_ofReal.tendsto 0).comp hlim
      simpa using (h2.const_add (E.lineAt (gramAt σ₀ j x) (g i))).pow (p i)
  rw [hval]
  refine tendsto_nhds_unique t1 (t2.congr fun m => ?_)
  exact (hκ _ (by positivity)).symm

/-! ### The statement -/

/-- **A combination of values of labels is an integral over the momenta**, for `d > 4`. The lines
`g` have the squares of the vectors `u`; they are on the mass shell and those with positive powers
span the loop momenta. The energies are moved by `σ₀`. The integral must converge absolutely, with
real parts of the lines that are not negative. Moreover there is another shift `σ` for which
the real parts are positive and the integral converges absolutely with them in the denominator. -/
theorem integral_eq_polyVal {u : Fin N → Fin 5 → ℝ} (hd : 4 < d)
    (hu : OnShell u fun i => E.m (g i)) (hB : ∀ i, E.B (g i) = vecMulVec (u i) (u i))
    (hs : ∀ h, (E.B h).IsSymm) (hv : E.Valued g d (-1)) (j : Fin 4)
    (hn : ∀ h ∉ range g, n h = 0)
    (hb : ∃ b : Fin 4 → Fin N, IsBase (loopPart u) b ∧ ∀ a, 0 < n (g (b a)))
    (q : MvPolynomial (Fin K) ℝ) {σ₀ σ : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ}
    (hσ₀ : Measurable σ₀) (hσ₀' : ∃ C, ∀ x i, |σ₀ x i| ≤ C)
    (hσ : Measurable σ) (hσ' : ∃ C, ∀ x i, |σ x i| ≤ C)
    (hnonneg : ∀ᵐ x ∂dimMeasure d j, ∀ h, 0 < n h → 0 ≤ (E.lineAt (gramAt σ₀ j x) h).re)
    (hint : Integrable (fun x => q.aeval (E.lineAt (gramAt σ₀ j x)) /
      ∏ h, E.lineAt (gramAt σ₀ j x) h ^ n h) (dimMeasure d j))
    (hpos : ∀ᵐ x ∂dimMeasure d j, ∀ h, 0 < n h → 0 < (E.lineAt (gramAt σ j x) h).re)
    (hpath : Integrable (fun x => ‖q.aeval (E.lineAt (gramAt σ j x))‖ /
      ∏ h, (E.lineAt (gramAt σ j x) h).re ^ n h) (dimMeasure d j)) :
    E.polyVal g d (-1) (fun h => (n h : ℤ)) q = ∫ x, q.aeval (E.lineAt (gramAt σ₀ j x)) /
      ∏ h, E.lineAt (gramAt σ₀ j x) h ^ n h ∂dimMeasure d j := by
  classical
  obtain ⟨b, hb, hb'⟩ := hb
  -- the lines with positive powers
  let S := {i : Fin N // 0 < n (g i)}
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let f : Fin (Fintype.card S) ↪ Fin N := e.toEmbedding.trans (Function.Embedding.subtype _)
  let g' := f.trans g
  have hf (i : Fin N) (hi : 0 < n (g i)) : f (e.symm ⟨i, hi⟩) = i :=
    congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
  have h1 (i) : 1 ≤ n (g' i) := (e i).2
  have h0 : ∀ h ∉ range g', n h = 0 := fun h hh => by
    by_contra h2
    by_cases h3 : h ∈ range g
    · obtain ⟨i, rfl⟩ := h3
      exact hh ⟨e.symm ⟨i, Nat.pos_of_ne_zero h2⟩, congrArg g (hf i _)⟩
    · exact h2 (hn h h3)
  have hr : range g' ⊆ range g := by
    rintro _ ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  have hbase : ∃ b, IsBase (loopPart (u ∘ f)) b := by
    refine ⟨fun a => e.symm ⟨b a, hb' a⟩, ?_⟩
    have h3 : (fun a => loopPart (u ∘ f) (e.symm ⟨b a, hb' a⟩)) = fun a => loopPart u (b a) := by
      funext a c
      simp only [loopPart, Function.comp_apply, hf]
    rw [IsBase, h3]
    exact hb
  have hl := hu.lines hs hB ⟨b, hb⟩ (-1)
  have hl' : E.Lines g' (-1) := (hu.comp f).lines hs (fun i => hB (f i)) hbase (-1)
  have hd0 : 0 < d := by linarith
  have hv' : E.Valued g' d (-1) := fun m hm => ⟨_, (hv.val_sub hd0 hl hl' hr hm).2⟩
  have hp : E.polyVal g d (-1) (fun h => (n h : ℤ)) q =
      E.polyVal g' d (-1) (fun h => (n h : ℤ)) q := by
    refine Finset.sum_congr rfl fun α _ => congrArg _ (hv.val_sub hd0 hl hl' hr fun h hh => ?_).1
    change ((n h : ℕ) : ℤ) - (α h : ℤ) ≤ 0
    rw [h0 h hh]
    simp
  simp only [prod_pow_lines h0] at hint hpath ⊢
  rw [hp]
  exact integral_eq_polyVal_of_pos (u := u ∘ f) hd (fun i => hB (f i))
    (fun i => by simpa [funext_iff, loopPart] using hu.loop (f i)) hl' hv' j h0 h1 q hσ₀ hσ₀' hσ hσ'
    (hnonneg.mono fun x hx i => hx _ (h1 i)) hint (hpos.mono fun x hx i => hx _ (h1 i)) hpath

/-- **The same with the condition on the signs** of the coefficients of the lines, for irrational
`d`. Then each label has a value. -/
theorem integral_eq_polyVal_of_signs {u : Fin N → Fin 5 → ℝ} (hd : 4 < d) (hI : Irr d)
    (hu : OnShell u fun i => E.m (g i)) (hsg : Signs u fun i => E.m (g i))
    (hB : ∀ i, E.B (g i) = vecMulVec (u i) (u i)) (hs : ∀ h, (E.B h).IsSymm) (j : Fin 4)
    (hn : ∀ h ∉ range g, n h = 0)
    (hb : ∃ b : Fin 4 → Fin N, IsBase (loopPart u) b ∧ ∀ a, 0 < n (g (b a)))
    (q : MvPolynomial (Fin K) ℝ) {σ₀ σ : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ}
    (hσ₀ : Measurable σ₀) (hσ₀' : ∃ C, ∀ x i, |σ₀ x i| ≤ C)
    (hσ : Measurable σ) (hσ' : ∃ C, ∀ x i, |σ x i| ≤ C)
    (hnonneg : ∀ᵐ x ∂dimMeasure d j, ∀ h, 0 < n h → 0 ≤ (E.lineAt (gramAt σ₀ j x) h).re)
    (hint : Integrable (fun x => q.aeval (E.lineAt (gramAt σ₀ j x)) /
      ∏ h, E.lineAt (gramAt σ₀ j x) h ^ n h) (dimMeasure d j))
    (hpos : ∀ᵐ x ∂dimMeasure d j, ∀ h, 0 < n h → 0 < (E.lineAt (gramAt σ j x) h).re)
    (hpath : Integrable (fun x => ‖q.aeval (E.lineAt (gramAt σ j x))‖ /
      ∏ h, (E.lineAt (gramAt σ j x) h).re ^ n h) (dimMeasure d j)) :
    E.polyVal g d (-1) (fun h => (n h : ℤ)) q = ∫ x, q.aeval (E.lineAt (gramAt σ₀ j x)) /
      ∏ h, E.lineAt (gramAt σ₀ j x) h ^ n h ∂dimMeasure d j :=
  integral_eq_polyVal hd hu hB hs (hu.valued hI hsg hs hB (hb.imp fun _ => And.left)) j hn hb q
    hσ₀ hσ₀' hσ hσ' hnonneg hint hpos hpath

end QED.DimReg

end
