/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.GraphRest
public import Mathlib.Analysis.Complex.Liouville

/-!
# The contour without shift

The shifts `β b` of the energies are admissible for `0 < β ≤ β₀`. At `β = 0` the lines of the open
electron touch the mass shell: such a line has the momentum of its row plus the rest momentum, and
its denominator vanishes with that momentum. All other lines keep a gap.

* `Touches`: this situation, with `s i = true` for the lines which touch the mass shell;
* `Touches.bound`: for all `0 ≤ β ≤ β₀` the integrand and its derivative in the transfer are bounded
  by the majorant of the power counting times the cube of `1 + ‖k‖⁻¹` for every such line;
* `tendsto_touch`: if this bound is integrable, the integral of the projected integrand over the
  contour with the shifts `β b` tends to the absolutely convergent integral over the contour without
  shift.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology
open QED.ChainProof.SetECtProj

namespace QED.FourLoop.Ring

variable {L : ℕ} {ι : Type*}

/-- The lines with `s i` touch the mass shell when the shifts `β b` go to zero, the others do
not. -/
structure Touches (S : ProjLines L ι) (b : Fin L → ℝ) (s : ι → Bool) (β₀ : ℝ) : Prop where
  pos : 0 < β₀
  rest : ∀ i (j : Fin 3), S.q i j.succ = 0
  near : ∀ β, 0 ≤ β → β ≤ β₀ → ∀ i, S.off (fun k => β * b k) i ^ 2 ≤ S.M i ^ 2
  far : ∃ g, 0 < g ∧ ∀ β, 0 ≤ β → β ≤ β₀ → ∀ i, s i = false →
    S.off (fun k => β * b k) i ^ 2 + g ≤ S.M i ^ 2
  gap : ∀ β, 0 < β → β ≤ β₀ → S.Gap fun k => β * b k
  row : ∀ i, s i = true → S.row i ≠ 0

/-- The size of a line: `‖k‖` if it touches the mass shell and `1 + ‖k‖` if not. -/
noncomputable def lineSize (S : ProjLines L ι) (s : ι → Bool) (i : ι) (ℓ : Fin L → Fin 4 → ℝ) : ℝ :=
  (if s i then 0 else 1) + ‖rowv (S.row i) ℓ‖

/-- The factor `1 + ‖k‖⁻¹` of a line which touches the mass shell. -/
noncomputable def lineWeight (S : ProjLines L ι) (s : ι → Bool) (i : ι) (ℓ : Fin L → Fin 4 → ℝ) :
    ℝ := if s i then 1 + ‖rowv (S.row i) ℓ‖⁻¹ else 1

section

variable {S : ProjLines L ι} {s : ι → Bool} {i : ι} {ℓ : Fin L → Fin 4 → ℝ}

theorem lineSize_nonneg : 0 ≤ lineSize S s i ℓ := by
  unfold lineSize
  split_ifs <;> positivity

theorem one_le_lineWeight : 1 ≤ lineWeight S s i ℓ := by
  unfold lineWeight
  split_ifs
  · exact le_add_of_nonneg_right (inv_nonneg.2 (norm_nonneg _))
  · exact le_rfl

theorem lineSize_mul (h : s i = true → rowv (S.row i) ℓ ≠ 0) :
    lineSize S s i ℓ * lineWeight S s i ℓ = 1 + ‖rowv (S.row i) ℓ‖ := by
  unfold lineSize lineWeight
  cases hs : s i
  · simp
  · have := norm_ne_zero_iff.2 (h hs)
    simp only [ite_true, zero_add]
    field_simp
    ring

theorem lineSize_pos (h : s i = true → rowv (S.row i) ℓ ≠ 0) : 0 < lineSize S s i ℓ := by
  refine lt_of_le_of_ne lineSize_nonneg fun h0 => ?_
  have := lineSize_mul h
  rw [← h0, zero_mul] at this
  linarith [norm_nonneg (rowv (S.row i) ℓ)]

theorem inv_lineWeight_le (h : s i = true → rowv (S.row i) ℓ ≠ 0) :
    (lineWeight S s i ℓ)⁻¹ ≤ lineSize S s i ℓ := by
  have h0 : 0 < lineWeight S s i ℓ := one_pos.trans_le one_le_lineWeight
  rw [inv_le_iff_one_le_mul₀ h0, lineSize_mul h]
  linarith [norm_nonneg (rowv (S.row i) ℓ)]

end

namespace Touches

variable [Fintype ι] {S : ProjLines L ι} {b : Fin L → ℝ} {s : ι → Bool} {β₀ : ℝ}

/-- The lower bound of the denominators, uniform in the shift, for complex transfers which are small
compared with the size of the line. -/
theorem le_den (h : Touches S b s β₀) (a : Fin 3) : ∃ c δ, 0 < c ∧ 0 < δ ∧ δ ≤ 1 ∧
    ∀ β, 0 ≤ β → β ≤ β₀ → ∀ (ℓ : Fin L → Fin 4 → ℝ) (t : ℂ) (i : ι), ‖t‖ ≤ δ * lineSize S s i ℓ →
      c * lineSize S s i ℓ ^ 2 ≤ ‖S.den a 0 t (shiftPt I (fun k => β * b k) ℓ) i‖ := by
  obtain ⟨g, hg, hf⟩ := h.far
  set c₀ := min 1 g / 2
  have hc₀ : 0 < c₀ := half_pos (lt_min one_pos hg)
  set A := ∑ i, |S.c i|
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set δ := min 1 (c₀ / 2 / (2 * A + A ^ 2 + 1))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  refine ⟨c₀ / 2, δ, by positivity, hδ, min_le_left _ _, fun β h0 h1 ℓ t i ht => ?_⟩
  set k := rowv (S.row i) ℓ
  set n := lineSize S s i ℓ
  have hn : 0 ≤ n := lineSize_nonneg
  have hkn : ‖k‖ ≤ n := by
    simp only [n, lineSize]
    split_ifs <;> simp [k]
  have hci : |S.c i| ≤ A :=
    Finset.single_le_sum (f := fun i => |S.c i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  -- the denominator at transfer zero
  have h2 : c₀ * n ^ 2 ≤ ‖S.den a 0 ((0 : ℝ) : ℂ) (shiftPt I (fun k => β * b k) ℓ) i‖ := by
    refine le_trans ?_ (re_le_norm _)
    rw [ProjLines.den_shiftPt_real, shiftDen_re]
    simp only [h.rest, I_re, I_im, zero_mul, one_mul, zero_add, add_zero]
    have h3 := ProjLines.sq_norm_le k
    have h4 : c₀ ≤ 1 / 2 := by
      have := min_le_left 1 g
      simp only [c₀]
      linarith
    cases hs : s i
    · have h5 := hf β h0 h1 i hs
      have h6 : 2 * c₀ ≤ g := by
        have := min_le_right 1 g
        simp only [c₀]
        linarith
      have h7 : n = 1 + ‖k‖ := by simp [n, lineSize, hs, k]
      rw [h7]
      nlinarith [sq_nonneg (1 - ‖k‖), sq_nonneg ‖k‖]
    · have h5 := h.near β h0 h1 i
      have h7 : n = ‖k‖ := by simp [n, lineSize, hs, k]
      rw [h7]
      nlinarith [sq_nonneg ‖k‖]
  -- the change with the transfer
  have h3 : ‖2 * t * S.c i * ((rowv (S.row i) ℓ a.succ + S.q i a.succ : ℝ) : ℂ) +
      (t * S.c i) ^ 2‖ ≤ c₀ / 2 * n ^ 2 := by
    have e1 : ‖2 * t * S.c i * ((rowv (S.row i) ℓ a.succ + S.q i a.succ : ℝ) : ℂ)‖ ≤
        2 * (δ * n) * A * n := by
      rw [h.rest, add_zero, norm_mul, norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, norm_ofNat]
      gcongr
      exact (ProjLines.norm_succ_le k _).trans hkn
    have e2 : ‖(t * S.c i) ^ 2‖ ≤ (δ * n * A) ^ 2 := by
      rw [norm_pow, norm_mul, norm_real, Real.norm_eq_abs]
      gcongr
    have e3 : δ * (2 * A + A ^ 2 + 1) ≤ c₀ / 2 :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have e4 : δ ^ 2 ≤ δ := by
      have : δ ≤ 1 := min_le_left _ _
      nlinarith
    refine (norm_add_le _ _).trans ((add_le_add e1 e2).trans ?_)
    calc 2 * (δ * n) * A * n + (δ * n * A) ^ 2 = (δ * (2 * A) + δ ^ 2 * A ^ 2) * n ^ 2 := by ring
      _ ≤ (δ * (2 * A) + δ * A ^ 2) * n ^ 2 := by gcongr
      _ ≤ c₀ / 2 * n ^ 2 := by
        gcongr
        nlinarith
  rw [ProjLines.den_shiftPt_sub]
  have h4 := norm_sub_le_norm_add
    (S.den a 0 ((0 : ℝ) : ℂ) (shiftPt I (fun k => β * b k) ℓ) i)
    (2 * t * S.c i * ((rowv (S.row i) ℓ a.succ + S.q i a.succ : ℝ) : ℂ) + (t * S.c i) ^ 2)
  linarith

/-- The growth of the momenta, uniform in the shift. -/
theorem qx_le (h : Touches S b s β₀) (a : Fin 3) : ∃ K, 0 < K ∧
    ∀ β, 0 ≤ β → β ≤ β₀ → ∀ (ℓ : Fin L → Fin 4 → ℝ) (t : ℂ) (i : ι), ‖t‖ ≤ 1 →
      1 + ‖S.qx a t (shiftPt I (fun k => β * b k) ℓ) i‖ ≤ K * (1 + ‖rowv (S.row i) ℓ‖) := by
  refine ⟨1 + ∑ i, (|S.M i| + |S.c i|), by positivity, fun β h0 h1 ℓ t i ht => ?_⟩
  have hi : |S.M i| + |S.c i| ≤ ∑ i, (|S.M i| + |S.c i|) :=
    Finset.single_le_sum (f := fun i => |S.M i| + |S.c i|) (fun _ _ => by positivity)
      (Finset.mem_univ i)
  set A := ∑ i, (|S.M i| + |S.c i|)
  set k := rowv (S.row i) ℓ
  have hk := norm_nonneg k
  have hM := abs_nonneg (S.M i)
  have hc := abs_nonneg (S.c i)
  have h2 : ‖S.qx a t (shiftPt I (fun k => β * b k) ℓ) i‖ ≤ ‖k‖ + A := by
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun μ => ?_
    refine Fin.cases ?_ (fun j => ?_) μ
    · rw [ProjLines.qx_shiftPt_zero]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_I, one_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have := ProjLines.norm_succ_le k 0
      have := sq_le_sq.1 (h.near β h0 h1 i)
      linarith
    · rw [ProjLines.qx_shiftPt_succ, h.rest, add_zero]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have h3 : ‖t‖ * |S.c i| * ‖(if j = a then 1 else 0 : ℂ)‖ ≤ |S.c i| := by
        have h2 : ‖(if j = a then 1 else 0 : ℂ)‖ ≤ 1 := by split_ifs <;> simp
        calc _ ≤ 1 * |S.c i| * 1 := by gcongr
          _ = _ := by ring
      have := ProjLines.norm_succ_le k j.succ
      linarith
  nlinarith [mul_nonneg (show 0 ≤ A by linarith) hk]

/-- **The bound of the integrand and of its derivative**, uniform in the shift. -/
theorem bound (h : Touches S b s β₀) {a : Fin 3} {P : ℂ → (Fin L → Fin 4 → ℂ) → ℂ} {d : ι → ℕ}
    (hP : S.Numer a P d) : ∃ K, 0 ≤ K ∧ ∀ β, 0 ≤ β → β ≤ β₀ → ∀ ℓ : Fin L → Fin 4 → ℝ,
      (∀ i, s i = true → rowv (S.row i) ℓ ≠ 0) →
        (∀ i, S.den a 0 0 (shiftPt I (fun k => β * b k) ℓ) i ≠ 0) ∧
        ‖S.ratF a P 0 0 (shiftPt I (fun k => β * b k) ℓ)‖ ≤
          K * (S.maj d ℓ * ∏ i, lineWeight S s i ℓ ^ 3) ∧
        ‖S.dratF a P (shiftPt I (fun k => β * b k) ℓ)‖ ≤
          K * (S.maj d ℓ * ∏ i, lineWeight S s i ℓ ^ 3) := by
  classical
  obtain ⟨c, δ, hc, hδ, hδ1, hden⟩ := h.le_den a
  obtain ⟨K, hK, hqx⟩ := h.qx_le a
  obtain ⟨C, hC, hg⟩ := hP.growth
  set B := C * ∏ i, (K ^ d i * c⁻¹)
  have hB : 0 ≤ B := by positivity
  refine ⟨B * (1 + δ⁻¹), by positivity, fun β h0 h1 ℓ hℓ => ?_⟩
  set w := shiftPt I (fun k => β * b k) ℓ
  set W := fun i => lineWeight S s i ℓ
  have hW (i) : 1 ≤ W i := one_le_lineWeight
  have hWp (i) : 0 < W i := one_pos.trans_le (hW i)
  have hm : 0 ≤ S.maj d ℓ := ProjLines.maj_nonneg d ℓ
  have hprod : 1 ≤ ∏ i, W i := Finset.one_le_prod₀ fun i _ => hW i
  set ρ := δ * (∏ i, W i)⁻¹
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by
    calc ρ ≤ 1 * 1 := mul_le_mul hδ1 (inv_le_one_of_one_le₀ hprod) (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hρi (i) : ρ ≤ δ * lineSize S s i ℓ := by
    refine mul_le_mul_of_nonneg_left ((inv_anti₀ (hWp i) ?_).trans (inv_lineWeight_le (hℓ i))) hδ.le
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact le_mul_of_one_le_right (hWp i).le (Finset.one_le_prod₀ fun i _ => hW i)
  have hD (t : ℂ) (ht : ‖t‖ ≤ ρ) (i) : c * lineSize S s i ℓ ^ 2 ≤ ‖S.den a 0 t w i‖ :=
    hden β h0 h1 ℓ t i (ht.trans (hρi i))
  have hsp (i) : 0 < lineSize S s i ℓ := lineSize_pos (hℓ i)
  have hne (t : ℂ) (ht : ‖t‖ ≤ ρ) (i) : S.den a 0 t w i ≠ 0 :=
    norm_pos_iff.1 ((mul_pos hc (pow_pos (hsp i) 2)).trans_le (hD t ht i))
  have hsup (t : ℂ) (ht : ‖t‖ ≤ ρ) :
      ‖S.ratF a P 0 t w‖ ≤ B * (S.maj d ℓ * ∏ i, W i ^ 2) := by
    unfold ProjLines.ratF
    rw [norm_mul, norm_prod]
    refine (mul_le_mul_of_nonneg_right (hg t w (ht.trans hρ1)) (by positivity)).trans ?_
    unfold ProjLines.maj
    simp only [B]
    rw [mul_assoc, mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => by positivity)
      fun i _ => ?_) hC
    set k := 1 + ‖rowv (S.row i) ℓ‖
    have hk : lineSize S s i ℓ * W i = k := lineSize_mul (hℓ i)
    have hk0 : 0 < k := by positivity
    have h3 : 0 < c * lineSize S s i ℓ ^ 2 := mul_pos hc (pow_pos (hsp i) 2)
    rw [norm_inv]
    calc _ ≤ (K * k) ^ d i * (c * lineSize S s i ℓ ^ 2)⁻¹ :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) (hqx β h0 h1 ℓ t i (ht.trans hρ1)) _)
            (inv_anti₀ h3 (hD t ht i)) (by positivity) (by positivity)
      _ = K ^ d i * c⁻¹ * (k ^ d i * (k ^ 2)⁻¹ * W i ^ 2) := by
          rw [← hk]
          have := (hsp i).ne'
          have := (hWp i).ne'
          field_simp
          ring
  have h23 : ∏ i, W i ^ 2 ≤ ∏ i, W i ^ 3 := Finset.prod_le_prod₀ (fun i _ => by positivity)
    fun i _ => pow_le_pow_right₀ (hW i) (by norm_num)
  have h3 : 0 ≤ S.maj d ℓ * ∏ i, W i ^ 3 :=
    mul_nonneg hm (Finset.prod_nonneg fun i _ => (pow_pos (hWp i) 3).le)
  have hz : ‖(0 : ℂ)‖ ≤ ρ := by simpa using hρ.le
  refine ⟨hne 0 hz, (hsup 0 hz).trans ?_, ?_⟩
  · calc B * (S.maj d ℓ * ∏ i, W i ^ 2) ≤ B * (S.maj d ℓ * ∏ i, W i ^ 3) := by gcongr
      _ ≤ B * (1 + δ⁻¹) * (S.maj d ℓ * ∏ i, W i ^ 3) := by
        refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB ?_) h3
        exact le_add_of_nonneg_right (by positivity)
  · rw [← (ProjLines.hasDerivAt_ratF_point hP (hne 0 hz)).deriv]
    have hd : DifferentiableOn ℂ (fun t : ℂ => S.ratF a P 0 t w) (Metric.closedBall 0 ρ) :=
      fun t ht => ((ProjLines.analyticAt_ratF hP (x := (t, w))
        (hne t (by simpa using ht))).differentiableAt.comp t (f := fun t : ℂ => (t, w))
          (differentiableAt_id.prodMk (differentiableAt_const _))).differentiableWithinAt
    refine (norm_deriv_le_of_forall_mem_sphere_norm_le hρ (hd.diffContOnCl_ball subset_rfl)
      fun t ht => hsup t (by simpa using (mem_sphere_zero_iff_norm.1 ht).le)).trans ?_
    calc B * (S.maj d ℓ * ∏ i, W i ^ 2) / ρ =
        B * δ⁻¹ * (S.maj d ℓ * ∏ i, W i ^ 3) := by
          simp only [ρ]
          rw [Finset.prod_pow, Finset.prod_pow]
          have := (one_pos.trans_le hprod).ne'
          field_simp
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hB) h3
        linarith

/-- Almost no point has a line at rest among the lines which touch the mass shell. -/
theorem ae_ne (h : Touches S b s β₀) :
    ∀ᵐ ℓ : Fin L → Fin 4 → ℝ, ∀ i, s i = true → rowv (S.row i) ℓ ≠ 0 := by
  refine ae_all_iff.2 fun i => ?_
  by_cases hs : s i = true
  swap
  · exact .of_forall fun _ h => absurd h hs
  obtain ⟨r, hr⟩ := Function.ne_iff.1 (h.row i hs)
  let φ : (Fin L → Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    ∑ r, (S.row i r : ℝ) • LinearMap.proj (R := ℝ) (φ := fun _ : Fin L => Fin 4 → ℝ) r
  have hφ (ℓ) : φ ℓ = rowv (S.row i) ℓ := by simp [φ, rowv, LinearMap.sum_apply]
  have hker : LinearMap.ker φ ≠ ⊤ := by
    intro hk
    have h1 : Pi.single r (fun _ => (1 : ℝ)) ∈ LinearMap.ker φ := by rw [hk]; trivial
    rw [LinearMap.mem_ker, hφ, rowv, Finset.sum_eq_single r] at h1
    · have h2 := congrFun h1 0
      simp at h2
      exact hr (by simpa using h2)
    · intro j _ hj
      simp [hj]
    · simp
  have h0 := Measure.addHaar_submodule volume (LinearMap.ker φ) hker
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ℓ hℓ _ hk
  exact hℓ (by rw [SetLike.mem_coe, LinearMap.mem_ker, hφ, hk])

end Touches

/-- **The contour without shift.** -/
theorem tendsto_touch (F : Integrand) {b : Fin F.L → ℝ} {s : F.ι → Bool} {β₀ : ℝ}
    (h : Touches F.lines b s β₀)
    (hi : Integrable fun ℓ => F.lines.maj F.deg ℓ * ∏ i, lineWeight F.lines s i ℓ ^ 3) (m : ℝ) :
    Integrable (fun ℓ => F.proj m (shiftPt I 0 ℓ)) ∧
      Tendsto (fun β : ℝ => ∫ ℓ, F.proj m (shiftPt I (fun k => β * b k) ℓ)) (𝓝[>] 0)
        (𝓝 (∫ ℓ, F.proj m (shiftPt I 0 ℓ))) := by
  have hzero : (fun k => (0 : ℝ) * b k) = 0 := by funext; simp
  -- one component
  have key (x : ProjIx) : (∃ K, ∀ β, 0 ≤ β → β ≤ β₀ → ∀ᵐ ℓ, ‖F.vec m (shiftPt I (fun k => β * b k) ℓ)
        x‖ ≤ K * (F.lines.maj F.deg ℓ * ∏ i, lineWeight F.lines s i ℓ ^ 3)) ∧
      ∀ᵐ ℓ, Tendsto (fun β : ℝ => F.vec m (shiftPt I (fun k => β * b k) ℓ) x) (𝓝[>] 0)
        (𝓝 (F.vec m (shiftPt I 0 ℓ) x)) := by
    have hw (ℓ : Fin F.L → Fin 4 → ℝ) :
        Continuous fun β : ℝ => shiftPt I (fun k => β * b k) ℓ := by
      refine continuous_pi fun r => continuous_pi fun μ => ?_
      refine Fin.cases ?_ (fun j => ?_) μ <;> simp only [shiftPt, Fin.cons_zero, Fin.cons_succ] <;>
        fun_prop
    rcases x with ⟨μ, i, j⟩ | ⟨a, μ, i, j⟩
    · obtain ⟨K, -, hK⟩ := h.bound (F.numer 0 μ i j)
      refine ⟨⟨K, fun β h0 h1 => h.ae_ne.mono fun ℓ hℓ => (hK β h0 h1 ℓ hℓ).2.1⟩,
        h.ae_ne.mono fun ℓ hℓ => ?_⟩
      have h1 := (hK 0 le_rfl h.pos.le ℓ hℓ).1
      have h2 := (ProjLines.analyticAt_ratF (F.numer 0 μ i j) (x := (0, _)) h1).continuousAt.comp
        (f := fun β : ℝ => ((0 : ℂ), shiftPt I (fun k => β * b k) ℓ)) (x := 0)
        (continuous_const.prodMk (hw ℓ)).continuousAt
      have h3 := h2.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simp only [Function.comp_def, hzero] at h3
      exact h3
    · obtain ⟨K, hK0, hK⟩ := h.bound (F.numer a μ i j)
      refine ⟨⟨|m| * K, fun β h0 h1 => h.ae_ne.mono fun ℓ hℓ => ?_⟩, h.ae_ne.mono fun ℓ hℓ => ?_⟩
      · simp only [Integrand.vec, Sum.elim_inr]
        rw [norm_mul, norm_real, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hK β h0 h1 ℓ hℓ).2.2 (abs_nonneg _)
      · have h1 := (hK 0 le_rfl h.pos.le ℓ hℓ).1
        have h2 := ((ProjLines.analyticAt_ratF (F.numer a μ i j)
          (x := (0, _)) h1).fderiv.continuousAt.comp
            (f := fun β : ℝ => ((0 : ℂ), shiftPt I (fun k => β * b k) ℓ)) (x := 0)
            (continuous_const.prodMk (hw ℓ)).continuousAt).clm_apply
              (continuousAt_const (y := ((1 : ℂ), (0 : Fin F.L → Fin 4 → ℂ))))
        have h3 := h2.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        simp only [Function.comp_def, hzero] at h3
        exact h3.const_mul (m : ℂ)
  have hev : ∀ᶠ β : ℝ in 𝓝[>] 0, 0 < β ∧ β ≤ β₀ := Ioc_mem_nhdsGT h.pos
  have hmeas (x : ProjIx) : ∀ᶠ β : ℝ in 𝓝[>] 0, AEStronglyMeasurable
      fun ℓ => F.vec m (shiftPt I (fun k => β * b k) ℓ) x :=
    hev.mono fun β hβ => (Integrand.integrable_vec (h.gap β hβ.1 hβ.2) x).aestronglyMeasurable
  have hint (x : ProjIx) : Integrable fun ℓ => F.vec m (shiftPt I 0 ℓ) x := by
    obtain ⟨⟨K, hK⟩, hl⟩ := key x
    obtain ⟨u, hu⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
    have hu' := hu.eventually (hmeas x)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hu'
    refine (hi.const_mul K).mono' (aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n ℓ => F.vec m (shiftPt I (fun k => u (n + N) * b k) ℓ) x)
      (fun n => hN _ (Nat.le_add_left _ _)) ?_) ?_
    · exact hl.mono fun ℓ hℓ => hℓ.comp (hu.comp (tendsto_add_atTop_nat N))
    · have := hK 0 le_rfl h.pos.le
      simpa only [hzero] using this
  have hlim (x : ProjIx) : Tendsto (fun β : ℝ => ∫ ℓ, F.vec m (shiftPt I (fun k => β * b k) ℓ) x)
      (𝓝[>] 0) (𝓝 (∫ ℓ, F.vec m (shiftPt I 0 ℓ) x)) := by
    obtain ⟨⟨K, hK⟩, hl⟩ := key x
    exact tendsto_integral_filter_of_dominated_convergence _ (hmeas x)
      (hev.mono fun β hβ => hK β hβ.1.le hβ.2) (hi.const_mul K) hl
  constructor
  · simp only [Integrand.proj, seLin_eq_sum (F.vec _ _)]
    exact integrable_finsetSum _ fun k _ => (hint k).mul_const _
  · have h1 := (seLin.continuous_of_finiteDimensional.tendsto (fun x => ∫ ℓ, F.vec m (shiftPt I 0 ℓ) x)).comp (tendsto_pi_nhds.2 hlim)
    rw [seLin_integral hint] at h1
    refine h1.congr' (hev.mono fun β hβ => ?_)
    exact seLin_integral fun x => Integrand.integrable_vec (h.gap β hβ.1 hβ.2) x

end QED.FourLoop.Ring

end
