/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerThree
import QED.FourLoop.SetFour.InnerHalfTurn
import QED.FourLoop.SetFour.InnerSlit

/-!
# Group IV(d): the tensor with two factors of photon momenta, written out

`box_arcs`: at real photon momenta the light-by-light tensor is the sum of five integrals over the
loop momentum. The slashes of the momenta of the photons `0` and `3` stand at their vertices, and
the indices of these photons are inserted into lines of the loop. All integrals converge
absolutely.

* `family_limits`: the two derivatives of the integral of a function of the photon momenta;
* `insertWord`, `arcSum`: a word with two insertions, and the pairs of lines for each order.
-/

@[expose] public section

open Complex MeasureTheory Matrix Set Filter Topology
open QED.TotalProof.Lbl
open scoped Matrix.Norms.Operator

namespace QED.FourLoop.InnerLight

/-! ### The limits for a family -/

/-- **The double difference and its limits** for a function `g s t M q` of the loop mass and the
loop momentum. The difference of two masses has the integral `π² (b s t M - b s t N)`, and `b`
tends to zero at large mass. -/
theorem family_limits {g : ℝ → ℝ → ℝ → (Fin 4 → ℝ) → ℂ} {b : ℝ → ℝ → ℝ → ℂ} {M : ℝ} (hM : 0 < M)
    (tw : Twice (far (m := M)) 4 fun s t p => g s t p.1.2 p.1.1)
    (hc : ∀ s t N, M ≤ N → Continuous (g s t N))
    (hi : ∀ s t N, M ≤ N → Integrable (fun q => g s t M q - g s t N q) ∧
      ∫ q, (g s t M q - g s t N q) = (Real.pi : ℂ) ^ 2 * (b s t M - b s t N))
    (hb : ∀ s t, Tendsto (b s t) atTop (𝓝 0)) {gt : ℝ → (Fin 4 → ℝ) → ℂ} {gst : (Fin 4 → ℝ) → ℂ}
    (d1 : ∀ s q, HasDerivAt (fun t => g s t M q) (gt s q) 0)
    (d2 : ∀ q, HasDerivAt (fun s => gt s q) (gst q) 0) :
    Integrable gst ∧ ∃ Ψ : ℝ → ℂ, (∀ s, |s| ≤ 1 → Tendsto (fun t : ℝ => (t : ℂ)⁻¹ *
        ((Real.pi : ℂ) ^ 2 * double (fun s t => b s t M) s t)) (𝓝[≠] 0) (𝓝 (Ψ s))) ∧
      Tendsto (fun s : ℝ => (s : ℂ)⁻¹ * Ψ s) (𝓝[≠] 0) (𝓝 (∫ q, gst q)) := by
  obtain ⟨Fs, Ft, Fst, -, h2, h3, C, hC, h4⟩ := tw
  -- the bound of the double difference
  have b1 (s t : ℝ) (hs : |s| ≤ 1) (ht : |t| ≤ 1) (p : Far M) :
      ‖double (fun s t => g s t p.1.2 p.1.1) s t‖ ≤ C * far p ^ 6 := by
    have h0 : 0 ≤ C * far p ^ 6 := mul_nonneg hC (pow_nonneg (far_pos hM p).le _)
    have a1 (t : ℝ) (ht : |t| ≤ 1) : ‖Ft s t p - Ft 0 t p‖ ≤ C * far p ^ 6 :=
      (step_le (fun s => h3 s t p) (fun s hs => (h4 s t p hs ht).2.2.2) hs).trans
        (mul_le_of_le_one_right h0 hs)
    exact (step_le (fun t => (h2 s t p).sub (h2 0 t p)) a1 ht).trans (mul_le_of_le_one_right h0 ht)
  -- the integral of the double difference
  have key (s t : ℝ) (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
      ∫ q, double (fun s t => g s t M q) s t =
        (Real.pi : ℂ) ^ 2 * double (fun s t => b s t M) s t := by
    have mD (N : ℝ) (hN : M ≤ N) : AEStronglyMeasurable
        (fun q => double (fun s t => g s t N q) s t) :=
      (((hc s t N hN).sub (hc 0 t N hN)).sub
        ((hc s 0 N hN).sub (hc 0 0 N hN))).aestronglyMeasurable
    have diff (N : ℝ) (hN : M ≤ N) := double_diff (μ := volume)
      (g := fun s t q => g s t M q) (g' := fun s t q => g s t N q)
      (β := fun s t => (Real.pi : ℂ) ^ 2 * b s t M)
      (β' := fun s t => (Real.pi : ℂ) ^ 2 * b s t N) s t fun s t => by
        rw [← mul_sub]
        exact hi s t N hN
    have b1' (N : ℝ) (hN : M ≤ N) (q : Fin 4 → ℝ) := b1 s t hs ht ⟨(q, N), hN⟩
    have fl (N : ℝ) (hN : M ≤ N) (q : Fin 4 → ℝ) := far_le hM ⟨(q, N), hN⟩
    have hfar (N : ℝ) (hN : M ≤ N) (q : Fin 4 → ℝ) : far (⟨(q, N), hN⟩ : Far M) = (N + ‖q‖)⁻¹ :=
      rfl
    simp only [hfar] at b1' fl
    set D : ℝ → (Fin 4 → ℝ) → ℂ := fun N q => double (fun s t => g s t N q) s t with hD
    change ∀ N, M ≤ N → ∀ q, ‖D N q‖ ≤ _ at b1'
    change ∀ N, M ≤ N → AEStronglyMeasurable (D N) at mD
    change ∀ N, M ≤ N → ∫ q, (D M q - D N q) = _ at diff
    change ∫ q, D M q = _
    clear_value D
    set K := C * (1 + M⁻¹) ^ 6
    have b2 (N : ℝ) (hN : M ≤ N) (q : Fin 4 → ℝ) : ‖D N q‖ ≤ K * ((1 + ‖q‖) ^ 6)⁻¹ := by
      refine (b1' N hN q).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (fl N hN q) hC
    have iD (N : ℝ) (hN : M ≤ N) : Integrable (D N) :=
      (integrable_six K).mono' (mD N hN) (.of_forall (b2 N hN))
    have l1 : Tendsto (fun N => ∫ q, D N q) atTop (𝓝 0) := by
      have h5 := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := atTop)
        (F := D) (f := fun _ => 0) (fun q => K * ((1 + ‖q‖) ^ 6)⁻¹)
        ((eventually_ge_atTop M).mono fun N hN => mD N hN)
        ((eventually_ge_atTop M).mono fun N hN => .of_forall (b2 N hN)) (integrable_six K)
        (.of_forall fun q => ?_)
      · simpa using h5
      · have h6 : Tendsto (fun N : ℝ => C * (N + ‖q‖)⁻¹ ^ 6) atTop (𝓝 (C * 0 ^ 6)) :=
          ((tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_id)).pow
            6).const_mul C
        rw [zero_pow (by norm_num), mul_zero] at h6
        exact squeeze_zero_norm' ((eventually_ge_atTop M).mono fun N hN => b1' N hN q) h6
    have bb (s t : ℝ) := (hb s t).const_mul ((Real.pi : ℂ) ^ 2)
    have l2 := ((bb s t).sub (bb 0 t)).sub ((bb s 0).sub (bb 0 0))
    simp only [mul_zero, sub_zero] at l2
    have l3 : Tendsto (fun N => (∫ q, D M q) - ∫ q, D N q) atTop (𝓝 ((∫ q, D M q) - 0)) :=
      tendsto_const_nhds.sub l1
    have l4 := l3.congr' ((eventually_ge_atTop M).mono fun N hN =>
      (integral_sub (iD M le_rfl) (iD N hN)).symm.trans (diff N hN))
    have l5 := tendsto_nhds_unique l4 (tendsto_const_nhds.sub l2)
    rw [sub_zero, sub_zero] at l5
    rw [l5]
    simp only [double]
    ring
  -- the two limits
  let P (q : Fin 4 → ℝ) : Far M := ⟨(q, M), le_rfl⟩
  have e1 (s : ℝ) (q : Fin 4 → ℝ) : Ft s 0 (P q) = gt s q := (h2 s 0 (P q)).unique (d1 s q)
  have e2 (q : Fin 4 → ℝ) : Fst 0 0 (P q) = gst q := by
    have h := h3 0 0 (P q)
    simp only [e1] at h
    exact h.unique (d2 q)
  obtain ⟨i, l1, l2⟩ := double_limits (μ := volume) (g := fun s t q => g s t M q)
    (gt := fun s t q => Ft s t (P q)) (gst := fun s t q => Fst s t (P q))
    (integrable_six (C * (1 + M⁻¹) ^ 6)) (fun s t q => h2 s t (P q)) (fun s t q => h3 s t (P q))
    (fun s t q hs ht => (h4 s t (P q) hs ht).2.2.2.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (far_le hM (P q)) hC))
    fun s t => (hc s t M le_rfl).aestronglyMeasurable
  simp only [e2] at i l2
  refine ⟨i, fun s => ∫ q, (Ft s 0 (P q) - Ft 0 0 (P q)), fun s hs => ?_, l2⟩
  refine (l1 s hs).congr' ?_
  have near : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| ≤ 1 := by
    refine nhdsWithin_le_nhds ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with t ht
    simpa using ht
  filter_upwards [near] with t ht
  exact congrArg _ (key s t hs ht)

/-! ### The insertions -/

/-- The loop with `A` inserted into the line `i` and `B` into the line `j`. -/
noncomputable def insertWord (H L : Fin 4 → Spin) (i j : Fin 4) (A B : Spin) : ℂ :=
  ringWord H (Function.update (Function.update L i (L i * A * L i)) j (L j * B * L j))

/-- The sum over the lines between the photons `0` and `2` and the lines between the photons `3`
and `2`. -/
def arcSum (F : Fin 3) (f : Fin 4 → Fin 4 → ℂ) : ℂ := ![f 0 2 + f 1 2, f 3 2, f 0 1 + f 0 2] F

/-- The momentum of the photon `0` in the lines. -/
def runs₀ : Fin 3 → Fin 4 → ℝ := ![![1, 1, 0, 0], ![0, 0, 0, -1], ![1, 0, 0, 0]]

/-- The momentum of the photon `3` in the lines. -/
def runs₃ : Fin 3 → Fin 4 → ℝ := ![![0, 0, -1, 0], ![0, 0, 1, 0], ![0, -1, -1, 0]]

private theorem momT_runs₀ (F : Fin 3) (ν : Fin 4 → Fin 4) (j : Fin 4) :
    momT F (unitShift ν 0) j = runs₀ F j • (Pi.single (ν 0) 1 : Fin 4 → ℝ) := by
  fin_cases F <;> fin_cases j <;> simp [momT, unitShift, runs₀]

private theorem momT_runs₃ (F : Fin 3) (ν : Fin 4 → Fin 4) (j : Fin 4) :
    momT F (unitShift ν 3) j = runs₃ F j • (Pi.single (ν 3) 1 : Fin 4 → ℝ) := by
  fin_cases F <;> fin_cases j <;> simp [momT, unitShift, runs₃]

private theorem slash_run (c : ℝ) (μ : Fin 4) :
    slashE (castE (c • (Pi.single μ 1 : Fin 4 → ℝ))) = (c : ℂ) • gammaE μ := by
  have e (x : Fin 4) : (((c • (Pi.single μ 1 : Fin 4 → ℝ)) x : ℝ) : ℂ) =
      if x = μ then (c : ℂ) else 0 := by
    rw [Pi.smul_apply, Pi.single_apply]
    split_ifs <;> simp
  simp only [slashE, castE, e, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/-- The derivative of a word of the loop. -/
theorem hasDerivAt_ringWord (H : Fin 4 → Spin) {X : ℝ → Fin 4 → Spin} {X' : Fin 4 → Spin} {t : ℝ}
    (h : ∀ j, HasDerivAt (fun t => X t j) (X' j) t) : HasDerivAt (fun t => ringWord H (X t))
      (∑ j, ringWord H (Function.update (X t) j (X' j))) t := by
  have h1 := ((((((((h 0).const_mul (H 0)).mul_const (H 1)).mul (h 1)).mul_const (H 2)).mul
    (h 2)).mul_const (H 3)).mul (h 3))
  have h2 := traceL.hasFDerivAt.comp_hasDerivAt t h1
  refine h2.congr_deriv ?_
  change trace (_ : Spin) = _
  simp [Fin.sum_univ_four, ringWord, add_mul, mul_assoc]

/-- The sum of the two derivatives over the lines. -/
private theorem two_insertions (F : Fin 3) (H L : Fin 4 → Spin) (A B : Spin) :
    ∑ j, ∑ i, ringWord H (Function.update (Function.update L j
        (-(L j * ((runs₃ F j : ℂ) • B) * L j))) i
      (if i = j then -(-(L j * ((runs₀ F j : ℂ) • A) * L j) * ((runs₃ F j : ℂ) • B) * L j +
          L j * ((runs₃ F j : ℂ) • B) * -(L j * ((runs₀ F j : ℂ) • A) * L j))
        else -(L i * ((runs₀ F i : ℂ) • A) * L i))) =
      -arcSum F fun i j => insertWord H L i j A B := by
  fin_cases F <;>
    simp [Fin.sum_univ_four, ringWord, insertWord, arcSum, runs₀, runs₃] <;> ring

/-- The lines of one order at the mass `1`. -/
noncomputable def lineT (F : Fin 3) (κ : Fin 4 → Fin 4 → ℝ) (q : Fin 4 → ℝ) (j : Fin 4) : Spin :=
  lineR 1 q (momT F κ j)

/-- **The derivatives of the three orders.** -/
private theorem deriv_three (V : Fin 4 → Spin) (κ : Fin 4 → Fin 4 → ℝ) (ν : Fin 4 → Fin 4) :
    ∃ gt : ℝ → (Fin 4 → ℝ) → ℂ, (∀ s q, HasDerivAt (fun t : ℝ =>
        threeR V (κ + s • unitShift ν 0 + t • unitShift ν 3) 1 q) (gt s q) 0) ∧
      ∀ q, HasDerivAt (fun s => gt s q) (-∑ F : Fin 3, 2 * arcSum F fun i j =>
        insertWord (fun j => V (ordT F j)) (lineT F κ q) i j (gammaE (ν 0)) (gammaE (ν 3))) 0 := by
  let L (F : Fin 3) (q : Fin 4 → ℝ) (s t : ℝ) (j : Fin 4) : Spin := lineR 1 q (momT F κ j +
    s • (runs₀ F j • (Pi.single (ν 0) 1 : Fin 4 → ℝ)) +
      t • (runs₃ F j • (Pi.single (ν 3) 1 : Fin 4 → ℝ)))
  have dt (F : Fin 3) (q : Fin 4 → ℝ) (s : ℝ) (j : Fin 4) : HasDerivAt (fun t => L F q s t j)
      (-(L F q s 0 j * ((runs₃ F j : ℂ) • gammaE (ν 3)) * L F q s 0 j)) 0 := by
    rw [← slash_run]
    exact hasDerivAt_lineR one_pos q _ _ 0
  have ds (F : Fin 3) (q : Fin 4 → ℝ) (j : Fin 4) : HasDerivAt (fun s => L F q s 0 j)
      (-(L F q 0 0 j * ((runs₀ F j : ℂ) • gammaE (ν 0)) * L F q 0 0 j)) 0 := by
    have h := hasDerivAt_lineR one_pos q (momT F κ j) (runs₀ F j • Pi.single (ν 0) 1) 0
    rw [slash_run] at h
    simpa only [L, zero_smul, add_zero] using h
  have e0 (F : Fin 3) (q : Fin 4 → ℝ) : L F q 0 0 = lineT F κ q := by
    funext j
    simp only [L, zero_smul, add_zero, lineT]
  refine ⟨fun s q => ∑ F : Fin 3, 2 * ∑ j, ringWord (fun j => V (ordT F j)) (Function.update
    (L F q s 0) j (-(L F q s 0 j * ((runs₃ F j : ℂ) • gammaE (ν 3)) * L F q s 0 j))),
    fun s q => ?_, fun q => ?_⟩
  · simp only [threeR, momT_line, momT_runs₀, momT_runs₃]
    exact HasDerivAt.fun_sum fun F _ => (hasDerivAt_ringWord _ fun j => dt F q s j).const_mul 2
  · rw [← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun F _ => ?_
    rw [← mul_neg, ← two_insertions, ← e0]
    refine (HasDerivAt.fun_sum fun j _ => ?_).const_mul 2
    refine hasDerivAt_ringWord _ fun i => ?_
    simp only [Function.update_apply]
    split_ifs with hij
    · exact (((ds F q j).mul_const _).mul (ds F q j)).neg
    · exact ds F q i

/-- The vertices of the loop: the slashes of the momenta of the photons `0` and `3` and the
gamma matrices of the photons `1` and `2`. -/
noncomputable def ends (x y : Fin 4 → ℂ) (ν : Fin 4 → Fin 4) : Fin 4 → Spin :=
  ![slashE x, gammaE (ν 1), gammaE (ν 2), slashE y]

private theorem sum_ends (F : Fin 3) (κ : Fin 4 → Fin 4 → ℝ) (ν : Fin 4 → Fin 4)
    (S : Fin 4 → Spin) :
    ∑ a, ∑ b, (κ 0 a : ℂ) * κ 3 b * ringWord (fun j => gammaE (reindex ν a b (ordT F j))) S =
      ringWord (fun j => ends (castE (κ 0)) (castE (κ 3)) ν (ordT F j)) S := by
  have hv (a b : Fin 4) (j : Fin 4) : gammaE (reindex ν a b j) =
      ![gammaE a, gammaE (ν 1), gammaE (ν 2), gammaE b] j := by
    fin_cases j <;> simp [reindex]
  simp only [hv, ends]
  fin_cases F <;>
    simp only [ordT, ringWord, slashE, castE, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum,
      mul_smul_comm, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, Matrix.cons_val, mul_assoc,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
      mul_left_comm _ _ _)

/-- **The light-by-light tensor with two factors of photon momenta**, written out, at real
momenta. Each of the five integrals converges absolutely. -/
theorem box_arcs {κ : Fin 4 → Fin 4 → ℝ} (h : ∑ j, κ j = 0) (ν : Fin 4 → Fin 4) :
    (Real.pi : ℂ) ^ 2 * box (fun i => castE (κ i)) ν =
      -∫ q, ∑ F : Fin 3, 2 * arcSum F fun i j => insertWord
        (fun j => ends (castE (κ 0)) (castE (κ 3)) ν (ordT F j)) (lineT F κ q) i j
          (gammaE (ν 0)) (gammaE (ν 3)) := by
  have hsum := sum_line h (sum_unitShift ν 0) (sum_unitShift ν 3)
  have key (a b : Fin 4) : Integrable (fun q => -∑ F : Fin 3, 2 * arcSum F fun i j =>
      insertWord (fun j => gammaE (reindex ν a b (ordT F j))) (lineT F κ q) i j (gammaE (ν 0))
        (gammaE (ν 3))) ∧ ∃ Ψ : ℝ → ℂ, (∀ s, |s| ≤ 1 → Tendsto (fun t : ℝ => (t : ℂ)⁻¹ *
        ((Real.pi : ℂ) ^ 2 * double (fun s t => boxMass (reindex ν a b) 1
          (κ + s • unitShift ν 0 + t • unitShift ν 3)) s t)) (𝓝[≠] 0) (𝓝 (Ψ s))) ∧
      Tendsto (fun s : ℝ => (s : ℂ)⁻¹ * Ψ s) (𝓝[≠] 0)
        (𝓝 (∫ q, -∑ F : Fin 3, 2 * arcSum F fun i j =>
          insertWord (fun j => gammaE (reindex ν a b (ordT F j))) (lineT F κ q) i j (gammaE (ν 0))
            (gammaE (ν 3)))) := by
    obtain ⟨gt, d1, d2⟩ := deriv_three (fun j => gammaE (reindex ν a b j)) κ ν
    exact family_limits (g := fun s t M q => threeR (fun j => gammaE (reindex ν a b j))
        (κ + s • unitShift ν 0 + t • unitShift ν 3) M q)
      (b := fun s t M => boxMass (reindex ν a b) M (κ + s • unitShift ν 0 + t • unitShift ν 3))
      one_pos (twice_three one_pos _ κ _ _) (fun s t N hN => continuous_threeR _ _
        (one_pos.trans_le hN)) (fun s t N hN => three_integral (hsum s t) _ one_pos
          (one_pos.trans_le hN)) (fun s t => tendsto_boxMass _ (hsum s t)) d1 d2
  choose i Ψ l1 l2 using key
  have e := two_limits (B := fun s t => (Real.pi : ℂ) ^ 2 *
    boxMass ν 1 (κ + s • unitShift ν 0 + t • unitShift ν 3))
    (c := fun a b => (κ 0 a : ℂ) * κ 3 b) l1 l2 (fun s t _ _ => double_ward h ν one_pos s t)
    (fun s => continuous_const.mul (continuous_boxMass ν 1 (by fun_prop) fun t => hsum s t))
    (continuous_const.mul (continuous_boxMass ν 1 (by fun_prop) fun s => hsum s 0))
  have e' : (Real.pi : ℂ) ^ 2 * box (fun i => castE (κ i)) ν = (Real.pi : ℂ) ^ 2 *
      boxMass ν 1 (κ + (0 : ℝ) • unitShift ν 0 + (0 : ℝ) • unitShift ν 3) := by
    simp [boxMass]
  rw [e', e]
  simp only [← integral_const_mul]
  rw [← integral_neg]
  have i' (a b : Fin 4) := (i a b).const_mul ((κ 0 a : ℂ) * κ 3 b)
  rw [Finset.sum_congr rfl fun a _ => (integral_finsetSum _ fun b _ => i' a b).symm,
    ← integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => i' a b]
  refine integral_congr_ae (.of_forall fun q => ?_)
  have pull (F : Fin 3) (i j : Fin 4) := sum_ends F κ ν (Function.update (Function.update
    (lineT F κ q) i (lineT F κ q i * gammaE (ν 0) * lineT F κ q i)) j
      (lineT F κ q j * gammaE (ν 3) * lineT F κ q j))
  simp only [Fin.sum_univ_three, arcSum, Matrix.cons_val, insertWord, ← pull, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end QED.FourLoop.InnerLight

end
