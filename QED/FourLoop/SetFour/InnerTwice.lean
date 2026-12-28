/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerWard
import QED.FourLoop.SetFour.InnerKernelPlain
import QED.FourLoop.SetFour.InnerLineBound

/-!
# Group IV(d): two derivatives of the loop in the photon momenta

The momenta of the loop depend on two real variables `s` and `t`. Each derivative of a propagator
doubles it, so it adds one power of `ρ = (M + ‖q‖)⁻¹` at large loop momentum `q` and at large mass
`M`.

* `Twice ρ n F`: `F` has the derivatives in `s`, in `t` and in both, and they are bounded by
  `ρ ^ n`, `ρ ^ (n + 1)` and `ρ ^ (n + 2)`;
* `twice_line`: a propagator has this property with `n = 1`;
* `twice_orders`: the sum over the six orders of the photons has it with `n = 4`.
-/

@[expose] public section

open Complex MeasureTheory Matrix Set Filter Topology
open QED.TotalProof.Lbl
open scoped Matrix.Norms.Operator

namespace QED.FourLoop.InnerLight

/-! ### Functions of two variables with two derivatives -/

/-- `F s t` depends on a parameter `i`. It has derivatives in `s` and `t`, once in each, which are
bounded uniformly for `|s|, |t| ≤ 1`. Each derivative gives one more power of `ρ`. -/
def Twice {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ρ : ι → ℝ) (n : ℕ)
    (F : ℝ → ℝ → ι → E) : Prop :=
  ∃ Fs Ft Fst : ℝ → ℝ → ι → E,
    (∀ s t i, HasDerivAt (fun s => F s t i) (Fs s t i) s) ∧
    (∀ s t i, HasDerivAt (fun t => F s t i) (Ft s t i) t) ∧
    (∀ s t i, HasDerivAt (fun s => Ft s t i) (Fst s t i) s) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t i, |s| ≤ 1 → |t| ≤ 1 → ‖F s t i‖ ≤ C * ρ i ^ n ∧
      ‖Fs s t i‖ ≤ C * ρ i ^ (n + 1) ∧ ‖Ft s t i‖ ≤ C * ρ i ^ (n + 1) ∧
        ‖Fst s t i‖ ≤ C * ρ i ^ (n + 2)

section Calculus

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ρ : ι → ℝ}

theorem Twice.const (hρ : ∀ i, 0 ≤ ρ i) (A : E) : Twice ρ 0 fun _ _ _ => A := by
  refine ⟨fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, fun _ t _ => hasDerivAt_const _ _,
    fun s _ _ => hasDerivAt_const _ _, fun _ _ _ => hasDerivAt_const _ _, ‖A‖, norm_nonneg A,
    fun s t i _ _ => ?_⟩
  have := hρ i
  simp only [pow_zero, mul_one, norm_zero, le_refl, true_and]
  exact ⟨by positivity, by positivity, by positivity⟩

theorem Twice.sum {κ : Type*} (S : Finset κ) {n : ℕ} {F : κ → ℝ → ℝ → ι → E}
    (h : ∀ k ∈ S, Twice ρ n (F k)) :
    Twice ρ n fun s t i => ∑ k ∈ S, F k s t i := by
  classical
  choose! Fs Ft Fst h1 h2 h3 C hC h4 using h
  refine ⟨fun s t i => ∑ k ∈ S, Fs k s t i, fun s t i => ∑ k ∈ S, Ft k s t i,
    fun s t i => ∑ k ∈ S, Fst k s t i, fun s t i => HasDerivAt.fun_sum fun k hk => h1 k hk s t i,
    fun s t i => HasDerivAt.fun_sum fun k hk => h2 k hk s t i,
    fun s t i => HasDerivAt.fun_sum fun k hk => h3 k hk s t i, ∑ k ∈ S, C k,
    Finset.sum_nonneg hC, fun s t i hs ht => ?_⟩
  simp only [Finset.sum_mul]
  exact ⟨norm_sum_le_of_le _ fun k hk => (h4 k hk s t i hs ht).1,
    norm_sum_le_of_le _ fun k hk => (h4 k hk s t i hs ht).2.1,
    norm_sum_le_of_le _ fun k hk => (h4 k hk s t i hs ht).2.2.1,
    norm_sum_le_of_le _ fun k hk => (h4 k hk s t i hs ht).2.2.2⟩

/-- A bounded linear map. -/
theorem Twice.map {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (T : E →L[ℝ] E') {n : ℕ}
    {F : ℝ → ℝ → ι → E} (h : Twice ρ n F) : Twice ρ n fun s t i => T (F s t i) := by
  obtain ⟨Fs, Ft, Fst, h1, h2, h3, C, hC, h4⟩ := h
  refine ⟨fun s t i => T (Fs s t i), fun s t i => T (Ft s t i), fun s t i => T (Fst s t i),
    fun s t i => T.hasFDerivAt.comp_hasDerivAt s (h1 s t i),
    fun s t i => T.hasFDerivAt.comp_hasDerivAt t (h2 s t i),
    fun s t i => T.hasFDerivAt.comp_hasDerivAt s (h3 s t i), ‖T‖ * C, by positivity,
    fun s t i hs ht => ?_⟩
  obtain ⟨b1, b2, b3, b4⟩ := h4 s t i hs ht
  simp only [mul_assoc]
  exact ⟨T.le_opNorm_of_le b1, T.le_opNorm_of_le b2, T.le_opNorm_of_le b3, T.le_opNorm_of_le b4⟩

end Calculus

theorem Twice.mul {ι : Type*} {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i) {n m : ℕ} {F G : ℝ → ℝ → ι → Spin}
    (hF : Twice ρ n F) (hG : Twice ρ m G) : Twice ρ (n + m) fun s t i => F s t i * G s t i := by
  obtain ⟨Fs, Ft, Fst, f1, f2, f3, C, hC, f4⟩ := hF
  obtain ⟨Gs, Gt, Gst, g1, g2, g3, D, hD, g4⟩ := hG
  refine ⟨fun s t i => Fs s t i * G s t i + F s t i * Gs s t i,
    fun s t i => Ft s t i * G s t i + F s t i * Gt s t i,
    fun s t i => Fst s t i * G s t i + Ft s t i * Gs s t i +
      (Fs s t i * Gt s t i + F s t i * Gst s t i),
    fun s t i => (f1 s t i).mul (g1 s t i), fun s t i => (f2 s t i).mul (g2 s t i),
    fun s t i => ((f3 s t i).mul (g1 s t i)).add ((f1 s t i).mul (g3 s t i)), 4 * (C * D),
    by positivity, fun s t i hs ht => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := f4 s t i hs ht
  obtain ⟨b1, b2, b3, b4⟩ := g4 s t i hs ht
  have hr := hρ i
  have p (k : ℕ) : 0 ≤ C * D * ρ i ^ k := by positivity
  have step {A B : Spin} {j k : ℕ} (l : ℕ) (hl : j + k = l) (hA : ‖A‖ ≤ C * ρ i ^ j)
      (hB : ‖B‖ ≤ D * ρ i ^ k) : ‖A * B‖ ≤ C * D * ρ i ^ l := by
    refine (norm_mul_le _ _).trans ((mul_le_mul hA hB (norm_nonneg _) (by positivity)).trans_eq ?_)
    rw [← hl, pow_add]
    ring
  have p0 := p (n + m)
  have p1 := p (n + m + 1)
  have p2 := p (n + m + 2)
  refine ⟨(step (n + m) rfl a1 b1).trans (by linarith), ?_, ?_, ?_⟩
  · refine (norm_add_le _ _).trans ?_
    linarith [step (n + m + 1) (by ring) a2 b1, step (n + m + 1) (by ring) a1 b2]
  · refine (norm_add_le _ _).trans ?_
    linarith [step (n + m + 1) (by ring) a3 b1, step (n + m + 1) (by ring) a1 b3]
  · refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
    linarith [step (n + m + 2) (by ring) a4 b1, step (n + m + 2) (by ring) a3 b2,
      step (n + m + 2) (by ring) a2 b3, step (n + m + 2) (by ring) a1 b4]

/-! ### One propagator -/

/-- The loop momentum and the mass, with a lower bound of the mass. -/
abbrev Far (m : ℝ) : Type := {p : (Fin 4 → ℝ) × ℝ // m ≤ p.2}

/-- The small quantity at large loop momentum and at large mass. -/
noncomputable def far {m : ℝ} (p : Far m) : ℝ := (p.1.2 + ‖p.1.1‖)⁻¹

theorem far_pos {m : ℝ} (hm : 0 < m) (p : Far m) : 0 < far p := by
  have h1 := p.2
  have h2 := norm_nonneg p.1.1
  exact inv_pos.2 (by linarith)

private theorem num_le {M : ℝ} (hM : 0 ≤ M) (v : Fin 4 → ℂ) : ‖numE M v‖ ≤ M + 4 * ‖v‖ := by
  rw [numE]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (slashE_norm_le v))
  rw [norm_smul, norm_real, Real.norm_of_nonneg hM]
  simp

/-- The propagator at momenta in a fixed ball. -/
theorem lineR_far {m : ℝ} (hm : 0 < m) (R : ℝ) (hR : 0 ≤ R) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (p : Far m) (w : Fin 4 → ℝ), ‖w‖ ≤ R → ‖lineR p.1.2 p.1.1 w‖ ≤ C * far p := by
  refine ⟨8 * (1 + R / m), by positivity, fun p w hw => ?_⟩
  obtain ⟨⟨q, M⟩, hp⟩ := p
  change m ≤ M at hp
  change ‖lineR M q w‖ ≤ 8 * (1 + R / m) * (M + ‖q‖)⁻¹
  have hM : 0 < M := hm.trans_le hp
  have hq := norm_nonneg q
  set y := ‖q + w‖ with hy
  have hy0 : 0 ≤ y := norm_nonneg _
  have e : castE q + castE w = castE (q + w) := by
    funext μ
    simp [castE]
  have h1 : ‖numE M (castE q + castE w)‖ ≤ 4 * (M + y) := by
    refine (num_le hM.le _).trans ?_
    rw [e, norm_castE, ← hy]
    linarith
  have h2 : (M + y) ^ 2 / 2 ≤ ‖lineDen M (castE w) q‖ := by
    rw [lineDen_real, norm_real]
    refine le_trans ?_ (le_abs_self _)
    have h3 := sum_sq_ge (q + w)
    rw [sqE]
    nlinarith [sq_nonneg (M - y)]
  have h4 : ‖lineR M q w‖ ≤ 8 * (M + y)⁻¹ := by
    rw [lineR, norm_smul, norm_inv]
    calc _ ≤ ((M + y) ^ 2 / 2)⁻¹ * (4 * (M + y)) :=
          mul_le_mul (inv_anti₀ (by positivity) h2) h1 (norm_nonneg _) (by positivity)
      _ = _ := by field_simp; ring
  have h5 : M + ‖q‖ ≤ (1 + R / m) * (M + y) := by
    have h6 : ‖q‖ ≤ y + ‖w‖ := by simpa using norm_sub_le (q + w) w
    have h7 : R ≤ R / m * M := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm]
      exact mul_le_mul_of_nonneg_left hp hR
    have h8 : 0 ≤ R / m * y := by positivity
    linarith
  refine h4.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  linarith

theorem continuous_lineR {M : ℝ} (hM : 0 < M) :
    Continuous fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => lineR M p.1 p.2 := by
  have h1 : Continuous fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => lineDen M (castE p.2) p.1 := by
    unfold lineDen sqC castE
    fun_prop
  have h2 : Continuous fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => numE M (castE p.1 + castE p.2) := by
    unfold numE slashE castE
    fun_prop
  exact (h1.inv₀ fun p => lineDen_ne hM p.2 p.1).smul h2

/-- **The derivative of a propagator** in the direction `e`. -/
theorem hasDerivAt_lineR {M : ℝ} (hM : 0 < M) (q w e : Fin 4 → ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => lineR M q (w + t • e))
      (-(lineR M q (w + t • e) * slashE (castE e) * lineR M q (w + t • e))) t := by
  have hs (c : ℝ) : slashE (castE (c • e)) = (c : ℂ) • slashE (castE e) := by
    simp only [slashE, castE, Pi.smul_apply, smul_eq_mul, ofReal_mul, Finset.smul_sum, mul_smul]
  refine hasDerivAt_iff_tendsto_slope.2 ?_
  have hc : Tendsto (fun x : ℝ => -(lineR M q (w + t • e) * slashE (castE e) *
      lineR M q (w + x • e))) (𝓝[≠] t)
      (𝓝 (-(lineR M q (w + t • e) * slashE (castE e) * lineR M q (w + t • e)))) := by
    have h : Continuous fun x : ℝ => lineR M q (w + x • e) :=
      (continuous_lineR hM).comp (f := fun x : ℝ => (q, w + x • e)) (by fun_prop)
    exact ((continuous_const.mul h).neg.tendsto t).mono_left nhdsWithin_le_nhds
  refine hc.congr' (eventually_mem_nhdsWithin.mono fun x hx => ?_)
  have hx' : x - t ≠ 0 := sub_ne_zero.2 hx
  have h := line_ward hM q (w + t • e) (w + x • e) ((x - t) • e) (by module)
  rw [hs, mul_smul_comm, smul_mul_assoc] at h
  rw [slope_def_module, ← neg_sub (lineR M q (w + t • e)), ← h, smul_neg, ← Complex.coe_smul,
    smul_smul, ← ofReal_mul, inv_mul_cancel₀ hx', ofReal_one, one_smul]

/-- **A propagator** whose momentum depends linearly on the two variables. -/
theorem twice_line {m : ℝ} (hm : 0 < m) (w a b : Fin 4 → ℝ) :
    Twice (far (m := m)) 1 fun s t p => lineR p.1.2 p.1.1 (w + s • a + t • b) := by
  obtain ⟨C, hC, h⟩ := lineR_far hm (‖w‖ + ‖a‖ + ‖b‖) (by positivity)
  set L : ℝ → ℝ → Far m → Spin := fun s t p => lineR p.1.2 p.1.1 (w + s • a + t • b) with hL
  set A := slashE (castE a)
  set B := slashE (castE b)
  have pos (p : Far m) : 0 < p.1.2 := hm.trans_le p.2
  have da (s t : ℝ) (p : Far m) : HasDerivAt (fun s => L s t p) (-(L s t p * A * L s t p)) s := by
    have := hasDerivAt_lineR (pos p) p.1.1 (w + t • b) a s
    simpa only [hL, add_right_comm w _ (t • b)] using this
  have db (s t : ℝ) (p : Far m) : HasDerivAt (fun t => L s t p) (-(L s t p * B * L s t p)) t :=
    hasDerivAt_lineR (pos p) p.1.1 (w + s • a) b t
  have hb (s t : ℝ) (p : Far m) (hs : |s| ≤ 1) (ht : |t| ≤ 1) : ‖L s t p‖ ≤ C * far p := by
    refine h p _ ((norm_add₃_le).trans ?_)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [norm_nonneg a, norm_nonneg b]
  refine ⟨fun s t p => -(L s t p * A * L s t p), fun s t p => -(L s t p * B * L s t p),
    fun s t p => -(-(L s t p * A * L s t p) * B * L s t p +
      L s t p * B * -(L s t p * A * L s t p)), da, db,
    fun s t p => (((da s t p).mul_const B).mul (da s t p)).neg,
    C + C ^ 2 * (‖A‖ + ‖B‖) + 2 * (C ^ 3 * ‖A‖ * ‖B‖), by positivity, fun s t p hs ht => ?_⟩
  have r0 := (far_pos hm p).le
  have l := hb s t p hs ht
  have two (X : Spin) : ‖L s t p * X * L s t p‖ ≤ C ^ 2 * ‖X‖ * far p ^ 2 := by
    refine (norm_mul_le_of_le (norm_mul_le_of_le l le_rfl) l).trans_eq (by ring)
  have three (X Y : Spin) : ‖L s t p * X * L s t p * Y * L s t p‖ ≤
      C ^ 3 * ‖X‖ * ‖Y‖ * far p ^ 3 :=
    (norm_mul_le_of_le (norm_mul_le_of_le (two X) le_rfl) l).trans_eq (by ring)
  have c1 : 0 ≤ C ^ 2 * (‖A‖ + ‖B‖) := by positivity
  have c2 : 0 ≤ 2 * (C ^ 3 * ‖A‖ * ‖B‖) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pow_one]
    exact l.trans (mul_le_mul_of_nonneg_right (by linarith) r0)
  · rw [norm_neg]
    refine (two A).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    nlinarith [mul_nonneg (sq_nonneg C) (norm_nonneg B)]
  · rw [norm_neg]
    refine (two B).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    nlinarith [mul_nonneg (sq_nonneg C) (norm_nonneg A)]
  · rw [norm_neg]
    refine (norm_add_le _ _).trans ?_
    have e1 : -(L s t p * A * L s t p) * B * L s t p = -(L s t p * A * L s t p * B * L s t p) := by
      simp only [neg_mul]
    have e2 : L s t p * B * -(L s t p * A * L s t p) = -(L s t p * B * L s t p * A * L s t p) := by
      simp only [mul_neg, mul_assoc]
    rw [e1, e2, norm_neg, norm_neg]
    refine (add_le_add (three A B) (three B A)).trans ?_
    have : 0 ≤ (C + C ^ 2 * (‖A‖ + ‖B‖)) * far p ^ 3 := by positivity
    rw [show 1 + 2 = 3 from rfl]
    linarith

/-! ### The six orders -/

/-- The trace as a bounded linear map. -/
noncomputable def traceL : Spin →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 4) ℝ ℂ)

/-- **The six orders** as a function of two variables in the photon momenta. -/
theorem twice_orders {m : ℝ} (hm : 0 < m) (V : Fin 4 → Spin) (κ v v' : Fin 4 → Fin 4 → ℝ) :
    Twice (far (m := m)) 4 fun s t p => ordersR V (κ + s • v + t • v') p.1.2 p.1.1 := by
  have h0 (p : Far m) := (far_pos hm p).le
  unfold ordersR
  refine Twice.sum _ fun σ _ => ?_
  have e (s t : ℝ) (p : Far m) : ringProp (fun j => V (order σ j)) p.1.2
      (ringMom (order σ) fun i => castE ((κ + s • v + t • v') i)) p.1.1 =
        traceL (V (order σ 0) * lineR p.1.2 p.1.1 (momR (order σ) κ 0 + s • momR (order σ) v 0 +
          t • momR (order σ) v' 0) * V (order σ 1) * lineR p.1.2 p.1.1 (momR (order σ) κ 1 +
          s • momR (order σ) v 1 + t • momR (order σ) v' 1) * V (order σ 2) *
          lineR p.1.2 p.1.1 (momR (order σ) κ 2 + s • momR (order σ) v 2 +
          t • momR (order σ) v' 2) * V (order σ 3) * lineR p.1.2 p.1.1 (momR (order σ) κ 3 +
          s • momR (order σ) v 3 + t • momR (order σ) v' 3)) := by
    have hm (j : Fin 4) : momR (order σ) (κ + s • v + t • v') j = momR (order σ) κ j +
        s • momR (order σ) v j + t • momR (order σ) v' j := by
      simp only [momR, Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum]
      module
    have hc : (ringMom (order σ) fun i => castE ((κ + s • v + t • v') i)) = fun j =>
        castE (momR (order σ) (κ + s • v + t • v') j) := by
      funext j
      rw [castE_momR]
    rw [hc, ringProp_real]
    simp only [hm]
    rfl
  simp only [e]
  have c (A : Spin) : Twice (far (m := m)) 0 fun _ _ _ => A := .const h0 A
  have l (j : Fin 4) := twice_line hm (momR (order σ) κ j) (momR (order σ) v j)
    (momR (order σ) v' j)
  exact ((((((((c _).mul h0 (l 0)).mul h0 (c _)).mul h0 (l 1)).mul h0 (c _)).mul h0 (l 2)).mul h0
    (c _)).mul h0 (l 3)).map traceL

end QED.FourLoop.InnerLight

end
