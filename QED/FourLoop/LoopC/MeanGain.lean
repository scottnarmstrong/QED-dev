/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.MeanShift
public import Mathlib.Analysis.Complex.Schwarz

/-!
# Group IV(c): the gain from the mean over the loop momentum

The closed loop with small photon momenta is bounded by the power `-5` of the loop momentum. The
mean over the loop momentum and its negative gains a power: the closed loop without the photon
momenta is odd, and the difference is bounded with the Schwarz lemma, in the factor `s` of the
photon momenta.

* `LoopWord`, `LineWord`: the words of the closed loop and of the open line;
* `loopQ x s`: the product of the traces, divided by the lines of the closed loop, for the
  factor `s`;
* `norm_loopQ_le`: the bound for a complex factor; `loopQ_zero_reflect`: the value at `s = 0`;
* `norm_loopQ_mean_le`: **the bound of the mean**, with a power of the photon momenta.
-/

@[expose] public section

open Metric QED.DimReg QED.DimReg.FormalTrace

namespace QED.FourLoop.LoopC

open QED.FourLoop.LoopB.Link (lenAt lenAt_nonneg)

/-! ### Words -/

/-- A word of the closed loop: five propagators and an odd number of indices. -/
structure LoopWord (l : List (Factor Mom)) : Prop where
  mem : ∀ z ∈ l, (∃ q, z = .site (.idx q)) ∨ z = .prop lU ∨ z = .prop (lU + k₁) ∨
    z = .prop (lU + k₃)
  odd : Odd (sites l)
  five : l.length = sites l + 5

/-- A word without the loop momentum. -/
structure LineWord (w : List (Factor Mom)) : Prop where
  site : ∀ v, .site (.vec v) ∈ w → v 2 = 0
  prop : ∀ v, .prop v ∈ w → v 2 = 0

theorem weightF_congr {V : Type*} {m : ℝ} {r r' : V → ℝ} {w : List (Factor V)}
    (h1 : ∀ v, .site (.vec v) ∈ w → r v = r' v) (h2 : ∀ v, .prop v ∈ w → r v = r' v) :
    weightF m r w = weightF m r' w := by
  refine congrArg _ (List.map_congr_left fun z hz => ?_)
  rcases z with (v | q) | v
  · exact h1 v hz
  · rfl
  · exact congrArg _ (h2 v hz)

theorem weightF_le_pow {V : Type*} {m A : ℝ} (hm : 0 ≤ m) {r : V → ℝ} (hr : ∀ v, 0 ≤ r v)
    (hA : 0 ≤ A) : ∀ {l : List (Factor V)} {n : ℕ},
      (∀ z ∈ l, (∃ q, z = .site (.idx q)) ∨ sizeF m r z ≤ A) → l.length = sites l + n →
        (∀ v, .site (.vec v) ∉ l) → weightF m r l ≤ A ^ n
  | [], n, _, h, _ => by
    obtain rfl : n = 0 := by simpa [sites] using h.symm
    simp [weightF]
  | .site (.vec v) :: l, _, _, _, h => absurd (List.mem_cons_self) (h v)
  | .site (.idx q) :: l, n, h, hn, h' => by
    have h1 := weightF_le_pow hm hr hA (l := l) (n := n) (fun z hz => h z (by simp [hz]))
      (by simp only [sites, List.countP_cons, List.length_cons, ite_true] at hn ⊢; omega)
      fun v hv => h' v (by simp [hv])
    simpa [weightF, sizeF] using h1
  | .prop v :: l, n, h, hn, h' => by
    have h0 : sites (.prop v :: l) = sites l := by simp [sites]
    have h2 : sites l ≤ l.length := List.countP_le_length
    rw [h0, List.length_cons] at hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := weightF_le_pow hm hr hA (l := l) (n := k) (fun z hz => h z (by simp [hz]))
      (by omega) fun v hv => h' v (by simp [hv])
    have h3 : sizeF m r (.prop v) ≤ A := (h _ (by simp)).resolve_left (by simp)
    rw [pow_succ']
    exact mul_le_mul h3 h1 (weightF_nonneg hm hr l) hA

theorem LoopWord.signed {l : List (Factor Mom)} (h : LoopWord l) : Signed sgnL (-1) l := by
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · rcases h.mem _ hv with ⟨q, hq⟩ | hq | hq | hq <;> simp at hq
  · have h0 : v 2 ≠ 0 := by
      rcases h.mem _ hv with ⟨q, hq⟩ | hq | hq | hq
      · simp at hq
      all_goals
        obtain rfl := Factor.prop.inj hq
        decide
    simp [sgnL, h0]

theorem LineWord.signed {w : List (Factor Mom)} (h : LineWord w) : Signed sgnL 1 w :=
  ⟨fun v hv => by simp [sgnL, h.site v hv], fun v hv => by simp [sgnL, h.prop v hv]⟩

/-! ### The quotient -/

/-- The lines of the closed loop. -/
def loopLine : Fin 3 → Fin 13 := ![9, 10, 11]

theorem loopLine_mem (i : Fin 3) : loopLine i = 9 ∨ loopLine i = 10 ∨ loopLine i = 11 := by
  fin_cases i <;> simp [loopLine]

/-- The product of the two traces divided by the lines of the closed loop, for the factor `s` of
the photon momenta in the loop. -/
noncomputable def loopQ (d M : ℝ) (p : Fin 3 → ℕ) (l w : List (Factor Mom)) (x : Point) (s : ℂ) :
    ℂ := twoWord (d : ℂ) (dotS x s) M 1 l w / ∏ i, lineS M x s (loopLine i) ^ p i

variable {l w : List (Factor Mom)} {p : Fin 3 → ℕ}

theorem loopQ_zero_reflect (hl : LoopWord l) (hw : LineWord w)
    (hq : ∀ q, countF q l ≤ 1 ∧ (countF q l + countF q w = 0 ∨ countF q l + countF q w = 2))
    (d M : ℝ) (x : Point) : loopQ d M p l w (reflect 2 x) 0 = -loopQ d M p l w x 0 := by
  simp only [loopQ, lineS_zero_reflect]
  rw [twoWord_odd (dotS_zero_reflect x) _ _ _ hl.signed hw.signed hl.odd hq, neg_div]

/-- The three momenta of the loop differ from `l` by at most the photon momenta. -/
theorem sub_lU_le (x : Point) {κ : ℝ} (h0 : 0 ≤ κ) (h1 : lenAt path x k₁ ≤ κ)
    (h3 : lenAt path x k₃ ≤ κ) (i : Fin 3) : lenAt path x (coefC (loopLine i) - lU) ≤ κ := by
  have e : ∀ i : Fin 3, coefC (loopLine i) - lU = (![0, k₁, k₃] : Fin 3 → Mom) i := by decide
  have e0 : lenAt path x 0 = 0 := by simp [lenAt, LoopB.Link.compAt]
  rw [e]
  fin_cases i
  · exact e0.trans_le h0
  · exact h1
  · exact h3

/-- **The bound for a complex factor** of the photon momenta: the power `-5` of the loop
momentum. -/
theorem norm_loopQ_le (hl : LoopWord l) (hw : LineWord w)
    (hq : ∀ q, countF q l ≤ 1 ∧ (countF q l + countF q w = 0 ∨ countF q l + countF q w = 2))
    (hp : ∑ i, p i = 5) (m : ℝ) (hm : 0 ≤ m) {c : ℝ} (hc : 0 < c) : ∃ C, 0 ≤ C ∧
      ∀ (d M : ℝ) (x : Point) (s : ℂ) (κ : ℝ), |d| ≤ 5 → |M| ≤ m → 0 ≤ κ →
        lenAt path x k₁ ≤ κ → lenAt path x k₃ ≤ κ → ‖s‖ * κ ≤ 5 * (1 + lenAt path x lU) →
          (∀ i, c * (1 + lenAt path x lU) ^ 2 ≤ ‖lineS M x s (loopLine i)‖) →
            ‖loopQ d M p l w x s‖ ≤
              C * weightF 1 (lenAt path x) w / (1 + lenAt path x lU) ^ 5 := by
  obtain ⟨C, hC, h⟩ := norm_twoWord_le (V := Mom) l.length w.length 5
  refine ⟨C * (m + 6) ^ 5 / c ^ 5, by positivity, fun d M x s κ hd hM hκ h1 h3 hs hL => ?_⟩
  set Λ := 1 + lenAt path x lU with hΛ
  have hΛ1 : 1 ≤ Λ := by linarith [lenAt_nonneg path x lU]
  set W := weightF 1 (lenAt path x) w with hW
  have hW0 : 0 ≤ W := weightF_nonneg zero_le_one (lenAt_nonneg path x) w
  have hr (v : Mom) : 0 ≤ nrm (compS x s v) := nrm_nonneg _
  have k1 := h (d : ℂ) (M : ℂ) 1 (dotS x s) (fun v => nrm (compS x s v))
    (by rwa [Complex.norm_real]) (fun v w => norm_dot_le _ _) hr l w le_rfl le_rfl hq
  have k2 : weightF ‖(1 : ℂ)‖ (fun v => nrm (compS x s v)) w = W := by
    rw [norm_one]
    exact weightF_congr (fun v hv => nrm_compS_of_eq x s (hw.site v hv))
      fun v hv => nrm_compS_of_eq x s (hw.prop v hv)
  have k3 : weightF ‖(M : ℂ)‖ (fun v => nrm (compS x s v)) l ≤ ((m + 6) * Λ) ^ 5 := by
    refine weightF_le_pow (norm_nonneg _) hr (by positivity) (fun z hz => ?_) hl.five
      fun v hv => by rcases hl.mem _ hv with ⟨q, hq⟩ | hq | hq | hq <;> simp at hq
    have key (i : Fin 3) : sizeF ‖(M : ℂ)‖ (fun v => nrm (compS x s v))
        (.prop (coefC (loopLine i))) ≤ (m + 6) * Λ := by
      have h2 : coefC (loopLine i) 2 = 1 := by revert i; decide
      have h4 := nrm_compS_le x h2 (sub_lU_le x hκ h1 h3 i) hs
      have h5 : ‖(M : ℂ)‖ ≤ m := by rwa [Complex.norm_real]
      simp only [sizeF]
      nlinarith
    have e : coefC (loopLine 0) = lU ∧ coefC (loopLine 1) = lU + k₁ ∧
        coefC (loopLine 2) = lU + k₃ := by decide
    rcases hl.mem z hz with hz | rfl | rfl | rfl
    · exact .inl hz
    · exact .inr (e.1 ▸ key 0)
    · exact .inr (e.2.1 ▸ key 1)
    · exact .inr (e.2.2 ▸ key 2)
  have k4 : (c * Λ ^ 2) ^ 5 ≤ ‖∏ i, lineS M x s (loopLine i) ^ p i‖ := by
    rw [norm_prod, ← hp, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    rw [norm_pow]
    exact pow_le_pow_left₀ (by positivity) (hL i) _
  rw [k2] at k1
  rw [loopQ, norm_div]
  calc _ ≤ C * (((m + 6) * Λ) ^ 5 * W) / (c * Λ ^ 2) ^ 5 := by
        refine div_le_div₀ (by positivity) (k1.trans ?_) (by positivity) k4
        gcongr
    _ = _ := by field_simp

theorem differentiableOn_loopQ (d M : ℝ) (p : Fin 3 → ℕ) (l w : List (Factor Mom)) (x : Point)
    {S : Set ℂ} (h : ∀ s ∈ S, ∀ i, lineS M x s (loopLine i) ≠ 0) :
    DifferentiableOn ℂ (loopQ d M p l w x) S := fun s hs => by
  refine DifferentiableAt.differentiableWithinAt ?_
  refine (differentiableAt_twoWord (fun v w => (differentiable_dotS x v w) s) _ _ _ l w).fun_div
    (DifferentiableAt.fun_finsetProd fun i _ => ((differentiable_lineS M x _) s).fun_pow _)
    (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (h s hs i))

/-- The lines of the closed loop at `s = 1`. -/
theorem lineS_one_ge {M : ℝ} (x : Point) (i : Fin 3) :
    M ^ 2 - 1 / 4 ≤ ‖lineS M x 1 (loopLine i)‖ := by
  rw [lineS_one]
  refine le_trans ?_ ((le_re_loop _ (loopLine_mem i) x).trans (Complex.re_le_norm _))
  have : 0 ≤ ∑ μ, momOf (coefC (loopLine i)) x.1 μ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [sq_nonneg x.2]

/-- **The mean over the reflection of the loop momentum** has a factor from the photon momenta. -/
theorem norm_loopQ_mean_le (hl : LoopWord l) (hw : LineWord w)
    (hq : ∀ q, countF q l ≤ 1 ∧ (countF q l + countF q w = 0 ∨ countF q l + countF q w = 2))
    (hp : ∑ i, p i = 5) {m₀ m : ℝ} (hm₀ : 1 / 2 < m₀) (hm : m₀ ≤ m) : ∃ C, 0 ≤ C ∧
      ∀ (d M : ℝ) (x : Point) (κ : ℝ), |d| ≤ 5 → m₀ ≤ M → M ≤ m → 0 < κ → κ ≤ 5 →
        lenAt path x k₁ ≤ κ → lenAt path x k₃ ≤ κ →
          ‖loopQ d M p l w x 1 + loopQ d M p l w (reflect 2 x) 1‖ ≤
            C * κ * weightF 1 (lenAt path x) w / (1 + lenAt path x lU) ^ 6 := by
  have hc0 : 0 < m₀ ^ 2 - 1 / 4 := by nlinarith
  set c := min (1 / 32) ((m₀ ^ 2 - 1 / 4) / 250 ^ 2) with hc
  have hcp : 0 < c := lt_min (by norm_num) (by positivity)
  have hc1 : c ≤ 1 / 32 := min_le_left _ _
  have hc2 : c ≤ (m₀ ^ 2 - 1 / 4) / 250 ^ 2 := min_le_right _ _
  obtain ⟨C, hC, h⟩ := norm_loopQ_le (p := p) hl hw hq hp m (by linarith) hcp
  -- the difference from the loop without photon momenta
  have key (d M : ℝ) (x : Point) (κ : ℝ) (hd : |d| ≤ 5) (hM : m₀ ≤ M) (hM' : M ≤ m) (hκ : 0 < κ)
      (hκ5 : κ ≤ 5) (h1 : lenAt path x k₁ ≤ κ) (h3 : lenAt path x k₃ ≤ κ) :
      ‖loopQ d M p l w x 1 - loopQ d M p l w x 0‖ ≤
        100 * C * κ * weightF 1 (lenAt path x) w / (1 + lenAt path x lU) ^ 6 := by
    set Λ := 1 + lenAt path x lU with hΛ
    have hΛ1 : 1 ≤ Λ := by linarith [lenAt_nonneg path x lU]
    set W := weightF 1 (lenAt path x) w with hW
    have hW0 : 0 ≤ W := weightF_nonneg zero_le_one (lenAt_nonneg path x) w
    have hMa : |M| ≤ m := by rw [abs_of_nonneg (by linarith)]; exact hM'
    set K := C * W / Λ ^ 5 with hK
    have hK0 : 0 ≤ K := by positivity
    have hsmall (s : ℂ) (hs : ‖s‖ * κ ≤ Λ / 50) (i : Fin 3) :
        c * Λ ^ 2 ≤ ‖lineS M x s (loopLine i)‖ := by
      refine le_trans ?_ (le_norm_lineS (by linarith) x (loopLine_mem i)
        (sub_lU_le x hκ.le h1 h3 i) hs)
      have := mul_le_mul_of_nonneg_right hc1 (sq_nonneg Λ)
      linarith
    have hb (s : ℂ) (hs : ‖s‖ * κ ≤ Λ / 50) : ‖loopQ d M p l w x s‖ ≤ K :=
      h d M x s κ hd hMa hκ.le h1 h3 (by linarith) (hsmall s hs)
    have h0 : ‖loopQ d M p l w x 0‖ ≤ K := hb 0 (by rw [norm_zero, zero_mul]; positivity)
    have e : 100 * C * κ * W / Λ ^ 6 = 2 * K / (Λ / (50 * κ)) := by
      rw [hK]
      field_simp
      ring
    rw [e]
    by_cases hR : 1 < Λ / (50 * κ)
    · have hmem {s : ℂ} (hs : s ∈ ball (0 : ℂ) (Λ / (50 * κ))) : ‖s‖ * κ ≤ Λ / 50 := by
        rw [mem_ball_zero_iff, lt_div_iff₀ (by positivity)] at hs
        linarith
      have h4 := Complex.dist_le_div_mul_dist_of_mapsTo_ball
        (differentiableOn_loopQ d M p l w x (S := ball 0 (Λ / (50 * κ))) fun s hs i h5 => by
          have h6 := hsmall s (hmem hs) i
          rw [h5, norm_zero] at h6
          have : 0 < c * Λ ^ 2 := by positivity
          linarith) (R₂ := 2 * K) (fun s hs => by
          rw [mem_closedBall, dist_eq_norm]
          refine (norm_sub_le _ _).trans ?_
          linarith [hb s (hmem hs)]) (z := 1) (by simpa using hR)
      rwa [dist_eq_norm, dist_eq_norm, sub_zero, norm_one, mul_one] at h4
    · push Not at hR
      have h5 : Λ ≤ 50 * κ := by rwa [div_le_one (by positivity)] at hR
      have h6 : ‖loopQ d M p l w x 1‖ ≤ K := by
        refine h d M x 1 κ hd hMa hκ.le h1 h3 (by rw [norm_one]; linarith) fun i => ?_
        refine le_trans ?_ (lineS_one_ge x i)
        have h7 : Λ ^ 2 ≤ 250 ^ 2 := by
          have : Λ ≤ 250 := by linarith
          gcongr
        calc _ ≤ (m₀ ^ 2 - 1 / 4) / 250 ^ 2 * 250 ^ 2 := by gcongr
          _ = m₀ ^ 2 - 1 / 4 := by field_simp
          _ ≤ _ := by nlinarith
      refine (norm_sub_le _ _).trans ?_
      rw [le_div_iff₀ (by positivity)]
      calc _ ≤ (K + K) * 1 := by gcongr
        _ = _ := by ring
  refine ⟨200 * C, by positivity, fun d M x κ hd hM hM' hκ hκ5 h1 h3 => ?_⟩
  have e1 : (k₁ : Mom) 2 = 0 := by decide
  have e3 : (k₃ : Mom) 2 = 0 := by decide
  have k1 := key d M x κ hd hM hM' hκ hκ5 h1 h3
  have k2 := key d M (reflect 2 x) κ hd hM hM' hκ hκ5 (by rwa [lenAt_reflect x e1])
    (by rwa [lenAt_reflect x e3])
  have e4 : weightF 1 (lenAt path (reflect 2 x)) w = weightF 1 (lenAt path x) w :=
    weightF_congr (fun v hv => lenAt_reflect x (hw.site v hv))
      fun v hv => lenAt_reflect x (hw.prop v hv)
  rw [e4, lenAt_lU_reflect] at k2
  have e5 : loopQ d M p l w x 1 + loopQ d M p l w (reflect 2 x) 1 =
      (loopQ d M p l w x 1 - loopQ d M p l w x 0) +
        (loopQ d M p l w (reflect 2 x) 1 - loopQ d M p l w (reflect 2 x) 0) := by
    rw [loopQ_zero_reflect hl hw hq]
    ring
  rw [e5]
  refine (norm_add_le _ _).trans ((add_le_add k1 k2).trans_eq ?_)
  ring

end QED.FourLoop.LoopC

end
