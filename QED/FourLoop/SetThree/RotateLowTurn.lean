/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module
public import QED.FourLoop.SetThree.RotateLowGraph

/-!
# The rotation of the open-line graphs with one or two photons: the main theorem

`Fit.turns`: for a graph with the property `LineGraph.Fit` and photon functions in the class
`PhotonFun.Decays`, the integrand can be rotated onto the contour `lowPt`, with the limit `ε → 0`
and the first derivative in the external momenta, near the pair of external momenta at rest.
-/

@[expose] public section

open Complex Matrix MeasureTheory Filter Topology Set
open QED.WickModel QED.OrderNine QED.Dirac
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id Duo)
open QED.ChainProof.RepsIntBB QED.ChainProof.SetECtProj QED.ChainProof.SetALinkV
open QED.TwoLoop.PauliZero (restMomentum)
open QED.FourLoop.Link QED.FourLoop.SetThree

namespace QED.FourLoop.Rows.LineGraph

variable {x : LineGraph}

/-- The class of a loop momentum. -/
def loopCls : Fin 3 → Fin 4 := ![0, 1, 3]

theorem lowRow_loop : ∀ s, Pi.single s 1 = lowRow (loopCls s) := by decide

theorem lc_loop (s : Fin 3) (w : CLoops) : lc (Pi.single s 1) 0 w = w s := by
  funext μ
  simp [lc, cv, Pi.single_apply, ite_smul]

section Flow

variable {c : Fin 3 → ℝ} {y₀ : Ext} {ρ G : ℝ} {P : Params} {D : Ct}

theorem safe_loop {M : ℝ} {s : Fin 3} (h : |c s| < M) :
    Safe (nearRoute c y₀ ρ) (Pi.single s 1) (fun _ => 0) M := by
  refine ⟨_, fun ω => low_rest h (le_of_eq ?_)⟩
  simp [height, nearRoute, Pi.single_apply]

theorem flow_photons (hc : x.c ≤ 3) {A : Fin x.c → PhotonFun} (hA : ∀ k, (A k).Decays (G ^ 2))
    (hs : ∀ k : Fin x.c, |c (Fin.castLE hc k)| < G) (d : Fin x.c → Duo) :
    Flow c y₀ ρ lowRow (∑ k : Fin x.c, Pi.single (loopCls (Fin.castLE hc k)) 4)
      fun ε _ w => ∏ k, (A k).tensor ε (head hc w k) (d k).1 (d k).2 := by
  refine Flow.of_tilt (G := fun ε w => ∏ k, (A k).tensor ε (head hc w k) (d k).1 (d k).2)
    (Tilt.prod Finset.univ fun k _ => ?_)
  have hr : Ray (nearRoute c y₀ ρ) lowRow (loopCls (Fin.castLE hc k))
      (Pi.single (Fin.castLE hc k) 1) fun _ => 0 := ray_zero (.inl (lowRow_loop _))
  have h1 := Tilt.photonFun hr hr (safe_loop (hs k)) (hA k) (d k).1 (d k).2
  simp only [lc_loop, ← Pi.single_add] at h1
  exact h1

theorem flow_spare {s : Fin 3} (h0 : c s = 0) :
    Flow c y₀ ρ lowRow (Pi.single (loopCls s) 8) fun ε _ w => spare ε (w s) := by
  have hr : Ray (nearRoute c y₀ ρ) lowRow (loopCls s) (Pi.single s 1) fun _ => 0 :=
    ray_zero (.inl (lowRow_loop _))
  have h1 := Tilt.inv hr (safe_loop (M := 2) (by rw [h0, abs_zero]; norm_num))
  have h2 := (h1.mul h1).mul (h1.mul h1)
  simp only [lc_loop, ← Pi.single_add] at h2
  refine Flow.of_tilt (G := fun ε w => spare ε (w s)) ?_
  convert h2 using 3
  simp only [spare]
  ring_nf
  rfl

theorem flow_ker (h : x.Fit) (hc : x.c ≤ 3) (hs : Clear x P c y₀ ρ) {A : Fin x.c → PhotonFun}
    (hA : ∀ k, (A k).Decays (G ^ 2)) (hG : ∀ k : Fin x.c, |c (Fin.castLE hc k)| < G)
    (μ s t : Fin 4) : Flow c y₀ ρ lowRow
      (∑ k : Fin x.c, Pi.single (loopCls (Fin.castLE hc k)) 4 + ∑ j, x.weight j)
      fun ε y w => x.ker P D A ε (head hc w) (y 0) (y 1) μ s t := by
  simp only [ker, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have key := (Flow.const (c := c) (y₀ := y₀) (ρ := ρ) (a := lowRow) (Mixed.norm x.c)).mul
    (Flow.sum Finset.univ fun d _ => (flow_photons (y₀ := y₀) (ρ := ρ) hc hA hG d).mul
      (flow_word (D := D) h hc hs μ d s t))
  rwa [zero_add] at key

end Flow

/-! ### The path -/

/-- The shifts of three loops: zero at the spare loops. -/
def up (c : Fin x.c → ℝ) (s : Fin 3) : ℝ := if h : s.val < x.c then c ⟨s, h⟩ else 0

theorem sum_up {n : ℕ} (hn : n ≤ 3) (f : Fin n → ℝ) :
    ∑ s : Fin 3, (if h : s.val < n then f ⟨s, h⟩ else 0) = ∑ k, f k := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp [Fin.sum_univ_succ]

theorem exists_radius {n : ℕ} {m : ℝ} (hm : 0 < m) {β : Fin n → ℝ} {lam : ℝ}
    (hβ : LowShift lam β) :
    ∃ ρ > 0, (∀ k, 2 * ρ ≤ m * β k) ∧ 2 * ρ ≤ 2 * m - m * ∑ k, β k := by
  have h1 (b : ℝ) (hb : 0 < b) : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 2 * ρ ≤ b := by
    filter_upwards [Ioc_mem_nhdsGT (half_pos hb)] with ρ hρ
    linarith [hρ.2]
  have h2 : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ k, 2 * ρ ≤ m * β k :=
    eventually_all.2 fun k => h1 _ (mul_pos hm (hβ.1 k).1)
  have h3 := h1 (2 * m - m * ∑ k, β k) (by nlinarith [hβ.2])
  obtain ⟨ρ, ⟨h4, h5⟩, h6⟩ := ((h2.and h3).and self_mem_nhdsWithin).exists
  exact ⟨ρ, h6, h4, h5⟩

/-- **Every electron line is on the safe side of the path.** -/
theorem clear_up (h : ∀ j : Fin x.m, ∃ k, x.under j k = true) (hc : x.c ≤ 3) {P : Params}
    {β : Fin x.c → ℝ} {lam ρ : ℝ} (hm : 0 < P.m) (hβ : LowShift lam β) (hρ : 0 < ρ)
    (h1 : ∀ k, 2 * ρ ≤ P.m * β k) (h2 : 2 * ρ ≤ 2 * P.m - P.m * ∑ k, β k) :
    Clear x P (up (-(P.m • β))) (rest P.m) ρ := by
  intro j s
  refine ⟨_, fun ω => low_rest (b := P.m - ρ) (by linarith) ?_⟩
  have h3 : |ω.1.2 s 0 - P.m| ≤ ρ := by
    have h9 := (norm_le_pi_norm (ω.1.2 s - rest P.m s) 0).trans
      ((norm_le_pi_norm (ω.1.2 - rest P.m) s).trans (mem_closedBall_iff_norm.1 ω.2.2))
    simpa only [Pi.sub_apply, rest_zero, Real.norm_eq_abs] using h9
  set S : ℝ := ∑ k, if x.under j k then P.m * β k else 0 with hS
  have h0 (k : Fin x.c) : 0 ≤ (if x.under j k then P.m * β k else 0) ∧
      (if x.under j k then P.m * β k else 0) ≤ P.m * β k := by
    have := mul_pos hm (hβ.1 k).1
    split_ifs <;> constructor <;> linarith
  have e1 : ∑ s, (x.row j s : ℝ) * up (-(P.m • β)) s = -S := by
    rw [hS, ← sum_up hc, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold row up
    split_ifs <;> simp
  have e : height ((nearRoute (up (-(P.m • β))) (rest P.m) ρ).c ω) 0 (x.row j) (ω.1.2 s) =
      ω.1.2 s 0 - S := by
    rw [sub_eq_add_neg, ← e1]
    simp [height, nearRoute]
  obtain ⟨k, hk⟩ := h j
  have h4 : P.m * β k ≤ S := by
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun k _ => (h0 k).1) (Finset.mem_univ k))
    simp [hk]
  have h5 : S ≤ P.m * ∑ k, β k := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => (h0 k).2
  have h6 := abs_le.1 h3
  have h7 := h1 k
  exact (congrArg abs e).trans_le (abs_le.2 ⟨by linarith, by linarith⟩)

theorem abs_up_lt (hc : x.c ≤ 3) {m G : ℝ} {β : Fin x.c → ℝ} (hm : 0 < m)
    (hβ : LowShift (G / m) β) (k : Fin x.c) : |up (-(m • β)) (Fin.castLE hc k)| < G := by
  have h1 := mul_pos hm (hβ.1 k).1
  have h2 := (lt_div_iff₀ hm).1 (hβ.1 k).2
  have e : up (-(m • β)) (Fin.castLE hc k) = -(m * β k) := by simp [up]
  rw [e, abs_neg, abs_of_pos h1]
  linarith

/-- One of the exponents is positive at a line under all photons. -/
theorem weight_ge {j : Fin x.m} (h : (x.step j.succ).port ≠ none) :
    Pi.single (x.cls j) 1 ≤ ∑ j, x.weight j := by
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := x.weight) (fun _ _ => zero_le)
    (Finset.mem_univ j))
  rw [weight, ite_eq_right h]

/-- **The rotation for every graph with one or two photons.** The contour is the one of `lowPt`. -/
theorem Fit.turns (h : x.Fit) {P : Params} {G : ℝ} {A : Fin x.c → PhotonFun} {β : Fin x.c → ℝ}
    (hm : 0 < P.m) (hA : ∀ k, (A k).Decays (G ^ 2)) (hβ : LowShift (G / P.m) β) :
    ∃ ρ > 0, ∀ (D : Ct) (μ s t : Fin 4), Turns (-(P.m • β)) (rest P.m) ρ
      fun ε y w => x.ker P D A ε w (y 0) (y 1) μ s t := by
  obtain ⟨ρ, hρ, h1, h2⟩ := exists_radius hm hβ
  refine ⟨ρ, hρ, fun D μ s t => ?_⟩
  have hc : x.c ≤ 3 := by rcases h.photons with h | h <;> omega
  have key := flow_ker (D := D) h hc (clear_up h.covered hc hm hβ hρ h1 h2) hA
    (abs_up_lt hc hm hβ) μ s t
  obtain ⟨j, hj, hj'⟩ := h.deep
  have hw := weight_ge hj'
  have hp := h.photons
  obtain ⟨m, c, step⟩ := x
  rcases hp with hp | hp
  · obtain rfl : c = 1 := hp
    have e1 : up (x := ⟨m, 1, step⟩) (-(P.m • β)) =
        (Fin.snoc (Fin.snoc (-(P.m • β)) 0 : Fin 2 → ℝ) 0 : Fin 3 → ℝ) := by
      funext s
      fin_cases s <;> rfl
    have f1 := (key.mul (flow_spare (s := 1) rfl)).mul (flow_spare (s := 2) rfl)
    rw [e1] at f1
    have hcl : cls ⟨m, 1, step⟩ j = 0 := by
      unfold cls row
      simp
    rw [hcl] at hw
    refine Turns.drop (Turns.drop (Flow.turns (f1.mono fun i => ?_) fair_one hρ))
    have := hw i
    fin_cases i <;> simp [loopCls, Fin.castLE] at this ⊢
    omega
  · obtain rfl : c = 2 := hp
    have e1 : up (x := ⟨m, 2, step⟩) (-(P.m • β)) =
        (Fin.snoc (-(P.m • β)) 0 : Fin 3 → ℝ) := by
      funext s
      fin_cases s <;> rfl
    have f1 := key.mul (flow_spare (s := 2) rfl)
    rw [e1] at f1
    have hcl : cls ⟨m, 2, step⟩ j = 2 := by
      have r0 : row ⟨m, 2, step⟩ j 0 = 1 := ite_eq_left (hj (0 : Fin 2))
      have r1 : row ⟨m, 2, step⟩ j 1 = 1 := ite_eq_left (hj (1 : Fin 2))
      rw [cls, r0, r1]
      rfl
    rw [hcl] at hw
    refine Turns.drop (Flow.turns (f1.mono fun i => ?_) fair_two hρ)
    have := hw i
    fin_cases i <;> simp [loopCls, Fin.sum_univ_two, Fin.castLE] at this ⊢
    exact this

end QED.FourLoop.Rows.LineGraph

end
