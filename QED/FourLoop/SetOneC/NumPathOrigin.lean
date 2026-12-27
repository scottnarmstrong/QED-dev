/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.NumPathSystem
public import QED.Quadrature.ResidualStartIntegral
import QED.Polylog.ConstBounds
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Group I(c), decimals: the first panel

The first form of the system on `(0, 1 / 2]`. Its solution is compared with a combination of three
approximate solutions with the coefficients `1`, `2 log 2` and `7 ζ(3)`, so that these numbers are
not approximated here. All hypotheses on the data are finite tests.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology QED.Polylog QED.TwoLoop.UnitVPLink
  QED.Quadrature.ListPoly QED.Quadrature.Residual

namespace QED.FourLoop.DressedLoop.Num.Path

noncomputable section

/-- The functions of the first form, with an index in `Fin n`. -/
def originFun (n : ℕ) (x : ℝ) (i : Fin n) : ℝ :=
  (firstVals (photonVar x) (outer (photonVar x))).getD i 0

theorem hasDerivAt_originFun (h : SystemStatement) {n : ℕ} (hn : n = 18) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt (originFun n)
      (fun i => ∑ j, gmat firstDen firstNum x i j * originFun n x j) x := by
  subst hn
  exact hasDerivAt_firstFun h hx

theorem photonVar_half {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (1 / 2)) : photonVar t ∈ Ioc (0 : ℝ) 1 := by
  refine ⟨photonVar_pos ⟨ht.1, by linarith [ht.2]⟩, ?_⟩
  rw [photonVar, div_le_one (by linarith [ht.2])]
  nlinarith [ht.1, ht.2]

theorem firstVals_le {K C : ℝ} {y : Fin 15 → ℝ} (h : ∀ j, |scaled K y j| ≤ C) :
    ∀ z ∈ firstVals K y, |z| ≤ |C| + (1 + |2 * log 2| + |7 * zeta3|) := by
  have h0 := abs_nonneg C
  have h1 := abs_nonneg (2 * log 2)
  have h2 := abs_nonneg (7 * zeta3)
  have hs (j : Fin 15) : |scaled K y j| ≤ |C| + (1 + |2 * log 2| + |7 * zeta3|) :=
    ((h j).trans (le_abs_self C)).trans (by linarith)
  have a0 := hs 0
  have a1 := hs 1
  have a2 := hs 2
  have a3 := hs 3
  have a4 := hs 4
  have a5 := hs 5
  have a6 := hs 6
  have a7 := hs 7
  have a8 := hs 8
  have a9 := hs 9
  have a10 := hs 10
  have a11 := hs 11
  have a12 := hs 12
  have a13 := hs 13
  have a14 := hs 14
  simp only [scaled, Matrix.cons_val] at a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
  simp only [firstVals, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
    by rw [abs_one]; linarith, by linarith, by linarith⟩

theorem originFun_bounded (h : StartStatement) (n : ℕ) :
    ∃ A, ∀ t ∈ Ioc (0 : ℝ) (1 / 2), ∀ i : Fin n, |originFun n t i| ≤ A := by
  obtain ⟨C, hC⟩ := h.1
  refine ⟨|C| + (1 + |2 * log 2| + |7 * zeta3|), fun t ht i => ?_⟩
  have key := firstVals_le (hC _ (photonVar_half ht))
  rw [originFun]
  generalize firstVals (photonVar t) (outer (photonVar t)) = l at key ⊢
  by_cases hi : (i : ℕ) < l.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact key _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (not_lt.mp hi), abs_zero]
    positivity

theorem tendsto_photonVar : Tendsto photonVar (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have : ContinuousAt photonVar 0 := by
      unfold photonVar
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have h := this.tendsto
    rw [show photonVar 0 = 0 by simp [photonVar]] at h
    exact h.mono_left nhdsWithin_le_nhds
  · exact eventually_of_mem (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))
      fun t ht => (photonVar_half ht).1

/-! ### The values at the origin -/

/-- The constant coefficient of the approximation of index `i`. -/
def origin (a : ℕ) (P : List Code) (i : ℕ) : ℤ :=
  hd (coefs a (P.getD i nil).code (P.getD i nil).len 0)

theorem val_zero (a p : ℕ) (P : List Code) (i : ℕ) :
    val a p (P.getD i nil) 0 = origin a P i / 2 ^ p := by
  have h : val a p (P.getD i nil) 0 = val a 0 (P.getD i nil) 0 / 2 ^ p := by simp [val]
  rw [h, val_eq_lval, lval_zero, origin]

/-- **The test of the values at the origin**: `u0` starts at half of the third constant, and the
three constants at `Λ`. -/
def originTest (a p Λ : ℕ) (P : Fin 3 → List Code) : Bool :=
  decide (∀ σ : Fin 3, 2 * origin a (P σ) 5 = (if σ = 2 then (Λ * 2 ^ p : ℤ) else 0) ∧
    ∀ c : Fin 3, origin a (P σ) (15 + c) = if σ = c then (Λ * 2 ^ p : ℤ) else 0)

/-- The coefficients of the three approximate solutions. -/
def originCoef (Λ : ℕ) : Fin 3 → ℝ := ![1 / Λ, 2 * log 2 / Λ, 7 * zeta3 / Λ]

theorem originCoef_sum (Λ : ℕ) : ∑ σ, |originCoef Λ σ| ≤ 11 / Λ := by
  have h1 := log_two_lt_d9
  have h2 := log_two_gt_d9
  have h3 := zeta3_lt_d18
  have h4 := zeta3_pos
  have hΛ : (0 : ℝ) ≤ Λ := Nat.cast_nonneg _
  rw [Fin.sum_univ_three]
  simp only [originCoef, Matrix.cons_val]
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
    ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hΛ

theorem flat_rows : ∀ i : Fin 18, flat (firstNum.getD i []) = true →
    i = 5 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by
  decide +kernel

theorem tendsto_difference (h : StartStatement) {a p Λ n : ℕ} {r : ℝ} (hn : n = 18) (hΛ : 0 < Λ)
    {P : Fin 3 → List Code} (ho : originTest a p Λ P = true) (i : Fin n)
    (hi : flat (firstNum.getD i []) = true) :
    Tendsto (fun t => originFun n t i - mix a p P (originCoef Λ) r t i) (𝓝[>] 0) (𝓝 0) := by
  subst hn
  have hΛ' : (Λ : ℝ) ≠ 0 := by positivity
  have h2p : (2 : ℝ) ^ p ≠ 0 := by positivity
  have ho := of_decide_eq_true ho
  have hm : Tendsto (fun t => mix a p P (originCoef Λ) r t i) (𝓝[>] 0)
      (𝓝 (mix a p P (originCoef Λ) r 0 i)) :=
    ((hasDerivAt_pi.mp (hasDerivAt_mix (N := 18) a p P (originCoef Λ) r 0) i).continuousAt).tendsto
      |>.mono_left nhdsWithin_le_nhds
  have e0 : mix a p P (originCoef Λ) r 0 i =
      ∑ σ, originCoef Λ σ * (origin a (P σ) i / 2 ^ p) := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [fn, sub_zero, zero_div, val_zero]
  suffices hf : Tendsto (fun t => originFun 18 t i) (𝓝[>] 0)
      (𝓝 (∑ σ, originCoef Λ σ * (origin a (P σ) i / 2 ^ p))) by
    have := hf.sub hm
    rwa [e0, sub_self] at this
  have hc (c : Fin 3) (σ : Fin 3) : (origin a (P σ) (15 + c) : ℝ) =
      if σ = c then (Λ * 2 ^ p : ℝ) else 0 := by
    rw [(ho σ).2 c]; split_ifs <;> push_cast <;> rfl
  rcases flat_rows i hi with rfl | rfl | rfl | rfl
  · have h5 (σ : Fin 3) : (origin a (P σ) 5 : ℝ) =
        (if σ = 2 then (Λ * 2 ^ p : ℝ) else 0) / 2 := by
      have := congrArg (Int.cast (R := ℝ)) (ho σ).1
      rw [eq_div_iff two_ne_zero]
      split_ifs at this ⊢ <;> push_cast at this <;> linarith
    have e : ∑ σ, originCoef Λ σ * ((origin a (P σ) ((5 : Fin 18) : ℕ) : ℝ) / 2 ^ p) =
        7 / 2 * zeta3 := by
      rw [show (((5 : Fin 18) : ℕ)) = 5 from rfl]
      simp only [h5, Fin.sum_univ_three, originCoef, Matrix.cons_val]
      simp
      field_simp
    rw [e]
    exact h.2.comp tendsto_photonVar
  · have e : ∑ σ, originCoef Λ σ * ((origin a (P σ) ((15 : Fin 18) : ℕ) : ℝ) / 2 ^ p) = 1 := by
      have := hc 0
      rw [show 15 + ((0 : Fin 3) : ℕ) = ((15 : Fin 18) : ℕ) from rfl] at this
      simp only [this, Fin.sum_univ_three, originCoef, Matrix.cons_val]
      simp
      field_simp
    rw [e]
    exact tendsto_const_nhds
  · have e : ∑ σ, originCoef Λ σ * ((origin a (P σ) ((16 : Fin 18) : ℕ) : ℝ) / 2 ^ p) =
        2 * log 2 := by
      have := hc 1
      rw [show 15 + ((1 : Fin 3) : ℕ) = ((16 : Fin 18) : ℕ) from rfl] at this
      simp only [this, Fin.sum_univ_three, originCoef, Matrix.cons_val]
      simp
      field_simp
    rw [e]
    exact tendsto_const_nhds
  · have e : ∑ σ, originCoef Λ σ * ((origin a (P σ) ((17 : Fin 18) : ℕ) : ℝ) / 2 ^ p) =
        7 * zeta3 := by
      have := hc 2
      rw [show 15 + ((2 : Fin 3) : ℕ) = ((17 : Fin 18) : ℕ) from rfl] at this
      simp only [this, Fin.sum_univ_three, originCoef, Matrix.cons_val]
      simp
      field_simp
    rw [e]
    exact tendsto_const_nhds

/-! ### The panel -/

/-- **The first panel.** The solution on `(0, 1 / 2]` against the three approximate solutions. -/
theorem first_panel (hS : SystemStatement) (h₀ : StartStatement)
    {b a wd n p g δ x y x₁ y₁ T s Λ m₁ : ℕ} {H₁ : ℤ} {D : Code} {P : Fin 3 → List Code}
    {R : List Row} {w : List ℕ} (hw : w.length = 18)
    (t0 : (Nat.ble 1 2 && Nat.ble 1 m₁ && Nat.ble 1 y && Nat.ble 1 y₁ && Nat.ble 1 x₁ &&
      Nat.ble 1 δ && Nat.ble 1 s && Nat.ble 1 g && decide ((0 : ℤ) < 1) && decide (0 < H₁) &&
      decide (0 < hd (tl firstDen)) && decide (2 * H₁ * s * (2 : ℕ) = 1 * m₁) && noInh R) = true)
    (hΛ : 0 < Λ) (hP : ∀ σ, (P σ).length = 18)
    (t1 : ∀ σ, rows b a wd 5 n D (P σ) (P σ) R = true)
    (t2 : matchAll b g 0 1 2 D R firstDen firstNum = true)
    (t3 : rateAll 0 H₁ m₁ δ x y w ((tl firstDen).map (Int.mul (hd (tl firstDen))))
      (rests (tl firstDen) firstNum) s = true)
    (t4 : errAll 1 T R w = true) (t5 : signs x₁ y₁ (tl firstDen) firstNum w = true)
    (t6 : originTest a p Λ P = true) :
    ∀ t ∈ Ioc (0 : ℝ) (1 / 2), ∀ i,
      |originFun w.length t i - mix a p P (originCoef Λ) (1 / 2) t i| ≤
      (w.getD i 0 : ℝ) * (exp (x / y * t) * startErr 4 n p g T 11 (1 / 2) 2
        (m₁ * δ / (m₁ ^ 10 * hd (tl firstDen))) (11 / Λ) * t ^ 5 / 5) := by
  have e1 : ((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
  have key := panel_start (H := 1) (m := 2) (k := 4) (E := tl firstDen) (G := firstNum)
    (Y := originFun w.length) (κ := originCoef Λ) (K := 11 / Λ) (P := P) (D := D) (R := R)
    (w := w) (fun t ht => ?_) t0 (fun σ => (hP σ).trans hw.symm) t1 t2 t3 t4 t5 (originCoef_sum Λ)
    ?_ (fun i hi => tendsto_difference h₀ hw hΛ t6 i hi)
  · rw [e1] at key
    intro t ht i
    have h := key t ht i
    rw [rpow_natCast] at h
    exact_mod_cast h
  · rw [e1] at ht
    exact (hasDerivAt_originFun hS hw ⟨ht.1, by linarith [ht.2]⟩).hasDerivWithinAt
  · rw [e1]
    exact originFun_bounded h₀ _

/-- The error of the first panel in the form `B * t ^ 4`. -/
def originErr (n p g T x y m₁ δ Λ : ℕ) : ℝ :=
  exp (x / y * (1 / 2)) * startErr 4 n p g T 11 (1 / 2) 2
    (m₁ * δ / (m₁ ^ 10 * hd (tl firstDen))) (11 / Λ) / 10

theorem originErr_le (n p g T x y m₁ δ Λ : ℕ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (1 / 2)) {u : ℕ} :
    (u : ℝ) * (exp (x / y * t) * startErr 4 n p g T 11 (1 / 2) 2
      (m₁ * δ / (m₁ ^ 10 * hd (tl firstDen))) (11 / Λ) * t ^ 5 / 5) ≤
      u * (originErr n p g T x y m₁ δ Λ * t ^ 4) := by
  have h0 : (0 : ℝ) ≤ hd (tl firstDen) := by
    exact_mod_cast (by decide +kernel : (0 : ℤ) ≤ hd (tl firstDen))
  have h1 : 0 ≤ startErr 4 n p g T 11 (1 / 2) 2
      (m₁ * δ / (m₁ ^ 10 * hd (tl firstDen))) (11 / Λ) := by
    rw [startErr]; positivity
  have h2 : exp (x / y * t) ≤ exp (x / y * (1 / 2)) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  have h3 : t ^ 5 ≤ t ^ 4 * (1 / 2) := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_left ht.2 (pow_nonneg ht.1.le 4)
  have h4 : 0 ≤ t ^ 5 := pow_nonneg ht.1.le 5
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg u)
  rw [originErr]
  calc _ ≤ exp (x / y * (1 / 2)) * startErr 4 n p g T 11 (1 / 2) 2
        (m₁ * δ / (m₁ ^ 10 * hd (tl firstDen))) (11 / Λ) * (t ^ 4 * (1 / 2)) / 5 := by gcongr
    _ = _ := by ring

/-- **The integral over the first panel** of one of the two integrands. The zeros at the end of the
denominator only fix the common length of the lists. -/
theorem first_integral (hS : SystemStatement) {b a wd n p g δ x y s Λ m₁ : ℕ} {H₁ : ℤ} {D : Code}
    {P : Fin 3 → List Code} {J : Fin 3 → Code} {ρ : Row} {w : List ℕ} {B : ℝ} (i : ℕ)
    (F : ℝ → (Fin 15 → ℝ) → ℝ) (hF : ∀ {x k d : ℝ}, At startDen x k d → ∀ y : Fin 15 → ℝ,
      F k y * (1 - x) = dot (startNum.getD i []) (firstVals k y) x / ev startDen x)
    (hw : w.length = 18)
    (t0 : (Nat.ble 1 2 && Nat.ble 1 m₁ && Nat.ble 1 y && Nat.ble 1 δ && Nat.ble 1 s &&
      Nat.ble 1 g && decide ((0 : ℤ) < 1) && decide (0 < H₁) &&
      decide (2 * H₁ * s * (2 : ℕ) = 1 * m₁) && Nat.beq ρ.f.len 0) = true)
    (hP : ∀ σ, (P σ).length = 18)
    (t1 : ∀ σ, row b a wd 4 n D (P σ) (J σ) ρ = true)
    (t2 : matchAll b g 0 1 2 D [ρ] (startDen ++ List.replicate 7 0)
      [startNum.getD i []] = true)
    (t3 : rateAll 0 H₁ m₁ δ x y w (startDen.drop 4 ++ List.replicate 7 0)
      [startNum.getD i []] s = true)
    (he : ∀ t ∈ Ioc (0 : ℝ) (1 / 2), ∀ i, |originFun w.length t i -
      mix a p P (originCoef Λ) (1 / 2) t i| ≤ (w.getD i 0 : ℝ) * (B * t ^ 4)) :
    IntegrableOn (fun t => (1 - t) * F (photonVar t) (outer (photonVar t))) (Ioc 0 (1 / 2)) ∧
      |(∫ t in (0 : ℝ)..1 / 2, (1 - t) * F (photonVar t) (outer (photonVar t))) -
        ∑ σ, originCoef Λ σ * (val a p (J σ) 1 - val a p (J σ) 0)| ≤
      primErr 4 n p g ρ.e 17 (w.getD 0 0) (1 / 2) 2 (m₁ * δ / m₁ ^ 13) (11 / Λ) (x / y) B / 2 := by
  have e1 : ((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
  have hw0 : 0 < w.length := by omega
  have hY : ContinuousOn (originFun w.length) (Ioc (0 : ℝ) (((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ))) := by
    rw [e1]
    exact fun t ht => (hasDerivAt_originFun hS hw ⟨ht.1, by linarith [ht.2]⟩).continuousAt
      |>.continuousWithinAt
  have key := start_integral (H := 1) (m := 2) (k := 4) (E := startDen.drop 4 ++ List.replicate 7 0)
    (l := startNum.getD i []) (κ := originCoef Λ) (K := 11 / Λ) (B := B) (P := P) (J := J)
    hw0 hY t0 (fun σ => (hP σ).trans hw.symm) t1 t2 t3 (originCoef_sum Λ) (by rw [e1]; exact he)
  have e2 : EqOn (fun t => ∑ j : Fin w.length,
      gmat (List.replicate 4 0 ++ (startDen.drop 4 ++ List.replicate 7 0))
        [startNum.getD i []] t ⟨0, hw0⟩ j * originFun w.length t j)
      (fun t => (1 - t) * F (photonVar t) (outer (photonVar t))) (Ioc 0 (1 / 2)) := by
    intro t ht
    have h := hF (at_point startDen (⟨ht.1, by linarith [ht.2]⟩ : t ∈ Ioo (0 : ℝ) 1))
      (outer (photonVar t))
    rw [row_eq_sum (n := w.length) (Y := firstVals (photonVar t) (outer (photonVar t)))
      _ _ hw.symm] at h
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (h.symm.trans (mul_comm _ _))
    exact congrArg (· * originFun w.length t j)
      (gmat_append startDen 7 [startNum.getD i []] t ⟨0, hw0⟩ j)
  rw [e1] at key
  refine ⟨key.1.congr_fun e2 measurableSet_Ioc, ?_⟩
  rw [intervalIntegral.integral_of_le (by norm_num), ← setIntegral_congr_fun measurableSet_Ioc e2]
  refine key.2.trans (le_of_eq ?_)
  have e3 : (startDen.drop 4 ++ List.replicate 7 (0 : ℤ)).length = 13 := by decide
  rw [e3]
  push_cast
  ring

end

end QED.FourLoop.DressedLoop.Num.Path

end
