/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.ConstantFunctions
public import QED.FourLoop.LoopA.InfinityLimit
public import QED.FourLoop.LoopA.MassBound
public import QED.FourLoop.LoopA.MassDerivative
public import QED.FourLoop.LoopA.RowSystem
public import QED.FourLoop.LoopA.Tadpole
public import QED.FourLoop.LoopA.ZeroLimit
public import QED.FourLoop.Passage.RowEndLeg
public import QED.FourLoop.Passage.RowFurther
import all QED.FourLoop.LoopA.ConstantFunctions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The sizes of the functions of the squared mass at both ends

The row for the squared mass `T` uses at `0` and at infinity bounds of the 58 functions and of
further rows: single functions and differences of functions with their derivatives, and at infinity
also the light-by-light coefficient with seven derivatives.

* `zero_sol`, `inf_sol`: the sizes of the 58 functions, by the tests `zeroSolTest`, `infSolTest`;
* `zero_further`, `inf_further`: the sizes of the further rows, by the tests `zeroRowTest`,
  `infRowTest`, if each second row is the derivative of the row before it.

The variable of the leg is `z` with `T = z` at `0` and `T = 32 / z` at infinity.
-/

@[expose] public section

namespace QED.FourLoop.LoopA

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg Finset Set Filter Topology

noncomputable section

/-! ### Bounds with a power of the squared mass -/

theorem Decays.congr {l : Filter ℝ} {f g : ℝ → ℝ} {θ : ℝ} (h : Decays l f θ) (hfg : g =ᶠ[l] f) :
    Decays l g θ := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, by filter_upwards [hC, hfg] with T h1 h2; rwa [h2]⟩

theorem Decays.pow_mul {l : Filter ℝ} (hl : ∀ᶠ T in l, 0 < T) {f : ℝ → ℝ} {θ : ℝ}
    (h : Decays l f θ) (n : ℕ) : Decays l (fun T => T ^ n * f T) (θ - n) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, ?_⟩
  filter_upwards [hC, hl] with T h1 h2
  rw [abs_mul, abs_of_pos (pow_pos h2 n), show -(θ - n) = -θ + (n : ℝ) by ring,
    Real.rpow_add h2, Real.rpow_natCast]
  calc T ^ n * |f T| ≤ T ^ n * (C * T ^ (-θ)) := by gcongr
    _ = _ := by ring

theorem pos_zero : ∀ᶠ T in 𝓝[>] (0 : ℝ), 0 < T := self_mem_nhdsWithin

/-- The size of a function at `0`. -/
theorem holds_zero {σ : Size} {r : ℚ} (h : σ.isBd r = true) {g : ℝ → ℝ} {θ : ℝ}
    (hg : Decays (𝓝[>] 0) g θ) (hr : θ = -r) (c : ℝ) :
    σ.Holds (fun z => g (((0 : ℕ) + (1 : ℕ) * z) / (1 : ℕ))) c := by
  obtain ⟨p, q, rfl, hq, h1⟩ := Size.isBd_iff h
  obtain ⟨C, hC⟩ := hg
  refine Size.holds_fin hq Nat.one_pos Nat.one_pos ⟨C, ?_⟩ c
  rw [hr, neg_neg] at hC
  simpa only [Nat.cast_zero, zero_div, sub_zero, h1] using hC

/-- The size of a function at infinity. -/
theorem holds_inf {σ : Size} {r : ℚ} (h : σ.isBd r = true) {g : ℝ → ℝ} {θ : ℝ}
    (hg : Decays atTop g θ) (hr : θ = r) (c : ℝ) :
    σ.Holds (fun z => g ((32 : ℕ) / ((1 : ℕ) * z))) c := by
  obtain ⟨p, q, rfl, hq, h1⟩ := Size.isBd_iff h
  obtain ⟨C, hC⟩ := hg
  refine Size.holds_far hq Nat.one_pos (by decide) ⟨C, ?_⟩ c
  rwa [h1, ← hr]

/-! ### The 58 functions -/

/-- The test of the sizes of the functions at `0`. -/
def zeroSolTest (σ : ℕ → Size) : Bool :=
  allBelow (fun i => (σ i).isBd (solPow i - zeroExp.getD i 0)) 56 && (σ 57).isBd 0

/-- The test of the sizes of the functions at infinity. -/
def infSolTest (σ : ℕ → Size) : Bool :=
  allBelow (fun i => (σ i).isBd (infExp.getD i 0 - solPow i)) 56

theorem fn_eq (i : Fin 57) : (fun T => fn T i) = fun T => T ^ pow i * labVal T (label i) := rfl

/-- **The sizes of the 58 functions at `0`.** -/
theorem zero_sol {σ : ℕ → Size} (h : zeroSolTest σ = true) (h56 : σ 56 = .lim 0) (j : Fin 58) :
    (σ j).Holds (fun z => sol (((0 : ℕ) + (1 : ℕ) * z) / (1 : ℕ)) j)
      (if (j : ℕ) = 56 then 1 / 16 else 0) := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h
  refine Fin.lastCases ?_ (fun i => ?_) j
  · refine holds_zero (g := fun T => sol T (Fin.last 57)) (θ := 0) h2 ⟨bH, ?_⟩ (by simp) _
    filter_upwards [Ioo_mem_nhdsGT one_pos] with T hT
    have h3 := abs_massInt_le hT.1
    rw [ite_eq_left hT.2.le] at h3
    rwa [sol_last, neg_zero, Real.rpow_zero]
  · by_cases hi : (i : ℕ) < 56
    · rw [ite_eq_right (by simpa using hi.ne)]
      refine holds_zero (g := fun T => sol T i.castSucc) (allBelow_sound h1 i hi)
        (((decays_zero i).pow_mul pos_zero (pow i)).congr
          (.of_forall fun T => sol_castSucc T i)) ?_ _
      rw [solPow_eq]
      push_cast
      ring
    · obtain rfl : i = 56 := Fin.ext (by have := i.2; change (i : ℕ) = 56; omega)
      change (σ 56).Holds _ (1 / 16)
      rw [h56]
      have h3 : Tendsto (fun T => sol T (Fin.castSucc 56) * (T - (0 : ℕ) / (1 : ℕ)) ^ (-(0 : ℤ)))
          (𝓝[>] ((0 : ℕ) / (1 : ℕ) : ℝ)) (𝓝 (1 / 16)) := by
        refine tendsto_const_nhds.congr' ?_
        simp only [Nat.cast_zero, zero_div]
        filter_upwards [pos_zero] with T hT
        rw [sol_castSucc, fn_tadpole hT, neg_zero, zpow_zero, mul_one]
      simpa using Size.holds_fin_lim Nat.one_pos Nat.one_pos h3

/-- **The sizes of the 58 functions at infinity.** The last one is `T` times a function with the
limit `c`. -/
theorem inf_sol {σ : ℕ → Size} (h : infSolTest σ = true) (h56 : σ 56 = .lim 0)
    (h57 : σ 57 = .lim (-1)) {c : ℝ} (hc : Tendsto massInt atTop (𝓝 c)) (j : Fin 58) :
    (σ j).Holds (fun z => sol ((32 : ℕ) / ((1 : ℕ) * z)) j)
      (if (j : ℕ) = 56 then 1 / 16 else if (j : ℕ) = 57 then 32 * c else 0) := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · change (σ 57).Holds _ (32 * c)
    rw [h57]
    have h3 : Tendsto (fun T => sol T (Fin.last 57) * T ^ (-1 : ℤ)) atTop (𝓝 c) := by
      refine hc.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with T hT
      rw [sol_last, zpow_neg_one]
      field_simp
    have h4 := Size.holds_far_lim (R := 1) (Q := 32) Nat.one_pos (by decide) h3
    have h5 : c * ((1 : ℕ) / (32 : ℕ) : ℝ) ^ (-1 : ℤ) = 32 * c := by
      rw [zpow_neg_one]; push_cast; ring
    rwa [h5] at h4
  · by_cases hi : (i : ℕ) < 56
    · rw [ite_eq_right (by simpa using hi.ne), ite_eq_right (by simpa using i.2.ne)]
      refine holds_inf (g := fun T => sol T i.castSucc) (allBelow_sound h i hi)
        (((decays_inf i).pow_mul (eventually_gt_atTop 0) (pow i)).congr
          (.of_forall fun T => sol_castSucc T i)) ?_ _
      rw [solPow_eq]
      push_cast
      ring
    · obtain rfl : i = 56 := Fin.ext (by have := i.2; change (i : ℕ) = 56; omega)
      change (σ 56).Holds _ (1 / 16)
      rw [h56]
      have h3 : Tendsto (fun T => sol T (Fin.castSucc 56) * T ^ (0 : ℤ)) atTop (𝓝 (1 / 16)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with T hT
        rw [sol_castSucc, fn_tadpole hT, zpow_zero, mul_one]
      simpa using Size.holds_far_lim (R := 1) (Q := 32) Nat.one_pos (by decide) h3

/-! ### The further rows -/

/-- The row of a single function without its power of `T`. -/
def labRow (i : ℕ) : Further := (List.replicate (solPow i) 0 ++ [1], [(i, [1])])

theorem evp_replicate (T : ℝ) : ∀ n : ℕ, evp (List.replicate n 0 ++ [1]) T = T ^ n
  | 0 => by simp [evp_cons]
  | n + 1 => by
    rw [List.replicate_succ, List.cons_append, evp_cons, evp_replicate T n]
    simp [pow_succ']

/-- The row of a difference of two functions. -/
def diffRow (e : ℕ × ℕ) : Further := ([1], [(e.1, [1]), (e.2, [-1])])

theorem fn_labRow (i : Fin 57) {T : ℝ} (hT : 0 < T) :
    (labRow i).fn sol T = labVal T (label i) := by
  refine (Further.fn_one (G := sol) _ _ i.castSucc T).trans ?_
  rw [sol_castSucc, solPow_eq, evp_replicate, fn]
  simp only [evp_cons, evp_nil, Int.cast_one, mul_zero, add_zero, one_mul]
  exact mul_div_cancel_left₀ _ (pow_pos hT _).ne'

theorem fn_diffRow {a b : Fin 57} (h : b ≠ a) (T : ℝ) :
    (diffRow (a, b)).fn sol T = fn T a - fn T b := by
  refine (Further.fn_two (G := sol) _ _ _ (a := a.castSucc) (b := b.castSucc)
    (fun h' => h (Fin.castSucc_injective _ h')) T).trans ?_
  simp only [sol_castSucc, evp_cons, evp_nil, Int.cast_one, Int.cast_neg]
  ring

/-- The function numbers of the first 24 further rows at `0`: each function and its derivative. -/
def zeroLabs : List (Fin 57) := [28, 6, 38, 22, 17, 0, 14, 1, 9, 11, 20, 33]

/-- The function numbers of the last 8 further rows at `0`: differences and their derivatives. -/
def zeroPairs : List (Fin 57 × Fin 57) := [(23, 45), (8, 7), (13, 7), (10, 21)]

/-- The function numbers of the last 4 further rows at infinity. -/
def infPairs : List (Fin 57 × Fin 57) := [(0, 7), (1, 21)]

/-- The test of the further rows at `0` and of their sizes. -/
def zeroRowTest (Xs : List Further) (τ : ℕ → Size) : Bool :=
  allBelow (fun k => decide (Xs.getD (2 * k) ([], []) = labRow (zeroLabs.getD k 0)) &&
    ((τ (2 * k)).isBd (-zeroExp.getD (zeroLabs.getD k 0) 0) &&
      (τ (2 * k + 1)).isBd (-zeroExp.getD (zeroLabs.getD k 0) 0 - 1))) 12 &&
  allBelow (fun k => decide (Xs.getD (2 * (k + 12)) ([], []) =
    diffRow ((zeroPairs.getD k (0, 0)).1, (zeroPairs.getD k (0, 0)).2)) &&
      ((τ (2 * (k + 12))).isBd (1 / 4) && (τ (2 * (k + 12) + 1)).isBd (-(3 / 4)))) 4

/-- The denominator `36 T ^ 2 (T - 2) (T - 4)` of the light-by-light coefficient. -/
def tgtLead : List ℤ := [0, 0, 288, -216, 36]

/-- The test of the further rows at infinity and of their sizes. -/
def infRowTest (Xs : List Further) (τ : ℕ → Size) : Bool :=
  (eqL (Xs.getD 0 ([], [])).1 tgtLead && (zeroL ((Xs.getD 0 ([], [])).get 57) &&
    allBelow (fun j => eqL ((Xs.getD 0 ([], [])).get j) (tgtNums.getD j [])) 57)) &&
  (allBelow (fun k => (τ k).isBd (1 / 8 + k)) 8 &&
  allBelow (fun k => decide (Xs.getD (2 * (k + 4)) ([], []) =
    diffRow ((infPairs.getD k (0, 0)).1, (infPairs.getD k (0, 0)).2)) &&
      ((τ (2 * (k + 4))).isBd (1 / 4) && (τ (2 * (k + 4) + 1)).isBd (5 / 4))) 2)

private theorem zeroPairs_ok : ∀ k < 4, zeroPairs.getD k (0, 0) ∈ zeroPairs ∧
    (zeroPairs.getD k (0, 0)).2 ≠ (zeroPairs.getD k (0, 0)).1 ∧
    (zeroPairs.getD k (0, 0)).2 ∈ constants ∧ pow (zeroPairs.getD k (0, 0)).1 = 0 ∧
      pow (zeroPairs.getD k (0, 0)).2 = 0 := by decide +kernel

private theorem infPairs_ok : ∀ k < 2, infPairs.getD k (0, 0) ∈ infPairs ∧
    (infPairs.getD k (0, 0)).2 ≠ (infPairs.getD k (0, 0)).1 ∧
    (infPairs.getD k (0, 0)).2 ∈ constants ∧ pow (infPairs.getD k (0, 0)).1 = 1 ∧
      pow (infPairs.getD k (0, 0)).2 = 0 := by decide +kernel

/-- The derivative of a difference with a constant function. -/
theorem deriv_sub_constant {a b : Fin 57} (hb : b ∈ constants) {T : ℝ} (hT : 0 < T) :
    deriv (fun T => fn T a - fn T b) T = deriv (fun T => fn T a) T := by
  have h1 : (fun T => fn T a - fn T b) =ᶠ[𝓝 T] fun S => fn S a - fn T b := by
    filter_upwards [lt_mem_nhds hT] with S hS
    rw [fn_eq_of_constants hb hS hT]
  rw [h1.deriv_eq, deriv_sub_const]

/-- **The sizes of the further rows at `0`.** -/
theorem zero_further {Xs : List Further} {τ : ℕ → Size} (h : zeroRowTest Xs τ = true)
    (hd : ∀ k < 16, (Xs.getD (2 * k + 1) ([], [])).fn sol =ᶠ[𝓝[>] 0]
      deriv ((Xs.getD (2 * k) ([], [])).fn sol)) (e : ℕ) (he : e < 32) :
    (τ e).Holds (fun z => (Xs.getD e ([], [])).fn sol (((0 : ℕ) + (1 : ℕ) * z) / (1 : ℕ))) 0 := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h
  obtain ⟨k, hk, he⟩ : ∃ k < 16, e = 2 * k ∨ e = 2 * k + 1 := ⟨e / 2, by omega, by omega⟩
  have hd := hd k hk
  by_cases h3 : k < 12
  · have h4 := allBelow_sound h1 k h3
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
    obtain ⟨h4, h5, h6⟩ := h4
    rw [h4] at hd
    have hm : zeroLabs.getD k 0 ∈ zeroLabs := getD_mem _ _ h3
    generalize zeroLabs.getD k 0 = i at *
    have e1 : (labRow i).fn sol =ᶠ[𝓝[>] 0] fun T => labVal T (label i) := by
      filter_upwards [pos_zero] with T hT using fn_labRow i hT
    rcases he with rfl | rfl
    · rw [h4]
      exact holds_zero h5 ((decays_zero i).congr e1) (by push_cast; ring) _
    · exact holds_zero h6 ((decays_zero_deriv i hm).congr
        (hd.trans ((openEnd_right 0).deriv e1))) (by push_cast; ring) _
  · obtain ⟨k, rfl⟩ : ∃ m, k = m + 12 := ⟨k - 12, by omega⟩
    have hk : k < 4 := by omega
    have h4 := allBelow_sound h2 k hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
    obtain ⟨h4, h5, h6⟩ := h4
    rw [h4] at hd
    obtain ⟨hm, h7, h8, h9, h10⟩ := zeroPairs_ok k hk
    generalize zeroPairs.getD k (0, 0) = p at *
    obtain ⟨a, b⟩ := p
    have e0 (i : Fin 57) (hi : pow i = 0) (T : ℝ) : fn T i = labVal T (label i) := by
      rw [fn, hi, pow_zero, one_mul]
    have e1 : (diffRow (a, b)).fn sol = fun T => fn T a - fn T b := funext (fn_diffRow h7)
    obtain ⟨d1, d2⟩ := decays_zero_lim (a, b) hm
    rcases he with rfl | rfl
    · rw [h4]
      refine holds_zero h5 (d1.congr (.of_forall fun T => ?_)) (by push_cast; ring) _
      rw [e1]
      simp only [e0 a h9, e0 b h10]
    · refine holds_zero h6 (d2.congr (hd.trans ?_)) (by push_cast; ring) _
      filter_upwards [pos_zero] with T hT
      rw [e1, deriv_sub_constant h8 hT]
      simp only [e0 a h9]

/-- **The sizes of the further rows at infinity.** -/
theorem inf_further (hH : TargetEqn) {Xs : List Further} {τ : ℕ → Size}
    (h : infRowTest Xs τ = true)
    (hd : ∀ e < 12, e ∈ [1, 2, 3, 4, 5, 6, 7, 9, 11] → (Xs.getD e ([], [])).fn sol =ᶠ[atTop]
      deriv ((Xs.getD (e - 1) ([], [])).fn sol)) (e : ℕ) (he : e < 12) :
    (τ e).Holds (fun z => (Xs.getD e ([], [])).fn sol ((32 : ℕ) / ((1 : ℕ) * z))) 0 := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h
  obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).to_iff.1 h2
  by_cases h8 : e < 8
  · obtain ⟨h4, h5⟩ := (Bool.and_eq_true _ _).to_iff.1 h1
    obtain ⟨h5, h6⟩ := (Bool.and_eq_true _ _).to_iff.1 h5
    have key : ∀ k < 8, (Xs.getD k ([], [])).fn sol =ᶠ[atTop] iteratedDeriv k heavyLbl := by
      intro k
      induction k with
      | zero =>
        intro _
        filter_upwards [eventually_gt_atTop 4] with T hT
        have hT' : (0 : ℝ) < T := by linarith
        rw [iteratedDeriv_zero, Further.fn, Fin.sum_univ_castSucc]
        simp only [sol_castSucc, Fin.val_castSucc, Fin.val_last]
        rw [evp_eq_zero_of_zeroL h5, zero_mul, add_zero,
          sum_congr rfl fun j _ => by rw [evp_eq_of_eqL (allBelow_sound h6 j j.2)],
          evp_eq_of_eqL h4]
        have h9 := hH T hT'
        have h10 : evp tgtLead T = tgtFactor * (T ^ 2 * (T - 2) * (T - 4)) := by
          simp only [tgtLead, tgtFactor, evp_cons, evp_nil]; push_cast; ring
        have h11 : (tgtFactor * (T ^ 2 * (T - 2) * (T - 4)) : ℝ) ≠ 0 := by
          have : (0 : ℝ) < tgtFactor := by exact_mod_cast tgtFactor_pos
          have : (0 : ℝ) < T - 2 := by linarith
          have : (0 : ℝ) < T - 4 := by linarith
          positivity
        rw [h10, div_eq_iff h11, mul_comm]
        exact h9.symm
      | succ k ih =>
        intro hk
        rw [iteratedDeriv_succ]
        have hk : k < 7 := by omega
        exact (hd (k + 1) (by omega) (by clear ih; interval_cases k <;> decide)).trans
          (openEnd_top.deriv (ih (by omega)))
    have h9 : Decays atTop (iteratedDeriv e heavyLbl) (1 / 8 + e) := by
      obtain ⟨C, hC⟩ := heavyLbl_decays e
      refine ⟨C, ?_⟩
      rwa [show -(1 / 8 + e : ℝ) = -(1 / 8 : ℝ) - e by ring]
    exact holds_inf (allBelow_sound h2 e h8) (h9.congr (key e h8)) (by push_cast; ring) _
  · obtain ⟨k, hk, he'⟩ : ∃ k < 2, e = 2 * (k + 4) ∨ e = 2 * (k + 4) + 1 :=
      ⟨e / 2 - 4, by omega, by omega⟩
    have hd := hd (2 * (k + 4) + 1) (by omega) (by interval_cases k <;> decide)
    rw [Nat.add_sub_cancel] at hd
    have h4 := allBelow_sound h3 k hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
    obtain ⟨h4, h5, h6⟩ := h4
    rw [h4] at hd
    obtain ⟨hm, h7, h11, h9, h10⟩ := infPairs_ok k hk
    generalize infPairs.getD k (0, 0) = p at *
    obtain ⟨a, b⟩ := p
    have ea (T : ℝ) : fn T a = T * labVal T (label a) := by rw [fn, h9, pow_one]
    have eb (T : ℝ) : fn T b = labVal T (label b) := by rw [fn, h10, pow_zero, one_mul]
    have e1 : (diffRow (a, b)).fn sol = fun T => fn T a - fn T b := funext (fn_diffRow h7)
    obtain ⟨d1, d2⟩ := decays_inf_lim (a, b) hm
    rcases he' with rfl | rfl
    · rw [h4]
      refine holds_inf h5 (d1.congr (.of_forall fun T => ?_)) (by push_cast; ring) _
      rw [e1]
      simp only [ea, eb]
    · refine holds_inf h6 (d2.congr (hd.trans ?_)) (by push_cast; ring) _
      filter_upwards [eventually_gt_atTop 0] with T hT
      rw [e1, deriv_sub_constant h11 hT]
      simp only [ea]

end

end QED.FourLoop.LoopA

end
