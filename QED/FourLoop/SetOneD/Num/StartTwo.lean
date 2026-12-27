/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.StartWordCheck
public import QED.FourLoop.SetOneD.Num.StartMastersExist
public import QED.FourLoop.SetOneD.Num.StartAssembly
import QED.FourLoop.SetOneD.Num.StartSmall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The sum of the loops with two photons at `s = 0`

`restTwo_of`: the coefficients of the loops with two photons at `s = 0` (`RestTwo`) follow from
three relations between values of labels, near `d = 4`:

* `MasterEquations`: the differential equations `masterRow` of the 36 masters;
* `MasterValues`: the masters at rest in terms of the three vacuum integrals;
* `WordEquation`: the sum of the loops in terms of the masters, up to a polynomial `A + B s`.

The polynomial `A + B s` need not be known: it is determined since the sum vanishes at `s = 0`.
-/

@[expose] public section

open Polynomial Filter Topology Asymptotics QED.FourLoop.QuenchedLoop.Num.Red
open QED.Quadrature.ListPoly (ev ev_nil ev_cons)
open QED.ThreeLoopE.ThmR QED.FourLoop.QuenchedLoop.Electron

namespace QED.FourLoop.QuenchedLoop.Num

/-! ### The relations -/

/-- The value of a combination of the masters. -/
noncomputable def masterSum (L : List (ℕ × ℕ × List (List ℤ))) (d s : ℝ) : ℝ :=
  (L.map fun e => s ^ e.2.1 * pv e.2.2 s (epsAt d) * (masterPoint e.1).val d s).sum

/-- **The differential equations of the masters**, near `s = 0`. -/
def MasterEquations : Prop :=
  ∀ᶠ d in toFour, ∀ a < 36, ∀ᶠ s in 𝓝[>] 0, ∃ g, HasDerivAt ((masterPoint a).val d) g s ∧
    s ^ (masterRow a).w * pv (masterRow a).q s (epsAt d) * (s * g) =
      masterSum (masterRow a).all d s

/-- The three vacuum integrals. -/
noncomputable def vacuum (d : ℝ) : Fin 3 → ℝ :=
  ![(Point.mk cube true).val d 0, (Point.mk vacTwo true).val d 0, (Point.mk vacFour true).val d 0]

/-- **The masters at rest** in terms of the vacuum integrals. -/
def MasterValues : Prop := ∀ᶠ d in toFour, ∀ a < 36, (masterRest a).val d 0 =
  ∑ v, vacuum d v * (ev ((masterTab v a).headD []) (epsAt d) / ev (masterDen.headD []) (epsAt d))

/-- **The sum of the loops with two photons** in terms of the masters. -/
def WordEquation : Prop := ∀ᶠ d in toFour, ∃ A B : ℝ, ∀ᶠ s in 𝓝[>] 0,
  s ^ 3 * pv wordDen s (epsAt d) * (48 * (s * photonTwo (only · 0) d s + A + B * s)) =
    masterSum wordRow d s

/-! ### Expansions of sums -/

section Agrees

variable {f g : ℝ → ℝ} {p q : ℝ[X]} {M : ℕ}

private theorem pos_ev : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin

theorem Agrees.add (h : Agrees f p M) (h' : Agrees g q M) :
    Agrees (fun s => f s + g s) (p + q) M := by
  refine (IsLittleO.add h h').congr_left fun s => ?_
  rw [eval_add]
  ring

theorem Agrees.shift (h : Agrees f p M) (v : ℕ) {K : ℕ} (hK : K ≤ v + M) :
    Agrees (fun s => s ^ v * f s) (X ^ v * p) K := by
  have h1 : Agrees (fun s => s ^ v * f s) (X ^ v * p) (v + M) := by
    refine ((isBigO_refl (fun s : ℝ => s ^ v) _).mul_isLittleO h).congr (fun s => ?_) fun s => ?_
    · rw [eval_mul, eval_pow, eval_X]
      ring
    · exact (pow_add s v M).symm
  exact h1.mono hK

/-- The expansion of a sum over a list. -/
theorem agrees_sum {f : ℕ → ℝ → ℝ} {T : ℕ → ℝ[X]} {o : ℕ → ℕ} {ε : ℝ} {K : ℕ} :
    ∀ L : List (ℕ × ℕ × List (List ℤ)), (∀ e ∈ L, Agrees (f e.1) (T e.1) (o e.1)) →
      (∀ e ∈ L, K ≤ e.2.1 + o e.1) →
      Agrees (fun s => (L.map fun e => s ^ e.2.1 * pv e.2.2 s ε * f e.1 s).sum) (sumP T L ε) K
  | [], _, _ => by
    refine (isLittleO_zero _ _).congr_left fun s => ?_
    simp [sumP_nil]
  | e :: L, h, h' => by
    have h1 := ((h e (by simp)).mul (pvP e.2.2 ε)).shift e.2.1 (h' e (by simp))
    have h2 := agrees_sum (ε := ε) L (fun e he => h e (by simp [he]))
      fun e he => h' e (by simp [he])
    have h3 := h1.add h2
    rw [sumP_cons, mul_assoc]
    refine h3.congr (.of_forall fun s => ?_)
    simp only [List.map_cons, List.sum_cons, pvP_eval]
    ring

/-- **Division by a polynomial and removal of the part `A + B s`.** -/
theorem agrees_quotient {F S : ℝ → ℝ} {Q U P : ℝ[X]} {A B c : ℝ} {m M : ℕ}
    (hS : Agrees S P (m + (M + 1))) (hd : X ^ (m + (M + 1) + 1) ∣ X ^ m * Q * U - P)
    (hQ : Q.eval 0 ≠ 0) (hc : c ≠ 0)
    (h : ∀ᶠ s in 𝓝[>] 0, s ^ m * Q.eval s * (c * (s * F s + A + B * s)) = S s)
    (hF : Tendsto F (𝓝[>] 0) (𝓝 0)) :
    ∃ p : ℝ[X], Agrees F p M ∧ p.coeff 0 = 0 ∧ ∀ k, 1 ≤ k → c * p.coeff k = U.coeff (k + 1) := by
  have hQ' : Tendsto (fun s => Q.eval s) (𝓝[>] 0) (𝓝 (Q.eval 0)) :=
    (Q.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 : Agrees S (X ^ m * Q * U) (m + (M + 1)) := by
    refine hS.of_dvd ?_
    rw [← neg_sub]
    exact (dvd_neg.2 hd)
  have h2 : (fun s => c * (s * F s + A + B * s) - U.eval s) =o[𝓝[>] 0]
      fun s : ℝ => s ^ (M + 1) := by
    have h3 : (fun s => (Q.eval s)⁻¹ * (s ^ m)⁻¹) =O[𝓝[>] 0] fun s : ℝ => (1 : ℝ) * (s ^ m)⁻¹ :=
      ((hQ'.inv₀ hQ).isBigO_one ℝ).mul (isBigO_refl _ _)
    refine (h3.mul_isLittleO h1).congr' ?_ ?_
    · filter_upwards [h, hQ'.eventually_ne hQ, pos_ev] with s h4 h5 h6
      rw [← h4]
      simp only [eval_mul, eval_pow, eval_X]
      have h7 : s ^ m ≠ 0 := (pow_pos h6 m).ne'
      field_simp
    · filter_upwards [pos_ev] with s h6
      have h7 : s ^ m ≠ 0 := (pow_pos h6 m).ne'
      rw [pow_add]
      field_simp
  set V : ℝ[X] := U - C (c * A) - C (c * B) * X
  have hV (s : ℝ) : V.eval s = U.eval s - c * A - c * B * s := by simp [V]
  have h3 : (fun s => c * (s * F s) - V.eval s) =o[𝓝[>] 0] fun s : ℝ => s ^ (M + 1) :=
    h2.congr_left fun s => by rw [hV]; ring
  have h4 : (fun s => c * (s * F s)) =o[𝓝[>] 0] fun s : ℝ => s ^ 1 := by
    have h5 := (isBigO_refl (fun s : ℝ => s) (𝓝[>] 0)).mul_isLittleO
      (((isLittleO_one_iff ℝ).2 hF).const_mul_left c)
    refine h5.congr (fun s => ?_) fun s => ?_ <;> ring
  have h5 : (fun s : ℝ => s ^ (M + 1)) =O[𝓝[>] 0] fun s : ℝ => s ^ 1 := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [pos_ev, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)] with s h0 h1
    have h1 : s < 1 := h1
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_of_le_one h0.le h1.le (Nat.le_add_left 1 M)
  obtain ⟨R, hR⟩ : X ^ (1 + 1) ∣ V :=
    dvd_of_isLittleO ((h4.sub (h3.trans_isBigO h5)).congr_left fun s => by ring)
  refine ⟨C c⁻¹ * (X * R), ?_, by simp, fun k hk => ?_⟩
  · have h6 := (isBigO_refl (fun s : ℝ => c⁻¹ * s⁻¹) (𝓝[>] 0)).mul_isLittleO h3
    have h7 : (fun s : ℝ => c⁻¹ * s⁻¹ * s ^ (M + 1)) =O[𝓝[>] 0] fun s : ℝ => s ^ M := by
      refine ((isBigO_refl (fun s : ℝ => s ^ M) (𝓝[>] 0)).const_mul_left c⁻¹).congr' ?_ .rfl
      filter_upwards [pos_ev] with s hs
      have := hs.ne'
      rw [pow_succ]
      field_simp
    refine (h6.trans_isBigO h7).congr' ?_ .rfl
    filter_upwards [pos_ev] with s hs
    have := hs.ne'
    rw [hR]
    simp only [eval_mul, eval_pow, eval_X, eval_C]
    field_simp
    ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have h8 : V.coeff (k + 1 + 1) = U.coeff (k + 1 + 1) := by
      simp [V]
    rw [← h8, hR, coeff_C_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul, coeff_X_mul,
      show k + 1 + 1 = k + (1 + 1) from rfl, coeff_X_pow_mul]

end Agrees

/-! ### The coefficients of a table -/

theorem serP_coeff (ε : ℝ) : ∀ (rs l : List (List ℤ)) (n : ℕ), n < rs.length →
    (serP rs l ε).coeff n = ev (l.getD n []) ε / denV (rs.take (n + 1)) ε
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | r :: rs, l, 0, _ => by
    cases l <;> simp [serP, denV, div_eq_inv_mul]
  | r :: rs, l, n + 1, h => by
    have h1 := serP_coeff ε rs l.tail n (Nat.lt_of_succ_lt_succ h)
    rw [serP, coeff_C_mul, coeff_add, coeff_C_succ, zero_add, coeff_X_mul, h1, List.take_succ_cons,
      denV_cons]
    cases l with
    | nil => simp [ev_nil]
    | cons a l =>
      rw [List.tail_cons, List.getD_cons_succ, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring

theorem listVal_eq (l : List ℤ) (x : ℝ) : listVal (toRat l) x = ev l x := by
  induction l with
  | nil => simp [listVal, toRat, ev_nil]
  | cons c l ih =>
    rw [ev_cons, ← ih]
    simp [listVal, toRat]

/-! ### The theorem -/

theorem epsAt_tendsto_ne : Tendsto epsAt toFour (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨epsAt_tendsto, epsAt_pos.mono fun _ h => h.ne'⟩

theorem ev_eventually_ne {l : List ℤ} (x : ℤ) (h : evZ l x ≠ 0) :
    ∀ᶠ d in toFour, ev l (epsAt d) ≠ 0 :=
  epsAt_tendsto_ne.eventually ((IsPoly.ev l).eventually_ne (x₀ := x)
    (by rw [← evZ_cast]; exact_mod_cast h) 0)

/-- **The expansions of the masters at `s = 0`.** -/
theorem master_agrees (h1 : MasterEquations) (h2 : MasterValues) :
    ∀ᶠ d in toFour, denV masterDen (epsAt d) ≠ 0 ∧ ∀ a < 36, Agrees ((masterPoint a).val d)
      (tabP masterDen masterTab (vacuum d) (epsAt d) a) (masterRow a).M := by
  filter_upwards [h1, h2, toFour_dims, epsAt_tendsto_ne.eventually (eventually_masterRegular 0)]
    with d h1 h2 hd hr
  refine ⟨hr.1, ?_⟩
  have h3 : ∀ a, ∃ g : ℝ → ℝ, a < 36 → ∀ᶠ s in 𝓝[>] 0, HasDerivAt ((masterPoint a).val d) (g s) s ∧
      s ^ (masterRow a).w * pv (masterRow a).q s (epsAt d) * (s * g s) =
        masterSum (masterRow a).all d s := fun a => by
    by_cases ha : a < 36
    · obtain ⟨g, hg⟩ := Filter.Eventually.choice (h1 a ha)
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose g hg using h3
  rw [← masterTotal]
  intro a ha
  refine system_agrees (f := fun a => (masterPoint a).val d) (f' := g) masterShape hr
    (masterTotal ▸ masterRow_ok) (masterTotal ▸ hg) (fun a ha K => ?_) ha
  rw [masterTotal] at ha
  obtain ⟨p, h4, h5⟩ := master_expansion ha hd K
  refine ⟨p, h4.trans ((h2 a ha).trans ?_), h5⟩
  rw [← coeff_zero_eq_eval_zero, tabP, finsetSum_coeff]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [coeff_C_mul, serP_coeff _ _ _ _ (by decide +kernel)]
  congr 2
  · cases masterTab v a <;> rfl
  · simp [masterDen, denV]

/-- **The coefficients of the loops with two photons at `s = 0`.** -/
theorem restTwo_of (h1 : MasterEquations) (h2 : MasterValues) (h3 : WordEquation) : RestTwo := by
  have hD : ∀ᶠ d in toFour, ∀ (k : Fin 9) (v : Fin 3), ev (twoTable k v).2 (epsAt d) ≠ 0 := by
    refine eventually_all.2 fun k => eventually_all.2 fun v => ev_eventually_ne 1000 ?_
    revert k v
    decide +kernel
  filter_upwards [master_agrees h1 h2, h3, hD, toFour_dims,
    ev_eventually_ne (l := wordDen.headD []) 1000 (by decide +kernel)] with d h1 h3 hD hd hq
  obtain ⟨hr, h1⟩ := h1
  obtain ⟨A, B, h3⟩ := h3
  set ε := epsAt d
  set T := tabP masterDen masterTab (vacuum d) ε
  have h4 : Agrees (fun s => masterSum wordRow d s) (sumP T wordRow ε) (3 + (8 + 1)) :=
    agrees_sum (f := fun a => (masterPoint a).val d) (T := T) (o := fun a => (masterRow a).M) _
      (fun e he => h1 _ (wordRow_order e he).1) fun e he => (wordRow_order e he).2
  set U : ℝ[X] := ∑ v, C (vacuum d v) * serP masterDen (wordTab v) ε
  have h5 : X ^ (3 + (8 + 1) + 1) ∣ X ^ 3 * pvP wordDen ε * U - sumP T wordRow ε := by
    have h6 := Finset.dvd_sum fun v (_ : v ∈ Finset.univ) =>
      (combK_ok (word_ok v) hr).mul_left (C (vacuum d v))
    convert h6 using 1
    rw [sumP_tabP, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  obtain ⟨p, h6, h7, h8⟩ := agrees_quotient (F := photonTwo (only · 0) d) (c := 48) h4 h5
    (by
      have e : (pvP wordDen ε).eval 0 = ev (wordDen.headD []) ε := by simp [wordDen, pvP]
      rwa [e]) (by norm_num) (h3.mono fun s hs => by rw [pvP_eval]; exact hs) (photonTwo_small hd)
  refine ⟨p, h6, fun k => ?_⟩
  have e (k : Fin 9) : restRow k d 0 = ∑ v, vacuum d v * quot (twoTable k v) ε := by
    simp only [restRow, Fin.sum_univ_three, vacuum, Matrix.cons_val]
    ring
  rw [e]
  rcases Nat.eq_zero_or_pos (k : ℕ) with h9 | h9
  · obtain rfl : k = 0 := Fin.ext h9
    rw [Fin.val_zero, h7, eq_comm]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [quot, twoTable_zero]
    simp [listVal, toRat]
  · have h10 := h8 k h9
    refine mul_left_cancel₀ (show (48 : ℝ) ≠ 0 by norm_num) (h10.trans ?_)
    rw [finsetSum_coeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hl : (k : ℕ) + 1 < masterDen.length := by
      have : masterDen.length = 12 := by decide +kernel
      omega
    rw [coeff_C_mul, serP_coeff _ _ _ _ hl, quot, listVal_eq, listVal_eq]
    have h11 := coefK_ok (wordCoeff_ok k h9 v) ε
    push_cast at h11
    have h12 : denV (masterDen.take (k + 1 + 1)) ε ≠ 0 := fun h => hr (by
      rw [denV, ← List.take_append_drop (k + 1 + 1) masterDen, List.map_append, List.prod_append]
      exact mul_eq_zero_of_left h _)
    have h13 := hD k v
    field_simp
    linear_combination vacuum d v * h11

end QED.FourLoop.QuenchedLoop.Num

end
