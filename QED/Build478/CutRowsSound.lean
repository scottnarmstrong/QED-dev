/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.CutRowsCheck
public import QED.Build478.CutRowsShift
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Soundness of the coefficient tests for variable Laurent shifts -/

@[expose] public section

namespace QED.FourLoop.GroupV.CutRows

open Polynomial Finset Filter Topology
open QED.FourLoop.Passage
open QED.FourLoop.Passage.Leg (entL incr incr_le polL coeff_polL aeval_polL shiftL)
open QED.FourLoop.Ends (theta)

noncomputable section

variable {N : ℕ}

@[simp] theorem intPoly_nil : intPoly [] = 0 := by simp [intPoly]
@[simp] theorem intPoly_one : intPoly [1] = 1 := by simp [intPoly]
@[simp] theorem intPoly_neg_one : intPoly [-1] = -1 := by simp [intPoly]

/-- Evaluation of the real polynomial agrees with the stored coefficient-list evaluation. -/
theorem eval_intPoly (p : List ℤ) (t : ℝ) : (intPoly p).eval t = evp p t := by
  rw [intPoly, eval_map]
  change aeval t (polL p) = evp p t
  exact aeval_polL _ _

/-- The valuation test says that the first nonzero coefficient is at `v`. -/
def leadTest (p v : ℕ) (lead : List ℤ) : Bool :=
  (v ≤ p+1) && zeroTest v lead && (lead.getD v 0 != 0)

/-- The stored leading polynomial after removing its tested power of the variable. -/
noncomputable def unitLead (v : ℕ) (lead : List ℤ) : ℝ[X] := intPoly (lead.drop v)

/-- The tested leading polynomial factors into a power of the variable and a unit at zero. -/
theorem leadTest_sound {p v : ℕ} {lead : List ℤ} (h : leadTest p v lead = true) :
    v ≤ p+1 ∧ intPoly lead = X^v * unitLead v lead ∧ (unitLead v lead).eval 0 ≠ 0 := by
  simp only [leadTest, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  obtain ⟨⟨hv, hz⟩, hu⟩ := h
  refine ⟨hv, ?_, ?_⟩
  · ext k
    by_cases hk : k < v
    · have hzero := (X_pow_dvd_iff.mp (zeroTest_sound hz)) k hk
      rw [hzero, coeff_X_pow_mul']
      simp [Nat.not_le.mpr hk]
    · rw [coeff_X_pow_mul' _ _ _, ite_eq_left (Nat.le_of_not_gt hk)]
      simp only [unitLead, intPoly, coeff_map, coeff_polL]
      simp [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_sub_of_le (Nat.le_of_not_gt hk)]
  · rw [← coeff_zero_eq_eval_zero, unitLead, intPoly, coeff_map, coeff_polL]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, add_zero]
    change ((lead.getD v 0 : ℤ) : ℝ) ≠ 0
    exact_mod_cast hu

/-- The leading polynomial of equation `j` is found in column `j`. -/
noncomputable def E (lookup : ℕ → Col) (j : Fin N) : ℝ[X] :=
  intPoly ((lookup j).e.getD 0 [])

/-- The entry of equation `j` multiplying function `l` is read from column `l`. -/
noncomputable def m (lookup : ℕ → Col) (j l : Fin N) : ℝ[X] :=
  intPoly (entL j (lookup l).ent)

/-- The tested valuations clear the poles of the Euler system. -/
theorem system_sound {H : ℝ → Fin N → ℝ} {lookup : ℕ → Col} {p : ℕ} {v : ℕ → ℕ}
    (htest : ∀ j : Fin N, leadTest p (v j) ((lookup j).e.getD 0 []) = true)
    (hsys : ∀ t, 0 < t → ∀ j : Fin N, (E lookup j).eval t * deriv (fun x => H x j) t =
      ∑ l : Fin N, (m lookup j l).eval t * H t l) :
    System H p (fun j => unitLead (v j) ((lookup j).e.getD 0 []))
      (fun j l => X^(p+1-v j) * m lookup j l) := by
  filter_upwards [isGoodEnd_zero.pos] with t ht j
  obtain ⟨hv, hfact, _⟩ := leadTest_sound (htest j)
  have he := hsys t ht j
  change (intPoly ((lookup j).e.getD 0 [])).eval t * _ = _ at he
  rw [hfact, eval_mul, eval_pow, eval_X] at he
  change (unitLead (v j) ((lookup j).e.getD 0 [])).eval t * t^p *
    theta (fun x => H x j) t = ∑ l : Fin N, (X^(p+1-v j) * m lookup j l).eval t * H t l
  simp only [eval_mul, eval_pow, eval_X, theta]
  rw [show (∑ l : Fin N, (t^(p+1-v j) * (m lookup j l).eval t) * H t l) =
      t^(p+1-v j) * ∑ l : Fin N, (m lookup j l).eval t * H t l by simp [mul_sum, mul_assoc]]
  rw [← he]
  have hp : t^(p+1-v j) * t^(v j) = t^p * t := by
    rw [← pow_add, Nat.sub_add_cancel hv, pow_succ]
  linear_combination -((unitLead (v j) ((lookup j).e.getD 0 [])).eval t *
    deriv (fun x => H x j) t) * hp

/-- The quotient test establishes its required congruence with the leading polynomial. -/
theorem quotientTest_sound {K d v : ℕ} {lead : List ℤ} {r q : FracPoly}
    (h : quotientTest K d v lead r q = true) :
    X^(K+v) ∣ intPoly lead * q.poly - X^(d+1) * r.poly := by
  have hh := sumTest_sound h
  change X^(K+v) ∣ q.poly * intPoly lead + (r.poly * intPoly (shiftL (d+1) [-1]) + 0) at hh
  rw [intPoly_shift, intPoly_neg_one] at hh
  convert hh using 1
  ring

/-- If an index is absent, looking it up gives the zero coefficient list. -/
private theorem entL_eq_nil {l : List (ℕ × List (List ℤ))} {i : ℕ}
    (h : ∀ e ∈ l, e.1 ≠ i) : entL i l = [] := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have hn : e.1 != i := by simp [h e (by simp)]
    change (bif e.1 == i then e.2.getD 0 [] else entL i l) = []
    rw [Bool.cond_eq_ite, ite_eq_right (by simpa using hn)]
    exact ih fun e he => h e (by simp [he])

/-- The sum of the entries of a sorted column equals the sum over all its row indices. -/
private theorem column_sum (q : ℕ → FracPoly) :
    ∀ {l : List (ℕ × List (List ℤ))} {a : ℕ}, incr l a = true →
      (∀ e ∈ l, e.1 < N) →
      (l.map fun e => (q e.1).poly * intPoly (e.2.getD 0 [])).sum =
        ∑ j : Fin N, (q j).poly * intPoly (entL j l) := by
  intro l
  induction l with
  | nil => intro a ha hl; simp [entL]
  | cons e l ih =>
    intro a ha hl
    obtain ⟨_, htail⟩ := (Bool.and_eq_true _ _).mp ha
    rw [List.map_cons, List.sum_cons, ih htail (fun f hf => hl f (by simp [hf]))]
    have hzero : entL e.1 l = [] := entL_eq_nil fun f hf hf' => by
      have h := incr_le htail f hf
      omega
    have hsplit (j : Fin N) : intPoly (entL j (e::l)) =
        (if j.val = e.1 then intPoly (e.2.getD 0 []) else 0) + intPoly (entL j l) := by
      change intPoly (bif e.1 == j.val then e.2.getD 0 [] else entL j l) = _
      by_cases hj : j.val = e.1
      · simp [hj, hzero]
      · have hne : e.1 ≠ j.val := Ne.symm hj
        simp [hj, hne]
    simp_rw [hsplit, mul_add, sum_add_distrib, mul_ite, mul_zero]
    congr 1
    have hi := hl e (by simp)
    let k : Fin N := ⟨e.1, hi⟩
    rw [Finset.sum_eq_single k]
    · simp [k]
    · intro j _ hj
      exact ite_eq_right fun hh => hj (Fin.ext hh)
    · simp

/-- The shifted Euler derivative commutes with the constant denominator. -/
theorem frac_euler (s : ℕ) (r : FracPoly) :
    (FracPoly.mk r.den (eulerShift s r.num)).poly =
      X * derivative r.poly - C (s : ℝ) * r.poly := by
  simp only [FracPoly.poly, intPoly_eulerShift, derivative_mul, derivative_C, zero_mul, zero_add]
  ring

/-- The checked sum of a column establishes the coefficient congruence for that output index. -/
theorem rowTest_sound {K s d sh D : ℕ} {r q rnew : ℕ → FracPoly} {col : Col} {l : ℕ}
    (h : sumTest K D (rowTerms s d sh r q rnew col l) = true)
    (hinc : incr col.ent 0 = true) (hbound : ∀ e ∈ col.ent, e.1 < N) :
    X^K ∣ X^d * (X * derivative (r l).poly - C (s : ℝ) * (r l).poly) +
      ∑ j : Fin N, (q j).poly * intPoly (entL j col.ent) - X^sh * (rnew l).poly := by
  have hh := sumTest_sound h
  simp only [termSum, rowTerms, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, List.map_map, Function.comp_def, add_zero] at hh
  rw [frac_euler, intPoly_shift, intPoly_shift, intPoly_one, intPoly_neg_one,
    column_sum q hinc hbound] at hh
  convert hh using 1
  ring

/-- The full range check and the checked matrix columns give the two polynomial congruences. -/
theorem stepRange_sound {K s d sh : ℕ} {r q rnew : ℕ → FracPoly} {lookup : ℕ → Col}
    {v common : ℕ → ℕ} (h : stepRange K s d sh v r q rnew common lookup 0 N = true)
    (hinc : ∀ j : Fin N, incr (lookup j).ent 0 = true)
    (hbound : ∀ j : Fin N, ∀ e ∈ (lookup j).ent, e.1 < N) :
    (∀ j : Fin N, X^(K+v j) ∣ E lookup j * (q j).poly - X^(d+1) * (r j).poly) ∧
    (∀ l : Fin N, X^K ∣ X^d * (X * derivative (r l).poly - C (s : ℝ) * (r l).poly) +
      ∑ j : Fin N, (q j).poly * m lookup j l - X^sh * (rnew l).poly) := by
  have get (j : Fin N) := (Bool.and_eq_true _ _).mp
    (List.all_eq_true.mp h j.val (by simp [← List.range_eq_range']))
  exact ⟨fun j => quotientTest_sound (get j).1,
    fun l => rowTest_sound (get l).2 (hinc l) (hbound l)⟩

/-- The checked step updates a Laurent approximation through one Euler derivative. -/
theorem checked_step {H : ℝ → Fin N → ℝ} {Y : ℝ → ℝ} {s snew p d sh M Mnew : ℕ}
    {lookup : ℕ → Col} {v common : ℕ → ℕ} {R q Rnew : ℕ → FracPoly}
    (hrep : Rep H Y s (s+M) (fun j => (R j).poly))
    (hH : ∀ t, 0 < t → ∀ j, DifferentiableAt ℝ (fun x => H x j) t)
    (hY : ∀ t, 0 < t → DifferentiableAt ℝ Y t)
    (hsys : ∀ t, 0 < t → ∀ j : Fin N, (E lookup j).eval t * deriv (fun x => H x j) t =
      ∑ l : Fin N, (m lookup j l).eval t * H t l)
    (htest : ∀ j : Fin N, leadTest p (v j) ((lookup j).e.getD 0 []) = true)
    (hinc : ∀ j : Fin N, incr (lookup j).ent 0 = true)
    (hbound : ∀ j : Fin N, ∀ e ∈ (lookup j).ent, e.1 < N)
    (hd : d ≤ p) (hsh : snew+sh = s+d) (hM : Mnew+p ≤ M)
    (hcheck : stepRange (s+d+Mnew) s d sh v R q Rnew common lookup 0 N = true) :
    Rep H (theta Y) snew (snew+Mnew) (fun j => (Rnew j).poly) := by
  obtain ⟨hq, hnew⟩ := stepRange_sound hcheck hinc hbound
  exact shifted_step hrep hH hY (system_sound htest hsys)
    (fun j => (leadTest_sound (htest j)).2.2) (fun j => (leadTest_sound (htest j)).2.1)
    (fun j => (leadTest_sound (htest j)).1) hd hsh hM hq hnew

end

end QED.FourLoop.GroupV.CutRows
