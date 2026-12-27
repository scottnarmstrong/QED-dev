/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronLink
import QED.FourLoop.SetOneD.ElectronExpand
import QED.FourLoop.SetOneD.ElectronValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A word is term 0 of a table if the check succeeds

`linkA_of_check` is the soundness of the checks `expOK`, `meanOK`, `covOK` and `numOK` of
`QED.FourLoop.SetOneD.ElectronLink`.
-/

@[expose] public section

open MeasureTheory Set QED.ThreeLoopE QED.ThreeLoopE.ThmR QED.WickModel QED.OrderNine
open QED.ThreeLoopE.SetEGauss
open QED.ChainProof.SetEThree (posT)

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

open Sparse

/-! ### The values of the tables -/

/-- A point with nine coordinates, extended by `1`, as in `ThmR.ext`. -/
def point (a : Fin 9 → ℝ) (i : ℕ) : ℝ := if h : i < 9 then a ⟨i, h⟩ else 1

theorem ext_point (a : Fin 9 → ℝ) (i : ℕ) : ThmR.ext a i = (point a i : ℂ) := by
  unfold ThmR.ext point
  split <;> simp

theorem evM_expand (x : ℕ → ℝ) : ∀ (m : List ℕ) (k : ℕ),
    evM m (fun i => (x (i + k) : ℂ)) = (((expand k m).map x).prod : ℝ)
  | [], _ => by simp [evM, expand]
  | e :: m, k => by
    have h := evM_expand x m (k + 1)
    have h1 : (fun i => (x (i + 1 + k) : ℂ)) = fun i => (x (i + (k + 1)) : ℂ) := by
      funext i
      rw [add_right_comm, add_assoc]
    rw [evM, h1, h, expand, List.map_append, List.prod_append, List.map_replicate,
      List.prod_replicate, zero_add]
    push_cast
    rfl

theorem ev_ofPoly (a : Fin 9 → ℝ) (p : Poly) :
    ev p (ThmR.ext a) = (val (point a) (ofPoly p) : ℂ) := by
  have h : ThmR.ext a = fun i => (point a (i + 0) : ℂ) := funext fun i => ext_point a i
  rw [h]
  induction p with
  | nil => simp [ev, ofPoly]
  | cons m p ih =>
    have e1 : ev (m :: p) (fun i => (point a (i + 0) : ℂ)) =
        (m.2 : ℂ) * evM m.1 (fun i => (point a (i + 0) : ℂ)) +
          ev p (fun i => (point a (i + 0) : ℂ)) := by simp [ev]
    have e2 : ofPoly (m :: p) = (m.2, expand 0 m.1) :: ofPoly p := rfl
    rw [e1, e2, ih, val_cons, evM_expand]
    push_cast
    rfl

/-- The values of the atoms. -/
def atomVal (S : Data) (a : Fin 9 → ℝ) (i : ℕ) : ℝ :=
  val (point a) (ofPoly (S.at i).1) / val (point a) (ofPoly (S.p (S.at i).2))

theorem evC_atFour : ∀ c : List ℤ, evC c 4 = (atFour c : ℂ)
  | [] => by simp [evC, atFour]
  | a :: c => by
    rw [evC, evC_atFour c, atFour]
    push_cast
    rfl

theorem evA_atoms (S : Data) (a : Fin 9 → ℝ) (m : List (ℕ × ℕ)) :
    S.evA m (ThmR.ext a) =
      (((m.flatMap fun p => List.replicate p.2 p.1).map (atomVal S a)).prod : ℝ) := by
  induction m with
  | nil => simp [Data.evA]
  | cons p m ih =>
    have e : S.evA (p :: m) (ThmR.ext a) = (ev (S.at p.1).1 (ThmR.ext a) /
        ev (S.p (S.at p.1).2) (ThmR.ext a)) ^ p.2 * S.evA m (ThmR.ext a) := by simp [Data.evA]
    rw [e, ih, ev_ofPoly, ev_ofPoly, List.flatMap_cons, List.map_append, List.prod_append,
      List.map_replicate, List.prod_replicate, atomVal]
    push_cast
    rfl

theorem num_atoms (S : Data) (a : Fin 9 → ℝ) (n : List (List ℤ × List (ℕ × ℕ))) :
    (n.map fun m => evC m.1 4 * S.evA m.2 (ThmR.ext a)).sum =
      (val (atomVal S a) (ofNum n) : ℂ) := by
  induction n with
  | nil => simp [ofNum]
  | cons m n ih =>
    have e : ofNum (m :: n) = (atFour m.1, m.2.flatMap fun p => List.replicate p.2 p.1) ::
      ofNum n := rfl
    rw [List.map_cons, List.sum_cons, ih, e, val_cons, evC_atFour, evA_atoms]
    push_cast
    rfl

/-! ### The word -/

section Word

variable (l : List (Letter 2)) {x : ℕ → ℝ} {β : Fin 9 → ℝ}

theorem val_lineVar (p : (ℝ × ℝ) × (Fin 6 → ℝ)) (y : ℝ) (i : Fin 9) :
    val (point (nine p y)) (lineVar i) = lineParam ![p.1.1, p.1.2] p.2 i := by
  fin_cases i <;> simp [lineVar, val_cons, point, nine, lineParam]

variable (hβ : ∀ i, val x (lineVar i) = β i)

include hβ

theorem val_mat (a b : Fin 3) : val x (matS l a b) = gMat (lineRow l) β a b := by
  rw [matS, val_fin, gMat, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [val_scale, hβ]
  push_cast
  simp only [List.map_nil, List.prod_nil]
  ring

theorem val_vec (a : Fin 3) : val x (vecS l a) = gVec (lineRow l) (lineExt l) β a := by
  rw [vecS, val_fin, gVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [val_scale, hβ]
  push_cast
  simp only [List.map_nil, List.prod_nil]
  ring

omit hβ in
theorem val_cross (x : ℕ → ℝ) (a b c d : Sparse) :
    val x (cross a b c d) = val x a * val x b - val x c * val x d := by
  simp [cross]
  ring

theorem val_adj (a b : Fin 3) : val x (adjS l a b) = (gMat (lineRow l) β).adjugate a b := by
  rw [Matrix.adjugate_fin_three]
  fin_cases a <;> fin_cases b <;> simp [adjS, val_cross, val_mat l hβ] <;> ring

theorem val_det : val x (detS l) = gU (lineRow l) β := by
  rw [detS, val_fin, gU, Matrix.det_eq_sum_mul_adjugate_row _ 0]
  exact Finset.sum_congr rfl fun b _ => by rw [val_mul, val_mat l hβ, val_adj l hβ]

theorem val_cov (hU : gU (lineRow l) β ≠ 0) (i j : Fin 9) :
    val x (covS l i j) = 2 * cov (lineRow l) β i j * gU (lineRow l) β := by
  simp only [covS, val_fin, val_scale, val_adj l hβ, cov, gC, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  push_cast
  simp only [List.map_nil, List.prod_nil]
  field_simp

theorem val_sol (a : Fin 3) : val x (solS l a) =
    (gMat (lineRow l) β).adjugate.mulVec (gVec (lineRow l) (lineExt l) β) a := by
  simp only [solS, val_fin, val_mul, val_adj l hβ, val_vec l hβ, Matrix.mulVec, dotProduct]

theorem val_mean (hU : gU (lineRow l) β ≠ 0) (i : Fin 9) :
    val x (meanS l i) = mean (lineRow l) (lineExt l) β i * gU (lineRow l) β := by
  simp only [meanS, val_append, val_fin, val_scale, val_det l hβ, val_sol l hβ, mean, gS, sub_mul,
    Finset.sum_mul, List.map_nil, List.prod_nil]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun a _ => ?_
    push_cast
    field_simp

theorem val_rad (hU : gU (lineRow l) β ≠ 0) :
    val x (radS l) = rad (lineRow l) (lineExt l) β * gU (lineRow l) β := by
  simp only [radS, val_append, val_mul, val_fin, val_scale, hβ, val_vec l hβ, val_sol l hβ,
    val_det l hβ, rad, gF, dotProduct, List.map_nil, List.prod_nil]
  have h : ∑ i, ((lineExt l i ^ 2 : ℤ) : ℝ) * 1 * β i = ∑ i, β i * (lineExt l i : ℝ) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by
      push_cast
      ring
  rw [h, sub_mul, div_mul_cancel₀ _ hU]
  push_cast
  ring

end Word

/-! ### The numerator -/

/-- Eight times the coefficients of the Gaussian means. -/
theorem val_coeff (x : ℕ → ℝ) {C : Fin 9 → Fin 9 → Sparse} {M : Fin 9 → Sparse}
    {c : Fin 9 → Fin 9 → ℝ} {m : Fin 9 → ℝ} (hc : ∀ i j, val x (C i j) = 2 * c i j)
    (hm : ∀ i, val x (M i) = m i) (P : List (Fin 9 × Fin 9)) :
    val x (coeffS C M P).1 = 8 * pairCoeff c m P 0 ∧
      val x (coeffS C M P).2.1 = 8 * pairCoeff c m P 1 ∧
      val x (coeffS C M P).2.2.1 = 8 * pairCoeff c m P 2 ∧
      val x (coeffS C M P).2.2.2 = 8 * pairCoeff c m P 3 := by
  match P with
  | [] => simp [coeffS, pairCoeff, val_cons]
  | [p] =>
    simp only [coeffS, pairCoeff, val_scale, val_mul, hc, hm, val_nil, List.map_nil, List.prod_nil,
      Matrix.cons_val]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> ring
  | [p, q] =>
    simp only [coeffS, pairCoeff, freeS, linkS, linkFree, linkMean, val_append, val_scale, val_mul,
      hc, hm, val_nil, List.map_nil, List.prod_nil, Matrix.cons_val]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> ring
  | [p, q, s] =>
    simp only [coeffS, pairCoeff, freeS, linkS, chainS, circleS, linkFree, linkMean, chain, circle,
      val_append, val_scale, val_mul, hc, hm, List.map_nil, List.prod_nil,
      Matrix.cons_val]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> ring
  | _ :: _ :: _ :: _ :: _ => simp [coeffS, pairCoeff]

/-- The coefficients depend only on the covariances of different lines among the first six. -/
theorem pairCoeff_lines {c c' : Fin 9 → Fin 9 → ℝ} {m m' : Fin 9 → ℝ}
    (hc : ∀ i j : Fin 9, i < 6 → j < 6 → i ≠ j → c i j = c' i j)
    (hm : ∀ i : Fin 9, i < 6 → m i = m' i)
    {P : List (Fin 9 × Fin 9)} (hP : P.length ≤ 3) (hn : (P.flatMap fun p => [p.1, p.2]).Nodup)
    (h6 : ∀ p ∈ P, p.1 < 6 ∧ p.2 < 6) : pairCoeff c m P = pairCoeff c' m' P := by
  match P with
  | [] => rfl
  | [p] =>
    obtain ⟨a1, a2⟩ := h6 p (by simp)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nodup_cons,
      List.mem_singleton] at hn
    simp only [pairCoeff, hc _ _ a1 a2 hn.1, hm _ a1, hm _ a2]
  | [p, q] =>
    obtain ⟨a1, a2⟩ := h6 p (by simp)
    obtain ⟨b1, b2⟩ := h6 q (by simp)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    obtain ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34, -⟩ := hn
    simp only [pairCoeff, linkFree, linkMean, hc _ _ a1 a2 h12, hc _ _ a1 b1 h13, hc _ _ a1 b2 h14,
      hc _ _ a2 b1 h23, hc _ _ a2 b2 h24, hc _ _ b1 b2 h34, hm _ a1, hm _ a2, hm _ b1, hm _ b2]
  | [p, q, s] =>
    obtain ⟨a1, a2⟩ := h6 p (by simp)
    obtain ⟨b1, b2⟩ := h6 q (by simp)
    obtain ⟨d1, d2⟩ := h6 s (by simp)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    obtain ⟨⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩, ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56, -⟩ :=
      hn
    simp only [pairCoeff, linkFree, linkMean, chain, circle, hc _ _ a1 a2 h12, hc _ _ a1 b1 h13,
      hc _ _ a1 b2 h14, hc _ _ a1 d1 h15, hc _ _ a1 d2 h16, hc _ _ a2 b1 h23, hc _ _ a2 b2 h24,
      hc _ _ a2 d1 h25, hc _ _ a2 d2 h26, hc _ _ b1 b2 h34, hc _ _ b1 d1 h35, hc _ _ b1 d2 h36,
      hc _ _ b2 d1 h45, hc _ _ b2 d2 h46, hc _ _ d1 d2 h56, hc _ _ b1 a1 (Ne.symm h13),
      hc _ _ b2 a1 (Ne.symm h14), hc _ _ b1 a2 (Ne.symm h23), hc _ _ b2 a2 (Ne.symm h24),
      hc _ _ d1 a1 (Ne.symm h15), hc _ _ d2 a1 (Ne.symm h16), hc _ _ d1 a2 (Ne.symm h25),
      hc _ _ d2 a2 (Ne.symm h26), hc _ _ d1 b1 (Ne.symm h35), hc _ _ d1 b2 (Ne.symm h45),
      hc _ _ d2 b1 (Ne.symm h36), hc _ _ d2 b2 (Ne.symm h46), hm _ a1, hm _ a2, hm _ b1,
      hm _ b2, hm _ d1, hm _ d2]
  | _ :: _ :: _ :: _ :: _ => simp at hP; omega

/-- The second derivative of `expCurve`, without the exponential. -/
def second (r : ℝ) (q : Fin 4 → ℝ) (z : ℝ) : ℝ :=
  r ^ 2 * (q 0 + q 1 * z + q 2 * z ^ 2 + q 3 * z ^ 3) -
    2 * r * (q 1 + 2 * q 2 * z + 3 * q 3 * z ^ 2) + (2 * q 2 + 6 * q 3 * z)

theorem expCurve_second (r : ℝ) (q : Fin 4 → ℝ) (z : ℝ) :
    iteratedDeriv 2 (expCurve r q) z = Real.exp (-(z * r)) * second r q z := by
  have d1 : deriv (expCurve r q) = expDiff r q := funext fun z => (expCurve_deriv r q z).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, d1]
  refine HasDerivAt.deriv ?_
  have h1 : HasDerivAt (fun z : ℝ => Real.exp (-(z * r))) (Real.exp (-(z * r)) * (-(1 * r))) z :=
    ((hasDerivAt_id z).mul_const r).neg.exp
  have p1 := hasDerivAt_id z
  have p2 : HasDerivAt (fun z : ℝ => z ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
  have p3 : HasDerivAt (fun z : ℝ => z ^ 3) (3 * z ^ 2) z := by simpa using hasDerivAt_pow 3 z
  have h2 : HasDerivAt (fun z : ℝ => q 1 + 2 * q 2 * z + 3 * q 3 * z ^ 2 -
      r * (q 0 + q 1 * z + q 2 * z ^ 2 + q 3 * z ^ 3))
      (2 * q 2 * 1 + 3 * q 3 * (2 * z) - r * (q 1 * 1 + q 2 * (2 * z) + q 3 * (3 * z ^ 2))) z :=
    (((p1.const_mul (2 * q 2)).const_add (q 1)).add (p2.const_mul (3 * q 3))).sub
      ((((p1.const_mul (q 1)).const_add (q 0)).add (p2.const_mul (q 2))).add
        (p3.const_mul (q 3)) |>.const_mul r)
  refine (h1.mul h2).congr_deriv ?_
  rw [second]
  ring

theorem val_second (x : ℕ → ℝ) (r y : ℕ) (q : Sparse × Sparse × Sparse × Sparse) (k : Fin 4 → ℝ)
    (h : val x q.1 = 8 * k 0 ∧ val x q.2.1 = 8 * k 1 ∧ val x q.2.2.1 = 8 * k 2 ∧
      val x q.2.2.2 = 8 * k 3) : val x (secondS r y q) = 8 * second (x r) k (x y ^ 2) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  simp only [secondS, val_append, val_scale, h0, h1, h2, h3, second, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  push_cast
  ring

theorem second_sum (r z A : ℝ) (l : List (Letter 2)) (F : List (Fin 9 × Fin 9) → Fin 4 → ℝ) :
    second r (fun k => A * tableSum l fun P => F P k) z =
      A * tableSum l fun P => second r (F P) z := by
  unfold tableSum
  induction traceTable l with
  | nil => simp [second]
  | cons m L ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [mul_add, ← ih]
    simp only [second]
    ring

/-! ### Soundness -/

section Sound

variable {S : Data} {l : List (Letter 2)} {D : LinkData} {p : (ℝ × ℝ) × (Fin 6 → ℝ)} {y : ℝ}

theorem atom_val {c : ℤ × ℕ} {P : Sparse} (h : atomOK S c P = true) {U : ℝ} (hU : U ≠ 0)
    (hu : val (point (nine p y)) (ofPoly (S.p (S.tm 0).u)) = U) {v : ℝ}
    (hv : val (point (nine p y)) P = v * U) : (c.1 : ℝ) * atomVal S (nine p y) c.2 = v := by
  simp only [atomOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have h2 := val_eq h.2 (point (nine p y))
  rw [val_scale, hv, List.map_nil, List.prod_nil, mul_one] at h2
  rcases h.1 with h1 | h1
  · rw [h1] at h2 ⊢
    have h3 : v = 0 := by
      have h4 : v * U = 0 := by rw [← h2]; simp
      exact (mul_eq_zero.mp h4).resolve_right hU
    simp [h3]
  · rw [atomVal, h1, hu, ← mul_div_assoc, h2, mul_div_cancel_right₀ _ hU]

/-- **Term 0 of the table is the word, if the four checks succeed.** -/
theorem linkA_of_check (hl : l ∈ loopWords 2 0) (he : expOK S l D = true)
    (hmo : meanOK S l D = true) (hco : covOK S l D = true) (hno : numOK S l D = true) :
    LinkA S l := by
  intro p hp y hy
  have ht : ∀ i, 0 < (![p.1.1, p.1.2] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i
    · exact hp.1.1
    · exact hp.1.2
  have hU : gU (lineRow l) (lineParam ![p.1.1, p.1.2] p.2) ≠ 0 :=
    (posDef_word l ht hp.2).det_pos.ne'
  set t : Fin 2 → ℝ := ![p.1.1, p.1.2] with htd
  set β := lineParam t p.2 with hβ
  set U := gU (lineRow l) β with hUd
  set Y := atomVal S (nine p y) with hY
  have hv : ∀ i, val (point (nine p y)) (lineVar i) = β i := val_lineVar p y
  have hw : rad (lineRow l) (lineExt l) β = wordRate l t p.2 := rfl
  -- the exponent
  simp only [expOK, Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨hnu, hu⟩, hr⟩, hy1⟩, hy2⟩, hex⟩ := he
  have vu : val (point (nine p y)) (ofPoly (S.p (S.tm 0).u)) = U := by
    rw [val_eq hu, val_det l hv]
  have vr : Y D.rate = wordRate l t p.2 := by
    have := atom_val (p := p) (y := y) hr hU vu (val_rad l hv hU)
    rw [← hw, ← this]
    simp [hY]
  have vy : Y D.y = y := by
    rw [hY, atomVal, val_eq hy1, val_eq hy2]
    simp [val_cons, point, nine]
  -- the means and the covariances
  let c' : Fin 9 → Fin 9 → ℝ := fun i j =>
    if i < 6 ∧ j < 6 ∧ i ≠ j then cov (lineRow l) β i j else 0
  let m' : Fin 9 → ℝ := fun i => if i < 6 then mean (lineRow l) (lineExt l) β i else 0
  have hc (i j : Fin 9) : val Y (D.covVar i j) = 2 * c' i j := by
    simp only [covOK, List.all_eq_true] at hco
    have h := hco i (List.mem_finRange i) j (List.mem_finRange j)
    simp only [c', LinkData.covVar]
    split
    · next h1 =>
      rw [ite_eq_left h1] at h
      have := atom_val (p := p) (y := y) h hU vu (val_cov l hv hU i j)
      simpa [val_cons] using this
    · simp
  have hm (i : Fin 9) : val Y (D.meanVar i) = m' i := by
    simp only [meanOK, List.all_eq_true] at hmo
    have h := hmo i (List.mem_finRange i)
    simp only [m', LinkData.meanVar]
    split
    · next h1 =>
      rw [ite_eq_left h1] at h
      have := atom_val (p := p) (y := y) h hU vu (val_mean l hv hU i)
      simpa [val_cons] using this
    · simp
  -- the numerator
  have hn : val Y (ofNum (S.tm 0).num) = 8 * tableSum l fun P =>
      second (wordRate l t p.2)
        (pairCoeff (cov (lineRow l) β) (mean (lineRow l) (lineExt l) β) P) (y ^ 2) := by
    rw [← total_eq hno, val_total, tableSum, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun r hrow => ?_)
    obtain ⟨h1, h2, h3⟩ := (traceTable_spec l hl).2 r hrow
    have e : pairCoeff (cov (lineRow l) β) (mean (lineRow l) (lineExt l) β) r.2 =
        pairCoeff c' m' r.2 :=
      pairCoeff_lines (fun i j a b c => (ite_eq_left ⟨a, b, c⟩).symm)
        (fun i a => (ite_eq_left a).symm) h1 h2 h3
    rw [val_scale, val_second Y _ _ _ _ (val_coeff Y hc hm r.2), vr, vy, e, List.map_nil,
      List.prod_nil]
    ring
  -- the determinant and the exponent
  have hpow : ev (S.p (S.tm 0).u) (ThmR.ext (nine p y)) ^ (-(4 : ℂ) / 2) = ((U⁻¹ ^ 2 : ℝ) : ℂ) := by
    rw [ev_ofPoly, vu, show (-(4 : ℂ) / 2) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast]
    push_cast
    rw [zpow_neg, inv_pow]
    rfl
  have hexp : ((S.tm 0).ex.map fun e => ev (S.p e.1) (ThmR.ext (nine p y)) /
      ev (S.p e.2) (ThmR.ext (nine p y))).sum =
        ((∑ i, p.2 i + y ^ 2 * wordRate l t p.2 : ℝ) : ℂ) := by
    split at hex
    · next a b c d hT =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hex
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hex
      rw [hT]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ev_ofPoly]
      rw [val_eq h1, val_eq h2, val_eq h3, h4, vu, val_scale, val_rad l hv hU]
      have e8 : ((([8, 8] : List ℕ).map (point (nine p y))).prod) = y ^ 2 := by
        simp [point, nine, sq]
      have e1 : val (point (nine p y))
          [(1, [2]), (1, [3]), (1, [4]), (1, [5]), (1, [6]), (1, [7])] = ∑ i, p.2 i := by
        rw [Fin.sum_univ_six]
        simp [val_cons, point, nine]
        ring
      have e0 : val (point (nine p y)) [(1, [])] = 1 := by simp [val_cons]
      rw [e8, e1, e0, ← Complex.ofReal_div, ← Complex.ofReal_div, ← hUd, hw]
      rw [add_zero, ← Complex.ofReal_add, Int.cast_one]
      refine congrArg _ ?_
      field_simp
    · exact absurd hex (by simp)
  have hdens : (only S 0).dens 4 (nine p y) = ((val Y (ofNum (S.tm 0).num) * U⁻¹ ^ 2 *
      Real.exp (-(∑ i, p.2 i + y ^ 2 * wordRate l t p.2)) : ℝ) : ℂ) := by
    have e : (only S 0).dens 4 (nine p y) =
        (∏ i : Fin 9, (nine p y i : ℂ) ^ (S.nu.getD i 0 - 1)) *
          ([S.tm 0].map fun T => S.tval T 4 (ThmR.ext (nine p y))).sum := rfl
    have e1 : ∏ i : Fin 9, (nine p y i : ℂ) ^ (S.nu.getD i 0 - 1) = 1 := by
      rw [hnu]
      refine Finset.prod_eq_one fun i _ => ?_
      fin_cases i <;> simp
    rw [e, e1, one_mul, List.map_singleton, List.sum_singleton, Data.tval, num_atoms, hpow, hexp]
    push_cast
    rfl
  have hq : wordCoeff l t p.2 = fun k => U⁻¹ ^ 2 * Real.exp (-∑ i, p.2 i) * tableSum l fun P =>
      pairCoeff (cov (lineRow l) β) (mean (lineRow l) (lineExt l) β) P k := rfl
  rw [hdens, Complex.ofReal_re, hn, expCurve_second, hq,
    second_sum _ _ _ l (pairCoeff (cov (lineRow l) β) (mean (lineRow l) (lineExt l) β)), neg_add,
    Real.exp_add]
  ring

end Sound

end

end QED.FourLoop.QuenchedLoop.Electron
end
