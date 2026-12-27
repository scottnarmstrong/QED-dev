/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussLines
import QED.DimReg.DilAvg
import Mathlib.Tactic.Linarith

/-!
# Photons that split off have the value zero

If a nonempty set of photons has the same number `r` of lines in each base, then their loop momenta
separate from the others. A dilation of the parameters of these photons multiplies the determinant
by `t ^ r` and does not change the exponent. So the density of a label is a finite sum of parts
that are homogeneous of the degrees `z - r d / 2`, with integers `z`, and its value is `0` for
irrational `d`.

* `hasVal_zero_of_hom`: a finite sum of such parts has the value `0`;
* `isVal_zero_of_not_nonSplit`: **the value `0`** of all labels if `NonSplit` fails;
* `OnShell.valued`: with the condition on the signs each label has a value, in both cases.
-/

@[expose] public section

open Matrix Finset MvPolynomial MeasureTheory QED.DimReg.Sector QED.DimReg.LineCont
open QED.DimReg.DilVal QED.DimReg.ThreeLoop QED.DimReg.LineCone
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.GaussForm

variable {L K N M : ℕ} {E : GaussForm L K} {g : Fin N ↪ Fin K} {u : Fin N → Fin (L + 1) → ℝ}
  {d s : ℝ}

/-! ### Homogeneous parts -/

/-- The weights of the dilation of the variables in `S`. -/
def indS (S : Finset (Fin N)) (i : Fin N) : ℤ := if i ∈ S then 1 else 0

/-- The dilation of the variables in `S`. -/
noncomputable def scaleS (S : Finset (Fin N)) (t : ℝ) (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  t ^ indS S i * x i

theorem scaleS_mem (S : Finset (Fin N)) {t : ℝ} (ht : 0 < t) {x : Fin N → ℝ}
    (hx : x ∈ orth (Fin N)) : scaleS S t x ∈ orth (Fin N) := (scale_mem_orth (indS S) ht).2 hx

/-- A part of the degree `p` in the variables of `S`. -/
def HomS (S : Finset (Fin N)) (p : ℝ) (f : (Fin N → ℝ) → ℂ) : Prop :=
  ∀ x ∈ orth (Fin N), ∀ t : ℝ, 0 < t → f (scaleS S t x) = ((t ^ p : ℝ) : ℂ) * f x

theorem app_eq_zero (A : List (Dil (Fin N))) {f : (Fin N → ℝ) → ℂ}
    (h : ∀ x ∈ orth (Fin N), f x = 0) : ∀ x ∈ orth (Fin N), app A f x = 0 := fun x hx => by
  have h1 : app A f x = app A (fun x => 0 * f x) x :=
    app_congr A (fun x hx => by rw [h x hx, zero_mul]) x hx
  exact h1.trans ((congrFun (app_const_mul A 0 f) x).trans (zero_mul _))

/-- **A finite sum of homogeneous parts of degrees `z - r d / 2` has the value `0`.** -/
theorem hasVal_zero_of_hom (hd : Irr d) {S : Finset (Fin N)} {r : ℕ} (hr : r ≠ 0)
    (T : List (ℤ × ((Fin N → ℝ) → ℂ))) (hT : ∀ e ∈ T, HomS S (e.1 - r * (d / 2)) e.2)
    {f : (Fin N → ℝ) → ℂ} (hf : ∀ x ∈ orth (Fin N), f x = (T.map fun e => e.2 x).sum) :
    HasVal f 0 := by
  let c (z : ℤ) : ℂ := (((2 : ℝ) ^ ((z : ℝ) - r * (d / 2) + (∑ i, indS S i : ℤ)) : ℝ) : ℂ)
  have hc (z : ℤ) : c z ≠ 1 := fun h => by
    have h1 : (2 : ℝ) ^ ((z : ℝ) - r * (d / 2) + (∑ i, indS S i : ℤ)) = 1 :=
      Complex.ofReal_injective (h.trans Complex.ofReal_one.symm)
    have h2 := congrArg Real.log h1
    rw [Real.log_rpow two_pos, Real.log_one] at h2
    have h3 := (mul_eq_zero.1 h2).resolve_right (Real.log_pos one_lt_two).ne'
    have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr
    have h4 : d = 2 * (z + (∑ i, indS S i : ℤ)) / r := by
      field_simp
      linarith
    refine hd (2 * (z + (∑ i, indS S i : ℤ)) / r) ?_
    rw [h4]
    push_cast
    rfl
  let D (z : ℤ) : Dil (Fin N) := ⟨indS S, 2, c z, two_pos, hc z⟩
  have h1 (T : List (ℤ × ((Fin N → ℝ) → ℂ))) (hT : ∀ e ∈ T, HomS S (e.1 - r * (d / 2)) e.2) :
      ∀ x ∈ orth (Fin N), app (T.map fun e => D e.1) (fun x => (T.map fun e => e.2 x).sum) x =
        0 := by
    induction T with
    | nil => exact fun x _ => by simp [app]
    | cons e T ih =>
      set A := T.map fun e => D e.1
      have h2 : ∀ x ∈ orth (Fin N), app [D e.1] e.2 x = 0 := fun x hx => by
        have h3 := hT e List.mem_cons_self x hx 2 two_pos
        have h4 : (2 : ℂ) ^ (∑ i, indS S i) * ((2 : ℝ) ^ ((e.1 : ℝ) - r * (d / 2)) : ℝ) =
            c e.1 := by
          simp only [c]
          rw [Real.rpow_add two_pos, Real.rpow_intCast]
          push_cast
          ring
        change ((2 : ℝ) : ℂ) ^ (∑ i, indS S i) * e.2 (scaleS S 2 x) - c e.1 * e.2 x = 0
        rw [h3, ← h4]
        push_cast
        ring
      intro x hx
      have h3 : app (D e.1 :: A) (fun x => e.2 x + (T.map fun e => e.2 x).sum) x =
          app A (app [D e.1] e.2) x +
            app [D e.1] (app A fun x => (T.map fun e => e.2 x).sum) x := by
        rw [app_comm A]
        have h4 := congrFun (app_add (D e.1 :: A) e.2 fun x => (T.map fun e => e.2 x).sum) x
        exact h4
      simp only [List.map_cons, List.sum_cons]
      refine h3.trans ?_
      rw [app_eq_zero A h2 x hx, app_eq_zero [D e.1]
        (ih fun e he => hT e (List.mem_cons_of_mem _ he)) x hx, add_zero]
  have h2 : ∀ x ∈ orth (Fin N), app (T.map fun e => D e.1) f x = 0 := fun x hx =>
    (app_congr _ hf x hx).trans (h1 T hT x hx)
  refine ⟨T.map fun e => D e.1, ?_, ?_⟩
  · exact (integrableOn_zero (μ := volume) (s := orth (Fin N)) (ε' := ℂ)).congr_fun
      (fun x hx => (h2 x hx).symm) measurableSet_orth
  · rw [mul_zero, setIntegral_congr_fun measurableSet_orth h2, integral_zero]

/-! ### The dilation of the two polynomials -/

theorem prod_scaleS (S : Finset (Fin N)) (t : ℝ) (x : Fin N → ℝ) (q : Fin M → Fin N) :
    ∏ k, scaleS S t x (q k) = t ^ cnt q S * ∏ k, x (q k) := by
  simp only [scaleS, prod_mul_distrib]
  rw [cnt_eq_sum, ← prod_pow_eq_pow_sum]
  congr 1
  refine prod_congr rfl fun k _ => ?_
  by_cases h : q k ∈ S <;> simp [indS, h]

theorem det_scaleS (A : Fin N → Fin M → ℝ) {S : Finset (Fin N)} {r : ℕ}
    (h : ∀ q : Fin M → Fin N, (of fun k => A (q k)).det ≠ 0 → cnt q S = r) (t : ℝ)
    (x : Fin N → ℝ) : (∑ i, scaleS S t x i • vecMulVec (A i) (A i)).det =
      t ^ r * (∑ i, x i • vecMulVec (A i) (A i)).det := by
  have h1 : (M.factorial : ℝ) ≠ 0 := by positivity
  rw [← mul_right_inj' h1, mul_left_comm, factorial_mul_det, factorial_mul_det, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [prod_scaleS]
  by_cases hq : (of fun k => A (q k)).det = 0
  · rw [hq]
    ring
  · rw [h q hq]
    ring

theorem cnt_of_det_ne_zero {S : Finset (Fin N)} {r : ℕ} (hS : ∀ i ∈ S, u i (Fin.last L) = 0)
    (h : ∀ b, IsBase (loopPart u) b → cnt b S = r) {q : Fin (L + 1) → Fin N}
    (hq : (of fun k => u (q k)).det ≠ 0) : cnt q S = r := by
  rw [det_eq_sum_minor] at hq
  obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero hq
  have h1 : IsBase (loopPart u) (q ∘ j.succAbove) := right_ne_zero_of_mul hj
  have h2 : q j ∉ S := fun h' => hj (by rw [hS _ h']; ring)
  rw [cnt_succAbove q j, ite_eq_right h2, zero_add, h _ h1]

/-! ### The value zero -/

/-- **Photons that split off give the value `0`**: `S` is a set of photons with the same number
`r ≠ 0` of lines in each base. The lines outside `S` are arbitrary. -/
theorem isVal_zero_of_split (hd : Irr d) (hE : ∀ h, (E.B h).IsSymm)
    (hB : ∀ i, E.B (g i) = vecMulVec (u i) (u i)) (h0 : ∃ b, IsBase (loopPart u) b)
    {S : Finset (Fin N)} (hS : ∀ i ∈ S, u i (Fin.last L) = 0 ∧ E.m (g i) = 0) {r : ℕ} (hr : r ≠ 0)
    (h : ∀ b, IsBase (loopPart u) b → cnt b S = r) (n : Fin K → ℤ) : E.IsVal g d s n 0 := by
  intro k _
  have hU (x : Fin N → ℝ) (hx : x ∈ orth (Fin N)) :
      0 < eval (mellinZeroExtend g x) E.polyU := by
    rw [eval_polyU]
    exact det_loopBlock_pos hB h0 (mem_orth.1 hx)
  have hUt (t : ℝ) (x : Fin N → ℝ) : eval (mellinZeroExtend g (scaleS S t x)) E.polyU =
      t ^ r * eval (mellinZeroExtend g x) E.polyU := by
    rw [eval_polyU, eval_polyU, loopBlock_Q_extend hB, loopBlock_Q_extend hB]
    exact det_scaleS _ (fun q hq => h q hq) t x
  have hVt (t : ℝ) (x : Fin N → ℝ) : eval (mellinZeroExtend g (scaleS S t x)) E.polyV =
      t ^ r * eval (mellinZeroExtend g x) E.polyV := by
    simp only [eval_polyV, Q_extend, hB]
    exact det_scaleS _ (fun q hq => cnt_of_det_ne_zero (fun i hi => (hS i hi).1) h hq) t x
  have hexpo (t : ℝ) (ht : 0 < t) (x : Fin N → ℝ) :
      E.expo s (mellinZeroExtend g (scaleS S t x)) = E.expo s (mellinZeroExtend g x) := by
    rw [expo, expo, hUt, hVt, mul_div_mul_left _ _ (pow_pos ht r).ne', sum_extend_mul,
      sum_extend_mul]
    have h1 : ∑ i, scaleS S t x i * E.m (g i) = ∑ i, x i * E.m (g i) :=
      sum_congr rfl fun i _ => ?_
    · rw [h1]
    by_cases hi : i ∈ S
    · rw [(hS i hi).2, mul_zero, mul_zero]
    · simp [scaleS, indS, hi]
  -- a product of integer powers
  have hprod (p : Fin N → ℤ) (t : ℝ) (ht : 0 < t) (x : Fin N → ℝ) :
      ∏ i, (scaleS S t x i : ℂ) ^ p i = (t : ℂ) ^ (∑ i ∈ S, p i) * ∏ i, (x i : ℂ) ^ p i := by
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
    have h1 : (t : ℂ) ^ (∑ i ∈ S, p i) = ∏ i, (t : ℂ) ^ (indS S i * p i) := by
      have h2 (T : Finset (Fin N)) (f : Fin N → ℤ) : (t : ℂ) ^ (∑ i ∈ T, f i) =
          ∏ i ∈ T, (t : ℂ) ^ f i := by
        classical
        induction T using Finset.induction_on with
        | empty => simp
        | insert a T ha ih => rw [sum_insert ha, prod_insert ha, zpow_add₀ ht', ih]
      rw [← h2]
      congr 1
      simp [indS, sum_ite_mem]
    rw [h1, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    simp only [scaleS]
    push_cast
    rw [mul_zpow, zpow_mul]
  let W (x : Fin N → ℝ) : ℂ :=
    ∏ i, (x i : ℂ) ^ (n (g i) + k (g i) - 1) * (Complex.Gamma (n (g i) + k (g i)))⁻¹
  let z₀ : ℤ := ∑ i ∈ S, (n (g i) + k (g i) - 1)
  have hW (t : ℝ) (ht : 0 < t) (x : Fin N → ℝ) : W (scaleS S t x) = (t : ℂ) ^ z₀ * W x := by
    simp only [W, prod_mul_distrib]
    rw [hprod _ t ht, mul_assoc]
  -- one term
  have hterm (q : MvPolynomial (Fin K) ℝ) (A : ℕ) : ∃ T : List (ℤ × ((Fin N → ℝ) → ℂ)),
      (∀ e ∈ T, HomS S (e.1 - r * (d / 2)) e.2) ∧ ∀ x ∈ orth (Fin N),
        W x * ((eval (mellinZeroExtend g x) q *
          eval (mellinZeroExtend g x) E.polyU ^ (-(d / 2) - A) *
            E.expo s (mellinZeroExtend g x) : ℝ) : ℂ) = (T.map fun e => e.2 x).sum := by
    induction q using MvPolynomial.induction_on' with
    | add q r hq hr =>
      obtain ⟨T, hT, h1⟩ := hq
      obtain ⟨T', hT', h1'⟩ := hr
      refine ⟨T ++ T', fun e he => (List.mem_append.1 he).elim (hT e) (hT' e), fun x hx => ?_⟩
      rw [List.map_append, List.sum_append, ← h1 x hx, ← h1' x hx, map_add]
      push_cast
      ring
    | monomial α c =>
      refine ⟨[(z₀ + ∑ i ∈ S, (α (g i) : ℤ) - r * A, _)], ?_, fun x _ => by
        rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]⟩
      intro e he
      rw [List.mem_singleton] at he
      subst he
      intro x hx t ht
      have h1 (x : Fin N → ℝ) : eval (mellinZeroExtend g x) (monomial α c) =
          c * if ∀ b ∉ Set.range g, α b = 0 then ∏ i, x i ^ α (g i) else 0 := by
        rw [eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
          prod_pow_mellinZeroExtend g x fun b => α b]
      have h2 : eval (mellinZeroExtend g (scaleS S t x)) (monomial α c) =
          t ^ (∑ i ∈ S, (α (g i) : ℤ)) * eval (mellinZeroExtend g x) (monomial α c) := by
        have h3 : ∏ i, scaleS S t x i ^ α (g i) =
            t ^ (∑ i ∈ S, (α (g i) : ℤ)) * ∏ i, x i ^ α (g i) := by
          have h4 := hprod (fun i => (α (g i) : ℤ)) t ht x
          simp only [zpow_natCast] at h4
          exact_mod_cast h4
        rw [h1, h1, h3]
        split <;> ring
      have hp := pow_pos ht r
      have h5 : t ^ (((z₀ + ∑ i ∈ S, (α (g i) : ℤ) - r * A : ℤ) : ℝ) - r * (d / 2)) =
          t ^ z₀ * t ^ (∑ i ∈ S, (α (g i) : ℤ)) * (t ^ r) ^ (-(d / 2) - A) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_intCast, ← Real.rpow_intCast,
          ← Real.rpow_add ht, ← Real.rpow_add ht]
        congr 1
        push_cast
        ring
      simp only []
      rw [hW t ht, h2, hUt, hexpo t ht, Real.mul_rpow hp.le (hU x hx).le, h5]
      push_cast
      ring
  obtain ⟨l, h1, -⟩ := E.exists_rep d s hE k
  have hl (l : List (MvPolynomial (Fin K) ℝ × ℕ)) : ∃ T : List (ℤ × ((Fin N → ℝ) → ℂ)),
      (∀ e ∈ T, HomS S (e.1 - r * (d / 2)) e.2) ∧ ∀ x ∈ orth (Fin N),
        W x * (E.rep d s l (mellinZeroExtend g x) : ℂ) = (T.map fun e => e.2 x).sum := by
    induction l with
    | nil => exact ⟨[], by simp, fun x _ => by simp [rep]⟩
    | cons e l ih =>
      obtain ⟨T, hT, h2⟩ := ih
      obtain ⟨T', hT', h2'⟩ := hterm e.1 e.2
      refine ⟨T' ++ T, fun e he => (List.mem_append.1 he).elim (hT' e) (hT e), fun x hx => ?_⟩
      rw [List.map_append, List.sum_append, ← h2 x hx, ← h2' x hx]
      simp only [rep, List.map_cons, List.sum_cons]
      push_cast
      ring
  obtain ⟨T, hT, h2⟩ := hl l
  refine hasVal_zero_of_hom hd hr T hT fun x hx => ?_
  rw [← h2 x hx, dens, h1 _ (hU x hx)]

/-- **The value `0` in the excluded case**: if `NonSplit` fails, then each label has the value `0`.
There is no condition on the signs. -/
theorem isVal_zero_of_not_nonSplit (hd : Irr d) (h : OnShell u fun i => E.m (g i))
    (hE : ∀ h, (E.B h).IsSymm) (hB : ∀ i, E.B (g i) = vecMulVec (u i) (u i))
    (h0 : ∃ b, IsBase (loopPart u) b)
    (hn : ¬ NonSplit (loopPart u) (IsHeavy u fun i => E.m (g i)) (IsElectron u))
    (n : Fin K → ℤ) : E.IsVal g d s n 0 := by
  rw [NonSplit] at hn
  push Not at hn
  obtain ⟨S, ⟨i, hi⟩, hS, h1⟩ := hn
  obtain ⟨b, hb⟩ := h0
  obtain ⟨b', k, hb', hk⟩ := hb.exists_mem (h.loop i)
  have hr : 1 ≤ cnt b' S := one_le_cnt (k := k) (by rwa [hk])
  refine isVal_zero_of_split hd hE hB ⟨b, hb⟩ (S := S) (r := cnt b' S) (fun j hj => ?_)
    (Nat.one_le_iff_ne_zero.1 hr) (fun c hc => le_antisymm (h1 _ _ hb' hc)
      (h1 _ _ hc hb')) n
  have h2 : u j (Fin.last L) = 0 := not_not.1 (hS j hj).2
  exact ⟨h2, le_antisymm (not_lt.1 fun h3 => (hS j hj).1 ⟨h2, h3⟩) (h.mass_nonneg j)⟩

/-- **Each label of lines on the mass shell has a value**, for irrational `d` and with any
numerators, if the condition on the signs holds and the lines span the loop momenta. -/
theorem _root_.QED.DimReg.LineCone.OnShell.valued (hd : Irr d) (h : OnShell u fun i => E.m (g i))
    (hs : Signs u fun i => E.m (g i)) (hE : ∀ h, (E.B h).IsSymm)
    (hB : ∀ i, E.B (g i) = vecMulVec (u i) (u i)) (h0 : ∃ b, IsBase (loopPart u) b) :
    E.Valued g d (-1) := by
  by_cases hn : NonSplit (loopPart u) (IsHeavy u fun i => E.m (g i)) (IsElectron u)
  · exact (h.family hs hE hB h0 hn).valued (h.lines hE hB h0 (-1)) hd
  · exact fun n _ => ⟨0, isVal_zero_of_not_nonSplit hd h hE hB h0 hn n⟩

end QED.DimReg.GaussForm

end
