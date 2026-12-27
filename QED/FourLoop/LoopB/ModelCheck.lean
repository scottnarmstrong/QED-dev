/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.BaseMean
public import QED.DimReg.LineCheck
public import QED.FourLoop.LoopB.ModelWeights

/-!
# Group IV(b): a certificate for the convergence of a product of powers

A product of functions of the lines is integrable if its exponents are a mean of bases of the lines.
A certificate is a list of pairs `(m, b)`: the base `b` has the weight `m / D`. The exponent of a
line `h` is `count l h / D`.

* `Case`: the powers of a product, and whether the photons `1` and `3` have small or large momenta;
* `Case.fac`: the factors of the lines;
* `Case.Ok`: the finite condition on the exponents, which is decidable;
* `integrable_case`: **a product with a certificate is integrable**.
-/

@[expose] public section

open MeasureTheory QED.DimReg

namespace QED.FourLoop.LoopB.Link

/-- A product of powers. The numbers `a`, `b` are the powers of the two outer momenta in the
numerator, `u` the powers of the lines `6, …, 11`; the photon `3` is there if `ph` holds. The
photons `1` and `3` have small momenta if `r` and `s` hold. -/
structure Case where
  /-- The power of `k₀` in the numerator. -/
  a : ℕ
  /-- The power of `k₁` in the numerator. -/
  b : ℕ
  /-- Whether the photon `3` is there. -/
  ph : Bool
  /-- The powers of the massive lines. -/
  u : Fin 6 → ℕ
  /-- Whether the momentum of the photon `1` is small. -/
  r : Bool
  /-- Whether the momentum of the photon `3` is small. -/
  s : Bool

/-- The factors of the lines. The lines `4` and `5` are contained in the lines `0` and `2`. -/
noncomputable def Case.fac (e : (Fin 4 → ℝ) → ℝ) (c : Case) : Fin 12 → (Fin 4 → ℝ) → ℝ :=
  Fin.append (m := 6) (n := 6) ![outerFac e c.a, photFac c.r 0, outerFac e c.b,
    if c.ph then photFac c.s slack else fun _ => 1, fun _ => 1, fun _ => 1] fun i => loopFac (c.u i)

/-- The weight of the bases that contain the line `h`. -/
def count (l : List (ℕ × (Fin 4 → Fin 12))) (h : Fin 12) : ℕ :=
  (l.map fun p => if p.2 0 = h ∨ p.2 1 = h ∨ p.2 2 = h ∨ p.2 3 = h then p.1 else 0).sum

/-- The common denominator of the certificates. -/
def den : ℕ := 17

/-- The condition on the exponent `t / den` of an outer photon with its electron. -/
def OuterOk (n t : ℕ) : Prop :=
  n ≤ 3 ∧ 3 * den < 4 * t + n * den ∧ 4 * den < 5 * t + n * den ∧
    400 * t + (100 * n + 1) * den < 400 * den

/-- The condition for a photon with small or large momenta. -/
def PhotOk (small : Bool) (t : ℕ) : Prop :=
  if small then den < 2 * t else 0 < t ∧ 400 * t < 199 * den

/-- The condition for a massive line with the power `u`. -/
def LoopOk (u t : ℕ) : Prop := t = 0 ∨ 400 * t + den < 100 * u * den

instance (n t : ℕ) : Decidable (OuterOk n t) := by unfold OuterOk; infer_instance

instance (b : Bool) (t : ℕ) : Decidable (PhotOk b t) := by unfold PhotOk; infer_instance

instance (u t : ℕ) : Decidable (LoopOk u t) := by unfold LoopOk; infer_instance

/-- **The condition on the exponents** `t h / den` of the lines. -/
def Case.Ok (c : Case) (t : Fin 12 → ℕ) : Prop :=
  (∀ i : Fin 6, LoopOk (c.u i) (t (Fin.natAdd 6 i))) ∧ OuterOk c.a (t 0) ∧ OuterOk c.b (t 2) ∧
    (t 1 = 0 ∧ c.r = false ∨ PhotOk c.r (t 1)) ∧
      (if c.ph then PhotOk c.s (t 3) else t 3 = 0) ∧ t 4 = 0 ∧ t 5 = 0

instance (c : Case) (t : Fin 12 → ℕ) : Decidable (c.Ok t) := by
  unfold Case.Ok
  infer_instance

theorem den_pos : (0 : ℝ) < den := by norm_num [den]

theorem OuterOk.pos {n t : ℕ} (h : OuterOk n t) : 0 < t := by
  obtain ⟨h1, h2, -⟩ := h
  have h3 : n * den ≤ 3 * den := Nat.mul_le_mul_right _ h1
  omega

theorem PhotOk.pos {b : Bool} {t : ℕ} (h : PhotOk b t) : 0 < t := by
  cases b
  · exact h.1
  · have h1 : den < 2 * t := h
    omega

/-- The real exponent is between two rational bounds. -/
theorem outer_real {n t : ℕ} (h : OuterOk n t) :
    need n < (t : ℝ) / den ∧ (t : ℝ) / den < (4 - n - slack) / 4 := by
  obtain ⟨-, h1, h2, h3⟩ := h
  have h1' : (3 * den : ℝ) < 4 * t + n * den := by exact_mod_cast h1
  have h2' : (4 * den : ℝ) < 5 * t + n * den := by exact_mod_cast h2
  have h3' : (400 * t + (100 * n + 1) * den : ℝ) < 400 * den := by exact_mod_cast h3
  have h0 := den_pos
  refine ⟨max_lt ?_ ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by norm_num) h0]
    linarith
  · rw [div_lt_div_iff₀ (by norm_num) h0]
    linarith
  · rw [div_lt_div_iff₀ h0 (by norm_num), slack]
    linarith

/-- The powers of a photon factor. -/
theorem phot_real {b : Bool} {t : ℕ} {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ slack) (h : PhotOk b t) :
    Integrable fun v => photFac b s v ^ ((t : ℝ) / den)⁻¹ := by
  have h0 := den_pos
  cases b
  · obtain ⟨h1, h2⟩ : 0 < t ∧ 400 * t < 199 * den := h
    have h1' : (0 : ℝ) < t := by exact_mod_cast h1
    have h2' : (400 * t : ℝ) < 199 * den := by exact_mod_cast h2
    refine integrable_photFac_large (by positivity) ((div_lt_iff₀ h0).2 ?_)
    rw [slack] at hs'
    nlinarith
  · have h1 : den < 2 * t := h
    have h1' : (den : ℝ) < 2 * t := by exact_mod_cast h1
    refine integrable_photFac_small hs ((lt_div_iff₀ h0).2 ?_)
    linarith

theorem Case.measurable_fac {e : (Fin 4 → ℝ) → ℝ} (he : ElecWeight e) (c : Case) (h : Fin 12) :
    Measurable (c.fac e h) := by
  unfold Case.fac
  refine Fin.addCases (m := 6) (n := 6) (fun i => ?_) (fun i => ?_) h
  · rw [Fin.append_left]
    fin_cases i
    · exact measurable_outerFac he _
    · exact measurable_photFac _ _
    · exact measurable_outerFac he _
    · change Measurable (if c.ph then photFac c.s slack else fun _ => 1)
      split_ifs
      · exact measurable_photFac _ _
      · exact measurable_const
    · exact measurable_const
    · exact measurable_const
  · rw [Fin.append_right]
    exact measurable_loopFac _

theorem Case.fac_nonneg {e : (Fin 4 → ℝ) → ℝ} (he : ElecWeight e) (c : Case) (h : Fin 12)
    (v : Fin 4 → ℝ) : 0 ≤ c.fac e h v := by
  unfold Case.fac
  refine Fin.addCases (m := 6) (n := 6) (fun i => ?_) (fun i => ?_) h
  · rw [Fin.append_left]
    fin_cases i
    · exact outerFac_nonneg he _ v
    · exact photFac_nonneg _ _ v
    · exact outerFac_nonneg he _ v
    · change 0 ≤ (if c.ph then photFac c.s slack else fun _ => 1) v
      split_ifs
      · exact photFac_nonneg _ _ v
      · exact zero_le_one
    · exact zero_le_one
    · exact zero_le_one
  · rw [Fin.append_right]
    exact loopFac_nonneg _ v

/-- The powers of the factors are integrable, or the exponent is zero and the factor is at most
`1`. -/
theorem Case.Ok.line {e : (Fin 4 → ℝ) → ℝ} (he : ElecWeight e) {c : Case}
    {t : Fin 12 → ℕ} (hc : c.Ok t) (h : Fin 12) :
    (0 < t h ∧ Integrable fun v => c.fac e h v ^ ((t h : ℝ) / den)⁻¹) ∨
      t h = 0 ∧ ∀ v, c.fac e h v ≤ 1 := by
  obtain ⟨h6, h0, h2, h1, h3, h4, h5⟩ := hc
  have hs : 0 ≤ slack := by norm_num [slack]
  unfold Case.fac
  refine Fin.addCases (m := 6) (n := 6) (fun i => ?_) (fun i => ?_) h
  · rw [Fin.append_left]
    fin_cases i
    · exact .inl ⟨h0.pos, integrable_outerFac he h0.1 (outer_real h0).1 (outer_real h0).2⟩
    · rcases h1 with ⟨h1, h7⟩ | h1
      · refine .inr ⟨h1, fun v => ?_⟩
        change photFac c.r 0 v ≤ 1
        rw [h7]
        exact photFac_large_le_one v
      · exact .inl ⟨h1.pos, phot_real le_rfl hs h1⟩
    · exact .inl ⟨h2.pos, integrable_outerFac he h2.1 (outer_real h2).1 (outer_real h2).2⟩
    · by_cases h7 : c.ph
      · rw [ite_eq_left h7] at h3
        refine .inl ⟨h3.pos, ?_⟩
        change Integrable fun v => (if c.ph then photFac c.s slack else fun _ => 1) v ^
          ((t 3 : ℝ) / den)⁻¹
        rw [ite_eq_left h7]
        exact phot_real hs le_rfl h3
      · rw [ite_eq_right h7] at h3
        refine .inr ⟨h3, fun v => ?_⟩
        change (if c.ph then photFac c.s slack else fun _ => 1) v ≤ 1
        rw [ite_eq_right h7]
    · exact .inr ⟨h4, fun _ => le_rfl⟩
    · exact .inr ⟨h5, fun _ => le_rfl⟩
  · rw [Fin.append_right]
    rcases h6 i with h7 | h7
    · exact .inr ⟨h7, loopFac_le_one _⟩
    by_cases h8 : t (Fin.natAdd 6 i) = 0
    · exact .inr ⟨h8, loopFac_le_one _⟩
    refine .inl ⟨Nat.pos_of_ne_zero h8, ?_⟩
    have h9 : c.u i ≠ 0 := by
      intro h9
      rw [h9] at h7
      omega
    have h7' : (400 * t (Fin.natAdd 6 i) + den : ℝ) < 100 * c.u i * den := by
      exact_mod_cast h7
    have hp : (0 : ℝ) < t (Fin.natAdd 6 i) := by
      exact_mod_cast Nat.pos_of_ne_zero h8
    refine integrable_loopFac h9 (div_pos hp den_pos) ((div_lt_iff₀ den_pos).2 ?_)
    rw [slack]
    linarith

/-! ### The bases -/

/-- The lines `b` are a base, by a determinant of integers. -/
theorem isBase_of_det {E : Fin 3} {b : Fin 4 → Fin 12}
    (h : LineCone.detL 4 (List.ofFn fun i => List.ofFn fun j : Fin 4 =>
      lineCoef E (b i) j.castSucc) ≠ 0) :
    LineCone.IsBase (fun h (i : Fin 4) => (lineCoef E h i.castSucc : ℝ)) b := by
  let A : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => lineCoef E (b i) j.castSucc
  have h1 : A.det ≠ 0 := fun h2 => h ((LineCone.detL_eq 4 A).trans h2)
  have h2 : ((A.det : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 h1
  rw [Int.cast_det] at h2
  exact h2

theorem cast_sum_div {α : Type*} (f : α → ℕ) (l : List α) :
    ((l.map f).sum : ℝ) / den = (l.map fun p => (f p : ℝ) / den).sum := by
  induction l with
  | nil => simp
  | cons p l ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ← ih,
      Nat.cast_add, add_div]

theorem sum_count (l : List (ℕ × (Fin 4 → Fin 12))) (hl : ∀ p ∈ l, Function.Injective p.2)
    (h : Fin 12) : (count l h : ℝ) / den =
      ∑ j : Fin l.length, ∑ a, if (l.get j).2 a = h then ((l.get j).1 : ℝ) / den else 0 := by
  have h1 (p) (hp : p ∈ l) :
      ((if p.2 0 = h ∨ p.2 1 = h ∨ p.2 2 = h ∨ p.2 3 = h then p.1 else 0 : ℕ) : ℝ) / den =
        ∑ a, if p.2 a = h then (p.1 : ℝ) / den else 0 := by
    by_cases h2 : ∃ a, p.2 a = h
    · obtain ⟨a, ha⟩ := h2
      have h3 : p.2 0 = h ∨ p.2 1 = h ∨ p.2 2 = h ∨ p.2 3 = h := by
        fin_cases a <;> simp_all
      rw [ite_eq_left h3, Finset.sum_eq_single a (fun b _ hb => ite_eq_right fun h4 =>
        hb (hl p hp (h4.trans ha.symm))) (by simp), ite_eq_left ha]
    · push Not at h2
      simp [h2]
  have h2 := Fin.sum_univ_fun_getElem l fun p => ∑ a, if p.2 a = h then (p.1 : ℝ) / den else 0
  refine Eq.trans ?_ h2.symm
  rw [count, cast_sum_div]
  exact congrArg List.sum (List.map_congr_left h1)

/-- **A product with a certificate is integrable.** -/
theorem integrable_case {e : (Fin 4 → ℝ) → ℝ} (he : ElecWeight e) {E : Fin 3} {c : Case}
    {l : List (ℕ × (Fin 4 → Fin 12))} (hl : (l.map Prod.fst).sum = den) (hc : c.Ok (count l))
    (hb : ∀ p ∈ l, LineCone.IsBase (fun h (i : Fin 4) => (lineCoef E h i.castSucc : ℝ)) p.2) :
    Integrable fun k => ∏ h, c.fac e h (lineMom E h k) := by
  have hinj : ∀ p ∈ l, Function.Injective p.2 := fun p hp a a' ha => by
    by_contra hne
    exact hb p hp (Matrix.det_zero_of_row_eq hne (by funext i; simp [ha]))
  refine integrable_prod_of_bases (fun h (i : Fin 4) => (lineCoef E h i.castSucc : ℝ))
    (fun j : Fin l.length => (l.get j).2) (fun j => hb _ (l.get_mem j))
    (fun j => ((l.get j).1 : ℝ) / den) (fun j => div_nonneg (Nat.cast_nonneg _) den_pos.le) ?_
    (g := c.fac e) (c.measurable_fac he) (c.fac_nonneg he) (sum_count l hinj) ?_ ?_
  · refine (Fin.sum_univ_fun_getElem l fun p => (p.1 : ℝ) / den).trans ?_
    rw [← cast_sum_div Prod.fst, hl, div_self den_pos.ne']
  · intro h h1
    refine ((hc.line he h).resolve_right fun h2 => ?_).2
    rw [h2.1] at h1
    simp at h1
  · intro h h1
    refine ((hc.line he h).resolve_left fun h2 => ?_).2
    have h3 : (0 : ℝ) < count l h := by exact_mod_cast h2.1
    exact (div_pos h3 den_pos).ne' h1

end QED.FourLoop.LoopB.Link

end
