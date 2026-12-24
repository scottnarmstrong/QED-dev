/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEPCSize
public import QED.ThreeLoopE.SetEPCCount
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One term, or the difference of two terms, in one chart

This file is independent of the family. A `PTerm` is a graph with its external momenta, its damped
lines and a numerator; `PTerm.val` is its density without the powers of the line parameters.

* `single_le`: a term whose monomials satisfy the ray conditions `PCond` is bounded by the majorant;
* `diff_le`: the same for the difference of two terms, if the second one is obtained from the first
  by decoupling a block and taking the leading coefficient along the block.

All bounds are uniform for `‖d - 4‖ ≤ 1 / 50`.
-/

public section

namespace QED.ThreeLoopE.SetEPC

open MvPolynomial SetEGauss

/-- A term of a subtracted density. -/
structure PTerm where
  /-- The momenta of the lines. -/
  L : Fin 9 → Fin 3 → ℤ
  /-- The external momentum of the lines. -/
  e : Fin 9 → ℤ
  /-- The damped lines. -/
  dm : Fin 9 → Bool
  /-- The numerator. -/
  P : MvPolynomial (Fin 10) ℤ

/-- The exponent of a term. -/
@[expose] noncomputable def PTerm.ex (t : PTerm) (β : Fin 9 → ℝ) : ℝ :=
  gF t.L t.e β / gU t.L β + ∑ i, if t.dm i then β i else 0

/-- The density of a term, without the powers of the line parameters. -/
@[expose] noncomputable def PTerm.val (t : PTerm) (d : ℂ) (β : Fin 9 → ℝ) : ℂ :=
  (gU t.L β : ℂ) ^ (-d / 2) * (Real.exp (-t.ex β) : ℂ) * aeval (gPt t.L t.e d β) t.P

/-- The term in the loop momenta `B`. -/
@[expose] noncomputable def PTerm.act (t : PTerm) (B : Fin 3 → Fin 3 → ℤ) : PTerm :=
  ⟨gAct t.L B, t.e, t.dm, gPhi B t.P⟩

theorem gF_gAct {L : Fin 9 → Fin 3 → ℤ} {e : Fin 9 → ℤ} {β : Fin 9 → ℝ} {B : Fin 3 → Fin 3 → ℤ}
    (hB : (pB B).det ^ 2 = 1) (h0 : gU L β ≠ 0) :
    gF (gAct L B) e β / gU (gAct L B) β = gF L e β / gU L β := by
  have h1 : ∀ a, gS L e β a = ∑ r, (B a r : ℝ) * gS (gAct L B) e β r := fun a => by
    have := aeval_gPhi (e := e) hB h0 4 (X (![0, 1, 2] a))
    have e1 : gPhi B (X (![0, 1, 2] a)) = gSv (B a) := by
      rw [gPhi_X]; fin_cases a <;> rfl
    rw [e1, aeval_X, gPt_s] at this
    rw [gS_eq, ← Complex.ofReal_inj, ← this]
    simp only [gSv, gVarS, map_sum, map_mul, aeval_C, aeval_X, gPt_s, gS_eq]
    push_cast; simp
  rw [gF_div, gF_div]
  simp only [← gS_eq, gVec_gAct, h1, Fin.sum_univ_three]
  ring

theorem PTerm.val_act (t : PTerm) {B : Fin 3 → Fin 3 → ℤ} (hB : (pB B).det ^ 2 = 1)
    {β : Fin 9 → ℝ} (h0 : gU t.L β ≠ 0) (d : ℂ) : (t.act B).val d β = t.val d β := by
  have e1 : (t.act B).ex β = t.ex β := by
    change gF (gAct t.L B) t.e β / gU (gAct t.L B) β + _ = _
    rw [gF_gAct hB h0]; rfl
  rw [PTerm.val, PTerm.val, e1]
  change (gU (gAct t.L B) β : ℂ) ^ (-d / 2) * _ * aeval (gPt (gAct t.L B) t.e d β) (gPhi B t.P) = _
  rw [gU_gAct hB, aeval_gPhi hB h0]

/-! ### Conditions on the monomials -/

/-- **The six ray conditions** for the monomial `m`. -/
@[expose] def PCond (ν : Fin 8 → ℕ) (k : Fin 8 → PKind) (lev : Fin 8 → Fin 3) (cr : Fin 3 → Bool)
    (g : Bool) (o i : Fin 3) (m : Fin 10 →₀ ℕ) : Prop :=
  (∀ t : Fin 3, ∑ r, (if r ≤ t then
    (∑ e, if lev e = r then (k e).rate (ν e) else 0) - 4 - pG m r - pS m r else 0) ≤ -1) ∧
  ∀ t : Fin 3, ∃ u : ℤ, u = (∑ r, if t ≤ r then
      2 * (∑ e, if lev e = r then (ν e : ℤ) else 0) - 4 - pG m r else 0) ∧
    (((o < t ∧ t ≤ i) ∧ 0 ≤ u ∧ (g = true ∨ 1 ≤ u)) ∨ (¬(o < t ∧ t ≤ i) ∧ 1 ≤ u) ∨
      (¬(o < t ∧ t ≤ i) ∧ 0 ≤ u ∧ cr t = true))

/-- The critical rays are controlled by the gain. -/
@[expose] def PCrit (cr : Fin 3 → Bool) (o i : Fin 3) (x : Fin 3 → ℝ) : Prop :=
  ∀ t, cr t = true → pStep x t ≤ pGap x o i + max (x 0) 0

/-- The term `t` in the ordered chart `b` at the parameters `β`; `x` and `y` are the logarithms of
the chords and of the lines. -/
structure PAt (t : PTerm) (b : Fin 3 → Fin 9) (R : Fin 3 → Fin 3 → ℤ) (k : Fin 8 → PKind)
    (lev : Fin 8 → Fin 3) (β : Fin 9 → ℝ) (x : Fin 3 → ℝ) (y : Fin 8 → ℝ) : Prop where
  ch : PChart t.L β b R
  he : ∀ i, |t.e i| ≤ 1
  hx : ∀ r, β (b r) = Real.exp (x r)
  hy : ∀ e, y e ≤ x (lev e)
  kill : ∀ e, k e = .kill → y e = x (lev e)
  dec : ∀ e, 1 / 729 * (k e).dec (y e) (x (lev e)) ≤ t.ex β

/-- The gain. -/
@[expose] noncomputable def pH (g : Bool) (o i : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  if g then Real.exp (max (x 0) 0 / 8 - pGap x o i / 4) else 1

/-- **The bound of one monomial**, with all factors of the density. -/
theorem mono_le {ν : Fin 8 → ℕ} (hν : ∀ e, 1 ≤ ν e) (k : Fin 8 → PKind) (lev : Fin 8 → Fin 3)
    (cr : Fin 3 → Bool) (g : Bool) {o i : Fin 3} (hoi : o ≤ i) {A : ℝ} (hA : 0 ≤ A)
    (m : Fin 10 →₀ ℕ) (n : ℕ) (hm : PCond ν k lev cr g o i m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Fin 3 → ℝ) (y : Fin 8 → ℝ) (E : ℝ) (d : ℂ), x 1 ≤ x 0 → x 2 ≤ x 1 →
      (∀ e, y e ≤ x (lev e)) → (∀ e, k e = .kill → y e = x (lev e)) →
      (∀ e, 1 / 729 * (k e).dec (y e) (x (lev e)) ≤ E) → 0 ≤ E → PCrit cr o i x →
      ‖d - 4‖ ≤ 1 / 50 →
      Real.exp (∑ e, (ν e : ℝ) * y e) * (Real.exp (∑ r, x r) ^ (-d.re / 2) *
        Real.exp (-E) * ((A * (1 + E)) ^ n * ∏ i, pSz x i ^ m i)) * pH g o i x ≤
        C * Real.exp (-∑ e, 1 / 400 * |y e|) := by
  obtain ⟨K, hK⟩ := count_le (c := 1 / 729) (by norm_num) hν k lev
  refine ⟨A ^ n * (2 ^ n * n.factorial * Real.exp (1 / 2)) * Real.exp K, by positivity,
    fun x y E d h01 h12 hy hk hE hE0 hcr hd => ?_⟩
  have h := hK x y ((d.re - 4) / 2) E (pG m) (pS m) g o i h01 h12 hy hk hE (re_bounds hd) hoi
    hm.1 fun t => by
      obtain ⟨u, hu, h⟩ := hm.2 t
      rw [← hu]
      rcases h with h | h | ⟨h, h1, h2⟩
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr ⟨h, h1, hcr t h2⟩)]
  have h1 : (1 + E) ^ n ≤ 2 ^ n * n.factorial * Real.exp (1 / 2) * Real.exp (E / 2) := by
    have := Real.pow_div_factorial_le_exp ((1 + E) / 2) (by positivity) n
    rw [div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (by positivity)] at this
    refine this.trans (le_of_eq ?_)
    rw [show (1 + E) / 2 = 1 / 2 + E / 2 by ring, Real.exp_add]; ring
  have h2 : Real.exp (∑ r, x r) ^ (-d.re / 2) =
      Real.exp (-((2 + (d.re - 4) / 2) * ∑ r, x r)) := by
    rw [← Real.exp_mul]; congr 1; ring
  have h3 : pH g o i x = Real.exp (if g then max (x 0) 0 / 8 - pGap x o i / 4 else 0) := by
    unfold pH; split_ifs <;> simp
  rw [prod_sz, h2, h3, mul_pow]
  calc _ ≤ Real.exp (∑ e, (ν e : ℝ) * y e) * (Real.exp (-((2 + (d.re - 4) / 2) * ∑ r, x r)) *
        Real.exp (-E) * (A ^ n * (2 ^ n * n.factorial * Real.exp (1 / 2) * Real.exp (E / 2)) *
          Real.exp (-(1 / 2 * ∑ r, ((pG m r : ℝ) * x r + pS m r * max (x r) 0))))) *
        Real.exp (if g then max (x 0) 0 / 8 - pGap x o i / 4 else 0) := by gcongr
    _ = A ^ n * (2 ^ n * n.factorial * Real.exp (1 / 2)) *
        Real.exp (∑ e, (ν e : ℝ) * y e - (2 + (d.re - 4) / 2) * ∑ r, x r -
          1 / 2 * ∑ r, ((pG m r : ℝ) * x r + pS m r * max (x r) 0) - E / 2 +
          (if g then max (x 0) 0 / 8 - pGap x o i / 4 else 0)) := by
      have : ∀ a b c' e' f : ℝ, Real.exp (a - b - c' - e' / 2 + f) = Real.exp a * Real.exp (-b) *
          Real.exp (-e') * Real.exp (e' / 2) * Real.exp (-c') * Real.exp f := by
        intros; simp only [← Real.exp_add]; congr 1; ring
      rw [this]; ring
    _ ≤ A ^ n * (2 ^ n * n.factorial * Real.exp (1 / 2)) *
        Real.exp (K + -∑ e, 1 / 400 * |y e|) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

/-! ### Factors of one term -/

namespace PAt

variable {t : PTerm} {b : Fin 3 → Fin 9} {R : Fin 3 → Fin 3 → ℤ} {k : Fin 8 → PKind}
  {lev : Fin 8 → Fin 3} {β : Fin 9 → ℝ} {x : Fin 3 → ℝ} {y : Fin 8 → ℝ}

theorem _root_.QED.ThreeLoopE.SetEPC.PMat.mono {K K' : ℝ} {a : Fin 3 → ℝ}
    {M : Matrix (Fin 3) (Fin 3) ℝ} (h : PMat K a M) (hK : K ≤ K') : PMat K' a M where
  one_le := h.one_le.trans hK
  pos := h.pos
  le₀₁ := h.le₀₁
  le₁₂ := h.le₁₂
  symm := h.symm
  low v := by
    have h0 : 0 ≤ ∑ r, a r * v r ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (h.pos i).le (sq_nonneg _)
    have h1 := h.low v
    have h2 := le_of_mul_le_mul_left (((mul_zero K).le.trans h0).trans h1) h.K_pos
    exact h1.trans (mul_le_mul_of_nonneg_right hK h2)
  up r s := (h.up r s).trans (mul_le_mul_of_nonneg_right hK (h.pos r).le)

variable (h : PAt t b R k lev β x y)
include h

theorem mat : PMat 162 (fun r => β (b r)) (gMat t.L β) := h.ch.pMat.mono (by norm_num)

theorem vec (q : Fin 3) : |gVec t.L t.e β q| ≤ 162 * β (b q) :=
  (h.ch.vec_le h.he q).trans (mul_le_mul_of_nonneg_right (by norm_num) (h.ch.pos q).le)

theorem x01 : x 1 ≤ x 0 := by
  have := h.ch.le₀₁; rw [h.hx, h.hx] at this; exact Real.exp_le_exp.1 this

theorem x12 : x 2 ≤ x 1 := by
  have := h.ch.le₁₂; rw [h.hx, h.hx] at this; exact Real.exp_le_exp.1 this

theorem x_le (r : Fin 3) : x r ≤ x 0 := by
  have h1 := h.x01; have h2 := h.x12
  fin_cases r
  exacts [le_rfl, h1, h2.trans h1]

theorem F_nonneg : 0 ≤ gF t.L t.e β / gU t.L β := by
  have := h.mat.mean_sq (gVec t.L t.e β) 0
  rw [← gF_div] at this
  have h1 : 0 ≤ β (b 0) * pMean (gMat t.L β) (gVec t.L t.e β) 0 ^ 2 :=
    mul_nonneg (h.ch.pos 0).le (sq_nonneg _)
  exact nonneg_of_mul_nonneg_right (h1.trans this) (by norm_num)

theorem F_le : gF t.L t.e β / gU t.L β ≤ t.ex β :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => by split_ifs; exacts [h.ch.nn i, le_rfl])

theorem ex_nonneg : 0 ≤ t.ex β := h.F_nonneg.trans h.F_le

theorem prod_chord : β (b 0) * β (b 1) * β (b 2) = Real.exp (∑ r, x r) := by
  rw [h.hx, h.hx, h.hx, Fin.sum_univ_three, Real.exp_add, Real.exp_add]

/-- The lower bound for the determinant. -/
theorem U_ge : ((162 : ℝ) ^ 3)⁻¹ * Real.exp (∑ r, x r) ≤ gU t.L β := by
  have := h.mat.det_ge
  rw [h.prod_chord] at this
  rw [inv_mul_le_iff₀ (by norm_num)]; exact this

end PAt

/-- The value of a numerator as a sum over its monomials. -/
theorem aeval_sum (v : Fin 10 → ℂ) (P : MvPolynomial (Fin 10) ℤ) :
    aeval v P = ∑ m ∈ P.support, (P.coeff m : ℂ) * ∏ i, v i ^ m i := by
  rw [aeval_def, eval₂_eq']; rfl

/-- The size of one monomial of a term. -/
theorem mono_norm {t : PTerm} {b : Fin 3 → Fin 9} {R : Fin 3 → Fin 3 → ℤ} {k : Fin 8 → PKind}
    {lev : Fin 8 → Fin 3} {β : Fin 9 → ℝ} {x : Fin 3 → ℝ} {y : Fin 8 → ℝ}
    (h : PAt t b R k lev β x y) {d : ℂ} (hd : ‖d - 4‖ ≤ 1 / 50) (m : Fin 10 →₀ ℕ) :
    ‖(gU t.L β : ℂ) ^ (-d / 2) * (Real.exp (-t.ex β) : ℂ) * ∏ i, gPt t.L t.e d β i ^ m i‖ ≤
      5 * (((162 : ℝ) ^ 3)⁻¹)⁻¹ ^ 4 * (Real.exp (∑ r, x r) ^ (-d.re / 2) * Real.exp (-t.ex β) *
        ((2 * pD 162 * (1 + t.ex β)) ^ (∑ i, m i) * ∏ i, pSz x i ^ m i)) := by
  have h1 := cpow_le (by positivity) (inv_le_one_of_one_le₀ (by norm_num)) (Real.exp_pos _)
    h.U_ge hd
  have h2 : ‖∏ i, gPt t.L t.e d β i ^ m i‖ ≤
      (2 * pD 162 * (1 + t.ex β)) ^ (∑ i, m i) * ∏ i, pSz x i ^ m i := by
    rw [norm_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    gcongr with i _
    rw [norm_pow, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (pt_le h.hx h.mat h.vec h.ex_nonneg h.F_le hd i) _
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have := Real.exp_pos (-t.ex β)
  calc _ ≤ 5 * (((162 : ℝ) ^ 3)⁻¹)⁻¹ ^ 4 * Real.exp (∑ r, x r) ^ (-d.re / 2) *
        Real.exp (-t.ex β) * ((2 * pD 162 * (1 + t.ex β)) ^ (∑ i, m i) * ∏ i, pSz x i ^ m i) := by
        gcongr
    _ = _ := by ring

theorem pD_nonneg : 0 ≤ 2 * pD 162 := by unfold pD pC pK; norm_num

/-- The coefficient of a monomial. -/
private theorem term_fin {z : ℂ} {q : ℤ} {X Z c C M : ℝ} (hc : 0 ≤ c) (hX : 0 ≤ X)
    (h1 : ‖z‖ ≤ c * Z) (h2 : X * Z ≤ C * M) : X * ‖(q : ℂ) * z‖ ≤ |(q : ℝ)| * (c * C) * M := by
  rw [norm_mul, Complex.norm_intCast]
  calc _ ≤ X * (|(q : ℝ)| * (c * Z)) := by gcongr
    _ = |(q : ℝ)| * c * (X * Z) := by ring
    _ ≤ |(q : ℝ)| * c * (C * M) := by gcongr
    _ = _ := by ring

/-- **One term in one chart.** -/
theorem single_le {ν : Fin 8 → ℕ} (hν : ∀ e, 1 ≤ ν e) (t : PTerm) (b : Fin 3 → Fin 9)
    (R : Fin 3 → Fin 3 → ℤ) (k : Fin 8 → PKind) (lev : Fin 8 → Fin 3) (cr : Fin 3 → Bool)
    (hm : ∀ m ∈ t.P.support, PCond ν k lev cr false 0 0 m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ β x y d, PAt t b R k lev β x y → PCrit cr 0 0 x → ‖d - 4‖ ≤ 1 / 50 →
      Real.exp (∑ e, (ν e : ℝ) * y e) * ‖t.val d β‖ ≤
        C * Real.exp (-∑ e, 1 / 400 * |y e|) := by
  have hK := pD_nonneg
  choose! C hC0 hC using fun m hm' =>
    mono_le hν k lev cr false (le_refl (0 : Fin 3)) hK m (∑ i, m i) (hm m hm')
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 5 * (((162 : ℝ) ^ 3)⁻¹)⁻¹ ^ 4 := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; positivity
  refine ⟨∑ m ∈ t.P.support, |(t.P.coeff m : ℝ)| * (c * C m), Finset.sum_nonneg fun m hm' =>
    mul_nonneg (abs_nonneg _) (mul_nonneg c0 (hC0 m hm')), fun β x y d h hcr hd => ?_⟩
  rw [PTerm.val, aeval_sum, Finset.mul_sum, Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm' => ?_
  rw [mul_left_comm]
  have h1 := mono_norm h hd m
  have h2 := hC m hm' x y (t.ex β) d h.x01 h.x12 h.hy h.kill h.dec h.ex_nonneg hcr hd
  rw [← hc] at h1
  simp only [pH, Bool.false_eq_true, ite_false, mul_one] at h2
  exact term_fin c0 (Real.exp_pos _).le h1 h2

/-! ### The difference of two terms -/

/-- The comparison of a term with the term in which a block is decoupled. The gain acts between the
chords `o` and `i`. -/
structure PDiff (t t' : PTerm) (b : Fin 3 → Fin 9) (I O : Fin 3 → Bool) (o i : Fin 3)
    (β : Fin 9 → ℝ) : Prop where
  pp : PPair 162 (β (b i)) (β (b o)) (fun r => β (b r)) (gMat t.L β) (gMat t'.L β)
    (gVec t.L t.e β) (gVec t'.L t'.e β) I O
  dm : |(∑ j, if t.dm j then β j else 0) - ∑ j, if t'.dm j then β j else 0| ≤ 9 * β (b i)

theorem aeval_component (v : Fin 10 → ℂ) (w : Fin 10 → ℕ) (n : ℕ) (P : MvPolynomial (Fin 10) ℤ) :
    aeval v (weightedHomogeneousComponent w n P) = ∑ m ∈ P.support,
      if Finsupp.weight w m = n then (P.coeff m : ℂ) * ∏ i, v i ^ m i else 0 := by
  classical
  have hs : (weightedHomogeneousComponent w n P).support ⊆ P.support := fun m hm => by
    rw [mem_support_iff, coeff_weightedHomogeneousComponent] at hm
    rw [mem_support_iff]
    intro h; rw [h] at hm; simp at hm
  rw [aeval_sum, Finset.sum_subset hs fun m _ hm => by
    rw [mem_support_iff, not_not] at hm; rw [hm]; simp]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_weightedHomogeneousComponent]
  split_ifs <;> simp

section Diff

variable {t t' : PTerm} {b : Fin 3 → Fin 9} {R R' : Fin 3 → Fin 3 → ℤ} {k k' : Fin 8 → PKind}
  {lev lev' : Fin 8 → Fin 3} {β : Fin 9 → ℝ} {x : Fin 3 → ℝ} {y : Fin 8 → ℝ}
  {I O : Fin 3 → Bool} {o i : Fin 3}

/-- The constant in the size of a monomial of a difference. -/
@[expose] def pA : ℝ := 2 * pD 162 * (10 + pC 162)

theorem pC_nonneg : 0 ≤ pC 162 := by unfold pC pK; norm_num

/-- **The difference for one monomial**, if the block is small. -/
theorem mono_diff (h : PAt t b R k lev β x y) (h' : PAt t' b R' k' lev' β x y)
    (hd' : PDiff t t' b I O o i β) (hoi : o ≤ i) (hi : x i ≤ 0) {d : ℂ} (hd : ‖d - 4‖ ≤ 1 / 50)
    {m : Fin 10 →₀ ℕ} (hs : ∀ r, I r = true → m (![0, 1, 2] r) = 0) :
    ‖(gU t.L β : ℂ) ^ (-d / 2) * (Real.exp (-t.ex β) : ℂ) * ∏ i, gPt t.L t.e d β i ^ m i -
      (gU t'.L β : ℂ) ^ (-d / 2) * (Real.exp (-t'.ex β) : ℂ) * ∏ i, gPt t'.L t'.e d β i ^ m i‖ ≤
      (2 * pC 162 + 9 + (∑ i, m i : ℕ)) * (5 * (((162 : ℝ) ^ 3)⁻¹)⁻¹ ^ 4) *
        Real.exp (pC 162 + 9) * (Real.exp (∑ r, x r) ^ (-d.re / 2) * Real.exp (-t.ex β) *
          ((pA * (1 + t.ex β)) ^ (∑ i, m i) * ∏ i, pSz x i ^ m i) * pH true o i x) := by
  have C0 := pC_nonneg; have D0 := pD_nonneg; have E0 := h.ex_nonneg
  obtain ⟨H, hH⟩ : ∃ H, H = Real.exp (max (x 0) 0 / 8 - pGap x o i / 4) := ⟨_, rfl⟩
  have xoi : x i ≤ x o := by
    have h1 := h.x01; have h2 := h.x12
    fin_cases o <;> fin_cases i <;> simp at hoi ⊢ <;>
      first | exact h1 | exact h2 | exact h2.trans h1
  have hgap : pGap x o i = min (x o) 0 - x i := by rw [pGap, min_eq_left hi]
  have gap0 : 0 ≤ pGap x o i := by rw [hgap]; linarith [le_min xoi hi]
  have m0 : 0 ≤ max (x 0) 0 := le_max_right _ _
  have w1 : β (b i) ≤ 1 := by rw [h.hx]; exact Real.exp_le_one_iff.2 hi
  have wH : β (b i) ≤ H := by
    rw [h.hx, hH, hgap]
    exact Real.exp_le_exp.2 (by linarith [min_le_right (x o) 0])
  have hG : β (b i) / β (b o) ≤ Real.exp (-pGap x o i) := by
    rw [h.hx, h.hx, ← Real.exp_sub, hgap]
    exact Real.exp_le_exp.2 (by linarith [min_le_left (x o) 0])
  have sG : √(β (b i) / β (b o)) ≤ H := by
    refine (Real.sqrt_le_sqrt hG).trans ?_
    rw [← Real.exp_half, hH]
    exact Real.exp_le_exp.2 (by linarith)
  have dE : |t.ex β - t'.ex β| ≤ (pC 162 + 9) * β (b i) := by
    have h1 := hd'.pp.exp_sub
    rw [← gF_div, ← gF_div] at h1
    have e : t.ex β - t'.ex β = (gF t.L t.e β / gU t.L β - gF t'.L t'.e β / gU t'.L β) +
        ((∑ j, if t.dm j then β j else 0) - ∑ j, if t'.dm j then β j else 0) := by
      unfold PTerm.ex; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith [hd'.dm]
  have r1 : PRel (pC 162) H ((gU t.L β : ℂ) ^ (-d / 2)) ((gU t'.L β : ℂ) ^ (-d / 2)) _ :=
    cpow_rel (by positivity) (inv_le_one_of_one_le₀ (by norm_num)) (Real.exp_pos _)
      h.U_ge h'.U_ge (hd'.pp.det_sub.trans (by
        rw [h.prod_chord]
        have := Real.exp_pos (∑ r, x r)
        gcongr)) hd
  have r2 := exp_rel (add_nonneg C0 (by norm_num : (0 : ℝ) ≤ 9)) w1 wH dE
  obtain ⟨E₁, hE₁⟩ : ∃ E₁, E₁ = t.ex β + (pC 162 + 9) := ⟨_, rfl⟩
  have E1 : 0 ≤ E₁ := by rw [hE₁]; positivity
  have l1 : t.ex β ≤ E₁ := by rw [hE₁]; linarith
  have l2 : t'.ex β ≤ E₁ := by
    have := (abs_le.1 dE).1
    have : (pC 162 + 9) * β (b i) ≤ pC 162 + 9 := mul_le_of_le_one_right (by linarith) w1
    rw [hE₁]; linarith
  have r3 := pt_rel (d := d) h.hx hd'.pp E1 (h.F_le.trans l1) (h'.F_le.trans l2) gap0 hG h.x_le hd
  rw [← hH] at r3
  have r4 : ∀ j : Fin 10, m j ≠ 0 → PRel 1 H (gPt t.L t.e d β j) (gPt t'.L t'.e d β j)
      (2 * pD 162 * (1 + E₁) * pSz x j) := fun j => by
    revert j
    refine ten_forall (p := fun j => m j ≠ 0 → PRel 1 H (gPt t.L t.e d β j)
      (gPt t'.L t'.e d β j) (2 * pD 162 * (1 + E₁) * pSz x j)) (fun r hr => ?_)
      (fun r q _ => r3.2.1 r q) fun _ => r3.2.2
    refine r3.1 r ?_
    by_contra hI
    exact hr (hs r (by simpa using hI))
  have r5 := PRel.prod Finset.univ (H := H) (f := fun j => gPt t.L t.e d β j ^ m j)
    (f' := fun j => gPt t'.L t'.e d β j ^ m j) (n := fun j => (m j : ℝ) * 1)
    (σ := fun j => (2 * pD 162 * (1 + E₁) * pSz x j) ^ m j) fun j _ => by
      by_cases hj : m j = 0
      · rw [hj]; simpa using PRel.one H
      · exact (r4 j hj).pow (m j)
  have r := ((r1.mul r2).mul r5).d
  refine r.trans ?_
  have e1 : ∑ j, (m j : ℝ) * 1 = ((∑ i, m i : ℕ) : ℝ) := by push_cast; simp
  have e2 : ∏ j, (2 * pD 162 * (1 + E₁) * pSz x j) ^ m j =
      (2 * pD 162 * (1 + E₁)) ^ (∑ i, m i) * ∏ i, pSz x i ^ m i := by
    simp only [mul_pow (2 * pD 162 * (1 + E₁)), Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have e3 : (2 * pD 162 * (1 + E₁)) ^ (∑ i, m i) ≤ (pA * (1 + t.ex β)) ^ (∑ i, m i) := by
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [pA, mul_assoc (2 * pD 162)]
    refine mul_le_mul_of_nonneg_left ?_ D0
    rw [hE₁]; nlinarith [mul_nonneg C0 E0]
  have e4 : pH true o i x = H := by rw [hH]; simp [pH]
  have p1 : 0 ≤ ∏ i, pSz x i ^ m i :=
    Finset.prod_nonneg fun i _ => pow_nonneg (pSz_nonneg x i) _
  have p2 : 0 ≤ H := by rw [hH]; exact (Real.exp_pos _).le
  rw [e1, e2, e4]
  have p3 : (0 : ℝ) ≤ ((162 : ℝ) ^ 3)⁻¹⁻¹ := by positivity
  generalize ((162 : ℝ) ^ 3)⁻¹⁻¹ = c at *
  have p4 : (0 : ℝ) ≤ ((∑ i, m i : ℕ) : ℝ) := Nat.cast_nonneg _
  generalize (((∑ i, m i : ℕ)) : ℝ) = N at *
  generalize ∏ i, pSz x i ^ m i = Q at *
  have p5 : 0 ≤ (2 * pD 162 * (1 + E₁)) ^ (∑ i, m i) := by positivity
  generalize (2 * pD 162 * (1 + E₁)) ^ (∑ i, m i) = T at *
  generalize (pA * (1 + t.ex β)) ^ (∑ i, m i) = T' at *
  have p6 : 0 ≤ Real.exp (∑ r, x r) ^ (-d.re / 2) := by positivity
  generalize Real.exp (∑ r, x r) ^ (-d.re / 2) = W at *
  have p7 := (Real.exp_pos (-t.ex β)).le
  have p8 := (Real.exp_pos (pC 162 + 9)).le
  calc _ = (2 * pC 162 + 9 + N) * (5 * c ^ 4) * Real.exp (pC 162 + 9) *
        (W * Real.exp (-t.ex β) * (T * Q) * H) := by ring
    _ ≤ _ := by gcongr

end Diff

/-- There is no gain, and none is needed, if the block is large. -/
private theorem one_le_pH {t : PTerm} {b : Fin 3 → Fin 9} {R : Fin 3 → Fin 3 → ℤ}
    {k : Fin 8 → PKind} {lev : Fin 8 → Fin 3} {β : Fin 9 → ℝ} {x : Fin 3 → ℝ} {y : Fin 8 → ℝ}
    {o i : Fin 3} (h : PAt t b R k lev β x y) (hoi : o ≤ i) (hi : 0 ≤ x i) :
    1 ≤ pH true o i x := by
  have xoi : x i ≤ x o := by
    have h1 := h.x01; have h2 := h.x12
    fin_cases o <;> fin_cases i <;> simp at hoi ⊢ <;>
      first | exact h1 | exact h2 | exact h2.trans h1
  have : pGap x o i = 0 := by
    rw [pGap, min_eq_right hi, min_eq_right (hi.trans xoi), sub_zero]
  simp only [pH, ite_true, this]
  exact Real.one_le_exp (by linarith [le_max_right (x 0) 0])

/-- The monomial `m` has a covariance between the two groups of momenta and no mean of the inner
one, so it vanishes in the decoupled term. -/
@[expose] def PCross (I : Fin 3 → Bool) (m : Fin 10 →₀ ℕ) : Prop :=
  (∀ r, I r = true → m (![0, 1, 2] r) = 0) ∧ ∃ r q, I r ≠ I q ∧
    m ((![![3, 4, 5], ![4, 6, 7], ![5, 7, 8]] : Fin 3 → Fin 3 → Fin 10) r q) ≠ 0

/-- **The difference of two terms in one chart.** The monomials of the leading part gain in the
difference; so do those with a covariance between block and outside, which vanish in the second
term; for the others the numerator has a smaller degree. -/
theorem diff_le {ν : Fin 8 → ℕ} (hν : ∀ e, 1 ≤ ν e) (t t' : PTerm) (b : Fin 3 → Fin 9)
    (R R' : Fin 3 → Fin 3 → ℤ) (k k' : Fin 8 → PKind) (lev lev' : Fin 8 → Fin 3)
    (cr : Fin 3 → Bool) (I O : Fin 3 → Bool) {o i : Fin 3} (hoi : o ≤ i) (w : Fin 10 → ℕ) (n : ℕ)
    (hP : t'.P = weightedHomogeneousComponent w n t.P)
    (low : ∀ m ∈ t.P.support, Finsupp.weight w m ≠ n → PCond ν k lev cr false o i m ∨
      PCond ν k lev cr true o i m ∧ PCross I m)
    (top : ∀ m ∈ t.P.support, Finsupp.weight w m = n → PCond ν k lev cr true o i m ∧
      PCond ν k' lev' cr true o i m ∧ ∀ r, I r = true → m (![0, 1, 2] r) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ β x y d, PAt t b R k lev β x y → PAt t' b R' k' lev' β x y →
      PCrit cr o i x → PDiff t t' b I O o i β → ‖d - 4‖ ≤ 1 / 50 →
      Real.exp (∑ e, (ν e : ℝ) * y e) * ‖t.val d β - t'.val d β‖ ≤
        C * Real.exp (-∑ e, 1 / 400 * |y e|) := by
  have hK := pD_nonneg
  have hA : 0 ≤ pA := mul_nonneg hK (by linarith [pC_nonneg])
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 5 * (((162 : ℝ) ^ 3)⁻¹)⁻¹ ^ 4 := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; positivity
  -- one monomial
  have key : ∀ m ∈ t.P.support, ∃ C : ℝ, 0 ≤ C ∧ ∀ β x y d, PAt t b R k lev β x y →
      PAt t' b R' k' lev' β x y → PCrit cr o i x → PDiff t t' b I O o i β → ‖d - 4‖ ≤ 1 / 50 →
      Real.exp (∑ e, (ν e : ℝ) * y e) * ‖(t.P.coeff m : ℂ) *
        (((gU t.L β : ℂ) ^ (-d / 2) * (Real.exp (-t.ex β) : ℂ) * ∏ i, gPt t.L t.e d β i ^ m i) -
          if Finsupp.weight w m = n then ((gU t'.L β : ℂ) ^ (-d / 2) *
            (Real.exp (-t'.ex β) : ℂ) * ∏ i, gPt t'.L t'.e d β i ^ m i) else 0)‖ ≤
        C * Real.exp (-∑ e, 1 / 400 * |y e|) := by
    intro m hm
    by_cases hw : Finsupp.weight w m = n
    · obtain ⟨t1, t2, t3⟩ := top m hm hw
      obtain ⟨C₁, hC₁, b₁⟩ := mono_le hν k lev cr true hoi hK m (∑ i, m i) t1
      obtain ⟨C₂, hC₂, b₂⟩ := mono_le hν k' lev' cr true hoi hK m (∑ i, m i) t2
      obtain ⟨C₃, hC₃, b₃⟩ := mono_le hν k lev cr true hoi hA m (∑ i, m i) t1
      obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (2 * pC 162 + 9 + (∑ i, m i : ℕ)) * c *
        Real.exp (pC 162 + 9) := ⟨_, rfl⟩
      have N0 : 0 ≤ N := by rw [hN]; have := pC_nonneg; positivity
      refine ⟨|(t.P.coeff m : ℝ)| * (c * C₁) + |(t.P.coeff m : ℝ)| * (c * C₂) +
        |(t.P.coeff m : ℝ)| * (N * C₃), by positivity, fun β x y d h h' hcr hD hd => ?_⟩
      have M0 := (Real.exp_pos (-∑ e, 1 / 400 * |y e|)).le
      rw [ite_eq_left hw]
      rcases le_total (x i) 0 with hi | hi
      · have h1 := mono_diff h h' hD hoi hi hd t3
        rw [← hc, ← hN] at h1
        have h2 := b₃ x y (t.ex β) d h.x01 h.x12 h.hy h.kill h.dec h.ex_nonneg hcr hd
        rw [mul_assoc] at h2
        refine (term_fin N0 (Real.exp_pos _).le h1 h2).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ M0
        have : 0 ≤ |(t.P.coeff m : ℝ)| * (c * C₁) + |(t.P.coeff m : ℝ)| * (c * C₂) := by positivity
        linarith
      · have hH := one_le_pH h hoi hi
        have g : ∀ {X Z C : ℝ}, 0 ≤ X → 0 ≤ Z → X * Z * pH true o i x ≤ C → X * Z ≤ C :=
          fun hX hZ hb => (le_mul_of_one_le_right (mul_nonneg hX hZ) hH).trans hb
        have n1 := mono_norm h hd m
        have n2 := mono_norm h' hd m
        rw [← hc] at n1 n2
        have q0 : ∀ E, 0 ≤ E → 0 ≤ Real.exp (∑ r, x r) ^ (-d.re / 2) * Real.exp (-E) *
            ((2 * pD 162 * (1 + E)) ^ (∑ i, m i) * ∏ i, pSz x i ^ m i) := fun E hE => by
          have : 0 ≤ ∏ i, pSz x i ^ m i :=
            Finset.prod_nonneg fun i _ => pow_nonneg (pSz_nonneg x i) _
          positivity
        have h1 := g (Real.exp_pos _).le (q0 _ h.ex_nonneg)
          (b₁ x y (t.ex β) d h.x01 h.x12 h.hy h.kill h.dec h.ex_nonneg hcr hd)
        have h2 := g (Real.exp_pos _).le (q0 _ h'.ex_nonneg)
          (b₂ x y (t'.ex β) d h.x01 h.x12 h'.hy h'.kill h'.dec h'.ex_nonneg hcr hd)
        have f1 := term_fin (q := t.P.coeff m) c0 (Real.exp_pos _).le n1 h1
        have f2 := term_fin (q := t.P.coeff m) c0 (Real.exp_pos _).le n2 h2
        rw [mul_sub]
        refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_pos _).le).trans ?_
        rw [mul_add]
        have : 0 ≤ |(t.P.coeff m : ℝ)| * (N * C₃) * Real.exp (-∑ e, 1 / 400 * |y e|) := by
          positivity
        linarith
    · rcases low m hm hw with t1 | ⟨t1, t3, r, q, hrq, hmc⟩
      · obtain ⟨C, hC, b₁⟩ := mono_le hν k lev cr false hoi hK m (∑ i, m i) t1
        refine ⟨|(t.P.coeff m : ℝ)| * (c * C), by positivity, fun β x y d h _ hcr _ hd => ?_⟩
        rw [ite_eq_right hw, sub_zero]
        have h1 := mono_norm h hd m
        have h2 := b₁ x y (t.ex β) d h.x01 h.x12 h.hy h.kill h.dec h.ex_nonneg hcr hd
        rw [← hc] at h1
        simp only [pH, Bool.false_eq_true, ite_false, mul_one] at h2
        exact term_fin c0 (Real.exp_pos _).le h1 h2
      · obtain ⟨C₁, hC₁, b₁⟩ := mono_le hν k lev cr true hoi hK m (∑ i, m i) t1
        obtain ⟨C₃, hC₃, b₃⟩ := mono_le hν k lev cr true hoi hA m (∑ i, m i) t1
        obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (2 * pC 162 + 9 + (∑ i, m i : ℕ)) * c *
          Real.exp (pC 162 + 9) := ⟨_, rfl⟩
        have N0 : 0 ≤ N := by rw [hN]; have := pC_nonneg; positivity
        refine ⟨|(t.P.coeff m : ℝ)| * (c * C₁) + |(t.P.coeff m : ℝ)| * (N * C₃), by positivity,
          fun β x y d h h' hcr hD hd => ?_⟩
        have M0 := (Real.exp_pos (-∑ e, 1 / 400 * |y e|)).le
        rw [ite_eq_right hw, sub_zero]
        rcases le_total (x i) 0 with hi | hi
        · have h1 := mono_diff h h' hD hoi hi hd t3
          have z : ∏ i, gPt t'.L t'.e d β i ^ m i = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ
              ((![![3, 4, 5], ![4, 6, 7], ![5, 7, 8]] : Fin 3 → Fin 3 → Fin 10) r q)) ?_
            rw [gPt_c d h'.mat, hD.pp.inv_dec hrq, zero_div, Complex.ofReal_zero, zero_pow hmc]
          rw [z, mul_zero, sub_zero, ← hc, ← hN] at h1
          have h2 := b₃ x y (t.ex β) d h.x01 h.x12 h.hy h.kill h.dec h.ex_nonneg hcr hd
          rw [mul_assoc] at h2
          refine (term_fin N0 (Real.exp_pos _).le h1 h2).trans ?_
          refine mul_le_mul_of_nonneg_right ?_ M0
          exact le_add_of_nonneg_left (by positivity)
        · have n1 := mono_norm h hd m
          rw [← hc] at n1
          have h1 := (le_mul_of_one_le_right (mul_nonneg (Real.exp_pos _).le (by
            have : 0 ≤ ∏ i, pSz x i ^ m i :=
              Finset.prod_nonneg fun i _ => pow_nonneg (pSz_nonneg x i) _
            have := h.ex_nonneg
            positivity)) (one_le_pH h hoi hi)).trans
            (b₁ x y (t.ex β) d h.x01 h.x12 h.hy h.kill h.dec h.ex_nonneg hcr hd)
          refine (term_fin c0 (Real.exp_pos _).le n1 h1).trans ?_
          refine mul_le_mul_of_nonneg_right ?_ M0
          exact le_add_of_nonneg_right (by positivity)
  choose! C hC0 hC using key
  refine ⟨∑ m ∈ t.P.support, C m, Finset.sum_nonneg hC0, fun β x y d h h' hcr hD hd => ?_⟩
  have e : t.val d β - t'.val d β = ∑ m ∈ t.P.support, (t.P.coeff m : ℂ) *
      (((gU t.L β : ℂ) ^ (-d / 2) * (Real.exp (-t.ex β) : ℂ) * ∏ i, gPt t.L t.e d β i ^ m i) -
        if Finsupp.weight w m = n then ((gU t'.L β : ℂ) ^ (-d / 2) *
          (Real.exp (-t'.ex β) : ℂ) * ∏ i, gPt t'.L t'.e d β i ^ m i) else 0) := by
    rw [PTerm.val, PTerm.val, hP, aeval_component, aeval_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> ring
  rw [e, Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun m hm => hC m hm β x y d h h' hcr hD hd

end QED.ThreeLoopE.SetEPC
