/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.TableInterp
public import QED.FourLoop.SetOneD.Num.TableLimit

/-!
# The density of a table at complex external momentum

`cdens S d α y` is the density of the table `S` at the parameters `α` of the lines and at a complex
value `y` of the variable whose square is the squared external momentum.

`shapeOK N L Q D S` is a decidable condition on a table: the polynomials are homogeneous in the
parameters of the lines, the determinants all of degree `L`; the momentum occurs with even powers;
in the exponent the coefficient of the squared momentum is at most the part without the momentum.
Then the density along the rays `r α` is a sum of the terms of `poly_control` (`shape_mono`), and
the majorant of the table at real momentum also bounds the density for all complex `y` with
`‖y ^ 2‖ ≤ 1 / 4` (`cdens_le`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology QED.ThreeLoopE QED.ThreeLoopE.ThmR QED.FourLoop.Nested
open QED.ThreeLoopE.SetEPC (pMaj pMaj₁)
open QED.ChainProof.SetEThree (posT measurableSet_posT)
open QED.FourLoop.QuenchedLoop.Electron

namespace QED.FourLoop.QuenchedLoop.Num

noncomputable section

/-! ### The conditions -/

section Checks

/-- All monomials have the degree `D` in the first `N` variables and the degree `e` in the
variable `N`. -/
def hom (N D e : ℕ) (p : Poly) : Bool :=
  p.all fun m => decide ((m.1.take N).sum = D ∧ m.1.getD N 0 = e)

/-- The degree of the first monomial in the first `N` variables. -/
def headDeg (N : ℕ) (p : Poly) : ℕ := ((p.headD ([], 0)).1.take N).sum

/-- The degree of the first monomial in the variable `N`. -/
def headExp (N : ℕ) (p : Poly) : ℕ := (p.headD ([], 0)).1.getD N 0

/-- All coefficients are one, and all monomials have at least `N` exponents. -/
def unit (N : ℕ) (p : Poly) : Bool := p.all fun m => decide (m.2 = 1 ∧ N ≤ m.1.length)

/-- The exponents of the products of two polynomials in the first `N` variables. -/
def prods (N : ℕ) (p q : Poly) : List (List ℕ) :=
  p.flatMap fun m => q.map fun k => List.zipWith (· + ·) (m.1.take N) (k.1.take N)

/-- The conditions on the determinant and on the exponent of a term. -/
def exOK (N L : ℕ) (S : Data) (X : Term) : Bool :=
  match X.ex with
  | [(a, z), (b, c)] => decide (z = 0) && hom N L 0 (S.p X.u) && hom N 1 0 (S.p a) &&
      unit N (S.p a) && hom N (headDeg N (S.p c) + 1) 2 (S.p b) && unit N (S.p b) &&
      hom N (headDeg N (S.p c)) 0 (S.p c) && unit N (S.p c) && !(S.p c).isEmpty &&
      unit N (S.p X.u) && decide (((S.p b).map fun m => m.1.take N).Subperm
        (prods N (S.p a) (S.p c)))
  | _ => false

/-- The conditions on an atom. -/
def atomOK (N : ℕ) (S : Data) (k : ℕ) : Bool :=
  hom N (headDeg N (S.at k).1) (headExp N (S.at k).1) (S.at k).1 &&
    hom N (headDeg N (S.p (S.at k).2)) 0 (S.p (S.at k).2)

/-- The degree of the numerators of a monomial in the atoms. -/
def upDeg (N : ℕ) (S : Data) (m : List (ℕ × ℕ)) : ℕ :=
  (m.map fun p => headDeg N (S.at p.1).1 * p.2).sum

/-- The degree of the denominators of a monomial in the atoms. -/
def downDeg (N : ℕ) (S : Data) (m : List (ℕ × ℕ)) : ℕ :=
  (m.map fun p => headDeg N (S.p (S.at p.1).2) * p.2).sum

/-- The degree of a monomial in the atoms in the variable `N`. -/
def expDeg (N : ℕ) (S : Data) (m : List (ℕ × ℕ)) : ℕ :=
  (m.map fun p => headExp N (S.at p.1).1 * p.2).sum

/-- The conditions on a monomial in the atoms. -/
def monoOK (N Q D : ℕ) (S : Data) (m : List (ℕ × ℕ)) : Bool :=
  (m.all fun p => atomOK N S p.1) && decide (2 * (expDeg N S m / 2) = expDeg N S m ∧
    downDeg N S m + expDeg N S m / 2 ≤ Q ∧
    upDeg N S m + Q ≤ D + (downDeg N S m + expDeg N S m / 2) ∧ expDeg N S m / 2 ≤ D)

/-- **The conditions on a table** with `N` lines. -/
def shapeOK (N L Q D : ℕ) (S : Data) : Bool :=
  decide (S.p 0 = [(List.replicate (N + 1) 0, 1)]) &&
    ((List.range (N + 1)).all fun i => decide (S.nu.getD i 0 = 1)) &&
    S.terms.all fun X => exOK N L S X && X.num.all fun m => monoOK N Q D S m.2

end Checks

/-! ### The variables -/

variable {N : ℕ}

/-- The parameters of the lines, the variable of the momentum, and `1` for all other variables. -/
def cext (α : Fin N → ℝ) (y : ℂ) (i : ℕ) : ℂ :=
  if h : i < N then (α ⟨i, h⟩ : ℂ) else if i = N then y else 1

theorem ext_point (α : Fin N → ℝ) (y : ℝ) : ThmR.ext (Fan.point α y) = cext α y := by
  funext i
  unfold ThmR.ext cext Fan.point
  by_cases h : i < N
  · have h' : i < N + 1 := by omega
    rw [dite_eq_left h', dite_eq_left h]
    exact congrArg _ (Fin.snoc_castSucc (α := fun _ => ℝ) y α ⟨i, h⟩)
  · rw [dite_eq_right h]
    by_cases h1 : i = N
    · subst h1
      rw [dite_eq_left (Nat.lt_succ_self i), ite_eq_left rfl]
      exact congrArg _ (Fin.snoc_last (α := fun _ => ℝ) y α)
    · rw [dite_eq_right (by omega), ite_eq_right h1]

/-- **The density at complex momentum.** -/
def cdens (S : Data) (d : ℂ) (α : Fin N → ℝ) (y : ℂ) : ℂ :=
  (S.terms.map fun X => S.tval X d (cext α y)).sum

/-! ### Homogeneous polynomials -/

theorem evM_mul (m : List ℕ) : ∀ x z : ℕ → ℂ, evM m (fun i => x i * z i) = evM m x * evM m z := by
  induction m with
  | nil => simp [evM]
  | cons a m ih =>
    intro x z
    simp only [evM, ih, mul_pow]
    ring

theorem evM_one (m : List ℕ) {x : ℕ → ℂ} (h : ∀ i, x i = 1) : evM m x = 1 := by
  induction m generalizing x with
  | nil => rfl
  | cons a m ih => rw [evM, h, one_pow, one_mul, ih fun i => h _]

/-- The scaling factors of the variables. -/
def scale (N : ℕ) (r y : ℂ) (i : ℕ) : ℂ := if i < N then r else if i = N then y else 1

theorem evM_scale (m : List ℕ) : ∀ (N : ℕ) (r y : ℂ),
    evM m (scale N r y) = r ^ (m.take N).sum * y ^ m.getD N 0 := by
  induction m with
  | nil => simp [evM]
  | cons a m ih =>
    intro N r y
    cases N with
    | zero =>
      rw [evM, evM_one m fun i => by simp [scale]]
      simp [scale]
    | succ N =>
      have e : (fun i => scale (N + 1) r y (i + 1)) = scale N r y := by
        funext i
        simp [scale]
      rw [evM, e, ih]
      simp only [scale, Nat.succ_pos, ite_true, List.take_succ_cons, List.sum_cons, pow_add,
        List.getD_cons_succ]
      ring

theorem cext_scale (α : Fin N → ℝ) (r : ℝ) (y : ℂ) :
    cext (fun i => r * α i) y = fun i => scale N r y i * cext α 1 i := by
  funext i
  unfold cext scale
  by_cases h : i < N
  · simp [h]
  · by_cases h1 : i = N <;> simp [h, h1]

/-- **A homogeneous polynomial.** -/
theorem ev_hom {D e : ℕ} {p : Poly} (h : hom N D e p = true) (α : Fin N → ℝ) (r : ℝ) (y : ℂ) :
    ev p (cext (fun i => r * α i) y) = (r : ℂ) ^ D * y ^ e * ev p (cext α 1) := by
  rw [ev, ev, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun m hm => ?_
  obtain ⟨h1, h2⟩ := of_decide_eq_true (List.all_eq_true.1 h m hm)
  rw [cext_scale, evM_mul, evM_scale, h1, h2]
  ring

/-! ### Real values -/

/-- The value of the monomial with the exponents `m` in the parameters of the lines. -/
def linePow (α : Fin N → ℝ) (m : List ℕ) : ℝ := (evM (m.take N) (cext α 1)).re

/-- The variables are positive reals. -/
private theorem evM_pos (m : List ℕ) : ∀ x : ℕ → ℂ, (∀ i, ∃ t : ℝ, 0 < t ∧ x i = t) →
    ∃ t : ℝ, 0 < t ∧ evM m x = t := by
  induction m with
  | nil => exact fun _ _ => ⟨1, one_pos, by simp [evM]⟩
  | cons a m ih =>
    intro x hx
    obtain ⟨t, t0, ht⟩ := ih (fun i => x (i + 1)) fun i => hx _
    obtain ⟨v, v0, hv⟩ := hx 0
    exact ⟨v ^ a * t, by positivity, by rw [evM, ht, hv]; push_cast; ring⟩

private theorem cext_pos {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) (i : ℕ) :
    ∃ t : ℝ, 0 < t ∧ cext α 1 i = t := by
  unfold cext
  split
  · exact ⟨_, hα _, rfl⟩
  · exact ⟨1, one_pos, by simp⟩

private theorem linePow_pos {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) (m : List ℕ) :
    0 < linePow α m := by
  obtain ⟨t, t0, ht⟩ := evM_pos (m.take N) _ (cext_pos hα)
  rwa [linePow, ht, Complex.ofReal_re]

private theorem evM_take (m : List ℕ) : ∀ (k : ℕ) (x : ℕ → ℂ), (∀ i, k ≤ i → x i = 1) →
    evM (m.take k) x = evM m x := by
  induction m with
  | nil => simp
  | cons a m ih =>
    intro k x hx
    cases k with
    | zero => rw [List.take_zero, evM, evM_one (a :: m) fun i => hx i (Nat.zero_le _)]
    | succ k =>
      rw [List.take_succ_cons, evM, evM, ih k _ fun i hi => hx _ (by omega)]

private theorem evM_real {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) (m : List ℕ) :
    evM m (cext α 1) = linePow α m := by
  obtain ⟨t, -, ht⟩ := evM_pos (m.take N) _ (cext_pos hα)
  rw [linePow, ht, Complex.ofReal_re, ← ht]
  refine (evM_take m N _ fun i hi => ?_).symm
  unfold cext
  rw [dite_eq_right (by omega)]
  split <;> rfl

/-- The value of a polynomial with the coefficients one. -/
private def unitVal (α : Fin N → ℝ) (p : Poly) : ℝ := (p.map fun m => linePow α m.1).sum

private theorem ev_real {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) {p : Poly} (h : unit N p = true) :
    ev p (cext α 1) = unitVal α p := by
  unfold unitVal
  induction p with
  | nil => simp [ev]
  | cons m p ih =>
    simp only [unit, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h ih
    have := ih h.2
    simp only [ev, List.map_cons, List.sum_cons] at this ⊢
    rw [this, h.1.1, evM_real hα]
    push_cast
    ring

private theorem evM_zip (m : List ℕ) : ∀ (k : List ℕ) (x : ℕ → ℂ), m.length = k.length →
    evM (List.zipWith (· + ·) m k) x = evM m x * evM k x := by
  induction m with
  | nil =>
    intro k x h
    obtain rfl : k = [] := List.length_eq_zero_iff.1 h.symm
    simp [evM]
  | cons a m ih =>
    intro k x h
    cases k with
    | nil => simp at h
    | cons b k =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.zipWith_cons_cons, evM, ih k _ h, pow_add]
      ring

private theorem unitVal_nonneg {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) (p : Poly) : 0 ≤ unitVal α p :=
  List.sum_nonneg fun x hx => by
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 hx
    exact (linePow_pos hα _).le

private theorem unitVal_pos {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) {p : Poly} (h : p ≠ []) :
    0 < unitVal α p := by
  cases p with
  | nil => exact absurd rfl h
  | cons m p =>
    rw [unitVal, List.map_cons, List.sum_cons]
    exact add_pos_of_pos_of_nonneg (linePow_pos hα _) (unitVal_nonneg hα p)

private theorem prods_sum {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) {p q : Poly} (hp : unit N p = true)
    (hq : unit N q = true) :
    ((prods N p q).map (linePow α)).sum = unitVal α p * unitVal α q := by
  induction p with
  | nil => simp [prods, unitVal]
  | cons m p ih =>
    simp only [unit, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp ih
    have h1 := ih hp.2
    simp only [prods, unitVal, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, List.map_map] at h1 ⊢
    rw [h1, add_mul]
    congr 1
    rw [← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun k hk => ?_
    have hk' := of_decide_eq_true (List.all_eq_true.1 hq k hk)
    have e : (evM (List.zipWith (· + ·) (m.1.take N) (k.1.take N)) (cext α 1)) =
        ((linePow α m.1 * linePow α k.1 : ℝ) : ℂ) := by
      rw [evM_zip _ _ _ (by simp [hp.1.2, hk'.2]), evM_real hα, evM_real hα]
      simp [linePow, List.take_take]
    have e2 : (List.zipWith (· + ·) (m.1.take N) (k.1.take N)).take N =
        List.zipWith (· + ·) (m.1.take N) (k.1.take N) :=
      List.take_of_length_le (by simp)
    simp only [Function.comp]
    rw [linePow, e2, e, Complex.ofReal_re]

/-- The momentum part of the exponent is at most the other part. -/
private theorem dominated {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) {a b c : Poly}
    (ha : unit N a = true) (hc : unit N c = true)
    (h : (b.map fun m => m.1.take N).Subperm (prods N a c)) :
    unitVal α b ≤ unitVal α a * unitVal α c := by
  rw [← prods_sum hα ha hc]
  obtain ⟨l, h1, h2⟩ := h
  have e : unitVal α b = ((b.map fun m => m.1.take N).map (linePow α)).sum := by
    rw [unitVal, List.map_map]
    congr 1
    refine List.map_congr_left fun m _ => ?_
    simp [linePow, List.take_take]
  rw [e, ← (h1.map (linePow α)).sum_eq]
  refine (h2.map (linePow α)).sum_le_sum fun x hx => ?_
  obtain ⟨m, -, rfl⟩ := List.mem_map.1 hx
  exact (linePow_pos hα _).le

/-! ### The terms along a ray -/

/-- The coefficient of a monomial in the atoms. -/
private def atomVal (S : Data) (α : Fin N → ℝ) (m : List (ℕ × ℕ)) : ℂ := S.evA m (cext α 1)

private theorem evA_scale {S : Data} {m : List (ℕ × ℕ)} (h : ∀ p ∈ m, atomOK N S p.1 = true)
    (α : Fin N → ℝ) {r : ℝ} (hr : 0 < r) (y : ℂ) :
    (r : ℂ) ^ downDeg N S m * S.evA m (cext (fun i => r * α i) y) =
      (r : ℂ) ^ upDeg N S m * y ^ expDeg N S m * atomVal S α m := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  induction m with
  | nil => simp [downDeg, upDeg, expDeg, atomVal, Data.evA]
  | cons p m ih =>
    have h1 := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    have h2 := h p List.mem_cons_self
    simp only [atomOK, Bool.and_eq_true] at h2
    simp only [downDeg, upDeg, expDeg, atomVal, Data.evA, List.map_cons, List.sum_cons,
      List.prod_cons] at h1 ⊢
    rw [ev_hom h2.1, ev_hom h2.2, pow_zero, mul_one]
    set v := ev (S.p (S.at p.1).2) (cext α 1)
    set w := ev (S.at p.1).1 (cext α 1)
    set a := headDeg N (S.at p.1).1
    set b := headDeg N (S.p (S.at p.1).2)
    set e := headExp N (S.at p.1).1
    have k : (r : ℂ) ^ (b * p.2) * ((r : ℂ) ^ a * y ^ e * w / ((r : ℂ) ^ b * v)) ^ p.2 =
        (r : ℂ) ^ (a * p.2) * y ^ (e * p.2) * (w / v) ^ p.2 := by
      rw [pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow, ← mul_pow]
      congr 1
      rcases eq_or_ne v 0 with hv | hv
      · simp [hv]
      · field_simp
    calc _ = ((r : ℂ) ^ (b * p.2) * ((r : ℂ) ^ a * y ^ e * w / ((r : ℂ) ^ b * v)) ^ p.2) *
          ((r : ℂ) ^ (m.map fun p => headDeg N (S.p (S.at p.1).2) * p.2).sum *
            (m.map fun p => (ev (S.at p.1).1 (cext (fun i => r * α i) y) /
              ev (S.p (S.at p.1).2) (cext (fun i => r * α i) y)) ^ p.2).prod) := by ring
      _ = _ := by
        rw [k, h1]
        ring

/-- The term of `poly_control` for a monomial of the term `X`. -/
private def monoOf (N Q : ℕ) (S : Data) (d : ℂ) (α : Fin N → ℝ) (X : Term)
    (m : List ℤ × List (ℕ × ℕ)) : Mono where
  c := evC m.1 d * atomVal S α m.2 * ev (S.p X.u) (cext α 1) ^ (-d / 2)
  a := upDeg N S m.2 + Q - (downDeg N S m.2 + expDeg N S m.2 / 2)
  b := expDeg N S m.2 / 2
  M := unitVal α (S.p (X.ex.getD 0 (0, 0)).1)
  R := unitVal α (S.p (X.ex.getD 1 (0, 0)).1) / unitVal α (S.p (X.ex.getD 1 (0, 0)).2)

/-- The common factor of the determinants. -/
private def common (L : ℕ) (d : ℂ) (r : ℝ) : ℂ := ((r ^ L : ℝ) : ℂ) ^ (-d / 2)

private theorem hom_unit_p0 {S : Data} (h : S.p 0 = [(List.replicate (N + 1) 0, 1)])
    (x : ℕ → ℂ) : ev (S.p 0) x = 1 := by
  have k : ∀ (n : ℕ) (x : ℕ → ℂ), evM (List.replicate n 0) x = 1 := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun x => by rw [List.replicate_succ, evM, ih, pow_zero, one_mul]
  simp [h, ev, k]

private theorem term_mono {L Q D : ℕ} {S : Data} (h0 : S.p 0 = [(List.replicate (N + 1) 0, 1)])
    {X : Term} (hX : exOK N L S X = true) {m : List ℤ × List (ℕ × ℕ)}
    (hm : monoOK N Q D S m.2 = true) (d : ℂ) {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) :
    (monoOf N Q S d α X m).OK D ∧ ∀ (r : ℝ), 0 < r → ∀ y : ℂ,
      (r : ℂ) ^ Q * (evC m.1 d * S.evA m.2 (cext (fun i => r * α i) y) *
        ev (S.p X.u) (cext (fun i => r * α i) y) ^ (-d / 2) *
        Complex.exp (-(X.ex.map fun e => ev (S.p e.1) (cext (fun i => r * α i) y) /
          ev (S.p e.2) (cext (fun i => r * α i) y)).sum)) =
        common L d r * (monoOf N Q S d α X m).val r (r * y ^ 2) := by
  obtain ⟨u, ex, num⟩ := X
  unfold exOK at hX
  split at hX
  case h_2 => exact absurd hX (by simp)
  case h_1 a z b c hex =>
    simp only at hex
    subst hex
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hX
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, hu⟩, ha⟩, ua⟩, hb⟩, ub⟩, hc⟩, uc⟩, nc⟩, uu⟩, hs⟩ := hX
    simp only [monoOK, Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨hat, he, hQ, hD, hD'⟩ := hm
    have nc' : S.p c ≠ [] := fun h => by simp [h] at nc
    have vc := unitVal_pos hα nc'
    constructor
    · refine ⟨?_, hD', div_nonneg (unitVal_nonneg hα _) vc.le, ?_⟩
      · simp only [monoOf]
        omega
      · simp only [monoOf, List.getD_cons_zero, List.getD_cons_succ]
        rw [div_le_iff₀ vc]
        exact dominated hα ua uc hs
    · intro r hr y
      have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
      have eU : ev (S.p u) (cext (fun i => r * α i) y) ^ (-d / 2) =
          common L d r * ev (S.p u) (cext α 1) ^ (-d / 2) := by
        rw [ev_hom hu, pow_zero, mul_one, ev_real hα uu, ← Complex.ofReal_pow,
          Complex.mul_cpow_ofReal_nonneg (by positivity) (unitVal_nonneg hα _), common]
      have eE : -(ev (S.p a) (cext (fun i => r * α i) y) / 1 +
          ev (S.p b) (cext (fun i => r * α i) y) / ev (S.p c) (cext (fun i => r * α i) y)) =
          -((r : ℂ) * (unitVal α (S.p a) : ℝ)) -
            r * y ^ 2 * ((unitVal α (S.p b) / unitVal α (S.p c) : ℝ) : ℂ) := by
        have vc' : ((unitVal α (S.p c) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 vc.ne'
        rw [ev_hom ha, ev_hom hb, ev_hom hc, ev_real hα ua, ev_real hα ub, ev_real hα uc]
        change -((r : ℂ) ^ 1 * y ^ 0 * (unitVal α (S.p a) : ℝ) / 1 +
          (r : ℂ) ^ (headDeg N (S.p c) + 1) * y ^ 2 * (unitVal α (S.p b) : ℝ) /
            ((r : ℂ) ^ headDeg N (S.p c) * y ^ 0 * (unitVal α (S.p c) : ℝ))) = _
        push_cast
        field_simp
        ring
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        hom_unit_p0 h0, eU, eE]
      have eA := evA_scale (S := S) (m := m.2)
        (fun p hp => List.all_eq_true.1 hat p hp) α hr y
      set up := upDeg N S m.2
      set dn := downDeg N S m.2
      set ed := expDeg N S m.2 / 2 with hed
      have pq : (r : ℂ) ^ Q * S.evA m.2 (cext (fun i => r * α i) y) =
          (r : ℂ) ^ (up + Q - (dn + ed)) * (r * y ^ 2) ^ ed * atomVal S α m.2 := by
        have k0 : (r : ℂ) ^ dn ≠ 0 := pow_ne_zero _ hr'
        refine mul_left_cancel₀ k0 ?_
        calc _ = (r : ℂ) ^ Q * ((r : ℂ) ^ dn * S.evA m.2 (cext (fun i => r * α i) y)) := by ring
          _ = (r : ℂ) ^ (Q + up) * y ^ expDeg N S m.2 * atomVal S α m.2 := by
            rw [eA, pow_add]
            ring
          _ = (r : ℂ) ^ (dn + (up + Q - (dn + ed)) + ed) * y ^ (2 * ed) * atomVal S α m.2 := by
            rw [he]
            congr 3
            omega
          _ = _ := by
            rw [pow_add, pow_add, mul_pow, pow_mul]
            ring
      simp only [Mono.val, monoOf, List.getD_cons_zero, List.getD_cons_succ]
      calc _ = ((r : ℂ) ^ Q * S.evA m.2 (cext (fun i => r * α i) y)) * (evC m.1 d *
            (common L d r * ev (S.p u) (cext α 1) ^ (-d / 2)) *
              Complex.exp (-((r : ℂ) * (unitVal α (S.p a) : ℝ)) -
                r * y ^ 2 * ((unitVal α (S.p b) / unitVal α (S.p c) : ℝ) : ℂ))) := by ring
        _ = _ := by
          rw [pq]
          ring

/-- The terms of `poly_control` for a table. -/
private def tableMono (N Q : ℕ) (S : Data) (d : ℂ) (α : Fin N → ℝ) : List Mono :=
  S.terms.flatMap fun X => X.num.map (monoOf N Q S d α X)

private theorem table_mono {L Q D : ℕ} {S : Data} (h : shapeOK N L Q D S = true) (d : ℂ)
    {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) :
    (tableMono N Q S d α).length ≤ (S.terms.flatMap fun X => X.num).length ∧
    (∀ p ∈ tableMono N Q S d α, p.OK D) ∧ ∀ (r : ℝ), 0 < r → ∀ y : ℂ,
      (r : ℂ) ^ Q * cdens S d (fun i => r * α i) y =
        common L d r * monoSum (tableMono N Q S d α) r (r * y ^ 2) := by
  simp only [shapeOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨h0, -⟩, h1⟩ := h
  refine ⟨by simp [tableMono, List.length_flatMap], fun p hp => ?_, fun r hr y => ?_⟩
  · obtain ⟨X, hX, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hp
    exact (term_mono h0 (h1 X hX).1 ((h1 X hX).2 m hm) d hα).1
  · unfold cdens tableMono monoSum
    generalize S.terms = T at h1 ⊢
    induction T with
    | nil => simp
    | cons X T ih =>
      have i1 := ih fun Y hY => h1 Y (List.mem_cons_of_mem _ hY)
      obtain ⟨x1, x2⟩ := h1 X List.mem_cons_self
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append,
        mul_add] at i1 ⊢
      rw [i1]
      congr 1
      rw [Data.tval, ← List.sum_map_mul_left, List.map_map, mul_assoc, ← List.sum_map_mul_right,
        ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun m hm => ?_
      have k := (term_mono h0 x1 (x2 m hm) d hα).2 r hr y
      simp only [Function.comp]
      rw [← k]
      ring

/-! ### The bound -/

/-- The density at real momentum. -/
theorem cdens_real {L Q D : ℕ} {S : Data} (h : shapeOK N L Q D S = true) (d : ℂ) (α : Fin N → ℝ)
    (y : ℝ) : S.dens d (Fan.point α y) = cdens S d α y := by
  simp only [shapeOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hn := h.1.2
  rw [Data.dens, ext_point, cdens, Finset.prod_eq_one fun i _ => ?_, one_mul]
  rw [hn i (List.mem_range.2 i.2)]
  simp

private theorem major_scale {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) {α : Fin N → ℝ}
    (hα : ∀ i, 0 < α i) {r : ℝ} (hr : 1 / 4 ≤ r) (hr' : r ≤ 1) :
    Fan.major δ (fun i => r * α i) ≤ 16 ^ N * Fan.major δ α := by
  have hr0 : 0 < r := by linarith
  have k : ∀ x : ℝ, 0 < x → logMajor δ (r * x) ≤ 16 * logMajor δ x := by
    intro x hx
    rw [← pMaj_one (mul_pos hr0 hx), ← pMaj_one hx, pMaj₁, pMaj₁, Real.log_mul hr0.ne' hx.ne']
    have hl : |Real.log r| = -Real.log r := abs_of_nonpos (Real.log_nonpos hr0.le hr')
    have e1 : Real.exp (-(δ * |Real.log r + Real.log x|)) ≤
        r⁻¹ * Real.exp (-(δ * |Real.log x|)) := by
      rw [← Real.exp_log (inv_pos.2 hr0), Real.log_inv, ← Real.exp_add, Real.exp_le_exp, ← hl]
      have h1 : |Real.log x| ≤ |Real.log r + Real.log x| + |Real.log r| := by
        have := abs_sub (Real.log r + Real.log x) (Real.log r)
        rwa [add_sub_cancel_left] at this
      have h2 := mul_le_mul_of_nonneg_left h1 hδ
      have h3 := mul_le_mul_of_nonneg_right hδ' (abs_nonneg (Real.log r))
      rw [mul_add] at h2
      linarith
    have e2 : r⁻¹ ≤ 4 := by
      rw [inv_le_comm₀ hr0 (by norm_num)]
      linarith
    have e3 := Real.exp_pos (-(δ * |Real.log x|))
    have i0 := inv_pos.2 hr0
    calc Real.exp (-(δ * |Real.log r + Real.log x|)) / (r * x)
        ≤ r⁻¹ * Real.exp (-(δ * |Real.log x|)) / (r * x) := by gcongr
      _ = r⁻¹ * r⁻¹ * (Real.exp (-(δ * |Real.log x|)) / x) := by field_simp
      _ ≤ 4 * 4 * (Real.exp (-(δ * |Real.log x|)) / x) := by gcongr
      _ = _ := by norm_num
  unfold Fan.major
  refine (Finset.prod_le_prod₀ (fun i _ => logMajor_nonneg (mul_pos hr0 (hα i)))
    fun i _ => k _ (hα i)).trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **The density at complex momentum** has the majorant of the density at real momentum. -/
theorem cdens_le {L Q D : ℕ} {S : Data} {K : ℝ} (h : shapeOK N L Q D S = true)
    (hK : TableMajor N S K) : ∃ K', 0 ≤ K' ∧ ∀ d : ℂ, ‖d - 4‖ ≤ 1 / 6 → ∀ α : Fin N → ℝ,
      (∀ i, 0 < α i) → ∀ y : ℂ, ‖y ^ 2‖ ≤ 1 / 4 →
        ‖cdens S d α y‖ ≤ K' * Fan.major (1 / 34) α := by
  obtain ⟨G, C, hC, H⟩ := poly_control (S.terms.flatMap fun X => X.num).length D
  have K0 := hK.1
  refine ⟨C * (G * (G * (K * (16 ^ N * 2)))), by positivity, fun d hd α hα y hy => ?_⟩
  obtain ⟨m1, m2, m3⟩ := table_mono h d hα
  have hM : 0 ≤ Fan.major (1 / 34) α := Fan.major_nonneg hα
  have hre : 0 ≤ d.re := by
    have h1 := (Complex.abs_re_le_norm (d - 4)).trans hd
    have h2 := (abs_le.1 h1).1
    simp only [Complex.sub_re, Complex.re_ofNat] at h2
    linarith
  have e1 : cdens S d α y = monoSum (tableMono N Q S d α) 1 (y ^ 2) := by
    have k := m3 1 one_pos y
    simpa [common] using k
  rw [e1]
  refine (H _ m1 m2 _ hy).trans ?_
  rw [mul_assoc C]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have key : ∀ k ∈ Finset.range G, ∀ j ∈ Finset.range G,
      ‖monoSum (tableMono N Q S d α) ((1 / 4 + j * gridStep G : ℝ) : ℂ)
        ((5 / 8 + k * gridStep G - (1 / 4 + j * gridStep G) : ℝ) : ℂ)‖ ≤
        K * (16 ^ N * 2) * Fan.major (1 / 34) α := by
    intro k _ j hj
    have g0 := gridStep_pos G
    have g1 := gridStep_le (Finset.mem_range.1 hj).le
    have g2 : 0 ≤ j * gridStep G := by positivity
    have g3 : 0 ≤ k * gridStep G := by positivity
    set r := 1 / 4 + j * gridStep G with hr
    set v := 5 / 8 + k * gridStep G - r with hv
    have r1 : 1 / 4 ≤ r := by linarith
    have r2 : r ≤ 3 / 8 := by linarith
    have r0 : 0 < r := by linarith
    have v1 : 1 / 4 ≤ v := by linarith
    have hq : 1 / 4 ≤ v / r := by
      rw [le_div_iff₀ r0]
      linarith
    have hy0 : 0 < √(v / r) := Real.sqrt_pos.2 (by linarith)
    have hy1 : (√(v / r))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hy0 two_pos]
      refine Real.le_sqrt_of_sq_le ?_
      linarith
    have a1 := m3 r r0 (√(v / r) : ℝ)
    have a2 : (r : ℂ) * ((√(v / r) : ℝ) : ℂ) ^ 2 = (v : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith), ← Complex.ofReal_mul,
        mul_div_cancel₀ _ r0.ne']
    rw [a2, ← cdens_real h] at a1
    have c1 : 1 ≤ ‖common L d r‖ := by
      rw [common, Complex.norm_cpow_eq_rpow_re_of_pos (pow_pos r0 L)]
      refine Real.one_le_rpow_of_pos_of_le_one_of_nonpos (pow_pos r0 L)
        (pow_le_one₀ r0.le (by linarith)) ?_
      rw [neg_div, Complex.neg_re, Complex.div_ofNat_re]
      linarith
    have c2 : ‖(r : ℂ) ^ Q‖ ≤ 1 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg r0.le]
      exact pow_le_one₀ r0.le (by linarith)
    have rα (i : Fin N) : 0 < r * α i := mul_pos r0 (hα i)
    calc _ ≤ ‖common L d r‖ * ‖monoSum (tableMono N Q S d α) r v‖ :=
          le_mul_of_one_le_left (norm_nonneg _) c1
      _ = ‖(r : ℂ) ^ Q‖ * ‖S.dens d (Fan.point (fun i => r * α i) √(v / r))‖ := by
          rw [← norm_mul, ← a1, norm_mul]
      _ ≤ ‖S.dens d (Fan.point (fun i => r * α i) √(v / r))‖ :=
          mul_le_of_le_one_left (norm_nonneg _) c2
      _ ≤ K * pMaj (1 / 34) (Fan.point (fun i => r * α i) √(v / r)) :=
          hK.2 d hd _ (Fan.point_pos rα hy0)
      _ ≤ K * (Fan.major (1 / 34) (fun i => r * α i) * (√(v / r))⁻¹) :=
          mul_le_mul_of_nonneg_left (Fan.pMaj_point (by norm_num) rα hy0) K0
      _ ≤ K * (16 ^ N * Fan.major (1 / 34) α * 2) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ hy1 (inv_nonneg.2 hy0.le)
            (by positivity)) K0
          exact major_scale (by norm_num) (by norm_num) hα r1 (by linarith)
      _ = _ := by ring
  refine (Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun j hj => key k hk j hj).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- **The density is an entire function** of the squared external momentum. -/
theorem cdens_entire {L Q D : ℕ} {S : Data} (h : shapeOK N L Q D S = true) (d : ℂ)
    {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) :
    Differentiable ℂ fun z : ℂ => cdens S d α (z ^ (((2 : ℕ) : ℂ)⁻¹)) := by
  obtain ⟨-, -, m3⟩ := table_mono h d hα
  have e : (fun z : ℂ => cdens S d α (z ^ (((2 : ℕ) : ℂ)⁻¹))) =
      fun z => monoSum (tableMono N Q S d α) 1 z := by
    funext z
    have k := m3 1 one_pos (z ^ (((2 : ℕ) : ℂ)⁻¹))
    rw [Complex.cpow_nat_inv_pow z two_ne_zero] at k
    simpa [common] using k
  rw [e]
  unfold monoSum
  generalize tableMono N Q S d α = l
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons]
    refine Differentiable.fun_add ?_ ih
    unfold Mono.val
    fun_prop

/-- The density at complex momentum is measurable. -/
theorem cdens_measurable (S : Data) (d : ℂ) :
    Measurable fun q : (Fin N → ℝ) × ℂ => cdens S d q.1 (q.2 ^ (((2 : ℕ) : ℂ)⁻¹)) := by
  have hx (i : ℕ) : Measurable fun q : (Fin N → ℝ) × ℂ =>
      cext q.1 (q.2 ^ (((2 : ℕ) : ℂ)⁻¹)) i := by
    unfold cext
    split
    · fun_prop
    · split
      · fun_prop
      · exact measurable_const
  have he (p : Poly) : Measurable fun q : (Fin N → ℝ) × ℂ =>
      ev p (cext q.1 (q.2 ^ (((2 : ℕ) : ℂ)⁻¹))) :=
    ev_measurable p (fun i (q : (Fin N → ℝ) × ℂ) => cext q.1 (q.2 ^ (((2 : ℕ) : ℂ)⁻¹)) i) hx
  unfold cdens
  refine list_sum_measurable (fun X (q : (Fin N → ℝ) × ℂ) =>
    S.tval X d (cext q.1 (q.2 ^ (((2 : ℕ) : ℂ)⁻¹)))) S.terms fun X => ?_
  unfold Data.tval
  refine Measurable.mul (Measurable.mul ?_ ((he _).pow_const _)) ?_
  · refine list_sum_measurable (fun (m : List ℤ × List (ℕ × ℕ)) (q : (Fin N → ℝ) × ℂ) =>
      evC m.1 d * S.evA m.2 (cext q.1 (q.2 ^ (((2 : ℕ) : ℂ)⁻¹)))) X.num
        fun m => Measurable.const_mul ?_ _
    exact list_prod_measurable (fun (p : ℕ × ℕ) (q : (Fin N → ℝ) × ℂ) =>
      (ev (S.at p.1).1 (cext q.1 (q.2 ^ (((2 : ℕ) : ℂ)⁻¹))) /
        ev (S.p (S.at p.1).2) (cext q.1 (q.2 ^ (((2 : ℕ) : ℂ)⁻¹)))) ^ p.2) m.2
          fun p => ((he _).div (he _)).pow_const _
  · exact (list_sum_measurable (fun (e : ℕ × ℕ) (q : (Fin N → ℝ) × ℂ) =>
      ev (S.p e.1) (cext q.1 (q.2 ^ (((2 : ℕ) : ℂ)⁻¹))) /
        ev (S.p e.2) (cext q.1 (q.2 ^ (((2 : ℕ) : ℂ)⁻¹)))) X.ex fun e =>
          (he _).div (he _)).neg.cexp

/-- The density at complex momentum is continuous at `d = 4`. -/
theorem cdens_continuousAt (S : Data) (α : Fin N → ℝ) (y : ℂ) :
    ContinuousAt (fun d : ℝ => cdens S d α y) 4 := by
  have h : ContinuousAt (fun d : ℂ => cdens S d α y) ((4 : ℝ) : ℂ) := by
    refine tendsto_list_sum S.terms fun X _ => ?_
    refine Tendsto.mul (Tendsto.mul ?_ ?_) tendsto_const_nhds
    · exact tendsto_list_sum X.num fun m _ => ((evC_continuous m.1).tendsto _).mul_const _
    · exact ContinuousAt.const_cpow (f := fun d : ℂ => -d / 2)
        ((continuous_id.neg.div_const 2).continuousAt) (Or.inr (by norm_num))
  exact ContinuousAt.comp (f := fun d : ℝ => (d : ℂ)) h Complex.continuous_ofReal.continuousAt

end

end QED.FourLoop.QuenchedLoop.Num
end
