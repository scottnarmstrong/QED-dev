/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.Statement
public import QED.FourLoop.SetOneD.Num.WordMatrix
public import QED.FourLoop.SetOneD.SparsePoly
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The density of a label as a polynomial times a Gaussian integral

The derivatives in the variables of the scalar products of `Label.gauss` are `Label.gauss` times a
polynomial in the entries of `covE`, the entries of `meanE`, `s` and `d`. For at most three loop
momenta the polynomial is `wick`, computed by a rule for each scalar product; `lower_gauss` proves
this where the determinant of the loop momenta does not vanish.

The variables of the polynomials are numbered: `0, …, 5` are the entries `00, 01, 02, 11, 12, 22`
of `covE`, `6, 7, 8` the entries of `meanE`, `9` is `s`, `10` is `d` and `11` is `schur`.
-/

@[expose] public section

open Matrix QED.DimReg

namespace QED.FourLoop.QuenchedLoop.Num

noncomputable section

/-! ### Derivatives of polynomials -/

/-- The derivative of a monomial, if the variable `i` has the derivative `δ i`. -/
def diffMon (δ : ℕ → Sparse) : List ℕ → Sparse
  | [] => []
  | i :: v => Sparse.mul (δ i) [(1, v)] ++ Sparse.scale 1 [i] (diffMon δ v)

/-- The derivative of a polynomial, if the variable `i` has the derivative `δ i`. -/
def diffS (δ : ℕ → Sparse) (p : Sparse) : Sparse :=
  p.flatMap fun m => Sparse.scale m.1 [] (diffMon δ m.2)

theorem hasDerivAt_diffMon {δ : ℕ → Sparse} {e : ℝ → ℕ → ℝ} {t c : ℝ}
    (h : ∀ i, HasDerivAt (fun r => e r i) (c * Sparse.val (e t) (δ i)) t) : ∀ v : List ℕ,
    HasDerivAt (fun r => (v.map (e r)).prod) (c * Sparse.val (e t) (diffMon δ v)) t
  | [] => by simpa [diffMon] using hasDerivAt_const t (1 : ℝ)
  | i :: v => by
    simp only [List.map_cons, List.prod_cons]
    refine ((h i).mul (hasDerivAt_diffMon h v)).congr_deriv ?_
    simp only [diffMon, Sparse.val_append, Sparse.val_mul, Sparse.val_scale, Sparse.val_cons,
      Sparse.val_nil, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Int.cast_one]
    ring

theorem hasDerivAt_diffS {δ : ℕ → Sparse} {e : ℝ → ℕ → ℝ} {t c : ℝ}
    (h : ∀ i, HasDerivAt (fun r => e r i) (c * Sparse.val (e t) (δ i)) t) (p : Sparse) :
    HasDerivAt (fun r => Sparse.val (e r) p) (c * Sparse.val (e t) (diffS δ p)) t := by
  induction p with
  | nil => simpa [diffS] using hasDerivAt_const t (0 : ℝ)
  | cons m p ih =>
    simp only [Sparse.val_cons]
    refine (((hasDerivAt_diffMon h m.2).const_mul (m.1 : ℝ)).add ih).congr_deriv ?_
    simp only [diffS, List.flatMap_cons, Sparse.val_append, Sparse.val_scale, List.map_nil,
      List.prod_nil]
    ring

/-! ### The rule for a scalar product -/

/-- The number of the entry `a b` of `covE`. -/
def covIx (a b : ℕ) : ℕ := if a ≤ b then a * (5 - a) / 2 + b else b * (5 - b) / 2 + a

/-- The entry `a b` of `covE` for `L` loop momenta. -/
def covV (L a b : ℕ) : Sparse := if a < L ∧ b < L then [(1, [covIx a b])] else []

/-- The entry `a` of `meanE` for `L` loop momenta. -/
def meanV (L a : ℕ) : Sparse := if a < L then [(1, [6 + a])] else [(1, [])]

/-- Twice minus the derivative of the entry `c e` of `covE` in the scalar product `a · b`. -/
def covD (L a b c e : ℕ) : Sparse :=
  Sparse.mul (covV L c a) (covV L b e) ++ Sparse.mul (covV L c b) (covV L a e)

/-- Twice minus the derivative of the entry `c` of `meanE` in the scalar product `a · b`. -/
def meanD (L a b c : ℕ) : Sparse :=
  Sparse.mul (covV L c a) (meanV L b) ++ Sparse.mul (covV L c b) (meanV L a)

/-- Twice minus the derivatives of the variables in the scalar product `a · b`. -/
def varD (L a b : ℕ) : ℕ → Sparse
  | 0 => covD L a b 0 0
  | 1 => covD L a b 0 1
  | 2 => covD L a b 0 2
  | 3 => covD L a b 1 1
  | 4 => covD L a b 1 2
  | 5 => covD L a b 2 2
  | 6 => meanD L a b 0
  | 7 => meanD L a b 1
  | 8 => meanD L a b 2
  | 11 => Sparse.scale (-2) [] (Sparse.mul (meanV L a) (meanV L b))
  | _ => []

/-- Twice the effect of the scalar product `a · b`. -/
def wickOne (L a b : ℕ) (p : Sparse) : Sparse :=
  (Sparse.mul (Sparse.scale 1 [10] (covV L a b)) p ++
    Sparse.mul (Sparse.scale 2 [9] (Sparse.mul (meanV L a) (meanV L b))) p) ++ diffS (varD L a b) p

/-- **The polynomial of a list of scalar products**, times two to the number of factors. -/
def wick (L : ℕ) : List (ℕ × ℕ) → Sparse
  | [] => [(1, [])]
  | p :: l => wickOne L p.1 p.2 (wick L l)

/-! ### The values of the variables -/

section Env

variable {L : ℕ}

/-- The entries of `covE` for natural numbers. -/
def covN (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) (a b : ℕ) : ℝ :=
  if h : a < L ∧ b < L then covE Q ⟨a, by omega⟩ ⟨b, by omega⟩ else 0

/-- The entries of `meanE` for natural numbers. -/
def meanN (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) (a : ℕ) : ℝ :=
  if h : a < L then meanE Q ⟨a, by omega⟩ else 1

/-- **The values of the variables.** -/
def env (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) (d s : ℝ) : ℕ → ℝ
  | 0 => covN Q 0 0
  | 1 => covN Q 0 1
  | 2 => covN Q 0 2
  | 3 => covN Q 1 1
  | 4 => covN Q 1 2
  | 5 => covN Q 2 2
  | 6 => meanN Q 0
  | 7 => meanN Q 1
  | 8 => meanN Q 2
  | 9 => s
  | 10 => d
  | 11 => schur Q
  | _ => 0

variable {Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ} {d s : ℝ}

theorem covN_symm (hQ : Q.IsSymm) (a b : ℕ) : covN Q a b = covN Q b a := by
  unfold covN
  by_cases h : a < L ∧ b < L
  · rw [dite_eq_left h, dite_eq_left h.symm, covE_symm hQ]
  · rw [dite_eq_right h, dite_eq_right fun h' => h h'.symm]

theorem val_covV (hL : L ≤ 3) (hQ : Q.IsSymm) (a b : ℕ) :
    Sparse.val (env Q d s) (covV L a b) = covN Q a b := by
  unfold covV
  split
  · next h =>
    obtain ⟨ha, hb⟩ : a < 3 ∧ b < 3 := by omega
    rw [Sparse.val_cons]
    interval_cases a <;> interval_cases b <;>
      simp [covIx, env, covN_symm hQ 1 0, covN_symm hQ 2 0, covN_symm hQ 2 1]
  · next h => simp [covN, h]

theorem val_meanV (hL : L ≤ 3) (a : ℕ) :
    Sparse.val (env Q d s) (meanV L a) = meanN Q a := by
  unfold meanV
  split
  · next h =>
    have ha : a < 3 := by omega
    rw [Sparse.val_cons]
    interval_cases a <;> simp [env]
  · next h => simp [meanN, h, Sparse.val_cons]

/-- The form of the scalar product `p.1 · p.2`. -/
def dotForm (L : ℕ) (p : ℕ × ℕ) : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ := fun i j =>
  ((if (i : ℕ) = p.1 ∧ (j : ℕ) = p.2 then 1 else 0) +
    if (i : ℕ) = p.2 ∧ (j : ℕ) = p.1 then 1 else 0) / 2

theorem dotForm_symm (p : ℕ × ℕ) : (dotForm L p).IsSymm := by
  ext i j
  simp only [transpose_apply, dotForm, and_comm (a := (j : ℕ) = p.1),
    and_comm (a := (j : ℕ) = p.2)]
  rw [add_comm]

theorem ite_split (P P' R R' : Prop) [Decidable P] [Decidable P'] [Decidable R] [Decidable R']
    (x y : ℝ) : x * (((if P ∧ P' then 1 else 0) + if R ∧ R' then 1 else 0) / 2) * y =
      ((if P then x else 0) * (if P' then y else 0) +
        (if R then x else 0) * if R' then y else 0) / 2 := by
  by_cases h1 : P <;> by_cases h2 : P' <;> by_cases h3 : R <;> by_cases h4 : R' <;>
    simp [h1, h2, h3, h4] <;> ring

theorem sum_dotForm {p : ℕ × ℕ} (h1 : p.1 ≤ L) (h2 : p.2 ≤ L) (f g : Fin (L + 1) → ℝ) :
    ∑ i, ∑ j, f i * dotForm L p i j * g j =
      (f ⟨p.1, by omega⟩ * g ⟨p.2, by omega⟩ + f ⟨p.2, by omega⟩ * g ⟨p.1, by omega⟩) / 2 := by
  set a : Fin (L + 1) := ⟨p.1, by omega⟩ with ha
  set b : Fin (L + 1) := ⟨p.2, by omega⟩ with hb
  have e (i j : Fin (L + 1)) : f i * dotForm L p i j * g j =
      ((if i = a then f i else 0) * (if j = b then g j else 0) +
        (if i = b then f i else 0) * if j = a then g j else 0) / 2 := by
    have h (i : Fin (L + 1)) : ((i : ℕ) = p.1 ↔ i = a) ∧ ((i : ℕ) = p.2 ↔ i = b) := by
      simp only [ha, hb, Fin.ext_iff, and_self]
    simp only [dotForm, (h _).1, (h _).2]
    exact ite_split _ _ _ _ _ _
  simp only [e, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem covE_eq (i j : Fin (L + 1)) : covE Q i j = covN Q i j := by
  unfold covN
  split
  · rfl
  · next h =>
    have : i = Fin.last L ∨ j = Fin.last L := by
      simp only [Fin.ext_iff, Fin.val_last]; omega
    rcases this with rfl | rfl <;> simp

theorem meanE_eq (i : Fin (L + 1)) : meanE Q i = meanN Q i := by
  unfold meanN
  split
  · rfl
  · next h =>
    have : i = Fin.last L := by simp only [Fin.ext_iff, Fin.val_last]; omega
    subst this
    simp

variable {p : ℕ × ℕ} (h1 : p.1 ≤ L) (h2 : p.2 ≤ L) (hU : (loopBlock Q).det ≠ 0) (t₀ : ℝ)

include h1 h2 hU

theorem hasDerivAt_covN (a b : ℕ) : HasDerivAt (fun t => covN (Q + (t - t₀) • dotForm L p) a b)
    (-1 / 2 * (covN Q a p.1 * covN Q p.2 b + covN Q a p.2 * covN Q p.1 b)) t₀ := by
  by_cases h : a < L ∧ b < L
  · have h3 := hasDerivAt_covE (B := dotForm L p) t₀ hU ⟨a, by omega⟩ ⟨b, by omega⟩
    have e (Q' : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) : covN Q' a b =
        covE Q' ⟨a, by omega⟩ ⟨b, by omega⟩ := dite_eq_left h
    simp only [e]
    refine h3.congr_deriv ?_
    have h4 := sum_dotForm h1 h2 (fun i => covE Q ⟨a, by omega⟩ i) fun j => covE Q j ⟨b, by omega⟩
    rw [Finset.sum_comm] at h4
    simp only [Matrix.mul_apply, Finset.sum_mul, h4]
    simp only [covE_eq]
    ring
  · have h3 (Q' : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) : covN Q' a b = 0 := by
      simp only [covN, dite_eq_right h]
    simp only [h3]
    refine (hasDerivAt_const t₀ (0 : ℝ)).congr_deriv ?_
    rw [not_and_or] at h
    rcases h with h | h <;> simp [covN, h]

theorem hasDerivAt_meanN (a : ℕ) : HasDerivAt (fun t => meanN (Q + (t - t₀) • dotForm L p) a)
    (-1 / 2 * (covN Q a p.1 * meanN Q p.2 + covN Q a p.2 * meanN Q p.1)) t₀ := by
  by_cases h : a < L
  · have h3 := hasDerivAt_meanE (B := dotForm L p) t₀ hU ⟨a, by omega⟩
    have e (Q' : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) : meanN Q' a =
        meanE Q' ⟨a, by omega⟩ := dite_eq_left h
    simp only [e]
    refine h3.congr_deriv ?_
    have h4 := sum_dotForm h1 h2 (fun i => covE Q ⟨a, by omega⟩ i) (meanE Q)
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← mul_assoc, h4]
    simp only [covE_eq, meanE_eq]
    ring
  · simp only [meanN, dite_eq_right h]
    refine (hasDerivAt_const t₀ (1 : ℝ)).congr_deriv ?_
    simp [covN, h]

omit hU in
theorem trace_dotForm (hQ : Q.IsSymm) : (covE Q * dotForm L p).trace = covN Q p.1 p.2 := by
  have h3 (i : Fin (L + 1)) := sum_dotForm h1 h2 (fun j => covE Q i j) fun j =>
    if j = i then 1 else 0
  have h4 (i : Fin (L + 1)) : (covE Q * dotForm L p) i i =
      (covE Q i ⟨p.1, by omega⟩ * (if (⟨p.2, by omega⟩ : Fin (L + 1)) = i then 1 else 0) +
        covE Q i ⟨p.2, by omega⟩ * if (⟨p.1, by omega⟩ : Fin (L + 1)) = i then 1 else 0) / 2 := by
    rw [← h3, Matrix.mul_apply]
    simp
  simp only [trace, Matrix.diag_apply, h4, ← Finset.sum_div, Finset.sum_add_distrib, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, covE_eq]
  rw [covN_symm hQ p.2 p.1]
  ring

omit hU in
theorem value_dotForm : meanE Q ⬝ᵥ (dotForm L p *ᵥ meanE Q) = meanN Q p.1 * meanN Q p.2 := by
  have h3 := sum_dotForm h1 h2 (meanE Q) (meanE Q)
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← mul_assoc, h3]
  simp only [meanE_eq]
  ring

theorem hasDerivAt_env (hL : L ≤ 3) (hQ : Q.IsSymm) (i : ℕ) :
    HasDerivAt (fun t => env (Q + (t - t₀) • dotForm L p) d s i)
      (-1 / 2 * Sparse.val (env (Q + (t₀ - t₀) • dotForm L p) d s) (varD L p.1 p.2 i)) t₀ := by
  rw [sub_self, zero_smul, add_zero]
  have c (a b : ℕ) := hasDerivAt_covN h1 h2 hU t₀ a b
  have m (a : ℕ) := hasDerivAt_meanN h1 h2 hU t₀ a
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 =>
    simp only [varD, covD, Sparse.val_append, Sparse.val_mul, val_covV hL hQ]
    exact c _ _
  | 6 | 7 | 8 =>
    simp only [varD, meanD, Sparse.val_append, Sparse.val_mul, val_covV hL hQ, val_meanV hL]
    exact m _
  | 9 | 10 => simpa [varD, env] using hasDerivAt_const t₀ _
  | 11 =>
    have h3 := hasDerivAt_schur (B := dotForm L p) t₀ hU hQ (dotForm_symm p)
    refine h3.congr_deriv ?_
    rw [value_dotForm h1 h2]
    simp only [varD, Sparse.val_scale, Sparse.val_mul, val_meanV hL, List.map_nil, List.prod_nil]
    push_cast
    ring
  | _ + 12 => simpa [varD, env] using hasDerivAt_const t₀ (0 : ℝ)

end Env

/-! ### Labels -/

namespace Label

variable (S : Sector) (d s : ℝ)

theorem gauss_schur (x : ℕ → ℝ) : gauss S d s x = (loopBlock (form S x)).det ^ (-d / 2) *
    Real.exp (-(∑ k ∈ Finset.range S.lines.length, ((S.lines.getD k (0, [])).1 : ℝ) * x k) -
      s * schur (form S x)) := rfl

theorem form_symm (x : ℕ → ℝ) : (form S x).IsSymm := by
  ext i j
  simp only [transpose_apply, form]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => mul_right_comm _ _ _
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [and_comm (a := (j : ℕ) = _)]
    rw [add_comm (ite _ _ _)]

/-- The variable of a scalar product. -/
theorem form_update (x : ℕ → ℝ) {j : ℕ} (hj : j < S.dots.length) (t : ℝ) :
    form S (Function.update x (S.lines.length + j) t) = form S x +
      (t - x (S.lines.length + j)) • dotForm S.loops (S.dots.getD j (0, 0)) := by
  ext a b
  have h1 : ∀ k ∈ Finset.range S.lines.length,
      Function.update x (S.lines.length + j) t k = x k := fun k hk => by
    rw [Function.update_of_ne]
    have := Finset.mem_range.1 hk
    omega
  simp only [form, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, dotForm]
  rw [Finset.sum_congr rfl fun k hk => by rw [h1 k hk], add_assoc]
  congr 1
  rw [← Finset.sum_erase_add _ _ (Finset.mem_range.2 hj), Function.update_self,
    ← Finset.sum_erase_add _ _ (Finset.mem_range.2 hj), add_assoc]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Function.update_of_ne]
    have := Finset.ne_of_mem_erase hk
    omega
  · ring

theorem mass_update (x : ℕ → ℝ) (j : ℕ) (t : ℝ) :
    ∑ k ∈ Finset.range S.lines.length, ((S.lines.getD k (0, [])).1 : ℝ) *
      Function.update x (S.lines.length + j) t k =
        ∑ k ∈ Finset.range S.lines.length, ((S.lines.getD k (0, [])).1 : ℝ) * x k := by
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Function.update_of_ne]
  have := Finset.mem_range.1 hk
  omega

/-- At most three loop momenta, and scalar products of these and the external momentum. -/
def _root_.QED.FourLoop.QuenchedLoop.Num.Sector.ok (S : Sector) : Bool :=
  decide (S.loops ≤ 3) && S.dots.all fun p => decide (p.1 ≤ S.loops) && decide (p.2 ≤ S.loops)

variable {S} (hS : S.ok = true)

include hS

theorem dots_le {j : ℕ} : (S.dots.getD j (0, 0)).1 ≤ S.loops ∧
    (S.dots.getD j (0, 0)).2 ≤ S.loops := by
  simp only [Sector.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hS
  by_cases hj : j < S.dots.length
  · have e : S.dots.getD j (0, 0) = S.dots[j] := by simp [List.getD, hj]
    rw [e]
    exact hS.2 _ (List.getElem_mem hj)
  · have e : S.dots.getD j (0, 0) = (0, 0) := by simp [List.getD, not_lt.1 hj]
    rw [e]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩

theorem hasDerivAt_gauss {x : ℕ → ℝ} (hU : (loopBlock (form S x)).det ≠ 0) {j : ℕ}
    (hj : j < S.dots.length) :
    let p := S.dots.getD j (0, 0)
    HasDerivAt (fun t => gauss S d s (Function.update x (S.lines.length + j) t))
      (gauss S d s x * (-1 / 2 * (d * covN (form S x) p.1 p.2 +
        2 * s * (meanN (form S x) p.1 * meanN (form S x) p.2)))) (x (S.lines.length + j)) := by
  intro p
  obtain ⟨h1, h2⟩ := dots_le hS (j := j)
  set t₀ := x (S.lines.length + j)
  have hQ := form_symm S x
  have a := hasDerivAt_detE (B := dotForm S.loops p) t₀ hU
  have b := hasDerivAt_schur (B := dotForm S.loops p) t₀ hU hQ (dotForm_symm p)
  rw [trace_dotForm h1 h2 hQ] at a
  rw [value_dotForm h1 h2] at b
  have e : form S x + (t₀ - t₀) • dotForm S.loops p = form S x := by simp
  have c := (a.rpow_const (p := -d / 2) (.inl (by rw [e]; exact hU))).mul
    ((b.const_mul s).const_sub
      (-(∑ k ∈ Finset.range S.lines.length, ((S.lines.getD k (0, [])).1 : ℝ) * x k))).exp
  simp only [e] at c
  simp only [gauss_schur, form_update S x hj, mass_update]
  refine c.congr_deriv ?_
  rw [Real.rpow_sub_one hU]
  field_simp
  ring

/-- **The derivatives in the variables of the scalar products.** -/
theorem lower_gauss : ∀ {l : List ℕ}, (∀ j ∈ l, j < S.dots.length) → ∀ {x : ℕ → ℝ},
    (loopBlock (form S x)).det ≠ 0 →
    lower (l.map (S.lines.length + ·)) (gauss S d s) x = gauss S d s x *
      (Sparse.val (env (form S x) d s) (wick S.loops (l.map fun j => S.dots.getD j (0, 0))) /
        2 ^ l.length)
  | [], _, x, _ => by simp [lower, wick, Sparse.val_cons]
  | j :: l, hl, x, hU => by
    have hj := hl j List.mem_cons_self
    obtain ⟨h1, h2⟩ := dots_le hS (j := j)
    have hL : S.loops ≤ 3 := by
      simp only [Sector.ok, Bool.and_eq_true, decide_eq_true_eq] at hS
      exact hS.1
    set p := S.dots.getD j (0, 0) with hp
    set t₀ := x (S.lines.length + j) with ht
    have hQ := form_symm S x
    set W := wick S.loops (l.map fun j => S.dots.getD j (0, 0)) with hW
    have e0 : form S x + (t₀ - t₀) • dotForm S.loops p = form S x := by simp
    have h3 : ∀ᶠ t in nhds t₀, (loopBlock (form S x + (t - t₀) • dotForm S.loops p)).det ≠ 0 :=
      (hasDerivAt_detE (B := dotForm S.loops p) t₀ hU).continuousAt.eventually_ne
        (by rw [e0]; exact hU)
    have h4 : (fun t => lower (l.map (S.lines.length + ·)) (gauss S d s)
        (Function.update x (S.lines.length + j) t)) =ᶠ[nhds t₀] fun t =>
          gauss S d s (Function.update x (S.lines.length + j) t) *
            (Sparse.val (env (form S x + (t - t₀) • dotForm S.loops p) d s) W /
              2 ^ l.length) := by
      filter_upwards [h3] with t ht
      rw [← form_update S x hj] at ht ⊢
      exact lower_gauss (fun i hi => hl i (List.mem_cons_of_mem _ hi)) ht
    have h5 : HasDerivAt (fun t => Sparse.val (env (form S x + (t - t₀) • dotForm S.loops p) d s)
        W) (-1 / 2 * Sparse.val (env (form S x + (t₀ - t₀) • dotForm S.loops p) d s)
          (diffS (varD S.loops p.1 p.2) W)) t₀ :=
      hasDerivAt_diffS (hasDerivAt_env h1 h2 hU t₀ hL hQ) W
    have h6 := (hasDerivAt_gauss d s hS hU hj).fun_mul (h5.div_const (2 ^ l.length))
    have h7 : lower ((j :: l).map (S.lines.length + ·)) (gauss S d s) x =
        -deriv (fun t => lower (l.map (S.lines.length + ·)) (gauss S d s)
          (Function.update x (S.lines.length + j) t)) t₀ := rfl
    rw [h7, h4.deriv_eq, h6.deriv, e0, Function.update_eq_self]
    simp only [List.map_cons, wick, ← hp, ← hW, wickOne, Sparse.val_append, Sparse.val_mul,
      Sparse.val_scale, val_covV hL hQ, val_meanV hL, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, List.length_cons, pow_succ]
    simp only [env]
    push_cast
    field_simp
    ring

end Label

end

end QED.FourLoop.QuenchedLoop.Num
