/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.EndRowSound
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The rows at a singular end for a system in another variable

A system `Y' = a(T) Y` with rational coefficients is given in the variable `T`. Near a singular end
the variable is `x` in `(0, 1]` with `T = P(x) / R(x)`, and the functions are `x ^ p i * Y i`. The
test `linkTest` compares the matrix of a `Cert` with the system in the variable `T`, entry by
entry, by identities between polynomials. `Cert.Passed.conditions_of_link` is the result for the
solutions of the system in the variable `T`.
-/

@[expose] public section

open Finset
open QED.Quadrature.ListPoly (ev ev_nil ev_cons)
open QED.Quadrature.ComplexPanel (stairVal)

namespace QED.Quadrature.EndRow

/-- The coefficients of `R ^ d * l(P / R)`. -/
def subst (P R : List ℤ) (l : List ℤ) : ℕ → List ℤ := List.rec (fun _ => []) (fun c _ ih d =>
  ladd (lscale c (Nat.rec [1] (fun _ r => lmul R r) d)) (lmul P (ih (Nat.sub d 1)))) l

theorem ev_pow (R : List ℤ) (x : ℝ) : ∀ d : ℕ,
    ev (Nat.rec [1] (fun _ r => lmul R r) d : List ℤ) x = ev R x ^ d
  | 0 => by simp [ev_cons, ev_nil]
  | d + 1 => by
    have h : (Nat.rec [1] (fun _ r => lmul R r) (d + 1) : List ℤ) =
      lmul R (Nat.rec [1] (fun _ r => lmul R r) d) := rfl
    rw [h, ev_lmul, ev_pow R x d, pow_succ]
    ring

theorem ev_subst {P R : List ℤ} {x : ℝ} (hR : ev R x ≠ 0) : ∀ (l : List ℤ) (d : ℕ),
    l.length ≤ d + 1 → ev (subst P R l d) x = ev R x ^ d * ev l (ev P x / ev R x)
  | [], _, _ => by simp [subst, ev_nil]
  | c :: l, d, h => by
    have e : subst P R (c :: l) d = ladd (lscale c (Nat.rec [1] (fun _ r => lmul R r) d))
      (lmul P (subst P R l (d - 1))) := rfl
    rw [e, ev_ladd, ev_lscale, ev_lmul, ev_pow, ev_cons]
    rcases d with _ | d
    · obtain rfl : l = [] := by simpa using h
      simp [subst, ev_nil]
    · rw [Nat.add_sub_cancel, ev_subst hR l d (by simpa using h)]
      field_simp
      ring

/-- The derivative of a polynomial, times `x`. -/
def lslope (m : ℕ) (l : List ℤ) : List ℤ :=
  List.rec (fun _ => []) (fun c _ ih m => Int.mul (Int.ofNat m) c :: ih (Nat.add m 1)) l m

theorem lslope_cons (m : ℕ) (c : ℤ) (l : List ℤ) :
    lslope m (c :: l) = (m * c : ℤ) :: lslope (m + 1) l := rfl

theorem ev_lslope_succ (x : ℝ) : ∀ (l : List ℤ) (m : ℕ),
    ev (lslope (m + 1) l) x = ev (lslope m l) x + ev l x
  | [], _ => by simp [lslope, ev_nil]
  | c :: l, m => by
    rw [lslope_cons, lslope_cons, ev_cons, ev_cons, ev_cons, ev_lslope_succ x l (m + 1)]
    push_cast
    ring

theorem hasDerivAt_ev (x : ℝ) (hx : x ≠ 0) : ∀ l : List ℤ,
    HasDerivAt (ev l) (ev (lslope 0 l) x / x) x
  | [] => by
    have : ev [] = fun _ => (0 : ℝ) := funext fun x => ev_nil x
    rw [this]
    simpa [lslope, ev_nil] using hasDerivAt_const x (0 : ℝ)
  | c :: l => by
    have : ev (c :: l) = fun x => (c : ℝ) + x * ev l x := funext fun x => ev_cons c l x
    rw [this]
    refine (((hasDerivAt_id x).mul (hasDerivAt_ev x hx l)).const_add (c : ℝ)).congr_deriv ?_
    rw [lslope_cons, ev_cons, zero_add, ev_lslope_succ]
    simp only [id]
    push_cast
    field_simp
    ring

/-- The numerator of `x T'(x)` for `T = P / R`. -/
def wronsk (P R : List ℤ) : List ℤ :=
  ladd (lmul (lslope 0 P) R) (lscale (-1) (lmul P (lslope 0 R)))

theorem hasDerivAt_quot {P R : List ℤ} {x : ℝ} (hx : x ≠ 0) (hR : ev R x ≠ 0) :
    HasDerivAt (fun x => ev P x / ev R x) (ev (wronsk P R) x / (x * ev R x ^ 2)) x := by
  refine ((hasDerivAt_ev x hx P).div (hasDerivAt_ev x hx R) hR).congr_deriv ?_
  rw [wronsk, ev_ladd, ev_lscale, ev_lmul, ev_lmul]
  push_cast
  field_simp
  ring

/-! ### The comparison -/

/-- The monomial `x ^ k`. -/
def mono (k : ℕ) : List ℤ := Nat.rec [1] (fun _ r => 0 :: r) k

theorem ev_mono (x : ℝ) : ∀ k, ev (mono k) x = x ^ k
  | 0 => by simp [mono, ev_cons, ev_nil]
  | k + 1 => by
    have h : mono (k + 1) = 0 :: mono k := rfl
    rw [h, ev_cons, ev_mono x k, pow_succ]
    push_cast
    ring

namespace Cert
variable (C : Cert)

/-- The denominator of a row in the variable `x`. -/
def linkDen (P R : List ℤ) (D : List ℤ) : List ℤ := lmul (lmul R R) (subst P R D D.length)

/-- **The test for the entry `(i, l)`** of the matrix, with the numerator `N` and the denominator
`D` in the variable `T`; `p` and `p'` are the powers for the functions `i` and `l`. -/
def linkTest (P R N D : List ℤ) (p p' i l : ℕ) : Bool :=
  and (Nat.ble N.length D.length)
    (same (lmul (mono p') (lmul (C.ent i l) (linkDen P R D)))
      (lmul (C.den.getD i []) (ladd
        (cond (Nat.beq i l) (lscale (Int.ofNat p) (lmul (mono p') (linkDen P R D))) [])
        (lmul (mono p) (lmul (wronsk P R) (subst P R N D.length))))))

/-- The data of the system in the variable `T`: the numerators and the denominators. -/
structure Sys where
  num : ℕ → ℕ → List ℤ
  den : ℕ → List ℤ
  p : ℕ → ℕ

/-- The matrix of the system. -/
noncomputable def Sys.a (S : Sys) (T : ℝ) (i l : ℕ) : ℝ := ev (S.num i l) T / ev (S.den i) T

/-- The test for all entries. -/
def linkAll (P R : List ℤ) (S : Sys) : Bool := allB C.n fun i => allB C.n fun l =>
  C.linkTest P R (S.num i l) (S.den i) (S.p i) (S.p l) i l

variable {C} {s : ℕ}

/-- The matrix in the variable `x`. -/
theorem Passed.entry (H : C.Passed s) {P R : List ℤ} {S : Sys} (hl : C.linkAll P R S = true)
    {x : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) (hR : ev R x ≠ 0) (i l : Fin C.n)
    (hD : ev (S.den i) (ev P x / ev R x) ≠ 0) :
    C.A x i l * x ^ S.p l = (if i = l then (S.p i : ℝ) * x ^ S.p l else 0) +
      x ^ S.p i * (ev (wronsk P R) x / ev R x ^ 2) * S.a (ev P x / ev R x) i l := by
  have h := allB_get (allB_get hl i i.2) l l.2
  rw [linkTest, Bool.and_eq_true] at h
  have h1 : (S.num i l).length ≤ (S.den i).length := Nat.le_of_ble_eq_true h.1
  have h2 := ev_eq_of_same h.2 (x := x) (by rwa [abs_of_pos hx])
  obtain ⟨-, h3, -, -⟩ := H.growth hx.le hx1 i
  have e0 : ev (cond (Nat.beq (i : ℕ) l) (lscale (Int.ofNat (S.p i))
      (lmul (mono (S.p l)) (linkDen P R (S.den i)))) []) x =
      if i = l then (S.p i : ℝ) * (x ^ S.p l * ev (linkDen P R (S.den i)) x) else 0 := by
    by_cases hil : i = l
    · rw [ite_eq_left hil, hil, Nat.beq_refl, Bool.cond_true, ev_lscale, ev_lmul, ev_mono]
      simp
    · have h4 : Nat.beq (i : ℕ) l = false :=
        Bool.eq_false_iff.2 fun h => hil (Fin.ext (Nat.eq_of_beq_eq_true h))
      rw [ite_eq_right hil, h4, Bool.cond_false, ev_nil]
  have e1 : ev (linkDen P R (S.den i)) x =
      ev R x ^ 2 * (ev R x ^ (S.den i).length * ev (S.den i) (ev P x / ev R x)) := by
    rw [linkDen, ev_lmul, ev_lmul, ev_subst hR _ _ (by omega)]
    ring
  rw [ev_lmul, ev_lmul, ev_lmul, ev_ladd, ev_lmul, ev_lmul, ev_mono, ev_mono, e0, e1,
    ev_subst hR _ _ (by omega)] at h2
  rw [A, Sys.a]
  set D := ev (S.den i) (ev P x / ev R x)
  set N := ev (S.num i l) (ev P x / ev R x)
  set G := ev R x ^ (S.den i).length with hG
  have hG0 : G ≠ 0 := pow_ne_zero _ hR
  have h3' := h3.ne'
  by_cases hil : i = l
  · rw [ite_eq_left hil] at h2 ⊢
    field_simp
    have h5 : G * (x ^ S.p l * ev (C.ent i l) x * ev R x ^ 2 * D) = G * (ev (C.den.getD i []) x *
        ((S.p i : ℝ) * x ^ S.p l * ev R x ^ 2 * D + x ^ S.p i * ev (wronsk P R) x * N)) := by
      linear_combination h2
    have h6 := mul_left_cancel₀ hG0 h5
    linear_combination h6
  · rw [ite_eq_right hil] at h2 ⊢
    field_simp
    have h5 : G * (x ^ S.p l * ev (C.ent i l) x * ev R x ^ 2 * D) = G * (ev (C.den.getD i []) x *
        (x ^ S.p i * ev (wronsk P R) x * N)) := by
      linear_combination h2
    have h6 := mul_left_cancel₀ hG0 h5
    linear_combination h6

/-- The functions `x ^ p i * Y i` solve the system in the variable `x`. -/
theorem Passed.hasDerivAt_of_link (H : C.Passed s) {P R : List ℤ} {S : Sys}
    (hl : C.linkAll P R S = true) {Y r : ℝ → Fin C.n → ℝ} {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1)
    (hR0 : ev R x ≠ 0) (hD : ∀ i : Fin C.n, ev (S.den i) (ev P x / ev R x) ≠ 0) (i : Fin C.n)
    (hY : HasDerivAt (fun T => Y T i)
      (∑ l : Fin C.n, S.a (ev P x / ev R x) i l * Y (ev P x / ev R x) l +
        r (ev P x / ev R x) i) (ev P x / ev R x)) :
    HasDerivAt (fun x => x ^ S.p i * Y (ev P x / ev R x) i)
      (x⁻¹ * ∑ l, C.A x i l * (x ^ S.p l * Y (ev P x / ev R x) l) +
        x ^ S.p i * (ev (wronsk P R) x / (x * ev R x ^ 2)) * r (ev P x / ev R x) i) x := by
  have hx0 := hx.1.ne'
  have e1 := (hasDerivAt_pow (S.p i) x).mul (hY.comp x (hasDerivAt_quot hx0 hR0))
  refine e1.congr_deriv ?_
  simp only [Function.comp_apply]
  have e2 : ∑ l, C.A x i l * (x ^ S.p l * Y (ev P x / ev R x) l) =
      S.p i * x ^ S.p i * Y (ev P x / ev R x) i + x ^ S.p i * (ev (wronsk P R) x / ev R x ^ 2) *
        ∑ l : Fin C.n, S.a (ev P x / ev R x) i l * Y (ev P x / ev R x) l := by
    have e3 : ∀ l, C.A x i l * (x ^ S.p l * Y (ev P x / ev R x) l) =
        (if i = l then (S.p i : ℝ) * x ^ S.p l * Y (ev P x / ev R x) l else 0) +
          x ^ S.p i * (ev (wronsk P R) x / ev R x ^ 2) *
            (S.a (ev P x / ev R x) i l * Y (ev P x / ev R x) l) := by
      intro l
      rw [← mul_assoc, H.entry hl hx.1 hx.2 hR0 i l (hD i), add_mul]
      split_ifs <;> ring
    simp only [e3, sum_add_distrib, ← mul_sum]
    simp
  rw [e2]
  have e4 : (S.p i : ℝ) * x ^ (S.p i - 1) = S.p i * x ^ S.p i * x⁻¹ := by
    rcases Nat.eq_zero_or_pos (S.p i) with h0 | h0
    · simp [h0]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h0
      rw [hk]
      simp only [zero_add, Nat.add_sub_cancel, pow_succ]
      field_simp
  rw [e4]
  field_simp
  ring

/-- **The conditions at a singular end** for a solution `Y` of the system in the variable `T`, up
to the inhomogeneity `r`. -/
theorem Passed.conditions_of_link (H : C.Passed s) {P R : List ℤ} {S : Sys}
    (hl : C.linkAll P R S = true) {Y r : ℝ → Fin C.n → ℝ} {M ρ τ ζ : ℝ}
    (hR : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ev R x ≠ 0)
    (hD : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ i : Fin C.n, ev (S.den i) (ev P x / ev R x) ≠ 0)
    (hY : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ i, HasDerivAt (fun T => Y T i)
      (∑ l : Fin C.n, S.a (ev P x / ev R x) i l * Y (ev P x / ev R x) l +
        r (ev P x / ev R x) i) (ev P x / ev R x))
    (hr : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ i : Fin C.n, x ^ S.p i * (|ev (wronsk P R) x| / ev R x ^ 2) *
      |r (ev P x / ev R x) i| ≤ C.w i * (ρ * x ^ τ))
    (h1 : ∀ i : Fin C.n, |Y (ev P 1 / ev R 1) i| ≤ C.w i * M) (hM : 0 ≤ M) (hρ : 0 ≤ ρ)
    (hf : Filter.Tendsto (fun x => x ^ (-(C.h : ℤ)) *
      ∑ i : Fin C.n, (C.f.getD i 0 : ℝ) * (x ^ S.p i * Y (ev P x / ev R x) i))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ζ)) (hτ : (C.h + 1 + C.kk : ℝ) ≤ τ)
    (c : Fin C.chains.length) (hc : (C.ch c).k ≤ C.kk) {β γ : ℕ} (he : C.errorTest β γ c = true)
    {j : ℕ} (hj : j < C.J) :
    |∑ i : Fin C.n, (stairVal 1 (C.qs c j i) : ℝ) / (C.ch c).Δ * Y (ev P 1 / ev R 1) i -
      if (C.ch c).k = C.kk ∧ j = 0 then ζ else 0| ≤ (M + ρ) / 2 ^ β + 2 ^ γ * ρ := by
  have key := H.conditions (U := fun x i => x ^ S.p i * Y (ev P x / ev R x) i)
    (r := fun x i => x ^ S.p i * (ev (wronsk P R) x / (x * ev R x ^ 2)) * r (ev P x / ev R x) i)
    (M := M) (ρ := ρ) (τ := τ) (fun x hx i => ?_) (fun x hx i => ?_) (fun i => ?_) hM hρ hf hτ c hc
    he hj
  · simpa using key
  · exact H.hasDerivAt_of_link hl hx (hR x hx) (hD x hx) i (hY x hx i)
  · have hx0 := hx.1
    have h2 := hr x hx i
    have e1 : |x ^ S.p i * (ev (wronsk P R) x / (x * ev R x ^ 2)) * r (ev P x / ev R x) i| =
        (x ^ S.p i * (|ev (wronsk P R) x| / ev R x ^ 2) * |r (ev P x / ev R x) i|) / x := by
      rw [abs_mul, abs_mul, abs_div, abs_mul, abs_of_pos hx0, abs_of_pos (pow_pos hx0 _),
        abs_of_nonneg (sq_nonneg (ev R x))]
      field_simp
    rw [e1, div_le_iff₀ hx0]
    refine h2.trans_eq ?_
    rw [Real.rpow_sub_one hx0.ne']
    field_simp
  · simpa using h1 i

/-- **The conditions for the distance to an approximate solution.** `U` solves the system, and `V`
solves it up to `x r`. The rows give conditions for `U - V` at `x = 1`. -/
theorem Passed.conditions_sub (H : C.Passed s) {U V r : ℝ → Fin C.n → ℝ} {M ρ τ ζ ζ' : ℝ}
    (hU : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ i,
      HasDerivAt (fun x => U x i) (x⁻¹ * ∑ l, C.A x i l * U x l) x)
    (hV : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ i,
      HasDerivAt (fun x => V x i) (x⁻¹ * ∑ l, C.A x i l * V x l + r x i) x)
    (hr : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ i, |r x i| ≤ C.w i * (ρ * x ^ (τ - 1)))
    (h1 : ∀ i, |U 1 i - V 1 i| ≤ C.w i * M) (hM : 0 ≤ M) (hρ : 0 ≤ ρ)
    (hf : Filter.Tendsto (fun x => x ^ (-(C.h : ℤ)) * ∑ i : Fin C.n, (C.f.getD i 0 : ℝ) * U x i)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ζ))
    (hf' : Filter.Tendsto (fun x => x ^ (-(C.h : ℤ)) * ∑ i : Fin C.n, (C.f.getD i 0 : ℝ) * V x i)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ζ')) (hτ : (C.h + 1 + C.kk : ℝ) ≤ τ)
    (c : Fin C.chains.length) (hc : (C.ch c).k ≤ C.kk) {β γ : ℕ} (he : C.errorTest β γ c = true)
    {j : ℕ} (hj : j < C.J) :
    |∑ i : Fin C.n, (stairVal 1 (C.qs c j i) : ℝ) / (C.ch c).Δ * (U 1 i - V 1 i) -
      if (C.ch c).k = C.kk ∧ j = 0 then ζ - ζ' else 0| ≤ (M + ρ) / 2 ^ β + 2 ^ γ * ρ := by
  refine H.conditions (U := fun x i => U x i - V x i) (r := fun x i => -r x i) (τ := τ)
    (fun x hx i => ?_) (fun x hx i => by rw [abs_neg]; exact hr x hx i) h1 hM hρ ?_ hτ c hc he hj
  · refine ((hU x hx i).sub (hV x hx i)).congr_deriv ?_
    simp only [mul_sub, sum_sub_distrib]
    ring
  · refine (hf.sub hf').congr fun x => ?_
    simp only [mul_sub, sum_sub_distrib]

end Cert

end QED.Quadrature.EndRow
end
