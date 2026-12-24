/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.IBPCertFamily
public import QED.Algebra.IBPCertSym
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Set (e): checks of changes of loop momenta between integral families

The bridges of set (e) to the Laporta-Remiddi masters identify integrals of different families
by changes of loop momenta `k ↦ A k + b p`. This file has the computable checks of such a
substitution against the two family files, and their meaning. All families have three loop
momenta and one external momentum `p`, so a substitution is a `4 × 4` integer matrix `T` acting
on `q = (k₁, k₂, k₃, p)` (row `u` is the image of `q_u`; the last row keeps `p`).

The integrand is read through a symmetric matrix `s` of scalar products `s_uv = q_u · q_v`:
the propagator `a` of the family `F` is `bridgeProp F a s`, and after `q ↦ T q` the scalar
products are `bridgeGram T s`.

## Main statements

* `QED.ThreeLoopE.SetECert.bridgeLineMaps_sound`: if `bridgeLineMaps F G T a b` holds then
  `D_a^F(T q) = D_b^G(q)`.
* `QED.ThreeLoopE.SetECert.bridgeCornerOk`, `bridgePermOk`: the checks that `T` carries the
  lines of a corner integral of `F` onto those of one of `G`, and all nine denominators of `F`
  onto a permutation of those of `G`.
* `QED.ThreeLoopE.SetECert.bridgePerm_sound`: if `bridgePermOk F G σ T` holds then the
  integrand of `F` at any index vector `ν`, after `q ↦ T q`, is that of `G` at `permLabel σ ν`.
* `QED.ThreeLoopE.SetECert.bridgeRel_sound`: if `bridgeRelOk F G ν T rows rhs` holds then the
  integrand of `F` at the index vector `ν`, after `q ↦ T q`, equals the combination `rhs` of
  integrands of `G`. This covers numerators.
* `QED.ThreeLoopE.SetECert.bridge_sum_relabel`: rewriting a combination of master integrals
  by the identifications `BridgeCrossHold`.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetECert

open QED.Algebra.IBPCert

/-! ### Propagators and substitutions -/

/-- The propagator `D_a` of `F` at the scalar products `s_uv = q_u · q_v`. -/
def bridgeProp {K : Type*} [Ring K] (F : Family) (a : ℕ) (s : ℕ → ℕ → K) : K :=
  (∑ u ∈ Finset.range 4, ∑ v ∈ Finset.range 4, (get2 (F.quad.getD a []) u v : K) * s u v)
    + (F.const.getD a 0 : K)

/-- The scalar products of `T q`, from those of `q`. -/
def bridgeGram {K : Type*} [Ring K] (T : List (List ℤ)) (s : ℕ → ℕ → K) (u v : ℕ) : K :=
  ∑ x ∈ Finset.range 4, ∑ y ∈ Finset.range 4, (get2 T u x : K) * (get2 T v y : K) * s x y

/-- Twice the symmetric coefficient of `q_u · q_v` in `D_a`. -/
def bridgeForm (F : Family) (a u v : ℕ) : ℤ :=
  get2 (F.quad.getD a []) u v + get2 (F.quad.getD a []) v u

/-- Twice the symmetric coefficient of `q_x · q_y` in `D_a(T q)`. -/
def bridgeSubstForm (F : Family) (T : List (List ℤ)) (a x y : ℕ) : ℤ :=
  ((List.range 4).map fun u => ((List.range 4).map fun v =>
    get2 T u x * bridgeForm F a u v * get2 T v y).sum).sum

/-- The determinant of the loop-momentum block of `T`. -/
def bridgeDet (T : List (List ℤ)) : ℤ :=
  get2 T 0 0 * (get2 T 1 1 * get2 T 2 2 - get2 T 1 2 * get2 T 2 1)
    - get2 T 0 1 * (get2 T 1 0 * get2 T 2 2 - get2 T 1 2 * get2 T 2 0)
    + get2 T 0 2 * (get2 T 1 0 * get2 T 2 1 - get2 T 1 1 * get2 T 2 0)

/-- `T` is a change of loop momenta of unit Jacobian which keeps `p`. -/
def bridgeUnimodular (T : List (List ℤ)) : Bool :=
  (bridgeDet T == 1 || bridgeDet T == -1) && T.getD 3 [] == [0, 0, 0, 1]

/-- `D_a^F(T q) = D_b^G(q)`: equal quadratic forms in `(k₁, k₂, k₃, p)` and equal constants. -/
def bridgeLineMaps (F G : Family) (T : List (List ℤ)) (a b : ℕ) : Bool :=
  ((List.range 4).all fun x => (List.range 4).all fun y =>
    bridgeSubstForm F T a x y == bridgeForm G b x y) && F.const.getD a 0 == G.const.getD b 0

/-- The lines of a corner index vector. -/
def bridgeLines (F : Family) (ν : List ℤ) : List ℕ :=
  (List.range F.nProp).filter fun a => ν.getD a 0 == 1

/-- `T` is unimodular, keeps `p` and carries the lines of the `F` corner `ν` one for one onto
the lines of the `G` corner `μ`. -/
def bridgeCornerOk (F G : Family) (ν μ : List ℤ) (T : List (List ℤ)) : Bool :=
  bridgeUnimodular T &&
    (ν.all fun x => x == 0 || x == 1) && (μ.all fun x => x == 0 || x == 1) &&
    (bridgeLines F ν).length == (bridgeLines G μ).length &&
    ((bridgeLines F ν).all fun a => (bridgeLines G μ).any (bridgeLineMaps F G T a)) &&
    (bridgeLines G μ).all fun b => (bridgeLines F ν).any fun a => bridgeLineMaps F G T a b

/-- `T` is unimodular, keeps `p` and `D_(σ a)^F(T q) = D_a^G(q)` for all nine `a`. Then the
integral of `F` at `ν` is that of `G` at `permLabel σ ν`. -/
def bridgePermOk (F G : Family) (σ : List ℕ) (T : List (List ℤ)) : Bool :=
  bridgeUnimodular T && σ.length == 9 && ((List.range 9).all fun c => σ.contains c) &&
    (List.range 9).all fun a => bridgeLineMaps F G T (σ.getD a 0) a

theorem bridge_listSum4 (f : ℕ → ℤ) :
    ((List.range 4).map f).sum = ∑ u ∈ Finset.range 4, f u := by
  simp [List.range_succ, Finset.sum_range_succ, add_assoc]

/-- The quadratic form of `D_a(T q)` paired with the scalar products of `q`. -/
theorem bridge_pair_subst {K : Type*} [Field K] [CharZero K] (F : Family) (T : List (List ℤ))
    (a : ℕ) (s : ℕ → ℕ → K) (hs : ∀ u v, s u v = s v u) :
    bridgeProp F a (bridgeGram T s) =
      (∑ x ∈ Finset.range 4, ∑ y ∈ Finset.range 4, (bridgeSubstForm F T a x y : K) * s x y) / 2
        + (F.const.getD a 0 : K) := by
  rw [bridgeProp]
  congr 1
  rw [eq_div_iff (two_ne_zero' K)]
  simp only [bridgeGram, bridgeSubstForm, bridge_listSum4, bridgeForm, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, hs 1 0, hs 2 0, hs 3 0, hs 2 1, hs 3 1, hs 3 2]
  push_cast
  ring

theorem bridge_pair_form {K : Type*} [Field K] [CharZero K] (F : Family) (a : ℕ)
    (s : ℕ → ℕ → K) (hs : ∀ u v, s u v = s v u) :
    bridgeProp F a s =
      (∑ x ∈ Finset.range 4, ∑ y ∈ Finset.range 4, (bridgeForm F a x y : K) * s x y) / 2
        + (F.const.getD a 0 : K) := by
  rw [bridgeProp]
  congr 1
  rw [eq_div_iff (two_ne_zero' K)]
  simp only [bridgeForm, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hs 1 0, hs 2 0,
    hs 3 0, hs 2 1, hs 3 1, hs 3 2]
  push_cast
  ring

/-- A checked line map is an identity of propagators: `D_a^F(T q) = D_b^G(q)`. -/
theorem bridgeLineMaps_sound {K : Type*} [Field K] [CharZero K] {F G : Family}
    {T : List (List ℤ)} {a b : ℕ} (h : bridgeLineMaps F G T a b = true) (s : ℕ → ℕ → K)
    (hs : ∀ u v, s u v = s v u) : bridgeProp F a (bridgeGram T s) = bridgeProp G b s := by
  simp only [bridgeLineMaps, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  rw [bridge_pair_subst F T a s hs, bridge_pair_form G b s hs, h.2]
  congr 2
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  rw [h.1 x (Finset.mem_range.1 hx) y (Finset.mem_range.1 hy)]

/-! ### Numerators -/

/-- `D_a^F(T q) = Σ_b β_b D_b^G(q) + γ` with `(β, γ) = r`, at `p² = 1`. -/
def bridgeRowOk (F G : Family) (T : List (List ℤ)) (a : ℕ) (r : List ℤ × ℤ) : Bool :=
  ((List.range 4).all fun x => (List.range 4).all fun y => (x == 3 && y == 3) ||
    bridgeSubstForm F T a x y ==
      ((List.range G.nProp).map fun b => r.1.getD b 0 * bridgeForm G b x y).sum) &&
  2 * F.const.getD a 0 + bridgeSubstForm F T a 3 3 ==
    ((List.range G.nProp).map fun b =>
      r.1.getD b 0 * (2 * G.const.getD b 0 + bridgeForm G b 3 3)).sum + 2 * r.2

/-- The list of length `n` with `k` in position `b` and `0` elsewhere. -/
def bridgeUnit (n b : ℕ) (k : ℤ) : List ℤ := (List.range n).map fun c => bif c == b then k else 0

/-- The numerator `Σ_b β_b D_b + γ` as a combination of labels. -/
def bridgeNumer (n : ℕ) (r : List ℤ × ℤ) : LinComb :=
  ((List.range n).map fun b => (bridgeUnit n b (-1), [r.1.getD b 0])) ++
    [(List.replicate n 0, [r.2])]

/-- Product of two combinations of labels (labels add, coefficients multiply). -/
def bridgeMulComb (L M : LinComb) : LinComb :=
  L.flatMap fun l => M.map fun m => (Poly.add l.1 m.1, Poly.mul l.2 m.2)

/-- Powers of a combination. -/
def bridgePowComb (n : ℕ) (L : LinComb) : ℕ → LinComb
  | 0 => [(List.replicate n 0, [1])]
  | k + 1 => bridgeMulComb L (bridgePowComb n L k)

/-- The factor `D_a(T q)^(-k)`: for `k ≥ 0` the propagator row is a unit vector and the label
is `k β`; for `k < 0` the numerator is expanded. -/
def bridgeFactor (n : ℕ) (r : List ℤ × ℤ) : ℤ → LinComb
  | .ofNat k => [(r.1.map fun x => x * k, [1])]
  | .negSucc k => bridgePowComb n (bridgeNumer n r) (k + 1)

/-- The expansion of `∏_a D_a(T q)^(-ν_a)` over the labels of the target family. -/
def bridgeExpand (n : ℕ) (rows : List (List ℤ × ℤ)) (ν : List ℤ) : LinComb :=
  (List.range n).foldr
    (fun a acc => bridgeMulComb (bridgeFactor n (rows.getD a ([], 0)) (ν.getD a 0)) acc)
    [(List.replicate n 0, [1])]

/-- The check of a substitution with numerators: `rows` are the images of the nine
denominators of `F`, those in the denominator of the integrand are single propagators of `G`,
and `rhs` is the expansion of the integrand at `ν`. -/
def bridgeRelOk (F G : Family) (ν : List ℤ) (T : List (List ℤ)) (rows : List (List ℤ × ℤ))
    (rhs : LinComb) : Bool :=
  bridgeUnimodular T && F.nProp == 9 && G.nProp == 9 && rows.length == 9 &&
    ((List.range 9).all fun a => bridgeRowOk F G T a (rows.getD a ([], 0))) &&
    ((List.range 9).all fun a => !decide (0 < ν.getD a 0) ||
      ((List.range 9).any fun b => (rows.getD a ([], 0)).1 == bridgeUnit 9 b 1) &&
        (rows.getD a ([], 0)).2 == 0) &&
    LinComb.vanishes (fun _ => false)
      (LinComb.ofTerms (bridgeExpand 9 rows ν ++ LinComb.smul [-1] rhs))

/-- The monomial `∏_b x_b^(-μ_b)`. -/
def bridgeMono {K : Type*} [Field K] (x : ℕ → K) (μ : List ℤ) : K :=
  ∏ b ∈ Finset.range 9, x b ^ (-μ.getD b 0)

theorem bridgeMono_add {K : Type*} [Field K] {x : ℕ → K} (hx : ∀ b, x b ≠ 0) (μ μ' : List ℤ) :
    bridgeMono x (Poly.add μ μ') = bridgeMono x μ * bridgeMono x μ' := by
  rw [bridgeMono, bridgeMono, bridgeMono, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [getD_polyAdd, neg_add, zpow_add₀ (hx b)]

theorem bridgeMono_zero {K : Type*} [Field K] (x : ℕ → K) :
    bridgeMono x (List.replicate 9 0) = 1 := by
  refine Finset.prod_eq_one fun b _ => ?_
  have : (List.replicate 9 (0 : ℤ)).getD b 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> rfl
  rw [this, neg_zero, zpow_zero]

theorem bridgeMono_unit {K : Type*} [Field K] (x : ℕ → K) {b : ℕ} (hb : b < 9) (k : ℤ) :
    bridgeMono x (bridgeUnit 9 b k) = x b ^ (-k) := by
  have h : ∀ c < 9, (bridgeUnit 9 b k).getD c 0 = if c = b then k else 0 := by
    intro c hc
    simp [bridgeUnit, List.getD_eq_getElem?_getD, hc]
  rw [bridgeMono, Finset.prod_eq_single b]
  · rw [h b hb, ite_eq_left rfl]
  · intro c hc hcb
    rw [h c (Finset.mem_range.1 hc), ite_eq_right hcb, neg_zero, zpow_zero]
  · exact fun hb' => absurd (Finset.mem_range.2 hb) hb'

theorem bridge_eval_mulComb {K : Type*} [Field K] {x : ℕ → K} (hx : ∀ b, x b ≠ 0) (d : K)
    (L M : LinComb) :
    LinComb.eval (bridgeMono x) d (bridgeMulComb L M) =
      LinComb.eval (bridgeMono x) d L * LinComb.eval (bridgeMono x) d M := by
  induction L with
  | nil => simp [bridgeMulComb]
  | cons l L ih =>
    have h1 : ∀ N : LinComb, LinComb.eval (bridgeMono x) d
        (M.map (fun m => (Poly.add l.1 m.1, Poly.mul l.2 m.2)) ++ N) =
        Poly.eval d l.2 * bridgeMono x l.1 * LinComb.eval (bridgeMono x) d M
          + LinComb.eval (bridgeMono x) d N := by
      intro N
      induction M with
      | nil => simp
      | cons m M ihM =>
        have hM : LinComb.eval (bridgeMono x) d (M.map (fun m =>
            (Poly.add l.1 m.1, Poly.mul l.2 m.2)) ++ N) =
            Poly.eval d l.2 * bridgeMono x l.1 * LinComb.eval (bridgeMono x) d M
              + LinComb.eval (bridgeMono x) d N := by
          clear ih ihM
          induction M with
          | nil => simp
          | cons m' M ih' =>
            simp only [List.map_cons, List.cons_append, LinComb.eval_cons, ih', Poly.eval_mul,
              bridgeMono_add hx]
            ring
        simp only [List.map_cons, List.cons_append, LinComb.eval_cons, hM, Poly.eval_mul,
          bridgeMono_add hx]
        ring
    have hc : bridgeMulComb (l :: L) M =
        M.map (fun m => (Poly.add l.1 m.1, Poly.mul l.2 m.2)) ++ bridgeMulComb L M := rfl
    rw [hc, h1, ih, LinComb.eval_cons]
    ring

theorem bridge_eval_powComb {K : Type*} [Field K] {x : ℕ → K} (hx : ∀ b, x b ≠ 0) (d : K)
    (L : LinComb) : ∀ k : ℕ, LinComb.eval (bridgeMono x) d (bridgePowComb 9 L k) =
      LinComb.eval (bridgeMono x) d L ^ k
  | 0 => by
    rw [bridgePowComb, LinComb.eval_cons, bridgeMono_zero, pow_zero]
    simp [Poly.eval]
  | k + 1 => by
    rw [bridgePowComb, bridge_eval_mulComb hx, bridge_eval_powComb hx d L k, pow_succ']

theorem bridge_eval_numer {K : Type*} [Field K] (x : ℕ → K) (d : K) (r : List ℤ × ℤ) :
    LinComb.eval (bridgeMono x) d (bridgeNumer 9 r) =
      (∑ b ∈ Finset.range 9, (r.1.getD b 0 : K) * x b) + (r.2 : K) := by
  have h : ∀ n ≤ 9, ∀ N : LinComb, LinComb.eval (bridgeMono x) d
      (((List.range n).map fun b => (bridgeUnit 9 b (-1), [r.1.getD b 0])) ++ N) =
      (∑ b ∈ Finset.range n, (r.1.getD b 0 : K) * x b) + LinComb.eval (bridgeMono x) d N := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn N
      rw [List.range_succ, List.map_append, List.append_assoc, ih (by omega),
        Finset.sum_range_succ]
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        LinComb.eval_cons, bridgeMono_unit x (show n < 9 by omega), neg_neg, zpow_one,
        Poly.eval_cons, Poly.eval_nil, mul_zero, add_zero]
      ring
  rw [bridgeNumer, h 9 le_rfl, LinComb.eval_cons, bridgeMono_zero]
  simp [Poly.eval]

/-- A checked row is an identity of the denominator `D_a^F(T q)` with a combination of the
denominators of `G`, at `p² = 1`. -/
theorem bridgeRowOk_sound {K : Type*} [Field K] [CharZero K] {F G : Family}
    {T : List (List ℤ)} {a : ℕ} {r : List ℤ × ℤ} (hG : G.nProp = 9)
    (h : bridgeRowOk F G T a r = true) (s : ℕ → ℕ → K) (hs : ∀ u v, s u v = s v u)
    (h33 : s 3 3 = 1) :
    bridgeProp F a (bridgeGram T s) =
      (∑ b ∈ Finset.range 9, (r.1.getD b 0 : K) * bridgeProp G b s) + (r.2 : K) := by
  simp only [bridgeRowOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq, hG] at h
  obtain ⟨hf, hc⟩ := h
  have hsum : ∀ f : ℕ → ℤ, ((List.range 9).map f).sum = ∑ b ∈ Finset.range 9, f b := by
    intro f
    simp [List.range_succ, Finset.sum_range_succ, add_assoc]
  rw [hsum] at hc
  have hentry : ∀ x < 4, ∀ y < 4, ¬(x = 3 ∧ y = 3) → (bridgeSubstForm F T a x y : K) =
      ∑ b ∈ Finset.range 9, (r.1.getD b 0 : K) * (bridgeForm G b x y : K) := by
    intro x hx y hy hxy
    rcases hf x hx y hy with h' | h'
    · exact absurd h' hxy
    · rw [h', hsum]; push_cast; rfl
  have hc' := congrArg (fun z : ℤ => (z : K)) hc
  push_cast at hc'
  have hG' : ∑ b ∈ Finset.range 9, (r.1.getD b 0 : K) * bridgeProp G b s =
      (∑ x ∈ Finset.range 4, ∑ y ∈ Finset.range 4,
        (∑ b ∈ Finset.range 9, (r.1.getD b 0 : K) * (bridgeForm G b x y : K)) * s x y) / 2
        + ∑ b ∈ Finset.range 9, (r.1.getD b 0 : K) * (G.const.getD b 0 : K) := by
    simp only [bridge_pair_form G _ s hs, mul_add, Finset.sum_add_distrib]
    congr 1
    simp only [Finset.sum_mul, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => by ring
  have hsplit : ∀ M : ℕ → ℕ → K,
      ∑ x ∈ Finset.range 4, ∑ y ∈ Finset.range 4, M x y * s x y =
        (∑ x ∈ Finset.range 4, ∑ y ∈ Finset.range 4,
          (if x = 3 ∧ y = 3 then 0 else M x y * s x y)) + M 3 3 := by
    intro M
    simp [Finset.sum_range_succ, h33]
    ring
  have hrest : (∑ x ∈ Finset.range 4, ∑ y ∈ Finset.range 4,
        (if x = 3 ∧ y = 3 then 0 else (bridgeSubstForm F T a x y : K) * s x y)) =
      ∑ x ∈ Finset.range 4, ∑ y ∈ Finset.range 4, (if x = 3 ∧ y = 3 then 0 else
        (∑ b ∈ Finset.range 9, (r.1.getD b 0 : K) * (bridgeForm G b x y : K)) * s x y) := by
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    split_ifs with hxy
    · rfl
    · rw [hentry x (Finset.mem_range.1 hx) y (Finset.mem_range.1 hy) hxy]
  have h33' : ∑ b ∈ Finset.range 9, (r.1.getD b 0 : K) *
        (2 * (G.const.getD b 0 : K) + (bridgeForm G b 3 3 : K)) =
      2 * (∑ b ∈ Finset.range 9, (r.1.getD b 0 : K) * (G.const.getD b 0 : K))
        + ∑ b ∈ Finset.range 9, (r.1.getD b 0 : K) * (bridgeForm G b 3 3 : K) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [bridge_pair_subst F T a s hs, hG', hsplit, hsplit, hrest]
  rw [h33'] at hc'
  linear_combination hc' / 2

/-- **A checked substitution with numerators is an identity of integrands.** If
`bridgeRelOk F G ν T rows rhs` holds, then at any scalar products `s` with `p² = 1` and nonzero
propagators of `G`, the integrand `∏_a D_a^F(T q)^(-ν_a)` equals the combination `rhs` of the
integrands of `G`. -/
theorem bridgeRel_sound {K : Type*} [Field K] [CharZero K] {F G : Family} {ν : List ℤ}
    {T : List (List ℤ)} {rows : List (List ℤ × ℤ)} {rhs : LinComb}
    (h : bridgeRelOk F G ν T rows rhs = true) (s : ℕ → ℕ → K) (hs : ∀ u v, s u v = s v u)
    (h33 : s 3 3 = 1) (hne : ∀ b, bridgeProp G b s ≠ 0) (d : K) :
    ∏ a ∈ Finset.range 9, bridgeProp F a (bridgeGram T s) ^ (-ν.getD a 0) =
      LinComb.eval (bridgeMono fun b => bridgeProp G b s) d rhs := by
  simp only [bridgeRelOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, hG⟩, _⟩, hrow⟩, hpos⟩, hv⟩ := h
  have hG : G.nProp = 9 := by simpa using hG
  set x : ℕ → K := fun b => bridgeProp G b s with hx
  have hv0 := LinComb.eval_eq_zero_of_vanishes (bridgeMono x) d (z := fun _ => false)
    (by simp) hv
  have hm1 : Poly.eval d [-1] = -1 := by simp [Poly.eval]
  have hrhs : LinComb.eval (bridgeMono x) d rhs =
      LinComb.eval (bridgeMono x) d (bridgeExpand 9 rows ν) := by
    have happ : ∀ L M : LinComb, LinComb.eval (bridgeMono x) d (L ++ M) =
        LinComb.eval (bridgeMono x) d L + LinComb.eval (bridgeMono x) d M := by
      intro L M
      induction L with
      | nil => simp
      | cons t L ih => simp only [List.cons_append, LinComb.eval_cons, ih, add_assoc]
    rw [LinComb.eval_ofTerms, happ, LinComb.eval_smul, hm1] at hv0
    linear_combination -hv0
  have hfac : ∀ a < 9, LinComb.eval (bridgeMono x) d
        (bridgeFactor 9 (rows.getD a ([], 0)) (ν.getD a 0)) =
      bridgeProp F a (bridgeGram T s) ^ (-ν.getD a 0) := by
    intro a ha
    have hr := bridgeRowOk_sound hG (List.all_eq_true.1 hrow a (List.mem_range.2 ha)) s hs h33
    have hp := List.all_eq_true.1 hpos a (List.mem_range.2 ha)
    generalize rows.getD a ([], 0) = r at hr hp ⊢
    generalize ν.getD a 0 = k at hp ⊢
    rcases k with k | k
    · rcases k with _ | k
      · have h0 : bridgeMono x (r.1.map fun y => y * ((0 : ℕ) : ℤ)) = 1 := by
          refine Finset.prod_eq_one fun b _ => ?_
          have : (r.1.map fun y => y * ((0 : ℕ) : ℤ)).getD b 0 = 0 := by
            simp only [Nat.cast_zero, mul_zero, List.getD_eq_getElem?_getD, List.getElem?_map]
            cases r.1[b]? <;> rfl
          rw [this, neg_zero, zpow_zero]
        simp only [bridgeFactor, LinComb.eval_cons, LinComb.eval_nil, h0]
        simp [Poly.eval]
      · have hk : (0 : ℤ) < Int.ofNat (k + 1) := by simp
        simp only [decide_eq_true hk, Bool.not_true, Bool.false_or, Bool.and_eq_true,
          List.any_eq_true, List.mem_range, beq_iff_eq] at hp
        obtain ⟨⟨b, hb, hβ⟩, hγ⟩ := hp
        have hmap : (r.1.map fun y => y * ((k + 1 : ℕ) : ℤ)) = bridgeUnit 9 b (k + 1 : ℕ) := by
          rw [hβ, bridgeUnit, bridgeUnit, List.map_map]
          refine List.map_congr_left fun c _ => ?_
          simp only [Function.comp_apply]
          cases c == b <;> simp
        have hD : bridgeProp F a (bridgeGram T s) = x b := by
          rw [hr, hγ, Int.cast_zero, add_zero, Finset.sum_eq_single b]
          · have : r.1.getD b 0 = 1 := by
              rw [hβ]
              simp [bridgeUnit, List.getD_eq_getElem?_getD, hb]
            rw [this, Int.cast_one, one_mul, hx]
          · intro c hc hcb
            have : r.1.getD c 0 = 0 := by
              rw [hβ]
              simp [bridgeUnit, List.getD_eq_getElem?_getD, Finset.mem_range.1 hc, hcb]
            rw [this, Int.cast_zero, zero_mul]
          · exact fun hb' => absurd (Finset.mem_range.2 hb) hb'
        simp only [bridgeFactor, LinComb.eval_cons, LinComb.eval_nil, hmap,
          bridgeMono_unit x hb, hD]
        simp [Poly.eval]
    · rw [bridgeFactor, bridge_eval_powComb (x := x) hne, bridge_eval_numer, ← hr,
        Int.neg_negSucc, zpow_natCast]
  have hfold : ∀ l : List ℕ, LinComb.eval (bridgeMono x) d (l.foldr
      (fun a acc => bridgeMulComb (bridgeFactor 9 (rows.getD a ([], 0)) (ν.getD a 0)) acc)
      [(List.replicate 9 0, [1])]) =
      (l.map fun a => LinComb.eval (bridgeMono x) d
        (bridgeFactor 9 (rows.getD a ([], 0)) (ν.getD a 0))).prod := by
    intro l
    induction l with
    | nil =>
      rw [List.foldr_nil, LinComb.eval_cons, bridgeMono_zero]
      simp [Poly.eval]
    | cons a l ih =>
      rw [List.foldr_cons, bridge_eval_mulComb (x := x) hne, ih, List.map_cons, List.prod_cons]
  rw [hrhs, bridgeExpand, hfold, Finset.prod_range]
  rw [← List.ofFn_getElem_eq_map, List.prod_ofFn]
  refine (Fintype.prod_equiv (finCongr (by simp)) _ _ fun i => ?_).symm
  have hi : i.1 < 9 := by simpa using i.2
  simp only [List.getElem_range, finCongr_apply, Fin.val_cast]
  exact hfac _ hi

/-- **A checked permutation is an identity of integrands.** If `bridgePermOk F G σ T` holds,
then at any symmetric scalar products `s` the integrand `∏_a D_a^F(T q)^(-ν_a)` of `F` equals the
integrand `∏_b D_b^G(q)^(-(σ·ν)_b)` of `G`, where `σ·ν = permLabel σ ν`. -/
theorem bridgePerm_sound {K : Type*} [Field K] [CharZero K] {F G : Family} {σ : List ℕ}
    {T : List (List ℤ)} (h : bridgePermOk F G σ T = true) (ν : List ℤ) (s : ℕ → ℕ → K)
    (hs : ∀ u v, s u v = s v u) :
    ∏ a ∈ Finset.range 9, bridgeProp F a (bridgeGram T s) ^ (-ν.getD a 0) =
      ∏ b ∈ Finset.range 9, bridgeProp G b s ^ (-(permLabel σ ν).getD b 0) := by
  simp only [bridgePermOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨_, hlen⟩, hmem⟩, hline⟩ := h
  have hperm : (List.range 9).Perm σ :=
    (List.subperm_of_subset List.nodup_range fun c hc =>
      by simpa using hmem c (List.mem_range.1 hc)).perm_of_length_le (by simp [hlen])
  have hσ : (List.range 9).map (fun b => σ.getD b 0) = σ := by
    refine List.ext_getElem (by simp [hlen]) fun i _ hi => ?_
    simp [List.getD_eq_getElem?_getD, hi]
  have hprod : ∀ f : ℕ → K, ∏ b ∈ Finset.range 9, f (σ.getD b 0) = ∏ a ∈ Finset.range 9, f a := by
    intro f
    have hl : ∀ g : ℕ → K, ∏ a ∈ Finset.range 9, g a = ((List.range 9).map g).prod := by
      intro g
      simp [Finset.prod_range_succ, List.range_succ, mul_assoc]
    rw [hl, hl]
    have : (List.range 9).map (fun b => f (σ.getD b 0)) = σ.map f := by
      conv_rhs => rw [← hσ]
      rw [List.map_map]
      rfl
    rw [this]
    exact (hperm.map f).prod_eq.symm
  rw [← hprod fun a => bridgeProp F a (bridgeGram T s) ^ (-ν.getD a 0)]
  refine Finset.prod_congr rfl fun b hb => ?_
  have hb' : b < 9 := Finset.mem_range.1 hb
  have hν : (permLabel σ ν).getD b 0 = ν.getD (σ.getD b 0) 0 := by
    have hbσ : b < σ.length := by omega
    simp [permLabel, List.getD_eq_getElem?_getD, hbσ]
  rw [bridgeLineMaps_sound (hline b hb') s hs, hν]

/-! ### Rewriting the masters -/

/-- The identifications of masters of `F` with integrals of `G`, from a table of substitutions
`(ν, μ, T)`. -/
def bridgeToLR (maps : List (List ℤ × List ℤ × List (List ℤ))) : List (List ℤ × List ℤ) :=
  maps.map fun m => (m.1, m.2.1)

/-- Every entry of the table passes the corner check. -/
def bridgeMapsOk (F G : Family) (maps : List (List ℤ × List ℤ × List (List ℤ))) : Bool :=
  maps.all fun m => bridgeCornerOk F G m.1 m.2.1 m.2.2

/-- The cross-family relabellings: the value of the integral `ν` of `F` is that of the integral
`μ` of `G` for each pair `(ν, μ)`. -/
def BridgeCrossHold {K : Type*} [Field K] (F G : Family) (toLR : List (List ℤ × List ℤ))
    (I : (Fin F.nProp → ℤ) → K → K) (J : (Fin G.nProp → ℤ) → K → K) (d : K) : Prop :=
  ∀ p ∈ toLR, I (toVec F.nProp p.1) d = J (toVec G.nProp p.2) d

/-- Masters with their labels replaced according to `toLR`. -/
def bridgeRelabel (toLR : List (List ℤ × List ℤ)) (ms : List (List ℤ × Poly)) :
    List (List ℤ × Poly) :=
  ms.map fun m => ((toLR.lookup m.1).getD m.1, m.2)

/-- A combination of masters of `F` as the relabelled combination of integrals of `G`. -/
theorem bridge_sum_relabel {K : Type*} [Field K] {F G : Family}
    {toLR : List (List ℤ × List ℤ)} {I : (Fin F.nProp → ℤ) → K → K}
    {J : (Fin G.nProp → ℤ) → K → K} {d : K} (h : BridgeCrossHold F G toLR I J d)
    {ms : List (List ℤ × Poly)} (hm : ∀ m ∈ ms, (m.1, (toLR.lookup m.1).getD m.1) ∈ toLR)
    (f : Poly → K) :
    (ms.map fun m => f m.2 * I (toVec F.nProp m.1) d).sum =
      ((bridgeRelabel toLR ms).map fun m => f m.2 * J (toVec G.nProp m.1) d).sum := by
  rw [bridgeRelabel, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun m hm' => ?_)
  simp only [Function.comp_apply]
  rw [h _ (hm m hm')]

end QED.ThreeLoopE.SetECert
