/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.LimitComb
public import QED.FourLoop.SetThree.Num.LimitReg
public import QED.FourLoop.SetThree.Num.SystemRows
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The closed system from lists of coefficients

`SysData` contains the matrices of a `Reduction` as lists of integers: numerators which are
polynomials in `t = d - 4` and `T`, and denominators which are products of powers of `t` and of some
fixed factors `F`. The remainder `R` is defined as `C' + C D - B C`.

`SysData.Checks` are the finite checks for the lists: identities between polynomials to a finite
order in `t`, for `decide +kernel`, and the statement that the factors have no zeros `T > 0` at
`t = 0` outside the finite set `bad`. They imply the propositions `Closed`, `SmallRest`,
`MatrixLimit`, `Shallow`, `FirstRow` and `StartRows` for the reduction.
-/

@[expose] public section

open Filter Set Topology
open QED.Quadrature.ListPoly (ev ev_nil ev_cons)
open QED.DimReg.GaussCert (evL)
open QED.FourLoop.QuenchedLoop.Num.Red (pv pv_nil pv_cons mon mon_nil mon_ne Ent Sys
  dS hasDerivAt_pv leE)

namespace QED.FourLoop.SetThree.Num

/-- **The data of a closed system as lists.** All exponents refer to the list `F` of factors; the
entries of `dm` and only these contain the exponent of `t = d - 4` as an additional first member. -/
structure SysData where
  /-- The number of masters. -/
  m : ℕ
  /-- The number of functions. -/
  n : ℕ
  /-- The number of start rows. -/
  J : ℕ
  /-- The masters as combinations of labels. -/
  key : Fin m → Comb
  /-- The orders of the poles of the masters. -/
  order : ℕ → ℕ
  /-- The orders of the poles of the coefficients. -/
  depth : ℕ → ℕ
  /-- The number of the vertex. -/
  i₀ : Fin n
  /-- The points that are excluded in the identities. -/
  bad : Finset ℝ
  /-- The singular points of the limit. -/
  sing : Finset ℝ
  /-- The factors of the denominators, without `t`. -/
  F : List (List (List ℤ))
  /-- The integer of the common denominator of `D`. -/
  dk : ℕ
  /-- The power of `t` in the common denominator of `D`. -/
  κ : ℕ
  /-- The exponents of the common denominator of `D`. -/
  de : List ℕ
  /-- The matrix `D`. -/
  dm : List (List Ent)
  /-- The power of `t` in the denominator of `C`. -/
  τ : ℕ
  /-- The integer of the denominator of `C`. -/
  qk : ℕ
  /-- The exponents of the denominator of `C`. -/
  qe : List ℕ
  /-- The denominator of `C` without the power of `t`, written out. -/
  q : List (List ℤ)
  /-- The numerators of `C`. -/
  U : List (List (List (List ℤ)))
  /-- The integers of the denominators of the rows of `B`. -/
  bk : List ℕ
  /-- The exponents of the denominators of the rows of `B`. -/
  be : List (List ℕ)
  /-- The numerators of `B`. -/
  bm : List (List (List (List ℤ)))
  /-- The integers of the denominators of the rows of `A`. -/
  ak : List ℕ
  /-- The exponents of the denominators of the rows of `A`. -/
  ae : List (List ℕ)
  /-- The numerators of `A`, polynomials in `T`. -/
  am : List (List (List ℤ))
  /-- The integer of the denominator of the vertex. -/
  rk : ℕ
  /-- The exponents of the denominator of the vertex. The power of `t` is `τ`. -/
  re : List ℕ
  /-- The numerators of the vertex. -/
  rm : List (List (List ℤ))
  /-- The integers of the denominators of the start rows. -/
  lk : List ℕ
  /-- The exponents of the denominators of the start rows. -/
  le : List (List ℕ)
  /-- The numerators of the start rows. -/
  lm : List (List (List (List ℤ)))
  /-- The numerators of the combinations that belong to the start rows. -/
  qm : List (List (List (List ℤ)))
  /-- The row at infinity. -/
  fm : List ℚ

namespace SysData

variable (S : SysData)

/-- The system in the form of the checks `systemK` and `systemN`. -/
def toSys : Sys where
  F := tee :: S.F
  dk := S.dk
  de := S.κ :: S.de
  dm := S.dm
  qk := S.qk
  qe := 0 :: S.qe
  q := S.q
  U := S.U
  bk := S.bk
  be := S.be.map (0 :: ·)
  bm := S.bm

/-- An integer times powers of the factors. -/
noncomputable def den (k : ℕ) (e : List ℕ) (d T : ℝ) : ℝ := k * mon S.F e (d - 4) T

/-- The coefficients `C`. -/
noncomputable def cF (d T : ℝ) (i a : ℕ) : ℝ :=
  pv ((S.U.getD i []).getD a []) (d - 4) T / ((d - 4) ^ S.τ * S.den S.qk S.qe d T)

/-- The matrix `D`. -/
noncomputable def dF (d T : ℝ) (a b : ℕ) : ℝ :=
  ((S.dm.getD a []).getD b .o).val (tee :: S.F) (d - 4) T

/-- The matrix `B`. -/
noncomputable def bF (d T : ℝ) (i j : ℕ) : ℝ :=
  pv ((S.bm.getD i []).getD j []) (d - 4) T / S.den (S.bk.getD i 0) (S.be.getD i []) d T

/-- **The reduction that belongs to the lists.** The remainder is defined by the identity. -/
noncomputable def reduction : Reduction where
  m := S.m
  n := S.n
  J := S.J
  key := S.key
  order a := S.order a
  i₀ := S.i₀
  depth a := S.depth a
  bad := S.bad
  sing := S.sing
  row d T a := pv (S.rm.getD a []) (d - 4) T / ((d - 4) ^ S.τ * S.den S.rk S.re d T)
  D d T a b := S.dF d T a b
  C d T i a := S.cF d T i a
  B d T i j := S.bF d T i j
  R d T i b := deriv (fun T => S.cF d T i b) T + ∑ a : Fin S.m, S.cF d T i a * S.dF d T a b -
    ∑ j : Fin S.n, S.bF d T i j * S.cF d T j b
  A T i j := ev ((S.am.getD i []).getD j []) T / S.den (S.ak.getD i 0) (S.ae.getD i []) 4 T
  ℓ d T j i := pv ((S.lm.getD j []).getD i []) (d - 4) T /
    S.den (S.lk.getD j 0) (S.le.getD j []) d T
  ℓ₀ T j i := pv ((S.lm.getD j []).getD i []) (4 - 4) T /
    S.den (S.lk.getD j 0) (S.le.getD j []) 4 T
  far i := S.fm.getD i 0
  q d T j a := pv ((S.qm.getD j []).getD a []) (d - 4) T /
    ((d - 4) ^ S.τ * (S.den (S.lk.getD j 0) (S.le.getD j []) d T * S.den S.qk S.qe d T))

/-- The orders in `t` of a check with the additional power `k`. -/
def orders (k : ℕ) : List ℕ := (List.range S.m).map fun a => k + S.order a + 1

/-- The sizes of a check: the digits of a coefficient, a bound for the degree in `T`, and the
order in `t`. -/
structure Size where
  /-- The digits of a coefficient. -/
  W : ℕ
  /-- The bound for the degree. -/
  D : ℕ
  /-- The order. -/
  N : ℕ

/-- **The finite checks for the lists**, except the independence of the rows. -/
structure Checks (z₁ z₂ z₃ : Size) : Prop where
  /-- The factors have no zeros at `t = 0` outside `bad`. -/
  factor : ∀ f ∈ S.F, ∀ T, 0 < T → T ∉ S.bad → pv f 0 T ≠ 0
  /-- The denominators of `A` have no zeros outside `sing`. -/
  limit_ne : ∀ i < S.n, ∀ T, 0 < T → T ∉ S.sing → S.den (S.ak.getD i 0) (S.ae.getD i []) 4 T ≠ 0
  sub : S.sing ⊆ S.bad
  dk_ne : S.dk ≠ 0
  qk_ne : S.qk ≠ 0
  rk_ne : S.rk ≠ 0
  bk_ne : ∀ i < S.n, S.bk.getD i 0 ≠ 0
  lk_ne : ∀ j < S.J, S.lk.getD j 0 ≠ 0
  /-- The denominator of `C`, written out. -/
  q_eq : ∀ t s, pv S.q t s = S.qk * mon S.F S.qe t s
  /-- The coefficients of the lowest powers of `t` are zero. -/
  depth : ∀ i < S.n, ∀ a < S.m,
    (((S.U.getD i []).getD a []).take (S.τ - S.depth a)).all (fun r => r.all (· == 0)) = true
  /-- The identities `C' + C D = B C + R`, from `systemHolds_of_systemK` or, some rows at a time,
  from `systemN_ok`. -/
  system : SystemHolds S.toSys S.n S.m (S.orders (S.τ + S.κ))
  /-- The limit of `B`. -/
  limit : ∀ i < S.n, combK z₁.W z₁.D z₁.N S.F
    [⟨[[1]], S.ak.getD i 0, S.ae.getD i [], S.bm.getD i []⟩,
      ⟨[[-1]], S.bk.getD i 0, S.be.getD i [], (S.am.getD i []).map fun r => [r]⟩]
    (List.replicate S.n 1) = true
  limit_le : 1 ≤ z₁.N
  /-- The row of the vertex. -/
  first : combK z₂.W z₂.D z₂.N S.F
    [⟨[[1]], S.rk, S.re, S.U.getD S.i₀ []⟩, ⟨[[-1]], S.qk, S.qe, S.rm⟩] (S.orders S.τ) = true
  first_le : ∀ i ∈ S.orders S.τ, i ≤ z₂.N
  /-- The start rows. -/
  start : ∀ j < S.J, combK z₃.W z₃.D z₃.N S.F
    (⟨[[-1]], 1, [], S.qm.getD j []⟩ :: (List.range S.n).map fun i =>
      ⟨(S.lm.getD j []).getD i [], 1, [], S.U.getD i []⟩) (S.orders S.τ) = true
  start_le : ∀ i ∈ S.orders S.τ, i ≤ z₃.N

variable {S} {z₁ z₂ z₃ : Size}

theorem orders_getD (k : ℕ) {a : ℕ} (h : a < S.m) : (S.orders k).getD a 0 = k + S.order a + 1 := by
  simp [orders, h]

theorem orders_length (k : ℕ) : (S.orders k).length = S.m := by simp [orders]

theorem regOn_den (B : Finset ℝ) (k : ℕ) (e : List ℕ) : RegOn B (S.den k e) :=
  (regOn_const B k).mul (regOn_mon B S.F e)

theorem regOn_num (B : Finset ℝ) (p : List (List ℤ)) : RegOn B fun d T => pv p (d - 4) T :=
  regOn_pv B p

namespace Checks

theorem den_ne (H : S.Checks z₁ z₂ z₃) {k : ℕ} (hk : k ≠ 0) (e : List ℕ) :
    ∀ T, 0 < T → T ∉ S.bad → S.den k e 4 T ≠ 0 := fun T h h' => by
  rw [den, sub_self]
  exact mul_ne_zero (by exact_mod_cast hk) (mon_ne (fun f hf => H.factor f hf T h h') e)

theorem near_den (H : S.Checks z₁ z₂ z₃) {k : ℕ} (hk : k ≠ 0) (e : List ℕ) :
    Near S.bad fun d T => S.den k e d T ≠ 0 := (regOn_den _ k e).ne (H.den_ne hk e)

/-! ### The coefficients -/

theorem hasDerivAt_c (H : S.Checks z₁ z₂ z₃) (i a : ℕ) {d T : ℝ} (hd : d - 4 ≠ 0)
    (hq : S.den S.qk S.qe d T ≠ 0) : HasDerivAt (fun T => S.cF d T i a)
      ((S.den S.qk S.qe d T * pv (dS ((S.U.getD i []).getD a [])) (d - 4) T -
        pv (dS S.q) (d - 4) T * pv ((S.U.getD i []).getD a []) (d - 4) T) /
          ((d - 4) ^ S.τ * S.den S.qk S.qe d T ^ 2)) T := by
  have ht := pow_ne_zero S.τ hd
  have h2 : HasDerivAt (S.den S.qk S.qe d) (pv (dS S.q) (d - 4) T) T := by
    have h3 := hasDerivAt_pv S.q (d - 4) T
    rwa [show pv S.q (d - 4) = S.den S.qk S.qe d from funext fun T => H.q_eq _ T] at h3
  have h3 := (hasDerivAt_pv ((S.U.getD i []).getD a []) (d - 4) T).fun_div
    (h2.const_mul ((d - 4) ^ S.τ)) (mul_ne_zero ht hq)
  refine h3.congr_deriv ?_
  field_simp

/-- **The identities between the coefficients.** -/
theorem closed (H : S.Checks z₁ z₂ z₃) : S.reduction.Closed := by
  refine ((near_ne S.bad).and (H.near_den H.qk_ne S.qe)).mono fun d T ⟨hd, hq⟩ i a => ?_
  have h := (H.hasDerivAt_c i a hd hq).differentiableAt.hasDerivAt
  refine h.congr_deriv ?_
  change _ = ∑ j : Fin S.n, S.bF d T i j * S.cF d T j a + (deriv (fun T => S.cF d T i a) T +
    ∑ b : Fin S.m, S.cF d T i b * S.dF d T b a - ∑ j : Fin S.n, S.bF d T i j * S.cF d T j a) -
      ∑ b : Fin S.m, S.cF d T i b * S.dF d T b a
  ring

private theorem take_zero {l : List (List ℤ)} {k : ℕ}
    (h : (l.take k).all (fun r => r.all (· == 0)) = true) (t s : ℝ) :
    pv l t s = t ^ k * pv (l.drop k) t s := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    rcases l with _ | ⟨r, l⟩
    · simp
    · rw [List.take_succ_cons, List.all_cons, Bool.and_eq_true] at h
      have h1 : ∀ r : List ℤ, r.all (· == 0) = true → ev r s = 0 := by
        intro r hr
        induction r with
        | nil => rfl
        | cons c r ih =>
          rw [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hr
          rw [ev_cons, ih hr.2, hr.1]; simp
      rw [pv_cons, h1 r h.1, ih h.2, List.drop_succ_cons, pow_succ]
      ring

/-- **The poles of the coefficients.** -/
theorem shallow (H : S.Checks z₁ z₂ z₃) : S.reduction.Shallow := by
  intro i a
  have hg : RegOn S.bad fun d T => (d - 4) ^ (S.depth a - S.τ) *
      pv (((S.U.getD i []).getD a []).drop (S.τ - S.depth a)) (d - 4) T / S.den S.qk S.qe d T :=
    ((RegOn.of_continuous (((continuous_fst.sub continuous_const).pow _))).mul
      (regOn_pv _ _)).div (regOn_den _ _ _) (H.den_ne H.qk_ne _)
  refine hg.bigO (k := S.depth a) (((near_ne S.bad).and (H.near_den H.qk_ne S.qe)).mono
    fun d T ⟨hd, hq⟩ => ?_)
  change S.cF d T i a = _
  rw [cF, take_zero (H.depth i i.2 a a.2)]
  have h1 : (d - 4) ^ S.τ * (d - 4) ^ (S.depth a - S.τ) =
      (d - 4) ^ S.depth a * (d - 4) ^ (S.τ - S.depth a) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have h2 := pow_ne_zero S.τ hd
  have h3 := pow_ne_zero (S.depth a) hd
  rw [inv_mul_eq_div, div_div, div_eq_div_iff (mul_ne_zero h2 hq) (mul_ne_zero hq h3)]
  linear_combination (- S.den S.qk S.qe d T *
    pv (((S.U.getD i []).getD a []).drop (S.τ - S.depth a)) (d - 4) T) * h1

/-! ### The remainder -/

private theorem mon_be (i : ℕ) (t s : ℝ) :
    mon (tee :: S.F) ((S.be.map (0 :: ·)).getD i []) t s = mon S.F (S.be.getD i []) t s := by
  rcases lt_or_ge i S.be.length with h | h
  · simp [h, mon_tee]
  · simp [h, mon_nil]

private theorem getD_mem {α : Type} (l : List α) (n : ℕ) (x : α) :
    l.getD n x ∈ l ∨ l.getD n x = x := by
  rcases lt_or_ge n l.length with h | h
  · left; simp [h]
  · right; simp [h]

private theorem ok_o (k : ℕ) (e : List ℕ) : Ent.o.ok k e = true := by
  have h : leE e [] = true := by cases e <;> rfl
  rw [Ent.ok, show Ent.o.exp = [] from rfl, h]
  simp [Ent.o, show Nat.mod k 1 = 0 from Nat.mod_one k]

/-- The remainder in terms of the polynomial of the check. -/
theorem rest_eq (H : S.Checks z₁ z₂ z₃) (i b : ℕ) {d T : ℝ}
    (hd : d - 4 ≠ 0) (hq : S.den S.qk S.qe d T ≠ 0) (hδ : S.den S.dk S.de d T ≠ 0)
    (he : S.den (S.bk.getD i 0) (S.be.getD i []) d T ≠ 0) :
    deriv (fun T => S.cF d T i b) T + ∑ a ∈ Finset.range S.m, S.cF d T i a * S.dF d T a b -
      ∑ j ∈ Finset.range S.n, S.bF d T i j * S.cF d T j b =
    S.toSys.rem S.n S.m i b (d - 4) T / ((d - 4) ^ (S.τ + S.κ) * (S.den S.qk S.qe d T ^ 2 *
      S.den S.dk S.de d T * S.den (S.bk.getD i 0) (S.be.getD i []) d T)) := by
  have ht := pow_ne_zero S.τ hd
  have hk := pow_ne_zero S.κ hd
  set E := S.den (S.bk.getD i 0) (S.be.getD i []) d T with hE
  set Q := S.den S.qk S.qe d T with hQ
  set Δ := S.den S.dk S.de d T with hΔ
  have hok := H.system.1
  have hD (a : ℕ) : S.dF d T a b = ((S.dm.getD a []).getD b .o).cof (tee :: S.F) S.dk
      (S.κ :: S.de) (d - 4) T / ((d - 4) ^ S.κ * Δ) := by
    have h1 : ((S.dm.getD a []).getD b .o).ok S.dk (S.κ :: S.de) = true := by
      rcases getD_mem S.dm a [] with h | h
      · rcases getD_mem (S.dm.getD a []) b .o with h' | h'
        · exact hok _ h _ h'
        · rw [h']; exact ok_o _ _
      · rw [h, List.getD_nil]; exact ok_o _ _
    have h2 := mon_tee S.F S.κ S.de (d - 4) T
    rw [dF, Ent.val_eq h1 H.dk_ne (by rw [h2]; exact mul_ne_zero hk (right_ne_zero_of_mul hδ)), h2]
    congr 1
    rw [hΔ, den]; ring
  have h2 : ∑ a ∈ Finset.range S.m, S.cF d T i a * S.dF d T a b =
      (∑ a ∈ Finset.range S.m, E * Q * pv ((S.U.getD i []).getD a []) (d - 4) T *
        ((S.dm.getD a []).getD b .o).cof (tee :: S.F) S.dk (S.κ :: S.de) (d - 4) T) /
          ((d - 4) ^ (S.τ + S.κ) * (Q ^ 2 * Δ * E)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hD, cF, ← hQ, pow_add]
    field_simp
  have h3 : ∑ j ∈ Finset.range S.n, S.bF d T i j * S.cF d T j b =
      (∑ j ∈ Finset.range S.n, ((d - 4) ^ S.κ * Δ) * Q *
        pv ((S.bm.getD i []).getD j []) (d - 4) T * pv ((S.U.getD j []).getD b []) (d - 4) T) /
          ((d - 4) ^ (S.τ + S.κ) * (Q ^ 2 * Δ * E)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [cF, bF, ← hQ, ← hE, pow_add]
    field_simp
  have e1 : (S.bk.getD i 0 : ℝ) * mon (tee :: S.F) ((S.be.map (0 :: ·)).getD i [])
      (d - 4) T = E := by
    rw [mon_be]; rfl
  have e2 : (S.dk : ℝ) * mon (tee :: S.F) (S.κ :: S.de) (d - 4) T = (d - 4) ^ S.κ * Δ := by
    rw [mon_tee, hΔ, den]; ring
  have e3 : (S.qk : ℝ) * mon (tee :: S.F) (0 :: S.qe) (d - 4) T = Q := by
    rw [mon_tee, hQ, den]; ring
  have h4 : S.toSys.rem S.n S.m i b (d - 4) T = E * ((d - 4) ^ S.κ * Δ) *
      (Q * pv (dS ((S.U.getD i []).getD b [])) (d - 4) T - pv (dS S.q) (d - 4) T *
        pv ((S.U.getD i []).getD b []) (d - 4) T) +
      (∑ a ∈ Finset.range S.m, E * Q * pv ((S.U.getD i []).getD a []) (d - 4) T *
        ((S.dm.getD a []).getD b .o).cof (tee :: S.F) S.dk (S.κ :: S.de) (d - 4) T) -
      ∑ j ∈ Finset.range S.n, ((d - 4) ^ S.κ * Δ) * Q *
        pv ((S.bm.getD i []).getD j []) (d - 4) T * pv ((S.U.getD j []).getD b []) (d - 4) T := by
    rw [← e1, ← e2, ← e3]; rfl
  rw [(H.hasDerivAt_c i b hd hq).deriv, h2, h3, h4, ← hQ, pow_add]
  field_simp

/-- **The remainder is small.** -/
theorem smallRest (H : S.Checks z₁ z₂ z₃) : S.reduction.SmallRest := by
  intro i b
  obtain ⟨l, hl⟩ := H.system.2 i i.2 b (by rw [orders_length]; exact b.2)
  rw [orders_getD _ b.2] at hl
  have hi := H.bk_ne i i.2
  have hg : RegOn S.bad fun d T => evL l (T - 1) (d - 4) / (S.den S.qk S.qe d T ^ 2 *
      S.den S.dk S.de d T * S.den (S.bk.getD i 0) (S.be.getD i []) d T) :=
    (regOn_evL _ l).div ((((regOn_den _ _ _).pow 2).mul (regOn_den _ _ _)).mul (regOn_den _ _ _))
      fun T h h' => mul_ne_zero (mul_ne_zero (pow_ne_zero _ (H.den_ne H.qk_ne _ T h h'))
        (H.den_ne H.dk_ne _ T h h')) (H.den_ne hi _ T h h')
  refine hg.small (k := S.order b) ((((near_ne S.bad).and (H.near_den H.qk_ne S.qe)).and
    ((H.near_den H.dk_ne S.de).and (H.near_den hi (S.be.getD i [])))).mono
      fun d T ⟨⟨hd, hq⟩, hδ, he⟩ => ?_)
  have h1 := H.rest_eq i b hd hq hδ he
  rw [Finset.sum_range, Finset.sum_range, hl] at h1
  change deriv (fun T => S.cF d T i b) T + ∑ a : Fin S.m, S.cF d T i a * S.dF d T a b -
    ∑ j : Fin S.n, S.bF d T i j * S.cF d T j b = _
  rw [h1, add_assoc _ (S.order b) 1, pow_add _ (S.τ + S.κ)]
  have := pow_ne_zero (S.τ + S.κ) hd
  field_simp

/-! ### The limit of the matrix -/

private theorem pv_one (t s : ℝ) : pv [[1]] t s = 1 ∧ pv [[-1]] t s = -1 := by
  simp [pv_cons, ev_cons, ev_nil]

private theorem map_getD (l : List (List ℤ)) (j : ℕ) (t s : ℝ) :
    pv ((l.map fun r => [r]).getD j []) t s = ev (l.getD j []) s := by
  rcases lt_or_ge j l.length with h | h
  · simp [h, pv_cons]
  · simp [h, ev_nil]

theorem analyticAt_ev (l : List ℤ) (s : ℝ) : AnalyticAt ℝ (ev l) s := by
  induction l with
  | nil => exact analyticAt_const
  | cons c l ih => exact analyticAt_const.add (analyticAt_id.mul ih)

theorem analyticAt_pv (f : List (List ℤ)) (t s : ℝ) : AnalyticAt ℝ (pv f t) s := by
  induction f with
  | nil => exact analyticAt_const
  | cons r f ih => exact (analyticAt_ev r s).add (analyticAt_const.mul ih)

theorem analyticAt_mon (F : List (List (List ℤ))) (e : List ℕ) (t s : ℝ) :
    AnalyticAt ℝ (mon F e t) s := by
  induction F generalizing e with
  | nil => exact analyticAt_const
  | cons f F ih =>
    cases e with
    | nil => exact analyticAt_const
    | cons k e => exact ((analyticAt_pv f t s).pow k).mul (ih e)

theorem matrixLimit (H : S.Checks z₁ z₂ z₃) : S.reduction.MatrixLimit := by
  refine ⟨?_, fun i j T₀ h0 h1 => ?_⟩
  · exact fun i j T hT => (analyticAt_ev _ T).div
      (analyticAt_const.mul (analyticAt_mon S.F _ _ T)) (H.limit_ne i i.2 T hT.1 hT.2)
  · have hi := H.bk_ne i i.2
    have h2 : RegOn S.bad fun d T => S.bF d T i j :=
      (regOn_pv _ _).div (regOn_den _ _ _) (H.den_ne hi _)
    have hj : (j : ℕ) < S.n := j.2
    suffices e : S.reduction.A T₀ i j = S.bF 4 T₀ i j by rw [e]; exact h2.tendsto h0 h1
    obtain ⟨g, hg⟩ := combK_ok (H.limit i i.2)
      (fun x hx => (List.eq_of_mem_replicate hx).le.trans H.limit_le) j (by simpa using hj)
    have h4 := hg 0 T₀
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Piece.val, map_getD,
      (pv_one 0 T₀).1, (pv_one 0 T₀).2] at h4
    rw [show (List.replicate S.n 1).getD j 0 = 1 by simp [hj], pow_one, zero_mul] at h4
    have h5 := H.limit_ne i i.2 T₀ h0 fun h => h1 (H.sub h)
    have h6 := H.den_ne hi (S.be.getD i []) T₀ h0 h1
    change ev ((S.am.getD i []).getD j []) T₀ /
      S.den (S.ak.getD i 0) (S.ae.getD i []) 4 T₀ = S.bF 4 T₀ i j
    rw [bF, div_eq_div_iff h5 h6]
    simp only [den, sub_self]
    linear_combination -h4

/-! ### The vertex and the start rows -/

/-- Two quotients whose cross products agree to a finite order in `t`. -/
private theorem small_diff {o : ℕ} {f g p q x y : ℝ → ℝ → ℝ} {l : List (ℕ × ℕ × ℤ)}
    (hp : RegOn S.bad p) (hq : RegOn S.bad q) (hp0 : ∀ T, 0 < T → T ∉ S.bad → p 4 T ≠ 0)
    (hq0 : ∀ T, 0 < T → T ∉ S.bad → q 4 T ≠ 0)
    (hf : ∀ d T, f d T = x d T / ((d - 4) ^ S.τ * p d T))
    (hg : ∀ d T, g d T = y d T / ((d - 4) ^ S.τ * q d T))
    (h : ∀ d T, q d T * x d T - p d T * y d T = (d - 4) ^ (S.τ + o + 1) * evL l (T - 1) (d - 4)) :
    Small S.bad fun d T => (f d T - g d T) * (d - 4) ^ (-(o : ℤ)) := by
  refine ((regOn_evL S.bad l).div (hp.mul hq) fun T h h' =>
    mul_ne_zero (hp0 T h h') (hq0 T h h')).small (k := o)
      (((near_ne S.bad).and ((hp.ne hp0).and (hq.ne hq0))).mono fun d T ⟨hd, h1, h2⟩ => ?_)
  have h3 := pow_ne_zero S.τ hd
  have h4 := h d T
  rw [add_assoc, pow_add] at h4
  rw [hf, hg]
  field_simp
  linear_combination h4

/-- **The row of the vertex.** -/
theorem firstRow (H : S.Checks z₁ z₂ z₃) : S.reduction.FirstRow := by
  intro a
  obtain ⟨l, hl⟩ := combK_ok H.first H.first_le a (by rw [orders_length]; exact a.2)
  rw [orders_getD _ a.2] at hl
  refine small_diff (l := l) (regOn_den _ S.qk S.qe) (regOn_den _ S.rk S.re)
    (H.den_ne H.qk_ne _) (H.den_ne H.rk_ne _) (fun _ _ => rfl) (fun _ _ => rfl) fun d T => ?_
  have h := hl (d - 4) T
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Piece.val,
    (pv_one (d - 4) T).1, (pv_one (d - 4) T).2] at h
  refine Eq.trans ?_ h
  change S.den S.rk S.re d T * pv ((S.U.getD S.i₀ []).getD a []) (d - 4) T -
    S.den S.qk S.qe d T * pv (S.rm.getD a []) (d - 4) T = _
  simp only [den]
  ring

/-- **The start rows.** -/
theorem startRows (H : S.Checks z₁ z₂ z₃) : S.reduction.StartRows := by
  refine ⟨fun j i T₀ h0 h1 => ?_, fun j a => ?_⟩
  · exact ((regOn_pv S.bad _).div (regOn_den _ _ _) (H.den_ne (H.lk_ne j j.2) _)).tendsto h0 h1
  · obtain ⟨l, hl⟩ := combK_ok (H.start j j.2) H.start_le a (by rw [orders_length]; exact a.2)
    rw [orders_getD _ a.2] at hl
    set L := S.den (S.lk.getD j 0) (S.le.getD j []) with hL
    have hL0 := H.den_ne (H.lk_ne j j.2) (S.le.getD j [])
    refine ((regOn_evL S.bad l).div ((regOn_den _ _ _).mul (regOn_den _ S.qk S.qe)) fun T h h' =>
      mul_ne_zero (hL0 T h h') (H.den_ne H.qk_ne _ T h h')).small (k := S.order a)
        (((near_ne S.bad).and ((H.near_den (H.lk_ne j j.2) (S.le.getD j [])).and
          (H.near_den H.qk_ne S.qe))).mono fun d T ⟨hd, h1, h2⟩ => ?_)
    have h3 := pow_ne_zero S.τ hd
    have h4 := hl (d - 4) T
    simp only [List.map_cons, List.map_map, List.sum_cons, Piece.val, Function.comp_def, mon_nil,
      (pv_one (d - 4) T).2, Nat.cast_one, mul_one] at h4
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Finset.sum_range, add_assoc,
      pow_add] at h4
    have h5 : ∑ i : Fin S.n, pv ((S.lm.getD j []).getD i []) (d - 4) T / L d T * S.cF d T i a =
        (∑ i : Fin S.n, pv ((S.lm.getD j []).getD i []) (d - 4) T *
          pv ((S.U.getD i []).getD a []) (d - 4) T) /
            ((d - 4) ^ S.τ * (L d T * S.den S.qk S.qe d T)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [cF]
      field_simp
    change ∑ i : Fin S.n, pv ((S.lm.getD j []).getD i []) (d - 4) T / L d T * S.cF d T i a -
      pv ((S.qm.getD j []).getD a []) (d - 4) T /
        ((d - 4) ^ S.τ * (L d T * S.den S.qk S.qe d T)) = _
    rw [h5, ← sub_div, div_eq_iff (mul_ne_zero h3 (mul_ne_zero h1 h2))]
    have h6 : L d T * S.den S.qk S.qe d T ≠ 0 := mul_ne_zero h1 h2
    field_simp
    linear_combination h4

end Checks

end SysData

end QED.FourLoop.SetThree.Num
end
