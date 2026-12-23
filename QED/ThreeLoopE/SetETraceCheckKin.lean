/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETraceCheckSound
public import QED.ThreeLoopE.SetETraceKinematics
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# The kinematic tables

`Kin.ok fam K` checks that the tables `K` hold the momentum routing of the family `fam` and the
scalar products of `k₁, k₂, k₃, p` as affine forms in the nine denominators. Then the trace of a
combination of words in the momenta of the family is the value of `Kin.trace` at the denominators
(`Kin.trace_den`).
-/

public section

namespace QED.ThreeLoopE.SetETrace.Check

open QED.Dirac QED.Algebra.DiracTrace QED.ThreeLoopD.SetDTrace QED.Algebra.IBPCert.Sector

/-! ### Affine forms -/

/-- `Σ dᵢ xᵢ` over the common positions of two lists. -/
@[expose] noncomputable def sumX : List ℤ → List ℂ → ℂ
  | d :: r, x :: X => d * x + sumX r X
  | _, _ => 0

theorem lin_cons (X : List ℂ) (c : ℤ) (r : List ℤ) :
    lin (ringOps ℂ) X (c :: r) = c + sumX r X := by
  induction r generalizing X with
  | nil => simp [lin, sumX, ringOps]
  | cons d r ih =>
    cases X with
    | nil => simp [lin, sumX, ringOps]
    | cons x X =>
      rw [lin_cons_cons]
      cases h : izero d
      · rw [Bool.cond_false, ih]
        change (d : ℂ) * x + (c + sumX r X) = c + (d * x + sumX r X)
        ring
      · rw [Bool.cond_true, ih, eq_zero_of_izero h]
        simp [sumX]

theorem lin_nil (X : List ℂ) : lin (ringOps ℂ) X [] = 0 := by simp [lin, ringOps]

theorem sumX_addL : ∀ (l m : List ℤ) (X : List ℂ), sumX (addL l m) X = sumX l X + sumX m X
  | [], m, X => by cases X <;> simp [addL, sumX]
  | a :: l, [], X => by cases X <;> simp [addL, sumX]
  | a :: l, b :: m, [] => by simp [addL, sumX]
  | a :: l, b :: m, x :: X => by
    simp only [addL, sumX, sumX_addL l m X, show Int.add a b = a + b from rfl]
    push_cast
    ring

theorem lin_addL (X : List ℂ) (l m : List ℤ) : lin (ringOps ℂ) X (addL l m) =
    lin (ringOps ℂ) X l + lin (ringOps ℂ) X m := by
  cases l with
  | nil => simp [addL, lin_nil]
  | cons a l =>
    cases m with
    | nil => simp [addL, lin_nil]
    | cons b m =>
      simp only [addL, lin_cons, sumX_addL, show Int.add a b = a + b from rfl]
      push_cast
      ring

theorem lin_sclL (X : List ℂ) (c : ℤ) (l : List ℤ) : lin (ringOps ℂ) X (sclL c l) =
    c * lin (ringOps ℂ) X l := by
  have h : ∀ (l : List ℤ) (X : List ℂ), sumX (l.map (Int.mul c)) X = c * sumX l X := by
    intro l
    induction l with
    | nil => intro X; simp [sumX]
    | cons a l ih =>
      intro X
      cases X with
      | nil => simp [sumX]
      | cons x X =>
        simp only [List.map_cons, sumX, ih, show Int.mul c a = c * a from rfl]
        push_cast
        ring
  cases l with
  | nil => simp [sclL, lin_nil]
  | cons a l =>
    simp only [sclL, List.map_cons, lin_cons, h, show Int.mul c a = c * a from rfl]
    push_cast
    ring

/-! ### The basic vectors -/

/-- The vectors `k₁, k₂, k₃, p`, and zero for the other numbers. -/
@[expose] def basisV (k₁ k₂ k₃ : Fin 4 → ℂ) : ℕ → Fin 4 → ℂ
  | 0 => k₁
  | 1 => k₂
  | 2 => k₃
  | 3 => sdUnitRestMomentum
  | _ => 0

/-- The momenta of the letters: those of the nine denominators, and `p` for the letter `9`. -/
@[expose] noncomputable def letterV (fam : Fin 10) (k₁ k₂ k₃ : Fin 4 → ℂ) (l : ℕ) : Fin 4 → ℂ :=
  if h : l < 9 then seTraceMomentum fam k₁ k₂ k₃ ⟨l, h⟩ else sdUnitRestMomentum

/-- The affine form for the basic vectors `a ≤ b`. -/
@[expose] def Kin.row (K : Kin) (a b : ℕ) : List ℤ := getDA [] (getDA [] K.gram a) (b - a)

/-- The coefficient of the denominator `i` in an affine form. -/
@[expose] def cof (r : List ℤ) (i : Fin 9) : ℤ := getDA 0 r (i.val + 1)

/-- The matrix of the quadratic form `Σ rᵢ qᵢ²` in the basic vectors. -/
@[expose] def quadM (fam : Fin 10) (r : List ℤ) (x y : Fin 4) : ℤ :=
  ∑ i : Fin 9, cof r i * seTraceMomentumCoeffs fam i x * seTraceMomentumCoeffs fam i y

/-- The matrix of the square of the basic vector `a`, or of twice the product of `a` and `b`. -/
@[expose] def pairM (a b x y : Fin 4) : ℤ :=
  (if x = a ∧ y = b then 1 else 0) + (if a ≠ b ∧ x = b ∧ y = a then 1 else 0)

/-- The check of one affine form. -/
@[expose] def rowOk (fam : Fin 10) (a b : Fin 4) (r : List ℤ) : Bool :=
  decide (r.length = 10) &&
  decide (∀ x y : Fin 4, ¬ (x = 3 ∧ y = 3) → quadM fam r x y = pairM a b x y) &&
  decide (getDA 0 r 0 + ∑ i : Fin 9, cof r i * seTraceMassSq fam i - quadM fam r 3 3 =
    -pairM a b 3 3)

/-- The check of the tables. -/
@[expose] def Kin.ok (fam : Fin 10) (K : Kin) : Bool :=
  decide (K.mom =
    (List.ofFn fun i : Fin 9 => List.ofFn (seTraceMomentumCoeffs fam i)) ++ [[0, 0, 0, 1]]) &&
  decide (K.gram.map List.length = [4, 3, 2, 1]) &&
  decide (∀ a b : Fin 4, a ≤ b → rowOk fam a b (K.row a b) = true)

variable (fam : Fin 10) (k₁ k₂ k₃ : Fin 4 → ℂ)

theorem dotV_add_left (a b c : Fin 4 → ℂ) : dotV (a + b) c = dotV a c + dotV b c := by
  simp only [dotV, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem dotV_smul_left (x : ℂ) (a b : Fin 4 → ℂ) : dotV (x • a) b = x * dotV a b := by
  simp only [dotV, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem dotV_add_right (a b c : Fin 4 → ℂ) : dotV a (b + c) = dotV a b + dotV a c := by
  rw [dotV_comm, dotV_add_left, dotV_comm b, dotV_comm c]

theorem dotV_smul_right (x : ℂ) (a b : Fin 4 → ℂ) : dotV a (x • b) = x * dotV a b := by
  rw [dotV_comm, dotV_smul_left, dotV_comm b]

theorem dotV_zero_right (a : Fin 4 → ℂ) : dotV a 0 = 0 := by simp [dotV]

theorem dotV_sum_left {ι : Type*} (s : Finset ι) (f : ι → Fin 4 → ℂ) (b : Fin 4 → ℂ) :
    dotV (∑ i ∈ s, f i) b = ∑ i ∈ s, dotV (f i) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dotV]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dotV_add_left, ih]

theorem dotV_rest : dotV sdUnitRestMomentum sdUnitRestMomentum = -1 := by
  simp [dotV, sdUnitRestMomentum, Fin.sum_univ_four, Minkowski.metric]

theorem basisV_eq (x : Fin 4) : ![k₁, k₂, k₃, sdUnitRestMomentum] x = basisV k₁ k₂ k₃ x := by
  fin_cases x <;> rfl

/-- The denominators as quadratic forms in the basic vectors. -/
theorem seTraceDen_eq (i : Fin 9) : seTraceDen fam k₁ k₂ k₃ i =
    (∑ x : Fin 4, ∑ y : Fin 4, (seTraceMomentumCoeffs fam i x : ℂ) *
      (seTraceMomentumCoeffs fam i y : ℂ) *
        dotV (basisV k₁ k₂ k₃ x) (basisV k₁ k₂ k₃ y)) + (seTraceMassSq fam i : ℂ) := by
  unfold seTraceDen seTraceMomentum
  simp only [basisV_eq, dotV_sum_left, dotV_smul_left]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [dotV_comm, dotV_sum_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [dotV_smul_left, dotV_comm (basisV k₁ k₂ k₃ y)]
  ring

theorem lin_list9 (D : Fin 9 → ℂ) (r : List ℤ) (hr : r.length = 10) :
    lin (ringOps ℂ) (list9 D) r = (getDA 0 r 0 : ℤ) + ∑ i : Fin 9, (cof r i : ℂ) * D i := by
  match r, hr with
  | [c, a0, a1, a2, a3, a4, a5, a6, a7, a8], _ =>
    rw [lin_cons]
    simp only [list9, sumX, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [cof, getDA]

/-- An affine form that passes the check gives the scalar product. -/
theorem lin_of_rowOk {a b : Fin 4} {r : List ℤ} (h : rowOk fam a b r = true) :
    lin (ringOps ℂ) (list9 (seTraceDen fam k₁ k₂ k₃)) r =
      (if a = b then 1 else 2) * dotV (basisV k₁ k₂ k₃ a) (basisV k₁ k₂ k₃ b) := by
  simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hl, hq⟩, hc⟩ := h
  rw [lin_list9 _ _ hl]
  set d : Fin 4 → Fin 4 → ℂ := fun x y => dotV (basisV k₁ k₂ k₃ x) (basisV k₁ k₂ k₃ y) with hd
  have hd3 : d 3 3 = -1 := dotV_rest
  have h1 : ∑ i : Fin 9, (cof r i : ℂ) * seTraceDen fam k₁ k₂ k₃ i =
      (∑ x : Fin 4, ∑ y : Fin 4, (quadM fam r x y : ℂ) * d x y) +
        ((∑ i : Fin 9, cof r i * seTraceMassSq fam i : ℤ) : ℂ) := by
    simp only [seTraceDen_eq, mul_add, Finset.sum_add_distrib, quadM, Int.cast_sum, Int.cast_mul,
      Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have h2 : (∑ x : Fin 4, ∑ y : Fin 4, (quadM fam r x y : ℂ) * d x y) =
      (∑ x : Fin 4, ∑ y : Fin 4, (pairM a b x y : ℂ) * d x y) -
        ((quadM fam r 3 3 : ℂ) - (pairM a b 3 3 : ℂ)) := by
    have h4 : ∀ x y : Fin 4, (quadM fam r x y : ℂ) * d x y = (pairM a b x y : ℂ) * d x y +
        if x = 3 then (if y = 3 then -((quadM fam r 3 3 : ℂ) - (pairM a b 3 3 : ℂ)) else 0)
          else 0 := by
      intro x y
      by_cases hx : x = 3
      · by_cases hy : y = 3
        · subst hx hy
          simp only [hd3, ite_true]
          ring
        · simp [hq x y fun h => hy h.2, hy]
      · simp [hq x y fun h => hx h.1, hx]
    simp only [h4, Finset.sum_add_distrib]
    simp
    ring
  have h3 : (∑ x : Fin 4, ∑ y : Fin 4, (pairM a b x y : ℂ) * d x y) =
      (if a = b then 1 else 2) * d a b := by
    have hs : d b a = d a b := dotV_comm _ _
    by_cases hab : a = b
    · subst hab
      simp [pairM, ite_and]
    · simp [pairM, ite_and, add_mul, Finset.sum_add_distrib, hab, hs]
      ring
  have hc' := congrArg (fun z : ℤ => (z : ℂ)) hc
  push_cast at hc' h1 ⊢
  rw [h1, h2, h3]
  linear_combination hc'

/-- The rows of the coefficient table. -/
theorem mom_getDA {K : Kin} (h : K.mom =
      (List.ofFn fun i : Fin 9 => List.ofFn (seTraceMomentumCoeffs fam i)) ++ [[0, 0, 0, 1]])
    (l : ℕ) (hl : l < 10) : ∃ c : Fin 4 → ℤ, rGetL K.mom l = [c 0, c 1, c 2, c 3] ∧
      vecC (basisV k₁ k₂ k₃) 0 [c 0, c 1, c 2, c 3] = letterV fam k₁ k₂ k₃ l := by
  have hv : ∀ c : Fin 4 → ℤ, vecC (basisV k₁ k₂ k₃) 0 [c 0, c 1, c 2, c 3] =
      ∑ r : Fin 4, (c r : ℂ) • ![k₁, k₂, k₃, sdUnitRestMomentum] r := by
    intro c
    simp only [vecC, basisV_eq, Fin.sum_univ_four, add_zero, add_assoc]
    rfl
  rw [h]
  by_cases h9 : l < 9
  · refine ⟨seTraceMomentumCoeffs fam ⟨l, h9⟩, ?_, ?_⟩
    · interval_cases l <;> rfl
    · rw [hv, letterV, dite_eq_left h9]
      rfl
  · obtain rfl : l = 9 := by omega
    refine ⟨![0, 0, 0, 1], rfl, ?_⟩
    rw [hv, letterV, dite_eq_right (by omega)]
    simp [Fin.sum_univ_four]

theorem rGetL_map {γ δ : Type} (g : List γ → List δ) (h0 : g [] = []) :
    ∀ (l : List (List γ)) (n : ℕ), rGetL (l.map g) n = g (rGetL l n)
  | [], _ => h0.symm
  | _ :: _, 0 => rfl
  | _ :: l, n + 1 => rGetL_map g h0 l n

/-- **The tables of a family.** The trace of a combination of words is the value of the trace
functional at the denominators. -/
theorem Kin.trace_den {K : Kin} (h : K.ok fam = true) (σ : ℕ → Fin 4) (t : Trie)
    (hc : t.closed = true) :
    K.trace (ringOps ℂ) (list9 (seTraceDen fam k₁ k₂ k₃)) t =
      (t.den (matL (letterV fam k₁ k₂ k₃) σ)).trace := by
  simp only [Kin.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hm, hs⟩, hr⟩ := h
  set X := list9 (seTraceDen fam k₁ k₂ k₃) with hX
  set V := basisV k₁ k₂ k₃ with hVd
  have hrow : ∀ a b : Fin 4, a ≤ b → lin (ringOps ℂ) X (K.row a b) =
      (if a = b then 1 else 2) * dotV (V a) (V b) := fun a b hab =>
    lin_of_rowOk fam k₁ k₂ k₃ (hr a b hab)
  have hV : ∀ n, 4 ≤ n → V n = 0 := by
    intro n hn
    match n, hn with
    | n + 4, _ => rfl
  refine Kin.trace_eq V K X hV ?_ ?_ σ t hc
  · intro a b hab
    change lin (ringOps ℂ) X (K.row a b) = _
    by_cases hb : b < 4
    · have := hrow ⟨a, by omega⟩ ⟨b, hb⟩ (by simpa using hab.le)
      simpa [Fin.ext_iff, hab.ne] using this
    · rw [hV b (by omega), dotV_zero_right, mul_zero]
      have : K.row a b = [] := by
        unfold Kin.row
        match hg : K.gram, hs with
        | [[_, _, _, _], [_, _, _], [_, _], [_]], _ =>
          obtain ⟨e, rfl⟩ : ∃ e, b = e + 4 := ⟨b - 4, by omega⟩
          match a with
          | 0 => rfl
          | 1 => rw [show e + 4 - 1 = e + 3 by omega]; rfl
          | 2 => rw [show e + 4 - 2 = e + 2 by omega]; rfl
          | 3 => rw [show e + 4 - 3 = e + 1 by omega]; rfl
          | a + 4 => rfl
      rw [this, lin_nil]
  · intro l hl
    obtain ⟨c, hc1, hc2⟩ := mom_getDA fam k₁ k₂ k₃ hm l hl
    have htab : rGetL (K.tab (ringOps ℂ) X) l =
        (gamRow [c 0, c 1, c 2, c 3] K.gram).map fun e => (e.1, lin (ringOps ℂ) X e.2) := by
      unfold Kin.tab
      rw [← hc1]
      exact rGetL_map (fun c => (gamRow c K.gram).map fun e => (e.1, lin (ringOps ℂ) X e.2))
        (by simp [gamRow]) K.mom l
    rw [htab, ← hc2]
    have h00 := hrow 0 0 (by decide)
    have h01 := hrow 0 1 (by decide)
    have h02 := hrow 0 2 (by decide)
    have h03 := hrow 0 3 (by decide)
    have h11 := hrow 1 1 (by decide)
    have h12 := hrow 1 2 (by decide)
    have h13 := hrow 1 3 (by decide)
    have h22 := hrow 2 2 (by decide)
    have h23 := hrow 2 3 (by decide)
    have h33 := hrow 3 3 (by decide)
    unfold Kin.row at h00 h01 h02 h03 h11 h12 h13 h22 h23 h33
    match hg : K.gram, hs with
    | [[r00, r01, r02, r03], [r11, r12, r13], [r22, r23], [r33]], _ =>
      rw [hg] at h00 h01 h02 h03 h11 h12 h13 h22 h23 h33
      simp [getDA] at h00 h01 h02 h03 h11 h12 h13 h22 h23 h33
      refine ⟨?_, by simp [gamRow, hVd]⟩
      simp only [gamRow, List.map_cons, List.map_nil, RowOk, dotL, lin_addL, lin_sclL, lin_nil,
        h00, h01, h02, h03, h11, h12, h13, h22, h23, h33, vecC, dotV_add_right, dotV_smul_right,
        dotV_zero_right, Nat.zero_add, Nat.reduceAdd, and_true]
      refine ⟨by ring, by ring, by ring, by ring⟩

end QED.ThreeLoopE.SetETrace.Check
