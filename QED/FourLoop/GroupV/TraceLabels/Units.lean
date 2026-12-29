/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.Factors
public import QED.FourLoop.GroupV.SectorHost
public import QED.FourLoop.GroupV.Hosts
public import QED.FourLoop.LineTrace.SumValue

/-!
# The finite tests that compare a run with a host

* `zVar`: the labels as units; `two`: the unit `2`;
* `rowOk`: the test with integers that the scalar products of a run are those of the host;
* `matches_of_test`: all conditions of `Matches` from this test.
-/

@[expose] public section

open Finset QED.DimReg QED.DimReg.FormalTrace QED.DimReg.GaussCert
open QED.FourLoop.LineTrace hiding Point
open QED.FourLoop.LineTrace (Point)
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.GroupV.TraceLabels

noncomputable section

/-- The label with the number `i` as a unit. -/
def zVar (K : ℕ) (i : ℕ) : (LabelSum K)ˣ :=
  let e : Fin K → ℤ := fun a => if a.val = i then 1 else 0
  ⟨labelMonomial e, labelMonomial (-e), by simp [labelMonomial, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.one_def], by simp [labelMonomial, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.one_def]⟩

/-- The unit `2`. -/
def two (K : ℕ) :
    (LabelSum K)ˣ := Units.map (algebraMap ℝ (LabelSum K) : ℝ →* LabelSum K)
      (Units.mk0 2 two_ne_zero)

/-- The unit `2` is the number `2`. -/
theorem two_val (K : ℕ) : (two K : LabelSum K) = 2 := map_ofNat (algebraMap ℝ (LabelSum K)) 2

private theorem runVar_val (K : ℕ) (j : ℕ) :
    ((runVar (two K) (zVar K) j : (LabelSum K)ˣ) : LabelSum K) =
    (1 / 2 : ℝ) • labelMonomial (-(fun a : Fin K => if a.val = j - 1 then 1 else 0)) := by
  rw [runVar, Units.val_mul, one_div, Algebra.smul_def]
  rfl

/-- The test of the scalar products `G` of a run. The scalar products `T` of the host are linear
in the denominators with the common divisor `T.D`; the constant terms and the coefficients of the
`K` labels are compared as integers. -/
def rowOk (G : Gram) (S : Sec) (T : Scal) (K : ℕ) : Bool :=
  (List.range 5).all fun i => (List.range 5).all fun j =>
    let a := if i = 0 then 4 else i - 1
    let b := if j = 0 then 4 else j - 1
    (G i j).all (fun e => decide (e.1 ≤ K)) &&
    decide (T.at a b S.K + ((List.range K).map fun c =>
      T.at a b c * ((S.var c).a + (S.var c).b)).sum = T.D * coefOf (G i j) 0) &&
      (List.range K).all fun c => decide (T.D * coefOf (G i j) (c + 1) = -2 * T.at a b c)

private theorem linOf_eq {R : Type*} [CommRing R] (u : ℕ → Rˣ) {K : ℕ} {l : List (ℕ × ℤ)}
    (h : ∀ e ∈ l, e.1 ≤ K) :
    linOf u l = (coefOf l 0 : R) + ∑ c : Fin K, (coefOf l (c + 1) : R) * u (c + 1) := by
  induction l with
  | nil => simp [linOf, coefOf]
  | cons e l ih =>
    rw [List.forall_mem_cons] at h
    have h1 : linOf u (e :: l) = (e.2 : R) * (if e.1 = 0 then (1 : R) else (u e.1 : R)) +
        linOf u l := by
      rw [linOf, List.map_cons, List.sum_cons]; rfl
    have h2 (c : ℕ) : (coefOf (e :: l) c : R) = (if e.1 = c then (e.2 : R) else 0) +
        coefOf l c := by
      rw [coefOf, List.map_cons, List.sum_cons, Int.cast_add, apply_ite (Int.cast : ℤ → R),
        Int.cast_zero]; rfl
    simp only [h1, ih h.2, h2, add_mul, sum_add_distrib]
    rcases Nat.eq_zero_or_pos e.1 with h0 | h0
    · have h3 : ∑ c : Fin K, (if e.1 = (c : ℕ) + 1 then (e.2 : R) else 0) * (u (c + 1) : R) = 0 :=
        sum_eq_zero fun c _ => by rw [ite_eq_right (by omega), zero_mul]
      rw [h3, ite_eq_left h0, ite_eq_left h0]
      ring
    · have h3 : ∑ c : Fin K, (if e.1 = (c : ℕ) + 1 then (e.2 : R) else 0) * (u (c + 1) : R) =
          e.2 * u e.1 := by
        have := h.1
        rw [sum_eq_single_of_mem (⟨e.1 - 1, by omega⟩ : Fin K) (mem_univ _)]
        · have : e.1 - 1 + 1 = e.1 := by omega
          simp [this]
        · intro c _ hc
          rw [ite_eq_right, zero_mul]
          intro h3
          exact hc (Fin.ext (by simp [h3]))
      rw [h3, ite_eq_right h0.ne', ite_eq_right h0.ne']
      ring

variable {q M : ℕ}

private theorem numeratorLabels_sectorDots (S : Sec) (T : Scal) (i j : Fin 5) :
    numeratorLabels (sectorDots q M S T 1 i j) =
      algebraMap ℝ _ (-(((T.at i j S.K + ((List.range (4 + q + M)).map fun c =>
        T.at i j c * ((S.var c).a + (S.var c).b)).sum : ℤ) : ℝ) / T.D)) +
      ∑ c : Fin (4 + q + M), (T.at i j c / T.D : ℝ) • labelMonomial (-Pi.single c 1) := by
  have h1 : (-(T.at i j S.K / T.D) - ∑ b : Fin (4 + q + M), (T.at i j b / T.D : ℝ) * ((S.var b).a +
    (S.var b).b * 1) : ℝ) =
      -(((T.at i j S.K + ((List.range (4 + q + M)).map fun c =>
        T.at i j c * ((S.var c).a + (S.var c).b)).sum : ℤ) : ℝ) / T.D) := by
    have h3 : ((List.range (4 + q + M)).map fun c => T.at i j c * ((S.var c).a + (S.var c).b)).sum =
        ∑ c : Fin (4 + q + M), T.at i j c * ((S.var c).a + (S.var c).b) := by
      rw [Fin.sum_univ_eq_sum_range fun c => T.at i j c * ((S.var c).a + (S.var c).b)]; rfl
    have h4 : ∑ b : Fin (4 + q + M), (T.at i j b / T.D : ℝ) * ((S.var b).a + (S.var b).b * 1) =
        (∑ b : Fin (4 + q + M), (T.at i j b : ℝ) * ((S.var b).a + (S.var b).b)) / T.D := by
      rw [sum_div]; exact sum_congr rfl fun b _ => by ring
    rw [h3, h4]
    push_cast
    ring
  rw [sectorDots, h1, numeratorLabels, map_add, MvPolynomial.aeval_C, map_sum]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun c _ => ?_)
  rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Algebra.smul_def]

/-- **The scalar products of a run are those of the host.** -/
private theorem gram_of_test {S : Sec} {T : Scal} {G : Gram} (hD : T.D ≠ 0)
    (h : rowOk G S T (4 + q + M) = true) (hG : ∀ i j, 5 ≤ i ∨ 5 ≤ j → G i j = [])
    (δ : LabelSum (4 + q + M)) (i j : ℕ) :
    (dataAt δ (runVar (two _) (zVar _)) G).gram i j =
      -pairLabels (sectorDots q M S T 1) (base i) (base j) := by
  have hz (i) (hi : 5 ≤ i) : base i = 0 := funext fun a => ite_eq_right (by omega)
  by_cases hi : 5 ≤ i
  · simp [dataAt, hG i j (.inl hi), linOf, hz i hi, pairLabels_eq]
  by_cases hj : 5 ≤ j
  · simp [dataAt, hG i j (.inr hj), linOf, hz j hj, pairLabels_eq]
  rw [not_le] at hi hj
  let a : Fin 5 := ⟨if i = 0 then 4 else i - 1, by split_ifs <;> omega⟩
  let b : Fin 5 := ⟨if j = 0 then 4 else j - 1, by split_ifs <;> omega⟩
  have hb (i : ℕ) (hi : i < 5) (a : Fin 5) (ha : a.val = if i = 0 then 4 else i - 1) : base i =
      Pi.single a 1 := by
    funext c
    simp only [base, Pi.single_apply, Fin.ext_iff, ha, hi, true_and, eq_comm]
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 h i (List.mem_range.2 hi)) j
    (List.mem_range.2 hj)
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h1
  obtain ⟨⟨h2, h3⟩, h4⟩ := h1
  have h5 : pairLabels (sectorDots q M S T 1) (base i) (base j) =
      numeratorLabels (sectorDots q M S T 1 a b) := by
    rw [hb i hi a rfl, hb j hj b rfl, pairLabels_eq, sum_eq_single_of_mem a (mem_univ _),
      sum_eq_single_of_mem b (mem_univ _)]
    · simp
    · intro c _ hc; simp [hc]
    · intro c _ hc; simp [hc]
  have hD' : (T.D : ℝ) ≠ 0 := by exact_mod_cast hD
  rw [h5, numeratorLabels_sectorDots S T a b, h3]
  change linOf _ (G i j) = _
  rw [linOf_eq _ h2, neg_add, ← map_neg, neg_neg, Int.cast_mul, mul_div_cancel_left₀ _ hD',
    ← sum_neg_distrib]
  refine congrArg₂ (· + ·) (map_intCast _ _).symm (sum_congr rfl fun c _ => ?_)
  have h6 := h4 c c.2
  have h7 : (coefOf (G i j) (c + 1) : ℝ) * (1 / 2) = -(T.at a b c / T.D) := by
    have := congrArg (Int.cast : ℤ → ℝ) h6
    push_cast at this
    field_simp
    linarith
  have h8 : (-(fun x : Fin (4 + q + M) => if x.val = (c : ℕ) + 1 - 1 then (1 : ℤ) else 0)) =
      -Pi.single c 1 := by
    funext x
    simp [Pi.single_apply, Fin.ext_iff]
  rw [runVar_val, h8, ← neg_smul, ← h7, mul_smul,
    ← map_intCast (algebraMap ℝ (LabelSum (4 + q + M))), ← Algebra.smul_def]

/-- **The conditions for a run on a host**, from finite tests. -/
theorem matches_of_test {mask : Fin q → Finset Photon} {S : Sec} {T : Scal} {G : Gram}
    {num : List (ℕ × ℤ) → ℕ} (hD : T.D ≠ 0) (h : rowOk G S T (4 + q + M) = true)
    (hG : ∀ i j, 5 ≤ i ∨ 5 ≤ j → G i j = [])
    (hn : ∀ j : Fin q, num ((0, 1) :: ((List.range 4).filter fun i => ∃ h : i < 4,
        (⟨i, h⟩ : Photon) ∈ mask j).map fun i => (i + 1, 1)) = 4 + j.val)
    (d : ℝ) :
    Matches mask (sectorDots q M S T 1) (dataAt (algebraMap ℝ _ d) (runVar (two _) (zVar (4 + q +
      M))) G) num d where
  dim := rfl
  gram := gram_of_test hD h hG _
  inv j := by
    have h1 : ((runVar (two _) (zVar (4 + q + M)) (4 + j.val + 1))⁻¹ : (LabelSum (4 + q + M))ˣ) =
        two _ * zVar (4 + q + M) (4 + j.val) := by
          rw [runVar, mul_inv, inv_inv, inv_inv, Nat.add_sub_cancel]
    change (((runVar (two _) (zVar (4 + q + M)) (4 + j.val + 1))⁻¹ : (LabelSum (4 + q + M))ˣ) :
      LabelSum (4 + q + M)) = _
    rw [h1, Units.val_mul, Algebra.smul_def]
    refine congrArg₂ (· * ·) rfl (congrArg labelMonomial (funext fun x => ?_))
    simp [Pi.single_apply, Fin.ext_iff]
  num := hn

end

end QED.FourLoop.GroupV.TraceLabels

end
