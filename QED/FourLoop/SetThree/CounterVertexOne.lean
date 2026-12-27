/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.CounterVertexWord
public import QED.FourLoop.SetThree.RowsTable
public import QED.ChainProof.SetECtNumLinkOne

/-!
# The projection of the graphs with one photon and counterterms

* `stepWt`, `levK`, `levM`: the weight of a vertex relative to the vertex `i e γ`, and the
  coefficients of the counterterm of the electron line of level `n`.
* `line_00`, …, `line_02`: the ordered product of a graph with one photon and at most two
  counterterms on the electron line is a multiple of `seCtLine`.
* `linkProj_one`: the projection of the integrand of such a graph is `seCtOne`.
-/

@[expose] public section

open Complex Matrix
open QED.WickModel QED.OrderNine QED.Dirac QED.Algebra.DiracTrace
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id Duo)
open QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace
open QED.ChainProof.RepsIntBB QED.ChainProof.SetEFixed QED.ChainProof.SetECtNumLink
open QED.FourLoop.SetThree

namespace QED.FourLoop.Rows

/-! ### Vertices -/

/-- The weight of a vertex relative to `i e γ`. -/
noncomputable def stepWt {c : ℕ} (P : Params) (E : Ct) : Step c → ℂ
  | .gauge _ => 1
  | .current n _ => ((P.e ^ (2 * (n + 1)) * E.d₁ electron n : ℝ) : ℂ)
  | .kinetic _ => 0

/-- The coefficient of `pslash` in the counterterm of the electron line of level `n`. -/
noncomputable def levK (P : Params) (E : Ct) (n : ℕ) : ℂ :=
  ((P.e ^ (2 * (n + 1)) * E.d₂ electron n : ℝ) : ℂ)

/-- The coefficient of the mass in the counterterm of the electron line of level `n`. -/
noncomputable def levM (P : Params) (E : Ct) (n : ℕ) : ℂ :=
  ((P.e ^ (2 * (n + 1)) * E.dm electron n : ℝ) : ℂ)

theorem stepD_port {c : ℕ} {P : Params} {E : Ct} {l : Option (Fin c × Fin 2) → Id} {z : ℂ}
    {κ : Fin 4 → ℂ} {a : Fin 3} {s : Step c} {b : Option (Fin c × Fin 2)} (h : s.port = some b) :
    stepD P E l z κ a s = (I * P.e) • TrivSqZeroExt.inl (stepWt P E s • gamma (l b)) := by
  cases s with
  | gauge b' =>
    obtain rfl : b' = b := Option.some_injective _ h
    simp [stepD, stepWt, ← TrivSqZeroExt.inl_smul]
  | current n b' =>
    obtain rfl : b' = b := Option.some_injective _ h
    rw [stepD, stepWt, ← TrivSqZeroExt.inl_smul, smul_smul]
    congr 2
    push_cast
    ring
  | kinetic n => exact absurd h (by simp [Step.port])

theorem stepD_line {c : ℕ} (P : Params) (E : Ct) (l : Option (Fin c × Fin 2) → Id) (z : ℂ)
    (κ : Fin 4 → ℂ) (a : Fin 3) (n : ℕ) : stepD P E l z κ a (.kinetic n) =
      (-I * P.m) • seCtIns (levK P E n) (levM P E n) z κ a := by
  rw [stepD, smul_smul]
  rfl

/-! ### Lines -/

namespace LineGraph

/-- The place of the photon ends decides which of them have been passed. -/
theorem passed_congr {m c : ℕ} {s s' : Fin (m + 1) → Step c} (h : ∀ i, (s i).port = (s' i).port)
    (j : Fin m) (b : Option (Fin c × Fin 2)) :
    passed ⟨m, c, s⟩ j b = passed ⟨m, c, s'⟩ j b := by
  refine congrArg (List.any (List.finRange (m + 1))) (funext fun l => ?_)
  exact congrArg (fun q => decide (l.val ≤ j.val) && decide (q = some b)) (h l)

theorem coefU_congr {m c : ℕ} {s s' : Fin (m + 1) → Step c} (h : ∀ i, (s i).port = (s' i).port) :
    coefU ⟨m, c, s⟩ = coefU ⟨m, c, s'⟩ := by
  funext j
  unfold coefU
  rw [passed_congr h]

theorem momU_congr {m c : ℕ} {s s' : Fin (m + 1) → Step c} (h : ∀ i, (s i).port = (s' i).port) :
    momU ⟨m, c, s⟩ = momU ⟨m, c, s'⟩ := by
  funext k j
  unfold momU under
  simp only [passed_congr h]

/-- The coefficients of the transfer, from the side of the external photon. -/
theorem coefU_of {x : LineGraph} {b : Fin x.m → Bool} (h : ∀ i, x.passed i none = b i)
    (i : Fin x.m) : x.coefU i = if b i then 1 / 2 else -1 / 2 := by
  rw [coefU, h]

/-- With one photon over all lines there is one electron momentum. -/
theorem momU_one {m : ℕ} {s : Fin (m + 1) → Step 1}
    (h : ∀ i, under ⟨m, 1, s⟩ i 0 = true) (k : Fin 1 → Fin 4 → ℂ) (i : Fin m) :
    momU ⟨m, 1, s⟩ k i = sdUnitRestMomentum + k 0 := by
  unfold momU
  rw [Fin.sum_univ_one, ite_eq_left (h i)]

end LineGraph

open LineGraph Step

/-! ### One photon -/

section One

variable (P : Params) (E : Ct) (n n' : ℕ) (s₀ s₁ s₂ : Step 1)

/-- The electron slots of the graphs with one photon. -/
noncomputable def slotOne (ν : Fin 2 → ℕ) (k : Fin 4 → ℂ) (i : Fin 2) (a : Fin 3) : SeCtDual :=
  seCtSlot (levK P E n) (levM P E n) (seCtCoeff 0 i) (sdUnitRestMomentum - -k) a (ν i)

/-- The product of the scalar factors of the three vertices and two propagators. -/
noncomputable def oneK : ℂ := (I * P.e) ^ 3 * ((1 / I) * (P.m : ℂ)⁻¹) ^ 2

/-- The ordered product of the graph with the steps `s` is that of the vertex with one photon,
with the weights `stepWt` and `ν i` counterterms on the line `i`. -/
def LineOne {m : ℕ} (s : Fin (m + 1) → Step 1) (ν : Fin 2 → ℕ) : Prop :=
  ∀ (k : Fin 1 → Fin 4 → ℂ) (a : Fin 3) (μ : Id) (r : Fin 1 → Id),
    dualWord ⟨m, 1, s⟩ P E k a μ r = oneK P •
      seCtLine seCtOrd1 0 ![stepWt P E s₀, stepWt P E s₁, stepWt P E s₂]
        (fun i => slotOne P E n ν (k 0) i a) r μ

variable {P E n s₀ s₁ s₂}

private theorem prop_ins (hm : P.m ≠ 0) :
    ((1 / I) * (P.m : ℂ)⁻¹) * (-I * P.m) = -1 := by
  have hm' : (P.m : ℂ) ≠ 0 := by exact_mod_cast hm
  field_simp

variable (h₀ : s₀.port = some (some (0, 0))) (h₁ : s₁.port = some none)
  (h₂ : s₂.port = some (some (0, 1)))
include h₀ h₁ h₂

theorem line_00 : LineOne P E n s₀ s₁ s₂ ![s₀, s₁, s₂] ![0, 0] := by
  intro k a μ r
  have hp : ∀ i, ((![s₀, s₁, s₂] : Fin 3 → Step 1) i).port =
      ((![out 0, ext, back 0] : Fin 3 → Step 1) i).port := by
    intro i; fin_cases i <;> assumption
  have hu := momU_one (s := ![out 0, ext, back 0]) (by decide) k
  have hc := coefU_of (x := ⟨2, 1, ![out 0, ext, back 0]⟩) (b := ![false, true]) (by decide)
  rw [seCtLine_one]
  unfold dualWord
  rw [coefI, momI, coefU_congr hp, momU_congr hp]
  simp only [dualProd, hu, hc]
  change stepD P E _ _ _ a s₂ * _ * stepD P E _ _ _ a s₁ * _ * stepD P E _ _ _ a s₀ = _
  rw [stepD_port h₀, stepD_port h₁, stepD_port h₂]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, oneK, slotOne, oneVert, index, seCtCoeff,
    sub_neg_eq_add]
  congr 1
  ring

variable (hm : P.m ≠ 0)

include hm in
theorem line_10 : LineOne P E n s₀ s₁ s₂ ![s₀, line n, s₁, s₂] ![1, 0] := by
  intro k a μ r
  have hp : ∀ i, ((![s₀, line n, s₁, s₂] : Fin 4 → Step 1) i).port =
      ((![out 0, line n, ext, back 0] : Fin 4 → Step 1) i).port := by
    intro i; fin_cases i <;> first | assumption | rfl
  have hu := momU_one (s := ![out 0, line n, ext, back 0])
    (fun i => by fin_cases i <;> rfl) k
  have hc := coefU_of (x := ⟨3, 1, ![out 0, line n, ext, back 0]⟩) (b := ![false, false, true])
    fun i => by fin_cases i <;> rfl
  rw [seCtLine_one]
  unfold dualWord
  rw [coefI, momI, coefU_congr hp, momU_congr hp]
  simp only [dualProd, hu, hc]
  change stepD P E _ _ _ a s₂ * _ *
    stepD P E _ _ _ a s₁ * _ * stepD P E _ _ _ a (line n) * _ * stepD P E _ _ _ a s₀ = _
  rw [stepD_port h₀, stepD_port h₁, stepD_port h₂]
  simp only [stepD_line, Fin.cons_succ, hu, hc, oneK, slotOne, oneVert, index, seCtCoeff,
    sub_neg_eq_add, seCtSlot, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Bool.false_eq_true, ite_true, ite_false, Fin.val_zero, Fin.val_one, le_refl,
    Nat.one_ne_zero, Nat.le_zero, smul_mul_assoc, mul_smul_comm, smul_smul, mul_neg, neg_mul,
    smul_neg, mul_assoc]
  rw [← neg_smul]
  congr 1
  linear_combination (I * P.e) ^ 3 * ((1 / I) * (P.m : ℂ)⁻¹) ^ 2 * prop_ins hm

include hm in
theorem line_01 : LineOne P E n s₀ s₁ s₂ ![s₀, s₁, line n, s₂] ![0, 1] := by
  intro k a μ r
  have hp : ∀ i, ((![s₀, s₁, line n, s₂] : Fin 4 → Step 1) i).port =
      ((![out 0, ext, line n, back 0] : Fin 4 → Step 1) i).port := by
    intro i; fin_cases i <;> first | assumption | rfl
  have hu := momU_one (s := ![out 0, ext, line n, back 0])
    (fun i => by fin_cases i <;> rfl) k
  have hc := coefU_of (x := ⟨3, 1, ![out 0, ext, line n, back 0]⟩) (b := ![false, true, true])
    fun i => by fin_cases i <;> rfl
  rw [seCtLine_one]
  unfold dualWord
  rw [coefI, momI, coefU_congr hp, momU_congr hp]
  simp only [dualProd, hu, hc]
  change stepD P E _ _ _ a s₂ * _ *
    stepD P E _ _ _ a (line n) * _ * stepD P E _ _ _ a s₁ * _ * stepD P E _ _ _ a s₀ = _
  rw [stepD_port h₀, stepD_port h₁, stepD_port h₂]
  simp only [stepD_line, Fin.cons_succ, hu, hc, oneK, slotOne, oneVert, index, seCtCoeff,
    sub_neg_eq_add, seCtSlot, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Bool.false_eq_true, ite_true, ite_false, Fin.val_zero, Fin.val_one, le_refl,
    Nat.one_ne_zero, Nat.le_zero, smul_mul_assoc, mul_smul_comm, smul_smul, mul_neg, neg_mul,
    smul_neg, mul_assoc]
  rw [← neg_smul]
  congr 1
  linear_combination (I * P.e) ^ 3 * ((1 / I) * (P.m : ℂ)⁻¹) ^ 2 * prop_ins hm

include hm in
theorem line_20 : LineOne P E n s₀ s₁ s₂ ![s₀, line n, line n, s₁, s₂] ![2, 0] := by
  intro k a μ r
  have hp : ∀ i, ((![s₀, line n, line n, s₁, s₂] : Fin 5 → Step 1) i).port =
      ((![out 0, line n, line n, ext, back 0] : Fin 5 → Step 1) i).port := by
    intro i; fin_cases i <;> first | assumption | rfl
  have hu := momU_one (s := ![out 0, line n, line n, ext, back 0])
    (fun i => by fin_cases i <;> rfl) k
  have hc := coefU_of (x := ⟨4, 1, ![out 0, line n, line n, ext, back 0]⟩)
    (b := ![false, false, false, true])
    fun i => by fin_cases i <;> rfl
  rw [seCtLine_one]
  unfold dualWord
  rw [coefI, momI, coefU_congr hp, momU_congr hp]
  simp only [dualProd, hu, hc]
  change stepD P E _ _ _ a s₂ * _ *
    stepD P E _ _ _ a s₁ * _ * stepD P E _ _ _ a (line n) * _ *
      stepD P E _ _ _ a (line n) * _ * stepD P E _ _ _ a s₀ = _
  rw [stepD_port h₀, stepD_port h₁, stepD_port h₂]
  simp only [stepD_line, Fin.cons_succ, hu, hc, oneK, slotOne, oneVert, index, seCtCoeff,
    sub_neg_eq_add, seCtSlot, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Bool.false_eq_true, ite_true, ite_false, Fin.val_zero, Fin.val_one, le_refl,
    Nat.one_ne_zero, Nat.le_zero, smul_mul_assoc, mul_smul_comm, smul_smul, mul_neg, neg_mul,
    neg_neg, mul_assoc]
  congr 1
  linear_combination (I * P.e) ^ 3 * ((1 / I) * (P.m : ℂ)⁻¹) ^ 2 *
    (((1 / I) * (P.m : ℂ)⁻¹) * (-I * P.m) - 1) * prop_ins hm

include hm in
theorem line_11 : LineOne P E n s₀ s₁ s₂ ![s₀, line n, s₁, line n, s₂] ![1, 1] := by
  intro k a μ r
  have hp : ∀ i, ((![s₀, line n, s₁, line n, s₂] : Fin 5 → Step 1) i).port =
      ((![out 0, line n, ext, line n, back 0] : Fin 5 → Step 1) i).port := by
    intro i; fin_cases i <;> first | assumption | rfl
  have hu := momU_one (s := ![out 0, line n, ext, line n, back 0])
    (fun i => by fin_cases i <;> rfl) k
  have hc := coefU_of (x := ⟨4, 1, ![out 0, line n, ext, line n, back 0]⟩)
    (b := ![false, false, true, true])
    fun i => by fin_cases i <;> rfl
  rw [seCtLine_one]
  unfold dualWord
  rw [coefI, momI, coefU_congr hp, momU_congr hp]
  simp only [dualProd, hu, hc]
  change stepD P E _ _ _ a s₂ * _ *
    stepD P E _ _ _ a (line n) * _ * stepD P E _ _ _ a s₁ * _ *
      stepD P E _ _ _ a (line n) * _ * stepD P E _ _ _ a s₀ = _
  rw [stepD_port h₀, stepD_port h₁, stepD_port h₂]
  simp only [stepD_line, Fin.cons_succ, hu, hc, oneK, slotOne, oneVert, index, seCtCoeff,
    sub_neg_eq_add, seCtSlot, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Bool.false_eq_true, ite_true, ite_false, Fin.val_zero, Fin.val_one, le_refl,
    Nat.one_ne_zero, Nat.le_zero, smul_mul_assoc, mul_smul_comm, smul_smul, mul_neg, neg_mul,
    neg_neg, mul_assoc]
  congr 1
  linear_combination (I * P.e) ^ 3 * ((1 / I) * (P.m : ℂ)⁻¹) ^ 2 *
    (((1 / I) * (P.m : ℂ)⁻¹) * (-I * P.m) - 1) * prop_ins hm

include hm in
theorem line_02 : LineOne P E n s₀ s₁ s₂ ![s₀, s₁, line n, line n, s₂] ![0, 2] := by
  intro k a μ r
  have hp : ∀ i, ((![s₀, s₁, line n, line n, s₂] : Fin 5 → Step 1) i).port =
      ((![out 0, ext, line n, line n, back 0] : Fin 5 → Step 1) i).port := by
    intro i; fin_cases i <;> first | assumption | rfl
  have hu := momU_one (s := ![out 0, ext, line n, line n, back 0])
    (fun i => by fin_cases i <;> rfl) k
  have hc := coefU_of (x := ⟨4, 1, ![out 0, ext, line n, line n, back 0]⟩)
    (b := ![false, true, true, true])
    fun i => by fin_cases i <;> rfl
  rw [seCtLine_one]
  unfold dualWord
  rw [coefI, momI, coefU_congr hp, momU_congr hp]
  simp only [dualProd, hu, hc]
  change stepD P E _ _ _ a s₂ * _ *
    stepD P E _ _ _ a (line n) * _ * stepD P E _ _ _ a (line n) * _ *
      stepD P E _ _ _ a s₁ * _ * stepD P E _ _ _ a s₀ = _
  rw [stepD_port h₀, stepD_port h₁, stepD_port h₂]
  simp only [stepD_line, Fin.cons_succ, hu, hc, oneK, slotOne, oneVert, index, seCtCoeff,
    sub_neg_eq_add, seCtSlot, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Bool.false_eq_true, ite_true, ite_false, Fin.val_zero, Fin.val_one, le_refl,
    Nat.one_ne_zero, Nat.le_zero, smul_mul_assoc, mul_smul_comm, smul_smul, mul_neg, neg_mul,
    neg_neg, mul_assoc]
  congr 1
  linear_combination (I * P.e) ^ 3 * ((1 / I) * (P.m : ℂ)⁻¹) ^ 2 *
    (((1 / I) * (P.m : ℂ)⁻¹) * (-I * P.m) - 1) * prop_ins hm

end One

/-- **The projection of a graph with one photon** over all its lines. -/
theorem linkProj_one {P : Params} (hm : P.m ≠ 0) {E : Ct} {n : ℕ} {s₀ s₁ s₂ : Step 1} {m : ℕ}
    {s : Fin (m + 1) → Step 1} {ν : Fin 2 → ℕ} (hu : ∀ i, under ⟨m, 1, s⟩ i 0 = true)
    (hL : LineOne P E n s₀ s₁ s₂ s ν) (Φ : ℝ → ℂ → ℂ) (k : Fin 1 → Fin 4 → ℂ)
    (hD : ∀ i, seCtDen1 (-k 0) i ≠ 0) :
    linkProj P.m (ker ⟨m, 1, s⟩ P E (fun _ => .scalar Φ) 0 fun c => (P.m : ℂ) • k c) =
      Mixed.norm 1 * Φ 0 ((P.m : ℂ) ^ 2 * dotV (-k 0) (-k 0)) * oneK P *
        (dotV (-k 0) (-k 0) * seCtOne ![stepWt P E s₀, stepWt P E s₁, stepWt P E s₂] ν
          (levK P E n) (levM P E n) (-k 0)) := by
  have hs : dotV (-k 0) (-k 0) = dotV (k 0) (k 0) := by simp [dotV]
  have h0 : dotV (-k 0) (-k 0) ≠ 0 := hD 0
  have h1 : dotV (sdUnitRestMomentum + k 0) (sdUnitRestMomentum + k 0) + 1 ≠ 0 := by
    have := hD 1
    simp only [seCtDen1, sub_neg_eq_add, Matrix.cons_val_one, Matrix.cons_val_zero] at this
    exact this
  rw [linkProj_ker_trace ⟨m, 1, s⟩ P hm E (fun _ => Φ) k (fun i => by rwa [momU_one hu k i])
    seCtOrd1 0 ![stepWt P E s₀, stepWt P E s₁, stepWt P E s₂]
    (fun i a => slotOne P E n ν (k 0) i a) (oneK P) fun a μ r => hL k a μ r]
  rw [seCtOne, mul_inv_cancel_left₀ h0, hs]
  congr 3
  exact Fin.prod_univ_one _

end QED.FourLoop.Rows

end
