/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.RowsPaths

/-!
# A counterterm on a line, on the contour

At prescription `0` a `fermionCt` on an electron line is the sum of two parts. The kinetic part with
equal mass part cancels one propagator, so it gives the graph without the counterterm. What remains
is an insertion of the mass (`kinetic_prop`). Here this is carried out for the integrands of the
graphs with a single closed loop.
-/

@[expose] public section
open QED.WickModel QED.ChainProof.SetALinkV
namespace QED.FourLoop.QuenchedLoop.Rows
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.Graded QED.OrderNine QED.Numerical.Level
open QED.PowerCounting QED.PowerCounting.Frame QED.PowerCounting.Polarization
open QED.PowerCounting.Polarization.Book
open QED.FourLoop.DressedLoop.PolarizationValue
open Matrix QED.Dirac QED.GradedProof QED.GradedProof.RPi4

/-! ### One line -/

/-- The unit mass counterterm: the relative mass shift is `1` for the electron and for both heavy
copies, and all other counterterms are `0`. -/
def unitMass : Ct := ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 1, fun _ => 0⟩

/-- The insertion of the unit mass counterterm is proportional to the mass of the flavour. -/
theorem kinetic_unitMass (P : Params) (f : Fields) (v : CVec) :
    kinetic P unitMass f v = (-I * ((P.e ^ 2 * (flavors P).mass f : ℝ) : ℂ)) • (1 : Mat) := by
  simp only [kinetic, unitMass, mul_zero, mul_one, ofReal_zero, zero_smul, zero_add, smul_smul]

/-- **A `fermionCt` in front of a propagator.** -/
theorem kinetic_prop {P : Params} {D : Ct} {f : Fields} {v : CVec}
    (hv : denC ((flavors P).mass f) 0 v ≠ 0) :
    kinetic P D f v * prop P 0 f v =
      -((P.e ^ 2 * D.d₂ f 0 : ℝ) : ℂ) • (1 : Mat) +
        ((D.dm f 0 - D.d₂ f 0 : ℝ) : ℂ) • (kinetic P unitMass f v * prop P 0 f v) := by
  set m := (flavors P).mass f
  have h1 : (I • companion m v) * prop P 0 f v = 1 := by
    change (I • companion m v) * ((1/I) • ((denC m 0 v)⁻¹ • numC m v)) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, companion_prod, smul_smul, smul_smul,
      smul_smul, one_div, mul_assoc I, ← mul_assoc I, mul_inv_cancel₀ I_ne_zero, one_mul,
      inv_mul_cancel₀ hv, one_smul]
  have h2 : kinetic P D f v = -((P.e ^ 2 * D.d₂ f 0 : ℝ) : ℂ) • (I • companion m v) +
      ((D.dm f 0 - D.d₂ f 0 : ℝ) : ℂ) • kinetic P unitMass f v := by
    rw [kinetic_unitMass, kinetic, companion]
    simp only [smul_add, smul_smul]
    rw [add_right_comm, ← add_smul, add_comm (_ • slashC v)]
    congr 2 <;> · push_cast; ring
  rw [h2, add_mul, Matrix.smul_mul, h1, Matrix.smul_mul]

/-! ### A closed chain of factors -/

/-- The factors as a list. -/
def chain : (n : ℕ) → (Fin n → Mat) → List Mat
  | 0, _ => []
  | n + 1, F => F 0 :: chain n fun i => F i.succ

theorem chain_eq (n : ℕ) (F : Fin n → Mat) : chain n F = List.ofFn F := by
  induction n with
  | zero => simp [chain]
  | succ n ih => rw [chain, ih, List.ofFn_succ]

theorem cycle_chain {n : ℕ} (hn : 0 < n) (M : Slot n 0 → Mat) :
    (∑ a : Indices n 0, ∏ i, M i (a i) (a (nextSlot i))) =
      (chain n fun i => M (.inl i)).prod.trace := by
  obtain ⟨w, rfl, hw⟩ : ∃ w : Word 1 0, ∃ _ : w.length = n,
      ∀ i : Fin w.length, (w.get i).offset 0 = i.val :=
    ⟨List.ofFn fun i : Fin n => ⟨none, ![(i.val : ℤ)]⟩, by simp, fun i => by simp⟩
  let K : Polarization.Step 1 0 → Mat := fun e =>
    if h : (e.offset 0).toNat < w.length then M (.inl ⟨_, h⟩) else 0
  have hK (i : Fin w.length) : M (.inl i) = K (w.get i) := by
    have h : ((w.get i).offset 0).toNat = i.val := by rw [hw]; rfl
    simp only [K, h, i.isLt, ↓reduceDIte]
  have h := slot_sum (s := 0) w hn M K (fun j => M (.inr j)) hK (fun _ => rfl)
  have hl : w.map K = chain w.length fun i => M (.inl i) := by
    rw [chain_eq]
    refine List.ext_get (by simp) fun i h₁ h₂ => ?_
    simpa using (hK ⟨i, by simpa using h₁⟩).symm
  rw [h, hl]
  simp

/-! ### The integrand -/

variable {t G : ℕ}

/-- The sum over the flavours and the photon indices of a graph without inner loops. -/
def gather (P : Params) (B : Env t G 0 0) (o : Fin 2 → Idx) (q : Row t → CVec)
    (T : Fields → Gauge G → ℂ) : ℂ :=
  ∑ f : Fields, ((flavors P).coeff f : ℂ) *
    ∑ y : PinnedAt G o, photonLines P unitMass 0 B q y.1 * T f y.1

/-- The trace of the loop. -/
def loopTrace (P : Params) (D : Ct) (B : Env t G 0 0) (w : Word t G)
    (p : Slot w.length 0 → CVec) (f : Fields) (y : Gauge G) : ℂ :=
  (chain w.length fun i => packetAt P D 0 B w p (fun _ => f) y (.inl i)).prod.trace

theorem integrand_gather (P : Params) (D : Ct) (B : Env t G 0 0) (w : Word t G)
    (hl : 0 < w.length) (o : Fin 2 → Idx) (p : Slot w.length 0 → CVec) (q : Row t → CVec) :
    DressedLoop.PolarizationValue.integrand P D 0 B w o p q =
      gather P B o q (loopTrace P D B w p) := by
  unfold DressedLoop.PolarizationValue.integrand gather
  rw [paint_zero]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [coefficient_zero]
  refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
  have hp : photonLines P unitMass 0 B q y.1 =
      ∏ j, bridge P 0 (q (B.wire j)) (y.1 (send j)) (y.1 (take j)) := by
    rw [photonLines, Finset.prod_of_isEmpty, one_mul]
  rw [loopTrace, ← cycle_chain hl (packetAt P D 0 B w p (fun _ => f) y.1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [DressedLoop.PolarizationValue.component, hp, Finset.prod_of_isEmpty, one_mul,
    ← Finset.mul_sum]
  refine congrArg _ ?_
  simp only [packetAt, Matrix.mul_apply]
  rw [Fintype.prod_sum]

theorem gather_two (P : Params) (B : Env t G 0 0) (o : Fin 2 → Idx) (q : Row t → CVec)
    (T T₁ T₂ : Fields → Gauge G → ℂ) (c₁ c₂ : ℂ) (h : ∀ f y, T f y = c₁ * T₁ f y + c₂ * T₂ f y) :
    gather P B o q T = c₁ * gather P B o q T₁ + c₂ * gather P B o q T₂ := by
  simp only [gather, h, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun y _ => by ring

theorem gather_four (P : Params) (B : Env t G 0 0) (o : Fin 2 → Idx) (q : Row t → CVec)
    (T T₁ T₂ T₃ T₄ : Fields → Gauge G → ℂ) (c₁ c₂ c₃ c₄ : ℂ)
    (h : ∀ f y, T f y = c₁ * T₁ f y + c₂ * T₂ f y + c₃ * T₃ f y + c₄ * T₄ f y) :
    gather P B o q T = c₁ * gather P B o q T₁ + c₂ * gather P B o q T₂ + c₃ * gather P B o q T₃ +
      c₄ * gather P B o q T₄ := by
  simp only [gather, h, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun y _ => by ring

/-! ### Insertions in a list of factors -/

variable {a b : ℂ} {M M' X X' Y Y' : Mat}

/-- One insertion. -/
theorem insert_one (l r : List Mat) (h : X = -a • (1 : Mat) + b • Y) :
    (l ++ M :: X :: r).prod.trace =
      -a * (l ++ M :: r).prod.trace + b * (l ++ M :: Y :: r).prod.trace := by
  simp only [List.prod_append, List.prod_cons, h, add_mul, mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]

/-- Two insertions on the same line. -/
theorem insert_same (l r : List Mat) (h : X = -a • (1 : Mat) + b • Y)
    (h' : X' = -a • (1 : Mat) + b • Y') :
    (l ++ M :: X :: X' :: r).prod.trace =
      a ^ 2 * (l ++ M :: r).prod.trace + -(a * b) * (l ++ M :: Y :: r).prod.trace +
        -(a * b) * (l ++ M :: Y' :: r).prod.trace +
          b ^ 2 * (l ++ M :: Y :: Y' :: r).prod.trace := by
  have h₁ := insert_one (M := M) l (X' :: r) h
  have h₂ := insert_one (M := M) l r h'
  have h₃ := insert_one (M := Y) (l ++ [M]) r h'
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h₃
  rw [h₁, h₂, h₃]
  ring

/-- Two insertions on different lines. -/
theorem insert_apart (l r : List Mat) (h : X = -a • (1 : Mat) + b • Y)
    (h' : X' = -a • (1 : Mat) + b • Y') :
    (l ++ M :: X :: M' :: X' :: r).prod.trace =
      a ^ 2 * (l ++ M :: M' :: r).prod.trace + -(a * b) * (l ++ M :: M' :: Y' :: r).prod.trace +
        -(a * b) * (l ++ M :: Y :: M' :: r).prod.trace +
          b ^ 2 * (l ++ M :: Y :: M' :: Y' :: r).prod.trace := by
  have h₁ := insert_one (M := M) l (M' :: X' :: r) h
  have h₂ := insert_one (M := M') (l ++ [M]) r h'
  have h₃ := insert_one (M := M') (l ++ [M, Y]) r h'
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h₂ h₃
  rw [h₁, h₂, h₃]
  ring

end
end QED.FourLoop.QuenchedLoop.Rows
end
