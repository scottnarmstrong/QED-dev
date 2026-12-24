/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetECtNumAlg
public import QED.ChainProof.SetECtLineOne
import QED.ThreeLoopE.SetETraceCheckGamma
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp

/-!
# First-order jets of electron lines in the transfer

`Jet f d`: the matrix function `f` of the real transfer parameter has the value `d.fst` and the
derivative `d.snd` at `0`, entrywise. Jets are multiplicative (`Jet.mul`), so the jet of an ordered
matrix product is the ordered product of dual numbers (`Jet.lineProd`). The jets of the frozen
electron propagator and of the `fermionCt` insertion at `m (κ + t c e_a)` are the dual numbers
`seCtProp` and `seCtIns` of `QED/ThreeLoopE/SetECtNumDefs.lean`, up to powers of `m`
(`jet_electronPropagator`, `jet_fermionCtMatrix`).
-/

@[expose] public section

open Complex Matrix
open QED.Dirac QED.Algebra.DiracTrace QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace

namespace QED.ChainProof.SetECtNumLink

/-- `f` has the value `d.fst` and the derivative `d.snd` at `0`, entrywise. -/
def Jet (f : ℝ → Matrix (Fin 4) (Fin 4) ℂ) (d : SeCtDual) : Prop :=
  f 0 = d.fst ∧ ∀ i j, HasDerivAt (fun t => f t i j) (d.snd i j) 0

namespace Jet

variable {f g : ℝ → Matrix (Fin 4) (Fin 4) ℂ} {d e : SeCtDual}

theorem const (M : Matrix (Fin 4) (Fin 4) ℂ) : Jet (fun _ => M) (TrivSqZeroExt.inl M) :=
  ⟨rfl, fun _ _ => hasDerivAt_const _ _⟩

theorem mul (hf : Jet f d) (hg : Jet g e) : Jet (fun t => f t * g t) (d * e) := by
  refine ⟨congrArg₂ (· * ·) hf.1 hg.1, fun i j => ?_⟩
  have h : (d * e).snd i j = ∑ l, (d.snd i l * g 0 l j + f 0 i l * e.snd l j) := by
    rw [hf.1, hg.1]
    change (d.fst * e.snd + d.snd * e.fst) i j = _
    simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]
    rw [add_comm]
  rw [h]
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun l _ => (hf.2 i l).mul (hg.2 l j)

theorem smul (c : ℂ) (hf : Jet f d) : Jet (fun t => c • f t) (c • d) :=
  ⟨congrArg (c • ·) hf.1, fun i j => (hf.2 i j).const_mul c⟩

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → Matrix (Fin 4) (Fin 4) ℂ} {D : ι → SeCtDual}
    (h : ∀ r, Jet (F r) (D r)) : Jet (fun t => ∑ r ∈ s, F r t) (∑ r ∈ s, D r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    refine ⟨congrArg₂ (· + ·) (h a).1 ih.1, fun i j => ((h a).2 i j).add (ih.2 i j)⟩

end Jet

/-- `G_n E_{n-1} G_{n-1} ⋯ E_0 G_0` in the dual numbers. -/
def dualProd : (n : ℕ) → (Fin (n + 1) → SeCtDual) → (Fin n → SeCtDual) → SeCtDual
  | 0, G, _ => G 0
  | n + 1, G, E => dualProd n (fun i => G i.succ) (fun i => E i.succ) * E 0 * G 0

theorem Jet.lineProd : ∀ (n : ℕ) {G : ℝ → Fin (n + 1) → Matrix (Fin 4) (Fin 4) ℂ}
    {E : ℝ → Fin n → Matrix (Fin 4) (Fin 4) ℂ} {G' : Fin (n + 1) → SeCtDual}
    {E' : Fin n → SeCtDual}, (∀ i, Jet (fun t => G t i) (G' i)) →
    (∀ i, Jet (fun t => E t i) (E' i)) →
    Jet (fun t => SetECtLine.lineProd n (G t) (E t)) (dualProd n G' E')
  | 0, _, _, _, _, hG, _ => hG 0
  | n + 1, _, _, _, _, hG, hE =>
    ((Jet.lineProd n (fun i => hG i.succ) fun i => hE i.succ).mul (hE 0)).mul (hG 0)

/-! ### Momenta -/

/-- A real momentum as a complex one. -/
def cx (κ : Fin 4 → ℝ) : Fin 4 → ℂ := fun μ => κ μ

/-- The rest momentum at unit mass. -/
def restU : Fin 4 → ℝ := ![1, 0, 0, 0]

/-- The spatial unit vector `e_a`. -/
def axis (a : Fin 3) : Fin 4 → ℝ := Pi.single a.succ 1

theorem cx_restU : cx restU = sdUnitRestMomentum := by
  funext μ; fin_cases μ <;> simp [cx, restU, sdUnitRestMomentum]

theorem slash_eq (κ : Fin 4 → ℝ) : slash κ = slashV (cx κ) := by
  unfold slash slashV Minkowski.lower cx
  refine Finset.sum_congr rfl fun μ _ => ?_
  push_cast
  rfl

theorem dot_eq (κ κ' : Fin 4 → ℝ) : (Minkowski.dot κ κ' : ℂ) = dotV (cx κ) (cx κ') := by
  unfold Minkowski.dot dotV cx
  push_cast
  rfl

theorem slash_axis (κ : Fin 4 → ℝ) (m s : ℝ) (a : Fin 3) :
    slash (m • (κ + s • axis a)) = (m : ℂ) • (slashV (cx κ) + (s : ℂ) • gamma a.succ) := by
  rw [slash_eq]
  fin_cases a <;>
    simp [slashV, cx, axis, Minkowski.metric, Fin.sum_univ_four] <;> module

theorem dot_axis (κ : Fin 4 → ℝ) (m s : ℝ) (a : Fin 3) :
    (Minkowski.dot (m • (κ + s • axis a)) (m • (κ + s • axis a)) : ℂ) =
      (m : ℂ) ^ 2 * (dotV (cx κ) (cx κ) + 2 * κ a.succ * s + s ^ 2) := by
  rw [dot_eq]
  fin_cases a <;>
    simp [dotV, cx, axis, Minkowski.metric, Fin.sum_univ_four] <;> ring

private theorem num_mul_gamma_mul_num (v : Fin 4 → ℂ) (a : Fin 4) :
    sdUnitNumerator v * gamma a * sdUnitNumerator v =
      (dotV v v + 1) • gamma a + (2 * v a) • sdUnitNumerator v := by
  have h1 : slashV v * gamma a = -(gamma a * slashV v) - (2 * v a) • 1 := by
    rw [Check.gamma_mul_slashV]; module
  have h2 : slashV v * slashV v = (-dotV v v) • 1 := by
    have h := slashV_mul_slashV_add v v
    have h2 := congrArg (fun M => (1 / 2 : ℂ) • M) h
    simp only [← two_smul ℂ (slashV v * slashV v), smul_smul] at h2
    norm_num at h2
    rw [h2]; simp
  unfold sdUnitNumerator
  have h3 : (1 - slashV v) * gamma a = gamma a * (1 + slashV v) + (2 * v a) • 1 := by
    rw [Matrix.sub_mul, h1, Matrix.mul_add]
    simp only [Matrix.one_mul, Matrix.mul_one]
    abel
  have h4 : (1 + slashV v) * (1 - slashV v) = (dotV v v + 1) • 1 := by
    have : (1 + slashV v) * (1 - slashV v) = 1 - slashV v * slashV v := by noncomm_ring
    rw [this, h2]; module
  rw [h3, Matrix.add_mul, Matrix.mul_assoc, h4]
  simp

/-! ### The two factors of an electron line -/

/-- The propagator at `ε = 0` and momentum `m v`. -/
theorem electronPropagator_scaled {m : ℝ} (hm : m ≠ 0) (κ : Fin 4 → ℝ) (s : ℝ) (a : Fin 3) :
    QED.OneLoop.electronPropagator m 0 (m • (κ + s • axis a)) =
      (m : ℂ)⁻¹ • ((dotV (cx κ) (cx κ) + 1 + 2 * κ a.succ * s + (s : ℂ) ^ 2)⁻¹ •
        (sdUnitNumerator (cx κ) - (s : ℂ) • gamma a.succ)) := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  unfold QED.OneLoop.electronPropagator
  have hD : ((Minkowski.dot (m • (κ + s • axis a)) (m • (κ + s • axis a)) + m ^ 2 : ℝ) : ℂ) -
      ((0 : ℝ) : ℂ) * I =
      (m : ℂ) ^ 2 * (dotV (cx κ) (cx κ) + 1 + 2 * κ a.succ * s + (s : ℂ) ^ 2) := by
    push_cast
    rw [dot_axis]
    ring
  have hN : (m : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - slash (m • (κ + s • axis a)) =
      (m : ℂ) • (sdUnitNumerator (cx κ) - (s : ℂ) • gamma a.succ) := by
    rw [slash_axis, sdUnitNumerator]
    module
  rw [hD, hN, smul_smul, smul_smul]
  congr 1
  rw [mul_inv, sq, mul_inv]
  field_simp

/-- **The jet of the propagator** on a line with transfer coefficient `c`. -/
theorem jet_electronPropagator {m : ℝ} (hm : m ≠ 0) (κ : Fin 4 → ℝ) (c : ℝ) (a : Fin 3)
    (hD : dotV (cx κ) (cx κ) + 1 ≠ 0) :
    Jet (fun t => QED.OneLoop.electronPropagator m 0 (m • (κ + (t * c) • axis a)))
      ((m : ℂ)⁻¹ • seCtProp c (cx κ) a) := by
  simp only [electronPropagator_scaled hm]
  refine Jet.smul _ ⟨?_, fun i j => ?_⟩
  · simp [seCtProp, TrivSqZeroExt.fst]
  · set D := dotV (cx κ) (cx κ) + 1 with hDdef
    set N := sdUnitNumerator (cx κ) with hN
    have h1 : HasDerivAt (fun z : ℂ => D + 2 * κ a.succ * (z * c) + (z * c) ^ 2)
        (2 * (κ a.succ : ℂ) * c) (0 : ℂ) := by
      have h := (((hasDerivAt_id (0 : ℂ)).mul_const (c : ℂ)).const_mul
        (2 * (κ a.succ : ℂ))).const_add D |>.add
          (((hasDerivAt_id (0 : ℂ)).mul_const (c : ℂ)).pow 2)
      exact h.congr_deriv (by simp)
    have h2 : HasDerivAt (fun z : ℂ => N i j - (z * c) * gamma a.succ i j)
        (-(c * gamma a.succ i j)) (0 : ℂ) := by
      simpa using ((((hasDerivAt_id (0 : ℂ)).mul_const (c : ℂ)).mul_const
        (gamma a.succ i j)).const_sub (N i j))
    have h3 := (h1.fun_inv (by simpa using hD)).mul h2
    have h4 := h3.comp_ofReal (z := 0)
    have key := congrFun (congrFun (num_mul_gamma_mul_num (cx κ) a.succ) i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← hN, ← hDdef] at key
    have hs : (seCtProp c (cx κ) a).snd i j =
        -(c * (D⁻¹ * (D⁻¹ * (N * gamma a.succ * N) i j))) := by
      simp [seCtProp, TrivSqZeroExt.snd, ← hN, ← hDdef]
    rw [hs, key]
    convert h4 using 1
    · funext t
      simp [mul_comm]
    · simp only [cx, zero_mul, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, sub_zero]
      field_simp
      ring

/-- **The jet of the insertion `δ₂ k̸ + δ_m m`.** -/
theorem jet_fermionCtMatrix (δ₂ δm m : ℝ) (κ : Fin 4 → ℝ) (c : ℝ) (a : Fin 3) :
    Jet (fun t => QED.TwoLoop.Insertion.fermionCtMatrix δ₂ δm m (m • (κ + (t * c) • axis a)))
      ((m : ℂ) • seCtIns δ₂ δm c (cx κ) a) := by
  have h : ∀ t : ℝ, QED.TwoLoop.Insertion.fermionCtMatrix δ₂ δm m (m • (κ + (t * c) • axis a)) =
      (m : ℂ) • (((δ₂ : ℂ) • slashV (cx κ) + (δm : ℂ) • 1) +
        ((t : ℂ) * (δ₂ * c)) • gamma a.succ) := by
    intro t
    unfold QED.TwoLoop.Insertion.fermionCtMatrix
    rw [slash_axis]
    push_cast
    module
  simp only [h]
  refine Jet.smul _ ⟨?_, fun i j => ?_⟩
  · simp [seCtIns, TrivSqZeroExt.fst]
  · have h1 := (((hasDerivAt_id (0 : ℂ)).mul_const ((δ₂ : ℂ) * c)).mul_const
      (gamma a.succ i j)).const_add (((δ₂ : ℂ) • slashV (cx κ) + (δm : ℂ) • 1 :
        Matrix (Fin 4) (Fin 4) ℂ) i j)
    have h2 := h1.comp_ofReal (z := 0)
    simpa [seCtIns, TrivSqZeroExt.snd] using h2

end QED.ChainProof.SetECtNumLink

end
