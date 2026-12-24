/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetterMass
public import QED.ChainProof.SetEVtxMerge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The mirror of the crossed massive two-loop block

The massive block with the momenta `(1, 0), (1, 1), (0, 1)` goes to itself when the two photons are
exchanged and the three lines are taken in the opposite order. In the atoms of `massTwoTab` this is
`x₀ ↔ x₂`, `a ↔ b`, `R₀₀ ↔ R₁₁`, `S₁ ↔ S₀`.

* `mirP N`: the numerator `N` with the atoms exchanged.
* `massVal_mir`: `massVal` of `N` at `(b, a)` is `massVal` of `mirP N` at `(a, b)`.
-/

@[expose] public section

open MeasureTheory Set
open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.Engine

namespace QED.ChainProof.SetECrossMaj

/-- The momenta of the three lines. -/
def crossMom : List (ℤ × ℤ) := [(1, 0), (1, 1), (0, 1)]

/-- The mirror of a monomial. -/
def mirM (m : Mono) : Mono :=
  [m.getD 2 0, m.getD 1 0, m.getD 0 0, m.getD 4 0, m.getD 3 0, m.getD 6 0, m.getD 5 0, m.getD 8 0,
    m.getD 7 0, m.getD 9 0, m.getD 10 0]

/-- The mirror of a numerator. -/
def mirP (N : CPoly) : CPoly := N.map fun t => (mirM t.1, t.2)

/-- The exchange of the atoms. -/
def mirV (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => v 2
  | 1 => v 1
  | 2 => v 0
  | 3 => v 4
  | 4 => v 3
  | 5 => v 6
  | 6 => v 5
  | 7 => v 8
  | 8 => v 7
  | i => v i

private theorem eval_getD (n : ℕ) (m : Mono) (v : ℕ → ℝ) (h : m.length ≤ n) :
    m.eval v = ∏ i ∈ Finset.range n, v i ^ m.getD i 0 := by
  induction n generalizing m v with
  | zero => simp [List.length_eq_zero_iff.1 (Nat.le_zero.1 h), Mono.eval_nil]
  | succ n ih =>
    cases m with
    | nil => simp [Mono.eval_nil]
    | cons e m =>
      rw [Mono.eval_cons, ih m _ (by simpa using h), Finset.prod_range_succ']
      simp [mul_comm]

private theorem eval_mirM {m : Mono} (h : m.length ≤ 11) (v : ℕ → ℝ) :
    (mirM m).eval v = m.eval (mirV v) := by
  rw [eval_getD 11 m _ h]
  simp only [mirM, Mono.eval_cons, Mono.eval_nil, Finset.prod_range_succ, Finset.prod_range_zero,
    mirV]
  ring

theorem eval_mirP {N : CPoly} (h : (N.all fun t => Nat.ble t.1.length 11) = true) (v : ℕ → ℝ) :
    (mirP N).eval v = N.eval (mirV v) := by
  induction N with
  | nil => rfl
  | cons t N ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    have e : mirP (t :: N) = (mirM t.1, t.2) :: mirP N := rfl
    rw [e, CPoly.eval_cons, CPoly.eval_cons, ih h.2, eval_mirM (Nat.le_of_ble_eq_true h.1)]

section Atoms

variable (a b s : ℝ) (x : Fin 3 → ℝ)

private theorem u_eq : vtxU crossMom = (![1, 1, 0] : Fin 3 → ℝ) := by
  funext l; fin_cases l <;> simp [vtxU, crossMom]

private theorem v_eq : vtxV crossMom = (![0, 1, 1] : Fin 3 → ℝ) := by
  funext l; fin_cases l <;> simp [vtxV, crossMom]

private theorem mir_U : loopU (![1, 1, 0] : Fin 3 → ℝ) ![0, 1, 1] b a (x ∘ Fin.revPerm) =
    loopU ![1, 1, 0] ![0, 1, 1] a b x := by
  simp [loopU, loop00, loop01, loop11, Fin.sum_univ_three, Fin.rev]
  ring

private theorem mir_R0 : loopR (![1, 1, 0] : Fin 3 → ℝ) ![0, 1, 1] b a (x ∘ Fin.revPerm) 0 =
    loopR ![1, 1, 0] ![0, 1, 1] a b x 2 := by
  simp only [loopR, mir_U]
  simp [loop00, loop11, Fin.sum_univ_three, Fin.rev]
  ring

private theorem mir_R2 : loopR (![1, 1, 0] : Fin 3 → ℝ) ![0, 1, 1] b a (x ∘ Fin.revPerm) 2 =
    loopR ![1, 1, 0] ![0, 1, 1] a b x 0 := by
  simp only [loopR, mir_U]
  simp [loop00, loop11, Fin.sum_univ_three, Fin.rev]
  ring

private theorem mir_R1 : loopR (![1, 1, 0] : Fin 3 → ℝ) ![0, 1, 1] b a (x ∘ Fin.revPerm) 1 =
    loopR ![1, 1, 0] ![0, 1, 1] a b x 1 := by
  simp only [loopR, mir_U]
  simp [loop01, Fin.sum_univ_three, Fin.rev]

private theorem mir_S0 : loopS (![1, 1, 0] : Fin 3 → ℝ) ![0, 1, 1] b a (x ∘ Fin.revPerm) 0 =
    loopS ![1, 1, 0] ![0, 1, 1] a b x 1 := by
  simp only [loopS, mir_R0, mir_R1, zero_add, Nat.reduceAdd]
  simp [Fin.sum_univ_three, Fin.rev]
  ring

private theorem mir_S1 : loopS (![1, 1, 0] : Fin 3 → ℝ) ![0, 1, 1] b a (x ∘ Fin.revPerm) 1 =
    loopS ![1, 1, 0] ![0, 1, 1] a b x 0 := by
  simp only [loopS, mir_R1, mir_R2, zero_add, Nat.reduceAdd]
  simp [Fin.sum_univ_three, Fin.rev]
  ring

private theorem mir_F : loopF (![1, 1, 0] : Fin 3 → ℝ) ![0, 1, 1] b a (x ∘ Fin.revPerm) =
    loopF ![1, 1, 0] ![0, 1, 1] a b x := by
  simp only [loopF, mir_S0, mir_S1]
  simp [Fin.sum_univ_three, Fin.rev]
  ring

private theorem mir_W : massTwoW crossMom b a s (x ∘ Fin.revPerm : Fin 3 → ℝ) =
    massTwoW crossMom a b s x := by
  simp only [massTwoW, u_eq, v_eq]
  exact congrArg₂ (fun U F => U ^ (-s) * Real.exp (-F)) (mir_U a b x) (mir_F a b x)

private theorem mir_atom (i : ℕ) : mtAtom crossMom b a s i (x ∘ Fin.revPerm : Fin 3 → ℝ) =
    mirV (fun j => mtAtom crossMom a b s j x) i := by
  have h (k : ℕ) (y : Fin 3 → ℝ) (a b : ℝ) := mtAtom_add (q := crossMom) (a := a) (b := b)
    (s := s) k y
  simp only [u_eq, v_eq] at h
  match i with
  | 0 | 1 | 2 => rfl
  | 3 | 4 | 10 => rfl
  | 5 => exact (h 2 _ b a).trans ((mir_R0 a b x).trans (h 3 _ a b).symm)
  | 6 => exact (h 3 _ b a).trans ((mir_R2 a b x).trans (h 2 _ a b).symm)
  | 7 => exact (h 4 _ b a).trans ((mir_S1 a b x).trans (h 5 _ a b).symm)
  | 8 => exact (h 5 _ b a).trans ((mir_S0 a b x).trans (h 4 _ a b).symm)
  | 9 => exact (h 6 _ b a).trans ((mir_R1 a b x).trans (h 6 _ a b).symm)
  | i + 11 =>
    have e : i + 11 = crossMom.length + (i + 8) := by
      change i + 11 = 3 + (i + 8); omega
    change mtAtom crossMom b a s (i + 11) _ = mtAtom crossMom a b s (i + 11) x
    rw [e, h, h]
    rfl

end Atoms

/-- **The mirror**: exchange of the photons is the exchange of the atoms in the numerator. -/
theorem massVal_mir {N : CPoly} (h : (N.all fun t => Nat.ble t.1.length 11) = true)
    (d a b : ℝ) : massVal crossMom N d b a = massVal crossMom (mirP N) d a b := by
  unfold massVal
  refine (integral_orth_perm (n := 3) Fin.revPerm fun x =>
    N.eval (fun i => mtAtom crossMom b a (d / 2) i x) * massTwoW crossMom b a (d / 2) x).symm.trans
    (integral_congr_ae (.of_forall fun x => ?_))
  exact congrArg₂ (· * ·) ((congrArg N.eval (funext (mir_atom a b (d / 2) x))).trans
    (eval_mirP h _).symm) (mir_W a b (d / 2) x)

end QED.ChainProof.SetECrossMaj
