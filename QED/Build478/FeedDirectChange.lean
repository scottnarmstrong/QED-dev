/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Rows.ChangeTest
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Data.List.GetD

/-! # Changing functions with explicit order-zero columns -/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478

open Finset Polynomial Matrix
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows

/-- The value of a polynomial change matrix on the original functions. -/
noncomputable def changedValue {N n : ℕ} (l : MatrixRows) (G : ℝ → Fin n → ℝ) (x : ℝ) :
    Fin N → ℝ :=
  (Matrix.of fun i j => aeval x (storedMatrix N n l i j)) *ᵥ G x

/-- The checked change identities give a solution of the explicit differential system. -/
theorem changed_solution {N n : ℕ} {T : ChangeData} {S F : List Col}
    {l c : MatrixRows} {gl gc : ℕ → List (ℕ × MatrixEntry)} {lookup : ℕ → Col}
    {G : ℝ → Fin n → ℝ}
    (hlookup : (List.range N).map lookup = S)
    (hl : (List.range N).map gl = l) (hc : (List.range n).map gc = c)
    (hcs : T.columns.map (fun q => q.2) = c)
    (h : T.globalTest S F l c gl gc N n = true)
    (hb : ∀ b ∈ T.blocks, b.test lookup F T.columns N n = true)
    (hG : Solution (fun i : Fin n => evp (eqLead F i)) (fun i j => evp (eqCoef F i j)) G) :
    Solution (fun i : Fin N => evp (eqLead S i)) (fun i j => evp (eqCoef S i j))
      (changedValue l G) := by
  classical
  obtain ⟨bad, hbad⟩ := exists_finite_zeros _
    (ChangeData.exists_ne_zero_of_mem_exceptionalPolynomials h hb)
  have hFlen : F.length = n := by
    simp only [ChangeData.globalTest, Bool.and_eq_true] at h
    exact Nat.eq_of_beq_eq_true h.1.1.2
  have hF (i : Fin n) (x : ℝ) (hx : x ∉ bad) : evp (eqLead F i) x ≠ 0 := by
    refine hbad _ (List.mem_append_left _ (List.mem_map.2 ⟨F.getD i default, ?_, rfl⟩)) x hx
    rw [List.getD_eq_getElem _ _ (hFlen ▸ i.isLt)]
    exact List.getElem_mem _
  choose w P hP a ha using fun i => ChangeData.sound hlookup hl hc hcs h hb i
  have hP' (i : Fin N) (x : ℝ) (hx : x ∉ bad) : evp (P i) x ≠ 0 := hbad _ (hP i) x hx
  have hS (i : Fin N) (x : ℝ) (hx : x ∉ bad) : evp (eqLead S i) x ≠ 0 := by
    intro hz
    exact hP' i x hx (by rw [(ha i x).lead, hz, mul_zero])
  refine solution_mulVec hG
    (⟨fun _ => continuous_evp _, fun _ _ => continuous_evp _, fun i x _ hx => hF i x hx⟩)
    (⟨fun _ => continuous_evp _, fun _ _ => continuous_evp _, fun i x _ hx => hS i x hx⟩)
    (S := fun x => Matrix.of fun i j => aeval x (storedMatrix N n l i j))
    (fun i j x _ => (analyticAt_id (𝕜 := ℝ)).aeval_polynomial _) ?_
  intro x _ hx i j
  have hP0 := hP' i x hx
  have hS0 := hS i x hx
  have hw0 : evp (w i) x ≠ 0 := by
    intro hw
    exact hP0 (by rw [(ha i x).lead, hw, zero_mul])
  change deriv (fun t => aeval t (storedMatrix N n l i j)) x + _ = _
  rw [(Polynomial.hasDerivAt_aeval _ x).deriv, Matrix.mul_apply, Matrix.mul_apply]
  have hleft (k : Fin n) :
      aeval x (storedMatrix N n l i k) * (evp (eqCoef F k j) x / evp (eqLead F k) x) =
        a i k x * evp (eqCoef F k j) x / evp (P i) x := by
    have hk := hF k x hx
    have he := (ha i x).fst k
    field_simp
    linear_combination -evp (eqCoef F k j) x * he
  change aeval x (derivative (storedMatrix N n l i j)) +
      (∑ k : Fin n, aeval x (storedMatrix N n l i k) *
        (evp (eqCoef F k j) x / evp (eqLead F k) x)) =
    ∑ k : Fin N, evp (eqCoef S i k) x / evp (eqLead S i) x *
      aeval x (storedMatrix N n l k j)
  simp_rw [hleft, div_mul_eq_mul_div, ← sum_div]
  have he := (ha i x).snd j
  calc
    _ = ((∑ k : Fin n, a i k x * evp (eqCoef F k j) x) +
        evp (P i) x * aeval x (derivative (storedMatrix N n l i j))) / evp (P i) x := by
      rw [add_div, mul_comm (evp (P i) x), mul_div_cancel_right₀ _ hP0, add_comm]
    _ = _ := by rw [he, (ha i x).lead, mul_div_mul_left _ _ hw0]

end QED.FourLoop.GroupV.LegsGraded.Feed478
