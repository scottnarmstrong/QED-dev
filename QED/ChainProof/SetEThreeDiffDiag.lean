/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEThreeLimDiag
public import QED.ChainProof.SetEThreeDiff
public import QED.ChainProof.SetECtSmoothFermion

/-!
# The limits of the three-loop diagrams are differentiable at the rest pair

* `isLoopPoly_limPoly`: the shifted numerator of `seDiag f j` is a polynomial of degree at most `6`
  in the external momenta.
* `differentiableAt_pvL_seDiag`: the parametric value of `seDiag f j` is differentiable at `y₀`.
* `smoothVertex_seDiag`: near the rest pair, on and off the mass shell, `seDiag f j` has `ε → 0⁺`
  limits, differentiable at the rest pair.

The lower bound for `V` at one pair and the allocation of the exponents are hypotheses, for all
fifty diagrams in the same form as in `tendsto_seDiag`.
-/

@[expose] public section

open Complex Matrix MeasureTheory MvPolynomial Filter Topology
open QED.WickModel QED.TwoLoop.Enumeration
open QED.ChainProof.SetALinkV QED.ChainProof.SetDWard QED.ChainProof.SetECtSmooth
open QED.GradedProof.X1D QED.ChainProof.SetEEnum
open QED.Integration.LoopParam QED.Integration.LoopWick QED.ThreeLoopE.SetETrace
open QED.ThreeLoopD.SetDTrace QED.ChainProof.SetECtLine
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.TwoLoop.Bridge (IsLoopPoly IsLoopPolyMat)
open QED.TwoLoop.PauliZero (restMomentum)

namespace QED.ChainProof.SetEThree

/-- The shift is linear in the external momenta. -/
theorem isLoopPoly_loopParamShift {L n K : ℕ} (a : Fin (n + 1) → Fin L → ℝ)
    {mom : (Fin K → Fin 4 → ℝ) → Fin (n + 1) → Fin 4 → ℝ}
    (hmom : ∀ i μ, IsLoopPoly K 1 fun y => (mom y i μ : ℂ)) (x : Fin n → ℝ) (s : Fin L)
    (μ : Fin 4) : IsLoopPoly K 1 fun y => (loopParamShift a (mom y) x s μ : ℂ) := by
  have e : ∀ y, (loopParamShift a (mom y) x s μ : ℂ) = ∑ t,
      (((symanzikMatrix a (simplexPoint x))⁻¹ s t : ℝ) : ℂ) *
        ∑ i, ((simplexPoint x i * a i t : ℝ) : ℂ) * (mom y i μ : ℂ) := fun y => by
    have h : loopParamShift a (mom y) x s μ = ∑ t, (symanzikMatrix a (simplexPoint x))⁻¹ s t *
        ∑ i, simplexPoint x i * a i t * mom y i μ := by
      refine Fin.cases ?_ (fun c => ?_) μ <;> rfl
    rw [h]
    push_cast
    rfl
  simp only [e]
  exact IsLoopPoly.sum _ fun t _ => .const_mul _ (.sum _ fun i _ => .const_mul _ (hmom i μ))

theorem isLoopPoly_limP (j : Fin 5) (i : Fin 12) (μ : Fin 4) :
    IsLoopPoly 2 1 fun y => (limP j (y 0) (y 1) i μ : ℂ) := by
  unfold limP
  split_ifs
  · exact .coord 1 μ le_rfl
  · exact .coord 0 μ le_rfl
  · simpa using IsLoopPoly.const 0

/-- **The shifted numerator of `seDiag f j` is a polynomial in the external momenta.** -/
theorem isLoopPoly_limPoly (f : Fin 10) (j : Fin 5) (m : ℝ) (μ s t : Fin 4) (x : Fin 11 → ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) : IsLoopPoly 2 6 fun y : Fin 2 → Fin 4 → ℝ =>
      eval (fun k => wickArg ℓ k - (loopParamShift (limA f j) (limP j (y 0) (y 1)) x k.1 k.2 : ℂ))
        (limPoly f j m (y 0) (y 1) μ s t) := by
  let z (y : Fin 2 → Fin 4 → ℝ) (k : Fin 3 × Fin 4) : ℂ :=
    wickArg ℓ k - (loopParamShift (limA f j) (limP j (y 0) (y 1)) x k.1 k.2 : ℂ)
  have hz : ∀ k, IsLoopPoly 2 1 fun y => z y k := fun k =>
    (IsLoopPoly.const _).sub (isLoopPoly_loopParamShift _ (isLoopPoly_limP j) x k.1 k.2)
  let G := fun r : Fin 3 → Fin 4 => seCtVertex (seTracePhotonOrder f) j r μ
  let E (i : Fin 6) (y : Fin 2 → Fin 4 → ℝ) := (limEl f j m (y 0) (y 1) i).map (eval (z y))
  have hE : ∀ i, IsLoopPolyMat 2 1 (E i) := fun i a b => by
    have e : ∀ y, E i y a b = eval (sdComplexLine (limA f j) (limP j (y 0) (y 1)) (z y)
        (i.castLE (by decide))) (sdElectronPoly m a b) := fun y => by
      refine (sd_productPoly_eval (n := 12) _ _ _ 1 _).trans ?_
      rw [one_mul, Finset.prod_eq_single (i.castLE (by decide)) (fun l _ hl => by simp [hl])
        (by simp), ite_eq_left rfl]
    simp only [e, sdElectronPoly, map_sub, eval_C, map_sum, map_mul, eval_X, sdComplexLine]
    refine (IsLoopPoly.const _).sub (.sum _ fun μ _ => .sum _ fun ν _ => ?_)
    simp only [mul_comm _ (Dirac.gamma _ _ _)]
    exact .const_mul _ (.const_mul _ ((IsLoopPoly.sum _ fun s _ => .const_mul _ (hz _)).add
      (isLoopPoly_limP j _ _)))
  have hG : ∀ (M : Matrix (Fin 4) (Fin 4) ℂ) y, (M.map C).map (eval (z y)) = M := fun M y => by
    ext; simp
  have e : ∀ y, eval (z y) (limPoly f j m (y 0) (y 1) μ s t) =
      ∑ r : Fin 3 → Fin 4, (∏ c, sdTraceMetricSign (r c)) *
        line13 (G r) (fun i => E i y) s t := fun y => by
    simp only [limPoly, map_sum, map_mul]
    refine Finset.sum_congr rfl fun r _ => congrArg₂ _ (eval_C _) ?_
    change Matrix.map (line13 _ _) (eval (z y)) s t = _
    simp only [line13, Matrix.map_mul, hG, E, G]
  change IsLoopPoly 2 6 fun y => eval (z y) _
  simp only [e]
  refine .sum _ fun r _ => .const_mul _ ?_
  have c := fun i => IsLoopPolyMat.const (L := 2) (G r i)
  exact ((((((((((((c 6).mul (hE 5)).mul (c 5)).mul (hE 4)).mul (c 4)).mul (hE 3)).mul (c 3)).mul
    (hE 2)).mul (c 2)).mul (hE 1)).mul (c 1)).mul (hE 0)).mul (c 0) s t

theorem limA_span (f : Fin 10) (j : Fin 5) (y : Fin 3 → ℝ) (hy : ∀ i, ∑ s, limA f j i s * y s = 0) :
    y = 0 := by
  funext r
  have h := hy ⟨6 + r, by omega⟩
  fin_cases r <;> simpa [limA, limRow, limCls, Fin.sum_univ_three] using h

section Diag

variable (f : Fin 10) (j : Fin 5) {k : ℕ} (b : Fin k → Fin 3 → ℤ) (cls : Fin 12 → Fin k)
  (hr : ∀ i, limRow f j (limCls i) = b (cls i) ∨ limRow f j (limCls i) = -b (cls i))
  (hCrit : BasisCrit b (fun x => mergeE cls (fun i => 2 - limDeg i) x * 3) 13)
  {c : ℝ} (hc : 0 < c)
include hr hCrit hc

/-- **The parametric value of `seDiag f j` is differentiable** at `y₀ = (p', p)`, jointly in the
external momenta, from `hV` at `y₀` only. -/
theorem differentiableAt_pvL_seDiag {m mγ Λ : ℝ} {y₀ : Fin 2 → Fin 4 → ℝ}
    (hV : ∀ x ∈ simplexSet 11, symanzikU (limA f j) (simplexPoint x) ≠ 0 →
      c ≤ symanzikV (limA f j) (limP j (y₀ 0) (y₀ 1)) (limM m mγ Λ) (simplexPoint x))
    (μ s t : Fin 4) : DifferentiableAt ℝ (fun y : Fin 2 → Fin 4 → ℝ =>
      pvL (limA f j) (limP j (y 0) (y 1)) (limM m mγ Λ) (limPoly f j m (y 0) (y 1) μ s t)) y₀ :=
  differentiableAt_pvL _ _ (isLoopPoly_limP j) (isLoopPoly_limPoly f j m μ s t) (limA_span f j) hc
    hV fun y => integrable_majorant_of_grows (fun i => limRow f j (limCls i)) b cls hr
      (grows_limPoly f j m (y 0) (y 1) μ s t) (by decide) hCrit (limA_span f j) hc

/-- **`seDiag f j` has limits near the rest pair, differentiable there.** -/
theorem smoothVertex_seDiag (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (n : ℕ)
    (hV : ∀ x ∈ simplexSet 11, symanzikU (limA f j) (simplexPoint x) ≠ 0 →
      c ≤ symanzikV (limA f j)
        (limP j (restMomentum (Φ.mass Φ.openLine)) (restMomentum (Φ.mass Φ.openLine)))
        (limM (Φ.mass Φ.openLine) P.mγ P.Λ) (simplexPoint x)) :
    SmoothVertex (Φ.mass Φ.openLine) fun ε =>
      SetCPauli.clsVal { P with ε := ε } Φ D (seDiag f j) fun _ => n := by
  intro μ s t
  have hd := differentiableAt_pvL_seDiag f j b cls hr hCrit hc
    (y₀ := pairY (restMomentum (Φ.mass Φ.openLine)) (restMomentum (Φ.mass Φ.openLine))) hV μ s t
  refine ⟨fun y => limK (SetCLink.ctParamsLevel P Φ D n) * pvL (limA f j) (limP j (y 0) (y 1))
    (limM (Φ.mass Φ.openLine) P.mγ P.Λ) (limPoly f j (Φ.mass Φ.openLine) (y 0) (y 1) μ s t),
    ?_, hd.const_mul _⟩
  filter_upwards [eventually_le_symanzikV _ _ (isLoopPoly_limP j) hc hV] with y hy
  exact tendsto_seDiag P Φ D n f j b cls hr hCrit (half_pos hc) hy μ s t

end Diag

end QED.ChainProof.SetEThree

end
