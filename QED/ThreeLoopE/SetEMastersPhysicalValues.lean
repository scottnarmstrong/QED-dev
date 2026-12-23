/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopVal8MellinActive
import QED.ThreeLoopD.SetDCertFullFace8Coordinates

/-!
# Line values of the masters shared with set (d)

`IsLPLineValue P w h ν d v` states that `v` is the value at `λ = 0` of a continuation, meromorphic
on `re λ > -1` and continuous at `0`, of the Lee–Pomeransky integrals of `P` with powers `ν + w λ`
in dimension `d + 2 h λ`. Such a value is unique (`IsLPLineValue.unique`).

For the set (d) family the certificate value `val8` at a label with nonnegative powers is a Gamma
factor times the line value on the face of the lines present (`val8_eq_of_isLPLineValue`). So a
value of another family whose face polynomial is the same agrees with `val8`, and with the set (d)
master identified with it. This is the pattern for `I₁₂`, `I₁₄`, `I₁₆`, `I₁₈` in the certificates
of set (e).
-/

@[expose] public section

open Complex Filter Topology MeasureTheory Set QED.DimReg QED.DimReg.Sector
open QED.DimReg.ThreeLoop QED.DimReg.LineCont QED.ThreeLoopD.SetDCertFull
open QED.DimReg.TwoLoopSESector (atRe Irr halfPlane eventuallyEq_nhdsNE_of_atRe zero_mem_halfPlane)

namespace QED.ThreeLoopE

/-- `v` is the value at `λ = 0` of a continuation, meromorphic on `re λ > -1` and continuous at
`0`, of the Lee–Pomeransky integrals of `P` with powers `ν + w λ` in dimension `d + 2 h λ`. -/
def IsLPLineValue {N : ℕ} (P : (Fin N → ℝ) → ℝ) (w : Fin N → ℕ) (h : ℕ) (ν : Fin N → ℤ)
    (d v : ℂ) : Prop :=
  ∃ J : ℂ → ℂ, MeromorphicOn J halfPlane ∧ ContinuousAt J 0 ∧ J 0 = v ∧
    ∀ᶠ l in atRe, J l = lpIntegral P (lineNu w ν l) (lineD h d l)

/-- A line value is unique. -/
theorem IsLPLineValue.unique {N : ℕ} {P : (Fin N → ℝ) → ℝ} {w : Fin N → ℕ} {h : ℕ}
    {ν : Fin N → ℤ} {d v v' : ℂ} (hv : IsLPLineValue P w h ν d v)
    (hv' : IsLPLineValue P w h ν d v') : v = v' := by
  obtain ⟨J, hM, hC, rfl, hF⟩ := hv
  obtain ⟨J', hM', hC', rfl, hF'⟩ := hv'
  have he : ∀ᶠ l in atRe, J l = J' l := by
    filter_upwards [hF, hF'] with l h h' using h.trans h'.symm
  exact tendsto_nhds_unique
    ((hC.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventuallyEq_nhdsNE_of_atRe hM hM' he zero_mem_halfPlane))
    (hC'.tendsto.mono_left nhdsWithin_le_nhds)

/-- **Set (d) values from line values.** At a label `n` with nonnegative powers and `ν₉ = 0`,
present on the lines `g`, `val8` is the Gamma factor times the line value of the face
polynomial. -/
theorem val8_eq_of_isLPLineValue {M : ℕ} (n : Fin 9 → ℤ) (h0 : ∀ i, 0 ≤ n i) (h8 : n 8 = 0)
    {d : ℂ} (hd : Irr d) (g : Fin M ↪ Fin 9) (hg : ∀ i, g i ≠ 8)
    (ha : ∀ j, j ∈ Set.range g ↔ 0 < n j)
    (hp : ∀ x ∈ posOrthant M, 0 < lpPoly.eval (mellinZeroExtend g x))
    (hlin : ∀ j ∉ Set.range g, ∃ t ∈ lpPoly, 0 < t.2 ∧ t.1.getD j 0 = 1 ∧
      ∀ i ∉ Set.range g, i ≠ j → t.1.getD i 0 = 0)
    (w : Fin M → ℕ) (h : ℕ) (hh : 0 < h)
    (hbase : ∀ (c : Fin M → ℝ) (s : ℝ), ∀ᶠ l in atRe, IntegrableOn
      (fun x => (∏ i, x i ^ (c i + (w i : ℝ) * l.re - 1)) *
        lpPoly.eval (mellinZeroExtend g x) ^ (-(s + h * l.re))) (posOrthant M))
    {v : ℂ}
    (hv : IsLPLineValue (fun x => lpPoly.eval (mellinZeroExtend g x)) w h (n ∘ g) d v) :
    val8 n d = mellinActiveFactor8 n d * v := by
  let w9 : Fin 9 → ℕ := Function.extend g w fun _ => 0
  have hw (i : Fin M) : w9 (g i) = w i := g.injective.extend_apply _ _ _
  have hw' (j : Fin 9) (hj : j ∉ Set.range g) : w9 j = 0 := Function.extend_apply' _ _ _ hj
  have hcomp : w9 ∘ g = w := funext hw
  obtain ⟨K, σ, hσ⟩ := exists_equiv_mellinActiveEmb8 g hg
  obtain ⟨J, hMer, hCont, hVal, hFar⟩ :=
    exists_mellinActiveLine_val8 σ n none (by intro i; have := h0 i; omega)
      (by intro i; have := h0 i; simp; omega) h8.le hd w9 h hh g hσ ha hp hlin hw'
      (by simpa only [hw] using hbase)
  have hJ : IsLPLineValue (fun x => lpPoly.eval (mellinZeroExtend g x)) w h (n ∘ g) d (J 0) := by
    refine ⟨J, hMer, hCont, rfl, ?_⟩
    filter_upwards [hFar] with l hl
    rw [hl, hcomp]
    simp only [Option.toList_none, powFamily_nil, NPoly.eval_toMv, id, lpIntegral, lpIntegrand,
      mellinWeightIter]
  rw [hVal, hJ.unique hv]
  simp

end QED.ThreeLoopE
