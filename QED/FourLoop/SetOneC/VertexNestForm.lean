/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.VertexNestCount
public import QED.FourLoop.SetOneC.VertexNestRow

/-!
# Group I(c) at tilted energies

At every `ε > 0` group I(c) with its counterterm insertions is the outer loop at tilted energies
around a function that continues the dressed polarization. The first theorem is for any finite table
of sixth-order polarization graphs whose attached graphs are one-particle irreducible.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace QED.FourLoop.DressedLoop.Nest

noncomputable section

open Complex QED.WickModel QED.Graded QED.OrderNine QED.OrderNine.Campaign QED.PowerCounting
open QED.ChainPilot.KS (Physical)
open QED.FourLoop.Shares (dressedRows insertionRows lightRow)

variable {X : Params} {D : Ct}

/-- The electron counterterms below the third level do not depend on the flavour, also after the
replacement by a share. -/
theorem uniform_share (hd : lower X D) (σ : (ℝ × ℝ × ℝ) × ℝ) (Φ : Lepton.Flavors Fields) :
    Uniform Φ (withPhotonShare D σ) 2 := by
  have h := QED.PowerCounting.uniform hd Φ
  intro x j hj
  have hx := h x 0 (by norm_num)
  interval_cases j
  · simpa [withPhotonShare, Counterterms.withLevel] using hx
  · simp [withPhotonShare, Counterterms.withLevel]

/-- **A finite table of polarization graphs at tilted energies.** `E` are the counterterms, equal
for all flavours at the levels `0` and `1`. -/
theorem tiltedForm_rows (hX : Physical X) {E : Ct} (hE : ∀ Φ, Uniform Φ E 2) {ε : ℝ} (hε : 0 < ε)
    (p' p : Vec) (S : Finset ℕ) (rows : ∀ N, List (Source.Entry 0 2 6 N))
    (h1 : ∀ N ∈ S, ∀ e ∈ rows N, IsOnePI (attach e.rep))
    (h2 : ∀ N ∈ S, ∀ e ∈ rows N, gradedOrder (kinds e.kinds) (attachGrade e.grad) ≤ 9) :
    TiltedForm X ε p' p
      (fun k a b => (1 / I) * ∑ N ∈ S, ((rows N).map (lightRow { X with ε } E k a b)).sum)
      (fun μ i j => (1 / I) * ∑ N ∈ S,
        ((rows N).map (attachedRow { X with ε } E p' p μ i j)).sum) := by
  have row (N : ℕ) (hN : N ∈ S) (e : Source.Entry 0 2 6 N) (he : e ∈ rows N) :
      Tilts X ε p' p (fun k a b => lightRow { X with ε } E k a b e)
        (fun μ i j => I * attachedRow { X with ε } E p' p μ i j e) := by
    have h := (tilts_attach (P := { X with ε }) (Φ := flavors { X with ε }) (D := E)
      (g := e.grad) (External.of_one e.irreducible (by decide))
      (sufficient _ E (hE _) (h1 N hN e he) (.inl ⟨by decide, by have := h2 N hN e he; omega⟩))
      (moments hX.ha hX.hb) hε rfl p' p).scale ((fermionSign e.rep : ℤ) : ℂ)
    simp only [attachedRow, lightRow, mul_left_comm I]
    exact h
  have h := ((Tilts.sum S _ _ fun N hN => Tilts.list (rows N) _ _ (row N hN)).scale (1 / I)).form
  refine h.mono fun s ⟨H, hc, hH⟩ => ⟨H, hc, fun μ i j => ?_⟩
  rw [← hH]
  refine congrArg _ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun N _ => ?_
  rw [List.sum_map_mul_left, ← mul_assoc]
  simp

theorem order_dressed : ∀ n : Fin 7, ∀ e ∈ polRows n.val,
    gradedOrder (kinds e.kinds) (attachGrade e.grad) ≤ 9 := by
  decide +kernel

/-- **Group I(c) at tilted energies**, for every `ε > 0`. -/
theorem tiltedForm_dressed (hX : Physical X) (hD : lower X D) {ε : ℝ} (hε : 0 < ε) (p' p : Vec) :
    TiltedForm X ε p' p (dressedPolarization X D ε) (dressedVertex X D p' p ε) := by
  have h := tiltedForm_rows hX (uniform_share hD (dressedShare X D)) hε p' p (Finset.range 7)
    polRows (fun N hN => one_dressed ⟨N, Finset.mem_range.1 hN⟩)
    (fun N hN => order_dressed ⟨N, Finset.mem_range.1 hN⟩)
  have e1 : dressedPolarization X D ε = _ :=
    funext fun k => funext fun a => funext fun b => dressedPolarization_rows X D ε k a b
  have e2 : dressedVertex X D p' p ε = _ :=
    funext fun μ => funext fun i => funext fun j => dressedVertex_rows X D p' p ε μ i j
  rw [e1, e2]
  exact h

end

end QED.FourLoop.DressedLoop.Nest

end
