/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.Limit
public import QED.FourLoop.GroupV.Path.Base

/-!
# A limiting equation from approximate rows

The two inputs are a fifth-order error multiplied by a packed integral and
an error tending to zero between each actual row and its stored approximation.
All statements are conditional on the indicated bounds and product limits.
-/

public section

open Filter Topology Matrix
open QED.Algebra.CompactCert (dgt)
open QED.Algebra.RowCert (Poly)
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.GroupV QED.FourLoop.GroupV.Path

namespace RowsA

/-- A regular rational multiplier of a fifth-order error is harmless. -/
theorem fifth {l : Filter ℝ} (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) {κ : ℕ}
    (hk : κ / 16 ^ 14 < 17) (hκ : ∀ a < 14, 11 ≤ a → dgt κ a ≤ 6)
    {z : ℝ} (hz : z < 1) {r : ℝ → ℂ} {u : ℂ} (hr : Tendsto r l (𝓝 u)) :
    Tendsto (fun d => r d * ((d : ℂ) - 4) ^ 5 * prob.packVal 14 d z κ) l (𝓝 0) := by
  have h := tendsto_rem hl hi hk hκ [(0, 0, 1)] hz
  simpa [pv, Poly.eval, mul_assoc] using hr.mul h

variable {α 𝕜 ρ J ι : Type*} [NormedField 𝕜] [Fintype ρ] [DecidableEq ρ] [Fintype J]
  [DecidableEq J]

/-- The row equations may both have errors. No limit of I or V is required. -/
theorem tendstoEquation {l : Filter α} (hc : Fintype.card ρ = Fintype.card J)
    {T : α → Matrix ρ J 𝕜} {V : α → Matrix J ρ 𝕜} {D : α → Matrix ι J 𝕜}
    {P : Matrix ρ ρ 𝕜} {Q : Matrix ι ρ 𝕜}
    (hP : ∀ i j, Tendsto (fun x => (T x * V x) i j) l (𝓝 (P i j)))
    (hQ : ∀ i j, Tendsto (fun x => (D x * V x) i j) l (𝓝 (Q i j)))
    (h0 : P.det ≠ 0) {C : ι → 𝕜} {A : Matrix ι ρ 𝕜}
    (hA : ∀ i j, C i * Q i j = (A * P) i j)
    {I : α → J → 𝕜} {G : α → ρ → 𝕜} {H : α → ι → 𝕜} {g : ρ → 𝕜}
    (hG : ∀ i, Tendsto (fun x => G x i) l (𝓝 (g i)))
    (ht : ∀ i, Tendsto (fun x => G x i - (T x *ᵥ I x) i) l (𝓝 0))
    (hd : ∀ i, Tendsto (fun x => H x i - (D x *ᵥ I x) i) l (𝓝 0)) (i : ι) :
    Tendsto (fun x => C i * H x i - ∑ j, A i j * G x j) l (𝓝 0) := by
  have hI (j) : Tendsto (fun x => (T x *ᵥ I x) j) l (𝓝 (g j)) := by
    simpa only [sub_zero, sub_sub_cancel] using (hG j).sub (ht j)
  have hs := QED.Algebra.RatCert.tendsto_of_change hc hP hQ h0 hA hI i
  have ha := tendsto_finsetSum Finset.univ fun j _ => (ht j).const_mul (A i j)
  have h := (hs.add ((hd i).const_mul (C i))).sub ha
  simp only [mul_zero, Finset.sum_const_zero, add_zero, sub_zero] at h
  refine h.congr' (Eventually.of_forall fun x => ?_)
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

end RowsA

end
