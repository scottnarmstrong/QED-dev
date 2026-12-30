/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.CutRowsEndpoint
public import QED.Build478.CutRowsBase
public import QED.Build478.CutRowsSparseSound

/-! # Retained Laurent rows and their exact endpoint functions -/

@[expose] public section

namespace QED.FourLoop.GroupV.CutRows

open Filter Topology
open QED.FourLoop.Ends (theta)
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

/-- One retained physical Euler derivative and its monomial-denominator endpoint encoding. -/
structure Retained (n : ℕ) where
  index : Fin n
  order : ℕ
  shift : ℕ
  precision : ℕ
  coeff : ℕ → FracPoly
  denominator : ℕ
  row : Further

/-- The checked Laurent approximation and its checked endpoint encoding. -/
def Retained.Certified {N n : ℕ} (d : Retained n) (G : ℝ → Fin n → ℝ)
    (H : ℝ → Fin N → ℝ) : Prop :=
  Rep H (theta^[d.order] (fun t => G t d.index)) d.shift (d.shift+d.precision)
      (fun j => (d.coeff j).poly) ∧
    endpointLink N d.shift d.denominator d.coeff d.row = true

/-- A certified retained row is an exact further row with the rate of the physical Euler
function when its precision exceeds the required exponent. -/
theorem Retained.Certified.further {N n : ℕ} {d : Retained n} {G : ℝ → Fin n → ℝ}
    {H : ℝ → Fin N → ℝ} (h : d.Certified G H)
    (hB : ∀ j, ∃ K : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), |H t j| ≤ K) {rate : ℝ}
    (hY : ∃ K : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |theta^[d.order] (fun t => G t d.index) t| ≤ K * t^rate)
    (hr : rate ≤ (d.precision : ℝ)) :
    IsCombination (𝓝[>] (0 : ℝ)) H (cutFurtherValue d.row H) d.row ∧
      ∃ K : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), |cutFurtherValue d.row H t| ≤ K * t^rate :=
  endpoint_further h.1 h.2 hB hY hr

end

end QED.FourLoop.GroupV.CutRows
