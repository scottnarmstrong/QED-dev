/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.DilVal
public import QED.DimReg.IrrDim
public import QED.ThreeLoopE.SetEBridgeSum

/-!
# From the value of a density at `d > 4` to its value in the masters

* `setECoeff`: the coefficient of a master in the certified reduction of a family.
* `sum_masters`: the certified sum over the masters, from their labels.
* `hasVal_irrNearNeg`: a value at every irrational `d > 4` holds along `irrNearNeg`.
-/

public section

open Filter QED.Algebra.IBPCert QED.DimReg QED.DimReg.DilVal
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

/-- The coefficient of the `j`-th master of the list `ms`, with the common denominator `q`. -/
@[expose] noncomputable def setECoeff (ms : LinComb) (q : Poly) (j : ℕ) (d : ℂ) : ℂ :=
  Poly.eval d (ms.getD j ([], [])).2 / Poly.eval d q

/-- A sum over the masters, when their labels are known. -/
theorem sum_masters {ms : LinComb} {ls : List (List ℤ)} (h : ms.map Prod.fst = ls) (q : Poly)
    (d : ℂ) (J : List ℤ → ℂ) : (ms.map fun m => Poly.eval d m.2 / Poly.eval d q * J m.1).sum =
      (ls.zipIdx.map fun p => setECoeff ms q p.2 d * J p.1).sum := by
  subst h
  refine congrArg List.sum (List.ext_getElem (by simp) fun i h1 _ => ?_)
  have h2 : i < ms.length := by simpa using h1
  simp [setECoeff, List.getElem?_eq_getElem h2]

/-- A value at every irrational `d > 4` holds at `d = 4 - 2 ε` for real `ε → 0`, `ε < 0`. -/
theorem hasVal_irrNearNeg {n : ℕ} {f : ℂ → (Fin n → ℝ) → ℂ} {v : ℂ → ℂ}
    (h : ∀ {d : ℝ}, Irr (d : ℂ) → 4 < d → HasVal (f d) (v d)) :
    ∀ᶠ ε in irrNearNeg, Irr (4 - 2 * ε) ∧ HasVal (f (4 - 2 * ε)) (v (4 - 2 * ε)) := by
  have h1 : ∀ᶠ ε in irrNearNeg, ∃ e : ℝ, e < 0 ∧ (e : ℂ) = ε :=
    eventually_map.2 (eventually_mem_nhdsWithin.mono fun e he => ⟨e, he.1, rfl⟩)
  filter_upwards [h1, irrNearNeg_le_irrNear eventually_irrNear] with ε ⟨e, he, hε⟩ hd
  have h3 : ((4 - 2 * e : ℝ) : ℂ) = 4 - 2 * ε := by rw [← hε]; push_cast; ring
  exact ⟨hd, h3 ▸ h (d := 4 - 2 * e) (h3 ▸ hd) (by linarith)⟩

end QED.ThreeLoopE
