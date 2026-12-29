/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.EndBounds
public import QED.FourLoop.GroupV.Path.Change
public import QED.FourLoop.GroupV.Relations.TargetLimit
public import QED.FourLoop.Passage.RowUpTo

/-!
# The functions of the path as limits of integrals of the hosts
-/

open Finset Filter Topology QED.DimReg.GaussCert
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.FourLoop.SetThree.Num (toFour)

@[expose] public section

namespace QED.FourLoop.GroupV

/-! ## The functions of the path as limits of labels -/

/-- The function `j` is the limit near dimension four of the real part of its integral. -/
theorem fnT_eq_of_tendsto {j : ℕ} {t L : ℝ}
    (h : Tendsto (fun d => half j * (probAll.packVal 14 d (1 - t) (fnKey j)).re) toFour (𝓝 L)) :
    fnT j t = L := by
  have h1 := (h.const_mul (half j)⁻¹).congr fun d => inv_mul_cancel_left₀ (half_ne j) _
  change half j * limUnder toFour _ = L
  rw [h1.limUnder_eq, mul_inv_cancel_left₀ (half_ne j)]

/-- The final integral as the tables use it, the combination `q` of labels of the
hosts, tends to the value of the function `j` of the path. -/
theorem tendsto_finalIntegral {K : Finset ℕ} {q : ℕ → ℚ} {j : ℕ}
    (h1 : ∀ᶠ d in toFour, ∑ y ∈ K, (q y : ℂ) * Relations.val d y =
      (half j : ℂ) * probAll.packVal 14 d 1 (fnKey j))
    (h2 : ∃ L : ℝ, Tendsto (fun d => probAll.packVal 14 d 1 (fnKey j)) toFour (𝓝 (L : ℂ))) :
    Tendsto (fun d => ∑ y ∈ K, (q y : ℂ) * Relations.val d y) toFour (𝓝 (fnT j 0 : ℂ)) := by
  obtain ⟨L, h2⟩ := h2
  have h3 : fnT j 0 = half j * L := fnT_eq_of_tendsto (by
    have := ((Complex.continuous_re.tendsto _).comp h2).const_mul (half j)
    simpa [Function.comp_def] using this)
  rw [h3, Complex.ofReal_mul]
  exact (h2.const_mul (half j : ℂ)).congr' (h1.mono fun d hd => hd.symm)

/-- The solution from the equations of the path is the list of the functions
`fnT`, whose sizes at both ends are known. -/
theorem solution_fnT {n : ℕ} {num : Fin n → ℕ} {fn : Fin n → QED.Algebra.RowCert.Side}
    {dn : Fin n → ℕ}
    {e : Fin n → ℝ → ℝ} {m : Fin n → Fin n → ℝ → ℝ}
    (h : ∃ G : ℝ → Fin n → ℝ, Solution e m G ∧ ∀ t, 0 < t → ∀ i,
      Tendsto (fun x : ℝ × ℝ => (Path.sideVal (fn i) x.1 (1 - x.2)).re / dn i)
        (toFour ×ˢ 𝓝 t) (𝓝 (G t i)))
    (hlab : ∀ i t, 0 < t → ∀ᶠ d in toFour, (Path.sideVal (fn i) d (1 - t)).re / dn i =
      half (num i) * (probAll.packVal 14 d (1 - t) (fnKey (num i))).re) :
    Solution e m fun t i => fnT (num i) t := by
  obtain ⟨G, h1, h2⟩ := h
  refine solution_congr h1 fun t ht => funext fun i => ?_
  exact fnT_eq_of_tendsto (((h2 t ht i).comp (Passage.tendsto_single (l := toFour) (y := t))).congr'
    (hlab i t ht))

end QED.FourLoop.GroupV
