/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FacetLineFamily
public import QED.DimReg.SchwingerDil

/-!
# Splits with numerator variables

`FacetFamily.Split.Jet`: the split `U + Φ` of a facet family extended to `K` variables, the
variables off the face being numerators. `FacetFamily.Split.Jet.jet` is the jet family with the
polynomial `U + Φ` over the line family of the facet family.
-/

@[expose] public section

open QED.DimReg.Sector QED.DimReg.F3cJet QED.DimReg.ThreeLoop

namespace QED.DimReg.LineCont.FacetFamily.Split

variable {N : ℕ} {F : FacetFamily N}

/-- **The split `U + Φ` in all `K` variables.** The coefficients may be negative off the face. -/
structure Jet (S : F.Split) (K : ℕ) where
  /-- The variables of the face. -/
  g : Fin N ↪ Fin K
  /-- The first Symanzik polynomial. -/
  U : ZPoly
  /-- The second Symanzik polynomial. -/
  Φ : ZPoly
  degU : ∀ t ∈ U, ∑ b : Fin K, t.1.getD b 0 = S.l
  degΦ : ∀ t ∈ Φ, ∑ b : Fin K, t.1.getD b 0 = S.l + 1
  faceU : ∀ x : Fin N → ℝ, ZPoly.eval U (mellinZeroExtend g x) = S.U.eval x
  faceΦ : ∀ x : Fin N → ℝ, ZPoly.eval Φ (mellinZeroExtend g x) = S.Φ.eval x

/-- The restriction to a face, from a comparison of lists of monomials. -/
theorem face_of_check {K : ℕ} (g : Fin N ↪ Fin K) (P : ZPoly) (G : NPoly)
    (h : ZPoly.isZeroB ((jetFacePoly K (List.ofFn fun i => (g i : ℕ)) P) ++
      ZPoly.smul (-1) (ZPoly.ofN G)) = true) (x : Fin N → ℝ) :
    ZPoly.eval P (mellinZeroExtend g x) = G.eval x := by
  rw [jetFacePoly_eval, ZPoly.eval_eq_of_isZeroB h x, ZPoly.eval_ofN]

namespace Jet

variable {S : F.Split} {K : ℕ} (T : S.Jet K)

/-- **The jet family with the polynomial `U + Φ`.** -/
noncomputable def jet : JetFamily N K where
  F := F.toLineFamily
  g := T.g
  P := jetPoly K (T.U ++ T.Φ)
  face x := by
    rw [jetPoly_eval, ZPoly.eval_append, T.faceU, T.faceΦ, ← S.eval_G]
    rfl
  deg := jetPoly_deg _ _ fun t ht => by
    have h : F.toLineFamily.Lp = S.l + 1 := S.Lp_eq
    rcases List.mem_append.1 ht with ht | ht
    · rw [T.degU t ht, h]; exact Nat.le_succ _
    · rw [T.degΦ t ht, h]

end Jet

end QED.DimReg.LineCont.FacetFamily.Split
