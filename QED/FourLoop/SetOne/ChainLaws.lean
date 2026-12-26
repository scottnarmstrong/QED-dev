/-
Portions adapted from QED/ChainProof/HCClasses.lean, HCCovMirror.lean and HCValueLink.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QED.FourLoop.SetOne.ChainMirror
public import QED.FourLoop.SetOne.ChainNumbers
public import QED.ChainProof.SetAPauliLinkGen

/-!
# The fixed-regulator interface for a chain

Each hypothesis refers to the signed contraction integral for a row.
The full mirror relation is proved separately in ChainMirror. Only the
full sum must admit a form-factor pair.
-/

@[expose] public section
open Filter Topology Matrix QED.WickModel QED.OrderNine
open QED.TwoLoop.LimitCovariance QED.TwoLoop.PauliZero QED.Dirac
open QED.ChainProof QED.ChainProof.HCValue

namespace QED.ChainPilot.Words
open Kernels

variable {n : ℕ} (T : Catalogue n) (P : Params)

def lim := VPChain.IsVertexChainLimit n P (chainFlavors P)

-- Proved for three insertions in TripleRoute.lean and for two in ChainRegression.lean.
structure Laws : Prop where
  exists_row : ∀ r, ∀ p' p, IsPairQ P.m p' p → ∃ V, Approaches (row T r P p' p) V
  cov : ∀ r (L : Matrix (Fin 4) (Fin 4) ℝ) (S U : Matrix (Fin 4) (Fin 4) ℂ), IsSpinLift L S U →
    ∀ p' p, IsPairQ P.m p' p → 0 < (L *ᵥ p') 0 → 0 < (L *ᵥ p) 0 →
    ∀ V W, Approaches (row T r P p' p) V → Approaches (row T r P (L *ᵥ p') (L *ᵥ p)) W →
      ∀ μ, S * W μ * U = vecAct L V μ
  projection : ∀ r, ∀ᶠ Q in 𝓝[>] (0:ℝ), ∀ V,
    Approaches (row T r P (boostMomentum P.m Q) (restMomentum P.m)) V →
    OneLoop.formFactorProj₂ P.e P.m (boostMomentum P.m Q) (restMomentum P.m) V =
      ((P.e ^ 2 * outerAt P.m Q (kernel P (key T r)) : ℝ) : ℂ)

variable {T P}

/-- The row hypotheses imply existence, uniqueness and covariance for the original chain. -/
theorem Laws.family (h : Laws T P) (hm : 0 < P.m) :
    CovFamily P.m (lim (n := n) P) where
  pos := hm
  exists' := by
    intro p' p hp
    choose V hv using fun r => h.exists_row r p' p hp
    exact ⟨_, row_limit T hv⟩
  unique := fun _ _ _ _ _ hV hW => isVertexChainLimit_unique hV hW
  cov := by
    intro L S U hl p' p hp h0 h1 X Y hx hy μ
    choose V hv using fun r => h.exists_row r p' p hp
    choose W hw using fun r => h.exists_row r _ _ (isPairQ_map hl hp h0 h1)
    rw [isVertexChainLimit_unique hx (row_limit T hv),
      isVertexChainLimit_unique hy (row_limit T hw), ChainProof.vecAct_sum,
      Finset.sum_apply,Matrix.mul_sum,Matrix.sum_mul]
    exact Finset.sum_congr rfl fun r _ => h.cov r L S U hl p' p hp h0 h1 _ _ (hv r) (hw r) μ

theorem Laws.projected (h : Laws T P) (hm : 0 < P.m) :
    ∀ᶠ Q in 𝓝[>] (0:ℝ), CovFamily.pauliAtCanonical (lim (n := n) P) P.e P.m Q =
      ((P.e ^ 2 * ∑ w : Fin n → Fin 3, outerAt P.m Q (kernel P w) : ℝ) : ℂ) := by
  filter_upwards [eventually_all.mpr h.projection, self_mem_nhdsWithin] with Q hQ (hp : 0 < Q)
  have hV := (h.family hm).lim_canonicalLimit hp
  choose V hv using fun r => h.exists_row r _ _ (isPairQ_canonical' hm hp)
  unfold CovFamily.pauliAtCanonical
  rw [isVertexChainLimit_unique hV (row_limit T hv),formFactorProj₂_sum,
    ← Equiv.sum_comp (wordEquiv T) (fun w => outerAt P.m Q (kernel P w)),
    Finset.mul_sum,Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun r _ => hQ r _ (hv r)

end QED.ChainPilot.Words
end
