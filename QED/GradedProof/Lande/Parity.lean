/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.Lande.Through
public import QED.GradedProof.X1CPeelT9

/-!
# The even orders of the LSZ amplitude vanish

With one external photon every contraction has odd graded order, so the LSZ amplitudes of the orders
`1, e², e⁴, …` are zero. Hence `IsLSZResponseMomentThrough`, which sums the odd orders
`e, e³, …, e^(2L+1)`, omits nothing.
-/

@[expose] public section

open Matrix Complex Filter Topology
open QED.WickModel (Params Contraction)
open QED.Graded

namespace QED.GradedProof.Lande

variable (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
  (D : Counterterms F)

/-- **The LSZ amplitude of even order is zero.** -/
theorem isLSZAmplitudePart_even {K : ℕ} (hK : 2 ∣ K) (p' p : Fin 4 → ℝ) :
    IsLSZAmplitudePart P Φ D K p' p 0 := by
  have h0 : ∀ (Q : Params) (r' r : Fin 4 → ℝ) (α β μ : Fin 4),
      connectedPart Q Φ D 1 1 K ![r'] ![r] ![r' - r] ![α] ![β] ![μ] = 0 := by
    intro Q r' r α β μ
    unfold connectedPart selectedPart
    refine Finset.sum_eq_zero fun N _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun κ _ =>
      Finset.sum_eq_zero fun g hg => Finset.sum_eq_zero fun C _ => ?_)
    exact absurd ((Finset.mem_filter.1 hg).2 ▸ hK) (X1C.peel_odd_gradedOrder C g)
  refine X1.isLSZAmplitudePart_of_tendsto fun s' s μ => ⟨fun _ => 0, ?_, tendsto_const_nhds⟩
  refine Eventually.of_forall fun x _ _ => tendsto_const_nhds.congr fun ε => ?_
  have hM : (Matrix.of fun α β => connectedPart { P with ε := ε } Φ D 1 1 K ![x.1] ![x.2]
      ![x.1 - x.2] ![α] ![β] ![μ]) = 0 := by
    ext α β
    exact h0 _ _ _ _ _ _
  simp [X1.sandwich, hM]

end QED.GradedProof.Lande

end
