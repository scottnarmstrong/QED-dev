/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenRadii
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# A separable majorant of exactly known integral in 4L real dimensions
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.ChainProof
open QED.ChainProof.SetECtLine QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetELink QED.ChainProof.SetEEnum
open scoped QED.TwoLoop.Enumeration Real

namespace QED.OpenCatalogue.Routing
noncomputable section
open Complex QED.TwoLoop
variable {N L n : ℕ}
open SetECtProj MeasureTheory Filter Topology
open PauliZero (restMomentum)
open Matrix SetDWard SetALinkV
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)

namespace Shell
open QED.Algebra.DiracTrace (slashV)
open QED.ThreeLoopD.SetDTrace
open SetEThree (Grows)

open QFT.PowerSimplex QED.TwoLoop.LoopBound
variable {t : ℕ}

def extra (L : ℕ) : ℝ := (8*L)⁻¹
def factor (L : ℕ) (x : ℝ) := (1 + |x|) ^ (-(1 + extra L))
def envelope (ℓ : Euclidean L) := ∏ i, ∏ μ, factor L (ℓ i μ)

theorem extra_pos (hl : 0 < L) : 0 < extra L := by unfold extra; positivity

theorem env_pos (ℓ : Euclidean L) : 0 < envelope ℓ := by unfold envelope factor; positivity

theorem env_integrable (hl : 0 < L) : Integrable (envelope (L:=L)) := by
  have ht : Integrable (factor L) := by
    unfold factor
    simp only [← Real.norm_eq_abs]
    apply integrable_one_add_norm
    have := extra_pos hl
    simpa using this
  exact Integrable.fintype_prod fun _ => Integrable.fintype_prod fun _ => ht

theorem factor_int (hl : 0 < L) : (∫ x, factor L x) = 16 * (L:ℝ) := by
  have h := extra_pos hl
  have id := (measurePreserving_add_left volume (1:ℝ)).setIntegral_preimage_emb
    (measurableEmbedding_addLeft _) (fun x => x ^ (-(1 + extra L))) (Set.Ioi 1)
  rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one] at id
  simp only [Set.preimage_const_add_Ioi,sub_self,Real.one_rpow] at id
  unfold factor
  rw [integral_comp_abs (f:=fun x => (1 + x) ^ (-(1 + extra L))),id]
  rw [show -(1 + extra L)+1 = -extra L by ring]
  unfold extra
  simp only [div_neg,neg_div,neg_neg,one_div,inv_inv]
  ring

theorem env_int (hl : 0 < L) : (∫ ℓ : Euclidean L, envelope ℓ) = (16 * (L:ℝ)) ^ (4*L) := by
  unfold envelope
  rw [integral_fintype_prod_volume_eq_prod (fun _ : Fin L => fun x : Vec => ∏ μ, factor L (x μ))]
  simp only [integral_fintype_prod_volume_eq_prod (fun _ : Fin 4 => factor L),
    factor_int hl, Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_mul]
end Shell

end
end QED.OpenCatalogue.Routing
end
